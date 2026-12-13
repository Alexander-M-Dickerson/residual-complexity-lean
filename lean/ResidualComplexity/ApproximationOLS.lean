module
public import ResidualComplexity.Approximation
public import Mathlib.Analysis.Matrix.Order

public section

open scoped BigOperators Matrix Matrix.Norms.Elementwise RealInnerProductSpace
open MeasureTheory

namespace ResidualComplexity

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X] {k : ℕ}

/-- Full rank gives an invertible normal matrix even if the prior is singular. -/
theorem predictor_gram_invertible (A : Matrix ι (Fin k) ℝ)
    (hA : Function.Injective A.toEuclideanLin) : IsUnit (Aᵀ * A) := by
  have hi : Function.Injective A.mulVec := by
    intro x y hxy
    apply WithLp.toLp_injective 2
    exact hA (congrArg (WithLp.toLp 2) hxy)
  have hp := (Matrix.PosDef.one (n := ι) (R := ℝ)).conjTranspose_mul_mul_same hi
  simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using hp.isUnit

/-- The solution of the normal equations gives the orthogonal projection onto
the transformed predictors. The residual is orthogonal to every fitted value. -/
theorem ols_projection (A : Matrix ι (Fin k) ℝ)
    (hA : Function.Injective A.toEuclideanLin) (x : ι → ℝ) :
    (LinearMap.range A.toEuclideanLin).starProjection (WithLp.toLp 2 x) =
      WithLp.toLp 2 (A *ᵥ ((Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ x))) := by
  let c := (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ x)
  have hc : Aᵀ *ᵥ (x - A *ᵥ c) = 0 := by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (predictor_gram_invertible A hA)
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    unfold c
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, sub_self]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨WithLp.toLp 2 c, rfl⟩
  · rintro _ ⟨w, rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (A *ᵥ w.ofLp) ⬝ᵥ (x - A *ᵥ c) = 0
    rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, hc, dotProduct_zero]

/-- Squared projected norm as a quadratic form in the original coordinates.
The covariance can be factored with any invertible H satisfying Ψ = HᵀH. -/
theorem ols_captured_variance (Ψ H : Matrix ι ι ℝ) (hΨ : Hᵀ * H = Ψ) (hH : IsUnit H)
    (V : Matrix ι (Fin k) ℝ) (hV : Function.Injective V.toEuclideanLin) (b : ι → ℝ) :
    ‖(LinearMap.range (H * V).toEuclideanLin).starProjection
      (WithLp.toLp 2 (H *ᵥ b))‖ ^ 2 =
      b ⬝ᵥ ((Ψ * V * (Vᵀ * Ψ * V)⁻¹ * Vᵀ * Ψ) *ᵥ b) := by
  let U := LinearMap.range (H * V).toEuclideanLin
  let x := WithLp.toLp 2 (H *ᵥ b)
  have hz := U.starProjection_inner_eq_zero x _ (U.starProjection_apply_mem x)
  rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero, real_inner_comm] at hz
  refine hz.symm.trans ?_
  unfold U x
  rw [ols_projection _ (transformed_directions_injective H hH V hV),
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp only [Matrix.transpose_mul, Matrix.mulVec_mulVec, ← hΨ,
    Matrix.mul_assoc]
  rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec]

/-- Changing signal coordinates to MᵀS changes coefficient coordinates to M⁻¹β.
Any factors H and G of the old and new signal covariance give the same spectrum,
including multiplicities, for the corresponding predictive content matrices. -/
theorem predictive_spectrum_invariant (H G M B : Matrix ι ι ℝ) (hM : IsUnit M)
    (hG : Gᵀ * G = Mᵀ * (Hᵀ * H) * M)
    (hOld : (H * B * Hᵀ).IsHermitian)
    (hNew : (G * (M⁻¹ * B * (M⁻¹)ᵀ) * Gᵀ).IsHermitian) :
    hNew.eigenvalues = hOld.eigenvalues := by
  have hm : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have hmt : (M⁻¹)ᵀ * Mᵀ = 1 := by rw [← Matrix.transpose_mul, hm, Matrix.transpose_one]
  apply (hNew.eigenvalues_eq_eigenvalues_iff hOld).mpr
  rw [Matrix.charpoly_mul_comm _ Gᵀ, Matrix.charpoly_mul_comm _ Hᵀ,
    ← Matrix.mul_assoc Gᵀ, hG, ← Matrix.mul_assoc Hᵀ]
  rw [← Matrix.mul_assoc _ _ (M⁻¹)ᵀ, ← Matrix.mul_assoc _ M⁻¹,
    Matrix.mul_assoc _ M M⁻¹, hm, Matrix.mul_one, Matrix.charpoly_mul_comm _ (M⁻¹)ᵀ]
  simp only [← Matrix.mul_assoc, hmt, Matrix.one_mul]

local instance signalContinuousENorm : ContinuousENorm (Matrix ι ι ℝ) :=
  inferInstanceAs (ContinuousENorm (ι → ι → ℝ))

/-- A fixed signal law ν with second moment HᵀH gives the Euclidean energy
of each linear predictor after transformation. For centered signals this is variance. -/
theorem signal_energy (ν : Measure X) (S : X → ι → ℝ)
    (hS : Integrable (fun x => Matrix.vecMulVec (S x) (S x)) ν)
    (H : Matrix ι ι ℝ) (hH : Hᵀ * H = secondMoment ν S) (w : ι → ℝ) :
    (∫ x, (S x ⬝ᵥ w) ^ 2 ∂ν) = ‖WithLp.toLp 2 (H *ᵥ w)‖ ^ 2 := by
  have he := expected_quadratic_form ν S hS (Matrix.vecMulVec w w)
  have hw (v : ι → ℝ) : v ⬝ᵥ (Matrix.vecMulVec w w *ᵥ v) = (v ⬝ᵥ w) ^ 2 := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMulVec, smul_dotProduct,
      smul_eq_mul, dotProduct_comm w, sq]
  simp_rw [hw] at he
  rw [he, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm,
    ← Matrix.dotProduct_mulVec, ← hH, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_transpose_mulVec, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- Coefficients of the population regression on the fixed predictors VᵀS. -/
@[expose] noncomputable def populationSlope (H : Matrix ι ι ℝ)
    (V : Matrix ι (Fin k) ℝ) (b : ι → ℝ) : Fin k → ℝ :=
  ((H * V)ᵀ * (H * V))⁻¹ *ᵥ ((H * V)ᵀ *ᵥ (H *ᵥ b))

/-- The given slope minimizes expected squared error for every realization
of the coefficients, with the same signal law and directions throughout. -/
theorem populationSlope_minimizes (ν : Measure X) (S : X → ι → ℝ)
    (hS : Integrable (fun x => Matrix.vecMulVec (S x) (S x)) ν)
    (H : Matrix ι ι ℝ) (hΨ : Hᵀ * H = secondMoment ν S) (hH : IsUnit H)
    (V : Matrix ι (Fin k) ℝ) (hV : Function.Injective V.toEuclideanLin)
    (b : ι → ℝ) (c : Fin k → ℝ) :
    (∫ x, (S x ⬝ᵥ b - S x ⬝ᵥ (V *ᵥ populationSlope H V b)) ^ 2 ∂ν) ≤
      ∫ x, (S x ⬝ᵥ b - S x ⬝ᵥ (V *ᵥ c)) ^ 2 ∂ν := by
  let U := LinearMap.range (H * V).toEuclideanLin
  let y := WithLp.toLp 2 (H *ᵥ b)
  let z : U := ⟨WithLp.toLp 2 ((H * V) *ᵥ c), WithLp.toLp 2 c, rfl⟩
  have hm : ‖y - U.starProjection y‖ ≤ ‖y - z.val‖ := by
    rw [Submodule.starProjection_minimal]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ z
  unfold U y at hm
  rw [ols_projection _ (transformed_directions_injective H hH V hV)] at hm
  simp_rw [← dotProduct_sub, signal_energy ν S hS H hΨ, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hm

/-- The deterministic directions are chosen before drawing the coefficients.
Integrals over ν represent evaluation under the same signal distribution for each draw. -/
theorem simpleShare_eq_population (ν : Measure X) (S : X → ι → ℝ)
    (hS : Integrable (fun x => Matrix.vecMulVec (S x) (S x)) ν)
    (H : Matrix ι ι ℝ) (hΨ : Hᵀ * H = secondMoment ν S) (hH : IsUnit H)
    (V : Matrix ι (Fin k) ℝ) (hV : Function.Injective V.toEuclideanLin)
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (β : Y → ι → ℝ) :
    simpleShare μ β H V =
      (∫ ω, (∫ x, (S x ⬝ᵥ (V *ᵥ populationSlope H V (β ω))) ^ 2 ∂ν) ∂μ) /
        (∫ ω, (∫ x, (S x ⬝ᵥ β ω) ^ 2 ∂ν) ∂μ) := by
  unfold simpleShare populationSlope
  simp_rw [signal_energy ν S hS H hΨ,
    ols_projection _ (transformed_directions_injective H hH V hV),
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

open scoped MatrixOrder in
/-- Every positive definite signal covariance has a positive definite symmetric
factor. This supplies H for both the population and spectral descriptions. -/
theorem covariance_factor_exists (Ψ : Matrix ι ι ℝ) (hΨ : Ψ.PosDef) :
    ∃ H : Matrix ι ι ℝ, H.PosDef ∧ IsUnit H ∧ Hᵀ = H ∧ Hᵀ * H = Ψ ∧ H * Hᵀ = Ψ := by
  let H := CFC.sqrt Ψ
  have hp : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Ψ)
  have hi : IsUnit H := (CFC.isUnit_sqrt_iff Ψ hΨ.posSemidef.nonneg).mpr hΨ.isUnit
  have hs : Hᵀ = H := Matrix.isHermitian_iff_isSymm.mp hp.isHermitian
  have hh : H * H = Ψ := CFC.sqrt_mul_sqrt_self Ψ hΨ.posSemidef.nonneg
  exact ⟨H, hp.posDef_iff_isUnit.mpr hi, hi, hs, by rw [hs, hh], by rw [hs, hh]⟩

end ResidualComplexity
