module
public import ResidualComplexity.FiniteBounds
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Order.Interval.Finset.Fin

public section

open scoped BigOperators RealInnerProductSpace Matrix

namespace ResidualComplexity

/-- The finite weighted-selection inequality behind the Ky Fan principle.
The weights are between zero and one and have the mass of the selected set.
Every selected value is at least the threshold and every other value at most it. -/
theorem weighted_selection_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a d : ι → ℝ) (s : Finset ι) (t : ℝ)
    (hd0 : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ 1)
    (hmass : ∑ i, d i = s.card)
    (htop : ∀ i ∈ s, t ≤ a i)
    (hrest : ∀ i ∉ s, a i ≤ t) :
    ∑ i, a i * d i ≤ ∑ i ∈ s, a i := by
  have hpoint : ∀ i, (a i - t) * d i ≤ if i ∈ s then a i - t else 0 := by
    intro i
    by_cases hi : i ∈ s
    · simp only [ite_eq_left hi]
      exact mul_le_of_le_one_right (sub_nonneg.mpr (htop i hi)) (hd1 i)
    · simp only [ite_eq_right hi]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hrest i hi)) (hd0 i)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hpoint i)
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hmass,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at hsum
  nlinarith

section SpectralExpansion

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

/-- Quadratic form expansion in an orthonormal eigenbasis. -/
theorem quadratic_form_eigenbasis (T : H →ₗ[ℝ] H)
    (b : OrthonormalBasis ι ℝ H) (a : ι → ℝ)
    (heig : ∀ i, T (b i) = a i • b i) (x : H) :
    ⟪x, T x⟫ = ∑ i, a i * ⟪b i, x⟫ ^ 2 := by
  conv_lhs => rhs; rw [← b.sum_repr' x]
  simp only [map_sum, map_smul, heig, inner_sum, real_inner_smul_right, smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm x (b i)]
  ring

/-- Rayleigh bound derived from the full spectral expansion. -/
theorem quadratic_form_le_eigen_cap (T : H →ₗ[ℝ] H)
    (b : OrthonormalBasis ι ℝ H) (a : ι → ℝ)
    (heig : ∀ i, T (b i) = a i • b i) (L : ℝ)
    (hcap : ∀ i, a i ≤ L) (x : H) :
    ⟪x, T x⟫ ≤ L * ‖x‖ ^ 2 := by
  rw [quadratic_form_eigenbasis T b a heig x, ← b.sum_sq_inner_right x, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hcap i) (sq_nonneg _))

/-- The squared eigenbasis overlaps of an orthonormal frame have mass equal
to its dimension, and each eigenvector has overlap mass at most one. -/
theorem frame_overlap_properties {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis ι ℝ H) (v : κ → H) (hv : Orthonormal ℝ v) :
    (∀ i, 0 ≤ ∑ j, ⟪b i, v j⟫ ^ 2) ∧
    (∀ i, ∑ j, ⟪b i, v j⟫ ^ 2 ≤ 1) ∧
    (∑ i, ∑ j, ⟪b i, v j⟫ ^ 2 = Fintype.card κ) := by
  refine ⟨fun i => Finset.sum_nonneg (fun j _ => sq_nonneg _), ?_, ?_⟩
  · intro i
    have h := hv.sum_inner_products_le (b i) (s := Finset.univ)
    simpa [real_inner_comm, b.orthonormal.1 i] using h
  · rw [Finset.sum_comm]
    simp_rw [b.sum_sq_inner_right, hv.1, one_pow]
    simp

/-- A genuine finite-dimensional Ky Fan bound for the energy of an
orthonormal K-frame, stated using a top-eigenvalue threshold (ties allowed). -/
theorem ky_fan_frame {κ : Type*} [Fintype κ] [DecidableEq ι]
    (T : H →ₗ[ℝ] H) (b : OrthonormalBasis ι ℝ H) (a : ι → ℝ)
    (heig : ∀ i, T (b i) = a i • b i)
    (v : κ → H) (hv : Orthonormal ℝ v)
    (s : Finset ι) (t : ℝ) (hcard : s.card = Fintype.card κ)
    (htop : ∀ i ∈ s, t ≤ a i) (hrest : ∀ i ∉ s, a i ≤ t) :
    ∑ j, ⟪v j, T (v j)⟫ ≤ ∑ i ∈ s, a i := by
  obtain ⟨h0, h1, hm⟩ := frame_overlap_properties b v hv
  simp_rw [quadratic_form_eigenbasis T b a heig]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  apply weighted_selection_bound a _ s t h0 h1
  · simpa [hcard] using hm
  · exact htop
  · exact hrest

end SpectralExpansion

section MatrixBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Rayleigh bound for a real symmetric matrix, with no inverse or positive
definiteness hypothesis. Eigenvalue domination is the only spectral premise. -/
theorem matrix_rayleigh_bound (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (L : ℝ) (hcap : ∀ i, hA.eigenvalues i ≤ L) (w : ι → ℝ) :
    w ⬝ᵥ (A *ᵥ w) ≤ L * ∑ i, (w i) ^ 2 := by
  have heig : ∀ i, Matrix.toEuclideanLin A (hA.eigenvectorBasis i) =
      hA.eigenvalues i • hA.eigenvectorBasis i := by
    intro i
    apply WithLp.ofLp_injective 2
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.smul_apply,
      WithLp.ofLp_toLp, WithLp.ofLp_smul] using
      hA.mulVec_eigenvectorBasis i
  have h := quadratic_form_le_eigen_cap (Matrix.toEuclideanLin A)
    hA.eigenvectorBasis hA.eigenvalues heig L hcap (WithLp.toLp 2 w)
  simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, PiLp.norm_sq_eq_of_L2, dotProduct_comm] using h

/-- The largest eigenvalue of a nonempty finite real symmetric matrix. -/
@[expose] noncomputable def largestEigenvalue [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues

theorem eigenvalue_le_largest [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    hA.eigenvalues i ≤ largestEigenvalue hA := by
  exact Finset.le_sup' hA.eigenvalues (Finset.mem_univ i)

theorem largestEigenvalue_nonneg [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) : 0 ≤ largestEigenvalue hA.1 := by
  let i : ι := Classical.choice inferInstance
  exact (hA.eigenvalues_nonneg i).trans (eigenvalue_le_largest hA.1 i)

/-- Full covariance-operator redundancy bound for a finite nonempty family
in a Hilbert space, with the actual largest eigenvalue of its Gram matrix. -/
theorem covariance_redundancy_eigenvalue {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nonempty ι]
    (u : ι → H) (y p : H)
    (hprojection : ∀ i, ⟪u i, y⟫ = ⟪u i, p⟫) :
    ∑ i, ⟪u i, y⟫ ^ 2 ≤
      largestEigenvalue (Matrix.isHermitian_gram ℝ u) * ‖p‖ ^ 2 := by
  apply covariance_redundancy u y p _ (largestEigenvalue_nonneg (Matrix.posSemidef_gram ℝ u))
    hprojection
  intro w
  have h := matrix_rayleigh_bound (Matrix.gram ℝ u) (Matrix.isHermitian_gram ℝ u)
    _ (eigenvalue_le_largest _) w
  have heq := Matrix.star_dotProduct_gram_mulVec u w w
  simp only [star_trivial, real_inner_self_eq_norm_sq] at heq
  rwa [heq] at h

/-- The redundancy lemma including its R² normalization and the upper bound
R² ≤ 1, with the population predictor defined as an actual orthogonal projection. -/
theorem redundancy_projection_ratio {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nonempty ι]
    (u : ι → H) (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (hu : ∀ i, u i ∈ K) (y : H) (hy : y ≠ 0) :
    (∑ i, ⟪u i, y⟫ ^ 2) / ‖y‖ ^ 2 ≤
      largestEigenvalue (Matrix.isHermitian_gram ℝ u) *
        (‖K.starProjection y‖ ^ 2 / ‖y‖ ^ 2) ∧
    largestEigenvalue (Matrix.isHermitian_gram ℝ u) *
        (‖K.starProjection y‖ ^ 2 / ‖y‖ ^ 2) ≤
      largestEigenvalue (Matrix.isHermitian_gram ℝ u) := by
  have hproj : ∀ i, ⟪u i, y⟫ = ⟪u i, K.starProjection y⟫ := by
    intro i
    have h := K.starProjection_inner_eq_zero y (u i) (hu i)
    simpa only [inner_sub_left, sub_eq_zero, real_inner_comm] using h
  have hmain := covariance_redundancy_eigenvalue u y (K.starProjection y) hproj
  have hy2 : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  have hp : ‖K.starProjection y‖ ^ 2 ≤ ‖y‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (K.norm_starProjection_apply_le y)
  constructor
  · simpa only [mul_div_assoc] using (div_le_div_of_nonneg_right hmain hy2.le)
  · exact mul_le_of_le_one_right (largestEigenvalue_nonneg (Matrix.posSemidef_gram ℝ u))
      ((div_le_one hy2).2 hp)

end MatrixBounds

end ResidualComplexity
