module

public import ResidualComplexity.Principal
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Probability.Moments.Variance

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Elementwise

namespace ResidualComplexity

variable {ι X Y : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X] [MeasurableSpace Y]
    {k : ℕ}

local notation "E" => EuclideanSpace ℝ ι

local instance varianceContinuousENorm : ContinuousENorm (Matrix ι ι ℝ) :=
  inferInstanceAs (ContinuousENorm (ι → ι → ℝ))

omit [DecidableEq ι] in
/-- Coordinate second moments suffice for the matrix integral. -/
theorem integrable_second_products (ν : Measure X) (S : X → ι → ℝ)
    (hS : ∀ i, MemLp (fun x => S x i) 2 ν) :
    Integrable (fun x => Matrix.vecMulVec (S x) (S x)) ν := by
  change Integrable (fun x i j => S x i * S x j) ν
  exact integrable_pi_iff.mpr fun i => integrable_pi_iff.mpr fun j =>
    (hS i).integrable_mul (hS j)

omit [DecidableEq ι] in
/-- Centered signals turn the second moment of every predictor into its variance. -/
theorem centered_signal_variance (ν : Measure X) [IsProbabilityMeasure ν] (S : X → ι → ℝ)
    (hS : ∀ i, MemLp (fun x => S x i) 2 ν) (h0 : ∀ i, (∫ x, S x i ∂ν) = 0)
    (w : ι → ℝ) :
    Var[fun x => S x ⬝ᵥ w; ν] = ∫ x, (S x ⬝ᵥ w) ^ 2 ∂ν := by
  have hi (i : ι) : Integrable (fun x => S x i * w i) ν :=
    ((hS i).integrable (by norm_num)).mul_const _
  apply variance_of_integral_eq_zero
  · exact (integrable_finsetSum _ (fun i _ => hi i)).aemeasurable
  · simp only [dotProduct, integral_finsetSum _ (fun i _ => hi i), integral_mul_const,
      h0, zero_mul, Finset.sum_const_zero]

/-- The signal law is the same at every coefficient draw. Both variances are
averaged over that draw, with V fixed outside the averages. -/
@[expose] noncomputable def varianceShare (ν : Measure X) (S : X → ι → ℝ)
    (μ : Measure Y) (β : Y → ι → ℝ)
    (H : Matrix ι ι ℝ) (V : Matrix ι (Fin k) ℝ) : ℝ :=
  (∫ ω, Var[fun x => S x ⬝ᵥ (V *ᵥ populationSlope H V (β ω)); ν] ∂μ) /
    (∫ ω, Var[fun x => S x ⬝ᵥ β ω; ν] ∂μ)

/-- Exact bridge from the ratio of expected variances to the Euclidean fit. -/
theorem varianceShare_eq_simpleShare (ν : Measure X) [IsProbabilityMeasure ν]
    (S : X → ι → ℝ) (hS : ∀ i, MemLp (fun x => S x i) 2 ν)
    (h0 : ∀ i, (∫ x, S x i ∂ν) = 0) (μ : Measure Y) (β : Y → ι → ℝ)
    (H : Matrix ι ι ℝ) (hΨ : Hᵀ * H = secondMoment ν S) (hH : IsUnit H)
    (V : Matrix ι (Fin k) ℝ) (hV : Function.Injective V.toEuclideanLin) :
    varianceShare ν S μ β H V = simpleShare μ β H V := by
  unfold varianceShare
  simp_rw [centered_signal_variance ν S hS h0]
  exact (simpleShare_eq_population ν S (integrable_second_products ν S hS) H hΨ hH V hV μ β).symm

/-- Proposition 2 for centered signals and an independent prior. The maximum is
attained over actual fixed full-rank reductions of the original signal vector. -/
theorem varianceShare_maximum (ν : Measure X) [IsProbabilityMeasure ν]
    (S : X → ι → ℝ) (hS : ∀ i, MemLp (fun x => S x i) 2 ν)
    (h0 : ∀ i, (∫ x, S x i ∂ν) = 0)
    (μ : Measure Y) [IsProbabilityMeasure μ] (β : Y → ι → ℝ)
    (hβ : ∀ i, MemLp (fun ω => β ω i) 2 μ)
    (H : Matrix ι ι ℝ) (hΨ : Hᵀ * H = secondMoment ν S) (hH : IsUnit H)
    (htr : 0 < (secondMoment μ β * secondMoment ν S).trace)
    (hk : k ≤ Module.finrank ℝ E) :
    let T := (H * secondMoment μ β * Hᵀ).toEuclideanLin
    let hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (predictive_content_posSemidef μ β (integrable_second_products μ β hβ) H).isHermitian
    (∫ ω, Var[fun x => S x ⬝ᵥ β ω; ν] ∂μ) = (secondMoment μ β * secondMoment ν S).trace ∧
      IsGreatest {r | ∃ V : Matrix ι (Fin k) ℝ, Function.Injective V.toEuclideanLin ∧
        varianceShare ν S μ β H V = r}
        ((∑ i : Fin (Module.finrank ℝ E) with i.val < k, hT.eigenvalues rfl i) /
          LinearMap.trace ℝ E T) := by
  intro T hT
  have ht : (secondMoment μ β * secondMoment ν S).trace = (H * secondMoment μ β * Hᵀ).trace := by
    rw [← hΨ, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  have h2 := integrable_second_products μ β hβ
  constructor
  · simp_rw [centered_signal_variance ν S hS h0,
      signal_energy ν S (integrable_second_products ν S hS) H hΨ, ht]
    simpa only [LinearMap.id_apply, real_inner_self_eq_norm_sq, LinearMap.comp_id,
      trace_euclidean] using expected_transformed_inner μ β h2 H LinearMap.id
  · have hs : {r | ∃ V : Matrix ι (Fin k) ℝ, Function.Injective V.toEuclideanLin ∧
        varianceShare ν S μ β H V = r} = modelShares μ β H k := by
      ext r
      constructor
      · rintro ⟨V, hV, rfl⟩
        exact ⟨V, hV, (varianceShare_eq_simpleShare ν S hS h0 μ β H hΨ hH V hV).symm⟩
      · rintro ⟨V, hV, rfl⟩
        exact ⟨V, hV, varianceShare_eq_simpleShare ν S hS h0 μ β H hΨ hH V hV⟩
    rw [hs]
    exact simpleShare_maximum μ β h2 H hH (htr.trans_eq ht) hk

end ResidualComplexity

