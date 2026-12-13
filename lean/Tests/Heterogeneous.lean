import ResidualComplexity.Heterogeneous

open MeasureTheory Filter Topology ResidualComplexity
open scoped Matrix Matrix.Norms.Elementwise

section

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace X]
    (μ : Measure X) (β : X → ι → ℝ) (hβ : ∀ i, MemLp (fun ω => β ω i) 2 μ)
    (H : Matrix ι ι ℝ) (hH : IsUnit H) (hB : (secondMoment μ β).PosSemidef)
    (hΨ : (H * Hᵀ).PosSemidef) (htr : 0 < (H * secondMoment μ β * Hᵀ).trace)
    (k : ℕ) (hk : k ≤ Module.finrank ℝ (EuclideanSpace ℝ ι))

include hH hβ hk htr in
example : sSup (modelShares μ β H k) ≤
    k * (largestEigenvalue hB.1 * largestEigenvalue hΨ.1) /
      (H * secondMoment μ β * Hᵀ).trace :=
  (heterogeneous_bounds μ β hβ H hH hB hΨ htr k hk).2

include hH hβ hk htr in
example {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y → ι → ℝ) (hS : ∀ i, MemLp (fun y => S y i) 2 ν)
    (h0 : ∀ i, (∫ y, S y i ∂ν) = 0) (hroot : Hᵀ * H = secondMoment ν S)
    (V : Matrix ι (Fin k) ℝ) (hV : Function.Injective V.toEuclideanLin) :
    varianceShare ν S μ β H V ≤ k * (largestEigenvalue hB.1 * largestEigenvalue hΨ.1) /
      (H * secondMoment μ β * Hᵀ).trace :=
  heterogeneous_model_bound ν S hS h0 μ β hβ H hroot hH hB hΨ htr k hk V hV

include hH hβ hk in
example {ε m : ℝ} (he : 0 < ε) (hm : 0 < m)
    (ht : m ≤ (H * secondMoment μ β * Hᵀ).trace) (hs : ε ≤ sSup (modelShares μ β H k)) :
    ε * m ≤ k * (largestEigenvalue hB.1 * largestEigenvalue hΨ.1) :=
  heterogeneous_necessary μ β hβ H hH hB hΨ k hk he hm ht hs

include hH hβ hk htr hB in
example (D : Matrix ι ι ℝ) (hD : D.IsHermitian)
    (hshape : secondMoment μ β = (Fintype.card ι : ℝ)⁻¹ • D)
    {d L ε : ℝ} (hd : ∀ i, hD.eigenvalues i ≤ d)
    (hL : largestEigenvalue hΨ.1 ≤ L) (he : 0 < ε) (hs : ε ≤ sSup (modelShares μ β H k)) :
    (H * secondMoment μ β * Hᵀ).trace ≤ ((k : ℝ) / Fintype.card ι) * (d * L / ε) := by
  have hd' := coefficient_cap_of_shape _ D hB hD hshape d hd
  exact heterogeneous_trace_rate μ β hβ H hH hB hΨ htr k hk hd' hL he hs

include hH hβ hk htr in
example (hΩ : (H * secondMoment μ β * Hᵀ).PosSemidef) :
    sSup (modelShares μ β H k) ≤ k * largestEigenvalue hΩ.1 /
      (H * secondMoment μ β * Hᵀ).trace ∧
      largestEigenvalue hΩ.1 ≤ largestEigenvalue hB.1 * largestEigenvalue hΨ.1 :=
  ⟨heterogeneous_content_bound μ β hβ H hH hΩ htr k hk,
    heterogeneous_eigenvalue H _ hB hΨ hΩ⟩

end

example {X : Type*} [MeasurableSpace X] (P K : ℕ → ℕ) [∀ n, NeZero (P n)]
    (μ : ℕ → Measure X) (β : ∀ n, X → Fin (P n) → ℝ)
    (H : ∀ n, Matrix (Fin (P n)) (Fin (P n)) ℝ)
    (d L m : ℝ) (hm : 0 < m)
    (hr : Tendsto (fun n => (K n : ℝ) / P n) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, K n ≤ P n ∧ (∀ i, MemLp (fun ω => β n ω i) 2 (μ n)) ∧
      IsUnit (H n) ∧ m ≤ (H n * secondMoment (μ n) (β n) * (H n)ᵀ).trace ∧
      (∃ hB : (secondMoment (μ n) (β n)).PosSemidef,
        largestEigenvalue hB.1 ≤ d / P n) ∧
      (∃ hΨ : (H n * (H n)ᵀ).PosSemidef, largestEigenvalue hΨ.1 ≤ L)) :
    Tendsto (fun n => sSup (modelShares (μ n) (β n) (H n) (K n))) atTop (𝓝 0) :=
  heterogeneous_limit P K μ β H d L m hm hr h

