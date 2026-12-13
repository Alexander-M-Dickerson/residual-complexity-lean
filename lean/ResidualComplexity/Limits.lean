module
public import ResidualComplexity.Population
public import Mathlib.Analysis.SpecificLimits.Basic

public section

open Filter Topology MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Elementwise

namespace ResidualComplexity

/-- A pointwise maximum identifies the supremum even when the domain changes with n. -/
theorem best_limit_iff (S : ℕ → Set ℝ) (top : ℕ → ℝ)
    (h : ∀ᶠ n in atTop, IsGreatest (S n) (top n)) :
    Tendsto (fun n => sSup (S n)) atTop (𝓝 0) ↔ Tendsto top atTop (𝓝 0) := by
  exact tendsto_congr' (h.mono fun _ hn => hn.csSup_eq)

/-- The trace lower bound and the rate condition are only needed eventually. -/
theorem vanishing_share (P K : ℕ → ℕ) (share mass : ℕ → ℝ)
    (cap floor : ℝ) (hc : 0 ≤ cap) (hf : 0 < floor)
    (hr : Tendsto (fun n => (K n : ℝ) / P n) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, 0 < P n ∧ (P n : ℝ) * floor ≤ mass n ∧
      0 ≤ share n ∧ share n ≤ (K n : ℝ) * cap / mass n) :
    Tendsto share atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => ((K n : ℝ) / P n) * (cap / floor)) atTop (𝓝 0) := by
    simpa using hr.mul_const (cap / floor)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (h.mono fun _ hn => hn.2.2.1) ?_
  filter_upwards [h] with n hn
  rw [div_mul_div_comm]
  exact hn.2.2.2.trans (div_le_div_of_nonneg_left
    (mul_nonneg (Nat.cast_nonneg _) hc) (mul_pos (by exact_mod_cast hn.1) hf) hn.2.1)

/-- The heterogeneous bound uses the product of the two actual spectral maxima. -/
theorem predictive_rayleigh {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (G B : Matrix ι ι ℝ) (hB : B.PosSemidef)
    (hΨ : (G * G.transpose).PosSemidef) (w : ι → ℝ) :
    w ⬝ᵥ ((G * B * G.transpose) *ᵥ w) ≤
      largestEigenvalue hB.1 * largestEigenvalue hΨ.1 * ∑ i, (w i)^2 := by
  have b := matrix_rayleigh_bound B hB.1 _ (eigenvalue_le_largest hB.1) (G.transpose *ᵥ w)
  have g := matrix_rayleigh_bound _ hΨ.1 _ (eigenvalue_le_largest hΨ.1) w
  have e (x : ι → ℝ) : w ⬝ᵥ (G *ᵥ x) = (G.transpose *ᵥ w) ⬝ᵥ x := by
    rw [dotProduct_comm (G.transpose *ᵥ w)]
    simpa using Matrix.dotProduct_transpose_mulVec G.transpose w x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e, mul_assoc]
  rw [← Matrix.mulVec_mulVec, e] at g
  apply b.trans
  apply mul_le_mul_of_nonneg_left _ (largestEigenvalue_nonneg hB)
  simpa only [dotProduct, pow_two] using g

local instance {ι : Type*} [Fintype ι] : ContinuousENorm (Matrix ι ι ℝ) :=
  inferInstanceAs (ContinuousENorm (ι → ι → ℝ))

/-- Eq. (2) specifies a second moment. This transport works for any square root factor. -/
theorem isotropic_transport {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
    (μ : Measure X) (β : X → ι → ℝ)
    (h2 : Integrable (fun ω => Matrix.vecMulVec (β ω) (β ω)) μ)
    (G : Matrix ι ι ℝ) (c : ℝ) (prior : secondMoment μ β = c • (1 : Matrix ι ι ℝ)) :
    secondMoment μ (fun ω => G *ᵥ β ω) = c • (G * G.transpose) := by
  rw [secondMoment_linear_image μ β h2, prior, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- Fixed-rank limits use the same positive scaling in numerator and denominator. -/
theorem fixed_rank_limit (k : ℕ) (a : ℕ → ℕ → ℝ) (κ trace : ℕ → ℝ) (total : ℝ)
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (κ i)))
    (ht : Tendsto trace atTop (𝓝 total)) (hp : 0 < total) :
    Tendsto (fun n => (∑ i ∈ Finset.range k, a n i) / trace n)
      atTop (𝓝 ((∑ i ∈ Finset.range k, κ i) / total)) := by
  exact (tendsto_finsetSum _ fun i _ => ha i).div ht hp.ne'

/-- Infinite scaled trace with convergent fixed-index spikes. -/
theorem infinite_bulk_limit (k : ℕ) (a : ℕ → ℕ → ℝ) (κ trace : ℕ → ℝ)
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (κ i)))
    (ht : Tendsto trace atTop atTop) :
    Tendsto (fun n => (∑ i ∈ Finset.range k, a n i) / trace n) atTop (𝓝 0) := by
  exact (tendsto_finsetSum _ fun i _ => ha i).div_atTop ht

/-- If the limiting mass is positive and entirely in summable spikes, for each
tolerance one fixed rank works for all sufficiently large dimensions. -/
theorem finite_rank_capture (a : ℕ → ℕ → ℝ) (κ trace : ℕ → ℝ)
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (κ i)))
    (hs : Summable κ) (ht : Tendsto trace atTop (𝓝 (∑' i, κ i)))
    (hp : 0 < ∑' i, κ i) (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, ∀ᶠ n in atTop, 1 - ε < (∑ i ∈ Finset.range k, a n i) / trace n := by
  have lim : Tendsto (fun k => (∑ i ∈ Finset.range k, κ i) / (∑' i, κ i)) atTop (𝓝 1) := by
    simpa only [div_self hp.ne'] using hs.hasSum.tendsto_sum_nat.div_const (∑' i, κ i)
  obtain ⟨k,hk⟩ := (lim.eventually (lt_mem_nhds (sub_lt_self (1 : ℝ) he))).exists
  exact ⟨k, (fixed_rank_limit k a κ trace _ ha ht hp).eventually (lt_mem_nhds hk)⟩

end ResidualComplexity
