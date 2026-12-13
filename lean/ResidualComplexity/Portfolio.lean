module
public import ResidualComplexity.Spectral
public import Mathlib.Topology.Algebra.InfiniteSum.Real

public section

open scoped BigOperators RealInnerProductSpace Matrix

namespace ResidualComplexity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- A finite squared Sharpe bound imposed on every portfolio, including zero
variance portfolios. This formulation avoids division by zero and handles
singular covariance matrices without an inverse or pseudoinverse. -/
@[expose] def AllPortfolioSharpeBound (μ : ι → ℝ) (C : Matrix ι ι ℝ) (B : ℝ) : Prop :=
  ∀ w : ι → ℝ, (w ⬝ᵥ μ) ^ 2 ≤ B * (w ⬝ᵥ (C *ᵥ w))

/-- The manuscript's norm-premium bound under a finite uniform squared
Sharpe bound, using the actual largest covariance eigenvalue. -/
theorem premium_norm_bound (μ : ι → ℝ) (C : Matrix ι ι ℝ)
    (hC : C.PosSemidef) (B : ℝ) (hB : 0 ≤ B)
    (hSR : AllPortfolioSharpeBound μ C B) :
    ∑ i, (μ i) ^ 2 ≤ largestEigenvalue hC.1 * B := by
  let q := ∑ i, (μ i) ^ 2
  have hq : 0 ≤ q := Finset.sum_nonneg fun i _ => sq_nonneg (μ i)
  have hSRμ := hSR μ
  have hdot : μ ⬝ᵥ μ = q := by simp [dotProduct, q, pow_two]
  rw [hdot] at hSRμ
  have hr := matrix_rayleigh_bound C hC.1 _ (eigenvalue_le_largest _) μ
  have hprod := mul_le_mul_of_nonneg_left hr hB
  change B * (μ ⬝ᵥ (C *ᵥ μ)) ≤ B * (largestEigenvalue hC.1 * q) at hprod
  change q ≤ _
  by_cases hz : q = 0
  · rw [hz]
    exact mul_nonneg (largestEigenvalue_nonneg hC) hB
  · have hp : 0 < q := lt_of_le_of_ne hq (Ne.symm hz)
    nlinarith

omit [DecidableEq ι] [Nonempty ι] in
/-- A covariance-null portfolio cannot earn a nonzero mean under a finite
uniform squared Sharpe bound. This is the singular/arbitrage edge case. -/
theorem zero_variance_zero_mean (μ : ι → ℝ) (C : Matrix ι ι ℝ) (B : ℝ)
    (hSR : AllPortfolioSharpeBound μ C B) (w : ι → ℝ)
    (hz : w ⬝ᵥ (C *ᵥ w) = 0) : w ⬝ᵥ μ = 0 := by
  have h := hSR w
  rw [hz, mul_zero] at h
  nlinarith [sq_nonneg (w ⬝ᵥ μ)]

/-- Quantitative count/spike consequence: if a set of assets has absolute
premia at least ε, its size times ε² is bounded by spectral cap times SR². -/
theorem premium_count_bound (μ : ι → ℝ) (C : Matrix ι ι ℝ)
    (hC : C.PosSemidef) (B ε : ℝ) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hSR : AllPortfolioSharpeBound μ C B)
    (s : Finset ι) (hs : ∀ i ∈ s, ε ≤ |μ i|) :
    (s.card : ℝ) * ε ^ 2 ≤ largestEigenvalue hC.1 * B := by
  calc
    (s.card : ℝ) * ε ^ 2 = ∑ _i ∈ s, ε ^ 2 := by simp
    _ ≤ ∑ i ∈ s, (μ i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have h := (sq_le_sq₀ hε (abs_nonneg (μ i))).2 (hs i hi)
      simpa using h
    _ ≤ ∑ i, (μ i) ^ 2 := Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg (μ i))
    _ ≤ _ := premium_norm_bound μ C hC B hB hSR

/-- Uniform bounded partial sums of squared premia imply square summability
for a single nested infinite sequence of assets. -/
theorem square_summable_of_uniform_bound (μ : ℕ → ℝ) (C : ℝ)
    (h : ∀ n, ∑ i ∈ Finset.range n, (μ i) ^ 2 ≤ C) :
    Summable (fun i => (μ i) ^ 2) := by
  exact summable_of_sum_range_le (fun i => sq_nonneg (μ i)) h

end ResidualComplexity
