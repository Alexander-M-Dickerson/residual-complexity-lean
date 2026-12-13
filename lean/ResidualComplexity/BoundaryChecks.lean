module
public import ResidualComplexity.Portfolio
public import ResidualComplexity.Population
public import Mathlib.Algebra.Order.Star.Real

public section

open scoped BigOperators Matrix

namespace ResidualComplexity.BoundaryChecks

/-- A deliberately singular covariance with one riskless direction. -/
def singularCov : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]

theorem singularCov_psd : singularCov.PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num

/-- Singularity by itself is harmless when the null direction has zero mean. -/
theorem singular_finite_sharpe : AllPortfolioSharpeBound ![1, 0] singularCov 1 := by
  intro w
  simp [singularCov, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal, pow_two]

/-- The actual premium theorem applies to this singular covariance. -/
theorem singular_premium_bound :
    1 ≤ largestEigenvalue singularCov_psd.1 := by
  have h := premium_norm_bound ![1, 0] singularCov singularCov_psd 1 (by norm_num)
    singular_finite_sharpe
  simpa [Fin.sum_univ_two] using h

/-- A nonzero premium in the null direction rules out every finite SR bound. -/
theorem null_direction_arbitrage (B : ℝ) :
    ¬ AllPortfolioSharpeBound ![0, 1] singularCov B := by
  intro h
  have hz : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ (singularCov *ᵥ ![0, 1]) = 0 := by
    simp [singularCov, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
  have hzero := zero_variance_zero_mean ![0, 1] singularCov B h ![0, 1] hz
  norm_num [dotProduct, Fin.sum_univ_two] at hzero

end ResidualComplexity.BoundaryChecks
