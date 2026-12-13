module
public import ResidualComplexity.Projection

public section

open scoped BigOperators Matrix

namespace ResidualComplexity

/-- Exact finite-sample signal/noise algebra behind the residual-return
decomposition. A and B may be instantiated by ridge design matrices. No
distributional or limiting result is assumed or concluded here. -/
theorem ridge_signal_noise_decomposition {ι τ : Type*} [Fintype ι] [Fintype τ]
    (A C : Matrix ι ι ℝ) (B : Matrix ι τ ℝ) (β : ι → ℝ) (η : τ → ℝ) :
    (A *ᵥ β + B *ᵥ η) ⬝ᵥ (C *ᵥ β) =
      β ⬝ᵥ (A.transpose *ᵥ (C *ᵥ β)) + η ⬝ᵥ (B.transpose *ᵥ (C *ᵥ β)) := by
  rw [add_dotProduct]
  congr 1 <;> rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

/-- Additivity of expected investment returns is purely linear; it does
not assert a Sharpe-ratio or utility improvement. -/
theorem hybrid_payoff_linearity {Ω : Type*} (E : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (simple residual payoff : Ω → ℝ) :
    E (fun ω => (simple ω + residual ω) * payoff ω) =
      E (fun ω => simple ω * payoff ω) + E (fun ω => residual ω * payoff ω) := by
  have h : (fun ω => (simple ω + residual ω) * payoff ω) =
      (fun ω => simple ω * payoff ω) + (fun ω => residual ω * payoff ω) := by
    ext ω
    simp [add_mul]
  rw [h, map_add]

end ResidualComplexity
