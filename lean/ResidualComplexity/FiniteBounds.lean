module
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

public section

open scoped BigOperators RealInnerProductSpace

namespace ResidualComplexity

/-- A squared Cauchy--Schwarz inequality over a real inner-product space. -/
theorem inner_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : ⟪x, y⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have h := abs_real_inner_le_norm x y
  have hs := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg x) (norm_nonneg y))).2 h
  simpa only [sq_abs, mul_pow] using hs

/-- Redundancy bound for centered random variables represented in a real Hilbert
space. `p` is a projection of `y` in the sense that its covariance with every
predictor agrees with that of `y`; the synthesis bound is the covariance
Rayleigh bound. No covariance inverse or nonsingularity is assumed. -/
theorem covariance_redundancy {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : ι → H) (y p : H) (L : ℝ) (hL : 0 ≤ L)
    (hprojection : ∀ i, ⟪u i, y⟫ = ⟪u i, p⟫)
    (hsynthesis : ∀ w : ι → ℝ,
      ‖∑ i, w i • u i‖ ^ 2 ≤ L * ∑ i, (w i) ^ 2) :
    ∑ i, ⟪u i, y⟫ ^ 2 ≤ L * ‖p‖ ^ 2 := by
  classical
  let c : ι → ℝ := fun i => ⟪u i, y⟫
  let q : ℝ := ∑ i, (c i) ^ 2
  let v : H := ∑ i, c i • u i
  have hq : 0 ≤ q := Finset.sum_nonneg (fun i _ => sq_nonneg (c i))
  have hv : ⟪v, p⟫ = q := by
    simp only [v, q, sum_inner, real_inner_smul_left]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hprojection i]
    simp [c, pow_two]
  have hCS := inner_sq_le v p
  rw [hv] at hCS
  have hcap := hsynthesis c
  have hprod := mul_le_mul_of_nonneg_right hcap (sq_nonneg ‖p‖)
  change ‖v‖ ^ 2 * ‖p‖ ^ 2 ≤ L * q * ‖p‖ ^ 2 at hprod
  by_cases hz : q = 0
  · change q ≤ _
    rw [hz]
    exact mul_nonneg hL (sq_nonneg ‖p‖)
  · have hpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hz)
    have hdivide : q ≤ L * ‖p‖ ^ 2 := by nlinarith
    exact hdivide

end ResidualComplexity
