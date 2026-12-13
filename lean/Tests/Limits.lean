import ResidualComplexity.Corollary
import ResidualComplexity.Timing
import ResidualComplexity.Extensions
import ResidualComplexity.BoundaryChecks

open ResidualComplexity MeasureTheory Filter
open scoped Matrix Matrix.Norms.Elementwise Topology RealInnerProductSpace

example (S : ℕ → Set ℝ) (a : ℕ → ℝ) (h : ∀ n, IsGreatest (S n) (a n)) :
    Tendsto (fun n => sSup (S n)) atTop (𝓝 0) ↔ Tendsto a atTop (𝓝 0) :=
  best_limit_iff S a (Eventually.of_forall h)

example (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ n, 0 < t n) :
    Tendsto (fun n => (1 + t n ^ 2 + (1/2*t n)^2 / t n^2) / (2 * (1 + t n^2)))
      atTop (𝓝 (5/8)) := by
  convert (small_cross_large_projection t (1/2) ht hp).2 using 2
  norm_num

example (q : ℕ → ℝ) (h : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun n => q n + (1 - q n) * ((1:ℝ)^2 / (1 * q n + 1)) / (1+1))
      atTop (𝓝 (1/2)) := by
  convert common_factor_limit q q 0 1 1 (by norm_num) (by norm_num) h h using 2
  norm_num

example {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι ι ℝ)
    (B Y : Matrix ι κ ℝ) (h : A * Y = B)
    (hA : ∀ x, x ⬝ᵥ x ≤ x ⬝ᵥ (A *ᵥ x)) :
    (Bᵀ * Y).trace ≤ (Bᵀ * B).trace := by
  simpa only [mul_one] using (inverse_weighted_trace A B Y 1 zero_lt_one
    (by simpa only [one_mul] using hA) h).2

example {X : Type} [MeasurableSpace X] (μ : Measure X) (β : X → Fin 2 → ℝ) :
    secondMoment μ β = ∫ ω, Matrix.vecMulVec (β ω) (β ω) ∂μ := rfl

example {X : Type} [MeasurableSpace X] (μ : Measure X) (β : X → Fin 2 → ℝ)
    (G : Matrix (Fin 2) (Fin 2) ℝ) :
    modelShares μ β G 1 =
    {r | ∃ V : Matrix (Fin 2) (Fin 1) ℝ, Function.Injective V.toEuclideanLin ∧
      simpleShare μ β G V = r} := rfl

example {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
    (A : ℕ → Ω → Matrix (Fin 2) (Fin 2) ℝ) (v : ℕ → Ω → Fin 2 → ℝ)
    (hG : IsUnit G.det)
    (h : TendstoInMeasure μ (fun n ω => (A n ω, v n ω)) atTop (fun _ => (G, G *ᵥ b))) :
    TendstoInMeasure μ (fun n ω => (A n ω)⁻¹ *ᵥ v n ω) atTop (fun _ => b) :=
  ols_consistency μ G b A v hG h

example (h : ℝ) (h0 : 0 < ‖h‖^2) (h1 : ‖h‖^2 < 1) :
    sSup {r : ℝ | ∃ x : ℝ, ⟪x,h⟫^2 < ‖x‖^2 ∧ r = ⟪x,h⟫^2 / (‖x‖^2 - ⟪x,h⟫^2)}
      = ‖h‖^2 / (1 - ‖h‖^2) := (timing_optimum h h0 h1).csSup_eq

example (B : ℝ) : ¬ AllPortfolioSharpeBound ![0,1] BoundaryChecks.singularCov B :=
  BoundaryChecks.null_direction_arbitrage B

example (S : ℕ → ℕ → ℝ) (κ T : ℕ → ℝ)
    (hs : Summable κ) (ht : Tendsto T atTop (𝓝 (∑' i, κ i)))
    (hp : 0 < ∑' i, κ i) (ha : ∀ i, Tendsto (fun n => S n i) atTop (𝓝 (κ i))) :
    ∃ k : ℕ, ∀ᶠ n in atTop, 1 - (1:ℝ)/100 < (∑ i ∈ Finset.range k, S n i) / T n :=
  finite_rank_capture _ _ _ ha hs ht hp _ (by norm_num)
