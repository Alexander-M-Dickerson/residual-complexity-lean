module
public import ResidualComplexity.Ridge
public import ResidualComplexity.Population
public import Mathlib.Topology.Instances.Matrix

public section
open MeasureTheory Filter
open scoped Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

namespace ResidualComplexity

/-- A continuous function preserves convergence in probability to a constant.
Continuity is required only at the limiting point. -/
theorem score_mapping {Ω A B : Type*} [MeasurableSpace Ω] [PseudoMetricSpace A]
    [PseudoMetricSpace B] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → A) (a : A) (f : A → B) (hf : ContinuousAt f a)
    (h : TendstoInMeasure μ X atTop (fun _ => a)) :
    TendstoInMeasure μ (fun n ω => f (X n ω)) atTop (fun _ => f a) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at *
  intro ε hε
  obtain ⟨δ,hd,hfd⟩ := Metric.continuousAt_iff.mp hf ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h δ hd)
    (fun _ => measureReal_nonneg) ?_
  intro n
  refine measureReal_mono ?_
  intro ω hw
  exact le_of_not_gt fun ht => (not_lt_of_ge hw) (hfd ht)

/-- Fixed-dimensional OLS including an intercept coordinate. A vanishing
penalty can be included in the sample Gram matrix. The input is a joint
law of large numbers for Gram and response moments. -/
theorem ols_consistency {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : Matrix ι ι ℝ) (b : ι → ℝ)
    (A : ℕ → Ω → Matrix ι ι ℝ) (v : ℕ → Ω → ι → ℝ) (hG : IsUnit G.det)
    (h : TendstoInMeasure μ (fun n ω => (A n ω, v n ω)) atTop (fun _ => (G, G *ᵥ b))) :
    TendstoInMeasure μ (fun n ω => (A n ω)⁻¹ *ᵥ v n ω) atTop (fun _ => b) := by
  have hi : ContinuousAt Inv.inv G :=
    continuousAt_matrix_inv G (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hG.ne_zero)
  let f : Matrix ι ι ℝ × (ι → ℝ) → ι → ℝ := fun p => p.1⁻¹ *ᵥ p.2
  have hf : ContinuousAt f (G, G *ᵥ b) := by
    have hu : ContinuousAt (fun p : Matrix ι ι ℝ × (ι → ℝ) => p.1⁻¹)
        (G,G *ᵥ b) := hi.comp continuousAt_fst
    exact (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp (hu.prodMk_nhds continuousAt_snd)
  have res := score_mapping μ _ _ f hf h
  have he : f (G, G *ᵥ b) = b := by
    simp only [f, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hG, Matrix.one_mulVec]
  rw [he] at res
  exact res

/-- For standardized payoffs, x is the position times conditional RMS and h
the conditional mean divided by conditional RMS. Optimize over all L² exposures
with positive unconditional variance. The share in the objective is squared Sharpe. -/
theorem timing_optimum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h : H) (h0 : 0 < ‖h‖ ^ 2) (h1 : ‖h‖ ^ 2 < 1) :
    IsGreatest {r : ℝ | ∃ x : H, ⟪x,h⟫^2 < ‖x‖^2 ∧
      r = ⟪x,h⟫^2 / (‖x‖^2 - ⟪x,h⟫^2)} (‖h‖^2 / (1 - ‖h‖^2)) := by
  constructor
  · refine ⟨h, ?_, ?_⟩
    · rw [real_inner_self_eq_norm_sq]
      nlinarith
    · rw [real_inner_self_eq_norm_sq]
      have hs : 0 < ‖h‖^2 - (‖h‖^2)^2 := by nlinarith
      apply (div_eq_div_iff (by linarith) hs.ne').mpr
      ring
  · rintro r ⟨x,hx,rfl⟩
    apply (div_le_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr h1)).mpr
    nlinarith [inner_sq_le x h]

/-- Fixed lag weights and stationary marginal means. -/
theorem lag_payoff {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (x : ι → Ω → ℝ) (y : Ω → ℝ) (w c : ι → ℝ) (m : ℝ)
    (hi : ∀ i, Integrable (fun ω => x i ω * y ω) μ)
    (hc : ∀ i, (∫ ω, x i ω * y ω ∂μ) - m^2 = c i) :
    (∫ ω, (∑ i, w i * x i ω) * y ω ∂μ) = m^2 * ∑ i, w i + ∑ i, w i * c i := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _), Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, ← hc i]
  ring

end ResidualComplexity
