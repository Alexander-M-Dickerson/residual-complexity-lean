module
public import ResidualComplexity.Limits

public section
open Filter Topology
open scoped BigOperators

namespace ResidualComplexity

/-- Sum the normal equations column by column. For a positive floor m on A,
the indirect trace tr(BᵀY), AY=B, is at most tr(BᵀB)/m. -/
theorem inverse_weighted_trace {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B Y : Matrix ι κ ℝ) (m : ℝ) (hm : 0 < m)
    (floor : ∀ x : ι → ℝ, m * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A.mulVec x)) (solve : A * Y = B) :
    0 ≤ (B.transpose * Y).trace ∧ (B.transpose * Y).trace * m ≤ (B.transpose * B).trace := by
  have point (j : κ) : 0 ≤ (B.transpose * Y) j j ∧
      (B.transpose * Y) j j * m ≤ (B.transpose * B) j j := by
    let x := fun i => Y i j
    let y := fun i => B i j
    have eq : A.mulVec x = y := by
      funext i
      exact congrArg (fun C : Matrix ι κ ℝ => C i j) solve
    have h := floor x
    rw [eq, dotProduct_comm x y] at h
    change 0 ≤ y ⬝ᵥ x ∧ (y ⬝ᵥ x) * m ≤ y ⬝ᵥ y
    constructor
    · exact (mul_nonneg hm.le (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))).trans h
    · have hs : 0 ≤ (y ⬝ᵥ y) - 2*m*(y ⬝ᵥ x) + m^2*(x ⬝ᵥ x) := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_nonneg (fun i _ => by nlinarith [sq_nonneg (y i - m*x i)])
      nlinarith [mul_le_mul_of_nonneg_left h hm.le]
  constructor
  · exact Finset.sum_nonneg (fun j _ => (point j).1)
  · simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => (point j).2

/-- A uniform lower spectral bound controls the omitted contribution.
All quantities in the hypotheses are already divided by the dimension. -/
theorem observed_block_limit (direct cross indirect total : ℕ → ℝ) (q ψ m : ℝ)
    (hm : 0 < m) (hp : 0 < ψ)
    (hd : Tendsto direct atTop (𝓝 (q * ψ))) (ht : Tendsto total atTop (𝓝 ψ))
    (hx : Tendsto cross atTop (𝓝 0))
    (hi : ∀ᶠ n in atTop, 0 ≤ indirect n ∧ indirect n * m ≤ cross n) :
    Tendsto (fun n => (direct n + indirect n) / total n) atTop (𝓝 q) := by
  have hs : Tendsto indirect atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hx.div_const m : Tendsto (fun n => cross n / m) atTop (𝓝 0))
      (hi.mono fun _ h => h.1) (hi.mono fun _ h => (le_div_iff₀ hm).mpr h.2)
  simpa [mul_div_cancel_right₀ _ hp.ne'] using! (hd.add hs).div ht hp.ne'

/-- Positive definiteness of one observed-omitted pair with small observed variance t². -/
theorem positive_pair (t ρ x y : ℝ) (ht : 0 < t) (hr : ρ^2 < 1)
    (h : x ≠ 0 ∨ y ≠ 0) :
    0 < t^2 * x^2 + 2 * ρ * t * x * y + y^2 := by
  have f : t^2 * x^2 + 2 * ρ * t * x * y + y^2 =
      (t*x + ρ*y)^2 + (1-ρ^2)*y^2 := by ring
  rw [f]
  by_cases hy : y = 0
  · have hx := h.resolve_right (not_not.mpr hy)
    rw [hy]
    simpa using sq_pos_of_ne_zero (mul_ne_zero ht.ne' hx)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr hr) (sq_pos_of_ne_zero hy))

/-- Repeat groups with variances (t²,1) on each side. Only the first
observed coordinate and last omitted coordinate covary, with covariance ρt.
Unweighted cross mass per coordinate tends to zero while the projection gain persists. -/
theorem small_cross_large_projection (t : ℕ → ℝ) (ρ : ℝ)
    (ht : Tendsto t atTop (𝓝 0)) (hn : ∀ n, 0 < t n) :
    Tendsto (fun n => (ρ*t n)^2 / 4) atTop (𝓝 0) ∧
    Tendsto (fun n => (1 + (t n)^2 + (ρ*t n)^2 / (t n)^2) / (2 * (1 + (t n)^2)))
      atTop (𝓝 ((1 + ρ^2) / 2)) := by
  constructor
  · simpa using (((ht.const_mul ρ).pow 2).div_const 4)
  · have he : ∀ n, (ρ*t n)^2 / (t n)^2 = ρ^2 := by
      intro n
      rw [mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ (hn n).ne')]
    simp_rw [he]
    have hl := (ht.pow 2).const_add (1 : ℝ)
    simpa using! (hl.add_const (ρ^2)).div (hl.const_mul 2) (by norm_num)

/-- In the equal-loading factor example r is the reciprocal observed count,
a the squared loading and d the idiosyncratic variance. -/
theorem common_factor_limit (q r : ℕ → ℝ) (q₀ a d : ℝ) (ha : 0 < a) (hd : 0 ≤ d)
    (hq : Tendsto q atTop (𝓝 q₀)) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => q n + (1 - q n) * (a^2 / (d * r n + a)) / (a + d))
      atTop (𝓝 (q₀ + (1 - q₀) * a / (a + d))) := by
  have hp : a + d ≠ 0 := by linarith
  have ht : Tendsto (fun n => a^2 / (d * r n + a)) atTop (𝓝 a) := by
    have hh : Tendsto (fun n => a^2 / (d * r n + a)) atTop (𝓝 (a^2 / (d*0+a))) :=
      (tendsto_const_nhds (x := a^2)).div ((hr.const_mul d).add_const a) (by simpa using ha.ne')
    rw [mul_zero, zero_add, pow_two, mul_div_cancel_right₀ _ ha.ne'] at hh
    simpa only [pow_two] using hh
  exact hq.add (((hq.const_sub 1).mul ht).div tendsto_const_nhds hp)

/-- The ratio of conditional mean to root second moment is a normalized
mean. The conventional squared Sharpe ratio subtracts the squared mean. -/
theorem normalized_to_sharpe (m v : ℝ) (hv : 0 < v) (hr : m^2 < v) :
    m^2 / (v - m^2) = (m^2 / v) / (1 - m^2 / v) := by
  have h : 1 - m^2 / v = (v - m^2) / v := by rw [sub_div, div_self hv.ne']
  rw [h]
  field_simp

/-- The slope shrinkage that minimizes quadratic prediction risk, for one
sample-standardized regressor. The loss difference is an exact square. -/
theorem slope_loss_difference (b e w : ℝ) (hp : 0 < b + e) :
    b * (1 - w)^2 + e * w^2 - b*e/(b+e) = (b+e)*(w - b/(b+e))^2 ∧
    b*e/(b+e) ≤ b * (1 - w)^2 + e * w^2 := by
  have he : b * (1 - w)^2 + e * w^2 - b*e/(b+e) = (b+e)*(w - b/(b+e))^2 := by
    field_simp
    ring
  refine ⟨he, sub_nonneg.mp ?_⟩
  rw [he]
  exact mul_nonneg hp.le (sq_nonneg _)

end ResidualComplexity
