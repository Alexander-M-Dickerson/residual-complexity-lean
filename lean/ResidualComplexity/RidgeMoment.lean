module

public import ResidualComplexity.Ridge

public section

open Matrix MeasureTheory Filter
open scoped Matrix Topology

namespace ResidualComplexity

/-- Coefficient products with their isotropic means removed. -/
@[expose] noncomputable def centeredProduct {P : ℕ} (s : ℝ) (β : Fin P → ℝ)
    (i : Fin P × Fin P) : ℝ :=
  β i.1 * β i.2 - if i.1 = i.2 then s else 0

/-- The two possible matched pairs in a fourth moment of centered, independent
coordinates. On the diagonal put the variance of the squared coordinate in d
and zero in e. Off the diagonal d and e both equal the squared second moment. -/
@[expose] noncomputable def pairedMoments {P : ℕ}
    (d e : Fin P × Fin P → ℝ) :
    Matrix (Fin P × Fin P) (Fin P × Fin P) ℝ :=
  Matrix.of fun i j => (if j = i then d i else 0) + (if j = i.swap then e i else 0)

/-- A quadratic form as one linear form in centered coefficient products. -/
theorem centered_quadratic_form {P : ℕ} (s : ℝ) (β : Fin P → ℝ)
    (M : Matrix (Fin P) (Fin P) ℝ) :
    β ⬝ᵥ (M *ᵥ β) - s * M.trace =
      centeredProduct s β ⬝ᵥ (fun i => M i.1 i.2) := by
  simp only [dotProduct, mulVec, trace, diag_apply, centeredProduct, Fintype.sum_prod_type,
    sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, ite_mul, zero_mul, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Variance bound for a general matrix, with no symmetry requirement on M. -/
theorem paired_variance_bound {P : ℕ} (d e : Fin P × Fin P → ℝ) (r : ℝ)
    (hd : ∀ i, d i ≤ r) (he : ∀ i, 0 ≤ e i ∧ e i ≤ r)
    (m : Fin P × Fin P → ℝ) :
    m ⬝ᵥ (pairedMoments d e *ᵥ m) ≤ 2 * r * ∑ i, m i ^ 2 := by
  have hact (i : Fin P × Fin P) :
      (pairedMoments d e *ᵥ m) i = d i * m i + e i * m i.swap := by
    simp [pairedMoments, mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
  have hswap : ∑ i : Fin P × Fin P, m i.swap ^ 2 = ∑ i, m i ^ 2 :=
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun _ => rfl)
  calc
    _ ≤ ∑ i : Fin P × Fin P, (r * m i ^ 2 + r * (m i ^ 2 + m i.swap ^ 2) / 2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [hact]
      have h1 := mul_le_mul_of_nonneg_right (hd i) (sq_nonneg (m i))
      have h2 := mul_le_mul_of_nonneg_right (he i).2
        (add_nonneg (sq_nonneg (m i)) (sq_nonneg (m i.swap)))
      have h3 := mul_nonneg (he i).1 (sq_nonneg (m i - m i.swap))
      linarith only [h1, h2, h3]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_add_distrib, hswap]
      ring

/-- The ridge filter A(zI+A)⁻¹ contracts every column, including at singular A. -/
theorem ridge_filter_contraction {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℝ)
    {z : ℝ} (hz : 0 < z) (y : Fin P → ℝ) :
    let w := (ridgeGram X * (z • (1 : Matrix (Fin P) (Fin P) ℝ) + ridgeGram X)⁻¹) *ᵥ y
    w ⬝ᵥ w ≤ y ⬝ᵥ y := by
  let M := z • (1 : Matrix (Fin P) (Fin P) ℝ) + ridgeGram X
  let v := M⁻¹ *ᵥ y
  let w := ridgeGram X *ᵥ v
  have hM : IsUnit M.det := M.isUnit_iff_isUnit_det.mp (ridge_posDef X hz).isUnit
  have hv : z • v + w = y := by
    have h : M *ᵥ v = y := by
      unfold v
      rw [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]
    simpa only [M, add_mulVec, smul_mulVec, one_mulVec, w] using h
  have hpos : 0 ≤ v ⬝ᵥ w := by
    simp only [w, ridgeGram, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec,
      dotProduct_transpose_mulVec]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      mul_self_nonneg ((X *ᵥ v) i))
  have hnorm : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hcmp : w ⬝ᵥ w ≤ (z • v + w) ⬝ᵥ (z • v + w) := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm w v]
    linarith only [mul_nonneg hz.le hpos, mul_nonneg (sq_nonneg z) hnorm]
  rw [hv] at hcmp
  dsimp only
  rw [← mulVec_mulVec]
  exact hcmp

/-- The squared entries of the ordered ridge matrix sum to at most P L². -/
theorem ridge_matrix_energy {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℝ)
    {z L : ℝ} (hz : 0 < z) (Ψ : Matrix (Fin P) (Fin P) ℝ)
    (hΨ : ∀ v, (Ψ *ᵥ v) ⬝ᵥ (Ψ *ᵥ v) ≤ L ^ 2 * (v ⬝ᵥ v)) :
    let M := ridgeGram X * (z • (1 : Matrix (Fin P) (Fin P) ℝ) + ridgeGram X)⁻¹ * Ψ
    ∑ i : Fin P × Fin P, M i.1 i.2 ^ 2 ≤ P * L ^ 2 := by
  intro M
  have hcol (j : Fin P) : ∑ i, M i j ^ 2 ≤ L ^ 2 := by
    let y : Fin P → ℝ := Pi.single j (1 : ℝ)
    have h := (ridge_filter_contraction X hz (Ψ *ᵥ y)).trans (hΨ y)
    rw [mulVec_mulVec] at h
    change (M *ᵥ y) ⬝ᵥ (M *ᵥ y) ≤ L ^ 2 * (y ⬝ᵥ y) at h
    simp only [y, mulVec_single_one, single_dotProduct, Pi.single_eq_same, mul_one] at h
    simpa only [dotProduct, col_apply, sq] using h
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact (Finset.sum_le_sum (fun j _ => hcol j)).trans (by simp)

/-- Concentration around the trace at one realized design, from explicit fourth
moments of the coefficients. This proof treats a nonsymmetric product directly. -/
theorem ridge_signal_variance {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℝ) (β : Θ → Fin P → ℝ)
    (Ψ : Matrix (Fin P) (Fin P) ℝ) {z b L K : ℝ}
    (hz : 0 < z) (hK : 0 ≤ K) (hP : 0 < P)
    (hΨ : ∀ v, (Ψ *ᵥ v) ⬝ᵥ (Ψ *ᵥ v) ≤ L ^ 2 * (v ⬝ᵥ v))
    (d e : Fin P × Fin P → ℝ) (hd : ∀ i, d i ≤ K / (P : ℝ) ^ 2)
    (he : ∀ i, 0 ≤ e i ∧ e i ≤ K / (P : ℝ) ^ 2)
    (hf : ∀ i j, Integrable (fun t => centeredProduct (b / P) (β t) i *
      centeredProduct (b / P) (β t) j) ν)
    (h4 : ∀ i j, (∫ t, centeredProduct (b / P) (β t) i *
      centeredProduct (b / P) (β t) j ∂ν) = pairedMoments d e i j) :
    (∫ t, (ridgeSignal X z Ψ (β t) - b * ridgeTrace X z Ψ) ^ 2 ∂ν) ≤
      2 * K * L ^ 2 / P := by
  let M := ridgeGram X * (z • (1 : Matrix (Fin P) (Fin P) ℝ) + ridgeGram X)⁻¹ * Ψ
  let m : Fin P × Fin P → ℝ := fun i => M i.1 i.2
  let Q := fun t => centeredProduct (b / P) (β t)
  have heq : ∀ t, ridgeSignal X z Ψ (β t) - b * ridgeTrace X z Ψ = Q t ⬝ᵥ m := by
    intro t
    unfold ridgeSignal ridgeTrace
    rw [← mul_assoc b, ← div_eq_mul_inv]
    exact centered_quadratic_form _ _ _
  simp_rw [heq]
  rw [show (fun t => (Q t ⬝ᵥ m) ^ 2) = (fun t => (Q t ⬝ᵥ m) * (Q t ⬝ᵥ m)) by
    funext t; exact sq _, mixed_linear_moment ν Q Q _ hf h4 m m]
  refine (paired_variance_bound d e _ hd he m).trans ?_
  refine (mul_le_mul_of_nonneg_left (ridge_matrix_energy X hz Ψ hΨ) (by positivity)).trans ?_
  have hp : 0 < (P : ℝ) := by positivity
  apply le_of_eq
  field_simp

/-- Multiplying a score by a deterministic sequence tending to a constant. -/
theorem score_rescale_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {U : ℕ → Ω → ℝ} {a b : ℝ} {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 b))
    (hU : TendstoInMeasure μ U atTop (fun _ => a)) :
    TendstoInMeasure μ (fun n ω => c n * U n ω) atTop (fun _ => b * a) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at *
  intro ε hε
  have hm : ContinuousAt (fun p : ℝ × ℝ => p.1 * p.2) (b,a) := by fun_prop
  obtain ⟨δ, hd, hδ⟩ := Metric.continuousAt_iff.mp hm ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hU δ hd) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [Metric.tendsto_nhds.mp hc δ hd] with n hn
  refine measureReal_mono ?_
  intro ω hω
  change ε ≤ dist (c n * U n ω) (b * a) at hω
  change δ ≤ dist (U n ω) a
  by_contra! h
  exact hω.not_gt (hδ (x := (c n, U n ω)) (by rw [Prod.dist_eq]; exact max_lt hn h))

/-- Mean-square control of the centered quadratic term on the product experiment
implies convergence in probability around the normalized trace. -/
theorem ridge_quadratic_concentration {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (μ : Measure Ω) (ν : Measure Θ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T P : ℕ → ℕ) (X : ∀ n, Ω → Matrix (Fin (T n)) (Fin (P n)) ℝ)
    (β : ∀ n, Θ → Fin (P n) → ℝ) (Ψ : ∀ n, Matrix (Fin (P n)) (Fin (P n)) ℝ)
    (b : ℕ → ℝ) {z L K : ℝ} (hz : 0 < z) (hK : 0 ≤ K)
    (hP : ∀ n, 0 < P n) (hp : Tendsto P atTop atTop)
    (hΨ : ∀ n v, (Ψ n *ᵥ v) ⬝ᵥ (Ψ n *ᵥ v) ≤ L ^ 2 * (v ⬝ᵥ v))
    (d e : ∀ n, Fin (P n) × Fin (P n) → ℝ)
    (hd : ∀ n i, d n i ≤ K / (P n : ℝ) ^ 2)
    (he : ∀ n i, 0 ≤ e n i ∧ e n i ≤ K / (P n : ℝ) ^ 2)
    (hf : ∀ n i j, Integrable (fun t => centeredProduct (b n / P n) (β n t) i *
      centeredProduct (b n / P n) (β n t) j) ν)
    (h4 : ∀ n i j, (∫ t, centeredProduct (b n / P n) (β n t) i *
      centeredProduct (b n / P n) (β n t) j ∂ν) = pairedMoments (d n) (e n) i j)
    (hi : ∀ n, Integrable (fun p : Ω × Θ => (ridgeSignal (X n p.1) z (Ψ n) (β n p.2) -
      b n * ridgeTrace (X n p.1) z (Ψ n)) ^ 2) (μ.prod ν)) :
    TendstoInMeasure (μ.prod ν) (fun n p =>
      ridgeSignal (X n p.1) z (Ψ n) (β n p.2) - b n * ridgeTrace (X n p.1) z (Ψ n))
      atTop (fun _ => 0) := by
  apply score_tendsto_zero _ _ (fun n => 2 * K * L ^ 2 / (P n : ℝ)) hi
  · intro n
    rw [integral_prod _ (hi n)]
    refine le_trans (integral_mono (hi n).integral_prod_left
      (integrable_const (2 * K * L ^ 2 / (P n : ℝ))) ?_) (by simp)
    intro ω
    exact ridge_signal_variance ν (X n ω) (β n) (Ψ n) hz hK (hP n) (hΨ n)
      (d n) (e n) (hd n) (he n) (hf n) (h4 n)
  · exact ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hp).const_div_atTop _

/-- The complex timing score from a normalized trace limit. The assumptions
separate the design, the prior, and square integrability. No convergence of
a random quadratic form or a stochastic cross term is assumed. -/
theorem ridge_return_of_trace {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (μ : Measure Ω) (ν : Measure Θ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T P : ℕ → ℕ) (X : ∀ n, Ω → Matrix (Fin (T n)) (Fin (P n)) ℝ)
    (η : ∀ n, Ω → Fin (T n) → ℝ) (β : ∀ n, Θ → Fin (P n) → ℝ)
    (Ψ : ∀ n, Matrix (Fin (P n)) (Fin (P n)) ℝ) (b : ℕ → ℝ)
    {z L B C : ℝ} (hz : 0 < z) (hP : Tendsto P atTop atTop)
    (hb : ∀ n, 0 ≤ b n ∧ b n ≤ B)
    (hΨ : ∀ n v, (Ψ n *ᵥ v) ⬝ᵥ (Ψ n *ᵥ v) ≤ L ^ 2 * (v ⬝ᵥ v))
    (hf : ∀ n i j, Integrable (fun t => β n t i * β n t j) ν)
    (hβ : ∀ n i j, (∫ t, β n t i * β n t j ∂ν) =
      ((b n / (P n : ℝ)) • (1 : Matrix (Fin (P n)) (Fin (P n)) ℝ)) i j)
    (hη : ∀ n, Integrable (fun ω => (T n : ℝ)⁻¹ * (η n ω ⬝ᵥ η n ω)) μ)
    (hC : ∀ n, (∫ ω, (T n : ℝ)⁻¹ * (η n ω ⬝ᵥ η n ω) ∂μ) ≤ C)
    (hi : ∀ n, Integrable
      (fun p : Ω × Θ => (ridgeCross (X n p.1) z (Ψ n) (β n p.2) (η n p.1)) ^ 2)
      (μ.prod ν))
    (hpos : ∀ n, 0 < P n) (hSym : ∀ n, (Ψ n)ᵀ = Ψ n)
    {K : ℝ} (hK : 0 ≤ K)
    (d e : ∀ n, Fin (P n) × Fin (P n) → ℝ)
    (hd : ∀ n i, d n i ≤ K / (P n : ℝ) ^ 2)
    (he : ∀ n i, 0 ≤ e n i ∧ e n i ≤ K / (P n : ℝ) ^ 2)
    (hf4 : ∀ n i j, Integrable (fun t => centeredProduct (b n / P n) (β n t) i *
      centeredProduct (b n / P n) (β n t) j) ν)
    (h4 : ∀ n i j, (∫ t, centeredProduct (b n / P n) (β n t) i *
      centeredProduct (b n / P n) (β n t) j ∂ν) = pairedMoments (d n) (e n) i j)
    (hi4 : ∀ n, Integrable (fun p : Ω × Θ => (ridgeSignal (X n p.1) z (Ψ n) (β n p.2) -
      b n * ridgeTrace (X n p.1) z (Ψ n)) ^ 2) (μ.prod ν))
    {bStar νStar : ℝ} (hbStar : Tendsto b atTop (𝓝 bStar))
    (htrace : TendstoInMeasure (μ.prod ν)
      (fun n p => ridgeTrace (X n p.1) z (Ψ n)) atTop (fun _ => νStar)) :
    TendstoInMeasure (μ.prod ν) (fun n p =>
      ridgeFit (X n p.1) z ((X n p.1) *ᵥ (β n p.2) + η n p.1) ⬝ᵥ (Ψ n *ᵥ β n p.2))
      atTop (fun _ => bStar * νStar) := by
  have hcross := ridge_cross_vanishes μ ν T P X η β Ψ b hz hP hb hΨ hf hβ hη hC hi
  have hquad := ridge_quadratic_concentration μ ν T P X β Ψ b hz hK hpos hP hΨ
    d e hd he hf4 h4 hi4
  have h := score_add_limit (μ.prod ν)
    (score_add_limit (μ.prod ν) hquad (score_rescale_limit (μ.prod ν) hbStar htrace)) hcross
  simp only [sub_add_cancel, zero_add, add_zero] at h
  simp_rw [ridge_score_split _ _ _ (hSym _)]
  exact h

end ResidualComplexity
