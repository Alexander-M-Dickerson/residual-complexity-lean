module

public import ResidualComplexity.RidgeMoment

public section

open Matrix MeasureTheory Filter
open scoped Matrix Topology

namespace ResidualComplexity

/-- Completing the square gives simultaneous lower bounds on a ridge filter
and its complement in one direction. The test scalar t is free. -/
theorem ridge_direction_bounds {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℝ)
    {z : ℝ} (hz : 0 < z) (y : Fin P → ℝ) (t : ℝ) :
    let A := ridgeGram X
    let D := (z • (1 : Matrix (Fin P) (Fin P) ℝ) + A)⁻¹
    let r := y ⬝ᵥ ((A * D) *ᵥ y)
    let q := y ⬝ᵥ (A *ᵥ y)
    2*t*q - t^2*(z*q + y ⬝ᵥ ((A * A) *ᵥ y)) ≤ r ∧
    z*(2*t*(y ⬝ᵥ y) - t^2*(z*(y ⬝ᵥ y) + q)) ≤ (y ⬝ᵥ y) - r := by
  intro A D r q
  let M := z • (1 : Matrix (Fin P) (Fin P) ℝ) + A
  let w := D *ᵥ y
  let v := w - t • y
  have hM : IsUnit M.det := M.isUnit_iff_isUnit_det.mp (ridge_posDef X hz).isUnit
  have hw : z • w + A *ᵥ w = y := by
    have h : M *ᵥ w = y := by
      change M *ᵥ (M⁻¹ *ᵥ y) = y
      rw [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]
    simpa only [M, add_mulVec, smul_mulVec, one_mulVec] using h
  have hA : Aᵀ = A := by simp [A, ridgeGram]
  have hsym (x b : Fin P → ℝ) : x ⬝ᵥ (A *ᵥ b) = b ⬝ᵥ (A *ᵥ x) := by
    simpa only [hA] using dotProduct_transpose_mulVec A x b
  have hv : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by
    simp only [A, ridgeGram, smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← mulVec_mulVec, dotProduct_transpose_mulVec]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      mul_self_nonneg ((X *ᵥ v) i))
  have hn (x : Fin P → ℝ) : 0 ≤ x ⬝ᵥ x :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hgap : y ⬝ᵥ y = z * (y ⬝ᵥ w) + r := by
    have he := congrArg (dotProduct y) hw
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at he
    simpa only [r, ← mulVec_mulVec, w] using he.symm
  have he : y - t • (z • y + A *ᵥ y) = z • v + A *ᵥ v := by
    unfold v
    rw [mulVec_sub, mulVec_smul, smul_sub, smul_add, smul_comm z t, sub_add_sub_comm,
      hw]
  have h1 : 0 ≤ (y - t • (z • y + A *ᵥ y)) ⬝ᵥ (A *ᵥ v) := by
    rw [he, add_dotProduct, smul_dotProduct, smul_eq_mul]
    exact add_nonneg (mul_nonneg hz.le hv) (hn _)
  have h2 : 0 ≤ (y - t • (z • y + A *ᵥ y)) ⬝ᵥ v := by
    rw [he, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (A *ᵥ v)]
    exact add_nonneg (mul_nonneg hz.le (hn _)) hv
  have hy := congrArg (dotProduct (A *ᵥ y)) hw
  have hyy := congrArg (dotProduct y) hw
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm (A *ᵥ y) w,
    dotProduct_comm (A *ᵥ y) y, hsym w y] at hy hyy
  simp only [v, sub_dotProduct, dotProduct_sub, add_dotProduct, smul_dotProduct,
    dotProduct_smul, mulVec_sub, mulVec_smul, smul_eq_mul, dotProduct_comm (A *ᵥ y) w,
    dotProduct_comm (A *ᵥ y) y, hsym w y] at h1 h2
  have heq : y ⬝ᵥ ((A * A) *ᵥ y) = (A *ᵥ y) ⬝ᵥ (A *ᵥ y) := by
    rw [← mulVec_mulVec, hsym]
  rw [heq]
  change _ ≤ y ⬝ᵥ ((A * D) *ᵥ y) ∧ _
  rw [← mulVec_mulVec]
  change 2*t*(y ⬝ᵥ (A *ᵥ y)) - _ ≤ y ⬝ᵥ (A *ᵥ w) ∧ _
  unfold q
  constructor
  · linarith only [h1, congrArg (fun a : ℝ => t * a) hy]
  · linarith only [hgap, mul_nonneg hz.le h2, congrArg (fun a : ℝ => z*t*a) hyy]

/-- Trace bounds with Ψ represented as U Uᵀ. Columns of U need not be independent. -/
theorem ridge_trace_bounds {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℝ)
    {z : ℝ} (hz : 0 < z) (U : Matrix (Fin P) (Fin P) ℝ) (t : ℝ) :
    let A := ridgeGram X
    let Ψ := U * Uᵀ
    let x := (P : ℝ)⁻¹ * (A * Ψ).trace
    let y := (P : ℝ)⁻¹ * (A * A * Ψ).trace
    let p := (P : ℝ)⁻¹ * Ψ.trace
    2*t*x - t^2*(z*x + y) ≤ ridgeTrace X z Ψ ∧
    z*(2*t*p - t^2*(z*p + x)) ≤ p - ridgeTrace X z Ψ := by
  intro A Ψ x y p
  let D := (z • (1 : Matrix (Fin P) (Fin P) ℝ) + A)⁻¹
  have htr (B : Matrix (Fin P) (Fin P) ℝ) :
      (B * Ψ).trace = ∑ i, U.col i ⬝ᵥ (B *ᵥ U.col i) := by
    unfold Ψ
    rw [trace_mul_cycle']
    rfl
  have htr0 : Ψ.trace = ∑ i, U.col i ⬝ᵥ U.col i := by simpa using htr 1
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (ridge_direction_bounds X hz (U.col i) t).1)
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (ridge_direction_bounds X hz (U.col i) t).2)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hl hu
  have hp : 0 ≤ (P : ℝ)⁻¹ := by positivity
  change _ ≤ (P : ℝ)⁻¹ * (A * D * Ψ).trace ∧ _ ≤ p - (P : ℝ)⁻¹ * (A * D * Ψ).trace
  unfold x y p
  rw [htr, htr, htr, htr0]
  unfold D A
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hp]
  · linarith only [mul_le_mul_of_nonneg_left hu hp]

/-- A positive-probability event on which a score has a fixed floor forces
the same floor on its constant limit in probability. -/
theorem score_floor_of_events {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E : ℕ → Set Ω) {δ m a : ℝ} (hδ : 0 < δ)
    (hE : ∀ᶠ n in atTop, δ ≤ μ.real (E n))
    {Y : ℕ → Ω → ℝ} (hY : TendstoInMeasure μ Y atTop (fun _ => a))
    (hm : ∀ᶠ n in atTop, ∀ ω ∈ E n, m ≤ Y n ω) : m ≤ a := by
  by_contra! h
  have ht := (tendstoInMeasure_iff_measureReal_norm.mp hY (m - a) (sub_pos.mpr h))
  obtain ⟨n, hn, he, hmn⟩ := ((ht.eventually (gt_mem_nhds hδ)).and (hE.and hm)).exists
  apply hn.not_ge
  refine he.trans (measureReal_mono ?_)
  intro ω hω
  change m - a ≤ ‖Y n ω - a‖
  rw [Real.norm_eq_abs]
  exact (sub_le_sub_right (hmn ω hω) a).trans (le_abs_self _)

/-- Strict bounds from positive signal mass and bounded first and second mixed traces
on events of probability bounded away from zero. Only the normalized traces are
random. No bound on the largest eigenvalue of the sample covariance is required. -/
theorem ridge_trace_strict {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T P : ℕ → ℕ)
    (X : ∀ n, Ω → Matrix (Fin (T n)) (Fin (P n)) ℝ)
    (U : ∀ n, Matrix (Fin (P n)) (Fin (P n)) ℝ)
    (E : ℕ → Set Ω) {δ z b ψ ν a k : ℝ}
    (hδ : 0 < δ) (hz : 0 < z) (hb : 0 < b) (ha : 0 < a) (hk : 0 < k)
    (hE : ∀ᶠ n in atTop, δ ≤ μ.real (E n))
    (hψ : Tendsto (fun n => (P n : ℝ)⁻¹ * (U n * (U n)ᵀ).trace) atTop (𝓝 ψ))
    (hν : TendstoInMeasure μ (fun n ω => ridgeTrace (X n ω) z (U n * (U n)ᵀ))
      atTop (fun _ => ν))
    (hm : ∀ᶠ n in atTop, ∀ ω ∈ E n,
      let A := ridgeGram (X n ω)
      let Ψ := U n * (U n)ᵀ
      let x := (P n : ℝ)⁻¹ * (A * Ψ).trace
      let y := (P n : ℝ)⁻¹ * (A * A * Ψ).trace
      let p := (P n : ℝ)⁻¹ * Ψ.trace
      a ≤ x ∧ a ≤ p ∧ z*x + y ≤ k ∧ z*p + x ≤ k) :
    0 < b * ν ∧ b * ν < b * ψ := by
  let p := fun n => (P n : ℝ)⁻¹ * (U n * (U n)ᵀ).trace
  let Y := fun n ω => ridgeTrace (X n ω) z (U n * (U n)ᵀ)
  let t := a / k
  let c := 2*t*a - t^2*k
  have ht : 0 < t := div_pos ha hk
  have hc : 0 < c := by
    have htk : t * k = a := div_mul_cancel₀ _ hk.ne'
    unfold c
    nlinarith only [mul_pos ht ha, congrArg (fun r => t*r) htk]
  have hbound : ∀ᶠ n in atTop, ∀ ω ∈ E n, c ≤ Y n ω ∧ z*c ≤ p n - Y n ω := by
    filter_upwards [hm] with n hn
    intro ω hω
    obtain ⟨h1,h2,h3,h4⟩ := hn ω hω
    obtain ⟨hl,hu⟩ := ridge_trace_bounds (X n ω) hz (U n) t
    constructor
    · refine le_trans ?_ hl
      unfold c
      gcongr
    · refine le_trans ?_ hu
      unfold c
      gcongr
  have hl := score_floor_of_events μ E hδ hE hν
    (m := c) (hbound.mono fun _ h ω hw => (h ω hw).1)
  have hp : TendstoInMeasure μ (fun n (_ : Ω) => p n) atTop (fun _ => ψ) := by
    exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all μ (fun _ => hψ))
  have hg : TendstoInMeasure μ (fun n ω => p n - Y n ω) atTop (fun _ => ψ - ν) := by
    simpa only [sub_eq_add_neg, neg_one_mul] using
      score_add_limit μ hp (score_scale_limit μ (-1) hν)
  have hu := score_floor_of_events μ E hδ hE hg
    (m := z*c) (hbound.mono fun _ h ω hw => (h ω hw).2)
  exact ⟨mul_pos hb (hc.trans_le hl),
    mul_lt_mul_of_pos_left (sub_pos.mp ((mul_pos hz hc).trans_le hu)) hb⟩

end ResidualComplexity
