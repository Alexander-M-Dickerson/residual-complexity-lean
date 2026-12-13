module
public import ResidualComplexity.Portfolio
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecificLimits.Basic

public section

open Filter
open scoped BigOperators RealInnerProductSpace Matrix Topology

namespace ResidualComplexity

variable {ι : Type*} [Fintype ι]

/-- Attainable squared ratios for risky portfolios, including zero for the option of
taking no position. A positive premium at zero variance is handled separately. -/
@[expose] def squaredSharpeSet (μ : ι → ℝ) (C : Matrix ι ι ℝ) : Set ℝ :=
  insert 0 {r | ∃ w : ι → ℝ, 0 < w ⬝ᵥ (C *ᵥ w) ∧ r = (w ⬝ᵥ μ) ^ 2 / (w ⬝ᵥ (C *ᵥ w))}

/-- A finite supremum requires zero premia in every null direction. -/
@[expose] def squaredSharpeSup (μ : ι → ℝ) (C : Matrix ι ι ℝ) (b : ℝ) : Prop :=
  (∀ w : ι → ℝ, w ⬝ᵥ (C *ᵥ w) = 0 → w ⬝ᵥ μ = 0) ∧ IsLUB (squaredSharpeSet μ C) b

theorem sharpe_bound_iff (μ : ι → ℝ) (C : Matrix ι ι ℝ) (hC : C.PosSemidef)
    (b : ℝ) (hb : 0 ≤ b) :
    AllPortfolioSharpeBound μ C b ↔
      (∀ w : ι → ℝ, w ⬝ᵥ (C *ᵥ w) = 0 → w ⬝ᵥ μ = 0) ∧
      b ∈ upperBounds (squaredSharpeSet μ C) := by
  constructor
  · intro h
    refine ⟨zero_variance_zero_mean μ C b h, ?_⟩
    rintro r (rfl | ⟨w, hw, rfl⟩)
    · exact hb
    · exact (div_le_iff₀ hw).2 (h w)
  · rintro ⟨hn, hr⟩ w
    have hv : 0 ≤ w ⬝ᵥ (C *ᵥ w) := by simpa using hC.dotProduct_mulVec_nonneg w
    rcases hv.eq_or_lt with h | h
    · rw [hn w h.symm, ← h, mul_zero, zero_pow (by decide : 2 ≠ 0)]
    · exact (div_le_iff₀ h).1 (hr (Or.inr ⟨w, h, rfl⟩))

/-- A solution of the tangency equation attains the finite supremum. This
works for singular covariance and includes a market with all premia zero. -/
theorem tangency_attains (μ t : ι → ℝ) (C : Matrix ι ι ℝ) (hC : C.PosSemidef)
    (ht : C *ᵥ t = μ) :
    squaredSharpeSup μ C (t ⬝ᵥ μ) ∧ (t ⬝ᵥ μ) ∈ squaredSharpeSet μ C := by
  subst μ
  have hb : 0 ≤ t ⬝ᵥ (C *ᵥ t) := by simpa using hC.dotProduct_mulVec_nonneg t
  have h : AllPortfolioSharpeBound (C *ᵥ t) C (t ⬝ᵥ (C *ᵥ t)) := by
    intro w
    let _ := C.toSeminormedAddCommGroup hC
    let _ := C.toInnerProductSpace hC
    have hcs := real_inner_mul_inner_self_le w t
    change ((C *ᵥ t) ⬝ᵥ star w) * ((C *ᵥ t) ⬝ᵥ star w) ≤
      ((C *ᵥ w) ⬝ᵥ star w) * ((C *ᵥ t) ⬝ᵥ star t) at hcs
    simp only [star_trivial, dotProduct_comm (C *ᵥ t), dotProduct_comm (C *ᵥ w)] at hcs
    rw [pow_two, mul_comm (t ⬝ᵥ _)]
    exact hcs
  have ha : (t ⬝ᵥ (C *ᵥ t)) ∈ squaredSharpeSet (C *ᵥ t) C := by
    rcases hb.eq_or_lt with h0 | hp
    · exact Or.inl h0.symm
    · exact Or.inr ⟨t, hp, by rw [eq_div_iff hp.ne', pow_two]⟩
  obtain ⟨hn, hu⟩ := (sharpe_bound_iff _ _ hC _ hb).mp h
  exact ⟨⟨hn, (show IsGreatest _ _ from ⟨ha, hu⟩).isLUB⟩, ha⟩

/-- Orthogonality to the kernel of a symmetric covariance matrix puts
the mean vector in its range. -/
theorem tangency_of_no_null_premium [DecidableEq ι] (μ : ι → ℝ) (C : Matrix ι ι ℝ)
    (hC : C.IsHermitian) (h : ∀ w : ι → ℝ, w ⬝ᵥ (C *ᵥ w) = 0 → w ⬝ᵥ μ = 0) :
    ∃ t : ι → ℝ, C *ᵥ t = μ := by
  let T := Matrix.toEuclideanLin C
  have hs : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hC
  have hm : WithLp.toLp 2 μ ∈ LinearMap.range T := by
    rw [← (LinearMap.range T).orthogonal_orthogonal, hs.orthogonal_range]
    intro w hw
    have hk : C *ᵥ w.ofLp = 0 := congrArg WithLp.ofLp (LinearMap.mem_ker.mp hw)
    have hz := h w.ofLp (by rw [hk, dotProduct_zero])
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hz
  obtain ⟨t, ht⟩ := hm
  exact ⟨t.ofLp, congrArg WithLp.ofLp ht⟩

/-- Proposition 1 for the actual finite squared Sharpe supremum. -/
theorem premium_bound_of_sup [DecidableEq ι] [Nonempty ι]
    (μ : ι → ℝ) (C : Matrix ι ι ℝ) (hC : C.PosSemidef)
    (b : ℝ) (hs : squaredSharpeSup μ C b) :
    ∑ i, (μ i) ^ 2 ≤ largestEigenvalue hC.1 * b := by
  have hb : 0 ≤ b := hs.2.1 (Set.mem_insert _ _)
  exact premium_norm_bound μ C hC b hb ((sharpe_bound_iff μ C hC b hb).2 ⟨hs.1, hs.2.1⟩)

/-- Either a null portfolio has a premium, precluding every finite cap,
or a finite squared Sharpe supremum is attained by solving the tangency equation. -/
theorem sharpe_cases [DecidableEq ι] (μ : ι → ℝ) (C : Matrix ι ι ℝ) (hC : C.PosSemidef) :
    ((∃ w, w ⬝ᵥ (C *ᵥ w) = 0 ∧ w ⬝ᵥ μ ≠ 0) ∧
      ∀ b, ¬ AllPortfolioSharpeBound μ C b) ∨
    ∃ t, C *ᵥ t = μ ∧ squaredSharpeSup μ C (t ⬝ᵥ μ) ∧
      (t ⬝ᵥ μ) ∈ squaredSharpeSet μ C := by
  by_cases h : ∀ w : ι → ℝ, w ⬝ᵥ (C *ᵥ w) = 0 → w ⬝ᵥ μ = 0
  · obtain ⟨t, ht⟩ := tangency_of_no_null_premium μ C hC.1 h
    exact Or.inr ⟨t, ht, tangency_attains μ t C hC ht⟩
  · push Not at h
    obtain ⟨w, hw, hn⟩ := h
    exact Or.inl ⟨⟨w, hw, hn⟩, fun b hb => hn (zero_variance_zero_mean μ C b hb w hw)⟩

/-- Proposition 1(i) for a single infinite sequence. Markets are indexed by
their last asset, starting at zero. The cap B is on the squared Sharpe ratio. -/
theorem infinite_premia (μ : ℕ → ℝ)
    (C : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hC : ∀ n, (C n).PosSemidef) (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hl : ∀ n, largestEigenvalue (hC n).1 ≤ L)
    (hs : ∀ n, AllPortfolioSharpeBound (fun i => μ i.val) (C n) B) :
    Summable (fun i => (μ i) ^ 2) ∧ (∑' i, (μ i) ^ 2) ≤ L * B ∧
    ∀ ε : ℝ, 0 < ε →
      {i | ε ≤ |μ i|}.Finite ∧ ({i | ε ≤ |μ i|}.ncard : ℝ) ≤ L * B / ε ^ 2 := by
  have h : ∀ n, ∑ i ∈ Finset.range n, (μ i) ^ 2 ≤ L * B := by
    intro n
    cases n with
    | zero => simpa using mul_nonneg hL hB
    | succ n =>
      rw [← Fin.sum_univ_eq_sum_range (fun i => (μ i) ^ 2)]
      exact (premium_norm_bound _ _ (hC n) B hB (hs n)).trans
        (mul_le_mul_of_nonneg_right (hl n) hB)
  have hsum := square_summable_of_uniform_bound μ (L * B) h
  have ht := hsum.tsum_le_of_sum_range_le h
  refine ⟨hsum, ht, ?_⟩
  intro ε hε
  have he := sq_pos_of_pos hε
  have hf : {i | ε ≤ |μ i|}.Finite := by
    have hsmall := hsum.tendsto_cofinite_zero.eventually_lt_const he
    have hf' : {i | (μ i) ^ 2 < ε ^ 2}ᶜ.Finite := hsmall
    apply hf'.subset
    intro i hi
    exact not_lt.mpr (by simpa using (sq_le_sq₀ hε.le (abs_nonneg (μ i))).2 hi)
  refine ⟨hf, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hf, le_div_iff₀ he]
  calc
    _ = ∑ _i ∈ hf.toFinset, ε ^ 2 := by simp
    _ ≤ ∑ i ∈ hf.toFinset, (μ i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hle : ε ≤ |μ i| := hf.mem_toFinset.mp hi
      simpa using (sq_le_sq₀ hε.le (abs_nonneg (μ i))).2 hle
    _ ≤ _ := (hsum.sum_le_tsum hf.toFinset (fun i _ => sq_nonneg (μ i))).trans ht

/-- Proposition 1(ii). A nonempty market with a positive fraction of
substantial premia forces the squared cap B to be strictly positive. -/
theorem premium_spike [DecidableEq ι] [Nonempty ι]
    (μ : ι → ℝ) (C : Matrix ι ι ℝ) (hC : C.PosSemidef)
    (B δ ε : ℝ) (hB : 0 ≤ B) (hδ : 0 < δ) (hε : 0 < ε)
    (hs : AllPortfolioSharpeBound μ C B) (s : Finset ι)
    (hsμ : ∀ i ∈ s, ε ≤ |μ i|) (hδs : δ * Fintype.card ι ≤ (s.card : ℝ)) :
    0 < B ∧ δ * ε ^ 2 * Fintype.card ι / B ≤ largestEigenvalue hC.1 := by
  have h : δ * ε ^ 2 * Fintype.card ι ≤ largestEigenvalue hC.1 * B := calc
    _ = δ * Fintype.card ι * ε ^ 2 := by ring
    _ ≤ (s.card : ℝ) * ε ^ 2 := mul_le_mul_of_nonneg_right hδs (sq_nonneg ε)
    _ ≤ _ := premium_count_bound μ C hC B ε hB hε.le hs s hsμ
  have hb : 0 < B := by
    refine lt_of_le_of_ne hB ?_
    intro hz
    rw [← hz, mul_zero] at h
    exact (not_lt_of_ge h) (by positivity)
  exact ⟨hb, (div_le_iff₀ hb).2 h⟩

/-- No common finite cap yields a sequence of portfolios with means going
to infinity and variances going to zero. The asset universe can vary by market. -/
theorem unbounded_sharpe_sequence
    (μ : ∀ N : ℕ, Fin (N + 1) → ℝ)
    (C : ∀ N : ℕ, Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hC : ∀ N, (C N).PosSemidef)
    (hun : ∀ b : ℝ, 0 < b → ∃ N, ¬ AllPortfolioSharpeBound (μ N) (C N) b) :
    ∃ N : ℕ → ℕ, ∃ w : ∀ n, Fin (N n + 1) → ℝ,
      Tendsto (fun n => w n ⬝ᵥ μ (N n)) atTop atTop ∧
      Tendsto (fun n => w n ⬝ᵥ (C (N n) *ᵥ w n)) atTop (𝓝 0) := by
  have he : ∀ a : ℝ, 0 < a → ∃ N, ∃ w : Fin (N + 1) → ℝ,
      w ⬝ᵥ μ N = a ∧ w ⬝ᵥ (C N *ᵥ w) ≤ 1 / a := by
    intro a ha
    obtain ⟨N, h⟩ := hun (a ^ 3) (by positivity)
    unfold AllPortfolioSharpeBound at h
    push Not at h
    obtain ⟨v, hv⟩ := h
    have hv0 : 0 ≤ v ⬝ᵥ (C N *ᵥ v) := by simpa using (hC N).dotProduct_mulVec_nonneg v
    have hm : v ⬝ᵥ μ N ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by decide : 2 ≠ 0)] at hv
      exact (not_lt.mpr (mul_nonneg (by positivity) hv0)) hv
    refine ⟨N, (a / (v ⬝ᵥ μ N)) • v, ?_, ?_⟩
    · rw [smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hm]
    · rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, ← pow_two, div_pow, div_mul_eq_mul_div]
      rw [div_le_div_iff₀ (sq_pos_of_ne_zero hm) ha, one_mul]
      convert hv.le using 1
      ring
  choose N w hmean hvar using fun n : ℕ => he (n + 1) (by positivity)
  refine ⟨N, w, ?_, ?_⟩
  · simp_rw [hmean]
    exact tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat _ hvar
    intro n
    simpa using (hC (N n)).dotProduct_mulVec_nonneg (w n)

/-- With unrestricted signed positions the ordinary one-sided Sharpe cap
is equivalent to the squared condition together with the null convention. -/
theorem ordinary_sharpe_iff (μ : ι → ℝ) (C : Matrix ι ι ℝ) (hC : C.PosSemidef)
    (r : ℝ) (hr : 0 ≤ r) :
    AllPortfolioSharpeBound μ C (r ^ 2) ↔
      (∀ w : ι → ℝ, w ⬝ᵥ (C *ᵥ w) = 0 → w ⬝ᵥ μ = 0) ∧
      ∀ w : ι → ℝ, 0 < w ⬝ᵥ (C *ᵥ w) →
        (w ⬝ᵥ μ) / Real.sqrt (w ⬝ᵥ (C *ᵥ w)) ≤ r := by
  constructor
  · intro h
    refine ⟨zero_variance_zero_mean μ C _ h, fun w hw => ?_⟩
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hw)]
    apply le_trans (le_abs_self _)
    rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg hr (Real.sqrt_nonneg _)), sq_abs,
        mul_pow, Real.sq_sqrt hw.le]
    exact h w
  · rintro ⟨hn, hs⟩ w
    have hv : 0 ≤ w ⬝ᵥ (C *ᵥ w) := by simpa using hC.dotProduct_mulVec_nonneg w
    rcases hv.eq_or_lt with h | h
    · rw [hn w h.symm, ← h, mul_zero, zero_pow (by decide : 2 ≠ 0)]
    have hm : (-w) ⬝ᵥ (C *ᵥ (-w)) = w ⬝ᵥ (C *ᵥ w) := by
      rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
    have hneg := hs (-w) (hm.symm ▸ h)
    rw [hm, neg_dotProduct, div_le_iff₀ (Real.sqrt_pos.mpr h)] at hneg
    have hle := (div_le_iff₀ (Real.sqrt_pos.mpr h)).mp (hs w h)
    have hsq := sq_le_sq₀ (abs_nonneg (w ⬝ᵥ μ)) (mul_nonneg hr (Real.sqrt_nonneg _)) |>.mpr
      (abs_le.mpr ⟨neg_le.mp hneg, hle⟩)
    rwa [sq_abs, mul_pow, Real.sq_sqrt h.le] at hsq

/-- Rescaling each asset by a nonzero factor leaves all finite caps
unchanged. In particular, take reciprocal standard deviations. -/
theorem scaled_sharpe_iff (μ d : ι → ℝ) (C : Matrix ι ι ℝ)
    (hd : ∀ i, d i ≠ 0) (B : ℝ) :
    AllPortfolioSharpeBound (fun i => d i * μ i)
      (Matrix.of fun i j => d i * C i j * d j) B ↔ AllPortfolioSharpeBound μ C B := by
  let D := Matrix.of fun i j => d i * C i j * d j
  let scale := fun w : ι → ℝ => fun i => w i * d i
  have he (w : ι → ℝ) : w ⬝ᵥ (fun i => d i * μ i) = scale w ⬝ᵥ μ := by
    simp only [dotProduct, scale, mul_assoc]
  have hv (w : ι → ℝ) : w ⬝ᵥ (D *ᵥ w) = scale w ⬝ᵥ (C *ᵥ scale w) := by
    simp only [dotProduct, Matrix.mulVec, scale, D, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold AllPortfolioSharpeBound
  change (∀ w, (w ⬝ᵥ (fun i => d i * μ i)) ^ 2 ≤ B * (w ⬝ᵥ (D *ᵥ w))) ↔ _
  simp_rw [he, hv]
  constructor
  · intro h w
    have hw : scale (fun i => w i / d i) = w := funext fun i => div_mul_cancel₀ _ (hd i)
    simpa only [hw] using h (fun i => w i / d i)
  · exact fun h w => h (scale w)

/-- The Rayleigh cap is attained by a unit vector even with repeated
eigenvalues or singular covariance. -/
theorem rayleigh_attained [DecidableEq ι] [Nonempty ι]
    (C : Matrix ι ι ℝ) (hC : C.IsHermitian) :
    ∃ w : ι → ℝ, (∑ i, (w i) ^ 2) = 1 ∧
      w ⬝ᵥ (C *ᵥ w) = largestEigenvalue hC := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hC.eigenvalues
  let w : ι → ℝ := hC.eigenvectorBasis i
  have hw : ∑ j, (w j) ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ => x ^ 2) (hC.eigenvectorBasis.orthonormal.1 i)
    change ‖hC.eigenvectorBasis i‖ ^ 2 = (1 : ℝ) ^ 2 at h
    rw [PiLp.norm_sq_eq_of_L2] at h
    simpa [w] using h
  refine ⟨w, hw, ?_⟩
  have hvec : C *ᵥ w = hC.eigenvalues i • w := hC.mulVec_eigenvectorBasis i
  have hdot : w ⬝ᵥ w = 1 := by simpa [dotProduct, pow_two] using hw
  rw [hvec, dotProduct_smul, hdot, smul_eq_mul, mul_one]
  exact hi.symm

end ResidualComplexity
