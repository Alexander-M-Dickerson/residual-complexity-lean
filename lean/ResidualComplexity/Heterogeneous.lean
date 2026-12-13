module
public import ResidualComplexity.Corollary
public import ResidualComplexity.VarianceShare

public section

open MeasureTheory Filter Topology
open scoped Matrix Matrix.Norms.Elementwise RealInnerProductSpace

namespace ResidualComplexity

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace X]

local notation "E" => EuclideanSpace ℝ ι

/-- The heterogeneous bound for the best fixed model uses the two spectral
maxima and the total expected energy. No isotropic prior is required. -/
theorem heterogeneous_bounds (μ : Measure X) (β : X → ι → ℝ)
    (hβ : ∀ i, MemLp (fun ω => β ω i) 2 μ)
    (H : Matrix ι ι ℝ) (hH : IsUnit H) (hB : (secondMoment μ β).PosSemidef)
    (hΨ : (H * Hᵀ).PosSemidef) (htr : 0 < (H * secondMoment μ β * Hᵀ).trace)
    (k : ℕ) (hk : k ≤ Module.finrank ℝ E) :
    0 ≤ sSup (modelShares μ β H k) ∧
    sSup (modelShares μ β H k) ≤ k * (largestEigenvalue hB.1 * largestEigenvalue hΨ.1) /
      (H * secondMoment μ β * Hᵀ).trace := by
  have h2 := integrable_second_products μ β hβ
  have hp := predictive_content_posSemidef μ β h2 H
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hp.isHermitian
  have hr (i : Fin (Module.finrank ℝ E)) :
      0 ≤ hT.eigenvalues rfl i ∧
        hT.eigenvalues rfl i ≤ largestEigenvalue hB.1 * largestEigenvalue hΨ.1 := by
    let x := hT.eigenvectorBasis rfl i
    have hx : ‖x‖ = 1 := (hT.eigenvectorBasis rfl).orthonormal.1 i
    have he : x.ofLp ⬝ᵥ ((H * secondMoment μ β * Hᵀ) *ᵥ x.ofLp) = hT.eigenvalues rfl i := by
      have hh : ⟪(H * secondMoment μ β * Hᵀ).toEuclideanLin x, x⟫ =
          hT.eigenvalues rfl i := by
        have heig : (H * secondMoment μ β * Hᵀ).toEuclideanLin x =
            hT.eigenvalues rfl i • x := hT.apply_eigenvectorBasis rfl i
        rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq, hx, one_pow, mul_one]
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hh
      exact hh
    rw [← he]
    constructor
    · simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hp).2 x.ofLp
    · have h := predictive_rayleigh H _ hB hΨ x.ofLp
      have heq : ∑ j, x.ofLp j ^ 2 = 1 := by
        have hh : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hh
        simpa only [dotProduct, pow_two] using hh
      rwa [heq, mul_one] at h
  let J := Finset.univ.filter (fun i : Fin (Module.finrank ℝ E) => i.val < k)
  have hcard : J.card = k := by
    rcases hk.eq_or_lt with rfl | h
    · have e : J = Finset.univ := by
        ext i
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, i.isLt]
      rw [e, Finset.card_univ, Fintype.card_fin]
    · let cut : Fin (Module.finrank ℝ E) := ⟨k,h⟩
      have he : J = Finset.Iio cut := by ext; simp [J, cut, Fin.lt_def]
      simp [he, Fin.card_Iio, cut]
  have hmax := simpleShare_maximum μ β h2 H hH htr hk
  unfold modelShares
  rw [hmax.csSup_eq, trace_euclidean]
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => (hr i).1) htr.le
  · apply div_le_div_of_nonneg_right _ htr.le
    exact (Finset.sum_le_sum (s := J) (fun i _ => (hr i).2)).trans_eq (by simp [hcard])

/-- A share of at least ε and a trace of at least m imply a lower bound on
the product of the spectral maxima times the dimension of the reduction. -/
theorem heterogeneous_necessary (μ : Measure X) (β : X → ι → ℝ)
    (hβ : ∀ i, MemLp (fun ω => β ω i) 2 μ)
    (H : Matrix ι ι ℝ) (hH : IsUnit H) (hB : (secondMoment μ β).PosSemidef)
    (hΨ : (H * Hᵀ).PosSemidef)
    (k : ℕ) (hk : k ≤ Module.finrank ℝ E) {ε m : ℝ} (he : 0 < ε) (hm : 0 < m)
    (htr : m ≤ (H * secondMoment μ β * Hᵀ).trace)
    (hshare : ε ≤ sSup (modelShares μ β H k)) :
    ε * m ≤ k * (largestEigenvalue hB.1 * largestEigenvalue hΨ.1) := by
  have ht := hm.trans_le htr
  have hb := (heterogeneous_bounds μ β hβ H hH hB hΨ ht k hk).2
  exact (mul_le_mul_of_nonneg_left htr he.le).trans ((le_div_iff₀ ht).mp (hshare.trans hb))

/-- Under the heterogeneous spectral caps the best share obeys the
inverse-dimension bound, with the actual trace retained in the denominator. -/
theorem heterogeneous_caps (μ : Measure X) (β : X → ι → ℝ)
    (hβ : ∀ i, MemLp (fun ω => β ω i) 2 μ)
    (H : Matrix ι ι ℝ) (hH : IsUnit H) (hB : (secondMoment μ β).PosSemidef)
    (hΨ : (H * Hᵀ).PosSemidef) (htr : 0 < (H * secondMoment μ β * Hᵀ).trace)
    (k : ℕ) (hk : k ≤ Module.finrank ℝ E)
    {d L : ℝ} (hd : largestEigenvalue hB.1 ≤ d / Fintype.card ι)
    (hL : largestEigenvalue hΨ.1 ≤ L) :
    0 ≤ sSup (modelShares μ β H k) ∧
      sSup (modelShares μ β H k) ≤ ((k : ℝ) / Fintype.card ι) * (d * L) /
        (H * secondMoment μ β * Hᵀ).trace := by
  obtain ⟨h0, hb⟩ := heterogeneous_bounds μ β hβ H hH hB hΨ htr k hk
  refine ⟨h0, hb.trans (div_le_div_of_nonneg_right ?_ htr.le)⟩
  have hprod := mul_le_mul hd hL (largestEigenvalue_nonneg hΨ)
    ((largestEigenvalue_nonneg hB).trans hd)
  exact (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg k)).trans_eq (by ring)

/-- With both caps in force, a positive share requires total predictive
variance to be at most a constant times k/P. -/
theorem heterogeneous_trace_rate (μ : Measure X) (β : X → ι → ℝ)
    (hβ : ∀ i, MemLp (fun ω => β ω i) 2 μ)
    (H : Matrix ι ι ℝ) (hH : IsUnit H) (hB : (secondMoment μ β).PosSemidef)
    (hΨ : (H * Hᵀ).PosSemidef) (htr : 0 < (H * secondMoment μ β * Hᵀ).trace)
    (k : ℕ) (hk : k ≤ Module.finrank ℝ E)
    {d L ε : ℝ} (hd : largestEigenvalue hB.1 ≤ d / Fintype.card ι)
    (hL : largestEigenvalue hΨ.1 ≤ L) (he : 0 < ε)
    (hshare : ε ≤ sSup (modelShares μ β H k)) :
    (H * secondMoment μ β * Hᵀ).trace ≤ ((k : ℝ) / Fintype.card ι) * (d * L / ε) := by
  have hb := (heterogeneous_caps μ β hβ H hH hB hΨ htr k hk hd hL).2
  rw [← mul_div_assoc]
  exact (le_div_iff₀' he).mpr ((le_div_iff₀ htr).mp (hshare.trans hb))

/-- The coefficient spectral cap is d/P. A positive lower bound on total
predictive variance and k/P tending to zero force the best share to vanish. -/
theorem heterogeneous_limit (P K : ℕ → ℕ) [∀ n, NeZero (P n)] (μ : ℕ → Measure X)
    (β : ∀ n, X → Fin (P n) → ℝ) (H : ∀ n, Matrix (Fin (P n)) (Fin (P n)) ℝ)
    (d L m : ℝ) (hm : 0 < m)
    (hr : Tendsto (fun n => (K n : ℝ) / P n) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, K n ≤ P n ∧ (∀ i, MemLp (fun ω => β n ω i) 2 (μ n)) ∧
      IsUnit (H n) ∧ m ≤ (H n * secondMoment (μ n) (β n) * (H n)ᵀ).trace ∧
      (∃ hB : (secondMoment (μ n) (β n)).PosSemidef,
        largestEigenvalue hB.1 ≤ d / P n) ∧
      (∃ hΨ : (H n * (H n)ᵀ).PosSemidef, largestEigenvalue hΨ.1 ≤ L)) :
    Tendsto (fun n => sSup (modelShares (μ n) (β n) (H n) (K n))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => ((K n : ℝ) / P n) * (d * L) / m) atTop (𝓝 0) := by
    simpa using (hr.mul_const (d * L)).div_const m
  have hbr : ∀ᶠ n in atTop, 0 ≤ sSup (modelShares (μ n) (β n) (H n) (K n)) ∧
      sSup (modelShares (μ n) (β n) (H n) (K n)) ≤ ((K n : ℝ) / P n) * (d * L) / m := by
    filter_upwards [h] with n hn
    obtain ⟨hk, hβ, hH, ht, ⟨hB, hd⟩, hΨ, hL⟩ := hn
    have hb := heterogeneous_caps (μ n) (β n) hβ (H n) hH hB hΨ (hm.trans_le ht)
      (K n) (by simpa using hk) (d := d) (by simpa using hd) hL
    rw [Fintype.card_fin] at hb
    have hn0 := (le_div_iff₀ (hm.trans_le ht)).mp (hb.1.trans hb.2)
    rw [zero_mul] at hn0
    exact ⟨hb.1, hb.2.trans (div_le_div_of_nonneg_left hn0 hm ht)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hbr.mono fun _ hn => hn.1) (hbr.mono fun _ hn => hn.2)

/-- A bound on the eigenvalues of the coefficient shape matrix gives
the required cap for the scaled second moment B = D/P. -/
theorem coefficient_cap_of_shape (B D : Matrix ι ι ℝ) (hB : B.PosSemidef)
    (hD : D.IsHermitian) (hshape : B = (Fintype.card ι : ℝ)⁻¹ • D)
    (d : ℝ) (hd : ∀ i, hD.eigenvalues i ≤ d) :
    largestEigenvalue hB.1 ≤ d / Fintype.card ι := by
  apply Finset.sup'_le
  intro i _
  let x := hB.1.eigenvectorBasis i
  have he : hB.1.eigenvalues i = star x.ofLp ⬝ᵥ (B *ᵥ x.ofLp) := hB.1.eigenvalues_eq i
  have hnorm : ∑ j, x.ofLp j ^ 2 = 1 := by
    have hx : ‖x‖ = 1 := hB.1.eigenvectorBasis.orthonormal.1 i
    have hh : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hh
    simpa only [dotProduct, pow_two] using hh
  rw [he, star_trivial, hshape, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [hnorm, mul_one] using matrix_rayleigh_bound D hD d hd x.ofLp

/-- The population variance share of each admissible model inherits the same bound. -/
theorem heterogeneous_model_bound {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    [IsProbabilityMeasure ν] (S : Y → ι → ℝ) (hS : ∀ i, MemLp (fun y => S y i) 2 ν)
    (h0 : ∀ i, (∫ y, S y i ∂ν) = 0) (μ : Measure X) (β : X → ι → ℝ)
    (hβ : ∀ i, MemLp (fun ω => β ω i) 2 μ)
    (H : Matrix ι ι ℝ) (hroot : Hᵀ * H = secondMoment ν S) (hH : IsUnit H)
    (hB : (secondMoment μ β).PosSemidef) (hΨ : (H * Hᵀ).PosSemidef)
    (htr : 0 < (H * secondMoment μ β * Hᵀ).trace) (k : ℕ) (hk : k ≤ Module.finrank ℝ E)
    (V : Matrix ι (Fin k) ℝ) (hV : Function.Injective V.toEuclideanLin) :
    varianceShare ν S μ β H V ≤ k * (largestEigenvalue hB.1 * largestEigenvalue hΨ.1) /
      (H * secondMoment μ β * Hᵀ).trace := by
  rw [varianceShare_eq_simpleShare ν S hS h0 μ β H hroot hH V hV]
  have hm := simpleShare_maximum μ β (integrable_second_products μ β hβ) H hH htr hk
  refine le_trans ?_ (heterogeneous_bounds μ β hβ H hH hB hΨ htr k hk).2
  unfold modelShares
  rw [hm.csSup_eq]
  exact hm.2 ⟨V, hV, rfl⟩

/-- Largest eigenvalue of the predictive content matrix, including possible
zero eigenvalues and repeated maxima. -/
theorem heterogeneous_eigenvalue (H B : Matrix ι ι ℝ) (hB : B.PosSemidef)
    (hΨ : (H * Hᵀ).PosSemidef) (hΩ : (H * B * Hᵀ).PosSemidef) :
    largestEigenvalue hΩ.1 ≤ largestEigenvalue hB.1 * largestEigenvalue hΨ.1 := by
  apply Finset.sup'_le
  intro i _
  let x := hΩ.1.eigenvectorBasis i
  have he : hΩ.1.eigenvalues i = star x.ofLp ⬝ᵥ ((H * B * Hᵀ) *ᵥ x.ofLp) :=
    hΩ.1.eigenvalues_eq i
  have hnorm : ∑ j, x.ofLp j ^ 2 = 1 := by
    have hx : ‖x‖ = 1 := hΩ.1.eigenvectorBasis.orthonormal.1 i
    have hh : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hh
    simpa only [dotProduct, pow_two] using hh
  rw [he, star_trivial]
  simpa only [hnorm, mul_one] using predictive_rayleigh H B hB hΨ x.ofLp

/-- The dimension bound for the best share with the largest eigenvalue
of the actual content matrix, before applying any product bound. -/
theorem heterogeneous_content_bound (μ : Measure X) (β : X → ι → ℝ)
    (hβ : ∀ i, MemLp (fun ω => β ω i) 2 μ)
    (H : Matrix ι ι ℝ) (hH : IsUnit H)
    (hΩ : (H * secondMoment μ β * Hᵀ).PosSemidef)
    (htr : 0 < (H * secondMoment μ β * Hᵀ).trace)
    (k : ℕ) (hk : k ≤ Module.finrank ℝ E) :
    sSup (modelShares μ β H k) ≤ k * largestEigenvalue hΩ.1 /
      (H * secondMoment μ β * Hᵀ).trace := by
  have h2 := integrable_second_products μ β hβ
  have hm := simpleShare_maximum μ β h2 H hH htr hk
  obtain ⟨V, hi, he⟩ := hm.1
  unfold modelShares
  rw [hm.csSup_eq, ← he, simpleShare_eq_trace μ β h2 H V]
  let U := LinearMap.range (H * V).toEuclideanLin
  have hu : Module.finrank ℝ U = k := by
    rw [LinearMap.finrank_range_of_inj (transformed_directions_injective H hH V hi),
      finrank_euclideanSpace, Fintype.card_fin]
  let b := hΩ.1.eigenvectorBasis
  have heig (i : ι) : (H * secondMoment μ β * Hᵀ).toEuclideanLin (b i) =
      hΩ.1.eigenvalues i • b i := by
    apply WithLp.ofLp_injective 2
    exact hΩ.1.mulVec_eigenvectorBasis i
  have h := projection_dimension_bound _ b _ heig U
    ((stdOrthonormalBasis ℝ U).reindex (finCongr hu)) _
    (eigenvalue_le_largest hΩ.1) (by rwa [trace_euclidean])
  rw [Fintype.card_fin, trace_euclidean] at h
  rw [trace_euclidean]
  exact h

end ResidualComplexity

