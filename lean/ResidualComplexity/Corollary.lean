module
public import ResidualComplexity.Approximation
public import ResidualComplexity.Limits

public section
open Filter Topology MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise RealInnerProductSpace

namespace ResidualComplexity

local instance {ι : Type*} [Fintype ι] : ContinuousENorm (Matrix ι ι ℝ) :=
  inferInstanceAs (ContinuousENorm (ι → ι → ℝ))

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
local notation "E" => EuclideanSpace ℝ ι

/-- The entire feasible set is fixed before integrating over the prior. -/
@[expose] noncomputable def modelShares (μ : Measure X) (β : X → ι → ℝ)
    (H : Matrix ι ι ℝ) (k : ℕ) : Set ℝ :=
  {r | ∃ V : Matrix ι (Fin k) ℝ, Function.Injective V.toEuclideanLin ∧ simpleShare μ β H V = r}

/-- Positive scale cancels. We use Ψ = HHᵀ for a symmetric covariance root H. -/
theorem isotropic_maximum (μ : Measure X) (β : X → ι → ℝ)
    (h2 : Integrable (fun ω => Matrix.vecMulVec (β ω) (β ω)) μ)
    (H : Matrix ι ι ℝ) (hH : IsUnit H)
    (Ψ : Matrix ι ι ℝ) (hΨ : Ψ.PosSemidef) (hroot : H * Hᵀ = Ψ)
    (htr : 0 < Ψ.trace) (c : ℝ) (hc : 0 < c)
    (prior : secondMoment μ β = c • (1 : Matrix ι ι ℝ))
    (k : ℕ) (hk : k ≤ Module.finrank ℝ E) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hΨ.isHermitian
    IsGreatest (modelShares μ β H k)
      ((∑ i : Fin (Module.finrank ℝ E) with i.val < k, hT.eigenvalues rfl i) / Ψ.trace) := by
  intro hT
  have hp : ∀ x : E, 0 ≤ ⟪x, Ψ.toEuclideanLin x⟫ := by
    intro x
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simpa only [star_trivial] using! (Matrix.posSemidef_iff_dotProduct_mulVec.mp hΨ).2 x.ofLp
  rw [← trace_euclidean Ψ]
  apply simpleShare_maximum_of_trace H hH _ hT hp (by rwa [trace_euclidean]) hk
  intro V
  rw [simpleShare_eq_trace μ β h2, prior, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    hroot, map_smul]
  exact share_scale_invariant _ _ c hc.ne'

/-- For every dimension the optimum lies between zero and k L / tr(Ψ). -/
theorem isotropic_bounds (μ : Measure X) (β : X → ι → ℝ)
    (h2 : Integrable (fun ω => Matrix.vecMulVec (β ω) (β ω)) μ)
    (H : Matrix ι ι ℝ) (hH : IsUnit H)
    (Ψ : Matrix ι ι ℝ) (hΨ : Ψ.PosSemidef) (hroot : H * Hᵀ = Ψ)
    (htr : 0 < Ψ.trace) (c : ℝ) (hc : 0 < c)
    (prior : secondMoment μ β = c • (1 : Matrix ι ι ℝ))
    (k : ℕ) (hk : k ≤ Module.finrank ℝ E)
    (L : ℝ) (hL : ∀ i, hΨ.isHermitian.eigenvalues i ≤ L) :
    0 ≤ sSup (modelShares μ β H k) ∧ sSup (modelShares μ β H k) ≤ k * L / Ψ.trace := by
  have hmax := isotropic_maximum μ β h2 H hH Ψ hΨ hroot htr c hc prior k hk
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hΨ.isHermitian
  have hr (i : Fin (Module.finrank ℝ E)) : 0 ≤ hT.eigenvalues rfl i ∧ hT.eigenvalues rfl i ≤ L := by
    let x := hT.eigenvectorBasis rfl i
    have hx : ‖x‖ = 1 := (hT.eigenvectorBasis rfl).orthonormal.1 i
    have e : x.ofLp ⬝ᵥ (Ψ *ᵥ x.ofLp) = hT.eigenvalues rfl i := by
      have hh : ⟪Ψ.toEuclideanLin x, x⟫ = hT.eigenvalues rfl i := by
        have he : Ψ.toEuclideanLin x = hT.eigenvalues rfl i • x := hT.apply_eigenvectorBasis rfl i
        rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, hx, one_pow, mul_one]
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hh
      exact hh
    rw [← e]
    constructor
    · simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hΨ).2 x.ofLp
    · have h := matrix_rayleigh_bound Ψ hΨ.isHermitian L hL x.ofLp
      have eq : ∑ j, x.ofLp j ^ 2 = 1 := by
        have hh : ⟪x,x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hh
        simpa only [dotProduct, pow_two] using hh
      rwa [eq, mul_one] at h
  let J := Finset.univ.filter (fun i : Fin (Module.finrank ℝ E) => i.val < k)
  have card : J.card = k := by
    rcases hk.eq_or_lt with rfl | h
    · have e : J = Finset.univ := by ext i; simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, i.isLt]
      rw [e, Finset.card_univ, Fintype.card_fin]
    · let cut : Fin (Module.finrank ℝ E) := ⟨k,h⟩
      have e : J = Finset.Iio cut := by ext; simp [J, cut, Fin.lt_def]
      simp [e, Fin.card_Iio, cut]
  rw [hmax.csSup_eq]
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => (hr i).1) htr.le
  · apply div_le_div_of_nonneg_right _ htr.le
    exact (Finset.sum_le_sum (s := J) (fun i _ => (hr i).2)).trans_eq (by simp [card])

/-- Corollary 1 along a sequence of dimensions, with a genuine prior at every n.
The spectral cap, prior restriction and positive average variance are eventual. -/
theorem isotropic_limit (P K : ℕ → ℕ) (μ : ℕ → Measure X)
    (β : ∀ n, X → Fin (P n) → ℝ) (H Ψ : ∀ n, Matrix (Fin (P n)) (Fin (P n)) ℝ)
    (b : ℕ → ℝ) (L m : ℝ) (hL : 0 ≤ L) (hm : 0 < m)
    (hr : Tendsto (fun n => (K n : ℝ) / P n) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, 0 < P n ∧ K n ≤ P n ∧ 0 < b n ∧
      Integrable (fun ω => Matrix.vecMulVec (β n ω) (β n ω)) (μ n) ∧
      secondMoment (μ n) (β n) = (b n / P n) • (1 : Matrix (Fin (P n)) (Fin (P n)) ℝ) ∧
      IsUnit (H n) ∧ H n * (H n)ᵀ = Ψ n ∧ (P n : ℝ)*m ≤ (Ψ n).trace ∧
      ∃ hp : (Ψ n).PosSemidef, ∀ i, hp.isHermitian.eigenvalues i ≤ L) :
    Tendsto (fun n => sSup (modelShares (μ n) (β n) (H n) (K n))) atTop (𝓝 0) := by
  apply vanishing_share P K _ (fun n => (Ψ n).trace) L m hL hm hr
  filter_upwards [h] with n hn
  obtain ⟨p,k,bp,hi,pr,hu,he,hl,hp,hcap⟩ := hn
  have hpn : 0 < (P n : ℝ) := by exact_mod_cast p
  exact ⟨p,hl,isotropic_bounds _ _ hi _ hu _ hp he ((mul_pos hpn hm).trans_le hl) _
    (div_pos bp hpn) pr _ (by simpa using k) L hcap⟩

end ResidualComplexity
