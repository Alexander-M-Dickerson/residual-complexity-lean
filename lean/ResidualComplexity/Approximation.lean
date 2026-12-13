module
public import ResidualComplexity.Projection
public import ResidualComplexity.Population
public import Mathlib.Algebra.Order.Star.Real

public section

open scoped BigOperators Matrix Matrix.Norms.Elementwise RealInnerProductSpace
open MeasureTheory

namespace ResidualComplexity

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X] {k : ℕ}

local notation "E" => EuclideanSpace ℝ ι

/-- Every space of dimension k is the transformed range of fixed, full-rank directions. -/
theorem realize_predictor_space (H : Matrix ι ι ℝ) (hH : IsUnit H)
    (U : Submodule ℝ E) (hU : Module.finrank ℝ U = k) :
    ∃ V : Matrix ι (Fin k) ℝ, Function.Injective V.toEuclideanLin ∧
      LinearMap.range (H * V).toEuclideanLin = U := by
  let b := (stdOrthonormalBasis ℝ U).reindex (finCongr hU)
  let e := b.repr.symm.toLinearEquiv
  let A : Matrix ι (Fin k) ℝ := Matrix.toEuclideanLin.symm (U.subtype.comp e.toLinearMap)
  have hA : A.toEuclideanLin = U.subtype.comp e.toLinearMap :=
    LinearEquiv.apply_symm_apply _ _
  let V := H⁻¹ * A
  have hV : H * V = A :=
    Matrix.mul_nonsing_inv_cancel_left H A ((Matrix.isUnit_iff_isUnit_det H).mp hH)
  refine ⟨V, ?_, ?_⟩
  · have hi : Function.Injective (H * V).toEuclideanLin := by
      rw [hV, hA]
      exact U.subtype_injective.comp e.injective
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] at hi
    exact fun _ _ h => hi (congrArg H.toEuclideanLin h)
  · rw [hV, hA, LinearMap.range_comp, e.range, Submodule.map_top, U.range_subtype]

/-- A nonsingular change of coordinates preserves independence of the directions. -/
theorem transformed_directions_injective (H : Matrix ι ι ℝ) (hH : IsUnit H)
    (V : Matrix ι (Fin k) ℝ) (hV : Function.Injective V.toEuclideanLin) :
    Function.Injective (H * V).toEuclideanLin := by
  have hi : Function.Injective H.toEuclideanLin := by
    intro x y hxy
    exact WithLp.ofLp_injective 2 ((Matrix.mulVec_injective_iff_isUnit.mpr hH)
      (congrArg WithLp.ofLp hxy))
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  exact hi.comp hV

omit [DecidableEq ι] in
/-- Trace equality for a subspace spanned by a specified set of eigenvectors.
The basis can be chosen freely within tied eigenspaces. -/
theorem trace_eigenspace {α : Type*} [Fintype α] [DecidableEq α] [DecidableEq E]
    (T : E →ₗ[ℝ] E) (b : OrthonormalBasis α ℝ E) (a : α → ℝ)
    (heig : ∀ i, T (b i) = a i • b i) (J : Finset α)
    (U : Submodule ℝ E) (hU : U = Submodule.span ℝ (J.image b : Set E)) :
    LinearMap.trace ℝ E (T.comp U.starProjection.toLinearMap) = ∑ i ∈ J, a i := by
  subst U
  rw [← frameProjection_eq_starProjection _ (OrthonormalBasis.span b.orthonormal J)]
  simpa only [OrthonormalBasis.span_apply] using (eigenframe_attains T b a heig J).2

/-- Optimize a share written in trace form over all fixed full-rank direction matrices.
The spectrum is ordered by Mathlib. Both the empty and full model are included. -/
theorem simpleShare_maximum_of_trace (H : Matrix ι ι ℝ) (hH : IsUnit H)
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (hpos : ∀ x, 0 ≤ ⟪x, T x⟫)
    (htr : 0 < LinearMap.trace ℝ E T) (hk : k ≤ Module.finrank ℝ E)
    (s : Matrix ι (Fin k) ℝ → ℝ)
    (hs : ∀ V, s V = LinearMap.trace ℝ E
      (T.comp (LinearMap.range (H * V).toEuclideanLin).starProjection.toLinearMap) /
        LinearMap.trace ℝ E T) :
    IsGreatest {r | ∃ V : Matrix ι (Fin k) ℝ, Function.Injective V.toEuclideanLin ∧ s V = r}
      ((∑ i : Fin (Module.finrank ℝ E) with i.val < k, hT.eigenvalues rfl i) /
        LinearMap.trace ℝ E T) := by
  classical
  constructor
  · let J : Finset (Fin (Module.finrank ℝ E)) := Finset.univ.filter (fun i => i.val < k)
    have hc : J.card = k := by
      rcases hk.eq_or_lt with h | h
      · have hJ : J = Finset.univ := by
          ext i
          simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, h, i.isLt]
        rw [hJ, Finset.card_univ, Fintype.card_fin, h]
      · let cut : Fin (Module.finrank ℝ E) := ⟨k, h⟩
        have hJ : J = Finset.Iio cut := by ext i; simp [J, cut, Fin.lt_def]
        simp [hJ, Fin.card_Iio, cut]
    let b := hT.eigenvectorBasis rfl
    let U := Submodule.span ℝ (J.image b : Set E)
    have hU : Module.finrank ℝ U = k := by
      rw [Module.finrank_eq_card_basis (OrthonormalBasis.span b.orthonormal J).toBasis,
        Fintype.card_coe, hc]
    obtain ⟨V, hi, he⟩ := realize_predictor_space H hH U hU
    refine ⟨V, hi, ?_⟩
    rw [hs]
    exact congrArg (fun z : ℝ => z / LinearMap.trace ℝ E T)
      (trace_eigenspace T b _ (hT.apply_eigenvectorBasis rfl) J _ he)
  · rintro r ⟨V, hi, rfl⟩
    rw [hs]
    apply div_le_div_of_nonneg_right _ htr.le
    let U := LinearMap.range (H * V).toEuclideanLin
    have hU : Module.finrank ℝ U = k := by
      rw [LinearMap.finrank_range_of_inj (transformed_directions_injective H hH V hi),
        finrank_euclideanSpace, Fintype.card_fin]
    exact ky_fan_top_k T hT hpos U ((stdOrthonormalBasis ℝ U).reindex (finCongr hU)) hk

/-- Matrix and operator conventions give the same trace. -/
theorem trace_euclidean (A : Matrix ι ι ℝ) :
    LinearMap.trace ℝ E A.toEuclideanLin = A.trace := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]

local instance approximationContinuousENorm : ContinuousENorm (Matrix ι ι ℝ) :=
  inferInstanceAs (ContinuousENorm (ι → ι → ℝ))

/-- Integrating a fixed bilinear form after a fixed linear transformation. -/
theorem expected_transformed_inner (μ : Measure X) (β : X → ι → ℝ)
    (h2 : Integrable (fun ω => Matrix.vecMulVec (β ω) (β ω)) μ)
    (H : Matrix ι ι ℝ) (L : E →ₗ[ℝ] E) :
    (∫ ω, ⟪L (WithLp.toLp 2 (H *ᵥ β ω)), WithLp.toLp 2 (H *ᵥ β ω)⟫ ∂μ) =
      LinearMap.trace ℝ E ((H * secondMoment μ β * Hᵀ).toEuclideanLin.comp L) := by
  obtain ⟨P, rfl⟩ := Matrix.toEuclideanLin.surjective L
  have hi (w : ι → ℝ) :
      ⟪P.toEuclideanLin (WithLp.toLp 2 (H *ᵥ w)), WithLp.toLp 2 (H *ᵥ w)⟫ =
      w ⬝ᵥ ((Hᵀ * P * H) *ᵥ w) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
    exact dotProduct_comm _ _
  simp_rw [hi]
  rw [expected_quadratic_form μ β h2]
  have ht : (H * secondMoment μ β * Hᵀ).toEuclideanLin.comp P.toEuclideanLin =
      (H * secondMoment μ β * Hᵀ * P).toEuclideanLin :=
    (Matrix.toLpLin_mul_same 2 _ _).symm
  rw [ht, trace_euclidean, Matrix.mul_assoc (Hᵀ * P), Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- A fixed model fits in the range of HV. With Ψ = HᵀH this uses the
population covariance metric. The prior average precedes division. -/
@[expose] noncomputable def simpleShare (μ : Measure X) (β : X → ι → ℝ)
    (H : Matrix ι ι ℝ) (V : Matrix ι (Fin k) ℝ) : ℝ :=
  (∫ ω, ‖(LinearMap.range (H * V).toEuclideanLin).starProjection
    (WithLp.toLp 2 (H *ᵥ β ω))‖ ^ 2 ∂μ) /
  (∫ ω, ‖WithLp.toLp 2 (H *ᵥ β ω)‖ ^ 2 ∂μ)

/-- The population share equals its trace representation for the actual coefficient prior. -/
theorem simpleShare_eq_trace (μ : Measure X) (β : X → ι → ℝ)
    (h2 : Integrable (fun ω => Matrix.vecMulVec (β ω) (β ω)) μ)
    (H : Matrix ι ι ℝ) (V : Matrix ι (Fin k) ℝ) :
    simpleShare μ β H V =
      LinearMap.trace ℝ E ((H * secondMoment μ β * Hᵀ).toEuclideanLin.comp
        (LinearMap.range (H * V).toEuclideanLin).starProjection.toLinearMap) /
      LinearMap.trace ℝ E (H * secondMoment μ β * Hᵀ).toEuclideanLin := by
  let U := LinearMap.range (H * V).toEuclideanLin
  have hu (v : E) : ‖U.starProjection v‖ ^ 2 = ⟪U.starProjection v, v⟫ := by
    have hz := U.starProjection_inner_eq_zero v _ (U.starProjection_apply_mem v)
    rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero, real_inner_comm] at hz
    exact hz.symm
  have hd := expected_transformed_inner μ β h2 H LinearMap.id
  simp only [LinearMap.id_apply, real_inner_self_eq_norm_sq, LinearMap.comp_id] at hd
  unfold simpleShare
  rw [hd]
  congr 1
  refine Eq.trans ?_ (expected_transformed_inner μ β h2 H U.starProjection.toLinearMap)
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => hu _)

omit [DecidableEq ι] in
/-- Positivity of the predictive content matrix follows from the prior itself. -/
theorem predictive_content_posSemidef (μ : Measure X) (β : X → ι → ℝ)
    (h2 : Integrable (fun ω => Matrix.vecMulVec (β ω) (β ω)) μ)
    (H : Matrix ι ι ℝ) : (H * secondMoment μ β * Hᵀ).PosSemidef := by
  have hp : (secondMoment μ β).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
    · let F : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
        { toFun := Matrix.transpose
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      have ht := F.toContinuousLinearMap.integral_comp_comm h2
      change (∫ ω, (Matrix.vecMulVec (β ω) (β ω))ᵀ ∂μ) = (secondMoment μ β)ᵀ at ht
      apply Matrix.isHermitian_iff_isSymm.mpr
      change (secondMoment μ β)ᵀ = secondMoment μ β
      simpa only [Matrix.transpose_vecMulVec, secondMoment] using ht.symm
    · intro w
      let F : Matrix ι ι ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun A => star w ⬝ᵥ (A *ᵥ w)
          map_add' := by intros; simp [Matrix.add_mulVec, dotProduct_add]
          map_smul' := by intros; simp [Matrix.smul_mulVec, dotProduct_smul] }
      have hf := F.toContinuousLinearMap.integral_comp_comm h2
      change (∫ ω, star w ⬝ᵥ (Matrix.vecMulVec (β ω) (β ω) *ᵥ w) ∂μ) =
        star w ⬝ᵥ (secondMoment μ β *ᵥ w) at hf
      rw [← hf]
      apply integral_nonneg
      intro ω
      have hω : (Matrix.vecMulVec (β ω) (β ω)).PosSemidef := by
        simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (β ω)
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hω).2 w
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hp.mul_mul_conjTranspose_same H

/-- The largest ratio of expected fitted energy to expected total energy
over ex ante directions. The nonsingular factor H satisfies Ψ = HᵀH. -/
theorem simpleShare_maximum (μ : Measure X) (β : X → ι → ℝ)
    (h2 : Integrable (fun ω => Matrix.vecMulVec (β ω) (β ω)) μ)
    (H : Matrix ι ι ℝ) (hH : IsUnit H)
    (htr : 0 < (H * secondMoment μ β * Hᵀ).trace)
    (hk : k ≤ Module.finrank ℝ E) :
    let T := (H * secondMoment μ β * Hᵀ).toEuclideanLin
    let hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (predictive_content_posSemidef μ β h2 H).isHermitian
    IsGreatest {r | ∃ V : Matrix ι (Fin k) ℝ, Function.Injective V.toEuclideanLin ∧
        simpleShare μ β H V = r}
      ((∑ i : Fin (Module.finrank ℝ E) with i.val < k, hT.eigenvalues rfl i) /
        LinearMap.trace ℝ E T) := by
  intro T hT
  have hp : ∀ x, 0 ≤ ⟪x, T x⟫ := by
    intro x
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simpa only [star_trivial] using!
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp (predictive_content_posSemidef μ β h2 H)).2 x.ofLp
  exact simpleShare_maximum_of_trace H hH T hT hp
    (by rw [trace_euclidean]; exact htr) hk _ (simpleShare_eq_trace μ β h2 H)

/-- If the transformed directions span any specified eigenvectors of the content
matrix, their expected share is exactly the corresponding spectral fraction. -/
theorem simpleShare_eigenspace [DecidableEq E] {α : Type*} [Fintype α] [DecidableEq α]
    (μ : Measure X) (β : X → ι → ℝ)
    (h2 : Integrable (fun ω => Matrix.vecMulVec (β ω) (β ω)) μ)
    (H : Matrix ι ι ℝ) (V : Matrix ι (Fin k) ℝ)
    (b : OrthonormalBasis α ℝ E) (a : α → ℝ)
    (heig : ∀ i, (H * secondMoment μ β * Hᵀ).toEuclideanLin (b i) = a i • b i)
    (J : Finset α)
    (hU : LinearMap.range (H * V).toEuclideanLin = Submodule.span ℝ (J.image b : Set E))
    (htr : 0 < (H * secondMoment μ β * Hᵀ).trace) :
    simpleShare μ β H V = (∑ i ∈ J, a i) / (H * secondMoment μ β * Hᵀ).trace ∧
      0 < ∫ ω, ‖WithLp.toLp 2 (H *ᵥ β ω)‖ ^ 2 ∂μ := by
  constructor
  · rw [simpleShare_eq_trace μ β h2 H V, trace_euclidean]
    exact congrArg (fun z : ℝ => z / (H * secondMoment μ β * Hᵀ).trace)
      (trace_eigenspace _ b a heig J _ hU)
  · have hd := expected_transformed_inner μ β h2 H LinearMap.id
    simp only [LinearMap.id_apply, real_inner_self_eq_norm_sq, LinearMap.comp_id,
      trace_euclidean] at hd
    exact hd.symm ▸ htr

end ResidualComplexity
