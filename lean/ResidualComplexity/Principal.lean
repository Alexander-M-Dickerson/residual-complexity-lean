module

public import ResidualComplexity.Corollary
public import ResidualComplexity.ApproximationOLS

public section

open MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise RealInnerProductSpace

namespace ResidualComplexity

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X] {k : ℕ}

local notation "E" => EuclideanSpace ℝ ι

/-- The positive covariance root scales every unit eigenvector of the covariance.
The argument also covers repeated eigenvalues. -/
theorem covariance_factor_on_eigenvector (Ψ H : Matrix ι ι ℝ)
    (hΨ : Ψ.PosSemidef) (hH : H.PosDef) (hs : H * H = Ψ)
    (x : E) (hx : ‖x‖ = 1) (a : ℝ) (he : Ψ.toEuclideanLin x = a • x) :
    H.toEuclideanLin x = Real.sqrt a • x := by
  have ha : 0 ≤ a := by
    have hp : 0 ≤ ⟪Ψ.toEuclideanLin x, x⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simpa only [star_trivial] using! (Matrix.posSemidef_iff_dotProduct_mulVec.mp hΨ).2 x.ofLp
    simpa only [he, real_inner_smul_left, real_inner_self_eq_norm_sq, hx, one_pow, mul_one] using hp
  have hpos : (H + Real.sqrt a • (1 : Matrix ι ι ℝ)).PosDef :=
    hH.add_posSemidef (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg a))
  have hinj : Function.Injective (H + Real.sqrt a • (1 : Matrix ι ι ℝ)).toEuclideanLin := by
    intro x y hxy
    exact WithLp.ofLp_injective 2 (hpos.mulVec_injective (congrArg WithLp.ofLp hxy))
  have hsq : H.toEuclideanLin (H.toEuclideanLin x) = a • x := by
    rw [← LinearMap.comp_apply, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same, hs]
    exact he
  apply hinj
  have hid : (1 : Matrix ι ι ℝ).toEuclideanLin = LinearMap.id := Matrix.toLpLin_one _
  simp only [map_add, map_smul, hid, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, hsq, smul_add, smul_smul, Real.mul_self_sqrt ha, add_comm]

/-- An original principal-component subspace is unchanged by the covariance root. -/
theorem principal_space_preserved {α : Type*} [Fintype α] [DecidableEq E]
    (Ψ H : Matrix ι ι ℝ) (hΨ : Ψ.PosSemidef) (hH : H.PosDef) (hs : H * H = Ψ)
    (b : OrthonormalBasis α ℝ E) (a : α → ℝ) (heig : ∀ i, Ψ.toEuclideanLin (b i) = a i • b i)
    (V : Matrix ι (Fin k) ℝ) (hV : Function.Injective V.toEuclideanLin)
    (J : Finset α) (hspace : LinearMap.range V.toEuclideanLin = Submodule.span ℝ (J.image b : Set E)) :
    LinearMap.range (H * V).toEuclideanLin = Submodule.span ℝ (J.image b : Set E) := by
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.range_comp]
    change Submodule.map H.toEuclideanLin (LinearMap.range V.toEuclideanLin) ≤ _
    rw [hspace, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [covariance_factor_on_eigenvector Ψ H hΨ hH hs (b i) (b.orthonormal.1 i) (a i) (heig i)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem b hi))
  · rw [← hspace, LinearMap.finrank_range_of_inj hV,
      LinearMap.finrank_range_of_inj (transformed_directions_injective H hH.isUnit V hV)]

local instance principalContinuousENorm : ContinuousENorm (Matrix ι ι ℝ) :=
  inferInstanceAs (ContinuousENorm (ι → ι → ℝ))

/-- With an isotropic prior, choosing the original leading principal components
attains the largest share among all ex ante models of the same dimension. -/
theorem principal_attains [DecidableEq E] (μ : Measure X) (β : X → ι → ℝ)
    (h2 : Integrable (fun ω => Matrix.vecMulVec (β ω) (β ω)) μ)
    (H : Matrix ι ι ℝ) (hH : H.PosDef) (Ψ : Matrix ι ι ℝ) (hΨ : Ψ.PosSemidef)
    (hs : H * H = Ψ) (htr : 0 < Ψ.trace) (c : ℝ) (hc : 0 < c)
    (prior : secondMoment μ β = c • (1 : Matrix ι ι ℝ))
    (hk : k ≤ Module.finrank ℝ E) (V : Matrix ι (Fin k) ℝ)
    (hV : Function.Injective V.toEuclideanLin)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (heig : ∀ i, Ψ.toEuclideanLin (b i) =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hΨ.isHermitian).eigenvalues rfl i • b i)
    (hspace : LinearMap.range V.toEuclideanLin = Submodule.span ℝ
      ((Finset.univ.filter (fun i : Fin (Module.finrank ℝ E) => i.val < k)).image b : Set E)) :
    simpleShare μ β H V = sSup (modelShares μ β H k) := by
  have ht : Hᵀ = H := Matrix.isHermitian_iff_isSymm.mp hH.isHermitian
  have hroot : H * Hᵀ = Ψ := by rw [ht, hs]
  have hm := isotropic_maximum μ β h2 H hH.isUnit Ψ hΨ hroot htr c hc prior k hk
  let J := Finset.univ.filter (fun i : Fin (Module.finrank ℝ E) => i.val < k)
  have hr := principal_space_preserved Ψ H hΨ hH hs b _ heig V hV J hspace
  rw [hm.csSup_eq, simpleShare_eq_trace μ β h2, prior, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, hroot, map_smul, share_scale_invariant _ _ c hc.ne',
    trace_euclidean]
  exact congrArg (fun r : ℝ => r / Ψ.trace) (trace_eigenspace _ b _ heig J _ hr)

end ResidualComplexity

