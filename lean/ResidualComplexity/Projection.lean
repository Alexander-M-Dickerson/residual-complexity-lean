module
public import ResidualComplexity.Spectral
public import Mathlib.Analysis.InnerProductSpace.Trace

public section

open scoped BigOperators RealInnerProductSpace

namespace ResidualComplexity

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [Fintype ι] [Fintype κ]

/-- The linear projector associated with an orthonormal frame. -/
@[expose] noncomputable def frameProjection (v : κ → H) : H →ₗ[ℝ] H :=
  ∑ j, (InnerProductSpace.rankOne ℝ (v j) (v j)).toLinearMap

omit [FiniteDimensional ℝ H] in
theorem frameProjection_apply (v : κ → H) (x : H) :
    frameProjection v x = ∑ j, ⟪v j, x⟫ • v j := by
  simp [frameProjection]

theorem trace_frameProjection (T : H →ₗ[ℝ] H) (v : κ → H) :
    LinearMap.trace ℝ H (T.comp (frameProjection v)) = ∑ j, ⟪v j, T (v j)⟫ := by
  have hrank : ∀ x y : H,
      T.comp (InnerProductSpace.rankOne ℝ x y).toLinearMap =
      (InnerProductSpace.rankOne ℝ (T x) y).toLinearMap := by
    intro x y
    ext z
    simp
  have hsum : T.comp (frameProjection v) =
      ∑ j, T.comp (InnerProductSpace.rankOne ℝ (v j) (v j)).toLinearMap := by
    ext x
    simp [frameProjection]
  rw [hsum, map_sum]
  simp_rw [hrank, InnerProductSpace.trace_rankOne]

omit [FiniteDimensional ℝ H] in
theorem frameProjection_eq_starProjection (K : Submodule ℝ H)
    [K.HasOrthogonalProjection] (v : OrthonormalBasis κ ℝ K) :
    frameProjection (fun j => (v j : H)) = K.starProjection.toLinearMap := by
  ext x
  simp [frameProjection_apply, Submodule.starProjection_apply,
    v.orthogonalProjectionOnto_apply_eq_sum]

/-- Trace form of Ky Fan's inequality for an actual orthogonal projection.
This is the spectral inequality used in Proposition 2's population argument. -/
theorem ky_fan_projection [DecidableEq ι]
    (T : H →ₗ[ℝ] H) (b : OrthonormalBasis ι ℝ H) (a : ι → ℝ)
    (heig : ∀ i, T (b i) = a i • b i)
    (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (v : OrthonormalBasis κ ℝ K)
    (s : Finset ι) (t : ℝ) (hcard : s.card = Fintype.card κ)
    (htop : ∀ i ∈ s, t ≤ a i) (hrest : ∀ i ∉ s, a i ≤ t) :
    LinearMap.trace ℝ H (T.comp K.starProjection.toLinearMap) ≤ ∑ i ∈ s, a i := by
  rw [← frameProjection_eq_starProjection K v, trace_frameProjection]
  apply ky_fan_frame T b a heig (fun j => (v j : H))
    (v.orthonormal.comp_linearIsometry K.subtypeₗᵢ) s t hcard htop hrest

/-- The population share bound in trace notation, conditional only on a
positive total trace and the eigenbasis/top-set specifications. -/
theorem projection_share_bound [DecidableEq ι]
    (T : H →ₗ[ℝ] H) (b : OrthonormalBasis ι ℝ H) (a : ι → ℝ)
    (heig : ∀ i, T (b i) = a i • b i)
    (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (v : OrthonormalBasis κ ℝ K)
    (s : Finset ι) (t : ℝ) (hcard : s.card = Fintype.card κ)
    (htop : ∀ i ∈ s, t ≤ a i) (hrest : ∀ i ∉ s, a i ≤ t)
    (htrace : 0 < LinearMap.trace ℝ H T) :
    LinearMap.trace ℝ H (T.comp K.starProjection.toLinearMap) / LinearMap.trace ℝ H T ≤
      (∑ i ∈ s, a i) / LinearMap.trace ℝ H T := by
  exact div_le_div_of_nonneg_right
    (ky_fan_projection T b a heig K v s t hcard htop hrest) htrace.le

/-- Selecting the named eigenvectors actually attains the sum of their
eigenvalues; this verifies attainability, not merely an upper bound. -/
theorem eigenframe_attains [DecidableEq ι]
    (T : H →ₗ[ℝ] H) (b : OrthonormalBasis ι ℝ H) (a : ι → ℝ)
    (heig : ∀ i, T (b i) = a i • b i) (s : Finset ι) :
    Orthonormal ℝ (fun j : s => b j) ∧
    LinearMap.trace ℝ H (T.comp (frameProjection (fun j : s => b j))) =
      ∑ i ∈ s, a i := by
  constructor
  · exact b.orthonormal.comp (fun j : s => (j : ι)) Subtype.val_injective
  · rw [trace_frameProjection]
    simp only [heig, real_inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1, one_pow, mul_one]
    exact Finset.sum_attach s a

/-- Effective-rank bound for any K-dimensional orthogonal projection. -/
theorem projection_dimension_bound
    (T : H →ₗ[ℝ] H) (b : OrthonormalBasis ι ℝ H) (a : ι → ℝ)
    (heig : ∀ i, T (b i) = a i • b i)
    (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (v : OrthonormalBasis κ ℝ K)
    (L : ℝ) (hcap : ∀ i, a i ≤ L) (htrace : 0 < LinearMap.trace ℝ H T) :
    LinearMap.trace ℝ H (T.comp K.starProjection.toLinearMap) / LinearMap.trace ℝ H T ≤
      (Fintype.card κ : ℝ) * L / LinearMap.trace ℝ H T := by
  apply div_le_div_of_nonneg_right _ htrace.le
  rw [← frameProjection_eq_starProjection K v, trace_frameProjection]
  calc
    (∑ j, ⟪(v j : H), T (v j : H)⟫) ≤ ∑ _j : κ, L := by
      apply Finset.sum_le_sum
      intro j _
      have h := quadratic_form_le_eigen_cap T b a heig L hcap (v j : H)
      simpa only [Submodule.norm_coe, v.orthonormal.1, one_pow, mul_one] using h
    _ = _ := by simp

omit [FiniteDimensional ℝ H] in
/-- Multiplying a predictive covariance operator by a common nonzero scalar
does not change its population captured share (the isotropic-prior cancellation). -/
theorem share_scale_invariant (T P : H →ₗ[ℝ] H) (c : ℝ) (hc : c ≠ 0) :
    LinearMap.trace ℝ H ((c • T).comp P) / LinearMap.trace ℝ H (c • T) =
      LinearMap.trace ℝ H (T.comp P) / LinearMap.trace ℝ H T := by
  simp only [LinearMap.smul_comp, map_smul, smul_eq_mul]
  exact mul_div_mul_left _ _ hc

/-- Ky Fan for the actual sorted Mathlib spectrum of a self-adjoint operator;
the orthonormal eigenbasis and spectral expansion are supplied by Mathlib. -/
theorem ky_fan_symmetric_operator
    (T : H →ₗ[ℝ] H) (hT : T.IsSymmetric)
    (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (v : OrthonormalBasis κ ℝ K)
    (s : Finset (Fin (Module.finrank ℝ H))) (t : ℝ)
    (hcard : s.card = Fintype.card κ)
    (htop : ∀ i ∈ s, t ≤ hT.eigenvalues rfl i)
    (hrest : ∀ i ∉ s, hT.eigenvalues rfl i ≤ t) :
    LinearMap.trace ℝ H (T.comp K.starProjection.toLinearMap) ≤
      ∑ i ∈ s, hT.eigenvalues rfl i := by
  exact ky_fan_projection T (hT.eigenvectorBasis rfl) (hT.eigenvalues rfl)
    (hT.apply_eigenvectorBasis rfl) K v s t hcard htop hrest

/-- The literal top-K version for a positive semidefinite self-adjoint
operator, including K=0 and K=the ambient dimension. Eigenvalues are Mathlib's
decreasingly ordered spectrum; no spectral inequality is assumed. -/
theorem ky_fan_top_k {k : ℕ}
    (T : H →ₗ[ℝ] H) (hT : T.IsSymmetric) (hpos : ∀ x, 0 ≤ ⟪x, T x⟫)
    (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (v : OrthonormalBasis (Fin k) ℝ K) (hk : k ≤ Module.finrank ℝ H) :
    LinearMap.trace ℝ H (T.comp K.starProjection.toLinearMap) ≤
      ∑ i : Fin (Module.finrank ℝ H) with i.val < k, hT.eigenvalues rfl i := by
  classical
  let s : Finset (Fin (Module.finrank ℝ H)) := Finset.univ.filter (fun i => i.val < k)
  change _ ≤ ∑ i ∈ s, _
  by_cases hlt : k < Module.finrank ℝ H
  · let cut : Fin (Module.finrank ℝ H) := ⟨k, hlt⟩
    have hs : s = Finset.Iio cut := by
      ext i
      simp [s, cut, Fin.lt_def]
    apply ky_fan_symmetric_operator T hT K v s (hT.eigenvalues rfl cut)
    · simp [hs, Fin.card_Iio, cut]
    · intro i hi
      have hi' : i < cut := by simpa [hs] using hi
      exact hT.eigenvalues_antitone rfl hi'.le
    · intro i hi
      have hi' : cut ≤ i := by simpa [hs] using hi
      exact hT.eigenvalues_antitone rfl hi'
  · have heq : k = Module.finrank ℝ H := le_antisymm hk (Nat.le_of_not_gt hlt)
    have hs : s = Finset.univ := by
      ext i
      simp [s, heq]
    apply ky_fan_symmetric_operator T hT K v s 0
    · simp [hs, heq]
    · intro i _
      have hp := hpos (hT.eigenvectorBasis rfl i)
      simpa [hT.apply_eigenvectorBasis, real_inner_smul_right,
        real_inner_self_eq_norm_sq, (hT.eigenvectorBasis rfl).orthonormal.1] using hp
    · simp [hs]

end ResidualComplexity
