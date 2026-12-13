module
public import ResidualComplexity.Spectral
public import ResidualComplexity.Portfolio
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.L2Space

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace Matrix

namespace ResidualComplexity

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {X Y : Ω → ℝ} {S : ι → Ω → ℝ}

/-- Constant regressor in the population regression. -/
@[expose] noncomputable def intercept (P : Measure Ω) [IsProbabilityMeasure P] : Lp ℝ 2 P :=
  (memLp_const (1 : ℝ)).toLp (fun _ => 1)

/-- A square-integrable variable minus its population mean. -/
@[expose] noncomputable def centeredL2 (hX : MemLp X 2 P) : Lp ℝ 2 P :=
  hX.toLp X - (∫ ω, X ω ∂P) • intercept P

theorem centeredL2_ae (hX : MemLp X 2 P) :
    ⇑(centeredL2 hX) =ᵐ[P] fun ω => X ω - ∫ z, X z ∂P := by
  unfold centeredL2
  refine (Lp.coeFn_sub _ _).trans ?_
  filter_upwards [hX.coeFn_toLp, Lp.coeFn_smul (∫ ω, X ω ∂P) (intercept P),
    (memLp_const (μ := P) (p := 2) (1 : ℝ)).coeFn_toLp] with ω hx hs hc
  rw [Pi.sub_apply, hx, hs, Pi.smul_apply]
  simp [intercept]

theorem centered_inner (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ⟪centeredL2 hX, centeredL2 hY⟫ = cov[X, Y; P] := by
  rw [L2.inner_def, covariance]
  apply integral_congr_ae
  filter_upwards [centeredL2_ae hX, centeredL2_ae hY] with ω hx hy
  simp [hx, hy, RCLike.inner_apply, mul_comm]

theorem centered_norm_sq (hX : MemLp X 2 P) :
    ‖centeredL2 hX‖ ^ 2 = Var[X; P] := by
  rw [← real_inner_self_eq_norm_sq, centered_inner, covariance_self hX.aemeasurable]

theorem intercept_inner (x : Lp ℝ 2 P) :
    ⟪intercept P, x⟫ = ∫ ω, x ω ∂P := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards with ω
  simp [intercept, RCLike.inner_apply]

/-- Population regression on the original variables and a constant. -/
@[expose] noncomputable def regressionFit [Fintype ι] (hS : ∀ i, MemLp (S i) 2 P)
    (hY : MemLp Y 2 P) : Lp ℝ 2 P :=
  let A := insert (intercept P) (Set.range (fun i => (hS i).toLp (S i)))
  letI : FiniteDimensional ℝ (Submodule.span ℝ A) :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).insert _)
  (Submodule.span ℝ A).starProjection (hY.toLp Y)

/-- Each entry of the Gram matrix is the corresponding population covariance. -/
theorem centered_gram (hS : ∀ i, MemLp (S i) 2 P) (i j : ι) :
    Matrix.gram ℝ (fun k => centeredL2 (hS k)) i j = cov[S i, S j; P] :=
  centered_inner (hS i) (hS j)

/-- Centering the fitted response commutes with projection because the
population regression contains the constant regressor. -/
theorem centered_regression [Fintype ι] (hS : ∀ i, MemLp (S i) 2 P) (hY : MemLp Y 2 P) :
    let A := insert (intercept P) (Set.range (fun i => (hS i).toLp (S i)))
    letI : FiniteDimensional ℝ (Submodule.span ℝ A) :=
      FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).insert _)
    (Submodule.span ℝ A).starProjection (centeredL2 hY) =
      centeredL2 (Lp.memLp (regressionFit hS hY)) := by
  let A := insert (intercept P) (Set.range (fun i => (hS i).toLp (S i)))
  let K := Submodule.span ℝ A
  let _ : FiniteDimensional ℝ K :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).insert _)
  have hc : intercept P ∈ K := Submodule.subset_span (Set.mem_insert _ _)
  have hm : (∫ ω, (regressionFit hS hY) ω ∂P) = ∫ ω, Y ω ∂P := by
    rw [← intercept_inner, ← integral_congr_ae hY.coeFn_toLp, ← intercept_inner]
    have h := K.starProjection_inner_eq_zero (hY.toLp Y) _ hc
    rw [inner_sub_left, sub_eq_zero, real_inner_comm, real_inner_comm _ (K.starProjection _)] at h
    exact h.symm
  change K.starProjection (centeredL2 hY) =
      centeredL2 (Lp.memLp (regressionFit hS hY))
  unfold centeredL2
  rw [map_sub, map_smul, K.starProjection_eq_self_iff.mpr hc, Lp.toLp_coeFn, hm]
  rfl

/-- Lemma 1 with actual covariances, variances and an intercept.
The ratio on the right is the variance of the population fit divided by target variance. -/
theorem population_redundancy [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hS : ∀ i, MemLp (S i) 2 P) (hY : MemLp Y 2 P) (hy : 0 < Var[Y; P]) :
    let L := largestEigenvalue (Matrix.isHermitian_gram ℝ (fun i => centeredL2 (hS i)))
    let R2 := Var[⇑(regressionFit hS hY); P] / Var[Y; P]
    (∑ i, cov[S i, Y; P] ^ 2 / Var[Y; P]) ≤ L * R2 ∧ L * R2 ≤ L := by
  let A := insert (intercept P) (Set.range (fun i => (hS i).toLp (S i)))
  let K := Submodule.span ℝ A
  let _ : FiniteDimensional ℝ K :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).insert _)
  have hc : intercept P ∈ K := Submodule.subset_span (Set.mem_insert _ _)
  have hs : ∀ i, centeredL2 (hS i) ∈ K := fun i =>
    K.sub_mem (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) (K.smul_mem _ hc)
  have hn : centeredL2 hY ≠ 0 := by
    intro hz
    rw [← centered_norm_sq hY, hz] at hy
    simp at hy
  have hp : K.starProjection (centeredL2 hY) =
      centeredL2 (Lp.memLp (regressionFit hS hY)) := centered_regression hS hY
  have h := redundancy_projection_ratio (fun i => centeredL2 (hS i)) K hs _ hn
  rw [hp, centered_norm_sq, centered_norm_sq] at h
  simp_rw [centered_inner] at h
  rw [← Finset.sum_div]
  exact h

/-- With one standardized regressor the projection of the centered target
has the individual explained share appearing in Lemma 1. -/
theorem standardized_share (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hx : Var[X; P] = 1) :
    ‖(Submodule.span ℝ {centeredL2 hX}).starProjection (centeredL2 hY)‖ ^ 2 / Var[Y; P] =
      cov[X, Y; P] ^ 2 / Var[Y; P] := by
  rw [Submodule.starProjection_singleton, centered_inner, centered_norm_sq, hx,
      norm_smul, mul_pow, centered_norm_sq, hx]
  simp

/-- Remark 1. A positive joint share is essential when the threshold
is measured as a fraction of that share. -/
theorem signal_count [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hS : ∀ i, MemLp (S i) 2 P) (hY : MemLp Y 2 P) (hy : 0 < Var[Y; P])
    (hunit : ∀ i, Var[S i; P] = 1) (θ L : ℝ) (hθ : 0 < θ)
    (hL : largestEigenvalue (Matrix.isHermitian_gram ℝ (fun i => centeredL2 (hS i))) ≤ L)
    (hp : 0 < Var[⇑(regressionFit hS hY); P] / Var[Y; P])
    (s : Finset ι) (hs : ∀ i ∈ s,
      θ * (Var[⇑(regressionFit hS hY); P] / Var[Y; P]) ≤
        ‖(Submodule.span ℝ {centeredL2 (hS i)}).starProjection (centeredL2 hY)‖ ^ 2 /
          Var[Y; P]) :
    (s.card : ℝ) ≤ L / θ := by
  let R := Var[⇑(regressionFit hS hY); P] / Var[Y; P]
  rw [le_div_iff₀ hθ]
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = ∑ _i ∈ s, θ * R := by simp [mul_assoc, R]
    _ ≤ ∑ i ∈ s, cov[S i, Y; P] ^ 2 / Var[Y; P] := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← standardized_share (hS i) hY (hunit i)]
      exact hs i hi
    _ ≤ ∑ i, cov[S i, Y; P] ^ 2 / Var[Y; P] :=
      Finset.sum_le_univ_sum_of_nonneg (fun i => div_nonneg (sq_nonneg _) hy.le)
    _ ≤ _ := (population_redundancy hS hY hy).1.trans (mul_le_mul_of_nonneg_right hL hp.le)

/-- A square-integrable pricing kernel with nonzero mean bounds the
squared Sharpe ratios of all signed portfolios of priced excess returns. -/
theorem pricing_kernel_bound [Fintype ι] (hS : ∀ i, MemLp (S i) 2 P)
    (hX : MemLp X 2 P) (hx : (∫ ω, X ω ∂P) ≠ 0)
    (hprice : ∀ i, (∫ ω, X ω * S i ω ∂P) = 0) :
    AllPortfolioSharpeBound (fun i => ∫ ω, S i ω ∂P)
      (Matrix.gram ℝ (fun i => centeredL2 (hS i)))
      (Var[X; P] / (∫ ω, X ω ∂P) ^ 2) := by
  intro w
  have hc : ∀ i, ⟪centeredL2 hX, centeredL2 (hS i)⟫ =
      -(∫ ω, X ω ∂P) * (∫ ω, S i ω ∂P) := by
    intro i
    rw [centered_inner, covariance_eq_sub hX (hS i)]
    simp [hprice i]
  have h := inner_sq_le (centeredL2 hX) (∑ i, w i • centeredL2 (hS i))
  rw [inner_sum, centered_norm_sq] at h
  have hcov := Matrix.star_dotProduct_gram_mulVec (fun i => centeredL2 (hS i)) w w
  simp only [star_trivial, real_inner_self_eq_norm_sq] at hcov
  rw [← hcov] at h
  simp_rw [real_inner_smul_right, hc, mul_left_comm (w _), ← Finset.mul_sum,
    mul_pow, neg_sq] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_ne_zero hx), mul_comm]
  exact h

/-- The mean and variance of a signed portfolio are the linear and
quadratic forms used in the Sharpe bounds. -/
theorem portfolio_moments [Fintype ι] (hS : ∀ i, MemLp (S i) 2 P) (w : ι → ℝ) :
    (∫ ω, ∑ i, w i * S i ω ∂P) = w ⬝ᵥ (fun i => ∫ ω, S i ω ∂P) ∧
    Var[fun ω => ∑ i, w i * S i ω; P] =
      w ⬝ᵥ (Matrix.gram ℝ (fun i => centeredL2 (hS i)) *ᵥ w) := by
  constructor
  · rw [integral_finsetSum _ (fun i _ => ((hS i).integrable (by simp)).const_mul (w i))]
    simp [dotProduct, integral_const_mul]
  · rw [variance_fun_sum (fun i => (hS i).const_mul (w i))]
    simp only [covariance_const_mul_left, covariance_const_mul_right, dotProduct, Matrix.mulVec,
      Matrix.gram_apply, centered_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

theorem centered_orthogonal_intercept (hX : MemLp X 2 P) :
    ⟪intercept P, centeredL2 hX⟫ = 0 := by
  rw [intercept_inner, integral_congr_ae (centeredL2_ae hX),
    integral_sub (hX.integrable (by simp)) (integrable_const _)]
  simp

/-- For standardized uncorrelated signals the individual explained
shares sum exactly to the joint share, with a fitted intercept. -/
theorem orthogonal_shares [Fintype ι] [DecidableEq ι]
    (hS : ∀ i, MemLp (S i) 2 P) (hY : MemLp Y 2 P)
    (hcov : ∀ i j, cov[S i, S j; P] = if i = j then 1 else 0) :
    (∑ i, cov[S i, Y; P] ^ 2 / Var[Y; P]) = Var[⇑(regressionFit hS hY); P] / Var[Y; P] := by
  let A := insert (intercept P) (Set.range (fun i => (hS i).toLp (S i)))
  let K := Submodule.span ℝ A
  let _ : FiniteDimensional ℝ K :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).insert _)
  have hc : intercept P ∈ K := Submodule.subset_span (Set.mem_insert _ _)
  have hs : ∀ i, centeredL2 (hS i) ∈ K := fun i =>
    K.sub_mem (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) (K.smul_mem _ hc)
  have hp : K.starProjection (centeredL2 hY) =
      centeredL2 (Lp.memLp (regressionFit hS hY)) := centered_regression hS hY
  let c := fun i => cov[S i, Y; P]
  let p := ∑ i, c i • centeredL2 (hS i)
  have hpK : p ∈ K := K.sum_mem (fun i _ => K.smul_mem _ (hs i))
  have hpi (i : ι) : ⟪centeredL2 (hS i), p⟫ = c i := by
    simp [p, inner_sum, real_inner_smul_right, centered_inner, hcov]
  have hp0 : ⟪intercept P, centeredL2 hY - p⟫ = 0 := by
    simp [p, inner_sub_right, inner_sum, real_inner_smul_right, centered_orthogonal_intercept]
  have ho : K ≤ (Submodule.span ℝ {centeredL2 hY - p})ᗮ := by
    apply Submodule.span_le.mpr
    rintro x (rfl | ⟨i, rfl⟩)
    · exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hp0
    · apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      have hi : ⟪centeredL2 (hS i), centeredL2 hY - p⟫ = 0 := by
        rw [inner_sub_right, centered_inner, hpi, sub_self]
      unfold centeredL2 at hi hp0
      rw [inner_sub_left, real_inner_smul_left, hp0, mul_zero, sub_zero] at hi
      exact hi
  have he : K.starProjection (centeredL2 hY) = p := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hpK
    intro x hx
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (ho hx)
  rw [← Finset.sum_div, ← centered_norm_sq (Lp.memLp _), ← hp, he,
    ← real_inner_self_eq_norm_sq]
  have hp2 : ⟪p,p⟫ = ∑ i, c i ^ 2 := by
    conv_lhs => lhs; unfold p
    simp_rw [sum_inner, real_inner_smul_left, hpi, pow_two]
  rw [hp2]

end ResidualComplexity
