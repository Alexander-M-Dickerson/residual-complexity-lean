import ResidualComplexity.Centered
import ResidualComplexity.Returns

open MeasureTheory ProbabilityTheory ResidualComplexity
open scoped BigOperators RealInnerProductSpace Matrix

section
variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {X Y : Ω → ℝ} {S : ι → Ω → ℝ}

example (hX : MemLp X 2 P) :
    centeredL2 hX = hX.toLp X - (∫ ω, X ω ∂P) • intercept P := rfl

example (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ⟪centeredL2 hX, centeredL2 hY⟫ =
      ∫ ω, (X ω - ∫ z, X z ∂P) * (Y ω - ∫ z, Y z ∂P) ∂P :=
  centered_inner hX hY

example [Fintype ι] (hS : ∀ i, MemLp (S i) 2 P) (hY : MemLp Y 2 P) :
    let A := insert (intercept P) (Set.range (fun i => (hS i).toLp (S i)))
    letI : FiniteDimensional ℝ (Submodule.span ℝ A) :=
      FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).insert _)
    regressionFit hS hY = (Submodule.span ℝ A).starProjection (hY.toLp Y) := rfl

example [Fintype ι] [DecidableEq ι] [Nonempty ι] (hS : ∀ i, MemLp (S i) 2 P)
    (hY : MemLp Y 2 P) (hy : 0 < Var[Y; P]) :
    (∑ i, cov[S i, Y; P] ^ 2 / Var[Y; P]) ≤
      largestEigenvalue (Matrix.isHermitian_gram ℝ (fun i => centeredL2 (hS i))) *
        (Var[⇑(regressionFit hS hY); P] / Var[Y; P]) :=
  (population_redundancy hS hY hy).1

example (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hx : Var[X; P] = 1) :
    ‖(Submodule.span ℝ {centeredL2 hX}).starProjection (centeredL2 hY)‖ ^ 2 /
        Var[Y; P] = cov[X, Y; P] ^ 2 / Var[Y; P] :=
  standardized_share hX hY hx

example [Fintype ι] (hS : ∀ i, MemLp (S i) 2 P) (w : ι → ℝ) :
    Var[fun ω => ∑ i, w i * S i ω; P] =
      w ⬝ᵥ (Matrix.gram ℝ (fun i => centeredL2 (hS i)) *ᵥ w) :=
  (portfolio_moments hS w).2

example [Fintype ι] (hS : ∀ i, MemLp (S i) 2 P) (hX : MemLp X 2 P)
    (hx : (∫ ω, X ω ∂P) ≠ 0) (hprice : ∀ i, (∫ ω, X ω * S i ω ∂P) = 0)
    (w : ι → ℝ) :
    (∫ ω, ∑ i, w i * S i ω ∂P) ^ 2 ≤
      Var[X; P] / (∫ ω, X ω ∂P)^2 * Var[fun ω => ∑ i, w i * S i ω; P] := by
  rw [(portfolio_moments hS w).1, (portfolio_moments hS w).2]
  exact pricing_kernel_bound hS hX hx hprice w

example [Fintype ι] [DecidableEq ι] (hS : ∀ i, MemLp (S i) 2 P)
    (hY : MemLp Y 2 P) (hcov : ∀ i j, cov[S i, S j; P] = if i = j then 1 else 0) :
    (∑ i, cov[S i, Y; P] ^ 2 / Var[Y; P]) = Var[⇑(regressionFit hS hY); P] / Var[Y; P] :=
  orthogonal_shares hS hY hcov

-- Taking the covariance matrix to be the identity in one dimension
-- identifies the simple regression share with its squared covariance ratio.
example (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hx : Var[X; P] = 1) :
    cov[X, Y; P] ^ 2 / Var[Y; P] =
      Var[⇑(regressionFit (fun _ : Unit => hX) hY); P] / Var[Y; P] := by
  simpa using orthogonal_shares (fun _ : Unit => hX) hY
    (fun _ _ => by simp [covariance_self hX.aemeasurable, hx])

example [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hS : ∀ i, MemLp (S i) 2 P) (hY : MemLp Y 2 P) (hy : 0 < Var[Y; P])
    (hunit : ∀ i, Var[S i; P] = 1) (θ L : ℝ) (hθ : 0 < θ)
    (hL : largestEigenvalue (Matrix.isHermitian_gram ℝ (fun i => centeredL2 (hS i))) ≤ L)
    (hp : 0 < Var[⇑(regressionFit hS hY); P] / Var[Y; P])
    (s : Finset ι) (hs : ∀ i ∈ s,
      θ * (Var[⇑(regressionFit hS hY); P] / Var[Y; P]) ≤ cov[S i, Y; P]^2 / Var[Y; P]) :
    (s.card : ℝ) ≤ L / θ := by
  refine signal_count hS hY hy hunit θ L hθ hL hp s ?_
  intro i hi
  rw [standardized_share _ _ (hunit i)]
  exact hs i hi

-- Apply Proposition 1 directly to the means and covariance of random returns.
example [Fintype ι] [DecidableEq ι] [Nonempty ι] (hS : ∀ i, MemLp (S i) 2 P)
    (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ w : ι → ℝ, (∫ ω, ∑ i, w i * S i ω ∂P) ^ 2 ≤
      r ^ 2 * Var[fun ω => ∑ i, w i * S i ω; P]) :
    (∑ i, (∫ ω, S i ω ∂P) ^ 2) ≤
      largestEigenvalue (Matrix.isHermitian_gram ℝ (fun i => centeredL2 (hS i))) * r ^ 2 := by
  refine premium_norm_bound _ _ (Matrix.posSemidef_gram ℝ _) _ (pow_nonneg hr 2) ?_
  intro w
  rw [← (portfolio_moments hS w).1, ← (portfolio_moments hS w).2]
  exact h w

end

section
variable {ι : Type*} [Fintype ι]

example (μ : ι → ℝ) (C : Matrix ι ι ℝ) (B : ℝ) :
    squaredSharpeSup μ C B ↔
      (∀ w, w ⬝ᵥ (C *ᵥ w) = 0 → w ⬝ᵥ μ = 0) ∧
      IsLUB (insert 0 {r | ∃ w, 0 < w ⬝ᵥ (C *ᵥ w) ∧ r = (w ⬝ᵥ μ)^2 / (w ⬝ᵥ (C *ᵥ w))}) B :=
  Iff.rfl

example [DecidableEq ι] [Nonempty ι] (μ : ι → ℝ) (C : Matrix ι ι ℝ)
    (hC : C.PosSemidef) (B : ℝ) (h : squaredSharpeSup μ C B) :
    ∑ i, (μ i)^2 ≤ largestEigenvalue hC.1 * B := premium_bound_of_sup μ C hC B h

example (μ d : ι → ℝ) (C : Matrix ι ι ℝ) (hd : ∀ i, d i ≠ 0) (B : ℝ)
    (h : AllPortfolioSharpeBound μ C B) :
    AllPortfolioSharpeBound (fun i => d i * μ i) (Matrix.of fun i j => d i * C i j * d j) B :=
  (scaled_sharpe_iff μ d C hd B).mpr h

example (μ : ℕ → ℝ) (C : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hC : ∀ n, (C n).PosSemidef) (L B ε : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hl : ∀ n, largestEigenvalue (hC n).1 ≤ L)
    (hs : ∀ n, AllPortfolioSharpeBound (fun i => μ i.val) (C n) B) (he : 0 < ε) :
    {i | ε ≤ |μ i|}.Finite ∧ ({i | ε ≤ |μ i|}.ncard : ℝ) ≤ L * B / ε^2 :=
  (infinite_premia μ C hC L B hL hB hl hs).2.2 ε he

example (μ : ι → ℝ) (C : Matrix ι ι ℝ) (hC : C.PosSemidef)
    (r : ℝ) (hr : 0 ≤ r) (h : AllPortfolioSharpeBound μ C (r ^ 2))
    (w : ι → ℝ) (hw : 0 < w ⬝ᵥ (C *ᵥ w)) :
    (w ⬝ᵥ μ) / Real.sqrt (w ⬝ᵥ (C *ᵥ w)) ≤ r :=
  ((ordinary_sharpe_iff μ C hC r hr).mp h).2 w hw

example [DecidableEq ι] [Nonempty ι] (μ : ι → ℝ) (C : Matrix ι ι ℝ) (hC : C.PosSemidef)
    (B δ ε : ℝ) (hB : 0 ≤ B) (hδ : 0 < δ) (hε : 0 < ε)
    (hs : AllPortfolioSharpeBound μ C B) (s : Finset ι)
    (hsμ : ∀ i ∈ s, ε ≤ |μ i|) (hδs : δ * Fintype.card ι ≤ (s.card : ℝ)) :
    δ * ε ^ 2 * Fintype.card ι / B ≤ largestEigenvalue hC.1 :=
  (premium_spike μ C hC B δ ε hB hδ hε hs s hsμ hδs).2

example [DecidableEq ι] [Nonempty ι] (C : Matrix ι ι ℝ) (hC : C.IsHermitian) :
    ∃ w : ι → ℝ, (∑ i, (w i) ^ 2) = 1 ∧
      w ⬝ᵥ (C *ᵥ w) = largestEigenvalue hC := rayleigh_attained C hC

-- No risky opportunities and no premia.
example : squaredSharpeSup (0 : ι → ℝ) 0 0 := by
  simpa using (tangency_attains (0 : ι → ℝ) 0 0 Matrix.PosSemidef.zero (by simp)).1

-- A deterministic nonzero premium rules out every finite supremum.
example (b : ℝ) : ¬ squaredSharpeSup (![1] : Fin 1 → ℝ) 0 b := by
  intro h
  have hn := h.1 ![1] (by simp)
  norm_num [dotProduct] at hn

-- One risky asset and one redundant deterministic zero return.
example : squaredSharpeSup ![2, 0] (Matrix.diagonal ![1, 0]) 4 := by
  have hC : (Matrix.diagonal (![1, 0] : Fin 2 → ℝ)).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num
  have h := (tangency_attains ![2, 0] ![2, 0] _ hC (by
    ext i
    fin_cases i <;> norm_num [Matrix.mulVec_diagonal])).1
  norm_num [dotProduct, Fin.sum_univ_two] at h
  exact h

end
