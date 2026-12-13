import ResidualComplexity.VarianceShare

open MeasureTheory ProbabilityTheory ResidualComplexity
open scoped Matrix Matrix.Norms.Elementwise RealInnerProductSpace

section

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X] {k : ℕ}

local instance : ContinuousENorm (Matrix ι ι ℝ) :=
  inferInstanceAs (ContinuousENorm (ι → ι → ℝ))

example (μ : Measure X) (β : X → ι → ℝ) (H : Matrix ι ι ℝ) (V : Matrix ι (Fin k) ℝ) :
    simpleShare μ β H V =
      (∫ ω, ‖(LinearMap.range (H * V).toEuclideanLin).starProjection
        (WithLp.toLp 2 (H *ᵥ β ω))‖ ^ 2 ∂μ) /
        (∫ ω, ‖WithLp.toLp 2 (H *ᵥ β ω)‖ ^ 2 ∂μ) := rfl

example (H : Matrix ι ι ℝ) (V : Matrix ι (Fin k) ℝ) (w : ι → ℝ) :
    populationSlope H V w =
      ((H * V)ᵀ * (H * V))⁻¹ *ᵥ ((H * V)ᵀ *ᵥ (H *ᵥ w)) := rfl

example (H Ψ : Matrix ι ι ℝ) (hH : IsUnit H) (heq : Hᵀ * H = Ψ)
    (V : Matrix ι (Fin k) ℝ) (hV : Function.Injective V.toEuclideanLin) (w : ι → ℝ) :
    ‖(LinearMap.range (H * V).toEuclideanLin).starProjection
      (WithLp.toLp 2 (H *ᵥ w))‖ ^ 2 =
      w ⬝ᵥ ((Ψ * V * (Vᵀ * Ψ * V)⁻¹ * Vᵀ * Ψ) *ᵥ w) :=
  ols_captured_variance Ψ H heq hH V hV w

example (ν : Measure X) (S : X → ι → ℝ)
    (hS : Integrable (fun x => Matrix.vecMulVec (S x) (S x)) ν)
    (H : Matrix ι ι ℝ) (hΨ : Hᵀ * H = secondMoment ν S) (hH : IsUnit H)
    (V : Matrix ι (Fin k) ℝ) (hV : Function.Injective V.toEuclideanLin)
    (b : ι → ℝ) (d : Fin k → ℝ) :
    (∫ x, (S x ⬝ᵥ b - S x ⬝ᵥ (V *ᵥ populationSlope H V b)) ^ 2 ∂ν) ≤
      ∫ x, (S x ⬝ᵥ b - S x ⬝ᵥ (V *ᵥ d)) ^ 2 ∂ν :=
  populationSlope_minimizes ν S hS H hΨ hH V hV b d

example (ν : Measure X) (S : X → ι → ℝ)
    (hS : Integrable (fun x => Matrix.vecMulVec (S x) (S x)) ν)
    (H : Matrix ι ι ℝ) (hΨ : Hᵀ * H = secondMoment ν S) (hH : IsUnit H)
    (V : Matrix ι (Fin k) ℝ) (hV : Function.Injective V.toEuclideanLin)
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (β : Y → ι → ℝ) :
    (∫ ω, (∫ x, (S x ⬝ᵥ (V *ᵥ populationSlope H V (β ω))) ^ 2 ∂ν) ∂μ) /
        (∫ ω, (∫ x, (S x ⬝ᵥ β ω) ^ 2 ∂ν) ∂μ) = simpleShare μ β H V :=
  (simpleShare_eq_population ν S hS H hΨ hH V hV μ β).symm

local notation "E" => EuclideanSpace ℝ ι

example (μ : Measure X) (β : X → ι → ℝ)
    (h2 : Integrable (fun ω => Matrix.vecMulVec (β ω) (β ω)) μ)
    (H : Matrix ι ι ℝ) (hH : IsUnit H)
    (htr : 0 < (H * secondMoment μ β * Hᵀ).trace) (hk : k ≤ Module.finrank ℝ E) :
    let T := (H * secondMoment μ β * Hᵀ).toEuclideanLin
    let hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (predictive_content_posSemidef μ β h2 H).isHermitian
    sSup (modelShares μ β H k) =
      (∑ i : Fin (Module.finrank ℝ E) with i.val < k, hT.eigenvalues rfl i) /
        LinearMap.trace ℝ E T :=
  (simpleShare_maximum μ β h2 H hH htr hk).csSup_eq

example (μ : Measure X) (β : X → ι → ℝ)
    (h2 : Integrable (fun ω => Matrix.vecMulVec (β ω) (β ω)) μ)
    (H : Matrix ι ι ℝ) (hH : IsUnit H) (htr : 0 < (H * secondMoment μ β * Hᵀ).trace) :
    sSup (modelShares μ β H 0) = 0 := by
  have h := (simpleShare_maximum μ β h2 H hH htr (Nat.zero_le _)).csSup_eq
  simpa only [modelShares, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty,
    zero_div] using h

example (Ψ : Matrix ι ι ℝ) (hp : Ψ.PosDef) :
    ∃ H : Matrix ι ι ℝ, H.PosDef ∧ IsUnit H ∧ Hᵀ = H ∧ Hᵀ * H = Ψ ∧ H * Hᵀ = Ψ :=
  covariance_factor_exists Ψ hp

example [DecidableEq E] (μ : Measure X) (β : X → ι → ℝ)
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
    simpleShare μ β H V = sSup (modelShares μ β H k) :=
  principal_attains μ β h2 H hH Ψ hΨ hs htr c hc prior hk V hV b heig hspace

end

section

variable {ι X Y : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X] [MeasurableSpace Y]
    {k : ℕ}
local notation "E" => EuclideanSpace ℝ ι

example (ν : Measure X) (S : X → ι → ℝ) (μ : Measure Y) (β : Y → ι → ℝ)
    (H : Matrix ι ι ℝ) (V : Matrix ι (Fin k) ℝ) :
    varianceShare ν S μ β H V =
      (∫ ω, Var[fun x => S x ⬝ᵥ (V *ᵥ populationSlope H V (β ω)); ν] ∂μ) /
        (∫ ω, Var[fun x => S x ⬝ᵥ β ω; ν] ∂μ) := rfl

example (ν : Measure X) [IsProbabilityMeasure ν]
    (S : X → ι → ℝ) (hS : ∀ i, MemLp (fun x => S x i) 2 ν)
    (h0 : ∀ i, (∫ x, S x i ∂ν) = 0)
    (μ : Measure Y) [IsProbabilityMeasure μ] (β : Y → ι → ℝ)
    (hβ : ∀ i, MemLp (fun ω => β ω i) 2 μ)
    (H : Matrix ι ι ℝ) (hΨ : Hᵀ * H = secondMoment ν S) (hH : IsUnit H)
    (htr : 0 < (secondMoment μ β * secondMoment ν S).trace)
    (hk : k ≤ Module.finrank ℝ E) :
    let T := (H * secondMoment μ β * Hᵀ).toEuclideanLin
    let hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (predictive_content_posSemidef μ β (integrable_second_products μ β hβ) H).isHermitian
    (∫ ω, Var[fun x => S x ⬝ᵥ β ω; ν] ∂μ) = (secondMoment μ β * secondMoment ν S).trace ∧
      IsGreatest {r | ∃ V : Matrix ι (Fin k) ℝ, Function.Injective V.toEuclideanLin ∧
        varianceShare ν S μ β H V = r}
        ((∑ i : Fin (Module.finrank ℝ E) with i.val < k, hT.eigenvalues rfl i) /
          LinearMap.trace ℝ E T) :=
  varianceShare_maximum ν S hS h0 μ β hβ H hΨ hH htr hk

end

