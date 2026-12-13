import ResidualComplexity.RidgeMoment

open Matrix MeasureTheory Filter ResidualComplexity
open scoped Matrix Topology

section

variable {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℝ) (z : ℝ)
  (Ψ : Matrix (Fin P) (Fin P) ℝ) (β : Fin P → ℝ) (η : Fin T → ℝ)

example : ridgeGram X = (T : ℝ)⁻¹ • (Xᵀ * X) := rfl

example : ridgeFit X z η =
    (z • (1 : Matrix (Fin P) (Fin P) ℝ) + (T : ℝ)⁻¹ • (Xᵀ * X))⁻¹ *ᵥ
    ((T : ℝ)⁻¹ • (Xᵀ *ᵥ η)) := rfl

example : ridgeTrace X z Ψ = (P : ℝ)⁻¹ *
    (ridgeGram X * (z • (1 : Matrix (Fin P) (Fin P) ℝ) + ridgeGram X)⁻¹ * Ψ).trace := rfl

example : ridgeSignal X z Ψ β = β ⬝ᵥ ((ridgeGram X *
    (z • (1 : Matrix (Fin P) (Fin P) ℝ) + ridgeGram X)⁻¹ * Ψ) *ᵥ β) := rfl

example : ridgeCross X z Ψ β η = β ⬝ᵥ (Ψ *ᵥ ridgeFit X z η) := rfl

example (s : ℝ) (i j : Fin P) : centeredProduct s β (i,j) =
    β i * β j - if i = j then s else 0 := rfl

example (d e : Fin P × Fin P → ℝ) (i j : Fin P × Fin P) :
    pairedMoments d e i j =
      (if j = i then d i else 0) + (if j = i.swap then e i else 0) := rfl

example (hz : 0 < z) : (z • (1 : Matrix (Fin P) (Fin P) ℝ) + ridgeGram X).PosDef :=
  ridge_posDef X hz

example (hz : 0 < z) : 4 * z * (ridgeFit X z η ⬝ᵥ ridgeFit X z η) ≤
    (T : ℝ)⁻¹ * (η ⬝ᵥ η) := ridge_energy_bound X hz η

example (h : Ψᵀ = Ψ) :
    ridgeFit X z (X *ᵥ β + η) ⬝ᵥ (Ψ *ᵥ β) =
      β ⬝ᵥ ((ridgeGram X * (z • (1 : Matrix (Fin P) (Fin P) ℝ) +
        ridgeGram X)⁻¹ * Ψ) *ᵥ β) +
      β ⬝ᵥ (Ψ *ᵥ ridgeFit X z η) :=
  ridge_score_split X z Ψ h β η

example (hz : 0 < z) (X₀ : Matrix (Fin 1) (Fin 3) ℝ) :
    (z • (1 : Matrix (Fin 3) (Fin 3) ℝ) + ridgeGram X₀).PosDef :=
  ridge_posDef X₀ hz

example : ridgeFit (0 : Matrix (Fin T) (Fin P) ℝ) z η = 0 := by
  simp [ridgeFit]

end

section

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

example {K : ℕ} (a : ℕ → Ω → ℝ) (g : ℕ → Ω → Fin K → ℝ)
    (m : ℝ) (γ : Fin K → ℝ) (F : Matrix (Fin K) (Fin K) ℝ)
    (ha : TendstoInMeasure μ a atTop (fun _ => m))
    (hg : ∀ i, TendstoInMeasure μ (fun n ω => g n ω i) atTop (fun _ => γ i)) :
    TendstoInMeasure μ (fun n ω => a n ω * m + g n ω ⬝ᵥ (F *ᵥ γ))
      atTop (fun _ => m ^ 2 + γ ⬝ᵥ (F *ᵥ γ)) :=
  simple_score_limit μ a g m γ F ha hg

example (S R : ℕ → Ω → ℝ) (m g b ν : ℝ)
    (hs : TendstoInMeasure μ S atTop (fun _ => m ^ 2 + g))
    (hr : TendstoInMeasure μ R atTop (fun _ => b * ν)) :
    TendstoInMeasure μ (fun n ω => S n ω + R n ω) atTop (fun _ => m ^ 2 + g + b * ν) :=
  (hybrid_score_limit μ S R m g b ν hs hr).1

end

example {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (μ : Measure Ω) (ν : Measure Θ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T P : ℕ → ℕ) (X : ∀ n, Ω → Matrix (Fin (T n)) (Fin (P n)) ℝ)
    (η : ∀ n, Ω → Fin (T n) → ℝ) (β : ∀ n, Θ → Fin (P n) → ℝ)
    (Ψ : ∀ n, Matrix (Fin (P n)) (Fin (P n)) ℝ) (b : ℕ → ℝ)
    {z L B C : ℝ} (hz : 0 < z) (hP : Tendsto P atTop atTop)
    (hb : ∀ n, 0 ≤ b n ∧ b n ≤ B)
    (hΨ : ∀ n v, (Ψ n *ᵥ v) ⬝ᵥ (Ψ n *ᵥ v) ≤ L ^ 2 * (v ⬝ᵥ v))
    (hf : ∀ n i j, Integrable (fun t => β n t i * β n t j) ν)
    (hβ : ∀ n i j, (∫ t, β n t i * β n t j ∂ν) =
      ((b n / (P n : ℝ)) • (1 : Matrix (Fin (P n)) (Fin (P n)) ℝ)) i j)
    (hη : ∀ n, Integrable (fun ω => (T n : ℝ)⁻¹ * (η n ω ⬝ᵥ η n ω)) μ)
    (hC : ∀ n, (∫ ω, (T n : ℝ)⁻¹ * (η n ω ⬝ᵥ η n ω) ∂μ) ≤ C)
    (hi : ∀ n, Integrable
      (fun p : Ω × Θ => (ridgeCross (X n p.1) z (Ψ n) (β n p.2) (η n p.1)) ^ 2)
      (μ.prod ν))
    (hpos : ∀ n, 0 < P n) (hSym : ∀ n, (Ψ n)ᵀ = Ψ n)
    {K : ℝ} (hK : 0 ≤ K)
    (d e : ∀ n, Fin (P n) × Fin (P n) → ℝ)
    (hd : ∀ n i, d n i ≤ K / (P n : ℝ) ^ 2)
    (he : ∀ n i, 0 ≤ e n i ∧ e n i ≤ K / (P n : ℝ) ^ 2)
    (hf4 : ∀ n i j, Integrable (fun t => centeredProduct (b n / P n) (β n t) i *
      centeredProduct (b n / P n) (β n t) j) ν)
    (h4 : ∀ n i j, (∫ t, centeredProduct (b n / P n) (β n t) i *
      centeredProduct (b n / P n) (β n t) j ∂ν) = pairedMoments (d n) (e n) i j)
    (hi4 : ∀ n, Integrable (fun p : Ω × Θ => (ridgeSignal (X n p.1) z (Ψ n) (β n p.2) -
      b n * ridgeTrace (X n p.1) z (Ψ n)) ^ 2) (μ.prod ν))
    {bStar νStar : ℝ} (hbStar : Tendsto b atTop (𝓝 bStar))
    (htrace : TendstoInMeasure (μ.prod ν)
      (fun n p => ridgeTrace (X n p.1) z (Ψ n)) atTop (fun _ => νStar)) :
    TendstoInMeasure (μ.prod ν) (fun n p =>
      ridgeFit (X n p.1) z ((X n p.1) *ᵥ (β n p.2) + η n p.1) ⬝ᵥ (Ψ n *ᵥ β n p.2))
      atTop (fun _ => bStar * νStar) :=
  ridge_return_of_trace μ ν T P X η β Ψ b hz hP hb hΨ hf hβ hη hC hi hpos hSym hK
    d e hd he hf4 h4 hi4 hbStar htrace
