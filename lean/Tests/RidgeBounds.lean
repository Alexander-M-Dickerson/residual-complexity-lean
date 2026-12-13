import ResidualComplexity.RidgeBounds

open Matrix MeasureTheory Filter ResidualComplexity
open scoped Matrix Topology

example {T P : ℕ} (X : Matrix (Fin T) (Fin P) ℝ)
    {z : ℝ} (hz : 0 < z) (U : Matrix (Fin P) (Fin P) ℝ) (t : ℝ) :
    let A := ridgeGram X
    let Ψ := U * Uᵀ
    let v := ridgeTrace X z Ψ
    let x := (P : ℝ)⁻¹ * (A * Ψ).trace
    let y := (P : ℝ)⁻¹ * (A * A * Ψ).trace
    let p := (P : ℝ)⁻¹ * Ψ.trace
    2*t*x - t^2*(z*x + y) ≤ v ∧ z*(2*t*p - t^2*(z*p + x)) ≤ p - v :=
  ridge_trace_bounds X hz U t

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T P : ℕ → ℕ)
    (X : ∀ n, Ω → Matrix (Fin (T n)) (Fin (P n)) ℝ)
    (U : ∀ n, Matrix (Fin (P n)) (Fin (P n)) ℝ)
    (E : ℕ → Set Ω) {δ z b ψ ν a k : ℝ}
    (hδ : 0 < δ) (hz : 0 < z) (hb : 0 < b) (ha : 0 < a) (hk : 0 < k)
    (hE : ∀ᶠ n in atTop, δ ≤ μ.real (E n))
    (hψ : Tendsto (fun n => (P n : ℝ)⁻¹ * (U n * (U n)ᵀ).trace) atTop (𝓝 ψ))
    (hν : TendstoInMeasure μ (fun n ω => ridgeTrace (X n ω) z (U n * (U n)ᵀ))
      atTop (fun _ => ν))
    (hm : ∀ᶠ n in atTop, ∀ ω ∈ E n,
      let A := ridgeGram (X n ω)
      let Ψ := U n * (U n)ᵀ
      let x := (P n : ℝ)⁻¹ * (A * Ψ).trace
      let y := (P n : ℝ)⁻¹ * (A * A * Ψ).trace
      let p := (P n : ℝ)⁻¹ * Ψ.trace
      a ≤ x ∧ a ≤ p ∧ z*x + y ≤ k ∧ z*p + x ≤ k) :
    0 < b * ν ∧ b * ν < b * ψ :=
  ridge_trace_strict μ T P X U E hδ hz hb ha hk hE hψ hν hm
