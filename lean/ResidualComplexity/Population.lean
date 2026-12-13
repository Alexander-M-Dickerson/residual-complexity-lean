module
public import ResidualComplexity.Projection
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Matrix.Normed

public section

open scoped BigOperators Matrix Matrix.Norms.Elementwise
open MeasureTheory

namespace ResidualComplexity

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]

local instance : ContinuousENorm (Matrix ι ι ℝ) :=
  inferInstanceAs (ContinuousENorm (ι → ι → ℝ))

/-- Second moment of a finite-dimensional random coefficient vector.
This is E[xx'], not a centered covariance unless the mean is zero. -/
@[expose] noncomputable def secondMoment (μ : Measure X) (x : X → ι → ℝ) : Matrix ι ι ℝ :=
  ∫ ω, Matrix.vecMulVec (x ω) (x ω) ∂μ

/-- The quadratic-form expectation/trace identity, for an arbitrary measure
and an integrable coefficient second-moment matrix. This covers nonzero
coefficient means because it uses the second moment, not covariance. -/
theorem expected_quadratic_form (μ : Measure X) (x : X → ι → ℝ)
    (h2 : Integrable (fun ω => Matrix.vecMulVec (x ω) (x ω)) μ)
    (Q : Matrix ι ι ℝ) :
    (∫ ω, x ω ⬝ᵥ (Q *ᵥ x ω) ∂μ) = (Q * secondMoment μ x).trace := by
  let Φ : Matrix ι ι ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun B => (Q * B).trace
      map_add' := by intro A B; simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := by intro c B; simp [Matrix.trace_smul] }
  let L : Matrix ι ι ℝ →L[ℝ] ℝ := Φ.toContinuousLinearMap
  have h := L.integral_comp_comm h2
  change (∫ ω, (Q * Matrix.vecMulVec (x ω) (x ω)).trace ∂μ) =
    (Q * secondMoment μ x).trace at h
  simpa only [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] using h

/-- Total expected squared coefficient energy is the trace of its second moment. -/
theorem expected_total_energy (μ : Measure X) (x : X → ι → ℝ)
    (h2 : Integrable (fun ω => Matrix.vecMulVec (x ω) (x ω)) μ) :
    (∫ ω, ∑ i, (x ω i) ^ 2 ∂μ) = (secondMoment μ x).trace := by
  simpa [dotProduct, pow_two] using expected_quadratic_form μ x h2 (1 : Matrix ι ι ℝ)

omit [DecidableEq ι] in
/-- Squared projected energy equals the quadratic form of a symmetric
idempotent projection; no inverse or full-rank predictor matrix is needed. -/
theorem projection_energy_identity (P : Matrix ι ι ℝ)
    (htrans : P.transpose = P) (hidem : P * P = P) (x : ι → ℝ) :
    ∑ i, (P *ᵥ x) i ^ 2 = x ⬝ᵥ (P *ᵥ x) := by
  have h := Matrix.dotProduct_transpose_mulVec P x (P *ᵥ x)
  rw [htrans, Matrix.mulVec_mulVec, hidem] at h
  simpa only [dotProduct, pow_two] using h.symm

/-- Expected captured energy is tr(P Ω), the exact population identity
needed before applying Ky Fan. Ω here is the actual second moment of x. -/
theorem expected_projected_energy (μ : Measure X) (x : X → ι → ℝ)
    (h2 : Integrable (fun ω => Matrix.vecMulVec (x ω) (x ω)) μ)
    (P : Matrix ι ι ℝ) (htrans : P.transpose = P) (hidem : P * P = P) :
    (∫ ω, ∑ i, (P *ᵥ x ω) i ^ 2 ∂μ) = (P * secondMoment μ x).trace := by
  simp_rw [projection_energy_identity P htrans hidem]
  exact expected_quadratic_form μ x h2 P

/-- Transporting a coefficient prior through a deterministic linear map
transforms its second moment by G B G'. With symmetric G=Ψ^(1/2), this is
the manuscript's Ω=Ψ^(1/2) B Ψ^(1/2) identity. -/
theorem secondMoment_linear_image (μ : Measure X) (x : X → ι → ℝ)
    (h2 : Integrable (fun ω => Matrix.vecMulVec (x ω) (x ω)) μ)
    (G : Matrix ι ι ℝ) :
    secondMoment μ (fun ω => G *ᵥ x ω) = G * secondMoment μ x * G.transpose := by
  let Φ : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
    { toFun := fun B => G * B * G.transpose
      map_add' := by intro A B; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intro c B; simp }
  let L : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ := Φ.toContinuousLinearMap
  have h := L.integral_comp_comm h2
  change (∫ ω, G * Matrix.vecMulVec (x ω) (x ω) * G.transpose ∂μ) =
    G * secondMoment μ x * G.transpose at h
  simpa only [secondMoment, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.vecMul_transpose] using h

end ResidualComplexity
