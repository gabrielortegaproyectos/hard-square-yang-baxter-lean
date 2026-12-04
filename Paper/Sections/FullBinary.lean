import Paper.Sections.FaceEquation
import Paper.Sections.AnalyticSlices

namespace Paper.FullBinary

open Paper.FaceEquation

/-- Only the middle face is extended by zero from the seven hard-square faces. -/
abbrev hardSquare {K : Type*} [CommSemiring K] (A B C D : K) : Weight (Fin 2) K :=
  binary (pureFace A B C D)

private def seven {K : Type*} (P : Weight (Fin 2) K) : BinaryWeights K :=
  ![P 0 0 0 0, P 0 0 0 1, P 0 0 1 0, P 0 1 0 0, P 0 1 1 0, P 1 0 0 0, P 1 0 0 1]

/-- The division-free certificate obtained from the twelve boundary equations. -/
private theorem scalar_certificate {K : Type*} [Field K] {A B C D ρ : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0) (hρ : ρ ≠ 0)
    (p r : BinaryWeights K) (x v y u : K)
    (e1 : p 0 * r 3 + D * p 3 * r 4 - ρ * B * p 1 * r 0 = 0)
    (e2 : A * p 0 * r 3 + A * D * p 3 * r 4 - ρ * B * p 6 * r 5 = 0)
    (e3 : B * p 0 * r 5 - ρ * (p 3 * r 0 + A * p 4 * r 3) = 0)
    (e4 : B * p 1 * r 6 - ρ * (D * p 3 * r 0 + A * D * p 4 * r 3) = 0)
    (e5 : B * C * p 5 * r 5 - ρ * (p 3 * r 2 + A * p 4 * r 4) = 0)
    (e6 : B * C * p 6 * r 6 - ρ * (D * p 3 * r 2 + A * D * p 4 * r 4) = 0)
    (e7 : A * D * p 3 * r 2 + A * p 0 * r 0 - ρ * p 5 * r 5 - ρ * A * v * u = 0)
    (e8 : D * p 3 * r 2 + p 0 * r 0 - ρ * p 0 * r 0 - ρ * A * p 2 * r 3 = 0)
    (e9 : B * C * v * u - ρ * B * C * x * y = 0)
    (e10 : B * p 2 * u - ρ * B * C * x * r 1 = 0)
    (e11 : C * v * r 3 - ρ * B * C * p 1 * y = 0)
    (e12 : p 2 * r 3 + D * p 4 * r 4 - ρ * B * C * p 1 * r 1 = 0) :
    p 2 * p 4 * r 3 * r 4 * r 5 = 0 := by
  have s : B * C * D * r 5 * ρ * (p 5 * r 5 - A * p 0 * r 0) = 0 := by
    linear_combination C * r 6 * (A * e1 - e2) + ρ * A * C * r 0 * (e4 - D * e3) -
      ρ * r 5 * (e6 - D * e5)
  have t : A * B * C * D * r 5 * ρ * (ρ * x * y - A * p 2 * r 3) = 0 := by
    linear_combination B * C * D * r 5 * (A * e8 - e7) - s - ρ * A * D * r 5 * e9
  have w : B * C * D * p 4 * r 4 * x * y * ρ = 0 := by
    linear_combination ρ * B * C * x * y * e12 -
      (C * v * r 3 * e10 + ρ * B * C * x * r 1 * e11 - p 2 * r 3 * e9)
  have cert : (ρ * A ^ 2 * B * C * D) * (p 2 * p 4 * r 3 * r 4 * r 5) = 0 := by
    linear_combination ρ * A * r 5 * w - p 4 * r 4 * t
  exact (mul_eq_zero.mp cert).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hρ (pow_ne_zero 2 hA)) hB) hC) hD)

/-- Arbitrary auxiliary weights on all sixteen faces in the scalar FYB equation. -/
theorem obstruction {K : Type*} [Field K] {A B C D ρ : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0) (hρ : ρ ≠ 0)
    {P R : Weight (Fin 2) K} (hy : FYB P (hardSquare A B C D) R ρ) :
    P 0 0 1 0 * P 0 1 1 0 * R 0 1 0 0 * R 0 1 1 0 * R 1 0 0 0 = 0 := by
  have e1 := hy 0 0 1 0 0 0
  have e2 := hy 0 0 1 0 1 0
  have e3 := hy 0 0 0 1 0 0
  have e4 := hy 0 1 0 1 0 0
  have e5 := hy 0 0 0 1 0 1
  have e6 := hy 0 1 0 1 0 1
  have e7 := hy 0 0 0 0 1 0
  have e8 := hy 0 0 0 0 0 0
  have e9 := hy 1 0 1 1 0 1
  have e10 := hy 1 0 1 1 0 0
  have e11 := hy 1 0 1 0 0 1
  have e12 := hy 1 0 1 0 0 0
  simp [Fin.sum_univ_two, hardSquare, binary, faceIndex, pureFace] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  apply scalar_certificate hA hB hC hD hρ (seven P) (seven R)
    (P 0 1 0 1) (P 1 0 1 0) (R 0 0 1 1) (R 1 1 0 0) <;> try simp [seven]
  · linear_combination e1
  · linear_combination e2
  · linear_combination e3
  · linear_combination e4
  · linear_combination e5
  · linear_combination e6
  · linear_combination e7
  · linear_combination e8
  · linear_combination e9
  · linear_combination e10
  · linear_combination e11
  · linear_combination e12

/-- The two left-slice factors and three right-slice factors give the analytic obstruction. -/
theorem no_analytic_family {U : Set ℂ} (hU : IsPreconnected U)
    {p r : ℂ} (hp : p ∈ U) (hr : r ∈ U)
    {A B C D : ℂ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (W : ℂ → ℂ → Weight (Fin 2) ℂ)
    (ha : ∀ a b c d, AnalyticOnNhd ℂ (fun uv : ℂ × ℂ => W uv.1 uv.2 a b c d) (U ×ˢ U))
    (hy : ∀ u ∈ U, ∀ q ∈ U, ∀ v ∈ U, ∃ ρ : ℂ, ρ ≠ 0 ∧ FYB (W u q) (W u v) (W q v) ρ) :
    W p r ≠ hardSquare A B C D := by
  intro hQ
  let f := fun q => W p q 0 0 1 0 * W p q 0 1 1 0
  let g := fun q => W q r 0 1 0 0 * W q r 0 1 1 0 * W q r 1 0 0 0
  have hf : AnalyticOnNhd ℂ f U := (AnalyticSlices.fixedLeft (ha 0 0 1 0) hp).mul
    (AnalyticSlices.fixedLeft (ha 0 1 1 0) hp)
  have hg : AnalyticOnNhd ℂ g U := ((AnalyticSlices.fixedRight (ha 0 1 0 0) hr).mul
    (AnalyticSlices.fixedRight (ha 0 1 1 0) hr)).mul (AnalyticSlices.fixedRight (ha 1 0 0 0) hr)
  apply AnalyticSlices.no_zero_product hU hf hg hp hr
  · change W p r 0 0 1 0 * W p r 0 1 1 0 ≠ 0
    rw [hQ]
    change C * (B * C) ≠ 0
    exact mul_ne_zero hC (mul_ne_zero hB hC)
  · change W p r 0 1 0 0 * W p r 0 1 1 0 * W p r 1 0 0 0 ≠ 0
    rw [hQ]
    change B * (B * C) * A ≠ 0
    exact mul_ne_zero (mul_ne_zero hB (mul_ne_zero hB hC)) hA
  · intro q hq
    obtain ⟨ρ, hρ, h⟩ := hy p hp q hq r hr
    rw [hQ] at h
    have he := obstruction hA hB hC hD hρ h
    simpa only [f, g, mul_assoc] using he

end Paper.FullBinary
