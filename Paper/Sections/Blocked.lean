import Paper.Sections.FaceEquation
import Paper.Sections.AnalyticSlices

namespace Paper.Blocked

open Paper.FaceEquation

/-- The blocks `00`, `01` and `10` have indices `0`, `1` and `2`. -/
def horizontal (s t : Fin 3) : Bool := !(s == 1 && t == 2)

def vertical (s t : Fin 3) : Bool := s == 0 || t == 0 || s != t

/-- Row faces have two horizontal edges and two vertical edges. -/
def admissible (a b c d : Fin 3) : Bool :=
  horizontal a b && horizontal c d && vertical a c && vertical b d

/-- The four edges of an intertwiner satisfy the vertical rule. -/
def verticalFace (a b c d : Fin 3) : Bool :=
  vertical a b && vertical c d && vertical a c && vertical b d

/-- Extension by zero outside the union of the row and intertwiner supports. -/
def Supported {K : Type*} [Zero K] (P : Weight (Fin 3) K) : Prop :=
  ∀ a b c d, (admissible a b c d || verticalFace a b c d) = false → P a b c d = 0

private def corner {K : Type*} [One K] (z : K) (s : Fin 3) : K :=
  if s = 0 then 1 else z

/-- The blocked hard-square middle face is zero outside the row support. -/
def hardSquare {K : Type*} [CommSemiring K] (A B C D : K) : Weight (Fin 3) K :=
  fun a b c d => if admissible a b c d then corner A a * corner B b * corner C c * corner D d else 0

/-- The boundary `(00,00,01,01,00,01)` of the full FYB equation. -/
theorem blocked_singleton {K : Type*} [CommSemiring K]
    {A B C D ρ : K} {P R : Weight (Fin 3) K} (hP : Supported P)
    (hy : FYB P (hardSquare A B C D) R ρ) :
    B * C * P 1 0 0 0 * R 1 1 0 0 = 0 := by
  have p0 := hP 0 1 0 1 (by decide)
  have p1 := hP 0 1 1 1 (by decide)
  have p2 := hP 0 1 2 1 (by decide)
  have q0 : hardSquare A B C D 0 1 1 0 = B * C := by
    change (1 : K) * B * C * 1 = _
    simp
  have q1 : hardSquare A B C D 0 1 1 1 = 0 := rfl
  have q2 : hardSquare A B C D 0 1 1 2 = 0 := rfl
  have he := hy 0 0 1 1 0 1
  calc
    B * C * P 1 0 0 0 * R 1 1 0 0 = P 1 0 0 0 * (B * C) * R 1 1 0 0 := by ac_rfl
    _ = 0 := by
      simpa only [Fin.sum_univ_three, p0, p1, p2, q0, q1, q2, mul_zero, zero_mul, add_zero]
        using he

/-- No jointly holomorphic FYB family on the common support can contain the blocked face. -/
theorem no_analytic_family {U : Set ℂ} (hU : IsPreconnected U)
    {p r : ℂ} (hp : p ∈ U) (hr : r ∈ U)
    {A B C D : ℂ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (W : ℂ → ℂ → Weight (Fin 3) ℂ)
    (ha : ∀ a b c d, AnalyticOnNhd ℂ (fun uv : ℂ × ℂ => W uv.1 uv.2 a b c d) (U ×ˢ U))
    (hs : ∀ u ∈ U, ∀ v ∈ U, Supported (W u v))
    (hy : ∀ u ∈ U, ∀ q ∈ U, ∀ v ∈ U, ∃ ρ : ℂ, FYB (W u q) (W u v) (W q v) ρ) :
    W p r ≠ hardSquare A B C D := by
  intro hQ
  let f := fun q => W p q 1 0 0 0
  let g := fun q => W q r 1 1 0 0
  have hf : AnalyticOnNhd ℂ f U := AnalyticSlices.fixedLeft (ha 1 0 0 0) hp
  have hg : AnalyticOnNhd ℂ g U := AnalyticSlices.fixedRight (ha 1 1 0 0) hr
  apply AnalyticSlices.no_zero_product hU hf hg hp hr
  · change W p r 1 0 0 0 ≠ 0
    rw [hQ]
    change A * 1 * 1 * 1 ≠ 0
    simpa only [mul_one] using hA
  · change W p r 1 1 0 0 ≠ 0
    rw [hQ]
    change A * B * 1 * 1 ≠ 0
    simpa only [mul_one] using mul_ne_zero hA hB
  · intro q hq
    obtain ⟨ρ, h⟩ := hy p hp q hq r hr
    rw [hQ] at h
    have he := blocked_singleton (hs p hp q hq) h
    have hz : B * C * (f q * g q) = 0 := by
      change B * C * (W p q 1 0 0 0 * W q r 1 1 0 0) = 0
      rw [← mul_assoc]
      exact he
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hB hC)

end Paper.Blocked
