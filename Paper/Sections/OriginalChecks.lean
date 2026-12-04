import Paper.Sections.TransferMatrices
import Paper.Sections.Support
import Paper.Sections.HeightModel

namespace Paper.OriginalChecks

open Paper.FaceEquation

/-- Signed boundary residual, without assuming the Yang–Baxter equation. -/
def residual {H K : Type*} [Fintype H] [CommRing K]
    (P Q R : Weight H K) (rho : K) (a b c d e f : H) : K :=
  (∑ g, P f g a b * Q e d f g * R d c g b) -
    rho * ∑ g, R e g f a * Q g c a b * P e d g c

/-- Explicit polynomial identities checked by the original binary script. -/
theorem binary_boundary_001000 {K : Type*} [CommRing K]
    (A B C D : K) (p r : BinaryWeights K) :
    residual (binary p) (binary (pureFace A B C D)) (binary r) 1 0 0 1 0 0 0 =
      p 0 * r 3 + D * p 3 * r 4 - B * p 1 * r 0 := by
  simp [residual, Fin.sum_univ_two, binary, faceIndex, pureFace]
  all_goals ring

theorem binary_boundary_001010 {K : Type*} [CommRing K]
    (A B C D : K) (p r : BinaryWeights K) :
    residual (binary p) (binary (pureFace A B C D)) (binary r) 1 0 0 1 0 1 0 =
      A * p 0 * r 3 + A * D * p 3 * r 4 - B * p 6 * r 5 := by
  simp [residual, Fin.sum_univ_two, binary, faceIndex, pureFace]
  all_goals ring

theorem binary_boundary_000100 {K : Type*} [CommRing K]
    (A B C D : K) (p r : BinaryWeights K) :
    residual (binary p) (binary (pureFace A B C D)) (binary r) 1 0 0 0 1 0 0 =
      B * p 0 * r 5 - p 3 * r 0 - A * p 4 * r 3 := by
  simp [residual, Fin.sum_univ_two, binary, faceIndex, pureFace]
  all_goals ring

theorem binary_boundary_010100 {K : Type*} [CommRing K]
    (A B C D : K) (p r : BinaryWeights K) :
    residual (binary p) (binary (pureFace A B C D)) (binary r) 1 0 1 0 1 0 0 =
      B * p 1 * r 6 - D * p 3 * r 0 - A * D * p 4 * r 3 := by
  simp [residual, Fin.sum_univ_two, binary, faceIndex, pureFace]
  all_goals ring

theorem binary_boundary_000101 {K : Type*} [CommRing K]
    (A B C D : K) (p r : BinaryWeights K) :
    residual (binary p) (binary (pureFace A B C D)) (binary r) 1 0 0 0 1 0 1 =
      B * C * p 5 * r 5 - p 3 * r 2 - A * p 4 * r 4 := by
  simp [residual, Fin.sum_univ_two, binary, faceIndex, pureFace]
  all_goals ring

theorem binary_boundary_010101 {K : Type*} [CommRing K]
    (A B C D : K) (p r : BinaryWeights K) :
    residual (binary p) (binary (pureFace A B C D)) (binary r) 1 0 1 0 1 0 1 =
      B * C * p 6 * r 6 - D * p 3 * r 2 - A * D * p 4 * r 4 := by
  simp [residual, Fin.sum_univ_two, binary, faceIndex, pureFace]
  all_goals ring

theorem binary_boundary_000010 {K : Type*} [CommRing K]
    (A B C D : K) (p r : BinaryWeights K) :
    residual (binary p) (binary (pureFace A B C D)) (binary r) 1 0 0 0 0 1 0 =
      A * D * p 3 * r 2 + A * p 0 * r 0 - p 5 * r 5 := by
  simp [residual, Fin.sum_univ_two, binary, faceIndex, pureFace]
  all_goals ring

theorem binary_boundary_100100 {K : Type*} [CommRing K]
    (A B C D : K) (p r : BinaryWeights K) :
    residual (binary p) (binary (pureFace A B C D)) (binary r) 1 1 0 0 1 0 0 =
      B * p 2 * r 5 - C * p 3 * r 1 := by
  simp [residual, Fin.sum_univ_two, binary, faceIndex, pureFace]
  all_goals ring

theorem binary_boundary_001001 {K : Type*} [CommRing K]
    (A B C D : K) (p r : BinaryWeights K) :
    residual (binary p) (binary (pureFace A B C D)) (binary r) 1 0 0 1 0 0 1 =
      C * p 5 * r 3 - B * p 1 * r 2 := by
  simp [residual, Fin.sum_univ_two, binary, faceIndex, pureFace]
  all_goals ring

theorem binary_boundary_010000 {K : Type*} [CommRing K]
    (A B C D : K) (p r : BinaryWeights K) :
    residual (binary p) (binary (pureFace A B C D)) (binary r) 1 0 1 0 0 0 0 =
      p 1 * r 1 - D * p 0 * r 0 - A * D * p 2 * r 3 := by
  simp [residual, Fin.sum_univ_two, binary, faceIndex, pureFace]
  all_goals ring

theorem binary_boundary_000001 {K : Type*} [CommRing K]
    (A B C D : K) (p r : BinaryWeights K) :
    residual (binary p) (binary (pureFace A B C D)) (binary r) 1 0 0 0 0 0 1 =
      C * p 5 * r 0 - A * p 2 * r 4 - p 0 * r 2 := by
  simp [residual, Fin.sum_univ_two, binary, faceIndex, pureFace]
  all_goals ring

theorem binary_boundary_010001 {K : Type*} [CommRing K]
    (A B C D : K) (p r : BinaryWeights K) :
    residual (binary p) (binary (pureFace A B C D)) (binary r) 1 0 1 0 0 0 1 =
      C * p 6 * r 1 - A * D * p 2 * r 4 - D * p 0 * r 2 := by
  simp [residual, Fin.sum_univ_two, binary, faceIndex, pureFace]
  all_goals ring

theorem binary_boundary_000000 {K : Type*} [CommRing K]
    (A B C D : K) (p r : BinaryWeights K) :
    residual (binary p) (binary (pureFace A B C D)) (binary r) 1 0 0 0 0 0 0 =
      D * p 3 * r 2 - A * p 2 * r 3 := by
  simp [residual, Fin.sum_univ_two, binary, faceIndex, pureFace]
  all_goals ring

/-- Companion certificate in the unstaggered case, without cancellation or
division by any weight. -/
theorem binary_companion_identity {K : Type*} [CommRing K]
    (A D : K) (p r : BinaryWeights K) :
    A^2 * D * r 5 * p 2 * r 3 =
      r 6 * (p 6 * r 5 - A * p 1 * r 0) +
      A * r 0 * (p 1 * r 6 - D * p 0 * r 5) -
      r 5 * (p 6 * r 6 - D * p 5 * r 5) -
      D * r 5 * (p 5 * r 5 - A * p 0 * r 0 - A * D * p 3 * r 2) -
      A * D * r 5 * (D * p 3 * r 2 - A * p 2 * r 3) := by ring

/-- The exact hard-square face convention in the original enumeration. -/
theorem admissible_face_iff (a b c d : Bit) :
    (faceIndex a b c d).isSome = true ↔
      ¬(a=1 ∧ b=1) ∧ ¬(c=1 ∧ d=1) ∧ ¬(a=1 ∧ c=1) ∧ ¬(b=1 ∧ d=1) := by
  revert a b c d
  decide

def blockBits (s : Fin 3) : Bit × Bit :=
  if s = 1 then (0,1) else if s = 2 then (1,0) else (0,0)

def horizontalPatch (a b c d : Fin 3) : Prop :=
  let p := blockBits a
  let q := blockBits b
  let r := blockBits c
  let s := blockBits d
  ¬(p.1=1 ∧ p.2=1) ∧ ¬(p.2=1 ∧ q.1=1) ∧ ¬(q.1=1 ∧ q.2=1) ∧
  ¬(r.1=1 ∧ r.2=1) ∧ ¬(r.2=1 ∧ s.1=1) ∧ ¬(s.1=1 ∧ s.2=1) ∧
  ¬(p.1=1 ∧ r.1=1) ∧ ¬(p.2=1 ∧ r.2=1) ∧
  ¬(q.1=1 ∧ s.1=1) ∧ ¬(q.2=1 ∧ s.2=1)

theorem blocked_patch_exact : ∀ a b c d : Fin 3,
    Paper.Blocked.admissible a b c d = true ↔ horizontalPatch a b c d := by
  intro a b c d
  unfold horizontalPatch
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

/-- Type exchange is an identity of every signed staggered residual. -/
def staggeredResidual {K : Type*} [CommRing K]
    (P Q R : Types K) (rho : Bit → K) (t a b c d e f : Bit) : K :=
  (∑ g, binary (P (1-t)) f g a b * binary (Q t) e d f g * binary (R (1-t)) d c g b) -
    rho t * ∑ g, binary (R t) e g f a * binary (Q (1-t)) g c a b * binary (P t) e d g c

theorem staggered_swap {K : Type*} [CommRing K]
    (P Q R : Types K) (rho : Bit → K) (t a b c d e f : Bit) :
    staggeredResidual (fun u => P (1-u)) (fun u => Q (1-u)) (fun u => R (1-u))
      (fun u => rho (1-u)) (1-t) a b c d e f =
      staggeredResidual P Q R rho t a b c d e f := by
  fin_cases t <;> rfl

/-- Exact scalar reduction of a middle face with separate type scales. -/
theorem staggered_scale_residual {K : Type*} [Field K]
    (P Q R : Types K) (s : Bit → K) (rho : K) (t a b c d e f : Bit)
    (hs : s t ≠ 0) :
    staggeredResidual P (fun u j => s u * Q u j) R (fun _ => rho) t a b c d e f =
      s t * staggeredResidual P Q R (fun u => rho * s (1-u) / s u) t a b c d e f := by
  have hb (u a b c d : Bit) :
      binary (fun j => s u * Q u j) a b c d = s u * binary (Q u) a b c d := by
    cases h : faceIndex a b c d <;> simp [binary,h]
  simp only [staggeredResidual, Fin.sum_univ_two, hb]
  field_simp [hs]

/-- The five-zero support test is a local geometric identity valid on every
cyclic torus, not only on sides 2,3,4. -/
def fiveZero (a b c d : Bit) : Prop := (a=1 ∧ c=1) ∨ (a=1 ∧ b=1 ∧ c=0 ∧ d=0)

theorem five_zero_equiv_adjacent {n : ℕ} (x : Paper.HeightModel.Torus n → Bit) :
    (∃ v, fiveZero (x v) (x (Paper.HeightModel.right v))
        (x (Paper.HeightModel.down v)) (x (Paper.HeightModel.diagonal v))) ↔
    (∃ v, x v=1 ∧ (x (Paper.HeightModel.right v)=1 ∨ x (Paper.HeightModel.down v)=1)) := by
  constructor
  · rintro ⟨v,h⟩
    rcases h with h | h
    · exact ⟨v,h.1,Or.inr h.2⟩
    · exact ⟨v,h.1,Or.inl h.2.1⟩
  · rintro ⟨v,hv,hh|hh⟩
    · by_cases hc : x (Paper.HeightModel.down v)=1
      · exact ⟨v,Or.inl ⟨hv,hc⟩⟩
      · by_cases hd : x (Paper.HeightModel.diagonal v)=1
        · refine ⟨Paper.HeightModel.right v, Or.inl ⟨hh,?_⟩⟩
          exact hd
        · have hzero (b : Bit) (h : b ≠ 1) : b=0 := by fin_cases b <;> simp_all
          exact ⟨v,Or.inr ⟨hv,hh,hzero _ hc,hzero _ hd⟩⟩
    · exact ⟨v,Or.inl ⟨hv,hh⟩⟩

end Paper.OriginalChecks
