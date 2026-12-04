import Paper.Sections.Certificates

namespace Paper.FaceEquation

abbrev Weight (H K : Type*) := H → H → H → H → K
abbrev Bit := Fin 2
abbrev BinaryWeights (K : Type*) := Fin 7 → K
abbrev Types (K : Type*) := Bit → BinaryWeights K

/-- Equation (2.2), with the six boundary vertices in cyclic order. -/
def FYB {H K : Type*} [Fintype H] [CommSemiring K] (P Q R : Weight H K) (ρ : K) : Prop :=
  ∀ a b c d e f, (∑ g, P f g a b * Q e d f g * R d c g b) =
    ρ * ∑ g, R e g f a * Q g c a b * P e d g c

def faceIndex (a b c d : Bit) : Option (Fin 7) :=
  match a.val, b.val, c.val, d.val with
  | 0, 0, 0, 0 => some 0
  | 0, 0, 0, 1 => some 1
  | 0, 0, 1, 0 => some 2
  | 0, 1, 0, 0 => some 3
  | 0, 1, 1, 0 => some 4
  | 1, 0, 0, 0 => some 5
  | 1, 0, 0, 1 => some 6
  | _, _, _, _ => none

def binary {K : Type*} [Zero K] (p : BinaryWeights K) (a b c d : Bit) : K :=
  (faceIndex a b c d).elim 0 p

def pureFace {K : Type*} [CommSemiring K] (A B C D : K) : BinaryWeights K :=
  ![1, D, C, B, B * C, A, A * D]

def staggered {K : Type*} [CommSemiring K] (p q r : Types K) (ρ : Bit → K) : Prop :=
  ∀ t a b c d e f : Bit,
    (∑ g, binary (p (1-t)) f g a b * binary (q t) e d f g * binary (r (1-t)) d c g b) =
    ρ t * ∑ g, binary (r t) e g f a * binary (q (1-t)) g c a b * binary (p t) e d g c

/-- Four heights in parity/occupation coordinates, with zero weights off the path. -/
def lift {K : Type*} [Zero K] (p : Types K) (a b c d : Bit × Bit) : K :=
  if b.1 = 1-a.1 ∧ c.1 = 1-a.1 ∧ d.1 = a.1 then binary (p a.1) a.2 b.2 c.2 d.2 else 0

set_option maxHeartbeats 1500000 in
theorem staggered_from_fyb_iff {K : Type*} [CommSemiring K] (p q r : Types K) (ρ : K) :
    FYB (lift p) (lift q) (lift r) ρ ↔ staggered p q r (fun _ => ρ) := by
  constructor
  · intro h t a b c d e f
    have he := h (t,a) (1-t,b) (t,c) (1-t,d) (t,e) (1-t,f)
    fin_cases t <;> simpa [Fintype.sum_prod_type, Fin.sum_univ_two, lift] using he
  · rintro h ⟨ta,a⟩ ⟨tb,b⟩ ⟨tc,c⟩ ⟨td,d⟩ ⟨te,e⟩ ⟨tf,f⟩
    fin_cases ta <;> fin_cases tb <;> fin_cases tc <;> fin_cases td <;> fin_cases te <;> fin_cases tf <;>
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, lift] <;>
      first | simpa [Fin.sum_univ_two] using h 0 a b c d e f
            | simpa [Fin.sum_univ_two] using h 1 a b c d e f

@[simp] private theorem other_other (t : Bit) : 1 - (1-t) = t := by fin_cases t <;> decide

theorem binary_from_fyb {K : Type*} [Field K] {A B C D : K} (hA : A ≠ 0) (hB : B ≠ 0)
    (hC : C ≠ 0) (hD : D ≠ 0) (p r : BinaryWeights K)
    (h : FYB (binary p) (binary (pureFace A B C D)) (binary r) 1) :
    r 5 * p 3 * r 2 = 0 := by
  have cert := Paper.Certificates.binary_certificate hA hB hC hD
    (p0 := p 0) (p1 := p 1) (p3 := p 3) (p4 := p 4) (p5 := p 5) (p6 := p 6)
    (r0 := r 0) (r2 := r 2) (r3 := r 3) (r4 := r 4) (r5 := r 5) (r6 := r 6)
  refine (cert ?_ ?_ ?_ ?_ ?_ ?_ ?_).2.2.2.2
  · have he := h 0 0 1 0 0 0
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at he
    linear_combination he
  · have he := h 0 0 1 0 1 0
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at he
    linear_combination he
  · have he := h 0 0 0 1 0 0
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at he
    linear_combination he
  · have he := h 0 1 0 1 0 0
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at he
    linear_combination he
  · have he := h 0 0 0 1 0 1
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at he
    linear_combination he
  · have he := h 0 1 0 1 0 1
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at he
    linear_combination he
  · have he := h 0 0 0 0 1 0
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at he
    linear_combination he

private theorem a4_normalized {K : Type*} [Field K] {A B C D ρ : Bit → K}
    (hA : ∀ t, A t ≠ 0) (hB : ∀ t, B t ≠ 0) (hC : ∀ t, C t ≠ 0)
    (hD : ∀ t, D t ≠ 0) (hρ : ∀ t, ρ t ≠ 0) (p r : Types K)
    (h : staggered p (fun t => pureFace (A t) (B t) (C t) (D t)) r ρ) (k : Bit) :
    r k 5 * p k 2 * r k 3 = 0 := by
  have cert := Paper.Certificates.a4_certificate hA hB hC hD hρ p r
  refine (cert ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k).2.2.2.2.2
  · intro t
    have he := h t 0 0 1 0 0 0
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at he
    linear_combination he
  · intro t
    have he := h t 0 0 1 0 1 0
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at he
    linear_combination he
  · intro t
    have he := h (1-t) 0 0 0 1 0 0
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at he
    linear_combination he
  · intro t
    have he := h (1-t) 0 1 0 1 0 0
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at he
    linear_combination he
  · intro t
    have he := h (1-t) 0 0 0 1 0 1
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at he
    linear_combination he
  · intro t
    have he := h (1-t) 0 1 0 1 0 1
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at he
    linear_combination he
  · intro t
    have he := h t 0 0 0 0 1 0
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at he
    linear_combination he
  · intro t
    have he := h t 0 0 0 0 0 0
    simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at he
    linear_combination he

private theorem binary_scale {K : Type*} [CommSemiring K] (s : K) (p : BinaryWeights K)
    (a b c d : Bit) : binary (fun i => s * p i) a b c d = s * binary p a b c d := by
  unfold binary
  cases faceIndex a b c d <;> simp

/-- The two scales are absorbed into one nonzero scalar for each boundary parity. -/
theorem a4_from_staggered {K : Type*} [Field K] {A B C D s : Bit → K} {ρ : K}
    (hA : ∀ t, A t ≠ 0) (hB : ∀ t, B t ≠ 0) (hC : ∀ t, C t ≠ 0)
    (hD : ∀ t, D t ≠ 0) (hs : ∀ t, s t ≠ 0) (hρ : ρ ≠ 0) (p r : Types K)
    (h : staggered p (fun t i => s t * pureFace (A t) (B t) (C t) (D t) i) r (fun _ => ρ))
    (k : Bit) : r k 5 * p k 2 * r k 3 = 0 := by
  apply a4_normalized (ρ := fun t => ρ * s (1-t) / s t) hA hB hC hD
      (fun t => div_ne_zero (mul_ne_zero hρ (hs (1-t))) (hs t)) p r _ k
  intro t a b c d e f
  have he := h t a b c d e f
  simp only [Fin.sum_univ_two, binary_scale] at he
  simp only [Fin.sum_univ_two]
  field_simp [hs t]
  linear_combination he

private def leftTerm (a b c d e f g : Bit) : Option (Fin 7 × Fin 7 × Fin 7) := do
  return (← faceIndex f g a b, ← faceIndex e d f g, ← faceIndex d c g b)

private def rightTerm (a b c d e f g : Bit) : Option (Fin 7 × Fin 7 × Fin 7) := do
  return (← faceIndex e d g c, ← faceIndex g c a b, ← faceIndex e g f a)

private def allBoundaries : List (Bit × Bit × Bit × Bit × Bit × Bit) := do
  let bits : List Bit := [0,1]
  let a ← bits
  let b ← bits
  let c ← bits
  let d ← bits
  let e ← bits
  let f ← bits
  return (a,b,c,d,e,f)

/-- Surviving monomials have distinct P, middle-corner and R labels. -/
private def sides (x : Bit × Bit × Bit × Bit × Bit × Bit) :=
  let (a,b,c,d,e,f) := x
  let bits : List Bit := [0,1]
  (bits.filterMap (leftTerm a b c d e f), bits.filterMap (rightTerm a b c d e f))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- For the unscaled binary equation a monomial can cancel an equal monomial
on the other side, with multiplicity. -/
theorem binary_nontrivial_count :
    (allBoundaries.filter (fun x => !(decide (List.Perm (sides x).1 (sides x).2)))).length = 18 := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- For either staggered parity the two sides have different types of both
auxiliary weights. Only the empty sums can agree as formal polynomials. -/
theorem staggered_nontrivial_count :
    ([(0 : Bit),1].flatMap (fun _ => allBoundaries.filter (fun x =>
        !((sides x).1.isEmpty && (sides x).2.isEmpty)))).length = 36 := by
  decide

end Paper.FaceEquation
