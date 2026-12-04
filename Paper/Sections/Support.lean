import Paper.Sections.FaceEquation

namespace Paper.Support

open Paper.FaceEquation

/-- Exactly the seven admissible binary faces, with every coefficient nonzero. -/
def FullSupport {K : Type*} [Zero K] (p : BinaryWeights K) : Prop :=
  ∀ i : Fin 7, p i ≠ 0

/-- The scalar polynomial identity from Remark 3.2.
    No Yang--Baxter hypotheses are needed for this ring identity. -/
theorem scalar_identity {K : Type*} [CommRing K]
    (A D ρ p1 p5 p6 r0 r1 r5 : K) :
    r0 * (A * p1 * r1 - ρ * D * p5 * r5)
      + r1 * (p6 * r5 - A * p1 * r0)
      - r5 * (p6 * r1 - D * p5 * r0) =
    (1 - ρ) * D * (r0 * p5 * r5) := by
  ring

/-- The five FYB boundary equations cited after the binary certificate
    imply the vanishing of F1, F2, F3, without assuming rho=1. -/
theorem scalar_auxiliary_from_fyb {K : Type*} [Field K] {A B C D ρ : K}
    (hB : B ≠ 0) (hC : C ≠ 0) (hρ : ρ ≠ 0)
    (p r : BinaryWeights K)
    (h : FYB (binary p) (binary (pureFace A B C D)) (binary r) ρ) :
    p 6 * r 5 - A * p 1 * r 0 = 0 ∧
    p 6 * r 1 - D * p 5 * r 0 = 0 ∧
    A * p 1 * r 1 - ρ * D * p 5 * r 5 = 0 := by
  have e1 := h 0 0 1 0 0 0
  have e2 := h 0 0 1 0 1 0
  have e3 := h 0 0 0 0 0 1
  have e4 := h 0 1 0 0 0 1
  have e5 := h 0 1 0 0 1 0
  simp [Fin.sum_univ_two, binary, faceIndex, pureFace] at e1 e2 e3 e4 e5
  have hf1 : p 6 * r 5 - A * p 1 * r 0 = 0 := by
    have he : (ρ * B) * (p 6 * r 5 - A * p 1 * r 0) = 0 := by
      linear_combination A * e1 - e2
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hρ hB)
  have hf2 : p 6 * r 1 - D * p 5 * r 0 = 0 := by
    have he : C * (p 6 * r 1 - D * p 5 * r 0) = 0 := by
      linear_combination e4 - D * e3
    exact (mul_eq_zero.mp he).resolve_left hC
  have hf3 : A * p 1 * r 1 - ρ * D * p 5 * r 5 = 0 := by
    linear_combination e5
  exact ⟨hf1, hf2, hf3⟩

/-- The scalar in the FYB equation is forced to be 1 on the specified nonzero chart. -/
theorem rho_eq_one {K : Type*} [Field K] {A B C D ρ : K}
    (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0) (hρ : ρ ≠ 0)
    (p r : BinaryWeights K)
    (h : FYB (binary p) (binary (pureFace A B C D)) (binary r) ρ)
    (hn : r 0 * p 5 * r 5 ≠ 0) : ρ = 1 := by
  obtain ⟨hf1, hf2, hf3⟩ := scalar_auxiliary_from_fyb hB hC hρ p r h
  have ident := scalar_identity A D ρ (p 1) (p 5) (p 6) (r 0) (r 1) (r 5)
  have hz : (1 - ρ) * D * (r 0 * p 5 * r 5) = 0 := by
    calc
      _ = r 0 * (A * p 1 * r 1 - ρ * D * p 5 * r 5)
          + r 1 * (p 6 * r 5 - A * p 1 * r 0)
          - r 5 * (p 6 * r 1 - D * p 5 * r 0) := ident.symm
      _ = 0 := by rw [hf1, hf2, hf3]; ring
  have he : 1 - ρ = 0 :=
    (mul_eq_zero.mp (show (1 - ρ) * (D * (r 0 * p 5 * r 5)) = 0 by
      simpa only [mul_assoc] using hz)).resolve_right (mul_ne_zero hD hn)
  exact (sub_eq_zero.mp he).symm

/-- Quarter turn of a square face: W^theta[a b; c d] = W[b d; a c]. -/
def rotate {H K : Type*} (W : Weight H K) : Weight H K :=
  fun a b c d => W b d a c

/-- Same rho and the boundary permutation (a,b,c,d,e,f) ↦ (e,f,a,b,c,d). -/
theorem rotate_fyb {H K : Type*} [Fintype H] [CommSemiring K]
    (P Q R : Weight H K) (ρ : K)
    (h : FYB P Q R ρ) :
    FYB (rotate (rotate R)) (rotate P) (rotate Q) ρ := by
  intro a b c d e f
  simpa [rotate, mul_assoc, mul_left_comm, mul_comm] using h e f a b c d

/-- The permutation of the seven admissible faces under the quarter turn. -/
def rotateBinary {K : Type*} (p : BinaryWeights K) : BinaryWeights K :=
  ![p 0, p 3, p 1, p 5, p 6, p 2, p 4]

theorem rotate_binary {K : Type*} [Zero K] (p : BinaryWeights K) :
    rotate (binary p) = binary (rotateBinary p) := by
  funext a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    rfl

/-- The rotated pure face has the corner factors (C,A,D,B). -/
theorem rotate_pure {K : Type*} [CommSemiring K] (A B C D : K) :
    rotateBinary (pureFace A B C D) = pureFace C A D B := by
  funext i
  fin_cases i <;> simp [rotateBinary, pureFace, mul_comm]

theorem rotate_full {K : Type*} [Zero K] (p : BinaryWeights K)
    (hp : FullSupport p) : FullSupport (rotateBinary p) := by
  intro i
  fin_cases i
  · simpa [rotateBinary] using hp 0
  · simpa [rotateBinary] using hp 3
  · simpa [rotateBinary] using hp 1
  · simpa [rotateBinary] using hp 5
  · simpa [rotateBinary] using hp 6
  · simpa [rotateBinary] using hp 2
  · simpa [rotateBinary] using hp 4

/-- The abstract cyclic symmetry specialized to binary weights. -/
theorem binary_cyclic {K : Type*} [CommSemiring K]
    (p q r : BinaryWeights K) (ρ : K)
    (h : FYB (binary p) (binary q) (binary r) ρ) :
    FYB (binary (rotateBinary (rotateBinary r)))
        (binary (rotateBinary p)) (binary (rotateBinary q)) ρ := by
  simpa only [rotate_binary] using rotate_fyb (binary p) (binary q) (binary r) ρ h

/-- The scalar reduction followed by the already kernel-certified binary certificate. -/
theorem no_full_auxiliaries_middle {K : Type*} [Field K]
    {A B C D ρ : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (hρ : ρ ≠ 0) (p r : BinaryWeights K)
    (hp : FullSupport p) (hr : FullSupport r)
    (h : FYB (binary p) (binary (pureFace A B C D)) (binary r) ρ) :
    False := by
  have hn : r 0 * p 5 * r 5 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hr 0) (hp 5)) (hr 5)
  have hρ1 := rho_eq_one hB hC hD hρ p r h hn
  subst ρ
  have hz := FaceEquation.binary_from_fyb hA hB hC hD p r h
  exact (mul_ne_zero (mul_ne_zero (hr 5) (hp 3)) (hr 2)) hz

/-- Applying the cyclic symmetry once puts a pure first face in the middle. -/
theorem no_full_auxiliaries_first {K : Type*} [Field K]
    {A B C D ρ : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (hρ : ρ ≠ 0) (q r : BinaryWeights K)
    (hq : FullSupport q) (hr : FullSupport r)
    (h : FYB (binary (pureFace A B C D)) (binary q) (binary r) ρ) :
    False := by
  have hc := binary_cyclic (pureFace A B C D) q r ρ h
  have he : FYB (binary (rotateBinary (rotateBinary r)))
      (binary (pureFace C A D B)) (binary (rotateBinary q)) ρ := by
    simpa only [rotate_pure] using hc
  exact no_full_auxiliaries_middle hC hA hD hB hρ
    (rotateBinary (rotateBinary r)) (rotateBinary q)
    (rotate_full _ (rotate_full _ hr)) (rotate_full _ hq) he

/-- Two cyclic applications put a pure last face in the middle. -/
theorem no_full_auxiliaries_last {K : Type*} [Field K]
    {A B C D ρ : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (hρ : ρ ≠ 0) (p q : BinaryWeights K)
    (hp : FullSupport p) (hq : FullSupport q)
    (h : FYB (binary p) (binary q) (binary (pureFace A B C D)) ρ) :
    False := by
  have hc1 := binary_cyclic p q (pureFace A B C D) ρ h
  have hc2 := binary_cyclic
      (rotateBinary (rotateBinary (pureFace A B C D)))
      (rotateBinary p) (rotateBinary q) ρ hc1
  have he : FYB
      (binary (rotateBinary (rotateBinary (rotateBinary q))))
      (binary (pureFace B D A C))
      (binary (rotateBinary (rotateBinary p))) ρ := by
    simpa only [rotate_pure] using hc2
  exact no_full_auxiliaries_middle hB hD hA hC hρ
    (rotateBinary (rotateBinary (rotateBinary q)))
    (rotateBinary (rotateBinary p))
    (rotate_full _ (rotate_full _ (rotate_full _ hq)))
    (rotate_full _ (rotate_full _ hp)) he

end Paper.Support
