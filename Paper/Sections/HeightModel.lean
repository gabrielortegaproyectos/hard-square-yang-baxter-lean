import Paper.Sections.FaceEquation
import Paper.Sections.HeightTwoLifts

namespace Paper.HeightModel

open Paper.FaceEquation

/-- The parameter n represents side length n+1 (thus modular shifts are
    defined even before assuming the side length is even). -/
abbrev Torus (n : ℕ) := Fin (n+1) × Fin (n+1)

def right {n : ℕ} (v : Torus n) : Torus n := (v.1+1,v.2)
def down {n : ℕ} (v : Torus n) : Torus n := (v.1,v.2+1)
def diagonal {n : ℕ} (v : Torus n) : Torus n := down (right v)

structure Alphabet (H : Type*) where
  adj : H → H → Prop
  symmetric : ∀ ⦃a b⦄, adj a b → adj b a
  occ : H → Bit

def Admissible {H : Type*} (A : Alphabet H) (a b c d : H) : Prop :=
  A.adj a b ∧ A.adj a c ∧ A.adj b d ∧ A.adj c d

def Supported {H K : Type*} [Zero K] (A : Alphabet H) (W : Weight H K) : Prop :=
  ∀ a b c d, ¬ Admissible A a b c d → W a b c d = 0

def Valid {H : Type*} (A : Alphabet H) {n : ℕ} (h : Torus n → H) : Prop :=
  ∀ v, A.adj (h v) (h (right v)) ∧ A.adj (h v) (h (down v))

def binaryAlphabet : Alphabet Bit where
  adj a b := ¬ (a=1 ∧ b=1)
  symmetric := by intro a b h h'; exact h ⟨h'.2,h'.1⟩
  occ := id

def fourAlphabet : Alphabet (Bit × Bit) where
  adj := Paper.Height.a4Edge
  symmetric := by
    rintro ⟨a,x⟩ ⟨b,y⟩ ⟨hpar,hocc⟩
    constructor
    · change a = 1-b
      change b = 1-a at hpar
      rw [hpar]
      fin_cases a <;> decide
    · intro h
      exact hocc ⟨h.2,h.1⟩
  occ := Prod.snd

def HardCore {n : ℕ} (x : Torus n → Bit) : Prop := Valid binaryAlphabet x

def OccupiedCount {n : ℕ} (x : Torus n → Bit) : ℕ := ∑ v, (x v).val

abbrev Fibre {H : Type*} (A : Alphabet H) {n : ℕ} (x : Torus n → Bit) :=
  {h : Torus n → H // Valid A h ∧ (∀ v, A.occ (h v)=x v)}

def EvenSide (n : ℕ) : Prop := 2 ≤ n+1 ∧ Even (n+1)

/-- Definition 5.1, with exact uniform bounded cardinalities of actual fibres. -/
def Encodes {H : Type*} [Fintype H] (A : Alphabet H) : Prop :=
  (∀ a b, A.adj a b → ¬(A.occ a=1 ∧ A.occ b=1)) ∧
  ∃ kappa : ℕ → ℕ, ∃ bound : ℕ,
    ∀ n, EvenSide n → 1 ≤ kappa n ∧ kappa n ≤ bound ∧
      ∀ x : Torus n → Bit, HardCore x → Nat.card (Fibre A x)=kappa n

def Reduced {H : Type*} (A : Alphabet H) : Prop :=
  ∀ a : H, ∃ n : ℕ, EvenSide n ∧ ∃ h : Torus n → H, Valid A h ∧ ∃ v, h v=a

def Connected {H : Type*} (A : Alphabet H) : Prop :=
  ∀ a b, Relation.ReflTransGen A.adj a b

def faceProduct {H K : Type*} [CommMonoid K] (W : Weight H K)
    {n : ℕ} (h : Torus n → H) : K :=
  ∏ v, W (h v) (h (right v)) (h (down v)) (h (diagonal v))

/-- Definition 2.4, before passing to any normalized probes. -/
def Presents {H K : Type*} [Field K] (A : Alphabet H) (W : Weight H K) (z : K) : Prop :=
  z ≠ 0 ∧ ∃ c : K, c ≠ 0 ∧
    ∀ n, EvenSide n → ∀ h : Torus n → H, Valid A h →
      faceProduct W h = c^((n+1)^2) * z^(OccupiedCount (A.occ ∘ h))

/-- Proposition B.2's hypothesis, over the actual finite fibre. -/
noncomputable def fibreProduct {H K : Type*} [Fintype H] [CommSemiring K]
    (A : Alphabet H) (W : Weight H K) {n : ℕ} (x : Torus n → Bit) : K := by
  classical
  exact ∑ h : Fibre A x, faceProduct W h.val

def FibrePresents {H K : Type*} [Fintype H] [Field K] (A : Alphabet H)
    (W : Weight H K) (n : ℕ) (z : K) : Prop :=
  z ≠ 0 ∧ ∃ c : K, c ≠ 0 ∧ ∀ x : Torus n → Bit, HardCore x →
    fibreProduct A W x = c * z^(OccupiedCount x)

def PureBinary {K : Type*} [Field K] (w : BinaryWeights K) (z : K) : Prop :=
  ∃ s A B C D : K, s≠0 ∧ A≠0 ∧ B≠0 ∧ C≠0 ∧ D≠0 ∧ A*B*C*D=z ∧
    w = fun i => s * pureFace A B C D i

def PureStaggered {K : Type*} [Field K] (w : Types K) (z : K) : Prop :=
  ∃ s A B C D : Bit → K,
    (∀ t, s t≠0 ∧ A t≠0 ∧ B t≠0 ∧ C t≠0 ∧ D t≠0) ∧
    (∀ t, A t * B (1-t) * C (1-t) * D t=z) ∧
    w = fun t i => s t * pureFace (A t) (B t) (C t) (D t) i

/-- Definition 2.2 on the original height alphabet, with excluded faces zero. -/
def AnalyticFamily {H : Type*} [Fintype H] (A : Alphabet H) (U : Set ℂ)
    (W : ℂ → ℂ → Weight H ℂ) : Prop :=
  IsOpen U ∧ IsPreconnected U ∧
    (∀ a b c d, AnalyticOnNhd ℂ (fun x : ℂ × ℂ => W x.1 x.2 a b c d) (U ×ˢ U)) ∧
    (∀ u ∈ U, ∀ v ∈ U, Supported A (W u v)) ∧
    (∀ p ∈ U, ∀ q ∈ U, ∀ r ∈ U, ∃ ρ : ℂ, ρ≠0 ∧ FYB (W p q) (W p r) (W q r) ρ)

theorem binary_supported {K : Type*} [Zero K] (w : BinaryWeights K) :
    Supported binaryAlphabet (binary w) := by
  intro a b c d h
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Admissible,binaryAlphabet,binary,faceIndex] at h ⊢

theorem four_supported {K : Type*} [Zero K] (w : Types K) :
    Supported fourAlphabet (lift w) := by
  rintro ⟨ta,a⟩ ⟨tb,b⟩ ⟨tc,c⟩ ⟨td,d⟩ h
  fin_cases ta <;> fin_cases tb <;> fin_cases tc <;> fin_cases td <;>
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Admissible,fourAlphabet,Paper.Height.a4Edge,lift,binary,faceIndex] at h ⊢

/-- The seven-vector is precisely the restriction of the face weight. -/
theorem binary_pure_entries {K : Type*} [CommSemiring K] (A B C D : K)
    (a b c d : Bit) (h : Admissible binaryAlphabet a b c d) :
    binary (pureFace A B C D) a b c d =
      A^a.val * B^b.val * C^c.val * D^d.val := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Admissible,binaryAlphabet,binary,faceIndex,pureFace] at h ⊢

theorem fyb_exact {H K : Type*} [Fintype H] [CommSemiring K]
    (P Q R : Weight H K) :
    FYB P Q R 1 ↔ ∀ a b c d e f, (∑ g, P f g a b * Q e d f g * R d c g b) =
      ∑ g, R e g f a * Q g c a b * P e d g c := by
  simp [FYB]

end Paper.HeightModel
