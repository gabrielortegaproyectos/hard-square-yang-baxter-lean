import Paper.Sections.FaceEquation
import Paper.Sections.Blocked

namespace Paper.Transfer

open Paper.FaceEquation

abbrev RowValid {n : ℕ} (r : Fin (n+1)→Bit) : Prop :=
  ∀ i, ¬(r i=1 ∧ r (i+1)=1)

abbrev Row (n : ℕ) := {r : Fin (n+1)→Bit // RowValid r}

abbrev compatible {n : ℕ} (x y : Row n) : Prop :=
  ∀ i, ¬(x.val i=1 ∧ y.val i=1)

def count {n : ℕ} (x : Row n) : ℕ := ∑ i,(x.val i).val

/-- Matrix indexed by cyclic hard-square rows, bottom row first, top row second. -/
def transfer {n : ℕ} {K : Type*} [CommMonoidWithZero K]
    (W : BinaryWeights K) : Matrix (Row n) (Row n) K :=
  fun x y=>∏ i,binary W (y.val i) (y.val (i+1)) (x.val i) (x.val (i+1))

def staggeredTransfer {n : ℕ} {K : Type*} [CommMonoidWithZero K]
    (W : Types K) : Matrix (Row n×Bit) (Row n×Bit) K :=
  fun x y=>if x.2=1-y.2 then
    ∏ i,binary (W (y.2+⟨i.val%2,Nat.mod_lt _ (by decide)⟩))
      (y.1.val i) (y.1.val (i+1)) (x.1.val i) (x.1.val (i+1))
    else 0

private theorem pure_local {K : Type*} [CommSemiring K] (A B C D : K)
    (a b c d : Bit)
    (hab : ¬(a=1 ∧ b=1)) (hcd : ¬(c=1 ∧ d=1))
    (hac : ¬(a=1 ∧ c=1)) (hbd : ¬(b=1 ∧ d=1)) :
    binary (pureFace A B C D) a b c d =
      A^a.val*B^b.val*C^c.val*D^d.val := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [binary,faceIndex,pureFace] at hab hcd hac hbd ⊢

private theorem blocked_vertical {K : Type*} [Zero K] (W : BinaryWeights K)
    (a b c d : Bit) (h : a=1 ∧ c=1) :
    binary W a b c d=0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [binary,faceIndex] at h ⊢

/-- The diagonal similarity reduction starts from T(Q)(x,y)
    = (CD)^|x| (AB)^|y| for compatible rows, zero otherwise. -/
theorem pure_transfer_entry {n : ℕ} {K : Type*} [CommSemiring K]
    (A B C D : K) (x y : Row n) :
    transfer (pureFace A B C D) x y =
      if compatible x y then (C*D)^(count x)*(A*B)^(count y) else 0 := by
  classical
  by_cases h : compatible x y
  · rw [if_pos h]
    unfold transfer
    have hlocal (i : Fin (n+1)) :
        binary (pureFace A B C D) (y.val i) (y.val (i+1)) (x.val i) (x.val (i+1)) =
          A^(y.val i).val*B^(y.val (i+1)).val*C^(x.val i).val*D^(x.val (i+1)).val :=
      pure_local A B C D _ _ _ _ (y.property i) (x.property i)
        (fun he=>h i ⟨he.2,he.1⟩) (fun he=>h (i+1) ⟨he.2,he.1⟩)
    simp_rw [hlocal,Finset.prod_mul_distrib]
    have hb := Equiv.prod_comp (Equiv.addRight (1:Fin (n+1))) (fun i=>B^(y.val i).val)
    have hd := Equiv.prod_comp (Equiv.addRight (1:Fin (n+1))) (fun i=>D^(x.val i).val)
    change (∏ i,B^(y.val (i+1)).val)=(∏ i,B^(y.val i).val) at hb
    change (∏ i,D^(x.val (i+1)).val)=(∏ i,D^(x.val i).val) at hd
    rw [hb,hd]
    have hp (k : K) (r : Row n) (S : Finset (Fin (n+1))) :
        (∏ i∈S,k^(r.val i).val)=k^(∑ i∈S,(r.val i).val) := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i S hi ih => simp [hi,ih,pow_add]
    rw [hp A,hp B,hp C,hp D]
    unfold count
    rw [mul_pow,mul_pow]
    ac_rfl
  · rw [if_neg h]
    change ¬ (∀ i, ¬(x.val i=1 ∧ y.val i=1)) at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    unfold transfer
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact blocked_vertical _ _ _ _ _ ⟨hi.2,hi.1⟩

def shiftRow {n : ℕ} (x : Row n) : Row n :=
  ⟨fun i=>x.val (i+1),fun i=>x.property (i+1)⟩

def unshiftRow {n : ℕ} (x : Row n) : Row n :=
  ⟨fun i=>x.val (i-1),by
    intro i
    have h := x.property (i-1)
    simpa only [sub_add_cancel,add_sub_cancel_right] using h⟩

def rowShift (n : ℕ) : Row n ≃ Row n where
  toFun := shiftRow
  invFun := unshiftRow
  left_inv := by intro x; apply Subtype.ext; funext i; simp [shiftRow,unshiftRow]
  right_inv := by intro x; apply Subtype.ext; funext i; simp [shiftRow,unshiftRow]

def shiftFace {K : Type*} [Zero K] [One K] : BinaryWeights K := ![1,1,0,0,1,1,1]
def inverseShiftFace {K : Type*} [Zero K] [One K] : BinaryWeights K := ![1,0,1,1,1,0,1]

private theorem shift_local {K : Type*} [CommMonoidWithZero K] (a b c d : Bit)
    (hab : ¬(a=1 ∧ b=1)) (hcd : ¬(c=1 ∧ d=1)) :
    binary (shiftFace (K:=K)) a b c d = if b=c then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [binary,faceIndex,shiftFace] at hab hcd ⊢

private theorem inverse_shift_local {K : Type*} [CommMonoidWithZero K] (a b c d : Bit)
    (hab : ¬(a=1 ∧ b=1)) (hcd : ¬(c=1 ∧ d=1)) :
    binary (inverseShiftFace (K:=K)) a b c d = if a=d then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [binary,faceIndex,inverseShiftFace] at hab hcd ⊢

theorem transfer_shift_entry {n : ℕ} {K : Type*} [CommMonoidWithZero K] (x y : Row n) :
    transfer (shiftFace (K:=K)) x y = if x=shiftRow y then 1 else 0 := by
  classical
  unfold transfer
  by_cases h : x=shiftRow y
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro i _
    rw [shift_local _ _ _ _ (y.property i) (x.property i)]
    have he := congrArg (fun r : Row n=>r.val i) h
    exact if_pos he.symm
  · rw [if_neg h]
    have hn : ∃ i,x.val i≠y.val (i+1) := by
      by_contra hn
      push Not at hn
      exact h (Subtype.ext (funext hn))
    obtain ⟨i,hi⟩ := hn
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [shift_local _ _ _ _ (y.property i) (x.property i)]
    exact if_neg (Ne.symm hi)

theorem transfer_inverse_shift_entry {n : ℕ} {K : Type*} [CommMonoidWithZero K] (x y : Row n) :
    transfer (inverseShiftFace (K:=K)) x y = if y=shiftRow x then 1 else 0 := by
  classical
  unfold transfer
  by_cases h : y=shiftRow x
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro i _
    rw [inverse_shift_local _ _ _ _ (y.property i) (x.property i)]
    exact if_pos (congrArg (fun r : Row n=>r.val i) h)
  · rw [if_neg h]
    have hn : ∃ i,y.val i≠x.val (i+1) := by
      by_contra hn
      push Not at hn
      exact h (Subtype.ext (funext hn))
    obtain ⟨i,hi⟩ := hn
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [inverse_shift_local _ _ _ _ (y.property i) (x.property i)]
    exact if_neg hi

theorem transfer_shift_covariant {n : ℕ} {K : Type*} [CommMonoidWithZero K]
    (W : BinaryWeights K) (x y : Row n) :
    transfer W (shiftRow x) (shiftRow y)=transfer W x y := by
  unfold transfer
  exact Equiv.prod_comp (Equiv.addRight (1:Fin (n+1)))
    (fun i=>binary W (y.val i) (y.val (i+1)) (x.val i) (x.val (i+1)))

def commute {n : ℕ} {K : Type*} [CommSemiring K] (Q W : BinaryWeights K) : Prop := by
  classical
  exact transfer (n:=n) Q * transfer W = transfer W * transfer Q

/-- The statement of Proposition 4.1 at circumference n+1, for the canonical
    pure face of activity z. It is a definition, not an assumption: it is proved
    for n+1 = 4, 5, 6, 7 (`binaryCommutation_four`, …, `binaryCommutation_seven`). -/
def binaryCommutation (n : ℕ) : Prop :=
  ∀ z : ℂ,z≠0 → ∀ W : BinaryWeights ℂ,transfer (n:=n) W≠0 →
    (commute (n:=n) (pureFace z 1 1 1) W ↔
      ∃ k : ℂ, transfer (n:=n) W=k • transfer (pureFace z 1 1 1) ∨
        transfer (n:=n) W=k • transfer (shiftFace (K:=ℂ)) ∨
        transfer (n:=n) W=k • transfer (inverseShiftFace (K:=ℂ)))

abbrev BlockFace := Fin 3 × Fin 3 × Fin 3 × Fin 3

theorem blocked_row_count :
    ((Finset.univ : Finset BlockFace).filter
      (fun f=>Paper.Blocked.admissible f.1 f.2.1 f.2.2.1 f.2.2.2)).card=41 := by decide

theorem blocked_vertical_count :
    ((Finset.univ : Finset BlockFace).filter
      (fun f=>Paper.Blocked.verticalFace f.1 f.2.1 f.2.2.1 f.2.2.2)).card=35 := by decide

theorem blocked_union_count :
    ((Finset.univ : Finset BlockFace).filter
      (fun f=>Paper.Blocked.admissible f.1 f.2.1 f.2.2.1 f.2.2.2 ||
        Paper.Blocked.verticalFace f.1 f.2.1 f.2.2.1 f.2.2.2)).card=49 := by decide

theorem binary_face_count :
    ((Finset.univ : Finset (Bit×Bit×Bit×Bit)).filter
      (fun f=>(faceIndex f.1 f.2.1 f.2.2.1 f.2.2.2).isSome)).card=7 := by decide

end Paper.Transfer
