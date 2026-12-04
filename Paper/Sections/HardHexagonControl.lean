import Paper.Sections.BinaryGlobalLinear7
import Paper.Sections.TransferDiagonalReduction
import Paper.Sections.BaxterSurface

namespace Paper.Transfer

open Paper.FaceEquation

noncomputable def hhFace (a b c d : ℂ) : BinaryWeights ℂ := ![1,1,a,1,b,c,d]

noncomputable def hhReference : BinaryWeights ℂ := hhFace 1 1 2 0

noncomputable def hhMonomial (e : Fin 4 → ℕ) (a b c d : ℂ) : ℂ :=
  a^(e 0)*b^(e 1)*c^(e 2)*d^(e 3)

def hhBase (e : Fin 4 → ℕ) : ℤ :=
  if e 3 = 0 then 2^(e 2) else 0

theorem hhBase_eval (e : Fin 4 → ℕ) :
    (hhBase e : ℂ) = hhMonomial e 1 1 2 0 := by
  by_cases h : e 3 = 0
  · simp [hhBase,hhMonomial,h]
  · simp [hhBase,hhMonomial,h,zero_pow h]

noncomputable def hhEntry {N M L : ℕ} (P : Fin L → Fin 4 → ℕ)
    (I : Fin M → Fin M → Fin L) (a b c d : ℂ) (i j : Fin M) : ℂ :=
  if binaryRankOK N i.val j.val = true then hhMonomial (P (I i j)) a b c d else 0

def hhCoeff (N : ℕ) {M L : ℕ} (P : Fin L → Fin 4 → ℕ)
    (I : Fin M → Fin M → Fin L) (i k : Fin M) (p : Fin L) : ℤ :=
  ∑ j : Fin M, if binaryRankOK N i.val j.val = true ∧ binaryRankOK N j.val k.val = true then
    (if p = I j k then hhBase (P (I i j)) else 0) -
    (if p = I i j then hhBase (P (I j k)) else 0)
  else 0

noncomputable def hhEval {L : ℕ} (P : Fin L → Fin 4 → ℕ) (r : Fin L → ℤ)
    (a b c d : ℂ) : ℂ :=
  ∑ p, (r p : ℂ) * hhMonomial (P p) a b c d

theorem hhEval_residual (N : ℕ) {M L : ℕ} (P : Fin L → Fin 4 → ℕ)
    (I : Fin M → Fin M → Fin L) (a b c d : ℂ) (i k : Fin M) :
    hhEval P (hhCoeff N P I i k) a b c d =
      ∑ j : Fin M, (hhEntry (N:=N) P I 1 1 2 0 i j *
        hhEntry (N:=N) P I a b c d j k -
        hhEntry (N:=N) P I a b c d i j * hhEntry (N:=N) P I 1 1 2 0 j k) := by
  classical
  unfold hhEval hhCoeff
  simp only [Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : binaryRankOK N i.val j.val = true <;>
    by_cases hj : binaryRankOK N j.val k.val = true
  · simp only [hi,hj,true_and,if_true,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
    simp [hhEntry,hi,hj,hhBase_eval,mul_comm]
  · simp [hhEntry,hi,hj]
  · simp [hhEntry,hi,hj]
  · simp [hhEntry,hi,hj]

private theorem hhEntry_actual {n N M L : ℕ} (E : Fin M ≃ Row n)
    (P : Fin L → Fin 4 → ℕ) (I : Fin M → Fin M → Fin L)
    (hcompat : ∀ i j, compatible (E i) (E j) ↔ binaryRankOK N i.val j.val = true)
    (hface : ∀ (i j : Fin M) (c : Fin 7), rowFaceCount (E i) (E j) c =
      binaryRankStrip N i.val j.val c.val)
    (hp : ∀ i j, binaryRankOK N i.val j.val = true →
      P (I i j) 0 = binaryRankStrip N i.val j.val 2 ∧
      P (I i j) 1 = binaryRankStrip N i.val j.val 4 ∧
      P (I i j) 2 = binaryRankStrip N i.val j.val 5 ∧
      P (I i j) 3 = binaryRankStrip N i.val j.val 6)
    (a b c d : ℂ) (i j : Fin M) :
    transfer (hhFace a b c d) (E i) (E j) = hhEntry (N:=N) P I a b c d i j := by
  by_cases hc : compatible (E i) (E j)
  · have ho := (hcompat i j).mp hc
    obtain ⟨h0,h1,h2,h3⟩ := hp i j ho
    rw [transfer_grouped _ _ _ hc]
    simp_rw [hface]
    simp [hhEntry,ho,hhMonomial,hhFace,Fin.prod_univ_succ,h0,h1,h2,h3]
    ring
  · have ho : binaryRankOK N i.val j.val ≠ true := fun h => hc ((hcompat i j).mpr h)
    rw [transfer_incompatible_zero _ _ _ hc]
    simp [hhEntry,ho]

private theorem hhCommute_iff {n N M L : ℕ} (E : Fin M ≃ Row n)
    (P : Fin L → Fin 4 → ℕ) (I : Fin M → Fin M → Fin L)
    (hcompat : ∀ i j, compatible (E i) (E j) ↔ binaryRankOK N i.val j.val = true)
    (hface : ∀ (i j : Fin M) (c : Fin 7), rowFaceCount (E i) (E j) c =
      binaryRankStrip N i.val j.val c.val)
    (hp : ∀ i j, binaryRankOK N i.val j.val = true →
      P (I i j) 0 = binaryRankStrip N i.val j.val 2 ∧
      P (I i j) 1 = binaryRankStrip N i.val j.val 4 ∧
      P (I i j) 2 = binaryRankStrip N i.val j.val 5 ∧
      P (I i j) 3 = binaryRankStrip N i.val j.val 6)
    (a b c d : ℂ) :
    commute (n:=n) hhReference (hhFace a b c d) ↔
      ∀ i k : Fin M, hhEval P (hhCoeff N P I i k) a b c d = 0 := by
  classical
  have he (i k : Fin M) : hhEval P (hhCoeff N P I i k) a b c d =
      ((transfer (n:=n) hhReference * transfer (hhFace a b c d) -
        transfer (hhFace a b c d) * transfer hhReference) : Matrix (Row n) (Row n) ℂ) (E i) (E k) := by
    rw [hhEval_residual]
    simp only [hhReference,Matrix.sub_apply,Matrix.mul_apply]
    rw [← Equiv.sum_comp E (fun j : Row n => transfer (hhFace 1 1 2 0) (E i) j *
      transfer (hhFace a b c d) j (E k)),
      ← Equiv.sum_comp E (fun j : Row n => transfer (hhFace a b c d) (E i) j *
      transfer (hhFace 1 1 2 0) j (E k)), ← Finset.sum_sub_distrib]
    simp_rw [hhEntry_actual E P I hcompat hface hp]
  unfold commute
  constructor
  · intro h i k
    rw [he,h,sub_self]
    rfl
  · intro h
    ext x y
    obtain ⟨i,rfl⟩ := E.surjective x
    obtain ⟨k,rfl⟩ := E.surjective y
    have hh := h i k
    rw [he,Matrix.sub_apply] at hh
    exact sub_eq_zero.mp hh

private def hhRow4 (i : Fin 7) : Row 3 := ⟨binaryRows4 i,binaryRows4_valid i⟩
private theorem hhRow4_compatible : ∀ i j : Fin 7,
    compatible (hhRow4 i) (hhRow4 j) ↔ binaryRankOK 4 i.val j.val = true := by decide
private theorem hhRow4_face : ∀ (i j : Fin 7) (c : Fin 7),
    rowFaceCount (hhRow4 i) (hhRow4 j) c = binaryRankStrip 4 i.val j.val c.val := by decide

/-- The common equations of the positive control on the normalized chart. -/
def hhCurve (a b c d : ℂ) : Prop :=
  2*a-c=0 ∧ 2*b*c+c*d-c-2=0 ∧ 2*b*d+c-2=0 ∧ c^2-c*d^2+c*d-2*c+2*d=0

def hhProfile4 : Fin 11 → Fin 4 → ℕ := ![![0,0,0,0],![0,0,1,0],![0,0,2,0],![0,1,1,0],![0,1,1,1],![0,2,0,2],![1,0,0,0],![1,0,0,1],![1,0,1,0],![1,1,0,1],![2,0,0,0]]
def hhIndex4 : Fin 7 → Fin 7 → Fin 11 := ![![0,1,1,1,2,1,2],![6,0,3,8,0,7,4],![6,7,0,3,4,8,0],![6,8,7,0,0,3,4],![10,0,9,0,0,9,5],![6,3,8,7,4,0,0],![10,9,0,9,5,0,0]]
def hhRowIndex4 : Fin 7 → Fin 7 → Fin 9 := ![![0,1,1,1,2,1,2],![3,4,4,4,5,4,5],![3,4,4,4,5,4,5],![3,4,4,4,5,4,5],![6,7,7,7,8,7,8],![3,4,4,4,5,4,5],![6,7,7,7,8,7,8]]
def hhRows4 : Fin 9 → Fin 11 → ℤ := ![![0,(-4),(-2),0,0,0,8,0,0,0,8],![(-2),(-3),0,2,0,0,0,2,2,4,0],![(-4),0,1,0,4,4,0,0,0,0,0],![1,0,0,(-1),(-1),0,3,(-1),(-1),0,0],![0,1,0,0,0,0,(-2),0,0,0,0],![0,0,1,0,2,0,(-4),0,0,0,0],![1,0,0,0,0,(-1),0,0,0,(-2),(-1)],![0,1,0,0,0,0,0,0,0,(-2),(-2)],![0,0,1,0,0,0,0,0,0,0,(-4)]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem hhProfile4_valid : ∀ i j : Fin 7, binaryRankOK 4 i.val j.val = true →
    hhProfile4 (hhIndex4 i j) 0 = binaryRankStrip 4 i.val j.val 2 ∧
    hhProfile4 (hhIndex4 i j) 1 = binaryRankStrip 4 i.val j.val 4 ∧
    hhProfile4 (hhIndex4 i j) 2 = binaryRankStrip 4 i.val j.val 5 ∧
    hhProfile4 (hhIndex4 i j) 3 = binaryRankStrip 4 i.val j.val 6 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private theorem hhRows4_valid : ∀ (i k : Fin 7) (p : Fin 11),
    hhCoeff 4 hhProfile4 hhIndex4 i k p = hhRows4 (hhRowIndex4 i k) p := by decide

private theorem hhCommute4_iff (a b c d : ℂ) :
    commute (n:=3) hhReference (hhFace a b c d) ↔
      ∀ i k : Fin 7, hhEval hhProfile4 (hhCoeff 4 hhProfile4 hhIndex4 i k) a b c d = 0 :=
  hhCommute_iff rowEquiv4 hhProfile4 hhIndex4 hhRow4_compatible hhRow4_face hhProfile4_valid a b c d

private theorem hh4_row_0 (a b c d : ℂ) :
    hhEval hhProfile4 (hhRows4 0) a b c d = (8 : ℂ)*a^2 + (8 : ℂ)*a + (-2 : ℂ)*c^2 + (-4 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((-4 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((-2 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^0*d^2) + (((8 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((8 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + ((0 : ℂ)))))))))))) = _
  norm_num
  ring

private theorem hh4_row_1 (a b c d : ℂ) :
    hhEval hhProfile4 (hhRows4 1) a b c d = (4 : ℂ)*a*b*d + (2 : ℂ)*a*c + (2 : ℂ)*a*d + (2 : ℂ)*b*c + (-3 : ℂ)*c + (-2 : ℂ) := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((-2 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((-3 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((4 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + ((0 : ℂ)))))))))))) = _
  norm_num
  ring

private theorem hh4_row_2 (a b c d : ℂ) :
    hhEval hhProfile4 (hhRows4 2) a b c d = (4 : ℂ)*b^2*d^2 + (4 : ℂ)*b*c*d + (1 : ℂ)*c^2 + (-4 : ℂ) := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((-4 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((4 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((4 : ℤ) : ℂ) * (a^0*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + ((0 : ℂ)))))))))))) = _
  norm_num
  ring

private theorem hh4_row_3 (a b c d : ℂ) :
    hhEval hhProfile4 (hhRows4 3) a b c d = (-1 : ℂ)*a*c + (-1 : ℂ)*a*d + (3 : ℂ)*a + (-1 : ℂ)*b*c*d + (-1 : ℂ)*b*c + (1 : ℂ) := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((1 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((-1 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((-1 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^0*d^2) + (((3 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((-1 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((-1 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + ((0 : ℂ)))))))))))) = _
  norm_num
  ring

private theorem hh4_row_4 (a b c d : ℂ) :
    hhEval hhProfile4 (hhRows4 4) a b c d = (-2 : ℂ)*a + (1 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^0*d^2) + (((-2 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + ((0 : ℂ)))))))))))) = _
  norm_num
  ring

private theorem hh4_row_5 (a b c d : ℂ) :
    hhEval hhProfile4 (hhRows4 5) a b c d = (-4 : ℂ)*a + (2 : ℂ)*b*c*d + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^0*d^2) + (((-4 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + ((0 : ℂ)))))))))))) = _
  norm_num
  ring

private theorem hh4_row_6 (a b c d : ℂ) :
    hhEval hhProfile4 (hhRows4 6) a b c d = (-1 : ℂ)*a^2 + (-2 : ℂ)*a*b*d + (-1 : ℂ)*b^2*d^2 + (1 : ℂ) := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((1 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((-1 : ℤ) : ℂ) * (a^0*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((-1 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + ((0 : ℂ)))))))))))) = _
  norm_num
  ring

private theorem hh4_row_7 (a b c d : ℂ) :
    hhEval hhProfile4 (hhRows4 7) a b c d = (-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*d + (1 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((-2 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + ((0 : ℂ)))))))))))) = _
  norm_num
  ring

private theorem hh4_row_8 (a b c d : ℂ) :
    hhEval hhProfile4 (hhRows4 8) a b c d = (-4 : ℂ)*a^2 + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((-4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + ((0 : ℂ)))))))))))) = _
  norm_num
  ring

/-- Every point of the common hard-hexagon curve commutes at circumference 4. -/
theorem hhCurve_commute4 (a b c d : ℂ) (h : hhCurve a b c d) :
    commute (n:=3) hhReference (hhFace a b c d) := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  apply (hhCommute4_iff a b c d).mpr
  intro i k
  have he : hhCoeff 4 hhProfile4 hhIndex4 i k = hhRows4 (hhRowIndex4 i k) :=
    funext (hhRows4_valid i k)
  rw [he]
  generalize hhRowIndex4 i k = r
  fin_cases r
  · change hhEval hhProfile4 (hhRows4 0) a b c d = 0
    rw [hh4_row_0]
    have hcert : (1 : ℂ) * ((8 : ℂ)*a^2 + (8 : ℂ)*a + (-2 : ℂ)*c^2 + (-4 : ℂ)*c) = 0 := by
      linear_combination ((4 : ℂ)*a + (2 : ℂ)*c + (4 : ℂ)) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile4 (hhRows4 1) a b c d = 0
    rw [hh4_row_1]
    have hcert : (1 : ℂ) * ((4 : ℂ)*a*b*d + (2 : ℂ)*a*c + (2 : ℂ)*a*d + (2 : ℂ)*b*c + (-3 : ℂ)*c + (-2 : ℂ)) = 0 := by
      linear_combination ((2 : ℂ)*b*d + (1 : ℂ)*c + (1 : ℂ)*d) * h0 + ((1 : ℂ)*d + (1 : ℂ)) * h1 + ((1 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile4 (hhRows4 2) a b c d = 0
    rw [hh4_row_2]
    have hcert : (1 : ℂ) * ((4 : ℂ)*b^2*d^2 + (4 : ℂ)*b*c*d + (1 : ℂ)*c^2 + (-4 : ℂ)) = 0 := by
      linear_combination ((1 : ℂ)*d) * h1 + ((2 : ℂ)*b*d + (2 : ℂ)) * h2 + ((1 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile4 (hhRows4 3) a b c d = 0
    rw [hh4_row_3]
    have hcert : (2 : ℂ) * ((-1 : ℂ)*a*c + (-1 : ℂ)*a*d + (3 : ℂ)*a + (-1 : ℂ)*b*c*d + (-1 : ℂ)*b*c + (1 : ℂ)) = 0 := by
      linear_combination ((-1 : ℂ)*c + (-1 : ℂ)*d + (3 : ℂ)) * h0 + ((-1 : ℂ)*d + (-1 : ℂ)) * h1 + ((-1 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile4 (hhRows4 4) a b c d = 0
    rw [hh4_row_4]
    have hcert : (1 : ℂ) * ((-2 : ℂ)*a + (1 : ℂ)*c) = 0 := by
      linear_combination ((-1 : ℂ)) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile4 (hhRows4 5) a b c d = 0
    rw [hh4_row_5]
    have hcert : (1 : ℂ) * ((-4 : ℂ)*a + (2 : ℂ)*b*c*d + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((-2 : ℂ)) * h0 + ((1 : ℂ)*d) * h1 + ((1 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile4 (hhRows4 6) a b c d = 0
    rw [hh4_row_6]
    have hcert : (4 : ℂ) * ((-1 : ℂ)*a^2 + (-2 : ℂ)*a*b*d + (-1 : ℂ)*b^2*d^2 + (1 : ℂ)) = 0 := by
      linear_combination ((-2 : ℂ)*a + (-4 : ℂ)*b*d + (-1 : ℂ)*c) * h0 + ((-1 : ℂ)*d) * h1 + ((-2 : ℂ)*b*d + (-2 : ℂ)) * h2 + ((-1 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile4 (hhRows4 7) a b c d = 0
    rw [hh4_row_7]
    have hcert : (2 : ℂ) * ((-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*d + (1 : ℂ)*c) = 0 := by
      linear_combination ((-2 : ℂ)*a + (-2 : ℂ)*b*d + (-1 : ℂ)*c) * h0 + ((-1 : ℂ)*d) * h1 + ((-1 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile4 (hhRows4 8) a b c d = 0
    rw [hh4_row_8]
    have hcert : (1 : ℂ) * ((-4 : ℂ)*a^2 + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((-2 : ℂ)*a + (-1 : ℂ)*c) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)

/-- Conversely the actual commutation equations force the same four curve equations. -/
theorem hhCommute4_curve (a b c d : ℂ) (h : commute (n:=3) hhReference (hhFace a b c d)) :
    hhCurve a b c d := by
  have hc := (hhCommute4_iff a b c d).mp h
  have hr1 := hc 0 1
  have he1 : hhCoeff 4 hhProfile4 hhIndex4 0 1 = hhRows4 1 := funext (hhRows4_valid 0 1)
  rw [he1,hh4_row_1] at hr1
  have hr2 := hc 0 4
  have he2 : hhCoeff 4 hhProfile4 hhIndex4 0 4 = hhRows4 2 := funext (hhRows4_valid 0 4)
  rw [he2,hh4_row_2] at hr2
  have hr3 := hc 1 0
  have he3 : hhCoeff 4 hhProfile4 hhIndex4 1 0 = hhRows4 3 := funext (hhRows4_valid 1 0)
  rw [he3,hh4_row_3] at hr3
  have hr4 := hc 1 1
  have he4 : hhCoeff 4 hhProfile4 hhIndex4 1 1 = hhRows4 4 := funext (hhRows4_valid 1 1)
  rw [he4,hh4_row_4] at hr4
  have hr5 := hc 1 4
  have he5 : hhCoeff 4 hhProfile4 hhIndex4 1 4 = hhRows4 5 := funext (hhRows4_valid 1 4)
  rw [he5,hh4_row_5] at hr5
  have hg0 : 2*a-c = 0 := by
    have hcert : (-1 : ℂ) * (2*a-c) = 0 := by
      linear_combination ((1 : ℂ)) * hr4
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  have hg1 : 2*b*c+c*d-c-2 = 0 := by
    have hcert : (1 : ℂ) * (2*b*c+c*d-c-2) = 0 := by
      linear_combination ((1 : ℂ)*c + (1 : ℂ)*d + (-1 : ℂ)) * hr4 + ((-2 : ℂ)) * hr3 + ((-1 : ℂ)) * hr5
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  have hg2 : 2*b*d+c-2 = 0 := by
    have hcert : (2 : ℂ) * (2*b*d+c-2) = 0 := by
      linear_combination ((-2 : ℂ)*b*d + (-1 : ℂ)*c + (1 : ℂ)*d) * hr1 + ((2 : ℂ)*a) * hr2 + ((2 : ℂ)*b + (1 : ℂ)*d + (-5 : ℂ)) * hr5 + ((-4 : ℂ)*b + (-1 : ℂ)*c*d + (2 : ℂ)*c + (3 : ℂ)*d) * hr4 + ((2 : ℂ)*d + (-4 : ℂ)) * hr3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  have hg3 : c^2-c*d^2+c*d-2*c+2*d = 0 := by
    have hcert : (1 : ℂ) * (c^2-c*d^2+c*d-2*c+2*d) = 0 := by
      linear_combination ((-1 : ℂ)*c*d + (-1 : ℂ)*d^2 + (1 : ℂ)*d + (-2 : ℂ)) * hr4 + ((2 : ℂ)*d) * hr3 + ((1 : ℂ)*d + (1 : ℂ)) * hr5
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  exact ⟨hg0,hg1,hg2,hg3⟩

theorem hhCommute4_curve_iff (a b c d : ℂ) :
    commute (n:=3) hhReference (hhFace a b c d) ↔ hhCurve a b c d :=
  ⟨hhCommute4_curve a b c d,hhCurve_commute4 a b c d⟩

def hhProfile5 : Fin 16 → Fin 4 → ℕ := ![![0,0,0,0],![0,0,1,0],![0,0,2,0],![0,1,1,0],![0,1,1,1],![0,1,2,0],![0,2,1,1],![1,0,0,0],![1,0,0,1],![1,0,1,0],![1,0,1,1],![1,1,0,1],![1,1,0,2],![1,1,1,0],![2,0,0,0],![2,0,0,1]]
def hhIndex5 : Fin 11 → Fin 11 → Fin 16 := ![![0,1,1,1,2,1,2,2,1,2,2],![7,0,3,9,0,9,0,5,8,4,10],![7,8,0,3,4,9,10,0,9,0,5],![7,9,8,0,0,3,5,4,9,10,0],![14,0,11,0,0,13,0,6,15,12,0],![7,9,9,8,10,0,0,0,3,5,4],![14,0,13,15,0,0,0,0,11,6,12],![14,15,0,11,12,0,0,0,13,0,6],![7,3,9,9,5,8,4,10,0,0,0],![14,11,0,13,6,15,12,0,0,0,0],![14,13,15,0,0,11,6,12,0,0,0]]
def hhRowIndex5 : Fin 11 → Fin 11 → Fin 21 := ![![0,1,1,1,2,1,2,2,1,2,2],![3,4,5,6,7,5,8,9,10,8,11],![3,10,4,5,8,6,11,7,5,8,9],![3,5,10,4,8,5,9,8,6,11,7],![12,13,13,14,15,16,17,17,18,19,20],![3,6,5,10,11,4,7,8,5,9,8],![12,14,16,18,20,13,15,17,13,17,19],![12,18,13,13,19,14,20,15,16,17,17],![3,5,6,5,9,10,8,11,4,7,8],![12,13,14,16,17,18,19,20,13,15,17],![12,16,18,13,17,13,17,19,14,20,15]]
def hhRows5 : Fin 21 → Fin 16 → ℤ := ![![0,(-5),(-5),0,0,0,0,10,0,0,0,0,0,0,20,0],![(-2),(-5),(-2),2,0,0,0,0,2,4,0,4,0,4,0,4],![(-4),(-4),1,0,2,2,4,0,0,0,2,0,4,0,0,0],![1,0,0,(-1),(-1),(-1),0,5,(-1),(-2),(-1),0,0,0,4,0],![0,1,0,0,0,0,0,(-2),0,0,(-2),0,0,0,0,4],![0,1,0,0,0,0,0,(-2),0,0,0,0,0,0,0,0],![0,1,0,0,(-2),0,0,(-2),0,0,0,4,0,0,0,0],![0,0,1,0,2,0,0,(-4),(-4),0,2,0,4,0,0,0],![0,0,1,0,0,2,0,(-4),0,(-4),2,0,0,0,0,0],![0,0,1,0,2,0,0,(-4),0,0,0,0,0,0,0,0],![0,1,0,0,0,(-2),0,(-2),0,0,0,0,0,4,0,0],![0,0,1,(-4),2,2,4,(-4),0,0,0,0,0,0,0,0],![1,0,0,0,0,0,(-1),2,0,0,0,(-1),(-1),(-1),(-1),(-1)],![0,1,0,0,0,0,0,0,0,2,0,0,0,(-2),(-2),(-2)],![0,1,0,0,0,0,0,0,2,0,0,(-2),(-2),0,(-2),(-2)],![0,0,1,0,0,0,0,0,0,0,2,0,0,0,(-4),(-4)],![0,1,0,0,0,0,0,0,0,0,0,(-2),0,0,(-2),0],![0,0,1,0,0,0,0,0,0,0,0,0,0,0,(-4),0],![0,1,0,2,0,0,(-2),0,0,0,0,(-2),0,(-2),(-2),0],![0,0,1,0,0,2,0,0,0,0,0,0,0,(-4),(-4),0],![0,0,1,0,2,0,0,0,0,0,0,(-4),0,0,(-4),0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem hhProfile5_valid : ∀ i j : Fin 11, binaryRankOK 5 i.val j.val = true →
    hhProfile5 (hhIndex5 i j) 0 = binaryRankStrip 5 i.val j.val 2 ∧
    hhProfile5 (hhIndex5 i j) 1 = binaryRankStrip 5 i.val j.val 4 ∧
    hhProfile5 (hhIndex5 i j) 2 = binaryRankStrip 5 i.val j.val 5 ∧
    hhProfile5 (hhIndex5 i j) 3 = binaryRankStrip 5 i.val j.val 6 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private theorem hhRows5_valid : ∀ (i k : Fin 11) (p : Fin 16),
    hhCoeff 5 hhProfile5 hhIndex5 i k p = hhRows5 (hhRowIndex5 i k) p := by decide

private theorem hhCommute5_iff (a b c d : ℂ) :
    commute (n:=4) hhReference (hhFace a b c d) ↔
      ∀ i k : Fin 11, hhEval hhProfile5 (hhCoeff 5 hhProfile5 hhIndex5 i k) a b c d = 0 :=
  hhCommute_iff rankRowEquiv5 hhProfile5 hhIndex5 rankRow5_compatible rankRow5_faceCount hhProfile5_valid a b c d

private theorem hh5_row_0 (a b c d : ℂ) :
    hhEval hhProfile5 (hhRows5 0) a b c d = (20 : ℂ)*a^2 + (10 : ℂ)*a + (-5 : ℂ)*c^2 + (-5 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((-5 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((-5 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((10 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((20 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + ((0 : ℂ))))))))))))))))) = _
  norm_num
  ring

private theorem hh5_row_1 (a b c d : ℂ) :
    hhEval hhProfile5 (hhRows5 1) a b c d = (4 : ℂ)*a^2*d + (4 : ℂ)*a*b*c + (4 : ℂ)*a*b*d + (4 : ℂ)*a*c + (2 : ℂ)*a*d + (2 : ℂ)*b*c + (-2 : ℂ)*c^2 + (-5 : ℂ)*c + (-2 : ℂ) := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((-2 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((-5 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((-2 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((4 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((4 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((4 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + ((0 : ℂ))))))))))))))))) = _
  norm_num
  ring

private theorem hh5_row_2 (a b c d : ℂ) :
    hhEval hhProfile5 (hhRows5 2) a b c d = (4 : ℂ)*a*b*d^2 + (2 : ℂ)*a*c*d + (4 : ℂ)*b^2*c*d + (2 : ℂ)*b*c^2 + (2 : ℂ)*b*c*d + (1 : ℂ)*c^2 + (-4 : ℂ)*c + (-4 : ℂ) := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((-4 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((-4 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((4 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((4 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + ((0 : ℂ))))))))))))))))) = _
  norm_num
  ring

private theorem hh5_row_3 (a b c d : ℂ) :
    hhEval hhProfile5 (hhRows5 3) a b c d = (4 : ℂ)*a^2 + (-1 : ℂ)*a*c*d + (-2 : ℂ)*a*c + (-1 : ℂ)*a*d + (5 : ℂ)*a + (-1 : ℂ)*b*c^2 + (-1 : ℂ)*b*c*d + (-1 : ℂ)*b*c + (1 : ℂ) := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((1 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((-1 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((-1 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((-1 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((5 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((-1 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((-2 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((-1 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + ((0 : ℂ))))))))))))))))) = _
  norm_num
  ring

private theorem hh5_row_4 (a b c d : ℂ) :
    hhEval hhProfile5 (hhRows5 4) a b c d = (4 : ℂ)*a^2*d + (-2 : ℂ)*a*c*d + (-2 : ℂ)*a + (1 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((-2 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((-2 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + ((0 : ℂ))))))))))))))))) = _
  norm_num
  ring

private theorem hh5_row_5 (a b c d : ℂ) :
    hhEval hhProfile5 (hhRows5 5) a b c d = (-2 : ℂ)*a + (1 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((-2 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + ((0 : ℂ))))))))))))))))) = _
  norm_num
  ring

private theorem hh5_row_6 (a b c d : ℂ) :
    hhEval hhProfile5 (hhRows5 6) a b c d = (4 : ℂ)*a*b*d + (-2 : ℂ)*a + (-2 : ℂ)*b*c*d + (1 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((-2 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((-2 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((4 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + ((0 : ℂ))))))))))))))))) = _
  norm_num
  ring

private theorem hh5_row_7 (a b c d : ℂ) :
    hhEval hhProfile5 (hhRows5 7) a b c d = (4 : ℂ)*a*b*d^2 + (2 : ℂ)*a*c*d + (-4 : ℂ)*a*d + (-4 : ℂ)*a + (2 : ℂ)*b*c*d + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((-4 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((-4 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((4 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + ((0 : ℂ))))))))))))))))) = _
  norm_num
  ring

private theorem hh5_row_8 (a b c d : ℂ) :
    hhEval hhProfile5 (hhRows5 8) a b c d = (2 : ℂ)*a*c*d + (-4 : ℂ)*a*c + (-4 : ℂ)*a + (2 : ℂ)*b*c^2 + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((-4 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((-4 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + ((0 : ℂ))))))))))))))))) = _
  norm_num
  ring

private theorem hh5_row_9 (a b c d : ℂ) :
    hhEval hhProfile5 (hhRows5 9) a b c d = (-4 : ℂ)*a + (2 : ℂ)*b*c*d + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((-4 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + ((0 : ℂ))))))))))))))))) = _
  norm_num
  ring

private theorem hh5_row_10 (a b c d : ℂ) :
    hhEval hhProfile5 (hhRows5 10) a b c d = (4 : ℂ)*a*b*c + (-2 : ℂ)*a + (-2 : ℂ)*b*c^2 + (1 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((-2 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((-2 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((4 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + ((0 : ℂ))))))))))))))))) = _
  norm_num
  ring

private theorem hh5_row_11 (a b c d : ℂ) :
    hhEval hhProfile5 (hhRows5 11) a b c d = (-4 : ℂ)*a + (4 : ℂ)*b^2*c*d + (2 : ℂ)*b*c^2 + (2 : ℂ)*b*c*d + (-4 : ℂ)*b*c + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((-4 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((4 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((-4 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + ((0 : ℂ))))))))))))))))) = _
  norm_num
  ring

private theorem hh5_row_12 (a b c d : ℂ) :
    hhEval hhProfile5 (hhRows5 12) a b c d = (-1 : ℂ)*a^2*d + (-1 : ℂ)*a^2 + (-1 : ℂ)*a*b*c + (-1 : ℂ)*a*b*d^2 + (-1 : ℂ)*a*b*d + (2 : ℂ)*a + (-1 : ℂ)*b^2*c*d + (1 : ℂ) := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((1 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((-1 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((-1 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((-1 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((-1 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((-1 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((-1 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + ((0 : ℂ))))))))))))))))) = _
  norm_num
  ring

private theorem hh5_row_13 (a b c d : ℂ) :
    hhEval hhProfile5 (hhRows5 13) a b c d = (-2 : ℂ)*a^2*d + (-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*c + (2 : ℂ)*a*c + (1 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((-2 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((-2 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + ((0 : ℂ))))))))))))))))) = _
  norm_num
  ring

private theorem hh5_row_14 (a b c d : ℂ) :
    hhEval hhProfile5 (hhRows5 14) a b c d = (-2 : ℂ)*a^2*d + (-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*d^2 + (-2 : ℂ)*a*b*d + (2 : ℂ)*a*d + (1 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((-2 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((-2 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + ((0 : ℂ))))))))))))))))) = _
  norm_num
  ring

private theorem hh5_row_15 (a b c d : ℂ) :
    hhEval hhProfile5 (hhRows5 15) a b c d = (-4 : ℂ)*a^2*d + (-4 : ℂ)*a^2 + (2 : ℂ)*a*c*d + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((-4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((-4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + ((0 : ℂ))))))))))))))))) = _
  norm_num
  ring

private theorem hh5_row_16 (a b c d : ℂ) :
    hhEval hhProfile5 (hhRows5 16) a b c d = (-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*d + (1 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((-2 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + ((0 : ℂ))))))))))))))))) = _
  norm_num
  ring

private theorem hh5_row_17 (a b c d : ℂ) :
    hhEval hhProfile5 (hhRows5 17) a b c d = (-4 : ℂ)*a^2 + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((-4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + ((0 : ℂ))))))))))))))))) = _
  norm_num
  ring

private theorem hh5_row_18 (a b c d : ℂ) :
    hhEval hhProfile5 (hhRows5 18) a b c d = (-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*c + (-2 : ℂ)*a*b*d + (-2 : ℂ)*b^2*c*d + (2 : ℂ)*b*c + (1 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((-2 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((-2 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + ((0 : ℂ))))))))))))))))) = _
  norm_num
  ring

private theorem hh5_row_19 (a b c d : ℂ) :
    hhEval hhProfile5 (hhRows5 19) a b c d = (-4 : ℂ)*a^2 + (-4 : ℂ)*a*b*c + (2 : ℂ)*b*c^2 + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((-4 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((-4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + ((0 : ℂ))))))))))))))))) = _
  norm_num
  ring

private theorem hh5_row_20 (a b c d : ℂ) :
    hhEval hhProfile5 (hhRows5 20) a b c d = (-4 : ℂ)*a^2 + (-4 : ℂ)*a*b*d + (2 : ℂ)*b*c*d + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((-4 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((-4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + ((0 : ℂ))))))))))))))))) = _
  norm_num
  ring

/-- Every point of the common hard-hexagon curve commutes at circumference 5. -/
theorem hhCurve_commute5 (a b c d : ℂ) (h : hhCurve a b c d) :
    commute (n:=4) hhReference (hhFace a b c d) := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  apply (hhCommute5_iff a b c d).mpr
  intro i k
  have he : hhCoeff 5 hhProfile5 hhIndex5 i k = hhRows5 (hhRowIndex5 i k) :=
    funext (hhRows5_valid i k)
  rw [he]
  generalize hhRowIndex5 i k = r
  fin_cases r
  · change hhEval hhProfile5 (hhRows5 0) a b c d = 0
    rw [hh5_row_0]
    have hcert : (1 : ℂ) * ((20 : ℂ)*a^2 + (10 : ℂ)*a + (-5 : ℂ)*c^2 + (-5 : ℂ)*c) = 0 := by
      linear_combination ((10 : ℂ)*a + (5 : ℂ)*c + (5 : ℂ)) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile5 (hhRows5 1) a b c d = 0
    rw [hh5_row_1]
    have hcert : (1 : ℂ) * ((4 : ℂ)*a^2*d + (4 : ℂ)*a*b*c + (4 : ℂ)*a*b*d + (4 : ℂ)*a*c + (2 : ℂ)*a*d + (2 : ℂ)*b*c + (-2 : ℂ)*c^2 + (-5 : ℂ)*c + (-2 : ℂ)) = 0 := by
      linear_combination ((2 : ℂ)*a*d + (2 : ℂ)*b*c + (2 : ℂ)*b*d + (1 : ℂ)*c*d + (2 : ℂ)*c + (1 : ℂ)*d) * h0 + ((1 : ℂ)*c + (1 : ℂ)*d + (1 : ℂ)) * h1 + ((1 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile5 (hhRows5 2) a b c d = 0
    rw [hh5_row_2]
    have hcert : (1 : ℂ) * ((4 : ℂ)*a*b*d^2 + (2 : ℂ)*a*c*d + (4 : ℂ)*b^2*c*d + (2 : ℂ)*b*c^2 + (2 : ℂ)*b*c*d + (1 : ℂ)*c^2 + (-4 : ℂ)*c + (-4 : ℂ)) = 0 := by
      linear_combination ((2 : ℂ)*b*d^2 + (1 : ℂ)*c*d) * h0 + ((2 : ℂ)*b*d + (1 : ℂ)*c + (2 : ℂ)*d) * h1 + ((2 : ℂ)) * h2 + ((2 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile5 (hhRows5 3) a b c d = 0
    rw [hh5_row_3]
    have hcert : (2 : ℂ) * ((4 : ℂ)*a^2 + (-1 : ℂ)*a*c*d + (-2 : ℂ)*a*c + (-1 : ℂ)*a*d + (5 : ℂ)*a + (-1 : ℂ)*b*c^2 + (-1 : ℂ)*b*c*d + (-1 : ℂ)*b*c + (1 : ℂ)) = 0 := by
      linear_combination ((4 : ℂ)*a + (-1 : ℂ)*c*d + (-1 : ℂ)*d + (5 : ℂ)) * h0 + ((-1 : ℂ)*c + (-1 : ℂ)*d + (-1 : ℂ)) * h1 + ((-1 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile5 (hhRows5 4) a b c d = 0
    rw [hh5_row_4]
    have hcert : (1 : ℂ) * ((4 : ℂ)*a^2*d + (-2 : ℂ)*a*c*d + (-2 : ℂ)*a + (1 : ℂ)*c) = 0 := by
      linear_combination ((2 : ℂ)*a*d + (-1 : ℂ)) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile5 (hhRows5 5) a b c d = 0
    rw [hh5_row_5]
    have hcert : (1 : ℂ) * ((-2 : ℂ)*a + (1 : ℂ)*c) = 0 := by
      linear_combination ((-1 : ℂ)) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile5 (hhRows5 6) a b c d = 0
    rw [hh5_row_6]
    have hcert : (1 : ℂ) * ((4 : ℂ)*a*b*d + (-2 : ℂ)*a + (-2 : ℂ)*b*c*d + (1 : ℂ)*c) = 0 := by
      linear_combination ((2 : ℂ)*b*d + (-1 : ℂ)) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile5 (hhRows5 7) a b c d = 0
    rw [hh5_row_7]
    have hcert : (1 : ℂ) * ((4 : ℂ)*a*b*d^2 + (2 : ℂ)*a*c*d + (-4 : ℂ)*a*d + (-4 : ℂ)*a + (2 : ℂ)*b*c*d + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((2 : ℂ)*b*d^2 + (1 : ℂ)*c*d + (-2 : ℂ)*d + (-2 : ℂ)) * h0 + ((1 : ℂ)*d^2 + (1 : ℂ)*d) * h1 + ((1 : ℂ)*d + (1 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile5 (hhRows5 8) a b c d = 0
    rw [hh5_row_8]
    have hcert : (1 : ℂ) * ((2 : ℂ)*a*c*d + (-4 : ℂ)*a*c + (-4 : ℂ)*a + (2 : ℂ)*b*c^2 + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((1 : ℂ)*c*d + (-2 : ℂ)*c + (-2 : ℂ)) * h0 + ((1 : ℂ)*c) * h1
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile5 (hhRows5 9) a b c d = 0
    rw [hh5_row_9]
    have hcert : (1 : ℂ) * ((-4 : ℂ)*a + (2 : ℂ)*b*c*d + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((-2 : ℂ)) * h0 + ((1 : ℂ)*d) * h1 + ((1 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile5 (hhRows5 10) a b c d = 0
    rw [hh5_row_10]
    have hcert : (1 : ℂ) * ((4 : ℂ)*a*b*c + (-2 : ℂ)*a + (-2 : ℂ)*b*c^2 + (1 : ℂ)*c) = 0 := by
      linear_combination ((2 : ℂ)*b*c + (-1 : ℂ)) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile5 (hhRows5 11) a b c d = 0
    rw [hh5_row_11]
    have hcert : (1 : ℂ) * ((-4 : ℂ)*a + (4 : ℂ)*b^2*c*d + (2 : ℂ)*b*c^2 + (2 : ℂ)*b*c*d + (-4 : ℂ)*b*c + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((-2 : ℂ)) * h0 + ((2 : ℂ)*b*d + (1 : ℂ)*c + (-1 : ℂ)*d^2 + (2 : ℂ)*d + (-2 : ℂ)) * h1 + ((2 : ℂ)) * h2 + ((-1 : ℂ)*d + (2 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile5 (hhRows5 12) a b c d = 0
    rw [hh5_row_12]
    have hcert : (4 : ℂ) * ((-1 : ℂ)*a^2*d + (-1 : ℂ)*a^2 + (-1 : ℂ)*a*b*c + (-1 : ℂ)*a*b*d^2 + (-1 : ℂ)*a*b*d + (2 : ℂ)*a + (-1 : ℂ)*b^2*c*d + (1 : ℂ)) = 0 := by
      linear_combination ((-2 : ℂ)*a*d + (-2 : ℂ)*a + (-2 : ℂ)*b*c + (-2 : ℂ)*b*d^2 + (-2 : ℂ)*b*d + (-1 : ℂ)*c*d + (-1 : ℂ)*c + (4 : ℂ)) * h0 + ((-2 : ℂ)*b*d + (-1 : ℂ)*c + (-2 : ℂ)*d) * h1 + ((-2 : ℂ)) * h2 + ((-2 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile5 (hhRows5 13) a b c d = 0
    rw [hh5_row_13]
    have hcert : (2 : ℂ) * ((-2 : ℂ)*a^2*d + (-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*c + (2 : ℂ)*a*c + (1 : ℂ)*c) = 0 := by
      linear_combination ((-2 : ℂ)*a*d + (-2 : ℂ)*a + (-2 : ℂ)*b*c + (-1 : ℂ)*c*d + (1 : ℂ)*c) * h0 + ((-1 : ℂ)*c) * h1
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile5 (hhRows5 14) a b c d = 0
    rw [hh5_row_14]
    have hcert : (2 : ℂ) * ((-2 : ℂ)*a^2*d + (-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*d^2 + (-2 : ℂ)*a*b*d + (2 : ℂ)*a*d + (1 : ℂ)*c) = 0 := by
      linear_combination ((-2 : ℂ)*a*d + (-2 : ℂ)*a + (-2 : ℂ)*b*d^2 + (-2 : ℂ)*b*d + (-1 : ℂ)*c*d + (-1 : ℂ)*c + (2 : ℂ)*d) * h0 + ((-1 : ℂ)*d^2 + (-1 : ℂ)*d) * h1 + ((-1 : ℂ)*d + (-1 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile5 (hhRows5 15) a b c d = 0
    rw [hh5_row_15]
    have hcert : (1 : ℂ) * ((-4 : ℂ)*a^2*d + (-4 : ℂ)*a^2 + (2 : ℂ)*a*c*d + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((-2 : ℂ)*a*d + (-2 : ℂ)*a + (-1 : ℂ)*c) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile5 (hhRows5 16) a b c d = 0
    rw [hh5_row_16]
    have hcert : (2 : ℂ) * ((-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*d + (1 : ℂ)*c) = 0 := by
      linear_combination ((-2 : ℂ)*a + (-2 : ℂ)*b*d + (-1 : ℂ)*c) * h0 + ((-1 : ℂ)*d) * h1 + ((-1 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile5 (hhRows5 17) a b c d = 0
    rw [hh5_row_17]
    have hcert : (1 : ℂ) * ((-4 : ℂ)*a^2 + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((-2 : ℂ)*a + (-1 : ℂ)*c) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile5 (hhRows5 18) a b c d = 0
    rw [hh5_row_18]
    have hcert : (2 : ℂ) * ((-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*c + (-2 : ℂ)*a*b*d + (-2 : ℂ)*b^2*c*d + (2 : ℂ)*b*c + (1 : ℂ)*c) = 0 := by
      linear_combination ((-2 : ℂ)*a + (-2 : ℂ)*b*c + (-2 : ℂ)*b*d + (-1 : ℂ)*c) * h0 + ((-2 : ℂ)*b*d + (-1 : ℂ)*c + (1 : ℂ)*d^2 + (-2 : ℂ)*d + (2 : ℂ)) * h1 + ((-2 : ℂ)) * h2 + ((1 : ℂ)*d + (-2 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile5 (hhRows5 19) a b c d = 0
    rw [hh5_row_19]
    have hcert : (1 : ℂ) * ((-4 : ℂ)*a^2 + (-4 : ℂ)*a*b*c + (2 : ℂ)*b*c^2 + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((-2 : ℂ)*a + (-2 : ℂ)*b*c + (-1 : ℂ)*c) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile5 (hhRows5 20) a b c d = 0
    rw [hh5_row_20]
    have hcert : (1 : ℂ) * ((-4 : ℂ)*a^2 + (-4 : ℂ)*a*b*d + (2 : ℂ)*b*c*d + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((-2 : ℂ)*a + (-2 : ℂ)*b*d + (-1 : ℂ)*c) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)

/-- Conversely the actual commutation equations force the same four curve equations. -/
theorem hhCommute5_curve (a b c d : ℂ) (h : commute (n:=4) hhReference (hhFace a b c d)) :
    hhCurve a b c d := by
  have hc := (hhCommute5_iff a b c d).mp h
  have hr0 := hc 0 0
  have he0 : hhCoeff 5 hhProfile5 hhIndex5 0 0 = hhRows5 0 := funext (hhRows5_valid 0 0)
  rw [he0,hh5_row_0] at hr0
  have hr1 := hc 0 1
  have he1 : hhCoeff 5 hhProfile5 hhIndex5 0 1 = hhRows5 1 := funext (hhRows5_valid 0 1)
  rw [he1,hh5_row_1] at hr1
  have hr2 := hc 0 4
  have he2 : hhCoeff 5 hhProfile5 hhIndex5 0 4 = hhRows5 2 := funext (hhRows5_valid 0 4)
  rw [he2,hh5_row_2] at hr2
  have hr3 := hc 1 0
  have he3 : hhCoeff 5 hhProfile5 hhIndex5 1 0 = hhRows5 3 := funext (hhRows5_valid 1 0)
  rw [he3,hh5_row_3] at hr3
  have hr4 := hc 1 1
  have he4 : hhCoeff 5 hhProfile5 hhIndex5 1 1 = hhRows5 4 := funext (hhRows5_valid 1 1)
  rw [he4,hh5_row_4] at hr4
  have hr5 := hc 1 2
  have he5 : hhCoeff 5 hhProfile5 hhIndex5 1 2 = hhRows5 5 := funext (hhRows5_valid 1 2)
  rw [he5,hh5_row_5] at hr5
  have hr6 := hc 1 3
  have he6 : hhCoeff 5 hhProfile5 hhIndex5 1 3 = hhRows5 6 := funext (hhRows5_valid 1 3)
  rw [he6,hh5_row_6] at hr6
  have hr7 := hc 1 4
  have he7 : hhCoeff 5 hhProfile5 hhIndex5 1 4 = hhRows5 7 := funext (hhRows5_valid 1 4)
  rw [he7,hh5_row_7] at hr7
  have hr8 := hc 1 6
  have he8 : hhCoeff 5 hhProfile5 hhIndex5 1 6 = hhRows5 8 := funext (hhRows5_valid 1 6)
  rw [he8,hh5_row_8] at hr8
  have hr9 := hc 1 7
  have he9 : hhCoeff 5 hhProfile5 hhIndex5 1 7 = hhRows5 9 := funext (hhRows5_valid 1 7)
  rw [he9,hh5_row_9] at hr9
  have hr11 := hc 1 10
  have he11 : hhCoeff 5 hhProfile5 hhIndex5 1 10 = hhRows5 11 := funext (hhRows5_valid 1 10)
  rw [he11,hh5_row_11] at hr11
  have hg0 : 2*a-c = 0 := by
    have hcert : (-1 : ℂ) * (2*a-c) = 0 := by
      linear_combination ((1 : ℂ)) * hr5
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  have hg1 : 2*b*c+c*d-c-2 = 0 := by
    have hcert : (2 : ℂ) * (2*b*c+c*d-c-2) = 0 := by
      linear_combination ((2 : ℂ)*d + (2 : ℂ)) * hr5 + ((-1 : ℂ)) * hr7 + ((1 : ℂ)) * hr2 + ((-1 : ℂ)) * hr11 + ((1 : ℂ)) * hr9
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  have hg2 : 2*b*d+c-2 = 0 := by
    have hcert : (-320 : ℂ) * (2*b*d+c-2) = 0 := by
      linear_combination ((320 : ℂ)*b*d + (160 : ℂ)*c + (-160 : ℂ)*d) * hr1 + ((-320 : ℂ)*a + (-135 : ℂ)) * hr2 + ((160 : ℂ)*d) * hr4 + ((40 : ℂ)*c + (90 : ℂ)) * hr8 + ((80 : ℂ)*c + (-320 : ℂ)*d + (100 : ℂ)) * hr3 + ((-16 : ℂ)*c + (64 : ℂ)*d + (-20 : ℂ)) * hr0 + ((-320 : ℂ)*b + (-25 : ℂ)) * hr7 + ((640 : ℂ)*b + (-800 : ℂ)*d + (-400 : ℂ)) * hr5 + ((160 : ℂ)*d + (-320 : ℂ)) * hr6 + ((135 : ℂ)) * hr11 + ((200 : ℂ)*c + (555 : ℂ)) * hr9
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  have hg3 : c^2-c*d^2+c*d-2*c+2*d = 0 := by
    have hcert : (-5 : ℂ) * (c^2-c*d^2+c*d-2*c+2*d) = 0 := by
      linear_combination ((5 : ℂ)*d^2 + (-15 : ℂ)*d + (-5 : ℂ)) * hr5 + ((-5 : ℂ)) * hr7 + ((-5 : ℂ)*d) * hr8 + ((-10 : ℂ)*d) * hr3 + ((15 : ℂ)) * hr4 + ((-1 : ℂ)*d) * hr0 + ((5 : ℂ)*d) * hr6
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  exact ⟨hg0,hg1,hg2,hg3⟩

theorem hhCommute5_curve_iff (a b c d : ℂ) :
    commute (n:=4) hhReference (hhFace a b c d) ↔ hhCurve a b c d :=
  ⟨hhCommute5_curve a b c d,hhCurve_commute5 a b c d⟩

def hhProfile6 : Fin 28 → Fin 4 → ℕ := ![![0,0,0,0],![0,0,1,0],![0,0,2,0],![0,0,3,0],![0,1,1,0],![0,1,1,1],![0,1,2,0],![0,1,2,1],![0,2,1,1],![0,2,1,2],![0,2,2,0],![0,3,0,3],![1,0,0,0],![1,0,0,1],![1,0,1,0],![1,0,1,1],![1,0,2,0],![1,1,0,1],![1,1,0,2],![1,1,1,0],![1,1,1,1],![1,2,0,2],![2,0,0,0],![2,0,0,1],![2,0,0,2],![2,0,1,0],![2,1,0,1],![3,0,0,0]]
def hhIndex6 : Fin 18 → Fin 18 → Fin 28 := ![![0,1,1,1,2,1,2,2,1,2,2,2,3,1,2,2,2,3],![12,0,4,14,0,14,0,6,14,0,6,16,0,13,5,15,15,7],![12,13,0,4,5,14,15,0,14,15,0,6,7,14,0,6,16,0],![12,14,13,0,0,4,6,5,14,16,15,0,0,14,15,0,6,7],![22,0,17,0,0,19,0,8,25,0,20,0,0,23,18,0,20,9],![12,14,14,13,15,0,0,0,4,6,6,5,7,14,16,15,0,0],![22,0,19,23,0,0,0,0,19,0,10,20,0,23,20,24,0,0],![22,23,0,17,18,0,0,0,19,20,0,8,9,25,0,20,0,0],![12,14,14,14,16,13,15,15,0,0,0,0,0,4,6,6,5,7],![22,0,19,25,0,23,0,20,0,0,0,0,0,17,8,20,18,9],![22,23,0,19,20,23,24,0,0,0,0,0,0,19,0,10,20,0],![22,25,23,0,0,17,20,18,0,0,0,0,0,19,20,0,8,9],![27,0,26,0,0,26,0,21,0,0,0,0,0,26,21,0,21,11],![12,4,14,14,6,14,6,16,13,5,15,15,7,0,0,0,0,0],![22,17,0,19,8,25,20,0,23,18,0,20,9,0,0,0,0,0],![22,19,23,0,0,19,10,20,23,20,24,0,0,0,0,0,0,0],![22,19,25,23,20,0,0,0,17,8,20,18,9,0,0,0,0,0],![27,26,0,26,21,0,0,0,26,21,0,21,11,0,0,0,0,0]]
def hhRowIndex6 : Fin 18 → Fin 18 → Fin 46 := ![![0,1,1,1,2,1,3,2,1,2,3,2,4,1,2,3,2,4],![5,6,7,8,9,10,11,12,13,14,15,16,17,18,14,19,20,17],![5,18,6,7,14,8,19,9,10,20,11,12,17,13,14,15,16,17],![5,13,18,6,14,7,15,14,8,16,19,9,17,10,20,11,12,17],![21,22,22,23,24,25,26,26,27,28,28,29,30,31,32,33,29,30],![5,10,13,18,20,6,11,14,7,12,15,14,17,8,16,19,9,17],![34,35,36,37,38,35,39,26,36,26,40,28,30,37,28,41,38,30],![21,31,22,22,32,23,33,24,25,29,26,26,30,27,28,28,29,30],![5,8,10,13,16,18,19,20,6,9,11,14,17,7,12,15,14,17],![21,23,25,27,29,31,33,29,22,24,26,28,30,22,26,28,32,30],![34,37,35,36,28,37,41,38,35,38,39,26,30,36,26,40,28,30],![21,27,31,22,28,22,28,32,23,29,33,24,30,25,29,26,26,30],![42,43,43,43,44,43,44,44,43,44,44,44,45,43,44,44,44,45],![5,7,8,10,12,13,15,16,18,14,19,20,17,6,9,11,14,17],![21,22,23,25,26,27,28,29,31,32,33,29,30,22,24,26,28,30],![34,36,37,35,26,36,40,28,37,28,41,38,30,35,38,39,26,30],![21,25,27,31,29,22,26,28,22,26,28,32,30,23,29,33,24,30],![42,43,43,43,44,43,44,44,43,44,44,44,45,43,44,44,44,45]]
def hhRows6 : Fin 46 → Fin 28 → ℤ := ![![0,(-6),(-9),(-2),0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,36,0,0,0,0,16],![(-2),(-7),(-6),0,2,0,0,0,0,0,0,0,0,2,6,0,0,4,0,8,0,0,0,8,0,4,8,0],![(-4),(-8),1,0,0,2,2,0,4,0,0,0,0,0,0,2,2,0,4,0,8,8,0,0,0,0,0,0],![(-4),(-8),(-3),0,0,0,4,0,0,0,4,0,0,0,0,4,0,0,0,0,8,0,0,0,4,0,0,0],![(-8),0,0,1,0,0,0,6,0,12,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![1,0,0,0,(-1),(-1),(-2),(-1),0,0,0,0,7,(-1),(-3),(-2),(-1),0,0,0,0,0,12,0,0,0,0,0],![0,1,0,0,0,0,0,0,0,0,0,0,(-2),0,0,(-4),(-2),0,0,0,0,0,0,8,0,4,0,0],![0,1,0,0,0,0,0,0,0,0,0,0,(-2),0,0,(-2),0,0,0,0,0,0,0,4,0,0,0,0],![0,1,0,0,0,(-2),(-2),0,0,0,0,0,(-2),0,0,0,0,4,0,4,0,0,0,0,0,0,0,0],![0,0,1,0,0,2,0,0,0,0,0,0,(-4),(-4),(-4),2,2,0,4,0,4,0,0,0,0,0,0,0],![0,1,0,0,0,(-2),0,0,0,0,0,0,(-2),0,0,(-2),0,4,0,0,0,0,0,4,0,0,0,0],![0,0,1,0,0,0,2,0,0,0,0,0,(-4),(-4),(-4),0,0,0,0,0,4,0,0,0,4,0,0,0],![0,0,1,0,0,2,0,0,0,0,0,0,(-4),(-4),0,2,0,0,4,0,0,0,0,0,0,0,0,0],![0,1,0,0,0,0,(-2),0,0,0,0,0,(-2),0,0,0,0,0,0,4,0,0,0,0,0,0,0,0],![0,0,1,0,0,0,2,0,0,0,0,0,(-4),0,(-8),2,2,0,0,0,4,0,0,0,0,0,0,0],![0,0,1,0,0,0,2,0,0,0,0,0,(-4),0,(-4),2,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,1,0,(-4),2,2,0,4,0,0,0,(-4),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,4,0,4,0,0,(-8),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,0,0,0,0,(-4),0,0,0,0,0,(-2),0,0,0,(-2),0,0,8,0,0,0,0,0,4,0,0],![0,0,1,0,(-4),0,0,0,0,0,4,0,(-4),0,(-4),2,0,0,0,0,4,0,0,0,0,0,0,0],![0,0,1,0,(-4),2,2,0,4,0,0,0,(-4),0,(-4),0,2,0,0,0,4,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0,(-1),(-1),0,0,4,0,0,0,0,(-1),(-1),(-1),(-2),0,(-1),(-1),0,(-1),0,0],![0,1,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,(-2),(-2),0,(-2),(-2),0,(-2),0,0],![0,1,0,0,0,0,0,0,0,0,0,0,0,2,2,0,0,(-2),(-2),0,(-2),0,(-2),(-2),0,(-2),0,0],![0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,2,2,0,0,0,0,0,(-4),(-4),0,(-4),0,0],![0,1,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,(-2),(-2),0,0,0,(-2),(-2),0,0,0,0],![0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,(-4),(-4),0,0,0,0],![0,1,0,0,2,0,0,0,(-2),0,0,0,0,0,0,0,0,(-2),0,(-2),0,0,(-2),0,0,0,0,0],![0,0,1,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,(-4),0,0,(-4),0,0,0,0,0],![0,0,1,0,0,2,0,0,0,0,0,0,0,0,0,0,0,(-4),0,0,0,0,(-4),0,0,0,0,0],![0,0,0,1,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-8),0,0,0,0,0],![0,1,0,0,2,0,0,0,(-2),0,0,0,0,0,2,0,0,(-2),0,(-2),(-2),0,(-2),0,0,(-2),0,0],![0,0,1,0,0,0,2,0,0,0,0,0,0,0,0,0,2,0,0,(-4),0,0,(-4),0,0,(-4),0,0],![0,0,1,0,0,0,2,0,0,0,0,0,0,0,0,2,0,(-4),0,0,(-4),0,(-4),0,0,(-4),0,0],![1,0,0,0,0,0,0,0,0,0,(-1),0,4,0,0,0,0,0,0,(-2),(-2),0,3,(-2),(-1),0,0,0],![0,1,0,0,0,0,0,0,0,0,0,0,0,2,2,0,0,0,0,(-2),(-2),0,(-2),0,(-2),0,0,0],![0,1,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,(-2),0,0,(-2),(-2),0,0,0,0],![0,1,0,0,2,0,0,0,0,0,(-2),0,0,0,2,0,0,0,0,0,(-2),0,(-2),(-2),0,0,0,0],![0,0,1,0,0,2,0,0,0,0,0,0,0,0,0,0,2,0,0,(-4),4,0,(-4),(-4),0,0,0,0],![0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,(-4),(-8),0,0,0,0],![0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-4),0,0,0,0,0],![0,0,1,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,(-8),0,0,(-4),0,0,0,0,0],![1,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,(-3),0,0,0,0,(-3),(-1)],![0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-2),0,0,0,0,(-4),(-2)],![0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-4),(-4)],![0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-8)]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem hhProfile6_valid : ∀ i j : Fin 18, binaryRankOK 6 i.val j.val = true →
    hhProfile6 (hhIndex6 i j) 0 = binaryRankStrip 6 i.val j.val 2 ∧
    hhProfile6 (hhIndex6 i j) 1 = binaryRankStrip 6 i.val j.val 4 ∧
    hhProfile6 (hhIndex6 i j) 2 = binaryRankStrip 6 i.val j.val 5 ∧
    hhProfile6 (hhIndex6 i j) 3 = binaryRankStrip 6 i.val j.val 6 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000000 in
private theorem hhRows6_valid : ∀ (i k : Fin 18) (p : Fin 28),
    hhCoeff 6 hhProfile6 hhIndex6 i k p = hhRows6 (hhRowIndex6 i k) p := by decide

private theorem hhCommute6_iff (a b c d : ℂ) :
    commute (n:=5) hhReference (hhFace a b c d) ↔
      ∀ i k : Fin 18, hhEval hhProfile6 (hhCoeff 6 hhProfile6 hhIndex6 i k) a b c d = 0 :=
  hhCommute_iff rankRowEquiv6 hhProfile6 hhIndex6 rankRow6_compatible rankRow6_faceCount hhProfile6_valid a b c d

set_option maxRecDepth 10000 in
private theorem hh6_row_0 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 0) a b c d = (16 : ℂ)*a^3 + (36 : ℂ)*a^2 + (12 : ℂ)*a + (-2 : ℂ)*c^3 + (-9 : ℂ)*c^2 + (-6 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((-6 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((-9 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((-2 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((12 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((36 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((16 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_1 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 1) a b c d = (8 : ℂ)*a^2*b*d + (4 : ℂ)*a^2*c + (8 : ℂ)*a^2*d + (8 : ℂ)*a*b*c + (4 : ℂ)*a*b*d + (6 : ℂ)*a*c + (2 : ℂ)*a*d + (2 : ℂ)*b*c + (-6 : ℂ)*c^2 + (-7 : ℂ)*c + (-2 : ℂ) := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((-2 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((-7 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((-6 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((6 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((4 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((8 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((8 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((4 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((8 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_2 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 2) a b c d = (8 : ℂ)*a*b^2*d^2 + (8 : ℂ)*a*b*c*d + (4 : ℂ)*a*b*d^2 + (2 : ℂ)*a*c^2 + (2 : ℂ)*a*c*d + (4 : ℂ)*b^2*c*d + (2 : ℂ)*b*c^2 + (2 : ℂ)*b*c*d + (1 : ℂ)*c^2 + (-8 : ℂ)*c + (-4 : ℂ) := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((-4 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((-8 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((4 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((4 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((8 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((8 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_3 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 3) a b c d = (4 : ℂ)*a^2*d^2 + (8 : ℂ)*a*b*c*d + (4 : ℂ)*a*c*d + (4 : ℂ)*b^2*c^2 + (4 : ℂ)*b*c^2 + (-3 : ℂ)*c^2 + (-8 : ℂ)*c + (-4 : ℂ) := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((-4 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((-8 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((-3 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((4 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((4 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((4 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((8 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_4 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 4) a b c d = (8 : ℂ)*b^3*d^3 + (12 : ℂ)*b^2*c*d^2 + (6 : ℂ)*b*c^2*d + (1 : ℂ)*c^3 + (-8 : ℂ) := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((-8 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((6 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((12 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((8 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_5 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 5) a b c d = (12 : ℂ)*a^2 + (-1 : ℂ)*a*c^2 + (-2 : ℂ)*a*c*d + (-3 : ℂ)*a*c + (-1 : ℂ)*a*d + (7 : ℂ)*a + (-1 : ℂ)*b*c^2*d + (-2 : ℂ)*b*c^2 + (-1 : ℂ)*b*c*d + (-1 : ℂ)*b*c + (1 : ℂ) := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((1 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((-1 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((-1 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((-2 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((-1 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((7 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((-1 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((-3 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((-2 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((-1 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((12 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_6 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 6) a b c d = (4 : ℂ)*a^2*c + (8 : ℂ)*a^2*d + (-2 : ℂ)*a*c^2 + (-4 : ℂ)*a*c*d + (-2 : ℂ)*a + (1 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((-2 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((-4 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((-2 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((8 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((4 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_7 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 7) a b c d = (4 : ℂ)*a^2*d + (-2 : ℂ)*a*c*d + (-2 : ℂ)*a + (1 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((-2 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((-2 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_8 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 8) a b c d = (4 : ℂ)*a*b*c + (4 : ℂ)*a*b*d + (-2 : ℂ)*a + (-2 : ℂ)*b*c^2 + (-2 : ℂ)*b*c*d + (1 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((-2 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((-2 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((-2 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((4 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((4 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_9 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 9) a b c d = (4 : ℂ)*a*b*c*d + (4 : ℂ)*a*b*d^2 + (2 : ℂ)*a*c^2 + (2 : ℂ)*a*c*d + (-4 : ℂ)*a*c + (-4 : ℂ)*a*d + (-4 : ℂ)*a + (2 : ℂ)*b*c*d + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((-4 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((-4 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((-4 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((4 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((4 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_10 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 10) a b c d = (4 : ℂ)*a^2*d + (4 : ℂ)*a*b*d + (-2 : ℂ)*a*c*d + (-2 : ℂ)*a + (-2 : ℂ)*b*c*d + (1 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((-2 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((-2 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((-2 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((4 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_11 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 11) a b c d = (4 : ℂ)*a^2*d^2 + (4 : ℂ)*a*b*c*d + (-4 : ℂ)*a*c + (-4 : ℂ)*a*d + (-4 : ℂ)*a + (2 : ℂ)*b*c^2 + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((-4 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((-4 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((-4 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((4 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_12 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 12) a b c d = (4 : ℂ)*a*b*d^2 + (2 : ℂ)*a*c*d + (-4 : ℂ)*a*d + (-4 : ℂ)*a + (2 : ℂ)*b*c*d + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((-4 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((-4 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((4 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_13 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 13) a b c d = (4 : ℂ)*a*b*c + (-2 : ℂ)*a + (-2 : ℂ)*b*c^2 + (1 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((-2 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((-2 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((4 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_14 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 14) a b c d = (4 : ℂ)*a*b*c*d + (2 : ℂ)*a*c^2 + (2 : ℂ)*a*c*d + (-8 : ℂ)*a*c + (-4 : ℂ)*a + (2 : ℂ)*b*c^2 + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((-4 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((-8 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((4 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_15 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 15) a b c d = (2 : ℂ)*a*c*d + (-4 : ℂ)*a*c + (-4 : ℂ)*a + (2 : ℂ)*b*c^2 + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((-4 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((-4 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_16 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 16) a b c d = (-4 : ℂ)*a + (4 : ℂ)*b^2*c*d + (2 : ℂ)*b*c^2 + (2 : ℂ)*b*c*d + (-4 : ℂ)*b*c + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((-4 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((4 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((-4 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_17 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 17) a b c d = (-8 : ℂ)*a + (4 : ℂ)*b^2*c*d^2 + (4 : ℂ)*b*c^2*d + (1 : ℂ)*c^3 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((4 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((4 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((-8 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_18 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 18) a b c d = (4 : ℂ)*a^2*c + (8 : ℂ)*a*b*c + (-2 : ℂ)*a*c^2 + (-2 : ℂ)*a + (-4 : ℂ)*b*c^2 + (1 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((-4 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((-2 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((-2 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((8 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((4 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_19 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 19) a b c d = (4 : ℂ)*a*b*c*d + (2 : ℂ)*a*c*d + (-4 : ℂ)*a*c + (-4 : ℂ)*a + (4 : ℂ)*b^2*c^2 + (-4 : ℂ)*b*c + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((-4 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((4 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((-4 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((-4 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((4 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_20 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 20) a b c d = (4 : ℂ)*a*b*c*d + (2 : ℂ)*a*c^2 + (-4 : ℂ)*a*c + (-4 : ℂ)*a + (4 : ℂ)*b^2*c*d + (2 : ℂ)*b*c^2 + (2 : ℂ)*b*c*d + (-4 : ℂ)*b*c + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((-4 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((4 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((-4 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((-4 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((4 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_21 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 21) a b c d = (-1 : ℂ)*a^2*c + (-1 : ℂ)*a^2*d + (-1 : ℂ)*a^2 + (-2 : ℂ)*a*b*c*d + (-1 : ℂ)*a*b*c + (-1 : ℂ)*a*b*d^2 + (-1 : ℂ)*a*b*d + (4 : ℂ)*a + (-1 : ℂ)*b^2*c*d^2 + (-1 : ℂ)*b^2*c*d + (1 : ℂ) := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((1 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((-1 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((-1 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((4 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((-1 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((-1 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((-1 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((-1 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((-1 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((-1 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_22 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 22) a b c d = (-2 : ℂ)*a^2*c + (-2 : ℂ)*a^2*d + (-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*c*d + (-2 : ℂ)*a*b*c + (4 : ℂ)*a*c + (1 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((4 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((-2 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((-2 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((-2 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_23 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 23) a b c d = (-2 : ℂ)*a^2*c + (-2 : ℂ)*a^2*d + (-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*c*d + (-2 : ℂ)*a*b*d^2 + (-2 : ℂ)*a*b*d + (2 : ℂ)*a*c + (2 : ℂ)*a*d + (1 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((-2 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((-2 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((-2 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_24 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 24) a b c d = (-4 : ℂ)*a^2*c + (-4 : ℂ)*a^2*d + (-4 : ℂ)*a^2 + (2 : ℂ)*a*c^2 + (2 : ℂ)*a*c*d + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((-4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((-4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((-4 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_25 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 25) a b c d = (-2 : ℂ)*a^2*d + (-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*d^2 + (-2 : ℂ)*a*b*d + (2 : ℂ)*a*d + (1 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((-2 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((-2 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_26 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 26) a b c d = (-4 : ℂ)*a^2*d + (-4 : ℂ)*a^2 + (2 : ℂ)*a*c*d + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((-4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((-4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_27 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 27) a b c d = (-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*c + (-2 : ℂ)*a*b*d + (-2 : ℂ)*b^2*c*d + (2 : ℂ)*b*c + (1 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((-2 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((-2 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_28 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 28) a b c d = (-4 : ℂ)*a^2 + (-4 : ℂ)*a*b*c + (2 : ℂ)*b*c^2 + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((-4 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((-4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_29 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 29) a b c d = (-4 : ℂ)*a^2 + (-4 : ℂ)*a*b*d + (2 : ℂ)*b*c*d + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((-4 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((-4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_30 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 30) a b c d = (-8 : ℂ)*a^2 + (2 : ℂ)*b*c^2*d + (1 : ℂ)*c^3 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((-8 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_31 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 31) a b c d = (-2 : ℂ)*a^2*c + (-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*c*d + (-2 : ℂ)*a*b*c + (-2 : ℂ)*a*b*d + (2 : ℂ)*a*c + (-2 : ℂ)*b^2*c*d + (2 : ℂ)*b*c + (1 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((-2 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((-2 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((-2 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_32 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 32) a b c d = (-4 : ℂ)*a^2*c + (-4 : ℂ)*a^2 + (-4 : ℂ)*a*b*c + (2 : ℂ)*a*c^2 + (2 : ℂ)*b*c^2 + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((-4 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((-4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((-4 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_33 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 33) a b c d = (-4 : ℂ)*a^2*c + (-4 : ℂ)*a^2 + (-4 : ℂ)*a*b*c*d + (-4 : ℂ)*a*b*d + (2 : ℂ)*a*c*d + (2 : ℂ)*b*c^2 + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((-4 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((-4 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((-4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((-4 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_34 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 34) a b c d = (-1 : ℂ)*a^2*d^2 + (-2 : ℂ)*a^2*d + (3 : ℂ)*a^2 + (-2 : ℂ)*a*b*c*d + (-2 : ℂ)*a*b*c + (4 : ℂ)*a + (-1 : ℂ)*b^2*c^2 + (1 : ℂ) := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((1 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((-1 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((4 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((3 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((-2 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((-1 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_35 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 35) a b c d = (-2 : ℂ)*a^2*d^2 + (-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*c*d + (-2 : ℂ)*a*b*c + (2 : ℂ)*a*c + (2 : ℂ)*a*d + (1 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((-2 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((-2 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_36 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 36) a b c d = (-2 : ℂ)*a^2*d + (-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*c + (2 : ℂ)*a*c + (1 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((-2 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((-2 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_37 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 37) a b c d = (-2 : ℂ)*a^2*d + (-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*c*d + (2 : ℂ)*a*c + (-2 : ℂ)*b^2*c^2 + (2 : ℂ)*b*c + (1 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((-2 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((-2 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((-2 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((-2 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_38 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 38) a b c d = (-4 : ℂ)*a^2*d + (-4 : ℂ)*a^2 + (4 : ℂ)*a*b*c*d + (-4 : ℂ)*a*b*c + (2 : ℂ)*a*c^2 + (2 : ℂ)*b*c*d + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((2 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((2 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((-4 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((4 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((-4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((-4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_39 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 39) a b c d = (-8 : ℂ)*a^2*d + (-4 : ℂ)*a^2 + (4 : ℂ)*a*c*d + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((4 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((-4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((-8 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_40 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 40) a b c d = (-4 : ℂ)*a^2 + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((-4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_41 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 41) a b c d = (-4 : ℂ)*a^2 + (-8 : ℂ)*a*b*c + (4 : ℂ)*b*c^2 + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((4 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((-8 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((-4 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_42 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 42) a b c d = (-1 : ℂ)*a^3 + (-3 : ℂ)*a^2*b*d + (-3 : ℂ)*a*b^2*d^2 + (-1 : ℂ)*b^3*d^3 + (1 : ℂ) := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((1 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((-1 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((-3 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((-3 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((-1 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_43 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 43) a b c d = (-2 : ℂ)*a^3 + (-4 : ℂ)*a^2*b*d + (-2 : ℂ)*a*b^2*d^2 + (1 : ℂ)*c := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((-2 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((-4 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((-2 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_44 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 44) a b c d = (-4 : ℂ)*a^3 + (-4 : ℂ)*a^2*b*d + (1 : ℂ)*c^2 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((-4 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((-4 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

set_option maxRecDepth 10000 in
private theorem hh6_row_45 (a b c d : ℂ) :
    hhEval hhProfile6 (hhRows6 45) a b c d = (-8 : ℂ)*a^3 + (1 : ℂ)*c^3 := by
  simp only [hhEval, hhMonomial, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((0 : ℤ) : ℂ) * (a^0*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^0*c^2*d^0) + (((1 : ℤ) : ℂ) * (a^0*b^0*c^3*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^1*c^2*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^1*d^2) + (((0 : ℤ) : ℂ) * (a^0*b^2*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^0*b^3*c^0*d^3) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^0*c^2*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^1*b^1*c^1*d^1) + (((0 : ℤ) : ℂ) * (a^1*b^2*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^1) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^0*d^2) + (((0 : ℤ) : ℂ) * (a^2*b^0*c^1*d^0) + (((0 : ℤ) : ℂ) * (a^2*b^1*c^0*d^1) + (((-8 : ℤ) : ℂ) * (a^3*b^0*c^0*d^0) + ((0 : ℂ))))))))))))))))))))))))))))) = _
  norm_num
  ring

/-- Every point of the common hard-hexagon curve commutes at circumference 6. -/
theorem hhCurve_commute6 (a b c d : ℂ) (h : hhCurve a b c d) :
    commute (n:=5) hhReference (hhFace a b c d) := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  apply (hhCommute6_iff a b c d).mpr
  intro i k
  have he : hhCoeff 6 hhProfile6 hhIndex6 i k = hhRows6 (hhRowIndex6 i k) :=
    funext (hhRows6_valid i k)
  rw [he]
  generalize hhRowIndex6 i k = r
  fin_cases r
  · change hhEval hhProfile6 (hhRows6 0) a b c d = 0
    rw [hh6_row_0]
    have hcert : (1 : ℂ) * ((16 : ℂ)*a^3 + (36 : ℂ)*a^2 + (12 : ℂ)*a + (-2 : ℂ)*c^3 + (-9 : ℂ)*c^2 + (-6 : ℂ)*c) = 0 := by
      linear_combination ((8 : ℂ)*a^2 + (4 : ℂ)*a*c + (18 : ℂ)*a + (2 : ℂ)*c^2 + (9 : ℂ)*c + (6 : ℂ)) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 1) a b c d = 0
    rw [hh6_row_1]
    have hcert : (1 : ℂ) * ((8 : ℂ)*a^2*b*d + (4 : ℂ)*a^2*c + (8 : ℂ)*a^2*d + (8 : ℂ)*a*b*c + (4 : ℂ)*a*b*d + (6 : ℂ)*a*c + (2 : ℂ)*a*d + (2 : ℂ)*b*c + (-6 : ℂ)*c^2 + (-7 : ℂ)*c + (-2 : ℂ)) = 0 := by
      linear_combination ((4 : ℂ)*a*b*d + (2 : ℂ)*a*c + (4 : ℂ)*a*d + (2 : ℂ)*b*c*d + (4 : ℂ)*b*c + (2 : ℂ)*b*d + (1 : ℂ)*c^2 + (2 : ℂ)*c*d + (3 : ℂ)*c + (1 : ℂ)*d) * h0 + ((1 : ℂ)*c*d + (2 : ℂ)*c + (1 : ℂ)*d + (1 : ℂ)) * h1 + ((1 : ℂ)*c + (1 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 2) a b c d = 0
    rw [hh6_row_2]
    have hcert : (1 : ℂ) * ((8 : ℂ)*a*b^2*d^2 + (8 : ℂ)*a*b*c*d + (4 : ℂ)*a*b*d^2 + (2 : ℂ)*a*c^2 + (2 : ℂ)*a*c*d + (4 : ℂ)*b^2*c*d + (2 : ℂ)*b*c^2 + (2 : ℂ)*b*c*d + (1 : ℂ)*c^2 + (-8 : ℂ)*c + (-4 : ℂ)) = 0 := by
      linear_combination ((4 : ℂ)*b^2*d^2 + (4 : ℂ)*b*c*d + (2 : ℂ)*b*d^2 + (1 : ℂ)*c^2 + (1 : ℂ)*c*d) * h0 + ((2 : ℂ)*b*d^2 + (2 : ℂ)*b*d + (2 : ℂ)*c*d + (1 : ℂ)*c + (-1 : ℂ)*d^3 + (1 : ℂ)*d^2 + (2 : ℂ)*d) * h1 + ((2 : ℂ)*d + (2 : ℂ)) * h2 + ((1 : ℂ)*c + (-1 : ℂ)*d^2 + (1 : ℂ)*d + (4 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 3) a b c d = 0
    rw [hh6_row_3]
    have hcert : (1 : ℂ) * ((4 : ℂ)*a^2*d^2 + (8 : ℂ)*a*b*c*d + (4 : ℂ)*a*c*d + (4 : ℂ)*b^2*c^2 + (4 : ℂ)*b*c^2 + (-3 : ℂ)*c^2 + (-8 : ℂ)*c + (-4 : ℂ)) = 0 := by
      linear_combination ((2 : ℂ)*a*d^2 + (4 : ℂ)*b*c*d + (1 : ℂ)*c*d^2 + (2 : ℂ)*c*d) * h0 + ((2 : ℂ)*b*c + (1 : ℂ)*c*d + (3 : ℂ)*c + (2 : ℂ)) * h1
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 4) a b c d = 0
    rw [hh6_row_4]
    have hcert : (1 : ℂ) * ((8 : ℂ)*b^3*d^3 + (12 : ℂ)*b^2*c*d^2 + (6 : ℂ)*b*c^2*d + (1 : ℂ)*c^3 + (-8 : ℂ)) = 0 := by
      linear_combination ((4 : ℂ)*b*d^2 + (3 : ℂ)*c*d + (-2 : ℂ)*d^3 + (2 : ℂ)*d^2 + (-2 : ℂ)*d) * h1 + ((4 : ℂ)*b^2*d^2 + (4 : ℂ)*b*d + (4 : ℂ)*d + (4 : ℂ)) * h2 + ((1 : ℂ)*c + (-2 : ℂ)*d^2 + (2 : ℂ)*d + (2 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 5) a b c d = 0
    rw [hh6_row_5]
    have hcert : (2 : ℂ) * ((12 : ℂ)*a^2 + (-1 : ℂ)*a*c^2 + (-2 : ℂ)*a*c*d + (-3 : ℂ)*a*c + (-1 : ℂ)*a*d + (7 : ℂ)*a + (-1 : ℂ)*b*c^2*d + (-2 : ℂ)*b*c^2 + (-1 : ℂ)*b*c*d + (-1 : ℂ)*b*c + (1 : ℂ)) = 0 := by
      linear_combination ((12 : ℂ)*a + (-1 : ℂ)*c^2 + (-2 : ℂ)*c*d + (3 : ℂ)*c + (-1 : ℂ)*d + (7 : ℂ)) * h0 + ((-1 : ℂ)*c*d + (-2 : ℂ)*c + (-1 : ℂ)*d + (-1 : ℂ)) * h1 + ((-1 : ℂ)*c + (-1 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 6) a b c d = 0
    rw [hh6_row_6]
    have hcert : (1 : ℂ) * ((4 : ℂ)*a^2*c + (8 : ℂ)*a^2*d + (-2 : ℂ)*a*c^2 + (-4 : ℂ)*a*c*d + (-2 : ℂ)*a + (1 : ℂ)*c) = 0 := by
      linear_combination ((2 : ℂ)*a*c + (4 : ℂ)*a*d + (-1 : ℂ)) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 7) a b c d = 0
    rw [hh6_row_7]
    have hcert : (1 : ℂ) * ((4 : ℂ)*a^2*d + (-2 : ℂ)*a*c*d + (-2 : ℂ)*a + (1 : ℂ)*c) = 0 := by
      linear_combination ((2 : ℂ)*a*d + (-1 : ℂ)) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 8) a b c d = 0
    rw [hh6_row_8]
    have hcert : (1 : ℂ) * ((4 : ℂ)*a*b*c + (4 : ℂ)*a*b*d + (-2 : ℂ)*a + (-2 : ℂ)*b*c^2 + (-2 : ℂ)*b*c*d + (1 : ℂ)*c) = 0 := by
      linear_combination ((2 : ℂ)*b*c + (2 : ℂ)*b*d + (-1 : ℂ)) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 9) a b c d = 0
    rw [hh6_row_9]
    have hcert : (1 : ℂ) * ((4 : ℂ)*a*b*c*d + (4 : ℂ)*a*b*d^2 + (2 : ℂ)*a*c^2 + (2 : ℂ)*a*c*d + (-4 : ℂ)*a*c + (-4 : ℂ)*a*d + (-4 : ℂ)*a + (2 : ℂ)*b*c*d + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((2 : ℂ)*b*c*d + (2 : ℂ)*b*d^2 + (1 : ℂ)*c^2 + (1 : ℂ)*c*d + (-2 : ℂ)*c + (-2 : ℂ)*d + (-2 : ℂ)) * h0 + ((1 : ℂ)*c*d + (1 : ℂ)*d^2 + (1 : ℂ)*d) * h1 + ((1 : ℂ)*c + (1 : ℂ)*d + (1 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 10) a b c d = 0
    rw [hh6_row_10]
    have hcert : (1 : ℂ) * ((4 : ℂ)*a^2*d + (4 : ℂ)*a*b*d + (-2 : ℂ)*a*c*d + (-2 : ℂ)*a + (-2 : ℂ)*b*c*d + (1 : ℂ)*c) = 0 := by
      linear_combination ((2 : ℂ)*a*d + (2 : ℂ)*b*d + (-1 : ℂ)) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 11) a b c d = 0
    rw [hh6_row_11]
    have hcert : (1 : ℂ) * ((4 : ℂ)*a^2*d^2 + (4 : ℂ)*a*b*c*d + (-4 : ℂ)*a*c + (-4 : ℂ)*a*d + (-4 : ℂ)*a + (2 : ℂ)*b*c^2 + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((2 : ℂ)*a*d^2 + (2 : ℂ)*b*c*d + (1 : ℂ)*c*d^2 + (-2 : ℂ)*c + (-2 : ℂ)*d + (-2 : ℂ)) * h0 + ((1 : ℂ)*c*d + (1 : ℂ)*c) * h1
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 12) a b c d = 0
    rw [hh6_row_12]
    have hcert : (1 : ℂ) * ((4 : ℂ)*a*b*d^2 + (2 : ℂ)*a*c*d + (-4 : ℂ)*a*d + (-4 : ℂ)*a + (2 : ℂ)*b*c*d + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((2 : ℂ)*b*d^2 + (1 : ℂ)*c*d + (-2 : ℂ)*d + (-2 : ℂ)) * h0 + ((1 : ℂ)*d^2 + (1 : ℂ)*d) * h1 + ((1 : ℂ)*d + (1 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 13) a b c d = 0
    rw [hh6_row_13]
    have hcert : (1 : ℂ) * ((4 : ℂ)*a*b*c + (-2 : ℂ)*a + (-2 : ℂ)*b*c^2 + (1 : ℂ)*c) = 0 := by
      linear_combination ((2 : ℂ)*b*c + (-1 : ℂ)) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 14) a b c d = 0
    rw [hh6_row_14]
    have hcert : (1 : ℂ) * ((4 : ℂ)*a*b*c*d + (2 : ℂ)*a*c^2 + (2 : ℂ)*a*c*d + (-8 : ℂ)*a*c + (-4 : ℂ)*a + (2 : ℂ)*b*c^2 + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((2 : ℂ)*b*c*d + (1 : ℂ)*c^2 + (1 : ℂ)*c*d + (-4 : ℂ)*c + (-2 : ℂ)) * h0 + ((1 : ℂ)*c*d + (1 : ℂ)*c) * h1 + ((1 : ℂ)*c) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 15) a b c d = 0
    rw [hh6_row_15]
    have hcert : (1 : ℂ) * ((2 : ℂ)*a*c*d + (-4 : ℂ)*a*c + (-4 : ℂ)*a + (2 : ℂ)*b*c^2 + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((1 : ℂ)*c*d + (-2 : ℂ)*c + (-2 : ℂ)) * h0 + ((1 : ℂ)*c) * h1
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 16) a b c d = 0
    rw [hh6_row_16]
    have hcert : (1 : ℂ) * ((-4 : ℂ)*a + (4 : ℂ)*b^2*c*d + (2 : ℂ)*b*c^2 + (2 : ℂ)*b*c*d + (-4 : ℂ)*b*c + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((-2 : ℂ)) * h0 + ((2 : ℂ)*b*d + (1 : ℂ)*c + (-1 : ℂ)*d^2 + (2 : ℂ)*d + (-2 : ℂ)) * h1 + ((2 : ℂ)) * h2 + ((-1 : ℂ)*d + (2 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 17) a b c d = 0
    rw [hh6_row_17]
    have hcert : (1 : ℂ) * ((-8 : ℂ)*a + (4 : ℂ)*b^2*c*d^2 + (4 : ℂ)*b*c^2*d + (1 : ℂ)*c^3) = 0 := by
      linear_combination ((-4 : ℂ)) * h0 + ((2 : ℂ)*b*d^2 + (2 : ℂ)*c*d + (-1 : ℂ)*d^3 + (1 : ℂ)*d^2) * h1 + ((2 : ℂ)*d) * h2 + ((1 : ℂ)*c + (-1 : ℂ)*d^2 + (1 : ℂ)*d + (2 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 18) a b c d = 0
    rw [hh6_row_18]
    have hcert : (1 : ℂ) * ((4 : ℂ)*a^2*c + (8 : ℂ)*a*b*c + (-2 : ℂ)*a*c^2 + (-2 : ℂ)*a + (-4 : ℂ)*b*c^2 + (1 : ℂ)*c) = 0 := by
      linear_combination ((2 : ℂ)*a*c + (4 : ℂ)*b*c + (-1 : ℂ)) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 19) a b c d = 0
    rw [hh6_row_19]
    have hcert : (1 : ℂ) * ((4 : ℂ)*a*b*c*d + (2 : ℂ)*a*c*d + (-4 : ℂ)*a*c + (-4 : ℂ)*a + (4 : ℂ)*b^2*c^2 + (-4 : ℂ)*b*c + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((2 : ℂ)*b*c*d + (1 : ℂ)*c*d + (-2 : ℂ)*c + (-2 : ℂ)) * h0 + ((2 : ℂ)*b*c + (1 : ℂ)*c) * h1
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 20) a b c d = 0
    rw [hh6_row_20]
    have hcert : (1 : ℂ) * ((4 : ℂ)*a*b*c*d + (2 : ℂ)*a*c^2 + (-4 : ℂ)*a*c + (-4 : ℂ)*a + (4 : ℂ)*b^2*c*d + (2 : ℂ)*b*c^2 + (2 : ℂ)*b*c*d + (-4 : ℂ)*b*c + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((2 : ℂ)*b*c*d + (1 : ℂ)*c^2 + (-2 : ℂ)*c + (-2 : ℂ)) * h0 + ((2 : ℂ)*b*d + (1 : ℂ)*c*d + (1 : ℂ)*c + (-1 : ℂ)*d^2 + (2 : ℂ)*d + (-2 : ℂ)) * h1 + ((2 : ℂ)) * h2 + ((1 : ℂ)*c + (-1 : ℂ)*d + (2 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 21) a b c d = 0
    rw [hh6_row_21]
    have hcert : (4 : ℂ) * ((-1 : ℂ)*a^2*c + (-1 : ℂ)*a^2*d + (-1 : ℂ)*a^2 + (-2 : ℂ)*a*b*c*d + (-1 : ℂ)*a*b*c + (-1 : ℂ)*a*b*d^2 + (-1 : ℂ)*a*b*d + (4 : ℂ)*a + (-1 : ℂ)*b^2*c*d^2 + (-1 : ℂ)*b^2*c*d + (1 : ℂ)) = 0 := by
      linear_combination ((-2 : ℂ)*a*c + (-2 : ℂ)*a*d + (-2 : ℂ)*a + (-4 : ℂ)*b*c*d + (-2 : ℂ)*b*c + (-2 : ℂ)*b*d^2 + (-2 : ℂ)*b*d + (-1 : ℂ)*c^2 + (-1 : ℂ)*c*d + (-1 : ℂ)*c + (8 : ℂ)) * h0 + ((-2 : ℂ)*b*d^2 + (-2 : ℂ)*b*d + (-2 : ℂ)*c*d + (-1 : ℂ)*c + (1 : ℂ)*d^3 + (-1 : ℂ)*d^2 + (-2 : ℂ)*d) * h1 + ((-2 : ℂ)*d + (-2 : ℂ)) * h2 + ((-1 : ℂ)*c + (1 : ℂ)*d^2 + (-1 : ℂ)*d + (-4 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 22) a b c d = 0
    rw [hh6_row_22]
    have hcert : (2 : ℂ) * ((-2 : ℂ)*a^2*c + (-2 : ℂ)*a^2*d + (-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*c*d + (-2 : ℂ)*a*b*c + (4 : ℂ)*a*c + (1 : ℂ)*c) = 0 := by
      linear_combination ((-2 : ℂ)*a*c + (-2 : ℂ)*a*d + (-2 : ℂ)*a + (-2 : ℂ)*b*c*d + (-2 : ℂ)*b*c + (-1 : ℂ)*c^2 + (-1 : ℂ)*c*d + (3 : ℂ)*c) * h0 + ((-1 : ℂ)*c*d + (-1 : ℂ)*c) * h1 + ((-1 : ℂ)*c) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 23) a b c d = 0
    rw [hh6_row_23]
    have hcert : (2 : ℂ) * ((-2 : ℂ)*a^2*c + (-2 : ℂ)*a^2*d + (-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*c*d + (-2 : ℂ)*a*b*d^2 + (-2 : ℂ)*a*b*d + (2 : ℂ)*a*c + (2 : ℂ)*a*d + (1 : ℂ)*c) = 0 := by
      linear_combination ((-2 : ℂ)*a*c + (-2 : ℂ)*a*d + (-2 : ℂ)*a + (-2 : ℂ)*b*c*d + (-2 : ℂ)*b*d^2 + (-2 : ℂ)*b*d + (-1 : ℂ)*c^2 + (-1 : ℂ)*c*d + (1 : ℂ)*c + (2 : ℂ)*d) * h0 + ((-1 : ℂ)*c*d + (-1 : ℂ)*d^2 + (-1 : ℂ)*d) * h1 + ((-1 : ℂ)*c + (-1 : ℂ)*d + (-1 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 24) a b c d = 0
    rw [hh6_row_24]
    have hcert : (1 : ℂ) * ((-4 : ℂ)*a^2*c + (-4 : ℂ)*a^2*d + (-4 : ℂ)*a^2 + (2 : ℂ)*a*c^2 + (2 : ℂ)*a*c*d + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((-2 : ℂ)*a*c + (-2 : ℂ)*a*d + (-2 : ℂ)*a + (-1 : ℂ)*c) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 25) a b c d = 0
    rw [hh6_row_25]
    have hcert : (2 : ℂ) * ((-2 : ℂ)*a^2*d + (-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*d^2 + (-2 : ℂ)*a*b*d + (2 : ℂ)*a*d + (1 : ℂ)*c) = 0 := by
      linear_combination ((-2 : ℂ)*a*d + (-2 : ℂ)*a + (-2 : ℂ)*b*d^2 + (-2 : ℂ)*b*d + (-1 : ℂ)*c*d + (-1 : ℂ)*c + (2 : ℂ)*d) * h0 + ((-1 : ℂ)*d^2 + (-1 : ℂ)*d) * h1 + ((-1 : ℂ)*d + (-1 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 26) a b c d = 0
    rw [hh6_row_26]
    have hcert : (1 : ℂ) * ((-4 : ℂ)*a^2*d + (-4 : ℂ)*a^2 + (2 : ℂ)*a*c*d + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((-2 : ℂ)*a*d + (-2 : ℂ)*a + (-1 : ℂ)*c) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 27) a b c d = 0
    rw [hh6_row_27]
    have hcert : (2 : ℂ) * ((-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*c + (-2 : ℂ)*a*b*d + (-2 : ℂ)*b^2*c*d + (2 : ℂ)*b*c + (1 : ℂ)*c) = 0 := by
      linear_combination ((-2 : ℂ)*a + (-2 : ℂ)*b*c + (-2 : ℂ)*b*d + (-1 : ℂ)*c) * h0 + ((-2 : ℂ)*b*d + (-1 : ℂ)*c + (1 : ℂ)*d^2 + (-2 : ℂ)*d + (2 : ℂ)) * h1 + ((-2 : ℂ)) * h2 + ((1 : ℂ)*d + (-2 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 28) a b c d = 0
    rw [hh6_row_28]
    have hcert : (1 : ℂ) * ((-4 : ℂ)*a^2 + (-4 : ℂ)*a*b*c + (2 : ℂ)*b*c^2 + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((-2 : ℂ)*a + (-2 : ℂ)*b*c + (-1 : ℂ)*c) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 29) a b c d = 0
    rw [hh6_row_29]
    have hcert : (1 : ℂ) * ((-4 : ℂ)*a^2 + (-4 : ℂ)*a*b*d + (2 : ℂ)*b*c*d + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((-2 : ℂ)*a + (-2 : ℂ)*b*d + (-1 : ℂ)*c) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 30) a b c d = 0
    rw [hh6_row_30]
    have hcert : (1 : ℂ) * ((-8 : ℂ)*a^2 + (2 : ℂ)*b*c^2*d + (1 : ℂ)*c^3) = 0 := by
      linear_combination ((-4 : ℂ)*a + (-2 : ℂ)*c) * h0 + ((1 : ℂ)*c*d) * h1 + ((1 : ℂ)*c) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 31) a b c d = 0
    rw [hh6_row_31]
    have hcert : (2 : ℂ) * ((-2 : ℂ)*a^2*c + (-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*c*d + (-2 : ℂ)*a*b*c + (-2 : ℂ)*a*b*d + (2 : ℂ)*a*c + (-2 : ℂ)*b^2*c*d + (2 : ℂ)*b*c + (1 : ℂ)*c) = 0 := by
      linear_combination ((-2 : ℂ)*a*c + (-2 : ℂ)*a + (-2 : ℂ)*b*c*d + (-2 : ℂ)*b*c + (-2 : ℂ)*b*d + (-1 : ℂ)*c^2 + (1 : ℂ)*c) * h0 + ((-2 : ℂ)*b*d + (-1 : ℂ)*c*d + (-1 : ℂ)*c + (1 : ℂ)*d^2 + (-2 : ℂ)*d + (2 : ℂ)) * h1 + ((-2 : ℂ)) * h2 + ((-1 : ℂ)*c + (1 : ℂ)*d + (-2 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 32) a b c d = 0
    rw [hh6_row_32]
    have hcert : (1 : ℂ) * ((-4 : ℂ)*a^2*c + (-4 : ℂ)*a^2 + (-4 : ℂ)*a*b*c + (2 : ℂ)*a*c^2 + (2 : ℂ)*b*c^2 + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((-2 : ℂ)*a*c + (-2 : ℂ)*a + (-2 : ℂ)*b*c + (-1 : ℂ)*c) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 33) a b c d = 0
    rw [hh6_row_33]
    have hcert : (1 : ℂ) * ((-4 : ℂ)*a^2*c + (-4 : ℂ)*a^2 + (-4 : ℂ)*a*b*c*d + (-4 : ℂ)*a*b*d + (2 : ℂ)*a*c*d + (2 : ℂ)*b*c^2 + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((-2 : ℂ)*a*c + (-2 : ℂ)*a + (-2 : ℂ)*b*c*d + (-2 : ℂ)*b*d + (-1 : ℂ)*c^2 + (1 : ℂ)*c*d + (-1 : ℂ)*c) * h0 + ((-1 : ℂ)*c*d + (1 : ℂ)*c + (-1 : ℂ)*d) * h1 + ((-1 : ℂ)*c + (-1 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 34) a b c d = 0
    rw [hh6_row_34]
    have hcert : (4 : ℂ) * ((-1 : ℂ)*a^2*d^2 + (-2 : ℂ)*a^2*d + (3 : ℂ)*a^2 + (-2 : ℂ)*a*b*c*d + (-2 : ℂ)*a*b*c + (4 : ℂ)*a + (-1 : ℂ)*b^2*c^2 + (1 : ℂ)) = 0 := by
      linear_combination ((-2 : ℂ)*a*d^2 + (-4 : ℂ)*a*d + (6 : ℂ)*a + (-4 : ℂ)*b*c*d + (-4 : ℂ)*b*c + (-1 : ℂ)*c*d^2 + (-2 : ℂ)*c*d + (3 : ℂ)*c + (8 : ℂ)) * h0 + ((-2 : ℂ)*b*c + (-1 : ℂ)*c*d + (-3 : ℂ)*c + (-2 : ℂ)) * h1
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 35) a b c d = 0
    rw [hh6_row_35]
    have hcert : (2 : ℂ) * ((-2 : ℂ)*a^2*d^2 + (-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*c*d + (-2 : ℂ)*a*b*c + (2 : ℂ)*a*c + (2 : ℂ)*a*d + (1 : ℂ)*c) = 0 := by
      linear_combination ((-2 : ℂ)*a*d^2 + (-2 : ℂ)*a + (-2 : ℂ)*b*c*d + (-2 : ℂ)*b*c + (-1 : ℂ)*c*d^2 + (1 : ℂ)*c + (2 : ℂ)*d) * h0 + ((-1 : ℂ)*c*d + (-1 : ℂ)*c) * h1
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 36) a b c d = 0
    rw [hh6_row_36]
    have hcert : (2 : ℂ) * ((-2 : ℂ)*a^2*d + (-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*c + (2 : ℂ)*a*c + (1 : ℂ)*c) = 0 := by
      linear_combination ((-2 : ℂ)*a*d + (-2 : ℂ)*a + (-2 : ℂ)*b*c + (-1 : ℂ)*c*d + (1 : ℂ)*c) * h0 + ((-1 : ℂ)*c) * h1
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 37) a b c d = 0
    rw [hh6_row_37]
    have hcert : (2 : ℂ) * ((-2 : ℂ)*a^2*d + (-2 : ℂ)*a^2 + (-2 : ℂ)*a*b*c*d + (2 : ℂ)*a*c + (-2 : ℂ)*b^2*c^2 + (2 : ℂ)*b*c + (1 : ℂ)*c) = 0 := by
      linear_combination ((-2 : ℂ)*a*d + (-2 : ℂ)*a + (-2 : ℂ)*b*c*d + (-1 : ℂ)*c*d + (1 : ℂ)*c) * h0 + ((-2 : ℂ)*b*c + (-1 : ℂ)*c) * h1
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 38) a b c d = 0
    rw [hh6_row_38]
    have hcert : (1 : ℂ) * ((-4 : ℂ)*a^2*d + (-4 : ℂ)*a^2 + (4 : ℂ)*a*b*c*d + (-4 : ℂ)*a*b*c + (2 : ℂ)*a*c^2 + (2 : ℂ)*b*c*d + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((-2 : ℂ)*a*d + (-2 : ℂ)*a + (2 : ℂ)*b*c*d + (-2 : ℂ)*b*c + (1 : ℂ)*c^2 + (-1 : ℂ)*c*d + (-1 : ℂ)*c) * h0 + ((1 : ℂ)*c*d + (-1 : ℂ)*c + (1 : ℂ)*d) * h1 + ((1 : ℂ)*c + (1 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 39) a b c d = 0
    rw [hh6_row_39]
    have hcert : (1 : ℂ) * ((-8 : ℂ)*a^2*d + (-4 : ℂ)*a^2 + (4 : ℂ)*a*c*d + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((-4 : ℂ)*a*d + (-2 : ℂ)*a + (-1 : ℂ)*c) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 40) a b c d = 0
    rw [hh6_row_40]
    have hcert : (1 : ℂ) * ((-4 : ℂ)*a^2 + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((-2 : ℂ)*a + (-1 : ℂ)*c) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 41) a b c d = 0
    rw [hh6_row_41]
    have hcert : (1 : ℂ) * ((-4 : ℂ)*a^2 + (-8 : ℂ)*a*b*c + (4 : ℂ)*b*c^2 + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((-2 : ℂ)*a + (-4 : ℂ)*b*c + (-1 : ℂ)*c) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 42) a b c d = 0
    rw [hh6_row_42]
    have hcert : (8 : ℂ) * ((-1 : ℂ)*a^3 + (-3 : ℂ)*a^2*b*d + (-3 : ℂ)*a*b^2*d^2 + (-1 : ℂ)*b^3*d^3 + (1 : ℂ)) = 0 := by
      linear_combination ((-4 : ℂ)*a^2 + (-12 : ℂ)*a*b*d + (-2 : ℂ)*a*c + (-12 : ℂ)*b^2*d^2 + (-6 : ℂ)*b*c*d + (-1 : ℂ)*c^2) * h0 + ((-4 : ℂ)*b*d^2 + (-3 : ℂ)*c*d + (2 : ℂ)*d^3 + (-2 : ℂ)*d^2 + (2 : ℂ)*d) * h1 + ((-4 : ℂ)*b^2*d^2 + (-4 : ℂ)*b*d + (-4 : ℂ)*d + (-4 : ℂ)) * h2 + ((-1 : ℂ)*c + (2 : ℂ)*d^2 + (-2 : ℂ)*d + (-2 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 43) a b c d = 0
    rw [hh6_row_43]
    have hcert : (4 : ℂ) * ((-2 : ℂ)*a^3 + (-4 : ℂ)*a^2*b*d + (-2 : ℂ)*a*b^2*d^2 + (1 : ℂ)*c) = 0 := by
      linear_combination ((-4 : ℂ)*a^2 + (-8 : ℂ)*a*b*d + (-2 : ℂ)*a*c + (-4 : ℂ)*b^2*d^2 + (-4 : ℂ)*b*c*d + (-1 : ℂ)*c^2) * h0 + ((-2 : ℂ)*b*d^2 + (-2 : ℂ)*c*d + (1 : ℂ)*d^3 + (-1 : ℂ)*d^2) * h1 + ((-2 : ℂ)*d) * h2 + ((-1 : ℂ)*c + (1 : ℂ)*d^2 + (-1 : ℂ)*d + (-2 : ℂ)) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 44) a b c d = 0
    rw [hh6_row_44]
    have hcert : (2 : ℂ) * ((-4 : ℂ)*a^3 + (-4 : ℂ)*a^2*b*d + (1 : ℂ)*c^2) = 0 := by
      linear_combination ((-4 : ℂ)*a^2 + (-4 : ℂ)*a*b*d + (-2 : ℂ)*a*c + (-2 : ℂ)*b*c*d + (-1 : ℂ)*c^2) * h0 + ((-1 : ℂ)*c*d) * h1 + ((-1 : ℂ)*c) * h3
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  · change hhEval hhProfile6 (hhRows6 45) a b c d = 0
    rw [hh6_row_45]
    have hcert : (1 : ℂ) * ((-8 : ℂ)*a^3 + (1 : ℂ)*c^3) = 0 := by
      linear_combination ((-4 : ℂ)*a^2 + (-2 : ℂ)*a*c + (-1 : ℂ)*c^2) * h0
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)

/-- Conversely the actual commutation equations force the same four curve equations. -/
theorem hhCommute6_curve (a b c d : ℂ) (h : commute (n:=5) hhReference (hhFace a b c d)) :
    hhCurve a b c d := by
  have hc := (hhCommute6_iff a b c d).mp h
  have hr1 := hc 0 1
  have he1 : hhCoeff 6 hhProfile6 hhIndex6 0 1 = hhRows6 1 := funext (hhRows6_valid 0 1)
  rw [he1,hh6_row_1] at hr1
  have hr2 := hc 0 4
  have he2 : hhCoeff 6 hhProfile6 hhIndex6 0 4 = hhRows6 2 := funext (hhRows6_valid 0 4)
  rw [he2,hh6_row_2] at hr2
  have hr3 := hc 0 6
  have he3 : hhCoeff 6 hhProfile6 hhIndex6 0 6 = hhRows6 3 := funext (hhRows6_valid 0 6)
  rw [he3,hh6_row_3] at hr3
  have hr5 := hc 1 0
  have he5 : hhCoeff 6 hhProfile6 hhIndex6 1 0 = hhRows6 5 := funext (hhRows6_valid 1 0)
  rw [he5,hh6_row_5] at hr5
  have hr6 := hc 1 1
  have he6 : hhCoeff 6 hhProfile6 hhIndex6 1 1 = hhRows6 6 := funext (hhRows6_valid 1 1)
  rw [he6,hh6_row_6] at hr6
  have hr7 := hc 1 2
  have he7 : hhCoeff 6 hhProfile6 hhIndex6 1 2 = hhRows6 7 := funext (hhRows6_valid 1 2)
  rw [he7,hh6_row_7] at hr7
  have hr8 := hc 1 3
  have he8 : hhCoeff 6 hhProfile6 hhIndex6 1 3 = hhRows6 8 := funext (hhRows6_valid 1 3)
  rw [he8,hh6_row_8] at hr8
  have hr9 := hc 1 4
  have he9 : hhCoeff 6 hhProfile6 hhIndex6 1 4 = hhRows6 9 := funext (hhRows6_valid 1 4)
  rw [he9,hh6_row_9] at hr9
  have hr10 := hc 1 5
  have he10 : hhCoeff 6 hhProfile6 hhIndex6 1 5 = hhRows6 10 := funext (hhRows6_valid 1 5)
  rw [he10,hh6_row_10] at hr10
  have hr11 := hc 1 6
  have he11 : hhCoeff 6 hhProfile6 hhIndex6 1 6 = hhRows6 11 := funext (hhRows6_valid 1 6)
  rw [he11,hh6_row_11] at hr11
  have hr12 := hc 1 7
  have he12 : hhCoeff 6 hhProfile6 hhIndex6 1 7 = hhRows6 12 := funext (hhRows6_valid 1 7)
  rw [he12,hh6_row_12] at hr12
  have hr14 := hc 1 9
  have he14 : hhCoeff 6 hhProfile6 hhIndex6 1 9 = hhRows6 14 := funext (hhRows6_valid 1 9)
  rw [he14,hh6_row_14] at hr14
  have hr16 := hc 1 11
  have he16 : hhCoeff 6 hhProfile6 hhIndex6 1 11 = hhRows6 16 := funext (hhRows6_valid 1 11)
  rw [he16,hh6_row_16] at hr16
  have hr17 := hc 1 12
  have he17 : hhCoeff 6 hhProfile6 hhIndex6 1 12 = hhRows6 17 := funext (hhRows6_valid 1 12)
  rw [he17,hh6_row_17] at hr17
  have hr19 := hc 1 15
  have he19 : hhCoeff 6 hhProfile6 hhIndex6 1 15 = hhRows6 19 := funext (hhRows6_valid 1 15)
  rw [he19,hh6_row_19] at hr19
  have hr21 := hc 4 0
  have he21 : hhCoeff 6 hhProfile6 hhIndex6 4 0 = hhRows6 21 := funext (hhRows6_valid 4 0)
  rw [he21,hh6_row_21] at hr21
  have hr22 := hc 4 1
  have he22 : hhCoeff 6 hhProfile6 hhIndex6 4 1 = hhRows6 22 := funext (hhRows6_valid 4 1)
  rw [he22,hh6_row_22] at hr22
  have hr23 := hc 4 3
  have he23 : hhCoeff 6 hhProfile6 hhIndex6 4 3 = hhRows6 23 := funext (hhRows6_valid 4 3)
  rw [he23,hh6_row_23] at hr23
  have hr30 := hc 4 12
  have he30 : hhCoeff 6 hhProfile6 hhIndex6 4 12 = hhRows6 30 := funext (hhRows6_valid 4 12)
  rw [he30,hh6_row_30] at hr30
  have hr33 := hc 4 15
  have he33 : hhCoeff 6 hhProfile6 hhIndex6 4 15 = hhRows6 33 := funext (hhRows6_valid 4 15)
  rw [he33,hh6_row_33] at hr33
  have hg0 : 2*a-c = 0 := by
    have hcert : (-1 : ℂ) * (2*a-c) = 0 := by
      linear_combination ((-2 : ℂ)) * hr23 + ((2 : ℂ)) * hr7 + ((-1 : ℂ)) * hr9 + ((-2 : ℂ)) * hr10 + ((1 : ℂ)) * hr14 + ((1 : ℂ)) * hr8 + ((2 : ℂ)) * hr22
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  have hg1 : 2*b*c+c*d-c-2 = 0 := by
    have hcert : (-4 : ℂ) * (2*b*c+c*d-c-2) = 0 := by
      linear_combination ((4 : ℂ)*d + (-98 : ℂ)) * hr10 + ((-4 : ℂ)*d + (222 : ℂ)) * hr7 + ((1 : ℂ)) * hr14 + ((-135 : ℂ)) * hr9 + ((27 : ℂ)) * hr19 + ((27 : ℂ)) * hr11 + ((-27 : ℂ)) * hr3 + ((21 : ℂ)) * hr12 + ((-72 : ℂ)) * hr21 + ((-120 : ℂ)) * hr6 + ((-28 : ℂ)) * hr5 + ((-18 : ℂ)) * hr16 + ((-4 : ℂ)) * hr22 + ((-18 : ℂ)) * hr17 + ((-192 : ℂ)) * hr23 + ((18 : ℂ)) * hr30 + ((-4 : ℂ)*d + (-20 : ℂ)) * hr8 + ((-4 : ℂ)) * hr33
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  have hg2 : 2*b*d+c-2 = 0 := by
    have hcert : (4 : ℂ) * (2*b*d+c-2) = 0 := by
      linear_combination ((-4 : ℂ)*b*d + (-2 : ℂ)*c + (2 : ℂ)*d + (4 : ℂ)) * hr1 + ((4 : ℂ)*a) * hr2 + ((-1 : ℂ)*d + (-21 : ℂ)) * hr3 + ((4 : ℂ)*b + (-7 : ℂ)*d + (-89 : ℂ)) * hr9 + ((1 : ℂ)*d + (11 : ℂ)) * hr11 + ((-8 : ℂ)*b + (6 : ℂ)*d + (132 : ℂ)) * hr7 + ((7 : ℂ)*d + (1 : ℂ)) * hr12 + ((7 : ℂ)*d + (11 : ℂ)) * hr14 + ((1 : ℂ)*d + (21 : ℂ)) * hr19 + ((-64 : ℂ)) * hr21 + ((-72 : ℂ)) * hr6 + ((-20 : ℂ)) * hr5 + ((-8 : ℂ)) * hr8 + ((-16 : ℂ)) * hr16 + ((-72 : ℂ)) * hr10 + ((24 : ℂ)) * hr22 + ((-16 : ℂ)) * hr17 + ((-144 : ℂ)) * hr23 + ((4 : ℂ)) * hr30 + ((8 : ℂ)) * hr33
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  have hg3 : c^2-c*d^2+c*d-2*c+2*d = 0 := by
    have hcert : (1 : ℂ) * (c^2-c*d^2+c*d-2*c+2*d) = 0 := by
      linear_combination ((1 : ℂ)*d^2 + (-4 : ℂ)*d + (47 : ℂ)) * hr10 + ((-1 : ℂ)*d^2 + (2 : ℂ)*d + (-148 : ℂ)) * hr7 + ((20 : ℂ)) * hr3 + ((7 : ℂ)) * hr14 + ((1 : ℂ)*d + (93 : ℂ)) * hr9 + ((-20 : ℂ)) * hr19 + ((-1 : ℂ)*d + (-21 : ℂ)) * hr12 + ((28 : ℂ)) * hr22 + ((90 : ℂ)) * hr6 + ((2 : ℂ)*d + (20 : ℂ)) * hr5 + ((-1 : ℂ)*d^2 + (3 : ℂ)*d + (29 : ℂ)) * hr8 + ((-18 : ℂ)) * hr11 + ((60 : ℂ)) * hr21 + ((15 : ℂ)) * hr16 + ((15 : ℂ)) * hr17 + ((-15 : ℂ)) * hr30 + ((112 : ℂ)) * hr23 + ((5 : ℂ)) * hr33
    exact (mul_eq_zero.mp hcert).resolve_left (by norm_num)
  exact ⟨hg0,hg1,hg2,hg3⟩

theorem hhCommute6_curve_iff (a b c d : ℂ) :
    commute (n:=5) hhReference (hhFace a b c d) ↔ hhCurve a b c d :=
  ⟨hhCommute6_curve a b c d,hhCurve_commute6 a b c d⟩

/-- The common curve lies on Baxter's surface, on its full-support chart. -/
theorem hhCurve_baxter (a b c d : ℂ) (ha : a ≠ 0) (hc : c ≠ 0)
    (h : hhCurve a b c d) :
    Paper.InversionDegeneracy.baxterF (a*c) (d/c) (b/a) = 0 := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  unfold Paper.InversionDegeneracy.baxterF
  field_simp [ha,hc]
  linear_combination ((-b*d^2-c+d)/2)*h0 + ((-b*d-d+1)/2)*h1 +
    ((b*d-1)/2)*h2 - (1/2:ℂ)*h3

/-- Every d outside {0,2} occurs on the full-support common commuting curve. -/
theorem hhCurve_full_support (d : ℂ) (hd : d ≠ 0) (hd2 : d ≠ 2) :
    ∃ a b c : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ hhCurve a b c d := by
  let p : ℂ := -d^2+d-2
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (p^2-8*d) (n:=2) (by decide)
  let c : ℂ := (-p+r)/2
  have h3 : c^2-c*d^2+c*d-2*c+2*d=0 := by
    dsimp [c,p] at *
    linear_combination hr/4
  have hc : c ≠ 0 := by
    intro hc
    rw [hc] at h3
    have he : 2*d=0 := by linear_combination h3
    exact hd ((mul_eq_zero.mp he).resolve_left (by norm_num))
  have hc2 : c ≠ 2 := by
    intro he
    rw [he] at h3
    have he' : d*(d-2)=0 := by linear_combination (-1/2:ℂ)*h3
    exact hd2 (sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_left hd))
  let a := c/2
  let b := (2-c)/(2*d)
  have h0 : 2*a-c=0 := by dsimp [a]; ring
  have h2 : 2*b*d+c-2=0 := by
    dsimp [b]
    field_simp [hd]
    ring
  have h1 : 2*b*c+c*d-c-2=0 := by
    apply (mul_left_cancel₀ hd)
    rw [mul_zero]
    linear_combination c*h2-h3
  exact ⟨a,b,c,div_ne_zero hc (by norm_num),
    div_ne_zero (sub_ne_zero.mpr (Ne.symm hc2)) (mul_ne_zero (by norm_num) hd),
    hc,h0,h1,h2,h3⟩


/-- The activity on the full-support common curve is not constant.
The two fibers d=1 and d=-1 have disjoint activity sets. -/
theorem hhCurve_activity_varies :
    ∃ a b c a' b' c' : ℂ,
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a' ≠ 0 ∧ b' ≠ 0 ∧ c' ≠ 0 ∧
      hhCurve a b c 1 ∧ hhCurve a' b' c' (-1) ∧ a*c ≠ a'*c' := by
  obtain ⟨a,b,c,ha,hb,hc,h⟩ := hhCurve_full_support 1 (by norm_num) (by norm_num)
  obtain ⟨a',b',c',ha',hb',hc',h'⟩ :=
    hhCurve_full_support (-1) (by norm_num) (by norm_num)
  refine ⟨a,b,c,a',b',c',ha,hb,hc,ha',hb',hc',h,h',?_⟩
  intro he
  have hsquares : c^2 = c'^2 := by
    linear_combination 2*he - c*h.1 + c'*h'.1
  have hf : (c-c')*(c+c')=0 := by linear_combination hsquares
  have hpos : c^2-2*c+2=0 := by linear_combination h.2.2.2
  have hneg : c'^2-4*c'-2=0 := by linear_combination h'.2.2.2
  rcases mul_eq_zero.mp hf with hs | hs
  · have heq := sub_eq_zero.mp hs
    rw [← heq] at hneg
    have hlin : c+2=0 := by linear_combination (hpos-hneg)/2
    have hbad : (10:ℂ)=0 := by linear_combination hpos-(c-4)*hlin
    norm_num at hbad
  · have heq : c' = -c := by linear_combination hs
    rw [heq] at hneg
    have hlin : 3*c-2=0 := by linear_combination (hneg-hpos)/2
    have hbad : (10:ℂ)=0 := by linear_combination 9*hpos-(3*c-4)*hlin
    norm_num at hbad

/-- Distinct activities on the curve cannot give proportional actual
transfer matrices: the vacuum entry is 1 and the singleton entry is c. -/
theorem hhCurve_activity_of_proportional4 (a b c d a' b' c' d' k : ℂ)
    (h : hhCurve a b c d) (h' : hhCurve a' b' c' d')
    (he : transfer (n:=3) (hhFace a b c d) =
      k • transfer (n:=3) (hhFace a' b' c' d')) :
    a*c = a'*c' := by
  have h00 := congrFun (congrFun he (rowEquiv4 0)) (rowEquiv4 0)
  change transfer (hhFace a b c d) (rowEquiv4 0) (rowEquiv4 0) =
    k * transfer (hhFace a' b' c' d') (rowEquiv4 0) (rowEquiv4 0) at h00
  rw [hhEntry_actual rowEquiv4 hhProfile4 hhIndex4 hhRow4_compatible hhRow4_face hhProfile4_valid a b c d 0 0,
    hhEntry_actual rowEquiv4 hhProfile4 hhIndex4 hhRow4_compatible hhRow4_face hhProfile4_valid a' b' c' d' 0 0] at h00
  simp only [hhEntry, hhMonomial] at h00
  change a^0*b^0*c^0*d^0 = k*(a'^0*b'^0*c'^0*d'^0) at h00
  norm_num at h00
  have hk : k=1 := h00.symm
  have h01 := congrFun (congrFun he (rowEquiv4 0)) (rowEquiv4 1)
  change transfer (hhFace a b c d) (rowEquiv4 0) (rowEquiv4 1) =
    k * transfer (hhFace a' b' c' d') (rowEquiv4 0) (rowEquiv4 1) at h01
  rw [hhEntry_actual rowEquiv4 hhProfile4 hhIndex4 hhRow4_compatible hhRow4_face hhProfile4_valid a b c d 0 1,
    hhEntry_actual rowEquiv4 hhProfile4 hhIndex4 hhRow4_compatible hhRow4_face hhProfile4_valid a' b' c' d' 0 1, hk] at h01
  have hc : c=c' := by
    simp only [hhEntry, hhMonomial] at h01
    change a^0*b^0*c^1*d^0 = 1*(a'^0*b'^0*c'^1*d'^0) at h01
    simpa using h01
  have ha : a=a' := by linear_combination (h.1-h'.1+hc)/2
  rw [ha,hc]

/-- Distinct activities on the curve cannot give proportional actual
transfer matrices: the vacuum entry is 1 and the singleton entry is c. -/
theorem hhCurve_activity_of_proportional5 (a b c d a' b' c' d' k : ℂ)
    (h : hhCurve a b c d) (h' : hhCurve a' b' c' d')
    (he : transfer (n:=4) (hhFace a b c d) =
      k • transfer (n:=4) (hhFace a' b' c' d')) :
    a*c = a'*c' := by
  have h00 := congrFun (congrFun he (rankRowEquiv5 0)) (rankRowEquiv5 0)
  change transfer (hhFace a b c d) (rankRowEquiv5 0) (rankRowEquiv5 0) =
    k * transfer (hhFace a' b' c' d') (rankRowEquiv5 0) (rankRowEquiv5 0) at h00
  rw [hhEntry_actual rankRowEquiv5 hhProfile5 hhIndex5 rankRow5_compatible rankRow5_faceCount hhProfile5_valid a b c d 0 0,
    hhEntry_actual rankRowEquiv5 hhProfile5 hhIndex5 rankRow5_compatible rankRow5_faceCount hhProfile5_valid a' b' c' d' 0 0] at h00
  simp only [hhEntry, hhMonomial] at h00
  change a^0*b^0*c^0*d^0 = k*(a'^0*b'^0*c'^0*d'^0) at h00
  norm_num at h00
  have hk : k=1 := h00.symm
  have h01 := congrFun (congrFun he (rankRowEquiv5 0)) (rankRowEquiv5 1)
  change transfer (hhFace a b c d) (rankRowEquiv5 0) (rankRowEquiv5 1) =
    k * transfer (hhFace a' b' c' d') (rankRowEquiv5 0) (rankRowEquiv5 1) at h01
  rw [hhEntry_actual rankRowEquiv5 hhProfile5 hhIndex5 rankRow5_compatible rankRow5_faceCount hhProfile5_valid a b c d 0 1,
    hhEntry_actual rankRowEquiv5 hhProfile5 hhIndex5 rankRow5_compatible rankRow5_faceCount hhProfile5_valid a' b' c' d' 0 1, hk] at h01
  have hc : c=c' := by
    simp only [hhEntry, hhMonomial] at h01
    change a^0*b^0*c^1*d^0 = 1*(a'^0*b'^0*c'^1*d'^0) at h01
    simpa using h01
  have ha : a=a' := by linear_combination (h.1-h'.1+hc)/2
  rw [ha,hc]

/-- Distinct activities on the curve cannot give proportional actual
transfer matrices: the vacuum entry is 1 and the singleton entry is c. -/
theorem hhCurve_activity_of_proportional6 (a b c d a' b' c' d' k : ℂ)
    (h : hhCurve a b c d) (h' : hhCurve a' b' c' d')
    (he : transfer (n:=5) (hhFace a b c d) =
      k • transfer (n:=5) (hhFace a' b' c' d')) :
    a*c = a'*c' := by
  have h00 := congrFun (congrFun he (rankRowEquiv6 0)) (rankRowEquiv6 0)
  change transfer (hhFace a b c d) (rankRowEquiv6 0) (rankRowEquiv6 0) =
    k * transfer (hhFace a' b' c' d') (rankRowEquiv6 0) (rankRowEquiv6 0) at h00
  rw [hhEntry_actual rankRowEquiv6 hhProfile6 hhIndex6 rankRow6_compatible rankRow6_faceCount hhProfile6_valid a b c d 0 0,
    hhEntry_actual rankRowEquiv6 hhProfile6 hhIndex6 rankRow6_compatible rankRow6_faceCount hhProfile6_valid a' b' c' d' 0 0] at h00
  simp only [hhEntry, hhMonomial] at h00
  change a^0*b^0*c^0*d^0 = k*(a'^0*b'^0*c'^0*d'^0) at h00
  norm_num at h00
  have hk : k=1 := h00.symm
  have h01 := congrFun (congrFun he (rankRowEquiv6 0)) (rankRowEquiv6 1)
  change transfer (hhFace a b c d) (rankRowEquiv6 0) (rankRowEquiv6 1) =
    k * transfer (hhFace a' b' c' d') (rankRowEquiv6 0) (rankRowEquiv6 1) at h01
  rw [hhEntry_actual rankRowEquiv6 hhProfile6 hhIndex6 rankRow6_compatible rankRow6_faceCount hhProfile6_valid a b c d 0 1,
    hhEntry_actual rankRowEquiv6 hhProfile6 hhIndex6 rankRow6_compatible rankRow6_faceCount hhProfile6_valid a' b' c' d' 0 1, hk] at h01
  have hc : c=c' := by
    simp only [hhEntry, hhMonomial] at h01
    change a^0*b^0*c^1*d^0 = 1*(a'^0*b'^0*c'^1*d'^0) at h01
    simpa using h01
  have ha : a=a' := by linear_combination (h.1-h'.1+hc)/2
  rw [ha,hc]

end Paper.Transfer
