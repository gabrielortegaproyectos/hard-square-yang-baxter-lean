import Paper.Sections.BinaryActualRank
import Paper.Sections.BinaryCommutation4AllSupports
import Paper.Sections.OriginalChecks
import Paper.Sections.TransferDiagonalReduction

namespace Paper.Transfer

open Paper.FaceEquation

variable {R : Type*} [CommRing R]

/-- Work over arbitrary commutative rings, not only reduced fields. -/
def schemeFace (a b c d : R) : BinaryWeights R := ![1,1,a,1,b,c,d]

private theorem scheme_unit_cancel {u v : R} (hu : IsUnit u) (h : u*v=0) : v=0 := by
  rcases hu with ⟨u,rfl⟩
  have he := congrArg (fun x : R => (↑u⁻¹ : R)*x) h
  simpa [← mul_assoc] using he

private theorem scheme_prod_by_label {ι κ : Type*} [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : Finset ι) (f : ι → κ) (w : κ → R) :
    (∏ i ∈ S, w (f i)) = ∏ c, w c ^ (S.filter (fun i => f i = c)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    have hc (c : κ) : ((insert i S).filter (fun j => f j = c)).card =
        (S.filter (fun j => f j = c)).card + (if f i = c then 1 else 0) := by
      by_cases h : f i=c <;> simp [Finset.filter_insert,h,hi]
    simp_rw [hc,pow_add,Finset.prod_mul_distrib]
    rw [← ih]
    have hprod : (∏ c : κ, w c ^ (if f i = c then 1 else 0)) = w (f i) := by
      rw [Finset.prod_eq_single (f i)]
      · simp
      · intro c _ h
        simp [Ne.symm h]
      · simp
    rw [hprod,mul_comm]

private theorem scheme_transfer_grouped {n : ℕ} (W : BinaryWeights R) (x y : Row n)
    (h : compatible x y) :
    transfer W x y = ∏ c : Fin 7, W c ^ rowFaceCount x y c := by
  classical
  let label := fun i : Fin (n+1) =>
    (faceIndex (y.val i) (y.val (i+1)) (x.val i) (x.val (i+1))).getD 0
  have hl (i : Fin (n+1)) :
      faceIndex (y.val i) (y.val (i+1)) (x.val i) (x.val (i+1)) = some (label i) := by
    have hs := (Paper.OriginalChecks.admissible_face_iff (y.val i) (y.val (i+1)) (x.val i) (x.val (i+1))).mpr
      ⟨y.property i,x.property i,fun he => h i ⟨he.2,he.1⟩,
        fun he => h (i+1) ⟨he.2,he.1⟩⟩
    cases he : faceIndex (y.val i) (y.val (i+1)) (x.val i) (x.val (i+1)) <;>
      simp [he,label] at hs ⊢
  have hb (i : Fin (n+1)) : binary W (y.val i) (y.val (i+1)) (x.val i) (x.val (i+1)) =
      W (label i) := by simp [binary,hl i]
  unfold transfer
  simp_rw [hb]
  rw [scheme_prod_by_label Finset.univ label W]
  apply Finset.prod_congr rfl
  intro c _
  congr 1
  unfold rowFaceCount
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,hl i,Option.some.injEq]

private theorem scheme_incompatible_zero {n : ℕ} (W : BinaryWeights R)
    (x y : Row n) (h : ¬ compatible x y) : transfer W x y = 0 := by
  classical
  change ¬ (∀ i, ¬(x.val i=1 ∧ y.val i=1)) at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  unfold transfer
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [hi.1, hi.2]
  generalize y.val (i+1) = b
  generalize x.val (i+1) = d
  fin_cases b <;> fin_cases d <;> simp [binary,faceIndex]

def schemeMonomial (N : ℕ) (a b c d : R) (i j : ℕ) : R :=
  a^(binaryRankStrip N i j 2) * b^(binaryRankStrip N i j 4) *
    c^(binaryRankStrip N i j 5) * d^(binaryRankStrip N i j 6)

def schemeStrip (N : ℕ) (a b c d : R) (i j : ℕ) : R :=
  if binaryRankOK N i j = true then schemeMonomial N a b c d i j else 0

def schemeResidual (N M : ℕ) (z a b c d : R) (i k : Fin M) : R :=
  ∑ j : Fin M, if binaryRankOK N i.val j.val = true ∧ binaryRankOK N j.val k.val = true then
    z^(binaryRankCount N j.val) * schemeMonomial N a b c d j.val k.val -
      z^(binaryRankCount N k.val) * schemeMonomial N a b c d i.val j.val
    else 0

private theorem schemeStrip_actual {n M N : ℕ} (E : Fin M ≃ Row n)
    (hcompat : ∀ i j, compatible (E i) (E j) ↔ binaryRankOK N i.val j.val = true)
    (hface : ∀ (i j : Fin M) (c : Fin 7),
      rowFaceCount (E i) (E j) c = binaryRankStrip N i.val j.val c.val)
    (a b c d : R) (i j : Fin M) :
    transfer (schemeFace a b c d) (E i) (E j) = schemeStrip N a b c d i.val j.val := by
  by_cases hc : compatible (E i) (E j)
  · have ho := (hcompat i j).mp hc
    rw [scheme_transfer_grouped _ _ _ hc]
    simp_rw [hface]
    simp [schemeStrip,ho,schemeMonomial,schemeFace,Fin.prod_univ_succ]
    ring
  · have ho : binaryRankOK N i.val j.val ≠ true := fun h => hc ((hcompat i j).mpr h)
    rw [scheme_incompatible_zero _ _ _ hc]
    simp [schemeStrip,ho]

private theorem schemeResidual_actual {n M N : ℕ} (E : Fin M ≃ Row n)
    (hcompat : ∀ i j, compatible (E i) (E j) ↔ binaryRankOK N i.val j.val = true)
    (hcount : ∀ i, count (E i) = binaryRankCount N i.val)
    (hface : ∀ (i j : Fin M) (c : Fin 7),
      rowFaceCount (E i) (E j) c = binaryRankStrip N i.val j.val c.val)
    (z a b c d : R) (i k : Fin M) :
    schemeResidual N M z a b c d i k =
      ((transfer (n:=n) (pureFace z 1 1 1) * transfer (n:=n) (schemeFace a b c d) -
       transfer (n:=n) (schemeFace a b c d) * transfer (n:=n) (pureFace z 1 1 1)) : Matrix (Row n) (Row n) R) (E i) (E k) := by
  classical
  simp only [Matrix.sub_apply,Matrix.mul_apply]
  rw [← Equiv.sum_comp E (fun j : Row n => transfer (pureFace z 1 1 1) (E i) j *
      transfer (schemeFace a b c d) j (E k)),
    ← Equiv.sum_comp E (fun j : Row n => transfer (schemeFace a b c d) (E i) j *
      transfer (pureFace z 1 1 1) j (E k)), ← Finset.sum_sub_distrib]
  unfold schemeResidual
  apply Finset.sum_congr rfl
  intro j _
  simp only [pure_transfer_entry,mul_one,one_pow,one_mul,hcompat,hcount,
    schemeStrip_actual E hcompat hface,schemeStrip]
  by_cases hi : binaryRankOK N i.val j.val = true <;>
    by_cases hj : binaryRankOK N j.val k.val = true <;> simp [hi,hj]
  all_goals ring

private theorem scheme_commute_iff {n M N : ℕ} (E : Fin M ≃ Row n)
    (hcompat : ∀ i j, compatible (E i) (E j) ↔ binaryRankOK N i.val j.val = true)
    (hcount : ∀ i, count (E i) = binaryRankCount N i.val)
    (hface : ∀ (i j : Fin M) (c : Fin 7),
      rowFaceCount (E i) (E j) c = binaryRankStrip N i.val j.val c.val)
    (z a b c d : R) :
    commute (n:=n) (pureFace z 1 1 1) (schemeFace a b c d) ↔
      ∀ i k : Fin M, schemeResidual N M z a b c d i k = 0 := by
  classical
  unfold commute
  constructor
  · intro h i k
    rw [schemeResidual_actual E hcompat hcount hface,h,sub_self]
    rfl
  · intro h
    ext x y
    obtain ⟨i,rfl⟩ := E.surjective x
    obtain ⟨k,rfl⟩ := E.surjective y
    have he := h i k
    rw [schemeResidual_actual E hcompat hcount hface,Matrix.sub_apply] at he
    exact sub_eq_zero.mp he

private def schemeRow4 (i : Fin 7) : Row 3 := ⟨binaryRows4 i,binaryRows4_valid i⟩
private theorem schemeRow4_compatible : ∀ i j : Fin 7,
    compatible (schemeRow4 i) (schemeRow4 j) ↔ binaryRankOK 4 i.val j.val = true := by decide
private theorem schemeRow4_count : ∀ i : Fin 7,
    count (schemeRow4 i) = binaryRankCount 4 i.val := by decide
private theorem schemeRow4_face : ∀ (i j : Fin 7) (c : Fin 7),
    rowFaceCount (schemeRow4 i) (schemeRow4 j) c = binaryRankStrip 4 i.val j.val c.val := by decide

private theorem scheme4_commute_iff (z a b c d : R) :
    commute (n:=3) (pureFace z 1 1 1) (schemeFace a b c d) ↔
      ∀ i k : Fin 7, schemeResidual 4 7 z a b c d i k = 0 :=
  scheme_commute_iff rowEquiv4 schemeRow4_compatible schemeRow4_count schemeRow4_face z a b c d

private theorem scheme5_commute_iff (z a b c d : R) :
    commute (n:=4) (pureFace z 1 1 1) (schemeFace a b c d) ↔
      ∀ i k : Fin 11, schemeResidual 5 11 z a b c d i k = 0 :=
  scheme_commute_iff rankRowEquiv5 rankRow5_compatible rankRow5_count rankRow5_faceCount z a b c d

private theorem scheme6_commute_iff (z a b c d : R) :
    commute (n:=5) (pureFace z 1 1 1) (schemeFace a b c d) ↔
      ∀ i k : Fin 18, schemeResidual 6 18 z a b c d i k = 0 :=
  scheme_commute_iff rankRowEquiv6 rankRow6_compatible rankRow6_count rankRow6_faceCount z a b c d

private theorem scheme7_commute_iff (z a b c d : R) :
    commute (n:=6) (pureFace z 1 1 1) (schemeFace a b c d) ↔
      ∀ i k : Fin 29, schemeResidual 7 29 z a b c d i k = 0 :=
  scheme_commute_iff rankRowEquiv7 rankRow7_compatible rankRow7_count rankRow7_faceCount z a b c d

set_option maxHeartbeats 8000000 in
private theorem scheme4_s0_row_1_2 (z a b c d : R) :
    schemeResidual 4 7 z a b c d 1 2 = c - a*z := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1)) + ((0 : R) + ((0 : R)))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme4_s0_row_1_6 (z a b c d : R) :
    schemeResidual 4 7 z a b c d 1 6 = c^2 + b*c*d*z - a*z^2 - a*c*z^2 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme4_s0_row_1_0 (z a b c d : R) :
    schemeResidual 4 7 z a b c d 1 0 = 1 - b*c - b*c*d - a + 3*a*z - a*d - a*c + a^2*z^2 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^0 * (d)^0) - z^0 * ((a)^1 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^0) - z^0 * ((a)^0 * (b)^1 * (c)^1 * (d)^0)) + ((z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^0) - z^0 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^0) - z^0 * ((a)^1 * (b)^0 * (c)^0 * (d)^1)) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^0) - z^0 * ((a)^0 * (b)^1 * (c)^1 * (d)^1)) + ((0 : R)))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme4_s0_row_1_4 (z a b c d : R) :
    schemeResidual 4 7 z a b c d 1 4 = c^2 - b*c*z^2 + 2*b*c*d*z - b*c*d*z^2 + b^2*d^2*z^2 - a*z^2 - a*d*z^2 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (c)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (c)^0 * (d)^1)) + ((z^2 * ((a)^0 * (b)^2 * (c)^0 * (d)^2) - z^2 * ((a)^0 * (b)^1 * (c)^1 * (d)^1)) + ((0 : R)))))))) = _
  ring

set_option maxHeartbeats 30000000 in
private theorem scheme4_nilpotent (z t : R) (ht : t^2=0) (i k : Fin 7) :
    schemeResidual 4 7 z 1 (1+t) z (z*(1-t)) i k = 0 := by
  fin_cases i <;> fin_cases k <;>
    simp only [schemeResidual,schemeMonomial,Fin.sum_univ_succ,Fin.sum_univ_zero]
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^0 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((z^2 * ((1)^2 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^0 * (1+t)^0 * (z)^2 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((z^2 * ((1)^2 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^0 * (1+t)^0 * (z)^2 * (z*(1-t))^0)) + ((0 : R)))))))) = 0
    ring
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^0 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((z^2 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^0 * (1+t)^0 * (z)^2 * (z*(1-t))^0)) + ((0 : R)))))))) = 0
    linear_combination ((-1 : R)*z^3) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^0 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((z^2 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^0 * (1+t)^0 * (z)^2 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((0 : R)))))))) = 0
    linear_combination ((-1 : R)*z^3) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^0 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((z^2 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^0 * (1+t)^0 * (z)^2 * (z*(1-t))^0)) + ((0 : R)))))))) = 0
    linear_combination ((-1 : R)*z^3) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^2 * (z*(1-t))^0) - z^2 * ((1)^0 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((0 : R) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1) - z^2 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1) - z^2 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((z^2 * ((1)^0 * (1+t)^2 * (z)^0 * (z*(1-t))^2) - z^2 * ((1)^0 * (1+t)^0 * (z)^2 * (z*(1-t))^0)) + ((0 : R)))))))) = 0
    linear_combination ((-2 : R)*z^3 + (-2 : R)*z^4 + (1 : R)*z^4*t^2) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^0 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((z^2 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^0 * (1+t)^0 * (z)^2 * (z*(1-t))^0)) + ((0 : R) + ((0 : R) + ((0 : R)))))))) = 0
    linear_combination ((-1 : R)*z^3) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^2 * (z*(1-t))^0) - z^2 * ((1)^0 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1) - z^2 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1) - z^2 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((z^2 * ((1)^0 * (1+t)^2 * (z)^0 * (z*(1-t))^2) - z^2 * ((1)^0 * (1+t)^0 * (z)^2 * (z*(1-t))^0)) + ((0 : R) + ((0 : R) + ((0 : R)))))))) = 0
    linear_combination ((-2 : R)*z^3 + (-2 : R)*z^4 + (1 : R)*z^4*t^2) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1)) + ((z^2 * ((1)^2 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1)) + ((0 : R)))))))) = 0
    linear_combination ((1 : R)*z^2) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1)) + ((z^2 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1)) + ((0 : R)))))))) = 0
    ring
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1)) + ((0 : R) + ((0 : R)))))))) = 0
    ring
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((0 : R) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1)) + ((z^2 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1)) + ((0 : R)))))))) = 0
    ring
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^2 * (z*(1-t))^0) - z^2 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((0 : R) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1) - z^2 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1) - z^2 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1)) + ((z^2 * ((1)^0 * (1+t)^2 * (z)^0 * (z*(1-t))^2) - z^2 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1)) + ((0 : R)))))))) = 0
    linear_combination ((-2 : R)*z^3 + (-1 : R)*z^4 + (1 : R)*z^4*t^2) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0)) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))) = 0
    ring
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^2 * (z*(1-t))^0) - z^2 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1) - z^2 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))) = 0
    linear_combination ((-1 : R)*z^3) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1)) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0)) + ((z^2 * ((1)^2 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((0 : R)))))))) = 0
    linear_combination ((1 : R)*z^2) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((0 : R)))))))) = 0
    ring
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1)) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0)) + ((z^2 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((0 : R)))))))) = 0
    ring
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((0 : R)))))))) = 0
    ring
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^2 * (z*(1-t))^0) - z^2 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1) - z^2 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((0 : R)))))))) = 0
    linear_combination ((-1 : R)*z^3) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1)) + ((0 : R) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0)) + ((z^2 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1)) + ((0 : R) + ((0 : R) + ((0 : R)))))))) = 0
    ring
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^2 * (z*(1-t))^0) - z^2 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1) - z^2 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1)) + ((0 : R) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1) - z^2 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0)) + ((z^2 * ((1)^0 * (1+t)^2 * (z)^0 * (z*(1-t))^2) - z^2 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1)) + ((0 : R) + ((0 : R) + ((0 : R)))))))) = 0
    linear_combination ((-2 : R)*z^3 + (-1 : R)*z^4 + (1 : R)*z^4*t^2) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0)) + ((z^2 * ((1)^2 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1)) + ((0 : R)))))))) = 0
    linear_combination ((1 : R)*z^2) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0)) + ((z^2 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1)) + ((0 : R)))))))) = 0
    ring
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((0 : R)))))))) = 0
    ring
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0)) + ((z^2 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1)) + ((0 : R)))))))) = 0
    ring
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^2 * (z*(1-t))^0) - z^2 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((0 : R) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1) - z^2 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1) - z^2 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0)) + ((z^2 * ((1)^0 * (1+t)^2 * (z)^0 * (z*(1-t))^2) - z^2 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1)) + ((0 : R)))))))) = 0
    linear_combination ((-2 : R)*z^3 + (-1 : R)*z^4 + (1 : R)*z^4*t^2) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))) = 0
    ring
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^2 * (z*(1-t))^0) - z^2 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1) - z^2 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))) = 0
    linear_combination ((-1 : R)*z^3) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^2 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1)) + ((z^2 * ((1)^2 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^0 * (1+t)^2 * (z)^0 * (z*(1-t))^2)) + ((0 : R)))))))) = 0
    linear_combination ((2 : R)*z + (2 : R)*z^2 + (-1 : R)*z^2*t^2) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^2 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1)) + ((z^2 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^0 * (1+t)^2 * (z)^0 * (z*(1-t))^2)) + ((0 : R)))))))) = 0
    linear_combination ((2 : R)*z^2 + (1 : R)*z^3 + (-1 : R)*z^3*t^2) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^2 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1)) + ((0 : R) + ((0 : R)))))))) = 0
    linear_combination ((1 : R)*z^2) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^2 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((0 : R) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1)) + ((z^2 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^0 * (1+t)^2 * (z)^0 * (z*(1-t))^2)) + ((0 : R)))))))) = 0
    linear_combination ((2 : R)*z^2 + (1 : R)*z^3 + (-1 : R)*z^3*t^2) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^2 * (z*(1-t))^0) - z^2 * ((1)^2 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((0 : R) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1) - z^2 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1) - z^2 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1)) + ((z^2 * ((1)^0 * (1+t)^2 * (z)^0 * (z*(1-t))^2) - z^2 * ((1)^0 * (1+t)^2 * (z)^0 * (z*(1-t))^2)) + ((0 : R)))))))) = 0
    ring
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^2 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))) = 0
    linear_combination ((1 : R)*z^2) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^2 * (z*(1-t))^0) - z^2 * ((1)^2 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))) = 0
    ring
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1)) + ((z^2 * ((1)^2 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1)) + ((0 : R) + ((0 : R) + ((0 : R)))))))) = 0
    linear_combination ((1 : R)*z^2) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))) = 0
    ring
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1)) + ((z^2 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1)) + ((0 : R) + ((0 : R) + ((0 : R)))))))) = 0
    ring
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0)) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))) = 0
    ring
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^2 * (z*(1-t))^0) - z^2 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((0 : R) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1) - z^2 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))) = 0
    linear_combination ((-1 : R)*z^3) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0)) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1)) + ((z^2 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1)) + ((0 : R) + ((0 : R) + ((0 : R)))))))) = 0
    ring
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^2 * (z*(1-t))^0) - z^2 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1) - z^2 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0)) + ((0 : R) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1) - z^2 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1)) + ((z^2 * ((1)^0 * (1+t)^2 * (z)^0 * (z*(1-t))^2) - z^2 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1)) + ((0 : R) + ((0 : R) + ((0 : R)))))))) = 0
    linear_combination ((-2 : R)*z^3 + (-1 : R)*z^4 + (1 : R)*z^4*t^2) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^2 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1)) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1)) + ((z^2 * ((1)^2 * (1+t)^0 * (z)^0 * (z*(1-t))^0) - z^0 * ((1)^0 * (1+t)^2 * (z)^0 * (z*(1-t))^2)) + ((0 : R) + ((0 : R) + ((0 : R)))))))) = 0
    linear_combination ((2 : R)*z + (2 : R)*z^2 + (-1 : R)*z^2*t^2) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^2 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))) = 0
    linear_combination ((1 : R)*z^2) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^2 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1)) + ((0 : R) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1)) + ((z^2 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^0 * (1+t)^2 * (z)^0 * (z*(1-t))^2)) + ((0 : R) + ((0 : R) + ((0 : R)))))))) = 0
    linear_combination ((2 : R)*z^2 + (1 : R)*z^3 + (-1 : R)*z^3*t^2) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^2 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))) = 0
    linear_combination ((1 : R)*z^2) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^2 * (z*(1-t))^0) - z^2 * ((1)^2 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))) = 0
    ring
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^2 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((z^1 * ((1)^1 * (1+t)^0 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1)) + ((0 : R) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^0) - z^1 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1)) + ((z^2 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1) - z^1 * ((1)^0 * (1+t)^2 * (z)^0 * (z*(1-t))^2)) + ((0 : R) + ((0 : R) + ((0 : R)))))))) = 0
    linear_combination ((2 : R)*z^2 + (1 : R)*z^3 + (-1 : R)*z^3*t^2) * ht
  · change (z^0 * ((1)^0 * (1+t)^0 * (z)^2 * (z*(1-t))^0) - z^2 * ((1)^2 * (1+t)^0 * (z)^0 * (z*(1-t))^0)) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1) - z^2 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1)) + ((0 : R) + ((z^1 * ((1)^0 * (1+t)^1 * (z)^1 * (z*(1-t))^1) - z^2 * ((1)^1 * (1+t)^1 * (z)^0 * (z*(1-t))^1)) + ((z^2 * ((1)^0 * (1+t)^2 * (z)^0 * (z*(1-t))^2) - z^2 * ((1)^0 * (1+t)^2 * (z)^0 * (z*(1-t))^2)) + ((0 : R) + ((0 : R) + ((0 : R)))))))) = 0
    ring

/-- The normalized circumference-four scheme is the dual-number point.
No reduction or no-zero-divisors assumption is used. -/
theorem binaryScheme4_double (z a b c d : R) (hz : IsUnit z) (ha : IsUnit a) :
    commute (n:=3) (pureFace z 1 1 1) (schemeFace a b c d) ↔
      a = 1 ∧ c = z ∧ ∃ t : R, t^2=0 ∧ b=1+t ∧ d=z*(1-t) := by
  constructor
  · intro h
    have h0 := (scheme4_commute_iff z a b c d).mp h
    have h12 := h0 1 2
    have h16 := h0 1 6
    have h10 := h0 1 0
    have h14 := h0 1 4
    rw [scheme4_s0_row_1_2] at h12
    rw [scheme4_s0_row_1_6] at h16
    rw [scheme4_s0_row_1_0] at h10
    rw [scheme4_s0_row_1_4] at h14
    have hc : c = a*z := sub_eq_zero.mp h12
    subst c
    have hbd : b*d - 1 - a*(z-1) = 0 := by
      apply scheme_unit_cancel (ha.mul (hz.pow 2))
      linear_combination h16
    have hg : a^2 - a*b*z + 2*a*b*d - a*b*d*z + b^2*d^2 - a - a*d = 0 := by
      apply scheme_unit_cancel (hz.pow 2)
      linear_combination h14
    have ha1 : a=1 := by
      apply sub_eq_zero.mp
      apply scheme_unit_cancel (ha.mul hz)
      linear_combination hg - h10 - (a*z+a+b*d+1)*hbd
    subst a
    have hbd' : b*d-z=0 := by linear_combination hbd
    have hsum : d+b*z-2*z=0 := by linear_combination -h10-z*hbd
    have ht : (b-1)^2=0 := by
      apply scheme_unit_cancel hz
      linear_combination b*hsum-hbd'
    refine ⟨rfl,one_mul z,b-1,ht,?_,?_⟩
    · ring
    · linear_combination hsum
  · rintro ⟨ha1,hc,t,ht,hb,hd⟩
    rw [ha1,hc,hb,hd]
    exact (scheme4_commute_iff z 1 (1+t) z (z*(1-t))).mpr (scheme4_nilpotent z t ht)

set_option maxHeartbeats 8000000 in
private theorem scheme5_s0_row_1_1 (z a b c d : R) :
    schemeResidual 5 11 z a b c d 1 1 = (1 : R)*c + (-1 : R)*z*b*c*d + (-1 : R)*z*b*c^2 + (-1 : R)*z*a + (-1 : R)*z*a*c*d + (1 : R)*z^2*a*b*d + (1 : R)*z^2*a*b*c + (1 : R)*z^2*a^2*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^0)) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((0 : R)))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme5_s0_row_1_2 (z a b c d : R) :
    schemeResidual 5 11 z a b c d 1 2 = (1 : R)*c + (-1 : R)*z*a + (-1 : R)*z*a*c*d + (1 : R)*z^2*a^2*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((0 : R)))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme5_s0_row_1_3 (z a b c d : R) :
    schemeResidual 5 11 z a b c d 1 3 = (1 : R)*c + (-1 : R)*z*b*c*d + (-1 : R)*z*b*c^2 + (-1 : R)*z*a + (1 : R)*z^2*a*b*d + (1 : R)*z^2*a*b*c := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^1)) + ((0 : R) + ((0 : R)))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme5_cert_c (z a b c d : R) (hz : IsUnit z)
    (_hunit : ∀ k : ℤ, k ≠ 0 → IsUnit (k : R))
    (h : ∀ i k : Fin 11, schemeResidual 5 11 z a b c d i k = 0) :
    c-z*a = 0 := by
  have hr4 := h 1 1
  rw [scheme5_s0_row_1_1] at hr4
  have hr5 := h 1 2
  rw [scheme5_s0_row_1_2] at hr5
  have hr6 := h 1 3
  rw [scheme5_s0_row_1_3] at hr6
  have he : ((-1 : R)*z^0) * (c-z*a) = 0 := by
    linear_combination
      ((1 : R)) * hr4 +
      ((-1 : R)) * hr5 +
      ((-1 : R)) * hr6
  have hn : IsUnit (-1 : R) := isUnit_one.neg
  exact scheme_unit_cancel (hn.mul (hz.pow 0)) he

set_option maxHeartbeats 8000000 in
private theorem scheme5_s1_row_0_1 (z a b d : R) :
    schemeResidual 5 11 z a b (z*a) d 0 1 = (-1 : R)*z + (1 : R)*z*a + (1 : R)*z*a*d + (-4 : R)*z^2*a + (1 : R)*z^2*a*b + (1 : R)*z^2*a*b*d + (2 : R)*z^2*a^2 + (1 : R)*z^2*a^2*d + (-3 : R)*z^3*a^2 + (1 : R)*z^3*a^2*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^0 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^0 * (b)^0 * (z*a)^1 * (d)^0)) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^0 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^0 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0)) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^0 * (b)^0 * (z*a)^1 * (d)^0)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0)) + ((0 : R)))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme5_s1_row_1_9 (z a b d : R) :
    schemeResidual 5 11 z a b (z*a) d 1 9 = (-1 : R)*z^2*a + (1 : R)*z^2*a^2 + (1 : R)*z^2*a^2*d + (-2 : R)*z^3*a^2 + (1 : R)*z^3*a^2*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme5_s1_row_4_0 (z a b d : R) :
    schemeResidual 5 11 z a b (z*a) d 4 0 = (1 : R) + (-1 : R)*a*b*d + (-1 : R)*a*b*d^2 + (-1 : R)*a^2 + (-1 : R)*a^2*d + (3 : R)*z*a + (-1 : R)*z*a*b^2*d + (-1 : R)*z*a^2*b + (2 : R)*z^2*a^2 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^0 * (d)^0) - z^0 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^0) - z^0 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^0) - z^0 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^0) - z^0 * ((a)^0 * (b)^2 * (z*a)^1 * (d)^1)) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^0) - z^0 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^0) - z^0 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^2)) + ((0 : R) + ((0 : R)))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme5_s1_row_4_1 (z a b d : R) :
    schemeResidual 5 11 z a b (z*a) d 4 1 = (1 : R)*z*a + (1 : R)*z*a*d + (-1 : R)*z*a*b*d + (-1 : R)*z*a*b*d^2 + (-1 : R)*z*a^2 + (-1 : R)*z*a^2*d + (1 : R)*z^2*a*b + (1 : R)*z^2*a*b*d + (-1 : R)*z^2*a*b^2*d + (1 : R)*z^2*a^2 + (1 : R)*z^2*a^2*d + (-1 : R)*z^2*a^2*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^0 * (b)^2 * (z*a)^1 * (d)^1)) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^2)) + ((0 : R) + ((0 : R)))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme5_s1_row_4_3 (z a b d : R) :
    schemeResidual 5 11 z a b (z*a) d 4 3 = (1 : R)*z*a + (1 : R)*z*a*d + (-1 : R)*z*a*b*d + (-1 : R)*z*a*b*d^2 + (-1 : R)*z*a^2 + (-1 : R)*z*a^2*d + (1 : R)*z^2*a*b + (1 : R)*z^2*a*b*d + (-1 : R)*z^2*a*b^2*d + (1 : R)*z^2*a^2 + (-1 : R)*z^2*a^2*b + (1 : R)*z^3*a^2*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^0 * (b)^2 * (z*a)^1 * (d)^1)) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^2)) + ((0 : R) + ((0 : R)))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme5_cert_a (z a b d : R) (hz : IsUnit z)
    (_hunit : ∀ k : ℤ, k ≠ 0 → IsUnit (k : R))
    (h : ∀ i k : Fin 11, schemeResidual 5 11 z a b (z*a) d i k = 0) :
    a^2-a = 0 := by
  have hr0 := h 0 1
  rw [scheme5_s1_row_0_1] at hr0
  have hr6 := h 1 9
  rw [scheme5_s1_row_1_9] at hr6
  have hr8 := h 4 0
  rw [scheme5_s1_row_4_0] at hr8
  have hr9 := h 4 1
  rw [scheme5_s1_row_4_1] at hr9
  have hr11 := h 4 3
  rw [scheme5_s1_row_4_3] at hr11
  have he : ((-1 : R)*z^2) * (a^2-a) = 0 := by
    linear_combination
      ((-2 : R)) * hr0 +
      ((1 : R)) * hr6 +
      ((-2 : R)*z^1) * hr8 +
      ((1 : R)) * hr9 +
      ((1 : R)) * hr11
  have hn : IsUnit (-1 : R) := isUnit_one.neg
  exact scheme_unit_cancel (hn.mul (hz.pow 2)) he

set_option maxHeartbeats 8000000 in
private theorem scheme5_s2_row_1_9 (z b d : R) :
    schemeResidual 5 11 z 1 b z d 1 9 = (1 : R)*z^2*d + (-2 : R)*z^3 + (1 : R)*z^3*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((1)^0 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme5_s2_row_4_1 (z b d : R) :
    schemeResidual 5 11 z 1 b z d 4 1 = (-1 : R)*z*b*d + (-1 : R)*z*b*d^2 + (1 : R)*z^2 + (1 : R)*z^2*d + (1 : R)*z^2*b*d + (-1 : R)*z^2*b^2*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((1)^0 * (b)^0 * (z)^1 * (d)^0) - z^1 * ((1)^2 * (b)^0 * (z)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^0 * (d)^1) - z^1 * ((1)^1 * (b)^1 * (z)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^0) - z^1 * ((1)^1 * (b)^1 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^2 * (b)^0 * (z)^0 * (d)^1) - z^1 * ((1)^0 * (b)^2 * (z)^1 * (d)^1)) + ((z^1 * ((1)^0 * (b)^1 * (z)^1 * (d)^0) - z^1 * ((1)^2 * (b)^0 * (z)^0 * (d)^1)) + ((z^2 * ((1)^1 * (b)^1 * (z)^0 * (d)^1) - z^1 * ((1)^1 * (b)^1 * (z)^0 * (d)^2)) + ((0 : R) + ((0 : R)))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme5_s2_row_4_3 (z b d : R) :
    schemeResidual 5 11 z 1 b z d 4 3 = (-1 : R)*z*b*d + (-1 : R)*z*b*d^2 + (1 : R)*z^2 + (1 : R)*z^2*b*d + (-1 : R)*z^2*b^2*d + (1 : R)*z^3*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((1)^0 * (b)^0 * (z)^1 * (d)^0) - z^1 * ((1)^2 * (b)^0 * (z)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^1 * (d)^0) - z^1 * ((1)^1 * (b)^1 * (z)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^0 * (d)^1) - z^1 * ((1)^1 * (b)^1 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^0 * (d)^1) - z^1 * ((1)^0 * (b)^2 * (z)^1 * (d)^1)) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^0) - z^1 * ((1)^2 * (b)^0 * (z)^0 * (d)^1)) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^0) - z^1 * ((1)^1 * (b)^1 * (z)^0 * (d)^2)) + ((0 : R) + ((0 : R)))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme5_cert_d (z b d : R) (hz : IsUnit z)
    (hunit : ∀ k : ℤ, k ≠ 0 → IsUnit (k : R))
    (h : ∀ i k : Fin 11, schemeResidual 5 11 z 1 b z d i k = 0) :
    d-z = 0 := by
  have hr6 := h 1 9
  rw [scheme5_s2_row_1_9] at hr6
  have hr9 := h 4 1
  rw [scheme5_s2_row_4_1] at hr9
  have hr11 := h 4 3
  rw [scheme5_s2_row_4_3] at hr11
  have he : ((-2 : R)*z^2) * (d-z) = 0 := by
    linear_combination
      ((-1 : R)) * hr6 +
      ((-1 : R)) * hr9 +
      ((1 : R)) * hr11
  have hn : IsUnit (-2 : R) := by
    simpa using hunit (-2) (by decide)
  exact scheme_unit_cancel (hn.mul (hz.pow 2)) he

set_option maxHeartbeats 8000000 in
private theorem scheme5_cert_b (z b d : R) (hz : IsUnit z)
    (hunit : ∀ k : ℤ, k ≠ 0 → IsUnit (k : R))
    (h : ∀ i k : Fin 11, schemeResidual 5 11 z 1 b z d i k = 0) :
    b-1 = 0 := by
  have hr6 := h 1 9
  rw [scheme5_s2_row_1_9] at hr6
  have hr9 := h 4 1
  rw [scheme5_s2_row_4_1] at hr9
  have hr11 := h 4 3
  rw [scheme5_s2_row_4_3] at hr11
  have he : ((-2 : R)*z^3) * (b-1) = 0 := by
    linear_combination
      ((-1 : R)) * hr6 +
      ((1 : R)) * hr9 +
      ((-1 : R)) * hr11
  have hn : IsUnit (-2 : R) := by
    simpa using hunit (-2) (by decide)
  exact scheme_unit_cancel (hn.mul (hz.pow 3)) he

/-- The normalized local commutation scheme at circumference 5
has no infinitesimal directions or nilpotent thickening. The unit chart is
valid at the pure face for every nonzero activity. -/
theorem binaryScheme5_reduced (z a b c d : R) (hz : IsUnit z) (ha : IsUnit a)
    (hunit : ∀ k : ℤ, k ≠ 0 → IsUnit (k : R)) :
    commute (n:=4) (pureFace z 1 1 1) (schemeFace a b c d) ↔
      a=1 ∧ b=1 ∧ c=z ∧ d=z := by
  constructor
  · intro h
    have h0 := (scheme5_commute_iff z a b c d).mp h
    have hc : c=z*a := sub_eq_zero.mp (scheme5_cert_c z a b c d hz hunit h0)
    subst c
    have he := scheme5_cert_a z a b d hz hunit h0
    have ha1 : a=1 := by
      apply sub_eq_zero.mp
      apply scheme_unit_cancel ha
      linear_combination he
    subst a
    have h1 : ∀ i k : Fin 11, schemeResidual 5 11 z 1 b z d i k=0 := by
      simpa only [mul_one] using h0
    have hd : d=z := sub_eq_zero.mp (scheme5_cert_d z b d hz hunit h1)
    have hb : b=1 := sub_eq_zero.mp (scheme5_cert_b z b d hz hunit h1)
    exact ⟨rfl,hb,mul_one z,hd⟩
  · rintro ⟨ha1,hb,hc,hd⟩
    rw [ha1,hb,hc,hd]
    have he : schemeFace (1:R) 1 z z = pureFace z 1 1 1 := by
      funext j
      fin_cases j <;> simp [schemeFace,pureFace]
    rw [he]
    rfl

set_option maxHeartbeats 8000000 in
private theorem scheme6_s0_row_1_1 (z a b c d : R) :
    schemeResidual 6 18 z a b c d 1 1 = (1 : R)*c + (-1 : R)*z*b*c*d + (-2 : R)*z*b*c^2 + (-1 : R)*z*b*c^2*d + (-1 : R)*z*a + (-2 : R)*z*a*c*d + (-1 : R)*z*a*c^2 + (1 : R)*z^2*a*b*d + (2 : R)*z^2*a*b*c + (2 : R)*z^2*a^2*d + (1 : R)*z^2*a^2*c + (1 : R)*z^3*a^2*b*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^0)) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^1)) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s0_row_1_2 (z a b c d : R) :
    schemeResidual 6 18 z a b c d 1 2 = (1 : R)*c + (-1 : R)*z*a + (-2 : R)*z*a*c*d + (-1 : R)*z*a*c^2 + (2 : R)*z^2*a^2*d + (1 : R)*z^2*a^2*c := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((0 : R) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s0_row_1_3 (z a b c d : R) :
    schemeResidual 6 18 z a b c d 1 3 = (1 : R)*c + (-1 : R)*z*b*c*d + (-2 : R)*z*b*c^2 + (-1 : R)*z*b*c^2*d + (-1 : R)*z*a + (-1 : R)*z*a*c*d + (1 : R)*z^2*a*b*d + (2 : R)*z^2*a*b*c + (1 : R)*z^2*a^2*d + (1 : R)*z^3*a^2*b*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^1)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^1)) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s0_row_4_4 (z a b c d : R) :
    schemeResidual 6 18 z a b c d 4 4 = (1 : R)*c^2 + (1 : R)*z*b*c*d + (1 : R)*z*b*c^2 + (1 : R)*z*a*c*d + (1 : R)*z*a*c^2 + (-1 : R)*z^2*b^2*c*d^2 + (-1 : R)*z^2*a*b*d + (-1 : R)*z^2*a*b*c + (-1 : R)*z^2*a^2 + (-1 : R)*z^2*a^2*d + (-1 : R)*z^2*a^2*c + (1 : R)*z^3*a*b^2*d^2 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^2) - z^2 * ((a)^0 * (b)^2 * (c)^1 * (d)^1)) + ((z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1)) + ((z^2 * ((a)^0 * (b)^2 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^2)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1)) + ((z^3 * ((a)^1 * (b)^2 * (c)^0 * (d)^2) - z^2 * ((a)^0 * (b)^2 * (c)^1 * (d)^2)) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s0_row_4_9 (z a b c d : R) :
    schemeResidual 6 18 z a b c d 4 9 = (1 : R)*c^2 + (1 : R)*z*b*c*d + (1 : R)*z*b*c^2 + (1 : R)*z*a*c*d + (-1 : R)*z^2*b^2*c*d^2 + (-1 : R)*z^2*a*b*d + (-1 : R)*z^2*a*b*c + (-1 : R)*z^2*a^2 + (-1 : R)*z^2*a^2*d + (1 : R)*z^3*a*b^2*d^2 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^0 * (b)^2 * (c)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^2) - z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^2)) + ((0 : R) + ((z^2 * ((a)^0 * (b)^2 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1)) + ((z^3 * ((a)^1 * (b)^2 * (c)^0 * (d)^2) - z^2 * ((a)^0 * (b)^2 * (c)^1 * (d)^2)) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_cert_c (z a b c d : R) (hz : IsUnit z)
    (_hunit : ∀ k : ℤ, k ≠ 0 → IsUnit (k : R))
    (h : ∀ i k : Fin 18, schemeResidual 6 18 z a b c d i k = 0) :
    c-z*a = 0 := by
  have hr6 := h 1 1
  rw [scheme6_s0_row_1_1] at hr6
  have hr7 := h 1 2
  rw [scheme6_s0_row_1_2] at hr7
  have hr8 := h 1 3
  rw [scheme6_s0_row_1_3] at hr8
  have hr27 := h 4 4
  rw [scheme6_s0_row_4_4] at hr27
  have hr32 := h 4 9
  rw [scheme6_s0_row_4_9] at hr32
  have he : ((-1 : R)*z^0) * (c-z*a) = 0 := by
    linear_combination
      ((2 : R)) * hr6 +
      ((-1 : R)) * hr7 +
      ((-2 : R)) * hr8 +
      ((1 : R)) * hr27 +
      ((-1 : R)) * hr32
  have hn : IsUnit (-1 : R) := isUnit_one.neg
  exact scheme_unit_cancel (hn.mul (hz.pow 0)) he

set_option maxHeartbeats 8000000 in
private theorem scheme6_s1_row_1_6 (z a b d : R) :
    schemeResidual 6 18 z a b (z*a) d 1 6 = (-1 : R)*z^2*a + (-1 : R)*z^2*a*d + (1 : R)*z^2*a^2 + (2 : R)*z^2*a^2*d + (1 : R)*z^2*a^2*d^2 + (-1 : R)*z^3*a*b + (-1 : R)*z^3*a*b*d + (-2 : R)*z^3*a^2 + (-1 : R)*z^3*a^2*d + (2 : R)*z^3*a^2*b + (2 : R)*z^3*a^2*b*d + (-1 : R)*z^4*a^2*b + (1 : R)*z^4*a^2*b^2 + (-1 : R)*z^4*a^3 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0)) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^2) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^1)) + ((z^2 * ((a)^0 * (b)^2 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s1_row_1_7 (z a b d : R) :
    schemeResidual 6 18 z a b (z*a) d 1 7 = (-1 : R)*z^2*a + (-1 : R)*z^2*a*d + (1 : R)*z^2*a*b*d + (1 : R)*z^2*a*b*d^2 + (1 : R)*z^2*a^2 + (1 : R)*z^2*a^2*d + (-2 : R)*z^3*a^2 + (-1 : R)*z^3*a^2*d + (1 : R)*z^3*a^2*b*d + (1 : R)*z^3*a^3 + (-1 : R)*z^4*a^3 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^2) - z^2 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s1_row_1_9 (z a b d : R) :
    schemeResidual 6 18 z a b (z*a) d 1 9 = (-1 : R)*z^2*a + (-1 : R)*z^2*a*d + (1 : R)*z^2*a*b*d + (1 : R)*z^2*a*b*d^2 + (1 : R)*z^2*a^2 + (1 : R)*z^2*a^2*d + (-1 : R)*z^3*a*b + (-1 : R)*z^3*a*b*d + (1 : R)*z^3*a*b^2*d + (1 : R)*z^3*a*b^2*d^2 + (-2 : R)*z^3*a^2 + (-2 : R)*z^3*a^2*d + (1 : R)*z^3*a^2*b + (2 : R)*z^3*a^2*b*d + (1 : R)*z^3*a^3 + (-1 : R)*z^4*a^2*b + (-1 : R)*z^4*a^2*b*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0)) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^2) - z^2 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((z^2 * ((a)^0 * (b)^2 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((z^3 * ((a)^1 * (b)^2 * (z*a)^0 * (d)^2) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^1)) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s1_row_1_10 (z a b d : R) :
    schemeResidual 6 18 z a b (z*a) d 1 10 = (-1 : R)*z^2*a + (-1 : R)*z^2*a*d + (1 : R)*z^2*a^2 + (2 : R)*z^2*a^2*d + (1 : R)*z^2*a^2*d^2 + (-2 : R)*z^3*a^2 + (-2 : R)*z^3*a^2*d + (1 : R)*z^3*a^2*b + (1 : R)*z^3*a^2*b*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^2) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s1_row_1_11 (z a b d : R) :
    schemeResidual 6 18 z a b (z*a) d 1 11 = (-1 : R)*z^2*a + (-1 : R)*z^2*a*d + (1 : R)*z^2*a*b*d + (1 : R)*z^2*a*b*d^2 + (1 : R)*z^2*a^2 + (1 : R)*z^2*a^2*d + (-1 : R)*z^3*a*b + (-1 : R)*z^3*a*b*d + (1 : R)*z^3*a*b^2*d + (1 : R)*z^3*a*b^2*d^2 + (-1 : R)*z^3*a^2 + (-1 : R)*z^3*a^2*d + (1 : R)*z^3*a^2*b + (1 : R)*z^3*a^2*b*d + (-1 : R)*z^4*a^2*b + (-1 : R)*z^4*a^2*b*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^0 * (b)^2 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^1)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^2) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((z^3 * ((a)^1 * (b)^2 * (z*a)^0 * (d)^2) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^1)) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s1_row_1_14 (z a b d : R) :
    schemeResidual 6 18 z a b (z*a) d 1 14 = (-1 : R)*z^2*a + (1 : R)*z^2*a^2 + (1 : R)*z^2*a^2*d + (-3 : R)*z^3*a^2 + (1 : R)*z^3*a^2*b + (1 : R)*z^3*a^2*b*d + (1 : R)*z^3*a^3 + (-1 : R)*z^4*a^3 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s1_row_1_15 (z a b d : R) :
    schemeResidual 6 18 z a b (z*a) d 1 15 = (-1 : R)*z^2*a + (1 : R)*z^2*a^2 + (1 : R)*z^2*a^2*d + (-1 : R)*z^3*a*b + (-2 : R)*z^3*a^2 + (2 : R)*z^3*a^2*b + (1 : R)*z^3*a^2*b*d + (-2 : R)*z^4*a^2*b + (1 : R)*z^4*a^2*b^2 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0)) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^0 * (b)^2 * (z*a)^2 * (d)^0) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s1_row_1_16 (z a b d : R) :
    schemeResidual 6 18 z a b (z*a) d 1 16 = (-1 : R)*z^2*a + (1 : R)*z^2*a*b*d + (1 : R)*z^2*a^2 + (-1 : R)*z^3*a*b + (1 : R)*z^3*a*b^2*d + (-2 : R)*z^3*a^2 + (1 : R)*z^3*a^2*b + (1 : R)*z^3*a^2*b*d + (1 : R)*z^3*a^3 + (-1 : R)*z^4*a^2*b + (-1 : R)*z^4*a^3 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0)) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0)) + ((z^2 * ((a)^0 * (b)^2 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s1_row_4_1 (z a b d : R) :
    schemeResidual 6 18 z a b (z*a) d 4 1 = (1 : R)*z*a + (1 : R)*z*a*d + (-1 : R)*z*a*b*d + (-1 : R)*z*a*b*d^2 + (-1 : R)*z*a^2 + (-1 : R)*z*a^2*d + (1 : R)*z^2*a*b + (1 : R)*z^2*a*b*d + (-1 : R)*z^2*a*b^2*d + (-1 : R)*z^2*a*b^2*d^2 + (2 : R)*z^2*a^2 + (2 : R)*z^2*a^2*d + (-1 : R)*z^2*a^2*b + (-2 : R)*z^2*a^2*b*d + (-1 : R)*z^2*a^3 + (1 : R)*z^3*a^2*b + (1 : R)*z^3*a^2*b*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^0 * (b)^2 * (z*a)^1 * (d)^1)) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^2)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^0 * (b)^2 * (z*a)^1 * (d)^2)) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s1_row_4_2 (z a b d : R) :
    schemeResidual 6 18 z a b (z*a) d 4 2 = (1 : R)*z*a + (-1 : R)*z*a^2 + (-1 : R)*z*a^2*d + (3 : R)*z^2*a^2 + (-1 : R)*z^2*a^2*b + (-1 : R)*z^2*a^2*b*d + (-1 : R)*z^2*a^3 + (1 : R)*z^3*a^3 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s1_row_4_3 (z a b d : R) :
    schemeResidual 6 18 z a b (z*a) d 4 3 = (1 : R)*z*a + (1 : R)*z*a*d + (-1 : R)*z*a*b*d + (-1 : R)*z*a*b*d^2 + (-1 : R)*z*a^2 + (-1 : R)*z*a^2*d + (1 : R)*z^2*a*b + (1 : R)*z^2*a*b*d + (-1 : R)*z^2*a*b^2*d + (-1 : R)*z^2*a*b^2*d^2 + (2 : R)*z^2*a^2 + (1 : R)*z^2*a^2*d + (-1 : R)*z^2*a^2*b + (-2 : R)*z^2*a^2*b*d + (-1 : R)*z^2*a^3 + (2 : R)*z^3*a^2*b + (1 : R)*z^3*a^2*b*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^0 * (b)^2 * (z*a)^1 * (d)^1)) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^2)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^0 * (b)^2 * (z*a)^1 * (d)^2)) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s1_row_4_6 (z a b d : R) :
    schemeResidual 6 18 z a b (z*a) d 4 6 = (-1 : R)*z^2*a*b*d + (-1 : R)*z^2*a*b*d^2 + (1 : R)*z^2*a^2*d + (1 : R)*z^2*a^2*d^2 + (1 : R)*z^3*a^2*b + (-1 : R)*z^3*a^3 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^2) - z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^2)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s1_row_4_8 (z a b d : R) :
    schemeResidual 6 18 z a b (z*a) d 4 8 = (1 : R)*z*a + (1 : R)*z*a*d + (-1 : R)*z*a*b*d + (-1 : R)*z*a*b*d^2 + (-1 : R)*z*a^2 + (-1 : R)*z*a^2*d + (1 : R)*z^2*a*b + (1 : R)*z^2*a*b*d + (-1 : R)*z^2*a*b^2*d + (-1 : R)*z^2*a*b^2*d^2 + (1 : R)*z^2*a^2 + (1 : R)*z^2*a^2*d + (-1 : R)*z^2*a^2*b + (-1 : R)*z^2*a^2*b*d + (1 : R)*z^3*a^2*b + (1 : R)*z^3*a^2*b*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^0 * (b)^2 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^2)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^0 * (b)^2 * (z*a)^1 * (d)^2)) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s1_row_6_1 (z a b d : R) :
    schemeResidual 6 18 z a b (z*a) d 6 1 = (1 : R)*z*a + (1 : R)*z*a*d + (-1 : R)*z*a^2 + (-2 : R)*z*a^2*d + (-1 : R)*z*a^2*d^2 + (1 : R)*z^2*a*b + (1 : R)*z^2*a*b*d + (2 : R)*z^2*a^2 + (1 : R)*z^2*a^2*d + (-2 : R)*z^2*a^2*b + (-2 : R)*z^2*a^2*b*d + (1 : R)*z^3*a^2*b + (-1 : R)*z^3*a^2*b^2 + (1 : R)*z^3*a^3 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0)) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^0 * (b)^2 * (z*a)^2 * (d)^0)) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^2)) + ((0 : R) + ((0 : R) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s1_row_6_2 (z a b d : R) :
    schemeResidual 6 18 z a b (z*a) d 6 2 = (1 : R)*z*a + (1 : R)*z*a*d + (-1 : R)*z*a^2 + (-2 : R)*z*a^2*d + (-1 : R)*z*a^2*d^2 + (2 : R)*z^2*a^2 + (2 : R)*z^2*a^2*d + (-1 : R)*z^2*a^2*b + (-1 : R)*z^2*a^2*b*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^2)) + ((0 : R) + ((0 : R) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s1_row_6_3 (z a b d : R) :
    schemeResidual 6 18 z a b (z*a) d 6 3 = (1 : R)*z*a + (-1 : R)*z*a^2 + (-1 : R)*z*a^2*d + (1 : R)*z^2*a*b + (2 : R)*z^2*a^2 + (-2 : R)*z^2*a^2*b + (-1 : R)*z^2*a^2*b*d + (2 : R)*z^3*a^2*b + (-1 : R)*z^3*a^2*b^2 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^0 * (b)^2 * (z*a)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s1_row_6_12 (z a b d : R) :
    schemeResidual 6 18 z a b (z*a) d 6 12 = (1 : R)*z^3*a*b^2*d^2 + (-1 : R)*z^3*a^2 + (-1 : R)*z^3*a^2*d + (2 : R)*z^3*a^2*b*d + (1 : R)*z^3*a^3 + (-1 : R)*z^4*a^2*b + (-1 : R)*z^4*a^2*b*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^3 * (d)^0) - z^3 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^1) - z^3 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^1) - z^3 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^0 * (b)^2 * (z*a)^1 * (d)^2) - z^3 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s1_row_12_7 (z a b d : R) :
    schemeResidual 6 18 z a b (z*a) d 12 7 = (1 : R)*z^2*a^2 + (-1 : R)*z^2*a^2*b*d + (-1 : R)*z^2*a^3 + (1 : R)*z^3*a^3 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^3 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_cert_a (z a b d : R) (hz : IsUnit z)
    (_hunit : ∀ k : ℤ, k ≠ 0 → IsUnit (k : R))
    (h : ∀ i k : Fin 18, schemeResidual 6 18 z a b (z*a) d i k = 0) :
    a^2-a = 0 := by
  have hr6 := h 1 6
  rw [scheme6_s1_row_1_6] at hr6
  have hr7 := h 1 7
  rw [scheme6_s1_row_1_7] at hr7
  have hr8 := h 1 9
  rw [scheme6_s1_row_1_9] at hr8
  have hr9 := h 1 10
  rw [scheme6_s1_row_1_10] at hr9
  have hr10 := h 1 11
  rw [scheme6_s1_row_1_11] at hr10
  have hr12 := h 1 14
  rw [scheme6_s1_row_1_14] at hr12
  have hr13 := h 1 15
  rw [scheme6_s1_row_1_15] at hr13
  have hr14 := h 1 16
  rw [scheme6_s1_row_1_16] at hr14
  have hr17 := h 4 1
  rw [scheme6_s1_row_4_1] at hr17
  have hr18 := h 4 2
  rw [scheme6_s1_row_4_2] at hr18
  have hr19 := h 4 3
  rw [scheme6_s1_row_4_3] at hr19
  have hr21 := h 4 6
  rw [scheme6_s1_row_4_6] at hr21
  have hr22 := h 4 8
  rw [scheme6_s1_row_4_8] at hr22
  have hr28 := h 6 1
  rw [scheme6_s1_row_6_1] at hr28
  have hr29 := h 6 2
  rw [scheme6_s1_row_6_2] at hr29
  have hr30 := h 6 3
  rw [scheme6_s1_row_6_3] at hr30
  have hr33 := h 6 12
  rw [scheme6_s1_row_6_12] at hr33
  have hr39 := h 12 7
  rw [scheme6_s1_row_12_7] at hr39
  have he : ((-1 : R)*z^2) * (a^2-a) = 0 := by
    linear_combination
      ((-2 : R)) * hr6 +
      ((5 : R)) * hr7 +
      ((7 : R)) * hr8 +
      ((-5 : R)) * hr9 +
      ((-5 : R)) * hr10 +
      ((-1 : R)) * hr12 +
      ((2 : R)) * hr13 +
      ((-2 : R)) * hr14 +
      ((1 : R)) * hr17 +
      ((2 : R)) * hr18 +
      ((1 : R)) * hr19 +
      ((7 : R)) * hr21 +
      ((-2 : R)) * hr22 +
      ((2 : R)) * hr28 +
      ((-2 : R)) * hr29 +
      ((-2 : R)) * hr30 +
      ((-2 : R)) * hr33 +
      ((-4 : R)) * hr39
  have hn : IsUnit (-1 : R) := isUnit_one.neg
  exact scheme_unit_cancel (hn.mul (hz.pow 2)) he

set_option maxHeartbeats 8000000 in
private theorem scheme6_s2_row_0_6 (z b d : R) :
    schemeResidual 6 18 z 1 b z d 0 6 = (2 : R)*z^2*d + (1 : R)*z^2*d^2 + (-4 : R)*z^3 + (2 : R)*z^3*b + (2 : R)*z^3*b*d + (-4 : R)*z^4 + (1 : R)*z^4*b^2 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((1)^0 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^0 * (b)^0 * (z)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^0 * (z)^1 * (d)^0)) + ((z^1 * ((1)^0 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^0 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^2 * (b)^0 * (z)^0 * (d)^2) - z^2 * ((1)^0 * (b)^0 * (z)^2 * (d)^0)) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^0 * (z)^2 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^0 * (b)^0 * (z)^1 * (d)^0)) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^0 * (z)^2 * (d)^0)) + ((z^2 * ((1)^0 * (b)^2 * (z)^2 * (d)^0) - z^2 * ((1)^0 * (b)^0 * (z)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s2_row_1_4 (z b d : R) :
    schemeResidual 6 18 z 1 b z d 1 4 = (1 : R)*z^2*b*d + (1 : R)*z^2*b*d^2 + (-1 : R)*z^3 + (-1 : R)*z^3*d + (1 : R)*z^3*b*d + (1 : R)*z^3*b^2*d + (1 : R)*z^3*b^2*d^2 + (-2 : R)*z^4*b + (-1 : R)*z^4*b*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((1)^0 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^0 * (d)^2) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^0)) + ((z^1 * ((1)^1 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^1)) + ((z^2 * ((1)^0 * (b)^2 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^1 * (d)^1)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^1)) + ((z^3 * ((1)^1 * (b)^2 * (z)^0 * (d)^2) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^1)) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s2_row_1_6 (z b d : R) :
    schemeResidual 6 18 z 1 b z d 1 6 = (1 : R)*z^2*d + (1 : R)*z^2*d^2 + (-2 : R)*z^3 + (-1 : R)*z^3*d + (1 : R)*z^3*b + (1 : R)*z^3*b*d + (-1 : R)*z^4 + (-1 : R)*z^4*b + (1 : R)*z^4*b^2 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((1)^0 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^1 * (d)^0)) + ((z^1 * ((1)^0 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^2 * (b)^0 * (z)^0 * (d)^2) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^0)) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^2 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^1)) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^1 * (d)^1)) + ((z^2 * ((1)^0 * (b)^2 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s2_row_1_9 (z b d : R) :
    schemeResidual 6 18 z 1 b z d 1 9 = (1 : R)*z^2*b*d + (1 : R)*z^2*b*d^2 + (-1 : R)*z^3 + (-2 : R)*z^3*d + (1 : R)*z^3*b*d + (1 : R)*z^3*b^2*d + (1 : R)*z^3*b^2*d^2 + (-1 : R)*z^4*b + (-1 : R)*z^4*b*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((1)^0 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^1 * (d)^0)) + ((z^1 * ((1)^1 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^1)) + ((z^2 * ((1)^1 * (b)^1 * (z)^0 * (d)^2) - z^2 * ((1)^0 * (b)^1 * (z)^1 * (d)^1)) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^1)) + ((z^2 * ((1)^0 * (b)^2 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^1)) + ((z^3 * ((1)^1 * (b)^2 * (z)^0 * (d)^2) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^1)) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s2_row_1_11 (z b d : R) :
    schemeResidual 6 18 z 1 b z d 1 11 = (1 : R)*z^2*b*d + (1 : R)*z^2*b*d^2 + (-1 : R)*z^3 + (-1 : R)*z^3*d + (1 : R)*z^3*b^2*d + (1 : R)*z^3*b^2*d^2 + (-1 : R)*z^4*b + (-1 : R)*z^4*b*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((1)^0 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^0 * (b)^1 * (z)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^0 * (b)^2 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^1)) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^1 * (d)^1)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^0 * (d)^2) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^1)) + ((z^3 * ((1)^1 * (b)^2 * (z)^0 * (d)^2) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^1)) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s2_row_1_14 (z b d : R) :
    schemeResidual 6 18 z 1 b z d 1 14 = (1 : R)*z^2*d + (-2 : R)*z^3 + (1 : R)*z^3*b + (1 : R)*z^3*b*d + (-1 : R)*z^4 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((1)^0 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s2_row_4_1 (z b d : R) :
    schemeResidual 6 18 z 1 b z d 4 1 = (-1 : R)*z*b*d + (-1 : R)*z*b*d^2 + (1 : R)*z^2 + (2 : R)*z^2*d + (-1 : R)*z^2*b*d + (-1 : R)*z^2*b^2*d + (-1 : R)*z^2*b^2*d^2 + (1 : R)*z^3*b + (1 : R)*z^3*b*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((1)^0 * (b)^0 * (z)^1 * (d)^0) - z^1 * ((1)^2 * (b)^0 * (z)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^0 * (d)^1) - z^1 * ((1)^1 * (b)^1 * (z)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^0) - z^1 * ((1)^1 * (b)^1 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^2 * (b)^0 * (z)^0 * (d)^1) - z^1 * ((1)^0 * (b)^2 * (z)^1 * (d)^1)) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^0) - z^1 * ((1)^2 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^2 * (b)^0 * (z)^0 * (d)^1) - z^1 * ((1)^1 * (b)^1 * (z)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^1 * (d)^0) - z^1 * ((1)^2 * (b)^0 * (z)^0 * (d)^1)) + ((z^2 * ((1)^1 * (b)^1 * (z)^0 * (d)^1) - z^1 * ((1)^1 * (b)^1 * (z)^0 * (d)^2)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^0) - z^1 * ((1)^1 * (b)^1 * (z)^1 * (d)^1)) + ((z^3 * ((1)^2 * (b)^1 * (z)^0 * (d)^1) - z^1 * ((1)^0 * (b)^2 * (z)^1 * (d)^2)) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_s2_row_4_3 (z b d : R) :
    schemeResidual 6 18 z 1 b z d 4 3 = (-1 : R)*z*b*d + (-1 : R)*z*b*d^2 + (1 : R)*z^2 + (1 : R)*z^2*d + (-1 : R)*z^2*b*d + (-1 : R)*z^2*b^2*d + (-1 : R)*z^2*b^2*d^2 + (2 : R)*z^3*b + (1 : R)*z^3*b*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((1)^0 * (b)^0 * (z)^1 * (d)^0) - z^1 * ((1)^2 * (b)^0 * (z)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^1 * (d)^0) - z^1 * ((1)^1 * (b)^1 * (z)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^0 * (d)^1) - z^1 * ((1)^1 * (b)^1 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^0 * (d)^1) - z^1 * ((1)^0 * (b)^2 * (z)^1 * (d)^1)) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^0) - z^1 * ((1)^2 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^0) - z^1 * ((1)^1 * (b)^1 * (z)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^0) - z^1 * ((1)^2 * (b)^0 * (z)^0 * (d)^1)) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^0) - z^1 * ((1)^1 * (b)^1 * (z)^0 * (d)^2)) + ((0 : R) + ((z^2 * ((1)^2 * (b)^0 * (z)^0 * (d)^1) - z^1 * ((1)^1 * (b)^1 * (z)^1 * (d)^1)) + ((z^3 * ((1)^2 * (b)^1 * (z)^0 * (d)^1) - z^1 * ((1)^0 * (b)^2 * (z)^1 * (d)^2)) + ((0 : R))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme6_cert_d (z b d : R) (hz : IsUnit z)
    (hunit : ∀ k : ℤ, k ≠ 0 → IsUnit (k : R))
    (h : ∀ i k : Fin 18, schemeResidual 6 18 z 1 b z d i k = 0) :
    d-z = 0 := by
  have hr2 := h 0 6
  rw [scheme6_s2_row_0_6] at hr2
  have hr5 := h 1 4
  rw [scheme6_s2_row_1_4] at hr5
  have hr6 := h 1 6
  rw [scheme6_s2_row_1_6] at hr6
  have hr8 := h 1 9
  rw [scheme6_s2_row_1_9] at hr8
  have hr10 := h 1 11
  rw [scheme6_s2_row_1_11] at hr10
  have hr12 := h 1 14
  rw [scheme6_s2_row_1_14] at hr12
  have hr17 := h 4 1
  rw [scheme6_s2_row_4_1] at hr17
  have hr19 := h 4 3
  rw [scheme6_s2_row_4_3] at hr19
  have he : ((-4 : R)*z^2) * (d-z) = 0 := by
    linear_combination
      ((1 : R)) * hr2 +
      ((1 : R)) * hr5 +
      ((-1 : R)) * hr6 +
      ((1 : R)) * hr8 +
      ((-2 : R)) * hr10 +
      ((-3 : R)) * hr12 +
      ((-2 : R)) * hr17 +
      ((2 : R)) * hr19
  have hn : IsUnit (-4 : R) := by
    simpa using hunit (-4) (by decide)
  exact scheme_unit_cancel (hn.mul (hz.pow 2)) he

set_option maxHeartbeats 8000000 in
private theorem scheme6_cert_b (z b d : R) (hz : IsUnit z)
    (hunit : ∀ k : ℤ, k ≠ 0 → IsUnit (k : R))
    (h : ∀ i k : Fin 18, schemeResidual 6 18 z 1 b z d i k = 0) :
    b-1 = 0 := by
  have hr2 := h 0 6
  rw [scheme6_s2_row_0_6] at hr2
  have hr5 := h 1 4
  rw [scheme6_s2_row_1_4] at hr5
  have hr6 := h 1 6
  rw [scheme6_s2_row_1_6] at hr6
  have hr8 := h 1 9
  rw [scheme6_s2_row_1_9] at hr8
  have hr10 := h 1 11
  rw [scheme6_s2_row_1_11] at hr10
  have hr12 := h 1 14
  rw [scheme6_s2_row_1_14] at hr12
  have hr17 := h 4 1
  rw [scheme6_s2_row_4_1] at hr17
  have hr19 := h 4 3
  rw [scheme6_s2_row_4_3] at hr19
  have he : ((4 : R)*z^3) * (b-1) = 0 := by
    linear_combination
      ((-1 : R)) * hr2 +
      ((-1 : R)) * hr5 +
      ((1 : R)) * hr6 +
      ((-1 : R)) * hr8 +
      ((2 : R)) * hr10 +
      ((3 : R)) * hr12 +
      ((-2 : R)) * hr17 +
      ((2 : R)) * hr19
  have hn : IsUnit (4 : R) := by
    simpa using hunit (4) (by decide)
  exact scheme_unit_cancel (hn.mul (hz.pow 3)) he

/-- The normalized local commutation scheme at circumference 6
has no infinitesimal directions or nilpotent thickening. The unit chart is
valid at the pure face for every nonzero activity. -/
theorem binaryScheme6_reduced (z a b c d : R) (hz : IsUnit z) (ha : IsUnit a)
    (hunit : ∀ k : ℤ, k ≠ 0 → IsUnit (k : R)) :
    commute (n:=5) (pureFace z 1 1 1) (schemeFace a b c d) ↔
      a=1 ∧ b=1 ∧ c=z ∧ d=z := by
  constructor
  · intro h
    have h0 := (scheme6_commute_iff z a b c d).mp h
    have hc : c=z*a := sub_eq_zero.mp (scheme6_cert_c z a b c d hz hunit h0)
    subst c
    have he := scheme6_cert_a z a b d hz hunit h0
    have ha1 : a=1 := by
      apply sub_eq_zero.mp
      apply scheme_unit_cancel ha
      linear_combination he
    subst a
    have h1 : ∀ i k : Fin 18, schemeResidual 6 18 z 1 b z d i k=0 := by
      simpa only [mul_one] using h0
    have hd : d=z := sub_eq_zero.mp (scheme6_cert_d z b d hz hunit h1)
    have hb : b=1 := sub_eq_zero.mp (scheme6_cert_b z b d hz hunit h1)
    exact ⟨rfl,hb,mul_one z,hd⟩
  · rintro ⟨ha1,hb,hc,hd⟩
    rw [ha1,hb,hc,hd]
    have he : schemeFace (1:R) 1 z z = pureFace z 1 1 1 := by
      funext j
      fin_cases j <;> simp [schemeFace,pureFace]
    rw [he]
    rfl

set_option maxHeartbeats 8000000 in
private theorem scheme7_s0_row_1_1 (z a b c d : R) :
    schemeResidual 7 29 z a b c d 1 1 = (1 : R)*c + (-1 : R)*z*b*c*d + (-3 : R)*z*b*c^2 + (-2 : R)*z*b*c^2*d + (-1 : R)*z*b*c^3 + (-1 : R)*z*a + (-3 : R)*z*a*c*d + (-3 : R)*z*a*c^2 + (-1 : R)*z*a*c^2*d + (1 : R)*z^2*a*b*d + (3 : R)*z^2*a*b*c + (3 : R)*z^2*a^2*d + (3 : R)*z^2*a^2*c + (2 : R)*z^3*a^2*b*d + (1 : R)*z^3*a^2*b*c + (1 : R)*z^3*a^3*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^0)) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0)) + ((0 : R) + ((z^3 * ((a)^3 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^3 * (d)^0)) + ((z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^1)) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s0_row_1_2 (z a b c d : R) :
    schemeResidual 7 29 z a b c d 1 2 = (1 : R)*c + (-1 : R)*z*a + (-3 : R)*z*a*c*d + (-3 : R)*z*a*c^2 + (-1 : R)*z*a*c^2*d + (3 : R)*z^2*a^2*d + (3 : R)*z^2*a^2*c + (1 : R)*z^3*a^3*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((0 : R) + ((z^3 * ((a)^3 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^1)) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s0_row_1_3 (z a b c d : R) :
    schemeResidual 7 29 z a b c d 1 3 = (1 : R)*c + (-1 : R)*z*b*c*d + (-3 : R)*z*b*c^2 + (-2 : R)*z*b*c^2*d + (-1 : R)*z*b*c^3 + (-1 : R)*z*a + (-2 : R)*z*a*c*d + (-1 : R)*z*a*c^2 + (1 : R)*z^2*a*b*d + (3 : R)*z^2*a*b*c + (2 : R)*z^2*a^2*d + (1 : R)*z^2*a^2*c + (2 : R)*z^3*a^2*b*d + (1 : R)*z^3*a^2*b*c := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0)) + ((0 : R) + ((z^3 * ((a)^2 * (b)^1 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^3 * (d)^0)) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^1)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^1)) + ((z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^1)) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s0_row_1_5 (z a b c d : R) :
    schemeResidual 7 29 z a b c d 1 5 = (1 : R)*c + (-1 : R)*z*b*c*d + (-2 : R)*z*b*c^2 + (-1 : R)*z*b*c^2*d + (-1 : R)*z*a + (-2 : R)*z*a*c*d + (-2 : R)*z*a*c^2 + (-1 : R)*z*a*c^2*d + (1 : R)*z^2*a*b*d + (2 : R)*z^2*a*b*c + (2 : R)*z^2*a^2*d + (2 : R)*z^2*a^2*c + (1 : R)*z^3*a^2*b*d + (1 : R)*z^3*a^3*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^0)) + ((z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1)) + ((z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((z^3 * ((a)^3 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^1)) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s0_row_1_7 (z a b c d : R) :
    schemeResidual 7 29 z a b c d 1 7 = (1 : R)*c^2 + (1 : R)*z*b*c*d + (1 : R)*z*a*c*d + (2 : R)*z*a*c^2 + (-1 : R)*z^2*a + (-1 : R)*z^2*a*d + (-3 : R)*z^2*a*c + (-2 : R)*z^2*a*c*d + (-2 : R)*z^2*a*c^2 + (-1 : R)*z^2*a*c^2*d + (1 : R)*z^2*a*b*d^2 + (2 : R)*z^2*a*b*c*d + (1 : R)*z^2*a^2*c*d + (1 : R)*z^3*a^2*b*d^2 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^2) - z^2 * ((a)^1 * (b)^0 * (c)^2 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (c)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (c)^0 * (d)^1)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((0 : R) + ((z^3 * ((a)^2 * (b)^1 * (c)^0 * (d)^2) - z^2 * ((a)^1 * (b)^0 * (c)^2 * (d)^1)) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s0_row_1_8 (z a b c d : R) :
    schemeResidual 7 29 z a b c d 1 8 = (1 : R)*c + (-1 : R)*z*b*c*d + (-2 : R)*z*b*c^2 + (-1 : R)*z*b*c^2*d + (-1 : R)*z*b*c^3 + (-1 : R)*z*a + (-2 : R)*z*a*c*d + (-2 : R)*z*a*c^2 + (1 : R)*z^2*a*b*d + (2 : R)*z^2*a*b*c + (2 : R)*z^2*a^2*d + (2 : R)*z^2*a^2*c + (1 : R)*z^3*a^2*b*d + (1 : R)*z^3*a^2*b*c := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^0)) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0)) + ((0 : R) + ((z^3 * ((a)^2 * (b)^1 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^3 * (d)^0)) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1)) + ((z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^1)) + ((z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s0_row_1_9 (z a b c d : R) :
    schemeResidual 7 29 z a b c d 1 9 = (1 : R)*c^2 + (2 : R)*z*b*c^2 + (2 : R)*z*a*c*d + (1 : R)*z*a*c^2 + (-1 : R)*z^2*b*c + (-1 : R)*z^2*b*c*d + (-2 : R)*z^2*b*c^2 + (-1 : R)*z^2*b*c^2*d + (-1 : R)*z^2*b*c^3 + (1 : R)*z^2*b^2*c^2 + (-1 : R)*z^2*a + (-1 : R)*z^2*a*d + (-3 : R)*z^2*a*c + (-2 : R)*z^2*a*c*d + (-2 : R)*z^2*a*c^2 + (3 : R)*z^2*a*b*c*d + (1 : R)*z^2*a*b*c^2 + (1 : R)*z^2*a^2*d^2 + (1 : R)*z^2*a^2*c*d + (1 : R)*z^3*a*b^2*c*d + (1 : R)*z^3*a^2*b*d^2 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (c)^1 * (d)^0)) + ((z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^2) - z^2 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (c)^2 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (c)^2 * (d)^0)) + ((0 : R) + ((z^3 * ((a)^2 * (b)^1 * (c)^0 * (d)^2) - z^2 * ((a)^0 * (b)^1 * (c)^3 * (d)^0)) + ((z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (c)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (c)^1 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((z^2 * ((a)^0 * (b)^2 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((z^3 * ((a)^1 * (b)^2 * (c)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (c)^2 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s0_row_1_10 (z a b c d : R) :
    schemeResidual 7 29 z a b c d 1 10 = (1 : R)*c^2 + (1 : R)*z*b*c^2 + (2 : R)*z*a*c*d + (1 : R)*z*a*c^2 + (-1 : R)*z^2*a + (-1 : R)*z^2*a*d + (-3 : R)*z^2*a*c + (-2 : R)*z^2*a*c*d + (-2 : R)*z^2*a*c^2 + (1 : R)*z^2*a*b*c*d + (1 : R)*z^2*a*b*c^2 + (1 : R)*z^2*a^2*d^2 + (1 : R)*z^2*a^2*c*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^2) - z^2 * ((a)^1 * (b)^0 * (c)^2 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (c)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (c)^0 * (d)^1)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s0_row_1_11 (z a b c d : R) :
    schemeResidual 7 29 z a b c d 1 11 = (1 : R)*c^2 + (1 : R)*z*b*c*d + (1 : R)*z*b*c^2 + (1 : R)*z*a*c*d + (1 : R)*z*a*c^2 + (-1 : R)*z^2*b*c + (-1 : R)*z^2*b*c*d + (-2 : R)*z^2*b*c^2 + (-1 : R)*z^2*b*c^2*d + (-1 : R)*z^2*b*c^3 + (1 : R)*z^2*b^2*c*d + (-1 : R)*z^2*a + (-1 : R)*z^2*a*d + (-2 : R)*z^2*a*c + (-1 : R)*z^2*a*c*d + (-1 : R)*z^2*a*c^2 + (1 : R)*z^2*a*b*d^2 + (2 : R)*z^2*a*b*c*d + (1 : R)*z^2*a*b*c^2 + (1 : R)*z^3*a*b^2*d^2 + (1 : R)*z^3*a*b^2*c*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0) - z^2 * ((a)^0 * (b)^1 * (c)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^0 * (b)^2 * (c)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^2) - z^2 * ((a)^1 * (b)^0 * (c)^2 * (d)^0)) + ((0 : R) + ((z^3 * ((a)^1 * (b)^2 * (c)^0 * (d)^2) - z^2 * ((a)^0 * (b)^1 * (c)^3 * (d)^0)) + ((z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (c)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^2 * (d)^0) - z^2 * ((a)^0 * (b)^1 * (c)^1 * (d)^1)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((z^3 * ((a)^1 * (b)^2 * (c)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (c)^2 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s0_row_1_13 (z a b c d : R) :
    schemeResidual 7 29 z a b c d 1 13 = (1 : R)*c + (-1 : R)*z*b*c*d + (-2 : R)*z*b*c^2 + (-2 : R)*z*b*c^2*d + (-1 : R)*z*a + (-3 : R)*z*a*c*d + (-1 : R)*z*a*c^2 + (-1 : R)*z*a*c^2*d + (1 : R)*z^2*a*b*d + (2 : R)*z^2*a*b*c + (3 : R)*z^2*a^2*d + (1 : R)*z^2*a^2*c + (2 : R)*z^3*a^2*b*d + (1 : R)*z^3*a^3*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^0)) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^0) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^0) - z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^0 * (d)^1)) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^1)) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((z^3 * ((a)^3 * (b)^0 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (c)^0 * (d)^1) - z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (c)^0 * (d)^1) - z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^1)) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s0_row_1_14 (z a b c d : R) :
    schemeResidual 7 29 z a b c d 1 14 = (1 : R)*c^2 + (1 : R)*z*b*c*d + (1 : R)*z*b*c^2 + (1 : R)*z*a*c*d + (2 : R)*z*a*c^2 + (-1 : R)*z^2*b*c + (-1 : R)*z^2*b*c*d + (-2 : R)*z^2*b*c^2 + (-2 : R)*z^2*b*c^2*d + (1 : R)*z^2*b^2*c*d + (-1 : R)*z^2*a + (-1 : R)*z^2*a*d + (-3 : R)*z^2*a*c + (-3 : R)*z^2*a*c*d + (-1 : R)*z^2*a*c^2 + (-1 : R)*z^2*a*c^2*d + (1 : R)*z^2*a*b*d^2 + (3 : R)*z^2*a*b*c*d + (1 : R)*z^2*a*b*c^2 + (1 : R)*z^2*a^2*c*d + (1 : R)*z^3*a*b^2*d^2 + (1 : R)*z^3*a*b^2*c*d + (1 : R)*z^3*a^2*b*d^2 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (c)^1 * (d)^0)) + ((z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((z^2 * ((a)^1 * (b)^1 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (c)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (c)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^2) - z^2 * ((a)^0 * (b)^1 * (c)^1 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (c)^0 * (d)^2) - z^2 * ((a)^0 * (b)^1 * (c)^2 * (d)^1)) + ((z^2 * ((a)^0 * (b)^2 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((z^3 * ((a)^1 * (b)^2 * (c)^0 * (d)^2) - z^2 * ((a)^0 * (b)^1 * (c)^2 * (d)^1)) + ((z^3 * ((a)^1 * (b)^2 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (c)^2 * (d)^1)) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s0_row_1_16 (z a b c d : R) :
    schemeResidual 7 29 z a b c d 1 16 = (1 : R)*c^2 + (2 : R)*z*b*c^2 + (2 : R)*z*a*c*d + (-1 : R)*z^2*b*c + (-1 : R)*z^2*b*c*d + (-2 : R)*z^2*b*c^2 + (-2 : R)*z^2*b*c^2*d + (1 : R)*z^2*b^2*c^2 + (-1 : R)*z^2*a + (-1 : R)*z^2*a*d + (-2 : R)*z^2*a*c + (-2 : R)*z^2*a*c*d + (3 : R)*z^2*a*b*c*d + (1 : R)*z^2*a^2*d^2 + (1 : R)*z^3*a*b^2*c*d + (1 : R)*z^3*a^2*b*d^2 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0) - z^2 * ((a)^0 * (b)^1 * (c)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^0 * (b)^2 * (c)^2 * (d)^0) - z^2 * ((a)^0 * (b)^1 * (c)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (c)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (c)^1 * (d)^1)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^2) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (c)^0 * (d)^2) - z^2 * ((a)^0 * (b)^1 * (c)^2 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (c)^1 * (d)^1)) + ((z^3 * ((a)^1 * (b)^2 * (c)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (c)^2 * (d)^1)) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s0_row_4_4 (z a b c d : R) :
    schemeResidual 7 29 z a b c d 4 4 = (1 : R)*c^2 + (1 : R)*z*b*c*d + (1 : R)*z*b*c^2 + (1 : R)*z*a*c*d + (2 : R)*z*a*c^2 + (-1 : R)*z^2*b^2*c*d^2 + (-1 : R)*z^2*b^2*c^2*d + (-1 : R)*z^2*a*b*d + (-1 : R)*z^2*a*b*c + (-1 : R)*z^2*a*b*c*d^2 + (-1 : R)*z^2*a^2 + (-1 : R)*z^2*a^2*d + (-2 : R)*z^2*a^2*c + (1 : R)*z^3*a*b^2*d^2 + (1 : R)*z^3*a*b^2*c*d + (1 : R)*z^3*a^2*b*d^2 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^2) - z^2 * ((a)^0 * (b)^2 * (c)^1 * (d)^1)) + ((z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (c)^2 * (d)^0)) + ((0 : R) + ((z^3 * ((a)^2 * (b)^1 * (c)^0 * (d)^2) - z^2 * ((a)^0 * (b)^2 * (c)^2 * (d)^1)) + ((z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1)) + ((z^2 * ((a)^0 * (b)^2 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^2)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1)) + ((z^3 * ((a)^1 * (b)^2 * (c)^0 * (d)^2) - z^2 * ((a)^0 * (b)^2 * (c)^1 * (d)^2)) + ((z^2 * ((a)^1 * (b)^1 * (c)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^1)) + ((z^3 * ((a)^1 * (b)^2 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^2)) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s0_row_4_6 (z a b c d : R) :
    schemeResidual 7 29 z a b c d 4 6 = (1 : R)*c^2 + (1 : R)*z*b*c^2 + (2 : R)*z*a*c*d + (1 : R)*z*a*c^2 + (-1 : R)*z^2*a*b*d + (-1 : R)*z^2*a*b*d^2 + (-1 : R)*z^2*a*b*c*d^2 + (-1 : R)*z^2*a^2 + (-1 : R)*z^2*a^2*d + (1 : R)*z^2*a^2*d^2 + (-2 : R)*z^2*a^2*c + (1 : R)*z^3*a^2*b*d^2 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^2) - z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^2)) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (c)^0 * (d)^2) - z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^2)) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s0_row_4_7 (z a b c d : R) :
    schemeResidual 7 29 z a b c d 4 7 = (1 : R)*c^2 + (1 : R)*z*a*c*d + (2 : R)*z*a*c^2 + (-1 : R)*z^2*a^2 + (-1 : R)*z^2*a^2*d + (-2 : R)*z^2*a^2*c := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s0_row_4_9 (z a b c d : R) :
    schemeResidual 7 29 z a b c d 4 9 = (1 : R)*c^2 + (2 : R)*z*b*c^2 + (2 : R)*z*a*c*d + (-1 : R)*z^2*b^2*c*d + (-1 : R)*z^2*b^2*c*d^2 + (1 : R)*z^2*b^2*c^2 + (-1 : R)*z^2*b^2*c^2*d + (-1 : R)*z^2*a*b*d + (-1 : R)*z^2*a*b*d^2 + (-1 : R)*z^2*a*b*c + (1 : R)*z^2*a*b*c*d + (-1 : R)*z^2*a*b*c^2 + (-1 : R)*z^2*a^2 + (-1 : R)*z^2*a^2*d + (1 : R)*z^2*a^2*d^2 + (-1 : R)*z^2*a^2*c + (1 : R)*z^3*a*b^2*c*d + (1 : R)*z^3*a^2*b*d^2 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^0 * (b)^2 * (c)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^2) - z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (c)^2 * (d)^0)) + ((0 : R) + ((z^3 * ((a)^2 * (b)^1 * (c)^0 * (d)^2) - z^2 * ((a)^0 * (b)^2 * (c)^2 * (d)^1)) + ((z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^2)) + ((0 : R) + ((z^2 * ((a)^0 * (b)^2 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1)) + ((z^3 * ((a)^1 * (b)^2 * (c)^1 * (d)^1) - z^2 * ((a)^0 * (b)^2 * (c)^1 * (d)^2)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s0_row_4_10 (z a b c d : R) :
    schemeResidual 7 29 z a b c d 4 10 = (1 : R)*c^2 + (1 : R)*z*b*c^2 + (1 : R)*z*a*c*d + (1 : R)*z*a*c^2 + (-1 : R)*z^2*a*b*c + (-1 : R)*z^2*a^2 + (-1 : R)*z^2*a^2*d + (-1 : R)*z^2*a^2*c := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (c)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s0_row_4_11 (z a b c d : R) :
    schemeResidual 7 29 z a b c d 4 11 = (1 : R)*c^2 + (1 : R)*z*b*c*d + (1 : R)*z*b*c^2 + (1 : R)*z*a*c*d + (1 : R)*z*a*c^2 + (-1 : R)*z^2*b^2*c*d^2 + (-1 : R)*z^2*b^2*c^2*d + (-1 : R)*z^2*a*b*d + (-1 : R)*z^2*a*b*c + (-1 : R)*z^2*a^2 + (-1 : R)*z^2*a^2*d + (-1 : R)*z^2*a^2*c + (1 : R)*z^3*a*b^2*d^2 + (1 : R)*z^3*a*b^2*c*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^0 * (b)^2 * (c)^1 * (d)^1) - z^2 * ((a)^0 * (b)^2 * (c)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (c)^1 * (d)^1) - z^2 * ((a)^2 * (b)^0 * (c)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^2) - z^2 * ((a)^1 * (b)^1 * (c)^2 * (d)^0)) + ((0 : R) + ((z^3 * ((a)^1 * (b)^2 * (c)^0 * (d)^2) - z^2 * ((a)^0 * (b)^2 * (c)^2 * (d)^1)) + ((z^1 * ((a)^1 * (b)^0 * (c)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (c)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (c)^2 * (d)^0) - z^2 * ((a)^1 * (b)^1 * (c)^0 * (d)^2)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (c)^1 * (d)^1)) + ((z^3 * ((a)^1 * (b)^2 * (c)^1 * (d)^1) - z^2 * ((a)^0 * (b)^2 * (c)^1 * (d)^2)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_cert_c (z a b c d : R) (hz : IsUnit z)
    (_hunit : ∀ k : ℤ, k ≠ 0 → IsUnit (k : R))
    (h : ∀ i k : Fin 29, schemeResidual 7 29 z a b c d i k = 0) :
    c-z*a = 0 := by
  have hr6 := h 1 1
  rw [scheme7_s0_row_1_1] at hr6
  have hr7 := h 1 2
  rw [scheme7_s0_row_1_2] at hr7
  have hr8 := h 1 3
  rw [scheme7_s0_row_1_3] at hr8
  have hr10 := h 1 5
  rw [scheme7_s0_row_1_5] at hr10
  have hr12 := h 1 7
  rw [scheme7_s0_row_1_7] at hr12
  have hr13 := h 1 8
  rw [scheme7_s0_row_1_8] at hr13
  have hr14 := h 1 9
  rw [scheme7_s0_row_1_9] at hr14
  have hr15 := h 1 10
  rw [scheme7_s0_row_1_10] at hr15
  have hr16 := h 1 11
  rw [scheme7_s0_row_1_11] at hr16
  have hr18 := h 1 13
  rw [scheme7_s0_row_1_13] at hr18
  have hr19 := h 1 14
  rw [scheme7_s0_row_1_14] at hr19
  have hr21 := h 1 16
  rw [scheme7_s0_row_1_16] at hr21
  have hr37 := h 4 4
  rw [scheme7_s0_row_4_4] at hr37
  have hr39 := h 4 6
  rw [scheme7_s0_row_4_6] at hr39
  have hr40 := h 4 7
  rw [scheme7_s0_row_4_7] at hr40
  have hr42 := h 4 9
  rw [scheme7_s0_row_4_9] at hr42
  have hr43 := h 4 10
  rw [scheme7_s0_row_4_10] at hr43
  have hr44 := h 4 11
  rw [scheme7_s0_row_4_11] at hr44
  have he : ((-1 : R)*z^0) * (c-z*a) = 0 := by
    linear_combination
      ((1 : R)) * hr6 +
      ((-4 : R)) * hr7 +
      ((-9 : R)) * hr8 +
      ((-2 : R)) * hr10 +
      ((3 : R)) * hr12 +
      ((8 : R)) * hr13 +
      ((3 : R)) * hr14 +
      ((-3 : R)) * hr15 +
      ((-3 : R)) * hr16 +
      ((5 : R)) * hr18 +
      ((-3 : R)) * hr19 +
      ((3 : R)) * hr21 +
      ((-3 : R)) * hr37 +
      ((3 : R)) * hr39 +
      ((-1 : R)) * hr40 +
      ((-6 : R)) * hr42 +
      ((-2 : R)) * hr43 +
      ((9 : R)) * hr44
  have hn : IsUnit (-1 : R) := isUnit_one.neg
  exact scheme_unit_cancel (hn.mul (hz.pow 0)) he

set_option maxHeartbeats 8000000 in
private theorem scheme7_s1_row_1_6 (z a b d : R) :
    schemeResidual 7 29 z a b (z*a) d 1 6 = (-1 : R)*z^2*a + (-1 : R)*z^2*a*d + (1 : R)*z^2*a^2 + (2 : R)*z^2*a^2*d + (1 : R)*z^2*a^2*d^2 + (-1 : R)*z^3*a*b + (-1 : R)*z^3*a*b*d + (-3 : R)*z^3*a^2 + (-2 : R)*z^3*a^2*d + (2 : R)*z^3*a^2*b + (3 : R)*z^3*a^2*b*d + (1 : R)*z^3*a^2*b*d^2 + (1 : R)*z^3*a^3 + (1 : R)*z^3*a^3*d + (-2 : R)*z^4*a^2*b + (-1 : R)*z^4*a^2*b*d + (1 : R)*z^4*a^2*b^2 + (1 : R)*z^4*a^2*b^2*d + (-2 : R)*z^4*a^3 + (-1 : R)*z^4*a^3*d + (1 : R)*z^4*a^3*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0)) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^2) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^1)) + ((z^2 * ((a)^0 * (b)^2 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^2) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^1)) + ((z^3 * ((a)^1 * (b)^2 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^1)) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s1_row_1_7 (z a b d : R) :
    schemeResidual 7 29 z a b (z*a) d 1 7 = (-1 : R)*z^2*a + (-1 : R)*z^2*a*d + (1 : R)*z^2*a*b*d + (1 : R)*z^2*a*b*d^2 + (1 : R)*z^2*a^2 + (1 : R)*z^2*a^2*d + (-3 : R)*z^3*a^2 + (-2 : R)*z^3*a^2*d + (2 : R)*z^3*a^2*b*d + (1 : R)*z^3*a^2*b*d^2 + (2 : R)*z^3*a^3 + (1 : R)*z^3*a^3*d + (-2 : R)*z^4*a^3 + (-1 : R)*z^4*a^3*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^2) - z^2 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((0 : R) + ((z^3 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^2) - z^2 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^1)) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s1_row_1_9 (z a b d : R) :
    schemeResidual 7 29 z a b (z*a) d 1 9 = (-1 : R)*z^2*a + (-1 : R)*z^2*a*d + (1 : R)*z^2*a^2 + (2 : R)*z^2*a^2*d + (1 : R)*z^2*a^2*d^2 + (-1 : R)*z^3*a*b + (-1 : R)*z^3*a*b*d + (-3 : R)*z^3*a^2 + (-2 : R)*z^3*a^2*d + (2 : R)*z^3*a^2*b + (3 : R)*z^3*a^2*b*d + (1 : R)*z^3*a^2*b*d^2 + (1 : R)*z^3*a^3 + (1 : R)*z^3*a^3*d + (-2 : R)*z^4*a^2*b + (-1 : R)*z^4*a^2*b*d + (1 : R)*z^4*a^2*b^2 + (1 : R)*z^4*a^2*b^2*d + (-2 : R)*z^4*a^3 + (1 : R)*z^4*a^3*b + (-1 : R)*z^5*a^3*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0)) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^2) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0)) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0)) + ((0 : R) + ((z^3 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^2) - z^2 * ((a)^0 * (b)^1 * (z*a)^3 * (d)^0)) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((z^2 * ((a)^0 * (b)^2 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((z^3 * ((a)^1 * (b)^2 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s1_row_1_10 (z a b d : R) :
    schemeResidual 7 29 z a b (z*a) d 1 10 = (-1 : R)*z^2*a + (-1 : R)*z^2*a*d + (1 : R)*z^2*a^2 + (2 : R)*z^2*a^2*d + (1 : R)*z^2*a^2*d^2 + (-3 : R)*z^3*a^2 + (-2 : R)*z^3*a^2*d + (1 : R)*z^3*a^2*b + (1 : R)*z^3*a^2*b*d + (1 : R)*z^3*a^3 + (1 : R)*z^3*a^3*d + (-2 : R)*z^4*a^3 + (1 : R)*z^4*a^3*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^2) - z^2 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s1_row_1_11 (z a b d : R) :
    schemeResidual 7 29 z a b (z*a) d 1 11 = (-1 : R)*z^2*a + (-1 : R)*z^2*a*d + (1 : R)*z^2*a*b*d + (1 : R)*z^2*a*b*d^2 + (1 : R)*z^2*a^2 + (1 : R)*z^2*a^2*d + (-1 : R)*z^3*a*b + (-1 : R)*z^3*a*b*d + (1 : R)*z^3*a*b^2*d + (1 : R)*z^3*a*b^2*d^2 + (-2 : R)*z^3*a^2 + (-1 : R)*z^3*a^2*d + (1 : R)*z^3*a^2*b + (2 : R)*z^3*a^2*b*d + (1 : R)*z^3*a^3 + (-2 : R)*z^4*a^2*b + (-1 : R)*z^4*a^2*b*d + (1 : R)*z^4*a^2*b^2*d + (-1 : R)*z^4*a^3 + (1 : R)*z^4*a^3*b + (-1 : R)*z^5*a^3*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^0 * (b)^2 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^2) - z^2 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0)) + ((0 : R) + ((z^3 * ((a)^1 * (b)^2 * (z*a)^0 * (d)^2) - z^2 * ((a)^0 * (b)^1 * (z*a)^3 * (d)^0)) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^1)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((z^3 * ((a)^1 * (b)^2 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s1_row_1_14 (z a b d : R) :
    schemeResidual 7 29 z a b (z*a) d 1 14 = (-1 : R)*z^2*a + (-1 : R)*z^2*a*d + (1 : R)*z^2*a*b*d + (1 : R)*z^2*a*b*d^2 + (1 : R)*z^2*a^2 + (1 : R)*z^2*a^2*d + (-1 : R)*z^3*a*b + (-1 : R)*z^3*a*b*d + (1 : R)*z^3*a*b^2*d + (1 : R)*z^3*a*b^2*d^2 + (-3 : R)*z^3*a^2 + (-3 : R)*z^3*a^2*d + (1 : R)*z^3*a^2*b + (3 : R)*z^3*a^2*b*d + (1 : R)*z^3*a^2*b*d^2 + (2 : R)*z^3*a^3 + (1 : R)*z^3*a^3*d + (-2 : R)*z^4*a^2*b + (-2 : R)*z^4*a^2*b*d + (1 : R)*z^4*a^2*b^2*d + (-1 : R)*z^4*a^3 + (-1 : R)*z^4*a^3*d + (1 : R)*z^4*a^3*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0)) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0)) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^2) - z^2 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^2) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^1)) + ((z^2 * ((a)^0 * (b)^2 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((z^3 * ((a)^1 * (b)^2 * (z*a)^0 * (d)^2) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^1)) + ((z^3 * ((a)^1 * (b)^2 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^1)) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s1_row_1_15 (z a b d : R) :
    schemeResidual 7 29 z a b (z*a) d 1 15 = (-1 : R)*z^2*a + (-1 : R)*z^2*a*d + (1 : R)*z^2*a^2 + (2 : R)*z^2*a^2*d + (1 : R)*z^2*a^2*d^2 + (-3 : R)*z^3*a^2 + (-3 : R)*z^3*a^2*d + (1 : R)*z^3*a^2*b + (2 : R)*z^3*a^2*b*d + (1 : R)*z^3*a^2*b*d^2 + (1 : R)*z^3*a^3 + (1 : R)*z^3*a^3*d + (-1 : R)*z^4*a^3 + (-1 : R)*z^4*a^3*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^2) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((0 : R) + ((z^3 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^2) - z^2 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^1)) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s1_row_1_16 (z a b d : R) :
    schemeResidual 7 29 z a b (z*a) d 1 16 = (-1 : R)*z^2*a + (-1 : R)*z^2*a*d + (1 : R)*z^2*a^2 + (2 : R)*z^2*a^2*d + (1 : R)*z^2*a^2*d^2 + (-1 : R)*z^3*a*b + (-1 : R)*z^3*a*b*d + (-2 : R)*z^3*a^2 + (-2 : R)*z^3*a^2*d + (2 : R)*z^3*a^2*b + (3 : R)*z^3*a^2*b*d + (1 : R)*z^3*a^2*b*d^2 + (-2 : R)*z^4*a^2*b + (-2 : R)*z^4*a^2*b*d + (1 : R)*z^4*a^2*b^2 + (1 : R)*z^4*a^2*b^2*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0)) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^0 * (b)^2 * (z*a)^2 * (d)^0) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^1)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^2) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^2) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((z^3 * ((a)^1 * (b)^2 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^1)) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s1_row_1_18 (z a b d : R) :
    schemeResidual 7 29 z a b (z*a) d 1 18 = (-1 : R)*z^2*a + (-1 : R)*z^2*a*d + (1 : R)*z^2*a*b*d + (1 : R)*z^2*a*b*d^2 + (1 : R)*z^2*a^2 + (1 : R)*z^2*a^2*d + (-1 : R)*z^3*a*b + (-1 : R)*z^3*a*b*d + (1 : R)*z^3*a*b^2*d + (1 : R)*z^3*a*b^2*d^2 + (-2 : R)*z^3*a^2 + (-2 : R)*z^3*a^2*d + (1 : R)*z^3*a^2*b + (2 : R)*z^3*a^2*b*d + (1 : R)*z^3*a^2*b*d^2 + (1 : R)*z^3*a^3 + (1 : R)*z^3*a^3*d + (-1 : R)*z^4*a^2*b + (-1 : R)*z^4*a^2*b*d + (-1 : R)*z^4*a^3 + (-1 : R)*z^4*a^3*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0)) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0)) + ((z^2 * ((a)^0 * (b)^2 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^2) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^2) - z^2 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^1)) + ((z^3 * ((a)^1 * (b)^2 * (z*a)^0 * (d)^2) - z^2 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^1)) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s1_row_1_22 (z a b d : R) :
    schemeResidual 7 29 z a b (z*a) d 1 22 = (-1 : R)*z^2*a + (1 : R)*z^2*a^2 + (1 : R)*z^2*a^2*d + (-4 : R)*z^3*a^2 + (1 : R)*z^3*a^2*b + (1 : R)*z^3*a^2*b*d + (2 : R)*z^3*a^3 + (1 : R)*z^3*a^3*d + (-3 : R)*z^4*a^3 + (1 : R)*z^4*a^3*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s1_row_4_1 (z a b d : R) :
    schemeResidual 7 29 z a b (z*a) d 4 1 = (1 : R)*z*a + (1 : R)*z*a*d + (-1 : R)*z*a*b*d + (-1 : R)*z*a*b*d^2 + (-1 : R)*z*a^2 + (-1 : R)*z*a^2*d + (1 : R)*z^2*a*b + (1 : R)*z^2*a*b*d + (-1 : R)*z^2*a*b^2*d + (-1 : R)*z^2*a*b^2*d^2 + (3 : R)*z^2*a^2 + (3 : R)*z^2*a^2*d + (-1 : R)*z^2*a^2*b + (-3 : R)*z^2*a^2*b*d + (-1 : R)*z^2*a^2*b*d^2 + (-2 : R)*z^2*a^3 + (-1 : R)*z^2*a^3*d + (2 : R)*z^3*a^2*b + (2 : R)*z^3*a^2*b*d + (-1 : R)*z^3*a^2*b^2*d + (1 : R)*z^3*a^3 + (1 : R)*z^3*a^3*d + (-1 : R)*z^3*a^3*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^0 * (b)^2 * (z*a)^1 * (d)^1)) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^2 * (d)^0)) + ((0 : R) + ((z^3 * ((a)^3 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^0 * (b)^2 * (z*a)^2 * (d)^1)) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^2)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^0 * (b)^2 * (z*a)^1 * (d)^2)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^2)) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s1_row_4_2 (z a b d : R) :
    schemeResidual 7 29 z a b (z*a) d 4 2 = (1 : R)*z*a + (-1 : R)*z*a^2 + (-1 : R)*z*a^2*d + (4 : R)*z^2*a^2 + (-1 : R)*z^2*a^2*b + (-1 : R)*z^2*a^2*b*d + (-2 : R)*z^2*a^3 + (-1 : R)*z^2*a^3*d + (3 : R)*z^3*a^3 + (-1 : R)*z^3*a^3*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s1_row_4_3 (z a b d : R) :
    schemeResidual 7 29 z a b (z*a) d 4 3 = (1 : R)*z*a + (1 : R)*z*a*d + (-1 : R)*z*a*b*d + (-1 : R)*z*a*b*d^2 + (-1 : R)*z*a^2 + (-1 : R)*z*a^2*d + (1 : R)*z^2*a*b + (1 : R)*z^2*a*b*d + (-1 : R)*z^2*a*b^2*d + (-1 : R)*z^2*a*b^2*d^2 + (3 : R)*z^2*a^2 + (2 : R)*z^2*a^2*d + (-1 : R)*z^2*a^2*b + (-3 : R)*z^2*a^2*b*d + (-1 : R)*z^2*a^2*b*d^2 + (-2 : R)*z^2*a^3 + (-1 : R)*z^2*a^3*d + (3 : R)*z^3*a^2*b + (2 : R)*z^3*a^2*b*d + (-1 : R)*z^3*a^2*b^2*d + (1 : R)*z^3*a^3 + (-1 : R)*z^3*a^3*b + (1 : R)*z^4*a^3*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^0 * (b)^2 * (z*a)^1 * (d)^1)) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^2 * (d)^0)) + ((0 : R) + ((z^3 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^0 * (b)^2 * (z*a)^2 * (d)^1)) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^2)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^0 * (b)^2 * (z*a)^1 * (d)^2)) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^2)) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s1_row_4_6 (z a b d : R) :
    schemeResidual 7 29 z a b (z*a) d 4 6 = (-1 : R)*z^2*a*b*d + (-1 : R)*z^2*a*b*d^2 + (1 : R)*z^2*a^2*d + (1 : R)*z^2*a^2*d^2 + (1 : R)*z^3*a^2*b + (-1 : R)*z^3*a^3 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^2) - z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^2)) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1) - z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^2) - z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^2)) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s1_row_4_8 (z a b d : R) :
    schemeResidual 7 29 z a b (z*a) d 4 8 = (1 : R)*z*a + (1 : R)*z*a*d + (-1 : R)*z*a*b*d + (-1 : R)*z*a*b*d^2 + (-1 : R)*z*a^2 + (-1 : R)*z*a^2*d + (1 : R)*z^2*a*b + (1 : R)*z^2*a*b*d + (-1 : R)*z^2*a*b^2*d + (-1 : R)*z^2*a*b^2*d^2 + (2 : R)*z^2*a^2 + (1 : R)*z^2*a^2*d + (-1 : R)*z^2*a^2*b + (-2 : R)*z^2*a^2*b*d + (-1 : R)*z^2*a^3 + (2 : R)*z^3*a^2*b + (1 : R)*z^3*a^2*b*d + (-1 : R)*z^3*a^2*b^2*d + (1 : R)*z^3*a^3 + (-1 : R)*z^3*a^3*b + (1 : R)*z^4*a^3*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^0 * (b)^2 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^2 * (d)^0)) + ((0 : R) + ((z^3 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^0 * (b)^2 * (z*a)^2 * (d)^1)) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^2)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^0 * (b)^2 * (z*a)^1 * (d)^2)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s1_row_4_24 (z a b d : R) :
    schemeResidual 7 29 z a b (z*a) d 4 24 = (-1 : R)*z^2*a*b*d + (1 : R)*z^2*a^2*d + (1 : R)*z^3*a^2*b + (-2 : R)*z^3*a^2*b*d + (-1 : R)*z^3*a^3 + (1 : R)*z^3*a^3*d + (1 : R)*z^4*a^3*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^1) - z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^2 * (d)^0) - z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s1_row_6_1 (z a b d : R) :
    schemeResidual 7 29 z a b (z*a) d 6 1 = (1 : R)*z*a + (1 : R)*z*a*d + (-1 : R)*z*a^2 + (-2 : R)*z*a^2*d + (-1 : R)*z*a^2*d^2 + (1 : R)*z^2*a*b + (1 : R)*z^2*a*b*d + (3 : R)*z^2*a^2 + (2 : R)*z^2*a^2*d + (-2 : R)*z^2*a^2*b + (-3 : R)*z^2*a^2*b*d + (-1 : R)*z^2*a^2*b*d^2 + (-1 : R)*z^2*a^3 + (-1 : R)*z^2*a^3*d + (2 : R)*z^3*a^2*b + (1 : R)*z^3*a^2*b*d + (-1 : R)*z^3*a^2*b^2 + (-1 : R)*z^3*a^2*b^2*d + (2 : R)*z^3*a^3 + (-1 : R)*z^3*a^3*b + (1 : R)*z^4*a^3*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0)) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^0 * (b)^2 * (z*a)^2 * (d)^0)) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^2 * (d)^0)) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^2)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^0 * (b)^2 * (z*a)^2 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^2)) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s1_row_6_3 (z a b d : R) :
    schemeResidual 7 29 z a b (z*a) d 6 3 = (1 : R)*z*a + (-1 : R)*z*a^2 + (-1 : R)*z*a^2*d + (1 : R)*z^2*a*b + (3 : R)*z^2*a^2 + (-2 : R)*z^2*a^2*b + (-2 : R)*z^2*a^2*b*d + (-1 : R)*z^2*a^3 + (3 : R)*z^3*a^2*b + (-1 : R)*z^3*a^2*b^2 + (-1 : R)*z^3*a^2*b^2*d + (1 : R)*z^3*a^3 + (-1 : R)*z^3*a^3*b + (1 : R)*z^4*a^3*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^0 * (b)^2 * (z*a)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^0 * (b)^2 * (z*a)^2 * (d)^1)) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s1_row_6_5 (z a b d : R) :
    schemeResidual 7 29 z a b (z*a) d 6 5 = (1 : R)*z*a + (1 : R)*z*a*d + (-1 : R)*z*a^2 + (-2 : R)*z*a^2*d + (-1 : R)*z*a^2*d^2 + (1 : R)*z^2*a*b + (1 : R)*z^2*a*b*d + (3 : R)*z^2*a^2 + (2 : R)*z^2*a^2*d + (-2 : R)*z^2*a^2*b + (-3 : R)*z^2*a^2*b*d + (-1 : R)*z^2*a^2*b*d^2 + (-1 : R)*z^2*a^3 + (-1 : R)*z^2*a^3*d + (2 : R)*z^3*a^2*b + (1 : R)*z^3*a^2*b*d + (-1 : R)*z^3*a^2*b^2 + (-1 : R)*z^3*a^2*b^2*d + (2 : R)*z^3*a^3 + (1 : R)*z^3*a^3*d + (-1 : R)*z^3*a^3*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0)) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^0 * (b)^2 * (z*a)^2 * (d)^0)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^2 * (d)^0)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^2)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((z^3 * ((a)^3 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^0 * (b)^2 * (z*a)^2 * (d)^1)) + ((z^3 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^2)) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s1_row_6_8 (z a b d : R) :
    schemeResidual 7 29 z a b (z*a) d 6 8 = (1 : R)*z*a + (1 : R)*z*a*d + (-1 : R)*z*a^2 + (-2 : R)*z*a^2*d + (-1 : R)*z*a^2*d^2 + (3 : R)*z^2*a^2 + (2 : R)*z^2*a^2*d + (-1 : R)*z^2*a^2*b + (-1 : R)*z^2*a^2*b*d + (-1 : R)*z^2*a^3 + (-1 : R)*z^2*a^3*d + (2 : R)*z^3*a^3 + (-1 : R)*z^3*a^3*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0)) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^1 * (z*a)^2 * (d)^0)) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^2)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s1_row_6_12 (z a b d : R) :
    schemeResidual 7 29 z a b (z*a) d 6 12 = (-1 : R)*z^3*a^2 + (-1 : R)*z^3*a^2*d + (1 : R)*z^3*a^2*b*d + (1 : R)*z^3*a^2*b*d^2 + (1 : R)*z^3*a^3 + (1 : R)*z^3*a^3*d + (-1 : R)*z^4*a^2*b + (-1 : R)*z^4*a^2*b*d + (1 : R)*z^4*a^2*b^2*d + (-1 : R)*z^4*a^3 + (1 : R)*z^4*a^3*b + (-1 : R)*z^5*a^3*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^3 * (d)^0) - z^3 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^2 * (d)^1) - z^3 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^2 * (d)^1) - z^3 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^2) - z^3 * ((a)^1 * (b)^1 * (z*a)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^3 * (d)^0) - z^3 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^0 * (b)^2 * (z*a)^2 * (d)^1) - z^3 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s1_row_12_1 (z a b d : R) :
    schemeResidual 7 29 z a b (z*a) d 12 1 = (1 : R)*z*a + (1 : R)*z*a*d + (-1 : R)*z*a*b^2*d^2 + (-1 : R)*z*a*b^2*d^3 + (-2 : R)*z*a^2*b*d + (-2 : R)*z*a^2*b*d^2 + (-1 : R)*z*a^3 + (-1 : R)*z*a^3*d + (1 : R)*z^2*a*b + (1 : R)*z^2*a*b*d + (-1 : R)*z^2*a*b^3*d^2 + (2 : R)*z^2*a^2 + (2 : R)*z^2*a^2*d + (-2 : R)*z^2*a^2*b^2*d + (-1 : R)*z^2*a^3*b + (1 : R)*z^3*a^2*b + (1 : R)*z^3*a^2*b*d + (1 : R)*z^3*a^3 + (1 : R)*z^3*a^3*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^3 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^1)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^2 * (z*a)^0 * (d)^2)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^2 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^2 * (z*a)^1 * (d)^1)) + ((0 : R) + ((z^3 * ((a)^3 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^0 * (b)^3 * (z*a)^1 * (d)^2)) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^3 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^2)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^2)) + ((z^3 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^2 * (z*a)^0 * (d)^3)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s1_row_12_3 (z a b d : R) :
    schemeResidual 7 29 z a b (z*a) d 12 3 = (1 : R)*z*a + (1 : R)*z*a*d + (-1 : R)*z*a*b^2*d^2 + (-1 : R)*z*a*b^2*d^3 + (-2 : R)*z*a^2*b*d + (-2 : R)*z*a^2*b*d^2 + (-1 : R)*z*a^3 + (-1 : R)*z*a^3*d + (1 : R)*z^2*a*b + (1 : R)*z^2*a*b*d + (-1 : R)*z^2*a*b^3*d^2 + (2 : R)*z^2*a^2 + (2 : R)*z^2*a^2*d + (-2 : R)*z^2*a^2*b^2*d + (-1 : R)*z^2*a^3*b + (2 : R)*z^3*a^2*b + (2 : R)*z^3*a^2*b*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((a)^0 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^3 * (b)^0 * (z*a)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((a)^0 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^1)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^2 * (z*a)^0 * (d)^2)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^1 * (z*a)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^1 * (b)^2 * (z*a)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^2 * (z*a)^1 * (d)^1)) + ((0 : R) + ((z^3 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^0 * (b)^3 * (z*a)^1 * (d)^2)) + ((z^1 * ((a)^1 * (b)^0 * (z*a)^1 * (d)^0) - z^1 * ((a)^3 * (b)^0 * (z*a)^0 * (d)^1)) + ((z^2 * ((a)^1 * (b)^1 * (z*a)^1 * (d)^0) - z^1 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^2)) + ((0 : R) + ((z^2 * ((a)^2 * (b)^0 * (z*a)^0 * (d)^1) - z^1 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^2)) + ((z^3 * ((a)^2 * (b)^1 * (z*a)^0 * (d)^1) - z^1 * ((a)^1 * (b)^2 * (z*a)^0 * (d)^3)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_cert_a (z a b d : R) (hz : IsUnit z)
    (_hunit : ∀ k : ℤ, k ≠ 0 → IsUnit (k : R))
    (h : ∀ i k : Fin 29, schemeResidual 7 29 z a b (z*a) d i k = 0) :
    a^2-a = 0 := by
  have hr6 := h 1 6
  rw [scheme7_s1_row_1_6] at hr6
  have hr7 := h 1 7
  rw [scheme7_s1_row_1_7] at hr7
  have hr8 := h 1 9
  rw [scheme7_s1_row_1_9] at hr8
  have hr9 := h 1 10
  rw [scheme7_s1_row_1_10] at hr9
  have hr10 := h 1 11
  rw [scheme7_s1_row_1_11] at hr10
  have hr12 := h 1 14
  rw [scheme7_s1_row_1_14] at hr12
  have hr13 := h 1 15
  rw [scheme7_s1_row_1_15] at hr13
  have hr14 := h 1 16
  rw [scheme7_s1_row_1_16] at hr14
  have hr16 := h 1 18
  rw [scheme7_s1_row_1_18] at hr16
  have hr19 := h 1 22
  rw [scheme7_s1_row_1_22] at hr19
  have hr26 := h 4 1
  rw [scheme7_s1_row_4_1] at hr26
  have hr27 := h 4 2
  rw [scheme7_s1_row_4_2] at hr27
  have hr28 := h 4 3
  rw [scheme7_s1_row_4_3] at hr28
  have hr30 := h 4 6
  rw [scheme7_s1_row_4_6] at hr30
  have hr31 := h 4 8
  rw [scheme7_s1_row_4_8] at hr31
  have hr41 := h 4 24
  rw [scheme7_s1_row_4_24] at hr41
  have hr46 := h 6 1
  rw [scheme7_s1_row_6_1] at hr46
  have hr48 := h 6 3
  rw [scheme7_s1_row_6_3] at hr48
  have hr50 := h 6 5
  rw [scheme7_s1_row_6_5] at hr50
  have hr52 := h 6 8
  rw [scheme7_s1_row_6_8] at hr52
  have hr53 := h 6 12
  rw [scheme7_s1_row_6_12] at hr53
  have hr64 := h 12 1
  rw [scheme7_s1_row_12_1] at hr64
  have hr66 := h 12 3
  rw [scheme7_s1_row_12_3] at hr66
  have he : ((-1 : R)*z^2) * (a^2-a) = 0 := by
    linear_combination
      ((-5 : R)) * hr6 +
      ((7 : R)) * hr7 +
      ((7 : R)) * hr8 +
      ((-3 : R)) * hr9 +
      ((-2 : R)) * hr10 +
      ((7 : R)) * hr12 +
      ((-4 : R)) * hr13 +
      ((-2 : R)) * hr14 +
      ((-5 : R)) * hr16 +
      ((-1 : R)) * hr19 +
      ((1 : R)) * hr26 +
      ((6 : R)) * hr27 +
      ((-7 : R)) * hr28 +
      ((7 : R)) * hr30 +
      ((6 : R)) * hr31 +
      ((6 : R)) * hr41 +
      ((3 : R)) * hr46 +
      ((-6 : R)) * hr48 +
      ((3 : R)) * hr50 +
      ((-6 : R)) * hr52 +
      ((-5 : R)) * hr53 +
      ((-8 : R)) * hr64 +
      ((8 : R)) * hr66
  have hn : IsUnit (-1 : R) := isUnit_one.neg
  exact scheme_unit_cancel (hn.mul (hz.pow 2)) he

set_option maxHeartbeats 8000000 in
private theorem scheme7_s2_row_0_4 (z b d : R) :
    schemeResidual 7 29 z 1 b z d 0 4 = (1 : R)*z^2*d + (1 : R)*z^2*b*d + (1 : R)*z^2*b*d^2 + (-3 : R)*z^3 + (1 : R)*z^3*d + (1 : R)*z^3*b + (3 : R)*z^3*b*d + (1 : R)*z^3*b*d^2 + (1 : R)*z^3*b^2*d + (1 : R)*z^3*b^2*d^2 + (-7 : R)*z^4 + (1 : R)*z^4*b + (1 : R)*z^4*b^2*d + (-3 : R)*z^5 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((1)^0 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^0 * (b)^0 * (z)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^0 * (d)^2) - z^2 * ((1)^0 * (b)^0 * (z)^2 * (d)^0)) + ((z^1 * ((1)^1 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^0 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^0 * (z)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^0 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^0 * (z)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((1)^2 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^0 * (z)^2 * (d)^0)) + ((0 : R) + ((z^3 * ((1)^2 * (b)^1 * (z)^0 * (d)^2) - z^2 * ((1)^0 * (b)^0 * (z)^3 * (d)^0)) + ((z^1 * ((1)^0 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^0 * (b)^0 * (z)^1 * (d)^0)) + ((z^2 * ((1)^0 * (b)^2 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^0 * (z)^2 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^0 * (z)^2 * (d)^0)) + ((z^3 * ((1)^1 * (b)^2 * (z)^0 * (d)^2) - z^2 * ((1)^0 * (b)^0 * (z)^3 * (d)^0)) + ((z^2 * ((1)^1 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^0 * (b)^0 * (z)^2 * (d)^0)) + ((z^3 * ((1)^1 * (b)^2 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^0 * (z)^3 * (d)^0)) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s2_row_0_6 (z b d : R) :
    schemeResidual 7 29 z 1 b z d 0 6 = (2 : R)*z^2*d + (1 : R)*z^2*d^2 + (-4 : R)*z^3 + (1 : R)*z^3*d + (2 : R)*z^3*b + (3 : R)*z^3*b*d + (1 : R)*z^3*b*d^2 + (-7 : R)*z^4 + (1 : R)*z^4*b + (1 : R)*z^4*b^2 + (1 : R)*z^4*b^2*d + (-2 : R)*z^5 := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((1)^0 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^0 * (b)^0 * (z)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^0 * (z)^1 * (d)^0)) + ((z^1 * ((1)^0 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^0 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^2 * (b)^0 * (z)^0 * (d)^2) - z^2 * ((1)^0 * (b)^0 * (z)^2 * (d)^0)) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^0 * (z)^2 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^0 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^2 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^0 * (z)^2 * (d)^0)) + ((z^2 * ((1)^1 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^0 * (b)^0 * (z)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^0 * (b)^0 * (z)^1 * (d)^0)) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^0 * (z)^2 * (d)^0)) + ((z^2 * ((1)^0 * (b)^2 * (z)^2 * (d)^0) - z^2 * ((1)^0 * (b)^0 * (z)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^0 * (z)^2 * (d)^0)) + ((z^3 * ((1)^2 * (b)^1 * (z)^0 * (d)^2) - z^2 * ((1)^0 * (b)^0 * (z)^3 * (d)^0)) + ((z^3 * ((1)^1 * (b)^2 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^0 * (z)^3 * (d)^0)) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s2_row_1_4 (z b d : R) :
    schemeResidual 7 29 z 1 b z d 1 4 = (1 : R)*z^2*b*d + (1 : R)*z^2*b*d^2 + (-1 : R)*z^3 + (-1 : R)*z^3*d + (2 : R)*z^3*b*d + (1 : R)*z^3*b*d^2 + (1 : R)*z^3*b^2*d + (1 : R)*z^3*b^2*d^2 + (-1 : R)*z^4 + (-2 : R)*z^4*b + (-2 : R)*z^4*b*d + (1 : R)*z^4*b^2*d + (-1 : R)*z^5*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((1)^0 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^0 * (d)^2) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^0)) + ((z^1 * ((1)^1 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((1)^2 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^2 * (d)^0)) + ((0 : R) + ((z^3 * ((1)^2 * (b)^1 * (z)^0 * (d)^2) - z^2 * ((1)^0 * (b)^1 * (z)^3 * (d)^0)) + ((z^1 * ((1)^0 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^1)) + ((z^2 * ((1)^0 * (b)^2 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^1 * (d)^1)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^1)) + ((z^3 * ((1)^1 * (b)^2 * (z)^0 * (d)^2) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^1)) + ((z^2 * ((1)^1 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^1)) + ((z^3 * ((1)^1 * (b)^2 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^1)) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s2_row_1_6 (z b d : R) :
    schemeResidual 7 29 z 1 b z d 1 6 = (1 : R)*z^2*d + (1 : R)*z^2*d^2 + (-2 : R)*z^3 + (-1 : R)*z^3*d + (1 : R)*z^3*b + (2 : R)*z^3*b*d + (1 : R)*z^3*b*d^2 + (-2 : R)*z^4 + (-1 : R)*z^4*d + (-1 : R)*z^4*b + (-1 : R)*z^4*b*d + (1 : R)*z^4*b^2 + (1 : R)*z^4*b^2*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((1)^0 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^1 * (d)^0)) + ((z^1 * ((1)^0 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^2 * (b)^0 * (z)^0 * (d)^2) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^0)) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^2 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^2 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^0)) + ((z^2 * ((1)^1 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^1)) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^1 * (d)^1)) + ((z^2 * ((1)^0 * (b)^2 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^1)) + ((z^3 * ((1)^2 * (b)^1 * (z)^0 * (d)^2) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^1)) + ((z^3 * ((1)^1 * (b)^2 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^2 * (d)^1)) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s2_row_1_9 (z b d : R) :
    schemeResidual 7 29 z 1 b z d 1 9 = (1 : R)*z^2*d + (1 : R)*z^2*d^2 + (-2 : R)*z^3 + (-1 : R)*z^3*d + (1 : R)*z^3*b + (2 : R)*z^3*b*d + (1 : R)*z^3*b*d^2 + (-2 : R)*z^4 + (-1 : R)*z^4*b + (-1 : R)*z^4*b*d + (1 : R)*z^4*b^2 + (1 : R)*z^4*b^2*d + (-1 : R)*z^5*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((1)^0 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^1 * (d)^0)) + ((z^1 * ((1)^1 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^2 * (b)^0 * (z)^0 * (d)^2) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^0)) + ((z^2 * ((1)^2 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^2 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^2 * (d)^0)) + ((0 : R) + ((z^3 * ((1)^2 * (b)^1 * (z)^0 * (d)^2) - z^2 * ((1)^0 * (b)^1 * (z)^3 * (d)^0)) + ((z^1 * ((1)^0 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^1)) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^1 * (d)^1)) + ((z^2 * ((1)^1 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^1)) + ((z^2 * ((1)^0 * (b)^2 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^1)) + ((z^3 * ((1)^1 * (b)^2 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s2_row_1_10 (z b d : R) :
    schemeResidual 7 29 z 1 b z d 1 10 = (1 : R)*z^2*d + (1 : R)*z^2*d^2 + (-2 : R)*z^3 + (-1 : R)*z^3*d + (1 : R)*z^3*b + (1 : R)*z^3*b*d + (-2 : R)*z^4 + (1 : R)*z^4*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((1)^0 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((1)^2 * (b)^0 * (z)^0 * (d)^2) - z^2 * ((1)^1 * (b)^0 * (z)^2 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^1)) + ((0 : R) + ((z^2 * ((1)^2 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^1)) + ((z^2 * ((1)^1 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s2_row_1_11 (z b d : R) :
    schemeResidual 7 29 z 1 b z d 1 11 = (1 : R)*z^2*b*d + (1 : R)*z^2*b*d^2 + (-1 : R)*z^3 + (-1 : R)*z^3*d + (1 : R)*z^3*b*d + (1 : R)*z^3*b^2*d + (1 : R)*z^3*b^2*d^2 + (-1 : R)*z^4 + (-1 : R)*z^4*b + (-1 : R)*z^4*b*d + (1 : R)*z^4*b^2*d + (-1 : R)*z^5*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((1)^0 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^0 * (b)^1 * (z)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^0 * (b)^2 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^0 * (d)^2) - z^2 * ((1)^1 * (b)^0 * (z)^2 * (d)^0)) + ((0 : R) + ((z^3 * ((1)^1 * (b)^2 * (z)^0 * (d)^2) - z^2 * ((1)^0 * (b)^1 * (z)^3 * (d)^0)) + ((z^1 * ((1)^1 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^1)) + ((z^2 * ((1)^1 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^0 * (b)^1 * (z)^1 * (d)^1)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^1)) + ((z^3 * ((1)^1 * (b)^2 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^1)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s2_row_1_14 (z b d : R) :
    schemeResidual 7 29 z 1 b z d 1 14 = (1 : R)*z^2*b*d + (1 : R)*z^2*b*d^2 + (-1 : R)*z^3 + (-2 : R)*z^3*d + (2 : R)*z^3*b*d + (1 : R)*z^3*b*d^2 + (1 : R)*z^3*b^2*d + (1 : R)*z^3*b^2*d^2 + (-1 : R)*z^4 + (-1 : R)*z^4*d + (-1 : R)*z^4*b + (-2 : R)*z^4*b*d + (1 : R)*z^4*b^2*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((1)^0 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^1 * (d)^0)) + ((z^1 * ((1)^1 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^2 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^0)) + ((z^1 * ((1)^0 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^0)) + ((z^2 * ((1)^1 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^1)) + ((z^2 * ((1)^1 * (b)^1 * (z)^0 * (d)^2) - z^2 * ((1)^0 * (b)^1 * (z)^1 * (d)^1)) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^1)) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^1)) + ((z^3 * ((1)^2 * (b)^1 * (z)^0 * (d)^2) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^1)) + ((z^2 * ((1)^0 * (b)^2 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^1)) + ((z^3 * ((1)^1 * (b)^2 * (z)^0 * (d)^2) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^1)) + ((z^3 * ((1)^1 * (b)^2 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^2 * (d)^1)) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s2_row_1_15 (z b d : R) :
    schemeResidual 7 29 z 1 b z d 1 15 = (1 : R)*z^2*d + (1 : R)*z^2*d^2 + (-2 : R)*z^3 + (-2 : R)*z^3*d + (1 : R)*z^3*b + (2 : R)*z^3*b*d + (1 : R)*z^3*b*d^2 + (-1 : R)*z^4 + (-1 : R)*z^4*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((1)^0 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^1)) + ((0 : R) + ((z^2 * ((1)^2 * (b)^0 * (z)^0 * (d)^2) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^1)) + ((z^2 * ((1)^2 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^1)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^1)) + ((0 : R) + ((z^3 * ((1)^2 * (b)^1 * (z)^0 * (d)^2) - z^2 * ((1)^1 * (b)^0 * (z)^2 * (d)^1)) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s2_row_1_16 (z b d : R) :
    schemeResidual 7 29 z 1 b z d 1 16 = (1 : R)*z^2*d + (1 : R)*z^2*d^2 + (-2 : R)*z^3 + (-2 : R)*z^3*d + (1 : R)*z^3*b + (2 : R)*z^3*b*d + (1 : R)*z^3*b*d^2 + (-2 : R)*z^4*b + (-2 : R)*z^4*b*d + (1 : R)*z^4*b^2 + (1 : R)*z^4*b^2*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((1)^0 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^0 * (b)^1 * (z)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^0)) + ((z^1 * ((1)^0 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^0 * (b)^2 * (z)^2 * (d)^0) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^1)) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^1 * (d)^1)) + ((0 : R) + ((z^2 * ((1)^2 * (b)^0 * (z)^0 * (d)^2) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^1)) + ((z^3 * ((1)^2 * (b)^1 * (z)^0 * (d)^2) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^1)) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^1)) + ((z^3 * ((1)^1 * (b)^2 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^1)) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s2_row_1_23 (z b d : R) :
    schemeResidual 7 29 z 1 b z d 1 23 = (1 : R)*z^2*d + (-2 : R)*z^3 + (1 : R)*z^3*b + (2 : R)*z^3*b*d + (-1 : R)*z^4 + (-2 : R)*z^4*b + (1 : R)*z^4*b^2 + (1 : R)*z^4*b^2*d + (-1 : R)*z^5*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((1)^0 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^0 * (b)^1 * (z)^1 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^0)) + ((z^1 * ((1)^1 * (b)^0 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^2 * (d)^0) - z^2 * ((1)^1 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^0 * (b)^2 * (z)^2 * (d)^0) - z^2 * ((1)^0 * (b)^1 * (z)^2 * (d)^0)) + ((0 : R) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^1) - z^2 * ((1)^1 * (b)^0 * (z)^2 * (d)^0)) + ((0 : R) + ((z^3 * ((1)^1 * (b)^2 * (z)^1 * (d)^1) - z^2 * ((1)^0 * (b)^1 * (z)^3 * (d)^0)) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s2_row_4_1 (z b d : R) :
    schemeResidual 7 29 z 1 b z d 4 1 = (-1 : R)*z*b*d + (-1 : R)*z*b*d^2 + (1 : R)*z^2 + (2 : R)*z^2*d + (-2 : R)*z^2*b*d + (-1 : R)*z^2*b*d^2 + (-1 : R)*z^2*b^2*d + (-1 : R)*z^2*b^2*d^2 + (1 : R)*z^3 + (1 : R)*z^3*d + (1 : R)*z^3*b + (2 : R)*z^3*b*d + (-1 : R)*z^3*b^2*d := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((1)^0 * (b)^0 * (z)^1 * (d)^0) - z^1 * ((1)^2 * (b)^0 * (z)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^0 * (d)^1) - z^1 * ((1)^1 * (b)^1 * (z)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^0) - z^1 * ((1)^1 * (b)^1 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^2 * (b)^0 * (z)^0 * (d)^1) - z^1 * ((1)^0 * (b)^2 * (z)^1 * (d)^1)) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^0) - z^1 * ((1)^2 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^2 * (b)^0 * (z)^0 * (d)^1) - z^1 * ((1)^1 * (b)^1 * (z)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^0) - z^1 * ((1)^2 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^2 * (b)^0 * (z)^0 * (d)^1) - z^1 * ((1)^1 * (b)^1 * (z)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^2 * ((1)^2 * (b)^0 * (z)^1 * (d)^0) - z^1 * ((1)^1 * (b)^1 * (z)^2 * (d)^0)) + ((0 : R) + ((z^3 * ((1)^3 * (b)^0 * (z)^0 * (d)^1) - z^1 * ((1)^0 * (b)^2 * (z)^2 * (d)^1)) + ((z^1 * ((1)^0 * (b)^1 * (z)^1 * (d)^0) - z^1 * ((1)^2 * (b)^0 * (z)^0 * (d)^1)) + ((z^2 * ((1)^1 * (b)^1 * (z)^0 * (d)^1) - z^1 * ((1)^1 * (b)^1 * (z)^0 * (d)^2)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^0) - z^1 * ((1)^1 * (b)^1 * (z)^1 * (d)^1)) + ((z^3 * ((1)^2 * (b)^1 * (z)^0 * (d)^1) - z^1 * ((1)^0 * (b)^2 * (z)^1 * (d)^2)) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^0) - z^1 * ((1)^2 * (b)^0 * (z)^1 * (d)^1)) + ((z^3 * ((1)^2 * (b)^1 * (z)^0 * (d)^1) - z^1 * ((1)^1 * (b)^1 * (z)^1 * (d)^2)) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_s2_row_4_3 (z b d : R) :
    schemeResidual 7 29 z 1 b z d 4 3 = (-1 : R)*z*b*d + (-1 : R)*z*b*d^2 + (1 : R)*z^2 + (1 : R)*z^2*d + (-2 : R)*z^2*b*d + (-1 : R)*z^2*b*d^2 + (-1 : R)*z^2*b^2*d + (-1 : R)*z^2*b^2*d^2 + (1 : R)*z^3 + (2 : R)*z^3*b + (2 : R)*z^3*b*d + (-1 : R)*z^3*b^2*d + (1 : R)*z^4*b := by
  unfold schemeResidual schemeMonomial
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * ((1)^0 * (b)^0 * (z)^1 * (d)^0) - z^1 * ((1)^2 * (b)^0 * (z)^0 * (d)^0)) + ((0 : R) + ((z^1 * ((1)^0 * (b)^1 * (z)^1 * (d)^0) - z^1 * ((1)^1 * (b)^1 * (z)^0 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^0 * (d)^1) - z^1 * ((1)^1 * (b)^1 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^0 * (d)^1) - z^1 * ((1)^0 * (b)^2 * (z)^1 * (d)^1)) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^0) - z^1 * ((1)^2 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^0) - z^1 * ((1)^1 * (b)^1 * (z)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^0) - z^1 * ((1)^2 * (b)^0 * (z)^1 * (d)^0)) + ((0 : R) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^0) - z^1 * ((1)^1 * (b)^1 * (z)^1 * (d)^1)) + ((0 : R) + ((0 : R) + ((z^2 * ((1)^2 * (b)^0 * (z)^0 * (d)^1) - z^1 * ((1)^1 * (b)^1 * (z)^2 * (d)^0)) + ((0 : R) + ((z^3 * ((1)^2 * (b)^1 * (z)^0 * (d)^1) - z^1 * ((1)^0 * (b)^2 * (z)^2 * (d)^1)) + ((z^1 * ((1)^1 * (b)^0 * (z)^1 * (d)^0) - z^1 * ((1)^2 * (b)^0 * (z)^0 * (d)^1)) + ((z^2 * ((1)^1 * (b)^1 * (z)^1 * (d)^0) - z^1 * ((1)^1 * (b)^1 * (z)^0 * (d)^2)) + ((0 : R) + ((z^2 * ((1)^2 * (b)^0 * (z)^0 * (d)^1) - z^1 * ((1)^1 * (b)^1 * (z)^1 * (d)^1)) + ((z^3 * ((1)^2 * (b)^1 * (z)^0 * (d)^1) - z^1 * ((1)^0 * (b)^2 * (z)^1 * (d)^2)) + ((z^2 * ((1)^2 * (b)^0 * (z)^1 * (d)^0) - z^1 * ((1)^2 * (b)^0 * (z)^1 * (d)^1)) + ((z^3 * ((1)^2 * (b)^1 * (z)^1 * (d)^0) - z^1 * ((1)^1 * (b)^1 * (z)^1 * (d)^2)) + ((0 : R) + ((0 : R)))))))))))))))))))))))))))))) = _
  ring

set_option maxHeartbeats 8000000 in
private theorem scheme7_cert_d (z b d : R) (hz : IsUnit z)
    (hunit : ∀ k : ℤ, k ≠ 0 → IsUnit (k : R))
    (h : ∀ i k : Fin 29, schemeResidual 7 29 z 1 b z d i k = 0) :
    d-z = 0 := by
  have hr1 := h 0 4
  rw [scheme7_s2_row_0_4] at hr1
  have hr2 := h 0 6
  rw [scheme7_s2_row_0_6] at hr2
  have hr5 := h 1 4
  rw [scheme7_s2_row_1_4] at hr5
  have hr6 := h 1 6
  rw [scheme7_s2_row_1_6] at hr6
  have hr8 := h 1 9
  rw [scheme7_s2_row_1_9] at hr8
  have hr9 := h 1 10
  rw [scheme7_s2_row_1_10] at hr9
  have hr10 := h 1 11
  rw [scheme7_s2_row_1_11] at hr10
  have hr12 := h 1 14
  rw [scheme7_s2_row_1_14] at hr12
  have hr13 := h 1 15
  rw [scheme7_s2_row_1_15] at hr13
  have hr14 := h 1 16
  rw [scheme7_s2_row_1_16] at hr14
  have hr20 := h 1 23
  rw [scheme7_s2_row_1_23] at hr20
  have hr26 := h 4 1
  rw [scheme7_s2_row_4_1] at hr26
  have hr28 := h 4 3
  rw [scheme7_s2_row_4_3] at hr28
  have he : ((-2 : R)*z^2) * (d-z) = 0 := by
    linear_combination
      ((4 : R)) * hr1 +
      ((-6 : R)) * hr2 +
      ((1 : R)) * hr5 +
      ((4 : R)) * hr6 +
      ((2 : R)) * hr8 +
      ((4 : R)) * hr9 +
      ((-4 : R)) * hr10 +
      ((-1 : R)) * hr12 +
      ((-3 : R)) * hr13 +
      ((-1 : R)) * hr14 +
      ((1 : R)) * hr20 +
      ((-1 : R)) * hr26 +
      ((1 : R)) * hr28
  have hn : IsUnit (-2 : R) := by
    simpa using hunit (-2) (by decide)
  exact scheme_unit_cancel (hn.mul (hz.pow 2)) he

set_option maxHeartbeats 8000000 in
private theorem scheme7_cert_b (z b d : R) (hz : IsUnit z)
    (hunit : ∀ k : ℤ, k ≠ 0 → IsUnit (k : R))
    (h : ∀ i k : Fin 29, schemeResidual 7 29 z 1 b z d i k = 0) :
    b-1 = 0 := by
  have hr1 := h 0 4
  rw [scheme7_s2_row_0_4] at hr1
  have hr2 := h 0 6
  rw [scheme7_s2_row_0_6] at hr2
  have hr5 := h 1 4
  rw [scheme7_s2_row_1_4] at hr5
  have hr6 := h 1 6
  rw [scheme7_s2_row_1_6] at hr6
  have hr8 := h 1 9
  rw [scheme7_s2_row_1_9] at hr8
  have hr9 := h 1 10
  rw [scheme7_s2_row_1_10] at hr9
  have hr10 := h 1 11
  rw [scheme7_s2_row_1_11] at hr10
  have hr12 := h 1 14
  rw [scheme7_s2_row_1_14] at hr12
  have hr13 := h 1 15
  rw [scheme7_s2_row_1_15] at hr13
  have hr14 := h 1 16
  rw [scheme7_s2_row_1_16] at hr14
  have hr20 := h 1 23
  rw [scheme7_s2_row_1_23] at hr20
  have hr26 := h 4 1
  rw [scheme7_s2_row_4_1] at hr26
  have hr28 := h 4 3
  rw [scheme7_s2_row_4_3] at hr28
  have he : ((2 : R)*z^3) * (b-1) = 0 := by
    linear_combination
      ((-4 : R)) * hr1 +
      ((6 : R)) * hr2 +
      ((1 : R)) * hr5 +
      ((-2 : R)) * hr6 +
      ((-4 : R)) * hr8 +
      ((-4 : R)) * hr9 +
      ((4 : R)) * hr10 +
      ((-1 : R)) * hr12 +
      ((3 : R)) * hr13 +
      ((1 : R)) * hr14 +
      ((-1 : R)) * hr20 +
      ((-1 : R)) * hr26 +
      ((1 : R)) * hr28
  have hn : IsUnit (2 : R) := by
    simpa using hunit (2) (by decide)
  exact scheme_unit_cancel (hn.mul (hz.pow 3)) he

/-- The normalized local commutation scheme at circumference 7
has no infinitesimal directions or nilpotent thickening. The unit chart is
valid at the pure face for every nonzero activity. -/
theorem binaryScheme7_reduced (z a b c d : R) (hz : IsUnit z) (ha : IsUnit a)
    (hunit : ∀ k : ℤ, k ≠ 0 → IsUnit (k : R)) :
    commute (n:=6) (pureFace z 1 1 1) (schemeFace a b c d) ↔
      a=1 ∧ b=1 ∧ c=z ∧ d=z := by
  constructor
  · intro h
    have h0 := (scheme7_commute_iff z a b c d).mp h
    have hc : c=z*a := sub_eq_zero.mp (scheme7_cert_c z a b c d hz hunit h0)
    subst c
    have he := scheme7_cert_a z a b d hz hunit h0
    have ha1 : a=1 := by
      apply sub_eq_zero.mp
      apply scheme_unit_cancel ha
      linear_combination he
    subst a
    have h1 : ∀ i k : Fin 29, schemeResidual 7 29 z 1 b z d i k=0 := by
      simpa only [mul_one] using h0
    have hd : d=z := sub_eq_zero.mp (scheme7_cert_d z b d hz hunit h1)
    have hb : b=1 := sub_eq_zero.mp (scheme7_cert_b z b d hz hunit h1)
    exact ⟨rfl,hb,mul_one z,hd⟩
  · rintro ⟨ha1,hb,hc,hd⟩
    rw [ha1,hb,hc,hd]
    have he : schemeFace (1:R) 1 z z = pureFace z 1 1 1 := by
      funext j
      fin_cases j <;> simp [schemeFace,pureFace]
    rw [he]
    rfl

/-- Nonzero integer coefficients are units in every complex algebra,
including nonreduced coefficient rings. -/
theorem complexAlgebra_integer_units [Algebra ℂ R] (k : ℤ) (hk : k ≠ 0) :
    IsUnit (k : R) := by
  have hc : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have he : IsUnit (k : ℂ) := isUnit_iff_ne_zero.mpr hc
  simpa using he.map (algebraMap ℂ R)

end Paper.Transfer
