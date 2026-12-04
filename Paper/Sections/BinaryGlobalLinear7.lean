import Paper.Sections.BinaryActualDerivative
import Paper.Sections.TransferDiagonalReduction
import Paper.Sections.OriginalChecks

namespace Paper.Transfer

open Paper.FaceEquation

/-- A finite product grouped by its face label, with no nonzero-weight hypothesis. -/
theorem prod_by_label {ι κ : Type*} [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : Finset ι) (f : ι → κ) (w : κ → ℂ) :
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

theorem transfer_grouped {n : ℕ} (W : BinaryWeights ℂ) (x y : Row n)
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
  rw [prod_by_label Finset.univ label W]
  apply Finset.prod_congr rfl
  intro c _
  congr 1
  unfold rowFaceCount
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,hl i,Option.some.injEq]

/-- The 39 distinct monomials of compatible circumference-seven strips. -/
def globalProfile7 : Fin 39 → Fin 7 → ℕ := ![![0,0,1,1,2,0,3],![0,0,1,2,1,1,2],![0,0,1,3,0,2,1],![0,1,0,0,3,1,2],![0,1,0,1,2,2,1],![0,1,0,2,1,3,0],![0,1,2,1,1,0,2],![0,1,2,2,0,1,1],![0,2,1,0,2,1,1],![0,2,1,1,1,2,0],![0,2,3,1,0,0,1],![0,3,2,0,1,1,0],![1,0,0,1,2,1,2],![1,0,0,2,1,2,1],![1,0,0,3,0,3,0],![1,0,2,2,0,0,2],![1,1,1,0,2,0,2],![1,1,1,1,1,1,1],![1,1,1,2,0,2,0],![1,2,0,0,2,2,0],![1,2,2,0,1,0,1],![1,2,2,1,0,1,0],![1,3,3,0,0,0,0],![2,0,1,1,1,0,2],![2,0,1,2,0,1,1],![2,1,0,0,2,1,1],![2,1,0,1,1,2,0],![2,1,2,1,0,0,1],![2,2,1,0,1,1,0],![3,0,0,1,1,1,1],![3,0,0,2,0,2,0],![3,1,1,0,1,0,1],![3,1,1,1,0,1,0],![3,2,2,0,0,0,0],![4,0,1,1,0,0,1],![4,1,0,0,1,1,0],![5,0,0,1,0,1,0],![5,1,1,0,0,0,0],![7,0,0,0,0,0,0]]

def globalIndex7 : Fin 29 → Fin 29 → Fin 39 := ![![38,36,36,36,30,36,30,30,36,30,30,30,14,36,30,30,30,14,30,14,14,36,30,30,30,14,30,14,14],![37,0,35,32,0,32,0,26,32,0,26,18,0,32,0,26,18,0,18,0,5,34,29,24,24,13,24,13,2],![37,34,0,35,29,32,24,0,32,24,0,26,13,32,24,0,26,13,18,2,0,32,0,26,18,0,18,0,5],![37,32,34,0,0,35,26,29,32,18,24,0,0,32,18,24,0,0,26,5,13,32,24,0,26,13,18,2,0],![33,0,31,0,0,28,0,25,21,0,17,0,0,21,0,17,0,0,9,0,4,27,23,0,17,12,7,1,0],![37,32,32,34,24,0,0,0,35,26,26,29,13,32,18,18,24,2,0,0,0,32,18,24,0,0,26,5,13],![33,0,28,27,0,0,0,0,28,0,19,17,0,21,0,9,7,0,0,0,0,27,17,15,0,0,17,4,1],![33,27,0,31,23,0,0,0,28,17,0,25,12,21,7,0,17,1,0,0,0,21,0,17,0,0,9,0,4],![37,32,32,32,18,34,24,24,0,0,0,0,0,35,26,26,26,5,29,13,13,32,18,18,24,2,0,0,0],![33,0,28,21,0,27,0,17,0,0,0,0,0,28,0,19,9,0,17,0,4,27,17,7,15,1,0,0,0],![33,27,0,28,17,27,15,0,0,0,0,0,0,28,17,0,19,4,17,1,0,21,0,9,7,0,0,0,0],![33,21,27,0,0,31,17,23,0,0,0,0,0,28,9,17,0,0,25,4,12,21,7,0,17,1,0,0,0],![22,0,20,0,0,20,0,16,0,0,0,0,0,11,0,8,0,0,8,0,3,10,6,0,6,0,0,0,0],![37,32,32,32,18,32,18,18,34,24,24,24,2,0,0,0,0,0,0,0,0,35,26,26,26,5,29,13,13],![33,0,28,21,0,21,0,9,27,0,17,7,0,0,0,0,0,0,0,0,0,31,25,17,17,4,23,12,1],![33,27,0,28,17,21,7,0,27,15,0,17,1,0,0,0,0,0,0,0,0,28,0,19,9,0,17,0,4],![33,21,27,0,0,28,9,17,27,7,15,0,0,0,0,0,0,0,0,0,0,28,17,0,19,4,17,1,0],![22,0,20,0,0,11,0,8,10,0,6,0,0,0,0,0,0,0,0,0,0,20,16,0,8,3,6,0,0],![33,21,21,27,7,0,0,0,31,17,17,23,1,0,0,0,0,0,0,0,0,28,9,17,0,0,25,4,12],![22,0,11,10,0,0,0,0,20,0,8,6,0,0,0,0,0,0,0,0,0,20,8,6,0,0,16,3,0],![22,10,0,20,6,0,0,0,20,6,0,16,0,0,0,0,0,0,0,0,0,11,0,8,0,0,8,0,3],![37,35,32,32,26,32,26,18,32,26,18,18,5,34,29,24,24,13,24,13,2,0,0,0,0,0,0,0,0],![33,31,0,28,25,21,17,0,21,17,0,9,4,27,23,0,17,12,7,1,0,0,0,0,0,0,0,0,0],![33,28,27,0,0,28,19,17,21,9,7,0,0,27,17,15,0,0,17,4,1,0,0,0,0,0,0,0,0],![33,28,21,27,17,0,0,0,28,19,9,17,4,27,17,7,15,1,0,0,0,0,0,0,0,0,0,0,0],![22,20,0,20,16,0,0,0,11,8,0,8,3,10,6,0,6,0,0,0,0,0,0,0,0,0,0,0,0],![33,28,21,21,9,27,17,7,0,0,0,0,0,31,25,17,17,4,23,12,1,0,0,0,0,0,0,0,0],![22,20,0,11,8,10,6,0,0,0,0,0,0,20,16,0,8,3,6,0,0,0,0,0,0,0,0,0,0],![22,11,10,0,0,20,8,6,0,0,0,0,0,20,8,6,0,0,16,3,0,0,0,0,0,0,0,0,0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem globalIndex7_profile : ∀ (i j : Fin 29) (c : Fin 7),
    binaryRankOK 7 i.val j.val = true →
      globalProfile7 (globalIndex7 i j) c = binaryRankStrip 7 i.val j.val c.val := by decide

noncomputable def globalMono7 (W : BinaryWeights ℂ) (p : Fin 39) : ℂ :=
  ∏ c : Fin 7, W c ^ globalProfile7 p c

noncomputable def globalEntry7 (m : Fin 39 → ℂ) (i j : Fin 29) : ℂ :=
  if binaryRankOK 7 i.val j.val then m (globalIndex7 i j) else 0

theorem globalEntry7_actual (W : BinaryWeights ℂ) (i j : Fin 29) :
    transfer W (rankActualRow7 i) (rankActualRow7 j) = globalEntry7 (globalMono7 W) i j := by
  by_cases hc : compatible (rankActualRow7 i) (rankActualRow7 j)
  · have ho := (rankRow7_compatible i j).mp hc
    rw [transfer_grouped W _ _ hc]
    simp only [globalEntry7,ho,if_true,globalMono7]
    apply Finset.prod_congr rfl
    intro c _
    rw [rankRow7_faceCount,globalIndex7_profile i j c ho]
  · have ho : binaryRankOK 7 i.val j.val ≠ true := fun h => hc ((rankRow7_compatible i j).mpr h)
    rw [transfer_incompatible_zero W _ _ hc]
    simp [globalEntry7,ho]

noncomputable def globalLinear7 (z : ℂ) (m : Fin 39 → ℂ) (i k : Fin 29) : ℂ :=
  ∑ j : Fin 29, if binaryRankOK 7 i.val j.val = true ∧ binaryRankOK 7 j.val k.val = true then
    z^(binaryRankCount 7 j.val) * m (globalIndex7 j k) -
      z^(binaryRankCount 7 k.val) * m (globalIndex7 i j)
    else 0

theorem globalLinear7_of_commute (z : ℂ) (W : BinaryWeights ℂ)
    (h : commute (n:=6) (pureFace z 1 1 1) W) (i k : Fin 29) :
    globalLinear7 z (globalMono7 W) i k = 0 := by
  classical
  have he := congrFun (congrFun h (rankRowEquiv7 i)) (rankRowEquiv7 k)
  simp only [Matrix.mul_apply] at he
  rw [← Equiv.sum_comp rankRowEquiv7 (fun j : Row 6 =>
    transfer (pureFace z 1 1 1) (rankRowEquiv7 i) j * transfer W j (rankRowEquiv7 k)),
    ← Equiv.sum_comp rankRowEquiv7 (fun j : Row 6 =>
      transfer W (rankRowEquiv7 i) j * transfer (pureFace z 1 1 1) j (rankRowEquiv7 k))] at he
  change (∑ j : Fin 29, transfer (pureFace z 1 1 1) (rankActualRow7 i) (rankActualRow7 j) *
      transfer W (rankActualRow7 j) (rankActualRow7 k)) =
    (∑ j : Fin 29, transfer W (rankActualRow7 i) (rankActualRow7 j) *
      transfer (pureFace z 1 1 1) (rankActualRow7 j) (rankActualRow7 k)) at he
  unfold globalLinear7
  rw [← sub_eq_zero] at he
  rw [← Finset.sum_sub_distrib] at he
  convert he using 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [pure_transfer_entry,mul_one,one_pow,one_mul,rankRow7_compatible,rankRow7_count,
    globalEntry7_actual W,globalEntry7]
  by_cases hi : binaryRankOK 7 i.val j.val = true <;>
    by_cases hj : binaryRankOK 7 j.val k.val = true <;> simp [hi,hj]
  all_goals ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_0 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 12 20 = ((1 : ℂ)*z^1)*m 2 + ((-1 : ℂ)*z^3)*m 10 + ((1 : ℂ))*m 14 + ((-1 : ℂ)*z^3)*m 22 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 14 - z^3 * m 22) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 10) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_1 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 12 25 = ((1 : ℂ)*z^1)*m 5 + ((-1 : ℂ)*z^3)*m 11 + ((1 : ℂ))*m 14 + ((-1 : ℂ)*z^3)*m 22 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 14 - z^3 * m 22) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 5 - z^3 * m 11) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_2 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 4 25 = ((1 : ℂ)*z^1)*m 2 + ((1 : ℂ)*z^1)*m 5 + ((1 : ℂ))*m 14 + ((-2 : ℂ)*z^3)*m 21 + ((-1 : ℂ)*z^3)*m 33 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 14 - z^3 * m 33) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 21) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 5 - z^3 * m 21) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_3 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 12 7 = ((-1 : ℂ)*z^2)*m 10 + ((-1 : ℂ)*z^2)*m 11 + ((2 : ℂ)*z^1)*m 18 + ((-1 : ℂ)*z^2)*m 22 + ((1 : ℂ))*m 30 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 22) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 11) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 10) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_4 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 0 0 = ((-7 : ℂ))*m 14 + ((7 : ℂ)*z^3)*m 22 + ((-14 : ℂ))*m 30 + ((14 : ℂ)*z^2)*m 33 + ((-7 : ℂ))*m 36 + ((7 : ℂ)*z^1)*m 37 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 38 - z^0 * m 38) + ((z^1 * m 37 - z^0 * m 36) + ((z^1 * m 37 - z^0 * m 36) + ((z^1 * m 37 - z^0 * m 36) + ((z^2 * m 33 - z^0 * m 30) + ((z^1 * m 37 - z^0 * m 36) + ((z^2 * m 33 - z^0 * m 30) + ((z^2 * m 33 - z^0 * m 30) + ((z^1 * m 37 - z^0 * m 36) + ((z^2 * m 33 - z^0 * m 30) + ((z^2 * m 33 - z^0 * m 30) + ((z^2 * m 33 - z^0 * m 30) + ((z^3 * m 22 - z^0 * m 14) + ((z^1 * m 37 - z^0 * m 36) + ((z^2 * m 33 - z^0 * m 30) + ((z^2 * m 33 - z^0 * m 30) + ((z^2 * m 33 - z^0 * m 30) + ((z^3 * m 22 - z^0 * m 14) + ((z^2 * m 33 - z^0 * m 30) + ((z^3 * m 22 - z^0 * m 14) + ((z^3 * m 22 - z^0 * m 14) + ((z^1 * m 37 - z^0 * m 36) + ((z^2 * m 33 - z^0 * m 30) + ((z^2 * m 33 - z^0 * m 30) + ((z^2 * m 33 - z^0 * m 30) + ((z^3 * m 22 - z^0 * m 14) + ((z^2 * m 33 - z^0 * m 30) + ((z^3 * m 22 - z^0 * m 14) + ((z^3 * m 22 - z^0 * m 14) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_5 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 4 7 = ((2 : ℂ)*z^1)*m 18 + ((-2 : ℂ)*z^2)*m 21 + ((1 : ℂ)*z^1)*m 24 + ((-1 : ℂ)*z^2)*m 27 + ((1 : ℂ))*m 30 + ((-1 : ℂ)*z^2)*m 33 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 33) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 21) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 21) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 27) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 7 - z^2 * m 7) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_6 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 4 22 = ((2 : ℂ)*z^1)*m 18 + ((-2 : ℂ)*z^2)*m 21 + ((1 : ℂ)*z^1)*m 26 + ((-1 : ℂ)*z^2)*m 28 + ((1 : ℂ))*m 30 + ((-1 : ℂ)*z^2)*m 33 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 33) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 28) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 21) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 21) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 9 - z^2 * m 9) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_7 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 6 10 = ((1 : ℂ)*z^1)*m 18 + ((-1 : ℂ)*z^2)*m 21 + ((2 : ℂ)*z^1)*m 24 + ((-2 : ℂ)*z^2)*m 27 + ((1 : ℂ))*m 30 + ((-1 : ℂ)*z^2)*m 33 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 33) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 27) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 21) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 15 - z^2 * m 7) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 27) + ((0 : ℂ) + ((z^2 * m 7 - z^2 * m 15) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_12 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 4 20 = ((1 : ℂ)*z^2)*m 1 + ((1 : ℂ)*z^1)*m 2 + ((-1 : ℂ)*z^3)*m 7 + ((1 : ℂ)*z^1)*m 13 + ((1 : ℂ))*m 14 + ((-1 : ℂ)*z^3)*m 21 + ((-1 : ℂ)*z^3)*m 27 + ((-1 : ℂ)*z^3)*m 33 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 14 - z^3 * m 33) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 21) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 27) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 7) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_14 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 6 9 = ((1 : ℂ)*z^1)*m 18 + ((-1 : ℂ)*z^2)*m 21 + ((2 : ℂ)*z^1)*m 24 + ((1 : ℂ)*z^1)*m 26 + ((-2 : ℂ)*z^2)*m 27 + ((-1 : ℂ)*z^2)*m 28 + ((1 : ℂ))*m 30 + ((-1 : ℂ)*z^2)*m 33 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 33) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 28) + ((z^1 * m 18 - z^2 * m 27) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 21) + ((0 : ℂ) + ((z^2 * m 15 - z^2 * m 9) + ((z^2 * m 7 - z^2 * m 7) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 27) + ((z^2 * m 17 - z^2 * m 17) + ((z^2 * m 9 - z^2 * m 15) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_15 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 6 15 = ((-1 : ℂ)*z^2)*m 1 + ((1 : ℂ)*z^3)*m 6 + ((2 : ℂ)*z^1)*m 24 + ((1 : ℂ)*z^1)*m 26 + ((-2 : ℂ)*z^2)*m 27 + ((-1 : ℂ)*z^2)*m 28 + ((1 : ℂ))*m 30 + ((-1 : ℂ)*z^2)*m 33 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 33) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 27) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 28) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 27) + ((0 : ℂ) + ((z^2 * m 15 - z^2 * m 15) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 17) + ((0 : ℂ) + ((z^3 * m 6 - z^2 * m 1) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_18 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 12 15 = ((-1 : ℂ)*z^2)*m 6 + ((1 : ℂ)*z^2)*m 7 + ((-1 : ℂ)*z^2)*m 10 + ((1 : ℂ)*z^1)*m 18 + ((-1 : ℂ)*z^2)*m 20 + ((-1 : ℂ)*z^2)*m 22 + ((1 : ℂ)*z^1)*m 24 + ((1 : ℂ))*m 30 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 22) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 10) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 7 - z^2 * m 6) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_20 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 12 22 = ((-1 : ℂ)*z^2)*m 8 + ((1 : ℂ)*z^2)*m 9 + ((-1 : ℂ)*z^2)*m 11 + ((1 : ℂ)*z^1)*m 18 + ((-1 : ℂ)*z^2)*m 20 + ((-1 : ℂ)*z^2)*m 22 + ((1 : ℂ)*z^1)*m 26 + ((1 : ℂ))*m 30 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 22) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 11) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 9 - z^2 * m 8) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_24 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 4 2 = ((-1 : ℂ)*z^1)*m 7 + ((-1 : ℂ)*z^1)*m 9 + ((-1 : ℂ)*z^1)*m 17 + ((-2 : ℂ)*z^1 + (3 : ℂ)*z^2)*m 21 + ((-1 : ℂ)*z^1)*m 27 + ((-1 : ℂ)*z^1)*m 28 + ((4 : ℂ)*z^1)*m 32 + ((-1 : ℂ)*z^1)*m 33 + ((1 : ℂ))*m 36 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 36 - z^1 * m 33) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 28) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 21) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 21) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 21 - z^1 * m 9) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 27) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 21 - z^1 * m 17) + ((0 : ℂ) + ((z^2 * m 21 - z^1 * m 7) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_25 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 12 2 = ((-1 : ℂ)*z^1)*m 6 + ((-1 : ℂ)*z^1)*m 8 + ((-1 : ℂ)*z^1)*m 10 + ((-1 : ℂ)*z^1)*m 11 + ((-1 : ℂ)*z^1)*m 20 + ((2 : ℂ)*z^2)*m 21 + ((-1 : ℂ)*z^1)*m 22 + ((3 : ℂ)*z^1)*m 32 + ((1 : ℂ))*m 36 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 36 - z^1 * m 22) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 11) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 21 - z^1 * m 8) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 10) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 21 - z^1 * m 6) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_26 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 4 18 = ((-1 : ℂ)*z^2)*m 1 + ((1 : ℂ)*z^3)*m 6 + ((1 : ℂ)*z^1)*m 18 + ((-1 : ℂ)*z^2)*m 21 + ((1 : ℂ)*z^1)*m 24 + ((-1 : ℂ)*z^2)*m 27 + ((1 : ℂ)*z^1)*m 29 + ((1 : ℂ))*m 30 + ((-1 : ℂ)*z^2)*m 31 + ((-1 : ℂ)*z^2)*m 33 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 33) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 31) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 29 - z^2 * m 21) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 27) + ((z^2 * m 7 - z^2 * m 23) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 23 - z^2 * m 7) + ((z^3 * m 6 - z^2 * m 1) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_27 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 4 24 = ((1 : ℂ)*z^2)*m 7 + ((1 : ℂ)*z^2)*m 9 + ((-2 : ℂ)*z^2)*m 17 + ((1 : ℂ)*z^1)*m 18 + ((-2 : ℂ)*z^2)*m 21 + ((1 : ℂ)*z^1)*m 24 + ((1 : ℂ)*z^1)*m 26 + ((1 : ℂ))*m 30 + ((-1 : ℂ)*z^2)*m 31 + ((-1 : ℂ)*z^2)*m 33 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 33) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 31) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 21) + ((0 : ℂ) + ((z^2 * m 7 - z^2 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 21) + ((0 : ℂ) + ((z^2 * m 9 - z^2 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_30 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 12 17 = ((2 : ℂ)*z^2)*m 1 + ((1 : ℂ)*z^1)*m 2 + ((-2 : ℂ)*z^3)*m 6 + ((-1 : ℂ)*z^3)*m 10 + ((1 : ℂ)*z^2)*m 12 + ((2 : ℂ)*z^1)*m 13 + ((1 : ℂ))*m 14 + ((-1 : ℂ)*z^3)*m 16 + ((-2 : ℂ)*z^3)*m 20 + ((-1 : ℂ)*z^3)*m 22 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 14 - z^3 * m 22) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 20) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 16) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 10) + ((z^2 * m 12 - z^3 * m 6) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 6) + ((z^3 * m 0 - z^3 * m 0) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_36 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 6 8 = ((-1 : ℂ)*z^1)*m 7 + ((-1 : ℂ)*z^1)*m 9 + ((-1 : ℂ)*z^1)*m 15 + ((-1 : ℂ)*z^1)*m 17 + ((-1 : ℂ)*z^1 + (2 : ℂ)*z^2)*m 21 + ((-2 : ℂ)*z^1 + (2 : ℂ)*z^2)*m 27 + ((-1 : ℂ)*z^1)*m 28 + ((3 : ℂ)*z^1)*m 32 + ((-1 : ℂ)*z^1)*m 33 + ((1 : ℂ)*z^1)*m 34 + ((1 : ℂ))*m 36 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 36 - z^1 * m 33) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 28) + ((z^1 * m 32 - z^1 * m 27) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 34 - z^1 * m 21) + ((0 : ℂ) + ((z^2 * m 27 - z^1 * m 9) + ((z^2 * m 27 - z^1 * m 7) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 27) + ((z^2 * m 21 - z^1 * m 17) + ((z^2 * m 21 - z^1 * m 15) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_39 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 6 21 = ((-1 : ℂ)*z^1)*m 7 + ((-1 : ℂ)*z^1)*m 9 + ((-1 : ℂ)*z^1)*m 17 + ((-1 : ℂ)*z^1)*m 19 + ((-1 : ℂ)*z^1 + (2 : ℂ)*z^2)*m 21 + ((-1 : ℂ)*z^1)*m 27 + ((-2 : ℂ)*z^1 + (2 : ℂ)*z^2)*m 28 + ((3 : ℂ)*z^1)*m 32 + ((-1 : ℂ)*z^1)*m 33 + ((1 : ℂ)*z^1)*m 35 + ((1 : ℂ))*m 36 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 36 - z^1 * m 33) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 28) + ((z^1 * m 32 - z^1 * m 27) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 28) + ((0 : ℂ) + ((z^2 * m 21 - z^1 * m 19) + ((z^2 * m 21 - z^1 * m 17) + ((0 : ℂ) + ((z^1 * m 35 - z^1 * m 21) + ((0 : ℂ) + ((z^2 * m 28 - z^1 * m 9) + ((z^2 * m 28 - z^1 * m 7) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_40 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 12 13 = ((-1 : ℂ)*z^1)*m 0 + ((-2 : ℂ)*z^1)*m 6 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^3)*m 10 + ((-1 : ℂ)*z^1)*m 16 + ((-2 : ℂ)*z^1)*m 20 + ((1 : ℂ)*z^2)*m 21 + ((-1 : ℂ)*z^1)*m 22 + ((2 : ℂ)*z^2)*m 27 + ((2 : ℂ)*z^1)*m 32 + ((1 : ℂ)*z^1)*m 34 + ((1 : ℂ))*m 36 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 36 - z^1 * m 22) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 20) + ((0 : ℂ) + ((z^2 * m 21 - z^1 * m 16) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 34 - z^1 * m 10) + ((z^2 * m 27 - z^1 * m 6) + ((0 : ℂ) + ((z^2 * m 27 - z^1 * m 6) + ((z^3 * m 10 - z^1 * m 0) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_41 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 12 16 = ((-1 : ℂ)*z^2)*m 0 + ((-2 : ℂ)*z^2 + (1 : ℂ)*z^3)*m 6 + ((-1 : ℂ)*z^2)*m 10 + ((1 : ℂ)*z^2)*m 15 + ((-1 : ℂ)*z^2)*m 16 + ((2 : ℂ)*z^2)*m 17 + ((-2 : ℂ)*z^2)*m 20 + ((-1 : ℂ)*z^2)*m 22 + ((2 : ℂ)*z^1)*m 24 + ((1 : ℂ)*z^1)*m 26 + ((1 : ℂ))*m 30 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 22) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 20) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 16) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 10) + ((z^2 * m 17 - z^2 * m 6) + ((0 : ℂ) + ((z^2 * m 15 - z^2 * m 6) + ((z^3 * m 6 - z^2 * m 0) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_42 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 12 21 = ((-1 : ℂ)*z^1)*m 3 + ((-2 : ℂ)*z^1)*m 8 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^3)*m 11 + ((-1 : ℂ)*z^1)*m 16 + ((-2 : ℂ)*z^1)*m 20 + ((1 : ℂ)*z^2)*m 21 + ((-1 : ℂ)*z^1)*m 22 + ((2 : ℂ)*z^2)*m 28 + ((2 : ℂ)*z^1)*m 32 + ((1 : ℂ)*z^1)*m 35 + ((1 : ℂ))*m 36 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 36 - z^1 * m 22) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 20) + ((0 : ℂ) + ((z^2 * m 21 - z^1 * m 16) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 35 - z^1 * m 11) + ((0 : ℂ) + ((z^2 * m 28 - z^1 * m 8) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 28 - z^1 * m 8) + ((0 : ℂ) + ((z^3 * m 11 - z^1 * m 3) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_43 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 12 23 = ((-1 : ℂ)*z^2)*m 3 + ((-2 : ℂ)*z^2 + (1 : ℂ)*z^3)*m 8 + ((-1 : ℂ)*z^2)*m 11 + ((-1 : ℂ)*z^2)*m 16 + ((2 : ℂ)*z^2)*m 17 + ((1 : ℂ)*z^2)*m 19 + ((-2 : ℂ)*z^2)*m 20 + ((-1 : ℂ)*z^2)*m 22 + ((1 : ℂ)*z^1)*m 24 + ((2 : ℂ)*z^1)*m 26 + ((1 : ℂ))*m 30 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 22) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 20) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 16) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 11) + ((0 : ℂ) + ((z^2 * m 19 - z^2 * m 8) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 8) + ((0 : ℂ) + ((z^3 * m 8 - z^2 * m 3) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_45 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 1 7 = ((-1 : ℂ)*z^2)*m 2 + ((1 : ℂ)*z^3)*m 6 + ((1 : ℂ)*z^2)*m 7 + ((2 : ℂ)*z^2)*m 17 + ((2 : ℂ)*z^1 + (-2 : ℂ)*z^2)*m 18 + ((1 : ℂ)*z^2)*m 23 + ((1 : ℂ)*z^1 + (-2 : ℂ)*z^2)*m 24 + ((1 : ℂ)*z^1)*m 29 + ((1 : ℂ))*m 30 + ((-3 : ℂ)*z^2)*m 32 + ((-1 : ℂ)*z^2)*m 34 + ((-1 : ℂ)*z^2)*m 37 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 37) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 29 - z^2 * m 32) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 32) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 23 - z^2 * m 18) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 32) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 18) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 34) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 24) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 7 - z^2 * m 24) + ((0 : ℂ) + ((z^3 * m 6 - z^2 * m 2) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_46 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 1 15 = ((-1 : ℂ)*z^2)*m 2 + ((1 : ℂ)*z^3)*m 6 + ((1 : ℂ)*z^2)*m 7 + ((1 : ℂ)*z^2)*m 15 + ((2 : ℂ)*z^2)*m 17 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 18 + ((2 : ℂ)*z^1 + (-3 : ℂ)*z^2)*m 24 + ((1 : ℂ)*z^1)*m 26 + ((1 : ℂ))*m 30 + ((-3 : ℂ)*z^2)*m 32 + ((-1 : ℂ)*z^2)*m 34 + ((-1 : ℂ)*z^2)*m 37 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 37) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 32) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 32) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 32) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 18) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 34) + ((0 : ℂ) + ((z^2 * m 15 - z^2 * m 24) + ((z^2 * m 7 - z^2 * m 24) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 24) + ((0 : ℂ) + ((z^3 * m 6 - z^2 * m 2) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_47 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 1 23 = ((-1 : ℂ)*z^2)*m 5 + ((1 : ℂ)*z^3)*m 8 + ((1 : ℂ)*z^2)*m 9 + ((2 : ℂ)*z^2)*m 17 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 18 + ((1 : ℂ)*z^2)*m 19 + ((1 : ℂ)*z^1)*m 24 + ((2 : ℂ)*z^1 + (-3 : ℂ)*z^2)*m 26 + ((1 : ℂ))*m 30 + ((-3 : ℂ)*z^2)*m 32 + ((-1 : ℂ)*z^2)*m 35 + ((-1 : ℂ)*z^2)*m 37 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 37) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 35) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 32) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 26) + ((z^1 * m 18 - z^2 * m 32) + ((0 : ℂ) + ((z^2 * m 9 - z^2 * m 26) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 32) + ((0 : ℂ) + ((z^2 * m 19 - z^2 * m 26) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 18) + ((0 : ℂ) + ((z^3 * m 8 - z^2 * m 5) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_49 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 4 5 = ((-1 : ℂ)*z^1)*m 1 + ((-1 : ℂ)*z^1)*m 7 + ((1 : ℂ)*z^3)*m 10 + ((-2 : ℂ)*z^1)*m 17 + ((-2 : ℂ)*z^1 + (2 : ℂ)*z^2)*m 21 + ((-1 : ℂ)*z^1)*m 23 + ((-1 : ℂ)*z^1 + (2 : ℂ)*z^2)*m 27 + ((-1 : ℂ)*z^1)*m 31 + ((3 : ℂ)*z^1)*m 32 + ((-1 : ℂ)*z^1)*m 33 + ((1 : ℂ)*z^1)*m 34 + ((1 : ℂ))*m 36 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 36 - z^1 * m 33) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 31) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 34 - z^1 * m 21) + ((0 : ℂ) + ((z^2 * m 27 - z^1 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 21) + ((0 : ℂ) + ((z^2 * m 21 - z^1 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 27) + ((z^2 * m 21 - z^1 * m 23) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 27 - z^1 * m 7) + ((z^3 * m 10 - z^1 * m 1) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_50 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 4 6 = ((-1 : ℂ)*z^2)*m 1 + ((1 : ℂ)*z^3)*m 6 + ((1 : ℂ)*z^2)*m 15 + ((1 : ℂ)*z^1)*m 18 + ((-2 : ℂ)*z^2)*m 21 + ((-1 : ℂ)*z^2)*m 23 + ((2 : ℂ)*z^1)*m 24 + ((1 : ℂ)*z^1)*m 26 + ((-1 : ℂ)*z^2)*m 27 + ((1 : ℂ))*m 30 + ((-1 : ℂ)*z^2)*m 31 + ((-1 : ℂ)*z^2)*m 33 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 33) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 31) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 21) + ((0 : ℂ) + ((z^2 * m 15 - z^2 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 21) + ((0 : ℂ) + ((z^2 * m 7 - z^2 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 27) + ((z^2 * m 17 - z^2 * m 23) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 7) + ((z^3 * m 6 - z^2 * m 1) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_51 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 4 21 = ((-1 : ℂ)*z^1)*m 4 + ((-1 : ℂ)*z^1)*m 9 + ((1 : ℂ)*z^3)*m 11 + ((-2 : ℂ)*z^1)*m 17 + ((-2 : ℂ)*z^1 + (2 : ℂ)*z^2)*m 21 + ((-1 : ℂ)*z^1)*m 25 + ((-1 : ℂ)*z^1 + (2 : ℂ)*z^2)*m 28 + ((-1 : ℂ)*z^1)*m 31 + ((3 : ℂ)*z^1)*m 32 + ((-1 : ℂ)*z^1)*m 33 + ((1 : ℂ)*z^1)*m 35 + ((1 : ℂ))*m 36 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 36 - z^1 * m 33) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 31) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 28) + ((0 : ℂ) + ((z^2 * m 21 - z^1 * m 25) + ((z^1 * m 32 - z^1 * m 21) + ((0 : ℂ) + ((z^2 * m 21 - z^1 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 35 - z^1 * m 21) + ((0 : ℂ) + ((z^2 * m 28 - z^1 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 28 - z^1 * m 9) + ((0 : ℂ) + ((z^3 * m 11 - z^1 * m 4) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_52 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 4 23 = ((-1 : ℂ)*z^2)*m 4 + ((1 : ℂ)*z^3)*m 8 + ((1 : ℂ)*z^1)*m 18 + ((1 : ℂ)*z^2)*m 19 + ((-2 : ℂ)*z^2)*m 21 + ((1 : ℂ)*z^1)*m 24 + ((-1 : ℂ)*z^2)*m 25 + ((2 : ℂ)*z^1)*m 26 + ((-1 : ℂ)*z^2)*m 28 + ((1 : ℂ))*m 30 + ((-1 : ℂ)*z^2)*m 31 + ((-1 : ℂ)*z^2)*m 33 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 33) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 31) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 28) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 25) + ((z^1 * m 18 - z^2 * m 21) + ((0 : ℂ) + ((z^2 * m 9 - z^2 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 21) + ((0 : ℂ) + ((z^2 * m 19 - z^2 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 9) + ((0 : ℂ) + ((z^3 * m 8 - z^2 * m 4) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_53 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 6 2 = ((-1 : ℂ)*z^1)*m 1 + ((-1 : ℂ)*z^1)*m 7 + ((1 : ℂ)*z^3)*m 10 + ((-1 : ℂ)*z^1)*m 15 + ((-2 : ℂ)*z^1)*m 17 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 21 + ((-2 : ℂ)*z^1 + (3 : ℂ)*z^2)*m 27 + ((-1 : ℂ)*z^1)*m 28 + ((3 : ℂ)*z^1)*m 32 + ((-1 : ℂ)*z^1)*m 33 + ((1 : ℂ)*z^1)*m 34 + ((1 : ℂ))*m 36 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 36 - z^1 * m 33) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 34 - z^1 * m 27) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 28) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 27 - z^1 * m 17) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 21) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 27 - z^1 * m 7) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 27) + ((0 : ℂ) + ((z^2 * m 27 - z^1 * m 15) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 21 - z^1 * m 17) + ((0 : ℂ) + ((z^3 * m 10 - z^1 * m 1) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_54 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 6 3 = ((-1 : ℂ)*z^1)*m 4 + ((-1 : ℂ)*z^1)*m 9 + ((1 : ℂ)*z^3)*m 11 + ((-2 : ℂ)*z^1)*m 17 + ((-1 : ℂ)*z^1)*m 19 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 21 + ((-1 : ℂ)*z^1)*m 27 + ((-2 : ℂ)*z^1 + (3 : ℂ)*z^2)*m 28 + ((3 : ℂ)*z^1)*m 32 + ((-1 : ℂ)*z^1)*m 33 + ((1 : ℂ)*z^1)*m 35 + ((1 : ℂ))*m 36 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 36 - z^1 * m 33) + ((0 : ℂ) + ((z^1 * m 35 - z^1 * m 28) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 28) + ((0 : ℂ) + ((z^2 * m 28 - z^1 * m 19) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 21) + ((0 : ℂ) + ((z^2 * m 28 - z^1 * m 9) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 27) + ((z^2 * m 28 - z^1 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 21 - z^1 * m 17) + ((z^3 * m 11 - z^1 * m 4) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_60 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 12 0 = ((-1 : ℂ))*m 0 + ((-1 : ℂ))*m 3 + ((-2 : ℂ))*m 6 + ((-2 : ℂ))*m 8 + ((-1 : ℂ))*m 10 + ((-1 : ℂ))*m 11 + ((-1 : ℂ))*m 16 + ((-2 : ℂ))*m 20 + ((-1 : ℂ) + (2 : ℂ)*z^3)*m 22 + ((5 : ℂ)*z^2)*m 33 + ((4 : ℂ)*z^1)*m 37 + ((1 : ℂ))*m 38 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 38 - z^0 * m 22) + ((0 : ℂ) + ((z^1 * m 37 - z^0 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 37 - z^0 * m 20) + ((0 : ℂ) + ((z^2 * m 33 - z^0 * m 16) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 37 - z^0 * m 11) + ((0 : ℂ) + ((z^2 * m 33 - z^0 * m 8) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 33 - z^0 * m 8) + ((0 : ℂ) + ((z^3 * m 22 - z^0 * m 3) + ((z^1 * m 37 - z^0 * m 10) + ((z^2 * m 33 - z^0 * m 6) + ((0 : ℂ) + ((z^2 * m 33 - z^0 * m 6) + ((z^3 * m 22 - z^0 * m 0) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_65 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 12 14 = ((-1 : ℂ)*z^2)*m 0 + ((-2 : ℂ)*z^2 + (1 : ℂ)*z^3)*m 6 + ((1 : ℂ)*z^2)*m 7 + ((-1 : ℂ)*z^2)*m 10 + ((-1 : ℂ)*z^2)*m 16 + ((1 : ℂ)*z^2)*m 17 + ((1 : ℂ)*z^1)*m 18 + ((-2 : ℂ)*z^2)*m 20 + ((-1 : ℂ)*z^2)*m 22 + ((1 : ℂ)*z^2)*m 23 + ((1 : ℂ)*z^1)*m 24 + ((1 : ℂ)*z^1)*m 29 + ((1 : ℂ))*m 30 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 22) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 20) + ((0 : ℂ) + ((z^2 * m 7 - z^2 * m 16) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 29 - z^2 * m 10) + ((z^2 * m 23 - z^2 * m 6) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 6) + ((z^3 * m 6 - z^2 * m 0) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_67 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 0 1 = ((1 : ℂ)*z^3)*m 10 + ((1 : ℂ)*z^3)*m 11 + ((-4 : ℂ)*z^1)*m 14 + ((2 : ℂ)*z^3)*m 20 + ((3 : ℂ)*z^2)*m 21 + ((3 : ℂ)*z^2)*m 27 + ((3 : ℂ)*z^2)*m 28 + ((-10 : ℂ)*z^1)*m 30 + ((1 : ℂ)*z^2)*m 31 + ((4 : ℂ)*z^1)*m 32 + ((1 : ℂ)*z^1)*m 34 + ((1 : ℂ)*z^1)*m 35 + ((1 : ℂ) + (-6 : ℂ)*z^1)*m 36 + ((-1 : ℂ)*z^1)*m 38 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 36 - z^1 * m 38) + ((0 : ℂ) + ((z^1 * m 34 - z^1 * m 36) + ((z^1 * m 32 - z^1 * m 36) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 36) + ((0 : ℂ) + ((z^2 * m 27 - z^1 * m 30) + ((z^1 * m 32 - z^1 * m 36) + ((0 : ℂ) + ((z^2 * m 27 - z^1 * m 30) + ((z^2 * m 21 - z^1 * m 30) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 36) + ((0 : ℂ) + ((z^2 * m 27 - z^1 * m 30) + ((z^2 * m 21 - z^1 * m 30) + ((0 : ℂ) + ((z^2 * m 21 - z^1 * m 30) + ((0 : ℂ) + ((z^3 * m 10 - z^1 * m 14) + ((z^1 * m 35 - z^1 * m 36) + ((z^2 * m 31 - z^1 * m 30) + ((z^2 * m 28 - z^1 * m 30) + ((z^2 * m 28 - z^1 * m 30) + ((z^3 * m 20 - z^1 * m 14) + ((z^2 * m 28 - z^1 * m 30) + ((z^3 * m 20 - z^1 * m 14) + ((z^3 * m 11 - z^1 * m 14) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_68 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 0 6 = ((1 : ℂ)*z^3)*m 6 + ((1 : ℂ)*z^2)*m 7 + ((1 : ℂ)*z^3)*m 8 + ((1 : ℂ)*z^2)*m 9 + ((-2 : ℂ)*z^2)*m 14 + ((1 : ℂ)*z^2)*m 15 + ((3 : ℂ)*z^2)*m 17 + ((1 : ℂ)*z^1)*m 18 + ((1 : ℂ)*z^2)*m 19 + ((2 : ℂ)*z^1)*m 24 + ((2 : ℂ)*z^1)*m 26 + ((1 : ℂ) + (-7 : ℂ)*z^2)*m 30 + ((-5 : ℂ)*z^2)*m 36 + ((-1 : ℂ)*z^2)*m 38 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 38) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 36) + ((z^1 * m 26 - z^2 * m 36) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 36) + ((0 : ℂ) + ((z^2 * m 15 - z^2 * m 30) + ((z^2 * m 17 - z^2 * m 30) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 36) + ((0 : ℂ) + ((z^2 * m 7 - z^2 * m 30) + ((z^2 * m 9 - z^2 * m 30) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 36) + ((z^2 * m 17 - z^2 * m 30) + ((z^2 * m 19 - z^2 * m 30) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 30) + ((z^3 * m 6 - z^2 * m 14) + ((z^3 * m 8 - z^2 * m 14) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_69 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 1 0 = ((-1 : ℂ))*m 2 + ((-1 : ℂ))*m 5 + ((-2 : ℂ))*m 13 + ((-3 : ℂ))*m 18 + ((4 : ℂ)*z^3)*m 22 + ((-3 : ℂ))*m 24 + ((-3 : ℂ))*m 26 + ((-1 : ℂ))*m 29 + ((-4 : ℂ))*m 32 + ((10 : ℂ)*z^2)*m 33 + ((-1 : ℂ))*m 34 + ((-1 : ℂ))*m 35 + ((-1 : ℂ) + (6 : ℂ)*z^1)*m 37 + ((1 : ℂ))*m 38 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 38 - z^0 * m 37) + ((0 : ℂ) + ((z^1 * m 37 - z^0 * m 35) + ((z^1 * m 37 - z^0 * m 32) + ((0 : ℂ) + ((z^1 * m 37 - z^0 * m 32) + ((0 : ℂ) + ((z^2 * m 33 - z^0 * m 26) + ((z^1 * m 37 - z^0 * m 32) + ((0 : ℂ) + ((z^2 * m 33 - z^0 * m 26) + ((z^2 * m 33 - z^0 * m 18) + ((0 : ℂ) + ((z^1 * m 37 - z^0 * m 32) + ((0 : ℂ) + ((z^2 * m 33 - z^0 * m 26) + ((z^2 * m 33 - z^0 * m 18) + ((0 : ℂ) + ((z^2 * m 33 - z^0 * m 18) + ((0 : ℂ) + ((z^3 * m 22 - z^0 * m 5) + ((z^1 * m 37 - z^0 * m 34) + ((z^2 * m 33 - z^0 * m 29) + ((z^2 * m 33 - z^0 * m 24) + ((z^2 * m 33 - z^0 * m 24) + ((z^3 * m 22 - z^0 * m 13) + ((z^2 * m 33 - z^0 * m 24) + ((z^3 * m 22 - z^0 * m 13) + ((z^3 * m 22 - z^0 * m 2) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_74 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 1 16 = ((1 : ℂ)*z^3)*m 6 + ((1 : ℂ)*z^3)*m 8 + ((-2 : ℂ)*z^2)*m 13 + ((1 : ℂ)*z^2)*m 15 + ((3 : ℂ)*z^2)*m 17 + ((1 : ℂ)*z^2)*m 19 + ((2 : ℂ)*z^1 + (-2 : ℂ)*z^2)*m 24 + ((2 : ℂ)*z^1 + (-2 : ℂ)*z^2)*m 26 + ((-1 : ℂ)*z^2)*m 29 + ((1 : ℂ))*m 30 + ((-2 : ℂ)*z^2)*m 32 + ((-1 : ℂ)*z^2)*m 34 + ((-1 : ℂ)*z^2)*m 35 + ((-1 : ℂ)*z^2)*m 37 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 37) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 35) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 32) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 26) + ((z^1 * m 26 - z^2 * m 32) + ((0 : ℂ) + ((z^2 * m 19 - z^2 * m 26) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 34) + ((z^2 * m 17 - z^2 * m 29) + ((0 : ℂ) + ((z^2 * m 15 - z^2 * m 24) + ((z^3 * m 6 - z^2 * m 13) + ((z^2 * m 17 - z^2 * m 24) + ((z^3 * m 8 - z^2 * m 13) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_77 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 6 0 = ((-1 : ℂ))*m 1 + ((-1 : ℂ))*m 4 + ((-1 : ℂ))*m 7 + ((-1 : ℂ))*m 9 + ((-1 : ℂ))*m 15 + ((-3 : ℂ))*m 17 + ((-1 : ℂ))*m 19 + ((-1 : ℂ))*m 21 + ((2 : ℂ)*z^3)*m 22 + ((-2 : ℂ))*m 27 + ((-2 : ℂ))*m 28 + ((-1 : ℂ) + (7 : ℂ)*z^2)*m 33 + ((5 : ℂ)*z^1)*m 37 + ((1 : ℂ))*m 38 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 38 - z^0 * m 33) + ((0 : ℂ) + ((z^1 * m 37 - z^0 * m 28) + ((z^1 * m 37 - z^0 * m 27) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 37 - z^0 * m 28) + ((0 : ℂ) + ((z^2 * m 33 - z^0 * m 19) + ((z^2 * m 33 - z^0 * m 17) + ((0 : ℂ) + ((z^1 * m 37 - z^0 * m 21) + ((0 : ℂ) + ((z^2 * m 33 - z^0 * m 9) + ((z^2 * m 33 - z^0 * m 7) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 37 - z^0 * m 27) + ((z^2 * m 33 - z^0 * m 17) + ((z^2 * m 33 - z^0 * m 15) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 33 - z^0 * m 17) + ((z^3 * m 22 - z^0 * m 4) + ((z^3 * m 22 - z^0 * m 1) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_78 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 6 13 = ((-1 : ℂ)*z^1)*m 1 + ((-1 : ℂ)*z^1)*m 4 + ((-1 : ℂ)*z^1)*m 15 + ((-3 : ℂ)*z^1)*m 17 + ((-1 : ℂ)*z^1)*m 19 + ((2 : ℂ)*z^3)*m 20 + ((-2 : ℂ)*z^1 + (2 : ℂ)*z^2)*m 27 + ((-2 : ℂ)*z^1 + (2 : ℂ)*z^2)*m 28 + ((1 : ℂ)*z^2)*m 31 + ((2 : ℂ)*z^1)*m 32 + ((-1 : ℂ)*z^1)*m 33 + ((1 : ℂ)*z^1)*m 34 + ((1 : ℂ)*z^1)*m 35 + ((1 : ℂ))*m 36 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 36 - z^1 * m 33) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 28) + ((z^1 * m 32 - z^1 * m 27) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 35 - z^1 * m 28) + ((0 : ℂ) + ((z^2 * m 28 - z^1 * m 19) + ((z^2 * m 28 - z^1 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 34 - z^1 * m 27) + ((z^2 * m 27 - z^1 * m 17) + ((z^2 * m 27 - z^1 * m 15) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 31 - z^1 * m 17) + ((z^3 * m 20 - z^1 * m 4) + ((z^3 * m 20 - z^1 * m 1) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_80 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 6 19 = ((1 : ℂ)*z^3)*m 0 + ((2 : ℂ)*z^2 + (-1 : ℂ)*z^3)*m 1 + ((1 : ℂ)*z^1)*m 2 + ((1 : ℂ)*z^3)*m 3 + ((2 : ℂ)*z^2 + (-1 : ℂ)*z^3)*m 4 + ((1 : ℂ)*z^1)*m 5 + ((1 : ℂ)*z^2)*m 12 + ((2 : ℂ)*z^1)*m 13 + ((1 : ℂ))*m 14 + ((-1 : ℂ)*z^3)*m 15 + ((-3 : ℂ)*z^3)*m 17 + ((-1 : ℂ)*z^3)*m 19 + ((-2 : ℂ)*z^3)*m 27 + ((-2 : ℂ)*z^3)*m 28 + ((-1 : ℂ)*z^3)*m 33 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 14 - z^3 * m 33) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 28) + ((z^1 * m 5 - z^3 * m 27) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 28) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 19) + ((z^2 * m 4 - z^3 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 27) + ((z^2 * m 1 - z^3 * m 17) + ((z^2 * m 4 - z^3 * m 15) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 12 - z^3 * m 17) + ((z^3 * m 0 - z^3 * m 4) + ((z^3 * m 3 - z^3 * m 1) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_81 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 12 9 = ((-1 : ℂ)*z^2)*m 0 + ((-1 : ℂ)*z^2)*m 3 + ((-2 : ℂ)*z^2 + (1 : ℂ)*z^3)*m 6 + ((-2 : ℂ)*z^2 + (1 : ℂ)*z^3)*m 8 + ((-1 : ℂ)*z^2)*m 10 + ((-1 : ℂ)*z^2)*m 11 + ((1 : ℂ)*z^2)*m 15 + ((-1 : ℂ)*z^2)*m 16 + ((3 : ℂ)*z^2)*m 17 + ((1 : ℂ)*z^2)*m 19 + ((-2 : ℂ)*z^2)*m 20 + ((-1 : ℂ)*z^2)*m 22 + ((2 : ℂ)*z^1)*m 24 + ((2 : ℂ)*z^1)*m 26 + ((1 : ℂ))*m 30 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 22) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 20) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 16) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 11) + ((0 : ℂ) + ((z^2 * m 15 - z^2 * m 8) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 8) + ((0 : ℂ) + ((z^3 * m 6 - z^2 * m 3) + ((z^1 * m 26 - z^2 * m 10) + ((z^2 * m 17 - z^2 * m 6) + ((0 : ℂ) + ((z^2 * m 19 - z^2 * m 6) + ((z^3 * m 8 - z^2 * m 0) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_82 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 0 4 = ((1 : ℂ)*z^3)*m 6 + ((1 : ℂ)*z^2)*m 7 + ((1 : ℂ)*z^3)*m 8 + ((1 : ℂ)*z^2)*m 9 + ((-3 : ℂ)*z^2)*m 14 + ((1 : ℂ)*z^3)*m 16 + ((3 : ℂ)*z^2)*m 17 + ((2 : ℂ)*z^1)*m 18 + ((1 : ℂ)*z^2)*m 23 + ((1 : ℂ)*z^1)*m 24 + ((1 : ℂ)*z^2)*m 25 + ((1 : ℂ)*z^1)*m 26 + ((1 : ℂ)*z^1)*m 29 + ((1 : ℂ) + (-7 : ℂ)*z^2)*m 30 + ((-5 : ℂ)*z^2)*m 36 + ((-1 : ℂ)*z^2)*m 38 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 38) + ((0 : ℂ) + ((z^1 * m 29 - z^2 * m 36) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 36) + ((0 : ℂ) + ((z^2 * m 23 - z^2 * m 30) + ((z^1 * m 18 - z^2 * m 36) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 30) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 36) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 30) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 7 - z^2 * m 30) + ((0 : ℂ) + ((z^3 * m 6 - z^2 * m 14) + ((z^1 * m 26 - z^2 * m 36) + ((z^2 * m 25 - z^2 * m 30) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 30) + ((z^3 * m 16 - z^2 * m 14) + ((z^2 * m 9 - z^2 * m 30) + ((z^3 * m 8 - z^2 * m 14) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_85 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 4 0 = ((-1 : ℂ))*m 1 + ((-1 : ℂ))*m 4 + ((-1 : ℂ))*m 7 + ((-1 : ℂ))*m 9 + ((-1 : ℂ))*m 12 + ((-3 : ℂ))*m 17 + ((-2 : ℂ))*m 21 + ((3 : ℂ)*z^3)*m 22 + ((-1 : ℂ))*m 23 + ((-1 : ℂ))*m 25 + ((-1 : ℂ))*m 27 + ((-1 : ℂ))*m 28 + ((-1 : ℂ))*m 31 + ((-1 : ℂ) + (7 : ℂ)*z^2)*m 33 + ((5 : ℂ)*z^1)*m 37 + ((1 : ℂ))*m 38 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 38 - z^0 * m 33) + ((0 : ℂ) + ((z^1 * m 37 - z^0 * m 31) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 37 - z^0 * m 28) + ((0 : ℂ) + ((z^2 * m 33 - z^0 * m 25) + ((z^1 * m 37 - z^0 * m 21) + ((0 : ℂ) + ((z^2 * m 33 - z^0 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 37 - z^0 * m 21) + ((0 : ℂ) + ((z^2 * m 33 - z^0 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 33 - z^0 * m 9) + ((0 : ℂ) + ((z^3 * m 22 - z^0 * m 4) + ((z^1 * m 37 - z^0 * m 27) + ((z^2 * m 33 - z^0 * m 23) + ((0 : ℂ) + ((z^2 * m 33 - z^0 * m 17) + ((z^3 * m 22 - z^0 * m 12) + ((z^2 * m 33 - z^0 * m 7) + ((z^3 * m 22 - z^0 * m 1) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_87 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 12 3 = ((-1 : ℂ)*z^1)*m 0 + ((-1 : ℂ)*z^1)*m 3 + ((-2 : ℂ)*z^1)*m 6 + ((-2 : ℂ)*z^1)*m 8 + ((-1 : ℂ)*z^1)*m 10 + ((-1 : ℂ)*z^1)*m 11 + ((-1 : ℂ)*z^1)*m 16 + ((-2 : ℂ)*z^1 + (2 : ℂ)*z^3)*m 20 + ((-1 : ℂ)*z^1)*m 22 + ((2 : ℂ)*z^2)*m 27 + ((2 : ℂ)*z^2)*m 28 + ((1 : ℂ)*z^2)*m 31 + ((2 : ℂ)*z^1)*m 32 + ((1 : ℂ)*z^1)*m 34 + ((1 : ℂ)*z^1)*m 35 + ((1 : ℂ))*m 36 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 36 - z^1 * m 22) + ((0 : ℂ) + ((z^1 * m 35 - z^1 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 34 - z^1 * m 20) + ((0 : ℂ) + ((z^2 * m 31 - z^1 * m 16) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 11) + ((0 : ℂ) + ((z^2 * m 28 - z^1 * m 8) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 27 - z^1 * m 8) + ((0 : ℂ) + ((z^3 * m 20 - z^1 * m 3) + ((z^1 * m 32 - z^1 * m 10) + ((z^2 * m 28 - z^1 * m 6) + ((0 : ℂ) + ((z^2 * m 27 - z^1 * m 6) + ((z^3 * m 20 - z^1 * m 0) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_89 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 1 12 = ((1 : ℂ)*z^3)*m 0 + ((2 : ℂ)*z^2)*m 1 + ((1 : ℂ)*z^1)*m 2 + ((1 : ℂ)*z^3)*m 3 + ((2 : ℂ)*z^2)*m 4 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^3)*m 5 + ((1 : ℂ)*z^2)*m 12 + ((2 : ℂ)*z^1 + (-1 : ℂ)*z^3)*m 13 + ((1 : ℂ))*m 14 + ((-1 : ℂ)*z^3)*m 18 + ((-1 : ℂ)*z^3)*m 24 + ((-2 : ℂ)*z^3)*m 26 + ((-1 : ℂ)*z^3)*m 29 + ((-2 : ℂ)*z^3)*m 32 + ((-1 : ℂ)*z^3)*m 34 + ((-1 : ℂ)*z^3)*m 35 + ((-1 : ℂ)*z^3)*m 37 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 14 - z^3 * m 37) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 35) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 32) + ((0 : ℂ) + ((z^2 * m 12 - z^3 * m 26) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 32) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 26) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 18) + ((0 : ℂ) + ((z^3 * m 0 - z^3 * m 5) + ((z^1 * m 5 - z^3 * m 34) + ((z^2 * m 4 - z^3 * m 29) + ((0 : ℂ) + ((z^2 * m 4 - z^3 * m 24) + ((z^3 * m 3 - z^3 * m 13) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_94 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 12 1 = ((-1 : ℂ)*z^1)*m 0 + ((-1 : ℂ)*z^1)*m 3 + ((-2 : ℂ)*z^1)*m 6 + ((-2 : ℂ)*z^1)*m 8 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^3)*m 10 + ((-1 : ℂ)*z^1)*m 11 + ((-1 : ℂ)*z^1)*m 16 + ((-2 : ℂ)*z^1 + (1 : ℂ)*z^3)*m 20 + ((1 : ℂ)*z^2)*m 21 + ((-1 : ℂ)*z^1)*m 22 + ((2 : ℂ)*z^2)*m 27 + ((1 : ℂ)*z^2)*m 28 + ((1 : ℂ)*z^2)*m 31 + ((2 : ℂ)*z^1)*m 32 + ((1 : ℂ)*z^1)*m 34 + ((1 : ℂ)*z^1)*m 35 + ((1 : ℂ))*m 36 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 36 - z^1 * m 22) + ((0 : ℂ) + ((z^1 * m 34 - z^1 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 20) + ((0 : ℂ) + ((z^2 * m 27 - z^1 * m 16) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 11) + ((0 : ℂ) + ((z^2 * m 27 - z^1 * m 8) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 21 - z^1 * m 8) + ((0 : ℂ) + ((z^3 * m 10 - z^1 * m 3) + ((z^1 * m 35 - z^1 * m 10) + ((z^2 * m 31 - z^1 * m 6) + ((0 : ℂ) + ((z^2 * m 28 - z^1 * m 6) + ((z^3 * m 20 - z^1 * m 0) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem globalLinear7_row_95 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 12 8 = ((-1 : ℂ)*z^1)*m 0 + ((-1 : ℂ)*z^1)*m 3 + ((-2 : ℂ)*z^1)*m 6 + ((-2 : ℂ)*z^1)*m 8 + ((-1 : ℂ)*z^1)*m 10 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^3)*m 11 + ((-1 : ℂ)*z^1)*m 16 + ((-2 : ℂ)*z^1 + (1 : ℂ)*z^3)*m 20 + ((1 : ℂ)*z^2)*m 21 + ((-1 : ℂ)*z^1)*m 22 + ((1 : ℂ)*z^2)*m 27 + ((2 : ℂ)*z^2)*m 28 + ((1 : ℂ)*z^2)*m 31 + ((2 : ℂ)*z^1)*m 32 + ((1 : ℂ)*z^1)*m 34 + ((1 : ℂ)*z^1)*m 35 + ((1 : ℂ))*m 36 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 36 - z^1 * m 22) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 35 - z^1 * m 20) + ((0 : ℂ) + ((z^2 * m 28 - z^1 * m 16) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 34 - z^1 * m 11) + ((0 : ℂ) + ((z^2 * m 27 - z^1 * m 8) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 31 - z^1 * m 8) + ((0 : ℂ) + ((z^3 * m 20 - z^1 * m 3) + ((z^1 * m 32 - z^1 * m 10) + ((z^2 * m 21 - z^1 * m 6) + ((0 : ℂ) + ((z^2 * m 28 - z^1 * m 6) + ((z^3 * m 11 - z^1 * m 0) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

/-- A linear combination of canonical transfer and the two shifts, in
monomial coordinates, before imposing the actual multiplicative identities. -/
noncomputable def globalCandidate7 (z b x u : ℂ) : Fin 39 → ℂ :=
  ![((-1 : ℂ))*b + ((-1 : ℂ) + (1 : ℂ)*z^1 + (1 : ℂ)*z^3)*x + ((1 : ℂ))*u,((1 : ℂ)*z^3)*x,((1 : ℂ)*z^3)*x,((1 : ℂ))*b + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^3)*x,((1 : ℂ)*z^3)*x,((1 : ℂ)*z^3)*x,((1 : ℂ)*z^2)*x,((1 : ℂ)*z^2)*x,((1 : ℂ)*z^2)*x,((1 : ℂ)*z^2)*x,((1 : ℂ)*z^1)*x,((1 : ℂ)*z^1)*x,((1 : ℂ)*z^3)*x,((1 : ℂ)*z^3)*x,((1 : ℂ)*z^3)*x,((-1 : ℂ))*b + ((-1 : ℂ) + (1 : ℂ)*z^1 + (1 : ℂ)*z^2)*x + ((1 : ℂ))*u,((1 : ℂ)*z^2)*x,((1 : ℂ)*z^2)*x,((1 : ℂ)*z^2)*x,((1 : ℂ))*b + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*x,((1 : ℂ)*z^1)*x,((1 : ℂ)*z^1)*x,((1 : ℂ))*x,((-1 : ℂ))*b + ((-1 : ℂ) + (1 : ℂ)*z^1 + (1 : ℂ)*z^2)*x + ((1 : ℂ))*u,((1 : ℂ)*z^2)*x,((1 : ℂ))*b + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*x,((1 : ℂ)*z^2)*x,((1 : ℂ)*z^1)*x,((1 : ℂ)*z^1)*x,((1 : ℂ)*z^2)*x,((1 : ℂ)*z^2)*x,((1 : ℂ)*z^1)*x,((1 : ℂ)*z^1)*x,((1 : ℂ))*x,((-1 : ℂ))*b + ((-1 : ℂ) + (2 : ℂ)*z^1)*x + ((1 : ℂ))*u,((1 : ℂ))*b,((1 : ℂ)*z^1)*x,((1 : ℂ))*x,((1 : ℂ))*u]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_13 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 4 27 = ((1 : ℂ)*z^2)*m 4 + ((1 : ℂ)*z^1)*m 5 + ((-1 : ℂ)*z^3)*m 9 + ((1 : ℂ)*z^1)*m 13 + ((1 : ℂ))*m 14 + ((-1 : ℂ)*z^3)*m 21 + ((-1 : ℂ)*z^3)*m 28 + ((-1 : ℂ)*z^3)*m 33 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 14 - z^3 * m 33) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 5 - z^3 * m 28) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 21) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 4 - z^3 * m 9) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_16 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 6 16 = ((-1 : ℂ)*z^2)*m 4 + ((1 : ℂ)*z^3)*m 8 + ((1 : ℂ)*z^1)*m 24 + ((2 : ℂ)*z^1)*m 26 + ((-1 : ℂ)*z^2)*m 27 + ((-2 : ℂ)*z^2)*m 28 + ((1 : ℂ))*m 30 + ((-1 : ℂ)*z^2)*m 33 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 33) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 28) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 28) + ((0 : ℂ) + ((z^2 * m 19 - z^2 * m 19) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 27) + ((z^2 * m 17 - z^2 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 17) + ((z^3 * m 8 - z^2 * m 4) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_19 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 12 19 = ((1 : ℂ)*z^2)*m 1 + ((1 : ℂ)*z^1)*m 2 + ((-1 : ℂ)*z^3)*m 6 + ((-1 : ℂ)*z^3)*m 10 + ((1 : ℂ)*z^1)*m 13 + ((1 : ℂ))*m 14 + ((-1 : ℂ)*z^3)*m 20 + ((-1 : ℂ)*z^3)*m 22 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 14 - z^3 * m 22) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 10) + ((z^2 * m 1 - z^3 * m 6) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_22 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 1 22 = ((1 : ℂ)*z^2)*m 7 + ((1 : ℂ)*z^2)*m 9 + ((1 : ℂ)*z^2)*m 17 + ((2 : ℂ)*z^1 + (-3 : ℂ)*z^2)*m 18 + ((1 : ℂ)*z^1)*m 24 + ((1 : ℂ)*z^1)*m 26 + ((1 : ℂ))*m 30 + ((-4 : ℂ)*z^2)*m 32 + ((-1 : ℂ)*z^2)*m 37 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 37) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 32) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 32) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 32) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 7 - z^2 * m 18) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 32) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 18) + ((0 : ℂ) + ((z^2 * m 9 - z^2 * m 18) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_23 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 1 25 = ((1 : ℂ)*z^2)*m 1 + ((1 : ℂ)*z^1)*m 2 + ((1 : ℂ)*z^2)*m 4 + ((1 : ℂ)*z^1)*m 5 + ((1 : ℂ)*z^1)*m 13 + ((1 : ℂ))*m 14 + ((-2 : ℂ)*z^3)*m 18 + ((-3 : ℂ)*z^3)*m 32 + ((-1 : ℂ)*z^3)*m 37 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 14 - z^3 * m 37) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 32) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 32) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 18) + ((0 : ℂ) + ((z^1 * m 5 - z^3 * m 32) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 4 - z^3 * m 18) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_32 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 1 10 = ((1 : ℂ)*z^2)*m 7 + ((1 : ℂ)*z^2)*m 9 + ((1 : ℂ)*z^2)*m 15 + ((1 : ℂ)*z^2)*m 17 + ((1 : ℂ)*z^1 + (-2 : ℂ)*z^2)*m 18 + ((2 : ℂ)*z^1 + (-2 : ℂ)*z^2)*m 24 + ((1 : ℂ)*z^1)*m 26 + ((1 : ℂ))*m 30 + ((-3 : ℂ)*z^2)*m 32 + ((-1 : ℂ)*z^2)*m 34 + ((-1 : ℂ)*z^2)*m 37 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 37) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 32) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 32) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 32) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 15 - z^2 * m 18) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 18) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 34) + ((0 : ℂ) + ((z^2 * m 7 - z^2 * m 24) + ((z^2 * m 9 - z^2 * m 24) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_33 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 1 20 = ((1 : ℂ)*z^3)*m 0 + ((2 : ℂ)*z^2)*m 1 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^3)*m 2 + ((1 : ℂ)*z^2)*m 12 + ((2 : ℂ)*z^1)*m 13 + ((1 : ℂ))*m 14 + ((-1 : ℂ)*z^3)*m 18 + ((-2 : ℂ)*z^3)*m 24 + ((-2 : ℂ)*z^3)*m 32 + ((-1 : ℂ)*z^3)*m 34 + ((-1 : ℂ)*z^3)*m 37 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 14 - z^3 * m 37) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 32) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 32) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 12 - z^3 * m 18) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 34) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 24) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 24) + ((0 : ℂ) + ((z^3 * m 0 - z^3 * m 2) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_34 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 1 24 = ((1 : ℂ)*z^2)*m 7 + ((1 : ℂ)*z^2)*m 9 + ((1 : ℂ)*z^2)*m 17 + ((1 : ℂ)*z^1 + (-2 : ℂ)*z^2)*m 18 + ((1 : ℂ)*z^2)*m 19 + ((1 : ℂ)*z^1)*m 24 + ((2 : ℂ)*z^1 + (-2 : ℂ)*z^2)*m 26 + ((1 : ℂ))*m 30 + ((-3 : ℂ)*z^2)*m 32 + ((-1 : ℂ)*z^2)*m 35 + ((-1 : ℂ)*z^2)*m 37 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 37) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 35) + ((z^1 * m 26 - z^2 * m 32) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 32) + ((0 : ℂ) + ((z^2 * m 7 - z^2 * m 26) + ((z^2 * m 17 - z^2 * m 18) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 32) + ((0 : ℂ) + ((z^2 * m 9 - z^2 * m 26) + ((z^2 * m 19 - z^2 * m 18) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_35 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 1 28 = ((1 : ℂ)*z^3)*m 3 + ((2 : ℂ)*z^2)*m 4 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^3)*m 5 + ((1 : ℂ)*z^2)*m 12 + ((2 : ℂ)*z^1)*m 13 + ((1 : ℂ))*m 14 + ((-1 : ℂ)*z^3)*m 18 + ((-2 : ℂ)*z^3)*m 26 + ((-2 : ℂ)*z^3)*m 32 + ((-1 : ℂ)*z^3)*m 35 + ((-1 : ℂ)*z^3)*m 37 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 14 - z^3 * m 37) + ((0 : ℂ) + ((z^1 * m 5 - z^3 * m 35) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 32) + ((0 : ℂ) + ((z^2 * m 4 - z^3 * m 26) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 32) + ((0 : ℂ) + ((z^2 * m 4 - z^3 * m 26) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 12 - z^3 * m 18) + ((0 : ℂ) + ((z^3 * m 3 - z^3 * m 5) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_37 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 6 17 = ((1 : ℂ)*z^3)*m 3 + ((2 : ℂ)*z^2 + (-1 : ℂ)*z^3)*m 4 + ((1 : ℂ)*z^1)*m 5 + ((1 : ℂ)*z^2)*m 12 + ((2 : ℂ)*z^1)*m 13 + ((1 : ℂ))*m 14 + ((-2 : ℂ)*z^3)*m 17 + ((-1 : ℂ)*z^3)*m 19 + ((-1 : ℂ)*z^3)*m 27 + ((-2 : ℂ)*z^3)*m 28 + ((-1 : ℂ)*z^3)*m 33 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 14 - z^3 * m 33) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 28) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 5 - z^3 * m 28) + ((0 : ℂ) + ((z^2 * m 4 - z^3 * m 19) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 27) + ((z^2 * m 12 - z^3 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 4 - z^3 * m 17) + ((z^3 * m 3 - z^3 * m 4) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_38 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 6 20 = ((1 : ℂ)*z^3)*m 0 + ((2 : ℂ)*z^2 + (-1 : ℂ)*z^3)*m 1 + ((1 : ℂ)*z^1)*m 2 + ((1 : ℂ)*z^2)*m 12 + ((2 : ℂ)*z^1)*m 13 + ((1 : ℂ))*m 14 + ((-1 : ℂ)*z^3)*m 15 + ((-2 : ℂ)*z^3)*m 17 + ((-2 : ℂ)*z^3)*m 27 + ((-1 : ℂ)*z^3)*m 28 + ((-1 : ℂ)*z^3)*m 33 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 14 - z^3 * m 33) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 27) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 28) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 12 - z^3 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 27) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 15) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 17) + ((0 : ℂ) + ((z^3 * m 0 - z^3 * m 1) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_44 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 0 12 = ((1 : ℂ)*z^3)*m 0 + ((2 : ℂ)*z^2)*m 1 + ((1 : ℂ)*z^1)*m 2 + ((1 : ℂ)*z^3)*m 3 + ((2 : ℂ)*z^2)*m 4 + ((1 : ℂ)*z^1)*m 5 + ((1 : ℂ)*z^2)*m 12 + ((2 : ℂ)*z^1)*m 13 + ((1 : ℂ) + (-2 : ℂ)*z^3)*m 14 + ((-5 : ℂ)*z^3)*m 30 + ((-4 : ℂ)*z^3)*m 36 + ((-1 : ℂ)*z^3)*m 38 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 14 - z^3 * m 38) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 36) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 36) + ((0 : ℂ) + ((z^2 * m 12 - z^3 * m 30) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 36) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 30) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 30) + ((0 : ℂ) + ((z^3 * m 0 - z^3 * m 14) + ((z^1 * m 5 - z^3 * m 36) + ((z^2 * m 4 - z^3 * m 30) + ((0 : ℂ) + ((z^2 * m 4 - z^3 * m 30) + ((z^3 * m 3 - z^3 * m 14) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_48 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 1 26 = ((-1 : ℂ)*z^2)*m 5 + ((1 : ℂ)*z^3)*m 8 + ((1 : ℂ)*z^2)*m 9 + ((2 : ℂ)*z^2)*m 17 + ((2 : ℂ)*z^1 + (-2 : ℂ)*z^2)*m 18 + ((1 : ℂ)*z^2)*m 25 + ((1 : ℂ)*z^1 + (-2 : ℂ)*z^2)*m 26 + ((1 : ℂ)*z^1)*m 29 + ((1 : ℂ))*m 30 + ((-3 : ℂ)*z^2)*m 32 + ((-1 : ℂ)*z^2)*m 35 + ((-1 : ℂ)*z^2)*m 37 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 37) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 35) + ((z^1 * m 18 - z^2 * m 32) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 32) + ((0 : ℂ) + ((z^2 * m 9 - z^2 * m 26) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 29 - z^2 * m 32) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 26) + ((z^2 * m 17 - z^2 * m 18) + ((0 : ℂ) + ((z^2 * m 25 - z^2 * m 18) + ((0 : ℂ) + ((z^3 * m 8 - z^2 * m 5) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_58 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 6 12 = ((1 : ℂ)*z^2)*m 1 + ((1 : ℂ)*z^1)*m 2 + ((1 : ℂ)*z^2)*m 4 + ((1 : ℂ)*z^1)*m 5 + ((-1 : ℂ)*z^3)*m 9 + ((1 : ℂ)*z^1)*m 13 + ((1 : ℂ))*m 14 + ((-1 : ℂ)*z^3)*m 17 + ((-1 : ℂ)*z^3)*m 21 + ((-1 : ℂ)*z^3)*m 27 + ((-1 : ℂ)*z^3)*m 28 + ((-1 : ℂ)*z^3)*m 33 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 14 - z^3 * m 33) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 28) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 21) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 9) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 5 - z^3 * m 27) + ((z^2 * m 4 - z^3 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_59 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 6 25 = ((1 : ℂ)*z^2)*m 1 + ((1 : ℂ)*z^1)*m 2 + ((1 : ℂ)*z^2)*m 4 + ((1 : ℂ)*z^1)*m 5 + ((-1 : ℂ)*z^3)*m 7 + ((1 : ℂ)*z^1)*m 13 + ((1 : ℂ))*m 14 + ((-1 : ℂ)*z^3)*m 17 + ((-1 : ℂ)*z^3)*m 21 + ((-1 : ℂ)*z^3)*m 27 + ((-1 : ℂ)*z^3)*m 28 + ((-1 : ℂ)*z^3)*m 33 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 14 - z^3 * m 33) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 27) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 28) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 17) + ((0 : ℂ) + ((z^1 * m 5 - z^3 * m 21) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 4 - z^3 * m 7) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_61 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 12 6 = ((-1 : ℂ)*z^2)*m 6 + ((1 : ℂ)*z^2)*m 7 + ((-1 : ℂ)*z^2)*m 8 + ((-1 : ℂ)*z^2)*m 10 + ((-1 : ℂ)*z^2)*m 11 + ((1 : ℂ)*z^2)*m 17 + ((1 : ℂ)*z^1)*m 18 + ((-1 : ℂ)*z^2)*m 20 + ((-1 : ℂ)*z^2)*m 22 + ((1 : ℂ)*z^1)*m 24 + ((1 : ℂ)*z^1)*m 26 + ((1 : ℂ))*m 30 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 22) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 11) + ((0 : ℂ) + ((z^2 * m 7 - z^2 * m 8) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 10) + ((z^2 * m 17 - z^2 * m 6) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_62 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 12 10 = ((-1 : ℂ)*z^2)*m 6 + ((-1 : ℂ)*z^2)*m 8 + ((1 : ℂ)*z^2)*m 9 + ((-1 : ℂ)*z^2)*m 10 + ((-1 : ℂ)*z^2)*m 11 + ((1 : ℂ)*z^2)*m 17 + ((1 : ℂ)*z^1)*m 18 + ((-1 : ℂ)*z^2)*m 20 + ((-1 : ℂ)*z^2)*m 22 + ((1 : ℂ)*z^1)*m 24 + ((1 : ℂ)*z^1)*m 26 + ((1 : ℂ))*m 30 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 22) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 11) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 8) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 10) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 9 - z^2 * m 6) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_63 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 4 19 = ((1 : ℂ)*z^3)*m 0 + ((2 : ℂ)*z^2 + (-1 : ℂ)*z^3)*m 1 + ((1 : ℂ)*z^1)*m 2 + ((-1 : ℂ)*z^3)*m 7 + ((1 : ℂ)*z^2)*m 12 + ((2 : ℂ)*z^1)*m 13 + ((1 : ℂ))*m 14 + ((-1 : ℂ)*z^3)*m 17 + ((-1 : ℂ)*z^3)*m 21 + ((-1 : ℂ)*z^3)*m 23 + ((-1 : ℂ)*z^3)*m 27 + ((-1 : ℂ)*z^3)*m 31 + ((-1 : ℂ)*z^3)*m 33 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 14 - z^3 * m 33) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 31) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 21) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 27) + ((z^2 * m 1 - z^3 * m 23) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 12 - z^3 * m 7) + ((z^3 * m 0 - z^3 * m 1) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_64 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 4 28 = ((1 : ℂ)*z^3)*m 3 + ((2 : ℂ)*z^2 + (-1 : ℂ)*z^3)*m 4 + ((1 : ℂ)*z^1)*m 5 + ((-1 : ℂ)*z^3)*m 9 + ((1 : ℂ)*z^2)*m 12 + ((2 : ℂ)*z^1)*m 13 + ((1 : ℂ))*m 14 + ((-1 : ℂ)*z^3)*m 17 + ((-1 : ℂ)*z^3)*m 21 + ((-1 : ℂ)*z^3)*m 25 + ((-1 : ℂ)*z^3)*m 28 + ((-1 : ℂ)*z^3)*m 31 + ((-1 : ℂ)*z^3)*m 33 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 14 - z^3 * m 33) + ((0 : ℂ) + ((z^1 * m 5 - z^3 * m 31) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 28) + ((0 : ℂ) + ((z^2 * m 4 - z^3 * m 25) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 21) + ((0 : ℂ) + ((z^2 * m 4 - z^3 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 12 - z^3 * m 9) + ((0 : ℂ) + ((z^3 * m 3 - z^3 * m 4) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_79 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 12 12 = ((2 : ℂ)*z^2)*m 1 + ((1 : ℂ)*z^1)*m 2 + ((2 : ℂ)*z^2)*m 4 + ((1 : ℂ)*z^1)*m 5 + ((-2 : ℂ)*z^3)*m 6 + ((-2 : ℂ)*z^3)*m 8 + ((-1 : ℂ)*z^3)*m 10 + ((-1 : ℂ)*z^3)*m 11 + ((1 : ℂ)*z^2)*m 12 + ((2 : ℂ)*z^1)*m 13 + ((1 : ℂ))*m 14 + ((-1 : ℂ)*z^3)*m 16 + ((-2 : ℂ)*z^3)*m 20 + ((-1 : ℂ)*z^3)*m 22 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 14 - z^3 * m 22) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 20) + ((0 : ℂ) + ((z^2 * m 12 - z^3 * m 16) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 11) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 8) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 8) + ((0 : ℂ) + ((z^3 * m 0 - z^3 * m 3) + ((z^1 * m 5 - z^3 * m 10) + ((z^2 * m 4 - z^3 * m 6) + ((0 : ℂ) + ((z^2 * m 4 - z^3 * m 6) + ((z^3 * m 3 - z^3 * m 0) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_84 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 1 17 = ((1 : ℂ)*z^3)*m 0 + ((2 : ℂ)*z^2)*m 1 + ((1 : ℂ)*z^1)*m 2 + ((1 : ℂ)*z^3)*m 3 + ((2 : ℂ)*z^2)*m 4 + ((1 : ℂ)*z^1)*m 5 + ((1 : ℂ)*z^2)*m 12 + ((2 : ℂ)*z^1 + (-2 : ℂ)*z^3)*m 13 + ((1 : ℂ))*m 14 + ((-2 : ℂ)*z^3)*m 24 + ((-2 : ℂ)*z^3)*m 26 + ((-1 : ℂ)*z^3)*m 29 + ((-2 : ℂ)*z^3)*m 32 + ((-1 : ℂ)*z^3)*m 34 + ((-1 : ℂ)*z^3)*m 35 + ((-1 : ℂ)*z^3)*m 37 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 14 - z^3 * m 37) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 35) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 32) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 26) + ((z^1 * m 5 - z^3 * m 32) + ((0 : ℂ) + ((z^2 * m 4 - z^3 * m 26) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 34) + ((z^2 * m 12 - z^3 * m 29) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 24) + ((z^3 * m 0 - z^3 * m 13) + ((z^2 * m 4 - z^3 * m 24) + ((z^3 * m 3 - z^3 * m 13) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_88 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 1 11 = ((-1 : ℂ)*z^2)*m 5 + ((1 : ℂ)*z^3)*m 8 + ((1 : ℂ)*z^2)*m 9 + ((-1 : ℂ)*z^2)*m 13 + ((1 : ℂ)*z^3)*m 16 + ((2 : ℂ)*z^2)*m 17 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 18 + ((1 : ℂ)*z^2)*m 23 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 24 + ((1 : ℂ)*z^2)*m 25 + ((1 : ℂ)*z^1 + (-2 : ℂ)*z^2)*m 26 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 29 + ((1 : ℂ))*m 30 + ((-2 : ℂ)*z^2)*m 32 + ((-1 : ℂ)*z^2)*m 34 + ((-1 : ℂ)*z^2)*m 35 + ((-1 : ℂ)*z^2)*m 37 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 37) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 35) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 29 - z^2 * m 32) + ((0 : ℂ) + ((z^2 * m 25 - z^2 * m 26) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 32) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 26) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 23 - z^2 * m 18) + ((0 : ℂ) + ((z^3 * m 16 - z^2 * m 5) + ((z^1 * m 18 - z^2 * m 34) + ((z^2 * m 9 - z^2 * m 29) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 24) + ((z^3 * m 8 - z^2 * m 13) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_91 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 1 19 = ((1 : ℂ)*z^3)*m 0 + ((2 : ℂ)*z^2)*m 1 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^3)*m 2 + ((1 : ℂ)*z^3)*m 3 + ((2 : ℂ)*z^2)*m 4 + ((1 : ℂ)*z^1)*m 5 + ((1 : ℂ)*z^2)*m 12 + ((2 : ℂ)*z^1 + (-1 : ℂ)*z^3)*m 13 + ((1 : ℂ))*m 14 + ((-1 : ℂ)*z^3)*m 18 + ((-2 : ℂ)*z^3)*m 24 + ((-1 : ℂ)*z^3)*m 26 + ((-1 : ℂ)*z^3)*m 29 + ((-2 : ℂ)*z^3)*m 32 + ((-1 : ℂ)*z^3)*m 34 + ((-1 : ℂ)*z^3)*m 35 + ((-1 : ℂ)*z^3)*m 37 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 14 - z^3 * m 37) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 35) + ((z^1 * m 5 - z^3 * m 32) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 32) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 26) + ((z^2 * m 4 - z^3 * m 18) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 34) + ((z^2 * m 1 - z^3 * m 29) + ((z^2 * m 4 - z^3 * m 24) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 12 - z^3 * m 24) + ((z^3 * m 0 - z^3 * m 13) + ((z^3 * m 3 - z^3 * m 2) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_92 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 4 8 = ((-1 : ℂ)*z^1)*m 4 + ((-1 : ℂ)*z^1)*m 9 + ((1 : ℂ)*z^3)*m 11 + ((-1 : ℂ)*z^1)*m 12 + ((-2 : ℂ)*z^1)*m 17 + ((1 : ℂ)*z^3)*m 20 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 21 + ((-1 : ℂ)*z^1)*m 23 + ((-1 : ℂ)*z^1)*m 25 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 27 + ((-1 : ℂ)*z^1 + (2 : ℂ)*z^2)*m 28 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 31 + ((2 : ℂ)*z^1)*m 32 + ((-1 : ℂ)*z^1)*m 33 + ((1 : ℂ)*z^1)*m 34 + ((1 : ℂ)*z^1)*m 35 + ((1 : ℂ))*m 36 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 36 - z^1 * m 33) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 31) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 35 - z^1 * m 28) + ((0 : ℂ) + ((z^2 * m 28 - z^1 * m 25) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 34 - z^1 * m 21) + ((0 : ℂ) + ((z^2 * m 27 - z^1 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 31 - z^1 * m 9) + ((0 : ℂ) + ((z^3 * m 20 - z^1 * m 4) + ((z^1 * m 32 - z^1 * m 27) + ((z^2 * m 21 - z^1 * m 23) + ((0 : ℂ) + ((z^2 * m 28 - z^1 * m 17) + ((z^3 * m 11 - z^1 * m 12) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_96 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 1 6 = ((-1 : ℂ)*z^2)*m 2 + ((1 : ℂ)*z^3)*m 6 + ((1 : ℂ)*z^2)*m 7 + ((1 : ℂ)*z^3)*m 8 + ((1 : ℂ)*z^2)*m 9 + ((-1 : ℂ)*z^2)*m 13 + ((1 : ℂ)*z^2)*m 15 + ((3 : ℂ)*z^2)*m 17 + ((1 : ℂ)*z^1 + (-2 : ℂ)*z^2)*m 18 + ((1 : ℂ)*z^2)*m 19 + ((2 : ℂ)*z^1 + (-2 : ℂ)*z^2)*m 24 + ((2 : ℂ)*z^1 + (-2 : ℂ)*z^2)*m 26 + ((-1 : ℂ)*z^2)*m 29 + ((1 : ℂ))*m 30 + ((-3 : ℂ)*z^2)*m 32 + ((-1 : ℂ)*z^2)*m 34 + ((-1 : ℂ)*z^2)*m 35 + ((-1 : ℂ)*z^2)*m 37 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 37) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 35) + ((z^1 * m 26 - z^2 * m 32) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 32) + ((0 : ℂ) + ((z^2 * m 15 - z^2 * m 26) + ((z^2 * m 17 - z^2 * m 18) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 32) + ((0 : ℂ) + ((z^2 * m 7 - z^2 * m 26) + ((z^2 * m 9 - z^2 * m 18) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 34) + ((z^2 * m 17 - z^2 * m 29) + ((z^2 * m 19 - z^2 * m 24) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 24) + ((z^3 * m 6 - z^2 * m 13) + ((z^3 * m 8 - z^2 * m 2) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_97 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 1 9 = ((-1 : ℂ)*z^2)*m 5 + ((1 : ℂ)*z^3)*m 6 + ((1 : ℂ)*z^2)*m 7 + ((1 : ℂ)*z^3)*m 8 + ((1 : ℂ)*z^2)*m 9 + ((-1 : ℂ)*z^2)*m 13 + ((1 : ℂ)*z^2)*m 15 + ((3 : ℂ)*z^2)*m 17 + ((1 : ℂ)*z^1 + (-2 : ℂ)*z^2)*m 18 + ((1 : ℂ)*z^2)*m 19 + ((2 : ℂ)*z^1 + (-2 : ℂ)*z^2)*m 24 + ((2 : ℂ)*z^1 + (-2 : ℂ)*z^2)*m 26 + ((-1 : ℂ)*z^2)*m 29 + ((1 : ℂ))*m 30 + ((-3 : ℂ)*z^2)*m 32 + ((-1 : ℂ)*z^2)*m 34 + ((-1 : ℂ)*z^2)*m 35 + ((-1 : ℂ)*z^2)*m 37 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 37) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 35) + ((z^1 * m 18 - z^2 * m 32) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 32) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 26) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 32) + ((0 : ℂ) + ((z^2 * m 15 - z^2 * m 26) + ((z^2 * m 7 - z^2 * m 18) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 18) + ((0 : ℂ) + ((z^3 * m 6 - z^2 * m 5) + ((z^1 * m 26 - z^2 * m 34) + ((z^2 * m 17 - z^2 * m 29) + ((z^2 * m 9 - z^2 * m 24) + ((z^2 * m 19 - z^2 * m 24) + ((z^3 * m 8 - z^2 * m 13) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_98 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 4 9 = ((-1 : ℂ)*z^2)*m 4 + ((1 : ℂ)*z^3)*m 6 + ((1 : ℂ)*z^3)*m 8 + ((-1 : ℂ)*z^2)*m 9 + ((-1 : ℂ)*z^2)*m 12 + ((1 : ℂ)*z^2)*m 15 + ((1 : ℂ)*z^2)*m 17 + ((1 : ℂ)*z^2)*m 19 + ((-1 : ℂ)*z^2)*m 21 + ((-1 : ℂ)*z^2)*m 23 + ((2 : ℂ)*z^1)*m 24 + ((-1 : ℂ)*z^2)*m 25 + ((2 : ℂ)*z^1)*m 26 + ((-1 : ℂ)*z^2)*m 27 + ((-1 : ℂ)*z^2)*m 28 + ((1 : ℂ))*m 30 + ((-1 : ℂ)*z^2)*m 31 + ((-1 : ℂ)*z^2)*m 33 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 30 - z^2 * m 33) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 31) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 26 - z^2 * m 28) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 25) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^2 * m 21) + ((0 : ℂ) + ((z^2 * m 15 - z^2 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 17 - z^2 * m 9) + ((0 : ℂ) + ((z^3 * m 6 - z^2 * m 4) + ((z^1 * m 26 - z^2 * m 27) + ((z^2 * m 17 - z^2 * m 23) + ((0 : ℂ) + ((z^2 * m 19 - z^2 * m 17) + ((z^3 * m 8 - z^2 * m 12) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_99 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 4 12 = ((1 : ℂ)*z^3)*m 0 + ((2 : ℂ)*z^2)*m 1 + ((1 : ℂ)*z^1)*m 2 + ((1 : ℂ)*z^3)*m 3 + ((2 : ℂ)*z^2 + (-1 : ℂ)*z^3)*m 4 + ((1 : ℂ)*z^1)*m 5 + ((-1 : ℂ)*z^3)*m 9 + ((1 : ℂ)*z^2 + (-1 : ℂ)*z^3)*m 12 + ((2 : ℂ)*z^1)*m 13 + ((1 : ℂ))*m 14 + ((-2 : ℂ)*z^3)*m 17 + ((-1 : ℂ)*z^3)*m 21 + ((-1 : ℂ)*z^3)*m 23 + ((-1 : ℂ)*z^3)*m 25 + ((-1 : ℂ)*z^3)*m 27 + ((-1 : ℂ)*z^3)*m 28 + ((-1 : ℂ)*z^3)*m 31 + ((-1 : ℂ)*z^3)*m 33 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 14 - z^3 * m 33) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 31) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 28) + ((0 : ℂ) + ((z^2 * m 12 - z^3 * m 25) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 21) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 9) + ((0 : ℂ) + ((z^3 * m 0 - z^3 * m 4) + ((z^1 * m 5 - z^3 * m 27) + ((z^2 * m 4 - z^3 * m 23) + ((0 : ℂ) + ((z^2 * m 4 - z^3 * m 17) + ((z^3 * m 3 - z^3 * m 12) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_101 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 4 17 = ((1 : ℂ)*z^3)*m 0 + ((2 : ℂ)*z^2 + (-1 : ℂ)*z^3)*m 1 + ((1 : ℂ)*z^1)*m 2 + ((1 : ℂ)*z^3)*m 3 + ((2 : ℂ)*z^2)*m 4 + ((1 : ℂ)*z^1)*m 5 + ((-1 : ℂ)*z^3)*m 7 + ((1 : ℂ)*z^2 + (-1 : ℂ)*z^3)*m 12 + ((2 : ℂ)*z^1)*m 13 + ((1 : ℂ))*m 14 + ((-2 : ℂ)*z^3)*m 17 + ((-1 : ℂ)*z^3)*m 21 + ((-1 : ℂ)*z^3)*m 23 + ((-1 : ℂ)*z^3)*m 25 + ((-1 : ℂ)*z^3)*m 27 + ((-1 : ℂ)*z^3)*m 28 + ((-1 : ℂ)*z^3)*m 31 + ((-1 : ℂ)*z^3)*m 33 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 14 - z^3 * m 33) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 31) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 28) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 25) + ((z^1 * m 5 - z^3 * m 21) + ((0 : ℂ) + ((z^2 * m 4 - z^3 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^3 * m 27) + ((z^2 * m 12 - z^3 * m 23) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 17) + ((z^3 * m 0 - z^3 * m 12) + ((z^2 * m 4 - z^3 * m 7) + ((z^3 * m 3 - z^3 * m 1) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_102 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 6 1 = ((-1 : ℂ)*z^1)*m 1 + ((-1 : ℂ)*z^1)*m 4 + ((-1 : ℂ)*z^1)*m 7 + ((-1 : ℂ)*z^1)*m 9 + ((1 : ℂ)*z^3)*m 11 + ((-1 : ℂ)*z^1)*m 15 + ((-3 : ℂ)*z^1)*m 17 + ((-1 : ℂ)*z^1)*m 19 + ((1 : ℂ)*z^3)*m 20 + ((-1 : ℂ)*z^1 + (2 : ℂ)*z^2)*m 21 + ((-2 : ℂ)*z^1 + (2 : ℂ)*z^2)*m 27 + ((-2 : ℂ)*z^1 + (2 : ℂ)*z^2)*m 28 + ((1 : ℂ)*z^2)*m 31 + ((3 : ℂ)*z^1)*m 32 + ((-1 : ℂ)*z^1)*m 33 + ((1 : ℂ)*z^1)*m 34 + ((1 : ℂ)*z^1)*m 35 + ((1 : ℂ))*m 36 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 36 - z^1 * m 33) + ((0 : ℂ) + ((z^1 * m 34 - z^1 * m 28) + ((z^1 * m 32 - z^1 * m 27) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 28) + ((0 : ℂ) + ((z^2 * m 27 - z^1 * m 19) + ((z^2 * m 21 - z^1 * m 17) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 21) + ((0 : ℂ) + ((z^2 * m 27 - z^1 * m 9) + ((z^2 * m 21 - z^1 * m 7) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 35 - z^1 * m 27) + ((z^2 * m 31 - z^1 * m 17) + ((z^2 * m 28 - z^1 * m 15) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 28 - z^1 * m 17) + ((z^3 * m 20 - z^1 * m 4) + ((z^3 * m 11 - z^1 * m 1) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem globalLinear7_compact_row_103 (z : ℂ) (m : Fin 39 → ℂ) :
    globalLinear7 z m 6 5 = ((-1 : ℂ)*z^1)*m 1 + ((-1 : ℂ)*z^1)*m 4 + ((-1 : ℂ)*z^1)*m 7 + ((-1 : ℂ)*z^1)*m 9 + ((1 : ℂ)*z^3)*m 10 + ((-1 : ℂ)*z^1)*m 15 + ((-3 : ℂ)*z^1)*m 17 + ((-1 : ℂ)*z^1)*m 19 + ((1 : ℂ)*z^3)*m 20 + ((-1 : ℂ)*z^1 + (2 : ℂ)*z^2)*m 21 + ((-2 : ℂ)*z^1 + (2 : ℂ)*z^2)*m 27 + ((-2 : ℂ)*z^1 + (2 : ℂ)*z^2)*m 28 + ((1 : ℂ)*z^2)*m 31 + ((3 : ℂ)*z^1)*m 32 + ((-1 : ℂ)*z^1)*m 33 + ((1 : ℂ)*z^1)*m 34 + ((1 : ℂ)*z^1)*m 35 + ((1 : ℂ))*m 36 := by
  unfold globalLinear7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 36 - z^1 * m 33) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 28) + ((z^1 * m 35 - z^1 * m 27) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 34 - z^1 * m 28) + ((0 : ℂ) + ((z^2 * m 27 - z^1 * m 19) + ((z^2 * m 31 - z^1 * m 17) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 21) + ((0 : ℂ) + ((z^2 * m 21 - z^1 * m 9) + ((z^2 * m 28 - z^1 * m 7) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 32 - z^1 * m 27) + ((z^2 * m 21 - z^1 * m 17) + ((z^2 * m 28 - z^1 * m 15) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 27 - z^1 * m 17) + ((z^3 * m 10 - z^1 * m 4) + ((z^3 * m 20 - z^1 * m 1) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_0 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 0 = ((-1 : ℂ))*m 35 + ((-1 : ℂ) + (1 : ℂ)*z^1 + (1 : ℂ)*z^3)*m 37 + ((1 : ℂ))*m 38 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h25 := h 12 2
  rw [globalLinear7_row_25] at h25
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h33 := h 1 20
  rw [globalLinear7_compact_row_33] at h33
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h37 := h 6 17
  rw [globalLinear7_compact_row_37] at h37
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h44 := h 0 12
  rw [globalLinear7_compact_row_44] at h44
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h48 := h 1 26
  rw [globalLinear7_compact_row_48] at h48
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h60 := h 12 0
  rw [globalLinear7_row_60] at h60
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h63 := h 4 19
  rw [globalLinear7_compact_row_63] at h63
  have h64 := h 4 28
  rw [globalLinear7_compact_row_64] at h64
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h67 := h 0 1
  rw [globalLinear7_row_67] at h67
  have h68 := h 0 6
  rw [globalLinear7_row_68] at h68
  have h74 := h 1 16
  rw [globalLinear7_row_74] at h74
  have h77 := h 6 0
  rw [globalLinear7_row_77] at h77
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h80 := h 6 19
  rw [globalLinear7_row_80] at h80
  have h82 := h 0 4
  rw [globalLinear7_row_82] at h82
  have h84 := h 1 17
  rw [globalLinear7_compact_row_84] at h84
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h87 := h 12 3
  rw [globalLinear7_row_87] at h87
  have h88 := h 1 11
  rw [globalLinear7_compact_row_88] at h88
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h91 := h 1 19
  rw [globalLinear7_compact_row_91] at h91
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h94 := h 12 1
  rw [globalLinear7_row_94] at h94
  have h95 := h 12 8
  rw [globalLinear7_row_95] at h95
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((56 : ℂ)*z^3) * (m 0 - (((-1 : ℂ))*m 35 + ((-1 : ℂ) + (1 : ℂ)*z^1 + (1 : ℂ)*z^3)*m 37 + ((1 : ℂ))*m 38)) = 0 := by
    linear_combination
      ((1449 : ℂ) + (511 : ℂ)*z^1 + (-490 : ℂ)*z^2 + (-140 : ℂ)*z^3) * h0 +
      ((-3185 : ℂ) + (707 : ℂ)*z^1 + (210 : ℂ)*z^2 + (140 : ℂ)*z^3) * h1 +
      ((2933 : ℂ) + (-630 : ℂ)*z^1 + (-420 : ℂ)*z^2 + (-224 : ℂ)*z^3) * h2 +
      ((2338 : ℂ)*z^1 + (-917 : ℂ)*z^2) * h3 +
      ((69 : ℂ)*z^1 + (60 : ℂ)*z^2 + (40 : ℂ)*z^3) * h4 +
      ((-11354 : ℂ) + (1036 : ℂ)*z^1 + (903 : ℂ)*z^2 + (266 : ℂ)*z^3 + (364 : ℂ)*z^4) * h5 +
      ((5152 : ℂ)) * h6 +
      ((10318 : ℂ) + (-812 : ℂ)*z^1) * h7 +
      ((-2954 : ℂ) + (-2107 : ℂ)*z^1 + (-434 : ℂ)*z^2 + (-196 : ℂ)*z^3) * h12 +
      ((2422 : ℂ) + (2912 : ℂ)*z^1 + (1288 : ℂ)*z^2 + (280 : ℂ)*z^3) * h13 +
      ((-2415 : ℂ)) * h14 +
      ((-1932 : ℂ) + (-140 : ℂ)*z^1 + (574 : ℂ)*z^2 + (28 : ℂ)*z^3) * h15 +
      ((-2233 : ℂ) + (1015 : ℂ)*z^1 + (-210 : ℂ)*z^2 + (-308 : ℂ)*z^3 + (-56 : ℂ)*z^4) * h16 +
      ((-980 : ℂ) + (812 : ℂ)*z^1 + (980 : ℂ)*z^2 + (280 : ℂ)*z^3) * h19 +
      ((2212 : ℂ) + (511 : ℂ)*z^1 + (-14 : ℂ)*z^2 + (84 : ℂ)*z^3 + (-168 : ℂ)*z^4) * h22 +
      ((-147 : ℂ) + (406 : ℂ)*z^1 + (-84 : ℂ)*z^2 + (224 : ℂ)*z^3) * h23 +
      ((91 : ℂ) + (2373 : ℂ)*z^1) * h24 +
      ((-420 : ℂ)*z^1) * h25 +
      ((-1071 : ℂ) + (665 : ℂ)*z^1 + (644 : ℂ)*z^2 + (336 : ℂ)*z^3) * h26 +
      ((910 : ℂ)) * h27 +
      ((1666 : ℂ) + (-616 : ℂ)*z^1 + (-280 : ℂ)*z^2) * h30 +
      ((-2247 : ℂ) + (2891 : ℂ)*z^1 + (1862 : ℂ)*z^2 + (588 : ℂ)*z^3 + (56 : ℂ)*z^4) * h32 +
      ((-3115 : ℂ) + (-1050 : ℂ)*z^1 + (-196 : ℂ)*z^2) * h33 +
      ((1540 : ℂ) + (-3493 : ℂ)*z^1 + (-1834 : ℂ)*z^2 + (-588 : ℂ)*z^3 + (-56 : ℂ)*z^4) * h34 +
      ((3283 : ℂ) + (1638 : ℂ)*z^1 + (588 : ℂ)*z^2 + (56 : ℂ)*z^3) * h35 +
      ((-406 : ℂ)) * h36 +
      ((-2261 : ℂ) + (-1225 : ℂ)*z^1 + (-238 : ℂ)*z^2 + (140 : ℂ)*z^3) * h37 +
      ((4193 : ℂ) + (1463 : ℂ)*z^1 + (546 : ℂ)*z^2 + (196 : ℂ)*z^3) * h38 +
      ((-364 : ℂ)) * h41 +
      ((630 : ℂ) + (140 : ℂ)*z^1) * h44 +
      ((-490 : ℂ)) * h45 +
      ((2478 : ℂ) + (70 : ℂ)*z^1 + (-1008 : ℂ)*z^2 + (-392 : ℂ)*z^3 + (-56 : ℂ)*z^4) * h46 +
      ((-2618 : ℂ)) * h47 +
      ((819 : ℂ)) * h48 +
      ((-945 : ℂ)) * h50 +
      ((315 : ℂ)) * h53 +
      ((-91 : ℂ)) * h54 +
      ((-8792 : ℂ) + (-5180 : ℂ)*z^1 + (-1624 : ℂ)*z^2 + (-448 : ℂ)*z^3) * h58 +
      ((8057 : ℂ) + (4249 : ℂ)*z^1 + (1358 : ℂ)*z^2 + (84 : ℂ)*z^3) * h59 +
      ((-210 : ℂ)*z^1) * h60 +
      ((-2604 : ℂ)) * h61 +
      ((3024 : ℂ)) * h62 +
      ((-259 : ℂ) + (-154 : ℂ)*z^1 + (-196 : ℂ)*z^2) * h63 +
      ((-259 : ℂ) + (-154 : ℂ)*z^1 + (-196 : ℂ)*z^2) * h64 +
      ((364 : ℂ)) * h65 +
      ((210 : ℂ) + (-210 : ℂ)*z^1 + (210 : ℂ)*z^2 + (140 : ℂ)*z^3) * h67 +
      ((-448 : ℂ) + (-168 : ℂ)*z^1) * h68 +
      ((329 : ℂ)) * h74 +
      ((826 : ℂ)*z^1) * h77 +
      ((-315 : ℂ)) * h78 +
      ((-1288 : ℂ)) * h79 +
      ((-1631 : ℂ) + (-119 : ℂ)*z^1 + (-42 : ℂ)*z^2 + (-140 : ℂ)*z^3) * h80 +
      ((658 : ℂ) + (-616 : ℂ)*z^1 + (-280 : ℂ)*z^2) * h82 +
      ((868 : ℂ) + (280 : ℂ)*z^1) * h84 +
      ((-406 : ℂ)*z^1) * h85 +
      ((-210 : ℂ)) * h87 +
      ((-280 : ℂ)) * h88 +
      ((-2555 : ℂ) + (-1582 : ℂ)*z^1 + (-588 : ℂ)*z^2 + (-56 : ℂ)*z^3) * h89 +
      ((2282 : ℂ) + (1148 : ℂ)*z^1 + (280 : ℂ)*z^2) * h91 +
      ((406 : ℂ)) * h92 +
      ((210 : ℂ)) * h94 +
      ((210 : ℂ)) * h95 +
      ((-4543 : ℂ) + (-231 : ℂ)*z^1 + (490 : ℂ)*z^2 + (308 : ℂ)*z^3 + (56 : ℂ)*z^4) * h96 +
      ((4543 : ℂ)) * h97 +
      ((1197 : ℂ)) * h98 +
      ((5523 : ℂ) + (2646 : ℂ)*z^1 + (924 : ℂ)*z^2 + (56 : ℂ)*z^3) * h99 +
      ((-5880 : ℂ) + (-2772 : ℂ)*z^1 + (-728 : ℂ)*z^2 + (-56 : ℂ)*z^3) * h101 +
      ((-2870 : ℂ)) * h102 +
      ((2450 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_1 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 1 = ((1 : ℂ)*z^3)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h25 := h 12 2
  rw [globalLinear7_row_25] at h25
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h33 := h 1 20
  rw [globalLinear7_compact_row_33] at h33
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h37 := h 6 17
  rw [globalLinear7_compact_row_37] at h37
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h44 := h 0 12
  rw [globalLinear7_compact_row_44] at h44
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h48 := h 1 26
  rw [globalLinear7_compact_row_48] at h48
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h60 := h 12 0
  rw [globalLinear7_row_60] at h60
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h63 := h 4 19
  rw [globalLinear7_compact_row_63] at h63
  have h64 := h 4 28
  rw [globalLinear7_compact_row_64] at h64
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h67 := h 0 1
  rw [globalLinear7_row_67] at h67
  have h68 := h 0 6
  rw [globalLinear7_row_68] at h68
  have h74 := h 1 16
  rw [globalLinear7_row_74] at h74
  have h77 := h 6 0
  rw [globalLinear7_row_77] at h77
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h80 := h 6 19
  rw [globalLinear7_row_80] at h80
  have h82 := h 0 4
  rw [globalLinear7_row_82] at h82
  have h84 := h 1 17
  rw [globalLinear7_compact_row_84] at h84
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h87 := h 12 3
  rw [globalLinear7_row_87] at h87
  have h88 := h 1 11
  rw [globalLinear7_compact_row_88] at h88
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h91 := h 1 19
  rw [globalLinear7_compact_row_91] at h91
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h94 := h 12 1
  rw [globalLinear7_row_94] at h94
  have h95 := h 12 8
  rw [globalLinear7_row_95] at h95
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((28 : ℂ)*z^2) * (m 1 - (((1 : ℂ)*z^3)*m 37)) = 0 := by
    linear_combination
      ((371 : ℂ) + (21 : ℂ)*z^1 + (-70 : ℂ)*z^2) * h0 +
      ((-651 : ℂ) + (21 : ℂ)*z^1 + (70 : ℂ)*z^2) * h1 +
      ((175 : ℂ) + (-210 : ℂ)*z^1 + (-112 : ℂ)*z^2) * h2 +
      ((210 : ℂ)*z^1 + (-91 : ℂ)*z^2) * h3 +
      ((-17 : ℂ)*z^1 + (20 : ℂ)*z^2) * h4 +
      ((-602 : ℂ) + (672 : ℂ)*z^1 + (133 : ℂ)*z^2 + (182 : ℂ)*z^3) * h5 +
      ((-308 : ℂ)) * h6 +
      ((1162 : ℂ) + (-476 : ℂ)*z^1) * h7 +
      ((-406 : ℂ) + (-217 : ℂ)*z^1 + (-98 : ℂ)*z^2) * h12 +
      ((602 : ℂ) + (644 : ℂ)*z^1 + (140 : ℂ)*z^2) * h13 +
      ((-637 : ℂ)) * h14 +
      ((-784 : ℂ) + (112 : ℂ)*z^1 + (14 : ℂ)*z^2) * h15 +
      ((665 : ℂ) + (105 : ℂ)*z^1 + (-154 : ℂ)*z^2 + (-28 : ℂ)*z^3) * h16 +
      ((224 : ℂ) + (140 : ℂ)*z^1 + (140 : ℂ)*z^2) * h19 +
      ((448 : ℂ) + (77 : ℂ)*z^1 + (42 : ℂ)*z^2 + (-84 : ℂ)*z^3) * h22 +
      ((91 : ℂ) + (-42 : ℂ)*z^1 + (112 : ℂ)*z^2) * h23 +
      ((-7 : ℂ) + (511 : ℂ)*z^1) * h24 +
      ((-140 : ℂ)*z^1) * h25 +
      ((-245 : ℂ) + (147 : ℂ)*z^1 + (168 : ℂ)*z^2) * h26 +
      ((42 : ℂ)) * h27 +
      ((-238 : ℂ) + (-140 : ℂ)*z^1) * h30 +
      ((-497 : ℂ) + (721 : ℂ)*z^1 + (294 : ℂ)*z^2 + (28 : ℂ)*z^3) * h32 +
      ((-525 : ℂ) + (-98 : ℂ)*z^1) * h33 +
      ((392 : ℂ) + (-707 : ℂ)*z^1 + (-294 : ℂ)*z^2 + (-28 : ℂ)*z^3) * h34 +
      ((609 : ℂ) + (294 : ℂ)*z^1 + (28 : ℂ)*z^2) * h35 +
      ((-70 : ℂ)) * h36 +
      ((-483 : ℂ) + (-119 : ℂ)*z^1 + (70 : ℂ)*z^2) * h37 +
      ((651 : ℂ) + (273 : ℂ)*z^1 + (98 : ℂ)*z^2) * h38 +
      ((-168 : ℂ)) * h41 +
      ((70 : ℂ)) * h44 +
      ((182 : ℂ)) * h45 +
      ((238 : ℂ) + (-294 : ℂ)*z^1 + (-196 : ℂ)*z^2 + (-28 : ℂ)*z^3) * h46 +
      ((-518 : ℂ)) * h47 +
      ((49 : ℂ)) * h48 +
      ((301 : ℂ)) * h50 +
      ((77 : ℂ)) * h53 +
      ((7 : ℂ)) * h54 +
      ((-1652 : ℂ) + (-812 : ℂ)*z^1 + (-224 : ℂ)*z^2) * h58 +
      ((1351 : ℂ) + (679 : ℂ)*z^1 + (42 : ℂ)*z^2) * h59 +
      ((-70 : ℂ)*z^1) * h60 +
      ((-532 : ℂ)) * h61 +
      ((672 : ℂ)) * h62 +
      ((-77 : ℂ) + (-98 : ℂ)*z^1) * h63 +
      ((-77 : ℂ) + (-98 : ℂ)*z^1) * h64 +
      ((168 : ℂ)) * h65 +
      ((70 : ℂ) + (-70 : ℂ)*z^1 + (70 : ℂ)*z^2) * h67 +
      ((-28 : ℂ)) * h68 +
      ((259 : ℂ)) * h74 +
      ((210 : ℂ)*z^1) * h77 +
      ((-77 : ℂ)) * h78 +
      ((84 : ℂ)) * h79 +
      ((-189 : ℂ) + (-21 : ℂ)*z^1 + (-70 : ℂ)*z^2) * h80 +
      ((98 : ℂ) + (-140 : ℂ)*z^1) * h82 +
      ((140 : ℂ)) * h84 +
      ((-70 : ℂ)*z^1) * h85 +
      ((-70 : ℂ)) * h87 +
      ((-252 : ℂ)) * h88 +
      ((-581 : ℂ) + (-294 : ℂ)*z^1 + (-28 : ℂ)*z^2) * h89 +
      ((574 : ℂ) + (140 : ℂ)*z^1) * h91 +
      ((70 : ℂ)) * h92 +
      ((70 : ℂ)) * h94 +
      ((70 : ℂ)) * h95 +
      ((-1001 : ℂ) + (35 : ℂ)*z^1 + (154 : ℂ)*z^2 + (28 : ℂ)*z^3) * h96 +
      ((1001 : ℂ)) * h97 +
      ((-105 : ℂ)) * h98 +
      ((1113 : ℂ) + (462 : ℂ)*z^1 + (28 : ℂ)*z^2) * h99 +
      ((-1176 : ℂ) + (-364 : ℂ)*z^1 + (-28 : ℂ)*z^2) * h101 +
      ((-574 : ℂ)) * h102 +
      ((434 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_2 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 2 = ((1 : ℂ)*z^3)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h33 := h 1 20
  rw [globalLinear7_compact_row_33] at h33
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h37 := h 6 17
  rw [globalLinear7_compact_row_37] at h37
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h48 := h 1 26
  rw [globalLinear7_compact_row_48] at h48
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h63 := h 4 19
  rw [globalLinear7_compact_row_63] at h63
  have h64 := h 4 28
  rw [globalLinear7_compact_row_64] at h64
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h74 := h 1 16
  rw [globalLinear7_row_74] at h74
  have h77 := h 6 0
  rw [globalLinear7_row_77] at h77
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h80 := h 6 19
  rw [globalLinear7_row_80] at h80
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h88 := h 1 11
  rw [globalLinear7_compact_row_88] at h88
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h91 := h 1 19
  rw [globalLinear7_compact_row_91] at h91
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((2 : ℂ)*z^1) * (m 2 - (((1 : ℂ)*z^3)*m 37)) = 0 := by
    linear_combination
      ((-15 : ℂ) + (5 : ℂ)*z^1) * h0 +
      ((-11 : ℂ) + (5 : ℂ)*z^1) * h1 +
      ((21 : ℂ) + (-8 : ℂ)*z^1) * h2 +
      ((22 : ℂ)*z^1 + (-5 : ℂ)*z^2) * h3 +
      ((1 : ℂ)*z^1) * h4 +
      ((-123 : ℂ) + (-22 : ℂ)*z^1 + (13 : ℂ)*z^2) * h5 +
      ((75 : ℂ)) * h6 +
      ((87 : ℂ) + (12 : ℂ)*z^1) * h7 +
      ((-8 : ℂ) + (-7 : ℂ)*z^1) * h12 +
      ((16 : ℂ) + (10 : ℂ)*z^1) * h13 +
      ((-5 : ℂ)) * h14 +
      ((-14 : ℂ) + (-4 : ℂ)*z^1) * h15 +
      ((-31 : ℂ) + (-1 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h16 +
      ((2 : ℂ)) * h19 +
      ((14 : ℂ) + (3 : ℂ)*z^1 + (-6 : ℂ)*z^2) * h22 +
      ((-3 : ℂ) + (8 : ℂ)*z^1) * h23 +
      ((4 : ℂ) + (7 : ℂ)*z^1) * h24 +
      ((9 : ℂ) + (7 : ℂ)*z^1) * h26 +
      ((-3 : ℂ)) * h27 +
      ((28 : ℂ)) * h30 +
      ((-15 : ℂ) + (11 : ℂ)*z^1 + (2 : ℂ)*z^2) * h32 +
      ((-7 : ℂ)) * h33 +
      ((16 : ℂ) + (-11 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h34 +
      ((11 : ℂ) + (2 : ℂ)*z^1) * h35 +
      ((-2 : ℂ)) * h36 +
      ((-11 : ℂ) + (5 : ℂ)*z^1) * h37 +
      ((7 : ℂ) + (7 : ℂ)*z^1) * h38 +
      ((2 : ℂ)) * h41 +
      ((-2 : ℂ)) * h45 +
      ((10 : ℂ) + (-4 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h46 +
      ((-16 : ℂ)) * h47 +
      ((-7 : ℂ)) * h48 +
      ((3 : ℂ)) * h50 +
      ((-2 : ℂ)) * h53 +
      ((-4 : ℂ)) * h54 +
      ((-28 : ℂ) + (-16 : ℂ)*z^1) * h58 +
      ((31 : ℂ) + (3 : ℂ)*z^1) * h59 +
      ((-11 : ℂ)) * h61 +
      ((11 : ℂ)) * h62 +
      ((-7 : ℂ)) * h63 +
      ((-7 : ℂ)) * h64 +
      ((-2 : ℂ)) * h65 +
      ((5 : ℂ)) * h74 +
      ((2 : ℂ)*z^1) * h77 +
      ((2 : ℂ)) * h78 +
      ((-26 : ℂ)) * h79 +
      ((1 : ℂ) + (-5 : ℂ)*z^1) * h80 +
      ((-2 : ℂ)*z^1) * h85 +
      ((2 : ℂ)) * h88 +
      ((-11 : ℂ) + (-2 : ℂ)*z^1) * h89 +
      ((10 : ℂ)) * h91 +
      ((2 : ℂ)) * h92 +
      ((-23 : ℂ) + (1 : ℂ)*z^1 + (2 : ℂ)*z^2) * h96 +
      ((23 : ℂ)) * h97 +
      ((-5 : ℂ)) * h98 +
      ((23 : ℂ) + (2 : ℂ)*z^1) * h99 +
      ((-16 : ℂ) + (-2 : ℂ)*z^1) * h101 +
      ((-13 : ℂ)) * h102 +
      ((13 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_3 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 3 = ((1 : ℂ))*m 35 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^3)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h25 := h 12 2
  rw [globalLinear7_row_25] at h25
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h33 := h 1 20
  rw [globalLinear7_compact_row_33] at h33
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h37 := h 6 17
  rw [globalLinear7_compact_row_37] at h37
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h44 := h 0 12
  rw [globalLinear7_compact_row_44] at h44
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h48 := h 1 26
  rw [globalLinear7_compact_row_48] at h48
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h52 := h 4 23
  rw [globalLinear7_row_52] at h52
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h60 := h 12 0
  rw [globalLinear7_row_60] at h60
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h63 := h 4 19
  rw [globalLinear7_compact_row_63] at h63
  have h64 := h 4 28
  rw [globalLinear7_compact_row_64] at h64
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h67 := h 0 1
  rw [globalLinear7_row_67] at h67
  have h68 := h 0 6
  rw [globalLinear7_row_68] at h68
  have h74 := h 1 16
  rw [globalLinear7_row_74] at h74
  have h77 := h 6 0
  rw [globalLinear7_row_77] at h77
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h80 := h 6 19
  rw [globalLinear7_row_80] at h80
  have h82 := h 0 4
  rw [globalLinear7_row_82] at h82
  have h84 := h 1 17
  rw [globalLinear7_compact_row_84] at h84
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h87 := h 12 3
  rw [globalLinear7_row_87] at h87
  have h88 := h 1 11
  rw [globalLinear7_compact_row_88] at h88
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h91 := h 1 19
  rw [globalLinear7_compact_row_91] at h91
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h94 := h 12 1
  rw [globalLinear7_row_94] at h94
  have h95 := h 12 8
  rw [globalLinear7_row_95] at h95
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((56 : ℂ)*z^3) * (m 3 - (((1 : ℂ))*m 35 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^3)*m 37)) = 0 := by
    linear_combination
      ((1729 : ℂ) + (175 : ℂ)*z^1 + (-322 : ℂ)*z^2 + (-140 : ℂ)*z^3) * h0 +
      ((-2121 : ℂ) + (259 : ℂ)*z^1 + (42 : ℂ)*z^2 + (140 : ℂ)*z^3) * h1 +
      ((917 : ℂ) + (-182 : ℂ)*z^1 + (-420 : ℂ)*z^2 + (-224 : ℂ)*z^3) * h2 +
      ((490 : ℂ)*z^1 + (-301 : ℂ)*z^2) * h3 +
      ((37 : ℂ)*z^1 + (12 : ℂ)*z^2 + (40 : ℂ)*z^3) * h4 +
      ((-1274 : ℂ) + (812 : ℂ)*z^1 + (7 : ℂ)*z^2 + (266 : ℂ)*z^3 + (364 : ℂ)*z^4) * h5 +
      ((-280 : ℂ)) * h6 +
      ((2422 : ℂ) + (-1036 : ℂ)*z^1) * h7 +
      ((-2282 : ℂ) + (-1547 : ℂ)*z^1 + (-434 : ℂ)*z^2 + (-196 : ℂ)*z^3) * h12 +
      ((1526 : ℂ) + (2016 : ℂ)*z^1 + (1288 : ℂ)*z^2 + (280 : ℂ)*z^3) * h13 +
      ((-511 : ℂ)) * h14 +
      ((-1708 : ℂ) + (700 : ℂ)*z^1 + (406 : ℂ)*z^2 + (28 : ℂ)*z^3) * h15 +
      ((735 : ℂ) + (511 : ℂ)*z^1 + (-98 : ℂ)*z^2 + (-308 : ℂ)*z^3 + (-56 : ℂ)*z^4) * h16 +
      ((-28 : ℂ) + (252 : ℂ)*z^1 + (644 : ℂ)*z^2 + (280 : ℂ)*z^3) * h19 +
      ((252 : ℂ) + (399 : ℂ)*z^1 + (322 : ℂ)*z^2 + (84 : ℂ)*z^3 + (-168 : ℂ)*z^4) * h22 +
      ((-259 : ℂ) + (-42 : ℂ)*z^1 + (-84 : ℂ)*z^2 + (224 : ℂ)*z^3) * h23 +
      ((-21 : ℂ) + (637 : ℂ)*z^1) * h24 +
      ((-84 : ℂ)*z^1) * h25 +
      ((-511 : ℂ) + (-175 : ℂ)*z^1 + (476 : ℂ)*z^2 + (336 : ℂ)*z^3) * h26 +
      ((574 : ℂ)) * h27 +
      ((42 : ℂ) + (-168 : ℂ)*z^1 + (-280 : ℂ)*z^2) * h30 +
      ((-1631 : ℂ) + (2499 : ℂ)*z^1 + (1750 : ℂ)*z^2 + (588 : ℂ)*z^3 + (56 : ℂ)*z^4) * h32 +
      ((-2555 : ℂ) + (-1050 : ℂ)*z^1 + (-196 : ℂ)*z^2) * h33 +
      ((1372 : ℂ) + (-2653 : ℂ)*z^1 + (-1722 : ℂ)*z^2 + (-588 : ℂ)*z^3 + (-56 : ℂ)*z^4) * h34 +
      ((2555 : ℂ) + (1526 : ℂ)*z^1 + (588 : ℂ)*z^2 + (56 : ℂ)*z^3) * h35 +
      ((-126 : ℂ)) * h36 +
      ((-2261 : ℂ) + (-1673 : ℂ)*z^1 + (-238 : ℂ)*z^2 + (140 : ℂ)*z^3) * h37 +
      ((2793 : ℂ) + (903 : ℂ)*z^1 + (546 : ℂ)*z^2 + (196 : ℂ)*z^3) * h38 +
      ((-28 : ℂ)) * h41 +
      ((182 : ℂ) + (140 : ℂ)*z^1) * h44 +
      ((70 : ℂ)) * h45 +
      ((1862 : ℂ) + (-98 : ℂ)*z^1 + (-896 : ℂ)*z^2 + (-392 : ℂ)*z^3 + (-56 : ℂ)*z^4) * h46 +
      ((-1554 : ℂ)) * h47 +
      ((483 : ℂ)) * h48 +
      ((-497 : ℂ)) * h50 +
      ((-112 : ℂ)) * h52 +
      ((147 : ℂ)) * h53 +
      ((21 : ℂ)) * h54 +
      ((-6216 : ℂ) + (-3948 : ℂ)*z^1 + (-1624 : ℂ)*z^2 + (-448 : ℂ)*z^3) * h58 +
      ((6209 : ℂ) + (3913 : ℂ)*z^1 + (1358 : ℂ)*z^2 + (84 : ℂ)*z^3) * h59 +
      ((-42 : ℂ)*z^1) * h60 +
      ((-1932 : ℂ)) * h61 +
      ((2016 : ℂ)) * h62 +
      ((301 : ℂ) + (-154 : ℂ)*z^1 + (-196 : ℂ)*z^2) * h63 +
      ((301 : ℂ) + (-154 : ℂ)*z^1 + (-196 : ℂ)*z^2) * h64 +
      ((28 : ℂ)) * h65 +
      ((42 : ℂ) + (-42 : ℂ)*z^1 + (42 : ℂ)*z^2 + (140 : ℂ)*z^3) * h67 +
      ((-280 : ℂ) + (-56 : ℂ)*z^1) * h68 +
      ((49 : ℂ)) * h74 +
      ((210 : ℂ)*z^1) * h77 +
      ((-147 : ℂ)) * h78 +
      ((-112 : ℂ)) * h79 +
      ((-735 : ℂ) + (329 : ℂ)*z^1 + (-42 : ℂ)*z^2 + (-140 : ℂ)*z^3) * h80 +
      ((322 : ℂ) + (-168 : ℂ)*z^1 + (-280 : ℂ)*z^2) * h82 +
      ((700 : ℂ) + (280 : ℂ)*z^1) * h84 +
      ((-126 : ℂ)*z^1) * h85 +
      ((-42 : ℂ)) * h87 +
      ((-392 : ℂ)) * h88 +
      ((-1995 : ℂ) + (-1470 : ℂ)*z^1 + (-588 : ℂ)*z^2 + (-56 : ℂ)*z^3) * h89 +
      ((1778 : ℂ) + (1148 : ℂ)*z^1 + (280 : ℂ)*z^2) * h91 +
      ((126 : ℂ)) * h92 +
      ((42 : ℂ)) * h94 +
      ((42 : ℂ)) * h95 +
      ((-3479 : ℂ) + (-287 : ℂ)*z^1 + (378 : ℂ)*z^2 + (308 : ℂ)*z^3 + (56 : ℂ)*z^4) * h96 +
      ((3479 : ℂ)) * h97 +
      ((525 : ℂ)) * h98 +
      ((4123 : ℂ) + (2534 : ℂ)*z^1 + (924 : ℂ)*z^2 + (56 : ℂ)*z^3) * h99 +
      ((-4592 : ℂ) + (-2660 : ℂ)*z^1 + (-728 : ℂ)*z^2 + (-56 : ℂ)*z^3) * h101 +
      ((-1974 : ℂ)) * h102 +
      ((1890 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_4 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 4 = ((1 : ℂ)*z^3)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h25 := h 12 2
  rw [globalLinear7_row_25] at h25
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h33 := h 1 20
  rw [globalLinear7_compact_row_33] at h33
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h37 := h 6 17
  rw [globalLinear7_compact_row_37] at h37
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h44 := h 0 12
  rw [globalLinear7_compact_row_44] at h44
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h48 := h 1 26
  rw [globalLinear7_compact_row_48] at h48
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h52 := h 4 23
  rw [globalLinear7_row_52] at h52
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h60 := h 12 0
  rw [globalLinear7_row_60] at h60
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h63 := h 4 19
  rw [globalLinear7_compact_row_63] at h63
  have h64 := h 4 28
  rw [globalLinear7_compact_row_64] at h64
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h67 := h 0 1
  rw [globalLinear7_row_67] at h67
  have h68 := h 0 6
  rw [globalLinear7_row_68] at h68
  have h74 := h 1 16
  rw [globalLinear7_row_74] at h74
  have h77 := h 6 0
  rw [globalLinear7_row_77] at h77
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h80 := h 6 19
  rw [globalLinear7_row_80] at h80
  have h82 := h 0 4
  rw [globalLinear7_row_82] at h82
  have h84 := h 1 17
  rw [globalLinear7_compact_row_84] at h84
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h87 := h 12 3
  rw [globalLinear7_row_87] at h87
  have h88 := h 1 11
  rw [globalLinear7_compact_row_88] at h88
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h91 := h 1 19
  rw [globalLinear7_compact_row_91] at h91
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h94 := h 12 1
  rw [globalLinear7_row_94] at h94
  have h95 := h 12 8
  rw [globalLinear7_row_95] at h95
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((28 : ℂ)*z^2) * (m 4 - (((1 : ℂ)*z^3)*m 37)) = 0 := by
    linear_combination
      ((371 : ℂ) + (21 : ℂ)*z^1 + (-70 : ℂ)*z^2) * h0 +
      ((-651 : ℂ) + (21 : ℂ)*z^1 + (70 : ℂ)*z^2) * h1 +
      ((175 : ℂ) + (-210 : ℂ)*z^1 + (-112 : ℂ)*z^2) * h2 +
      ((210 : ℂ)*z^1 + (-91 : ℂ)*z^2) * h3 +
      ((-17 : ℂ)*z^1 + (20 : ℂ)*z^2) * h4 +
      ((-630 : ℂ) + (672 : ℂ)*z^1 + (133 : ℂ)*z^2 + (182 : ℂ)*z^3) * h5 +
      ((-280 : ℂ)) * h6 +
      ((1162 : ℂ) + (-476 : ℂ)*z^1) * h7 +
      ((-406 : ℂ) + (-217 : ℂ)*z^1 + (-98 : ℂ)*z^2) * h12 +
      ((602 : ℂ) + (644 : ℂ)*z^1 + (140 : ℂ)*z^2) * h13 +
      ((-637 : ℂ)) * h14 +
      ((-728 : ℂ) + (112 : ℂ)*z^1 + (14 : ℂ)*z^2) * h15 +
      ((609 : ℂ) + (105 : ℂ)*z^1 + (-154 : ℂ)*z^2 + (-28 : ℂ)*z^3) * h16 +
      ((224 : ℂ) + (140 : ℂ)*z^1 + (140 : ℂ)*z^2) * h19 +
      ((448 : ℂ) + (77 : ℂ)*z^1 + (42 : ℂ)*z^2 + (-84 : ℂ)*z^3) * h22 +
      ((91 : ℂ) + (-42 : ℂ)*z^1 + (112 : ℂ)*z^2) * h23 +
      ((-7 : ℂ) + (511 : ℂ)*z^1) * h24 +
      ((-140 : ℂ)*z^1) * h25 +
      ((-245 : ℂ) + (147 : ℂ)*z^1 + (168 : ℂ)*z^2) * h26 +
      ((42 : ℂ)) * h27 +
      ((-238 : ℂ) + (-140 : ℂ)*z^1) * h30 +
      ((-469 : ℂ) + (721 : ℂ)*z^1 + (294 : ℂ)*z^2 + (28 : ℂ)*z^3) * h32 +
      ((-525 : ℂ) + (-98 : ℂ)*z^1) * h33 +
      ((364 : ℂ) + (-707 : ℂ)*z^1 + (-294 : ℂ)*z^2 + (-28 : ℂ)*z^3) * h34 +
      ((609 : ℂ) + (294 : ℂ)*z^1 + (28 : ℂ)*z^2) * h35 +
      ((-70 : ℂ)) * h36 +
      ((-483 : ℂ) + (-119 : ℂ)*z^1 + (70 : ℂ)*z^2) * h37 +
      ((651 : ℂ) + (273 : ℂ)*z^1 + (98 : ℂ)*z^2) * h38 +
      ((-168 : ℂ)) * h41 +
      ((70 : ℂ)) * h44 +
      ((154 : ℂ)) * h45 +
      ((238 : ℂ) + (-294 : ℂ)*z^1 + (-196 : ℂ)*z^2 + (-28 : ℂ)*z^3) * h46 +
      ((-518 : ℂ)) * h47 +
      ((77 : ℂ)) * h48 +
      ((273 : ℂ)) * h50 +
      ((28 : ℂ)) * h52 +
      ((77 : ℂ)) * h53 +
      ((7 : ℂ)) * h54 +
      ((-1652 : ℂ) + (-812 : ℂ)*z^1 + (-224 : ℂ)*z^2) * h58 +
      ((1351 : ℂ) + (679 : ℂ)*z^1 + (42 : ℂ)*z^2) * h59 +
      ((-70 : ℂ)*z^1) * h60 +
      ((-504 : ℂ)) * h61 +
      ((644 : ℂ)) * h62 +
      ((-77 : ℂ) + (-98 : ℂ)*z^1) * h63 +
      ((-77 : ℂ) + (-98 : ℂ)*z^1) * h64 +
      ((168 : ℂ)) * h65 +
      ((70 : ℂ) + (-70 : ℂ)*z^1 + (70 : ℂ)*z^2) * h67 +
      ((-28 : ℂ)) * h68 +
      ((259 : ℂ)) * h74 +
      ((210 : ℂ)*z^1) * h77 +
      ((-77 : ℂ)) * h78 +
      ((84 : ℂ)) * h79 +
      ((-189 : ℂ) + (-21 : ℂ)*z^1 + (-70 : ℂ)*z^2) * h80 +
      ((98 : ℂ) + (-140 : ℂ)*z^1) * h82 +
      ((140 : ℂ)) * h84 +
      ((-70 : ℂ)*z^1) * h85 +
      ((-70 : ℂ)) * h87 +
      ((-252 : ℂ)) * h88 +
      ((-581 : ℂ) + (-294 : ℂ)*z^1 + (-28 : ℂ)*z^2) * h89 +
      ((574 : ℂ) + (140 : ℂ)*z^1) * h91 +
      ((70 : ℂ)) * h92 +
      ((70 : ℂ)) * h94 +
      ((70 : ℂ)) * h95 +
      ((-973 : ℂ) + (35 : ℂ)*z^1 + (154 : ℂ)*z^2 + (28 : ℂ)*z^3) * h96 +
      ((973 : ℂ)) * h97 +
      ((-105 : ℂ)) * h98 +
      ((1113 : ℂ) + (462 : ℂ)*z^1 + (28 : ℂ)*z^2) * h99 +
      ((-1176 : ℂ) + (-364 : ℂ)*z^1 + (-28 : ℂ)*z^2) * h101 +
      ((-574 : ℂ)) * h102 +
      ((434 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_5 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 5 = ((1 : ℂ)*z^3)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h33 := h 1 20
  rw [globalLinear7_compact_row_33] at h33
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h37 := h 6 17
  rw [globalLinear7_compact_row_37] at h37
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h48 := h 1 26
  rw [globalLinear7_compact_row_48] at h48
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h63 := h 4 19
  rw [globalLinear7_compact_row_63] at h63
  have h64 := h 4 28
  rw [globalLinear7_compact_row_64] at h64
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h74 := h 1 16
  rw [globalLinear7_row_74] at h74
  have h77 := h 6 0
  rw [globalLinear7_row_77] at h77
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h80 := h 6 19
  rw [globalLinear7_row_80] at h80
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h88 := h 1 11
  rw [globalLinear7_compact_row_88] at h88
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h91 := h 1 19
  rw [globalLinear7_compact_row_91] at h91
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((2 : ℂ)*z^1) * (m 5 - (((1 : ℂ)*z^3)*m 37)) = 0 := by
    linear_combination
      ((-17 : ℂ) + (5 : ℂ)*z^1) * h0 +
      ((-9 : ℂ) + (5 : ℂ)*z^1) * h1 +
      ((21 : ℂ) + (-8 : ℂ)*z^1) * h2 +
      ((22 : ℂ)*z^1 + (-5 : ℂ)*z^2) * h3 +
      ((1 : ℂ)*z^1) * h4 +
      ((-123 : ℂ) + (-22 : ℂ)*z^1 + (13 : ℂ)*z^2) * h5 +
      ((75 : ℂ)) * h6 +
      ((87 : ℂ) + (12 : ℂ)*z^1) * h7 +
      ((-8 : ℂ) + (-7 : ℂ)*z^1) * h12 +
      ((16 : ℂ) + (10 : ℂ)*z^1) * h13 +
      ((-5 : ℂ)) * h14 +
      ((-14 : ℂ) + (-4 : ℂ)*z^1) * h15 +
      ((-31 : ℂ) + (-1 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h16 +
      ((2 : ℂ)) * h19 +
      ((14 : ℂ) + (3 : ℂ)*z^1 + (-6 : ℂ)*z^2) * h22 +
      ((-3 : ℂ) + (8 : ℂ)*z^1) * h23 +
      ((4 : ℂ) + (7 : ℂ)*z^1) * h24 +
      ((9 : ℂ) + (7 : ℂ)*z^1) * h26 +
      ((-3 : ℂ)) * h27 +
      ((28 : ℂ)) * h30 +
      ((-15 : ℂ) + (11 : ℂ)*z^1 + (2 : ℂ)*z^2) * h32 +
      ((-7 : ℂ)) * h33 +
      ((16 : ℂ) + (-11 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h34 +
      ((11 : ℂ) + (2 : ℂ)*z^1) * h35 +
      ((-2 : ℂ)) * h36 +
      ((-11 : ℂ) + (5 : ℂ)*z^1) * h37 +
      ((7 : ℂ) + (7 : ℂ)*z^1) * h38 +
      ((2 : ℂ)) * h41 +
      ((-2 : ℂ)) * h45 +
      ((10 : ℂ) + (-4 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h46 +
      ((-16 : ℂ)) * h47 +
      ((-7 : ℂ)) * h48 +
      ((3 : ℂ)) * h50 +
      ((-2 : ℂ)) * h53 +
      ((-4 : ℂ)) * h54 +
      ((-28 : ℂ) + (-16 : ℂ)*z^1) * h58 +
      ((31 : ℂ) + (3 : ℂ)*z^1) * h59 +
      ((-11 : ℂ)) * h61 +
      ((11 : ℂ)) * h62 +
      ((-7 : ℂ)) * h63 +
      ((-7 : ℂ)) * h64 +
      ((-2 : ℂ)) * h65 +
      ((5 : ℂ)) * h74 +
      ((2 : ℂ)*z^1) * h77 +
      ((2 : ℂ)) * h78 +
      ((-26 : ℂ)) * h79 +
      ((1 : ℂ) + (-5 : ℂ)*z^1) * h80 +
      ((-2 : ℂ)*z^1) * h85 +
      ((2 : ℂ)) * h88 +
      ((-11 : ℂ) + (-2 : ℂ)*z^1) * h89 +
      ((10 : ℂ)) * h91 +
      ((2 : ℂ)) * h92 +
      ((-23 : ℂ) + (1 : ℂ)*z^1 + (2 : ℂ)*z^2) * h96 +
      ((23 : ℂ)) * h97 +
      ((-5 : ℂ)) * h98 +
      ((23 : ℂ) + (2 : ℂ)*z^1) * h99 +
      ((-16 : ℂ) + (-2 : ℂ)*z^1) * h101 +
      ((-11 : ℂ)) * h102 +
      ((11 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_6 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 6 = ((1 : ℂ)*z^2)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h25 := h 12 2
  rw [globalLinear7_row_25] at h25
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h33 := h 1 20
  rw [globalLinear7_compact_row_33] at h33
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h37 := h 6 17
  rw [globalLinear7_compact_row_37] at h37
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h44 := h 0 12
  rw [globalLinear7_compact_row_44] at h44
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h48 := h 1 26
  rw [globalLinear7_compact_row_48] at h48
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h60 := h 12 0
  rw [globalLinear7_row_60] at h60
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h63 := h 4 19
  rw [globalLinear7_compact_row_63] at h63
  have h64 := h 4 28
  rw [globalLinear7_compact_row_64] at h64
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h67 := h 0 1
  rw [globalLinear7_row_67] at h67
  have h68 := h 0 6
  rw [globalLinear7_row_68] at h68
  have h74 := h 1 16
  rw [globalLinear7_row_74] at h74
  have h77 := h 6 0
  rw [globalLinear7_row_77] at h77
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h80 := h 6 19
  rw [globalLinear7_row_80] at h80
  have h82 := h 0 4
  rw [globalLinear7_row_82] at h82
  have h84 := h 1 17
  rw [globalLinear7_compact_row_84] at h84
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h87 := h 12 3
  rw [globalLinear7_row_87] at h87
  have h88 := h 1 11
  rw [globalLinear7_compact_row_88] at h88
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h91 := h 1 19
  rw [globalLinear7_compact_row_91] at h91
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h94 := h 12 1
  rw [globalLinear7_row_94] at h94
  have h95 := h 12 8
  rw [globalLinear7_row_95] at h95
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((28 : ℂ)*z^3) * (m 6 - (((1 : ℂ)*z^2)*m 37)) = 0 := by
    linear_combination
      ((371 : ℂ) + (21 : ℂ)*z^1 + (-70 : ℂ)*z^2) * h0 +
      ((-651 : ℂ) + (21 : ℂ)*z^1 + (70 : ℂ)*z^2) * h1 +
      ((175 : ℂ) + (-210 : ℂ)*z^1 + (-112 : ℂ)*z^2) * h2 +
      ((210 : ℂ)*z^1 + (-91 : ℂ)*z^2) * h3 +
      ((-17 : ℂ)*z^1 + (20 : ℂ)*z^2) * h4 +
      ((-546 : ℂ) + (672 : ℂ)*z^1 + (133 : ℂ)*z^2 + (182 : ℂ)*z^3) * h5 +
      ((-336 : ℂ)) * h6 +
      ((1106 : ℂ) + (-476 : ℂ)*z^1) * h7 +
      ((-406 : ℂ) + (-217 : ℂ)*z^1 + (-98 : ℂ)*z^2) * h12 +
      ((602 : ℂ) + (644 : ℂ)*z^1 + (140 : ℂ)*z^2) * h13 +
      ((-637 : ℂ)) * h14 +
      ((-756 : ℂ) + (112 : ℂ)*z^1 + (14 : ℂ)*z^2) * h15 +
      ((665 : ℂ) + (105 : ℂ)*z^1 + (-154 : ℂ)*z^2 + (-28 : ℂ)*z^3) * h16 +
      ((224 : ℂ) + (140 : ℂ)*z^1 + (140 : ℂ)*z^2) * h19 +
      ((448 : ℂ) + (77 : ℂ)*z^1 + (42 : ℂ)*z^2 + (-84 : ℂ)*z^3) * h22 +
      ((91 : ℂ) + (-42 : ℂ)*z^1 + (112 : ℂ)*z^2) * h23 +
      ((-7 : ℂ) + (511 : ℂ)*z^1) * h24 +
      ((-140 : ℂ)*z^1) * h25 +
      ((-245 : ℂ) + (147 : ℂ)*z^1 + (168 : ℂ)*z^2) * h26 +
      ((42 : ℂ)) * h27 +
      ((-238 : ℂ) + (-140 : ℂ)*z^1) * h30 +
      ((-497 : ℂ) + (721 : ℂ)*z^1 + (294 : ℂ)*z^2 + (28 : ℂ)*z^3) * h32 +
      ((-525 : ℂ) + (-98 : ℂ)*z^1) * h33 +
      ((392 : ℂ) + (-707 : ℂ)*z^1 + (-294 : ℂ)*z^2 + (-28 : ℂ)*z^3) * h34 +
      ((609 : ℂ) + (294 : ℂ)*z^1 + (28 : ℂ)*z^2) * h35 +
      ((-70 : ℂ)) * h36 +
      ((-483 : ℂ) + (-119 : ℂ)*z^1 + (70 : ℂ)*z^2) * h37 +
      ((651 : ℂ) + (273 : ℂ)*z^1 + (98 : ℂ)*z^2) * h38 +
      ((-168 : ℂ)) * h41 +
      ((70 : ℂ)) * h44 +
      ((182 : ℂ)) * h45 +
      ((238 : ℂ) + (-294 : ℂ)*z^1 + (-196 : ℂ)*z^2 + (-28 : ℂ)*z^3) * h46 +
      ((-518 : ℂ)) * h47 +
      ((49 : ℂ)) * h48 +
      ((301 : ℂ)) * h50 +
      ((77 : ℂ)) * h53 +
      ((7 : ℂ)) * h54 +
      ((-1652 : ℂ) + (-812 : ℂ)*z^1 + (-224 : ℂ)*z^2) * h58 +
      ((1351 : ℂ) + (679 : ℂ)*z^1 + (42 : ℂ)*z^2) * h59 +
      ((-70 : ℂ)*z^1) * h60 +
      ((-532 : ℂ)) * h61 +
      ((672 : ℂ)) * h62 +
      ((-77 : ℂ) + (-98 : ℂ)*z^1) * h63 +
      ((-77 : ℂ) + (-98 : ℂ)*z^1) * h64 +
      ((168 : ℂ)) * h65 +
      ((70 : ℂ) + (-70 : ℂ)*z^1 + (70 : ℂ)*z^2) * h67 +
      ((-28 : ℂ)) * h68 +
      ((259 : ℂ)) * h74 +
      ((210 : ℂ)*z^1) * h77 +
      ((-77 : ℂ)) * h78 +
      ((84 : ℂ)) * h79 +
      ((-189 : ℂ) + (-21 : ℂ)*z^1 + (-70 : ℂ)*z^2) * h80 +
      ((98 : ℂ) + (-140 : ℂ)*z^1) * h82 +
      ((140 : ℂ)) * h84 +
      ((-70 : ℂ)*z^1) * h85 +
      ((-70 : ℂ)) * h87 +
      ((-252 : ℂ)) * h88 +
      ((-581 : ℂ) + (-294 : ℂ)*z^1 + (-28 : ℂ)*z^2) * h89 +
      ((574 : ℂ) + (140 : ℂ)*z^1) * h91 +
      ((70 : ℂ)) * h92 +
      ((70 : ℂ)) * h94 +
      ((70 : ℂ)) * h95 +
      ((-1001 : ℂ) + (35 : ℂ)*z^1 + (154 : ℂ)*z^2 + (28 : ℂ)*z^3) * h96 +
      ((1001 : ℂ)) * h97 +
      ((-105 : ℂ)) * h98 +
      ((1113 : ℂ) + (462 : ℂ)*z^1 + (28 : ℂ)*z^2) * h99 +
      ((-1176 : ℂ) + (-364 : ℂ)*z^1 + (-28 : ℂ)*z^2) * h101 +
      ((-574 : ℂ)) * h102 +
      ((434 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_7 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 7 = ((1 : ℂ)*z^2)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h25 := h 12 2
  rw [globalLinear7_row_25] at h25
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h33 := h 1 20
  rw [globalLinear7_compact_row_33] at h33
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h37 := h 6 17
  rw [globalLinear7_compact_row_37] at h37
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h48 := h 1 26
  rw [globalLinear7_compact_row_48] at h48
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h63 := h 4 19
  rw [globalLinear7_compact_row_63] at h63
  have h64 := h 4 28
  rw [globalLinear7_compact_row_64] at h64
  have h74 := h 1 16
  rw [globalLinear7_row_74] at h74
  have h77 := h 6 0
  rw [globalLinear7_row_77] at h77
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h80 := h 6 19
  rw [globalLinear7_row_80] at h80
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h91 := h 1 19
  rw [globalLinear7_compact_row_91] at h91
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((2 : ℂ)*z^2) * (m 7 - (((1 : ℂ)*z^2)*m 37)) = 0 := by
    linear_combination
      ((-9 : ℂ) + (5 : ℂ)*z^1) * h0 +
      ((-11 : ℂ) + (5 : ℂ)*z^1) * h1 +
      ((15 : ℂ) + (-8 : ℂ)*z^1) * h2 +
      ((18 : ℂ)*z^1 + (-5 : ℂ)*z^2) * h3 +
      ((1 : ℂ)*z^1) * h4 +
      ((-95 : ℂ) + (-12 : ℂ)*z^1 + (13 : ℂ)*z^2) * h5 +
      ((53 : ℂ)) * h6 +
      ((73 : ℂ) + (6 : ℂ)*z^1) * h7 +
      ((-6 : ℂ) + (-7 : ℂ)*z^1) * h12 +
      ((16 : ℂ) + (10 : ℂ)*z^1) * h13 +
      ((-9 : ℂ)) * h14 +
      ((-16 : ℂ) + (-4 : ℂ)*z^1) * h15 +
      ((-17 : ℂ) + (-1 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h16 +
      ((2 : ℂ)) * h19 +
      ((14 : ℂ) + (3 : ℂ)*z^1 + (-6 : ℂ)*z^2) * h22 +
      ((-3 : ℂ) + (8 : ℂ)*z^1) * h23 +
      ((2 : ℂ) + (9 : ℂ)*z^1) * h24 +
      ((-2 : ℂ)*z^1) * h25 +
      ((5 : ℂ) + (7 : ℂ)*z^1) * h26 +
      ((-3 : ℂ)) * h27 +
      ((18 : ℂ)) * h30 +
      ((-13 : ℂ) + (11 : ℂ)*z^1 + (2 : ℂ)*z^2) * h32 +
      ((-7 : ℂ)) * h33 +
      ((14 : ℂ) + (-11 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h34 +
      ((11 : ℂ) + (2 : ℂ)*z^1) * h35 +
      ((-2 : ℂ)) * h36 +
      ((-9 : ℂ) + (5 : ℂ)*z^1) * h37 +
      ((9 : ℂ) + (7 : ℂ)*z^1) * h38 +
      ((6 : ℂ) + (-4 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h46 +
      ((-16 : ℂ)) * h47 +
      ((-5 : ℂ)) * h48 +
      ((5 : ℂ)) * h50 +
      ((-2 : ℂ)) * h54 +
      ((-28 : ℂ) + (-16 : ℂ)*z^1) * h58 +
      ((29 : ℂ) + (3 : ℂ)*z^1) * h59 +
      ((-9 : ℂ)) * h61 +
      ((11 : ℂ)) * h62 +
      ((-7 : ℂ)) * h63 +
      ((-7 : ℂ)) * h64 +
      ((5 : ℂ)) * h74 +
      ((2 : ℂ)*z^1) * h77 +
      ((-18 : ℂ)) * h79 +
      ((-1 : ℂ) + (-5 : ℂ)*z^1) * h80 +
      ((-2 : ℂ)*z^1) * h85 +
      ((-11 : ℂ) + (-2 : ℂ)*z^1) * h89 +
      ((10 : ℂ)) * h91 +
      ((2 : ℂ)) * h92 +
      ((-21 : ℂ) + (1 : ℂ)*z^1 + (2 : ℂ)*z^2) * h96 +
      ((23 : ℂ)) * h97 +
      ((-5 : ℂ)) * h98 +
      ((23 : ℂ) + (2 : ℂ)*z^1) * h99 +
      ((-16 : ℂ) + (-2 : ℂ)*z^1) * h101 +
      ((-11 : ℂ)) * h102 +
      ((11 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_8 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 8 = ((1 : ℂ)*z^2)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h25 := h 12 2
  rw [globalLinear7_row_25] at h25
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h33 := h 1 20
  rw [globalLinear7_compact_row_33] at h33
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h37 := h 6 17
  rw [globalLinear7_compact_row_37] at h37
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h44 := h 0 12
  rw [globalLinear7_compact_row_44] at h44
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h48 := h 1 26
  rw [globalLinear7_compact_row_48] at h48
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h52 := h 4 23
  rw [globalLinear7_row_52] at h52
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h60 := h 12 0
  rw [globalLinear7_row_60] at h60
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h63 := h 4 19
  rw [globalLinear7_compact_row_63] at h63
  have h64 := h 4 28
  rw [globalLinear7_compact_row_64] at h64
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h67 := h 0 1
  rw [globalLinear7_row_67] at h67
  have h68 := h 0 6
  rw [globalLinear7_row_68] at h68
  have h74 := h 1 16
  rw [globalLinear7_row_74] at h74
  have h77 := h 6 0
  rw [globalLinear7_row_77] at h77
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h80 := h 6 19
  rw [globalLinear7_row_80] at h80
  have h82 := h 0 4
  rw [globalLinear7_row_82] at h82
  have h84 := h 1 17
  rw [globalLinear7_compact_row_84] at h84
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h87 := h 12 3
  rw [globalLinear7_row_87] at h87
  have h88 := h 1 11
  rw [globalLinear7_compact_row_88] at h88
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h91 := h 1 19
  rw [globalLinear7_compact_row_91] at h91
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h94 := h 12 1
  rw [globalLinear7_row_94] at h94
  have h95 := h 12 8
  rw [globalLinear7_row_95] at h95
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((28 : ℂ)*z^3) * (m 8 - (((1 : ℂ)*z^2)*m 37)) = 0 := by
    linear_combination
      ((371 : ℂ) + (21 : ℂ)*z^1 + (-70 : ℂ)*z^2) * h0 +
      ((-651 : ℂ) + (21 : ℂ)*z^1 + (70 : ℂ)*z^2) * h1 +
      ((175 : ℂ) + (-210 : ℂ)*z^1 + (-112 : ℂ)*z^2) * h2 +
      ((210 : ℂ)*z^1 + (-91 : ℂ)*z^2) * h3 +
      ((-17 : ℂ)*z^1 + (20 : ℂ)*z^2) * h4 +
      ((-546 : ℂ) + (672 : ℂ)*z^1 + (133 : ℂ)*z^2 + (182 : ℂ)*z^3) * h5 +
      ((-336 : ℂ)) * h6 +
      ((1106 : ℂ) + (-476 : ℂ)*z^1) * h7 +
      ((-406 : ℂ) + (-217 : ℂ)*z^1 + (-98 : ℂ)*z^2) * h12 +
      ((602 : ℂ) + (644 : ℂ)*z^1 + (140 : ℂ)*z^2) * h13 +
      ((-637 : ℂ)) * h14 +
      ((-728 : ℂ) + (112 : ℂ)*z^1 + (14 : ℂ)*z^2) * h15 +
      ((637 : ℂ) + (105 : ℂ)*z^1 + (-154 : ℂ)*z^2 + (-28 : ℂ)*z^3) * h16 +
      ((224 : ℂ) + (140 : ℂ)*z^1 + (140 : ℂ)*z^2) * h19 +
      ((448 : ℂ) + (77 : ℂ)*z^1 + (42 : ℂ)*z^2 + (-84 : ℂ)*z^3) * h22 +
      ((91 : ℂ) + (-42 : ℂ)*z^1 + (112 : ℂ)*z^2) * h23 +
      ((-7 : ℂ) + (511 : ℂ)*z^1) * h24 +
      ((-140 : ℂ)*z^1) * h25 +
      ((-245 : ℂ) + (147 : ℂ)*z^1 + (168 : ℂ)*z^2) * h26 +
      ((42 : ℂ)) * h27 +
      ((-238 : ℂ) + (-140 : ℂ)*z^1) * h30 +
      ((-469 : ℂ) + (721 : ℂ)*z^1 + (294 : ℂ)*z^2 + (28 : ℂ)*z^3) * h32 +
      ((-525 : ℂ) + (-98 : ℂ)*z^1) * h33 +
      ((364 : ℂ) + (-707 : ℂ)*z^1 + (-294 : ℂ)*z^2 + (-28 : ℂ)*z^3) * h34 +
      ((609 : ℂ) + (294 : ℂ)*z^1 + (28 : ℂ)*z^2) * h35 +
      ((-70 : ℂ)) * h36 +
      ((-483 : ℂ) + (-119 : ℂ)*z^1 + (70 : ℂ)*z^2) * h37 +
      ((651 : ℂ) + (273 : ℂ)*z^1 + (98 : ℂ)*z^2) * h38 +
      ((-168 : ℂ)) * h41 +
      ((70 : ℂ)) * h44 +
      ((154 : ℂ)) * h45 +
      ((238 : ℂ) + (-294 : ℂ)*z^1 + (-196 : ℂ)*z^2 + (-28 : ℂ)*z^3) * h46 +
      ((-518 : ℂ)) * h47 +
      ((77 : ℂ)) * h48 +
      ((273 : ℂ)) * h50 +
      ((28 : ℂ)) * h52 +
      ((77 : ℂ)) * h53 +
      ((7 : ℂ)) * h54 +
      ((-1652 : ℂ) + (-812 : ℂ)*z^1 + (-224 : ℂ)*z^2) * h58 +
      ((1351 : ℂ) + (679 : ℂ)*z^1 + (42 : ℂ)*z^2) * h59 +
      ((-70 : ℂ)*z^1) * h60 +
      ((-504 : ℂ)) * h61 +
      ((644 : ℂ)) * h62 +
      ((-77 : ℂ) + (-98 : ℂ)*z^1) * h63 +
      ((-77 : ℂ) + (-98 : ℂ)*z^1) * h64 +
      ((168 : ℂ)) * h65 +
      ((70 : ℂ) + (-70 : ℂ)*z^1 + (70 : ℂ)*z^2) * h67 +
      ((-28 : ℂ)) * h68 +
      ((259 : ℂ)) * h74 +
      ((210 : ℂ)*z^1) * h77 +
      ((-77 : ℂ)) * h78 +
      ((84 : ℂ)) * h79 +
      ((-189 : ℂ) + (-21 : ℂ)*z^1 + (-70 : ℂ)*z^2) * h80 +
      ((98 : ℂ) + (-140 : ℂ)*z^1) * h82 +
      ((140 : ℂ)) * h84 +
      ((-70 : ℂ)*z^1) * h85 +
      ((-70 : ℂ)) * h87 +
      ((-252 : ℂ)) * h88 +
      ((-581 : ℂ) + (-294 : ℂ)*z^1 + (-28 : ℂ)*z^2) * h89 +
      ((574 : ℂ) + (140 : ℂ)*z^1) * h91 +
      ((70 : ℂ)) * h92 +
      ((70 : ℂ)) * h94 +
      ((70 : ℂ)) * h95 +
      ((-973 : ℂ) + (35 : ℂ)*z^1 + (154 : ℂ)*z^2 + (28 : ℂ)*z^3) * h96 +
      ((973 : ℂ)) * h97 +
      ((-105 : ℂ)) * h98 +
      ((1113 : ℂ) + (462 : ℂ)*z^1 + (28 : ℂ)*z^2) * h99 +
      ((-1176 : ℂ) + (-364 : ℂ)*z^1 + (-28 : ℂ)*z^2) * h101 +
      ((-574 : ℂ)) * h102 +
      ((434 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_9 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 9 = ((1 : ℂ)*z^2)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h25 := h 12 2
  rw [globalLinear7_row_25] at h25
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h33 := h 1 20
  rw [globalLinear7_compact_row_33] at h33
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h37 := h 6 17
  rw [globalLinear7_compact_row_37] at h37
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h48 := h 1 26
  rw [globalLinear7_compact_row_48] at h48
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h63 := h 4 19
  rw [globalLinear7_compact_row_63] at h63
  have h64 := h 4 28
  rw [globalLinear7_compact_row_64] at h64
  have h74 := h 1 16
  rw [globalLinear7_row_74] at h74
  have h77 := h 6 0
  rw [globalLinear7_row_77] at h77
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h80 := h 6 19
  rw [globalLinear7_row_80] at h80
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h91 := h 1 19
  rw [globalLinear7_compact_row_91] at h91
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((2 : ℂ)*z^2) * (m 9 - (((1 : ℂ)*z^2)*m 37)) = 0 := by
    linear_combination
      ((-9 : ℂ) + (5 : ℂ)*z^1) * h0 +
      ((-11 : ℂ) + (5 : ℂ)*z^1) * h1 +
      ((15 : ℂ) + (-8 : ℂ)*z^1) * h2 +
      ((18 : ℂ)*z^1 + (-5 : ℂ)*z^2) * h3 +
      ((1 : ℂ)*z^1) * h4 +
      ((-95 : ℂ) + (-12 : ℂ)*z^1 + (13 : ℂ)*z^2) * h5 +
      ((53 : ℂ)) * h6 +
      ((73 : ℂ) + (6 : ℂ)*z^1) * h7 +
      ((-6 : ℂ) + (-7 : ℂ)*z^1) * h12 +
      ((16 : ℂ) + (10 : ℂ)*z^1) * h13 +
      ((-9 : ℂ)) * h14 +
      ((-16 : ℂ) + (-4 : ℂ)*z^1) * h15 +
      ((-17 : ℂ) + (-1 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h16 +
      ((2 : ℂ)) * h19 +
      ((14 : ℂ) + (3 : ℂ)*z^1 + (-6 : ℂ)*z^2) * h22 +
      ((-3 : ℂ) + (8 : ℂ)*z^1) * h23 +
      ((2 : ℂ) + (9 : ℂ)*z^1) * h24 +
      ((-2 : ℂ)*z^1) * h25 +
      ((5 : ℂ) + (7 : ℂ)*z^1) * h26 +
      ((-3 : ℂ)) * h27 +
      ((18 : ℂ)) * h30 +
      ((-13 : ℂ) + (11 : ℂ)*z^1 + (2 : ℂ)*z^2) * h32 +
      ((-7 : ℂ)) * h33 +
      ((14 : ℂ) + (-11 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h34 +
      ((11 : ℂ) + (2 : ℂ)*z^1) * h35 +
      ((-2 : ℂ)) * h36 +
      ((-9 : ℂ) + (5 : ℂ)*z^1) * h37 +
      ((9 : ℂ) + (7 : ℂ)*z^1) * h38 +
      ((6 : ℂ) + (-4 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h46 +
      ((-16 : ℂ)) * h47 +
      ((-5 : ℂ)) * h48 +
      ((5 : ℂ)) * h50 +
      ((-2 : ℂ)) * h54 +
      ((-28 : ℂ) + (-16 : ℂ)*z^1) * h58 +
      ((29 : ℂ) + (3 : ℂ)*z^1) * h59 +
      ((-11 : ℂ)) * h61 +
      ((13 : ℂ)) * h62 +
      ((-7 : ℂ)) * h63 +
      ((-7 : ℂ)) * h64 +
      ((5 : ℂ)) * h74 +
      ((2 : ℂ)*z^1) * h77 +
      ((-18 : ℂ)) * h79 +
      ((-1 : ℂ) + (-5 : ℂ)*z^1) * h80 +
      ((-2 : ℂ)*z^1) * h85 +
      ((-11 : ℂ) + (-2 : ℂ)*z^1) * h89 +
      ((10 : ℂ)) * h91 +
      ((2 : ℂ)) * h92 +
      ((-21 : ℂ) + (1 : ℂ)*z^1 + (2 : ℂ)*z^2) * h96 +
      ((23 : ℂ)) * h97 +
      ((-5 : ℂ)) * h98 +
      ((23 : ℂ) + (2 : ℂ)*z^1) * h99 +
      ((-16 : ℂ) + (-2 : ℂ)*z^1) * h101 +
      ((-11 : ℂ)) * h102 +
      ((11 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_10 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 10 = ((1 : ℂ)*z^1)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h33 := h 1 20
  rw [globalLinear7_compact_row_33] at h33
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h37 := h 6 17
  rw [globalLinear7_compact_row_37] at h37
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h48 := h 1 26
  rw [globalLinear7_compact_row_48] at h48
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h63 := h 4 19
  rw [globalLinear7_compact_row_63] at h63
  have h64 := h 4 28
  rw [globalLinear7_compact_row_64] at h64
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h74 := h 1 16
  rw [globalLinear7_row_74] at h74
  have h77 := h 6 0
  rw [globalLinear7_row_77] at h77
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h80 := h 6 19
  rw [globalLinear7_row_80] at h80
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h88 := h 1 11
  rw [globalLinear7_compact_row_88] at h88
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h91 := h 1 19
  rw [globalLinear7_compact_row_91] at h91
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((2 : ℂ)*z^3) * (m 10 - (((1 : ℂ)*z^1)*m 37)) = 0 := by
    linear_combination
      ((-17 : ℂ) + (5 : ℂ)*z^1) * h0 +
      ((-9 : ℂ) + (5 : ℂ)*z^1) * h1 +
      ((21 : ℂ) + (-8 : ℂ)*z^1) * h2 +
      ((22 : ℂ)*z^1 + (-5 : ℂ)*z^2) * h3 +
      ((1 : ℂ)*z^1) * h4 +
      ((-135 : ℂ) + (-22 : ℂ)*z^1 + (13 : ℂ)*z^2) * h5 +
      ((83 : ℂ)) * h6 +
      ((95 : ℂ) + (12 : ℂ)*z^1) * h7 +
      ((-8 : ℂ) + (-7 : ℂ)*z^1) * h12 +
      ((16 : ℂ) + (10 : ℂ)*z^1) * h13 +
      ((-5 : ℂ)) * h14 +
      ((-14 : ℂ) + (-4 : ℂ)*z^1) * h15 +
      ((-35 : ℂ) + (-1 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h16 +
      ((2 : ℂ)) * h19 +
      ((14 : ℂ) + (3 : ℂ)*z^1 + (-6 : ℂ)*z^2) * h22 +
      ((-3 : ℂ) + (8 : ℂ)*z^1) * h23 +
      ((4 : ℂ) + (7 : ℂ)*z^1) * h24 +
      ((9 : ℂ) + (7 : ℂ)*z^1) * h26 +
      ((-3 : ℂ)) * h27 +
      ((30 : ℂ)) * h30 +
      ((-15 : ℂ) + (11 : ℂ)*z^1 + (2 : ℂ)*z^2) * h32 +
      ((-7 : ℂ)) * h33 +
      ((16 : ℂ) + (-11 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h34 +
      ((11 : ℂ) + (2 : ℂ)*z^1) * h35 +
      ((-2 : ℂ)) * h36 +
      ((-11 : ℂ) + (5 : ℂ)*z^1) * h37 +
      ((7 : ℂ) + (7 : ℂ)*z^1) * h38 +
      ((2 : ℂ)) * h41 +
      ((-2 : ℂ)) * h45 +
      ((10 : ℂ) + (-4 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h46 +
      ((-16 : ℂ)) * h47 +
      ((-7 : ℂ)) * h48 +
      ((3 : ℂ)) * h50 +
      ((-2 : ℂ)) * h53 +
      ((-4 : ℂ)) * h54 +
      ((-28 : ℂ) + (-16 : ℂ)*z^1) * h58 +
      ((31 : ℂ) + (3 : ℂ)*z^1) * h59 +
      ((-11 : ℂ)) * h61 +
      ((11 : ℂ)) * h62 +
      ((-7 : ℂ)) * h63 +
      ((-7 : ℂ)) * h64 +
      ((-2 : ℂ)) * h65 +
      ((5 : ℂ)) * h74 +
      ((2 : ℂ)*z^1) * h77 +
      ((2 : ℂ)) * h78 +
      ((-28 : ℂ)) * h79 +
      ((1 : ℂ) + (-5 : ℂ)*z^1) * h80 +
      ((-2 : ℂ)*z^1) * h85 +
      ((2 : ℂ)) * h88 +
      ((-11 : ℂ) + (-2 : ℂ)*z^1) * h89 +
      ((10 : ℂ)) * h91 +
      ((2 : ℂ)) * h92 +
      ((-23 : ℂ) + (1 : ℂ)*z^1 + (2 : ℂ)*z^2) * h96 +
      ((23 : ℂ)) * h97 +
      ((-5 : ℂ)) * h98 +
      ((23 : ℂ) + (2 : ℂ)*z^1) * h99 +
      ((-16 : ℂ) + (-2 : ℂ)*z^1) * h101 +
      ((-13 : ℂ)) * h102 +
      ((13 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_11 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 11 = ((1 : ℂ)*z^1)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h33 := h 1 20
  rw [globalLinear7_compact_row_33] at h33
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h37 := h 6 17
  rw [globalLinear7_compact_row_37] at h37
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h48 := h 1 26
  rw [globalLinear7_compact_row_48] at h48
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h63 := h 4 19
  rw [globalLinear7_compact_row_63] at h63
  have h64 := h 4 28
  rw [globalLinear7_compact_row_64] at h64
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h74 := h 1 16
  rw [globalLinear7_row_74] at h74
  have h77 := h 6 0
  rw [globalLinear7_row_77] at h77
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h80 := h 6 19
  rw [globalLinear7_row_80] at h80
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h88 := h 1 11
  rw [globalLinear7_compact_row_88] at h88
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h91 := h 1 19
  rw [globalLinear7_compact_row_91] at h91
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((2 : ℂ)*z^3) * (m 11 - (((1 : ℂ)*z^1)*m 37)) = 0 := by
    linear_combination
      ((-17 : ℂ) + (5 : ℂ)*z^1) * h0 +
      ((-9 : ℂ) + (5 : ℂ)*z^1) * h1 +
      ((21 : ℂ) + (-8 : ℂ)*z^1) * h2 +
      ((22 : ℂ)*z^1 + (-5 : ℂ)*z^2) * h3 +
      ((1 : ℂ)*z^1) * h4 +
      ((-135 : ℂ) + (-22 : ℂ)*z^1 + (13 : ℂ)*z^2) * h5 +
      ((83 : ℂ)) * h6 +
      ((95 : ℂ) + (12 : ℂ)*z^1) * h7 +
      ((-8 : ℂ) + (-7 : ℂ)*z^1) * h12 +
      ((16 : ℂ) + (10 : ℂ)*z^1) * h13 +
      ((-5 : ℂ)) * h14 +
      ((-14 : ℂ) + (-4 : ℂ)*z^1) * h15 +
      ((-35 : ℂ) + (-1 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h16 +
      ((2 : ℂ)) * h19 +
      ((14 : ℂ) + (3 : ℂ)*z^1 + (-6 : ℂ)*z^2) * h22 +
      ((-3 : ℂ) + (8 : ℂ)*z^1) * h23 +
      ((4 : ℂ) + (7 : ℂ)*z^1) * h24 +
      ((9 : ℂ) + (7 : ℂ)*z^1) * h26 +
      ((-3 : ℂ)) * h27 +
      ((30 : ℂ)) * h30 +
      ((-15 : ℂ) + (11 : ℂ)*z^1 + (2 : ℂ)*z^2) * h32 +
      ((-7 : ℂ)) * h33 +
      ((16 : ℂ) + (-11 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h34 +
      ((11 : ℂ) + (2 : ℂ)*z^1) * h35 +
      ((-2 : ℂ)) * h36 +
      ((-11 : ℂ) + (5 : ℂ)*z^1) * h37 +
      ((7 : ℂ) + (7 : ℂ)*z^1) * h38 +
      ((2 : ℂ)) * h41 +
      ((-2 : ℂ)) * h45 +
      ((10 : ℂ) + (-4 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h46 +
      ((-16 : ℂ)) * h47 +
      ((-7 : ℂ)) * h48 +
      ((3 : ℂ)) * h50 +
      ((-2 : ℂ)) * h53 +
      ((-4 : ℂ)) * h54 +
      ((-28 : ℂ) + (-16 : ℂ)*z^1) * h58 +
      ((31 : ℂ) + (3 : ℂ)*z^1) * h59 +
      ((-11 : ℂ)) * h61 +
      ((11 : ℂ)) * h62 +
      ((-7 : ℂ)) * h63 +
      ((-7 : ℂ)) * h64 +
      ((-2 : ℂ)) * h65 +
      ((5 : ℂ)) * h74 +
      ((2 : ℂ)*z^1) * h77 +
      ((2 : ℂ)) * h78 +
      ((-28 : ℂ)) * h79 +
      ((1 : ℂ) + (-5 : ℂ)*z^1) * h80 +
      ((-2 : ℂ)*z^1) * h85 +
      ((2 : ℂ)) * h88 +
      ((-11 : ℂ) + (-2 : ℂ)*z^1) * h89 +
      ((10 : ℂ)) * h91 +
      ((2 : ℂ)) * h92 +
      ((-23 : ℂ) + (1 : ℂ)*z^1 + (2 : ℂ)*z^2) * h96 +
      ((23 : ℂ)) * h97 +
      ((-5 : ℂ)) * h98 +
      ((23 : ℂ) + (2 : ℂ)*z^1) * h99 +
      ((-16 : ℂ) + (-2 : ℂ)*z^1) * h101 +
      ((-11 : ℂ)) * h102 +
      ((11 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_12 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 12 = ((1 : ℂ)*z^3)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h25 := h 12 2
  rw [globalLinear7_row_25] at h25
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h33 := h 1 20
  rw [globalLinear7_compact_row_33] at h33
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h37 := h 6 17
  rw [globalLinear7_compact_row_37] at h37
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h44 := h 0 12
  rw [globalLinear7_compact_row_44] at h44
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h48 := h 1 26
  rw [globalLinear7_compact_row_48] at h48
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h52 := h 4 23
  rw [globalLinear7_row_52] at h52
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h60 := h 12 0
  rw [globalLinear7_row_60] at h60
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h63 := h 4 19
  rw [globalLinear7_compact_row_63] at h63
  have h64 := h 4 28
  rw [globalLinear7_compact_row_64] at h64
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h67 := h 0 1
  rw [globalLinear7_row_67] at h67
  have h68 := h 0 6
  rw [globalLinear7_row_68] at h68
  have h74 := h 1 16
  rw [globalLinear7_row_74] at h74
  have h77 := h 6 0
  rw [globalLinear7_row_77] at h77
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h80 := h 6 19
  rw [globalLinear7_row_80] at h80
  have h82 := h 0 4
  rw [globalLinear7_row_82] at h82
  have h84 := h 1 17
  rw [globalLinear7_compact_row_84] at h84
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h87 := h 12 3
  rw [globalLinear7_row_87] at h87
  have h88 := h 1 11
  rw [globalLinear7_compact_row_88] at h88
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h91 := h 1 19
  rw [globalLinear7_compact_row_91] at h91
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h94 := h 12 1
  rw [globalLinear7_row_94] at h94
  have h95 := h 12 8
  rw [globalLinear7_row_95] at h95
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((28 : ℂ)*z^2) * (m 12 - (((1 : ℂ)*z^3)*m 37)) = 0 := by
    linear_combination
      ((371 : ℂ) + (21 : ℂ)*z^1 + (-70 : ℂ)*z^2) * h0 +
      ((-651 : ℂ) + (21 : ℂ)*z^1 + (70 : ℂ)*z^2) * h1 +
      ((175 : ℂ) + (-210 : ℂ)*z^1 + (-112 : ℂ)*z^2) * h2 +
      ((210 : ℂ)*z^1 + (-91 : ℂ)*z^2) * h3 +
      ((-17 : ℂ)*z^1 + (20 : ℂ)*z^2) * h4 +
      ((-714 : ℂ) + (672 : ℂ)*z^1 + (133 : ℂ)*z^2 + (182 : ℂ)*z^3) * h5 +
      ((-252 : ℂ)) * h6 +
      ((1274 : ℂ) + (-476 : ℂ)*z^1) * h7 +
      ((-406 : ℂ) + (-217 : ℂ)*z^1 + (-98 : ℂ)*z^2) * h12 +
      ((602 : ℂ) + (644 : ℂ)*z^1 + (140 : ℂ)*z^2) * h13 +
      ((-693 : ℂ)) * h14 +
      ((-784 : ℂ) + (112 : ℂ)*z^1 + (14 : ℂ)*z^2) * h15 +
      ((665 : ℂ) + (105 : ℂ)*z^1 + (-154 : ℂ)*z^2 + (-28 : ℂ)*z^3) * h16 +
      ((224 : ℂ) + (140 : ℂ)*z^1 + (140 : ℂ)*z^2) * h19 +
      ((448 : ℂ) + (77 : ℂ)*z^1 + (42 : ℂ)*z^2 + (-84 : ℂ)*z^3) * h22 +
      ((91 : ℂ) + (-42 : ℂ)*z^1 + (112 : ℂ)*z^2) * h23 +
      ((-7 : ℂ) + (511 : ℂ)*z^1) * h24 +
      ((-140 : ℂ)*z^1) * h25 +
      ((-273 : ℂ) + (147 : ℂ)*z^1 + (168 : ℂ)*z^2) * h26 +
      ((14 : ℂ)) * h27 +
      ((-238 : ℂ) + (-140 : ℂ)*z^1) * h30 +
      ((-497 : ℂ) + (721 : ℂ)*z^1 + (294 : ℂ)*z^2 + (28 : ℂ)*z^3) * h32 +
      ((-525 : ℂ) + (-98 : ℂ)*z^1) * h33 +
      ((392 : ℂ) + (-707 : ℂ)*z^1 + (-294 : ℂ)*z^2 + (-28 : ℂ)*z^3) * h34 +
      ((609 : ℂ) + (294 : ℂ)*z^1 + (28 : ℂ)*z^2) * h35 +
      ((-70 : ℂ)) * h36 +
      ((-483 : ℂ) + (-119 : ℂ)*z^1 + (70 : ℂ)*z^2) * h37 +
      ((651 : ℂ) + (273 : ℂ)*z^1 + (98 : ℂ)*z^2) * h38 +
      ((-196 : ℂ)) * h41 +
      ((70 : ℂ)) * h44 +
      ((182 : ℂ)) * h45 +
      ((238 : ℂ) + (-294 : ℂ)*z^1 + (-196 : ℂ)*z^2 + (-28 : ℂ)*z^3) * h46 +
      ((-518 : ℂ)) * h47 +
      ((49 : ℂ)) * h48 +
      ((357 : ℂ)) * h50 +
      ((28 : ℂ)) * h52 +
      ((77 : ℂ)) * h53 +
      ((7 : ℂ)) * h54 +
      ((-1652 : ℂ) + (-812 : ℂ)*z^1 + (-224 : ℂ)*z^2) * h58 +
      ((1351 : ℂ) + (679 : ℂ)*z^1 + (42 : ℂ)*z^2) * h59 +
      ((-70 : ℂ)*z^1) * h60 +
      ((-532 : ℂ)) * h61 +
      ((672 : ℂ)) * h62 +
      ((-77 : ℂ) + (-98 : ℂ)*z^1) * h63 +
      ((-77 : ℂ) + (-98 : ℂ)*z^1) * h64 +
      ((196 : ℂ)) * h65 +
      ((70 : ℂ) + (-70 : ℂ)*z^1 + (70 : ℂ)*z^2) * h67 +
      ((-28 : ℂ)) * h68 +
      ((259 : ℂ)) * h74 +
      ((210 : ℂ)*z^1) * h77 +
      ((-77 : ℂ)) * h78 +
      ((84 : ℂ)) * h79 +
      ((-189 : ℂ) + (-21 : ℂ)*z^1 + (-70 : ℂ)*z^2) * h80 +
      ((98 : ℂ) + (-140 : ℂ)*z^1) * h82 +
      ((140 : ℂ)) * h84 +
      ((-70 : ℂ)*z^1) * h85 +
      ((-70 : ℂ)) * h87 +
      ((-252 : ℂ)) * h88 +
      ((-581 : ℂ) + (-294 : ℂ)*z^1 + (-28 : ℂ)*z^2) * h89 +
      ((574 : ℂ) + (140 : ℂ)*z^1) * h91 +
      ((70 : ℂ)) * h92 +
      ((70 : ℂ)) * h94 +
      ((70 : ℂ)) * h95 +
      ((-1001 : ℂ) + (35 : ℂ)*z^1 + (154 : ℂ)*z^2 + (28 : ℂ)*z^3) * h96 +
      ((1001 : ℂ)) * h97 +
      ((-133 : ℂ)) * h98 +
      ((1113 : ℂ) + (462 : ℂ)*z^1 + (28 : ℂ)*z^2) * h99 +
      ((-1176 : ℂ) + (-364 : ℂ)*z^1 + (-28 : ℂ)*z^2) * h101 +
      ((-574 : ℂ)) * h102 +
      ((434 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_13 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 13 = ((1 : ℂ)*z^3)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h33 := h 1 20
  rw [globalLinear7_compact_row_33] at h33
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h37 := h 6 17
  rw [globalLinear7_compact_row_37] at h37
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h48 := h 1 26
  rw [globalLinear7_compact_row_48] at h48
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h63 := h 4 19
  rw [globalLinear7_compact_row_63] at h63
  have h64 := h 4 28
  rw [globalLinear7_compact_row_64] at h64
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h74 := h 1 16
  rw [globalLinear7_row_74] at h74
  have h77 := h 6 0
  rw [globalLinear7_row_77] at h77
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h80 := h 6 19
  rw [globalLinear7_row_80] at h80
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h88 := h 1 11
  rw [globalLinear7_compact_row_88] at h88
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h91 := h 1 19
  rw [globalLinear7_compact_row_91] at h91
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((2 : ℂ)*z^1) * (m 13 - (((1 : ℂ)*z^3)*m 37)) = 0 := by
    linear_combination
      ((-19 : ℂ) + (5 : ℂ)*z^1) * h0 +
      ((-9 : ℂ) + (5 : ℂ)*z^1) * h1 +
      ((21 : ℂ) + (-8 : ℂ)*z^1) * h2 +
      ((22 : ℂ)*z^1 + (-5 : ℂ)*z^2) * h3 +
      ((1 : ℂ)*z^1) * h4 +
      ((-126 : ℂ) + (-22 : ℂ)*z^1 + (13 : ℂ)*z^2) * h5 +
      ((78 : ℂ)) * h6 +
      ((86 : ℂ) + (12 : ℂ)*z^1) * h7 +
      ((-8 : ℂ) + (-7 : ℂ)*z^1) * h12 +
      ((16 : ℂ) + (10 : ℂ)*z^1) * h13 +
      ((-3 : ℂ)) * h14 +
      ((-12 : ℂ) + (-4 : ℂ)*z^1) * h15 +
      ((-35 : ℂ) + (-1 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h16 +
      ((4 : ℂ)) * h19 +
      ((14 : ℂ) + (3 : ℂ)*z^1 + (-6 : ℂ)*z^2) * h22 +
      ((-3 : ℂ) + (8 : ℂ)*z^1) * h23 +
      ((5 : ℂ) + (7 : ℂ)*z^1) * h24 +
      ((11 : ℂ) + (7 : ℂ)*z^1) * h26 +
      ((-2 : ℂ)) * h27 +
      ((30 : ℂ)) * h30 +
      ((-15 : ℂ) + (11 : ℂ)*z^1 + (2 : ℂ)*z^2) * h32 +
      ((-7 : ℂ)) * h33 +
      ((16 : ℂ) + (-11 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h34 +
      ((11 : ℂ) + (2 : ℂ)*z^1) * h35 +
      ((-2 : ℂ)) * h36 +
      ((-11 : ℂ) + (5 : ℂ)*z^1) * h37 +
      ((7 : ℂ) + (7 : ℂ)*z^1) * h38 +
      ((4 : ℂ)) * h41 +
      ((-2 : ℂ)) * h45 +
      ((10 : ℂ) + (-4 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h46 +
      ((-16 : ℂ)) * h47 +
      ((-7 : ℂ)) * h48 +
      ((1 : ℂ)) * h50 +
      ((-3 : ℂ)) * h53 +
      ((-5 : ℂ)) * h54 +
      ((-28 : ℂ) + (-16 : ℂ)*z^1) * h58 +
      ((31 : ℂ) + (3 : ℂ)*z^1) * h59 +
      ((-10 : ℂ)) * h61 +
      ((10 : ℂ)) * h62 +
      ((-7 : ℂ)) * h63 +
      ((-7 : ℂ)) * h64 +
      ((-4 : ℂ)) * h65 +
      ((5 : ℂ)) * h74 +
      ((2 : ℂ)*z^1) * h77 +
      ((3 : ℂ)) * h78 +
      ((-28 : ℂ)) * h79 +
      ((1 : ℂ) + (-5 : ℂ)*z^1) * h80 +
      ((-2 : ℂ)*z^1) * h85 +
      ((2 : ℂ)) * h88 +
      ((-11 : ℂ) + (-2 : ℂ)*z^1) * h89 +
      ((10 : ℂ)) * h91 +
      ((2 : ℂ)) * h92 +
      ((-23 : ℂ) + (1 : ℂ)*z^1 + (2 : ℂ)*z^2) * h96 +
      ((23 : ℂ)) * h97 +
      ((-5 : ℂ)) * h98 +
      ((23 : ℂ) + (2 : ℂ)*z^1) * h99 +
      ((-16 : ℂ) + (-2 : ℂ)*z^1) * h101 +
      ((-12 : ℂ)) * h102 +
      ((12 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_14 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 14 = ((1 : ℂ)*z^3)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h37 := h 6 17
  rw [globalLinear7_compact_row_37] at h37
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h48 := h 1 26
  rw [globalLinear7_compact_row_48] at h48
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h52 := h 4 23
  rw [globalLinear7_row_52] at h52
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h80 := h 6 19
  rw [globalLinear7_row_80] at h80
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((2 : ℂ)*z^0) * (m 14 - (((1 : ℂ)*z^3)*m 37)) = 0 := by
    linear_combination
      ((28 : ℂ)) * h0 +
      ((-14 : ℂ)) * h1 +
      ((-6 : ℂ)) * h2 +
      ((-4 : ℂ)*z^1) * h3 +
      ((65 : ℂ) + (10 : ℂ)*z^1) * h5 +
      ((-47 : ℂ)) * h6 +
      ((-31 : ℂ) + (2 : ℂ)*z^1) * h7 +
      ((-8 : ℂ)) * h12 +
      ((10 : ℂ)) * h13 +
      ((-12 : ℂ)) * h15 +
      ((30 : ℂ) + (-2 : ℂ)*z^1) * h16 +
      ((-10 : ℂ)) * h19 +
      ((-6 : ℂ)*z^1) * h22 +
      ((8 : ℂ)) * h23 +
      ((-5 : ℂ)) * h24 +
      ((-6 : ℂ)) * h26 +
      ((1 : ℂ)) * h27 +
      ((-14 : ℂ)) * h30 +
      ((-6 : ℂ) + (2 : ℂ)*z^1) * h32 +
      ((6 : ℂ) + (-2 : ℂ)*z^1) * h34 +
      ((2 : ℂ)) * h35 +
      ((4 : ℂ)) * h37 +
      ((6 : ℂ)) * h38 +
      ((-4 : ℂ)) * h41 +
      ((-2 : ℂ)) * h45 +
      ((8 : ℂ) + (-2 : ℂ)*z^1) * h46 +
      ((-10 : ℂ)) * h47 +
      ((4 : ℂ)) * h48 +
      ((-4 : ℂ)) * h50 +
      ((-2 : ℂ)) * h52 +
      ((5 : ℂ)) * h53 +
      ((5 : ℂ)) * h54 +
      ((-16 : ℂ)) * h58 +
      ((4 : ℂ)) * h59 +
      ((-11 : ℂ)) * h61 +
      ((11 : ℂ)) * h62 +
      ((4 : ℂ)) * h65 +
      ((-5 : ℂ)) * h78 +
      ((14 : ℂ)) * h79 +
      ((-4 : ℂ)) * h80 +
      ((-2 : ℂ)) * h89 +
      ((-6 : ℂ) + (2 : ℂ)*z^1) * h96 +
      ((6 : ℂ)) * h97 +
      ((6 : ℂ)) * h98 +
      ((2 : ℂ)) * h99 +
      ((-2 : ℂ)) * h101 +
      ((-9 : ℂ)) * h102 +
      ((9 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_15 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 15 = ((-1 : ℂ))*m 35 + ((-1 : ℂ) + (1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 37 + ((1 : ℂ))*m 38 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h25 := h 12 2
  rw [globalLinear7_row_25] at h25
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h33 := h 1 20
  rw [globalLinear7_compact_row_33] at h33
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h37 := h 6 17
  rw [globalLinear7_compact_row_37] at h37
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h48 := h 1 26
  rw [globalLinear7_compact_row_48] at h48
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h52 := h 4 23
  rw [globalLinear7_row_52] at h52
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h60 := h 12 0
  rw [globalLinear7_row_60] at h60
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h63 := h 4 19
  rw [globalLinear7_compact_row_63] at h63
  have h64 := h 4 28
  rw [globalLinear7_compact_row_64] at h64
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h67 := h 0 1
  rw [globalLinear7_row_67] at h67
  have h68 := h 0 6
  rw [globalLinear7_row_68] at h68
  have h74 := h 1 16
  rw [globalLinear7_row_74] at h74
  have h77 := h 6 0
  rw [globalLinear7_row_77] at h77
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h80 := h 6 19
  rw [globalLinear7_row_80] at h80
  have h82 := h 0 4
  rw [globalLinear7_row_82] at h82
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h87 := h 12 3
  rw [globalLinear7_row_87] at h87
  have h88 := h 1 11
  rw [globalLinear7_compact_row_88] at h88
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h91 := h 1 19
  rw [globalLinear7_compact_row_91] at h91
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h94 := h 12 1
  rw [globalLinear7_row_94] at h94
  have h95 := h 12 8
  rw [globalLinear7_row_95] at h95
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((14 : ℂ)*z^2) * (m 15 - (((-1 : ℂ))*m 35 + ((-1 : ℂ) + (1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 37 + ((1 : ℂ))*m 38)) = 0 := by
    linear_combination
      ((-609 : ℂ) + (217 : ℂ)*z^1) * h0 +
      ((315 : ℂ) + (77 : ℂ)*z^1) * h1 +
      ((581 : ℂ) + (-56 : ℂ)*z^1) * h2 +
      ((490 : ℂ)*z^1 + (-147 : ℂ)*z^2) * h3 +
      ((11 : ℂ)*z^1) * h4 +
      ((-3255 : ℂ) + (-126 : ℂ)*z^1 + (91 : ℂ)*z^2) * h5 +
      ((2205 : ℂ)) * h6 +
      ((1995 : ℂ) + (-112 : ℂ)*z^1) * h7 +
      ((350 : ℂ) + (-49 : ℂ)*z^1) * h12 +
      ((-406 : ℂ) + (70 : ℂ)*z^1) * h13 +
      ((-315 : ℂ)) * h14 +
      ((616 : ℂ) + (-98 : ℂ)*z^1) * h15 +
      ((-1561 : ℂ) + (203 : ℂ)*z^1 + (-14 : ℂ)*z^2) * h16 +
      ((-392 : ℂ) + (-140 : ℂ)*z^1) * h19 +
      ((280 : ℂ) + (-21 : ℂ)*z^1 + (-42 : ℂ)*z^2) * h22 +
      ((35 : ℂ) + (56 : ℂ)*z^1) * h23 +
      ((56 : ℂ) + (259 : ℂ)*z^1) * h24 +
      ((-28 : ℂ)*z^1) * h25 +
      ((-161 : ℂ) + (-21 : ℂ)*z^1) * h26 +
      ((147 : ℂ)) * h27 +
      ((560 : ℂ)) * h30 +
      ((441 : ℂ) + (-133 : ℂ)*z^1 + (14 : ℂ)*z^2) * h32 +
      ((-49 : ℂ)) * h33 +
      ((-532 : ℂ) + (133 : ℂ)*z^1 + (-14 : ℂ)*z^2) * h34 +
      ((-133 : ℂ) + (14 : ℂ)*z^1) * h35 +
      ((-98 : ℂ)) * h36 +
      ((273 : ℂ) + (35 : ℂ)*z^1) * h37 +
      ((189 : ℂ) + (49 : ℂ)*z^1) * h38 +
      ((-14 : ℂ)) * h41 +
      ((-154 : ℂ)) * h45 +
      ((-336 : ℂ) + (182 : ℂ)*z^1 + (-14 : ℂ)*z^2) * h46 +
      ((364 : ℂ)) * h47 +
      ((105 : ℂ)) * h48 +
      ((-231 : ℂ)) * h50 +
      ((14 : ℂ)) * h52 +
      ((42 : ℂ)) * h53 +
      ((-56 : ℂ)) * h54 +
      ((280 : ℂ) + (-112 : ℂ)*z^1) * h58 +
      ((-441 : ℂ) + (21 : ℂ)*z^1) * h59 +
      ((-14 : ℂ)*z^1) * h60 +
      ((385 : ℂ)) * h61 +
      ((-357 : ℂ)) * h62 +
      ((-49 : ℂ)) * h63 +
      ((-49 : ℂ)) * h64 +
      ((14 : ℂ)) * h65 +
      ((14 : ℂ) + (-70 : ℂ)*z^1) * h67 +
      ((-28 : ℂ)) * h68 +
      ((-35 : ℂ)) * h74 +
      ((126 : ℂ)*z^1) * h77 +
      ((-42 : ℂ)) * h78 +
      ((-364 : ℂ)) * h79 +
      ((-343 : ℂ) + (-35 : ℂ)*z^1) * h80 +
      ((112 : ℂ)) * h82 +
      ((-98 : ℂ)*z^1) * h85 +
      ((-28 : ℂ)) * h87 +
      ((84 : ℂ)) * h88 +
      ((133 : ℂ) + (-14 : ℂ)*z^1) * h89 +
      ((70 : ℂ)) * h91 +
      ((98 : ℂ)) * h92 +
      ((14 : ℂ)) * h94 +
      ((28 : ℂ)) * h95 +
      ((427 : ℂ) + (-203 : ℂ)*z^1 + (14 : ℂ)*z^2) * h96 +
      ((-497 : ℂ)) * h97 +
      ((287 : ℂ)) * h98 +
      ((-49 : ℂ) + (14 : ℂ)*z^1) * h99 +
      ((98 : ℂ) + (-14 : ℂ)*z^1) * h101 +
      ((357 : ℂ)) * h102 +
      ((-385 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_16 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 16 = ((1 : ℂ)*z^2)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h25 := h 12 2
  rw [globalLinear7_row_25] at h25
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h33 := h 1 20
  rw [globalLinear7_compact_row_33] at h33
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h37 := h 6 17
  rw [globalLinear7_compact_row_37] at h37
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h44 := h 0 12
  rw [globalLinear7_compact_row_44] at h44
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h48 := h 1 26
  rw [globalLinear7_compact_row_48] at h48
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h52 := h 4 23
  rw [globalLinear7_row_52] at h52
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h60 := h 12 0
  rw [globalLinear7_row_60] at h60
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h63 := h 4 19
  rw [globalLinear7_compact_row_63] at h63
  have h64 := h 4 28
  rw [globalLinear7_compact_row_64] at h64
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h67 := h 0 1
  rw [globalLinear7_row_67] at h67
  have h68 := h 0 6
  rw [globalLinear7_row_68] at h68
  have h74 := h 1 16
  rw [globalLinear7_row_74] at h74
  have h77 := h 6 0
  rw [globalLinear7_row_77] at h77
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h80 := h 6 19
  rw [globalLinear7_row_80] at h80
  have h82 := h 0 4
  rw [globalLinear7_row_82] at h82
  have h84 := h 1 17
  rw [globalLinear7_compact_row_84] at h84
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h87 := h 12 3
  rw [globalLinear7_row_87] at h87
  have h88 := h 1 11
  rw [globalLinear7_compact_row_88] at h88
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h91 := h 1 19
  rw [globalLinear7_compact_row_91] at h91
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h94 := h 12 1
  rw [globalLinear7_row_94] at h94
  have h95 := h 12 8
  rw [globalLinear7_row_95] at h95
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((28 : ℂ)*z^3) * (m 16 - (((1 : ℂ)*z^2)*m 37)) = 0 := by
    linear_combination
      ((343 : ℂ) + (21 : ℂ)*z^1 + (-70 : ℂ)*z^2) * h0 +
      ((-651 : ℂ) + (21 : ℂ)*z^1 + (70 : ℂ)*z^2) * h1 +
      ((175 : ℂ) + (-210 : ℂ)*z^1 + (-112 : ℂ)*z^2) * h2 +
      ((210 : ℂ)*z^1 + (-91 : ℂ)*z^2) * h3 +
      ((-17 : ℂ)*z^1 + (20 : ℂ)*z^2) * h4 +
      ((-714 : ℂ) + (672 : ℂ)*z^1 + (133 : ℂ)*z^2 + (182 : ℂ)*z^3) * h5 +
      ((-252 : ℂ)) * h6 +
      ((1274 : ℂ) + (-476 : ℂ)*z^1) * h7 +
      ((-406 : ℂ) + (-217 : ℂ)*z^1 + (-98 : ℂ)*z^2) * h12 +
      ((602 : ℂ) + (644 : ℂ)*z^1 + (140 : ℂ)*z^2) * h13 +
      ((-693 : ℂ)) * h14 +
      ((-784 : ℂ) + (112 : ℂ)*z^1 + (14 : ℂ)*z^2) * h15 +
      ((665 : ℂ) + (105 : ℂ)*z^1 + (-154 : ℂ)*z^2 + (-28 : ℂ)*z^3) * h16 +
      ((280 : ℂ) + (140 : ℂ)*z^1 + (140 : ℂ)*z^2) * h19 +
      ((448 : ℂ) + (77 : ℂ)*z^1 + (42 : ℂ)*z^2 + (-84 : ℂ)*z^3) * h22 +
      ((91 : ℂ) + (-42 : ℂ)*z^1 + (112 : ℂ)*z^2) * h23 +
      ((-7 : ℂ) + (511 : ℂ)*z^1) * h24 +
      ((-140 : ℂ)*z^1) * h25 +
      ((-273 : ℂ) + (147 : ℂ)*z^1 + (168 : ℂ)*z^2) * h26 +
      ((14 : ℂ)) * h27 +
      ((-266 : ℂ) + (-140 : ℂ)*z^1) * h30 +
      ((-497 : ℂ) + (721 : ℂ)*z^1 + (294 : ℂ)*z^2 + (28 : ℂ)*z^3) * h32 +
      ((-525 : ℂ) + (-98 : ℂ)*z^1) * h33 +
      ((392 : ℂ) + (-707 : ℂ)*z^1 + (-294 : ℂ)*z^2 + (-28 : ℂ)*z^3) * h34 +
      ((609 : ℂ) + (294 : ℂ)*z^1 + (28 : ℂ)*z^2) * h35 +
      ((-70 : ℂ)) * h36 +
      ((-483 : ℂ) + (-119 : ℂ)*z^1 + (70 : ℂ)*z^2) * h37 +
      ((651 : ℂ) + (273 : ℂ)*z^1 + (98 : ℂ)*z^2) * h38 +
      ((-196 : ℂ)) * h41 +
      ((70 : ℂ)) * h44 +
      ((182 : ℂ)) * h45 +
      ((238 : ℂ) + (-294 : ℂ)*z^1 + (-196 : ℂ)*z^2 + (-28 : ℂ)*z^3) * h46 +
      ((-518 : ℂ)) * h47 +
      ((49 : ℂ)) * h48 +
      ((357 : ℂ)) * h50 +
      ((28 : ℂ)) * h52 +
      ((77 : ℂ)) * h53 +
      ((7 : ℂ)) * h54 +
      ((-1652 : ℂ) + (-812 : ℂ)*z^1 + (-224 : ℂ)*z^2) * h58 +
      ((1351 : ℂ) + (679 : ℂ)*z^1 + (42 : ℂ)*z^2) * h59 +
      ((-70 : ℂ)*z^1) * h60 +
      ((-532 : ℂ)) * h61 +
      ((672 : ℂ)) * h62 +
      ((-77 : ℂ) + (-98 : ℂ)*z^1) * h63 +
      ((-77 : ℂ) + (-98 : ℂ)*z^1) * h64 +
      ((196 : ℂ)) * h65 +
      ((70 : ℂ) + (-70 : ℂ)*z^1 + (70 : ℂ)*z^2) * h67 +
      ((-28 : ℂ)) * h68 +
      ((259 : ℂ)) * h74 +
      ((210 : ℂ)*z^1) * h77 +
      ((-77 : ℂ)) * h78 +
      ((84 : ℂ)) * h79 +
      ((-189 : ℂ) + (-21 : ℂ)*z^1 + (-70 : ℂ)*z^2) * h80 +
      ((98 : ℂ) + (-140 : ℂ)*z^1) * h82 +
      ((140 : ℂ)) * h84 +
      ((-70 : ℂ)*z^1) * h85 +
      ((-70 : ℂ)) * h87 +
      ((-252 : ℂ)) * h88 +
      ((-581 : ℂ) + (-294 : ℂ)*z^1 + (-28 : ℂ)*z^2) * h89 +
      ((574 : ℂ) + (140 : ℂ)*z^1) * h91 +
      ((70 : ℂ)) * h92 +
      ((70 : ℂ)) * h94 +
      ((70 : ℂ)) * h95 +
      ((-1001 : ℂ) + (35 : ℂ)*z^1 + (154 : ℂ)*z^2 + (28 : ℂ)*z^3) * h96 +
      ((1001 : ℂ)) * h97 +
      ((-133 : ℂ)) * h98 +
      ((1113 : ℂ) + (462 : ℂ)*z^1 + (28 : ℂ)*z^2) * h99 +
      ((-1176 : ℂ) + (-364 : ℂ)*z^1 + (-28 : ℂ)*z^2) * h101 +
      ((-574 : ℂ)) * h102 +
      ((434 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_17 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 17 = ((1 : ℂ)*z^2)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h25 := h 12 2
  rw [globalLinear7_row_25] at h25
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h33 := h 1 20
  rw [globalLinear7_compact_row_33] at h33
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h37 := h 6 17
  rw [globalLinear7_compact_row_37] at h37
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h48 := h 1 26
  rw [globalLinear7_compact_row_48] at h48
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h63 := h 4 19
  rw [globalLinear7_compact_row_63] at h63
  have h64 := h 4 28
  rw [globalLinear7_compact_row_64] at h64
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h74 := h 1 16
  rw [globalLinear7_row_74] at h74
  have h77 := h 6 0
  rw [globalLinear7_row_77] at h77
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h80 := h 6 19
  rw [globalLinear7_row_80] at h80
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h91 := h 1 19
  rw [globalLinear7_compact_row_91] at h91
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((2 : ℂ)*z^2) * (m 17 - (((1 : ℂ)*z^2)*m 37)) = 0 := by
    linear_combination
      ((-9 : ℂ) + (5 : ℂ)*z^1) * h0 +
      ((-11 : ℂ) + (5 : ℂ)*z^1) * h1 +
      ((15 : ℂ) + (-8 : ℂ)*z^1) * h2 +
      ((18 : ℂ)*z^1 + (-5 : ℂ)*z^2) * h3 +
      ((1 : ℂ)*z^1) * h4 +
      ((-91 : ℂ) + (-12 : ℂ)*z^1 + (13 : ℂ)*z^2) * h5 +
      ((51 : ℂ)) * h6 +
      ((69 : ℂ) + (6 : ℂ)*z^1) * h7 +
      ((-6 : ℂ) + (-7 : ℂ)*z^1) * h12 +
      ((16 : ℂ) + (10 : ℂ)*z^1) * h13 +
      ((-7 : ℂ)) * h14 +
      ((-16 : ℂ) + (-4 : ℂ)*z^1) * h15 +
      ((-17 : ℂ) + (-1 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h16 +
      ((2 : ℂ)) * h19 +
      ((14 : ℂ) + (3 : ℂ)*z^1 + (-6 : ℂ)*z^2) * h22 +
      ((-3 : ℂ) + (8 : ℂ)*z^1) * h23 +
      ((2 : ℂ) + (9 : ℂ)*z^1) * h24 +
      ((-2 : ℂ)*z^1) * h25 +
      ((7 : ℂ) + (7 : ℂ)*z^1) * h26 +
      ((-3 : ℂ)) * h27 +
      ((18 : ℂ)) * h30 +
      ((-13 : ℂ) + (11 : ℂ)*z^1 + (2 : ℂ)*z^2) * h32 +
      ((-7 : ℂ)) * h33 +
      ((14 : ℂ) + (-11 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h34 +
      ((11 : ℂ) + (2 : ℂ)*z^1) * h35 +
      ((-2 : ℂ)) * h36 +
      ((-9 : ℂ) + (5 : ℂ)*z^1) * h37 +
      ((9 : ℂ) + (7 : ℂ)*z^1) * h38 +
      ((2 : ℂ)) * h41 +
      ((6 : ℂ) + (-4 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h46 +
      ((-16 : ℂ)) * h47 +
      ((-5 : ℂ)) * h48 +
      ((3 : ℂ)) * h50 +
      ((-2 : ℂ)) * h54 +
      ((-28 : ℂ) + (-16 : ℂ)*z^1) * h58 +
      ((29 : ℂ) + (3 : ℂ)*z^1) * h59 +
      ((-9 : ℂ)) * h61 +
      ((11 : ℂ)) * h62 +
      ((-7 : ℂ)) * h63 +
      ((-7 : ℂ)) * h64 +
      ((-2 : ℂ)) * h65 +
      ((5 : ℂ)) * h74 +
      ((2 : ℂ)*z^1) * h77 +
      ((-18 : ℂ)) * h79 +
      ((-1 : ℂ) + (-5 : ℂ)*z^1) * h80 +
      ((-2 : ℂ)*z^1) * h85 +
      ((-11 : ℂ) + (-2 : ℂ)*z^1) * h89 +
      ((10 : ℂ)) * h91 +
      ((2 : ℂ)) * h92 +
      ((-21 : ℂ) + (1 : ℂ)*z^1 + (2 : ℂ)*z^2) * h96 +
      ((23 : ℂ)) * h97 +
      ((-5 : ℂ)) * h98 +
      ((23 : ℂ) + (2 : ℂ)*z^1) * h99 +
      ((-16 : ℂ) + (-2 : ℂ)*z^1) * h101 +
      ((-11 : ℂ)) * h102 +
      ((11 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_18 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 18 = ((1 : ℂ)*z^2)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h52 := h 4 23
  rw [globalLinear7_row_52] at h52
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h60 := h 12 0
  rw [globalLinear7_row_60] at h60
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h67 := h 0 1
  rw [globalLinear7_row_67] at h67
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h87 := h 12 3
  rw [globalLinear7_row_87] at h87
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h94 := h 12 1
  rw [globalLinear7_row_94] at h94
  have h95 := h 12 8
  rw [globalLinear7_row_95] at h95
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((14 : ℂ)*z^1) * (m 18 - (((1 : ℂ)*z^2)*m 37)) = 0 := by
    linear_combination
      ((126 : ℂ)) * h0 +
      ((-84 : ℂ)) * h1 +
      ((-28 : ℂ)) * h2 +
      ((-28 : ℂ)*z^1) * h3 +
      ((-8 : ℂ)*z^1) * h4 +
      ((273 : ℂ) + (98 : ℂ)*z^1) * h5 +
      ((-217 : ℂ)) * h6 +
      ((-119 : ℂ) + (14 : ℂ)*z^1) * h7 +
      ((-84 : ℂ)) * h12 +
      ((70 : ℂ)) * h13 +
      ((-14 : ℂ)) * h14 +
      ((-84 : ℂ)) * h15 +
      ((154 : ℂ) + (-14 : ℂ)*z^1) * h16 +
      ((-14 : ℂ)) * h19 +
      ((28 : ℂ) + (-42 : ℂ)*z^1) * h22 +
      ((56 : ℂ)) * h23 +
      ((-21 : ℂ) + (28 : ℂ)*z^1) * h24 +
      ((-14 : ℂ)) * h26 +
      ((-7 : ℂ)) * h27 +
      ((-42 : ℂ)) * h30 +
      ((-70 : ℂ) + (14 : ℂ)*z^1) * h32 +
      ((70 : ℂ) + (-14 : ℂ)*z^1) * h34 +
      ((14 : ℂ)) * h35 +
      ((28 : ℂ)) * h36 +
      ((14 : ℂ)) * h38 +
      ((-28 : ℂ)) * h41 +
      ((-14 : ℂ)) * h45 +
      ((84 : ℂ) + (-14 : ℂ)*z^1) * h46 +
      ((-70 : ℂ)) * h47 +
      ((-14 : ℂ)) * h52 +
      ((-7 : ℂ)) * h53 +
      ((21 : ℂ)) * h54 +
      ((-112 : ℂ)) * h58 +
      ((56 : ℂ)) * h59 +
      ((-14 : ℂ)*z^1) * h60 +
      ((-91 : ℂ)) * h61 +
      ((91 : ℂ)) * h62 +
      ((28 : ℂ)) * h65 +
      ((14 : ℂ)) * h67 +
      ((7 : ℂ)) * h78 +
      ((42 : ℂ)) * h79 +
      ((28 : ℂ)*z^1) * h85 +
      ((-14 : ℂ)) * h87 +
      ((-14 : ℂ)) * h89 +
      ((-28 : ℂ)) * h92 +
      ((14 : ℂ)) * h94 +
      ((14 : ℂ)) * h95 +
      ((-70 : ℂ) + (14 : ℂ)*z^1) * h96 +
      ((70 : ℂ)) * h97 +
      ((14 : ℂ)) * h98 +
      ((14 : ℂ)) * h99 +
      ((-14 : ℂ)) * h101 +
      ((-91 : ℂ)) * h102 +
      ((63 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_19 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 19 = ((1 : ℂ))*m 35 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h25 := h 12 2
  rw [globalLinear7_row_25] at h25
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h33 := h 1 20
  rw [globalLinear7_compact_row_33] at h33
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h37 := h 6 17
  rw [globalLinear7_compact_row_37] at h37
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h48 := h 1 26
  rw [globalLinear7_compact_row_48] at h48
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h52 := h 4 23
  rw [globalLinear7_row_52] at h52
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h60 := h 12 0
  rw [globalLinear7_row_60] at h60
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h63 := h 4 19
  rw [globalLinear7_compact_row_63] at h63
  have h64 := h 4 28
  rw [globalLinear7_compact_row_64] at h64
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h67 := h 0 1
  rw [globalLinear7_row_67] at h67
  have h74 := h 1 16
  rw [globalLinear7_row_74] at h74
  have h77 := h 6 0
  rw [globalLinear7_row_77] at h77
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h80 := h 6 19
  rw [globalLinear7_row_80] at h80
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h88 := h 1 11
  rw [globalLinear7_compact_row_88] at h88
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h91 := h 1 19
  rw [globalLinear7_compact_row_91] at h91
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h95 := h 12 8
  rw [globalLinear7_row_95] at h95
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((14 : ℂ)*z^2) * (m 19 - (((1 : ℂ))*m 35 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 37)) = 0 := by
    linear_combination
      ((-203 : ℂ) + (35 : ℂ)*z^1) * h0 +
      ((7 : ℂ) + (35 : ℂ)*z^1) * h1 +
      ((175 : ℂ) + (-56 : ℂ)*z^1) * h2 +
      ((196 : ℂ)*z^1 + (-35 : ℂ)*z^2) * h3 +
      ((15 : ℂ)*z^1) * h4 +
      ((-1113 : ℂ) + (-266 : ℂ)*z^1 + (91 : ℂ)*z^2) * h5 +
      ((749 : ℂ)) * h6 +
      ((735 : ℂ) + (70 : ℂ)*z^1) * h7 +
      ((42 : ℂ) + (-49 : ℂ)*z^1) * h12 +
      ((42 : ℂ) + (70 : ℂ)*z^1) * h13 +
      ((-21 : ℂ)) * h14 +
      ((28 : ℂ) + (-28 : ℂ)*z^1) * h15 +
      ((-413 : ℂ) + (7 : ℂ)*z^1 + (-14 : ℂ)*z^2) * h16 +
      ((-28 : ℂ)) * h19 +
      ((56 : ℂ) + (63 : ℂ)*z^1 + (-42 : ℂ)*z^2) * h22 +
      ((-77 : ℂ) + (56 : ℂ)*z^1) * h23 +
      ((42 : ℂ) + (-7 : ℂ)*z^1) * h24 +
      ((28 : ℂ)*z^1) * h25 +
      ((35 : ℂ) + (49 : ℂ)*z^1) * h26 +
      ((-7 : ℂ)) * h27 +
      ((238 : ℂ)) * h30 +
      ((-21 : ℂ) + (63 : ℂ)*z^1 + (14 : ℂ)*z^2) * h32 +
      ((-49 : ℂ)) * h33 +
      ((42 : ℂ) + (-63 : ℂ)*z^1 + (-14 : ℂ)*z^2) * h34 +
      ((63 : ℂ) + (14 : ℂ)*z^1) * h35 +
      ((-42 : ℂ)) * h36 +
      ((-63 : ℂ) + (35 : ℂ)*z^1) * h37 +
      ((49 : ℂ) + (49 : ℂ)*z^1) * h38 +
      ((42 : ℂ)) * h41 +
      ((-14 : ℂ)) * h45 +
      ((-14 : ℂ) + (-14 : ℂ)*z^1 + (-14 : ℂ)*z^2) * h46 +
      ((-70 : ℂ)) * h47 +
      ((-7 : ℂ)) * h48 +
      ((-7 : ℂ)) * h50 +
      ((42 : ℂ)) * h52 +
      ((-42 : ℂ)) * h54 +
      ((-84 : ℂ) + (-112 : ℂ)*z^1) * h58 +
      ((147 : ℂ) + (21 : ℂ)*z^1) * h59 +
      ((14 : ℂ)*z^1) * h60 +
      ((7 : ℂ)) * h61 +
      ((-35 : ℂ)) * h62 +
      ((-49 : ℂ)) * h63 +
      ((-49 : ℂ)) * h64 +
      ((-42 : ℂ)) * h65 +
      ((-14 : ℂ)) * h67 +
      ((35 : ℂ)) * h74 +
      ((14 : ℂ)*z^1) * h77 +
      ((-210 : ℂ)) * h79 +
      ((-7 : ℂ) + (-35 : ℂ)*z^1) * h80 +
      ((-42 : ℂ)*z^1) * h85 +
      ((28 : ℂ)) * h88 +
      ((-63 : ℂ) + (-14 : ℂ)*z^1) * h89 +
      ((70 : ℂ)) * h91 +
      ((42 : ℂ)) * h92 +
      ((-14 : ℂ)) * h95 +
      ((-77 : ℂ) + (-7 : ℂ)*z^1 + (14 : ℂ)*z^2) * h96 +
      ((63 : ℂ)) * h97 +
      ((-21 : ℂ)) * h98 +
      ((147 : ℂ) + (14 : ℂ)*z^1) * h99 +
      ((-98 : ℂ) + (-14 : ℂ)*z^1) * h101 +
      ((21 : ℂ)) * h102 +
      ((7 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_20 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 20 = ((1 : ℂ)*z^1)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h33 := h 1 20
  rw [globalLinear7_compact_row_33] at h33
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h37 := h 6 17
  rw [globalLinear7_compact_row_37] at h37
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h48 := h 1 26
  rw [globalLinear7_compact_row_48] at h48
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h63 := h 4 19
  rw [globalLinear7_compact_row_63] at h63
  have h64 := h 4 28
  rw [globalLinear7_compact_row_64] at h64
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h74 := h 1 16
  rw [globalLinear7_row_74] at h74
  have h77 := h 6 0
  rw [globalLinear7_row_77] at h77
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h80 := h 6 19
  rw [globalLinear7_row_80] at h80
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h88 := h 1 11
  rw [globalLinear7_compact_row_88] at h88
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h91 := h 1 19
  rw [globalLinear7_compact_row_91] at h91
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((2 : ℂ)*z^3) * (m 20 - (((1 : ℂ)*z^1)*m 37)) = 0 := by
    linear_combination
      ((-17 : ℂ) + (5 : ℂ)*z^1) * h0 +
      ((-9 : ℂ) + (5 : ℂ)*z^1) * h1 +
      ((21 : ℂ) + (-8 : ℂ)*z^1) * h2 +
      ((22 : ℂ)*z^1 + (-5 : ℂ)*z^2) * h3 +
      ((1 : ℂ)*z^1) * h4 +
      ((-130 : ℂ) + (-22 : ℂ)*z^1 + (13 : ℂ)*z^2) * h5 +
      ((80 : ℂ)) * h6 +
      ((90 : ℂ) + (12 : ℂ)*z^1) * h7 +
      ((-8 : ℂ) + (-7 : ℂ)*z^1) * h12 +
      ((16 : ℂ) + (10 : ℂ)*z^1) * h13 +
      ((-3 : ℂ)) * h14 +
      ((-14 : ℂ) + (-4 : ℂ)*z^1) * h15 +
      ((-35 : ℂ) + (-1 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h16 +
      ((2 : ℂ)) * h19 +
      ((14 : ℂ) + (3 : ℂ)*z^1 + (-6 : ℂ)*z^2) * h22 +
      ((-3 : ℂ) + (8 : ℂ)*z^1) * h23 +
      ((5 : ℂ) + (7 : ℂ)*z^1) * h24 +
      ((11 : ℂ) + (7 : ℂ)*z^1) * h26 +
      ((-2 : ℂ)) * h27 +
      ((30 : ℂ)) * h30 +
      ((-15 : ℂ) + (11 : ℂ)*z^1 + (2 : ℂ)*z^2) * h32 +
      ((-7 : ℂ)) * h33 +
      ((16 : ℂ) + (-11 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h34 +
      ((11 : ℂ) + (2 : ℂ)*z^1) * h35 +
      ((-2 : ℂ)) * h36 +
      ((-11 : ℂ) + (5 : ℂ)*z^1) * h37 +
      ((7 : ℂ) + (7 : ℂ)*z^1) * h38 +
      ((4 : ℂ)) * h41 +
      ((-2 : ℂ)) * h45 +
      ((10 : ℂ) + (-4 : ℂ)*z^1 + (-2 : ℂ)*z^2) * h46 +
      ((-16 : ℂ)) * h47 +
      ((-7 : ℂ)) * h48 +
      ((1 : ℂ)) * h50 +
      ((-3 : ℂ)) * h53 +
      ((-5 : ℂ)) * h54 +
      ((-28 : ℂ) + (-16 : ℂ)*z^1) * h58 +
      ((31 : ℂ) + (3 : ℂ)*z^1) * h59 +
      ((-10 : ℂ)) * h61 +
      ((10 : ℂ)) * h62 +
      ((-7 : ℂ)) * h63 +
      ((-7 : ℂ)) * h64 +
      ((-4 : ℂ)) * h65 +
      ((5 : ℂ)) * h74 +
      ((2 : ℂ)*z^1) * h77 +
      ((3 : ℂ)) * h78 +
      ((-28 : ℂ)) * h79 +
      ((1 : ℂ) + (-5 : ℂ)*z^1) * h80 +
      ((-2 : ℂ)*z^1) * h85 +
      ((2 : ℂ)) * h88 +
      ((-11 : ℂ) + (-2 : ℂ)*z^1) * h89 +
      ((10 : ℂ)) * h91 +
      ((2 : ℂ)) * h92 +
      ((-23 : ℂ) + (1 : ℂ)*z^1 + (2 : ℂ)*z^2) * h96 +
      ((23 : ℂ)) * h97 +
      ((-5 : ℂ)) * h98 +
      ((23 : ℂ) + (2 : ℂ)*z^1) * h99 +
      ((-16 : ℂ) + (-2 : ℂ)*z^1) * h101 +
      ((-12 : ℂ)) * h102 +
      ((12 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_21 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 21 = ((1 : ℂ)*z^1)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h52 := h 4 23
  rw [globalLinear7_row_52] at h52
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h60 := h 12 0
  rw [globalLinear7_row_60] at h60
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h67 := h 0 1
  rw [globalLinear7_row_67] at h67
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h87 := h 12 3
  rw [globalLinear7_row_87] at h87
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h94 := h 12 1
  rw [globalLinear7_row_94] at h94
  have h95 := h 12 8
  rw [globalLinear7_row_95] at h95
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((14 : ℂ)*z^2) * (m 21 - (((1 : ℂ)*z^1)*m 37)) = 0 := by
    linear_combination
      ((126 : ℂ)) * h0 +
      ((-84 : ℂ)) * h1 +
      ((-28 : ℂ)) * h2 +
      ((-28 : ℂ)*z^1) * h3 +
      ((-8 : ℂ)*z^1) * h4 +
      ((245 : ℂ) + (98 : ℂ)*z^1) * h5 +
      ((-203 : ℂ)) * h6 +
      ((-91 : ℂ) + (14 : ℂ)*z^1) * h7 +
      ((-84 : ℂ)) * h12 +
      ((70 : ℂ)) * h13 +
      ((-28 : ℂ)) * h14 +
      ((-84 : ℂ)) * h15 +
      ((154 : ℂ) + (-14 : ℂ)*z^1) * h16 +
      ((-14 : ℂ)) * h19 +
      ((28 : ℂ) + (-42 : ℂ)*z^1) * h22 +
      ((56 : ℂ)) * h23 +
      ((-21 : ℂ) + (28 : ℂ)*z^1) * h24 +
      ((-14 : ℂ)) * h26 +
      ((-7 : ℂ)) * h27 +
      ((-42 : ℂ)) * h30 +
      ((-70 : ℂ) + (14 : ℂ)*z^1) * h32 +
      ((70 : ℂ) + (-14 : ℂ)*z^1) * h34 +
      ((14 : ℂ)) * h35 +
      ((28 : ℂ)) * h36 +
      ((14 : ℂ)) * h38 +
      ((-28 : ℂ)) * h41 +
      ((-14 : ℂ)) * h45 +
      ((84 : ℂ) + (-14 : ℂ)*z^1) * h46 +
      ((-70 : ℂ)) * h47 +
      ((-14 : ℂ)) * h52 +
      ((-7 : ℂ)) * h53 +
      ((21 : ℂ)) * h54 +
      ((-112 : ℂ)) * h58 +
      ((56 : ℂ)) * h59 +
      ((-14 : ℂ)*z^1) * h60 +
      ((-91 : ℂ)) * h61 +
      ((91 : ℂ)) * h62 +
      ((28 : ℂ)) * h65 +
      ((14 : ℂ)) * h67 +
      ((7 : ℂ)) * h78 +
      ((42 : ℂ)) * h79 +
      ((28 : ℂ)*z^1) * h85 +
      ((-14 : ℂ)) * h87 +
      ((-14 : ℂ)) * h89 +
      ((-28 : ℂ)) * h92 +
      ((14 : ℂ)) * h94 +
      ((14 : ℂ)) * h95 +
      ((-70 : ℂ) + (14 : ℂ)*z^1) * h96 +
      ((70 : ℂ)) * h97 +
      ((14 : ℂ)) * h98 +
      ((14 : ℂ)) * h99 +
      ((-14 : ℂ)) * h101 +
      ((-91 : ℂ)) * h102 +
      ((63 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_22 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 22 = ((1 : ℂ))*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h37 := h 6 17
  rw [globalLinear7_compact_row_37] at h37
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h48 := h 1 26
  rw [globalLinear7_compact_row_48] at h48
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h52 := h 4 23
  rw [globalLinear7_row_52] at h52
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h80 := h 6 19
  rw [globalLinear7_row_80] at h80
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((2 : ℂ)*z^3) * (m 22 - (((1 : ℂ))*m 37)) = 0 := by
    linear_combination
      ((28 : ℂ)) * h0 +
      ((-16 : ℂ)) * h1 +
      ((-6 : ℂ)) * h2 +
      ((-4 : ℂ)*z^1) * h3 +
      ((77 : ℂ) + (10 : ℂ)*z^1) * h5 +
      ((-55 : ℂ)) * h6 +
      ((-39 : ℂ) + (2 : ℂ)*z^1) * h7 +
      ((-8 : ℂ)) * h12 +
      ((10 : ℂ)) * h13 +
      ((-12 : ℂ)) * h15 +
      ((34 : ℂ) + (-2 : ℂ)*z^1) * h16 +
      ((-10 : ℂ)) * h19 +
      ((-6 : ℂ)*z^1) * h22 +
      ((8 : ℂ)) * h23 +
      ((-5 : ℂ)) * h24 +
      ((-6 : ℂ)) * h26 +
      ((1 : ℂ)) * h27 +
      ((-16 : ℂ)) * h30 +
      ((-6 : ℂ) + (2 : ℂ)*z^1) * h32 +
      ((6 : ℂ) + (-2 : ℂ)*z^1) * h34 +
      ((2 : ℂ)) * h35 +
      ((4 : ℂ)) * h37 +
      ((6 : ℂ)) * h38 +
      ((-4 : ℂ)) * h41 +
      ((-2 : ℂ)) * h45 +
      ((8 : ℂ) + (-2 : ℂ)*z^1) * h46 +
      ((-10 : ℂ)) * h47 +
      ((4 : ℂ)) * h48 +
      ((-4 : ℂ)) * h50 +
      ((-2 : ℂ)) * h52 +
      ((5 : ℂ)) * h53 +
      ((5 : ℂ)) * h54 +
      ((-16 : ℂ)) * h58 +
      ((4 : ℂ)) * h59 +
      ((-11 : ℂ)) * h61 +
      ((11 : ℂ)) * h62 +
      ((4 : ℂ)) * h65 +
      ((-5 : ℂ)) * h78 +
      ((16 : ℂ)) * h79 +
      ((-4 : ℂ)) * h80 +
      ((-2 : ℂ)) * h89 +
      ((-6 : ℂ) + (2 : ℂ)*z^1) * h96 +
      ((6 : ℂ)) * h97 +
      ((6 : ℂ)) * h98 +
      ((2 : ℂ)) * h99 +
      ((-2 : ℂ)) * h101 +
      ((-9 : ℂ)) * h102 +
      ((9 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_23 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 23 = ((-1 : ℂ))*m 35 + ((-1 : ℂ) + (1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 37 + ((1 : ℂ))*m 38 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h25 := h 12 2
  rw [globalLinear7_row_25] at h25
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h33 := h 1 20
  rw [globalLinear7_compact_row_33] at h33
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h37 := h 6 17
  rw [globalLinear7_compact_row_37] at h37
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h48 := h 1 26
  rw [globalLinear7_compact_row_48] at h48
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h52 := h 4 23
  rw [globalLinear7_row_52] at h52
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h60 := h 12 0
  rw [globalLinear7_row_60] at h60
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h63 := h 4 19
  rw [globalLinear7_compact_row_63] at h63
  have h64 := h 4 28
  rw [globalLinear7_compact_row_64] at h64
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h67 := h 0 1
  rw [globalLinear7_row_67] at h67
  have h68 := h 0 6
  rw [globalLinear7_row_68] at h68
  have h74 := h 1 16
  rw [globalLinear7_row_74] at h74
  have h77 := h 6 0
  rw [globalLinear7_row_77] at h77
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h80 := h 6 19
  rw [globalLinear7_row_80] at h80
  have h82 := h 0 4
  rw [globalLinear7_row_82] at h82
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h87 := h 12 3
  rw [globalLinear7_row_87] at h87
  have h88 := h 1 11
  rw [globalLinear7_compact_row_88] at h88
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h91 := h 1 19
  rw [globalLinear7_compact_row_91] at h91
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h94 := h 12 1
  rw [globalLinear7_row_94] at h94
  have h95 := h 12 8
  rw [globalLinear7_row_95] at h95
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((14 : ℂ)*z^2) * (m 23 - (((-1 : ℂ))*m 35 + ((-1 : ℂ) + (1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 37 + ((1 : ℂ))*m 38)) = 0 := by
    linear_combination
      ((-609 : ℂ) + (217 : ℂ)*z^1) * h0 +
      ((315 : ℂ) + (77 : ℂ)*z^1) * h1 +
      ((581 : ℂ) + (-56 : ℂ)*z^1) * h2 +
      ((490 : ℂ)*z^1 + (-147 : ℂ)*z^2) * h3 +
      ((11 : ℂ)*z^1) * h4 +
      ((-3157 : ℂ) + (-126 : ℂ)*z^1 + (91 : ℂ)*z^2) * h5 +
      ((2149 : ℂ)) * h6 +
      ((1897 : ℂ) + (-112 : ℂ)*z^1) * h7 +
      ((350 : ℂ) + (-49 : ℂ)*z^1) * h12 +
      ((-406 : ℂ) + (70 : ℂ)*z^1) * h13 +
      ((-273 : ℂ)) * h14 +
      ((630 : ℂ) + (-98 : ℂ)*z^1) * h15 +
      ((-1561 : ℂ) + (203 : ℂ)*z^1 + (-14 : ℂ)*z^2) * h16 +
      ((-392 : ℂ) + (-140 : ℂ)*z^1) * h19 +
      ((280 : ℂ) + (-21 : ℂ)*z^1 + (-42 : ℂ)*z^2) * h22 +
      ((35 : ℂ) + (56 : ℂ)*z^1) * h23 +
      ((56 : ℂ) + (259 : ℂ)*z^1) * h24 +
      ((-28 : ℂ)*z^1) * h25 +
      ((-133 : ℂ) + (-21 : ℂ)*z^1) * h26 +
      ((161 : ℂ)) * h27 +
      ((560 : ℂ)) * h30 +
      ((441 : ℂ) + (-133 : ℂ)*z^1 + (14 : ℂ)*z^2) * h32 +
      ((-49 : ℂ)) * h33 +
      ((-532 : ℂ) + (133 : ℂ)*z^1 + (-14 : ℂ)*z^2) * h34 +
      ((-133 : ℂ) + (14 : ℂ)*z^1) * h35 +
      ((-98 : ℂ)) * h36 +
      ((273 : ℂ) + (35 : ℂ)*z^1) * h37 +
      ((189 : ℂ) + (49 : ℂ)*z^1) * h38 +
      ((14 : ℂ)) * h41 +
      ((-154 : ℂ)) * h45 +
      ((-336 : ℂ) + (182 : ℂ)*z^1 + (-14 : ℂ)*z^2) * h46 +
      ((364 : ℂ)) * h47 +
      ((105 : ℂ)) * h48 +
      ((-273 : ℂ)) * h50 +
      ((14 : ℂ)) * h52 +
      ((42 : ℂ)) * h53 +
      ((-56 : ℂ)) * h54 +
      ((280 : ℂ) + (-112 : ℂ)*z^1) * h58 +
      ((-441 : ℂ) + (21 : ℂ)*z^1) * h59 +
      ((-14 : ℂ)*z^1) * h60 +
      ((399 : ℂ)) * h61 +
      ((-371 : ℂ)) * h62 +
      ((-49 : ℂ)) * h63 +
      ((-49 : ℂ)) * h64 +
      ((-14 : ℂ)) * h65 +
      ((14 : ℂ) + (-70 : ℂ)*z^1) * h67 +
      ((-28 : ℂ)) * h68 +
      ((-35 : ℂ)) * h74 +
      ((126 : ℂ)*z^1) * h77 +
      ((-42 : ℂ)) * h78 +
      ((-364 : ℂ)) * h79 +
      ((-343 : ℂ) + (-35 : ℂ)*z^1) * h80 +
      ((112 : ℂ)) * h82 +
      ((-98 : ℂ)*z^1) * h85 +
      ((-28 : ℂ)) * h87 +
      ((84 : ℂ)) * h88 +
      ((133 : ℂ) + (-14 : ℂ)*z^1) * h89 +
      ((70 : ℂ)) * h91 +
      ((98 : ℂ)) * h92 +
      ((14 : ℂ)) * h94 +
      ((28 : ℂ)) * h95 +
      ((427 : ℂ) + (-203 : ℂ)*z^1 + (14 : ℂ)*z^2) * h96 +
      ((-497 : ℂ)) * h97 +
      ((287 : ℂ)) * h98 +
      ((-49 : ℂ) + (14 : ℂ)*z^1) * h99 +
      ((98 : ℂ) + (-14 : ℂ)*z^1) * h101 +
      ((357 : ℂ)) * h102 +
      ((-385 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_24 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 24 = ((1 : ℂ)*z^2)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h52 := h 4 23
  rw [globalLinear7_row_52] at h52
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h60 := h 12 0
  rw [globalLinear7_row_60] at h60
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h67 := h 0 1
  rw [globalLinear7_row_67] at h67
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h94 := h 12 1
  rw [globalLinear7_row_94] at h94
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((7 : ℂ)*z^1) * (m 24 - (((1 : ℂ)*z^2)*m 37)) = 0 := by
    linear_combination
      ((63 : ℂ)) * h0 +
      ((-42 : ℂ)) * h1 +
      ((-14 : ℂ)) * h2 +
      ((-14 : ℂ)*z^1) * h3 +
      ((-4 : ℂ)*z^1) * h4 +
      ((112 : ℂ) + (49 : ℂ)*z^1) * h5 +
      ((-98 : ℂ)) * h6 +
      ((-35 : ℂ) + (7 : ℂ)*z^1) * h7 +
      ((-42 : ℂ)) * h12 +
      ((35 : ℂ)) * h13 +
      ((-14 : ℂ)) * h14 +
      ((-42 : ℂ)) * h15 +
      ((77 : ℂ) + (-7 : ℂ)*z^1) * h16 +
      ((-7 : ℂ)) * h19 +
      ((14 : ℂ) + (-21 : ℂ)*z^1) * h22 +
      ((28 : ℂ)) * h23 +
      ((-14 : ℂ) + (14 : ℂ)*z^1) * h24 +
      ((-14 : ℂ)) * h26 +
      ((-7 : ℂ)) * h27 +
      ((-21 : ℂ)) * h30 +
      ((-35 : ℂ) + (7 : ℂ)*z^1) * h32 +
      ((35 : ℂ) + (-7 : ℂ)*z^1) * h34 +
      ((7 : ℂ)) * h35 +
      ((14 : ℂ)) * h36 +
      ((7 : ℂ)) * h38 +
      ((-21 : ℂ)) * h41 +
      ((-7 : ℂ)) * h45 +
      ((42 : ℂ) + (-7 : ℂ)*z^1) * h46 +
      ((-35 : ℂ)) * h47 +
      ((7 : ℂ)) * h50 +
      ((-7 : ℂ)) * h52 +
      ((14 : ℂ)) * h54 +
      ((-56 : ℂ)) * h58 +
      ((28 : ℂ)) * h59 +
      ((-7 : ℂ)*z^1) * h60 +
      ((-49 : ℂ)) * h61 +
      ((49 : ℂ)) * h62 +
      ((21 : ℂ)) * h65 +
      ((7 : ℂ)) * h67 +
      ((21 : ℂ)) * h79 +
      ((14 : ℂ)*z^1) * h85 +
      ((-7 : ℂ)) * h89 +
      ((-14 : ℂ)) * h92 +
      ((7 : ℂ)) * h94 +
      ((-35 : ℂ) + (7 : ℂ)*z^1) * h96 +
      ((35 : ℂ)) * h97 +
      ((7 : ℂ)) * h98 +
      ((7 : ℂ)) * h99 +
      ((-7 : ℂ)) * h101 +
      ((-42 : ℂ)) * h102 +
      ((28 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_25 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 25 = ((1 : ℂ))*m 35 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h25 := h 12 2
  rw [globalLinear7_row_25] at h25
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h33 := h 1 20
  rw [globalLinear7_compact_row_33] at h33
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h37 := h 6 17
  rw [globalLinear7_compact_row_37] at h37
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h48 := h 1 26
  rw [globalLinear7_compact_row_48] at h48
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h52 := h 4 23
  rw [globalLinear7_row_52] at h52
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h60 := h 12 0
  rw [globalLinear7_row_60] at h60
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h63 := h 4 19
  rw [globalLinear7_compact_row_63] at h63
  have h64 := h 4 28
  rw [globalLinear7_compact_row_64] at h64
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h67 := h 0 1
  rw [globalLinear7_row_67] at h67
  have h74 := h 1 16
  rw [globalLinear7_row_74] at h74
  have h77 := h 6 0
  rw [globalLinear7_row_77] at h77
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h80 := h 6 19
  rw [globalLinear7_row_80] at h80
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h88 := h 1 11
  rw [globalLinear7_compact_row_88] at h88
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h91 := h 1 19
  rw [globalLinear7_compact_row_91] at h91
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h95 := h 12 8
  rw [globalLinear7_row_95] at h95
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((14 : ℂ)*z^2) * (m 25 - (((1 : ℂ))*m 35 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 37)) = 0 := by
    linear_combination
      ((-203 : ℂ) + (35 : ℂ)*z^1) * h0 +
      ((7 : ℂ) + (35 : ℂ)*z^1) * h1 +
      ((175 : ℂ) + (-56 : ℂ)*z^1) * h2 +
      ((196 : ℂ)*z^1 + (-35 : ℂ)*z^2) * h3 +
      ((15 : ℂ)*z^1) * h4 +
      ((-1015 : ℂ) + (-266 : ℂ)*z^1 + (91 : ℂ)*z^2) * h5 +
      ((693 : ℂ)) * h6 +
      ((637 : ℂ) + (70 : ℂ)*z^1) * h7 +
      ((42 : ℂ) + (-49 : ℂ)*z^1) * h12 +
      ((42 : ℂ) + (70 : ℂ)*z^1) * h13 +
      ((21 : ℂ)) * h14 +
      ((28 : ℂ) + (-28 : ℂ)*z^1) * h15 +
      ((-399 : ℂ) + (7 : ℂ)*z^1 + (-14 : ℂ)*z^2) * h16 +
      ((-28 : ℂ)) * h19 +
      ((56 : ℂ) + (63 : ℂ)*z^1 + (-42 : ℂ)*z^2) * h22 +
      ((-77 : ℂ) + (56 : ℂ)*z^1) * h23 +
      ((42 : ℂ) + (-7 : ℂ)*z^1) * h24 +
      ((28 : ℂ)*z^1) * h25 +
      ((63 : ℂ) + (49 : ℂ)*z^1) * h26 +
      ((7 : ℂ)) * h27 +
      ((238 : ℂ)) * h30 +
      ((-21 : ℂ) + (63 : ℂ)*z^1 + (14 : ℂ)*z^2) * h32 +
      ((-49 : ℂ)) * h33 +
      ((42 : ℂ) + (-63 : ℂ)*z^1 + (-14 : ℂ)*z^2) * h34 +
      ((63 : ℂ) + (14 : ℂ)*z^1) * h35 +
      ((-42 : ℂ)) * h36 +
      ((-63 : ℂ) + (35 : ℂ)*z^1) * h37 +
      ((49 : ℂ) + (49 : ℂ)*z^1) * h38 +
      ((70 : ℂ)) * h41 +
      ((-14 : ℂ)) * h45 +
      ((-14 : ℂ) + (-14 : ℂ)*z^1 + (-14 : ℂ)*z^2) * h46 +
      ((-70 : ℂ)) * h47 +
      ((-7 : ℂ)) * h48 +
      ((-35 : ℂ)) * h50 +
      ((28 : ℂ)) * h52 +
      ((-42 : ℂ)) * h54 +
      ((-84 : ℂ) + (-112 : ℂ)*z^1) * h58 +
      ((147 : ℂ) + (21 : ℂ)*z^1) * h59 +
      ((14 : ℂ)*z^1) * h60 +
      ((21 : ℂ)) * h61 +
      ((-49 : ℂ)) * h62 +
      ((-49 : ℂ)) * h63 +
      ((-49 : ℂ)) * h64 +
      ((-70 : ℂ)) * h65 +
      ((-14 : ℂ)) * h67 +
      ((35 : ℂ)) * h74 +
      ((14 : ℂ)*z^1) * h77 +
      ((-210 : ℂ)) * h79 +
      ((-7 : ℂ) + (-35 : ℂ)*z^1) * h80 +
      ((-42 : ℂ)*z^1) * h85 +
      ((28 : ℂ)) * h88 +
      ((-63 : ℂ) + (-14 : ℂ)*z^1) * h89 +
      ((70 : ℂ)) * h91 +
      ((42 : ℂ)) * h92 +
      ((-14 : ℂ)) * h95 +
      ((-77 : ℂ) + (-7 : ℂ)*z^1 + (14 : ℂ)*z^2) * h96 +
      ((63 : ℂ)) * h97 +
      ((-21 : ℂ)) * h98 +
      ((147 : ℂ) + (14 : ℂ)*z^1) * h99 +
      ((-98 : ℂ) + (-14 : ℂ)*z^1) * h101 +
      ((21 : ℂ)) * h102 +
      ((7 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_26 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 26 = ((1 : ℂ)*z^2)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h52 := h 4 23
  rw [globalLinear7_row_52] at h52
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h60 := h 12 0
  rw [globalLinear7_row_60] at h60
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h67 := h 0 1
  rw [globalLinear7_row_67] at h67
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h95 := h 12 8
  rw [globalLinear7_row_95] at h95
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((7 : ℂ)*z^1) * (m 26 - (((1 : ℂ)*z^2)*m 37)) = 0 := by
    linear_combination
      ((63 : ℂ)) * h0 +
      ((-42 : ℂ)) * h1 +
      ((-14 : ℂ)) * h2 +
      ((-14 : ℂ)*z^1) * h3 +
      ((-4 : ℂ)*z^1) * h4 +
      ((105 : ℂ) + (49 : ℂ)*z^1) * h5 +
      ((-91 : ℂ)) * h6 +
      ((-35 : ℂ) + (7 : ℂ)*z^1) * h7 +
      ((-42 : ℂ)) * h12 +
      ((35 : ℂ)) * h13 +
      ((-14 : ℂ)) * h14 +
      ((-42 : ℂ)) * h15 +
      ((77 : ℂ) + (-7 : ℂ)*z^1) * h16 +
      ((-7 : ℂ)) * h19 +
      ((14 : ℂ) + (-21 : ℂ)*z^1) * h22 +
      ((28 : ℂ)) * h23 +
      ((-14 : ℂ) + (14 : ℂ)*z^1) * h24 +
      ((-14 : ℂ)) * h26 +
      ((-7 : ℂ)) * h27 +
      ((-21 : ℂ)) * h30 +
      ((-35 : ℂ) + (7 : ℂ)*z^1) * h32 +
      ((35 : ℂ) + (-7 : ℂ)*z^1) * h34 +
      ((7 : ℂ)) * h35 +
      ((14 : ℂ)) * h36 +
      ((7 : ℂ)) * h38 +
      ((-21 : ℂ)) * h41 +
      ((-7 : ℂ)) * h45 +
      ((42 : ℂ) + (-7 : ℂ)*z^1) * h46 +
      ((-35 : ℂ)) * h47 +
      ((7 : ℂ)) * h50 +
      ((-7 : ℂ)) * h52 +
      ((14 : ℂ)) * h54 +
      ((-56 : ℂ)) * h58 +
      ((28 : ℂ)) * h59 +
      ((-7 : ℂ)*z^1) * h60 +
      ((-49 : ℂ)) * h61 +
      ((49 : ℂ)) * h62 +
      ((21 : ℂ)) * h65 +
      ((7 : ℂ)) * h67 +
      ((21 : ℂ)) * h79 +
      ((14 : ℂ)*z^1) * h85 +
      ((-7 : ℂ)) * h89 +
      ((-14 : ℂ)) * h92 +
      ((7 : ℂ)) * h95 +
      ((-35 : ℂ) + (7 : ℂ)*z^1) * h96 +
      ((35 : ℂ)) * h97 +
      ((7 : ℂ)) * h98 +
      ((7 : ℂ)) * h99 +
      ((-7 : ℂ)) * h101 +
      ((-49 : ℂ)) * h102 +
      ((35 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_27 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 27 = ((1 : ℂ)*z^1)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h52 := h 4 23
  rw [globalLinear7_row_52] at h52
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h60 := h 12 0
  rw [globalLinear7_row_60] at h60
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h67 := h 0 1
  rw [globalLinear7_row_67] at h67
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h94 := h 12 1
  rw [globalLinear7_row_94] at h94
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((7 : ℂ)*z^2) * (m 27 - (((1 : ℂ)*z^1)*m 37)) = 0 := by
    linear_combination
      ((63 : ℂ)) * h0 +
      ((-42 : ℂ)) * h1 +
      ((-14 : ℂ)) * h2 +
      ((-14 : ℂ)*z^1) * h3 +
      ((-4 : ℂ)*z^1) * h4 +
      ((105 : ℂ) + (49 : ℂ)*z^1) * h5 +
      ((-91 : ℂ)) * h6 +
      ((-28 : ℂ) + (7 : ℂ)*z^1) * h7 +
      ((-42 : ℂ)) * h12 +
      ((35 : ℂ)) * h13 +
      ((-21 : ℂ)) * h14 +
      ((-42 : ℂ)) * h15 +
      ((77 : ℂ) + (-7 : ℂ)*z^1) * h16 +
      ((-7 : ℂ)) * h19 +
      ((14 : ℂ) + (-21 : ℂ)*z^1) * h22 +
      ((28 : ℂ)) * h23 +
      ((-14 : ℂ) + (14 : ℂ)*z^1) * h24 +
      ((-14 : ℂ)) * h26 +
      ((-7 : ℂ)) * h27 +
      ((-21 : ℂ)) * h30 +
      ((-35 : ℂ) + (7 : ℂ)*z^1) * h32 +
      ((35 : ℂ) + (-7 : ℂ)*z^1) * h34 +
      ((7 : ℂ)) * h35 +
      ((14 : ℂ)) * h36 +
      ((7 : ℂ)) * h38 +
      ((-21 : ℂ)) * h41 +
      ((-7 : ℂ)) * h45 +
      ((42 : ℂ) + (-7 : ℂ)*z^1) * h46 +
      ((-35 : ℂ)) * h47 +
      ((7 : ℂ)) * h50 +
      ((-7 : ℂ)) * h52 +
      ((14 : ℂ)) * h54 +
      ((-56 : ℂ)) * h58 +
      ((28 : ℂ)) * h59 +
      ((-7 : ℂ)*z^1) * h60 +
      ((-49 : ℂ)) * h61 +
      ((49 : ℂ)) * h62 +
      ((21 : ℂ)) * h65 +
      ((7 : ℂ)) * h67 +
      ((21 : ℂ)) * h79 +
      ((14 : ℂ)*z^1) * h85 +
      ((-7 : ℂ)) * h89 +
      ((-14 : ℂ)) * h92 +
      ((7 : ℂ)) * h94 +
      ((-35 : ℂ) + (7 : ℂ)*z^1) * h96 +
      ((35 : ℂ)) * h97 +
      ((7 : ℂ)) * h98 +
      ((7 : ℂ)) * h99 +
      ((-7 : ℂ)) * h101 +
      ((-42 : ℂ)) * h102 +
      ((28 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_28 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 28 = ((1 : ℂ)*z^1)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h52 := h 4 23
  rw [globalLinear7_row_52] at h52
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h60 := h 12 0
  rw [globalLinear7_row_60] at h60
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h67 := h 0 1
  rw [globalLinear7_row_67] at h67
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h95 := h 12 8
  rw [globalLinear7_row_95] at h95
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((7 : ℂ)*z^2) * (m 28 - (((1 : ℂ)*z^1)*m 37)) = 0 := by
    linear_combination
      ((63 : ℂ)) * h0 +
      ((-42 : ℂ)) * h1 +
      ((-14 : ℂ)) * h2 +
      ((-14 : ℂ)*z^1) * h3 +
      ((-4 : ℂ)*z^1) * h4 +
      ((105 : ℂ) + (49 : ℂ)*z^1) * h5 +
      ((-91 : ℂ)) * h6 +
      ((-28 : ℂ) + (7 : ℂ)*z^1) * h7 +
      ((-42 : ℂ)) * h12 +
      ((35 : ℂ)) * h13 +
      ((-21 : ℂ)) * h14 +
      ((-42 : ℂ)) * h15 +
      ((77 : ℂ) + (-7 : ℂ)*z^1) * h16 +
      ((-7 : ℂ)) * h19 +
      ((14 : ℂ) + (-21 : ℂ)*z^1) * h22 +
      ((28 : ℂ)) * h23 +
      ((-14 : ℂ) + (14 : ℂ)*z^1) * h24 +
      ((-14 : ℂ)) * h26 +
      ((-7 : ℂ)) * h27 +
      ((-21 : ℂ)) * h30 +
      ((-35 : ℂ) + (7 : ℂ)*z^1) * h32 +
      ((35 : ℂ) + (-7 : ℂ)*z^1) * h34 +
      ((7 : ℂ)) * h35 +
      ((14 : ℂ)) * h36 +
      ((7 : ℂ)) * h38 +
      ((-21 : ℂ)) * h41 +
      ((-7 : ℂ)) * h45 +
      ((42 : ℂ) + (-7 : ℂ)*z^1) * h46 +
      ((-35 : ℂ)) * h47 +
      ((7 : ℂ)) * h50 +
      ((-7 : ℂ)) * h52 +
      ((14 : ℂ)) * h54 +
      ((-56 : ℂ)) * h58 +
      ((28 : ℂ)) * h59 +
      ((-7 : ℂ)*z^1) * h60 +
      ((-49 : ℂ)) * h61 +
      ((49 : ℂ)) * h62 +
      ((21 : ℂ)) * h65 +
      ((7 : ℂ)) * h67 +
      ((21 : ℂ)) * h79 +
      ((14 : ℂ)*z^1) * h85 +
      ((-7 : ℂ)) * h89 +
      ((-14 : ℂ)) * h92 +
      ((7 : ℂ)) * h95 +
      ((-35 : ℂ) + (7 : ℂ)*z^1) * h96 +
      ((35 : ℂ)) * h97 +
      ((7 : ℂ)) * h98 +
      ((7 : ℂ)) * h99 +
      ((-7 : ℂ)) * h101 +
      ((-49 : ℂ)) * h102 +
      ((35 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_29 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 29 = ((1 : ℂ)*z^2)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h52 := h 4 23
  rw [globalLinear7_row_52] at h52
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h60 := h 12 0
  rw [globalLinear7_row_60] at h60
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h67 := h 0 1
  rw [globalLinear7_row_67] at h67
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h87 := h 12 3
  rw [globalLinear7_row_87] at h87
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((14 : ℂ)*z^1) * (m 29 - (((1 : ℂ)*z^2)*m 37)) = 0 := by
    linear_combination
      ((126 : ℂ)) * h0 +
      ((-84 : ℂ)) * h1 +
      ((-28 : ℂ)) * h2 +
      ((-28 : ℂ)*z^1) * h3 +
      ((-8 : ℂ)*z^1) * h4 +
      ((91 : ℂ) + (98 : ℂ)*z^1) * h5 +
      ((-119 : ℂ)) * h6 +
      ((49 : ℂ) + (14 : ℂ)*z^1) * h7 +
      ((-84 : ℂ)) * h12 +
      ((70 : ℂ)) * h13 +
      ((-70 : ℂ)) * h14 +
      ((-98 : ℂ)) * h15 +
      ((154 : ℂ) + (-14 : ℂ)*z^1) * h16 +
      ((-14 : ℂ)) * h19 +
      ((28 : ℂ) + (-42 : ℂ)*z^1) * h22 +
      ((56 : ℂ)) * h23 +
      ((-35 : ℂ) + (28 : ℂ)*z^1) * h24 +
      ((-56 : ℂ)) * h26 +
      ((-35 : ℂ)) * h27 +
      ((-42 : ℂ)) * h30 +
      ((-70 : ℂ) + (14 : ℂ)*z^1) * h32 +
      ((70 : ℂ) + (-14 : ℂ)*z^1) * h34 +
      ((14 : ℂ)) * h35 +
      ((28 : ℂ)) * h36 +
      ((14 : ℂ)) * h38 +
      ((-84 : ℂ)) * h41 +
      ((-14 : ℂ)) * h45 +
      ((84 : ℂ) + (-14 : ℂ)*z^1) * h46 +
      ((-70 : ℂ)) * h47 +
      ((56 : ℂ)) * h50 +
      ((-14 : ℂ)) * h52 +
      ((7 : ℂ)) * h53 +
      ((35 : ℂ)) * h54 +
      ((-112 : ℂ)) * h58 +
      ((56 : ℂ)) * h59 +
      ((-14 : ℂ)*z^1) * h60 +
      ((-119 : ℂ)) * h61 +
      ((119 : ℂ)) * h62 +
      ((84 : ℂ)) * h65 +
      ((14 : ℂ)) * h67 +
      ((-7 : ℂ)) * h78 +
      ((42 : ℂ)) * h79 +
      ((28 : ℂ)*z^1) * h85 +
      ((14 : ℂ)) * h87 +
      ((-14 : ℂ)) * h89 +
      ((-28 : ℂ)) * h92 +
      ((-70 : ℂ) + (14 : ℂ)*z^1) * h96 +
      ((70 : ℂ)) * h97 +
      ((14 : ℂ)) * h98 +
      ((14 : ℂ)) * h99 +
      ((-14 : ℂ)) * h101 +
      ((-91 : ℂ)) * h102 +
      ((63 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_30 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 30 = ((1 : ℂ)*z^2)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h25 := h 12 2
  rw [globalLinear7_row_25] at h25
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h87 := h 12 3
  rw [globalLinear7_row_87] at h87
  have h88 := h 1 11
  rw [globalLinear7_compact_row_88] at h88
  have h94 := h 12 1
  rw [globalLinear7_row_94] at h94
  have h95 := h 12 8
  rw [globalLinear7_row_95] at h95
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have he : ((1 : ℂ)*z^0) * (m 30 - (((1 : ℂ)*z^2)*m 37)) = 0 := by
    linear_combination
      ((4 : ℂ)) * h0 +
      ((-5 : ℂ)) * h2 +
      ((-5 : ℂ)*z^1) * h3 +
      ((30 : ℂ) + (10 : ℂ)*z^1) * h5 +
      ((-23 : ℂ)) * h6 +
      ((-19 : ℂ) + (-5 : ℂ)*z^1) * h7 +
      ((-4 : ℂ)) * h14 +
      ((-1 : ℂ)) * h15 +
      ((11 : ℂ)) * h16 +
      ((2 : ℂ)) * h19 +
      ((1 : ℂ)) * h22 +
      ((1 : ℂ) + (5 : ℂ)*z^1) * h24 +
      ((-5 : ℂ)*z^1) * h25 +
      ((1 : ℂ)) * h26 +
      ((1 : ℂ)) * h27 +
      ((-6 : ℂ)) * h30 +
      ((1 : ℂ)) * h41 +
      ((1 : ℂ)) * h45 +
      ((-1 : ℂ)) * h46 +
      ((-1 : ℂ)) * h53 +
      ((-1 : ℂ)) * h54 +
      ((3 : ℂ)) * h61 +
      ((2 : ℂ)) * h62 +
      ((-1 : ℂ)) * h65 +
      ((1 : ℂ)) * h78 +
      ((5 : ℂ)) * h79 +
      ((-2 : ℂ)) * h87 +
      ((-1 : ℂ)) * h88 +
      ((1 : ℂ)) * h94 +
      ((1 : ℂ)) * h95 +
      ((1 : ℂ)) * h97 +
      ((-1 : ℂ)) * h98
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_31 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 31 = ((1 : ℂ)*z^1)*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h12 := h 4 20
  rw [globalLinear7_row_12] at h12
  have h13 := h 4 27
  rw [globalLinear7_compact_row_13] at h13
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h23 := h 1 25
  rw [globalLinear7_compact_row_23] at h23
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h32 := h 1 10
  rw [globalLinear7_compact_row_32] at h32
  have h34 := h 1 24
  rw [globalLinear7_compact_row_34] at h34
  have h35 := h 1 28
  rw [globalLinear7_compact_row_35] at h35
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h38 := h 6 20
  rw [globalLinear7_compact_row_38] at h38
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h47 := h 1 23
  rw [globalLinear7_row_47] at h47
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h52 := h 4 23
  rw [globalLinear7_row_52] at h52
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h58 := h 6 12
  rw [globalLinear7_compact_row_58] at h58
  have h59 := h 6 25
  rw [globalLinear7_compact_row_59] at h59
  have h60 := h 12 0
  rw [globalLinear7_row_60] at h60
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h67 := h 0 1
  rw [globalLinear7_row_67] at h67
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h87 := h 12 3
  rw [globalLinear7_row_87] at h87
  have h89 := h 1 12
  rw [globalLinear7_row_89] at h89
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h96 := h 1 6
  rw [globalLinear7_compact_row_96] at h96
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have h99 := h 4 12
  rw [globalLinear7_compact_row_99] at h99
  have h101 := h 4 17
  rw [globalLinear7_compact_row_101] at h101
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((14 : ℂ)*z^2) * (m 31 - (((1 : ℂ)*z^1)*m 37)) = 0 := by
    linear_combination
      ((126 : ℂ)) * h0 +
      ((-84 : ℂ)) * h1 +
      ((-28 : ℂ)) * h2 +
      ((-28 : ℂ)*z^1) * h3 +
      ((-8 : ℂ)*z^1) * h4 +
      ((105 : ℂ) + (98 : ℂ)*z^1) * h5 +
      ((-119 : ℂ)) * h6 +
      ((49 : ℂ) + (14 : ℂ)*z^1) * h7 +
      ((-84 : ℂ)) * h12 +
      ((70 : ℂ)) * h13 +
      ((-84 : ℂ)) * h14 +
      ((-84 : ℂ)) * h15 +
      ((154 : ℂ) + (-14 : ℂ)*z^1) * h16 +
      ((-14 : ℂ)) * h19 +
      ((28 : ℂ) + (-42 : ℂ)*z^1) * h22 +
      ((56 : ℂ)) * h23 +
      ((-35 : ℂ) + (28 : ℂ)*z^1) * h24 +
      ((-70 : ℂ)) * h26 +
      ((-35 : ℂ)) * h27 +
      ((-42 : ℂ)) * h30 +
      ((-70 : ℂ) + (14 : ℂ)*z^1) * h32 +
      ((70 : ℂ) + (-14 : ℂ)*z^1) * h34 +
      ((14 : ℂ)) * h35 +
      ((28 : ℂ)) * h36 +
      ((14 : ℂ)) * h38 +
      ((-84 : ℂ)) * h41 +
      ((-14 : ℂ)) * h45 +
      ((84 : ℂ) + (-14 : ℂ)*z^1) * h46 +
      ((-70 : ℂ)) * h47 +
      ((56 : ℂ)) * h50 +
      ((-14 : ℂ)) * h52 +
      ((7 : ℂ)) * h53 +
      ((35 : ℂ)) * h54 +
      ((-112 : ℂ)) * h58 +
      ((56 : ℂ)) * h59 +
      ((-14 : ℂ)*z^1) * h60 +
      ((-119 : ℂ)) * h61 +
      ((119 : ℂ)) * h62 +
      ((84 : ℂ)) * h65 +
      ((14 : ℂ)) * h67 +
      ((-7 : ℂ)) * h78 +
      ((42 : ℂ)) * h79 +
      ((28 : ℂ)*z^1) * h85 +
      ((14 : ℂ)) * h87 +
      ((-14 : ℂ)) * h89 +
      ((-28 : ℂ)) * h92 +
      ((-70 : ℂ) + (14 : ℂ)*z^1) * h96 +
      ((70 : ℂ)) * h97 +
      ((14 : ℂ)) * h98 +
      ((14 : ℂ)) * h99 +
      ((-14 : ℂ)) * h101 +
      ((-91 : ℂ)) * h102 +
      ((63 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_32 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 32 = ((1 : ℂ)*z^1)*m 37 := by
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h36 := h 6 8
  rw [globalLinear7_row_36] at h36
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h60 := h 12 0
  rw [globalLinear7_row_60] at h60
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h67 := h 0 1
  rw [globalLinear7_row_67] at h67
  have h77 := h 6 0
  rw [globalLinear7_row_77] at h77
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h85 := h 4 0
  rw [globalLinear7_row_85] at h85
  have h87 := h 12 3
  rw [globalLinear7_row_87] at h87
  have h92 := h 4 8
  rw [globalLinear7_compact_row_92] at h92
  have h94 := h 12 1
  rw [globalLinear7_row_94] at h94
  have h95 := h 12 8
  rw [globalLinear7_row_95] at h95
  have h102 := h 6 1
  rw [globalLinear7_compact_row_102] at h102
  have h103 := h 6 5
  rw [globalLinear7_compact_row_103] at h103
  have he : ((14 : ℂ)*z^1) * (m 32 - (((1 : ℂ)*z^1)*m 37)) = 0 := by
    linear_combination
      ((16 : ℂ)*z^1) * h4 +
      ((231 : ℂ) + (-112 : ℂ)*z^1) * h5 +
      ((-105 : ℂ)) * h6 +
      ((-231 : ℂ) + (56 : ℂ)*z^1) * h7 +
      ((126 : ℂ)) * h14 +
      ((-56 : ℂ)) * h22 +
      ((35 : ℂ) + (-56 : ℂ)*z^1) * h24 +
      ((70 : ℂ)) * h26 +
      ((35 : ℂ)) * h27 +
      ((-56 : ℂ)) * h36 +
      ((70 : ℂ)) * h41 +
      ((-70 : ℂ)) * h50 +
      ((21 : ℂ)) * h53 +
      ((-35 : ℂ)) * h54 +
      ((42 : ℂ)*z^1) * h60 +
      ((35 : ℂ)) * h61 +
      ((-35 : ℂ)) * h62 +
      ((-70 : ℂ)) * h65 +
      ((-28 : ℂ)) * h67 +
      ((-14 : ℂ)*z^1) * h77 +
      ((-21 : ℂ)) * h78 +
      ((-56 : ℂ)*z^1) * h85 +
      ((14 : ℂ)) * h87 +
      ((56 : ℂ)) * h92 +
      ((-28 : ℂ)) * h94 +
      ((-28 : ℂ)) * h95 +
      ((35 : ℂ)) * h102 +
      ((35 : ℂ)) * h103
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_33 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 33 = ((1 : ℂ))*m 37 := by
  have h0 := h 12 20
  rw [globalLinear7_row_0] at h0
  have h2 := h 4 25
  rw [globalLinear7_row_2] at h2
  have h3 := h 12 7
  rw [globalLinear7_row_3] at h3
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h15 := h 6 15
  rw [globalLinear7_row_15] at h15
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h19 := h 12 19
  rw [globalLinear7_compact_row_19] at h19
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h25 := h 12 2
  rw [globalLinear7_row_25] at h25
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h45 := h 1 7
  rw [globalLinear7_row_45] at h45
  have h46 := h 1 15
  rw [globalLinear7_row_46] at h46
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h87 := h 12 3
  rw [globalLinear7_row_87] at h87
  have h88 := h 1 11
  rw [globalLinear7_compact_row_88] at h88
  have h94 := h 12 1
  rw [globalLinear7_row_94] at h94
  have h95 := h 12 8
  rw [globalLinear7_row_95] at h95
  have h97 := h 1 9
  rw [globalLinear7_compact_row_97] at h97
  have h98 := h 4 9
  rw [globalLinear7_compact_row_98] at h98
  have he : ((1 : ℂ)*z^2) * (m 33 - (((1 : ℂ))*m 37)) = 0 := by
    linear_combination
      ((4 : ℂ)) * h0 +
      ((-5 : ℂ)) * h2 +
      ((-5 : ℂ)*z^1) * h3 +
      ((34 : ℂ) + (10 : ℂ)*z^1) * h5 +
      ((-26 : ℂ)) * h6 +
      ((-24 : ℂ) + (-5 : ℂ)*z^1) * h7 +
      ((-1 : ℂ)) * h14 +
      ((-1 : ℂ)) * h15 +
      ((11 : ℂ)) * h16 +
      ((2 : ℂ)) * h19 +
      ((1 : ℂ)) * h22 +
      ((1 : ℂ) + (5 : ℂ)*z^1) * h24 +
      ((-5 : ℂ)*z^1) * h25 +
      ((1 : ℂ)) * h26 +
      ((1 : ℂ)) * h27 +
      ((-6 : ℂ)) * h30 +
      ((1 : ℂ)) * h41 +
      ((1 : ℂ)) * h45 +
      ((-1 : ℂ)) * h46 +
      ((-1 : ℂ)) * h53 +
      ((-1 : ℂ)) * h54 +
      ((3 : ℂ)) * h61 +
      ((2 : ℂ)) * h62 +
      ((-1 : ℂ)) * h65 +
      ((1 : ℂ)) * h78 +
      ((5 : ℂ)) * h79 +
      ((-2 : ℂ)) * h87 +
      ((-1 : ℂ)) * h88 +
      ((1 : ℂ)) * h94 +
      ((1 : ℂ)) * h95 +
      ((1 : ℂ)) * h97 +
      ((-1 : ℂ)) * h98
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_34 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 34 = ((-1 : ℂ))*m 35 + ((-1 : ℂ) + (2 : ℂ)*z^1)*m 37 + ((1 : ℂ))*m 38 := by
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h22 := h 1 22
  rw [globalLinear7_compact_row_22] at h22
  have h24 := h 4 2
  rw [globalLinear7_row_24] at h24
  have h26 := h 4 18
  rw [globalLinear7_row_26] at h26
  have h27 := h 4 24
  rw [globalLinear7_row_27] at h27
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h41 := h 12 16
  rw [globalLinear7_row_41] at h41
  have h50 := h 4 6
  rw [globalLinear7_row_50] at h50
  have h53 := h 6 2
  rw [globalLinear7_row_53] at h53
  have h54 := h 6 3
  rw [globalLinear7_row_54] at h54
  have h60 := h 12 0
  rw [globalLinear7_row_60] at h60
  have h61 := h 12 6
  rw [globalLinear7_compact_row_61] at h61
  have h62 := h 12 10
  rw [globalLinear7_compact_row_62] at h62
  have h65 := h 12 14
  rw [globalLinear7_row_65] at h65
  have h67 := h 0 1
  rw [globalLinear7_row_67] at h67
  have h78 := h 6 13
  rw [globalLinear7_row_78] at h78
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have h87 := h 12 3
  rw [globalLinear7_row_87] at h87
  have h94 := h 12 1
  rw [globalLinear7_row_94] at h94
  have h95 := h 12 8
  rw [globalLinear7_row_95] at h95
  have he : ((7 : ℂ)*z^1) * (m 34 - (((-1 : ℂ))*m 35 + ((-1 : ℂ) + (2 : ℂ)*z^1)*m 37 + ((1 : ℂ))*m 38)) = 0 := by
    linear_combination
      ((7 : ℂ)) * h1 +
      ((1 : ℂ) + (4 : ℂ)*z^1) * h4 +
      ((-14 : ℂ) + (-28 : ℂ)*z^1) * h5 +
      ((28 : ℂ)) * h6 +
      ((14 : ℂ) + (14 : ℂ)*z^1) * h7 +
      ((-14 : ℂ)) * h16 +
      ((-14 : ℂ)) * h22 +
      ((7 : ℂ) + (-14 : ℂ)*z^1) * h24 +
      ((28 : ℂ)) * h26 +
      ((14 : ℂ)) * h27 +
      ((7 : ℂ)) * h30 +
      ((28 : ℂ)) * h41 +
      ((-28 : ℂ)) * h50 +
      ((-7 : ℂ)) * h53 +
      ((-7 : ℂ)) * h54 +
      ((-14 : ℂ)*z^1) * h60 +
      ((14 : ℂ)) * h61 +
      ((-14 : ℂ)) * h62 +
      ((-28 : ℂ)) * h65 +
      ((-7 : ℂ)) * h67 +
      ((7 : ℂ)) * h78 +
      ((-7 : ℂ)) * h79 +
      ((-14 : ℂ)) * h87 +
      ((14 : ℂ)) * h94 +
      ((14 : ℂ)) * h95
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem globalLinear7_solve_36 (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m 36 = ((1 : ℂ)*z^1)*m 37 := by
  have h1 := h 12 25
  rw [globalLinear7_row_1] at h1
  have h4 := h 0 0
  rw [globalLinear7_row_4] at h4
  have h5 := h 4 7
  rw [globalLinear7_row_5] at h5
  have h6 := h 4 22
  rw [globalLinear7_row_6] at h6
  have h7 := h 6 10
  rw [globalLinear7_row_7] at h7
  have h14 := h 6 9
  rw [globalLinear7_row_14] at h14
  have h16 := h 6 16
  rw [globalLinear7_compact_row_16] at h16
  have h30 := h 12 17
  rw [globalLinear7_row_30] at h30
  have h79 := h 12 12
  rw [globalLinear7_compact_row_79] at h79
  have he : ((7 : ℂ)*z^0) * (m 36 - (((1 : ℂ)*z^1)*m 37)) = 0 := by
    linear_combination
      ((-7 : ℂ)) * h1 +
      ((-1 : ℂ)) * h4 +
      ((98 : ℂ)) * h5 +
      ((-70 : ℂ)) * h6 +
      ((-98 : ℂ)) * h7 +
      ((42 : ℂ)) * h14 +
      ((14 : ℂ)) * h16 +
      ((-7 : ℂ)) * h30 +
      ((7 : ℂ)) * h79
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem globalLinear7_normal_form (z : ℂ) (hz : z ≠ 0) (m : Fin 39 → ℂ)
    (h : ∀ i k : Fin 29, globalLinear7 z m i k = 0) :
    m = globalCandidate7 z (m 35) (m 37) (m 38) := by
  have hm0 := globalLinear7_solve_0 z hz m h
  have hm1 := globalLinear7_solve_1 z hz m h
  have hm2 := globalLinear7_solve_2 z hz m h
  have hm3 := globalLinear7_solve_3 z hz m h
  have hm4 := globalLinear7_solve_4 z hz m h
  have hm5 := globalLinear7_solve_5 z hz m h
  have hm6 := globalLinear7_solve_6 z hz m h
  have hm7 := globalLinear7_solve_7 z hz m h
  have hm8 := globalLinear7_solve_8 z hz m h
  have hm9 := globalLinear7_solve_9 z hz m h
  have hm10 := globalLinear7_solve_10 z hz m h
  have hm11 := globalLinear7_solve_11 z hz m h
  have hm12 := globalLinear7_solve_12 z hz m h
  have hm13 := globalLinear7_solve_13 z hz m h
  have hm14 := globalLinear7_solve_14 z hz m h
  have hm15 := globalLinear7_solve_15 z hz m h
  have hm16 := globalLinear7_solve_16 z hz m h
  have hm17 := globalLinear7_solve_17 z hz m h
  have hm18 := globalLinear7_solve_18 z hz m h
  have hm19 := globalLinear7_solve_19 z hz m h
  have hm20 := globalLinear7_solve_20 z hz m h
  have hm21 := globalLinear7_solve_21 z hz m h
  have hm22 := globalLinear7_solve_22 z hz m h
  have hm23 := globalLinear7_solve_23 z hz m h
  have hm24 := globalLinear7_solve_24 z hz m h
  have hm25 := globalLinear7_solve_25 z hz m h
  have hm26 := globalLinear7_solve_26 z hz m h
  have hm27 := globalLinear7_solve_27 z hz m h
  have hm28 := globalLinear7_solve_28 z hz m h
  have hm29 := globalLinear7_solve_29 z hz m h
  have hm30 := globalLinear7_solve_30 z hz m h
  have hm31 := globalLinear7_solve_31 z hz m h
  have hm32 := globalLinear7_solve_32 z hz m h
  have hm33 := globalLinear7_solve_33 z hz m h
  have hm34 := globalLinear7_solve_34 z hz m h
  have hm36 := globalLinear7_solve_36 z hz m h
  funext i
  fin_cases i <;> simp [globalCandidate7,hm0,hm1,hm2,hm3,hm4,hm5,hm6,hm7,hm8,hm9,hm10,hm11,hm12,hm13,hm14,hm15,hm16,hm17,hm18,hm19,hm20,hm21,hm22,hm23,hm24,hm25,hm26,hm27,hm28,hm29,hm30,hm31,hm32,hm33,hm34,hm36]

end Paper.Transfer
