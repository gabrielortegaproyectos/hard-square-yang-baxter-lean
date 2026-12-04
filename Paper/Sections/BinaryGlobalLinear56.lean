import Paper.Sections.BinaryGlobalLinear7
import Paper.Sections.BinaryCommutationComplete4

namespace Paper.Transfer

open Paper.FaceEquation

def globalProfile5 : Fin 16 → Fin 7 → ℕ := ![![0,0,1,1,1,0,2],![0,0,1,2,0,1,1],![0,1,0,0,2,1,1],![0,1,0,1,1,2,0],![0,1,2,1,0,0,1],![0,2,1,0,1,1,0],![1,0,0,1,1,1,1],![1,0,0,2,0,2,0],![1,1,1,0,1,0,1],![1,1,1,1,0,1,0],![1,2,2,0,0,0,0],![2,0,1,1,0,0,1],![2,1,0,0,1,1,0],![3,0,0,1,0,1,0],![3,1,1,0,0,0,0],![5,0,0,0,0,0,0]]

def globalIndex5 : Fin 11 → Fin 11 → Fin 16 := ![![15,13,13,13,7,13,7,7,13,7,7],![14,0,12,9,0,9,0,3,11,6,1],![14,11,0,12,6,9,1,0,9,0,3],![14,9,11,0,0,12,3,6,9,1,0],![10,0,8,0,0,5,0,2,4,0,0],![14,9,9,11,1,0,0,0,12,3,6],![10,0,5,4,0,0,0,0,8,2,0],![10,4,0,8,0,0,0,0,5,0,2],![14,12,9,9,3,11,6,1,0,0,0],![10,8,0,5,2,4,0,0,0,0,0],![10,5,4,0,0,8,2,0,0,0,0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem globalIndex5_profile : ∀ (i j : Fin 11) (c : Fin 7),
    binaryRankOK 5 i.val j.val = true →
      globalProfile5 (globalIndex5 i j) c = binaryRankStrip 5 i.val j.val c.val := by decide

noncomputable def globalMono5 (W : BinaryWeights ℂ) (p : Fin 16) : ℂ :=
  ∏ c : Fin 7, W c ^ globalProfile5 p c

noncomputable def globalEntry5 (m : Fin 16 → ℂ) (i j : Fin 11) : ℂ :=
  if binaryRankOK 5 i.val j.val then m (globalIndex5 i j) else 0

theorem globalEntry5_actual (W : BinaryWeights ℂ) (i j : Fin 11) :
    transfer W (rankActualRow5 i) (rankActualRow5 j) = globalEntry5 (globalMono5 W) i j := by
  by_cases hc : compatible (rankActualRow5 i) (rankActualRow5 j)
  · have ho := (rankRow5_compatible i j).mp hc
    rw [transfer_grouped W _ _ hc]
    simp only [globalEntry5,ho,if_true,globalMono5]
    apply Finset.prod_congr rfl
    intro c _
    rw [rankRow5_faceCount,globalIndex5_profile i j c ho]
  · have ho : binaryRankOK 5 i.val j.val ≠ true := fun h => hc ((rankRow5_compatible i j).mpr h)
    rw [transfer_incompatible_zero W _ _ hc]
    simp [globalEntry5,ho]

noncomputable def globalLinear5 (z : ℂ) (m : Fin 16 → ℂ) (i k : Fin 11) : ℂ :=
  ∑ j : Fin 11, if binaryRankOK 5 i.val j.val = true ∧ binaryRankOK 5 j.val k.val = true then
    z^(binaryRankCount 5 j.val) * m (globalIndex5 j k) -
      z^(binaryRankCount 5 k.val) * m (globalIndex5 i j)
    else 0

theorem globalLinear5_of_commute (z : ℂ) (W : BinaryWeights ℂ)
    (h : commute (n:=4) (pureFace z 1 1 1) W) (i k : Fin 11) :
    globalLinear5 z (globalMono5 W) i k = 0 := by
  classical
  have he := congrFun (congrFun h (rankRowEquiv5 i)) (rankRowEquiv5 k)
  simp only [Matrix.mul_apply] at he
  rw [← Equiv.sum_comp rankRowEquiv5 (fun j : Row 4 =>
    transfer (pureFace z 1 1 1) (rankRowEquiv5 i) j * transfer W j (rankRowEquiv5 k)),
    ← Equiv.sum_comp rankRowEquiv5 (fun j : Row 4 =>
      transfer W (rankRowEquiv5 i) j * transfer (pureFace z 1 1 1) j (rankRowEquiv5 k))] at he
  change (∑ j : Fin 11, transfer (pureFace z 1 1 1) (rankActualRow5 i) (rankActualRow5 j) *
      transfer W (rankActualRow5 j) (rankActualRow5 k)) =
    (∑ j : Fin 11, transfer W (rankActualRow5 i) (rankActualRow5 j) *
      transfer (pureFace z 1 1 1) (rankActualRow5 j) (rankActualRow5 k)) at he
  unfold globalLinear5
  rw [← sub_eq_zero] at he
  rw [← Finset.sum_sub_distrib] at he
  convert he using 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [pure_transfer_entry,mul_one,one_pow,one_mul,rankRow5_compatible,rankRow5_count,
    globalEntry5_actual W,globalEntry5]
  by_cases hi : binaryRankOK 5 i.val j.val = true <;>
    by_cases hj : binaryRankOK 5 j.val k.val = true <;> simp [hi,hj]
  all_goals ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear5_row_0 (z : ℂ) (m : Fin 16 → ℂ) :
    globalLinear5 z m 0 0 = ((-5 : ℂ))*m 7 + ((5 : ℂ)*z^2)*m 10 + ((-5 : ℂ))*m 13 + ((5 : ℂ)*z^1)*m 14 := by
  unfold globalLinear5
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 15 - z^0 * m 15) + ((z^1 * m 14 - z^0 * m 13) + ((z^1 * m 14 - z^0 * m 13) + ((z^1 * m 14 - z^0 * m 13) + ((z^2 * m 10 - z^0 * m 7) + ((z^1 * m 14 - z^0 * m 13) + ((z^2 * m 10 - z^0 * m 7) + ((z^2 * m 10 - z^0 * m 7) + ((z^1 * m 14 - z^0 * m 13) + ((z^2 * m 10 - z^0 * m 7) + ((z^2 * m 10 - z^0 * m 7) + ((0 : ℂ)))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear5_row_1 (z : ℂ) (m : Fin 16 → ℂ) :
    globalLinear5 z m 0 1 = ((1 : ℂ)*z^2)*m 4 + ((1 : ℂ)*z^2)*m 5 + ((-3 : ℂ)*z^1)*m 7 + ((1 : ℂ)*z^2)*m 8 + ((2 : ℂ)*z^1)*m 9 + ((1 : ℂ)*z^1)*m 11 + ((1 : ℂ)*z^1)*m 12 + ((1 : ℂ) + (-4 : ℂ)*z^1)*m 13 + ((-1 : ℂ)*z^1)*m 15 := by
  unfold globalLinear5
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 13 - z^1 * m 15) + ((0 : ℂ) + ((z^1 * m 11 - z^1 * m 13) + ((z^1 * m 9 - z^1 * m 13) + ((0 : ℂ) + ((z^1 * m 9 - z^1 * m 13) + ((0 : ℂ) + ((z^2 * m 4 - z^1 * m 7) + ((z^1 * m 12 - z^1 * m 13) + ((z^2 * m 8 - z^1 * m 7) + ((z^2 * m 5 - z^1 * m 7) + ((0 : ℂ)))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear5_row_2 (z : ℂ) (m : Fin 16 → ℂ) :
    globalLinear5 z m 0 4 = ((1 : ℂ)*z^2)*m 0 + ((1 : ℂ)*z^1)*m 1 + ((1 : ℂ)*z^2)*m 2 + ((1 : ℂ)*z^1)*m 3 + ((1 : ℂ)*z^1)*m 6 + ((1 : ℂ) + (-2 : ℂ)*z^2)*m 7 + ((-3 : ℂ)*z^2)*m 13 + ((-1 : ℂ)*z^2)*m 15 := by
  unfold globalLinear5
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 7 - z^2 * m 15) + ((0 : ℂ) + ((z^1 * m 6 - z^2 * m 13) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 1 - z^2 * m 13) + ((0 : ℂ) + ((z^2 * m 0 - z^2 * m 7) + ((z^1 * m 3 - z^2 * m 13) + ((z^2 * m 2 - z^2 * m 7) + ((0 : ℂ) + ((0 : ℂ)))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear5_row_3 (z : ℂ) (m : Fin 16 → ℂ) :
    globalLinear5 z m 1 0 = ((-1 : ℂ))*m 1 + ((-1 : ℂ))*m 3 + ((-1 : ℂ))*m 6 + ((-2 : ℂ))*m 9 + ((3 : ℂ)*z^2)*m 10 + ((-1 : ℂ))*m 11 + ((-1 : ℂ))*m 12 + ((-1 : ℂ) + (4 : ℂ)*z^1)*m 14 + ((1 : ℂ))*m 15 := by
  unfold globalLinear5
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 15 - z^0 * m 14) + ((0 : ℂ) + ((z^1 * m 14 - z^0 * m 12) + ((z^1 * m 14 - z^0 * m 9) + ((0 : ℂ) + ((z^1 * m 14 - z^0 * m 9) + ((0 : ℂ) + ((z^2 * m 10 - z^0 * m 3) + ((z^1 * m 14 - z^0 * m 11) + ((z^2 * m 10 - z^0 * m 6) + ((z^2 * m 10 - z^0 * m 1) + ((0 : ℂ)))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear5_row_4 (z : ℂ) (m : Fin 16 → ℂ) :
    globalLinear5 z m 1 1 = ((-1 : ℂ)*z^1)*m 1 + ((-1 : ℂ)*z^1)*m 3 + ((1 : ℂ)*z^2)*m 4 + ((1 : ℂ)*z^2)*m 5 + ((-1 : ℂ)*z^1)*m 6 + ((1 : ℂ)*z^2)*m 8 + ((1 : ℂ))*m 13 + ((-1 : ℂ)*z^1)*m 14 := by
  unfold globalLinear5
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 13 - z^1 * m 14) + ((0 : ℂ) + ((z^1 * m 11 - z^1 * m 12) + ((z^1 * m 9 - z^1 * m 9) + ((0 : ℂ) + ((z^1 * m 9 - z^1 * m 9) + ((0 : ℂ) + ((z^2 * m 4 - z^1 * m 3) + ((z^1 * m 12 - z^1 * m 11) + ((z^2 * m 8 - z^1 * m 6) + ((z^2 * m 5 - z^1 * m 1) + ((0 : ℂ)))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear5_row_5 (z : ℂ) (m : Fin 16 → ℂ) :
    globalLinear5 z m 1 2 = ((-1 : ℂ)*z^1)*m 1 + ((1 : ℂ)*z^2)*m 4 + ((1 : ℂ))*m 13 + ((-1 : ℂ)*z^1)*m 14 := by
  unfold globalLinear5
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 13 - z^1 * m 14) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 11 - z^1 * m 9) + ((0 : ℂ) + ((z^1 * m 9 - z^1 * m 9) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 9 - z^1 * m 11) + ((0 : ℂ) + ((z^2 * m 4 - z^1 * m 1) + ((0 : ℂ)))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear5_row_6 (z : ℂ) (m : Fin 16 → ℂ) :
    globalLinear5 z m 1 3 = ((-1 : ℂ)*z^1)*m 3 + ((1 : ℂ)*z^2)*m 5 + ((-1 : ℂ)*z^1)*m 6 + ((1 : ℂ)*z^2)*m 8 + ((1 : ℂ))*m 13 + ((-1 : ℂ)*z^1)*m 14 := by
  unfold globalLinear5
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 13 - z^1 * m 14) + ((0 : ℂ) + ((z^1 * m 12 - z^1 * m 12) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 11 - z^1 * m 9) + ((0 : ℂ) + ((z^2 * m 8 - z^1 * m 3) + ((z^1 * m 9 - z^1 * m 11) + ((z^2 * m 5 - z^1 * m 6) + ((0 : ℂ) + ((0 : ℂ)))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear5_row_7 (z : ℂ) (m : Fin 16 → ℂ) :
    globalLinear5 z m 1 4 = ((1 : ℂ)*z^2)*m 0 + ((1 : ℂ)*z^1)*m 1 + ((1 : ℂ)*z^2)*m 2 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 3 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 6 + ((1 : ℂ))*m 7 + ((-1 : ℂ)*z^2)*m 9 + ((-1 : ℂ)*z^2)*m 11 + ((-1 : ℂ)*z^2)*m 12 + ((-1 : ℂ)*z^2)*m 14 := by
  unfold globalLinear5
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 7 - z^2 * m 14) + ((0 : ℂ) + ((z^1 * m 6 - z^2 * m 12) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 1 - z^2 * m 9) + ((0 : ℂ) + ((z^2 * m 0 - z^2 * m 3) + ((z^1 * m 3 - z^2 * m 11) + ((z^2 * m 2 - z^2 * m 6) + ((0 : ℂ) + ((0 : ℂ)))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear5_row_8 (z : ℂ) (m : Fin 16 → ℂ) :
    globalLinear5 z m 1 5 = ((-1 : ℂ)*z^1)*m 1 + ((1 : ℂ)*z^2)*m 4 + ((-1 : ℂ)*z^1)*m 6 + ((1 : ℂ)*z^2)*m 8 + ((1 : ℂ))*m 13 + ((-1 : ℂ)*z^1)*m 14 := by
  unfold globalLinear5
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 13 - z^1 * m 14) + ((0 : ℂ) + ((z^1 * m 9 - z^1 * m 12) + ((z^1 * m 12 - z^1 * m 9) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 11 - z^1 * m 11) + ((z^2 * m 4 - z^1 * m 6) + ((z^2 * m 8 - z^1 * m 1) + ((0 : ℂ)))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear5_row_9 (z : ℂ) (m : Fin 16 → ℂ) :
    globalLinear5 z m 1 6 = ((1 : ℂ)*z^2)*m 0 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 1 + ((1 : ℂ)*z^2)*m 2 + ((1 : ℂ)*z^1)*m 3 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 6 + ((1 : ℂ))*m 7 + ((-1 : ℂ)*z^2)*m 9 + ((-1 : ℂ)*z^2)*m 11 + ((-1 : ℂ)*z^2)*m 12 + ((-1 : ℂ)*z^2)*m 14 := by
  unfold globalLinear5
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 7 - z^2 * m 14) + ((0 : ℂ) + ((z^1 * m 1 - z^2 * m 12) + ((z^1 * m 3 - z^2 * m 9) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 6 - z^2 * m 11) + ((z^2 * m 0 - z^2 * m 6) + ((z^2 * m 2 - z^2 * m 1) + ((0 : ℂ)))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear5_row_12 (z : ℂ) (m : Fin 16 → ℂ) :
    globalLinear5 z m 1 9 = ((1 : ℂ)*z^1)*m 1 + ((1 : ℂ)*z^1)*m 3 + ((1 : ℂ))*m 7 + ((-2 : ℂ)*z^2)*m 9 + ((-1 : ℂ)*z^2)*m 14 := by
  unfold globalLinear5
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 7 - z^2 * m 14) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 1 - z^2 * m 9) + ((0 : ℂ) + ((z^1 * m 3 - z^2 * m 9) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear5_row_13 (z : ℂ) (m : Fin 16 → ℂ) :
    globalLinear5 z m 1 10 = ((1 : ℂ)*z^2)*m 2 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 3 + ((1 : ℂ)*z^1)*m 6 + ((1 : ℂ))*m 7 + ((-1 : ℂ)*z^2)*m 9 + ((-1 : ℂ)*z^2)*m 12 + ((-1 : ℂ)*z^2)*m 14 := by
  unfold globalLinear5
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 7 - z^2 * m 14) + ((0 : ℂ) + ((z^1 * m 3 - z^2 * m 12) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 6 - z^2 * m 9) + ((0 : ℂ) + ((z^2 * m 2 - z^2 * m 3) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear5_row_14 (z : ℂ) (m : Fin 16 → ℂ) :
    globalLinear5 z m 4 0 = ((-1 : ℂ))*m 0 + ((-1 : ℂ))*m 2 + ((-1 : ℂ))*m 4 + ((-1 : ℂ))*m 5 + ((-1 : ℂ))*m 8 + ((-1 : ℂ) + (2 : ℂ)*z^2)*m 10 + ((3 : ℂ)*z^1)*m 14 + ((1 : ℂ))*m 15 := by
  unfold globalLinear5
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 15 - z^0 * m 10) + ((0 : ℂ) + ((z^1 * m 14 - z^0 * m 8) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 14 - z^0 * m 5) + ((0 : ℂ) + ((z^2 * m 10 - z^0 * m 2) + ((z^1 * m 14 - z^0 * m 4) + ((z^2 * m 10 - z^0 * m 0) + ((0 : ℂ) + ((0 : ℂ)))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear5_row_15 (z : ℂ) (m : Fin 16 → ℂ) :
    globalLinear5 z m 4 1 = ((-1 : ℂ)*z^1)*m 0 + ((-1 : ℂ)*z^1)*m 2 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 4 + ((-1 : ℂ)*z^1)*m 5 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 8 + ((1 : ℂ)*z^1)*m 9 + ((-1 : ℂ)*z^1)*m 10 + ((1 : ℂ)*z^1)*m 11 + ((1 : ℂ)*z^1)*m 12 + ((1 : ℂ))*m 13 := by
  unfold globalLinear5
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 13 - z^1 * m 10) + ((0 : ℂ) + ((z^1 * m 11 - z^1 * m 8) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 9 - z^1 * m 5) + ((0 : ℂ) + ((z^2 * m 4 - z^1 * m 2) + ((z^1 * m 12 - z^1 * m 4) + ((z^2 * m 8 - z^1 * m 0) + ((0 : ℂ) + ((0 : ℂ)))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear5_row_17 (z : ℂ) (m : Fin 16 → ℂ) :
    globalLinear5 z m 4 3 = ((-1 : ℂ)*z^1)*m 0 + ((-1 : ℂ)*z^1)*m 2 + ((-1 : ℂ)*z^1)*m 4 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 5 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 8 + ((1 : ℂ)*z^1)*m 9 + ((-1 : ℂ)*z^1)*m 10 + ((1 : ℂ)*z^1)*m 11 + ((1 : ℂ)*z^1)*m 12 + ((1 : ℂ))*m 13 := by
  unfold globalLinear5
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 13 - z^1 * m 10) + ((0 : ℂ) + ((z^1 * m 12 - z^1 * m 8) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 11 - z^1 * m 5) + ((0 : ℂ) + ((z^2 * m 8 - z^1 * m 2) + ((z^1 * m 9 - z^1 * m 4) + ((z^2 * m 5 - z^1 * m 0) + ((0 : ℂ) + ((0 : ℂ)))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear5_row_19 (z : ℂ) (m : Fin 16 → ℂ) :
    globalLinear5 z m 4 5 = ((-1 : ℂ)*z^1)*m 0 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 4 + ((-1 : ℂ)*z^1)*m 8 + ((1 : ℂ)*z^1)*m 9 + ((-1 : ℂ)*z^1)*m 10 + ((1 : ℂ)*z^1)*m 11 + ((1 : ℂ))*m 13 := by
  unfold globalLinear5
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 13 - z^1 * m 10) + ((0 : ℂ) + ((z^1 * m 9 - z^1 * m 8) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 11 - z^1 * m 4) + ((z^2 * m 4 - z^1 * m 0) + ((0 : ℂ) + ((0 : ℂ)))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear5_row_22 (z : ℂ) (m : Fin 16 → ℂ) :
    globalLinear5 z m 4 8 = ((-1 : ℂ)*z^1)*m 2 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 5 + ((-1 : ℂ)*z^1)*m 8 + ((1 : ℂ)*z^1)*m 9 + ((-1 : ℂ)*z^1)*m 10 + ((1 : ℂ)*z^1)*m 12 + ((1 : ℂ))*m 13 := by
  unfold globalLinear5
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 13 - z^1 * m 10) + ((0 : ℂ) + ((z^1 * m 9 - z^1 * m 8) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 12 - z^1 * m 5) + ((0 : ℂ) + ((z^2 * m 5 - z^1 * m 2) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem cert5_pre_m13 (z : ℂ) (hz : z ≠ 0) (m : Fin 16 → ℂ)
    (h : ∀ i k : Fin 11, globalLinear5 z m i k = 0) :
    ((1 : ℂ))*m 13 + ((-1 : ℂ)*z^1)*m 14 = 0 := by
  have hr4 := h 1 1
  rw [globalLinear5_row_4] at hr4
  have hr5 := h 1 2
  rw [globalLinear5_row_5] at hr5
  have hr6 := h 1 3
  rw [globalLinear5_row_6] at hr6
  have he : ((1 : ℂ)*z^0) * (((1 : ℂ))*m 13 + ((-1 : ℂ)*z^1)*m 14) = 0 := by
    linear_combination
      ((-1 : ℂ)) * hr4 +
      ((1 : ℂ)) * hr5 +
      ((1 : ℂ)) * hr6
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert5_pre_m9 (z : ℂ) (hz : z ≠ 0) (m : Fin 16 → ℂ)
    (h : ∀ i k : Fin 11, globalLinear5 z m i k = 0) :
    ((2 : ℂ) + (2 : ℂ)*z^1)*m 9 + ((-1 : ℂ)*z^1 + (-2 : ℂ)*z^2)*m 10 + ((-1 : ℂ)*z^1)*m 14 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear5_row_0] at hr0
  have hr3 := h 1 0
  rw [globalLinear5_row_3] at hr3
  have hr4 := h 1 1
  rw [globalLinear5_row_4] at hr4
  have hr5 := h 1 2
  rw [globalLinear5_row_5] at hr5
  have hr8 := h 1 5
  rw [globalLinear5_row_8] at hr8
  have hr12 := h 1 9
  rw [globalLinear5_row_12] at hr12
  have hr14 := h 4 0
  rw [globalLinear5_row_14] at hr14
  have hr15 := h 4 1
  rw [globalLinear5_row_15] at hr15
  have hr17 := h 4 3
  rw [globalLinear5_row_17] at hr17
  have he : ((-5 : ℂ)*z^1) * (((2 : ℂ) + (2 : ℂ)*z^1)*m 9 + ((-1 : ℂ)*z^1 + (-2 : ℂ)*z^2)*m 10 + ((-1 : ℂ)*z^1)*m 14) = 0 := by
    linear_combination
      ((1 : ℂ)) * hr0 +
      ((10 : ℂ)*z^1) * hr3 +
      ((-5 : ℂ)) * hr4 +
      ((5 : ℂ)) * hr5 +
      ((-5 : ℂ)) * hr8 +
      ((5 : ℂ)) * hr12 +
      ((-10 : ℂ)*z^1) * hr14 +
      ((5 : ℂ)) * hr15 +
      ((5 : ℂ)) * hr17
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert5_aug_m4 (z : ℂ) (hz : z ≠ 0) (m : Fin 16 → ℂ)
    (h : ∀ i k : Fin 11, globalLinear5 z m i k = 0)
    (ha0 : ((1 : ℂ))*m 9 + ((-1 : ℂ)*z^1)*m 14 = 0)
    (ha1 : ((1 : ℂ))*m 10 + ((-1 : ℂ))*m 14 = 0) :
    ((1 : ℂ))*m 4 + ((-1 : ℂ)*z^1)*m 14 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear5_row_0] at hr0
  have hr4 := h 1 1
  rw [globalLinear5_row_4] at hr4
  have hr5 := h 1 2
  rw [globalLinear5_row_5] at hr5
  have hr8 := h 1 5
  rw [globalLinear5_row_8] at hr8
  have hr12 := h 1 9
  rw [globalLinear5_row_12] at hr12
  have hr15 := h 4 1
  rw [globalLinear5_row_15] at hr15
  have hr17 := h 4 3
  rw [globalLinear5_row_17] at hr17
  have he : ((10 : ℂ)*z^2) * (((1 : ℂ))*m 4 + ((-1 : ℂ)*z^1)*m 14) = 0 := by
    linear_combination
      ((1 : ℂ)) * hr0 +
      ((5 : ℂ)) * hr4 +
      ((5 : ℂ)) * hr5 +
      ((-5 : ℂ)) * hr8 +
      ((5 : ℂ)) * hr12 +
      ((5 : ℂ)) * hr15 +
      ((-5 : ℂ)) * hr17 +
      ((10 : ℂ)*z^2) * ha0 +
      ((-5 : ℂ)*z^2) * ha1
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert5_aug_m5 (z : ℂ) (hz : z ≠ 0) (m : Fin 16 → ℂ)
    (h : ∀ i k : Fin 11, globalLinear5 z m i k = 0)
    (ha0 : ((1 : ℂ))*m 9 + ((-1 : ℂ)*z^1)*m 14 = 0)
    (ha1 : ((1 : ℂ))*m 10 + ((-1 : ℂ))*m 14 = 0) :
    ((1 : ℂ))*m 5 + ((-1 : ℂ)*z^1)*m 14 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear5_row_0] at hr0
  have hr4 := h 1 1
  rw [globalLinear5_row_4] at hr4
  have hr5 := h 1 2
  rw [globalLinear5_row_5] at hr5
  have hr8 := h 1 5
  rw [globalLinear5_row_8] at hr8
  have hr12 := h 1 9
  rw [globalLinear5_row_12] at hr12
  have hr15 := h 4 1
  rw [globalLinear5_row_15] at hr15
  have hr17 := h 4 3
  rw [globalLinear5_row_17] at hr17
  have he : ((-10 : ℂ)*z^2) * (((1 : ℂ))*m 5 + ((-1 : ℂ)*z^1)*m 14) = 0 := by
    linear_combination
      ((-1 : ℂ)) * hr0 +
      ((-5 : ℂ)) * hr4 +
      ((-5 : ℂ)) * hr5 +
      ((5 : ℂ)) * hr8 +
      ((-5 : ℂ)) * hr12 +
      ((5 : ℂ)) * hr15 +
      ((-5 : ℂ)) * hr17 +
      ((-10 : ℂ)*z^2) * ha0 +
      ((5 : ℂ)*z^2) * ha1
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert5_zero_sum (z : ℂ) (hz : z ≠ 0) (m : Fin 16 → ℂ)
    (h : ∀ i k : Fin 11, globalLinear5 z m i k = 0)
    (ha0 : ((1 : ℂ))*m 9 + ((-1 : ℂ)*z^1)*m 14 = 0)
    (ha1 : ((1 : ℂ))*m 10 + ((-1 : ℂ))*m 14 = 0)
    (ha2 : ((1 : ℂ))*m 14 = 0)
    (ha3 : ((1 : ℂ))*m 6 = 0) :
    ((1 : ℂ))*m 11 + ((1 : ℂ))*m 12 + ((1 : ℂ) + (-2 : ℂ)*z^1)*m 14 + ((-1 : ℂ))*m 15 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear5_row_0] at hr0
  have hr3 := h 1 0
  rw [globalLinear5_row_3] at hr3
  have hr4 := h 1 1
  rw [globalLinear5_row_4] at hr4
  have hr5 := h 1 2
  rw [globalLinear5_row_5] at hr5
  have hr6 := h 1 3
  rw [globalLinear5_row_6] at hr6
  have hr8 := h 1 5
  rw [globalLinear5_row_8] at hr8
  have hr12 := h 1 9
  rw [globalLinear5_row_12] at hr12
  have hr14 := h 4 0
  rw [globalLinear5_row_14] at hr14
  have hr15 := h 4 1
  rw [globalLinear5_row_15] at hr15
  have hr17 := h 4 3
  rw [globalLinear5_row_17] at hr17
  have he : ((-10 : ℂ)*z^1) * (((1 : ℂ))*m 11 + ((1 : ℂ))*m 12 + ((1 : ℂ) + (-2 : ℂ)*z^1)*m 14 + ((-1 : ℂ))*m 15) = 0 := by
    linear_combination
      ((-1 : ℂ)) * hr0 +
      ((-20 : ℂ)*z^1) * hr3 +
      ((5 : ℂ)) * hr4 +
      ((-5 : ℂ)) * hr5 +
      ((10 : ℂ)) * hr6 +
      ((15 : ℂ)) * hr8 +
      ((-5 : ℂ)) * hr12 +
      ((30 : ℂ)*z^1) * hr14 +
      ((-15 : ℂ)) * hr15 +
      ((-15 : ℂ)) * hr17 +
      ((-10 : ℂ)*z^1 + (-10 : ℂ)*z^2) * ha0 +
      ((5 : ℂ)*z^2) * ha1 +
      ((-10 : ℂ)*z^3) * ha2 +
      ((10 : ℂ)*z^1) * ha3
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert5_post_0 (z : ℂ) (hz : z ≠ 0) (m : Fin 16 → ℂ)
    (h : ∀ i k : Fin 11, globalLinear5 z m i k = 0)
    (ha0 : ((1 : ℂ))*m 9 + ((-1 : ℂ)*z^1)*m 14 = 0)
    (ha1 : ((1 : ℂ))*m 10 + ((-1 : ℂ))*m 14 = 0)
    (_ha2 : ((1 : ℂ))*m 11 + ((1 : ℂ))*m 12 + ((1 : ℂ) + (-2 : ℂ)*z^1)*m 14 + ((-1 : ℂ))*m 15 = 0) :
    ((1 : ℂ))*m 0 + ((1 : ℂ))*m 12 + ((1 : ℂ) + (-1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 14 + ((-1 : ℂ))*m 15 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear5_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear5_row_1] at hr1
  have hr2 := h 0 4
  rw [globalLinear5_row_2] at hr2
  have hr3 := h 1 0
  rw [globalLinear5_row_3] at hr3
  have hr4 := h 1 1
  rw [globalLinear5_row_4] at hr4
  have hr5 := h 1 2
  rw [globalLinear5_row_5] at hr5
  have hr6 := h 1 3
  rw [globalLinear5_row_6] at hr6
  have hr7 := h 1 4
  rw [globalLinear5_row_7] at hr7
  have hr8 := h 1 5
  rw [globalLinear5_row_8] at hr8
  have hr9 := h 1 6
  rw [globalLinear5_row_9] at hr9
  have hr12 := h 1 9
  rw [globalLinear5_row_12] at hr12
  have hr13 := h 1 10
  rw [globalLinear5_row_13] at hr13
  have hr14 := h 4 0
  rw [globalLinear5_row_14] at hr14
  have hr15 := h 4 1
  rw [globalLinear5_row_15] at hr15
  have hr17 := h 4 3
  rw [globalLinear5_row_17] at hr17
  have he : ((20 : ℂ)*z^2) * (((1 : ℂ))*m 0 + ((1 : ℂ))*m 12 + ((1 : ℂ) + (-1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 14 + ((-1 : ℂ))*m 15) = 0 := by
    linear_combination
      ((-3 : ℂ) + (8 : ℂ)*z^1 + (12 : ℂ)*z^2) * hr0 +
      ((-10 : ℂ) + (-60 : ℂ)*z^1) * hr1 +
      ((60 : ℂ)) * hr2 +
      ((-20 : ℂ)*z^1 + (-20 : ℂ)*z^2) * hr3 +
      ((25 : ℂ) + (60 : ℂ)*z^1) * hr4 +
      ((-15 : ℂ)) * hr5 +
      ((-20 : ℂ)) * hr6 +
      ((-10 : ℂ)) * hr7 +
      ((15 : ℂ)) * hr8 +
      ((-30 : ℂ)) * hr9 +
      ((-15 : ℂ) + (10 : ℂ)*z^1) * hr12 +
      ((-20 : ℂ)) * hr13 +
      ((10 : ℂ)*z^1) * hr14 +
      ((-15 : ℂ)) * hr15 +
      ((5 : ℂ)) * hr17 +
      ((-10 : ℂ)*z^1 + (-10 : ℂ)*z^2 + (20 : ℂ)*z^3) * ha0 +
      ((15 : ℂ)*z^2) * ha1
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert5_post_1 (z : ℂ) (hz : z ≠ 0) (m : Fin 16 → ℂ)
    (h : ∀ i k : Fin 11, globalLinear5 z m i k = 0)
    (ha0 : ((1 : ℂ))*m 9 + ((-1 : ℂ)*z^1)*m 14 = 0)
    (ha1 : ((1 : ℂ))*m 10 + ((-1 : ℂ))*m 14 = 0)
    (_ha2 : ((1 : ℂ))*m 11 + ((1 : ℂ))*m 12 + ((1 : ℂ) + (-2 : ℂ)*z^1)*m 14 + ((-1 : ℂ))*m 15 = 0) :
    ((1 : ℂ))*m 1 + ((-1 : ℂ)*z^2)*m 14 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear5_row_0] at hr0
  have hr4 := h 1 1
  rw [globalLinear5_row_4] at hr4
  have hr5 := h 1 2
  rw [globalLinear5_row_5] at hr5
  have hr6 := h 1 3
  rw [globalLinear5_row_6] at hr6
  have hr8 := h 1 5
  rw [globalLinear5_row_8] at hr8
  have hr12 := h 1 9
  rw [globalLinear5_row_12] at hr12
  have hr15 := h 4 1
  rw [globalLinear5_row_15] at hr15
  have hr17 := h 4 3
  rw [globalLinear5_row_17] at hr17
  have he : ((10 : ℂ)*z^1) * (((1 : ℂ))*m 1 + ((-1 : ℂ)*z^2)*m 14) = 0 := by
    linear_combination
      ((1 : ℂ)) * hr0 +
      ((-5 : ℂ)) * hr4 +
      ((5 : ℂ)) * hr5 +
      ((10 : ℂ)) * hr6 +
      ((-5 : ℂ)) * hr8 +
      ((5 : ℂ)) * hr12 +
      ((5 : ℂ)) * hr15 +
      ((-5 : ℂ)) * hr17 +
      ((10 : ℂ)*z^2) * ha0 +
      ((-5 : ℂ)*z^2) * ha1
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert5_post_2 (z : ℂ) (hz : z ≠ 0) (m : Fin 16 → ℂ)
    (h : ∀ i k : Fin 11, globalLinear5 z m i k = 0)
    (ha0 : ((1 : ℂ))*m 9 + ((-1 : ℂ)*z^1)*m 14 = 0)
    (ha1 : ((1 : ℂ))*m 10 + ((-1 : ℂ))*m 14 = 0)
    (ha2 : ((1 : ℂ))*m 11 + ((1 : ℂ))*m 12 + ((1 : ℂ) + (-2 : ℂ)*z^1)*m 14 + ((-1 : ℂ))*m 15 = 0) :
    ((1 : ℂ))*m 2 + ((-1 : ℂ))*m 12 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 14 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear5_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear5_row_1] at hr1
  have hr3 := h 1 0
  rw [globalLinear5_row_3] at hr3
  have hr4 := h 1 1
  rw [globalLinear5_row_4] at hr4
  have hr5 := h 1 2
  rw [globalLinear5_row_5] at hr5
  have hr6 := h 1 3
  rw [globalLinear5_row_6] at hr6
  have hr7 := h 1 4
  rw [globalLinear5_row_7] at hr7
  have hr8 := h 1 5
  rw [globalLinear5_row_8] at hr8
  have hr9 := h 1 6
  rw [globalLinear5_row_9] at hr9
  have hr12 := h 1 9
  rw [globalLinear5_row_12] at hr12
  have hr13 := h 1 10
  rw [globalLinear5_row_13] at hr13
  have hr14 := h 4 0
  rw [globalLinear5_row_14] at hr14
  have hr15 := h 4 1
  rw [globalLinear5_row_15] at hr15
  have hr17 := h 4 3
  rw [globalLinear5_row_17] at hr17
  have he : ((-20 : ℂ)*z^2) * (((1 : ℂ))*m 2 + ((-1 : ℂ))*m 12 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 14) = 0 := by
    linear_combination
      ((1 : ℂ) + (-8 : ℂ)*z^1) * hr0 +
      ((10 : ℂ)) * hr1 +
      ((60 : ℂ)*z^1) * hr3 +
      ((-15 : ℂ)) * hr4 +
      ((5 : ℂ)) * hr5 +
      ((-40 : ℂ)) * hr6 +
      ((10 : ℂ)) * hr7 +
      ((-25 : ℂ)) * hr8 +
      ((-10 : ℂ)) * hr9 +
      ((25 : ℂ) + (-10 : ℂ)*z^1) * hr12 +
      ((-20 : ℂ)) * hr13 +
      ((-70 : ℂ)*z^1) * hr14 +
      ((25 : ℂ)) * hr15 +
      ((45 : ℂ)) * hr17 +
      ((30 : ℂ)*z^1 + (30 : ℂ)*z^2 + (-20 : ℂ)*z^3) * ha0 +
      ((-5 : ℂ)*z^2) * ha1 +
      ((-20 : ℂ)*z^1) * ha2
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert5_post_3 (z : ℂ) (hz : z ≠ 0) (m : Fin 16 → ℂ)
    (h : ∀ i k : Fin 11, globalLinear5 z m i k = 0)
    (ha0 : ((1 : ℂ))*m 9 + ((-1 : ℂ)*z^1)*m 14 = 0)
    (ha1 : ((1 : ℂ))*m 10 + ((-1 : ℂ))*m 14 = 0)
    (_ha2 : ((1 : ℂ))*m 11 + ((1 : ℂ))*m 12 + ((1 : ℂ) + (-2 : ℂ)*z^1)*m 14 + ((-1 : ℂ))*m 15 = 0) :
    ((1 : ℂ))*m 3 + ((-1 : ℂ)*z^2)*m 14 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear5_row_0] at hr0
  have hr4 := h 1 1
  rw [globalLinear5_row_4] at hr4
  have hr5 := h 1 2
  rw [globalLinear5_row_5] at hr5
  have hr8 := h 1 5
  rw [globalLinear5_row_8] at hr8
  have hr12 := h 1 9
  rw [globalLinear5_row_12] at hr12
  have hr15 := h 4 1
  rw [globalLinear5_row_15] at hr15
  have hr17 := h 4 3
  rw [globalLinear5_row_17] at hr17
  have he : ((10 : ℂ)*z^1) * (((1 : ℂ))*m 3 + ((-1 : ℂ)*z^2)*m 14) = 0 := by
    linear_combination
      ((1 : ℂ)) * hr0 +
      ((-5 : ℂ)) * hr4 +
      ((5 : ℂ)) * hr5 +
      ((5 : ℂ)) * hr8 +
      ((5 : ℂ)) * hr12 +
      ((-5 : ℂ)) * hr15 +
      ((5 : ℂ)) * hr17 +
      ((10 : ℂ)*z^2) * ha0 +
      ((-5 : ℂ)*z^2) * ha1
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert5_post_4 (z : ℂ) (hz : z ≠ 0) (m : Fin 16 → ℂ)
    (h : ∀ i k : Fin 11, globalLinear5 z m i k = 0)
    (ha0 : ((1 : ℂ))*m 9 + ((-1 : ℂ)*z^1)*m 14 = 0)
    (ha1 : ((1 : ℂ))*m 10 + ((-1 : ℂ))*m 14 = 0)
    (_ha2 : ((1 : ℂ))*m 11 + ((1 : ℂ))*m 12 + ((1 : ℂ) + (-2 : ℂ)*z^1)*m 14 + ((-1 : ℂ))*m 15 = 0) :
    ((1 : ℂ))*m 4 + ((-1 : ℂ)*z^1)*m 14 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear5_row_0] at hr0
  have hr4 := h 1 1
  rw [globalLinear5_row_4] at hr4
  have hr5 := h 1 2
  rw [globalLinear5_row_5] at hr5
  have hr8 := h 1 5
  rw [globalLinear5_row_8] at hr8
  have hr12 := h 1 9
  rw [globalLinear5_row_12] at hr12
  have hr15 := h 4 1
  rw [globalLinear5_row_15] at hr15
  have hr17 := h 4 3
  rw [globalLinear5_row_17] at hr17
  have he : ((10 : ℂ)*z^2) * (((1 : ℂ))*m 4 + ((-1 : ℂ)*z^1)*m 14) = 0 := by
    linear_combination
      ((1 : ℂ)) * hr0 +
      ((5 : ℂ)) * hr4 +
      ((5 : ℂ)) * hr5 +
      ((-5 : ℂ)) * hr8 +
      ((5 : ℂ)) * hr12 +
      ((5 : ℂ)) * hr15 +
      ((-5 : ℂ)) * hr17 +
      ((10 : ℂ)*z^2) * ha0 +
      ((-5 : ℂ)*z^2) * ha1
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert5_post_5 (z : ℂ) (hz : z ≠ 0) (m : Fin 16 → ℂ)
    (h : ∀ i k : Fin 11, globalLinear5 z m i k = 0)
    (ha0 : ((1 : ℂ))*m 9 + ((-1 : ℂ)*z^1)*m 14 = 0)
    (ha1 : ((1 : ℂ))*m 10 + ((-1 : ℂ))*m 14 = 0)
    (_ha2 : ((1 : ℂ))*m 11 + ((1 : ℂ))*m 12 + ((1 : ℂ) + (-2 : ℂ)*z^1)*m 14 + ((-1 : ℂ))*m 15 = 0) :
    ((1 : ℂ))*m 5 + ((-1 : ℂ)*z^1)*m 14 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear5_row_0] at hr0
  have hr4 := h 1 1
  rw [globalLinear5_row_4] at hr4
  have hr5 := h 1 2
  rw [globalLinear5_row_5] at hr5
  have hr8 := h 1 5
  rw [globalLinear5_row_8] at hr8
  have hr12 := h 1 9
  rw [globalLinear5_row_12] at hr12
  have hr15 := h 4 1
  rw [globalLinear5_row_15] at hr15
  have hr17 := h 4 3
  rw [globalLinear5_row_17] at hr17
  have he : ((-10 : ℂ)*z^2) * (((1 : ℂ))*m 5 + ((-1 : ℂ)*z^1)*m 14) = 0 := by
    linear_combination
      ((-1 : ℂ)) * hr0 +
      ((-5 : ℂ)) * hr4 +
      ((-5 : ℂ)) * hr5 +
      ((5 : ℂ)) * hr8 +
      ((-5 : ℂ)) * hr12 +
      ((5 : ℂ)) * hr15 +
      ((-5 : ℂ)) * hr17 +
      ((-10 : ℂ)*z^2) * ha0 +
      ((5 : ℂ)*z^2) * ha1
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert5_post_6 (z : ℂ) (hz : z ≠ 0) (m : Fin 16 → ℂ)
    (h : ∀ i k : Fin 11, globalLinear5 z m i k = 0)
    (ha0 : ((1 : ℂ))*m 9 + ((-1 : ℂ)*z^1)*m 14 = 0)
    (ha1 : ((1 : ℂ))*m 10 + ((-1 : ℂ))*m 14 = 0)
    (ha2 : ((1 : ℂ))*m 11 + ((1 : ℂ))*m 12 + ((1 : ℂ) + (-2 : ℂ)*z^1)*m 14 + ((-1 : ℂ))*m 15 = 0) :
    ((1 : ℂ))*m 6 + ((-1 : ℂ)*z^2)*m 14 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear5_row_0] at hr0
  have hr3 := h 1 0
  rw [globalLinear5_row_3] at hr3
  have hr4 := h 1 1
  rw [globalLinear5_row_4] at hr4
  have hr5 := h 1 2
  rw [globalLinear5_row_5] at hr5
  have hr6 := h 1 3
  rw [globalLinear5_row_6] at hr6
  have hr8 := h 1 5
  rw [globalLinear5_row_8] at hr8
  have hr12 := h 1 9
  rw [globalLinear5_row_12] at hr12
  have hr14 := h 4 0
  rw [globalLinear5_row_14] at hr14
  have hr15 := h 4 1
  rw [globalLinear5_row_15] at hr15
  have hr17 := h 4 3
  rw [globalLinear5_row_17] at hr17
  have he : ((-10 : ℂ)*z^1) * (((1 : ℂ))*m 6 + ((-1 : ℂ)*z^2)*m 14) = 0 := by
    linear_combination
      ((-1 : ℂ)) * hr0 +
      ((-20 : ℂ)*z^1) * hr3 +
      ((5 : ℂ)) * hr4 +
      ((-5 : ℂ)) * hr5 +
      ((10 : ℂ)) * hr6 +
      ((15 : ℂ)) * hr8 +
      ((-5 : ℂ)) * hr12 +
      ((30 : ℂ)*z^1) * hr14 +
      ((-15 : ℂ)) * hr15 +
      ((-15 : ℂ)) * hr17 +
      ((-10 : ℂ)*z^1 + (-10 : ℂ)*z^2) * ha0 +
      ((5 : ℂ)*z^2) * ha1 +
      ((10 : ℂ)*z^1) * ha2
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert5_post_7 (z : ℂ) (hz : z ≠ 0) (m : Fin 16 → ℂ)
    (h : ∀ i k : Fin 11, globalLinear5 z m i k = 0)
    (_ha0 : ((1 : ℂ))*m 9 + ((-1 : ℂ)*z^1)*m 14 = 0)
    (ha1 : ((1 : ℂ))*m 10 + ((-1 : ℂ))*m 14 = 0)
    (_ha2 : ((1 : ℂ))*m 11 + ((1 : ℂ))*m 12 + ((1 : ℂ) + (-2 : ℂ)*z^1)*m 14 + ((-1 : ℂ))*m 15 = 0) :
    ((1 : ℂ))*m 7 + ((-1 : ℂ)*z^2)*m 14 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear5_row_0] at hr0
  have hr4 := h 1 1
  rw [globalLinear5_row_4] at hr4
  have hr5 := h 1 2
  rw [globalLinear5_row_5] at hr5
  have hr6 := h 1 3
  rw [globalLinear5_row_6] at hr6
  have he : ((-5 : ℂ)*z^0) * (((1 : ℂ))*m 7 + ((-1 : ℂ)*z^2)*m 14) = 0 := by
    linear_combination
      ((1 : ℂ)) * hr0 +
      ((-5 : ℂ)) * hr4 +
      ((5 : ℂ)) * hr5 +
      ((5 : ℂ)) * hr6 +
      ((-5 : ℂ)*z^2) * ha1
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert5_post_8 (z : ℂ) (hz : z ≠ 0) (m : Fin 16 → ℂ)
    (h : ∀ i k : Fin 11, globalLinear5 z m i k = 0)
    (_ha0 : ((1 : ℂ))*m 9 + ((-1 : ℂ)*z^1)*m 14 = 0)
    (ha1 : ((1 : ℂ))*m 10 + ((-1 : ℂ))*m 14 = 0)
    (ha2 : ((1 : ℂ))*m 11 + ((1 : ℂ))*m 12 + ((1 : ℂ) + (-2 : ℂ)*z^1)*m 14 + ((-1 : ℂ))*m 15 = 0) :
    ((1 : ℂ))*m 8 + ((-1 : ℂ)*z^1)*m 14 = 0 := by
  have hr3 := h 1 0
  rw [globalLinear5_row_3] at hr3
  have hr5 := h 1 2
  rw [globalLinear5_row_5] at hr5
  have hr6 := h 1 3
  rw [globalLinear5_row_6] at hr6
  have hr14 := h 4 0
  rw [globalLinear5_row_14] at hr14
  have hr15 := h 4 1
  rw [globalLinear5_row_15] at hr15
  have hr17 := h 4 3
  rw [globalLinear5_row_17] at hr17
  have hr19 := h 4 5
  rw [globalLinear5_row_19] at hr19
  have hr22 := h 4 8
  rw [globalLinear5_row_22] at hr22
  have he : ((1 : ℂ)*z^1) * (((1 : ℂ))*m 8 + ((-1 : ℂ)*z^1)*m 14) = 0 := by
    linear_combination
      ((-2 : ℂ)*z^1) * hr3 +
      ((2 : ℂ)) * hr5 +
      ((2 : ℂ)) * hr6 +
      ((3 : ℂ)*z^1) * hr14 +
      ((-1 : ℂ)) * hr15 +
      ((-1 : ℂ)) * hr17 +
      ((-1 : ℂ)) * hr19 +
      ((-1 : ℂ)) * hr22 +
      ((-1 : ℂ)*z^1) * ha1 +
      ((1 : ℂ)*z^1) * ha2
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert5_post_9 (z : ℂ) (hz : z ≠ 0) (m : Fin 16 → ℂ)
    (_h : ∀ i k : Fin 11, globalLinear5 z m i k = 0)
    (ha0 : ((1 : ℂ))*m 9 + ((-1 : ℂ)*z^1)*m 14 = 0)
    (_ha1 : ((1 : ℂ))*m 10 + ((-1 : ℂ))*m 14 = 0)
    (_ha2 : ((1 : ℂ))*m 11 + ((1 : ℂ))*m 12 + ((1 : ℂ) + (-2 : ℂ)*z^1)*m 14 + ((-1 : ℂ))*m 15 = 0) :
    ((1 : ℂ))*m 9 + ((-1 : ℂ)*z^1)*m 14 = 0 := by
  have he : ((-1 : ℂ)*z^0) * (((1 : ℂ))*m 9 + ((-1 : ℂ)*z^1)*m 14) = 0 := by
    linear_combination
      ((-1 : ℂ)) * ha0
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert5_post_10 (z : ℂ) (hz : z ≠ 0) (m : Fin 16 → ℂ)
    (_h : ∀ i k : Fin 11, globalLinear5 z m i k = 0)
    (_ha0 : ((1 : ℂ))*m 9 + ((-1 : ℂ)*z^1)*m 14 = 0)
    (ha1 : ((1 : ℂ))*m 10 + ((-1 : ℂ))*m 14 = 0)
    (_ha2 : ((1 : ℂ))*m 11 + ((1 : ℂ))*m 12 + ((1 : ℂ) + (-2 : ℂ)*z^1)*m 14 + ((-1 : ℂ))*m 15 = 0) :
    ((1 : ℂ))*m 10 + ((-1 : ℂ))*m 14 = 0 := by
  have he : ((1 : ℂ)*z^0) * (((1 : ℂ))*m 10 + ((-1 : ℂ))*m 14) = 0 := by
    linear_combination
      ((1 : ℂ)) * ha1
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert5_post_11 (z : ℂ) (hz : z ≠ 0) (m : Fin 16 → ℂ)
    (_h : ∀ i k : Fin 11, globalLinear5 z m i k = 0)
    (_ha0 : ((1 : ℂ))*m 9 + ((-1 : ℂ)*z^1)*m 14 = 0)
    (_ha1 : ((1 : ℂ))*m 10 + ((-1 : ℂ))*m 14 = 0)
    (ha2 : ((1 : ℂ))*m 11 + ((1 : ℂ))*m 12 + ((1 : ℂ) + (-2 : ℂ)*z^1)*m 14 + ((-1 : ℂ))*m 15 = 0) :
    ((1 : ℂ))*m 11 + ((1 : ℂ))*m 12 + ((1 : ℂ) + (-2 : ℂ)*z^1)*m 14 + ((-1 : ℂ))*m 15 = 0 := by
  have he : ((1 : ℂ)*z^0) * (((1 : ℂ))*m 11 + ((1 : ℂ))*m 12 + ((1 : ℂ) + (-2 : ℂ)*z^1)*m 14 + ((-1 : ℂ))*m 15) = 0 := by
    linear_combination
      ((1 : ℂ)) * ha2
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert5_post_13 (z : ℂ) (hz : z ≠ 0) (m : Fin 16 → ℂ)
    (h : ∀ i k : Fin 11, globalLinear5 z m i k = 0)
    (_ha0 : ((1 : ℂ))*m 9 + ((-1 : ℂ)*z^1)*m 14 = 0)
    (_ha1 : ((1 : ℂ))*m 10 + ((-1 : ℂ))*m 14 = 0)
    (_ha2 : ((1 : ℂ))*m 11 + ((1 : ℂ))*m 12 + ((1 : ℂ) + (-2 : ℂ)*z^1)*m 14 + ((-1 : ℂ))*m 15 = 0) :
    ((1 : ℂ))*m 13 + ((-1 : ℂ)*z^1)*m 14 = 0 := by
  have hr4 := h 1 1
  rw [globalLinear5_row_4] at hr4
  have hr5 := h 1 2
  rw [globalLinear5_row_5] at hr5
  have hr6 := h 1 3
  rw [globalLinear5_row_6] at hr6
  have he : ((1 : ℂ)*z^0) * (((1 : ℂ))*m 13 + ((-1 : ℂ)*z^1)*m 14) = 0 := by
    linear_combination
      ((-1 : ℂ)) * hr4 +
      ((1 : ℂ)) * hr5 +
      ((1 : ℂ)) * hr6
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

noncomputable def globalCandidate5 (z b x u : ℂ) : Fin 16 → ℂ :=
  ![((-1 : ℂ))*b + ((-1 : ℂ) + (1 : ℂ)*z^1 + (1 : ℂ)*z^2)*x + ((1 : ℂ))*u,((1 : ℂ)*z^2)*x,((1 : ℂ))*b + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*x,((1 : ℂ)*z^2)*x,((1 : ℂ)*z^1)*x,((1 : ℂ)*z^1)*x,((1 : ℂ)*z^2)*x,((1 : ℂ)*z^2)*x,((1 : ℂ)*z^1)*x,((1 : ℂ)*z^1)*x,((1 : ℂ))*x,((-1 : ℂ))*b + ((-1 : ℂ) + (2 : ℂ)*z^1)*x + ((1 : ℂ))*u,((1 : ℂ))*b,((1 : ℂ)*z^1)*x,((1 : ℂ))*x,((1 : ℂ))*u]

theorem globalLinear5_normal_form (z : ℂ) (hz : z ≠ 0) (m : Fin 16 → ℂ)
    (h : ∀ i k : Fin 11, globalLinear5 z m i k = 0)
    (ha0 : ((1 : ℂ))*m 9 + ((-1 : ℂ)*z^1)*m 14 = 0)
    (ha1 : ((1 : ℂ))*m 10 + ((-1 : ℂ))*m 14 = 0)
    (ha2 : ((1 : ℂ))*m 11 + ((1 : ℂ))*m 12 + ((1 : ℂ) + (-2 : ℂ)*z^1)*m 14 + ((-1 : ℂ))*m 15 = 0) :
    m = globalCandidate5 z (m 12) (m 14) (m 15) := by
  have he0 := cert5_post_0 z hz m h ha0 ha1 ha2
  have hm0 : m 0 = ((-1 : ℂ))*m 12 + ((-1 : ℂ) + (1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 14 + ((1 : ℂ))*m 15 := by linear_combination he0
  have he1 := cert5_post_1 z hz m h ha0 ha1 ha2
  have hm1 : m 1 = ((1 : ℂ)*z^2)*m 14 := by linear_combination he1
  have he2 := cert5_post_2 z hz m h ha0 ha1 ha2
  have hm2 : m 2 = ((1 : ℂ))*m 12 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 14 := by linear_combination he2
  have he3 := cert5_post_3 z hz m h ha0 ha1 ha2
  have hm3 : m 3 = ((1 : ℂ)*z^2)*m 14 := by linear_combination he3
  have he4 := cert5_post_4 z hz m h ha0 ha1 ha2
  have hm4 : m 4 = ((1 : ℂ)*z^1)*m 14 := by linear_combination he4
  have he5 := cert5_post_5 z hz m h ha0 ha1 ha2
  have hm5 : m 5 = ((1 : ℂ)*z^1)*m 14 := by linear_combination he5
  have he6 := cert5_post_6 z hz m h ha0 ha1 ha2
  have hm6 : m 6 = ((1 : ℂ)*z^2)*m 14 := by linear_combination he6
  have he7 := cert5_post_7 z hz m h ha0 ha1 ha2
  have hm7 : m 7 = ((1 : ℂ)*z^2)*m 14 := by linear_combination he7
  have he8 := cert5_post_8 z hz m h ha0 ha1 ha2
  have hm8 : m 8 = ((1 : ℂ)*z^1)*m 14 := by linear_combination he8
  have he9 := cert5_post_9 z hz m h ha0 ha1 ha2
  have hm9 : m 9 = ((1 : ℂ)*z^1)*m 14 := by linear_combination he9
  have he10 := cert5_post_10 z hz m h ha0 ha1 ha2
  have hm10 : m 10 = ((1 : ℂ))*m 14 := by linear_combination he10
  have he11 := cert5_post_11 z hz m h ha0 ha1 ha2
  have hm11 : m 11 = ((-1 : ℂ))*m 12 + ((-1 : ℂ) + (2 : ℂ)*z^1)*m 14 + ((1 : ℂ))*m 15 := by linear_combination he11
  have he13 := cert5_post_13 z hz m h ha0 ha1 ha2
  have hm13 : m 13 = ((1 : ℂ)*z^1)*m 14 := by linear_combination he13
  funext i
  fin_cases i <;> simp [globalCandidate5,hm0,hm1,hm2,hm3,hm4,hm5,hm6,hm7,hm8,hm9,hm10,hm11,hm13]

def globalProfile6 : Fin 28 → Fin 7 → ℕ := ![![0,0,0,0,3,0,3],![0,0,0,1,2,1,2],![0,0,0,2,1,2,1],![0,0,0,3,0,3,0],![0,0,2,2,0,0,2],![0,1,1,0,2,0,2],![0,1,1,1,1,1,1],![0,1,1,2,0,2,0],![0,2,0,0,2,2,0],![0,2,2,0,1,0,1],![0,2,2,1,0,1,0],![0,3,3,0,0,0,0],![1,0,1,1,1,0,2],![1,0,1,2,0,1,1],![1,1,0,0,2,1,1],![1,1,0,1,1,2,0],![1,1,2,1,0,0,1],![1,2,1,0,1,1,0],![2,0,0,1,1,1,1],![2,0,0,2,0,2,0],![2,1,1,0,1,0,1],![2,1,1,1,0,1,0],![2,2,2,0,0,0,0],![3,0,1,1,0,0,1],![3,1,0,0,1,1,0],![4,0,0,1,0,1,0],![4,1,1,0,0,0,0],![6,0,0,0,0,0,0]]

def globalIndex6 : Fin 18 → Fin 18 → Fin 28 := ![![27,25,25,25,19,25,19,19,25,19,19,19,3,25,19,19,19,3],![26,0,24,21,0,21,0,15,21,0,15,7,0,23,18,13,13,2],![26,23,0,24,18,21,13,0,21,13,0,15,2,21,0,15,7,0],![26,21,23,0,0,24,15,18,21,7,13,0,0,21,13,0,15,2],![22,0,20,0,0,17,0,14,10,0,6,0,0,16,12,0,6,1],![26,21,21,23,13,0,0,0,24,15,15,18,2,21,7,13,0,0],![22,0,17,16,0,0,0,0,17,0,8,6,0,16,6,4,0,0],![22,16,0,20,12,0,0,0,17,6,0,14,1,10,0,6,0,0],![26,21,21,21,7,23,13,13,0,0,0,0,0,24,15,15,18,2],![22,0,17,10,0,16,0,6,0,0,0,0,0,20,14,6,12,1],![22,16,0,17,6,16,4,0,0,0,0,0,0,17,0,8,6,0],![22,10,16,0,0,20,6,12,0,0,0,0,0,17,6,0,14,1],![11,0,9,0,0,9,0,5,0,0,0,0,0,9,5,0,5,0],![26,24,21,21,15,21,15,7,23,18,13,13,2,0,0,0,0,0],![22,20,0,17,14,10,6,0,16,12,0,6,1,0,0,0,0,0],![22,17,16,0,0,17,8,6,16,6,4,0,0,0,0,0,0,0],![22,17,10,16,6,0,0,0,20,14,6,12,1,0,0,0,0,0],![11,9,0,9,5,0,0,0,9,5,0,5,0,0,0,0,0,0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem globalIndex6_profile : ∀ (i j : Fin 18) (c : Fin 7),
    binaryRankOK 6 i.val j.val = true →
      globalProfile6 (globalIndex6 i j) c = binaryRankStrip 6 i.val j.val c.val := by decide

noncomputable def globalMono6 (W : BinaryWeights ℂ) (p : Fin 28) : ℂ :=
  ∏ c : Fin 7, W c ^ globalProfile6 p c

noncomputable def globalEntry6 (m : Fin 28 → ℂ) (i j : Fin 18) : ℂ :=
  if binaryRankOK 6 i.val j.val then m (globalIndex6 i j) else 0

theorem globalEntry6_actual (W : BinaryWeights ℂ) (i j : Fin 18) :
    transfer W (rankActualRow6 i) (rankActualRow6 j) = globalEntry6 (globalMono6 W) i j := by
  by_cases hc : compatible (rankActualRow6 i) (rankActualRow6 j)
  · have ho := (rankRow6_compatible i j).mp hc
    rw [transfer_grouped W _ _ hc]
    simp only [globalEntry6,ho,if_true,globalMono6]
    apply Finset.prod_congr rfl
    intro c _
    rw [rankRow6_faceCount,globalIndex6_profile i j c ho]
  · have ho : binaryRankOK 6 i.val j.val ≠ true := fun h => hc ((rankRow6_compatible i j).mpr h)
    rw [transfer_incompatible_zero W _ _ hc]
    simp [globalEntry6,ho]

noncomputable def globalLinear6 (z : ℂ) (m : Fin 28 → ℂ) (i k : Fin 18) : ℂ :=
  ∑ j : Fin 18, if binaryRankOK 6 i.val j.val = true ∧ binaryRankOK 6 j.val k.val = true then
    z^(binaryRankCount 6 j.val) * m (globalIndex6 j k) -
      z^(binaryRankCount 6 k.val) * m (globalIndex6 i j)
    else 0

theorem globalLinear6_of_commute (z : ℂ) (W : BinaryWeights ℂ)
    (h : commute (n:=5) (pureFace z 1 1 1) W) (i k : Fin 18) :
    globalLinear6 z (globalMono6 W) i k = 0 := by
  classical
  have he := congrFun (congrFun h (rankRowEquiv6 i)) (rankRowEquiv6 k)
  simp only [Matrix.mul_apply] at he
  rw [← Equiv.sum_comp rankRowEquiv6 (fun j : Row 5 =>
    transfer (pureFace z 1 1 1) (rankRowEquiv6 i) j * transfer W j (rankRowEquiv6 k)),
    ← Equiv.sum_comp rankRowEquiv6 (fun j : Row 5 =>
      transfer W (rankRowEquiv6 i) j * transfer (pureFace z 1 1 1) j (rankRowEquiv6 k))] at he
  change (∑ j : Fin 18, transfer (pureFace z 1 1 1) (rankActualRow6 i) (rankActualRow6 j) *
      transfer W (rankActualRow6 j) (rankActualRow6 k)) =
    (∑ j : Fin 18, transfer W (rankActualRow6 i) (rankActualRow6 j) *
      transfer (pureFace z 1 1 1) (rankActualRow6 j) (rankActualRow6 k)) at he
  unfold globalLinear6
  rw [← sub_eq_zero] at he
  rw [← Finset.sum_sub_distrib] at he
  convert he using 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [pure_transfer_entry,mul_one,one_pow,one_mul,rankRow6_compatible,rankRow6_count,
    globalEntry6_actual W,globalEntry6]
  by_cases hi : binaryRankOK 6 i.val j.val = true <;>
    by_cases hj : binaryRankOK 6 j.val k.val = true <;> simp [hi,hj]
  all_goals ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_0 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 0 0 = ((-2 : ℂ))*m 3 + ((2 : ℂ)*z^3)*m 11 + ((-9 : ℂ))*m 19 + ((9 : ℂ)*z^2)*m 22 + ((-6 : ℂ))*m 25 + ((6 : ℂ)*z^1)*m 26 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 27 - z^0 * m 27) + ((z^1 * m 26 - z^0 * m 25) + ((z^1 * m 26 - z^0 * m 25) + ((z^1 * m 26 - z^0 * m 25) + ((z^2 * m 22 - z^0 * m 19) + ((z^1 * m 26 - z^0 * m 25) + ((z^2 * m 22 - z^0 * m 19) + ((z^2 * m 22 - z^0 * m 19) + ((z^1 * m 26 - z^0 * m 25) + ((z^2 * m 22 - z^0 * m 19) + ((z^2 * m 22 - z^0 * m 19) + ((z^2 * m 22 - z^0 * m 19) + ((z^3 * m 11 - z^0 * m 3) + ((z^1 * m 26 - z^0 * m 25) + ((z^2 * m 22 - z^0 * m 19) + ((z^2 * m 22 - z^0 * m 19) + ((z^2 * m 22 - z^0 * m 19) + ((z^3 * m 11 - z^0 * m 3) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_1 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 0 1 = ((-1 : ℂ)*z^1)*m 3 + ((1 : ℂ)*z^3)*m 9 + ((1 : ℂ)*z^2)*m 10 + ((2 : ℂ)*z^2)*m 16 + ((2 : ℂ)*z^2)*m 17 + ((-6 : ℂ)*z^1)*m 19 + ((1 : ℂ)*z^2)*m 20 + ((3 : ℂ)*z^1)*m 21 + ((1 : ℂ)*z^1)*m 23 + ((1 : ℂ)*z^1)*m 24 + ((1 : ℂ) + (-5 : ℂ)*z^1)*m 25 + ((-1 : ℂ)*z^1)*m 27 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 25 - z^1 * m 27) + ((0 : ℂ) + ((z^1 * m 23 - z^1 * m 25) + ((z^1 * m 21 - z^1 * m 25) + ((0 : ℂ) + ((z^1 * m 21 - z^1 * m 25) + ((0 : ℂ) + ((z^2 * m 16 - z^1 * m 19) + ((z^1 * m 21 - z^1 * m 25) + ((0 : ℂ) + ((z^2 * m 16 - z^1 * m 19) + ((z^2 * m 10 - z^1 * m 19) + ((0 : ℂ) + ((z^1 * m 24 - z^1 * m 25) + ((z^2 * m 20 - z^1 * m 19) + ((z^2 * m 17 - z^1 * m 19) + ((z^2 * m 17 - z^1 * m 19) + ((z^3 * m 9 - z^1 * m 3) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_2 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 0 4 = ((-1 : ℂ)*z^2)*m 3 + ((1 : ℂ)*z^3)*m 5 + ((2 : ℂ)*z^2)*m 6 + ((1 : ℂ)*z^1)*m 7 + ((1 : ℂ)*z^2)*m 12 + ((1 : ℂ)*z^1)*m 13 + ((1 : ℂ)*z^2)*m 14 + ((1 : ℂ)*z^1)*m 15 + ((1 : ℂ)*z^1)*m 18 + ((1 : ℂ) + (-4 : ℂ)*z^2)*m 19 + ((-4 : ℂ)*z^2)*m 25 + ((-1 : ℂ)*z^2)*m 27 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 19 - z^2 * m 27) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 25) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^2 * m 25) + ((0 : ℂ) + ((z^2 * m 12 - z^2 * m 19) + ((z^1 * m 7 - z^2 * m 25) + ((0 : ℂ) + ((z^2 * m 6 - z^2 * m 19) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 15 - z^2 * m 25) + ((z^2 * m 14 - z^2 * m 19) + ((0 : ℂ) + ((z^2 * m 6 - z^2 * m 19) + ((z^3 * m 5 - z^2 * m 3) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_3 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 0 6 = ((1 : ℂ)*z^2)*m 4 + ((2 : ℂ)*z^2)*m 6 + ((1 : ℂ)*z^2)*m 8 + ((2 : ℂ)*z^1)*m 13 + ((2 : ℂ)*z^1)*m 15 + ((1 : ℂ) + (-4 : ℂ)*z^2)*m 19 + ((-4 : ℂ)*z^2)*m 25 + ((-1 : ℂ)*z^2)*m 27 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 19 - z^2 * m 27) + ((0 : ℂ) + ((z^1 * m 13 - z^2 * m 25) + ((z^1 * m 15 - z^2 * m 25) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^2 * m 25) + ((0 : ℂ) + ((z^2 * m 4 - z^2 * m 19) + ((z^2 * m 6 - z^2 * m 19) + ((0 : ℂ) + ((z^1 * m 15 - z^2 * m 25) + ((z^2 * m 6 - z^2 * m 19) + ((z^2 * m 8 - z^2 * m 19) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_4 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 0 12 = ((1 : ℂ)*z^3)*m 0 + ((3 : ℂ)*z^2)*m 1 + ((3 : ℂ)*z^1)*m 2 + ((1 : ℂ) + (-1 : ℂ)*z^3)*m 3 + ((-3 : ℂ)*z^3)*m 19 + ((-3 : ℂ)*z^3)*m 25 + ((-1 : ℂ)*z^3)*m 27 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 3 - z^3 * m 27) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 25) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 25) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 19) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 25) + ((z^2 * m 1 - z^3 * m 19) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 19) + ((z^3 * m 0 - z^3 * m 3) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_5 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 1 0 = ((-1 : ℂ))*m 2 + ((-1 : ℂ))*m 7 + ((1 : ℂ)*z^3)*m 11 + ((-2 : ℂ))*m 13 + ((-2 : ℂ))*m 15 + ((-1 : ℂ))*m 18 + ((-3 : ℂ))*m 21 + ((6 : ℂ)*z^2)*m 22 + ((-1 : ℂ))*m 23 + ((-1 : ℂ))*m 24 + ((-1 : ℂ) + (5 : ℂ)*z^1)*m 26 + ((1 : ℂ))*m 27 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 27 - z^0 * m 26) + ((0 : ℂ) + ((z^1 * m 26 - z^0 * m 24) + ((z^1 * m 26 - z^0 * m 21) + ((0 : ℂ) + ((z^1 * m 26 - z^0 * m 21) + ((0 : ℂ) + ((z^2 * m 22 - z^0 * m 15) + ((z^1 * m 26 - z^0 * m 21) + ((0 : ℂ) + ((z^2 * m 22 - z^0 * m 15) + ((z^2 * m 22 - z^0 * m 7) + ((0 : ℂ) + ((z^1 * m 26 - z^0 * m 23) + ((z^2 * m 22 - z^0 * m 18) + ((z^2 * m 22 - z^0 * m 13) + ((z^2 * m 22 - z^0 * m 13) + ((z^3 * m 11 - z^0 * m 2) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_6 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 1 1 = ((-1 : ℂ)*z^1)*m 2 + ((-1 : ℂ)*z^1)*m 7 + ((1 : ℂ)*z^3)*m 9 + ((1 : ℂ)*z^2)*m 10 + ((-2 : ℂ)*z^1)*m 13 + ((-2 : ℂ)*z^1)*m 15 + ((2 : ℂ)*z^2)*m 16 + ((2 : ℂ)*z^2)*m 17 + ((-1 : ℂ)*z^1)*m 18 + ((1 : ℂ)*z^2)*m 20 + ((1 : ℂ))*m 25 + ((-1 : ℂ)*z^1)*m 26 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 25 - z^1 * m 26) + ((0 : ℂ) + ((z^1 * m 23 - z^1 * m 24) + ((z^1 * m 21 - z^1 * m 21) + ((0 : ℂ) + ((z^1 * m 21 - z^1 * m 21) + ((0 : ℂ) + ((z^2 * m 16 - z^1 * m 15) + ((z^1 * m 21 - z^1 * m 21) + ((0 : ℂ) + ((z^2 * m 16 - z^1 * m 15) + ((z^2 * m 10 - z^1 * m 7) + ((0 : ℂ) + ((z^1 * m 24 - z^1 * m 23) + ((z^2 * m 20 - z^1 * m 18) + ((z^2 * m 17 - z^1 * m 13) + ((z^2 * m 17 - z^1 * m 13) + ((z^3 * m 9 - z^1 * m 2) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_7 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 1 2 = ((-1 : ℂ)*z^1)*m 7 + ((1 : ℂ)*z^2)*m 10 + ((-2 : ℂ)*z^1)*m 13 + ((2 : ℂ)*z^2)*m 16 + ((1 : ℂ))*m 25 + ((-1 : ℂ)*z^1)*m 26 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 25 - z^1 * m 26) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 23 - z^1 * m 21) + ((0 : ℂ) + ((z^1 * m 21 - z^1 * m 21) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 21 - z^1 * m 21) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 16 - z^1 * m 7) + ((0 : ℂ) + ((z^1 * m 21 - z^1 * m 23) + ((0 : ℂ) + ((z^2 * m 16 - z^1 * m 13) + ((z^2 * m 10 - z^1 * m 13) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_8 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 1 3 = ((-1 : ℂ)*z^1)*m 2 + ((1 : ℂ)*z^3)*m 9 + ((-1 : ℂ)*z^1)*m 13 + ((-2 : ℂ)*z^1)*m 15 + ((1 : ℂ)*z^2)*m 16 + ((2 : ℂ)*z^2)*m 17 + ((-1 : ℂ)*z^1)*m 18 + ((1 : ℂ)*z^2)*m 20 + ((1 : ℂ))*m 25 + ((-1 : ℂ)*z^1)*m 26 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 25 - z^1 * m 26) + ((0 : ℂ) + ((z^1 * m 24 - z^1 * m 24) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 23 - z^1 * m 21) + ((0 : ℂ) + ((z^2 * m 20 - z^1 * m 15) + ((z^1 * m 21 - z^1 * m 21) + ((0 : ℂ) + ((z^2 * m 17 - z^1 * m 15) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 21 - z^1 * m 23) + ((z^2 * m 17 - z^1 * m 18) + ((0 : ℂ) + ((z^2 * m 16 - z^1 * m 13) + ((z^3 * m 9 - z^1 * m 2) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_9 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 1 4 = ((-1 : ℂ)*z^2)*m 2 + ((1 : ℂ)*z^3)*m 5 + ((2 : ℂ)*z^2)*m 6 + ((1 : ℂ)*z^1)*m 7 + ((1 : ℂ)*z^2)*m 12 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 13 + ((1 : ℂ)*z^2)*m 14 + ((1 : ℂ)*z^1 + (-2 : ℂ)*z^2)*m 15 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 18 + ((1 : ℂ))*m 19 + ((-2 : ℂ)*z^2)*m 21 + ((-1 : ℂ)*z^2)*m 23 + ((-1 : ℂ)*z^2)*m 24 + ((-1 : ℂ)*z^2)*m 26 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 19 - z^2 * m 26) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 24) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^2 * m 21) + ((0 : ℂ) + ((z^2 * m 12 - z^2 * m 15) + ((z^1 * m 7 - z^2 * m 21) + ((0 : ℂ) + ((z^2 * m 6 - z^2 * m 15) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 15 - z^2 * m 23) + ((z^2 * m 14 - z^2 * m 18) + ((0 : ℂ) + ((z^2 * m 6 - z^2 * m 13) + ((z^3 * m 5 - z^2 * m 2) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_10 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 1 5 = ((-1 : ℂ)*z^1)*m 7 + ((1 : ℂ)*z^2)*m 10 + ((-1 : ℂ)*z^1)*m 13 + ((-1 : ℂ)*z^1)*m 15 + ((1 : ℂ)*z^2)*m 16 + ((1 : ℂ)*z^2)*m 17 + ((-1 : ℂ)*z^1)*m 18 + ((1 : ℂ)*z^2)*m 20 + ((1 : ℂ))*m 25 + ((-1 : ℂ)*z^1)*m 26 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 25 - z^1 * m 26) + ((0 : ℂ) + ((z^1 * m 21 - z^1 * m 24) + ((z^1 * m 24 - z^1 * m 21) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 23 - z^1 * m 21) + ((0 : ℂ) + ((z^2 * m 16 - z^1 * m 15) + ((z^2 * m 20 - z^1 * m 7) + ((0 : ℂ) + ((z^1 * m 21 - z^1 * m 23) + ((z^2 * m 10 - z^1 * m 18) + ((z^2 * m 17 - z^1 * m 13) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_11 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 1 6 = ((1 : ℂ)*z^2)*m 4 + ((2 : ℂ)*z^2)*m 6 + ((-1 : ℂ)*z^2)*m 7 + ((1 : ℂ)*z^2)*m 8 + ((2 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 13 + ((2 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 15 + ((-1 : ℂ)*z^2)*m 18 + ((1 : ℂ))*m 19 + ((-2 : ℂ)*z^2)*m 21 + ((-1 : ℂ)*z^2)*m 23 + ((-1 : ℂ)*z^2)*m 24 + ((-1 : ℂ)*z^2)*m 26 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 19 - z^2 * m 26) + ((0 : ℂ) + ((z^1 * m 13 - z^2 * m 24) + ((z^1 * m 15 - z^2 * m 21) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^2 * m 21) + ((0 : ℂ) + ((z^2 * m 4 - z^2 * m 15) + ((z^2 * m 6 - z^2 * m 7) + ((0 : ℂ) + ((z^1 * m 15 - z^2 * m 23) + ((z^2 * m 6 - z^2 * m 18) + ((z^2 * m 8 - z^2 * m 13) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_12 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 1 7 = ((1 : ℂ)*z^2)*m 6 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 7 + ((1 : ℂ)*z^2)*m 12 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 13 + ((1 : ℂ)*z^1)*m 18 + ((1 : ℂ))*m 19 + ((-2 : ℂ)*z^2)*m 21 + ((-1 : ℂ)*z^2)*m 23 + ((-1 : ℂ)*z^2)*m 26 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 19 - z^2 * m 26) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 21) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^2 * m 21) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 12 - z^2 * m 7) + ((0 : ℂ) + ((z^1 * m 7 - z^2 * m 23) + ((0 : ℂ) + ((z^2 * m 6 - z^2 * m 13) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_13 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 1 8 = ((-1 : ℂ)*z^1)*m 2 + ((1 : ℂ)*z^3)*m 9 + ((-2 : ℂ)*z^1)*m 13 + ((-1 : ℂ)*z^1)*m 15 + ((2 : ℂ)*z^2)*m 16 + ((1 : ℂ)*z^2)*m 17 + ((-1 : ℂ)*z^1)*m 18 + ((1 : ℂ)*z^2)*m 20 + ((1 : ℂ))*m 25 + ((-1 : ℂ)*z^1)*m 26 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 25 - z^1 * m 26) + ((0 : ℂ) + ((z^1 * m 21 - z^1 * m 24) + ((z^1 * m 21 - z^1 * m 21) + ((0 : ℂ) + ((z^1 * m 24 - z^1 * m 21) + ((0 : ℂ) + ((z^2 * m 17 - z^1 * m 15) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 23 - z^1 * m 23) + ((z^2 * m 16 - z^1 * m 18) + ((z^2 * m 16 - z^1 * m 13) + ((z^2 * m 20 - z^1 * m 13) + ((z^3 * m 9 - z^1 * m 2) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_14 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 1 9 = ((-1 : ℂ)*z^2)*m 2 + ((1 : ℂ)*z^3)*m 5 + ((2 : ℂ)*z^2)*m 6 + ((1 : ℂ)*z^1)*m 7 + ((1 : ℂ)*z^2)*m 12 + ((1 : ℂ)*z^1 + (-2 : ℂ)*z^2)*m 13 + ((1 : ℂ)*z^2)*m 14 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 15 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 18 + ((1 : ℂ))*m 19 + ((-2 : ℂ)*z^2)*m 21 + ((-1 : ℂ)*z^2)*m 23 + ((-1 : ℂ)*z^2)*m 24 + ((-1 : ℂ)*z^2)*m 26 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 19 - z^2 * m 26) + ((0 : ℂ) + ((z^1 * m 13 - z^2 * m 24) + ((z^1 * m 7 - z^2 * m 21) + ((0 : ℂ) + ((z^1 * m 15 - z^2 * m 21) + ((0 : ℂ) + ((z^2 * m 6 - z^2 * m 15) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 23) + ((z^2 * m 12 - z^2 * m 18) + ((z^2 * m 6 - z^2 * m 13) + ((z^2 * m 14 - z^2 * m 13) + ((z^3 * m 5 - z^2 * m 2) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_15 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 1 10 = ((1 : ℂ)*z^2)*m 4 + ((1 : ℂ)*z^2)*m 6 + ((2 : ℂ)*z^1 + (-2 : ℂ)*z^2)*m 13 + ((1 : ℂ)*z^1)*m 15 + ((1 : ℂ))*m 19 + ((-2 : ℂ)*z^2)*m 21 + ((-1 : ℂ)*z^2)*m 23 + ((-1 : ℂ)*z^2)*m 26 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 19 - z^2 * m 26) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^2 * m 21) + ((0 : ℂ) + ((z^1 * m 15 - z^2 * m 21) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^2 * m 23) + ((0 : ℂ) + ((z^2 * m 4 - z^2 * m 13) + ((z^2 * m 6 - z^2 * m 13) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_16 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 1 11 = ((-1 : ℂ)*z^2)*m 2 + ((1 : ℂ)*z^3)*m 5 + ((1 : ℂ)*z^2)*m 6 + ((1 : ℂ)*z^2)*m 12 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 13 + ((1 : ℂ)*z^2)*m 14 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 15 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 18 + ((1 : ℂ))*m 19 + ((-1 : ℂ)*z^2)*m 21 + ((-1 : ℂ)*z^2)*m 23 + ((-1 : ℂ)*z^2)*m 24 + ((-1 : ℂ)*z^2)*m 26 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 19 - z^2 * m 26) + ((0 : ℂ) + ((z^1 * m 15 - z^2 * m 24) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 21) + ((0 : ℂ) + ((z^2 * m 14 - z^2 * m 15) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^2 * m 23) + ((z^2 * m 6 - z^2 * m 18) + ((0 : ℂ) + ((z^2 * m 12 - z^2 * m 13) + ((z^3 * m 5 - z^2 * m 2) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_17 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 1 12 = ((1 : ℂ)*z^3)*m 0 + ((3 : ℂ)*z^2)*m 1 + ((3 : ℂ)*z^1 + (-1 : ℂ)*z^3)*m 2 + ((1 : ℂ))*m 3 + ((-1 : ℂ)*z^3)*m 13 + ((-1 : ℂ)*z^3)*m 15 + ((-1 : ℂ)*z^3)*m 18 + ((-1 : ℂ)*z^3)*m 21 + ((-1 : ℂ)*z^3)*m 23 + ((-1 : ℂ)*z^3)*m 24 + ((-1 : ℂ)*z^3)*m 26 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 3 - z^3 * m 26) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 24) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 21) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 15) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 23) + ((z^2 * m 1 - z^3 * m 18) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 13) + ((z^3 * m 0 - z^3 * m 2) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_19 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 1 14 = ((1 : ℂ)*z^2)*m 6 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 7 + ((1 : ℂ)*z^1)*m 13 + ((1 : ℂ)*z^1)*m 15 + ((1 : ℂ))*m 19 + ((-3 : ℂ)*z^2)*m 21 + ((-1 : ℂ)*z^2)*m 26 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 19 - z^2 * m 26) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^2 * m 21) + ((0 : ℂ) + ((z^1 * m 7 - z^2 * m 21) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 15 - z^2 * m 21) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 6 - z^2 * m 7) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_20 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 1 15 = ((1 : ℂ)*z^2)*m 6 + ((1 : ℂ)*z^2)*m 8 + ((1 : ℂ)*z^1)*m 13 + ((2 : ℂ)*z^1 + (-2 : ℂ)*z^2)*m 15 + ((1 : ℂ))*m 19 + ((-2 : ℂ)*z^2)*m 21 + ((-1 : ℂ)*z^2)*m 24 + ((-1 : ℂ)*z^2)*m 26 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 19 - z^2 * m 26) + ((0 : ℂ) + ((z^1 * m 15 - z^2 * m 24) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^2 * m 21) + ((0 : ℂ) + ((z^2 * m 6 - z^2 * m 15) + ((z^1 * m 15 - z^2 * m 21) + ((0 : ℂ) + ((z^2 * m 8 - z^2 * m 15) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_21 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 1 16 = ((1 : ℂ)*z^2)*m 6 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 7 + ((1 : ℂ)*z^2)*m 14 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 15 + ((1 : ℂ)*z^1)*m 18 + ((1 : ℂ))*m 19 + ((-2 : ℂ)*z^2)*m 21 + ((-1 : ℂ)*z^2)*m 24 + ((-1 : ℂ)*z^2)*m 26 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 19 - z^2 * m 26) + ((0 : ℂ) + ((z^1 * m 7 - z^2 * m 24) + ((z^1 * m 15 - z^2 * m 21) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 21) + ((0 : ℂ) + ((z^2 * m 6 - z^2 * m 15) + ((z^2 * m 14 - z^2 * m 7) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_22 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 1 17 = ((1 : ℂ)*z^2)*m 1 + ((2 : ℂ)*z^1)*m 2 + ((1 : ℂ))*m 3 + ((-1 : ℂ)*z^3)*m 7 + ((-2 : ℂ)*z^3)*m 21 + ((-1 : ℂ)*z^3)*m 26 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 3 - z^3 * m 26) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 21) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 21) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 7) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_23 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 4 0 = ((-1 : ℂ))*m 1 + ((-2 : ℂ))*m 6 + ((-1 : ℂ))*m 10 + ((1 : ℂ)*z^3)*m 11 + ((-1 : ℂ))*m 12 + ((-1 : ℂ))*m 14 + ((-1 : ℂ))*m 16 + ((-1 : ℂ))*m 17 + ((-1 : ℂ))*m 20 + ((-1 : ℂ) + (4 : ℂ)*z^2)*m 22 + ((4 : ℂ)*z^1)*m 26 + ((1 : ℂ))*m 27 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 27 - z^0 * m 22) + ((0 : ℂ) + ((z^1 * m 26 - z^0 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 26 - z^0 * m 17) + ((0 : ℂ) + ((z^2 * m 22 - z^0 * m 14) + ((z^1 * m 26 - z^0 * m 10) + ((0 : ℂ) + ((z^2 * m 22 - z^0 * m 6) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 26 - z^0 * m 16) + ((z^2 * m 22 - z^0 * m 12) + ((0 : ℂ) + ((z^2 * m 22 - z^0 * m 6) + ((z^3 * m 11 - z^0 * m 1) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_24 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 4 1 = ((-1 : ℂ)*z^1)*m 1 + ((-2 : ℂ)*z^1)*m 6 + ((1 : ℂ)*z^3)*m 9 + ((-1 : ℂ)*z^1)*m 10 + ((-1 : ℂ)*z^1)*m 12 + ((-1 : ℂ)*z^1)*m 14 + ((-1 : ℂ)*z^1 + (2 : ℂ)*z^2)*m 16 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 17 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 20 + ((2 : ℂ)*z^1)*m 21 + ((-1 : ℂ)*z^1)*m 22 + ((1 : ℂ)*z^1)*m 23 + ((1 : ℂ)*z^1)*m 24 + ((1 : ℂ))*m 25 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 25 - z^1 * m 22) + ((0 : ℂ) + ((z^1 * m 23 - z^1 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 21 - z^1 * m 17) + ((0 : ℂ) + ((z^2 * m 16 - z^1 * m 14) + ((z^1 * m 21 - z^1 * m 10) + ((0 : ℂ) + ((z^2 * m 16 - z^1 * m 6) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^1 * m 16) + ((z^2 * m 20 - z^1 * m 12) + ((0 : ℂ) + ((z^2 * m 17 - z^1 * m 6) + ((z^3 * m 9 - z^1 * m 1) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_25 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 4 2 = ((-1 : ℂ)*z^1)*m 6 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 10 + ((-1 : ℂ)*z^1)*m 16 + ((-1 : ℂ)*z^1)*m 17 + ((3 : ℂ)*z^1)*m 21 + ((-1 : ℂ)*z^1)*m 22 + ((1 : ℂ))*m 25 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 25 - z^1 * m 22) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 21 - z^1 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 21 - z^1 * m 10) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 21 - z^1 * m 16) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 10 - z^1 * m 6) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_26 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 4 3 = ((-1 : ℂ)*z^1)*m 1 + ((-2 : ℂ)*z^1)*m 6 + ((1 : ℂ)*z^3)*m 9 + ((-1 : ℂ)*z^1)*m 10 + ((-1 : ℂ)*z^1)*m 12 + ((-1 : ℂ)*z^1)*m 14 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 16 + ((-1 : ℂ)*z^1 + (2 : ℂ)*z^2)*m 17 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 20 + ((2 : ℂ)*z^1)*m 21 + ((-1 : ℂ)*z^1)*m 22 + ((1 : ℂ)*z^1)*m 23 + ((1 : ℂ)*z^1)*m 24 + ((1 : ℂ))*m 25 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 25 - z^1 * m 22) + ((0 : ℂ) + ((z^1 * m 24 - z^1 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 23 - z^1 * m 17) + ((0 : ℂ) + ((z^2 * m 20 - z^1 * m 14) + ((z^1 * m 21 - z^1 * m 10) + ((0 : ℂ) + ((z^2 * m 17 - z^1 * m 6) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 21 - z^1 * m 16) + ((z^2 * m 17 - z^1 * m 12) + ((0 : ℂ) + ((z^2 * m 16 - z^1 * m 6) + ((z^3 * m 9 - z^1 * m 1) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_27 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 4 4 = ((-1 : ℂ)*z^2)*m 1 + ((1 : ℂ)*z^3)*m 5 + ((1 : ℂ)*z^1)*m 7 + ((-1 : ℂ)*z^2)*m 10 + ((1 : ℂ)*z^1)*m 13 + ((1 : ℂ)*z^1)*m 15 + ((-1 : ℂ)*z^2)*m 16 + ((-1 : ℂ)*z^2)*m 17 + ((1 : ℂ)*z^1)*m 18 + ((1 : ℂ))*m 19 + ((-1 : ℂ)*z^2)*m 20 + ((-1 : ℂ)*z^2)*m 22 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 19 - z^2 * m 22) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^2 * m 17) + ((0 : ℂ) + ((z^2 * m 12 - z^2 * m 14) + ((z^1 * m 7 - z^2 * m 10) + ((0 : ℂ) + ((z^2 * m 6 - z^2 * m 6) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 15 - z^2 * m 16) + ((z^2 * m 14 - z^2 * m 12) + ((0 : ℂ) + ((z^2 * m 6 - z^2 * m 6) + ((z^3 * m 5 - z^2 * m 1) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_29 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 4 6 = ((1 : ℂ)*z^2)*m 4 + ((-1 : ℂ)*z^2)*m 10 + ((-1 : ℂ)*z^2)*m 12 + ((2 : ℂ)*z^1)*m 13 + ((1 : ℂ)*z^1)*m 15 + ((-1 : ℂ)*z^2)*m 16 + ((1 : ℂ))*m 19 + ((-1 : ℂ)*z^2)*m 20 + ((-1 : ℂ)*z^2)*m 22 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 19 - z^2 * m 22) + ((0 : ℂ) + ((z^1 * m 13 - z^2 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^2 * m 10) + ((0 : ℂ) + ((z^2 * m 4 - z^2 * m 6) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 15 - z^2 * m 16) + ((z^2 * m 6 - z^2 * m 12) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_30 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 4 7 = ((1 : ℂ)*z^1)*m 7 + ((-1 : ℂ)*z^2)*m 10 + ((1 : ℂ)*z^1)*m 13 + ((-1 : ℂ)*z^2)*m 16 + ((1 : ℂ))*m 19 + ((-1 : ℂ)*z^2)*m 22 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 19 - z^2 * m 22) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^2 * m 10) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 7 - z^2 * m 16) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_31 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 4 8 = ((-1 : ℂ)*z^1)*m 1 + ((-1 : ℂ)*z^1)*m 6 + ((1 : ℂ)*z^3)*m 9 + ((-1 : ℂ)*z^1)*m 12 + ((-1 : ℂ)*z^1)*m 14 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 16 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 17 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 20 + ((1 : ℂ)*z^1)*m 21 + ((-1 : ℂ)*z^1)*m 22 + ((1 : ℂ)*z^1)*m 23 + ((1 : ℂ)*z^1)*m 24 + ((1 : ℂ))*m 25 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 25 - z^1 * m 22) + ((0 : ℂ) + ((z^1 * m 21 - z^1 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^1 * m 17) + ((0 : ℂ) + ((z^2 * m 17 - z^1 * m 14) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 23 - z^1 * m 16) + ((z^2 * m 16 - z^1 * m 12) + ((0 : ℂ) + ((z^2 * m 20 - z^1 * m 6) + ((z^3 * m 9 - z^1 * m 1) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_32 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 4 9 = ((-1 : ℂ)*z^2)*m 1 + ((1 : ℂ)*z^3)*m 5 + ((1 : ℂ)*z^1)*m 13 + ((1 : ℂ)*z^1)*m 15 + ((-1 : ℂ)*z^2)*m 16 + ((-1 : ℂ)*z^2)*m 17 + ((1 : ℂ)*z^1)*m 18 + ((1 : ℂ))*m 19 + ((-1 : ℂ)*z^2)*m 20 + ((-1 : ℂ)*z^2)*m 22 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 19 - z^2 * m 22) + ((0 : ℂ) + ((z^1 * m 13 - z^2 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 15 - z^2 * m 17) + ((0 : ℂ) + ((z^2 * m 6 - z^2 * m 14) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 16) + ((z^2 * m 12 - z^2 * m 12) + ((0 : ℂ) + ((z^2 * m 14 - z^2 * m 6) + ((z^3 * m 5 - z^2 * m 1) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_34 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 4 12 = ((1 : ℂ)*z^3)*m 0 + ((3 : ℂ)*z^2 + (-1 : ℂ)*z^3)*m 1 + ((3 : ℂ)*z^1)*m 2 + ((1 : ℂ))*m 3 + ((-1 : ℂ)*z^3)*m 6 + ((-1 : ℂ)*z^3)*m 12 + ((-1 : ℂ)*z^3)*m 14 + ((-1 : ℂ)*z^3)*m 16 + ((-1 : ℂ)*z^3)*m 17 + ((-1 : ℂ)*z^3)*m 20 + ((-1 : ℂ)*z^3)*m 22 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 3 - z^3 * m 22) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 20) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 17) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 14) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 16) + ((z^2 * m 1 - z^3 * m 12) + ((0 : ℂ) + ((z^2 * m 1 - z^3 * m 6) + ((z^3 * m 0 - z^3 * m 1) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_39 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 4 17 = ((1 : ℂ)*z^1)*m 2 + ((1 : ℂ))*m 3 + ((-1 : ℂ)*z^3)*m 10 + ((-1 : ℂ)*z^3)*m 22 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 3 - z^3 * m 22) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 10) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_40 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 6 0 = ((-1 : ℂ))*m 4 + ((-2 : ℂ))*m 6 + ((-1 : ℂ))*m 8 + ((-2 : ℂ))*m 16 + ((-2 : ℂ))*m 17 + ((-1 : ℂ) + (4 : ℂ)*z^2)*m 22 + ((4 : ℂ)*z^1)*m 26 + ((1 : ℂ))*m 27 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 27 - z^0 * m 22) + ((0 : ℂ) + ((z^1 * m 26 - z^0 * m 17) + ((z^1 * m 26 - z^0 * m 16) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 26 - z^0 * m 17) + ((0 : ℂ) + ((z^2 * m 22 - z^0 * m 8) + ((z^2 * m 22 - z^0 * m 6) + ((0 : ℂ) + ((z^1 * m 26 - z^0 * m 16) + ((z^2 * m 22 - z^0 * m 6) + ((z^2 * m 22 - z^0 * m 4) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_41 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 6 1 = ((-1 : ℂ)*z^1)*m 4 + ((-2 : ℂ)*z^1)*m 6 + ((-1 : ℂ)*z^1)*m 8 + ((1 : ℂ)*z^2)*m 10 + ((-2 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 16 + ((-2 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 17 + ((1 : ℂ)*z^2)*m 20 + ((2 : ℂ)*z^1)*m 21 + ((-1 : ℂ)*z^1)*m 22 + ((1 : ℂ)*z^1)*m 23 + ((1 : ℂ)*z^1)*m 24 + ((1 : ℂ))*m 25 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 25 - z^1 * m 22) + ((0 : ℂ) + ((z^1 * m 23 - z^1 * m 17) + ((z^1 * m 21 - z^1 * m 16) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 21 - z^1 * m 17) + ((0 : ℂ) + ((z^2 * m 16 - z^1 * m 8) + ((z^2 * m 10 - z^1 * m 6) + ((0 : ℂ) + ((z^1 * m 24 - z^1 * m 16) + ((z^2 * m 20 - z^1 * m 6) + ((z^2 * m 17 - z^1 * m 4) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_42 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 6 2 = ((-1 : ℂ)*z^1)*m 4 + ((-1 : ℂ)*z^1)*m 6 + ((-2 : ℂ)*z^1 + (2 : ℂ)*z^2)*m 16 + ((-1 : ℂ)*z^1)*m 17 + ((2 : ℂ)*z^1)*m 21 + ((-1 : ℂ)*z^1)*m 22 + ((1 : ℂ)*z^1)*m 23 + ((1 : ℂ))*m 25 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 25 - z^1 * m 22) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 23 - z^1 * m 16) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 21 - z^1 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 16 - z^1 * m 6) + ((0 : ℂ) + ((z^1 * m 21 - z^1 * m 16) + ((0 : ℂ) + ((z^2 * m 16 - z^1 * m 4) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_43 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 6 3 = ((-1 : ℂ)*z^1)*m 6 + ((-1 : ℂ)*z^1)*m 8 + ((-1 : ℂ)*z^1)*m 16 + ((-2 : ℂ)*z^1 + (2 : ℂ)*z^2)*m 17 + ((2 : ℂ)*z^1)*m 21 + ((-1 : ℂ)*z^1)*m 22 + ((1 : ℂ)*z^1)*m 24 + ((1 : ℂ))*m 25 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 25 - z^1 * m 22) + ((0 : ℂ) + ((z^1 * m 24 - z^1 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 21 - z^1 * m 17) + ((0 : ℂ) + ((z^2 * m 17 - z^1 * m 8) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 21 - z^1 * m 16) + ((z^2 * m 17 - z^1 * m 6) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_48 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 6 12 = ((1 : ℂ)*z^2)*m 1 + ((2 : ℂ)*z^1)*m 2 + ((1 : ℂ))*m 3 + ((-1 : ℂ)*z^3)*m 6 + ((-1 : ℂ)*z^3)*m 16 + ((-1 : ℂ)*z^3)*m 17 + ((-1 : ℂ)*z^3)*m 22 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 3 - z^3 * m 22) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 17) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 2 - z^3 * m 16) + ((z^2 * m 1 - z^3 * m 6) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_50 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 12 0 = ((-1 : ℂ))*m 0 + ((-3 : ℂ))*m 5 + ((-3 : ℂ))*m 9 + ((-1 : ℂ) + (1 : ℂ)*z^3)*m 11 + ((3 : ℂ)*z^2)*m 22 + ((3 : ℂ)*z^1)*m 26 + ((1 : ℂ))*m 27 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 27 - z^0 * m 11) + ((0 : ℂ) + ((z^1 * m 26 - z^0 * m 9) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 26 - z^0 * m 9) + ((0 : ℂ) + ((z^2 * m 22 - z^0 * m 5) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 26 - z^0 * m 9) + ((z^2 * m 22 - z^0 * m 5) + ((0 : ℂ) + ((z^2 * m 22 - z^0 * m 5) + ((z^3 * m 11 - z^0 * m 0) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_51 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 12 1 = ((-1 : ℂ)*z^1)*m 0 + ((-3 : ℂ)*z^1)*m 5 + ((-3 : ℂ)*z^1 + (1 : ℂ)*z^3)*m 9 + ((-1 : ℂ)*z^1)*m 11 + ((1 : ℂ)*z^2)*m 16 + ((1 : ℂ)*z^2)*m 17 + ((1 : ℂ)*z^2)*m 20 + ((1 : ℂ)*z^1)*m 21 + ((1 : ℂ)*z^1)*m 23 + ((1 : ℂ)*z^1)*m 24 + ((1 : ℂ))*m 25 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 25 - z^1 * m 11) + ((0 : ℂ) + ((z^1 * m 23 - z^1 * m 9) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 21 - z^1 * m 9) + ((0 : ℂ) + ((z^2 * m 16 - z^1 * m 5) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 24 - z^1 * m 9) + ((z^2 * m 20 - z^1 * m 5) + ((0 : ℂ) + ((z^2 * m 17 - z^1 * m 5) + ((z^3 * m 9 - z^1 * m 0) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_52 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 12 2 = ((-1 : ℂ)*z^1)*m 5 + ((-2 : ℂ)*z^1)*m 9 + ((1 : ℂ)*z^2)*m 10 + ((-1 : ℂ)*z^1)*m 11 + ((2 : ℂ)*z^1)*m 21 + ((1 : ℂ))*m 25 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 25 - z^1 * m 11) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 21 - z^1 * m 9) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 21 - z^1 * m 9) + ((0 : ℂ) + ((0 : ℂ) + ((z^2 * m 10 - z^1 * m 5) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_53 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 12 4 = ((-1 : ℂ)*z^2)*m 0 + ((-3 : ℂ)*z^2 + (1 : ℂ)*z^3)*m 5 + ((1 : ℂ)*z^2)*m 6 + ((-3 : ℂ)*z^2)*m 9 + ((-1 : ℂ)*z^2)*m 11 + ((1 : ℂ)*z^2)*m 12 + ((1 : ℂ)*z^1)*m 13 + ((1 : ℂ)*z^2)*m 14 + ((1 : ℂ)*z^1)*m 15 + ((1 : ℂ)*z^1)*m 18 + ((1 : ℂ))*m 19 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 19 - z^2 * m 11) + ((0 : ℂ) + ((z^1 * m 18 - z^2 * m 9) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 13 - z^2 * m 9) + ((0 : ℂ) + ((z^2 * m 12 - z^2 * m 5) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 15 - z^2 * m 9) + ((z^2 * m 14 - z^2 * m 5) + ((0 : ℂ) + ((z^2 * m 6 - z^2 * m 5) + ((z^3 * m 5 - z^2 * m 0) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_54 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 12 6 = ((-1 : ℂ)*z^2)*m 5 + ((1 : ℂ)*z^2)*m 6 + ((-2 : ℂ)*z^2)*m 9 + ((-1 : ℂ)*z^2)*m 11 + ((1 : ℂ)*z^1)*m 13 + ((1 : ℂ)*z^1)*m 15 + ((1 : ℂ))*m 19 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 19 - z^2 * m 11) + ((0 : ℂ) + ((z^1 * m 13 - z^2 * m 9) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 15 - z^2 * m 9) + ((z^2 * m 6 - z^2 * m 5) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem globalLinear6_row_55 (z : ℂ) (m : Fin 28 → ℂ) :
    globalLinear6 z m 12 7 = ((1 : ℂ)*z^1)*m 7 + ((-1 : ℂ)*z^2)*m 9 + ((-1 : ℂ)*z^2)*m 11 + ((1 : ℂ))*m 19 := by
  unfold globalLinear6
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (z^0 * m 19 - z^2 * m 11) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^1 * m 7 - z^2 * m 9) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  ring

set_option maxHeartbeats 12000000 in
private theorem cert6_pre_m22 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0) :
    ((1 : ℂ))*m 22 + ((-1 : ℂ))*m 26 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have he : ((-3 : ℂ)*z^3) * (((1 : ℂ))*m 22 + ((-1 : ℂ))*m 26) = 0 := by
    linear_combination
      ((-2 : ℂ)*z^1) * hr0 +
      ((4 : ℂ)) * hr1 +
      ((4 : ℂ)*z^1) * hr5 +
      ((-6 : ℂ) + (-5 : ℂ)*z^1) * hr6 +
      ((-6 : ℂ) + (7 : ℂ)*z^1) * hr7 +
      ((-6 : ℂ) + (8 : ℂ)*z^1) * hr8 +
      ((-3 : ℂ)) * hr9 +
      ((6 : ℂ) + (3 : ℂ)*z^1) * hr10 +
      ((6 : ℂ) + (3 : ℂ)*z^1) * hr12 +
      ((8 : ℂ) + (-3 : ℂ)*z^1) * hr13 +
      ((3 : ℂ) + (3 : ℂ)*z^1) * hr14 +
      ((-6 : ℂ) + (-3 : ℂ)*z^1) * hr15 +
      ((-3 : ℂ)*z^1) * hr16 +
      ((-2 : ℂ) + (3 : ℂ)*z^1) * hr19 +
      ((-6 : ℂ)) * hr22 +
      ((-2 : ℂ)*z^1) * hr25 +
      ((-2 : ℂ)) * hr27 +
      ((6 : ℂ) + (3 : ℂ)*z^1) * hr29 +
      ((-4 : ℂ)) * hr30 +
      ((2 : ℂ)) * hr32 +
      ((6 : ℂ)) * hr48
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_pre_m25 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0) :
    ((1 : ℂ))*m 25 + ((-1 : ℂ)*z^1)*m 26 = 0 := by
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have he : ((1 : ℂ)*z^0) * (((1 : ℂ))*m 25 + ((-1 : ℂ)*z^1)*m 26) = 0 := by
    linear_combination
      ((-2 : ℂ)) * hr6 +
      ((1 : ℂ)) * hr7 +
      ((2 : ℂ)) * hr8 +
      ((-1 : ℂ)) * hr27 +
      ((1 : ℂ)) * hr32
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_pre_m20 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0) :
    ((1 : ℂ))*m 20 + ((-1 : ℂ)*z^1)*m 26 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr2 := h 0 4
  rw [globalLinear6_row_2] at hr2
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr11 := h 1 6
  rw [globalLinear6_row_11] at hr11
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr20 := h 1 15
  rw [globalLinear6_row_20] at hr20
  have hr21 := h 1 16
  rw [globalLinear6_row_21] at hr21
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr23 := h 4 0
  rw [globalLinear6_row_23] at hr23
  have hr24 := h 4 1
  rw [globalLinear6_row_24] at hr24
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr26 := h 4 3
  rw [globalLinear6_row_26] at hr26
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr31 := h 4 8
  rw [globalLinear6_row_31] at hr31
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr39 := h 4 17
  rw [globalLinear6_row_39] at hr39
  have hr40 := h 6 0
  rw [globalLinear6_row_40] at hr40
  have hr42 := h 6 2
  rw [globalLinear6_row_42] at hr42
  have hr43 := h 6 3
  rw [globalLinear6_row_43] at hr43
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have hr50 := h 12 0
  rw [globalLinear6_row_50] at hr50
  have hr51 := h 12 1
  rw [globalLinear6_row_51] at hr51
  have hr52 := h 12 2
  rw [globalLinear6_row_52] at hr52
  have hr54 := h 12 6
  rw [globalLinear6_row_54] at hr54
  have he : ((-33 : ℂ)*z^3) * (((1 : ℂ))*m 20 + ((-1 : ℂ)*z^1)*m 26) = 0 := by
    linear_combination
      ((10 : ℂ)*z^1 + (-36 : ℂ)*z^2) * hr0 +
      ((-11 : ℂ) + (51 : ℂ)*z^1) * hr1 +
      ((21 : ℂ)) * hr2 +
      ((-32 : ℂ)*z^1 + (72 : ℂ)*z^2) * hr5 +
      ((120 : ℂ) + (-11 : ℂ)*z^1 + (-81 : ℂ)*z^2) * hr6 +
      ((129 : ℂ) + (-47 : ℂ)*z^1 + (90 : ℂ)*z^2) * hr7 +
      ((111 : ℂ) + (-85 : ℂ)*z^1 + (114 : ℂ)*z^2) * hr8 +
      ((33 : ℂ) + (-33 : ℂ)*z^1) * hr9 +
      ((-120 : ℂ) + (3 : ℂ)*z^1 + (33 : ℂ)*z^2) * hr10 +
      ((24 : ℂ)) * hr11 +
      ((-120 : ℂ) + (36 : ℂ)*z^1 + (33 : ℂ)*z^2) * hr12 +
      ((-208 : ℂ) + (45 : ℂ)*z^1 + (-33 : ℂ)*z^2) * hr13 +
      ((-78 : ℂ) + (3 : ℂ)*z^1 + (33 : ℂ)*z^2) * hr14 +
      ((87 : ℂ) + (-36 : ℂ)*z^1 + (-33 : ℂ)*z^2) * hr15 +
      ((33 : ℂ) + (30 : ℂ)*z^1 + (-33 : ℂ)*z^2) * hr16 +
      ((82 : ℂ) + (-12 : ℂ)*z^1 + (33 : ℂ)*z^2) * hr19 +
      ((-24 : ℂ)) * hr20 +
      ((-9 : ℂ)) * hr21 +
      ((33 : ℂ) + (-66 : ℂ)*z^1) * hr22 +
      ((33 : ℂ)*z^1) * hr23 +
      ((-21 : ℂ)) * hr24 +
      ((9 : ℂ) + (70 : ℂ)*z^1) * hr25 +
      ((-21 : ℂ)) * hr26 +
      ((118 : ℂ)) * hr27 +
      ((-111 : ℂ) + (36 : ℂ)*z^1 + (33 : ℂ)*z^2) * hr29 +
      ((50 : ℂ)) * hr30 +
      ((9 : ℂ)) * hr31 +
      ((-127 : ℂ)) * hr32 +
      ((9 : ℂ) + (9 : ℂ)*z^1) * hr39 +
      ((9 : ℂ)*z^1) * hr40 +
      ((-9 : ℂ)) * hr42 +
      ((-9 : ℂ)) * hr43 +
      ((-42 : ℂ) + (66 : ℂ)*z^1) * hr48 +
      ((-21 : ℂ)*z^1) * hr50 +
      ((21 : ℂ)) * hr51 +
      ((-21 : ℂ)*z^1) * hr52 +
      ((21 : ℂ)) * hr54
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_pre_sum (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0) :
    ((1 : ℂ))*m 23 + ((1 : ℂ))*m 24 + ((1 : ℂ) + (-2 : ℂ)*z^1)*m 26 + ((-1 : ℂ))*m 27 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr2 := h 0 4
  rw [globalLinear6_row_2] at hr2
  have hr3 := h 0 6
  rw [globalLinear6_row_3] at hr3
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr11 := h 1 6
  rw [globalLinear6_row_11] at hr11
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr20 := h 1 15
  rw [globalLinear6_row_20] at hr20
  have hr21 := h 1 16
  rw [globalLinear6_row_21] at hr21
  have hr24 := h 4 1
  rw [globalLinear6_row_24] at hr24
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr26 := h 4 3
  rw [globalLinear6_row_26] at hr26
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr31 := h 4 8
  rw [globalLinear6_row_31] at hr31
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr39 := h 4 17
  rw [globalLinear6_row_39] at hr39
  have hr40 := h 6 0
  rw [globalLinear6_row_40] at hr40
  have hr42 := h 6 2
  rw [globalLinear6_row_42] at hr42
  have hr43 := h 6 3
  rw [globalLinear6_row_43] at hr43
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have hr50 := h 12 0
  rw [globalLinear6_row_50] at hr50
  have hr51 := h 12 1
  rw [globalLinear6_row_51] at hr51
  have hr52 := h 12 2
  rw [globalLinear6_row_52] at hr52
  have hr54 := h 12 6
  rw [globalLinear6_row_54] at hr54
  have he : ((11 : ℂ)*z^2) * (((1 : ℂ))*m 23 + ((1 : ℂ))*m 24 + ((1 : ℂ) + (-2 : ℂ)*z^1)*m 26 + ((-1 : ℂ))*m 27) = 0 := by
    linear_combination
      ((-28 : ℂ)*z^1 + (4 : ℂ)*z^2) * hr0 +
      ((44 : ℂ) + (-24 : ℂ)*z^1) * hr1 +
      ((16 : ℂ)) * hr2 +
      ((11 : ℂ)) * hr3 +
      ((50 : ℂ)*z^1 + (-8 : ℂ)*z^2) * hr5 +
      ((-72 : ℂ) + (-22 : ℂ)*z^1 + (-24 : ℂ)*z^2) * hr6 +
      ((15 : ℂ) + (26 : ℂ)*z^1 + (12 : ℂ)*z^2) * hr7 +
      ((39 : ℂ) + (40 : ℂ)*z^1 + (24 : ℂ)*z^2) * hr8 +
      ((-27 : ℂ) + (18 : ℂ)*z^1) * hr10 +
      ((12 : ℂ)) * hr11 +
      ((-27 : ℂ) + (18 : ℂ)*z^1) * hr12 +
      ((-5 : ℂ) + (6 : ℂ)*z^1) * hr13 +
      ((-39 : ℂ) + (18 : ℂ)*z^1) * hr14 +
      ((16 : ℂ) + (-18 : ℂ)*z^1) * hr15 +
      ((11 : ℂ) + (-18 : ℂ)*z^1) * hr16 +
      ((19 : ℂ) + (-6 : ℂ)*z^1) * hr19 +
      ((-23 : ℂ)) * hr20 +
      ((12 : ℂ)) * hr21 +
      ((6 : ℂ)) * hr24 +
      ((-12 : ℂ) + (2 : ℂ)*z^1) * hr25 +
      ((6 : ℂ)) * hr26 +
      ((-40 : ℂ)) * hr27 +
      ((-39 : ℂ) + (18 : ℂ)*z^1) * hr29 +
      ((25 : ℂ)) * hr30 +
      ((-12 : ℂ)) * hr31 +
      ((52 : ℂ)) * hr32 +
      ((-12 : ℂ) + (-12 : ℂ)*z^1) * hr39 +
      ((-12 : ℂ)*z^1) * hr40 +
      ((12 : ℂ)) * hr42 +
      ((12 : ℂ)) * hr43 +
      ((12 : ℂ)) * hr48 +
      ((6 : ℂ)*z^1) * hr50 +
      ((-6 : ℂ)) * hr51 +
      ((6 : ℂ)*z^1) * hr52 +
      ((-6 : ℂ)) * hr54
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_pre_m11 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0) :
    ((1 : ℂ) + (1 : ℂ)*z^1)*m 11 + ((-1 : ℂ) + (-1 : ℂ)*z^1)*m 26 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr2 := h 0 4
  rw [globalLinear6_row_2] at hr2
  have hr3 := h 0 6
  rw [globalLinear6_row_3] at hr3
  have hr4 := h 0 12
  rw [globalLinear6_row_4] at hr4
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr11 := h 1 6
  rw [globalLinear6_row_11] at hr11
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr17 := h 1 12
  rw [globalLinear6_row_17] at hr17
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr20 := h 1 15
  rw [globalLinear6_row_20] at hr20
  have hr21 := h 1 16
  rw [globalLinear6_row_21] at hr21
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr23 := h 4 0
  rw [globalLinear6_row_23] at hr23
  have hr24 := h 4 1
  rw [globalLinear6_row_24] at hr24
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr26 := h 4 3
  rw [globalLinear6_row_26] at hr26
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr31 := h 4 8
  rw [globalLinear6_row_31] at hr31
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr34 := h 4 12
  rw [globalLinear6_row_34] at hr34
  have hr39 := h 4 17
  rw [globalLinear6_row_39] at hr39
  have hr40 := h 6 0
  rw [globalLinear6_row_40] at hr40
  have hr42 := h 6 2
  rw [globalLinear6_row_42] at hr42
  have hr43 := h 6 3
  rw [globalLinear6_row_43] at hr43
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have hr50 := h 12 0
  rw [globalLinear6_row_50] at hr50
  have hr51 := h 12 1
  rw [globalLinear6_row_51] at hr51
  have hr52 := h 12 2
  rw [globalLinear6_row_52] at hr52
  have hr54 := h 12 6
  rw [globalLinear6_row_54] at hr54
  have he : ((198 : ℂ)*z^4) * (((1 : ℂ) + (1 : ℂ)*z^1)*m 11 + ((-1 : ℂ) + (-1 : ℂ)*z^1)*m 26) = 0 := by
    linear_combination
      ((2152 : ℂ)*z^1 + (-540 : ℂ)*z^2 + (330 : ℂ)*z^3) * hr0 +
      ((-3278 : ℂ) + (402 : ℂ)*z^1 + (-990 : ℂ)*z^2) * hr1 +
      ((282 : ℂ) + (1584 : ℂ)*z^1) * hr2 +
      ((594 : ℂ)) * hr3 +
      ((-1254 : ℂ)) * hr4 +
      ((-4154 : ℂ)*z^1 + (1278 : ℂ)*z^2 + (-660 : ℂ)*z^3) * hr5 +
      ((5793 : ℂ) + (2332 : ℂ)*z^1 + (72 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr6 +
      ((1506 : ℂ) + (-1409 : ℂ)*z^1 + (1548 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr7 +
      ((-150 : ℂ) + (-1990 : ℂ)*z^1 + (1644 : ℂ)*z^2) * hr8 +
      ((-1056 : ℂ)*z^1 + (198 : ℂ)*z^2) * hr9 +
      ((-678 : ℂ) + (-1176 : ℂ)*z^1 + (726 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr10 +
      ((-1026 : ℂ) + (396 : ℂ)*z^1) * hr11 +
      ((-678 : ℂ) + (-1176 : ℂ)*z^1 + (726 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr12 +
      ((-2317 : ℂ) + (-744 : ℂ)*z^1 + (-726 : ℂ)*z^2 + (198 : ℂ)*z^3) * hr13 +
      ((150 : ℂ) + (-2628 : ℂ)*z^1 + (924 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr14 +
      ((282 : ℂ) + (1176 : ℂ)*z^1 + (-726 : ℂ)*z^2 + (198 : ℂ)*z^3) * hr15 +
      ((396 : ℂ) + (2100 : ℂ)*z^1 + (-1122 : ℂ)*z^2 + (198 : ℂ)*z^3) * hr16 +
      ((858 : ℂ)) * hr17 +
      ((-497 : ℂ) + (876 : ℂ)*z^1 + (330 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr19 +
      ((432 : ℂ) + (-396 : ℂ)*z^1) * hr20 +
      ((-828 : ℂ) + (396 : ℂ)*z^1) * hr21 +
      ((-1056 : ℂ)*z^1 + (396 : ℂ)*z^2) * hr22 +
      ((924 : ℂ)*z^1) * hr23 +
      ((-876 : ℂ)) * hr24 +
      ((828 : ℂ) + (-17 : ℂ)*z^1) * hr25 +
      ((-876 : ℂ)) * hr26 +
      ((3343 : ℂ)) * hr27 +
      ((150 : ℂ) + (-1572 : ℂ)*z^1 + (726 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr29 +
      ((695 : ℂ)) * hr30 +
      ((828 : ℂ)) * hr31 +
      ((-4171 : ℂ)) * hr32 +
      ((396 : ℂ)) * hr34 +
      ((828 : ℂ) + (630 : ℂ)*z^1 + (-396 : ℂ)*z^2) * hr39 +
      ((828 : ℂ)*z^1) * hr40 +
      ((-828 : ℂ)) * hr42 +
      ((-828 : ℂ)) * hr43 +
      ((-828 : ℂ) + (1452 : ℂ)*z^1 + (-396 : ℂ)*z^2) * hr48 +
      ((-876 : ℂ)*z^1) * hr50 +
      ((876 : ℂ)) * hr51 +
      ((-876 : ℂ)*z^1) * hr52 +
      ((876 : ℂ)) * hr54
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_pre_m5 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0) :
    ((1 : ℂ))*m 5 + ((-1 : ℂ))*m 11 + ((1 : ℂ) + (-1 : ℂ)*z^2)*m 26 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr2 := h 0 4
  rw [globalLinear6_row_2] at hr2
  have hr3 := h 0 6
  rw [globalLinear6_row_3] at hr3
  have hr4 := h 0 12
  rw [globalLinear6_row_4] at hr4
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr11 := h 1 6
  rw [globalLinear6_row_11] at hr11
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr17 := h 1 12
  rw [globalLinear6_row_17] at hr17
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr20 := h 1 15
  rw [globalLinear6_row_20] at hr20
  have hr21 := h 1 16
  rw [globalLinear6_row_21] at hr21
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr23 := h 4 0
  rw [globalLinear6_row_23] at hr23
  have hr24 := h 4 1
  rw [globalLinear6_row_24] at hr24
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr26 := h 4 3
  rw [globalLinear6_row_26] at hr26
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr31 := h 4 8
  rw [globalLinear6_row_31] at hr31
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr34 := h 4 12
  rw [globalLinear6_row_34] at hr34
  have hr39 := h 4 17
  rw [globalLinear6_row_39] at hr39
  have hr40 := h 6 0
  rw [globalLinear6_row_40] at hr40
  have hr42 := h 6 2
  rw [globalLinear6_row_42] at hr42
  have hr43 := h 6 3
  rw [globalLinear6_row_43] at hr43
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have hr50 := h 12 0
  rw [globalLinear6_row_50] at hr50
  have hr51 := h 12 1
  rw [globalLinear6_row_51] at hr51
  have hr52 := h 12 2
  rw [globalLinear6_row_52] at hr52
  have hr54 := h 12 6
  rw [globalLinear6_row_54] at hr54
  have he : ((198 : ℂ)*z^3) * (((1 : ℂ))*m 5 + ((-1 : ℂ))*m 11 + ((1 : ℂ) + (-1 : ℂ)*z^2)*m 26) = 0 := by
    linear_combination
      ((-99 : ℂ) + (1324 : ℂ)*z^1 + (-1044 : ℂ)*z^2 + (330 : ℂ)*z^3) * hr0 +
      ((-1892 : ℂ) + (1248 : ℂ)*z^1 + (-990 : ℂ)*z^2) * hr1 +
      ((444 : ℂ) + (1584 : ℂ)*z^1) * hr2 +
      ((396 : ℂ)) * hr3 +
      ((-1254 : ℂ)) * hr4 +
      ((-2732 : ℂ)*z^1 + (2088 : ℂ)*z^2 + (-660 : ℂ)*z^3) * hr5 +
      ((4965 : ℂ) + (-44 : ℂ)*z^1 + (-1062 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr6 +
      ((12 : ℂ) + (-626 : ℂ)*z^1 + (2412 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr7 +
      ((-1203 : ℂ) + (-892 : ℂ)*z^1 + (2976 : ℂ)*z^2) * hr8 +
      ((-396 : ℂ) + (-1254 : ℂ)*z^1 + (198 : ℂ)*z^2) * hr9 +
      ((150 : ℂ) + (-276 : ℂ)*z^1 + (924 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr10 +
      ((-756 : ℂ) + (396 : ℂ)*z^1) * hr11 +
      ((-48 : ℂ) + (-276 : ℂ)*z^1 + (924 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr12 +
      ((-1786 : ℂ) + (-312 : ℂ)*z^1 + (-924 : ℂ)*z^2 + (198 : ℂ)*z^3) * hr13 +
      ((312 : ℂ) + (-1926 : ℂ)*z^1 + (1122 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr14 +
      ((-348 : ℂ) + (276 : ℂ)*z^1 + (-924 : ℂ)*z^2 + (198 : ℂ)*z^3) * hr15 +
      ((396 : ℂ) + (1596 : ℂ)*z^1 + (-1320 : ℂ)*z^2 + (198 : ℂ)*z^3) * hr16 +
      ((858 : ℂ)) * hr17 +
      ((-218 : ℂ) + (840 : ℂ)*z^1 + (528 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr19 +
      ((360 : ℂ) + (-396 : ℂ)*z^1) * hr20 +
      ((-756 : ℂ) + (396 : ℂ)*z^1) * hr21 +
      ((-198 : ℂ) + (-1452 : ℂ)*z^1 + (396 : ℂ)*z^2) * hr22 +
      ((924 : ℂ)*z^1) * hr23 +
      ((-840 : ℂ)) * hr24 +
      ((756 : ℂ) + (226 : ℂ)*z^1) * hr25 +
      ((-840 : ℂ)) * hr26 +
      ((4324 : ℂ)) * hr27 +
      ((708 : ℂ) + (-672 : ℂ)*z^1 + (924 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr29 +
      ((-1267 : ℂ)) * hr30 +
      ((756 : ℂ)) * hr31 +
      ((-4882 : ℂ)) * hr32 +
      ((396 : ℂ)) * hr34 +
      ((360 : ℂ) + (360 : ℂ)*z^1 + (-396 : ℂ)*z^2) * hr39 +
      ((756 : ℂ)*z^1) * hr40 +
      ((-756 : ℂ)) * hr42 +
      ((-756 : ℂ)) * hr43 +
      ((-360 : ℂ) + (1848 : ℂ)*z^1 + (-396 : ℂ)*z^2) * hr48 +
      ((-840 : ℂ)*z^1) * hr50 +
      ((840 : ℂ)) * hr51 +
      ((-840 : ℂ)*z^1) * hr52 +
      ((840 : ℂ)) * hr54
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_pre_m0 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0) :
    ((1 : ℂ))*m 0 + ((2 : ℂ))*m 11 + ((-1 : ℂ) + (-1 : ℂ)*z^3)*m 26 + ((-1 : ℂ))*m 27 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr2 := h 0 4
  rw [globalLinear6_row_2] at hr2
  have hr3 := h 0 6
  rw [globalLinear6_row_3] at hr3
  have hr4 := h 0 12
  rw [globalLinear6_row_4] at hr4
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr11 := h 1 6
  rw [globalLinear6_row_11] at hr11
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr17 := h 1 12
  rw [globalLinear6_row_17] at hr17
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr20 := h 1 15
  rw [globalLinear6_row_20] at hr20
  have hr21 := h 1 16
  rw [globalLinear6_row_21] at hr21
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr23 := h 4 0
  rw [globalLinear6_row_23] at hr23
  have hr24 := h 4 1
  rw [globalLinear6_row_24] at hr24
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr26 := h 4 3
  rw [globalLinear6_row_26] at hr26
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr31 := h 4 8
  rw [globalLinear6_row_31] at hr31
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr34 := h 4 12
  rw [globalLinear6_row_34] at hr34
  have hr39 := h 4 17
  rw [globalLinear6_row_39] at hr39
  have hr40 := h 6 0
  rw [globalLinear6_row_40] at hr40
  have hr42 := h 6 2
  rw [globalLinear6_row_42] at hr42
  have hr43 := h 6 3
  rw [globalLinear6_row_43] at hr43
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have hr50 := h 12 0
  rw [globalLinear6_row_50] at hr50
  have hr51 := h 12 1
  rw [globalLinear6_row_51] at hr51
  have hr52 := h 12 2
  rw [globalLinear6_row_52] at hr52
  have hr54 := h 12 6
  rw [globalLinear6_row_54] at hr54
  have he : ((-891 : ℂ)*z^4) * (((1 : ℂ))*m 0 + ((2 : ℂ))*m 11 + ((-1 : ℂ) + (-1 : ℂ)*z^3)*m 26 + ((-1 : ℂ))*m 27) = 0 := by
    linear_combination
      ((-46877 : ℂ)*z^1 + (64827 : ℂ)*z^2 + (-27687 : ℂ)*z^3 + (6930 : ℂ)*z^4 + (-1485 : ℂ)*z^5) * hr0 +
      ((64702 : ℂ) + (-81534 : ℂ)*z^1 + (71775 : ℂ)*z^2 + (-19008 : ℂ)*z^3 + (4455 : ℂ)*z^4) * hr1 +
      ((-14955 : ℂ) + (-111870 : ℂ)*z^1 + (35046 : ℂ)*z^2 + (-7128 : ℂ)*z^3) * hr2 +
      ((-33165 : ℂ) + (10098 : ℂ)*z^1 + (-2673 : ℂ)*z^2) * hr3 +
      ((85371 : ℂ) + (-28116 : ℂ)*z^1 + (5643 : ℂ)*z^2) * hr4 +
      ((112822 : ℂ)*z^1 + (-129654 : ℂ)*z^2 + (55374 : ℂ)*z^3 + (-13860 : ℂ)*z^4 + (2970 : ℂ)*z^5) * hr5 +
      ((-202989 : ℂ) + (58729 : ℂ)*z^1 + (49806 : ℂ)*z^2 + (27423 : ℂ)*z^3 + (-8613 : ℂ)*z^4 + (891 : ℂ)*z^5) * hr6 +
      ((-74499 : ℂ) + (15316 : ℂ)*z^1 + (-129348 : ℂ)*z^2 + (17325 : ℂ)*z^3 + (-4158 : ℂ)*z^4 + (891 : ℂ)*z^5) * hr7 +
      ((-19959 : ℂ) + (3362 : ℂ)*z^1 + (-144615 : ℂ)*z^2) * hr8 +
      ((81807 : ℂ)*z^1 + (-24552 : ℂ)*z^2 + (5643 : ℂ)*z^3 + (-891 : ℂ)*z^4) * hr9 +
      ((47229 : ℂ) + (14439 : ℂ)*z^1 + (-81840 : ℂ)*z^2 + (24453 : ℂ)*z^3 + (-4158 : ℂ)*z^4 + (891 : ℂ)*z^5) * hr10 +
      ((28161 : ℂ) + (-33165 : ℂ)*z^1 + (10098 : ℂ)*z^2 + (-1782 : ℂ)*z^3) * hr11 +
      ((47229 : ℂ) + (14439 : ℂ)*z^1 + (-81840 : ℂ)*z^2 + (24453 : ℂ)*z^3 + (-4158 : ℂ)*z^4 + (891 : ℂ)*z^5) * hr12 +
      ((137396 : ℂ) + (19443 : ℂ)*z^1 + (23034 : ℂ)*z^2 + (-8415 : ℂ)*z^3 + (4158 : ℂ)*z^4 + (-891 : ℂ)*z^5) * hr13 +
      ((19959 : ℂ) + (128520 : ℂ)*z^1 + (-115599 : ℂ)*z^2 + (31878 : ℂ)*z^3 + (-5049 : ℂ)*z^4 + (891 : ℂ)*z^5) * hr14 +
      ((-14955 : ℂ) + (-23646 : ℂ)*z^1 + (83622 : ℂ)*z^2 + (-24453 : ℂ)*z^3 + (4158 : ℂ)*z^4 + (-891 : ℂ)*z^5) * hr15 +
      ((-32274 : ℂ) + (-98457 : ℂ)*z^1 + (105105 : ℂ)*z^2 + (-30393 : ℂ)*z^3 + (5940 : ℂ)*z^4 + (-891 : ℂ)*z^5) * hr16 +
      ((-53097 : ℂ) + (18018 : ℂ)*z^1 + (-3861 : ℂ)*z^2) * hr17 +
      ((-19781 : ℂ) + (-38913 : ℂ)*z^1 + (-18183 : ℂ)*z^2 + (6039 : ℂ)*z^3 + (-2376 : ℂ)*z^4 + (891 : ℂ)*z^5) * hr19 +
      ((5004 : ℂ) + (23067 : ℂ)*z^1 + (-7425 : ℂ)*z^2 + (1782 : ℂ)*z^3) * hr20 +
      ((27270 : ℂ) + (-32274 : ℂ)*z^1 + (9207 : ℂ)*z^2 + (-1782 : ℂ)*z^3) * hr21 +
      ((84480 : ℂ)*z^1 + (-25443 : ℂ)*z^2 + (6534 : ℂ)*z^3 + (-1782 : ℂ)*z^4) * hr22 +
      ((-68970 : ℂ)*z^1) * hr23 +
      ((48120 : ℂ)) * hr24 +
      ((-27270 : ℂ) + (-35627 : ℂ)*z^1) * hr25 +
      ((48120 : ℂ)) * hr26 +
      ((-165557 : ℂ)) * hr27 +
      ((19959 : ℂ) + (46713 : ℂ)*z^1 + (-91047 : ℂ)*z^2 + (26235 : ℂ)*z^3 + (-4158 : ℂ)*z^4 + (891 : ℂ)*z^5) * hr29 +
      ((-11602 : ℂ)) * hr30 +
      ((-27270 : ℂ)) * hr31 +
      ((192827 : ℂ)) * hr32 +
      ((-32274 : ℂ) + (9207 : ℂ)*z^1 + (-1782 : ℂ)*z^2) * hr34 +
      ((-27270 : ℂ) + (1440 : ℂ)*z^1 + (23958 : ℂ)*z^2 + (-8316 : ℂ)*z^3 + (1782 : ℂ)*z^4) * hr39 +
      ((-27270 : ℂ)*z^1) * hr40 +
      ((27270 : ℂ)) * hr42 +
      ((27270 : ℂ)) * hr43 +
      ((27270 : ℂ) + (-114081 : ℂ)*z^1 + (34650 : ℂ)*z^2 + (-8316 : ℂ)*z^3 + (1782 : ℂ)*z^4) * hr48 +
      ((48120 : ℂ)*z^1) * hr50 +
      ((-48120 : ℂ)) * hr51 +
      ((48120 : ℂ)*z^1) * hr52 +
      ((-48120 : ℂ)) * hr54
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_post_0 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    ((1 : ℂ))*m 0 + ((1 : ℂ) + (-1 : ℂ)*z^3)*m 26 + ((-1 : ℂ))*m 27 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr2 := h 0 4
  rw [globalLinear6_row_2] at hr2
  have hr3 := h 0 6
  rw [globalLinear6_row_3] at hr3
  have hr4 := h 0 12
  rw [globalLinear6_row_4] at hr4
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr11 := h 1 6
  rw [globalLinear6_row_11] at hr11
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr17 := h 1 12
  rw [globalLinear6_row_17] at hr17
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr20 := h 1 15
  rw [globalLinear6_row_20] at hr20
  have hr21 := h 1 16
  rw [globalLinear6_row_21] at hr21
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr23 := h 4 0
  rw [globalLinear6_row_23] at hr23
  have hr24 := h 4 1
  rw [globalLinear6_row_24] at hr24
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr26 := h 4 3
  rw [globalLinear6_row_26] at hr26
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr31 := h 4 8
  rw [globalLinear6_row_31] at hr31
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr34 := h 4 12
  rw [globalLinear6_row_34] at hr34
  have hr39 := h 4 17
  rw [globalLinear6_row_39] at hr39
  have hr40 := h 6 0
  rw [globalLinear6_row_40] at hr40
  have hr41 := h 6 1
  rw [globalLinear6_row_41] at hr41
  have hr42 := h 6 2
  rw [globalLinear6_row_42] at hr42
  have hr43 := h 6 3
  rw [globalLinear6_row_43] at hr43
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have hr50 := h 12 0
  rw [globalLinear6_row_50] at hr50
  have hr51 := h 12 1
  rw [globalLinear6_row_51] at hr51
  have hr52 := h 12 2
  rw [globalLinear6_row_52] at hr52
  have hr53 := h 12 4
  rw [globalLinear6_row_53] at hr53
  have hr54 := h 12 6
  rw [globalLinear6_row_54] at hr54
  have hr55 := h 12 7
  rw [globalLinear6_row_55] at hr55
  have he : ((198 : ℂ)*z^2) * (((1 : ℂ))*m 0 + ((1 : ℂ) + (-1 : ℂ)*z^3)*m 26 + ((-1 : ℂ))*m 27) = 0 := by
    linear_combination
      ((594 : ℂ) + (1060 : ℂ)*z^1 + (540 : ℂ)*z^2 + (330 : ℂ)*z^3) * hr0 +
      ((-1958 : ℂ) + (-1326 : ℂ)*z^1 + (-990 : ℂ)*z^2) * hr1 +
      ((-150 : ℂ) + (1584 : ℂ)*z^1) * hr2 +
      ((594 : ℂ)) * hr3 +
      ((-1254 : ℂ)) * hr4 +
      ((-1412 : ℂ)*z^1 + (-1080 : ℂ)*z^2 + (-660 : ℂ)*z^3) * hr5 +
      ((-2163 : ℂ) + (3058 : ℂ)*z^1 + (1908 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr6 +
      ((5160 : ℂ) + (199 : ℂ)*z^1 + (-1152 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr7 +
      ((4044 : ℂ) + (758 : ℂ)*z^1 + (-1380 : ℂ)*z^2) * hr8 +
      ((396 : ℂ) + (132 : ℂ)*z^1 + (198 : ℂ)*z^2) * hr9 +
      ((-2820 : ℂ) + (-2454 : ℂ)*z^1 + (-462 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr10 +
      ((-162 : ℂ) + (396 : ℂ)*z^1) * hr11 +
      ((-1632 : ℂ) + (-2454 : ℂ)*z^1 + (-462 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr12 +
      ((755 : ℂ) + (-2490 : ℂ)*z^1 + (462 : ℂ)*z^2 + (198 : ℂ)*z^3) * hr13 +
      ((-1272 : ℂ) + (-2718 : ℂ)*z^1 + (-264 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr14 +
      ((1236 : ℂ) + (2454 : ℂ)*z^1 + (462 : ℂ)*z^2 + (198 : ℂ)*z^3) * hr15 +
      ((1188 : ℂ) + (1002 : ℂ)*z^1 + (66 : ℂ)*z^2 + (198 : ℂ)*z^3) * hr16 +
      ((858 : ℂ)) * hr17 +
      ((-779 : ℂ) + (246 : ℂ)*z^1 + (-858 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr19 +
      ((-432 : ℂ) + (-396 : ℂ)*z^1) * hr20 +
      ((36 : ℂ) + (396 : ℂ)*z^1) * hr21 +
      ((396 : ℂ) + (1320 : ℂ)*z^1 + (396 : ℂ)*z^2) * hr22 +
      ((132 : ℂ)*z^1) * hr23 +
      ((-48 : ℂ)) * hr24 +
      ((-36 : ℂ) + (-1721 : ℂ)*z^1) * hr25 +
      ((-48 : ℂ)) * hr26 +
      ((-5939 : ℂ)) * hr27 +
      ((-1668 : ℂ) + (-2850 : ℂ)*z^1 + (-462 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr29 +
      ((8699 : ℂ)) * hr30 +
      ((-36 : ℂ)) * hr31 +
      ((5975 : ℂ)) * hr32 +
      ((396 : ℂ)) * hr34 +
      ((1152 : ℂ) + (-234 : ℂ)*z^1 + (-396 : ℂ)*z^2) * hr39 +
      ((-1224 : ℂ)*z^1) * hr40 +
      ((1188 : ℂ)) * hr41 +
      ((36 : ℂ)) * hr42 +
      ((36 : ℂ)) * hr43 +
      ((-360 : ℂ) + (-924 : ℂ)*z^1 + (-396 : ℂ)*z^2) * hr48 +
      ((546 : ℂ)*z^1) * hr50 +
      ((-546 : ℂ)) * hr51 +
      ((546 : ℂ)*z^1) * hr52 +
      ((-198 : ℂ)) * hr53 +
      ((48 : ℂ)) * hr54 +
      ((-594 : ℂ)) * hr55 +
      ((-198 : ℂ)*z^2 + (-1188 : ℂ)*z^3 + (-1386 : ℂ)*z^4) * ha0
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_post_1 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    ((1 : ℂ))*m 1 + ((-1 : ℂ)*z^3)*m 26 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr2 := h 0 4
  rw [globalLinear6_row_2] at hr2
  have hr3 := h 0 6
  rw [globalLinear6_row_3] at hr3
  have hr4 := h 0 12
  rw [globalLinear6_row_4] at hr4
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr11 := h 1 6
  rw [globalLinear6_row_11] at hr11
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr17 := h 1 12
  rw [globalLinear6_row_17] at hr17
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr20 := h 1 15
  rw [globalLinear6_row_20] at hr20
  have hr21 := h 1 16
  rw [globalLinear6_row_21] at hr21
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr23 := h 4 0
  rw [globalLinear6_row_23] at hr23
  have hr24 := h 4 1
  rw [globalLinear6_row_24] at hr24
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr26 := h 4 3
  rw [globalLinear6_row_26] at hr26
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr31 := h 4 8
  rw [globalLinear6_row_31] at hr31
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr34 := h 4 12
  rw [globalLinear6_row_34] at hr34
  have hr39 := h 4 17
  rw [globalLinear6_row_39] at hr39
  have hr40 := h 6 0
  rw [globalLinear6_row_40] at hr40
  have hr42 := h 6 2
  rw [globalLinear6_row_42] at hr42
  have hr43 := h 6 3
  rw [globalLinear6_row_43] at hr43
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have hr50 := h 12 0
  rw [globalLinear6_row_50] at hr50
  have hr51 := h 12 1
  rw [globalLinear6_row_51] at hr51
  have hr52 := h 12 2
  rw [globalLinear6_row_52] at hr52
  have hr54 := h 12 6
  rw [globalLinear6_row_54] at hr54
  have he : ((-198 : ℂ)*z^2) * (((1 : ℂ))*m 1 + ((-1 : ℂ)*z^3)*m 26) = 0 := by
    linear_combination
      ((99 : ℂ) + (-1324 : ℂ)*z^1 + (1044 : ℂ)*z^2 + (-330 : ℂ)*z^3) * hr0 +
      ((1892 : ℂ) + (-1248 : ℂ)*z^1 + (990 : ℂ)*z^2) * hr1 +
      ((-444 : ℂ) + (-1584 : ℂ)*z^1) * hr2 +
      ((-396 : ℂ)) * hr3 +
      ((1254 : ℂ)) * hr4 +
      ((2732 : ℂ)*z^1 + (-2088 : ℂ)*z^2 + (660 : ℂ)*z^3) * hr5 +
      ((-4767 : ℂ) + (44 : ℂ)*z^1 + (1062 : ℂ)*z^2 + (198 : ℂ)*z^3) * hr6 +
      ((-210 : ℂ) + (626 : ℂ)*z^1 + (-2412 : ℂ)*z^2 + (198 : ℂ)*z^3) * hr7 +
      ((1005 : ℂ) + (892 : ℂ)*z^1 + (-2976 : ℂ)*z^2) * hr8 +
      ((396 : ℂ) + (1254 : ℂ)*z^1 + (-198 : ℂ)*z^2) * hr9 +
      ((48 : ℂ) + (276 : ℂ)*z^1 + (-924 : ℂ)*z^2 + (198 : ℂ)*z^3) * hr10 +
      ((756 : ℂ) + (-396 : ℂ)*z^1) * hr11 +
      ((48 : ℂ) + (276 : ℂ)*z^1 + (-924 : ℂ)*z^2 + (198 : ℂ)*z^3) * hr12 +
      ((1786 : ℂ) + (312 : ℂ)*z^1 + (924 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr13 +
      ((-312 : ℂ) + (1926 : ℂ)*z^1 + (-1122 : ℂ)*z^2 + (198 : ℂ)*z^3) * hr14 +
      ((348 : ℂ) + (-276 : ℂ)*z^1 + (924 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr15 +
      ((-396 : ℂ) + (-1596 : ℂ)*z^1 + (1320 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr16 +
      ((-858 : ℂ)) * hr17 +
      ((218 : ℂ) + (-840 : ℂ)*z^1 + (-528 : ℂ)*z^2 + (198 : ℂ)*z^3) * hr19 +
      ((-360 : ℂ) + (396 : ℂ)*z^1) * hr20 +
      ((756 : ℂ) + (-396 : ℂ)*z^1) * hr21 +
      ((198 : ℂ) + (1452 : ℂ)*z^1 + (-396 : ℂ)*z^2) * hr22 +
      ((-924 : ℂ)*z^1) * hr23 +
      ((840 : ℂ)) * hr24 +
      ((-756 : ℂ) + (-226 : ℂ)*z^1) * hr25 +
      ((840 : ℂ)) * hr26 +
      ((-3928 : ℂ)) * hr27 +
      ((-708 : ℂ) + (672 : ℂ)*z^1 + (-924 : ℂ)*z^2 + (198 : ℂ)*z^3) * hr29 +
      ((1069 : ℂ)) * hr30 +
      ((-756 : ℂ)) * hr31 +
      ((4684 : ℂ)) * hr32 +
      ((-396 : ℂ)) * hr34 +
      ((-360 : ℂ) + (-360 : ℂ)*z^1 + (396 : ℂ)*z^2) * hr39 +
      ((-756 : ℂ)*z^1) * hr40 +
      ((756 : ℂ)) * hr42 +
      ((756 : ℂ)) * hr43 +
      ((360 : ℂ) + (-1848 : ℂ)*z^1 + (396 : ℂ)*z^2) * hr48 +
      ((840 : ℂ)*z^1) * hr50 +
      ((-840 : ℂ)) * hr51 +
      ((840 : ℂ)*z^1) * hr52 +
      ((-840 : ℂ)) * hr54 +
      ((-198 : ℂ)*z^3) * ha0
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_post_2 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    ((1 : ℂ))*m 2 + ((-1 : ℂ)*z^3)*m 26 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr2 := h 0 4
  rw [globalLinear6_row_2] at hr2
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr11 := h 1 6
  rw [globalLinear6_row_11] at hr11
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr20 := h 1 15
  rw [globalLinear6_row_20] at hr20
  have hr21 := h 1 16
  rw [globalLinear6_row_21] at hr21
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr23 := h 4 0
  rw [globalLinear6_row_23] at hr23
  have hr24 := h 4 1
  rw [globalLinear6_row_24] at hr24
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr26 := h 4 3
  rw [globalLinear6_row_26] at hr26
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr31 := h 4 8
  rw [globalLinear6_row_31] at hr31
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr39 := h 4 17
  rw [globalLinear6_row_39] at hr39
  have hr40 := h 6 0
  rw [globalLinear6_row_40] at hr40
  have hr42 := h 6 2
  rw [globalLinear6_row_42] at hr42
  have hr43 := h 6 3
  rw [globalLinear6_row_43] at hr43
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have hr50 := h 12 0
  rw [globalLinear6_row_50] at hr50
  have hr51 := h 12 1
  rw [globalLinear6_row_51] at hr51
  have hr52 := h 12 2
  rw [globalLinear6_row_52] at hr52
  have hr54 := h 12 6
  rw [globalLinear6_row_54] at hr54
  have he : ((-22 : ℂ)*z^1) * (((1 : ℂ))*m 2 + ((-1 : ℂ)*z^3)*m 26) = 0 := by
    linear_combination
      ((-11 : ℂ) + (-8 : ℂ)*z^1 + (-24 : ℂ)*z^2) * hr0 +
      ((22 : ℂ) + (34 : ℂ)*z^1) * hr1 +
      ((14 : ℂ)) * hr2 +
      ((8 : ℂ)*z^1 + (48 : ℂ)*z^2) * hr5 +
      ((58 : ℂ) + (-66 : ℂ)*z^1 + (-54 : ℂ)*z^2) * hr6 +
      ((-90 : ℂ) + (9 : ℂ)*z^1 + (60 : ℂ)*z^2) * hr7 +
      ((-69 : ℂ) + (2 : ℂ)*z^1 + (76 : ℂ)*z^2) * hr8 +
      ((-22 : ℂ) + (-22 : ℂ)*z^1) * hr9 +
      ((30 : ℂ) + (46 : ℂ)*z^1 + (22 : ℂ)*z^2) * hr10 +
      ((-6 : ℂ)) * hr11 +
      ((30 : ℂ) + (46 : ℂ)*z^1 + (22 : ℂ)*z^2) * hr12 +
      ((-3 : ℂ) + (30 : ℂ)*z^1 + (-22 : ℂ)*z^2) * hr13 +
      ((14 : ℂ) + (24 : ℂ)*z^1 + (22 : ℂ)*z^2) * hr14 +
      ((-30 : ℂ) + (-46 : ℂ)*z^1 + (-22 : ℂ)*z^2) * hr15 +
      ((-2 : ℂ)*z^1 + (-22 : ℂ)*z^2) * hr16 +
      ((7 : ℂ) + (14 : ℂ)*z^1 + (22 : ℂ)*z^2) * hr19 +
      ((6 : ℂ)) * hr20 +
      ((-6 : ℂ)) * hr21 +
      ((-22 : ℂ) + (-44 : ℂ)*z^1) * hr22 +
      ((22 : ℂ)*z^1) * hr23 +
      ((-14 : ℂ)) * hr24 +
      ((6 : ℂ) + (21 : ℂ)*z^1) * hr25 +
      ((-14 : ℂ)) * hr26 +
      ((119 : ℂ)) * hr27 +
      ((36 : ℂ) + (46 : ℂ)*z^1 + (22 : ℂ)*z^2) * hr29 +
      ((-150 : ℂ)) * hr30 +
      ((6 : ℂ)) * hr31 +
      ((-125 : ℂ)) * hr32 +
      ((-16 : ℂ) + (6 : ℂ)*z^1) * hr39 +
      ((6 : ℂ)*z^1) * hr40 +
      ((-6 : ℂ)) * hr42 +
      ((-6 : ℂ)) * hr43 +
      ((16 : ℂ) + (44 : ℂ)*z^1) * hr48 +
      ((-14 : ℂ)*z^1) * hr50 +
      ((14 : ℂ)) * hr51 +
      ((-14 : ℂ)*z^1) * hr52 +
      ((14 : ℂ)) * hr54 +
      ((22 : ℂ)*z^3) * ha0
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_post_3 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    ((1 : ℂ))*m 3 + ((-1 : ℂ)*z^3)*m 26 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have he : ((-2 : ℂ)*z^0) * (((1 : ℂ))*m 3 + ((-1 : ℂ)*z^3)*m 26) = 0 := by
    linear_combination
      ((1 : ℂ)) * hr0 +
      ((-3 : ℂ)) * hr6 +
      ((6 : ℂ)) * hr7 +
      ((3 : ℂ)) * hr8 +
      ((-6 : ℂ)) * hr27 +
      ((9 : ℂ)) * hr30 +
      ((6 : ℂ)) * hr32 +
      ((-2 : ℂ)*z^3) * ha0
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_post_4 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (_ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    ((1 : ℂ))*m 4 + ((1 : ℂ))*m 24 + ((1 : ℂ) + (-1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 26 + ((-1 : ℂ))*m 27 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr2 := h 0 4
  rw [globalLinear6_row_2] at hr2
  have hr3 := h 0 6
  rw [globalLinear6_row_3] at hr3
  have hr4 := h 0 12
  rw [globalLinear6_row_4] at hr4
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr11 := h 1 6
  rw [globalLinear6_row_11] at hr11
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr17 := h 1 12
  rw [globalLinear6_row_17] at hr17
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr20 := h 1 15
  rw [globalLinear6_row_20] at hr20
  have hr21 := h 1 16
  rw [globalLinear6_row_21] at hr21
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr23 := h 4 0
  rw [globalLinear6_row_23] at hr23
  have hr24 := h 4 1
  rw [globalLinear6_row_24] at hr24
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr26 := h 4 3
  rw [globalLinear6_row_26] at hr26
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr31 := h 4 8
  rw [globalLinear6_row_31] at hr31
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr34 := h 4 12
  rw [globalLinear6_row_34] at hr34
  have hr39 := h 4 17
  rw [globalLinear6_row_39] at hr39
  have hr40 := h 6 0
  rw [globalLinear6_row_40] at hr40
  have hr42 := h 6 2
  rw [globalLinear6_row_42] at hr42
  have hr43 := h 6 3
  rw [globalLinear6_row_43] at hr43
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have hr50 := h 12 0
  rw [globalLinear6_row_50] at hr50
  have hr51 := h 12 1
  rw [globalLinear6_row_51] at hr51
  have hr52 := h 12 2
  rw [globalLinear6_row_52] at hr52
  have hr54 := h 12 6
  rw [globalLinear6_row_54] at hr54
  have he : ((99 : ℂ)*z^3) * (((1 : ℂ))*m 4 + ((1 : ℂ))*m 24 + ((1 : ℂ) + (-1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 26 + ((-1 : ℂ))*m 27) = 0 := by
    linear_combination
      ((698 : ℂ)*z^1 + (-414 : ℂ)*z^2 + (165 : ℂ)*z^3) * hr0 +
      ((-1045 : ℂ) + (471 : ℂ)*z^1 + (-495 : ℂ)*z^2) * hr1 +
      ((159 : ℂ) + (396 : ℂ)*z^1) * hr2 +
      ((198 : ℂ) + (99 : ℂ)*z^1) * hr3 +
      ((-231 : ℂ)) * hr4 +
      ((-1402 : ℂ)*z^1 + (828 : ℂ)*z^2 + (-330 : ℂ)*z^3) * hr5 +
      ((2271 : ℂ) + (374 : ℂ)*z^1 + (-288 : ℂ)*z^2 + (-99 : ℂ)*z^3) * hr6 +
      ((807 : ℂ) + (-502 : ℂ)*z^1 + (936 : ℂ)*z^2 + (-99 : ℂ)*z^3) * hr7 +
      ((105 : ℂ) + (-653 : ℂ)*z^1 + (1146 : ℂ)*z^2) * hr8 +
      ((-330 : ℂ)*z^1 + (99 : ℂ)*z^2) * hr9 +
      ((-456 : ℂ) + (-345 : ℂ)*z^1 + (363 : ℂ)*z^2 + (-99 : ℂ)*z^3) * hr10 +
      ((-351 : ℂ) + (198 : ℂ)*z^1) * hr11 +
      ((-456 : ℂ) + (-345 : ℂ)*z^1 + (363 : ℂ)*z^2 + (-99 : ℂ)*z^3) * hr12 +
      ((-1325 : ℂ) + (-192 : ℂ)*z^1 + (-363 : ℂ)*z^2 + (99 : ℂ)*z^3) * hr13 +
      ((-6 : ℂ) + (-1071 : ℂ)*z^1 + (462 : ℂ)*z^2 + (-99 : ℂ)*z^3) * hr14 +
      ((258 : ℂ) + (345 : ℂ)*z^1 + (-363 : ℂ)*z^2 + (99 : ℂ)*z^3) * hr15 +
      ((198 : ℂ) + (1005 : ℂ)*z^1 + (-561 : ℂ)*z^2 + (99 : ℂ)*z^3) * hr16 +
      ((33 : ℂ)) * hr17 +
      ((8 : ℂ) + (357 : ℂ)*z^1 + (165 : ℂ)*z^2 + (-99 : ℂ)*z^3) * hr19 +
      ((153 : ℂ) + (-297 : ℂ)*z^1) * hr20 +
      ((-351 : ℂ) + (198 : ℂ)*z^1) * hr21 +
      ((-528 : ℂ)*z^1 + (198 : ℂ)*z^2) * hr22 +
      ((363 : ℂ)*z^1) * hr23 +
      ((-357 : ℂ)) * hr24 +
      ((351 : ℂ) + (167 : ℂ)*z^1) * hr25 +
      ((-357 : ℂ)) * hr26 +
      ((1577 : ℂ)) * hr27 +
      ((-105 : ℂ) + (-543 : ℂ)*z^1 + (363 : ℂ)*z^2 + (-99 : ℂ)*z^3) * hr29 +
      ((289 : ℂ)) * hr30 +
      ((351 : ℂ)) * hr31 +
      ((-1928 : ℂ)) * hr32 +
      ((198 : ℂ)) * hr34 +
      ((351 : ℂ) + (153 : ℂ)*z^1 + (-198 : ℂ)*z^2) * hr39 +
      ((351 : ℂ)*z^1) * hr40 +
      ((-351 : ℂ)) * hr42 +
      ((-351 : ℂ)) * hr43 +
      ((-351 : ℂ) + (726 : ℂ)*z^1 + (-198 : ℂ)*z^2) * hr48 +
      ((-357 : ℂ)*z^1) * hr50 +
      ((357 : ℂ)) * hr51 +
      ((-357 : ℂ)*z^1) * hr52 +
      ((357 : ℂ)) * hr54
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_post_5 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    ((1 : ℂ))*m 5 + ((-1 : ℂ)*z^2)*m 26 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr2 := h 0 4
  rw [globalLinear6_row_2] at hr2
  have hr3 := h 0 6
  rw [globalLinear6_row_3] at hr3
  have hr4 := h 0 12
  rw [globalLinear6_row_4] at hr4
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr11 := h 1 6
  rw [globalLinear6_row_11] at hr11
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr17 := h 1 12
  rw [globalLinear6_row_17] at hr17
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr20 := h 1 15
  rw [globalLinear6_row_20] at hr20
  have hr21 := h 1 16
  rw [globalLinear6_row_21] at hr21
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr23 := h 4 0
  rw [globalLinear6_row_23] at hr23
  have hr24 := h 4 1
  rw [globalLinear6_row_24] at hr24
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr26 := h 4 3
  rw [globalLinear6_row_26] at hr26
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr31 := h 4 8
  rw [globalLinear6_row_31] at hr31
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr34 := h 4 12
  rw [globalLinear6_row_34] at hr34
  have hr39 := h 4 17
  rw [globalLinear6_row_39] at hr39
  have hr40 := h 6 0
  rw [globalLinear6_row_40] at hr40
  have hr42 := h 6 2
  rw [globalLinear6_row_42] at hr42
  have hr43 := h 6 3
  rw [globalLinear6_row_43] at hr43
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have hr50 := h 12 0
  rw [globalLinear6_row_50] at hr50
  have hr51 := h 12 1
  rw [globalLinear6_row_51] at hr51
  have hr52 := h 12 2
  rw [globalLinear6_row_52] at hr52
  have hr54 := h 12 6
  rw [globalLinear6_row_54] at hr54
  have he : ((-198 : ℂ)*z^3) * (((1 : ℂ))*m 5 + ((-1 : ℂ)*z^2)*m 26) = 0 := by
    linear_combination
      ((99 : ℂ) + (-1324 : ℂ)*z^1 + (1044 : ℂ)*z^2 + (-330 : ℂ)*z^3) * hr0 +
      ((1892 : ℂ) + (-1248 : ℂ)*z^1 + (990 : ℂ)*z^2) * hr1 +
      ((-444 : ℂ) + (-1584 : ℂ)*z^1) * hr2 +
      ((-396 : ℂ)) * hr3 +
      ((1254 : ℂ)) * hr4 +
      ((2732 : ℂ)*z^1 + (-2088 : ℂ)*z^2 + (660 : ℂ)*z^3) * hr5 +
      ((-4965 : ℂ) + (44 : ℂ)*z^1 + (1062 : ℂ)*z^2 + (198 : ℂ)*z^3) * hr6 +
      ((-12 : ℂ) + (626 : ℂ)*z^1 + (-2412 : ℂ)*z^2 + (198 : ℂ)*z^3) * hr7 +
      ((1203 : ℂ) + (892 : ℂ)*z^1 + (-2976 : ℂ)*z^2) * hr8 +
      ((396 : ℂ) + (1254 : ℂ)*z^1 + (-198 : ℂ)*z^2) * hr9 +
      ((-150 : ℂ) + (276 : ℂ)*z^1 + (-924 : ℂ)*z^2 + (198 : ℂ)*z^3) * hr10 +
      ((756 : ℂ) + (-396 : ℂ)*z^1) * hr11 +
      ((48 : ℂ) + (276 : ℂ)*z^1 + (-924 : ℂ)*z^2 + (198 : ℂ)*z^3) * hr12 +
      ((1786 : ℂ) + (312 : ℂ)*z^1 + (924 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr13 +
      ((-312 : ℂ) + (1926 : ℂ)*z^1 + (-1122 : ℂ)*z^2 + (198 : ℂ)*z^3) * hr14 +
      ((348 : ℂ) + (-276 : ℂ)*z^1 + (924 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr15 +
      ((-396 : ℂ) + (-1596 : ℂ)*z^1 + (1320 : ℂ)*z^2 + (-198 : ℂ)*z^3) * hr16 +
      ((-858 : ℂ)) * hr17 +
      ((218 : ℂ) + (-840 : ℂ)*z^1 + (-528 : ℂ)*z^2 + (198 : ℂ)*z^3) * hr19 +
      ((-360 : ℂ) + (396 : ℂ)*z^1) * hr20 +
      ((756 : ℂ) + (-396 : ℂ)*z^1) * hr21 +
      ((198 : ℂ) + (1452 : ℂ)*z^1 + (-396 : ℂ)*z^2) * hr22 +
      ((-924 : ℂ)*z^1) * hr23 +
      ((840 : ℂ)) * hr24 +
      ((-756 : ℂ) + (-226 : ℂ)*z^1) * hr25 +
      ((840 : ℂ)) * hr26 +
      ((-4324 : ℂ)) * hr27 +
      ((-708 : ℂ) + (672 : ℂ)*z^1 + (-924 : ℂ)*z^2 + (198 : ℂ)*z^3) * hr29 +
      ((1267 : ℂ)) * hr30 +
      ((-756 : ℂ)) * hr31 +
      ((4882 : ℂ)) * hr32 +
      ((-396 : ℂ)) * hr34 +
      ((-360 : ℂ) + (-360 : ℂ)*z^1 + (396 : ℂ)*z^2) * hr39 +
      ((-756 : ℂ)*z^1) * hr40 +
      ((756 : ℂ)) * hr42 +
      ((756 : ℂ)) * hr43 +
      ((360 : ℂ) + (-1848 : ℂ)*z^1 + (396 : ℂ)*z^2) * hr48 +
      ((840 : ℂ)*z^1) * hr50 +
      ((-840 : ℂ)) * hr51 +
      ((840 : ℂ)*z^1) * hr52 +
      ((-840 : ℂ)) * hr54 +
      ((-198 : ℂ)*z^3) * ha0
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_post_6 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (_ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    ((1 : ℂ))*m 6 + ((-1 : ℂ)*z^2)*m 26 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr2 := h 0 4
  rw [globalLinear6_row_2] at hr2
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr11 := h 1 6
  rw [globalLinear6_row_11] at hr11
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr20 := h 1 15
  rw [globalLinear6_row_20] at hr20
  have hr21 := h 1 16
  rw [globalLinear6_row_21] at hr21
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr23 := h 4 0
  rw [globalLinear6_row_23] at hr23
  have hr24 := h 4 1
  rw [globalLinear6_row_24] at hr24
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr26 := h 4 3
  rw [globalLinear6_row_26] at hr26
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr31 := h 4 8
  rw [globalLinear6_row_31] at hr31
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr39 := h 4 17
  rw [globalLinear6_row_39] at hr39
  have hr40 := h 6 0
  rw [globalLinear6_row_40] at hr40
  have hr42 := h 6 2
  rw [globalLinear6_row_42] at hr42
  have hr43 := h 6 3
  rw [globalLinear6_row_43] at hr43
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have hr50 := h 12 0
  rw [globalLinear6_row_50] at hr50
  have hr51 := h 12 1
  rw [globalLinear6_row_51] at hr51
  have hr52 := h 12 2
  rw [globalLinear6_row_52] at hr52
  have hr54 := h 12 6
  rw [globalLinear6_row_54] at hr54
  have he : ((-33 : ℂ)*z^2) * (((1 : ℂ))*m 6 + ((-1 : ℂ)*z^2)*m 26) = 0 := by
    linear_combination
      ((10 : ℂ)*z^1 + (-36 : ℂ)*z^2) * hr0 +
      ((-11 : ℂ) + (51 : ℂ)*z^1) * hr1 +
      ((21 : ℂ)) * hr2 +
      ((-32 : ℂ)*z^1 + (72 : ℂ)*z^2) * hr5 +
      ((87 : ℂ) + (-11 : ℂ)*z^1 + (-81 : ℂ)*z^2) * hr6 +
      ((63 : ℂ) + (-80 : ℂ)*z^1 + (90 : ℂ)*z^2) * hr7 +
      ((45 : ℂ) + (-118 : ℂ)*z^1 + (114 : ℂ)*z^2) * hr8 +
      ((-33 : ℂ)*z^1) * hr9 +
      ((-54 : ℂ) + (36 : ℂ)*z^1 + (33 : ℂ)*z^2) * hr10 +
      ((-9 : ℂ)) * hr11 +
      ((-54 : ℂ) + (36 : ℂ)*z^1 + (33 : ℂ)*z^2) * hr12 +
      ((-109 : ℂ) + (78 : ℂ)*z^1 + (-33 : ℂ)*z^2) * hr13 +
      ((-45 : ℂ) + (3 : ℂ)*z^1 + (33 : ℂ)*z^2) * hr14 +
      ((54 : ℂ) + (-36 : ℂ)*z^1 + (-33 : ℂ)*z^2) * hr15 +
      ((33 : ℂ) + (30 : ℂ)*z^1 + (-33 : ℂ)*z^2) * hr16 +
      ((49 : ℂ) + (-12 : ℂ)*z^1 + (33 : ℂ)*z^2) * hr19 +
      ((9 : ℂ)) * hr20 +
      ((-9 : ℂ)) * hr21 +
      ((33 : ℂ) + (-66 : ℂ)*z^1) * hr22 +
      ((33 : ℂ)*z^1) * hr23 +
      ((-21 : ℂ)) * hr24 +
      ((9 : ℂ) + (37 : ℂ)*z^1) * hr25 +
      ((-21 : ℂ)) * hr26 +
      ((85 : ℂ)) * hr27 +
      ((-45 : ℂ) + (36 : ℂ)*z^1 + (33 : ℂ)*z^2) * hr29 +
      ((17 : ℂ)) * hr30 +
      ((9 : ℂ)) * hr31 +
      ((-94 : ℂ)) * hr32 +
      ((9 : ℂ) + (9 : ℂ)*z^1) * hr39 +
      ((9 : ℂ)*z^1) * hr40 +
      ((-9 : ℂ)) * hr42 +
      ((-9 : ℂ)) * hr43 +
      ((-42 : ℂ) + (66 : ℂ)*z^1) * hr48 +
      ((-21 : ℂ)*z^1) * hr50 +
      ((21 : ℂ)) * hr51 +
      ((12 : ℂ)*z^1) * hr52 +
      ((-12 : ℂ)) * hr54
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_post_7 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (_ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    ((1 : ℂ))*m 7 + ((-1 : ℂ)*z^2)*m 26 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr23 := h 4 0
  rw [globalLinear6_row_23] at hr23
  have hr24 := h 4 1
  rw [globalLinear6_row_24] at hr24
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr26 := h 4 3
  rw [globalLinear6_row_26] at hr26
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have hr50 := h 12 0
  rw [globalLinear6_row_50] at hr50
  have hr51 := h 12 1
  rw [globalLinear6_row_51] at hr51
  have he : ((-3 : ℂ)*z^1) * (((1 : ℂ))*m 7 + ((-1 : ℂ)*z^2)*m 26) = 0 := by
    linear_combination
      ((-2 : ℂ)*z^1) * hr0 +
      ((4 : ℂ)) * hr1 +
      ((7 : ℂ)*z^1) * hr5 +
      ((-9 : ℂ) + (-5 : ℂ)*z^1) * hr6 +
      ((-6 : ℂ) + (7 : ℂ)*z^1) * hr7 +
      ((-6 : ℂ) + (8 : ℂ)*z^1) * hr8 +
      ((-3 : ℂ)) * hr9 +
      ((6 : ℂ) + (3 : ℂ)*z^1) * hr10 +
      ((6 : ℂ) + (3 : ℂ)*z^1) * hr12 +
      ((8 : ℂ) + (-3 : ℂ)*z^1) * hr13 +
      ((3 : ℂ) + (3 : ℂ)*z^1) * hr14 +
      ((-6 : ℂ) + (-3 : ℂ)*z^1) * hr15 +
      ((-3 : ℂ)*z^1) * hr16 +
      ((-2 : ℂ) + (3 : ℂ)*z^1) * hr19 +
      ((-6 : ℂ)) * hr22 +
      ((-6 : ℂ)*z^1) * hr23 +
      ((3 : ℂ)) * hr24 +
      ((-2 : ℂ)*z^1) * hr25 +
      ((3 : ℂ)) * hr26 +
      ((-5 : ℂ)) * hr27 +
      ((6 : ℂ) + (3 : ℂ)*z^1) * hr29 +
      ((-4 : ℂ)) * hr30 +
      ((5 : ℂ)) * hr32 +
      ((6 : ℂ)) * hr48 +
      ((3 : ℂ)*z^1) * hr50 +
      ((-3 : ℂ)) * hr51
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_post_8 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (_ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    ((1 : ℂ))*m 8 + ((-1 : ℂ))*m 24 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 26 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr2 := h 0 4
  rw [globalLinear6_row_2] at hr2
  have hr3 := h 0 6
  rw [globalLinear6_row_3] at hr3
  have hr4 := h 0 12
  rw [globalLinear6_row_4] at hr4
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr11 := h 1 6
  rw [globalLinear6_row_11] at hr11
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr17 := h 1 12
  rw [globalLinear6_row_17] at hr17
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr20 := h 1 15
  rw [globalLinear6_row_20] at hr20
  have hr21 := h 1 16
  rw [globalLinear6_row_21] at hr21
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr23 := h 4 0
  rw [globalLinear6_row_23] at hr23
  have hr24 := h 4 1
  rw [globalLinear6_row_24] at hr24
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr26 := h 4 3
  rw [globalLinear6_row_26] at hr26
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr31 := h 4 8
  rw [globalLinear6_row_31] at hr31
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr34 := h 4 12
  rw [globalLinear6_row_34] at hr34
  have hr39 := h 4 17
  rw [globalLinear6_row_39] at hr39
  have hr40 := h 6 0
  rw [globalLinear6_row_40] at hr40
  have hr42 := h 6 2
  rw [globalLinear6_row_42] at hr42
  have hr43 := h 6 3
  rw [globalLinear6_row_43] at hr43
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have hr50 := h 12 0
  rw [globalLinear6_row_50] at hr50
  have hr51 := h 12 1
  rw [globalLinear6_row_51] at hr51
  have hr52 := h 12 2
  rw [globalLinear6_row_52] at hr52
  have hr54 := h 12 6
  rw [globalLinear6_row_54] at hr54
  have he : ((99 : ℂ)*z^3) * (((1 : ℂ))*m 8 + ((-1 : ℂ))*m 24 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 26) = 0 := by
    linear_combination
      ((659 : ℂ)*z^1 + (-630 : ℂ)*z^2 + (165 : ℂ)*z^3) * hr0 +
      ((-913 : ℂ) + (777 : ℂ)*z^1 + (-495 : ℂ)*z^2) * hr1 +
      ((285 : ℂ) + (792 : ℂ)*z^1) * hr2 +
      ((198 : ℂ)) * hr3 +
      ((-627 : ℂ)) * hr4 +
      ((-1396 : ℂ)*z^1 + (1260 : ℂ)*z^2 + (-330 : ℂ)*z^3) * hr5 +
      ((2793 : ℂ) + (11 : ℂ)*z^1 + (-774 : ℂ)*z^2 + (-99 : ℂ)*z^3) * hr6 +
      ((987 : ℂ) + (-685 : ℂ)*z^1 + (1476 : ℂ)*z^2 + (-99 : ℂ)*z^3) * hr7 +
      ((177 : ℂ) + (-965 : ℂ)*z^1 + (1830 : ℂ)*z^2) * hr8 +
      ((99 : ℂ) + (-924 : ℂ)*z^1 + (99 : ℂ)*z^2) * hr9 +
      ((-582 : ℂ) + (-30 : ℂ)*z^1 + (561 : ℂ)*z^2 + (-99 : ℂ)*z^3) * hr10 +
      ((-405 : ℂ) + (198 : ℂ)*z^1) * hr11 +
      ((-582 : ℂ) + (-30 : ℂ)*z^1 + (561 : ℂ)*z^2 + (-99 : ℂ)*z^3) * hr12 +
      ((-1979 : ℂ) + (177 : ℂ)*z^1 + (-561 : ℂ)*z^2 + (99 : ℂ)*z^3) * hr13 +
      ((-177 : ℂ) + (-954 : ℂ)*z^1 + (660 : ℂ)*z^2 + (-99 : ℂ)*z^3) * hr14 +
      ((384 : ℂ) + (30 : ℂ)*z^1 + (-561 : ℂ)*z^2 + (99 : ℂ)*z^3) * hr15 +
      ((198 : ℂ) + (1086 : ℂ)*z^1 + (-759 : ℂ)*z^2 + (99 : ℂ)*z^3) * hr16 +
      ((429 : ℂ)) * hr17 +
      ((302 : ℂ) + (384 : ℂ)*z^1 + (363 : ℂ)*z^2 + (-99 : ℂ)*z^3) * hr19 +
      ((207 : ℂ) + (-99 : ℂ)*z^1) * hr20 +
      ((-405 : ℂ) + (198 : ℂ)*z^1) * hr21 +
      ((-924 : ℂ)*z^1 + (198 : ℂ)*z^2) * hr22 +
      ((561 : ℂ)*z^1) * hr23 +
      ((-483 : ℂ)) * hr24 +
      ((405 : ℂ) + (587 : ℂ)*z^1) * hr25 +
      ((-483 : ℂ)) * hr26 +
      ((2285 : ℂ)) * hr27 +
      ((-177 : ℂ) + (-228 : ℂ)*z^1 + (561 : ℂ)*z^2 + (-99 : ℂ)*z^3) * hr29 +
      ((-5 : ℂ)) * hr30 +
      ((405 : ℂ)) * hr31 +
      ((-2690 : ℂ)) * hr32 +
      ((198 : ℂ)) * hr34 +
      ((405 : ℂ) + (207 : ℂ)*z^1 + (-198 : ℂ)*z^2) * hr39 +
      ((405 : ℂ)*z^1) * hr40 +
      ((-405 : ℂ)) * hr42 +
      ((-405 : ℂ)) * hr43 +
      ((-405 : ℂ) + (1122 : ℂ)*z^1 + (-198 : ℂ)*z^2) * hr48 +
      ((-483 : ℂ)*z^1) * hr50 +
      ((483 : ℂ)) * hr51 +
      ((-483 : ℂ)*z^1) * hr52 +
      ((483 : ℂ)) * hr54
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_post_9 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    ((1 : ℂ))*m 9 + ((-1 : ℂ)*z^1)*m 26 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr2 := h 0 4
  rw [globalLinear6_row_2] at hr2
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr11 := h 1 6
  rw [globalLinear6_row_11] at hr11
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr20 := h 1 15
  rw [globalLinear6_row_20] at hr20
  have hr21 := h 1 16
  rw [globalLinear6_row_21] at hr21
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr23 := h 4 0
  rw [globalLinear6_row_23] at hr23
  have hr24 := h 4 1
  rw [globalLinear6_row_24] at hr24
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr26 := h 4 3
  rw [globalLinear6_row_26] at hr26
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr31 := h 4 8
  rw [globalLinear6_row_31] at hr31
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr39 := h 4 17
  rw [globalLinear6_row_39] at hr39
  have hr40 := h 6 0
  rw [globalLinear6_row_40] at hr40
  have hr42 := h 6 2
  rw [globalLinear6_row_42] at hr42
  have hr43 := h 6 3
  rw [globalLinear6_row_43] at hr43
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have hr50 := h 12 0
  rw [globalLinear6_row_50] at hr50
  have hr51 := h 12 1
  rw [globalLinear6_row_51] at hr51
  have hr52 := h 12 2
  rw [globalLinear6_row_52] at hr52
  have hr54 := h 12 6
  rw [globalLinear6_row_54] at hr54
  have he : ((-22 : ℂ)*z^3) * (((1 : ℂ))*m 9 + ((-1 : ℂ)*z^1)*m 26) = 0 := by
    linear_combination
      ((-11 : ℂ) + (-8 : ℂ)*z^1 + (-24 : ℂ)*z^2) * hr0 +
      ((22 : ℂ) + (34 : ℂ)*z^1) * hr1 +
      ((14 : ℂ)) * hr2 +
      ((8 : ℂ)*z^1 + (48 : ℂ)*z^2) * hr5 +
      ((80 : ℂ) + (-66 : ℂ)*z^1 + (-54 : ℂ)*z^2) * hr6 +
      ((-90 : ℂ) + (9 : ℂ)*z^1 + (60 : ℂ)*z^2) * hr7 +
      ((-91 : ℂ) + (2 : ℂ)*z^1 + (76 : ℂ)*z^2) * hr8 +
      ((-22 : ℂ) + (-22 : ℂ)*z^1) * hr9 +
      ((52 : ℂ) + (46 : ℂ)*z^1 + (22 : ℂ)*z^2) * hr10 +
      ((-6 : ℂ)) * hr11 +
      ((30 : ℂ) + (46 : ℂ)*z^1 + (22 : ℂ)*z^2) * hr12 +
      ((-25 : ℂ) + (30 : ℂ)*z^1 + (-22 : ℂ)*z^2) * hr13 +
      ((14 : ℂ) + (24 : ℂ)*z^1 + (22 : ℂ)*z^2) * hr14 +
      ((-30 : ℂ) + (-46 : ℂ)*z^1 + (-22 : ℂ)*z^2) * hr15 +
      ((-2 : ℂ)*z^1 + (-22 : ℂ)*z^2) * hr16 +
      ((7 : ℂ) + (14 : ℂ)*z^1 + (22 : ℂ)*z^2) * hr19 +
      ((6 : ℂ)) * hr20 +
      ((-6 : ℂ)) * hr21 +
      ((-22 : ℂ) + (-44 : ℂ)*z^1) * hr22 +
      ((22 : ℂ)*z^1) * hr23 +
      ((-14 : ℂ)) * hr24 +
      ((6 : ℂ) + (21 : ℂ)*z^1) * hr25 +
      ((-14 : ℂ)) * hr26 +
      ((163 : ℂ)) * hr27 +
      ((36 : ℂ) + (46 : ℂ)*z^1 + (22 : ℂ)*z^2) * hr29 +
      ((-150 : ℂ)) * hr30 +
      ((6 : ℂ)) * hr31 +
      ((-169 : ℂ)) * hr32 +
      ((-16 : ℂ) + (6 : ℂ)*z^1) * hr39 +
      ((6 : ℂ)*z^1) * hr40 +
      ((-6 : ℂ)) * hr42 +
      ((-6 : ℂ)) * hr43 +
      ((16 : ℂ) + (44 : ℂ)*z^1) * hr48 +
      ((-14 : ℂ)*z^1) * hr50 +
      ((14 : ℂ)) * hr51 +
      ((-14 : ℂ)*z^1) * hr52 +
      ((14 : ℂ)) * hr54 +
      ((22 : ℂ)*z^3) * ha0
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_post_10 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (_ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    ((1 : ℂ))*m 10 + ((-1 : ℂ)*z^1)*m 26 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr23 := h 4 0
  rw [globalLinear6_row_23] at hr23
  have hr24 := h 4 1
  rw [globalLinear6_row_24] at hr24
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr26 := h 4 3
  rw [globalLinear6_row_26] at hr26
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have hr50 := h 12 0
  rw [globalLinear6_row_50] at hr50
  have hr51 := h 12 1
  rw [globalLinear6_row_51] at hr51
  have he : ((3 : ℂ)*z^2) * (((1 : ℂ))*m 10 + ((-1 : ℂ)*z^1)*m 26) = 0 := by
    linear_combination
      ((2 : ℂ)*z^1) * hr0 +
      ((-4 : ℂ)) * hr1 +
      ((-7 : ℂ)*z^1) * hr5 +
      ((9 : ℂ) + (5 : ℂ)*z^1) * hr6 +
      ((6 : ℂ) + (-7 : ℂ)*z^1) * hr7 +
      ((6 : ℂ) + (-8 : ℂ)*z^1) * hr8 +
      ((3 : ℂ)) * hr9 +
      ((-6 : ℂ) + (-3 : ℂ)*z^1) * hr10 +
      ((-6 : ℂ) + (-3 : ℂ)*z^1) * hr12 +
      ((-8 : ℂ) + (3 : ℂ)*z^1) * hr13 +
      ((-3 : ℂ) + (-3 : ℂ)*z^1) * hr14 +
      ((6 : ℂ) + (3 : ℂ)*z^1) * hr15 +
      ((3 : ℂ)*z^1) * hr16 +
      ((2 : ℂ) + (-3 : ℂ)*z^1) * hr19 +
      ((6 : ℂ)) * hr22 +
      ((6 : ℂ)*z^1) * hr23 +
      ((-3 : ℂ)) * hr24 +
      ((2 : ℂ)*z^1) * hr25 +
      ((-3 : ℂ)) * hr26 +
      ((2 : ℂ)) * hr27 +
      ((-6 : ℂ) + (-3 : ℂ)*z^1) * hr29 +
      ((4 : ℂ)) * hr30 +
      ((-2 : ℂ)) * hr32 +
      ((-6 : ℂ)) * hr48 +
      ((-3 : ℂ)*z^1) * hr50 +
      ((3 : ℂ)) * hr51
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_post_11 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (_h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0 := by
  have he : ((1 : ℂ)*z^0) * (((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26) = 0 := by
    linear_combination
      ((1 : ℂ)) * ha0
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_post_12 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (_ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    ((1 : ℂ))*m 12 + ((1 : ℂ))*m 24 + ((1 : ℂ) + (-1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 26 + ((-1 : ℂ))*m 27 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr2 := h 0 4
  rw [globalLinear6_row_2] at hr2
  have hr3 := h 0 6
  rw [globalLinear6_row_3] at hr3
  have hr4 := h 0 12
  rw [globalLinear6_row_4] at hr4
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr11 := h 1 6
  rw [globalLinear6_row_11] at hr11
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr17 := h 1 12
  rw [globalLinear6_row_17] at hr17
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr20 := h 1 15
  rw [globalLinear6_row_20] at hr20
  have hr21 := h 1 16
  rw [globalLinear6_row_21] at hr21
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr23 := h 4 0
  rw [globalLinear6_row_23] at hr23
  have hr24 := h 4 1
  rw [globalLinear6_row_24] at hr24
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr26 := h 4 3
  rw [globalLinear6_row_26] at hr26
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr31 := h 4 8
  rw [globalLinear6_row_31] at hr31
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr34 := h 4 12
  rw [globalLinear6_row_34] at hr34
  have hr39 := h 4 17
  rw [globalLinear6_row_39] at hr39
  have hr40 := h 6 0
  rw [globalLinear6_row_40] at hr40
  have hr42 := h 6 2
  rw [globalLinear6_row_42] at hr42
  have hr43 := h 6 3
  rw [globalLinear6_row_43] at hr43
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have hr50 := h 12 0
  rw [globalLinear6_row_50] at hr50
  have hr51 := h 12 1
  rw [globalLinear6_row_51] at hr51
  have hr52 := h 12 2
  rw [globalLinear6_row_52] at hr52
  have hr54 := h 12 6
  rw [globalLinear6_row_54] at hr54
  have he : ((99 : ℂ)*z^3) * (((1 : ℂ))*m 12 + ((1 : ℂ))*m 24 + ((1 : ℂ) + (-1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 26 + ((-1 : ℂ))*m 27) = 0 := by
    linear_combination
      ((731 : ℂ)*z^1 + (-414 : ℂ)*z^2 + (165 : ℂ)*z^3) * hr0 +
      ((-1111 : ℂ) + (471 : ℂ)*z^1 + (-495 : ℂ)*z^2) * hr1 +
      ((159 : ℂ) + (396 : ℂ)*z^1) * hr2 +
      ((198 : ℂ) + (99 : ℂ)*z^1) * hr3 +
      ((-231 : ℂ)) * hr4 +
      ((-1468 : ℂ)*z^1 + (828 : ℂ)*z^2 + (-330 : ℂ)*z^3) * hr5 +
      ((2271 : ℂ) + (407 : ℂ)*z^1 + (-288 : ℂ)*z^2 + (-99 : ℂ)*z^3) * hr6 +
      ((906 : ℂ) + (-469 : ℂ)*z^1 + (936 : ℂ)*z^2 + (-99 : ℂ)*z^3) * hr7 +
      ((204 : ℂ) + (-587 : ℂ)*z^1 + (1146 : ℂ)*z^2) * hr8 +
      ((-330 : ℂ)*z^1 + (99 : ℂ)*z^2) * hr9 +
      ((-555 : ℂ) + (-444 : ℂ)*z^1 + (363 : ℂ)*z^2 + (-99 : ℂ)*z^3) * hr10 +
      ((-252 : ℂ) + (198 : ℂ)*z^1) * hr11 +
      ((-555 : ℂ) + (-345 : ℂ)*z^1 + (363 : ℂ)*z^2 + (-99 : ℂ)*z^3) * hr12 +
      ((-1358 : ℂ) + (-291 : ℂ)*z^1 + (-363 : ℂ)*z^2 + (99 : ℂ)*z^3) * hr13 +
      ((-105 : ℂ) + (-1071 : ℂ)*z^1 + (462 : ℂ)*z^2 + (-99 : ℂ)*z^3) * hr14 +
      ((258 : ℂ) + (345 : ℂ)*z^1 + (-363 : ℂ)*z^2 + (99 : ℂ)*z^3) * hr15 +
      ((297 : ℂ) + (1005 : ℂ)*z^1 + (-561 : ℂ)*z^2 + (99 : ℂ)*z^3) * hr16 +
      ((33 : ℂ)) * hr17 +
      ((41 : ℂ) + (357 : ℂ)*z^1 + (165 : ℂ)*z^2 + (-99 : ℂ)*z^3) * hr19 +
      ((54 : ℂ) + (-297 : ℂ)*z^1) * hr20 +
      ((-351 : ℂ) + (198 : ℂ)*z^1) * hr21 +
      ((-528 : ℂ)*z^1 + (198 : ℂ)*z^2) * hr22 +
      ((363 : ℂ)*z^1) * hr23 +
      ((-357 : ℂ)) * hr24 +
      ((351 : ℂ) + (101 : ℂ)*z^1) * hr25 +
      ((-357 : ℂ)) * hr26 +
      ((1511 : ℂ)) * hr27 +
      ((-204 : ℂ) + (-642 : ℂ)*z^1 + (363 : ℂ)*z^2 + (-99 : ℂ)*z^3) * hr29 +
      ((454 : ℂ)) * hr30 +
      ((351 : ℂ)) * hr31 +
      ((-1862 : ℂ)) * hr32 +
      ((198 : ℂ)) * hr34 +
      ((351 : ℂ) + (153 : ℂ)*z^1 + (-198 : ℂ)*z^2) * hr39 +
      ((351 : ℂ)*z^1) * hr40 +
      ((-351 : ℂ)) * hr42 +
      ((-351 : ℂ)) * hr43 +
      ((-351 : ℂ) + (726 : ℂ)*z^1 + (-198 : ℂ)*z^2) * hr48 +
      ((-357 : ℂ)*z^1) * hr50 +
      ((357 : ℂ)) * hr51 +
      ((-357 : ℂ)*z^1) * hr52 +
      ((357 : ℂ)) * hr54
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_post_13 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (_ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    ((1 : ℂ))*m 13 + ((-1 : ℂ)*z^2)*m 26 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr2 := h 0 4
  rw [globalLinear6_row_2] at hr2
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr11 := h 1 6
  rw [globalLinear6_row_11] at hr11
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr20 := h 1 15
  rw [globalLinear6_row_20] at hr20
  have hr21 := h 1 16
  rw [globalLinear6_row_21] at hr21
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr23 := h 4 0
  rw [globalLinear6_row_23] at hr23
  have hr24 := h 4 1
  rw [globalLinear6_row_24] at hr24
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr26 := h 4 3
  rw [globalLinear6_row_26] at hr26
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr31 := h 4 8
  rw [globalLinear6_row_31] at hr31
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr39 := h 4 17
  rw [globalLinear6_row_39] at hr39
  have hr40 := h 6 0
  rw [globalLinear6_row_40] at hr40
  have hr42 := h 6 2
  rw [globalLinear6_row_42] at hr42
  have hr43 := h 6 3
  rw [globalLinear6_row_43] at hr43
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have hr50 := h 12 0
  rw [globalLinear6_row_50] at hr50
  have hr51 := h 12 1
  rw [globalLinear6_row_51] at hr51
  have hr52 := h 12 2
  rw [globalLinear6_row_52] at hr52
  have hr54 := h 12 6
  rw [globalLinear6_row_54] at hr54
  have he : ((33 : ℂ)*z^2) * (((1 : ℂ))*m 13 + ((-1 : ℂ)*z^2)*m 26) = 0 := by
    linear_combination
      ((-10 : ℂ)*z^1 + (36 : ℂ)*z^2) * hr0 +
      ((11 : ℂ) + (-51 : ℂ)*z^1) * hr1 +
      ((-21 : ℂ)) * hr2 +
      ((32 : ℂ)*z^1 + (-72 : ℂ)*z^2) * hr5 +
      ((-120 : ℂ) + (11 : ℂ)*z^1 + (81 : ℂ)*z^2) * hr6 +
      ((-63 : ℂ) + (80 : ℂ)*z^1 + (-90 : ℂ)*z^2) * hr7 +
      ((-45 : ℂ) + (118 : ℂ)*z^1 + (-114 : ℂ)*z^2) * hr8 +
      ((33 : ℂ)*z^1) * hr9 +
      ((54 : ℂ) + (-36 : ℂ)*z^1 + (-33 : ℂ)*z^2) * hr10 +
      ((9 : ℂ)) * hr11 +
      ((54 : ℂ) + (-36 : ℂ)*z^1 + (-33 : ℂ)*z^2) * hr12 +
      ((142 : ℂ) + (-78 : ℂ)*z^1 + (33 : ℂ)*z^2) * hr13 +
      ((12 : ℂ) + (-3 : ℂ)*z^1 + (-33 : ℂ)*z^2) * hr14 +
      ((-54 : ℂ) + (36 : ℂ)*z^1 + (33 : ℂ)*z^2) * hr15 +
      ((-30 : ℂ)*z^1 + (33 : ℂ)*z^2) * hr16 +
      ((-49 : ℂ) + (12 : ℂ)*z^1 + (-33 : ℂ)*z^2) * hr19 +
      ((-9 : ℂ)) * hr20 +
      ((9 : ℂ)) * hr21 +
      ((-33 : ℂ) + (66 : ℂ)*z^1) * hr22 +
      ((-33 : ℂ)*z^1) * hr23 +
      ((21 : ℂ)) * hr24 +
      ((-9 : ℂ) + (-70 : ℂ)*z^1) * hr25 +
      ((21 : ℂ)) * hr26 +
      ((-118 : ℂ)) * hr27 +
      ((45 : ℂ) + (-36 : ℂ)*z^1 + (-33 : ℂ)*z^2) * hr29 +
      ((16 : ℂ)) * hr30 +
      ((-9 : ℂ)) * hr31 +
      ((127 : ℂ)) * hr32 +
      ((-9 : ℂ) + (-9 : ℂ)*z^1) * hr39 +
      ((-9 : ℂ)*z^1) * hr40 +
      ((9 : ℂ)) * hr42 +
      ((9 : ℂ)) * hr43 +
      ((42 : ℂ) + (-66 : ℂ)*z^1) * hr48 +
      ((21 : ℂ)*z^1) * hr50 +
      ((-21 : ℂ)) * hr51 +
      ((21 : ℂ)*z^1) * hr52 +
      ((-21 : ℂ)) * hr54
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_post_14 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (_ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    ((1 : ℂ))*m 14 + ((-1 : ℂ))*m 24 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 26 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr2 := h 0 4
  rw [globalLinear6_row_2] at hr2
  have hr3 := h 0 6
  rw [globalLinear6_row_3] at hr3
  have hr4 := h 0 12
  rw [globalLinear6_row_4] at hr4
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr11 := h 1 6
  rw [globalLinear6_row_11] at hr11
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr17 := h 1 12
  rw [globalLinear6_row_17] at hr17
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr20 := h 1 15
  rw [globalLinear6_row_20] at hr20
  have hr21 := h 1 16
  rw [globalLinear6_row_21] at hr21
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr23 := h 4 0
  rw [globalLinear6_row_23] at hr23
  have hr24 := h 4 1
  rw [globalLinear6_row_24] at hr24
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr26 := h 4 3
  rw [globalLinear6_row_26] at hr26
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr31 := h 4 8
  rw [globalLinear6_row_31] at hr31
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr34 := h 4 12
  rw [globalLinear6_row_34] at hr34
  have hr39 := h 4 17
  rw [globalLinear6_row_39] at hr39
  have hr40 := h 6 0
  rw [globalLinear6_row_40] at hr40
  have hr42 := h 6 2
  rw [globalLinear6_row_42] at hr42
  have hr43 := h 6 3
  rw [globalLinear6_row_43] at hr43
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have hr50 := h 12 0
  rw [globalLinear6_row_50] at hr50
  have hr51 := h 12 1
  rw [globalLinear6_row_51] at hr51
  have hr52 := h 12 2
  rw [globalLinear6_row_52] at hr52
  have hr54 := h 12 6
  rw [globalLinear6_row_54] at hr54
  have he : ((-99 : ℂ)*z^3) * (((1 : ℂ))*m 14 + ((-1 : ℂ))*m 24 + ((1 : ℂ)*z^1 + (-1 : ℂ)*z^2)*m 26) = 0 := by
    linear_combination
      ((-692 : ℂ)*z^1 + (630 : ℂ)*z^2 + (-165 : ℂ)*z^3) * hr0 +
      ((979 : ℂ) + (-777 : ℂ)*z^1 + (495 : ℂ)*z^2) * hr1 +
      ((-285 : ℂ) + (-792 : ℂ)*z^1) * hr2 +
      ((-198 : ℂ)) * hr3 +
      ((627 : ℂ)) * hr4 +
      ((1462 : ℂ)*z^1 + (-1260 : ℂ)*z^2 + (330 : ℂ)*z^3) * hr5 +
      ((-2793 : ℂ) + (-44 : ℂ)*z^1 + (774 : ℂ)*z^2 + (99 : ℂ)*z^3) * hr6 +
      ((-1086 : ℂ) + (652 : ℂ)*z^1 + (-1476 : ℂ)*z^2 + (99 : ℂ)*z^3) * hr7 +
      ((-276 : ℂ) + (899 : ℂ)*z^1 + (-1830 : ℂ)*z^2) * hr8 +
      ((-99 : ℂ) + (825 : ℂ)*z^1 + (-99 : ℂ)*z^2) * hr9 +
      ((681 : ℂ) + (129 : ℂ)*z^1 + (-561 : ℂ)*z^2 + (99 : ℂ)*z^3) * hr10 +
      ((306 : ℂ) + (-198 : ℂ)*z^1) * hr11 +
      ((681 : ℂ) + (129 : ℂ)*z^1 + (-561 : ℂ)*z^2 + (99 : ℂ)*z^3) * hr12 +
      ((2012 : ℂ) + (-78 : ℂ)*z^1 + (561 : ℂ)*z^2 + (-99 : ℂ)*z^3) * hr13 +
      ((276 : ℂ) + (1053 : ℂ)*z^1 + (-660 : ℂ)*z^2 + (99 : ℂ)*z^3) * hr14 +
      ((-384 : ℂ) + (-129 : ℂ)*z^1 + (561 : ℂ)*z^2 + (-99 : ℂ)*z^3) * hr15 +
      ((-297 : ℂ) + (-1086 : ℂ)*z^1 + (759 : ℂ)*z^2 + (-99 : ℂ)*z^3) * hr16 +
      ((-429 : ℂ)) * hr17 +
      ((-335 : ℂ) + (-384 : ℂ)*z^1 + (-363 : ℂ)*z^2 + (99 : ℂ)*z^3) * hr19 +
      ((-108 : ℂ) + (198 : ℂ)*z^1) * hr20 +
      ((405 : ℂ) + (-297 : ℂ)*z^1) * hr21 +
      ((924 : ℂ)*z^1 + (-198 : ℂ)*z^2) * hr22 +
      ((-561 : ℂ)*z^1) * hr23 +
      ((483 : ℂ)) * hr24 +
      ((-405 : ℂ) + (-521 : ℂ)*z^1) * hr25 +
      ((483 : ℂ)) * hr26 +
      ((-2219 : ℂ)) * hr27 +
      ((276 : ℂ) + (327 : ℂ)*z^1 + (-561 : ℂ)*z^2 + (99 : ℂ)*z^3) * hr29 +
      ((-160 : ℂ)) * hr30 +
      ((-405 : ℂ)) * hr31 +
      ((2624 : ℂ)) * hr32 +
      ((-198 : ℂ)) * hr34 +
      ((-405 : ℂ) + (-207 : ℂ)*z^1 + (198 : ℂ)*z^2) * hr39 +
      ((-405 : ℂ)*z^1) * hr40 +
      ((405 : ℂ)) * hr42 +
      ((405 : ℂ)) * hr43 +
      ((405 : ℂ) + (-1122 : ℂ)*z^1 + (198 : ℂ)*z^2) * hr48 +
      ((483 : ℂ)*z^1) * hr50 +
      ((-483 : ℂ)) * hr51 +
      ((483 : ℂ)*z^1) * hr52 +
      ((-483 : ℂ)) * hr54
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_post_15 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (_ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    ((1 : ℂ))*m 15 + ((-1 : ℂ)*z^2)*m 26 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr2 := h 0 4
  rw [globalLinear6_row_2] at hr2
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr11 := h 1 6
  rw [globalLinear6_row_11] at hr11
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr20 := h 1 15
  rw [globalLinear6_row_20] at hr20
  have hr21 := h 1 16
  rw [globalLinear6_row_21] at hr21
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr23 := h 4 0
  rw [globalLinear6_row_23] at hr23
  have hr24 := h 4 1
  rw [globalLinear6_row_24] at hr24
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr26 := h 4 3
  rw [globalLinear6_row_26] at hr26
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr31 := h 4 8
  rw [globalLinear6_row_31] at hr31
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr39 := h 4 17
  rw [globalLinear6_row_39] at hr39
  have hr40 := h 6 0
  rw [globalLinear6_row_40] at hr40
  have hr42 := h 6 2
  rw [globalLinear6_row_42] at hr42
  have hr43 := h 6 3
  rw [globalLinear6_row_43] at hr43
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have hr50 := h 12 0
  rw [globalLinear6_row_50] at hr50
  have hr51 := h 12 1
  rw [globalLinear6_row_51] at hr51
  have hr52 := h 12 2
  rw [globalLinear6_row_52] at hr52
  have hr54 := h 12 6
  rw [globalLinear6_row_54] at hr54
  have he : ((33 : ℂ)*z^2) * (((1 : ℂ))*m 15 + ((-1 : ℂ)*z^2)*m 26) = 0 := by
    linear_combination
      ((-10 : ℂ)*z^1 + (36 : ℂ)*z^2) * hr0 +
      ((11 : ℂ) + (-51 : ℂ)*z^1) * hr1 +
      ((-21 : ℂ)) * hr2 +
      ((32 : ℂ)*z^1 + (-72 : ℂ)*z^2) * hr5 +
      ((-120 : ℂ) + (11 : ℂ)*z^1 + (81 : ℂ)*z^2) * hr6 +
      ((-63 : ℂ) + (80 : ℂ)*z^1 + (-90 : ℂ)*z^2) * hr7 +
      ((-45 : ℂ) + (118 : ℂ)*z^1 + (-114 : ℂ)*z^2) * hr8 +
      ((-33 : ℂ) + (33 : ℂ)*z^1) * hr9 +
      ((54 : ℂ) + (-36 : ℂ)*z^1 + (-33 : ℂ)*z^2) * hr10 +
      ((9 : ℂ)) * hr11 +
      ((54 : ℂ) + (-36 : ℂ)*z^1 + (-33 : ℂ)*z^2) * hr12 +
      ((142 : ℂ) + (-78 : ℂ)*z^1 + (33 : ℂ)*z^2) * hr13 +
      ((45 : ℂ) + (-3 : ℂ)*z^1 + (-33 : ℂ)*z^2) * hr14 +
      ((-54 : ℂ) + (36 : ℂ)*z^1 + (33 : ℂ)*z^2) * hr15 +
      ((-30 : ℂ)*z^1 + (33 : ℂ)*z^2) * hr16 +
      ((-49 : ℂ) + (12 : ℂ)*z^1 + (-33 : ℂ)*z^2) * hr19 +
      ((-9 : ℂ)) * hr20 +
      ((9 : ℂ)) * hr21 +
      ((-33 : ℂ) + (66 : ℂ)*z^1) * hr22 +
      ((-33 : ℂ)*z^1) * hr23 +
      ((21 : ℂ)) * hr24 +
      ((-9 : ℂ) + (-70 : ℂ)*z^1) * hr25 +
      ((21 : ℂ)) * hr26 +
      ((-118 : ℂ)) * hr27 +
      ((45 : ℂ) + (-36 : ℂ)*z^1 + (-33 : ℂ)*z^2) * hr29 +
      ((16 : ℂ)) * hr30 +
      ((-9 : ℂ)) * hr31 +
      ((127 : ℂ)) * hr32 +
      ((-9 : ℂ) + (-9 : ℂ)*z^1) * hr39 +
      ((-9 : ℂ)*z^1) * hr40 +
      ((9 : ℂ)) * hr42 +
      ((9 : ℂ)) * hr43 +
      ((42 : ℂ) + (-66 : ℂ)*z^1) * hr48 +
      ((21 : ℂ)*z^1) * hr50 +
      ((-21 : ℂ)) * hr51 +
      ((21 : ℂ)*z^1) * hr52 +
      ((-21 : ℂ)) * hr54
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_post_16 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (_ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    ((1 : ℂ))*m 16 + ((-1 : ℂ)*z^1)*m 26 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr2 := h 0 4
  rw [globalLinear6_row_2] at hr2
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr11 := h 1 6
  rw [globalLinear6_row_11] at hr11
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr20 := h 1 15
  rw [globalLinear6_row_20] at hr20
  have hr21 := h 1 16
  rw [globalLinear6_row_21] at hr21
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr23 := h 4 0
  rw [globalLinear6_row_23] at hr23
  have hr24 := h 4 1
  rw [globalLinear6_row_24] at hr24
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr26 := h 4 3
  rw [globalLinear6_row_26] at hr26
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr31 := h 4 8
  rw [globalLinear6_row_31] at hr31
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr39 := h 4 17
  rw [globalLinear6_row_39] at hr39
  have hr40 := h 6 0
  rw [globalLinear6_row_40] at hr40
  have hr42 := h 6 2
  rw [globalLinear6_row_42] at hr42
  have hr43 := h 6 3
  rw [globalLinear6_row_43] at hr43
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have hr50 := h 12 0
  rw [globalLinear6_row_50] at hr50
  have hr51 := h 12 1
  rw [globalLinear6_row_51] at hr51
  have hr52 := h 12 2
  rw [globalLinear6_row_52] at hr52
  have hr54 := h 12 6
  rw [globalLinear6_row_54] at hr54
  have he : ((-66 : ℂ)*z^3) * (((1 : ℂ))*m 16 + ((-1 : ℂ)*z^1)*m 26) = 0 := by
    linear_combination
      ((20 : ℂ)*z^1 + (-72 : ℂ)*z^2) * hr0 +
      ((-22 : ℂ) + (102 : ℂ)*z^1) * hr1 +
      ((42 : ℂ)) * hr2 +
      ((-64 : ℂ)*z^1 + (144 : ℂ)*z^2) * hr5 +
      ((273 : ℂ) + (-22 : ℂ)*z^1 + (-162 : ℂ)*z^2) * hr6 +
      ((126 : ℂ) + (-193 : ℂ)*z^1 + (180 : ℂ)*z^2) * hr7 +
      ((90 : ℂ) + (-236 : ℂ)*z^1 + (228 : ℂ)*z^2) * hr8 +
      ((-66 : ℂ)*z^1) * hr9 +
      ((-108 : ℂ) + (72 : ℂ)*z^1 + (66 : ℂ)*z^2) * hr10 +
      ((-18 : ℂ)) * hr11 +
      ((-108 : ℂ) + (72 : ℂ)*z^1 + (66 : ℂ)*z^2) * hr12 +
      ((-317 : ℂ) + (156 : ℂ)*z^1 + (-66 : ℂ)*z^2) * hr13 +
      ((-24 : ℂ) + (6 : ℂ)*z^1 + (66 : ℂ)*z^2) * hr14 +
      ((108 : ℂ) + (-72 : ℂ)*z^1 + (-66 : ℂ)*z^2) * hr15 +
      ((60 : ℂ)*z^1 + (-66 : ℂ)*z^2) * hr16 +
      ((131 : ℂ) + (-24 : ℂ)*z^1 + (66 : ℂ)*z^2) * hr19 +
      ((18 : ℂ)) * hr20 +
      ((-18 : ℂ)) * hr21 +
      ((66 : ℂ) + (-132 : ℂ)*z^1) * hr22 +
      ((66 : ℂ)*z^1) * hr23 +
      ((-42 : ℂ)) * hr24 +
      ((18 : ℂ) + (173 : ℂ)*z^1) * hr25 +
      ((-42 : ℂ)) * hr26 +
      ((269 : ℂ)) * hr27 +
      ((-90 : ℂ) + (72 : ℂ)*z^1 + (66 : ℂ)*z^2) * hr29 +
      ((-65 : ℂ)) * hr30 +
      ((18 : ℂ)) * hr31 +
      ((-287 : ℂ)) * hr32 +
      ((18 : ℂ) + (18 : ℂ)*z^1) * hr39 +
      ((18 : ℂ)*z^1) * hr40 +
      ((-18 : ℂ)) * hr42 +
      ((-18 : ℂ)) * hr43 +
      ((-84 : ℂ) + (132 : ℂ)*z^1) * hr48 +
      ((-42 : ℂ)*z^1) * hr50 +
      ((42 : ℂ)) * hr51 +
      ((-42 : ℂ)*z^1) * hr52 +
      ((42 : ℂ)) * hr54
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_post_17 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (_ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    ((1 : ℂ))*m 17 + ((-1 : ℂ)*z^1)*m 26 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr2 := h 0 4
  rw [globalLinear6_row_2] at hr2
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr11 := h 1 6
  rw [globalLinear6_row_11] at hr11
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr20 := h 1 15
  rw [globalLinear6_row_20] at hr20
  have hr21 := h 1 16
  rw [globalLinear6_row_21] at hr21
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr23 := h 4 0
  rw [globalLinear6_row_23] at hr23
  have hr24 := h 4 1
  rw [globalLinear6_row_24] at hr24
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr26 := h 4 3
  rw [globalLinear6_row_26] at hr26
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr31 := h 4 8
  rw [globalLinear6_row_31] at hr31
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr39 := h 4 17
  rw [globalLinear6_row_39] at hr39
  have hr40 := h 6 0
  rw [globalLinear6_row_40] at hr40
  have hr42 := h 6 2
  rw [globalLinear6_row_42] at hr42
  have hr43 := h 6 3
  rw [globalLinear6_row_43] at hr43
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have hr50 := h 12 0
  rw [globalLinear6_row_50] at hr50
  have hr51 := h 12 1
  rw [globalLinear6_row_51] at hr51
  have hr52 := h 12 2
  rw [globalLinear6_row_52] at hr52
  have hr54 := h 12 6
  rw [globalLinear6_row_54] at hr54
  have he : ((66 : ℂ)*z^3) * (((1 : ℂ))*m 17 + ((-1 : ℂ)*z^1)*m 26) = 0 := by
    linear_combination
      ((-20 : ℂ)*z^1 + (72 : ℂ)*z^2) * hr0 +
      ((22 : ℂ) + (-102 : ℂ)*z^1) * hr1 +
      ((-42 : ℂ)) * hr2 +
      ((64 : ℂ)*z^1 + (-144 : ℂ)*z^2) * hr5 +
      ((-273 : ℂ) + (22 : ℂ)*z^1 + (162 : ℂ)*z^2) * hr6 +
      ((-126 : ℂ) + (193 : ℂ)*z^1 + (-180 : ℂ)*z^2) * hr7 +
      ((-90 : ℂ) + (302 : ℂ)*z^1 + (-228 : ℂ)*z^2) * hr8 +
      ((-66 : ℂ) + (66 : ℂ)*z^1) * hr9 +
      ((108 : ℂ) + (-72 : ℂ)*z^1 + (-66 : ℂ)*z^2) * hr10 +
      ((18 : ℂ)) * hr11 +
      ((108 : ℂ) + (-72 : ℂ)*z^1 + (-66 : ℂ)*z^2) * hr12 +
      ((317 : ℂ) + (-222 : ℂ)*z^1 + (66 : ℂ)*z^2) * hr13 +
      ((90 : ℂ) + (-6 : ℂ)*z^1 + (-66 : ℂ)*z^2) * hr14 +
      ((-108 : ℂ) + (72 : ℂ)*z^1 + (66 : ℂ)*z^2) * hr15 +
      ((-60 : ℂ)*z^1 + (66 : ℂ)*z^2) * hr16 +
      ((-131 : ℂ) + (24 : ℂ)*z^1 + (-66 : ℂ)*z^2) * hr19 +
      ((-18 : ℂ)) * hr20 +
      ((18 : ℂ)) * hr21 +
      ((-66 : ℂ) + (132 : ℂ)*z^1) * hr22 +
      ((-66 : ℂ)*z^1) * hr23 +
      ((42 : ℂ)) * hr24 +
      ((-18 : ℂ) + (-173 : ℂ)*z^1) * hr25 +
      ((42 : ℂ)) * hr26 +
      ((-269 : ℂ)) * hr27 +
      ((90 : ℂ) + (-72 : ℂ)*z^1 + (-66 : ℂ)*z^2) * hr29 +
      ((65 : ℂ)) * hr30 +
      ((-18 : ℂ)) * hr31 +
      ((287 : ℂ)) * hr32 +
      ((-18 : ℂ) + (-18 : ℂ)*z^1) * hr39 +
      ((-18 : ℂ)*z^1) * hr40 +
      ((18 : ℂ)) * hr42 +
      ((18 : ℂ)) * hr43 +
      ((84 : ℂ) + (-132 : ℂ)*z^1) * hr48 +
      ((42 : ℂ)*z^1) * hr50 +
      ((-42 : ℂ)) * hr51 +
      ((42 : ℂ)*z^1) * hr52 +
      ((-42 : ℂ)) * hr54
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_post_18 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (_ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    ((1 : ℂ))*m 18 + ((-1 : ℂ)*z^2)*m 26 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr2 := h 0 4
  rw [globalLinear6_row_2] at hr2
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr11 := h 1 6
  rw [globalLinear6_row_11] at hr11
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr20 := h 1 15
  rw [globalLinear6_row_20] at hr20
  have hr21 := h 1 16
  rw [globalLinear6_row_21] at hr21
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr23 := h 4 0
  rw [globalLinear6_row_23] at hr23
  have hr24 := h 4 1
  rw [globalLinear6_row_24] at hr24
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr26 := h 4 3
  rw [globalLinear6_row_26] at hr26
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr31 := h 4 8
  rw [globalLinear6_row_31] at hr31
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr39 := h 4 17
  rw [globalLinear6_row_39] at hr39
  have hr40 := h 6 0
  rw [globalLinear6_row_40] at hr40
  have hr42 := h 6 2
  rw [globalLinear6_row_42] at hr42
  have hr43 := h 6 3
  rw [globalLinear6_row_43] at hr43
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have hr50 := h 12 0
  rw [globalLinear6_row_50] at hr50
  have hr51 := h 12 1
  rw [globalLinear6_row_51] at hr51
  have hr52 := h 12 2
  rw [globalLinear6_row_52] at hr52
  have hr54 := h 12 6
  rw [globalLinear6_row_54] at hr54
  have he : ((33 : ℂ)*z^2) * (((1 : ℂ))*m 18 + ((-1 : ℂ)*z^2)*m 26) = 0 := by
    linear_combination
      ((-10 : ℂ)*z^1 + (36 : ℂ)*z^2) * hr0 +
      ((11 : ℂ) + (-51 : ℂ)*z^1) * hr1 +
      ((-21 : ℂ)) * hr2 +
      ((32 : ℂ)*z^1 + (-72 : ℂ)*z^2) * hr5 +
      ((-120 : ℂ) + (11 : ℂ)*z^1 + (81 : ℂ)*z^2) * hr6 +
      ((-129 : ℂ) + (80 : ℂ)*z^1 + (-90 : ℂ)*z^2) * hr7 +
      ((-111 : ℂ) + (118 : ℂ)*z^1 + (-114 : ℂ)*z^2) * hr8 +
      ((-33 : ℂ) + (33 : ℂ)*z^1) * hr9 +
      ((120 : ℂ) + (-36 : ℂ)*z^1 + (-33 : ℂ)*z^2) * hr10 +
      ((-24 : ℂ)) * hr11 +
      ((120 : ℂ) + (-36 : ℂ)*z^1 + (-33 : ℂ)*z^2) * hr12 +
      ((208 : ℂ) + (-78 : ℂ)*z^1 + (33 : ℂ)*z^2) * hr13 +
      ((78 : ℂ) + (-3 : ℂ)*z^1 + (-33 : ℂ)*z^2) * hr14 +
      ((-87 : ℂ) + (36 : ℂ)*z^1 + (33 : ℂ)*z^2) * hr15 +
      ((-33 : ℂ) + (-30 : ℂ)*z^1 + (33 : ℂ)*z^2) * hr16 +
      ((-82 : ℂ) + (12 : ℂ)*z^1 + (-33 : ℂ)*z^2) * hr19 +
      ((24 : ℂ)) * hr20 +
      ((9 : ℂ)) * hr21 +
      ((-33 : ℂ) + (66 : ℂ)*z^1) * hr22 +
      ((-33 : ℂ)*z^1) * hr23 +
      ((21 : ℂ)) * hr24 +
      ((-9 : ℂ) + (-70 : ℂ)*z^1) * hr25 +
      ((21 : ℂ)) * hr26 +
      ((-118 : ℂ)) * hr27 +
      ((111 : ℂ) + (-36 : ℂ)*z^1 + (-33 : ℂ)*z^2) * hr29 +
      ((-50 : ℂ)) * hr30 +
      ((-9 : ℂ)) * hr31 +
      ((127 : ℂ)) * hr32 +
      ((-9 : ℂ) + (-9 : ℂ)*z^1) * hr39 +
      ((-9 : ℂ)*z^1) * hr40 +
      ((9 : ℂ)) * hr42 +
      ((9 : ℂ)) * hr43 +
      ((42 : ℂ) + (-66 : ℂ)*z^1) * hr48 +
      ((21 : ℂ)*z^1) * hr50 +
      ((-21 : ℂ)) * hr51 +
      ((21 : ℂ)*z^1) * hr52 +
      ((-21 : ℂ)) * hr54
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_post_19 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (_ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    ((1 : ℂ))*m 19 + ((-1 : ℂ)*z^2)*m 26 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have he : ((1 : ℂ)*z^1) * (((1 : ℂ))*m 19 + ((-1 : ℂ)*z^2)*m 26) = 0 := by
    linear_combination
      ((1 : ℂ)*z^1) * hr0 +
      ((-2 : ℂ)) * hr1 +
      ((-2 : ℂ)*z^1) * hr5 +
      ((2 : ℂ) + (3 : ℂ)*z^1) * hr6 +
      ((2 : ℂ) + (-3 : ℂ)*z^1) * hr7 +
      ((2 : ℂ) + (-4 : ℂ)*z^1) * hr8 +
      ((1 : ℂ)) * hr9 +
      ((-2 : ℂ) + (-1 : ℂ)*z^1) * hr10 +
      ((-2 : ℂ) + (-1 : ℂ)*z^1) * hr12 +
      ((-2 : ℂ) + (1 : ℂ)*z^1) * hr13 +
      ((-1 : ℂ) + (-1 : ℂ)*z^1) * hr14 +
      ((2 : ℂ) + (1 : ℂ)*z^1) * hr15 +
      ((1 : ℂ)*z^1) * hr16 +
      ((-1 : ℂ)*z^1) * hr19 +
      ((2 : ℂ)) * hr22 +
      ((-2 : ℂ) + (-1 : ℂ)*z^1) * hr29 +
      ((2 : ℂ)) * hr30 +
      ((-2 : ℂ)) * hr48
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_post_20 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (_ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    ((1 : ℂ))*m 20 + ((-1 : ℂ)*z^1)*m 26 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr2 := h 0 4
  rw [globalLinear6_row_2] at hr2
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr11 := h 1 6
  rw [globalLinear6_row_11] at hr11
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr20 := h 1 15
  rw [globalLinear6_row_20] at hr20
  have hr21 := h 1 16
  rw [globalLinear6_row_21] at hr21
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr23 := h 4 0
  rw [globalLinear6_row_23] at hr23
  have hr24 := h 4 1
  rw [globalLinear6_row_24] at hr24
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr26 := h 4 3
  rw [globalLinear6_row_26] at hr26
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr31 := h 4 8
  rw [globalLinear6_row_31] at hr31
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr39 := h 4 17
  rw [globalLinear6_row_39] at hr39
  have hr40 := h 6 0
  rw [globalLinear6_row_40] at hr40
  have hr42 := h 6 2
  rw [globalLinear6_row_42] at hr42
  have hr43 := h 6 3
  rw [globalLinear6_row_43] at hr43
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have hr50 := h 12 0
  rw [globalLinear6_row_50] at hr50
  have hr51 := h 12 1
  rw [globalLinear6_row_51] at hr51
  have hr52 := h 12 2
  rw [globalLinear6_row_52] at hr52
  have hr54 := h 12 6
  rw [globalLinear6_row_54] at hr54
  have he : ((-33 : ℂ)*z^3) * (((1 : ℂ))*m 20 + ((-1 : ℂ)*z^1)*m 26) = 0 := by
    linear_combination
      ((10 : ℂ)*z^1 + (-36 : ℂ)*z^2) * hr0 +
      ((-11 : ℂ) + (51 : ℂ)*z^1) * hr1 +
      ((21 : ℂ)) * hr2 +
      ((-32 : ℂ)*z^1 + (72 : ℂ)*z^2) * hr5 +
      ((120 : ℂ) + (-11 : ℂ)*z^1 + (-81 : ℂ)*z^2) * hr6 +
      ((129 : ℂ) + (-47 : ℂ)*z^1 + (90 : ℂ)*z^2) * hr7 +
      ((111 : ℂ) + (-85 : ℂ)*z^1 + (114 : ℂ)*z^2) * hr8 +
      ((33 : ℂ) + (-33 : ℂ)*z^1) * hr9 +
      ((-120 : ℂ) + (3 : ℂ)*z^1 + (33 : ℂ)*z^2) * hr10 +
      ((24 : ℂ)) * hr11 +
      ((-120 : ℂ) + (36 : ℂ)*z^1 + (33 : ℂ)*z^2) * hr12 +
      ((-208 : ℂ) + (45 : ℂ)*z^1 + (-33 : ℂ)*z^2) * hr13 +
      ((-78 : ℂ) + (3 : ℂ)*z^1 + (33 : ℂ)*z^2) * hr14 +
      ((87 : ℂ) + (-36 : ℂ)*z^1 + (-33 : ℂ)*z^2) * hr15 +
      ((33 : ℂ) + (30 : ℂ)*z^1 + (-33 : ℂ)*z^2) * hr16 +
      ((82 : ℂ) + (-12 : ℂ)*z^1 + (33 : ℂ)*z^2) * hr19 +
      ((-24 : ℂ)) * hr20 +
      ((-9 : ℂ)) * hr21 +
      ((33 : ℂ) + (-66 : ℂ)*z^1) * hr22 +
      ((33 : ℂ)*z^1) * hr23 +
      ((-21 : ℂ)) * hr24 +
      ((9 : ℂ) + (70 : ℂ)*z^1) * hr25 +
      ((-21 : ℂ)) * hr26 +
      ((118 : ℂ)) * hr27 +
      ((-111 : ℂ) + (36 : ℂ)*z^1 + (33 : ℂ)*z^2) * hr29 +
      ((50 : ℂ)) * hr30 +
      ((9 : ℂ)) * hr31 +
      ((-127 : ℂ)) * hr32 +
      ((9 : ℂ) + (9 : ℂ)*z^1) * hr39 +
      ((9 : ℂ)*z^1) * hr40 +
      ((-9 : ℂ)) * hr42 +
      ((-9 : ℂ)) * hr43 +
      ((-42 : ℂ) + (66 : ℂ)*z^1) * hr48 +
      ((-21 : ℂ)*z^1) * hr50 +
      ((21 : ℂ)) * hr51 +
      ((-21 : ℂ)*z^1) * hr52 +
      ((21 : ℂ)) * hr54
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_post_21 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (_ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    ((1 : ℂ))*m 21 + ((-1 : ℂ)*z^1)*m 26 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr23 := h 4 0
  rw [globalLinear6_row_23] at hr23
  have hr24 := h 4 1
  rw [globalLinear6_row_24] at hr24
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr26 := h 4 3
  rw [globalLinear6_row_26] at hr26
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have hr50 := h 12 0
  rw [globalLinear6_row_50] at hr50
  have hr51 := h 12 1
  rw [globalLinear6_row_51] at hr51
  have hr52 := h 12 2
  rw [globalLinear6_row_52] at hr52
  have hr54 := h 12 6
  rw [globalLinear6_row_54] at hr54
  have he : ((3 : ℂ)*z^2) * (((1 : ℂ))*m 21 + ((-1 : ℂ)*z^1)*m 26) = 0 := by
    linear_combination
      ((2 : ℂ)*z^1) * hr0 +
      ((-4 : ℂ)) * hr1 +
      ((-7 : ℂ)*z^1) * hr5 +
      ((12 : ℂ) + (5 : ℂ)*z^1) * hr6 +
      ((6 : ℂ) + (-7 : ℂ)*z^1) * hr7 +
      ((6 : ℂ) + (-8 : ℂ)*z^1) * hr8 +
      ((3 : ℂ)) * hr9 +
      ((-6 : ℂ) + (-3 : ℂ)*z^1) * hr10 +
      ((-6 : ℂ) + (-3 : ℂ)*z^1) * hr12 +
      ((-11 : ℂ) + (3 : ℂ)*z^1) * hr13 +
      ((-3 : ℂ) + (-3 : ℂ)*z^1) * hr14 +
      ((6 : ℂ) + (3 : ℂ)*z^1) * hr15 +
      ((3 : ℂ)*z^1) * hr16 +
      ((2 : ℂ) + (-3 : ℂ)*z^1) * hr19 +
      ((6 : ℂ)) * hr22 +
      ((6 : ℂ)*z^1) * hr23 +
      ((-3 : ℂ)) * hr24 +
      ((5 : ℂ)*z^1) * hr25 +
      ((-3 : ℂ)) * hr26 +
      ((8 : ℂ)) * hr27 +
      ((-6 : ℂ) + (-3 : ℂ)*z^1) * hr29 +
      ((1 : ℂ)) * hr30 +
      ((-8 : ℂ)) * hr32 +
      ((-6 : ℂ)) * hr48 +
      ((-3 : ℂ)*z^1) * hr50 +
      ((3 : ℂ)) * hr51 +
      ((-3 : ℂ)*z^1) * hr52 +
      ((3 : ℂ)) * hr54
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_post_22 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (_ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    ((1 : ℂ))*m 22 + ((-1 : ℂ))*m 26 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr9 := h 1 4
  rw [globalLinear6_row_9] at hr9
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr22 := h 1 17
  rw [globalLinear6_row_22] at hr22
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have he : ((-3 : ℂ)*z^3) * (((1 : ℂ))*m 22 + ((-1 : ℂ))*m 26) = 0 := by
    linear_combination
      ((-2 : ℂ)*z^1) * hr0 +
      ((4 : ℂ)) * hr1 +
      ((4 : ℂ)*z^1) * hr5 +
      ((-6 : ℂ) + (-5 : ℂ)*z^1) * hr6 +
      ((-6 : ℂ) + (7 : ℂ)*z^1) * hr7 +
      ((-6 : ℂ) + (8 : ℂ)*z^1) * hr8 +
      ((-3 : ℂ)) * hr9 +
      ((6 : ℂ) + (3 : ℂ)*z^1) * hr10 +
      ((6 : ℂ) + (3 : ℂ)*z^1) * hr12 +
      ((8 : ℂ) + (-3 : ℂ)*z^1) * hr13 +
      ((3 : ℂ) + (3 : ℂ)*z^1) * hr14 +
      ((-6 : ℂ) + (-3 : ℂ)*z^1) * hr15 +
      ((-3 : ℂ)*z^1) * hr16 +
      ((-2 : ℂ) + (3 : ℂ)*z^1) * hr19 +
      ((-6 : ℂ)) * hr22 +
      ((-2 : ℂ)*z^1) * hr25 +
      ((-2 : ℂ)) * hr27 +
      ((6 : ℂ) + (3 : ℂ)*z^1) * hr29 +
      ((-4 : ℂ)) * hr30 +
      ((2 : ℂ)) * hr32 +
      ((6 : ℂ)) * hr48
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_post_23 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (_ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    ((1 : ℂ))*m 23 + ((1 : ℂ))*m 24 + ((1 : ℂ) + (-2 : ℂ)*z^1)*m 26 + ((-1 : ℂ))*m 27 = 0 := by
  have hr0 := h 0 0
  rw [globalLinear6_row_0] at hr0
  have hr1 := h 0 1
  rw [globalLinear6_row_1] at hr1
  have hr2 := h 0 4
  rw [globalLinear6_row_2] at hr2
  have hr3 := h 0 6
  rw [globalLinear6_row_3] at hr3
  have hr5 := h 1 0
  rw [globalLinear6_row_5] at hr5
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr10 := h 1 5
  rw [globalLinear6_row_10] at hr10
  have hr11 := h 1 6
  rw [globalLinear6_row_11] at hr11
  have hr12 := h 1 7
  rw [globalLinear6_row_12] at hr12
  have hr13 := h 1 8
  rw [globalLinear6_row_13] at hr13
  have hr14 := h 1 9
  rw [globalLinear6_row_14] at hr14
  have hr15 := h 1 10
  rw [globalLinear6_row_15] at hr15
  have hr16 := h 1 11
  rw [globalLinear6_row_16] at hr16
  have hr19 := h 1 14
  rw [globalLinear6_row_19] at hr19
  have hr20 := h 1 15
  rw [globalLinear6_row_20] at hr20
  have hr21 := h 1 16
  rw [globalLinear6_row_21] at hr21
  have hr24 := h 4 1
  rw [globalLinear6_row_24] at hr24
  have hr25 := h 4 2
  rw [globalLinear6_row_25] at hr25
  have hr26 := h 4 3
  rw [globalLinear6_row_26] at hr26
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr29 := h 4 6
  rw [globalLinear6_row_29] at hr29
  have hr30 := h 4 7
  rw [globalLinear6_row_30] at hr30
  have hr31 := h 4 8
  rw [globalLinear6_row_31] at hr31
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have hr39 := h 4 17
  rw [globalLinear6_row_39] at hr39
  have hr40 := h 6 0
  rw [globalLinear6_row_40] at hr40
  have hr42 := h 6 2
  rw [globalLinear6_row_42] at hr42
  have hr43 := h 6 3
  rw [globalLinear6_row_43] at hr43
  have hr48 := h 6 12
  rw [globalLinear6_row_48] at hr48
  have hr50 := h 12 0
  rw [globalLinear6_row_50] at hr50
  have hr51 := h 12 1
  rw [globalLinear6_row_51] at hr51
  have hr52 := h 12 2
  rw [globalLinear6_row_52] at hr52
  have hr54 := h 12 6
  rw [globalLinear6_row_54] at hr54
  have he : ((11 : ℂ)*z^2) * (((1 : ℂ))*m 23 + ((1 : ℂ))*m 24 + ((1 : ℂ) + (-2 : ℂ)*z^1)*m 26 + ((-1 : ℂ))*m 27) = 0 := by
    linear_combination
      ((-28 : ℂ)*z^1 + (4 : ℂ)*z^2) * hr0 +
      ((44 : ℂ) + (-24 : ℂ)*z^1) * hr1 +
      ((16 : ℂ)) * hr2 +
      ((11 : ℂ)) * hr3 +
      ((50 : ℂ)*z^1 + (-8 : ℂ)*z^2) * hr5 +
      ((-72 : ℂ) + (-22 : ℂ)*z^1 + (-24 : ℂ)*z^2) * hr6 +
      ((15 : ℂ) + (26 : ℂ)*z^1 + (12 : ℂ)*z^2) * hr7 +
      ((39 : ℂ) + (40 : ℂ)*z^1 + (24 : ℂ)*z^2) * hr8 +
      ((-27 : ℂ) + (18 : ℂ)*z^1) * hr10 +
      ((12 : ℂ)) * hr11 +
      ((-27 : ℂ) + (18 : ℂ)*z^1) * hr12 +
      ((-5 : ℂ) + (6 : ℂ)*z^1) * hr13 +
      ((-39 : ℂ) + (18 : ℂ)*z^1) * hr14 +
      ((16 : ℂ) + (-18 : ℂ)*z^1) * hr15 +
      ((11 : ℂ) + (-18 : ℂ)*z^1) * hr16 +
      ((19 : ℂ) + (-6 : ℂ)*z^1) * hr19 +
      ((-23 : ℂ)) * hr20 +
      ((12 : ℂ)) * hr21 +
      ((6 : ℂ)) * hr24 +
      ((-12 : ℂ) + (2 : ℂ)*z^1) * hr25 +
      ((6 : ℂ)) * hr26 +
      ((-40 : ℂ)) * hr27 +
      ((-39 : ℂ) + (18 : ℂ)*z^1) * hr29 +
      ((25 : ℂ)) * hr30 +
      ((-12 : ℂ)) * hr31 +
      ((52 : ℂ)) * hr32 +
      ((-12 : ℂ) + (-12 : ℂ)*z^1) * hr39 +
      ((-12 : ℂ)*z^1) * hr40 +
      ((12 : ℂ)) * hr42 +
      ((12 : ℂ)) * hr43 +
      ((12 : ℂ)) * hr48 +
      ((6 : ℂ)*z^1) * hr50 +
      ((-6 : ℂ)) * hr51 +
      ((6 : ℂ)*z^1) * hr52 +
      ((-6 : ℂ)) * hr54
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

set_option maxHeartbeats 12000000 in
private theorem cert6_post_25 (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (_ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    ((1 : ℂ))*m 25 + ((-1 : ℂ)*z^1)*m 26 = 0 := by
  have hr6 := h 1 1
  rw [globalLinear6_row_6] at hr6
  have hr7 := h 1 2
  rw [globalLinear6_row_7] at hr7
  have hr8 := h 1 3
  rw [globalLinear6_row_8] at hr8
  have hr27 := h 4 4
  rw [globalLinear6_row_27] at hr27
  have hr32 := h 4 9
  rw [globalLinear6_row_32] at hr32
  have he : ((1 : ℂ)*z^0) * (((1 : ℂ))*m 25 + ((-1 : ℂ)*z^1)*m 26) = 0 := by
    linear_combination
      ((-2 : ℂ)) * hr6 +
      ((1 : ℂ)) * hr7 +
      ((2 : ℂ)) * hr8 +
      ((-1 : ℂ)) * hr27 +
      ((1 : ℂ)) * hr32
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))

noncomputable def globalCandidate6 (z b x u : ℂ) : Fin 28 → ℂ :=
  ![((-1 : ℂ) + (1 : ℂ)*z^3)*x + ((1 : ℂ))*u,((1 : ℂ)*z^3)*x,((1 : ℂ)*z^3)*x,((1 : ℂ)*z^3)*x,((-1 : ℂ))*b + ((-1 : ℂ) + (1 : ℂ)*z^1 + (1 : ℂ)*z^2)*x + ((1 : ℂ))*u,((1 : ℂ)*z^2)*x,((1 : ℂ)*z^2)*x,((1 : ℂ)*z^2)*x,((1 : ℂ))*b + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*x,((1 : ℂ)*z^1)*x,((1 : ℂ)*z^1)*x,((1 : ℂ))*x,((-1 : ℂ))*b + ((-1 : ℂ) + (1 : ℂ)*z^1 + (1 : ℂ)*z^2)*x + ((1 : ℂ))*u,((1 : ℂ)*z^2)*x,((1 : ℂ))*b + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*x,((1 : ℂ)*z^2)*x,((1 : ℂ)*z^1)*x,((1 : ℂ)*z^1)*x,((1 : ℂ)*z^2)*x,((1 : ℂ)*z^2)*x,((1 : ℂ)*z^1)*x,((1 : ℂ)*z^1)*x,((1 : ℂ))*x,((-1 : ℂ))*b + ((-1 : ℂ) + (2 : ℂ)*z^1)*x + ((1 : ℂ))*u,((1 : ℂ))*b,((1 : ℂ)*z^1)*x,((1 : ℂ))*x,((1 : ℂ))*u]

theorem globalLinear6_normal_form (z : ℂ) (hz : z ≠ 0) (m : Fin 28 → ℂ)
    (h : ∀ i k : Fin 18, globalLinear6 z m i k = 0)
    (ha0 : ((1 : ℂ))*m 11 + ((-1 : ℂ))*m 26 = 0) :
    m = globalCandidate6 z (m 24) (m 26) (m 27) := by
  have he0 := cert6_post_0 z hz m h ha0
  have hm0 : m 0 = ((-1 : ℂ) + (1 : ℂ)*z^3)*m 26 + ((1 : ℂ))*m 27 := by linear_combination he0
  have he1 := cert6_post_1 z hz m h ha0
  have hm1 : m 1 = ((1 : ℂ)*z^3)*m 26 := by linear_combination he1
  have he2 := cert6_post_2 z hz m h ha0
  have hm2 : m 2 = ((1 : ℂ)*z^3)*m 26 := by linear_combination he2
  have he3 := cert6_post_3 z hz m h ha0
  have hm3 : m 3 = ((1 : ℂ)*z^3)*m 26 := by linear_combination he3
  have he4 := cert6_post_4 z hz m h ha0
  have hm4 : m 4 = ((-1 : ℂ))*m 24 + ((-1 : ℂ) + (1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 26 + ((1 : ℂ))*m 27 := by linear_combination he4
  have he5 := cert6_post_5 z hz m h ha0
  have hm5 : m 5 = ((1 : ℂ)*z^2)*m 26 := by linear_combination he5
  have he6 := cert6_post_6 z hz m h ha0
  have hm6 : m 6 = ((1 : ℂ)*z^2)*m 26 := by linear_combination he6
  have he7 := cert6_post_7 z hz m h ha0
  have hm7 : m 7 = ((1 : ℂ)*z^2)*m 26 := by linear_combination he7
  have he8 := cert6_post_8 z hz m h ha0
  have hm8 : m 8 = ((1 : ℂ))*m 24 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 26 := by linear_combination he8
  have he9 := cert6_post_9 z hz m h ha0
  have hm9 : m 9 = ((1 : ℂ)*z^1)*m 26 := by linear_combination he9
  have he10 := cert6_post_10 z hz m h ha0
  have hm10 : m 10 = ((1 : ℂ)*z^1)*m 26 := by linear_combination he10
  have he11 := cert6_post_11 z hz m h ha0
  have hm11 : m 11 = ((1 : ℂ))*m 26 := by linear_combination he11
  have he12 := cert6_post_12 z hz m h ha0
  have hm12 : m 12 = ((-1 : ℂ))*m 24 + ((-1 : ℂ) + (1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 26 + ((1 : ℂ))*m 27 := by linear_combination he12
  have he13 := cert6_post_13 z hz m h ha0
  have hm13 : m 13 = ((1 : ℂ)*z^2)*m 26 := by linear_combination he13
  have he14 := cert6_post_14 z hz m h ha0
  have hm14 : m 14 = ((1 : ℂ))*m 24 + ((-1 : ℂ)*z^1 + (1 : ℂ)*z^2)*m 26 := by linear_combination he14
  have he15 := cert6_post_15 z hz m h ha0
  have hm15 : m 15 = ((1 : ℂ)*z^2)*m 26 := by linear_combination he15
  have he16 := cert6_post_16 z hz m h ha0
  have hm16 : m 16 = ((1 : ℂ)*z^1)*m 26 := by linear_combination he16
  have he17 := cert6_post_17 z hz m h ha0
  have hm17 : m 17 = ((1 : ℂ)*z^1)*m 26 := by linear_combination he17
  have he18 := cert6_post_18 z hz m h ha0
  have hm18 : m 18 = ((1 : ℂ)*z^2)*m 26 := by linear_combination he18
  have he19 := cert6_post_19 z hz m h ha0
  have hm19 : m 19 = ((1 : ℂ)*z^2)*m 26 := by linear_combination he19
  have he20 := cert6_post_20 z hz m h ha0
  have hm20 : m 20 = ((1 : ℂ)*z^1)*m 26 := by linear_combination he20
  have he21 := cert6_post_21 z hz m h ha0
  have hm21 : m 21 = ((1 : ℂ)*z^1)*m 26 := by linear_combination he21
  have he22 := cert6_post_22 z hz m h ha0
  have hm22 : m 22 = ((1 : ℂ))*m 26 := by linear_combination he22
  have he23 := cert6_post_23 z hz m h ha0
  have hm23 : m 23 = ((-1 : ℂ))*m 24 + ((-1 : ℂ) + (2 : ℂ)*z^1)*m 26 + ((1 : ℂ))*m 27 := by linear_combination he23
  have he25 := cert6_post_25 z hz m h ha0
  have hm25 : m 25 = ((1 : ℂ)*z^1)*m 26 := by linear_combination he25
  funext i
  fin_cases i <;> simp [globalCandidate6,hm0,hm1,hm2,hm3,hm4,hm5,hm6,hm7,hm8,hm9,hm10,hm11,hm12,hm13,hm14,hm15,hm16,hm17,hm18,hm19,hm20,hm21,hm22,hm23,hm25]

private theorem mono5_t10 (W : BinaryWeights ℂ) :
    globalMono5 W 15 * globalMono5 W 10 = globalMono5 W 14 ^ 2 := by
  simp [globalMono5,globalProfile5,Fin.prod_univ_succ]
  ring

private theorem mono5_t9 (W : BinaryWeights ℂ) :
    globalMono5 W 15 * globalMono5 W 9 = globalMono5 W 13 * globalMono5 W 14 := by
  simp [globalMono5,globalProfile5,Fin.prod_univ_succ]
  ring

private theorem mono5_t4 (W : BinaryWeights ℂ) :
    globalMono5 W 15 * globalMono5 W 4 = globalMono5 W 14 * globalMono5 W 11 := by
  simp [globalMono5,globalProfile5,Fin.prod_univ_succ]
  ring

private theorem mono5_t5 (W : BinaryWeights ℂ) :
    globalMono5 W 15 * globalMono5 W 5 = globalMono5 W 14 * globalMono5 W 12 := by
  simp [globalMono5,globalProfile5,Fin.prod_univ_succ]
  ring

private theorem mono5_t6 (W : BinaryWeights ℂ) :
    globalMono5 W 15 * globalMono5 W 6 = globalMono5 W 13 * (W 0 ^ 3 * W 4 * W 6) := by
  simp [globalMono5,globalProfile5,Fin.prod_univ_succ]
  ring

/-- The multiplicative image removes the extra linear coordinates, even at z=-1. -/
theorem globalMono5_normal_form (z : ℂ) (hz : z ≠ 0) (W : BinaryWeights ℂ)
    (hc : commute (n:=4) (pureFace z 1 1 1) W) :
    globalMono5 W = globalCandidate5 z (globalMono5 W 12) (globalMono5 W 14) (globalMono5 W 15) := by
  let m := globalMono5 W
  have h : ∀ i k : Fin 11, globalLinear5 z m i k = 0 :=
    globalLinear5_of_commute z W hc
  have h13e := cert5_pre_m13 z hz m h
  have h13 : m 13 = z * m 14 := by linear_combination h13e
  have h9e := cert5_pre_m9 z hz m h
  have ht10 : m 15 * m 10 = m 14 ^ 2 := mono5_t10 W
  have ht9 : m 15 * m 9 = m 13 * m 14 := mono5_t9 W
  rw [h13] at ht9
  have hx0 : z * (m 14 ^ 2 - m 15 * m 14) = 0 := by
    linear_combination m 15 * h9e - (2*z+2)*ht9 + (2*z^2+z)*ht10
  have hx : m 14 ^ 2 = m 15 * m 14 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hx0).resolve_left hz)
  have hw0 : m 15 = 0 → W 0 = 0 := by
    intro hu
    have he : W 0 ^ 5 = 0 := by
      simpa [m,globalMono5,globalProfile5,Fin.prod_univ_succ] using hu
    by_contra hne
    exact (pow_ne_zero _ hne) he
  have h10 : m 10 = m 14 := by
    by_cases hu : m 15 = 0
    · have hW := hw0 hu
      simp [m,globalMono5,globalProfile5,Fin.prod_univ_succ,hW]
    · have he : m 15 * (m 10 - m 14) = 0 := by linear_combination ht10 + hx
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hu)
  have h9 : m 9 = z * m 14 := by
    by_cases hu : m 15 = 0
    · have hW := hw0 hu
      simp [m,globalMono5,globalProfile5,Fin.prod_univ_succ,hW]
    · have he : m 15 * (m 9 - z * m 14) = 0 := by linear_combination ht9 + z*hx
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hu)
  have ha0 : ((1 : ℂ))*m 9 + ((-1 : ℂ)*z^1)*m 14 = 0 := by linear_combination h9
  have ha1 : ((1 : ℂ))*m 10 + ((-1 : ℂ))*m 14 = 0 := by linear_combination h10
  have ha2 : ((1 : ℂ))*m 11 + ((1 : ℂ))*m 12 + ((1 : ℂ) + (-2 : ℂ)*z^1)*m 14 + ((-1 : ℂ))*m 15 = 0 := by
    by_cases hxz : m 14 = 0
    · have h6 : m 6 = 0 := by
        by_cases hu : m 15 = 0
        · have hW := hw0 hu
          simp [m,globalMono5,globalProfile5,Fin.prod_univ_succ,hW]
        · have ht6 : m 15 * m 6 = m 13 * (W 0 ^ 3 * W 4 * W 6) := mono5_t6 W
          rw [h13,hxz,mul_zero,zero_mul] at ht6
          exact (mul_eq_zero.mp ht6).resolve_left hu
      exact cert5_zero_sum z hz m h ha0 ha1 (by simpa using hxz) (by simpa using h6)
    · have he : m 14 * (m 14 - m 15) = 0 := by linear_combination hx
      have hU : m 14 = m 15 := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hxz)
      have h4 := cert5_aug_m4 z hz m h ha0 ha1
      have h5 := cert5_aug_m5 z hz m h ha0 ha1
      have ht4 : m 15 * m 4 = m 14 * m 11 := mono5_t4 W
      have ht5 : m 15 * m 5 = m 14 * m 12 := mono5_t5 W
      rw [← hU] at ht4 ht5
      have hGe : m 14 * (m 11 - z * m 14) = 0 := by linear_combination m 14*h4 - ht4
      have hBe : m 14 * (m 12 - z * m 14) = 0 := by linear_combination m 14*h5 - ht5
      have hG := sub_eq_zero.mp ((mul_eq_zero.mp hGe).resolve_left hxz)
      have hB := sub_eq_zero.mp ((mul_eq_zero.mp hBe).resolve_left hxz)
      linear_combination hG+hB+hU
  exact globalLinear5_normal_form z hz m h ha0 ha1 ha2

private theorem mono6_t22 (W : BinaryWeights ℂ) :
    globalMono6 W 26 ^ 2 = globalMono6 W 27 * globalMono6 W 22 := by
  simp [globalMono6,globalProfile6,Fin.prod_univ_succ]
  ring

private theorem mono6_t11 (W : BinaryWeights ℂ) :
    globalMono6 W 11 * globalMono6 W 27 ^ 2 = globalMono6 W 26 ^ 3 := by
  simp [globalMono6,globalProfile6,Fin.prod_univ_succ]
  ring

private theorem mono6_t5 (W : BinaryWeights ℂ) :
    globalMono6 W 5 ^ 3 = globalMono6 W 11 * globalMono6 W 0 ^ 2 := by
  simp [globalMono6,globalProfile6,Fin.prod_univ_succ]
  ring

/-- The exceptional z=-1 kernel direction cannot survive the monomial constraints. -/
theorem globalMono6_normal_form (z : ℂ) (hz : z ≠ 0) (W : BinaryWeights ℂ)
    (hc : commute (n:=5) (pureFace z 1 1 1) W) :
    globalMono6 W = globalCandidate6 z (globalMono6 W 24) (globalMono6 W 26) (globalMono6 W 27) := by
  let m := globalMono6 W
  have h : ∀ i k : Fin 18, globalLinear6 z m i k = 0 :=
    globalLinear6_of_commute z W hc
  have h22e := cert6_pre_m22 z hz m h
  have h22 : m 22 = m 26 := by linear_combination h22e
  have hx : m 26 ^ 2 = m 27 * m 26 := by
    have ht : m 26 ^ 2 = m 27 * m 22 := mono6_t22 W
    rwa [h22] at ht
  have h11 : m 11 = m 26 := by
    by_cases hu : m 27 = 0
    · have hxe : m 26 ^ 2 = 0 := by simpa [hu] using hx
      have hxz : m 26 = 0 := by
        by_contra hne
        exact (pow_ne_zero _ hne) hxe
      by_cases hzp : z+1=0
      · have hzneg : z = -1 := by linear_combination hzp
        have h5e := cert6_pre_m5 z hz m h
        have h0e := cert6_pre_m0 z hz m h
        have h5 : m 5 = m 11 := by
          rw [hxz] at h5e
          linear_combination h5e
        have h0 : m 0 = -2 * m 11 := by
          rw [hxz,hu] at h0e
          linear_combination h0e
        have ht : m 5 ^ 3 = m 11 * m 0 ^ 2 := mono6_t5 W
        rw [h5,h0] at ht
        have he : m 11 ^ 3 = 0 := by linear_combination (- (1/3 : ℂ))*ht
        rw [hxz]
        by_contra hne
        exact (pow_ne_zero _ hne) he
      · have h11e := cert6_pre_m11 z hz m h
        have he : (z+1)*(m 11-m 26)=0 := by linear_combination h11e
        exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hzp)
    · have ht : m 11 * m 27 ^ 2 = m 26 ^ 3 := mono6_t11 W
      have he : m 27 ^ 2 * (m 11 - m 26) = 0 := by
        linear_combination ht + (m 26 + m 27)*hx
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hu))
  exact globalLinear6_normal_form z hz m h (by linear_combination h11)

/-- Two multiplicative identities in the actual monomial image. -/
theorem globalMono5_toric (W : BinaryWeights ℂ) :
    globalMono5 W 14 ^ 2 = globalMono5 W 15 * globalMono5 W 10 ∧
    globalMono5 W 12 * globalMono5 W 11 = globalMono5 W 13 * globalMono5 W 8 := by
  constructor <;>
    simp [globalMono5,globalProfile5,Fin.prod_univ_succ] <;> ring

theorem globalCandidate5_scale (z k b x u : ℂ) :
    globalCandidate5 z (k*b) (k*x) (k*u) = k • globalCandidate5 z b x u := by
  funext p
  fin_cases p <;> simp [globalCandidate5,Pi.smul_apply,smul_eq_mul] <;> ring

theorem globalCandidate5_pure (z : ℂ) :
    globalCandidate5 z z 1 1 = globalMono5 (pureFace z 1 1 1) := by
  funext p
  fin_cases p <;>
    simp [globalCandidate5,globalMono5,globalProfile5,pureFace,Fin.prod_univ_succ] <;> ring

theorem globalCandidate5_shift (z : ℂ) :
    globalCandidate5 z 1 0 1 = globalMono5 (shiftFace (K:=ℂ)) := by
  funext p
  fin_cases p <;>
    simp [globalCandidate5,globalMono5,globalProfile5,shiftFace,Fin.prod_univ_succ]

theorem globalCandidate5_inverse (z : ℂ) :
    globalCandidate5 z 0 0 1 = globalMono5 (inverseShiftFace (K:=ℂ)) := by
  funext p
  fin_cases p <;>
    simp [globalCandidate5,globalMono5,globalProfile5,inverseShiftFace,Fin.prod_univ_succ]

/-- The intersection of the linear commutant with the monomial image
contains only the three transfer directions. This also covers all zero supports. -/
theorem globalMono5_classification (z : ℂ) (hz : z ≠ 0) (W : BinaryWeights ℂ)
    (h : commute (n:=4) (pureFace z 1 1 1) W) :
    ∃ k : ℂ, globalMono5 W = k • globalMono5 (pureFace z 1 1 1) ∨
      globalMono5 W = k • globalMono5 (shiftFace (K:=ℂ)) ∨
      globalMono5 W = k • globalMono5 (inverseShiftFace (K:=ℂ)) := by
  let m := globalMono5 W
  have hn : m = globalCandidate5 z (m 12) (m 14) (m 15) :=
    globalMono5_normal_form z hz W h
  have h33 : m 10 = m 14 := by
    simpa [globalCandidate5] using congrFun hn 10
  have h36 : m 13 = z*m 14 := by
    have he := congrFun hn 13
    simp [globalCandidate5] at he
    linear_combination he
  have h31 : m 8 = z*m 14 := by
    have he := congrFun hn 8
    simp [globalCandidate5] at he
    linear_combination he
  have h34 : m 11 = -m 12+(2*z-1)*m 14+m 15 := by
    have he := congrFun hn 11
    simp [globalCandidate5] at he
    linear_combination he
  have ht := globalMono5_toric W
  change m 14 ^ 2 = m 15*m 10 ∧ m 12*m 11 = m 13*m 8 at ht
  obtain ⟨hx,hb⟩ := ht
  rw [h33] at hx
  rw [h36,h31] at hb
  by_cases hzero : m 14=0
  · have hprod : m 12*m 11=0 := by simpa [hzero] using hb
    rcases mul_eq_zero.mp hprod with hB|hG
    · refine ⟨m 15,Or.inr (Or.inr ?_)⟩
      change m = m 15 • globalMono5 (inverseShiftFace (K:=ℂ))
      calc
        m = globalCandidate5 z (m 12) (m 14) (m 15) := hn
        _ = globalCandidate5 z (m 15*0) (m 15*0) (m 15*1) := by rw [hB,hzero]; simp
        _ = m 15 • globalMono5 (inverseShiftFace (K:=ℂ)) := by
          rw [globalCandidate5_scale,globalCandidate5_inverse]
    · have hB : m 12=m 15 := by
        rw [hG,hzero] at h34
        linear_combination h34
      refine ⟨m 15,Or.inr (Or.inl ?_)⟩
      change m = m 15 • globalMono5 (shiftFace (K:=ℂ))
      calc
        m = globalCandidate5 z (m 12) (m 14) (m 15) := hn
        _ = globalCandidate5 z (m 15*1) (m 15*0) (m 15*1) := by rw [hB,hzero]; simp
        _ = m 15 • globalMono5 (shiftFace (K:=ℂ)) := by
          rw [globalCandidate5_scale,globalCandidate5_shift]
  · have hprod : m 14*(m 14-m 15)=0 := by linear_combination hx
    have hU : m 14=m 15 := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hzero)
    have hs : m 12+m 11=2*z*m 14 := by
      rw [← hU] at h34
      linear_combination h34
    have hsq : (m 12-z*m 14)^2=0 := by
      linear_combination m 12*hs-hb
    have hB : m 12=z*m 14 := by
      rw [pow_two] at hsq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).elim id id)
    refine ⟨m 14,Or.inl ?_⟩
    change m = m 14 • globalMono5 (pureFace z 1 1 1)
    calc
      m = globalCandidate5 z (m 12) (m 14) (m 15) := hn
      _ = globalCandidate5 z (m 14*z) (m 14*1) (m 14*1) := by rw [hB,← hU,mul_comm z]; simp
      _ = m 14 • globalMono5 (pureFace z 1 1 1) := by
        rw [globalCandidate5_scale,globalCandidate5_pure]

/-- Monomial proportionality implies proportionality of the actual matrices,
including the entries outside compatible support. -/
theorem globalMono5_transfer (W V : BinaryWeights ℂ) (k : ℂ)
    (h : globalMono5 W = k • globalMono5 V) :
    transfer (n:=4) W = k • transfer V := by
  ext x y
  obtain ⟨i,rfl⟩ := rankRowEquiv5.surjective x
  obtain ⟨j,rfl⟩ := rankRowEquiv5.surjective y
  change transfer W (rankActualRow5 i) (rankActualRow5 j) =
      k * transfer V (rankActualRow5 i) (rankActualRow5 j)
  rw [globalEntry5_actual,globalEntry5_actual,h]
  unfold globalEntry5
  split <;> simp [Pi.smul_apply,smul_eq_mul]

theorem binary5_commute_classification (z : ℂ) (W : BinaryWeights ℂ) (hz : z ≠ 0)
    (h : commute (n:=4) (pureFace z 1 1 1) W) :
    ∃ k : ℂ, transfer (n:=4) W = k • transfer (pureFace z 1 1 1) ∨
      transfer (n:=4) W = k • transfer (shiftFace (K:=ℂ)) ∨
      transfer (n:=4) W = k • transfer (inverseShiftFace (K:=ℂ)) := by
  obtain ⟨k,hk|hk|hk⟩ := globalMono5_classification z hz W h
  · exact ⟨k,Or.inl (globalMono5_transfer _ _ k hk)⟩
  · exact ⟨k,Or.inr (Or.inl (globalMono5_transfer _ _ k hk))⟩
  · exact ⟨k,Or.inr (Or.inr (globalMono5_transfer _ _ k hk))⟩

theorem binary5_commute_iff (z : ℂ) (W : BinaryWeights ℂ) (hz : z ≠ 0) :
    commute (n:=4) (pureFace z 1 1 1) W ↔
    ∃ k : ℂ, transfer (n:=4) W = k • transfer (pureFace z 1 1 1) ∨
      transfer (n:=4) W = k • transfer (shiftFace (K:=ℂ)) ∨
      transfer (n:=4) W = k • transfer (inverseShiftFace (K:=ℂ)) :=
  ⟨binary5_commute_classification z W hz,binary_commute_of_classification z W⟩

theorem binaryCommutation_five : binaryCommutation 4 := by
  intro z hz W _
  exact binary5_commute_iff z W hz


/-- Two multiplicative identities in the actual monomial image. -/
theorem globalMono6_toric (W : BinaryWeights ℂ) :
    globalMono6 W 26 ^ 2 = globalMono6 W 27 * globalMono6 W 22 ∧
    globalMono6 W 24 * globalMono6 W 23 = globalMono6 W 25 * globalMono6 W 20 := by
  constructor <;>
    simp [globalMono6,globalProfile6,Fin.prod_univ_succ] <;> ring

theorem globalCandidate6_scale (z k b x u : ℂ) :
    globalCandidate6 z (k*b) (k*x) (k*u) = k • globalCandidate6 z b x u := by
  funext p
  fin_cases p <;> simp [globalCandidate6,Pi.smul_apply,smul_eq_mul] <;> ring

theorem globalCandidate6_pure (z : ℂ) :
    globalCandidate6 z z 1 1 = globalMono6 (pureFace z 1 1 1) := by
  funext p
  fin_cases p <;>
    simp [globalCandidate6,globalMono6,globalProfile6,pureFace,Fin.prod_univ_succ] <;> ring

theorem globalCandidate6_shift (z : ℂ) :
    globalCandidate6 z 1 0 1 = globalMono6 (shiftFace (K:=ℂ)) := by
  funext p
  fin_cases p <;>
    simp [globalCandidate6,globalMono6,globalProfile6,shiftFace,Fin.prod_univ_succ]

theorem globalCandidate6_inverse (z : ℂ) :
    globalCandidate6 z 0 0 1 = globalMono6 (inverseShiftFace (K:=ℂ)) := by
  funext p
  fin_cases p <;>
    simp [globalCandidate6,globalMono6,globalProfile6,inverseShiftFace,Fin.prod_univ_succ]

/-- The intersection of the linear commutant with the monomial image
contains only the three transfer directions. This also covers all zero supports. -/
theorem globalMono6_classification (z : ℂ) (hz : z ≠ 0) (W : BinaryWeights ℂ)
    (h : commute (n:=5) (pureFace z 1 1 1) W) :
    ∃ k : ℂ, globalMono6 W = k • globalMono6 (pureFace z 1 1 1) ∨
      globalMono6 W = k • globalMono6 (shiftFace (K:=ℂ)) ∨
      globalMono6 W = k • globalMono6 (inverseShiftFace (K:=ℂ)) := by
  let m := globalMono6 W
  have hn : m = globalCandidate6 z (m 24) (m 26) (m 27) :=
    globalMono6_normal_form z hz W h
  have h33 : m 22 = m 26 := by
    simpa [globalCandidate6] using congrFun hn 22
  have h36 : m 25 = z*m 26 := by
    have he := congrFun hn 25
    simp [globalCandidate6] at he
    linear_combination he
  have h31 : m 20 = z*m 26 := by
    have he := congrFun hn 20
    simp [globalCandidate6] at he
    linear_combination he
  have h34 : m 23 = -m 24+(2*z-1)*m 26+m 27 := by
    have he := congrFun hn 23
    simp [globalCandidate6] at he
    linear_combination he
  have ht := globalMono6_toric W
  change m 26 ^ 2 = m 27*m 22 ∧ m 24*m 23 = m 25*m 20 at ht
  obtain ⟨hx,hb⟩ := ht
  rw [h33] at hx
  rw [h36,h31] at hb
  by_cases hzero : m 26=0
  · have hprod : m 24*m 23=0 := by simpa [hzero] using hb
    rcases mul_eq_zero.mp hprod with hB|hG
    · refine ⟨m 27,Or.inr (Or.inr ?_)⟩
      change m = m 27 • globalMono6 (inverseShiftFace (K:=ℂ))
      calc
        m = globalCandidate6 z (m 24) (m 26) (m 27) := hn
        _ = globalCandidate6 z (m 27*0) (m 27*0) (m 27*1) := by rw [hB,hzero]; simp
        _ = m 27 • globalMono6 (inverseShiftFace (K:=ℂ)) := by
          rw [globalCandidate6_scale,globalCandidate6_inverse]
    · have hB : m 24=m 27 := by
        rw [hG,hzero] at h34
        linear_combination h34
      refine ⟨m 27,Or.inr (Or.inl ?_)⟩
      change m = m 27 • globalMono6 (shiftFace (K:=ℂ))
      calc
        m = globalCandidate6 z (m 24) (m 26) (m 27) := hn
        _ = globalCandidate6 z (m 27*1) (m 27*0) (m 27*1) := by rw [hB,hzero]; simp
        _ = m 27 • globalMono6 (shiftFace (K:=ℂ)) := by
          rw [globalCandidate6_scale,globalCandidate6_shift]
  · have hprod : m 26*(m 26-m 27)=0 := by linear_combination hx
    have hU : m 26=m 27 := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hzero)
    have hs : m 24+m 23=2*z*m 26 := by
      rw [← hU] at h34
      linear_combination h34
    have hsq : (m 24-z*m 26)^2=0 := by
      linear_combination m 24*hs-hb
    have hB : m 24=z*m 26 := by
      rw [pow_two] at hsq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).elim id id)
    refine ⟨m 26,Or.inl ?_⟩
    change m = m 26 • globalMono6 (pureFace z 1 1 1)
    calc
      m = globalCandidate6 z (m 24) (m 26) (m 27) := hn
      _ = globalCandidate6 z (m 26*z) (m 26*1) (m 26*1) := by rw [hB,← hU,mul_comm z]; simp
      _ = m 26 • globalMono6 (pureFace z 1 1 1) := by
        rw [globalCandidate6_scale,globalCandidate6_pure]

/-- Monomial proportionality implies proportionality of the actual matrices,
including the entries outside compatible support. -/
theorem globalMono6_transfer (W V : BinaryWeights ℂ) (k : ℂ)
    (h : globalMono6 W = k • globalMono6 V) :
    transfer (n:=5) W = k • transfer V := by
  ext x y
  obtain ⟨i,rfl⟩ := rankRowEquiv6.surjective x
  obtain ⟨j,rfl⟩ := rankRowEquiv6.surjective y
  change transfer W (rankActualRow6 i) (rankActualRow6 j) =
      k * transfer V (rankActualRow6 i) (rankActualRow6 j)
  rw [globalEntry6_actual,globalEntry6_actual,h]
  unfold globalEntry6
  split <;> simp [Pi.smul_apply,smul_eq_mul]

theorem binary6_commute_classification (z : ℂ) (W : BinaryWeights ℂ) (hz : z ≠ 0)
    (h : commute (n:=5) (pureFace z 1 1 1) W) :
    ∃ k : ℂ, transfer (n:=5) W = k • transfer (pureFace z 1 1 1) ∨
      transfer (n:=5) W = k • transfer (shiftFace (K:=ℂ)) ∨
      transfer (n:=5) W = k • transfer (inverseShiftFace (K:=ℂ)) := by
  obtain ⟨k,hk|hk|hk⟩ := globalMono6_classification z hz W h
  · exact ⟨k,Or.inl (globalMono6_transfer _ _ k hk)⟩
  · exact ⟨k,Or.inr (Or.inl (globalMono6_transfer _ _ k hk))⟩
  · exact ⟨k,Or.inr (Or.inr (globalMono6_transfer _ _ k hk))⟩

theorem binary6_commute_iff (z : ℂ) (W : BinaryWeights ℂ) (hz : z ≠ 0) :
    commute (n:=5) (pureFace z 1 1 1) W ↔
    ∃ k : ℂ, transfer (n:=5) W = k • transfer (pureFace z 1 1 1) ∨
      transfer (n:=5) W = k • transfer (shiftFace (K:=ℂ)) ∨
      transfer (n:=5) W = k • transfer (inverseShiftFace (K:=ℂ)) :=
  ⟨binary6_commute_classification z W hz,binary_commute_of_classification z W⟩

theorem binaryCommutation_six : binaryCommutation 5 := by
  intro z hz W _
  exact binary6_commute_iff z W hz


end Paper.Transfer
