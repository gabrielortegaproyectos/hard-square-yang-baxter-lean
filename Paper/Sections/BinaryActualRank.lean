import Paper.Sections.BinaryActualDerivative

namespace Paper.Transfer

open Paper.FaceEquation

/-! Exact identification of the selected certificate rows with actual
commutator slopes. The existing coefficient certificates are reused;
the selected finite sums are expanded before polynomial normalization. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binarySlope5_a0 (z : ℂ) (xs : Fin 4 → ℂ) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow5 0) (rankActualRow5 10) =
      binaryRankEquation 5 z xs 0 10 := by
  rw [binarySlope5_strip, binaryRankEquation, binaryRankRow5_a0]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, binaryRankStripLog5]
  change (z^(0 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((z^(1 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((2 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((2 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))) = _
  simp [binaryRankEval, List.getD]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binarySlope5_a1 (z : ℂ) (xs : Fin 4 → ℂ) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow5 10) (rankActualRow5 8) =
      binaryRankEquation 5 z xs 10 8 := by
  rw [binarySlope5_strip, binaryRankEquation, binaryRankRow5_a1]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, binaryRankStripLog5]
  change (z^(0 + 1) * ((((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 1) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 1) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((z^(1 + 1) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 1) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((2 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 1) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((2 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))) = _
  simp [binaryRankEval, List.getD]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binarySlope5_a2 (z : ℂ) (xs : Fin 4 → ℂ) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow5 10) (rankActualRow5 0) =
      binaryRankEquation 5 z xs 10 0 := by
  rw [binarySlope5_strip, binaryRankEquation, binaryRankRow5_a2]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, binaryRankStripLog5]
  change (z^(0 + 0) * ((((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 0) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 0) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((z^(1 + 0) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 0) * ((((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((2 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 0) * ((((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((2 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))) = _
  simp [binaryRankEval, List.getD]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binarySlope5_a3 (z : ℂ) (xs : Fin 4 → ℂ) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow5 8) (rankActualRow5 7) =
      binaryRankEquation 5 z xs 8 7 := by
  rw [binarySlope5_strip, binaryRankEquation, binaryRankRow5_a3]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, binaryRankStripLog5]
  change (z^(0 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((z^(1 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((2 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))) = _
  simp [binaryRankEval, List.getD]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binarySlope5_b0 (z : ℂ) (xs : Fin 4 → ℂ) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow5 10) (rankActualRow5 5) =
      binaryRankEquation 5 z xs 10 5 := by
  rw [binarySlope5_strip, binaryRankEquation, binaryRankRow5_b0]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, binaryRankStripLog5]
  change (z^(0 + 1) * ((((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 1) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 1) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))) = _
  simp [binaryRankEval, List.getD]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binarySlope5_b1 (z : ℂ) (xs : Fin 4 → ℂ) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow5 8) (rankActualRow5 8) =
      binaryRankEquation 5 z xs 8 8 := by
  rw [binarySlope5_strip, binaryRankEquation, binaryRankRow5_b1]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, binaryRankStripLog5]
  change (z^(0 + 1) * ((((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 1) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 1) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 1) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 1) * ((((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 1) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 1) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 1) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))) = _
  simp [binaryRankEval, List.getD]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binarySlope5_b2 (z : ℂ) (xs : Fin 4 → ℂ) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow5 8) (rankActualRow5 10) =
      binaryRankEquation 5 z xs 8 10 := by
  rw [binarySlope5_strip, binaryRankEquation, binaryRankRow5_b2]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, binaryRankStripLog5]
  change (z^(0 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((z^(1 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((2 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((2 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))) = _
  simp [binaryRankEval, List.getD]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binarySlope5_b3 (z : ℂ) (xs : Fin 4 → ℂ) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow5 8) (rankActualRow5 0) =
      binaryRankEquation 5 z xs 8 0 := by
  rw [binarySlope5_strip, binaryRankEquation, binaryRankRow5_b3]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, binaryRankStripLog5]
  change (z^(0 + 0) * ((((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 0) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 0) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 0) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 0) * ((((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 0) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 0) * ((((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 0) * ((((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))) = _
  simp [binaryRankEval, List.getD]
  ring

set_option maxHeartbeats 12000000 in
theorem binaryRank5_selected (z : ℂ) (hz : z ≠ 0) (xs : Fin 4 → ℂ)
    (ha0_eq : binaryRankEquation 5 z xs 0 10 = 0)
    (ha1_eq : binaryRankEquation 5 z xs 10 8 = 0)
    (ha2_eq : binaryRankEquation 5 z xs 10 0 = 0)
    (ha3_eq : binaryRankEquation 5 z xs 8 7 = 0)
    (hb0_eq : binaryRankEquation 5 z xs 10 5 = 0)
    (hb1_eq : binaryRankEquation 5 z xs 8 8 = 0)
    (hb2_eq : binaryRankEquation 5 z xs 8 10 = 0)
    (hb3_eq : binaryRankEquation 5 z xs 8 0 = 0) :
    xs 0 = 0 ∧ xs 1 = 0 ∧ xs 2 = 0 ∧ xs 3 = 0 := by
  have ha0 : ((1 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 0 + ((2 : ℂ) * z^3 + (3 : ℂ) * z^4) * xs 1 + ((2 : ℂ) * z^2 + (1 : ℂ) * z^3 + (-3 : ℂ) * z^4) * xs 2 + ((2 : ℂ) * z^3 + (3 : ℂ) * z^4) * xs 3 = 0 := by
    have he := ha0_eq
    rw [binaryRankEquation, binaryRankRow5_a0] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have ha1 : ((-2 : ℂ) * z^1 + (-2 : ℂ) * z^2 + (1 : ℂ) * z^3) * xs 0 + ((-1 : ℂ) * z^2 + (-1 : ℂ) * z^3) * xs 1 + ((1 : ℂ) * z^1 + (1 : ℂ) * z^2) * xs 2 + ((-1 : ℂ) * z^2 + (-2 : ℂ) * z^3) * xs 3 = 0 := by
    have he := ha1_eq
    rw [binaryRankEquation, binaryRankRow5_a1] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have ha2 : ((-2 : ℂ) + (-1 : ℂ) * z^1 + (3 : ℂ) * z^2) * xs 0 + ((-2 : ℂ) * z^1 + (-3 : ℂ) * z^2) * xs 1 + ((-1 : ℂ) * z^1 + (-1 : ℂ) * z^2) * xs 2 + ((-2 : ℂ) * z^1 + (-3 : ℂ) * z^2) * xs 3 = 0 := by
    have he := ha2_eq
    rw [binaryRankEquation, binaryRankRow5_a2] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have ha3 : ((-1 : ℂ) * z^2 + (-1 : ℂ) * z^3) * xs 0 + ((1 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 1 + ((2 : ℂ) * z^2 + (1 : ℂ) * z^3 + (-1 : ℂ) * z^4) * xs 2 + ((1 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 3 = 0 := by
    have he := ha3_eq
    rw [binaryRankEquation, binaryRankRow5_a3] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have hb0 : ((-2 : ℂ) * z^1 + (-1 : ℂ) * z^2) * xs 0 + ((-1 : ℂ) * z^2) * xs 1 + ((1 : ℂ) * z^1 + (1 : ℂ) * z^2) * xs 2 + ((-1 : ℂ) * z^2) * xs 3 = 0 := by
    have he := hb0_eq
    rw [binaryRankEquation, binaryRankRow5_b0] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have hb1 : ((-1 : ℂ) * z^1 + (3 : ℂ) * z^3) * xs 0 + (0 : ℂ) * xs 1 + ((1 : ℂ) * z^1 + (-3 : ℂ) * z^3) * xs 2 + (0 : ℂ) * xs 3 = 0 := by
    have he := hb1_eq
    rw [binaryRankEquation, binaryRankRow5_b1] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have hb2 : ((-1 : ℂ) * z^2 + (-1 : ℂ) * z^3) * xs 0 + ((1 : ℂ) * z^3 + (2 : ℂ) * z^4) * xs 1 + ((2 : ℂ) * z^2 + (2 : ℂ) * z^3 + (-1 : ℂ) * z^4) * xs 2 + ((1 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 3 = 0 := by
    have he := hb2_eq
    rw [binaryRankEquation, binaryRankRow5_b2] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have hb3 : ((-1 : ℂ) + (1 : ℂ) * z^1 + (5 : ℂ) * z^2) * xs 0 + ((-1 : ℂ) * z^1 + (-2 : ℂ) * z^2) * xs 1 + ((-3 : ℂ) * z^1 + (-4 : ℂ) * z^2) * xs 2 + ((-1 : ℂ) * z^1 + (-2 : ℂ) * z^2) * xs 3 = 0 := by
    have he := hb3_eq
    rw [binaryRankEquation, binaryRankRow5_b3] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have ea0 : z^9 * (((2 : ℂ) + (4 : ℂ) * z^1 + (-2 : ℂ) * z^2 + (-8 : ℂ) * z^3 + (-4 : ℂ) * z^4) * xs 0) = 0 := by
    linear_combination ((4 : ℂ) * z^6 + (7 : ℂ) * z^7 + (-1 : ℂ) * z^8 + (-4 : ℂ) * z^9) * ha0 + ((2 : ℂ) * z^8 + (5 : ℂ) * z^9 + (3 : ℂ) * z^10) * ha2 + ((-4 : ℂ) * z^6 + (-6 : ℂ) * z^7 + (8 : ℂ) * z^8 + (12 : ℂ) * z^9) * ha3
  have a0 : ((2 : ℂ) + (4 : ℂ) * z^1 + (-2 : ℂ) * z^2 + (-8 : ℂ) * z^3 + (-4 : ℂ) * z^4) * xs 0 = 0 :=
    (mul_eq_zero.mp ea0).resolve_left (pow_ne_zero _ hz)
  have eb0 : z^9 * (((-1 : ℂ) + (3 : ℂ) * z^2) * xs 0) = 0 := by
    linear_combination ((1 : ℂ) * z^6 + (2 : ℂ) * z^7 + (-3 : ℂ) * z^8 + (-6 : ℂ) * z^9) * hb0 + ((-1 : ℂ) * z^6 + (-6 : ℂ) * z^7 + (-6 : ℂ) * z^8) * hb1 + ((-1 : ℂ) * z^7 + (3 : ℂ) * z^9) * hb3
  have b0 : ((-1 : ℂ) + (3 : ℂ) * z^2) * xs 0 = 0 :=
    (mul_eq_zero.mp eb0).resolve_left (pow_ne_zero _ hz)
  have e0 : (4 : ℂ) * xs 0 = 0 := by
    linear_combination ((18 : ℂ) + (-27 : ℂ) * z^1) * a0 + ((32 : ℂ) + (18 : ℂ) * z^1 + (-48 : ℂ) * z^2 + (-36 : ℂ) * z^3) * b0
  have ea1 : z^9 * (((2 : ℂ) + (4 : ℂ) * z^1 + (-2 : ℂ) * z^2 + (-8 : ℂ) * z^3 + (-4 : ℂ) * z^4) * xs 1) = 0 := by
    linear_combination ((-3 : ℂ) * z^5 + (-6 : ℂ) * z^6 + (-2 : ℂ) * z^7 + (-1 : ℂ) * z^8 + (-2 : ℂ) * z^9) * ha0 + ((2 : ℂ) * z^6 + (4 : ℂ) * z^7 + (-2 : ℂ) * z^8 + (-8 : ℂ) * z^9 + (-4 : ℂ) * z^10) * ha1 + ((-3 : ℂ) * z^7 + (-8 : ℂ) * z^8 + (-4 : ℂ) * z^9 + (3 : ℂ) * z^10 + (2 : ℂ) * z^11) * ha2 + ((2 : ℂ) * z^5 + (2 : ℂ) * z^6 + (-6 : ℂ) * z^7 + (-4 : ℂ) * z^8 + (4 : ℂ) * z^9) * ha3
  have a1 : ((2 : ℂ) + (4 : ℂ) * z^1 + (-2 : ℂ) * z^2 + (-8 : ℂ) * z^3 + (-4 : ℂ) * z^4) * xs 1 = 0 :=
    (mul_eq_zero.mp ea1).resolve_left (pow_ne_zero _ hz)
  have eb1 : z^9 * (((-1 : ℂ) + (3 : ℂ) * z^2) * xs 1) = 0 := by
    linear_combination ((1 : ℂ) * z^7 + (-3 : ℂ) * z^9) * hb0 + ((2 : ℂ) * z^6 + (-2 : ℂ) * z^7 + (-6 : ℂ) * z^8) * hb1 + ((-1 : ℂ) * z^5 + (3 : ℂ) * z^7) * hb2 + ((-1 : ℂ) * z^7 + (3 : ℂ) * z^9) * hb3
  have b1 : ((-1 : ℂ) + (3 : ℂ) * z^2) * xs 1 = 0 :=
    (mul_eq_zero.mp eb1).resolve_left (pow_ne_zero _ hz)
  have e1 : (4 : ℂ) * xs 1 = 0 := by
    linear_combination ((18 : ℂ) + (-27 : ℂ) * z^1) * a1 + ((32 : ℂ) + (18 : ℂ) * z^1 + (-48 : ℂ) * z^2 + (-36 : ℂ) * z^3) * b1
  have ea2 : z^9 * (((2 : ℂ) + (4 : ℂ) * z^1 + (-2 : ℂ) * z^2 + (-8 : ℂ) * z^3 + (-4 : ℂ) * z^4) * xs 2) = 0 := by
    linear_combination ((4 : ℂ) * z^6 + (8 : ℂ) * z^7 + (1 : ℂ) * z^8 + (-3 : ℂ) * z^9) * ha0 + ((2 : ℂ) * z^8 + (6 : ℂ) * z^9 + (5 : ℂ) * z^10 + (1 : ℂ) * z^11) * ha2 + ((-4 : ℂ) * z^6 + (-6 : ℂ) * z^7 + (8 : ℂ) * z^8 + (12 : ℂ) * z^9) * ha3
  have a2 : ((2 : ℂ) + (4 : ℂ) * z^1 + (-2 : ℂ) * z^2 + (-8 : ℂ) * z^3 + (-4 : ℂ) * z^4) * xs 2 = 0 :=
    (mul_eq_zero.mp ea2).resolve_left (pow_ne_zero _ hz)
  have eb2 : z^9 * (((-1 : ℂ) + (3 : ℂ) * z^2) * xs 2) = 0 := by
    linear_combination ((1 : ℂ) * z^6 + (2 : ℂ) * z^7 + (-3 : ℂ) * z^8 + (-6 : ℂ) * z^9) * hb0 + ((-1 : ℂ) * z^6 + (-6 : ℂ) * z^7 + (-7 : ℂ) * z^8) * hb1 + ((-1 : ℂ) * z^7 + (3 : ℂ) * z^9) * hb3
  have b2 : ((-1 : ℂ) + (3 : ℂ) * z^2) * xs 2 = 0 :=
    (mul_eq_zero.mp eb2).resolve_left (pow_ne_zero _ hz)
  have e2 : (4 : ℂ) * xs 2 = 0 := by
    linear_combination ((18 : ℂ) + (-27 : ℂ) * z^1) * a2 + ((32 : ℂ) + (18 : ℂ) * z^1 + (-48 : ℂ) * z^2 + (-36 : ℂ) * z^3) * b2
  have ea3 : z^9 * (((2 : ℂ) + (4 : ℂ) * z^1 + (-2 : ℂ) * z^2 + (-8 : ℂ) * z^3 + (-4 : ℂ) * z^4) * xs 3) = 0 := by
    linear_combination ((-1 : ℂ) * z^5 + (1 : ℂ) * z^6 + (7 : ℂ) * z^7 + (4 : ℂ) * z^8 + (-1 : ℂ) * z^9) * ha0 + ((-2 : ℂ) * z^6 + (-4 : ℂ) * z^7 + (2 : ℂ) * z^8 + (8 : ℂ) * z^9 + (4 : ℂ) * z^10) * ha1 + ((1 : ℂ) * z^7 + (3 : ℂ) * z^8 + (3 : ℂ) * z^9 + (-1 : ℂ) * z^11) * ha2 + ((2 : ℂ) * z^5 + (2 : ℂ) * z^6 + (-6 : ℂ) * z^7 + (-4 : ℂ) * z^8 + (4 : ℂ) * z^9) * ha3
  have a3 : ((2 : ℂ) + (4 : ℂ) * z^1 + (-2 : ℂ) * z^2 + (-8 : ℂ) * z^3 + (-4 : ℂ) * z^4) * xs 3 = 0 :=
    (mul_eq_zero.mp ea3).resolve_left (pow_ne_zero _ hz)
  have eb3 : z^9 * (((-1 : ℂ) + (3 : ℂ) * z^2) * xs 3) = 0 := by
    linear_combination ((-1 : ℂ) * z^5 + (-2 : ℂ) * z^6 + (3 : ℂ) * z^7 + (6 : ℂ) * z^8) * hb0 + ((1 : ℂ) * z^5 + (4 : ℂ) * z^6 + (7 : ℂ) * z^7 + (5 : ℂ) * z^8) * hb1 + ((1 : ℂ) * z^5 + (-3 : ℂ) * z^7) * hb2 + ((1 : ℂ) * z^6 + (1 : ℂ) * z^7 + (-3 : ℂ) * z^8 + (-3 : ℂ) * z^9) * hb3
  have b3 : ((-1 : ℂ) + (3 : ℂ) * z^2) * xs 3 = 0 :=
    (mul_eq_zero.mp eb3).resolve_left (pow_ne_zero _ hz)
  have e3 : (4 : ℂ) * xs 3 = 0 := by
    linear_combination ((18 : ℂ) + (-27 : ℂ) * z^1) * a3 + ((32 : ℂ) + (18 : ℂ) * z^1 + (-48 : ℂ) * z^2 + (-36 : ℂ) * z^3) * b3
  have hc : (4 : ℂ) ≠ 0 := by norm_num
  exact ⟨(mul_eq_zero.mp e0).resolve_left hc, (mul_eq_zero.mp e1).resolve_left hc, (mul_eq_zero.mp e2).resolve_left hc, (mul_eq_zero.mp e3).resolve_left hc⟩

/-- The genuine logarithmic commutator derivative has trivial transverse kernel. -/
theorem binaryActualRank5 (z : ℂ) (hz : z ≠ 0) (xs : Fin 4 → ℂ)
    (h : ∀ x y : Row 4, binaryCommutatorSlope (pureFace z 1 1 1)
      (binaryTransverse xs) x y = 0) :
    xs 0 = 0 ∧ xs 1 = 0 ∧ xs 2 = 0 ∧ xs 3 = 0 := by
  apply binaryRank5_selected z hz xs
  · rw [← binarySlope5_a0]
    exact h _ _
  · rw [← binarySlope5_a1]
    exact h _ _
  · rw [← binarySlope5_a2]
    exact h _ _
  · rw [← binarySlope5_a3]
    exact h _ _
  · rw [← binarySlope5_b0]
    exact h _ _
  · rw [← binarySlope5_b1]
    exact h _ _
  · rw [← binarySlope5_b2]
    exact h _ _
  · rw [← binarySlope5_b3]
    exact h _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binarySlope6_a0 (z : ℂ) (xs : Fin 4 → ℂ) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow6 15) (rankActualRow6 14) =
      binaryRankEquation 6 z xs 15 14 := by
  rw [binarySlope6_strip, binaryRankEquation, binaryRankRow6_a0]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, binaryRankStripLog6]
  change (z^(0 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^(1 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((2 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((z^(1 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((2 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  simp [binaryRankEval, List.getD]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binarySlope6_a1 (z : ℂ) (xs : Fin 4 → ℂ) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow6 15) (rankActualRow6 8) =
      binaryRankEquation 6 z xs 15 8 := by
  rw [binarySlope6_strip, binaryRankEquation, binaryRankRow6_a1]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, binaryRankStripLog6]
  change (z^(0 + 1) * ((((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 1) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 1) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((z^(1 + 1) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 1) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((2 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 1) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  simp [binaryRankEval, List.getD]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binarySlope6_a2 (z : ℂ) (xs : Fin 4 → ℂ) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow6 17) (rankActualRow6 8) =
      binaryRankEquation 6 z xs 17 8 := by
  rw [binarySlope6_strip, binaryRankEquation, binaryRankRow6_a2]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, binaryRankStripLog6]
  change (z^(0 + 1) * ((((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((3 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 1) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((z^(1 + 1) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 1) * ((((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((2 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((2 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  simp [binaryRankEval, List.getD]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binarySlope6_a3 (z : ℂ) (xs : Fin 4 → ℂ) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow6 16) (rankActualRow6 15) =
      binaryRankEquation 6 z xs 16 15 := by
  rw [binarySlope6_strip, binaryRankEquation, binaryRankRow6_a3]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, binaryRankStripLog6]
  change (z^(0 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^(1 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((2 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((2 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  simp [binaryRankEval, List.getD]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binarySlope6_b0 (z : ℂ) (xs : Fin 4 → ℂ) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow6 16) (rankActualRow6 3) =
      binaryRankEquation 6 z xs 16 3 := by
  rw [binarySlope6_strip, binaryRankEquation, binaryRankRow6_b0]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, binaryRankStripLog6]
  change (z^(0 + 1) * ((((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 1) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 1) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^(1 + 1) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 1) * ((((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((2 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 1) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  simp [binaryRankEval, List.getD]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binarySlope6_b1 (z : ℂ) (xs : Fin 4 → ℂ) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow6 16) (rankActualRow6 6) =
      binaryRankEquation 6 z xs 16 6 := by
  rw [binarySlope6_strip, binaryRankEquation, binaryRankRow6_b1]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, binaryRankStripLog6]
  change (z^(0 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((z^(1 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^(1 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((z^(2 + 2) * ((((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((2 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((2 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  simp [binaryRankEval, List.getD]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binarySlope6_b2 (z : ℂ) (xs : Fin 4 → ℂ) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow6 0) (rankActualRow6 16) =
      binaryRankEquation 6 z xs 0 16 := by
  rw [binarySlope6_strip, binaryRankEquation, binaryRankRow6_b2]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, binaryRankStripLog6]
  change (z^(0 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^(1 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((2 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((2 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(3 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((2 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((2 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((3 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  simp [binaryRankEval, List.getD]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binarySlope6_b3 (z : ℂ) (xs : Fin 4 → ℂ) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow6 13) (rankActualRow6 15) =
      binaryRankEquation 6 z xs 13 15 := by
  rw [binarySlope6_strip, binaryRankEquation, binaryRankRow6_b3]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, binaryRankStripLog6]
  change (z^(0 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((z^(1 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((2 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((2 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ))))))))))))))))))) = _
  simp [binaryRankEval, List.getD]
  ring

set_option maxHeartbeats 12000000 in
theorem binaryRank6_selected (z : ℂ) (hz : z ≠ 0) (xs : Fin 4 → ℂ)
    (ha0_eq : binaryRankEquation 6 z xs 15 14 = 0)
    (ha1_eq : binaryRankEquation 6 z xs 15 8 = 0)
    (ha2_eq : binaryRankEquation 6 z xs 17 8 = 0)
    (ha3_eq : binaryRankEquation 6 z xs 16 15 = 0)
    (hb0_eq : binaryRankEquation 6 z xs 16 3 = 0)
    (hb1_eq : binaryRankEquation 6 z xs 16 6 = 0)
    (hb2_eq : binaryRankEquation 6 z xs 0 16 = 0)
    (hb3_eq : binaryRankEquation 6 z xs 13 15 = 0) :
    xs 0 = 0 ∧ xs 1 = 0 ∧ xs 2 = 0 ∧ xs 3 = 0 := by
  have ha0 : ((-2 : ℂ) * z^2 + (-3 : ℂ) * z^3) * xs 0 + (0 : ℂ) * xs 1 + ((2 : ℂ) * z^2 + (3 : ℂ) * z^3 + (-1 : ℂ) * z^4) * xs 2 + ((1 : ℂ) * z^4) * xs 3 = 0 := by
    have he := ha0_eq
    rw [binaryRankEquation, binaryRankRow6_a0] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have ha1 : ((-2 : ℂ) * z^1 + (-2 : ℂ) * z^2 + (1 : ℂ) * z^3) * xs 0 + ((-1 : ℂ) * z^2 + (-1 : ℂ) * z^3) * xs 1 + ((1 : ℂ) * z^1 + (1 : ℂ) * z^2 + (-1 : ℂ) * z^3) * xs 2 + ((-1 : ℂ) * z^2 + (-1 : ℂ) * z^3) * xs 3 = 0 := by
    have he := ha1_eq
    rw [binaryRankEquation, binaryRankRow6_a1] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have ha2 : ((-3 : ℂ) * z^1 + (-2 : ℂ) * z^2 + (1 : ℂ) * z^3) * xs 0 + ((-2 : ℂ) * z^2 + (-2 : ℂ) * z^3) * xs 1 + ((1 : ℂ) * z^1 + (2 : ℂ) * z^2 + (1 : ℂ) * z^3) * xs 2 + ((-2 : ℂ) * z^2 + (-2 : ℂ) * z^3) * xs 3 = 0 := by
    have he := ha2_eq
    rw [binaryRankEquation, binaryRankRow6_a2] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have ha3 : ((-2 : ℂ) * z^2 + (-3 : ℂ) * z^3) * xs 0 + (0 : ℂ) * xs 1 + ((2 : ℂ) * z^2 + (3 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 2 + ((-1 : ℂ) * z^4) * xs 3 = 0 := by
    have he := ha3_eq
    rw [binaryRankEquation, binaryRankRow6_a3] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have hb0 : ((-2 : ℂ) * z^1 + (-2 : ℂ) * z^2 + (2 : ℂ) * z^3) * xs 0 + ((-1 : ℂ) * z^2 + (-2 : ℂ) * z^3) * xs 1 + ((1 : ℂ) * z^1 + (1 : ℂ) * z^2) * xs 2 + ((-1 : ℂ) * z^2 + (-2 : ℂ) * z^3) * xs 3 = 0 := by
    have he := hb0_eq
    rw [binaryRankEquation, binaryRankRow6_b0] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have hb1 : ((-2 : ℂ) * z^2 + (-3 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 0 + ((-1 : ℂ) * z^4) * xs 1 + ((2 : ℂ) * z^2 + (3 : ℂ) * z^3) * xs 2 + (0 : ℂ) * xs 3 = 0 := by
    have he := hb1_eq
    rw [binaryRankEquation, binaryRankRow6_b1] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have hb2 : ((2 : ℂ) * z^3 + (3 : ℂ) * z^4 + (1 : ℂ) * z^5) * xs 0 + ((2 : ℂ) * z^3 + (5 : ℂ) * z^4 + (2 : ℂ) * z^5) * xs 1 + ((2 : ℂ) * z^2 + (2 : ℂ) * z^3 + (-5 : ℂ) * z^4 + (-3 : ℂ) * z^5) * xs 2 + ((2 : ℂ) * z^3 + (5 : ℂ) * z^4 + (2 : ℂ) * z^5) * xs 3 = 0 := by
    have he := hb2_eq
    rw [binaryRankEquation, binaryRankRow6_b2] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have hb3 : ((-1 : ℂ) * z^2 + (-1 : ℂ) * z^3 + (2 : ℂ) * z^4) * xs 0 + ((1 : ℂ) * z^3 + (2 : ℂ) * z^4) * xs 1 + ((2 : ℂ) * z^2 + (3 : ℂ) * z^3 + (-2 : ℂ) * z^4) * xs 2 + ((1 : ℂ) * z^3 + (2 : ℂ) * z^4) * xs 3 = 0 := by
    have he := hb3_eq
    rw [binaryRankEquation, binaryRankRow6_b3] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have ea0 : z^10 * (((-8 : ℂ) + (-28 : ℂ) * z^1 + (-32 : ℂ) * z^2 + (-12 : ℂ) * z^3) * xs 0) = 0 := by
    linear_combination ((-1 : ℂ) * z^7 + (-1 : ℂ) * z^8 + (3 : ℂ) * z^9 + (3 : ℂ) * z^10) * ha0 + ((8 : ℂ) * z^8 + (20 : ℂ) * z^9 + (12 : ℂ) * z^10) * ha1 + ((-4 : ℂ) * z^8 + (-10 : ℂ) * z^9 + (-6 : ℂ) * z^10) * ha2 + ((-1 : ℂ) * z^7 + (-1 : ℂ) * z^8 + (3 : ℂ) * z^9 + (3 : ℂ) * z^10) * ha3
  have a0 : ((-8 : ℂ) + (-28 : ℂ) * z^1 + (-32 : ℂ) * z^2 + (-12 : ℂ) * z^3) * xs 0 = 0 :=
    (mul_eq_zero.mp ea0).resolve_left (pow_ne_zero _ hz)
  have eb0 : z^11 * (((-1 : ℂ) + (-8 : ℂ) * z^1 + (-16 : ℂ) * z^2 + (1 : ℂ) * z^3 + (24 : ℂ) * z^4 + (12 : ℂ) * z^5) * xs 0) = 0 := by
    linear_combination ((2 : ℂ) * z^9 + (10 : ℂ) * z^10 + (16 : ℂ) * z^11 + (9 : ℂ) * z^12 + (2 : ℂ) * z^13) * hb0 + ((3 : ℂ) * z^8 + (10 : ℂ) * z^9 + (6 : ℂ) * z^10 + (-4 : ℂ) * z^11) * hb2 + ((-4 : ℂ) * z^8 + (-13 : ℂ) * z^9 + (-6 : ℂ) * z^10 + (11 : ℂ) * z^11 + (6 : ℂ) * z^12) * hb3
  have b0 : ((-1 : ℂ) + (-8 : ℂ) * z^1 + (-16 : ℂ) * z^2 + (1 : ℂ) * z^3 + (24 : ℂ) * z^4 + (12 : ℂ) * z^5) * xs 0 = 0 :=
    (mul_eq_zero.mp eb0).resolve_left (pow_ne_zero _ hz)
  have e0 : (112 : ℂ) * xs 0 = 0 := by
    linear_combination ((-1353 : ℂ) + (-8609 : ℂ) * z^1 + (-8241 : ℂ) * z^2 + (14124 : ℂ) * z^3 + (10404 : ℂ) * z^4) * a0 + ((10712 : ℂ) + (21060 : ℂ) * z^1 + (10404 : ℂ) * z^2) * b0
  have ea1 : z^10 * (((-8 : ℂ) + (-28 : ℂ) * z^1 + (-32 : ℂ) * z^2 + (-12 : ℂ) * z^3) * xs 1) = 0 := by
    linear_combination ((5 : ℂ) * z^6 + (14 : ℂ) * z^7 + (12 : ℂ) * z^8 + (4 : ℂ) * z^9 + (1 : ℂ) * z^10) * ha0 + ((-8 : ℂ) * z^7 + (-20 : ℂ) * z^8 + (-12 : ℂ) * z^9) * ha1 + ((4 : ℂ) * z^7 + (14 : ℂ) * z^8 + (16 : ℂ) * z^9 + (6 : ℂ) * z^10) * ha2 + ((-3 : ℂ) * z^6 + (-14 : ℂ) * z^7 + (-20 : ℂ) * z^8 + (-8 : ℂ) * z^9 + (1 : ℂ) * z^10) * ha3
  have a1 : ((-8 : ℂ) + (-28 : ℂ) * z^1 + (-32 : ℂ) * z^2 + (-12 : ℂ) * z^3) * xs 1 = 0 :=
    (mul_eq_zero.mp ea1).resolve_left (pow_ne_zero _ hz)
  have eb1 : z^11 * (((-1 : ℂ) + (-8 : ℂ) * z^1 + (-16 : ℂ) * z^2 + (1 : ℂ) * z^3 + (24 : ℂ) * z^4 + (12 : ℂ) * z^5) * xs 1) = 0 := by
    linear_combination ((-2 : ℂ) * z^8 + (-13 : ℂ) * z^9 + (-28 : ℂ) * z^10 + (-22 : ℂ) * z^11 + (-3 : ℂ) * z^12 + (2 : ℂ) * z^13) * hb0 + ((1 : ℂ) * z^7 + (8 : ℂ) * z^8 + (16 : ℂ) * z^9 + (-1 : ℂ) * z^10 + (-24 : ℂ) * z^11 + (-12 : ℂ) * z^12) * hb1 + ((-2 : ℂ) * z^7 + (-8 : ℂ) * z^8 + (-10 : ℂ) * z^9 + (-6 : ℂ) * z^10 + (-4 : ℂ) * z^11) * hb2 + ((2 : ℂ) * z^7 + (5 : ℂ) * z^8 + (11 : ℂ) * z^11 + (6 : ℂ) * z^12) * hb3
  have b1 : ((-1 : ℂ) + (-8 : ℂ) * z^1 + (-16 : ℂ) * z^2 + (1 : ℂ) * z^3 + (24 : ℂ) * z^4 + (12 : ℂ) * z^5) * xs 1 = 0 :=
    (mul_eq_zero.mp eb1).resolve_left (pow_ne_zero _ hz)
  have e1 : (112 : ℂ) * xs 1 = 0 := by
    linear_combination ((-1353 : ℂ) + (-8609 : ℂ) * z^1 + (-8241 : ℂ) * z^2 + (14124 : ℂ) * z^3 + (10404 : ℂ) * z^4) * a1 + ((10712 : ℂ) + (21060 : ℂ) * z^1 + (10404 : ℂ) * z^2) * b1
  have ea2 : z^10 * (((-8 : ℂ) + (-28 : ℂ) * z^1 + (-32 : ℂ) * z^2 + (-12 : ℂ) * z^3) * xs 2) = 0 := by
    linear_combination ((-1 : ℂ) * z^7 + (-3 : ℂ) * z^8 + (-1 : ℂ) * z^9 + (1 : ℂ) * z^10) * ha0 + ((8 : ℂ) * z^8 + (20 : ℂ) * z^9 + (12 : ℂ) * z^10) * ha1 + ((-4 : ℂ) * z^8 + (-10 : ℂ) * z^9 + (-6 : ℂ) * z^10) * ha2 + ((-1 : ℂ) * z^7 + (-3 : ℂ) * z^8 + (-1 : ℂ) * z^9 + (1 : ℂ) * z^10) * ha3
  have a2 : ((-8 : ℂ) + (-28 : ℂ) * z^1 + (-32 : ℂ) * z^2 + (-12 : ℂ) * z^3) * xs 2 = 0 :=
    (mul_eq_zero.mp ea2).resolve_left (pow_ne_zero _ hz)
  have eb2 : z^11 * (((-1 : ℂ) + (-8 : ℂ) * z^1 + (-16 : ℂ) * z^2 + (1 : ℂ) * z^3 + (24 : ℂ) * z^4 + (12 : ℂ) * z^5) * xs 2) = 0 := by
    linear_combination ((2 : ℂ) * z^9 + (9 : ℂ) * z^10 + (10 : ℂ) * z^11 + (-1 : ℂ) * z^12 + (-2 : ℂ) * z^13) * hb0 + ((3 : ℂ) * z^8 + (9 : ℂ) * z^9 + (2 : ℂ) * z^10 + (-8 : ℂ) * z^11) * hb2 + ((-4 : ℂ) * z^8 + (-12 : ℂ) * z^9 + (-3 : ℂ) * z^10 + (13 : ℂ) * z^11 + (6 : ℂ) * z^12) * hb3
  have b2 : ((-1 : ℂ) + (-8 : ℂ) * z^1 + (-16 : ℂ) * z^2 + (1 : ℂ) * z^3 + (24 : ℂ) * z^4 + (12 : ℂ) * z^5) * xs 2 = 0 :=
    (mul_eq_zero.mp eb2).resolve_left (pow_ne_zero _ hz)
  have e2 : (112 : ℂ) * xs 2 = 0 := by
    linear_combination ((-1353 : ℂ) + (-8609 : ℂ) * z^1 + (-8241 : ℂ) * z^2 + (14124 : ℂ) * z^3 + (10404 : ℂ) * z^4) * a2 + ((10712 : ℂ) + (21060 : ℂ) * z^1 + (10404 : ℂ) * z^2) * b2
  have ea3 : z^10 * (((-8 : ℂ) + (-28 : ℂ) * z^1 + (-32 : ℂ) * z^2 + (-12 : ℂ) * z^3) * xs 3) = 0 := by
    linear_combination ((-4 : ℂ) * z^6 + (-15 : ℂ) * z^7 + (-19 : ℂ) * z^8 + (-7 : ℂ) * z^9 + (1 : ℂ) * z^10) * ha0 + ((8 : ℂ) * z^8 + (20 : ℂ) * z^9 + (12 : ℂ) * z^10) * ha1 + ((-4 : ℂ) * z^8 + (-10 : ℂ) * z^9 + (-6 : ℂ) * z^10) * ha2 + ((4 : ℂ) * z^6 + (13 : ℂ) * z^7 + (13 : ℂ) * z^8 + (5 : ℂ) * z^9 + (1 : ℂ) * z^10) * ha3
  have a3 : ((-8 : ℂ) + (-28 : ℂ) * z^1 + (-32 : ℂ) * z^2 + (-12 : ℂ) * z^3) * xs 3 = 0 :=
    (mul_eq_zero.mp ea3).resolve_left (pow_ne_zero _ hz)
  have eb3 : z^11 * (((-1 : ℂ) + (-8 : ℂ) * z^1 + (-16 : ℂ) * z^2 + (1 : ℂ) * z^3 + (24 : ℂ) * z^4 + (12 : ℂ) * z^5) * xs 3) = 0 := by
    linear_combination ((5 : ℂ) * z^9 + (23 : ℂ) * z^10 + (27 : ℂ) * z^11 + (-1 : ℂ) * z^12 + (-6 : ℂ) * z^13) * hb0 + ((-1 : ℂ) * z^7 + (-8 : ℂ) * z^8 + (-16 : ℂ) * z^9 + (1 : ℂ) * z^10 + (24 : ℂ) * z^11 + (12 : ℂ) * z^12) * hb1 + ((-1 : ℂ) * z^7 + (11 : ℂ) * z^9 + (14 : ℂ) * z^10) * hb2 + ((2 : ℂ) * z^7 + (5 : ℂ) * z^8 + (-5 : ℂ) * z^9 + (-16 : ℂ) * z^10 + (-6 : ℂ) * z^11) * hb3
  have b3 : ((-1 : ℂ) + (-8 : ℂ) * z^1 + (-16 : ℂ) * z^2 + (1 : ℂ) * z^3 + (24 : ℂ) * z^4 + (12 : ℂ) * z^5) * xs 3 = 0 :=
    (mul_eq_zero.mp eb3).resolve_left (pow_ne_zero _ hz)
  have e3 : (112 : ℂ) * xs 3 = 0 := by
    linear_combination ((-1353 : ℂ) + (-8609 : ℂ) * z^1 + (-8241 : ℂ) * z^2 + (14124 : ℂ) * z^3 + (10404 : ℂ) * z^4) * a3 + ((10712 : ℂ) + (21060 : ℂ) * z^1 + (10404 : ℂ) * z^2) * b3
  have hc : (112 : ℂ) ≠ 0 := by norm_num
  exact ⟨(mul_eq_zero.mp e0).resolve_left hc, (mul_eq_zero.mp e1).resolve_left hc, (mul_eq_zero.mp e2).resolve_left hc, (mul_eq_zero.mp e3).resolve_left hc⟩

/-- The genuine logarithmic commutator derivative has trivial transverse kernel. -/
theorem binaryActualRank6 (z : ℂ) (hz : z ≠ 0) (xs : Fin 4 → ℂ)
    (h : ∀ x y : Row 5, binaryCommutatorSlope (pureFace z 1 1 1)
      (binaryTransverse xs) x y = 0) :
    xs 0 = 0 ∧ xs 1 = 0 ∧ xs 2 = 0 ∧ xs 3 = 0 := by
  apply binaryRank6_selected z hz xs
  · rw [← binarySlope6_a0]
    exact h _ _
  · rw [← binarySlope6_a1]
    exact h _ _
  · rw [← binarySlope6_a2]
    exact h _ _
  · rw [← binarySlope6_a3]
    exact h _ _
  · rw [← binarySlope6_b0]
    exact h _ _
  · rw [← binarySlope6_b1]
    exact h _ _
  · rw [← binarySlope6_b2]
    exact h _ _
  · rw [← binarySlope6_b3]
    exact h _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binarySlope7_a0 (z : ℂ) (xs : Fin 4 → ℂ) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow7 28) (rankActualRow7 25) =
      binaryRankEquation 7 z xs 28 25 := by
  rw [binarySlope7_strip, binaryRankEquation, binaryRankRow7_a0]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, binaryRankStripLog7]
  change (z^(0 + 3) * ((((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((3 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((3 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 3) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^(1 + 3) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((3 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 3) * ((((0 : ℕ) : ℂ) * xs 0 + ((2 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((2 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  simp [binaryRankEval, List.getD]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binarySlope7_a1 (z : ℂ) (xs : Fin 4 → ℂ) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow7 21) (rankActualRow7 14) =
      binaryRankEquation 7 z xs 21 14 := by
  rw [binarySlope7_strip, binaryRankEquation, binaryRankRow7_a1]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, binaryRankStripLog7]
  change (z^(0 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((z^(1 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((z^(1 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((z^(2 + 2) * ((((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((z^(2 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  simp [binaryRankEval, List.getD]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binarySlope7_a2 (z : ℂ) (xs : Fin 4 → ℂ) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow7 26) (rankActualRow7 24) =
      binaryRankEquation 7 z xs 26 24 := by
  rw [binarySlope7_strip, binaryRankEquation, binaryRankRow7_a2]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, binaryRankStripLog7]
  change (z^(0 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^(1 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((2 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((2 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(3 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((2 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((2 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  simp [binaryRankEval, List.getD]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binarySlope7_a3 (z : ℂ) (xs : Fin 4 → ℂ) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow7 21) (rankActualRow7 19) =
      binaryRankEquation 7 z xs 21 19 := by
  rw [binarySlope7_strip, binaryRankEquation, binaryRankRow7_a3]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, binaryRankStripLog7]
  change (z^(0 + 3) * ((((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((3 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((z^(1 + 3) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 3) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((3 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^(1 + 3) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((z^(2 + 3) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((2 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 3) * ((((0 : ℕ) : ℂ) * xs 0 + ((2 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  simp [binaryRankEval, List.getD]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binarySlope7_b0 (z : ℂ) (xs : Fin 4 → ℂ) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow7 28) (rankActualRow7 24) =
      binaryRankEquation 7 z xs 28 24 := by
  rw [binarySlope7_strip, binaryRankEquation, binaryRankRow7_b0]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, binaryRankStripLog7]
  change (z^(0 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((3 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((3 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^(1 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((2 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((2 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  simp [binaryRankEval, List.getD]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binarySlope7_b1 (z : ℂ) (xs : Fin 4 → ℂ) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow7 26) (rankActualRow7 9) =
      binaryRankEquation 7 z xs 26 9 := by
  rw [binarySlope7_strip, binaryRankEquation, binaryRankRow7_b1]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, binaryRankStripLog7]
  change (z^(0 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((z^(1 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((z^(1 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((z^(2 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((z^(1 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((z^(2 + 2) * ((((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((2 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((z^(2 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((2 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((z^(3 + 2) * ((((2 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((2 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((2 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  simp [binaryRankEval, List.getD]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binarySlope7_b2 (z : ℂ) (xs : Fin 4 → ℂ) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow7 28) (rankActualRow7 20) =
      binaryRankEquation 7 z xs 28 20 := by
  rw [binarySlope7_strip, binaryRankEquation, binaryRankRow7_b2]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, binaryRankStripLog7]
  change (z^(0 + 3) * ((((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((3 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((3 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 3) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((3 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((2 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  simp [binaryRankEval, List.getD]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binarySlope7_b3 (z : ℂ) (xs : Fin 4 → ℂ) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow7 21) (rankActualRow7 16) =
      binaryRankEquation 7 z xs 21 16 := by
  rw [binarySlope7_strip, binaryRankEquation, binaryRankRow7_b3]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, binaryRankStripLog7]
  change (z^(0 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((0 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((z^(1 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((2 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((1 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(1 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((1 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((1 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((0 : ℕ) : ℂ) * xs 0 + ((1 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((z^(2 + 2) * ((((0 : ℕ) : ℂ) * xs 0 + ((2 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3) - (((1 : ℕ) : ℂ) * xs 0 + ((0 : ℕ) : ℂ) * xs 1 + ((2 : ℕ) : ℂ) * xs 2 + ((0 : ℕ) : ℂ) * xs 3))) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ) + ((0 : ℂ)))))))))))))))))))))))))))))) = _
  simp [binaryRankEval, List.getD]
  ring

set_option maxHeartbeats 12000000 in
theorem binaryRank7_selected (z : ℂ) (hz : z ≠ 0) (xs : Fin 4 → ℂ)
    (ha0_eq : binaryRankEquation 7 z xs 28 25 = 0)
    (ha1_eq : binaryRankEquation 7 z xs 21 14 = 0)
    (ha2_eq : binaryRankEquation 7 z xs 26 24 = 0)
    (ha3_eq : binaryRankEquation 7 z xs 21 19 = 0)
    (hb0_eq : binaryRankEquation 7 z xs 28 24 = 0)
    (hb1_eq : binaryRankEquation 7 z xs 26 9 = 0)
    (hb2_eq : binaryRankEquation 7 z xs 28 20 = 0)
    (hb3_eq : binaryRankEquation 7 z xs 21 16 = 0) :
    xs 0 = 0 ∧ xs 1 = 0 ∧ xs 2 = 0 ∧ xs 3 = 0 := by
  have ha0 : ((-3 : ℂ) * z^3 + (-4 : ℂ) * z^4 + (-1 : ℂ) * z^5) * xs 0 + (0 : ℂ) * xs 1 + ((3 : ℂ) * z^3 + (4 : ℂ) * z^4 + (1 : ℂ) * z^5) * xs 2 + (0 : ℂ) * xs 3 = 0 := by
    have he := ha0_eq
    rw [binaryRankEquation, binaryRankRow7_a0] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have ha1 : ((-1 : ℂ) * z^2 + (-1 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 0 + ((1 : ℂ) * z^3 + (2 : ℂ) * z^4) * xs 1 + ((2 : ℂ) * z^2 + (3 : ℂ) * z^3 + (-2 : ℂ) * z^4) * xs 2 + ((1 : ℂ) * z^3 + (2 : ℂ) * z^4) * xs 3 = 0 := by
    have he := ha1_eq
    rw [binaryRankEquation, binaryRankRow7_a1] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have ha2 : ((-2 : ℂ) * z^2 + (-4 : ℂ) * z^3 + (1 : ℂ) * z^5) * xs 0 + (0 : ℂ) * xs 1 + ((2 : ℂ) * z^2 + (4 : ℂ) * z^3 + (1 : ℂ) * z^4 + (-1 : ℂ) * z^5) * xs 2 + ((-1 : ℂ) * z^4) * xs 3 = 0 := by
    have he := ha2_eq
    rw [binaryRankEquation, binaryRankRow7_a2] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have ha3 : ((-1 : ℂ) * z^3 + (-2 : ℂ) * z^4 + (-1 : ℂ) * z^5) * xs 0 + ((2 : ℂ) * z^4 + (3 : ℂ) * z^5) * xs 1 + ((3 : ℂ) * z^3 + (4 : ℂ) * z^4 + (-1 : ℂ) * z^5) * xs 2 + ((2 : ℂ) * z^4 + (3 : ℂ) * z^5) * xs 3 = 0 := by
    have he := ha3_eq
    rw [binaryRankEquation, binaryRankRow7_a3] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have hb0 : ((-3 : ℂ) * z^2 + (-5 : ℂ) * z^3 + (-1 : ℂ) * z^4) * xs 0 + ((-1 : ℂ) * z^3 + (-1 : ℂ) * z^4) * xs 1 + ((2 : ℂ) * z^2 + (4 : ℂ) * z^3 + (2 : ℂ) * z^4) * xs 2 + ((-1 : ℂ) * z^3 + (-2 : ℂ) * z^4) * xs 3 = 0 := by
    have he := hb0_eq
    rw [binaryRankEquation, binaryRankRow7_b0] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have hb1 : ((-2 : ℂ) * z^2 + (-4 : ℂ) * z^3 + (1 : ℂ) * z^4 + (1 : ℂ) * z^5) * xs 0 + ((-1 : ℂ) * z^4) * xs 1 + ((2 : ℂ) * z^2 + (4 : ℂ) * z^3 + (-1 : ℂ) * z^5) * xs 2 + (0 : ℂ) * xs 3 = 0 := by
    have he := hb1_eq
    rw [binaryRankEquation, binaryRankRow7_b1] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have hb2 : ((-3 : ℂ) * z^3 + (-2 : ℂ) * z^4) * xs 0 + (0 : ℂ) * xs 1 + ((3 : ℂ) * z^3 + (2 : ℂ) * z^4) * xs 2 + (0 : ℂ) * xs 3 = 0 := by
    have he := hb2_eq
    rw [binaryRankEquation, binaryRankRow7_b2] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have hb3 : ((-1 : ℂ) * z^2 + (-1 : ℂ) * z^3 + (2 : ℂ) * z^4) * xs 0 + ((1 : ℂ) * z^3 + (2 : ℂ) * z^4) * xs 1 + ((2 : ℂ) * z^2 + (3 : ℂ) * z^3 + (-2 : ℂ) * z^4) * xs 2 + ((1 : ℂ) * z^3 + (2 : ℂ) * z^4) * xs 3 = 0 := by
    have he := hb3_eq
    rw [binaryRankEquation, binaryRankRow7_b3] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have ea0 : z^14 * (((3 : ℂ) + (10 : ℂ) * z^1 + (12 : ℂ) * z^2 + (6 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 0) = 0 := by
    linear_combination ((-1 : ℂ) * z^10 + (-2 : ℂ) * z^11 + (2 : ℂ) * z^12 + (4 : ℂ) * z^13) * ha0 + ((6 : ℂ) * z^11 + (17 : ℂ) * z^12 + (14 : ℂ) * z^13 + (3 : ℂ) * z^14) * ha1 + ((-3 : ℂ) * z^10 + (-10 : ℂ) * z^11 + (-9 : ℂ) * z^12 + (-2 : ℂ) * z^13) * ha3
  have a0 : ((3 : ℂ) + (10 : ℂ) * z^1 + (12 : ℂ) * z^2 + (6 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 0 = 0 :=
    (mul_eq_zero.mp ea0).resolve_left (pow_ne_zero _ hz)
  have eb0 : z^13 * (((-3 : ℂ) + (-14 : ℂ) * z^1 + (-20 : ℂ) * z^2 + (-8 : ℂ) * z^3) * xs 0) = 0 := by
    linear_combination ((-3 : ℂ) * z^10 + (-8 : ℂ) * z^11 + (-4 : ℂ) * z^12) * hb0 + ((-3 : ℂ) * z^10 + (-8 : ℂ) * z^11 + (-4 : ℂ) * z^12) * hb1 + ((6 : ℂ) * z^9 + (23 : ℂ) * z^10 + (22 : ℂ) * z^11 + (-1 : ℂ) * z^12 + (-2 : ℂ) * z^13) * hb2 + ((-3 : ℂ) * z^10 + (-8 : ℂ) * z^11 + (-4 : ℂ) * z^12) * hb3
  have b0 : ((-3 : ℂ) + (-14 : ℂ) * z^1 + (-20 : ℂ) * z^2 + (-8 : ℂ) * z^3) * xs 0 = 0 :=
    (mul_eq_zero.mp eb0).resolve_left (pow_ne_zero _ hz)
  have e0 : (75 : ℂ) * xs 0 = 0 := by
    linear_combination ((-1072 : ℂ) + (-3712 : ℂ) * z^1 + (-2176 : ℂ) * z^2) * a0 + ((-1097 : ℂ) + (-2166 : ℂ) * z^1 + (-1416 : ℂ) * z^2 + (-272 : ℂ) * z^3) * b0
  have ea1 : z^14 * (((3 : ℂ) + (10 : ℂ) * z^1 + (12 : ℂ) * z^2 + (6 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 1) = 0 := by
    linear_combination ((-1 : ℂ) * z^9 + (-7 : ℂ) * z^10 + (-15 : ℂ) * z^11 + (-11 : ℂ) * z^12 + (1 : ℂ) * z^14) * ha0 + ((-6 : ℂ) * z^10 + (-20 : ℂ) * z^11 + (-21 : ℂ) * z^12 + (-8 : ℂ) * z^13 + (-1 : ℂ) * z^14) * ha1 + ((3 : ℂ) * z^10 + (10 : ℂ) * z^11 + (12 : ℂ) * z^12 + (6 : ℂ) * z^13 + (1 : ℂ) * z^14) * ha2 + ((3 : ℂ) * z^9 + (13 : ℂ) * z^10 + (16 : ℂ) * z^11 + (7 : ℂ) * z^12 + (1 : ℂ) * z^13) * ha3
  have a1 : ((3 : ℂ) + (10 : ℂ) * z^1 + (12 : ℂ) * z^2 + (6 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 1 = 0 :=
    (mul_eq_zero.mp ea1).resolve_left (pow_ne_zero _ hz)
  have eb1 : z^13 * (((-3 : ℂ) + (-14 : ℂ) * z^1 + (-20 : ℂ) * z^2 + (-8 : ℂ) * z^3) * xs 1) = 0 := by
    linear_combination ((-3 : ℂ) * z^10 + (-8 : ℂ) * z^11 + (-4 : ℂ) * z^12) * hb0 + ((3 : ℂ) * z^9 + (11 : ℂ) * z^10 + (12 : ℂ) * z^11 + (4 : ℂ) * z^12) * hb1 + ((-2 : ℂ) * z^8 + (-6 : ℂ) * z^9 + (-1 : ℂ) * z^10 + (7 : ℂ) * z^11 + (3 : ℂ) * z^12 + (2 : ℂ) * z^13) * hb2 + ((-3 : ℂ) * z^10 + (-8 : ℂ) * z^11 + (-4 : ℂ) * z^12) * hb3
  have b1 : ((-3 : ℂ) + (-14 : ℂ) * z^1 + (-20 : ℂ) * z^2 + (-8 : ℂ) * z^3) * xs 1 = 0 :=
    (mul_eq_zero.mp eb1).resolve_left (pow_ne_zero _ hz)
  have e1 : (75 : ℂ) * xs 1 = 0 := by
    linear_combination ((-1072 : ℂ) + (-3712 : ℂ) * z^1 + (-2176 : ℂ) * z^2) * a1 + ((-1097 : ℂ) + (-2166 : ℂ) * z^1 + (-1416 : ℂ) * z^2 + (-272 : ℂ) * z^3) * b1
  have ea2 : z^14 * (((3 : ℂ) + (10 : ℂ) * z^1 + (12 : ℂ) * z^2 + (6 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 2) = 0 := by
    linear_combination ((-1 : ℂ) * z^10 + (-1 : ℂ) * z^11 + (4 : ℂ) * z^12 + (5 : ℂ) * z^13) * ha0 + ((6 : ℂ) * z^11 + (17 : ℂ) * z^12 + (14 : ℂ) * z^13 + (3 : ℂ) * z^14) * ha1 + ((-3 : ℂ) * z^10 + (-10 : ℂ) * z^11 + (-9 : ℂ) * z^12 + (-2 : ℂ) * z^13) * ha3
  have a2 : ((3 : ℂ) + (10 : ℂ) * z^1 + (12 : ℂ) * z^2 + (6 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 2 = 0 :=
    (mul_eq_zero.mp ea2).resolve_left (pow_ne_zero _ hz)
  have eb2 : z^13 * (((-3 : ℂ) + (-14 : ℂ) * z^1 + (-20 : ℂ) * z^2 + (-8 : ℂ) * z^3) * xs 2) = 0 := by
    linear_combination ((-3 : ℂ) * z^10 + (-8 : ℂ) * z^11 + (-4 : ℂ) * z^12) * hb0 + ((-3 : ℂ) * z^10 + (-8 : ℂ) * z^11 + (-4 : ℂ) * z^12) * hb1 + ((6 : ℂ) * z^9 + (22 : ℂ) * z^10 + (18 : ℂ) * z^11 + (-5 : ℂ) * z^12 + (-2 : ℂ) * z^13) * hb2 + ((-3 : ℂ) * z^10 + (-8 : ℂ) * z^11 + (-4 : ℂ) * z^12) * hb3
  have b2 : ((-3 : ℂ) + (-14 : ℂ) * z^1 + (-20 : ℂ) * z^2 + (-8 : ℂ) * z^3) * xs 2 = 0 :=
    (mul_eq_zero.mp eb2).resolve_left (pow_ne_zero _ hz)
  have e2 : (75 : ℂ) * xs 2 = 0 := by
    linear_combination ((-1072 : ℂ) + (-3712 : ℂ) * z^1 + (-2176 : ℂ) * z^2) * a2 + ((-1097 : ℂ) + (-2166 : ℂ) * z^1 + (-1416 : ℂ) * z^2 + (-272 : ℂ) * z^3) * b2
  have ea3 : z^14 * (((3 : ℂ) + (10 : ℂ) * z^1 + (12 : ℂ) * z^2 + (6 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 3) = 0 := by
    linear_combination ((2 : ℂ) * z^9 + (7 : ℂ) * z^10 + (9 : ℂ) * z^11 + (7 : ℂ) * z^12 + (3 : ℂ) * z^13 + (-1 : ℂ) * z^14) * ha0 + ((6 : ℂ) * z^11 + (17 : ℂ) * z^12 + (14 : ℂ) * z^13 + (3 : ℂ) * z^14) * ha1 + ((-3 : ℂ) * z^10 + (-10 : ℂ) * z^11 + (-12 : ℂ) * z^12 + (-6 : ℂ) * z^13 + (-1 : ℂ) * z^14) * ha2 + ((-3 : ℂ) * z^10 + (-10 : ℂ) * z^11 + (-9 : ℂ) * z^12 + (-2 : ℂ) * z^13) * ha3
  have a3 : ((3 : ℂ) + (10 : ℂ) * z^1 + (12 : ℂ) * z^2 + (6 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 3 = 0 :=
    (mul_eq_zero.mp ea3).resolve_left (pow_ne_zero _ hz)
  have eb3 : z^13 * (((-3 : ℂ) + (-14 : ℂ) * z^1 + (-20 : ℂ) * z^2 + (-8 : ℂ) * z^3) * xs 3) = 0 := by
    linear_combination ((3 : ℂ) * z^9 + (11 : ℂ) * z^10 + (12 : ℂ) * z^11 + (4 : ℂ) * z^12) * hb0 + ((-3 : ℂ) * z^10 + (-8 : ℂ) * z^11 + (-4 : ℂ) * z^12) * hb1 + ((-4 : ℂ) * z^8 + (-15 : ℂ) * z^9 + (-14 : ℂ) * z^10 + (-2 : ℂ) * z^11 + (-5 : ℂ) * z^12 + (-2 : ℂ) * z^13) * hb2 + ((3 : ℂ) * z^9 + (8 : ℂ) * z^10 + (4 : ℂ) * z^11) * hb3
  have b3 : ((-3 : ℂ) + (-14 : ℂ) * z^1 + (-20 : ℂ) * z^2 + (-8 : ℂ) * z^3) * xs 3 = 0 :=
    (mul_eq_zero.mp eb3).resolve_left (pow_ne_zero _ hz)
  have e3 : (75 : ℂ) * xs 3 = 0 := by
    linear_combination ((-1072 : ℂ) + (-3712 : ℂ) * z^1 + (-2176 : ℂ) * z^2) * a3 + ((-1097 : ℂ) + (-2166 : ℂ) * z^1 + (-1416 : ℂ) * z^2 + (-272 : ℂ) * z^3) * b3
  have hc : (75 : ℂ) ≠ 0 := by norm_num
  exact ⟨(mul_eq_zero.mp e0).resolve_left hc, (mul_eq_zero.mp e1).resolve_left hc, (mul_eq_zero.mp e2).resolve_left hc, (mul_eq_zero.mp e3).resolve_left hc⟩

/-- The genuine logarithmic commutator derivative has trivial transverse kernel. -/
theorem binaryActualRank7 (z : ℂ) (hz : z ≠ 0) (xs : Fin 4 → ℂ)
    (h : ∀ x y : Row 6, binaryCommutatorSlope (pureFace z 1 1 1)
      (binaryTransverse xs) x y = 0) :
    xs 0 = 0 ∧ xs 1 = 0 ∧ xs 2 = 0 ∧ xs 3 = 0 := by
  apply binaryRank7_selected z hz xs
  · rw [← binarySlope7_a0]
    exact h _ _
  · rw [← binarySlope7_a1]
    exact h _ _
  · rw [← binarySlope7_a2]
    exact h _ _
  · rw [← binarySlope7_a3]
    exact h _ _
  · rw [← binarySlope7_b0]
    exact h _ _
  · rw [← binarySlope7_b1]
    exact h _ _
  · rw [← binarySlope7_b2]
    exact h _ _
  · rw [← binarySlope7_b3]
    exact h _ _

end Paper.Transfer
