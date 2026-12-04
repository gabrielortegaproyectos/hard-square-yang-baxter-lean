import Paper.Sections.TransferRank8
import Paper.Sections.TransferRankEnumeration

namespace Paper.Transfer

/-! Enumerate the actual length-eight cyclic hard-core masks and the eight
transverse logarithmic columns. The integer rows are scaled by denominator^8.
The identification with the analytic derivative is in `A4ActualRank8`. -/

def masks8 : List Nat := [0, 1, 2, 4, 5, 8, 9, 10, 16, 17, 18, 20, 21, 32, 33, 34, 36, 37, 40, 41, 42, 64, 65, 66, 68, 69, 72, 73, 74, 80, 81, 82, 84, 85, 128, 130, 132, 136, 138, 144, 146, 148, 160, 162, 164, 168, 170]

def rowBit8 (i k : Nat) : Nat :=
  (masks8.getD (i % 47) 0 / 2^(k % 8)) % 2

def rowCount8 (i : Nat) : Nat :=
  ((List.range 8).map (rowBit8 i)).sum

def stripOK8 (i j : Nat) : Bool :=
  (i / 47 != j / 47) &&
    (List.range 8).all (fun k => rowBit8 i k * rowBit8 j k == 0)

def faceLabel8 (i j k : Nat) : Nat :=
  match 8 * rowBit8 j k + 4 * rowBit8 j (k+1) +
      2 * rowBit8 i k + rowBit8 i (k+1) with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 4 => 3
  | 6 => 4
  | 8 => 5
  | 9 => 6
  | _ => 7

def stripCount8 (i j c : Nat) : Nat :=
  ((List.range 8).filter (fun k =>
    7 * ((j/47+k)%2) + faceLabel8 i j k == c)).length

def logCoeff8Scaled (a b : Int) (i k c : Nat) : Int :=
  ((List.range 94).map (fun j =>
    if stripOK8 i j && stripOK8 j k then
      let e := rowCount8 j + rowCount8 k
      a^e * b^(8-e) * ((stripCount8 j k c : Int) - (stripCount8 i j c : Int))
    else 0)).sum

def logRow8Scaled (a b : Int) (i k : Nat) : List Int :=
  transverse6.map (fun c => logCoeff8Scaled a b i k c)

def evalLogRow8Scaled (xs : Fin 8 → ℂ) (r : List Int) : ℂ :=
  (r.getD 0 0 : ℂ) * xs 0 +
  (r.getD 1 0 : ℂ) * xs 1 +
  (r.getD 2 0 : ℂ) * xs 2 +
  (r.getD 3 0 : ℂ) * xs 3 +
  (r.getD 4 0 : ℂ) * xs 4 +
  (r.getD 5 0 : ℂ) * xs 5 +
  (r.getD 6 0 : ℂ) * xs 6 +
  (r.getD 7 0 : ℂ) * xs 7

def logarithmicEquation8Scaled (a b : Int) (xs : Fin 8 → ℂ) (i k : Nat) : ℂ :=
  evalLogRow8Scaled xs (logRow8Scaled a b i k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_2_1_0 : logRow8Scaled (2) (1) 4 29 = [216, 0, -216, 0, 0, 0, 0, 0] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_2_1_1 : logRow8Scaled (2) (1) 7 42 = [0, 0, 0, 0, 216, 0, -216, 0] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_2_1_2 : logRow8Scaled (2) (1) 12 27 = [-216, 0, 0, 0, 0, 0, 216, 0] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_2_1_3 : logRow8Scaled (2) (1) 0 33 = [0, 0, -1728, 3456, 0, 3456, 0, 0] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_2_1_4 : logRow8Scaled (2) (1) 0 46 = [0, 3456, 0, 0, 0, 0, -1728, 3456] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_2_1_5 : logRow8Scaled (2) (1) 9 15 = [-40, 0, 0, -80, 0, 0, 40, 80] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_2_1_6 : logRow8Scaled (2) (1) 4 9 = [168, 0, -168, 0, 72, -48, -72, 0] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_2_1_7 : logRow8Scaled (2) (1) 4 24 = [216, 0, -120, -48, 72, 0, -72, 0] := by decide

set_option maxHeartbeats 8000000 in
theorem a4_rank8_enumerated_2_1 (xs : Fin 8 → ℂ)
    (h : ∀ i k : Nat, i < 94 → k < 94 → logarithmicEquation8Scaled (2) (1) xs i k = 0) :
    xs 0 = 0 ∧ xs 1 = 0 ∧ xs 2 = 0 ∧ xs 3 = 0 ∧ xs 4 = 0 ∧ xs 5 = 0 ∧ xs 6 = 0 ∧ xs 7 = 0 := by
  apply a4_rank8_2_1 (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (xs 7)
  · have he := h 4 29 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_2_1_0] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (216 : ℂ)) * he
  · have he := h 7 42 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_2_1_1] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (216 : ℂ)) * he
  · have he := h 12 27 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_2_1_2] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (216 : ℂ)) * he
  · have he := h 0 33 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_2_1_3] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (1728 : ℂ)) * he
  · have he := h 0 46 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_2_1_4] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (1728 : ℂ)) * he
  · have he := h 9 15 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_2_1_5] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (40 : ℂ)) * he
  · have he := h 4 9 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_2_1_6] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (24 : ℂ)) * he
  · have he := h 4 24 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_2_1_7] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (24 : ℂ)) * he

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_neg1_1_0 : logRow8Scaled (-1) (1) 1 2 = [0, 0, 1, 0, -1, 0, 0, 0] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_neg1_1_1 : logRow8Scaled (-1) (1) 1 3 = [1, 0, -1, 0, 0, 0, 0, 0] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_neg1_1_2 : logRow8Scaled (-1) (1) 2 1 = [-1, 0, 0, 0, 0, 0, 1, 0] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_neg1_1_3 : logRow8Scaled (-1) (1) 1 4 = [0, 0, 2, -1, 0, 0, 0, 0] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_neg1_1_4 : logRow8Scaled (-1) (1) 2 7 = [0, 0, 0, 0, 0, 0, 2, -1] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_neg1_1_5 : logRow8Scaled (-1) (1) 0 9 = [0, 0, 2, 0, 2, 0, -2, 0] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_neg1_1_6 : logRow8Scaled (-1) (1) 1 22 = [-1, 0, 1, 0, 0, -1, 0, 0] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_neg1_1_7 : logRow8Scaled (-1) (1) 2 35 = [0, -1, 0, 0, -1, 0, 1, 0] := by decide

set_option maxHeartbeats 8000000 in
theorem a4_rank8_enumerated_neg1_1 (xs : Fin 8 → ℂ)
    (h : ∀ i k : Nat, i < 94 → k < 94 → logarithmicEquation8Scaled (-1) (1) xs i k = 0) :
    xs 0 = 0 ∧ xs 1 = 0 ∧ xs 2 = 0 ∧ xs 3 = 0 ∧ xs 4 = 0 ∧ xs 5 = 0 ∧ xs 6 = 0 ∧ xs 7 = 0 := by
  apply a4_rank8_neg1_1 (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (xs 7)
  · have he := h 1 2 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_neg1_1_0] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (1 : ℂ)) * he
  · have he := h 1 3 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_neg1_1_1] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (1 : ℂ)) * he
  · have he := h 2 1 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_neg1_1_2] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (1 : ℂ)) * he
  · have he := h 1 4 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_neg1_1_3] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (1 : ℂ)) * he
  · have he := h 2 7 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_neg1_1_4] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (1 : ℂ)) * he
  · have he := h 0 9 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_neg1_1_5] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (2 : ℂ)) * he
  · have he := h 1 22 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_neg1_1_6] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (1 : ℂ)) * he
  · have he := h 2 35 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_neg1_1_7] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (1 : ℂ)) * he

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_1_3_0 : logRow8Scaled (1) (3) 4 29 = [-2304, 0, 2304, 0, 0, 0, 0, 0] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_1_3_1 : logRow8Scaled (1) (3) 7 42 = [0, 0, 0, 0, -2304, 0, 2304, 0] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_1_3_2 : logRow8Scaled (1) (3) 33 46 = [-324, 0, 0, 0, 0, 0, 324, 0] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_1_3_3 : logRow8Scaled (1) (3) 0 33 = [0, 0, 512, 256, 0, 256, 0, 0] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_1_3_4 : logRow8Scaled (1) (3) 0 46 = [0, 256, 0, 0, 0, 0, 512, 256] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_1_3_5 : logRow8Scaled (1) (3) 9 15 = [-2430, 0, 0, -810, 0, 0, 2430, 810] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_1_3_6 : logRow8Scaled (1) (3) 4 27 = [-936, 0, 936, 0, 0, 144, 432, 144] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_1_3_7 : logRow8Scaled (1) (3) 4 9 = [-2952, 0, 2952, 0, 432, -108, -432, 0] := by decide

set_option maxHeartbeats 8000000 in
theorem a4_rank8_enumerated_1_3 (xs : Fin 8 → ℂ)
    (h : ∀ i k : Nat, i < 94 → k < 94 → logarithmicEquation8Scaled (1) (3) xs i k = 0) :
    xs 0 = 0 ∧ xs 1 = 0 ∧ xs 2 = 0 ∧ xs 3 = 0 ∧ xs 4 = 0 ∧ xs 5 = 0 ∧ xs 6 = 0 ∧ xs 7 = 0 := by
  apply a4_rank8_1_3 (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (xs 7)
  · have he := h 4 29 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_1_3_0] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (2304 : ℂ)) * he
  · have he := h 7 42 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_1_3_1] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (2304 : ℂ)) * he
  · have he := h 33 46 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_1_3_2] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (324 : ℂ)) * he
  · have he := h 0 33 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_1_3_3] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (256 : ℂ)) * he
  · have he := h 0 46 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_1_3_4] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (256 : ℂ)) * he
  · have he := h 9 15 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_1_3_5] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (810 : ℂ)) * he
  · have he := h 4 27 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_1_3_6] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (72 : ℂ)) * he
  · have he := h 4 9 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_1_3_7] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (36 : ℂ)) * he

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_neg1_4_0 : logRow8Scaled (-1) (4) 4 29 = [-4320, 0, 4320, 0, 0, 0, 0, 0] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_neg1_4_1 : logRow8Scaled (-1) (4) 7 42 = [0, 0, 0, 0, -4320, 0, 4320, 0] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_neg1_4_2 : logRow8Scaled (-1) (4) 33 46 = [-1024, 0, 0, 0, 0, 0, 1024, 0] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_neg1_4_3 : logRow8Scaled (-1) (4) 0 33 = [0, 0, 540, -108, 0, -108, 0, 0] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_neg1_4_4 : logRow8Scaled (-1) (4) 0 46 = [0, -108, 0, 0, 0, 0, 540, -108] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_neg1_4_5 : logRow8Scaled (-1) (4) 9 15 = [-4096, 0, 0, 1024, 0, 0, 4096, -1024] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_neg1_4_6 : logRow8Scaled (-1) (4) 4 28 = [1088, 0, -704, 0, 0, 192, -1152, 192] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_neg1_4_7 : logRow8Scaled (-1) (4) 4 9 = [-2784, 0, 2784, 0, -576, -192, 576, 0] := by decide

set_option maxHeartbeats 8000000 in
theorem a4_rank8_enumerated_neg1_4 (xs : Fin 8 → ℂ)
    (h : ∀ i k : Nat, i < 94 → k < 94 → logarithmicEquation8Scaled (-1) (4) xs i k = 0) :
    xs 0 = 0 ∧ xs 1 = 0 ∧ xs 2 = 0 ∧ xs 3 = 0 ∧ xs 4 = 0 ∧ xs 5 = 0 ∧ xs 6 = 0 ∧ xs 7 = 0 := by
  apply a4_rank8_neg1_4 (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (xs 7)
  · have he := h 4 29 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_neg1_4_0] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (4320 : ℂ)) * he
  · have he := h 7 42 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_neg1_4_1] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (4320 : ℂ)) * he
  · have he := h 33 46 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_neg1_4_2] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (1024 : ℂ)) * he
  · have he := h 0 33 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_neg1_4_3] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (108 : ℂ)) * he
  · have he := h 0 46 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_neg1_4_4] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (108 : ℂ)) * he
  · have he := h 9 15 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_neg1_4_5] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (1024 : ℂ)) * he
  · have he := h 4 28 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_neg1_4_6] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (64 : ℂ)) * he
  · have he := h 4 9 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_neg1_4_7] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (96 : ℂ)) * he

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_7_5_0 : logRow8Scaled (7) (5) 4 29 = [8467200, 0, -8467200, 0, 0, 0, 0, 0] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_7_5_1 : logRow8Scaled (7) (5) 7 42 = [0, 0, 0, 0, 8467200, 0, -8467200, 0] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_7_5_2 : logRow8Scaled (7) (5) 33 46 = [-6002500, 0, 0, 0, 0, 0, 6002500, 0] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_7_5_3 : logRow8Scaled (7) (5) 0 33 = [0, 0, -33191424, 116169984, 0, 116169984, 0, 0] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_7_5_4 : logRow8Scaled (7) (5) 0 46 = [0, 116169984, 0, 0, 0, 0, -33191424, 116169984] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_7_5_5 : logRow8Scaled (7) (5) 9 15 = [-5818750, 0, 0, -8146250, 0, 0, 5818750, 8146250] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_7_5_6 : logRow8Scaled (7) (5) 4 27 = [-10907400, 0, 10907400, 0, 0, 8643600, 6174000, 8643600] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem logRow8_7_5_7 : logRow8Scaled (7) (5) 4 9 = [3322200, 0, -3322200, 0, 6174000, -3601500, -6174000, 0] := by decide

set_option maxHeartbeats 8000000 in
theorem a4_rank8_enumerated_7_5 (xs : Fin 8 → ℂ)
    (h : ∀ i k : Nat, i < 94 → k < 94 → logarithmicEquation8Scaled (7) (5) xs i k = 0) :
    xs 0 = 0 ∧ xs 1 = 0 ∧ xs 2 = 0 ∧ xs 3 = 0 ∧ xs 4 = 0 ∧ xs 5 = 0 ∧ xs 6 = 0 ∧ xs 7 = 0 := by
  apply a4_rank8_7_5 (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (xs 7)
  · have he := h 4 29 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_7_5_0] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (8467200 : ℂ)) * he
  · have he := h 7 42 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_7_5_1] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (8467200 : ℂ)) * he
  · have he := h 33 46 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_7_5_2] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (6002500 : ℂ)) * he
  · have he := h 0 33 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_7_5_3] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (16595712 : ℂ)) * he
  · have he := h 0 46 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_7_5_4] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (16595712 : ℂ)) * he
  · have he := h 9 15 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_7_5_5] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (1163750 : ℂ)) * he
  · have he := h 4 27 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_7_5_6] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (205800 : ℂ)) * he
  · have he := h 4 9 (by decide) (by decide)
    rw [logarithmicEquation8Scaled, logRow8_7_5_7] at he
    simp [evalLogRow8Scaled, List.getD] at he
    linear_combination (1 / (14700 : ℂ)) * he

end Paper.Transfer
