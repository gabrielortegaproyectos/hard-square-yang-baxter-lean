import Paper.Sections.TransferRank6

namespace Paper.Transfer

/-! Executable finite coefficient enumeration of the circumference-six
logarithmic commutator. Rows are the 18 cyclic hard-core bit masks, in each
of the two parities. The eight columns are (1,4,5,6,8,11,12,13).
The identification with the analytic derivative is in `A4ActualRank6`. -/

def masks6 : List Nat := [0, 1, 2, 4, 5, 8, 9, 10, 16, 17, 18, 20, 21, 32, 34, 36, 40, 42]

def rowBit6 (i k : Nat) : Nat :=
  (masks6.getD (i % 18) 0 / 2^(k % 6)) % 2

def rowCount6 (i : Nat) : Nat :=
  ((List.range 6).map (rowBit6 i)).sum

def stripOK6 (i j : Nat) : Bool :=
  (i / 18 != j / 18) &&
    (List.range 6).all (fun k => rowBit6 i k * rowBit6 j k == 0)

def faceLabel6 (i j k : Nat) : Nat :=
  match 8 * rowBit6 j k + 4 * rowBit6 j (k+1) +
      2 * rowBit6 i k + rowBit6 i (k+1) with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 4 => 3
  | 6 => 4
  | 8 => 5
  | 9 => 6
  | _ => 7

def stripCount6 (i j c : Nat) : Nat :=
  ((List.range 6).filter (fun k =>
    7 * ((j/18+k)%2) + faceLabel6 i j k == c)).length

def transverse6 : List Nat := [1,4,5,6,8,11,12,13]

def logCoeff6 (i k c e : Nat) : Int :=
  ((List.range 36).map (fun j =>
    if stripOK6 i j && stripOK6 j k && (rowCount6 j + rowCount6 k == e) then
      (stripCount6 j k c : Int) - (stripCount6 i j c : Int)
    else 0)).sum

def logRow6 (i k : Nat) : List (List Int) :=
  transverse6.map (fun c => (List.range 7).map (logCoeff6 i k c))

def evalCoeffs6 (z : ℂ) (a : List Int) : ℂ :=
  a.foldr (fun v s => (v : ℂ) + z*s) 0

def evalLogRow6 (z : ℂ) (xs : Fin 8 → ℂ) (a : List (List Int)) : ℂ :=
  evalCoeffs6 z (a.getD 0 []) * xs 0 +
  evalCoeffs6 z (a.getD 1 []) * xs 1 +
  evalCoeffs6 z (a.getD 2 []) * xs 2 +
  evalCoeffs6 z (a.getD 3 []) * xs 3 +
  evalCoeffs6 z (a.getD 4 []) * xs 4 +
  evalCoeffs6 z (a.getD 5 []) * xs 5 +
  evalCoeffs6 z (a.getD 6 []) * xs 6 +
  evalCoeffs6 z (a.getD 7 []) * xs 7

def logarithmicEquation6 (z : ℂ) (xs : Fin 8 → ℂ) (i k : Nat) : ℂ :=
  evalLogRow6 z xs (logRow6 i k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem logRow6_12_12 : logRow6 12 12 = [[0, 0, 0, -3, -6, -3, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 3, 6, 3, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem logRow6_12_17 : logRow6 12 17 = [[0, 0, 0, -3, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 3, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem logRow6_17_12 : logRow6 17 12 = [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 3, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -3, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem logRow6_0_12 : logRow6 0 12 = [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 3, 3, -3, -3], [0, 0, 0, 0, 3, 6, 3], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 3, 6, 3], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem logRow6_0_17 : logRow6 0 17 = [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 3, 6, 3], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 3, 3, -3, -3], [0, 0, 0, 0, 3, 6, 3]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem logRow6_4_7 : logRow6 4 7 = [[0, 0, -2, -2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 2, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem logRow6_1_10 : logRow6 1 10 = [[0, 0, -1, -1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0], [0, 0, 1, 1, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem logRow6_1_4 : logRow6 1 4 = [[0, 0, -1, -2, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 4, -2, -2, 0], [0, 0, 0, 1, 3, 1, 0], [0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 1, 2, 1, 0], [0, 0, 0, -1, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem logRow6_1_1 : logRow6 1 1 = [[0, -1, -2, 2, 2, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 1, 2, -2, -2, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 4, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, -2, -4, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem logRow6_4_17 : logRow6 4 17 = [[0, 0, 0, -2, -2, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 3, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem logRow6_7_12 : logRow6 7 12 = [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 3, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, -2, -2, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem logRow6_0_1 : logRow6 0 1 = [[0, 0, 2, 5, 2, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 1, 1, -5, -3, 0, 0], [0, 0, 1, 3, 1, 0, 0], [0, 0, 2, 4, 0, 0, 0], [0, 0, 1, 3, 1, 0, 0], [0, 0, -2, -4, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0]] := by decide

set_option maxHeartbeats 4000000 in
/-- The finite logarithmic equations force all eight transverse coordinates
to vanish for every nonzero complex activity, including the exceptional -1. -/
theorem a4_rank6_enumerated (z : ℂ) (hz : z ≠ 0) (xs : Fin 8 → ℂ)
    (h : ∀ i k : Nat, i < 36 → k < 36 → logarithmicEquation6 z xs i k = 0) :
    xs 0 = 0 ∧ xs 1 = 0 ∧ xs 2 = 0 ∧ xs 3 = 0 ∧ xs 4 = 0 ∧ xs 5 = 0 ∧ xs 6 = 0 ∧ xs 7 = 0 := by
  by_cases hm : z+1 ≠ 0
  · apply a4_rank6_generic_rows z hz hm (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (xs 7)
    · have he := h 12 12 (by decide) (by decide)
      rw [logarithmicEquation6, logRow6_12_12] at he
      simp [evalLogRow6, evalCoeffs6, List.getD] at he
      linear_combination he
    · have he := h 12 17 (by decide) (by decide)
      rw [logarithmicEquation6, logRow6_12_17] at he
      simp [evalLogRow6, evalCoeffs6, List.getD] at he
      linear_combination he
    · have he := h 17 12 (by decide) (by decide)
      rw [logarithmicEquation6, logRow6_17_12] at he
      simp [evalLogRow6, evalCoeffs6, List.getD] at he
      linear_combination he
    · have he := h 0 12 (by decide) (by decide)
      rw [logarithmicEquation6, logRow6_0_12] at he
      simp [evalLogRow6, evalCoeffs6, List.getD] at he
      linear_combination he
    · have he := h 0 17 (by decide) (by decide)
      rw [logarithmicEquation6, logRow6_0_17] at he
      simp [evalLogRow6, evalCoeffs6, List.getD] at he
      linear_combination he
    · have he := h 4 7 (by decide) (by decide)
      rw [logarithmicEquation6, logRow6_4_7] at he
      simp [evalLogRow6, evalCoeffs6, List.getD] at he
      linear_combination he
    · have he := h 1 10 (by decide) (by decide)
      rw [logarithmicEquation6, logRow6_1_10] at he
      simp [evalLogRow6, evalCoeffs6, List.getD] at he
      linear_combination he
    · have he := h 1 4 (by decide) (by decide)
      rw [logarithmicEquation6, logRow6_1_4] at he
      simp [evalLogRow6, evalCoeffs6, List.getD] at he
      linear_combination he

  · have he : z = -1 := by
      have hh : z+1=0 := by simpa using hm
      linear_combination hh
    subst z
    apply a4_rank6_minus_one_rows (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (xs 7)
    · have he := h 12 17 (by decide) (by decide)
      rw [logarithmicEquation6, logRow6_12_17] at he
      simp [evalLogRow6, evalCoeffs6, List.getD] at he
      linear_combination he
    · have he := h 17 12 (by decide) (by decide)
      rw [logarithmicEquation6, logRow6_17_12] at he
      simp [evalLogRow6, evalCoeffs6, List.getD] at he
      linear_combination he
    · have he := h 1 1 (by decide) (by decide)
      rw [logarithmicEquation6, logRow6_1_1] at he
      simp [evalLogRow6, evalCoeffs6, List.getD] at he
      linear_combination he
    · have he := h 4 7 (by decide) (by decide)
      rw [logarithmicEquation6, logRow6_4_7] at he
      simp [evalLogRow6, evalCoeffs6, List.getD] at he
      linear_combination he
    · have he := h 4 17 (by decide) (by decide)
      rw [logarithmicEquation6, logRow6_4_17] at he
      simp [evalLogRow6, evalCoeffs6, List.getD] at he
      linear_combination he
    · have he := h 7 12 (by decide) (by decide)
      rw [logarithmicEquation6, logRow6_7_12] at he
      simp [evalLogRow6, evalCoeffs6, List.getD] at he
      linear_combination he
    · have he := h 0 1 (by decide) (by decide)
      rw [logarithmicEquation6, logRow6_0_1] at he
      simp [evalLogRow6, evalCoeffs6, List.getD] at he
      linear_combination he
    · have he := h 1 4 (by decide) (by decide)
      rw [logarithmicEquation6, logRow6_1_4] at he
      simp [evalLogRow6, evalCoeffs6, List.getD] at he
      linear_combination he


end Paper.Transfer
