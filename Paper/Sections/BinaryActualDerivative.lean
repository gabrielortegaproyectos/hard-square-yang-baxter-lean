import Paper.Sections.TransferLogDerivative
import Paper.Sections.BinaryTransverseRank

namespace Paper.Transfer

open Paper.FaceEquation

noncomputable def binaryPerturb (Q H : BinaryWeights ℂ) (t : ℂ) : BinaryWeights ℂ :=
  fun j => Q j * (1+t*H j)

noncomputable def binaryLogCount {n : ℕ} (H : BinaryWeights ℂ) (x y : Row n) : ℂ :=
  ∑ i : Fin (n+1), binary H (y.val i) (y.val (i+1)) (x.val i) (x.val (i+1))

theorem binary_perturb_apply (Q H : BinaryWeights ℂ) (t : ℂ) (a b c d : Bit) :
    binary (binaryPerturb Q H t) a b c d =
      binary Q a b c d * (1+t*binary H a b c d) := by
  exact binary_logPerturb (fun _ => Q) (fun _ => H) t 0 a b c d

/-- Actual entry derivative, at any circumference. -/
theorem binary_log_entry_derivative {n : ℕ} (Q H : BinaryWeights ℂ) (x y : Row n) :
    HasDerivAt (fun t : ℂ => transfer (binaryPerturb Q H t) x y)
      (transfer Q x y * binaryLogCount H x y) 0 := by
  classical
  simp only [transfer, binaryLogCount]
  simp_rw [binary_perturb_apply]
  exact log_prod_derivative Finset.univ _ _

noncomputable def binaryCommutatorSlope {n : ℕ} (Q H : BinaryWeights ℂ)
    (x y : Row n) : ℂ :=
  ∑ j : Row n, transfer Q x j * transfer Q j y *
    (binaryLogCount H j y - binaryLogCount H x j)

/-- Actual commutator derivative, with no assumption on support. -/
theorem binary_log_commutator_derivative {n : ℕ} (Q H : BinaryWeights ℂ)
    (x y : Row n) :
    HasDerivAt (fun t : ℂ =>
      (transfer (n:=n) Q * transfer (n:=n) (binaryPerturb Q H t) -
       transfer (n:=n) (binaryPerturb Q H t) * transfer (n:=n) Q) x y)
      (binaryCommutatorSlope Q H x y) 0 := by
  classical
  simp only [binaryCommutatorSlope, Matrix.sub_apply, Matrix.mul_apply, ←Finset.sum_sub_distrib]
  apply HasDerivAt.fun_sum
  intro j _
  have hd := ((binary_log_entry_derivative Q H j y).const_mul
    (transfer Q x j)).sub
    ((binary_log_entry_derivative Q H x j).mul_const (transfer Q j y))
  convert hd using 1
  all_goals first | rfl | ring

theorem binarySlope_indexed {n m : ℕ} (e : Fin m ≃ Row n)
    (Q H : BinaryWeights ℂ) (i k : Fin m) :
    binaryCommutatorSlope Q H (e i) (e k) =
      ∑ j : Fin m, transfer Q (e i) (e j) * transfer Q (e j) (e k) *
        (binaryLogCount H (e j) (e k) - binaryLogCount H (e i) (e j)) := by
  classical
  unfold binaryCommutatorSlope
  exact (Equiv.sum_comp e (fun j : Row n =>
    transfer Q (e i) j * transfer Q j (e k) *
      (binaryLogCount H j (e k) - binaryLogCount H (e i) j))).symm

/-- Canonical slope expressed in any row numbering with correct counts and compatibility. -/
theorem binarySlope_canonical_indexed {n m : ℕ} (e : Fin m ≃ Row n)
    (occ : Fin m → ℕ) (ok : Fin m → Fin m → Bool)
    (hc : ∀ i, count (e i) = occ i)
    (ho : ∀ i j, compatible (e i) (e j) ↔ ok i j = true)
    (z : ℂ) (H : BinaryWeights ℂ) (i k : Fin m) :
    binaryCommutatorSlope (pureFace z 1 1 1) H (e i) (e k) =
      ∑ j : Fin m, if ok i j = true ∧ ok j k = true then
        z^(occ j + occ k) * (binaryLogCount H (e j) (e k) - binaryLogCount H (e i) (e j))
      else 0 := by
  classical
  rw [binarySlope_indexed e]
  apply Finset.sum_congr rfl
  intro j _
  simp only [pure_transfer_entry, mul_one, one_pow, one_mul, ho, hc]
  by_cases hi : ok i j = true <;> by_cases hj : ok j k = true <;>
    simp [hi,hj,pow_add]

/-- Four transverse logarithmic coordinates on the binary normalized chart. -/
def binaryTransverse (xs : Fin 4 → ℂ) : BinaryWeights ℂ :=
  ![0,0,xs 0,0,xs 1,xs 2,xs 3]

/-- A single face contribution is the sum of its four indicator coordinates.
This formulation permits finite natural-valued counting before casting to ℂ. -/
theorem binaryTransverse_face (xs : Fin 4 → ℂ) (a b c d : Bit) :
    binary (binaryTransverse xs) a b c d =
      (if faceIndex a b c d = some 2 then xs 0 else 0) +
      (if faceIndex a b c d = some 4 then xs 1 else 0) +
      (if faceIndex a b c d = some 5 then xs 2 else 0) +
      (if faceIndex a b c d = some 6 then xs 3 else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [binaryTransverse,binary,faceIndex]

def rowFaceCount {n : ℕ} (x y : Row n) (c : Fin 7) : ℕ :=
  (Finset.univ.filter (fun i : Fin (n+1) =>
    faceIndex (y.val i) (y.val (i+1)) (x.val i) (x.val (i+1)) = some c)).card

theorem binaryTransverse_count {n : ℕ} (xs : Fin 4 → ℂ) (x y : Row n) :
    binaryLogCount (binaryTransverse xs) x y =
      (rowFaceCount x y 2 : ℂ) * xs 0 + (rowFaceCount x y 4 : ℂ) * xs 1 +
      (rowFaceCount x y 5 : ℂ) * xs 2 + (rowFaceCount x y 6 : ℂ) * xs 3 := by
  classical
  have hcount (c : Fin 7) (v : ℂ) :
      (∑ i : Fin (n+1), if faceIndex (y.val i) (y.val (i+1))
        (x.val i) (x.val (i+1)) = some c then v else 0) =
      (rowFaceCount x y c : ℂ) * v := by
    rw [← Finset.sum_filter]
    simp [rowFaceCount, nsmul_eq_mul]
  simp only [binaryLogCount, binaryTransverse_face, Finset.sum_add_distrib, hcount]

def rankRowBits5 (i : Fin 11) (k : Fin 5) : Bit :=
  ⟨binaryRankBit 5 i.val k.val, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem rankRowBits5_valid : ∀ i : Fin 11, RowValid (rankRowBits5 i) := by decide

def rankActualRow5 (i : Fin 11) : Row 4 :=
  ⟨rankRowBits5 i, rankRowBits5_valid i⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem rankRow5_injective : Function.Injective rankActualRow5 := by
  unfold Function.Injective
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem rankRow5_cover : ∀ r : Fin 5 → Bit, RowValid r →
    ∃ i : Fin 11, rankRowBits5 i = r := by decide

noncomputable def rankRowEquiv5 : Fin 11 ≃ Row 4 :=
  Equiv.ofBijective rankActualRow5
    ⟨rankRow5_injective, fun r => by
      obtain ⟨i,hi⟩ := rankRow5_cover r.val r.property
      exact ⟨i,Subtype.ext hi⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem rankRow5_count : ∀ i : Fin 11,
    count (rankActualRow5 i) = binaryRankCount 5 i.val := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem rankRow5_compatible : ∀ i j : Fin 11,
    compatible (rankActualRow5 i) (rankActualRow5 j) ↔
    binaryRankOK 5 i.val j.val = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem rankRow5_faceCount : ∀ (i j : Fin 11) (c : Fin 7),
    rowFaceCount (rankActualRow5 i) (rankActualRow5 j) c =
      binaryRankStrip 5 i.val j.val c.val := by decide

noncomputable def binaryRankStripLog5 (xs : Fin 4 → ℂ) (i j : Fin 11) : ℂ :=
  (binaryRankStrip 5 i.val j.val 2 : ℂ) * xs 0 +
  (binaryRankStrip 5 i.val j.val 4 : ℂ) * xs 1 +
  (binaryRankStrip 5 i.val j.val 5 : ℂ) * xs 2 +
  (binaryRankStrip 5 i.val j.val 6 : ℂ) * xs 3

/-- The actual derivative equals the executable strip expression at N=5. -/
theorem binarySlope5_strip (z : ℂ) (xs : Fin 4 → ℂ) (i k : Fin 11) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow5 i) (rankActualRow5 k) =
      ∑ j : Fin 11, if binaryRankOK 5 i.val j.val = true ∧
          binaryRankOK 5 j.val k.val = true then
        z^(binaryRankCount 5 j.val + binaryRankCount 5 k.val) *
          (binaryRankStripLog5 xs j k - binaryRankStripLog5 xs i j)
      else 0 := by
  classical
  have he := binarySlope_canonical_indexed rankRowEquiv5
    (fun j => binaryRankCount 5 j.val) (fun i j => binaryRankOK 5 i.val j.val)
    rankRow5_count rankRow5_compatible z (binaryTransverse xs) i k
  change binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
    (rankActualRow5 i) (rankActualRow5 k) = _ at he
  rw [he]
  apply Finset.sum_congr rfl
  intro j _
  change (if _ then _ * (binaryLogCount (binaryTransverse xs) (rankActualRow5 j) (rankActualRow5 k) -
    binaryLogCount (binaryTransverse xs) (rankActualRow5 i) (rankActualRow5 j)) else 0) = _
  simp only [binaryTransverse_count, rankRow5_faceCount, binaryRankStripLog5]
  rfl

def rankRowBits6 (i : Fin 18) (k : Fin 6) : Bit :=
  ⟨binaryRankBit 6 i.val k.val, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem rankRowBits6_valid : ∀ i : Fin 18, RowValid (rankRowBits6 i) := by decide

def rankActualRow6 (i : Fin 18) : Row 5 :=
  ⟨rankRowBits6 i, rankRowBits6_valid i⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem rankRow6_injective : Function.Injective rankActualRow6 := by
  unfold Function.Injective
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem rankRow6_cover : ∀ r : Fin 6 → Bit, RowValid r →
    ∃ i : Fin 18, rankRowBits6 i = r := by decide

noncomputable def rankRowEquiv6 : Fin 18 ≃ Row 5 :=
  Equiv.ofBijective rankActualRow6
    ⟨rankRow6_injective, fun r => by
      obtain ⟨i,hi⟩ := rankRow6_cover r.val r.property
      exact ⟨i,Subtype.ext hi⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem rankRow6_count : ∀ i : Fin 18,
    count (rankActualRow6 i) = binaryRankCount 6 i.val := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem rankRow6_compatible : ∀ i j : Fin 18,
    compatible (rankActualRow6 i) (rankActualRow6 j) ↔
    binaryRankOK 6 i.val j.val = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem rankRow6_faceCount : ∀ (i j : Fin 18) (c : Fin 7),
    rowFaceCount (rankActualRow6 i) (rankActualRow6 j) c =
      binaryRankStrip 6 i.val j.val c.val := by decide

noncomputable def binaryRankStripLog6 (xs : Fin 4 → ℂ) (i j : Fin 18) : ℂ :=
  (binaryRankStrip 6 i.val j.val 2 : ℂ) * xs 0 +
  (binaryRankStrip 6 i.val j.val 4 : ℂ) * xs 1 +
  (binaryRankStrip 6 i.val j.val 5 : ℂ) * xs 2 +
  (binaryRankStrip 6 i.val j.val 6 : ℂ) * xs 3

/-- The actual derivative equals the executable strip expression at N=6. -/
theorem binarySlope6_strip (z : ℂ) (xs : Fin 4 → ℂ) (i k : Fin 18) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow6 i) (rankActualRow6 k) =
      ∑ j : Fin 18, if binaryRankOK 6 i.val j.val = true ∧
          binaryRankOK 6 j.val k.val = true then
        z^(binaryRankCount 6 j.val + binaryRankCount 6 k.val) *
          (binaryRankStripLog6 xs j k - binaryRankStripLog6 xs i j)
      else 0 := by
  classical
  have he := binarySlope_canonical_indexed rankRowEquiv6
    (fun j => binaryRankCount 6 j.val) (fun i j => binaryRankOK 6 i.val j.val)
    rankRow6_count rankRow6_compatible z (binaryTransverse xs) i k
  change binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
    (rankActualRow6 i) (rankActualRow6 k) = _ at he
  rw [he]
  apply Finset.sum_congr rfl
  intro j _
  change (if _ then _ * (binaryLogCount (binaryTransverse xs) (rankActualRow6 j) (rankActualRow6 k) -
    binaryLogCount (binaryTransverse xs) (rankActualRow6 i) (rankActualRow6 j)) else 0) = _
  simp only [binaryTransverse_count, rankRow6_faceCount, binaryRankStripLog6]
  rfl

def rankRowBits7 (i : Fin 29) (k : Fin 7) : Bit :=
  ⟨binaryRankBit 7 i.val k.val, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem rankRowBits7_valid : ∀ i : Fin 29, RowValid (rankRowBits7 i) := by decide

def rankActualRow7 (i : Fin 29) : Row 6 :=
  ⟨rankRowBits7 i, rankRowBits7_valid i⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem rankRow7_injective : Function.Injective rankActualRow7 := by
  unfold Function.Injective
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem rankRow7_cover : ∀ r : Fin 7 → Bit, RowValid r →
    ∃ i : Fin 29, rankRowBits7 i = r := by decide

noncomputable def rankRowEquiv7 : Fin 29 ≃ Row 6 :=
  Equiv.ofBijective rankActualRow7
    ⟨rankRow7_injective, fun r => by
      obtain ⟨i,hi⟩ := rankRow7_cover r.val r.property
      exact ⟨i,Subtype.ext hi⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem rankRow7_count : ∀ i : Fin 29,
    count (rankActualRow7 i) = binaryRankCount 7 i.val := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem rankRow7_compatible : ∀ i j : Fin 29,
    compatible (rankActualRow7 i) (rankActualRow7 j) ↔
    binaryRankOK 7 i.val j.val = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem rankRow7_faceCount : ∀ (i j : Fin 29) (c : Fin 7),
    rowFaceCount (rankActualRow7 i) (rankActualRow7 j) c =
      binaryRankStrip 7 i.val j.val c.val := by decide

noncomputable def binaryRankStripLog7 (xs : Fin 4 → ℂ) (i j : Fin 29) : ℂ :=
  (binaryRankStrip 7 i.val j.val 2 : ℂ) * xs 0 +
  (binaryRankStrip 7 i.val j.val 4 : ℂ) * xs 1 +
  (binaryRankStrip 7 i.val j.val 5 : ℂ) * xs 2 +
  (binaryRankStrip 7 i.val j.val 6 : ℂ) * xs 3

/-- The actual derivative equals the executable strip expression at N=7. -/
theorem binarySlope7_strip (z : ℂ) (xs : Fin 4 → ℂ) (i k : Fin 29) :
    binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
      (rankActualRow7 i) (rankActualRow7 k) =
      ∑ j : Fin 29, if binaryRankOK 7 i.val j.val = true ∧
          binaryRankOK 7 j.val k.val = true then
        z^(binaryRankCount 7 j.val + binaryRankCount 7 k.val) *
          (binaryRankStripLog7 xs j k - binaryRankStripLog7 xs i j)
      else 0 := by
  classical
  have he := binarySlope_canonical_indexed rankRowEquiv7
    (fun j => binaryRankCount 7 j.val) (fun i j => binaryRankOK 7 i.val j.val)
    rankRow7_count rankRow7_compatible z (binaryTransverse xs) i k
  change binaryCommutatorSlope (pureFace z 1 1 1) (binaryTransverse xs)
    (rankActualRow7 i) (rankActualRow7 k) = _ at he
  rw [he]
  apply Finset.sum_congr rfl
  intro j _
  change (if _ then _ * (binaryLogCount (binaryTransverse xs) (rankActualRow7 j) (rankActualRow7 k) -
    binaryLogCount (binaryTransverse xs) (rankActualRow7 i) (rankActualRow7 j)) else 0) = _
  simp only [binaryTransverse_count, rankRow7_faceCount, binaryRankStripLog7]
  rfl

end Paper.Transfer
