import Paper.Sections.TransferLogDerivative

namespace Paper.Transfer

open Paper.FaceEquation

/-- The explicit mask enumeration carries both row occupancy and parity. -/
def rowBits6 (i : Fin 36) (k : Fin 6) : Bit :=
  ⟨rowBit6 i.val k.val, Nat.mod_lt _ (by decide)⟩

theorem rowBits6_valid : ∀ i : Fin 36, RowValid (rowBits6 i) := by decide

def parity6 (i : Fin 36) : Bit := ⟨i.val / 18 % 2, Nat.mod_lt _ (by decide)⟩

def indexedRow6 (i : Fin 36) : Row 5 × Bit :=
  (⟨rowBits6 i, rowBits6_valid i⟩, parity6 i)

set_option maxHeartbeats 8000000 in
theorem indexedRow6_injective : Function.Injective indexedRow6 := by
  unfold Function.Injective
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem indexedRow6_cover :
    ∀ (r : Fin 6 → Bit) (p : Bit), RowValid r →
      ∃ i : Fin 36, rowBits6 i = r ∧ parity6 i = p := by decide

noncomputable def indexedRowEquiv6 : Fin 36 ≃ Row 5 × Bit :=
  Equiv.ofBijective indexedRow6
    ⟨indexedRow6_injective, fun r => by
      obtain ⟨i, hi, hp⟩ := indexedRow6_cover r.1.val r.2 r.1.property
      exact ⟨i, Prod.ext (Subtype.ext hi) hp⟩⟩

theorem indexedRow6_count (i : Fin 36) :
    count (indexedRow6 i).1 = rowCount6 i.val := by
  fin_cases i <;> decide

theorem indexedRow6_stripOK (i j : Fin 36) :
    ((indexedRow6 i).2 = 1 - (indexedRow6 j).2 ∧
      compatible (indexedRow6 i).1 (indexedRow6 j).1) ↔
      stripOK6 i.val j.val = true := by
  revert i j
  decide

/-- The actual derivative is a sum over the genuine finite index set;
the row equivalence is part of the proof, not a hypothesis about its size. -/
theorem indexed_log_commutator_derivative {n m : ℕ}
    (e : Fin m ≃ Row n × Bit) (Q H : Types ℂ) (i k : Fin m) :
    HasDerivAt (fun t : ℂ =>
      (staggeredTransfer (n:=n) Q * staggeredTransfer (n:=n) (logPerturb Q H t) -
       staggeredTransfer (n:=n) (logPerturb Q H t) * staggeredTransfer (n:=n) Q) (e i) (e k))
      (∑ j : Fin m, staggeredTransfer Q (e i) (e j) *
        staggeredTransfer Q (e j) (e k) *
          (staggeredLogCount H (e j) (e k) - staggeredLogCount H (e i) (e j))) 0 := by
  classical
  have hd := staggered_log_commutator_derivative Q H (e i) (e k)
  rw [← Equiv.sum_comp e (fun j : Row n × Bit =>
    staggeredTransfer Q (e i) j * staggeredTransfer Q j (e k) *
      (staggeredLogCount H j (e k) - staggeredLogCount H (e i) j))] at hd
  exact hd

/-- Specialization to M=6, with strip admissibility and activity exponents
identified with the executable enumeration. -/
theorem indexed6_canonical_derivative (z : ℂ) (H : Types ℂ) (i k : Fin 36) :
    HasDerivAt (fun t : ℂ =>
      (staggeredTransfer (n:=5) (fun _ => pureFace z 1 1 1) *
         staggeredTransfer (n:=5) (logPerturb (fun _ => pureFace z 1 1 1) H t) -
       staggeredTransfer (n:=5) (logPerturb (fun _ => pureFace z 1 1 1) H t) *
         staggeredTransfer (n:=5) (fun _ => pureFace z 1 1 1))
        (indexedRow6 i) (indexedRow6 k))
      (∑ j : Fin 36, if stripOK6 i.val j.val = true ∧ stripOK6 j.val k.val = true then
        z^(rowCount6 j.val + rowCount6 k.val) *
          (staggeredLogCount H (indexedRow6 j) (indexedRow6 k) -
           staggeredLogCount H (indexedRow6 i) (indexedRow6 j))
        else 0) 0 := by
  classical
  have hd := indexed_log_commutator_derivative indexedRowEquiv6
    (fun _ => pureFace z 1 1 1) H i k
  change HasDerivAt _ (∑ j : Fin 36,
    staggeredTransfer (fun _ => pureFace z 1 1 1) (indexedRow6 i) (indexedRow6 j) *
    staggeredTransfer (fun _ => pureFace z 1 1 1) (indexedRow6 j) (indexedRow6 k) *
      (staggeredLogCount H (indexedRow6 j) (indexedRow6 k) -
        staggeredLogCount H (indexedRow6 i) (indexedRow6 j))) 0 at hd
  convert hd using 1
  · rfl
  symm
  apply Finset.sum_congr rfl
  intro j _
  simp only [canonical_staggered_entry, indexedRow6_stripOK, indexedRow6_count]
  by_cases hi : stripOK6 i.val j.val = true <;>
    by_cases hj : stripOK6 j.val k.val = true <;>
    simp [hi,hj,pow_add]

end Paper.Transfer
