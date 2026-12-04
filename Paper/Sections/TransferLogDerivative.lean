import Paper.Sections.TransferLocalOrbit
import Paper.Sections.TransferRankEnumeration
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

namespace Paper.Transfer

open Paper.FaceEquation

/-- Differentiation of a finite product in logarithmic coordinates, including
zero factors. No division by the unperturbed face weights is needed. -/
theorem log_prod_derivative {ι : Type*} (s : Finset ι) (a h : ι → ℂ) :
    HasDerivAt (fun t : ℂ => ∏ i ∈ s, a i*(1+t*h i))
      ((∏ i ∈ s, a i)*(∑ i ∈ s, h i)) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (hasDerivAt_const (x := (0:ℂ)) (c := (1:ℂ)))
  | @insert i s hi ih =>
    have ha : HasDerivAt (fun t : ℂ => a i*(1+t*h i)) (a i*h i) 0 := by
      simpa using (((hasDerivAt_id' (0:ℂ)).mul_const (h i)).const_add 1).const_mul (a i)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    convert ha.mul ih using 1
    all_goals first | rfl | (simp; ring)

noncomputable def logPerturb (Q H : Types ℂ) (t : ℂ) : Types ℂ :=
  fun p j => Q p j * (1+t*H p j)

theorem binary_logPerturb (Q H : Types ℂ) (t : ℂ) (p a b c d : Bit) :
    binary (logPerturb Q H t p) a b c d =
      binary (Q p) a b c d * (1+t*binary (H p) a b c d) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [binary,faceIndex,logPerturb]

noncomputable def staggeredLogCount {n : ℕ} (H : Types ℂ) (x y : Row n × Bit) : ℂ :=
  ∑ i : Fin (n+1), binary (H (y.2+⟨i.val%2,Nat.mod_lt _ (by decide)⟩))
    (y.1.val i) (y.1.val (i+1)) (x.1.val i) (x.1.val (i+1))

/-- The actual directional derivative of a staggered transfer entry is its
unperturbed weight times the sum of the perturbations of the strip faces. -/
theorem staggered_log_entry_derivative {n : ℕ} (Q H : Types ℂ) (x y : Row n × Bit) :
    HasDerivAt (fun t : ℂ => staggeredTransfer (logPerturb Q H t) x y)
      (staggeredTransfer Q x y * staggeredLogCount H x y) 0 := by
  classical
  by_cases hp : x.2=1-y.2
  · simp only [staggeredTransfer,if_pos hp,staggeredLogCount]
    simp_rw [binary_logPerturb]
    exact log_prod_derivative Finset.univ _ _
  · simpa [staggeredTransfer,hp] using (hasDerivAt_const (x := (0:ℂ)) (c := (0:ℂ)))

/-- Derivative of the commutator used in Prop. 4.2, before identifying
finite strip counts with its selected coefficient rows. -/
theorem staggered_log_commutator_derivative {n : ℕ} (Q H : Types ℂ)
    (x y : Row n × Bit) :
    HasDerivAt (fun t : ℂ =>
      (staggeredTransfer (n:=n) Q * staggeredTransfer (n:=n) (logPerturb Q H t) -
       staggeredTransfer (n:=n) (logPerturb Q H t) * staggeredTransfer (n:=n) Q) x y)
      (∑ j : Row n × Bit, staggeredTransfer Q x j * staggeredTransfer Q j y *
        (staggeredLogCount H j y - staggeredLogCount H x j)) 0 := by
  classical
  simp only [Matrix.sub_apply, Matrix.mul_apply, ←Finset.sum_sub_distrib]
  apply HasDerivAt.fun_sum
  intro j _
  have hd := ((staggered_log_entry_derivative Q H j y).const_mul
    (staggeredTransfer Q x j)).sub
    ((staggered_log_entry_derivative Q H x j).mul_const (staggeredTransfer Q j y))
  convert hd using 1
  all_goals first | rfl | ring

/-- At the canonical presentation, the compatible strip weight is exactly
z to the number of occupied sites in the top row. -/
theorem canonical_staggered_entry {n : ℕ} (z : ℂ) (x y : Row n × Bit) :
    staggeredTransfer (fun _ => pureFace z 1 1 1) x y =
      if x.2=1-y.2 ∧ compatible x.1 y.1 then z^(count y.1) else 0 := by
  classical
  by_cases hp : x.2=1-y.2
  · simp only [staggeredTransfer,true_and,hp]
    change transfer (pureFace z 1 1 1) x.1 y.1 = _
    rw [pure_transfer_entry]
    simp
  · simp [staggeredTransfer,hp]

end Paper.Transfer
