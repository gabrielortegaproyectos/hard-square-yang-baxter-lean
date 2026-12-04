import Paper.Sections.BinaryGlobalLinear7
import Paper.Sections.BinaryCommutationComplete4

namespace Paper.Transfer

open Paper.FaceEquation

/-- Two multiplicative identities in the actual monomial image. -/
theorem globalMono7_toric (W : BinaryWeights ℂ) :
    globalMono7 W 37 ^ 2 = globalMono7 W 38 * globalMono7 W 33 ∧
    globalMono7 W 35 * globalMono7 W 34 = globalMono7 W 36 * globalMono7 W 31 := by
  constructor <;>
    simp [globalMono7,globalProfile7,Fin.prod_univ_succ] <;> ring

theorem globalCandidate7_scale (z k b x u : ℂ) :
    globalCandidate7 z (k*b) (k*x) (k*u) = k • globalCandidate7 z b x u := by
  funext p
  fin_cases p <;> simp [globalCandidate7,Pi.smul_apply,smul_eq_mul] <;> ring

theorem globalCandidate7_pure (z : ℂ) :
    globalCandidate7 z z 1 1 = globalMono7 (pureFace z 1 1 1) := by
  funext p
  fin_cases p <;>
    simp [globalCandidate7,globalMono7,globalProfile7,pureFace,Fin.prod_univ_succ] <;> ring

theorem globalCandidate7_shift (z : ℂ) :
    globalCandidate7 z 1 0 1 = globalMono7 (shiftFace (K:=ℂ)) := by
  funext p
  fin_cases p <;>
    simp [globalCandidate7,globalMono7,globalProfile7,shiftFace,Fin.prod_univ_succ]

theorem globalCandidate7_inverse (z : ℂ) :
    globalCandidate7 z 0 0 1 = globalMono7 (inverseShiftFace (K:=ℂ)) := by
  funext p
  fin_cases p <;>
    simp [globalCandidate7,globalMono7,globalProfile7,inverseShiftFace,Fin.prod_univ_succ]

/-- The intersection of the linear commutant with the monomial image
contains only the three transfer directions. This also covers all zero supports. -/
theorem globalMono7_classification (z : ℂ) (hz : z ≠ 0) (W : BinaryWeights ℂ)
    (h : commute (n:=6) (pureFace z 1 1 1) W) :
    ∃ k : ℂ, globalMono7 W = k • globalMono7 (pureFace z 1 1 1) ∨
      globalMono7 W = k • globalMono7 (shiftFace (K:=ℂ)) ∨
      globalMono7 W = k • globalMono7 (inverseShiftFace (K:=ℂ)) := by
  let m := globalMono7 W
  have hn : m = globalCandidate7 z (m 35) (m 37) (m 38) :=
    globalLinear7_normal_form z hz m (globalLinear7_of_commute z W h)
  have h33 : m 33 = m 37 := by
    simpa [globalCandidate7] using congrFun hn 33
  have h36 : m 36 = z*m 37 := by
    have he := congrFun hn 36
    simp [globalCandidate7] at he
    linear_combination he
  have h31 : m 31 = z*m 37 := by
    have he := congrFun hn 31
    simp [globalCandidate7] at he
    linear_combination he
  have h34 : m 34 = -m 35+(2*z-1)*m 37+m 38 := by
    have he := congrFun hn 34
    simp [globalCandidate7] at he
    linear_combination he
  have ht := globalMono7_toric W
  change m 37 ^ 2 = m 38*m 33 ∧ m 35*m 34 = m 36*m 31 at ht
  obtain ⟨hx,hb⟩ := ht
  rw [h33] at hx
  rw [h36,h31] at hb
  by_cases hzero : m 37=0
  · have hprod : m 35*m 34=0 := by simpa [hzero] using hb
    rcases mul_eq_zero.mp hprod with hB|hG
    · refine ⟨m 38,Or.inr (Or.inr ?_)⟩
      change m = m 38 • globalMono7 (inverseShiftFace (K:=ℂ))
      calc
        m = globalCandidate7 z (m 35) (m 37) (m 38) := hn
        _ = globalCandidate7 z (m 38*0) (m 38*0) (m 38*1) := by rw [hB,hzero]; simp
        _ = m 38 • globalMono7 (inverseShiftFace (K:=ℂ)) := by
          rw [globalCandidate7_scale,globalCandidate7_inverse]
    · have hB : m 35=m 38 := by
        rw [hG,hzero] at h34
        linear_combination h34
      refine ⟨m 38,Or.inr (Or.inl ?_)⟩
      change m = m 38 • globalMono7 (shiftFace (K:=ℂ))
      calc
        m = globalCandidate7 z (m 35) (m 37) (m 38) := hn
        _ = globalCandidate7 z (m 38*1) (m 38*0) (m 38*1) := by rw [hB,hzero]; simp
        _ = m 38 • globalMono7 (shiftFace (K:=ℂ)) := by
          rw [globalCandidate7_scale,globalCandidate7_shift]
  · have hprod : m 37*(m 37-m 38)=0 := by linear_combination hx
    have hU : m 37=m 38 := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hzero)
    have hs : m 35+m 34=2*z*m 37 := by
      rw [← hU] at h34
      linear_combination h34
    have hsq : (m 35-z*m 37)^2=0 := by
      linear_combination m 35*hs-hb
    have hB : m 35=z*m 37 := by
      rw [pow_two] at hsq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).elim id id)
    refine ⟨m 37,Or.inl ?_⟩
    change m = m 37 • globalMono7 (pureFace z 1 1 1)
    calc
      m = globalCandidate7 z (m 35) (m 37) (m 38) := hn
      _ = globalCandidate7 z (m 37*z) (m 37*1) (m 37*1) := by rw [hB,← hU,mul_comm z]; simp
      _ = m 37 • globalMono7 (pureFace z 1 1 1) := by
        rw [globalCandidate7_scale,globalCandidate7_pure]

/-- Monomial proportionality implies proportionality of the actual matrices,
including the entries outside compatible support. -/
theorem globalMono7_transfer (W V : BinaryWeights ℂ) (k : ℂ)
    (h : globalMono7 W = k • globalMono7 V) :
    transfer (n:=6) W = k • transfer V := by
  ext x y
  obtain ⟨i,rfl⟩ := rankRowEquiv7.surjective x
  obtain ⟨j,rfl⟩ := rankRowEquiv7.surjective y
  change transfer W (rankActualRow7 i) (rankActualRow7 j) =
      k * transfer V (rankActualRow7 i) (rankActualRow7 j)
  rw [globalEntry7_actual,globalEntry7_actual,h]
  unfold globalEntry7
  split <;> simp [Pi.smul_apply,smul_eq_mul]

theorem binary7_commute_classification (z : ℂ) (W : BinaryWeights ℂ) (hz : z ≠ 0)
    (h : commute (n:=6) (pureFace z 1 1 1) W) :
    ∃ k : ℂ, transfer (n:=6) W = k • transfer (pureFace z 1 1 1) ∨
      transfer (n:=6) W = k • transfer (shiftFace (K:=ℂ)) ∨
      transfer (n:=6) W = k • transfer (inverseShiftFace (K:=ℂ)) := by
  obtain ⟨k,hk|hk|hk⟩ := globalMono7_classification z hz W h
  · exact ⟨k,Or.inl (globalMono7_transfer _ _ k hk)⟩
  · exact ⟨k,Or.inr (Or.inl (globalMono7_transfer _ _ k hk))⟩
  · exact ⟨k,Or.inr (Or.inr (globalMono7_transfer _ _ k hk))⟩

theorem binary7_commute_iff (z : ℂ) (W : BinaryWeights ℂ) (hz : z ≠ 0) :
    commute (n:=6) (pureFace z 1 1 1) W ↔
    ∃ k : ℂ, transfer (n:=6) W = k • transfer (pureFace z 1 1 1) ∨
      transfer (n:=6) W = k • transfer (shiftFace (K:=ℂ)) ∨
      transfer (n:=6) W = k • transfer (inverseShiftFace (K:=ℂ)) :=
  ⟨binary7_commute_classification z W hz,binary_commute_of_classification z W⟩

theorem binaryCommutation_seven : binaryCommutation 6 := by
  intro z hz W _
  exact binary7_commute_iff z W hz

/-- The row occupation count is invariant under either cyclic shift. -/
theorem count_shiftRow {n : ℕ} (x : Row n) : count (shiftRow x) = count x := by
  unfold count
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin (n+1))) (fun i => (x.val i).val)

theorem rowConjugate_smul {n : ℕ} (d : Row n → ℂ) (k : ℂ) (M : Matrix (Row n) (Row n) ℂ) :
    rowConjugate d (k • M) = k • rowConjugate d M := by
  ext x y
  simp [rowConjugate,Matrix.smul_apply,smul_eq_mul]
  ring

theorem rowConjugate_shift {n : ℕ} (r : ℂ) (hr : r ≠ 0) :
    rowConjugate (fun x : Row n => r^count x) (transfer (shiftFace (K:=ℂ))) =
      transfer (shiftFace (K:=ℂ)) := by
  classical
  ext x y
  simp only [rowConjugate,transfer_shift_entry]
  by_cases h : x=shiftRow y
  · rw [if_pos h,h,count_shiftRow,mul_one,inv_mul_cancel₀ (pow_ne_zero _ hr)]
  · simp [h]

theorem rowConjugate_inverse_shift {n : ℕ} (r : ℂ) (hr : r ≠ 0) :
    rowConjugate (fun x : Row n => r^count x) (transfer (inverseShiftFace (K:=ℂ))) =
      transfer (inverseShiftFace (K:=ℂ)) := by
  classical
  ext x y
  simp only [rowConjugate,transfer_inverse_shift_entry]
  by_cases h : y=shiftRow x
  · rw [if_pos h,h,count_shiftRow,mul_one,inv_mul_cancel₀ (pow_ne_zero _ hr)]
  · simp [h]

/-- Any canonical classification transfers to a pure face with arbitrary
nonzero corner factors, by the exact diagonal similarity. -/
theorem binary_classification_pure {n : ℕ} (hc : binaryCommutation n)
    (A B C D : ℂ) (hz : (A*B)*(C*D) ≠ 0) (W : BinaryWeights ℂ)
    (hW : transfer (n:=n) W ≠ 0) :
    commute (n:=n) (pureFace A B C D) W ↔
    ∃ k : ℂ, transfer (n:=n) W = k • transfer (pureFace A B C D) ∨
      transfer (n:=n) W = k • transfer (shiftFace (K:=ℂ)) ∨
      transfer (n:=n) W = k • transfer (inverseShiftFace (K:=ℂ)) := by
  classical
  have hr : C*D ≠ 0 := (mul_ne_zero_iff.mp hz).2
  let d := fun x : Row n => (C*D)^count x
  have hd : ∀ x, d x ≠ 0 := fun x => pow_ne_zero _ hr
  have hQ := pure_transfer_conjugate (n:=n) A B C D hr
  have hT := transfer_diagonalTwist (n:=n) (C*D) W
  have hS := rowConjugate_shift (n:=n) (C*D) hr
  have hI := rowConjugate_inverse_shift (n:=n) (C*D) hr
  have hN : transfer (n:=n) (diagonalTwist (C*D) W) ≠ 0 := by
    intro he
    apply hW
    apply rowConjugate_injective d hd
    rw [← hT,he]
    ext i j
    simp [rowConjugate]
  rw [pure_commute_reduce A B C D hr W, hc _ hz _ hN]
  constructor
  · rintro ⟨k,h|h|h⟩
    · refine ⟨k,Or.inl (rowConjugate_injective d hd ?_)⟩
      dsimp only [d]
      rw [rowConjugate_smul,hQ,← hT,h]
    · refine ⟨k,Or.inr (Or.inl (rowConjugate_injective d hd ?_))⟩
      dsimp only [d]
      rw [rowConjugate_smul,hS,← hT,h]
    · refine ⟨k,Or.inr (Or.inr (rowConjugate_injective d hd ?_))⟩
      dsimp only [d]
      rw [rowConjugate_smul,hI,← hT,h]
  · rintro ⟨k,h|h|h⟩
    · refine ⟨k,Or.inl ?_⟩
      rw [hT,h,rowConjugate_smul,hQ]
    · refine ⟨k,Or.inr (Or.inl ?_)⟩
      rw [hT,h,rowConjugate_smul,hS]
    · refine ⟨k,Or.inr (Or.inr ?_)⟩
      rw [hT,h,rowConjugate_smul,hI]

end Paper.Transfer
