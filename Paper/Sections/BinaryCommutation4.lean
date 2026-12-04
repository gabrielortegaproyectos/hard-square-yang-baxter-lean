import Paper.Sections.TransferMatrices

namespace Paper.Transfer

open Paper.FaceEquation

/-- Cyclic hard-core rows of length four, in increasing low-bit-first mask order. -/
def binaryRows4 : Fin 7 → Fin 4 → Bit :=
  ![![0,0,0,0], ![1,0,0,0], ![0,1,0,0], ![0,0,1,0],
    ![1,0,1,0], ![0,0,0,1], ![0,1,0,1]]

noncomputable def binaryTransfer4 (W : BinaryWeights ℂ) (i j : Fin 7) : ℂ :=
  ∏ k : Fin 4, binary W (binaryRows4 j k) (binaryRows4 j (k+1))
    (binaryRows4 i k) (binaryRows4 i (k+1))

/-- Explicit table of cyclic strip products. Finite indices are reduced before
any polynomial reasoning, and the empty product is eliminated explicitly. -/
noncomputable def binaryTable4 (W : BinaryWeights ℂ) : Matrix (Fin 7) (Fin 7) ℂ :=
  ![![W 0*W 0*W 0*W 0,W 5*W 0*W 0*W 3,W 3*W 5*W 0*W 0,W 0*W 3*W 5*W 0,W 5*W 3*W 5*W 3,W 0*W 0*W 3*W 5,W 3*W 5*W 3*W 5],
    ![W 2*W 0*W 0*W 1,0,W 4*W 5*W 0*W 1,W 2*W 3*W 5*W 1,0,W 2*W 0*W 3*W 6,W 4*W 5*W 3*W 6],
    ![W 1*W 2*W 0*W 0,W 6*W 2*W 0*W 3,0,W 1*W 4*W 5*W 0,W 6*W 4*W 5*W 3,W 1*W 2*W 3*W 5,0],
    ![W 0*W 1*W 2*W 0,W 5*W 1*W 2*W 3,W 3*W 6*W 2*W 0,0,0,W 0*W 1*W 4*W 5,W 3*W 6*W 4*W 5],
    ![W 2*W 1*W 2*W 1,0,W 4*W 6*W 2*W 1,0,0,W 2*W 1*W 4*W 6,W 4*W 6*W 4*W 6],
    ![W 0*W 0*W 1*W 2,W 5*W 0*W 1*W 4,W 3*W 5*W 1*W 2,W 0*W 3*W 6*W 2,W 5*W 3*W 6*W 4,0,0],
    ![W 1*W 2*W 1*W 2,W 6*W 2*W 1*W 4,0,W 1*W 4*W 6*W 2,W 6*W 4*W 6*W 4,0,0]]

set_option maxHeartbeats 8000000 in
theorem binaryTransfer4_table (W : BinaryWeights ℂ) (i j : Fin 7) :
    binaryTransfer4 W i j = binaryTable4 W i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [binaryTransfer4, Fin.prod_univ_succ, Fin.prod_univ_zero]
  · change (W 0 * (W 0 * (W 0 * (W 0 * (1)))) : ℂ) = W 0*W 0*W 0*W 0
    ring
  · change (W 5 * (W 0 * (W 0 * (W 3 * (1)))) : ℂ) = W 5*W 0*W 0*W 3
    ring
  · change (W 3 * (W 5 * (W 0 * (W 0 * (1)))) : ℂ) = W 3*W 5*W 0*W 0
    ring
  · change (W 0 * (W 3 * (W 5 * (W 0 * (1)))) : ℂ) = W 0*W 3*W 5*W 0
    ring
  · change (W 5 * (W 3 * (W 5 * (W 3 * (1)))) : ℂ) = W 5*W 3*W 5*W 3
    ring
  · change (W 0 * (W 0 * (W 3 * (W 5 * (1)))) : ℂ) = W 0*W 0*W 3*W 5
    ring
  · change (W 3 * (W 5 * (W 3 * (W 5 * (1)))) : ℂ) = W 3*W 5*W 3*W 5
    ring
  · change (W 2 * (W 0 * (W 0 * (W 1 * (1)))) : ℂ) = W 2*W 0*W 0*W 1
    ring
  · change (0 * (W 0 * (W 0 * (0 * (1)))) : ℂ) = 0
    ring
  · change (W 4 * (W 5 * (W 0 * (W 1 * (1)))) : ℂ) = W 4*W 5*W 0*W 1
    ring
  · change (W 2 * (W 3 * (W 5 * (W 1 * (1)))) : ℂ) = W 2*W 3*W 5*W 1
    ring
  · change (0 * (W 3 * (W 5 * (0 * (1)))) : ℂ) = 0
    ring
  · change (W 2 * (W 0 * (W 3 * (W 6 * (1)))) : ℂ) = W 2*W 0*W 3*W 6
    ring
  · change (W 4 * (W 5 * (W 3 * (W 6 * (1)))) : ℂ) = W 4*W 5*W 3*W 6
    ring
  · change (W 1 * (W 2 * (W 0 * (W 0 * (1)))) : ℂ) = W 1*W 2*W 0*W 0
    ring
  · change (W 6 * (W 2 * (W 0 * (W 3 * (1)))) : ℂ) = W 6*W 2*W 0*W 3
    ring
  · change (0 * (0 * (W 0 * (W 0 * (1)))) : ℂ) = 0
    ring
  · change (W 1 * (W 4 * (W 5 * (W 0 * (1)))) : ℂ) = W 1*W 4*W 5*W 0
    ring
  · change (W 6 * (W 4 * (W 5 * (W 3 * (1)))) : ℂ) = W 6*W 4*W 5*W 3
    ring
  · change (W 1 * (W 2 * (W 3 * (W 5 * (1)))) : ℂ) = W 1*W 2*W 3*W 5
    ring
  · change (0 * (0 * (W 3 * (W 5 * (1)))) : ℂ) = 0
    ring
  · change (W 0 * (W 1 * (W 2 * (W 0 * (1)))) : ℂ) = W 0*W 1*W 2*W 0
    ring
  · change (W 5 * (W 1 * (W 2 * (W 3 * (1)))) : ℂ) = W 5*W 1*W 2*W 3
    ring
  · change (W 3 * (W 6 * (W 2 * (W 0 * (1)))) : ℂ) = W 3*W 6*W 2*W 0
    ring
  · change (W 0 * (0 * (0 * (W 0 * (1)))) : ℂ) = 0
    ring
  · change (W 5 * (0 * (0 * (W 3 * (1)))) : ℂ) = 0
    ring
  · change (W 0 * (W 1 * (W 4 * (W 5 * (1)))) : ℂ) = W 0*W 1*W 4*W 5
    ring
  · change (W 3 * (W 6 * (W 4 * (W 5 * (1)))) : ℂ) = W 3*W 6*W 4*W 5
    ring
  · change (W 2 * (W 1 * (W 2 * (W 1 * (1)))) : ℂ) = W 2*W 1*W 2*W 1
    ring
  · change (0 * (W 1 * (W 2 * (0 * (1)))) : ℂ) = 0
    ring
  · change (W 4 * (W 6 * (W 2 * (W 1 * (1)))) : ℂ) = W 4*W 6*W 2*W 1
    ring
  · change (W 2 * (0 * (0 * (W 1 * (1)))) : ℂ) = 0
    ring
  · change (0 * (0 * (0 * (0 * (1)))) : ℂ) = 0
    ring
  · change (W 2 * (W 1 * (W 4 * (W 6 * (1)))) : ℂ) = W 2*W 1*W 4*W 6
    ring
  · change (W 4 * (W 6 * (W 4 * (W 6 * (1)))) : ℂ) = W 4*W 6*W 4*W 6
    ring
  · change (W 0 * (W 0 * (W 1 * (W 2 * (1)))) : ℂ) = W 0*W 0*W 1*W 2
    ring
  · change (W 5 * (W 0 * (W 1 * (W 4 * (1)))) : ℂ) = W 5*W 0*W 1*W 4
    ring
  · change (W 3 * (W 5 * (W 1 * (W 2 * (1)))) : ℂ) = W 3*W 5*W 1*W 2
    ring
  · change (W 0 * (W 3 * (W 6 * (W 2 * (1)))) : ℂ) = W 0*W 3*W 6*W 2
    ring
  · change (W 5 * (W 3 * (W 6 * (W 4 * (1)))) : ℂ) = W 5*W 3*W 6*W 4
    ring
  · change (W 0 * (W 0 * (0 * (0 * (1)))) : ℂ) = 0
    ring
  · change (W 3 * (W 5 * (0 * (0 * (1)))) : ℂ) = 0
    ring
  · change (W 1 * (W 2 * (W 1 * (W 2 * (1)))) : ℂ) = W 1*W 2*W 1*W 2
    ring
  · change (W 6 * (W 2 * (W 1 * (W 4 * (1)))) : ℂ) = W 6*W 2*W 1*W 4
    ring
  · change (0 * (0 * (W 1 * (W 2 * (1)))) : ℂ) = 0
    ring
  · change (W 1 * (W 4 * (W 6 * (W 2 * (1)))) : ℂ) = W 1*W 4*W 6*W 2
    ring
  · change (W 6 * (W 4 * (W 6 * (W 4 * (1)))) : ℂ) = W 6*W 4*W 6*W 4
    ring
  · change (W 1 * (W 2 * (0 * (0 * (1)))) : ℂ) = 0
    ring
  · change (0 * (0 * (0 * (0 * (1)))) : ℂ) = 0
    ring

noncomputable def normalizedBinary4 (a b c d : ℂ) : BinaryWeights ℂ :=
  ![1,1,a,1,b,c,d]

noncomputable def binaryComm4 (z a b c d : ℂ) (i k : Fin 7) : ℂ :=
  ∑ j : Fin 7,
    (binaryTransfer4 (pureFace z 1 1 1) i j *
      binaryTransfer4 (normalizedBinary4 a b c d) j k -
    binaryTransfer4 (normalizedBinary4 a b c d) i j *
      binaryTransfer4 (pureFace z 1 1 1) j k)

set_option maxHeartbeats 4000000 in
theorem binaryComm4_12 (z a b c d : ℂ) :
    binaryComm4 z a b c d 1 2 = c - a*z := by
  simp only [binaryComm4, binaryTransfer4_table, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((1*1*1*1) * (1*c*1*1) - (a*1*1*1) * (1*z*1*1)) + (((0) * (b*c*1*1) - (0) * ((1*1)*z*1*1)) + ((((1*1)*z*1*1) * (0) - (b*c*1*1) * (0)) + (((1*1*z*1) * (1*d*a*1) - (a*1*c*1) * (1*(z*1)*1*1)) + (((0) * (b*d*a*1) - (0) * ((1*1)*(z*1)*1*1)) + (((1*1*1*(z*1)) * (1*c*1*a) - (a*1*1*d) * (1*z*1*1)) + ((((1*1)*z*1*(z*1)) * (0) - (b*c*1*d) * (0)) + 0))))))) = _
  ring

set_option maxHeartbeats 4000000 in
theorem binaryComm4_16 (z a b c d : ℂ) :
    binaryComm4 z a b c d 1 6 = c^2 + b*c*d*z - a*z^2 - a*c*z^2 := by
  simp only [binaryComm4, binaryTransfer4_table, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((1*1*1*1) * (1*c*1*c) - (a*1*1*1) * (1*z*1*z)) + (((0) * (b*c*1*d) - (0) * ((1*1)*z*1*(z*1))) + ((((1*1)*z*1*1) * (0) - (b*c*1*1) * (0)) + (((1*1*z*1) * (1*d*b*c) - (a*1*c*1) * (1*(z*1)*(1*1)*z)) + (((0) * (b*d*b*d) - (0) * ((1*1)*(z*1)*(1*1)*(z*1))) + (((1*1*1*(z*1)) * (0) - (a*1*1*d) * (0)) + ((((1*1)*z*1*(z*1)) * (0) - (b*c*1*d) * (0)) + 0))))))) = _
  ring

set_option maxHeartbeats 4000000 in
theorem binaryComm4_10 (z a b c d : ℂ) :
    binaryComm4 z a b c d 1 0 =
      1 - b*c - b*c*d - a + 3*a*z - a*d - a*c + a^2*z^2 := by
  simp only [binaryComm4, binaryTransfer4_table, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((1*1*1*1) * (1*1*1*1) - (a*1*1*1) * (1*1*1*1)) + (((0) * (a*1*1*1) - (0) * (1*1*1*1)) + ((((1*1)*z*1*1) * (1*a*1*1) - (b*c*1*1) * (1*1*1*1)) + (((1*1*z*1) * (1*1*a*1) - (a*1*c*1) * (1*1*1*1)) + (((0) * (a*1*a*1) - (0) * (1*1*1*1)) + (((1*1*1*(z*1)) * (1*1*1*a) - (a*1*1*d) * (1*1*1*1)) + ((((1*1)*z*1*(z*1)) * (1*a*1*a) - (b*c*1*d) * (1*1*1*1)) + 0))))))) = _
  ring

set_option maxHeartbeats 4000000 in
theorem binaryComm4_14 (z a b c d : ℂ) :
    binaryComm4 z a b c d 1 4 =
      c^2 - b*c*z^2 + 2*b*c*d*z - b*c*d*z^2 + b^2*d^2*z^2 - a*z^2 - a*d*z^2 := by
  simp only [binaryComm4, binaryTransfer4_table, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((1*1*1*1) * (c*1*c*1) - (a*1*1*1) * (z*1*z*1)) + (((0) * (0) - (0) * (0)) + ((((1*1)*z*1*1) * (d*b*c*1) - (b*c*1*1) * ((z*1)*(1*1)*z*1)) + (((1*1*z*1) * (0) - (a*1*c*1) * (0)) + (((0) * (0) - (0) * (0)) + (((1*1*1*(z*1)) * (c*1*d*b) - (a*1*1*d) * (z*1*(z*1)*(1*1))) + ((((1*1)*z*1*(z*1)) * (d*b*d*b) - (b*c*1*d) * ((z*1)*(1*1)*(z*1)*(1*1))) + 0))))))) = _
  ring

/-- Explicit ideal identities on the full-support gauge slice for N=4.
The squared relation is retained before taking its radical. -/
theorem binary4_full_support_identities (z a b c d : ℂ) (hz : z ≠ 0) (ha : a ≠ 0)
    (h12 : c - a*z = 0)
    (h16 : c^2 + b*c*d*z - a*z^2 - a*c*z^2 = 0)
    (h10 : 1 - b*c - b*c*d - a + 3*a*z - a*d - a*c + a^2*z^2 = 0)
    (h14 : c^2 - b*c*z^2 + 2*b*c*d*z - b*c*d*z^2 + b^2*d^2*z^2 - a*z^2 - a*d*z^2 = 0) :
    a = 1 ∧ c = z ∧ b*d = z ∧ d + b*z = 2*z ∧ (d-z)^2 = 0 := by
  have hc : c = a*z := sub_eq_zero.mp h12
  subst c
  have hbd : b*d - 1 - a*(z-1) = 0 := by
    have hprod : a*z^2*(b*d - 1 - a*(z-1)) = 0 := by
      linear_combination h16
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero ha (pow_ne_zero _ hz))
  have hg : a^2 - a*b*z + 2*a*b*d - a*b*d*z + b^2*d^2 - a - a*d = 0 := by
    have hprod : z^2*(a^2 - a*b*z + 2*a*b*d - a*b*d*z + b^2*d^2 - a - a*d) = 0 := by
      linear_combination h14
    exact (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero _ hz)
  have haprod : a*z*(a-1) = 0 := by
    linear_combination hg - h10 - (a*z+a+b*d+1)*hbd
  have ha1 : a = 1 := sub_eq_zero.mp ((mul_eq_zero.mp haprod).resolve_left (mul_ne_zero ha hz))
  subst a
  have hbd' : b*d - z = 0 := by linear_combination hbd
  have hsum : d + b*z - 2*z = 0 := by linear_combination -h10 - z*hbd
  have hd2 : (d-z)^2 = 0 := by linear_combination d*hsum - z*hbd'
  exact ⟨rfl,one_mul z,sub_eq_zero.mp hbd',sub_eq_zero.mp hsum,hd2⟩

theorem binary4_full_support_commutes (z a b c d : ℂ) (hz : z ≠ 0) (ha : a ≠ 0)
    (h : ∀ i k : Fin 7, binaryComm4 z a b c d i k = 0) :
    normalizedBinary4 a b c d = pureFace z 1 1 1 := by
  have h12 := h 1 2
  have h16 := h 1 6
  have h10 := h 1 0
  have h14 := h 1 4
  rw [binaryComm4_12] at h12
  rw [binaryComm4_16] at h16
  rw [binaryComm4_10] at h10
  rw [binaryComm4_14] at h14
  obtain ⟨ha1,hc,hbd,_,hd2⟩ := binary4_full_support_identities z a b c d hz ha h12 h16 h10 h14
  have hd0 : (d-z)*(d-z)=0 := by simpa only [pow_two] using hd2
  have hd : d=z := sub_eq_zero.mp ((mul_eq_zero.mp hd0).elim id id)
  have hb : b=1 := by
    rw [hd] at hbd
    have hprod : z*(b-1)=0 := by linear_combination hbd
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hz)
  funext i
  fin_cases i <;> simp [normalizedBinary4,pureFace,ha1,hb,hc,hd]

end Paper.Transfer
