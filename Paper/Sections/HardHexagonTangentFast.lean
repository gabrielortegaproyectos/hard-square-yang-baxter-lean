import Paper.Sections.HardHexagonTangentCore

namespace Paper.Transfer

open Paper.FaceEquation

/-! Verified integer product rule: both product and additive derivative in a single pass. -/
def hhDualProd : (n : ℕ) → (Fin n → ℤ) → (Fin n → ℤ) → ℤ × ℤ
  | 0, _, _ => (1,0)
  | n+1, f, g =>
    let p := hhDualProd n (fun i => f i.succ) (fun i => g i.succ)
    (f 0*p.1,g 0*p.1+f 0*p.2)

theorem hhDualProd_fst (n : ℕ) (f g : Fin n → ℤ) :
    (hhDualProd n f g).1 = ∏ j, f j := by
  induction n with
  | zero => simp [hhDualProd]
  | succ n ih =>
    rw [hhDualProd, Fin.prod_univ_succ]
    change f 0*(hhDualProd n (fun i => f i.succ) (fun i => g i.succ)).1 = _
    rw [ih]

private theorem hhProd_omit {n : ℕ} (f : Fin n → ℤ) (i : Fin n) :
    (∏ j, if j=i then 1 else f j) = ∏ j ∈ Finset.univ.erase i, f j := by
  classical
  calc
    _ = (∏ j ∈ Finset.univ.erase i, if j=i then 1 else f j) *
        (if i=i then 1 else f i) :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
    _ = _ := by
      rw [if_pos rfl,mul_one]
      apply Finset.prod_congr rfl
      intro j hj
      rw [if_neg (Finset.ne_of_mem_erase hj)]

theorem hhDualProd_snd (n : ℕ) (f g : Fin n → ℤ) :
    (hhDualProd n f g).2 = ∑ i, (∏ j, if j=i then 1 else f j)*g i := by
  induction n with
  | zero => simp [hhDualProd]
  | succ n ih =>
    rw [hhDualProd,Fin.sum_univ_succ]
    change g 0*(hhDualProd n (fun i => f i.succ) (fun i => g i.succ)).1 +
      f 0*(hhDualProd n (fun i => f i.succ) (fun i => g i.succ)).2 = _
    rw [hhDualProd_fst,ih]
    have hz (i : Fin n) : (0 : Fin (n+1)) ≠ i.succ :=
      Ne.symm (Fin.succ_ne_zero i)
    simp only [Fin.prod_univ_succ,Fin.succ_ne_zero,Fin.succ_inj,if_false]
    simp only [hz,if_false,if_true,one_mul]
    rw [Finset.mul_sum,mul_comm (g 0)]
    simp_rw [mul_assoc]

def hhFastRef {n : ℕ} (Q : Types ℤ) (x y : Row n × Bit) : ℤ :=
  if x.2=1-y.2 then
    (hhDualProd (n+1) (hhStripFactor Q x y) (fun _ => 0)).1
  else 0

theorem hhFastRef_eq {n : ℕ} (Q : Types ℤ) (x y : Row n × Bit) :
    hhFastRef Q x y = staggeredTransfer Q x y := by
  simp [hhFastRef,hhDualProd_fst,staggeredTransfer,hhStripFactor]

def hhFastSlope {n : ℕ} (Q H : Types ℤ) (x y : Row n × Bit) : ℤ :=
  if x.2=1-y.2 then
    (hhDualProd (n+1) (hhStripFactor Q x y) (hhStripFactor H x y)).2
  else 0

theorem hhFastSlope_eq {n : ℕ} (Q H : Types ℤ) (x y : Row n × Bit) :
    hhFastSlope Q H x y = hhStripSlope Q H x y := by
  simp [hhFastSlope,hhStripSlope,hhDualProd_snd,hhProd_omit]

def hhFastComm {n M : ℕ} (E : Fin M → Row n × Bit)
    (Q H : Types ℤ) (i k : Fin M) : ℤ :=
  ∑ j : Fin M, (hhFastRef Q (E i) (E j)*hhFastSlope Q H (E j) (E k) -
    hhFastSlope Q H (E i) (E j)*hhFastRef Q (E j) (E k))

theorem hhFastComm_eq {n M : ℕ} (E : Fin M → Row n × Bit)
    (Q H : Types ℤ) (i k : Fin M) :
    hhFastComm E Q H i k = hhCommSlope E Q H i k := by
  simp only [hhFastComm,hhCommSlope,hhFastRef_eq,hhFastSlope_eq]

end Paper.Transfer
