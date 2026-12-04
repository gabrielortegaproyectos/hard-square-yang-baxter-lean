import Paper.Sections.HardHexagonTangentTables
import Paper.Sections.HardHexagonTangentRef6
import Paper.Sections.HardHexagonTangentSlope6
import Paper.Sections.HardHexagonTangentRef8
import Paper.Sections.HardHexagonTangentSlope8
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Paper.Transfer

open Paper.FaceEquation

noncomputable def hhAdditive (Q H : Types ℂ) (t : ℂ) : Types ℂ :=
  fun p j => Q p j + t * H p j

theorem hhStripSlope_actual {n : ℕ} (Q H : Types ℂ) (x y : Row n × Bit) :
    HasDerivAt (fun t => staggeredTransfer (hhAdditive Q H t) x y)
      (hhStripSlope Q H x y) 0 := by
  classical
  by_cases hp : x.2=1-y.2
  · have he (i : Fin (n+1)) (t : ℂ) :
        hhStripFactor (hhAdditive Q H t) x y i =
          hhStripFactor Q x y i + t*hhStripFactor H x y i := by
      unfold hhStripFactor hhAdditive
      cases h : faceIndex (y.1.val i) (y.1.val (i+1)) (x.1.val i) (x.1.val (i+1)) <;>
        simp [binary,h]
    have hf (i : Fin (n+1)) : HasDerivAt
        (fun t : ℂ => hhStripFactor (hhAdditive Q H t) x y i)
        (hhStripFactor H x y i) 0 := by
      simp_rw [he]
      simpa using ((hasDerivAt_id' (0:ℂ)).mul_const (hhStripFactor H x y i)).const_add
        (hhStripFactor Q x y i)
    have hprod := HasDerivAt.fun_finsetProd
      (u:=Finset.univ) (fun i _ => hf i)
    change HasDerivAt (fun t => ∏ i : Fin (n+1), hhStripFactor (hhAdditive Q H t) x y i)
      (∑ i : Fin (n+1), (∏ j ∈ Finset.univ.erase i,
        hhStripFactor (hhAdditive Q H 0) x y j) • hhStripFactor H x y i) 0 at hprod
    have hzero : hhAdditive Q H 0 = Q := by
      funext p j
      simp [hhAdditive]
    simpa only [staggeredTransfer,hhStripSlope,if_pos hp,hhStripFactor,hzero,smul_eq_mul] using hprod
  · simpa [staggeredTransfer,hhStripSlope,hp] using
      (hasDerivAt_const (x:=(0:ℂ)) (c:=(0:ℂ)))

noncomputable def hhTangentResidual {n : ℕ} (xs : Fin 8 → ℂ) (x y : Row n × Bit) : ℂ :=
  deriv (fun t : ℂ =>
    ((staggeredTransfer (n:=n) hhTangentReference *
      staggeredTransfer (hhAdditive hhTangentReference (hhTransverse xs) t) -
      staggeredTransfer (hhAdditive hhTangentReference (hhTransverse xs) t) *
      staggeredTransfer hhTangentReference) : Matrix (Row n × Bit) (Row n × Bit) ℂ) x y) 0

theorem hhCommSlope_actual {n M : ℕ} (E : Fin M ≃ Row n × Bit)
    (xs : Fin 8 → ℂ) (i k : Fin M) :
    hhTangentResidual xs (E i) (E k) =
      hhCommSlope E hhTangentReference (hhTransverse xs) i k := by
  classical
  unfold hhTangentResidual
  apply HasDerivAt.deriv
  simp only [Matrix.sub_apply,Matrix.mul_apply,←Finset.sum_sub_distrib]
  have he : (fun t : ℂ => ∑ j : Row n × Bit, (
      staggeredTransfer hhTangentReference (E i) j *
        staggeredTransfer (hhAdditive hhTangentReference (hhTransverse xs) t) j (E k) -
      staggeredTransfer (hhAdditive hhTangentReference (hhTransverse xs) t) (E i) j *
        staggeredTransfer hhTangentReference j (E k))) =
    (fun t : ℂ => ∑ j : Fin M, (
      staggeredTransfer hhTangentReference (E i) (E j) *
        staggeredTransfer (hhAdditive hhTangentReference (hhTransverse xs) t) (E j) (E k) -
      staggeredTransfer (hhAdditive hhTangentReference (hhTransverse xs) t) (E i) (E j) *
        staggeredTransfer hhTangentReference (E j) (E k))) := by
    funext t
    exact (Equiv.sum_comp E _).symm
  rw [he]
  unfold hhCommSlope
  apply HasDerivAt.fun_sum
  intro j _
  exact ((hhStripSlope_actual hhTangentReference (hhTransverse xs) (E j) (E k)).const_mul
    (staggeredTransfer hhTangentReference (E i) (E j))).sub
    ((hhStripSlope_actual hhTangentReference (hhTransverse xs) (E i) (E j)).mul_const
      (staggeredTransfer hhTangentReference (E j) (E k)))

private theorem hhBinary_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (W : BinaryWeights R) (a b c d : Bit) :
    f (binary W a b c d) = binary (fun j => f (W j)) a b c d := by
  cases h : faceIndex a b c d <;> simp [binary,h]

private theorem hhTransfer_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n : ℕ} (Q : Types R) (x y : Row n × Bit) :
    f (staggeredTransfer Q x y) = staggeredTransfer (fun p j => f (Q p j)) x y := by
  by_cases hp : x.2=1-y.2 <;> simp [staggeredTransfer,hp,map_prod,hhBinary_map]

private theorem hhStripSlope_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n : ℕ} (Q H : Types R) (x y : Row n × Bit) :
    f (hhStripSlope Q H x y) = hhStripSlope (fun p j => f (Q p j)) (fun p j => f (H p j)) x y := by
  by_cases hp : x.2=1-y.2 <;>
    simp [hhStripSlope,hp,map_sum,map_prod,hhStripFactor,hhBinary_map]

private theorem hhCommSlope_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n M : ℕ} (E : Fin M → Row n × Bit) (Q H : Types R) (i k : Fin M) :
    f (hhCommSlope E Q H i k) =
      hhCommSlope E (fun p j => f (Q p j)) (fun p j => f (H p j)) i k := by
  simp only [hhCommSlope,map_sum,map_sub,map_mul,hhTransfer_map,hhStripSlope_map]

private theorem hhRef_cast :
    (fun p j => ((hhTangentReference (R:=ℤ) p j : ℤ) : ℂ)) = hhTangentReference := by
  funext p j
  fin_cases j <;> norm_num [hhTangentReference]

private theorem hhBasis_cast (c : Fin 8) :
    (fun p j => ((hhBasis (R:=ℤ) c p j : ℤ) : ℂ)) = hhBasis c := by
  funext p j
  fin_cases p <;> fin_cases j <;> simp [hhBasis,hhTransverse,apply_ite]

private theorem hhBinary_linear (xs : Fin 8 → ℂ) (p a b c d : Bit) :
    binary (hhTransverse xs p) a b c d =
      ∑ j : Fin 8, binary (hhBasis j p) a b c d * xs j := by
  fin_cases p <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [hhTransverse,hhBasis,binary,faceIndex]

private theorem hhStripSlope_linear {n : ℕ} (Q : Types ℂ)
    (xs : Fin 8 → ℂ) (x y : Row n × Bit) :
    hhStripSlope Q (hhTransverse xs) x y =
      ∑ c : Fin 8, hhStripSlope Q (hhBasis c) x y * xs c := by
  classical
  by_cases hp : x.2=1-y.2
  · simp only [hhStripSlope,if_pos hp,hhStripFactor,hhBinary_linear]
    simp_rw [Finset.mul_sum,←mul_assoc]
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  · simp [hhStripSlope,hp]

theorem hhCommSlope_linear {n M : ℕ} (E : Fin M → Row n × Bit) (xs : Fin 8 → ℂ)
    (i k : Fin M) :
    hhCommSlope E hhTangentReference (hhTransverse xs) i k =
      ∑ c : Fin 8, (hhCommSlope (R:=ℤ) E (hhTangentReference (R:=ℤ)) (hhBasis c) i k : ℂ) * xs c := by
  classical
  have hcast (c : Fin 8) : (hhCommSlope (R:=ℤ) E (hhTangentReference (R:=ℤ)) (hhBasis c) i k : ℂ) =
      hhCommSlope E hhTangentReference (hhBasis c) i k := by
    have he := hhCommSlope_map (Int.castRingHom ℂ) E (hhTangentReference (R:=ℤ)) (hhBasis c) i k
    change ((hhCommSlope (R:=ℤ) E hhTangentReference (hhBasis c) i k : ℤ) : ℂ) =
      hhCommSlope E (fun p j => ((hhTangentReference (R:=ℤ) p j : ℤ) : ℂ))
        (fun p j => ((hhBasis (R:=ℤ) c p j : ℤ) : ℂ)) i k at he
    simpa only [hhRef_cast,hhBasis_cast] using he
  simp_rw [hcast]
  unfold hhCommSlope
  simp only [hhStripSlope_linear,Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Reads one integer row certificate as a complex linear equation. The eight
entries of the row are obtained by unfolding the vector literal, and the
finite sum is expanded with the indices written out. -/
private theorem hhRow_zero {v : Fin 8 → ℤ} {a0 a1 a2 a3 a4 a5 a6 a7 : ℤ} (xs : Fin 8 → ℂ)
    (hv : ∀ c : Fin 8, v c = (![a0,a1,a2,a3,a4,a5,a6,a7] : Fin 8 → ℤ) c)
    (h : (∑ c : Fin 8, (v c : ℂ) * xs c) = 0) :
    (a0 : ℂ)*xs 0 + (a1 : ℂ)*xs 1 + (a2 : ℂ)*xs 2 + (a3 : ℂ)*xs 3 +
      (a4 : ℂ)*xs 4 + (a5 : ℂ)*xs 5 + (a6 : ℂ)*xs 6 + (a7 : ℂ)*xs 7 = 0 := by
  have h0 : v 0 = a0 := hv 0
  have h1 : v 1 = a1 := hv 1
  have h2 : v 2 = a2 := hv 2
  have h3 : v 3 = a3 := hv 3
  have h4 : v 4 = a4 := hv 4
  have h5 : v 5 = a5 := hv 5
  have h6 : v 6 = a6 := hv 6
  have h7 : v 7 = a7 := hv 7
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at h
  change (v 0 : ℂ)*xs 0 + ((v 1 : ℂ)*xs 1 + ((v 2 : ℂ)*xs 2 + ((v 3 : ℂ)*xs 3 +
    ((v 4 : ℂ)*xs 4 + ((v 5 : ℂ)*xs 5 + ((v 6 : ℂ)*xs 6 + ((v 7 : ℂ)*xs 7 + 0))))))) = 0 at h
  rw [h0,h1,h2,h3,h4,h5,h6,h7] at h
  linear_combination h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem hhTangent6_row0 : ∀ c : Fin 8,
    hhCommSlope (R:=ℤ) indexedRow6 (hhTangentReference (R:=ℤ)) (hhBasis c) 0 0 =
      (![66,0,(-33),0,66,0,(-33),0] : Fin 8 → ℤ) c := by
  intro c
  rw [←hhFastComm_eq]
  revert c
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem hhTangent6_row1 : ∀ c : Fin 8,
    hhCommSlope (R:=ℤ) indexedRow6 (hhTangentReference (R:=ℤ)) (hhBasis c) 0 1 =
      (![32,0,5,22,32,20,(-16),0] : Fin 8 → ℤ) c := by
  intro c
  rw [←hhFastComm_eq]
  revert c
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem hhTangent6_row2 : ∀ c : Fin 8,
    hhCommSlope (R:=ℤ) indexedRow6 (hhTangentReference (R:=ℤ)) (hhBasis c) 0 2 =
      (![32,20,(-16),0,32,0,5,22] : Fin 8 → ℤ) c := by
  intro c
  rw [←hhFastComm_eq]
  revert c
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem hhTangent6_row3 : ∀ c : Fin 8,
    hhCommSlope (R:=ℤ) indexedRow6 (hhTangentReference (R:=ℤ)) (hhBasis c) 0 4 =
      (![8,0,16,32,8,8,(-4),0] : Fin 8 → ℤ) c := by
  intro c
  rw [←hhFastComm_eq]
  revert c
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem hhTangent6_row4 : ∀ c : Fin 8,
    hhCommSlope (R:=ℤ) indexedRow6 (hhTangentReference (R:=ℤ)) (hhBasis c) 0 6 =
      (![24,24,6,12,24,24,6,12] : Fin 8 → ℤ) c := by
  intro c
  rw [←hhFastComm_eq]
  revert c
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem hhTangent6_row5 : ∀ c : Fin 8,
    hhCommSlope (R:=ℤ) indexedRow6 (hhTangentReference (R:=ℤ)) (hhBasis c) 1 0 =
      (![(-5),0,(-8),(-11),16,(-10),(-8),0] : Fin 8 → ℤ) c := by
  intro c
  rw [←hhFastComm_eq]
  revert c
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem hhTangent6_row6 : ∀ c : Fin 8,
    hhCommSlope (R:=ℤ) indexedRow6 (hhTangentReference (R:=ℤ)) (hhBasis c) 1 2 =
      (![(-6),0,(-2),(-6),4,0,3,6] : Fin 8 → ℤ) c := by
  intro c
  rw [←hhFastComm_eq]
  revert c
  decide

theorem hhTangent6_necessary (xs : Fin 8 → ℂ)
    (h : ∀ i k : Fin 36, hhTangentResidual xs (indexedRow6 i) (indexedRow6 k) = 0) :
    xs = fun c => (hhKernelVector : Fin 8 → ℂ) c * xs 7 := by
  have hr0 : (66 : ℂ)*xs 0 + (-33 : ℂ)*xs 2 + (66 : ℂ)*xs 4 + (-33 : ℂ)*xs 6 = 0 := by
    have he := h 0 0
    change hhTangentResidual xs (indexedRowEquiv6 0) (indexedRowEquiv6 0) = 0 at he
    rw [hhCommSlope_actual,hhCommSlope_linear] at he
    change (∑ c : Fin 8, (hhCommSlope (R:=ℤ) indexedRow6 (hhTangentReference (R:=ℤ)) (hhBasis c) 0 0 : ℂ) * xs c) = 0 at he
    have hz := hhRow_zero xs hhTangent6_row0 he
    push_cast at hz
    linear_combination hz
  have hr1 : (32 : ℂ)*xs 0 + (5 : ℂ)*xs 2 + (22 : ℂ)*xs 3 + (32 : ℂ)*xs 4 + (20 : ℂ)*xs 5 + (-16 : ℂ)*xs 6 = 0 := by
    have he := h 0 1
    change hhTangentResidual xs (indexedRowEquiv6 0) (indexedRowEquiv6 1) = 0 at he
    rw [hhCommSlope_actual,hhCommSlope_linear] at he
    change (∑ c : Fin 8, (hhCommSlope (R:=ℤ) indexedRow6 (hhTangentReference (R:=ℤ)) (hhBasis c) 0 1 : ℂ) * xs c) = 0 at he
    have hz := hhRow_zero xs hhTangent6_row1 he
    push_cast at hz
    linear_combination hz
  have hr2 : (32 : ℂ)*xs 0 + (20 : ℂ)*xs 1 + (-16 : ℂ)*xs 2 + (32 : ℂ)*xs 4 + (5 : ℂ)*xs 6 + (22 : ℂ)*xs 7 = 0 := by
    have he := h 0 2
    change hhTangentResidual xs (indexedRowEquiv6 0) (indexedRowEquiv6 2) = 0 at he
    rw [hhCommSlope_actual,hhCommSlope_linear] at he
    change (∑ c : Fin 8, (hhCommSlope (R:=ℤ) indexedRow6 (hhTangentReference (R:=ℤ)) (hhBasis c) 0 2 : ℂ) * xs c) = 0 at he
    have hz := hhRow_zero xs hhTangent6_row2 he
    push_cast at hz
    linear_combination hz
  have hr3 : (8 : ℂ)*xs 0 + (16 : ℂ)*xs 2 + (32 : ℂ)*xs 3 + (8 : ℂ)*xs 4 + (8 : ℂ)*xs 5 + (-4 : ℂ)*xs 6 = 0 := by
    have he := h 0 4
    change hhTangentResidual xs (indexedRowEquiv6 0) (indexedRowEquiv6 4) = 0 at he
    rw [hhCommSlope_actual,hhCommSlope_linear] at he
    change (∑ c : Fin 8, (hhCommSlope (R:=ℤ) indexedRow6 (hhTangentReference (R:=ℤ)) (hhBasis c) 0 4 : ℂ) * xs c) = 0 at he
    have hz := hhRow_zero xs hhTangent6_row3 he
    push_cast at hz
    linear_combination hz
  have hr4 : (24 : ℂ)*xs 0 + (24 : ℂ)*xs 1 + (6 : ℂ)*xs 2 + (12 : ℂ)*xs 3 + (24 : ℂ)*xs 4 + (24 : ℂ)*xs 5 + (6 : ℂ)*xs 6 + (12 : ℂ)*xs 7 = 0 := by
    have he := h 0 6
    change hhTangentResidual xs (indexedRowEquiv6 0) (indexedRowEquiv6 6) = 0 at he
    rw [hhCommSlope_actual,hhCommSlope_linear] at he
    change (∑ c : Fin 8, (hhCommSlope (R:=ℤ) indexedRow6 (hhTangentReference (R:=ℤ)) (hhBasis c) 0 6 : ℂ) * xs c) = 0 at he
    have hz := hhRow_zero xs hhTangent6_row4 he
    push_cast at hz
    linear_combination hz
  have hr5 : (-5 : ℂ)*xs 0 + (-8 : ℂ)*xs 2 + (-11 : ℂ)*xs 3 + (16 : ℂ)*xs 4 + (-10 : ℂ)*xs 5 + (-8 : ℂ)*xs 6 = 0 := by
    have he := h 1 0
    change hhTangentResidual xs (indexedRowEquiv6 1) (indexedRowEquiv6 0) = 0 at he
    rw [hhCommSlope_actual,hhCommSlope_linear] at he
    change (∑ c : Fin 8, (hhCommSlope (R:=ℤ) indexedRow6 (hhTangentReference (R:=ℤ)) (hhBasis c) 1 0 : ℂ) * xs c) = 0 at he
    have hz := hhRow_zero xs hhTangent6_row5 he
    push_cast at hz
    linear_combination hz
  have hr6 : (-6 : ℂ)*xs 0 + (-2 : ℂ)*xs 2 + (-6 : ℂ)*xs 3 + (4 : ℂ)*xs 4 + (3 : ℂ)*xs 6 + (6 : ℂ)*xs 7 = 0 := by
    have he := h 1 2
    change hhTangentResidual xs (indexedRowEquiv6 1) (indexedRowEquiv6 2) = 0 at he
    rw [hhCommSlope_actual,hhCommSlope_linear] at he
    change (∑ c : Fin 8, (hhCommSlope (R:=ℤ) indexedRow6 (hhTangentReference (R:=ℤ)) (hhBasis c) 1 2 : ℂ) * xs c) = 0 at he
    have hz := hhRow_zero xs hhTangent6_row6 he
    push_cast at hz
    linear_combination hz
  have hx0 : xs 0 = (-1 : ℂ)*xs 7 := by
    linear_combination ((4996 : ℂ)/(-29232 : ℂ))*hr0 + ((-9150 : ℂ)/(-29232 : ℂ))*hr1 + ((-6090 : ℂ)/(-29232 : ℂ))*hr2 + ((5040 : ℂ)/(-29232 : ℂ))*hr3 + ((5075 : ℂ)/(-29232 : ℂ))*hr4 + ((-2088 : ℂ)/(-29232 : ℂ))*hr5 + ((7308 : ℂ)/(-29232 : ℂ))*hr6
  have hx1 : xs 1 = (1 : ℂ)*xs 7 := by
    linear_combination ((-1516 : ℂ)/(-15312 : ℂ))*hr0 + ((3234 : ℂ)/(-15312 : ℂ))*hr1 + ((1914 : ℂ)/(-15312 : ℂ))*hr2 + ((-1386 : ℂ)/(-15312 : ℂ))*hr3 + ((-2233 : ℂ)/(-15312 : ℂ))*hr4
  have hx2 : xs 2 = (-2 : ℂ)*xs 7 := by
    linear_combination ((62380 : ℂ)/(-160776 : ℂ))*hr0 + ((-108306 : ℂ)/(-160776 : ℂ))*hr1 + ((-66990 : ℂ)/(-160776 : ℂ))*hr2 + ((55440 : ℂ)/(-160776 : ℂ))*hr3 + ((55825 : ℂ)/(-160776 : ℂ))*hr4 + ((-38280 : ℂ)/(-160776 : ℂ))*hr5 + ((80388 : ℂ)/(-160776 : ℂ))*hr6
  have hx3 : xs 3 = (1 : ℂ)*xs 7 := by
    linear_combination ((-63388 : ℂ)/(-321552 : ℂ))*hr0 + ((113850 : ℂ)/(-321552 : ℂ))*hr1 + ((66990 : ℂ)/(-321552 : ℂ))*hr2 + ((-69300 : ℂ)/(-321552 : ℂ))*hr3 + ((-55825 : ℂ)/(-321552 : ℂ))*hr4 + ((38280 : ℂ)/(-321552 : ℂ))*hr5 + ((-80388 : ℂ)/(-321552 : ℂ))*hr6
  have hx4 : xs 4 = (-1 : ℂ)*xs 7 := by
    linear_combination ((10712 : ℂ)/(-160776 : ℂ))*hr0 + ((-19998 : ℂ)/(-160776 : ℂ))*hr1 + ((-13398 : ℂ)/(-160776 : ℂ))*hr2 + ((6930 : ℂ)/(-160776 : ℂ))*hr3 + ((11165 : ℂ)/(-160776 : ℂ))*hr4 + ((-7656 : ℂ)/(-160776 : ℂ))*hr5
  have hx5 : xs 5 = (1 : ℂ)*xs 7 := by
    linear_combination ((-1844 : ℂ)/(-11088 : ℂ))*hr0 + ((2970 : ℂ)/(-11088 : ℂ))*hr1 + ((2310 : ℂ)/(-11088 : ℂ))*hr2 + ((-1386 : ℂ)/(-11088 : ℂ))*hr3 + ((-1925 : ℂ)/(-11088 : ℂ))*hr4 + ((1320 : ℂ)/(-11088 : ℂ))*hr5 + ((-2772 : ℂ)/(-11088 : ℂ))*hr6
  have hx6 : xs 6 = (-2 : ℂ)*xs 7 := by
    linear_combination ((1348 : ℂ)/(-11484 : ℂ))*hr0 + ((-2310 : ℂ)/(-11484 : ℂ))*hr1 + ((-1914 : ℂ)/(-11484 : ℂ))*hr2 + ((990 : ℂ)/(-11484 : ℂ))*hr3 + ((1595 : ℂ)/(-11484 : ℂ))*hr4
  funext c
  fin_cases c <;> simp [hhKernelVector,hx0,hx1,hx2,hx3,hx4,hx5,hx6]

theorem hhTangent6_integer_kernel : ∀ i k : Fin 36,
    hhCommSlope (R:=ℤ) indexedRow6 (hhTangentReference (R:=ℤ))
      (hhTransverse hhKernelVector) i k = 0 := by
  intro i k
  unfold hhCommSlope
  rw [Finset.sum_sub_distrib,
    ← hhDot_ofFn (fun j : Fin 36 => staggeredTransfer (hhTangentReference (R:=ℤ)) (indexedRow6 i) (indexedRow6 j))
      (fun j : Fin 36 => hhStripSlope (hhTangentReference (R:=ℤ)) (hhTransverse hhKernelVector) (indexedRow6 j) (indexedRow6 k)),
    ← hhDot_ofFn (fun j : Fin 36 => hhStripSlope (hhTangentReference (R:=ℤ)) (hhTransverse hhKernelVector) (indexedRow6 i) (indexedRow6 j))
      (fun j : Fin 36 => staggeredTransfer (hhTangentReference (R:=ℤ)) (indexedRow6 j) (indexedRow6 k)),
    hhRefRow6_actual,hhSlopeCol6_actual,hhSlopeRow6_actual,hhRefCol6_actual]
  exact hhTableKernel6 i k

theorem hhTangent6_kernel (i k : Fin 36) :
    hhTangentResidual hhKernelVector (indexedRow6 i) (indexedRow6 k) = 0 := by
  have he := hhTangent6_integer_kernel i k
  have hm := hhCommSlope_map (Int.castRingHom ℂ) indexedRow6
    (hhTangentReference (R:=ℤ)) (hhTransverse hhKernelVector) i k
  have hv : (fun p j => ((hhTransverse (hhKernelVector (R:=ℤ)) p j : ℤ) : ℂ)) =
      hhTransverse (hhKernelVector (R:=ℂ)) := by
    funext p j
    fin_cases p <;> fin_cases j <;> simp [hhTransverse,hhKernelVector]
  change ((hhCommSlope (R:=ℤ) _ hhTangentReference (hhTransverse hhKernelVector) i k : ℤ) : ℂ) =
    hhCommSlope _ (fun p j => ((hhTangentReference (R:=ℤ) p j : ℤ) : ℂ))
      (fun p j => ((hhTransverse (hhKernelVector (R:=ℤ)) p j : ℤ) : ℂ)) i k at hm
  rw [hhRef_cast,hv,he,Int.cast_zero] at hm
  change hhTangentResidual hhKernelVector (indexedRowEquiv6 i) (indexedRowEquiv6 k) = 0
  rw [hhCommSlope_actual]
  exact hm.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem hhTangent8_row0 : ∀ c : Fin 8,
    hhCommSlope (R:=ℤ) indexedRow8 (hhTangentReference (R:=ℤ)) (hhBasis c) 0 0 =
      (![344,0,(-172),0,344,0,(-172),0] : Fin 8 → ℤ) c := by
  intro c
  rw [←hhFastComm_eq]
  revert c
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem hhTangent8_row1 : ∀ c : Fin 8,
    hhCommSlope (R:=ℤ) indexedRow8 (hhTangentReference (R:=ℤ)) (hhBasis c) 0 1 =
      (![188,0,(-9),86,188,84,(-94),0] : Fin 8 → ℤ) c := by
  intro c
  rw [←hhFastComm_eq]
  revert c
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem hhTangent8_row2 : ∀ c : Fin 8,
    hhCommSlope (R:=ℤ) indexedRow8 (hhTangentReference (R:=ℤ)) (hhBasis c) 0 2 =
      (![188,84,(-94),0,188,0,(-9),86] : Fin 8 → ℤ) c := by
  intro c
  rw [←hhFastComm_eq]
  revert c
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem hhTangent8_row3 : ∀ c : Fin 8,
    hhCommSlope (R:=ℤ) indexedRow8 (hhTangentReference (R:=ℤ)) (hhBasis c) 0 4 =
      (![64,0,52,128,64,40,(-32),0] : Fin 8 → ℤ) c := by
  intro c
  rw [←hhFastComm_eq]
  revert c
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem hhTangent8_row4 : ∀ c : Fin 8,
    hhCommSlope (R:=ℤ) indexedRow8 (hhTangentReference (R:=ℤ)) (hhBasis c) 0 6 =
      (![144,88,(-6),44,112,72,10,60] : Fin 8 → ℤ) c := by
  intro c
  rw [←hhFastComm_eq]
  revert c
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem hhTangent8_row5 : ∀ c : Fin 8,
    hhCommSlope (R:=ℤ) indexedRow8 (hhTangentReference (R:=ℤ)) (hhBasis c) 0 7 =
      (![64,40,(-32),0,64,0,52,128] : Fin 8 → ℤ) c := by
  intro c
  rw [←hhFastComm_eq]
  revert c
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem hhTangent8_row6 : ∀ c : Fin 8,
    hhCommSlope (R:=ℤ) indexedRow8 (hhTangentReference (R:=ℤ)) (hhBasis c) 1 0 =
      (![9,0,(-47),(-43),94,(-42),(-47),0] : Fin 8 → ℤ) c := by
  intro c
  rw [←hhFastComm_eq]
  revert c
  decide

theorem hhTangent8_necessary (xs : Fin 8 → ℂ)
    (h : ∀ i k : Fin 94, hhTangentResidual xs (indexedRow8 i) (indexedRow8 k) = 0) :
    xs = fun c => (hhKernelVector : Fin 8 → ℂ) c * xs 7 := by
  have hr0 : (344 : ℂ)*xs 0 + (-172 : ℂ)*xs 2 + (344 : ℂ)*xs 4 + (-172 : ℂ)*xs 6 = 0 := by
    have he := h 0 0
    change hhTangentResidual xs (indexedRowEquiv8 0) (indexedRowEquiv8 0) = 0 at he
    rw [hhCommSlope_actual,hhCommSlope_linear] at he
    change (∑ c : Fin 8, (hhCommSlope (R:=ℤ) indexedRow8 (hhTangentReference (R:=ℤ)) (hhBasis c) 0 0 : ℂ) * xs c) = 0 at he
    have hz := hhRow_zero xs hhTangent8_row0 he
    push_cast at hz
    linear_combination hz
  have hr1 : (188 : ℂ)*xs 0 + (-9 : ℂ)*xs 2 + (86 : ℂ)*xs 3 + (188 : ℂ)*xs 4 + (84 : ℂ)*xs 5 + (-94 : ℂ)*xs 6 = 0 := by
    have he := h 0 1
    change hhTangentResidual xs (indexedRowEquiv8 0) (indexedRowEquiv8 1) = 0 at he
    rw [hhCommSlope_actual,hhCommSlope_linear] at he
    change (∑ c : Fin 8, (hhCommSlope (R:=ℤ) indexedRow8 (hhTangentReference (R:=ℤ)) (hhBasis c) 0 1 : ℂ) * xs c) = 0 at he
    have hz := hhRow_zero xs hhTangent8_row1 he
    push_cast at hz
    linear_combination hz
  have hr2 : (188 : ℂ)*xs 0 + (84 : ℂ)*xs 1 + (-94 : ℂ)*xs 2 + (188 : ℂ)*xs 4 + (-9 : ℂ)*xs 6 + (86 : ℂ)*xs 7 = 0 := by
    have he := h 0 2
    change hhTangentResidual xs (indexedRowEquiv8 0) (indexedRowEquiv8 2) = 0 at he
    rw [hhCommSlope_actual,hhCommSlope_linear] at he
    change (∑ c : Fin 8, (hhCommSlope (R:=ℤ) indexedRow8 (hhTangentReference (R:=ℤ)) (hhBasis c) 0 2 : ℂ) * xs c) = 0 at he
    have hz := hhRow_zero xs hhTangent8_row2 he
    push_cast at hz
    linear_combination hz
  have hr3 : (64 : ℂ)*xs 0 + (52 : ℂ)*xs 2 + (128 : ℂ)*xs 3 + (64 : ℂ)*xs 4 + (40 : ℂ)*xs 5 + (-32 : ℂ)*xs 6 = 0 := by
    have he := h 0 4
    change hhTangentResidual xs (indexedRowEquiv8 0) (indexedRowEquiv8 4) = 0 at he
    rw [hhCommSlope_actual,hhCommSlope_linear] at he
    change (∑ c : Fin 8, (hhCommSlope (R:=ℤ) indexedRow8 (hhTangentReference (R:=ℤ)) (hhBasis c) 0 4 : ℂ) * xs c) = 0 at he
    have hz := hhRow_zero xs hhTangent8_row3 he
    push_cast at hz
    linear_combination hz
  have hr4 : (144 : ℂ)*xs 0 + (88 : ℂ)*xs 1 + (-6 : ℂ)*xs 2 + (44 : ℂ)*xs 3 + (112 : ℂ)*xs 4 + (72 : ℂ)*xs 5 + (10 : ℂ)*xs 6 + (60 : ℂ)*xs 7 = 0 := by
    have he := h 0 6
    change hhTangentResidual xs (indexedRowEquiv8 0) (indexedRowEquiv8 6) = 0 at he
    rw [hhCommSlope_actual,hhCommSlope_linear] at he
    change (∑ c : Fin 8, (hhCommSlope (R:=ℤ) indexedRow8 (hhTangentReference (R:=ℤ)) (hhBasis c) 0 6 : ℂ) * xs c) = 0 at he
    have hz := hhRow_zero xs hhTangent8_row4 he
    push_cast at hz
    linear_combination hz
  have hr5 : (64 : ℂ)*xs 0 + (40 : ℂ)*xs 1 + (-32 : ℂ)*xs 2 + (64 : ℂ)*xs 4 + (52 : ℂ)*xs 6 + (128 : ℂ)*xs 7 = 0 := by
    have he := h 0 7
    change hhTangentResidual xs (indexedRowEquiv8 0) (indexedRowEquiv8 7) = 0 at he
    rw [hhCommSlope_actual,hhCommSlope_linear] at he
    change (∑ c : Fin 8, (hhCommSlope (R:=ℤ) indexedRow8 (hhTangentReference (R:=ℤ)) (hhBasis c) 0 7 : ℂ) * xs c) = 0 at he
    have hz := hhRow_zero xs hhTangent8_row5 he
    push_cast at hz
    linear_combination hz
  have hr6 : (9 : ℂ)*xs 0 + (-47 : ℂ)*xs 2 + (-43 : ℂ)*xs 3 + (94 : ℂ)*xs 4 + (-42 : ℂ)*xs 5 + (-47 : ℂ)*xs 6 = 0 := by
    have he := h 1 0
    change hhTangentResidual xs (indexedRowEquiv8 1) (indexedRowEquiv8 0) = 0 at he
    rw [hhCommSlope_actual,hhCommSlope_linear] at he
    change (∑ c : Fin 8, (hhCommSlope (R:=ℤ) indexedRow8 (hhTangentReference (R:=ℤ)) (hhBasis c) 1 0 : ℂ) * xs c) = 0 at he
    have hz := hhRow_zero xs hhTangent8_row6 he
    push_cast at hz
    linear_combination hz
  have hx0 : xs 0 = (-1 : ℂ)*xs 7 := by
    linear_combination ((-1131048 : ℂ)/(-26725360 : ℂ))*hr0 + ((1546022 : ℂ)/(-26725360 : ℂ))*hr1 + ((2171070 : ℂ)/(-26725360 : ℂ))*hr2 + ((-570180 : ℂ)/(-26725360 : ℂ))*hr3 + ((-1670335 : ℂ)/(-26725360 : ℂ))*hr4 + ((-884510 : ℂ)/(-26725360 : ℂ))*hr5 + ((-314416 : ℂ)/(-26725360 : ℂ))*hr6
  have hx1 : xs 1 = (1 : ℂ)*xs 7 := by
    linear_combination ((-1294 : ℂ)/(157208 : ℂ))*hr0 + ((3612 : ℂ)/(157208 : ℂ))*hr2 + ((-3655 : ℂ)/(157208 : ℂ))*hr5
  have hx2 : xs 2 = (-2 : ℂ)*xs 7 := by
    linear_combination ((959216 : ℂ)/(13362680 : ℂ))*hr0 + ((-1388814 : ℂ)/(13362680 : ℂ))*hr1 + ((-2171070 : ℂ)/(13362680 : ℂ))*hr2 + ((570180 : ℂ)/(13362680 : ℂ))*hr3 + ((1670335 : ℂ)/(13362680 : ℂ))*hr4 + ((884510 : ℂ)/(13362680 : ℂ))*hr5 + ((628832 : ℂ)/(13362680 : ℂ))*hr6
  have hx3 : xs 3 = (1 : ℂ)*xs 7 := by
    linear_combination ((-936436 : ℂ)/(26725360 : ℂ))*hr0 + ((1242614 : ℂ)/(26725360 : ℂ))*hr1 + ((2171070 : ℂ)/(26725360 : ℂ))*hr2 + ((-263160 : ℂ)/(26725360 : ℂ))*hr3 + ((-1670335 : ℂ)/(26725360 : ℂ))*hr4 + ((-884510 : ℂ)/(26725360 : ℂ))*hr5 + ((-628832 : ℂ)/(26725360 : ℂ))*hr6
  have hx4 : xs 4 = (-1 : ℂ)*xs 7 := by
    linear_combination ((35681 : ℂ)/(-13362680 : ℂ))*hr0 + ((-78604 : ℂ)/(-13362680 : ℂ))*hr1 + ((73100 : ℂ)/(-13362680 : ℂ))*hr2 + ((-153510 : ℂ)/(-13362680 : ℂ))*hr5 + ((-157208 : ℂ)/(-13362680 : ℂ))*hr6
  have hx5 : xs 5 = (1 : ℂ)*xs 7 := by
    linear_combination ((-1156416 : ℂ)/(26725360 : ℂ))*hr0 + ((1856654 : ℂ)/(26725360 : ℂ))*hr1 + ((2171070 : ℂ)/(26725360 : ℂ))*hr2 + ((-884510 : ℂ)/(26725360 : ℂ))*hr3 + ((-1670335 : ℂ)/(26725360 : ℂ))*hr4 + ((-884510 : ℂ)/(26725360 : ℂ))*hr5 + ((-628832 : ℂ)/(26725360 : ℂ))*hr6
  have hx6 : xs 6 = (-2 : ℂ)*xs 7 := by
    linear_combination ((67 : ℂ)/(39302 : ℂ))*hr0 + ((-430 : ℂ)/(39302 : ℂ))*hr2 + ((903 : ℂ)/(39302 : ℂ))*hr5
  funext c
  fin_cases c <;> simp [hhKernelVector,hx0,hx1,hx2,hx3,hx4,hx5,hx6]

theorem hhTangent8_integer_kernel : ∀ i k : Fin 94,
    hhCommSlope (R:=ℤ) indexedRow8 (hhTangentReference (R:=ℤ))
      (hhTransverse hhKernelVector) i k = 0 := by
  intro i k
  unfold hhCommSlope
  rw [Finset.sum_sub_distrib,
    ← hhDot_ofFn (fun j : Fin 94 => staggeredTransfer (hhTangentReference (R:=ℤ)) (indexedRow8 i) (indexedRow8 j))
      (fun j : Fin 94 => hhStripSlope (hhTangentReference (R:=ℤ)) (hhTransverse hhKernelVector) (indexedRow8 j) (indexedRow8 k)),
    ← hhDot_ofFn (fun j : Fin 94 => hhStripSlope (hhTangentReference (R:=ℤ)) (hhTransverse hhKernelVector) (indexedRow8 i) (indexedRow8 j))
      (fun j : Fin 94 => staggeredTransfer (hhTangentReference (R:=ℤ)) (indexedRow8 j) (indexedRow8 k)),
    hhRefRow8_actual,hhSlopeCol8_actual,hhSlopeRow8_actual,hhRefCol8_actual]
  exact hhTableKernel8 i k

theorem hhTangent8_kernel (i k : Fin 94) :
    hhTangentResidual hhKernelVector (indexedRow8 i) (indexedRow8 k) = 0 := by
  have he := hhTangent8_integer_kernel i k
  have hm := hhCommSlope_map (Int.castRingHom ℂ) indexedRow8
    (hhTangentReference (R:=ℤ)) (hhTransverse hhKernelVector) i k
  have hv : (fun p j => ((hhTransverse (hhKernelVector (R:=ℤ)) p j : ℤ) : ℂ)) =
      hhTransverse (hhKernelVector (R:=ℂ)) := by
    funext p j
    fin_cases p <;> fin_cases j <;> simp [hhTransverse,hhKernelVector]
  change ((hhCommSlope (R:=ℤ) _ hhTangentReference (hhTransverse hhKernelVector) i k : ℤ) : ℂ) =
    hhCommSlope _ (fun p j => ((hhTangentReference (R:=ℤ) p j : ℤ) : ℂ))
      (fun p j => ((hhTransverse (hhKernelVector (R:=ℤ)) p j : ℤ) : ℂ)) i k at hm
  rw [hhRef_cast,hv,he,Int.cast_zero] at hm
  change hhTangentResidual hhKernelVector (indexedRowEquiv8 i) (indexedRowEquiv8 k) = 0
  rw [hhCommSlope_actual]
  exact hm.symm

end Paper.Transfer
