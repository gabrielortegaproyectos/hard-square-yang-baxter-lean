import Paper.Sections.HardHexagonTangent
import Paper.Sections.TransferGaugeRigidity

namespace Paper.Transfer

open Paper.FaceEquation

/-- Infinitesimal two-type scale and corner gauges at the hard-hexagon
reference. In particular, no multiplicative gauge changes the zero weight. -/
def hhGaugeDirection (s B C : Bit → ℂ) : Types ℂ :=
  fun t => ![s t,s t-C (1-t),s t+C t,s t+B t,
    s t+B t+C t,2*(s t-B (1-t)),0]

private def hhCharacter (s B C : Bit → ℂ) (t a b c d : Bit) : ℂ :=
  s t + B t * (b.val : ℂ) - B (1-t) * (a.val : ℂ) +
    C t * (c.val : ℂ) - C (1-t) * (d.val : ℂ)

private theorem hhGauge_local (s B C : Bit → ℂ) (t a b c d : Bit) :
    binary (hhGaugeDirection s B C t) a b c d =
      binary (hhTangentReference (R:=ℂ) t) a b c d *
        hhCharacter s B C t a b c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [hhGaugeDirection,hhCharacter,hhTangentReference,binary,faceIndex]

private theorem hhFlip (t : Bit) : 1-(1-t)=t := by
  fin_cases t <;> decide

/-- The infinitesimal corner characters cancel on the cyclic strip. -/
private theorem hhCharacter_sum {n : ℕ}
    (hflip : ∀ (t : Bit) (i : Fin (n+1)), stripType t (i+1) = 1-stripType t i)
    (s B C : Bit → ℂ) (x y : Row n × Bit) :
    (∑ i : Fin (n+1), hhCharacter s B C (stripType y.2 i)
      (y.1.val i) (y.1.val (i+1)) (x.1.val i) (x.1.val (i+1))) =
      ∑ i : Fin (n+1), s (stripType y.2 i) := by
  have hshift (F : Fin (n+1) → ℂ) :
      (∑ i : Fin (n+1), F (i+1)) = ∑ i : Fin (n+1), F i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (n+1))) F
  have ht : (∑ i : Fin (n+1), B (stripType y.2 i) * ((y.1.val (i+1)).val : ℂ)) =
      ∑ i : Fin (n+1), B (1-stripType y.2 i) * ((y.1.val i).val : ℂ) := by
    calc
      _ = ∑ i : Fin (n+1), B (1-stripType y.2 (i+1)) * ((y.1.val (i+1)).val : ℂ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hflip,hhFlip]
      _ = _ := hshift (fun i => B (1-stripType y.2 i) * ((y.1.val i).val : ℂ))
  have hb : (∑ i : Fin (n+1), C (1-stripType y.2 i) * ((x.1.val (i+1)).val : ℂ)) =
      ∑ i : Fin (n+1), C (stripType y.2 i) * ((x.1.val i).val : ℂ) := by
    calc
      _ = ∑ i : Fin (n+1), C (stripType y.2 (i+1)) * ((x.1.val (i+1)).val : ℂ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hflip]
      _ = _ := hshift (fun i => C (stripType y.2 i) * ((x.1.val i).val : ℂ))
  simp only [hhCharacter,Finset.sum_add_distrib,Finset.sum_sub_distrib,ht,hb]
  ring

/-- Product-rule identity, valid also for strips with zero reference weight. -/
private theorem hhGauge_slope {n : ℕ}
    (hflip : ∀ (t : Bit) (i : Fin (n+1)), stripType t (i+1) = 1-stripType t i)
    (s B C : Bit → ℂ) (x y : Row n × Bit) :
    hhStripSlope hhTangentReference (hhGaugeDirection s B C) x y =
      (∑ i : Fin (n+1), s (stripType y.2 i)) *
        staggeredTransfer (n:=n) (hhTangentReference (R:=ℂ)) x y := by
  classical
  by_cases hp : x.2=1-y.2
  · have hf (i : Fin (n+1)) :
        hhStripFactor (hhGaugeDirection s B C) x y i =
          hhStripFactor (hhTangentReference (R:=ℂ)) x y i *
            hhCharacter s B C (stripType y.2 i)
              (y.1.val i) (y.1.val (i+1)) (x.1.val i) (x.1.val (i+1)) :=
      hhGauge_local s B C (stripType y.2 i)
        (y.1.val i) (y.1.val (i+1)) (x.1.val i) (x.1.val (i+1))
    have hT : staggeredTransfer (n:=n) (hhTangentReference (R:=ℂ)) x y =
        ∏ j : Fin (n+1), hhStripFactor (hhTangentReference (R:=ℂ)) x y j := by
      simp [staggeredTransfer,hp,hhStripFactor]
    simp only [hhStripSlope,if_pos hp]
    rw [hT]
    calc
      _ = ∑ i : Fin (n+1),
          (∏ j : Fin (n+1), hhStripFactor (hhTangentReference (R:=ℂ)) x y j) *
          hhCharacter s B C (stripType y.2 i)
            (y.1.val i) (y.1.val (i+1)) (x.1.val i) (x.1.val (i+1)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hf,←mul_assoc,Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      _ = _ := by rw [←Finset.mul_sum,hhCharacter_sum hflip]; ring
  · simp [hhStripSlope,staggeredTransfer,hp]

private theorem hhGauge_sum6 (s : Bit → ℂ) (t : Bit) :
    (∑ i : Fin 6, s (stripType t i)) = 3*(s 0+s 1) := by
  fin_cases t <;> simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  · change s 0+(s 1+(s 0+(s 1+(s 0+(s 1+0))))) = _
    ring
  · change s 1+(s 0+(s 1+(s 0+(s 1+(s 0+0))))) = _
    ring

private theorem hhGauge_sum8 (s : Bit → ℂ) (t : Bit) :
    (∑ i : Fin 8, s (stripType t i)) = 4*(s 0+s 1) := by
  fin_cases t <;> simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  · change s 0+(s 1+(s 0+(s 1+(s 0+(s 1+(s 0+(s 1+0))))))) = _
    ring
  · change s 1+(s 0+(s 1+(s 0+(s 1+(s 0+(s 1+(s 0+0))))))) = _
    ring

/-- All six gauge directions lie in the full commutator kernel; this proof
uses cyclic cancellation rather than a second large finite enumeration. -/
theorem hhGaugeCommSlope_zero {n M : ℕ} (E : Fin M → Row n × Bit)
    (hflip : ∀ (t : Bit) (i : Fin (n+1)), stripType t (i+1) = 1-stripType t i)
    (s B C : Bit → ℂ) (v : ℂ)
    (hs : ∀ t : Bit, (∑ i : Fin (n+1), s (stripType t i)) = v)
    (i k : Fin M) :
    hhCommSlope E hhTangentReference (hhGaugeDirection s B C) i k = 0 := by
  unfold hhCommSlope
  apply Finset.sum_eq_zero
  intro j _
  rw [hhGauge_slope hflip s B C (E j) (E k),
    hhGauge_slope hflip s B C (E i) (E j),hs (E k).2,hs (E j).2]
  ring

private theorem hhBinary_add (H J : Types ℂ) (t a b c d : Bit) :
    binary ((fun p j => H p j + J p j) t) a b c d =
      binary (H t) a b c d + binary (J t) a b c d := by
  cases h : faceIndex a b c d <;> simp [binary,h]

private theorem hhStripSlope_add {n : ℕ} (Q H J : Types ℂ) (x y : Row n × Bit) :
    hhStripSlope Q (fun p j => H p j + J p j) x y =
      hhStripSlope Q H x y + hhStripSlope Q J x y := by
  by_cases hp : x.2=1-y.2
  · simp only [hhStripSlope,if_pos hp,hhStripFactor,hhBinary_add,mul_add,Finset.sum_add_distrib]
  · simp [hhStripSlope,hp]

private theorem hhCommSlope_add {n M : ℕ} (E : Fin M → Row n × Bit)
    (Q H J : Types ℂ) (i k : Fin M) :
    hhCommSlope E Q (fun p j => H p j + J p j) i k =
      hhCommSlope E Q H i k + hhCommSlope E Q J i k := by
  unfold hhCommSlope
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [hhStripSlope_add,hhStripSlope_add]
  ring

/-- Recover the six gauge coordinates from the entries 0, 2 and 3 on
each type. No division by the reference zero weight is involved. -/
def hhScaleCoord (H : Types ℂ) : Bit → ℂ := fun t => H t 0
def hhTopCoord (H : Types ℂ) : Bit → ℂ := fun t => H t 3-H t 0
def hhBottomCoord (H : Types ℂ) : Bit → ℂ := fun t => H t 2-H t 0

def hhFullCoords (H : Types ℂ) : Fin 8 → ℂ :=
  let G := hhGaugeDirection (hhScaleCoord H) (hhTopCoord H) (hhBottomCoord H)
  ![H 0 1-G 0 1,H 0 4-G 0 4,H 0 5-G 0 5,H 0 6-G 0 6,
    H 1 1-G 1 1,H 1 4-G 1 4,H 1 5-G 1 5,H 1 6-G 1 6]

theorem hhFull_decomposition (H : Types ℂ) :
    H = fun t j => hhGaugeDirection (hhScaleCoord H) (hhTopCoord H) (hhBottomCoord H) t j +
      hhTransverse (hhFullCoords H) t j := by
  funext t j
  fin_cases t <;> fin_cases j <;>
    simp [hhGaugeDirection,hhScaleCoord,hhTopCoord,hhBottomCoord,hhFullCoords,hhTransverse]

/-- Directional derivative of the actual commutator for arbitrary
fourteen-coordinate perturbations, rather than just the normalized slice. -/
noncomputable def hhFullResidual {n : ℕ} (H : Types ℂ) (x y : Row n × Bit) : ℂ :=
  deriv (fun t : ℂ =>
    ((staggeredTransfer (n:=n) hhTangentReference *
      staggeredTransfer (hhAdditive hhTangentReference H t) -
      staggeredTransfer (hhAdditive hhTangentReference H t) *
      staggeredTransfer hhTangentReference) : Matrix (Row n × Bit) (Row n × Bit) ℂ) x y) 0

theorem hhFullResidual_actual {n M : ℕ} (E : Fin M ≃ Row n × Bit)
    (H : Types ℂ) (i k : Fin M) :
    hhFullResidual H (E i) (E k) =
      hhCommSlope E hhTangentReference H i k := by
  classical
  unfold hhFullResidual
  apply HasDerivAt.deriv
  simp only [Matrix.sub_apply,Matrix.mul_apply,←Finset.sum_sub_distrib]
  have he : (fun t : ℂ => ∑ j : Row n × Bit, (
      staggeredTransfer hhTangentReference (E i) j *
        staggeredTransfer (hhAdditive hhTangentReference H t) j (E k) -
      staggeredTransfer (hhAdditive hhTangentReference H t) (E i) j *
        staggeredTransfer hhTangentReference j (E k))) =
    (fun t : ℂ => ∑ j : Fin M, (
      staggeredTransfer hhTangentReference (E i) (E j) *
        staggeredTransfer (hhAdditive hhTangentReference H t) (E j) (E k) -
      staggeredTransfer (hhAdditive hhTangentReference H t) (E i) (E j) *
        staggeredTransfer hhTangentReference (E j) (E k))) := by
    funext t
    exact (Equiv.sum_comp E _).symm
  rw [he]
  unfold hhCommSlope
  apply HasDerivAt.fun_sum
  intro j _
  exact ((hhStripSlope_actual hhTangentReference H (E j) (E k)).const_mul
    (staggeredTransfer hhTangentReference (E i) (E j))).sub
    ((hhStripSlope_actual hhTangentReference H (E i) (E j)).mul_const
      (staggeredTransfer hhTangentReference (E j) (E k)))

private theorem hhFullResidual_decomp {n M : ℕ} (E : Fin M ≃ Row n × Bit)
    (hflip : ∀ (t : Bit) (i : Fin (n+1)), stripType t (i+1) = 1-stripType t i)
    (H : Types ℂ) (v : ℂ)
    (hs : ∀ t : Bit, (∑ i : Fin (n+1), hhScaleCoord H (stripType t i)) = v)
    (i k : Fin M) :
    hhFullResidual H (E i) (E k) = hhTangentResidual (hhFullCoords H) (E i) (E k) := by
  calc
    _ = hhCommSlope E hhTangentReference H i k := hhFullResidual_actual E H i k
    _ = hhCommSlope E hhTangentReference
        (fun t j => hhGaugeDirection (hhScaleCoord H) (hhTopCoord H) (hhBottomCoord H) t j +
          hhTransverse (hhFullCoords H) t j) i k :=
      congrArg (fun J : Types ℂ => hhCommSlope E hhTangentReference J i k)
        (hhFull_decomposition H)
    _ = hhCommSlope E hhTangentReference (hhTransverse (hhFullCoords H)) i k := by
      rw [hhCommSlope_add,hhGaugeCommSlope_zero E hflip _ _ _ v hs,zero_add]
    _ = _ := (hhCommSlope_actual E (hhFullCoords H) i k).symm


private theorem hhNormalizedKernel6 (xs : Fin 8 → ℂ) :
    (∀ i k : Fin 36, hhTangentResidual xs (indexedRow6 i) (indexedRow6 k) = 0) ↔
      ∃ l : ℂ, xs = fun c => (hhKernelVector : Fin 8 → ℂ) c * l := by
  constructor
  · intro h
    exact ⟨xs 7,hhTangent6_necessary xs h⟩
  · rintro ⟨l,rfl⟩
    intro i k
    change hhTangentResidual (fun c => (hhKernelVector : Fin 8 → ℂ) c*l)
      (indexedRowEquiv6 i) (indexedRowEquiv6 k) = 0
    rw [hhCommSlope_actual,hhCommSlope_linear]
    have hk := hhTangent6_kernel i k
    change hhTangentResidual hhKernelVector (indexedRowEquiv6 i) (indexedRowEquiv6 k) = 0 at hk
    rw [hhCommSlope_actual,hhCommSlope_linear] at hk
    simp_rw [←mul_assoc]
    rw [←Finset.sum_mul,hk,zero_mul]

private theorem hhNormalizedKernel8 (xs : Fin 8 → ℂ) :
    (∀ i k : Fin 94, hhTangentResidual xs (indexedRow8 i) (indexedRow8 k) = 0) ↔
      ∃ l : ℂ, xs = fun c => (hhKernelVector : Fin 8 → ℂ) c * l := by
  constructor
  · intro h
    exact ⟨xs 7,hhTangent8_necessary xs h⟩
  · rintro ⟨l,rfl⟩
    intro i k
    change hhTangentResidual (fun c => (hhKernelVector : Fin 8 → ℂ) c*l)
      (indexedRowEquiv8 i) (indexedRowEquiv8 k) = 0
    rw [hhCommSlope_actual,hhCommSlope_linear]
    have hk := hhTangent8_kernel i k
    change hhTangentResidual hhKernelVector (indexedRowEquiv8 i) (indexedRowEquiv8 k) = 0 at hk
    rw [hhCommSlope_actual,hhCommSlope_linear] at hk
    simp_rw [←mul_assoc]
    rw [←Finset.sum_mul,hk,zero_mul]

/-- The six infinitesimal gauge parameters plus the single extra
unstaggered direction. -/
def hhFullParam (s B C : Bit → ℂ) (l : ℂ) : Types ℂ :=
  fun t j => hhGaugeDirection s B C t j +
    hhTransverse (fun c => (hhKernelVector : Fin 8 → ℂ) c*l) t j

/-- The additional direction is identical on the two types. -/
theorem hhExtra_unstaggered (l : ℂ) :
    hhTransverse (fun c => (hhKernelVector : Fin 8 → ℂ) c*l) 0 =
      hhTransverse (fun c => (hhKernelVector : Fin 8 → ℂ) c*l) 1 := by
  funext j
  fin_cases j <;> simp [hhTransverse,hhKernelVector]

/-- Recovery of all seven parameters: uniqueness rules out any hidden
dependence between the gauge directions and the extra direction. -/
theorem hhFullParam_injective (s B C s' B' C' : Bit → ℂ) (l l' : ℂ)
    (h : hhFullParam s B C l = hhFullParam s' B' C' l') :
    s=s' ∧ B=B' ∧ C=C' ∧ l=l' := by
  have hs : s=s' := by
    funext t
    have he := congrFun (congrFun h t) 0
    fin_cases t <;> simpa [hhFullParam,hhGaugeDirection,hhTransverse] using he
  have hB : B=B' := by
    funext t
    have he := congrFun (congrFun h t) 3
    have he' : s t+B t=s' t+B' t := by
      fin_cases t <;> simpa [hhFullParam,hhGaugeDirection,hhTransverse] using he
    rw [←hs] at he'
    exact add_left_cancel he'
  have hC : C=C' := by
    funext t
    have he := congrFun (congrFun h t) 2
    have he' : s t+C t=s' t+C' t := by
      fin_cases t <;> simpa [hhFullParam,hhGaugeDirection,hhTransverse] using he
    rw [←hs] at he'
    exact add_left_cancel he'
  have hl := congrFun (congrFun h 0) 6
  exact ⟨hs,hB,hC,by simpa [hhFullParam,hhGaugeDirection,hhTransverse,hhKernelVector] using hl⟩

/-- Complete kernel characterization at circumference 6 and activity 2.
Every actual fourteen-coordinate tangent vector is uniquely a sum of six
gauge directions and one unstaggered direction (see hhFullParam_injective). -/
theorem hhFullKernel6_iff (H : Types ℂ) :
    (∀ x y : Row 5 × Bit, hhFullResidual H x y = 0) ↔
      ∃ (s B C : Bit → ℂ) (l : ℂ), H = hhFullParam s B C l := by
  constructor
  · intro h
    have hn : ∀ i k : Fin 36,
        hhTangentResidual (hhFullCoords H) (indexedRow6 i) (indexedRow6 k) = 0 := by
      intro i k
      change hhTangentResidual (hhFullCoords H) (indexedRowEquiv6 i) (indexedRowEquiv6 k) = 0
      rw [←hhFullResidual_decomp indexedRowEquiv6 stripType6_flip H
        (3*(hhScaleCoord H 0+hhScaleCoord H 1)) (hhGauge_sum6 (hhScaleCoord H))]
      exact h _ _
    obtain ⟨l,hl⟩ := (hhNormalizedKernel6 (hhFullCoords H)).mp hn
    refine ⟨hhScaleCoord H,hhTopCoord H,hhBottomCoord H,l,?_⟩
    calc
      H = _ := hhFull_decomposition H
      _ = hhFullParam (hhScaleCoord H) (hhTopCoord H) (hhBottomCoord H) l := by
        rw [hl]
        rfl
  · rintro ⟨s,B,C,l,rfl⟩
    intro x y
    obtain ⟨i,rfl⟩ := indexedRowEquiv6.surjective x
    obtain ⟨k,rfl⟩ := indexedRowEquiv6.surjective y
    rw [hhFullResidual_actual indexedRowEquiv6]
    unfold hhFullParam
    rw [hhCommSlope_add,hhGaugeCommSlope_zero indexedRowEquiv6 stripType6_flip s B C
      (3*(s 0+s 1)) (hhGauge_sum6 s),zero_add]
    have he := (hhNormalizedKernel6 _).mpr ⟨l,rfl⟩ i k
    change hhTangentResidual (fun c => (hhKernelVector : Fin 8 → ℂ) c*l)
      (indexedRowEquiv6 i) (indexedRowEquiv6 k) = 0 at he
    rw [hhCommSlope_actual] at he
    exact he

/-- Complete kernel characterization at circumference 8 and activity 2.
Every actual fourteen-coordinate tangent vector is uniquely a sum of six
gauge directions and one unstaggered direction (see hhFullParam_injective). -/
theorem hhFullKernel8_iff (H : Types ℂ) :
    (∀ x y : Row 7 × Bit, hhFullResidual H x y = 0) ↔
      ∃ (s B C : Bit → ℂ) (l : ℂ), H = hhFullParam s B C l := by
  constructor
  · intro h
    have hn : ∀ i k : Fin 94,
        hhTangentResidual (hhFullCoords H) (indexedRow8 i) (indexedRow8 k) = 0 := by
      intro i k
      change hhTangentResidual (hhFullCoords H) (indexedRowEquiv8 i) (indexedRowEquiv8 k) = 0
      rw [←hhFullResidual_decomp indexedRowEquiv8 stripType8_flip H
        (4*(hhScaleCoord H 0+hhScaleCoord H 1)) (hhGauge_sum8 (hhScaleCoord H))]
      exact h _ _
    obtain ⟨l,hl⟩ := (hhNormalizedKernel8 (hhFullCoords H)).mp hn
    refine ⟨hhScaleCoord H,hhTopCoord H,hhBottomCoord H,l,?_⟩
    calc
      H = _ := hhFull_decomposition H
      _ = hhFullParam (hhScaleCoord H) (hhTopCoord H) (hhBottomCoord H) l := by
        rw [hl]
        rfl
  · rintro ⟨s,B,C,l,rfl⟩
    intro x y
    obtain ⟨i,rfl⟩ := indexedRowEquiv8.surjective x
    obtain ⟨k,rfl⟩ := indexedRowEquiv8.surjective y
    rw [hhFullResidual_actual indexedRowEquiv8]
    unfold hhFullParam
    rw [hhCommSlope_add,hhGaugeCommSlope_zero indexedRowEquiv8 stripType8_flip s B C
      (4*(s 0+s 1)) (hhGauge_sum8 s),zero_add]
    have he := (hhNormalizedKernel8 _).mpr ⟨l,rfl⟩ i k
    change hhTangentResidual (fun c => (hhKernelVector : Fin 8 → ℂ) c*l)
      (indexedRowEquiv8 i) (indexedRowEquiv8 k) = 0 at he
    rw [hhCommSlope_actual] at he
    exact he

end Paper.Transfer
