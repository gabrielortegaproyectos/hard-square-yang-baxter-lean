import Paper.Sections.HeightProbeGeometry
import Paper.Sections.HeightFibreBridge

namespace Paper.HeightModel

open Paper.FaceEquation Paper.Height

def expectedWeight {K : Type*} [CommRing K] (w : Types K) (t : Bit) : Fin 7 → K :=
  ![1,siteWeight w t,(siteWeight w t)^2,downWeight w t,(downWeight w t)^2,
    upWeight w t,(upWeight w t)^2]

set_option maxHeartbeats 4000000 in
theorem probe_small_evaluation {K : Type*} [CommRing K] (w : Types K)
    (hw : ∀ t, w t 0=1) (k : Fin 7) (t : Bit) :
    (∏ v : Torus 5, natFace w k t v.1.val v.2.val) = expectedWeight w t k := by
  fin_cases k <;> fin_cases t <;>
    norm_num [Fintype.prod_prod_type,Fin.prod_univ_succ,natFace,checkerNat,
      occNat,pattern,binary,faceIndex,expectedWeight,siteWeight,downWeight,upWeight,hw]
  all_goals
    first | rw [show (1 : Bit) + 1 = 0 by decide]; ring | ring

theorem probe_evaluation {n : ℕ} (hn : 6≤n+1) (he : Even (n+1))
    {K : Type*} [CommRing K] (w : Types K) (hw : ∀ t, w t 0=1)
    (k : Fin 7) (t : Bit) :
    faceProduct (lift w) (occupationLift checker (probe (n:=n) k) t) =
      expectedWeight w t k := by
  rw [probe_product_small hn he w hw,probe_small_evaluation w hw]

def edges {n : ℕ} (u v : Torus n) : Prop := v=right u ∨ v=down u

theorem torus_reachable {n : ℕ} (hn : 6≤n+1) (v : Torus n) :
    Relation.ReflTransGen edges ((0,0) : Torus n) v := by
  have hrow (i : ℕ) (hi : i<n+1) :
      Relation.ReflTransGen edges ((0,0) : Torus n) (⟨i,hi⟩,0) := by
    induction i with
    | zero => exact .refl
    | succ i ih =>
      have hi' : i<n+1 := by omega
      apply (ih hi').tail
      left
      apply Prod.ext
      · apply Fin.ext
        change i+1=( (⟨i,hi'⟩ : Fin (n+1))+1).val
        rw [next_val hn]
        simp [show i+1<n+1 by omega]
      · rfl
  have hcol (i : Fin (n+1)) (j : ℕ) (hj : j<n+1) :
      Relation.ReflTransGen edges (i,0) (i,⟨j,hj⟩) := by
    induction j with
    | zero => exact .refl
    | succ j ih =>
      have hj' : j<n+1 := by omega
      apply (ih hj').tail
      right
      apply Prod.ext
      · rfl
      · apply Fin.ext
        change j+1=((⟨j,hj'⟩ : Fin (n+1))+1).val
        rw [next_val hn]
        simp [show j+1<n+1 by omega]
  exact (hrow v.1.val v.1.isLt).trans (hcol v.1 v.2.val v.2.isLt)

theorem canonical_valid {n : ℕ} (hn : 6≤n+1) (he : Even (n+1))
    (x : Torus n → Bit) (hx : HardCore x) (t : Bit) :
    Valid fourAlphabet (occupationLift checker x t) := by
  have hp : ∀ u v : Torus n, edges u v → checker v=1-checker u := by
    intro u v h
    rcases h with rfl|rfl
    · exact checker_right hn he u
    · exact checker_down hn he u
  have hc : ∀ u v : Torus n, edges u v → ¬(x u=1 ∧ x v=1) := by
    intro u v h
    rcases h with rfl|rfl
    · exact (hx u).1
    · exact (hx u).2
  intro v
  exact ⟨occupationLift_edge checker x edges hp hc t v (right v) (Or.inl rfl),
    occupationLift_edge checker x edges hp hc t v (down v) (Or.inr rfl)⟩

noncomputable def fibreEquiv {n : ℕ} (hn : 6≤n+1) (he : Even (n+1))
    (x : Torus n → Bit) (hx : HardCore x) : Bit ≃ Fibre fourAlphabet x := by
  classical
  let f : Bit → Fibre fourAlphabet x :=
    fun t => ⟨occupationLift checker x t,canonical_valid hn he x hx t,fun _=>rfl⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    have h' := congrArg Subtype.val h
    fin_cases a <;> fin_cases b
    · rfl
    · exact False.elim (occupationLifts_distinct checker x h')
    · exact False.elim (occupationLifts_distinct checker x h'.symm)
    · rfl
  · intro h
    have hp : ∀ u v : Torus n, edges u v → checker v=1-checker u := by
      intro u v hv
      rcases hv with rfl|rfl
      · exact checker_right hn he u
      · exact checker_down hn he u
    have ha : ∀ u v : Torus n, edges u v → (h.val v).1=1-(h.val u).1 := by
      intro u v hv
      rcases hv with rfl|rfl
      · exact (h.property.1 u).1.1
      · exact (h.property.1 u).2.1
    obtain ⟨t,ht⟩ := occupationLift_complete_of_reachable edges (0,0) checker x
      hp (torus_reachable hn) h.val h.property.2 ha
    exact ⟨t,Subtype.ext ht.symm⟩

theorem fibre_two_terms {n : ℕ} (hn : 6≤n+1) (he : Even (n+1))
    {K : Type*} [CommSemiring K] (w : Types K)
    (x : Torus n → Bit) (hx : HardCore x) :
    fibreProduct fourAlphabet (lift w) x =
      faceProduct (lift w) (occupationLift checker x 0) +
      faceProduct (lift w) (occupationLift checker x 1) := by
  classical
  unfold fibreProduct
  let e := fibreEquiv hn he x hx
  have h := Fintype.sum_equiv e
    (fun t => faceProduct (lift w) (occupationLift checker x t))
    (fun h : Fibre fourAlphabet x => faceProduct (lift w) h.val) (fun _=>rfl)
  rw [Fin.sum_univ_two] at h
  exact h.symm

def scaleProduct {n : ℕ} {K : Type*} [CommMonoid K] (s : Bit → K) (t : Bit) : K :=
  ∏ v : Torus n, s (checker v+t)

def rightEquiv (n : ℕ) : Torus n ≃ Torus n :=
  Equiv.prodCongr (Equiv.addRight (1 : Fin (n+1))) (Equiv.refl _)

theorem scale_shift {n : ℕ} (hn : 6≤n+1) (he : Even (n+1))
    {K : Type*} [CommMonoid K] (s : Bit → K) :
    scaleProduct (n:=n) s 0 = scaleProduct (n:=n) s 1 := by
  unfold scaleProduct
  have hh := Equiv.prod_comp (rightEquiv n) (fun v => s (checker v+0))
  change (∏ v : Torus n, s (checker (right v)+0)) =
    ∏ v : Torus n, s (checker v+0) at hh
  have hf (v : Torus n) : checker (right v)+0=checker v+1 := by
    rw [checker_right hn he]
    generalize checker v = k
    fin_cases k <;> decide
  simp_rw [hf] at hh
  exact hh.symm

theorem scale_zero_of_entry {n : ℕ} (hn : 6≤n+1)
    {K : Type*} [CommMonoidWithZero K] (s : Bit → K) (t : Bit)
    (h : s t=0) : scaleProduct (n:=n) s 0=0 := by
  classical
  unfold scaleProduct
  let v : Torus n := (⟨t.val,by have ht:=t.isLt; omega⟩,0)
  apply Finset.prod_eq_zero (Finset.mem_univ v)
  have hv : checker v+0=t := by
    fin_cases t <;> rfl
  rw [hv,h]

theorem empty_product {n : ℕ} (hn : 6≤n+1) (he : Even (n+1))
    {K : Type*} [CommMonoidWithZero K] (w : Types K) (t : Bit) :
    faceProduct (lift w) (occupationLift checker (probe (n:=n) 0) t) =
      scaleProduct (n:=n) (fun t=>w t 0) t := by
  unfold faceProduct scaleProduct
  simp_rw [probe_face hn he]
  apply Finset.prod_congr rfl
  intro v _
  simp [natFace,occNat,pattern,binary,faceIndex,checker]

private theorem binary_mul_scale {K : Type*} [CommMonoidWithZero K]
    (s : K) (w : BinaryWeights K) (a b c d : Bit) :
    binary (fun i=>s*w i) a b c d=s*binary w a b c d := by
  unfold binary
  cases faceIndex a b c d <;> simp

theorem scaled_probe_product {n : ℕ} (hn : 6≤n+1) (he : Even (n+1))
    {K : Type*} [CommMonoidWithZero K] (s : Bit → K) (w : Types K)
    (k : Fin 7) (t : Bit) :
    faceProduct (lift (fun u i=>s u*w u i)) (occupationLift checker (probe (n:=n) k) t) =
      scaleProduct (n:=n) s t * faceProduct (lift w) (occupationLift checker (probe (n:=n) k) t) := by
  unfold faceProduct scaleProduct
  simp_rw [probe_face hn he]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  exact binary_mul_scale _ _ _ _ _ _

end Paper.HeightModel
