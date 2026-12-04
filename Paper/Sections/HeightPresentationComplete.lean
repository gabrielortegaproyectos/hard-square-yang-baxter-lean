import Paper.Sections.HeightFibreTheorem

namespace Paper.HeightModel

open Paper.FaceEquation Paper.Height

def downEquiv (n : ℕ) : Torus n ≃ Torus n :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.addRight (1 : Fin (n+1)))

def diagonalEquiv (n : ℕ) : Torus n ≃ Torus n :=
  (rightEquiv n).trans (downEquiv n)

private theorem flip_twice (a : Bit) : 1-(1-a)=a := by
  fin_cases a <;> decide

private theorem opposite_zero (a : Bit) : a=0 ↔ 1-a≠0 := by
  fin_cases a <;> decide

private theorem not_zero_one (a : Bit) (h : a≠0) : a=1 := by
  fin_cases a
  · exact False.elim (h rfl)
  · rfl

/-- Equal size of the two parity classes follows from the right translation.
    This also covers side two and four, not only the torus used for probes. -/
theorem parity_scale {n : ℕ} (π : Torus n→Bit)
    (hp : ∀ v,π (right v)=1-π v)
    (s : Bit→ℂ) (c : ℂ) (hc : c^2=s 0*s 1) :
    (∏ v, s (π v))=c^((n+1)^2) := by
  classical
  let S0 := (Finset.univ : Finset (Torus n)).filter (fun v=>π v=0)
  let S1 := (Finset.univ : Finset (Torus n)).filter (fun v=>π v≠0)
  have hcard : S0.card=S1.card := by
    apply Finset.card_equiv (rightEquiv n)
    intro v
    simp only [S0,S1,Finset.mem_filter,Finset.mem_univ,true_and]
    change π v=0 ↔ π (right v)≠0
    rw [hp]
    exact opposite_zero _
  have htotal : S0.card+S1.card=(n+1)^2 := by
    simpa [S0,S1,Fintype.card_prod,pow_two] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Torus n))) (fun v=>π v=0))
  have h0 : (∏ v∈S0,s (π v))=(s 0)^S0.card := by
    calc
      _ = ∏ _v∈S0,s 0 := by
        apply Finset.prod_congr rfl
        intro v hv
        have h : π v=0 := (Finset.mem_filter.mp hv).2
        rw [h]
      _ = _ := by simp
  have h1 : (∏ v∈S1,s (π v))=(s 1)^S1.card := by
    calc
      _ = ∏ _v∈S1,s 1 := by
        apply Finset.prod_congr rfl
        intro v hv
        have h : π v≠0 := (Finset.mem_filter.mp hv).2
        rw [not_zero_one _ h]
      _ = _ := by simp
  calc
    _ = (∏ v∈S0,s (π v))*(∏ v∈S1,s (π v)) :=
      (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v=>π v=0) (fun v=>s (π v))).symm
    _ = (s 0*s 1)^S0.card := by rw [h0,h1,←hcard,mul_pow]
    _ = c^((n+1)^2) := by
      rw [←hc,←pow_mul]
      congr 1
      omega

private theorem scaled_binary {K : Type*} [CommMonoidWithZero K]
    (s : K) (w : BinaryWeights K) (a b c d : Bit) :
    binary (fun i=>s*w i) a b c d=s*binary w a b c d := by
  unfold binary
  cases faceIndex a b c d <;> simp

theorem valid_face {H : Type*} (A : Alphabet H) {n : ℕ} (h : Torus n→H)
    (hh : Valid A h) (v : Torus n) :
    Admissible A (h v) (h (right v)) (h (down v)) (h (diagonal v)) := by
  have hc : right (down v)=diagonal v := rfl
  refine ⟨(hh v).1,(hh v).2,(hh (right v)).2,?_⟩
  rw [←hc]
  exact (hh (down v)).1

/-- Sufficiency of staggered pure faces over all even tori. -/
theorem pure_four_presents (W : Types ℂ) (z : ℂ) (hz : z≠0)
    (h : PureStaggered W z) : Presents fourAlphabet (lift W) z := by
  obtain ⟨s,A,B,C,D,hn,ha,hW⟩ := h
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (s 0*s 1) (n:=2) (by decide)
  have hcn : c≠0 := by
    intro e
    rw [e,zero_pow (by decide : (2:ℕ)≠0)] at hc
    exact (mul_ne_zero (hn 0).1 (hn 1).1) hc.symm
  refine ⟨hz,c,hcn,?_⟩
  intro n _ h hh
  let π : Torus n→Bit := fun v=>(h v).1
  let x : Torus n→ℕ := fun v=>(h v).2.val
  have hb (v : Torus n) : π (right v)=1-π v := (hh v).1.1
  have hd (v : Torus n) : π (down v)=1-π v := (hh v).2.1
  have hdiag (v : Torus n) : π (diagonal v)=π v := by
    unfold diagonal
    rw [hd,hb,flip_twice]
  have hlocal (v : Torus n) :
      lift W (h v) (h (right v)) (h (down v)) (h (diagonal v)) =
      s (π v)*A (π v)^x v*B (π v)^x (right v)*
        C (π v)^x (down v)*D (π v)^x (diagonal v) := by
    have hv := valid_face fourAlphabet h hh v
    have hocc : Admissible binaryAlphabet (h v).2 (h (right v)).2
        (h (down v)).2 (h (diagonal v)).2 :=
      ⟨hv.1.2,hv.2.1.2,hv.2.2.1.2,hv.2.2.2.2⟩
    change (if π (right v)=1-π v ∧ π (down v)=1-π v ∧
      π (diagonal v)=π v then binary (W (π v)) (h v).2 (h (right v)).2
      (h (down v)).2 (h (diagonal v)).2 else 0) = _
    simp only [hb,hd,hdiag,true_and,if_true]
    rw [hW,scaled_binary,binary_pure_entries _ _ _ _ _ _ _ _ hocc]
    simp only [x]
    ring
  unfold faceProduct
  simp_rw [hlocal]
  have hp := corner_product_activity (rightEquiv n) (downEquiv n) (diagonalEquiv n)
    π hb hd hdiag s A B C D z x ha
  change (∏ v, s (π v)*A (π v)^x v*B (π v)^x (right v)*
    C (π v)^x (down v)*D (π v)^x (diagonal v)) =
    (∏ v,s (π v))*z^(∑ v,x v) at hp
  rw [hp,parity_scale π hb s c hc]
  rfl

/-- A pure binary weight is a presentation: each corner permutation
    visits every site exactly once, without invoking staggered geometry. -/
theorem pure_binary_presents (W : BinaryWeights ℂ) (z : ℂ) (hz : z≠0)
    (h : PureBinary W z) : Presents binaryAlphabet (binary W) z := by
  obtain ⟨s,A,B,C,D,hs,hA,hB,hC,hD,ha,hW⟩ := h
  refine ⟨hz,s,hs,?_⟩
  intro n _ x hx
  have hlocal (v : Torus n) :
      binary W (x v) (x (right v)) (x (down v)) (x (diagonal v)) =
      s*A^(x v).val*B^(x (right v)).val*C^(x (down v)).val*D^(x (diagonal v)).val := by
    rw [hW,scaled_binary,binary_pure_entries _ _ _ _ _ _ _ _ (valid_face binaryAlphabet x hx v)]
    ring
  unfold faceProduct
  simp_rw [hlocal,Finset.prod_mul_distrib]
  have hB' := Equiv.prod_comp (rightEquiv n) (fun v=>B^(x v).val)
  have hC' := Equiv.prod_comp (downEquiv n) (fun v=>C^(x v).val)
  have hD' := Equiv.prod_comp (diagonalEquiv n) (fun v=>D^(x v).val)
  change (∏ v,B^(x (right v)).val)=(∏ v,B^(x v).val) at hB'
  change (∏ v,C^(x (down v)).val)=(∏ v,C^(x v).val) at hC'
  change (∏ v,D^(x (diagonal v)).val)=(∏ v,D^(x v).val) at hD'
  rw [hB',hC',hD']
  have hp (k : ℂ) (S : Finset (Torus n)) :
      (∏ v∈S,k^(x v).val)=k^(∑ v∈S,(x v).val) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert v S hv ih => simp [hv,ih,pow_add]
  rw [hp A,hp B,hp C,hp D]
  have hmul : A^(∑ v : Torus n,(x v).val)*B^(∑ v : Torus n,(x v).val)*
      C^(∑ v : Torus n,(x v).val)*D^(∑ v : Torus n,(x v).val) =
      z^(∑ v : Torus n,(x v).val) := by
    rw [←mul_pow,←mul_pow,←mul_pow,ha]
  calc
    _ = (∏ _v : Torus n,s) * (A^(∑ v : Torus n,(x v).val)*B^(∑ v : Torus n,(x v).val)*
        C^(∑ v : Torus n,(x v).val)*D^(∑ v : Torus n,(x v).val)) := by ac_rfl
    _ = _ := by rw [hmul]; simp [OccupiedCount,binaryAlphabet,Fintype.card_prod,pow_two]

theorem binary_presentations_iff (W : BinaryWeights ℂ) (z : ℂ) (hz : z≠0) :
    Presents binaryAlphabet (binary W) z ↔ PureBinary W z :=
  ⟨presents_binary_pure W z,pure_binary_presents W z hz⟩

theorem four_presentations_iff (W : Types ℂ) (z : ℂ) (hz : z≠0) :
    Presents fourAlphabet (lift W) z ↔ PureStaggered W z :=
  ⟨presents_four_pure W z,pure_four_presents W z hz⟩

theorem four_fibre_presents {n : ℕ} (hn : 6≤n+1) (he : Even (n+1))
    (W : Types ℂ) (z : ℂ) (h : FibrePresents fourAlphabet (lift W) n z) :
    Presents fourAlphabet (lift W) z :=
  pure_four_presents W z h.1 (fibre_sums_pure hn he W z h)

end Paper.HeightModel
