import Paper.Sections.HeightProbeWeights

namespace Paper.HeightModel

open Paper.FaceEquation

def Deterministic {H : Type*} (A : Alphabet H) : Prop :=
  ∀ a b c, A.adj a b → A.adj a c → A.occ b=A.occ c → b=c

theorem valid_shadow {H : Type*} (A : Alphabet H)
    (hc : ∀ a b, A.adj a b → ¬(A.occ a=1 ∧ A.occ b=1))
    {n : ℕ} (h : Torus n→H) (hh : Valid A h) : HardCore (A.occ ∘ h) := by
  intro v
  exact ⟨hc _ _ (hh v).1,hc _ _ (hh v).2⟩

private theorem bit_not_zero {a : Bit} (h : a≠0) : a=1 := by
  fin_cases a
  · exact False.elim (h rfl)
  · rfl

private theorem opposite_iff (a : Bit) : 1-a=0 ↔ a≠0 := by
  fin_cases a <;> decide

/-- Bounded fibre size rules out two different neighbours of the same
    occupation. A single independently chosen flipped site already gives
    more lifts than any proposed bound, without needing an exponential count. -/
theorem no_branching {H : Type*} [Fintype H] (A : Alphabet H)
    (hA : Encodes A) : Deterministic A := by
  classical
  obtain ⟨hc,kappa,K,hK⟩ := hA
  intro a b c hab hac hocc
  by_contra hne
  let n := 2*K+5
  have hn : 6≤n+1 := by dsimp [n]; omega
  have he : Even (n+1) := ⟨K+3,by dsimp [n]; omega⟩
  let mark (i : Fin (K+1)) : Torus n := (⟨2*i.val+1,by dsimp [n]; omega⟩,0)
  have hm (i : Fin (K+1)) : checker (mark i)=1 := by
    apply Fin.ext
    change (2*i.val+1+0)%2=1
    omega
  have hmi : Function.Injective mark := by
    intro i j hij
    apply Fin.ext
    have h := congrArg (fun v : Torus n=>v.1.val) hij
    change 2*i.val+1=2*j.val+1 at h
    omega
  let paint (i : Fin (K+1)) (v : Torus n) : H :=
    if checker v=0 then a else if v=mark i then c else b
  let x (v : Torus n) : Bit := if checker v=0 then A.occ a else A.occ b
  have hshadow (i : Fin (K+1)) (v : Torus n) : A.occ (paint i v)=x v := by
    simp only [paint,x]
    split
    · rfl
    · split
      · exact hocc.symm
      · rfl
  have hEdge (i : Fin (K+1)) (u v : Torus n)
      (hp : checker v=1-checker u) : A.adj (paint i u) (paint i v) := by
    by_cases hu : checker u=0
    · have hv : checker v≠0 := by rw [hp,hu]; decide
      simp only [paint,hu,hv,if_true,if_false]
      split
      · exact hac
      · exact hab
    · have hv : checker v=0 := hp.trans ((opposite_iff _).2 hu)
      simp only [paint,hu,hv,if_true,if_false]
      split
      · exact A.symmetric hac
      · exact A.symmetric hab
  have hv (i : Fin (K+1)) : Valid A (paint i) := fun v=>
    ⟨hEdge i v (right v) (checker_right hn he v),
      hEdge i v (down v) (checker_down hn he v)⟩
  have hx : HardCore x := by
    have h := valid_shadow A hc (paint 0) (hv 0)
    have e : A.occ ∘ paint 0=x := funext (hshadow 0)
    rwa [e] at h
  let f (i : Fin (K+1)) : Fibre A x := ⟨paint i,hv i,hshadow i⟩
  have hfi : Function.Injective f := by
    intro i j hij
    by_contra hdiff
    have hmark : mark i≠mark j := fun h=>hdiff (hmi h)
    have h := congrArg (fun h : Fibre A x=>h.val (mark i)) hij
    change paint i (mark i)=paint j (mark i) at h
    simp [paint,hm i,hmark] at h
    exact hne h.symm
  have hcard := Nat.card_le_card_of_injective f hfi
  have hk := hK n ⟨by omega,he⟩
  rw [Nat.card_fin,hk.2.2 x hx] at hcard
  omega

theorem reduced_neighbour {H : Type*} (A : Alphabet H) (hR : Reduced A) (a : H) :
    ∃ b, A.adj a b := by
  obtain ⟨n,_,h,hh,v,hv⟩ := hR a
  exact ⟨h (right v),hv ▸ (hh v).1⟩

/-- Two valid lifts of the same occupation are determined by a single
    common height, propagated along the periodic horizontal/vertical paths. -/
theorem lift_determined {H : Type*} (A : Alphabet H) (hD : Deterministic A)
    {n : ℕ} (hn : 6≤n+1) (x : Torus n→Bit) (h k : Fibre A x)
    (h0 : h.val (0,0)=k.val (0,0)) : h=k := by
  apply Subtype.ext
  funext v
  have hr := torus_reachable hn v
  induction hr with
  | refl => exact h0
  | @tail u v _ huv ih =>
    have hh : A.adj (h.val u) (h.val v) := by
      rcases huv with rfl|rfl
      · exact (h.property.1 u).1
      · exact (h.property.1 u).2
    have hk : A.adj (k.val u) (k.val v) := by
      rcases huv with rfl|rfl
      · exact (k.property.1 u).1
      · exact (k.property.1 u).2
    rw [←ih] at hk
    exact hD _ _ _ hh hk ((h.property.2 v).trans (k.property.2 v).symm)

abbrev EmptyActive {H : Type*} (A : Alphabet H) :=
  {u : H // A.occ u=0 ∧ ∃ v, A.adj u v ∧ A.occ v=0}
abbrev Occupied {H : Type*} (A : Alphabet H) := {u : H // A.occ u=1}

def emptyOcc : Torus 5→Bit := fun _=>0
def singleOcc : Torus 5→Bit := fun v=>if v=(0,0) then 1 else 0
def fullOcc : Torus 5→Bit := fun v=>if checker v=0 then 1 else 0

theorem empty_valid : HardCore emptyOcc := by
  intro v
  simp [emptyOcc,binaryAlphabet]

theorem single_valid : HardCore singleOcc := by
  unfold HardCore Valid binaryAlphabet
  decide

theorem full_valid : HardCore fullOcc := by
  unfold HardCore Valid binaryAlphabet
  decide

private def twoColor {H : Type*} (a b : H) (v : Torus 5) : H :=
  if checker v=0 then a else b

private theorem twoColor_valid {H : Type*} (A : Alphabet H) {a b : H}
    (hab : A.adj a b) : Valid A (twoColor a b) := by
  have h (u v : Torus 5) (hv : checker v=1-checker u) :
      A.adj (twoColor a b u) (twoColor a b v) := by
    by_cases hu : checker u=0
    · have hv' : checker v≠0 := by rw [hv,hu]; decide
      simpa [twoColor,hu,hv'] using hab
    · have hv' : checker v=0 := hv.trans ((opposite_iff _).2 hu)
      simpa [twoColor,hu,hv'] using A.symmetric hab
  intro v
  exact ⟨h v (right v) (checker_right (by decide) (by decide) v),
    h v (down v) (checker_down (by decide) (by decide) v)⟩

noncomputable def emptyEquiv {H : Type*} (A : Alphabet H) (hD : Deterministic A) :
    Fibre A emptyOcc ≃ EmptyActive A := by
  classical
  let f (h : Fibre A emptyOcc) : EmptyActive A :=
    ⟨h.val (0,0),h.property.2 _,h.val (right (0,0)),(h.property.1 _).1,h.property.2 _⟩
  apply Equiv.ofBijective f
  constructor
  · intro h k hk
    exact lift_determined A hD (by decide) _ h k (congrArg Subtype.val hk)
  · rintro ⟨a,ha,b,hab,hb⟩
    let h : Torus 5→H := twoColor a b
    have hs (v : Torus 5) : A.occ (h v)=emptyOcc v := by
      simp only [h,twoColor,emptyOcc]
      split
      · exact ha
      · exact hb
    exact ⟨⟨h,twoColor_valid A hab,hs⟩,Subtype.ext (by rfl)⟩

noncomputable def fullEquiv {H : Type*} (A : Alphabet H) (hD : Deterministic A)
    (hc : ∀ a b, A.adj a b → ¬(A.occ a=1 ∧ A.occ b=1))
    (hR : Reduced A) : Fibre A fullOcc ≃ Occupied A := by
  classical
  let f (h : Fibre A fullOcc) : Occupied A := ⟨h.val (0,0),h.property.2 _⟩
  apply Equiv.ofBijective f
  constructor
  · intro h k hk
    exact lift_determined A hD (by decide) _ h k (congrArg Subtype.val hk)
  · rintro ⟨a,ha⟩
    obtain ⟨b,hab⟩ := reduced_neighbour A hR a
    have hb : A.occ b=0 := by
      generalize e : A.occ b=t
      fin_cases t
      · rfl
      · exact False.elim (hc a b hab ⟨ha,e⟩)
    let h : Torus 5→H := twoColor a b
    have hs (v : Torus 5) : A.occ (h v)=fullOcc v := by
      simp only [h,twoColor,fullOcc]
      split
      · exact ha
      · exact hb
    exact ⟨⟨h,twoColor_valid A hab,hs⟩,Subtype.ext (by rfl)⟩

def singleToEmpty {H : Type*} (A : Alphabet H)
    (h : Fibre A singleOcc) : EmptyActive A :=
  ⟨h.val (1,0),h.property.2 _,h.val (2,0),(h.property.1 (1,0)).1,h.property.2 _⟩

theorem singleToEmpty_injective {H : Type*} (A : Alphabet H) (hD : Deterministic A) :
    Function.Injective (singleToEmpty A) := by
  intro h k hk
  have e : h.val (1,0)=k.val (1,0) := congrArg Subtype.val hk
  have hh : A.adj (h.val (1,0)) (h.val (0,0)) := A.symmetric (h.property.1 (0,0)).1
  have hkk : A.adj (h.val (1,0)) (k.val (0,0)) := by
    rw [e]
    exact A.symmetric (k.property.1 (0,0)).1
  exact lift_determined A hD (by decide) _ h k
    (hD _ _ _ hh hkk ((h.property.2 _).trans (k.property.2 _).symm))

/-- Uniformity on one torus matches every active empty height to an
    occupied one, and excludes the matched isolated empty heights. -/
theorem all_matched {H : Type*} [Fintype H] (A : Alphabet H)
    (hA : Encodes A) (hR : Reduced A) :
    (∀ u, A.occ u=0 → (∃ v,A.adj u v ∧ A.occ v=0) ∧
      (∃ o,A.adj u o ∧ A.occ o=1)) := by
  classical
  have hD := no_branching A hA
  obtain ⟨hc,kappa,K,hK⟩ := hA
  have hk := (hK 5 (by exact ⟨by decide, ⟨3, rfl⟩⟩)).2.2
  have hE : Nat.card (EmptyActive A)=kappa 5 :=
    (Nat.card_congr (emptyEquiv A hD)).symm.trans (hk emptyOcc empty_valid)
  have hO : Nat.card (Occupied A)=kappa 5 :=
    (Nat.card_congr (fullEquiv A hD hc hR)).symm.trans (hk fullOcc full_valid)
  have hs : Function.Surjective (singleToEmpty A) :=
    ((Nat.bijective_iff_injective_and_card (singleToEmpty A)).2
      ⟨singleToEmpty_injective A hD,(hk singleOcc single_valid).trans hE.symm⟩).2
  have matchE (u : EmptyActive A) : ∃ o,A.adj u.val o ∧ A.occ o=1 := by
    obtain ⟨h,hh⟩ := hs u
    have e : h.val (1,0)=u.val := congrArg Subtype.val hh
    exact ⟨h.val (0,0),e ▸ A.symmetric (h.property.1 (0,0)).1,h.property.2 _⟩
  let partner (u : EmptyActive A) : Occupied A :=
    ⟨Classical.choose (matchE u),(Classical.choose_spec (matchE u)).2⟩
  have ha (u : EmptyActive A) : A.adj u.val (partner u).val :=
    (Classical.choose_spec (matchE u)).1
  have hi : Function.Injective partner := by
    intro u v h
    apply Subtype.ext
    have e := congrArg Subtype.val h
    have hv := A.symmetric (ha v)
    rw [←e] at hv
    exact hD _ _ _ (A.symmetric (ha u)) hv (u.property.1.trans v.property.1.symm)
  have hp : Function.Surjective partner :=
    ((Nat.bijective_iff_injective_and_card partner).2 ⟨hi,hE.trans hO.symm⟩).2
  intro u hu
  have he : ∃ v,A.adj u v ∧ A.occ v=0 := by
    obtain ⟨v,hv⟩ := reduced_neighbour A hR u
    by_cases hv0 : A.occ v=0
    · exact ⟨v,hv,hv0⟩
    · have hv1 := bit_not_zero hv0
      obtain ⟨u',he⟩ := hp ⟨v,hv1⟩
      have e : (partner u').val=v := congrArg Subtype.val he
      have h' := A.symmetric (ha u')
      rw [e] at h'
      have eq := hD v u u'.val (A.symmetric hv) h' (hu.trans u'.property.1.symm)
      rw [eq]
      exact u'.property.2
  exact ⟨he,matchE ⟨u,hu,he⟩⟩

end Paper.HeightModel
