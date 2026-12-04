import Paper.Sections.HeightClassification

namespace Paper.HeightModel

open Paper.FaceEquation

/-- An occupation-preserving induced subalphabet with no edge leaving its image. -/
structure Component {H J : Type*} (A : Alphabet H) (B : Alphabet J) where
  emb : J ↪ H
  occ_eq : ∀ a, A.occ (emb a)=B.occ a
  adj_iff : ∀ a b, A.adj (emb a) (emb b) ↔ B.adj a b
  closed : ∀ a b, A.adj (emb a) b → ∃ c, emb c=b

private theorem bit_eq_one_of_ne_zero {t : Bit} (ht : t≠0) : t=1 := by
  fin_cases t
  · exact False.elim (ht rfl)
  · rfl

private theorem different_occ {H : Type*} {A : Alphabet H} {u o : H}
    (hu : A.occ u=0) (ho : A.occ o=1) : u≠o := by
  intro h
  rw [h,ho] at hu
  exact one_ne_zero hu

private def binaryMap {H : Type*} (u o : H) (t : Bit) : H :=
  if t=0 then u else o

private def fourMap {H : Type*} (u o v p : H) (t : Bit×Bit) : H :=
  if t.1=0 then (if t.2=0 then u else p) else (if t.2=0 then v else o)

/-- Empty loop plus its unique occupied partner gives a closed binary component. -/
def binaryComponent {H : Type*} (A : Alphabet H) (hD : Deterministic A)
    (hc : ∀ a b, A.adj a b → ¬(A.occ a=1 ∧ A.occ b=1))
    (u o : H) (hu : A.occ u=0) (ho : A.occ o=1)
    (huu : A.adj u u) (huo : A.adj u o) : Component A binaryAlphabet := by
  have hou := A.symmetric huo
  have hne : u≠o := different_occ hu ho
  have hne' : o≠u := Ne.symm hne
  have hoo : ¬A.adj o o := fun h=>hc _ _ h ⟨ho,ho⟩
  refine ⟨⟨binaryMap u o,?_⟩,?_,?_,?_⟩
  · intro a b h
    fin_cases a <;> fin_cases b
    all_goals simp [binaryMap,hne,hne'] at h ⊢
  · intro a
    fin_cases a <;> simp [binaryMap,binaryAlphabet,hu,ho]
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [binaryMap,binaryAlphabet,huu,huo,hou,hoo]
  · intro a b h
    fin_cases a
    · change A.adj u b at h
      by_cases hb : A.occ b=0
      · exact ⟨0,hD u u b huu h (hu.trans hb.symm)⟩
      · exact ⟨1,hD u o b huo h (ho.trans (bit_eq_one_of_ne_zero hb).symm)⟩
    · change A.adj o b at h
      have hb : A.occ b=0 := by
        by_contra hne
        exact hc _ _ h ⟨ho,bit_eq_one_of_ne_zero hne⟩
      exact ⟨0,hD o u b hou h (hu.trans hb.symm)⟩

set_option maxHeartbeats 4000000 in
/-- An edge between two distinct empty heights, with both occupied partners,
    gives a closed A4 path. -/
def fourComponent {H : Type*} (A : Alphabet H) (hD : Deterministic A)
    (hc : ∀ a b, A.adj a b → ¬(A.occ a=1 ∧ A.occ b=1))
    (u o v p : H) (hu : A.occ u=0) (ho : A.occ o=1)
    (hv : A.occ v=0) (hp : A.occ p=1)
    (huv : A.adj u v) (hne : u≠v)
    (huo : A.adj u o) (hvp : A.adj v p) : Component A fourAlphabet := by
  have hvu := A.symmetric huv
  have hou := A.symmetric huo
  have hpv := A.symmetric hvp
  have hne' := Ne.symm hne
  have hop : o≠p := by
    intro e
    rw [←e] at hpv
    exact hne (hD o u v hou hpv (hu.trans hv.symm))
  have hpo := Ne.symm hop
  have huo' : u≠o := different_occ hu ho
  have hou' := Ne.symm huo'
  have hup' : u≠p := different_occ hu hp
  have hpu' := Ne.symm hup'
  have hvo' : v≠o := different_occ hv ho
  have hov' := Ne.symm hvo'
  have hvp' : v≠p := different_occ hv hp
  have hpv' := Ne.symm hvp'
  have huu : ¬A.adj u u := fun h=>hne (hD u u v h huv (hu.trans hv.symm))
  have hvv : ¬A.adj v v := fun h=>hne (hD v u v hvu h (hu.trans hv.symm))
  have hup : ¬A.adj u p := fun h=>hop (hD u o p huo h (ho.trans hp.symm))
  have hpu : ¬A.adj p u := fun h=>hup (A.symmetric h)
  have hvo : ¬A.adj v o := fun h=>hop (hD v o p h hvp (ho.trans hp.symm))
  have hov : ¬A.adj o v := fun h=>hvo (A.symmetric h)
  have hoo : ¬A.adj o o := fun h=>hc _ _ h ⟨ho,ho⟩
  have hpp : ¬A.adj p p := fun h=>hc _ _ h ⟨hp,hp⟩
  have hop' : ¬A.adj o p := fun h=>hc _ _ h ⟨ho,hp⟩
  have hpo' : ¬A.adj p o := fun h=>hc _ _ h ⟨hp,ho⟩
  refine ⟨⟨fourMap u o v p,?_⟩,?_,?_,?_⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
    all_goals simp [fourMap,hne,hne',hop,hpo,huo',hou',hup',hpu',hvo',hov',hvp',hpv'] at h ⊢
  · rintro ⟨a,b⟩
    fin_cases a <;> fin_cases b <;> simp [fourMap,fourAlphabet,hu,ho,hv,hp]
  · rintro ⟨a,b⟩ ⟨c,d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [fourMap,fourAlphabet,Paper.Height.a4Edge,huv,hvu,huo,hou,hvp,hpv,
        huu,hvv,hup,hpu,hvo,hov,hoo,hpp,hop',hpo']
  · rintro ⟨a,b⟩ q h
    fin_cases a <;> fin_cases b
    · change A.adj u q at h
      by_cases hq : A.occ q=0
      · exact ⟨(1,0),hD u v q huv h (hv.trans hq.symm)⟩
      · exact ⟨(1,1),hD u o q huo h (ho.trans (bit_eq_one_of_ne_zero hq).symm)⟩
    · change A.adj p q at h
      have hq : A.occ q=0 := by
        by_contra hne
        exact hc _ _ h ⟨hp,bit_eq_one_of_ne_zero hne⟩
      exact ⟨(1,0),hD p v q hpv h (hv.trans hq.symm)⟩
    · change A.adj v q at h
      by_cases hq : A.occ q=0
      · exact ⟨(0,0),hD v u q hvu h (hu.trans hq.symm)⟩
      · exact ⟨(0,1),hD v p q hvp h (hp.trans (bit_eq_one_of_ne_zero hq).symm)⟩
    · change A.adj o q at h
      have hq : A.occ q=0 := by
        by_contra hne
        exact hc _ _ h ⟨ho,bit_eq_one_of_ne_zero hne⟩
      exact ⟨(0,0),hD o u q hou h (hu.trans hq.symm)⟩

def HasBinaryComponent {H : Type*} (A : Alphabet H) (a : H) : Prop :=
  ∃ C : Component A binaryAlphabet, ∃ t, C.emb t=a

def HasFourComponent {H : Type*} (A : Alphabet H) (a : H) : Prop :=
  ∃ C : Component A fourAlphabet, ∃ t, C.emb t=a

theorem empty_component {H : Type*} [Fintype H] (A : Alphabet H)
    (hA : Encodes A) (hR : Reduced A) (u : H) (hu : A.occ u=0) :
    HasBinaryComponent A u ∨ HasFourComponent A u := by
  classical
  have hD := no_branching A hA
  obtain ⟨⟨v,huv,hv⟩,⟨o,huo,ho⟩⟩ := all_matched A hA hR u hu
  by_cases e : u=v
  · left
    have huu : A.adj u u := e.symm ▸ huv
    exact ⟨binaryComponent A hD hA.1 u o hu ho huu huo,0,rfl⟩
  · right
    obtain ⟨_,⟨p,hvp,hp⟩⟩ := all_matched A hA hR v hv
    exact ⟨fourComponent A hD hA.1 u o v p hu ho hv hp huv e huo hvp,(0,0),rfl⟩

/-- Every height belongs to a closed induced binary or A4 component.
    No choice of a global connected alphabet is assumed. -/
theorem component_cover {H : Type*} [Fintype H] (A : Alphabet H)
    (hA : Encodes A) (hR : Reduced A) (a : H) :
    HasBinaryComponent A a ∨ HasFourComponent A a := by
  by_cases ha : A.occ a=0
  · exact empty_component A hA hR a ha
  · obtain ⟨u,hau⟩ := reduced_neighbour A hR a
    have hu : A.occ u=0 := by
      by_contra h
      exact hA.1 _ _ hau ⟨bit_eq_one_of_ne_zero ha,bit_eq_one_of_ne_zero h⟩
    rcases empty_component A hA hR u hu with ⟨C,t,ht⟩|⟨C,t,ht⟩
    · left
      have h : A.adj (C.emb t) a := ht.symm ▸ A.symmetric hau
      obtain ⟨q,hq⟩ := C.closed t a h
      exact ⟨C,q,hq⟩
    · right
      have h : A.adj (C.emb t) a := ht.symm ▸ A.symmetric hau
      obtain ⟨q,hq⟩ := C.closed t a h
      exact ⟨C,q,hq⟩

theorem component_closed_reachable {H J : Type*} (A : Alphabet H) (B : Alphabet J)
    (C : Component A B) (t : J) (b : H)
    (h : Relation.ReflTransGen A.adj (C.emb t) b) : ∃ q,C.emb q=b := by
  induction h with
  | refl => exact ⟨t,rfl⟩
  | @tail a b _ hab ih =>
    obtain ⟨q,hq⟩ := ih
    exact C.closed q b (hq.symm ▸ hab)

/-- Connected case of Theorem 2: a closed component is surjective. -/
theorem component_surjective {H J : Type*} [Nonempty J] (A : Alphabet H) (B : Alphabet J)
    (C : Component A B) (hC : Connected A) : Function.Surjective C.emb := by
  intro b
  obtain ⟨t⟩ := ‹Nonempty J›
  exact component_closed_reachable A B C t b (hC _ _)

structure AlphabetIso {H J : Type*} (A : Alphabet H) (B : Alphabet J) where
  equiv : J ≃ H
  occ_eq : ∀ t,A.occ (equiv t)=B.occ t
  adj_iff : ∀ t u,A.adj (equiv t) (equiv u) ↔ B.adj t u

noncomputable def componentIso {H J : Type*} [Nonempty J] (A : Alphabet H)
    (B : Alphabet J) (C : Component A B) (hC : Connected A) : AlphabetIso A B :=
  ⟨Equiv.ofBijective C.emb ⟨C.emb.injective,component_surjective A B C hC⟩,C.occ_eq,C.adj_iff⟩

theorem connected_classification {H : Type*} [Fintype H] [Nonempty H]
    (A : Alphabet H) (hA : Encodes A) (hR : Reduced A) (hC : Connected A) :
    Nonempty (AlphabetIso A binaryAlphabet) ∨ Nonempty (AlphabetIso A fourAlphabet) := by
  obtain ⟨a⟩ := ‹Nonempty H›
  rcases component_cover A hA hR a with ⟨C,_,_⟩|⟨C,_,_⟩
  · exact Or.inl ⟨componentIso A binaryAlphabet C hC⟩
  · exact Or.inr ⟨componentIso A fourAlphabet C hC⟩

end Paper.HeightModel
