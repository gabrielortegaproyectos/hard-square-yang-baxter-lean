import Paper.Sections.HeightMainTheorem
import Paper.Sections.HeightComponents

namespace Paper.HeightModel

open Paper.FaceEquation

def restrictWeight {H J K : Type*} {A : Alphabet H} {B : Alphabet J}
    (C : Component A B) (W : Weight H K) : Weight J K :=
  fun a b c d=>W (C.emb a) (C.emb b) (C.emb c) (C.emb d)

theorem restrict_supported {H J K : Type*} [Zero K] {A : Alphabet H} {B : Alphabet J}
    (C : Component A B) (W : Weight H K) (hW : Supported A W) :
    Supported B (restrictWeight C W) := by
  intro a b c d h
  apply hW
  intro he
  exact h ⟨(C.adj_iff a b).1 he.1,(C.adj_iff a c).1 he.2.1,
    (C.adj_iff b d).1 he.2.2.1,(C.adj_iff c d).1 he.2.2.2⟩

/-- No term of the original boundary equation can have its internal height
    outside the closed component. The scalar factor stays unchanged. -/
theorem restrict_fyb {H J K : Type*} [Fintype H] [Fintype J] [CommSemiring K]
    {A : Alphabet H} {B : Alphabet J} (C : Component A B)
    (P Q R : Weight H K) (hP : Supported A P) (hR : Supported A R)
    (ρ : K) (h : FYB P Q R ρ) :
    FYB (restrictWeight C P) (restrictWeight C Q) (restrictWeight C R) ρ := by
  classical
  intro a b c d e f
  let L : H→K := fun g=>P (C.emb f) g (C.emb a) (C.emb b) *
    Q (C.emb e) (C.emb d) (C.emb f) g * R (C.emb d) (C.emb c) g (C.emb b)
  let S : H→K := fun g=>R (C.emb e) g (C.emb f) (C.emb a) *
    Q g (C.emb c) (C.emb a) (C.emb b) * P (C.emb e) (C.emb d) g (C.emb c)
  have hOut (x : J) (g : H) (hg : g∉Finset.univ.map C.emb) : ¬A.adj (C.emb x) g := by
    intro he
    obtain ⟨y,hy⟩ := C.closed x g he
    exact hg (Finset.mem_map.mpr ⟨y,Finset.mem_univ _,hy⟩)
  have hL : (∑ g : J,L (C.emb g))=∑ g : H,L g := by
    rw [←Finset.sum_map]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro g _ hg
    have hz : P (C.emb f) g (C.emb a) (C.emb b)=0 :=
      hP _ _ _ _ (fun he=>hOut f g hg he.1)
    simp [L,hz]
  have hS : (∑ g : J,S (C.emb g))=∑ g : H,S g := by
    rw [←Finset.sum_map]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro g _ hg
    have hz : R (C.emb e) g (C.emb f) (C.emb a)=0 :=
      hR _ _ _ _ (fun he=>hOut e g hg he.1)
    simp [S,hz]
  change (∑ g : J,L (C.emb g))=ρ*∑ g : J,S (C.emb g)
  rw [hL,hS]
  exact h (C.emb a) (C.emb b) (C.emb c) (C.emb d) (C.emb e) (C.emb f)

theorem restrict_analytic {H J : Type*} [Fintype H] [Fintype J]
    {A : Alphabet H} {B : Alphabet J} (C : Component A B)
    {U : Set ℂ} (W : ℂ→ℂ→Weight H ℂ) (hW : AnalyticFamily A U W) :
    AnalyticFamily B U (fun u v=>restrictWeight C (W u v)) := by
  obtain ⟨hopen,hconn,hana,hsupp,heq⟩ := hW
  refine ⟨hopen,hconn,?_,?_,?_⟩
  · intro a b c d
    exact hana (C.emb a) (C.emb b) (C.emb c) (C.emb d)
  · intro u hu v hv
    exact restrict_supported C _ (hsupp u hu v hv)
  · intro p hp q hq r hr
    obtain ⟨ρ,hρ,he⟩ := heq p hp q hq r hr
    exact ⟨ρ,hρ,restrict_fyb C _ _ _ (hsupp p hp q hq) (hsupp q hq r hr) ρ he⟩

/-- Pointwise presentations restrict with exactly the same scale and activity;
    the corresponding statement is deliberately not asserted for fibre sums. -/
theorem restrict_presents {H J K : Type*} [Field K]
    {A : Alphabet H} {B : Alphabet J} (C : Component A B)
    (W : Weight H K) (z : K) (h : Presents A W z) :
    Presents B (restrictWeight C W) z := by
  obtain ⟨hz,c,hc,hp⟩ := h
  refine ⟨hz,c,hc,?_⟩
  intro n hn x hx
  let y : Torus n→H := C.emb ∘ x
  have hy : Valid A y := by
    intro v
    exact ⟨(C.adj_iff _ _).2 (hx v).1,(C.adj_iff _ _).2 (hx v).2⟩
  have ho : A.occ ∘ y=B.occ ∘ x := by
    funext v
    exact C.occ_eq (x v)
  have h := hp n hn y hy
  rw [ho] at h
  exact h

theorem encodes_nonempty {H : Type*} [Fintype H] (A : Alphabet H) (hA : Encodes A) :
    Nonempty H := by
  obtain ⟨_,kappa,K,hK⟩ := hA
  have hk := hK 5 (by exact ⟨by decide, ⟨3, rfl⟩⟩)
  have he : 0<Nat.card (Fibre A emptyOcc) := by rw [hk.2.2 emptyOcc empty_valid]; omega
  obtain ⟨h⟩ := (Nat.card_pos_iff.mp he).1
  exact ⟨h.val (0,0)⟩

/-- Corollary 5.2 for arbitrary reduced encodings, without a hidden
    connectedness assumption or a fibre-sum statement for disconnected unions. -/
theorem no_reduced_analytic_presentation {H : Type*} [Fintype H]
    (A : Alphabet H) (hA : Encodes A) (hR : Reduced A) {U : Set ℂ}
    (W : ℂ→ℂ→Weight H ℂ) (hW : AnalyticFamily A U W)
    {p r : ℂ} (hp : p∈U) (hr : r∈U) (z : ℂ) (h : Presents A (W p r) z) : False := by
  obtain ⟨a⟩ := encodes_nonempty A hA
  rcases component_cover A hA hR a with ⟨C,t,ht⟩|⟨C,t,ht⟩
  · exact no_binary_analytic_presentation (fun u v=>restrictWeight C (W u v))
      (restrict_analytic C W hW) hp hr z (Or.inl (restrict_presents C _ z h))
  · exact no_four_analytic_presentation (fun u v=>restrictWeight C (W u v))
      (restrict_analytic C W hW) hp hr z (Or.inl (restrict_presents C _ z h))

theorem connected_classification_full {H : Type*} [Fintype H]
    (A : Alphabet H) (hA : Encodes A) (hR : Reduced A) (hC : Connected A) :
    Nonempty (AlphabetIso A binaryAlphabet) ∨ Nonempty (AlphabetIso A fourAlphabet) := by
  letI : Nonempty H := encodes_nonempty A hA
  exact connected_classification A hA hR hC

end Paper.HeightModel
