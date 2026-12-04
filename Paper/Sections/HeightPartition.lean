import Paper.Sections.ReducedObstruction

namespace Paper.HeightModel

/-- Connected component of a height, as a set of vertices of the original graph. -/
def reachSet {H : Type*} (A : Alphabet H) (a : H) : Set H :=
  {b | Relation.ReflTransGen A.adj a b}

/-- Reachability is symmetric since the alphabet is undirected. -/
theorem reach_symm {H : Type*} (A : Alphabet H) {a b : H}
    (h : Relation.ReflTransGen A.adj a b) : Relation.ReflTransGen A.adj b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hxy ih =>
    exact (Relation.ReflTransGen.single (A.symmetric hxy)).trans ih

theorem reachSet_eq_of_mem {H : Type*} (A : Alphabet H) {a b : H}
    (h : b ∈ reachSet A a) : reachSet A a = reachSet A b := by
  ext c
  change Relation.ReflTransGen A.adj a c ↔ Relation.ReflTransGen A.adj b c
  exact ⟨fun hc => (reach_symm A h).trans hc, fun hc => h.trans hc⟩

theorem reachSets_eq_or_disjoint {H : Type*} (A : Alphabet H) (a b : H) :
    reachSet A a = reachSet A b ∨ Disjoint (reachSet A a) (reachSet A b) := by
  by_cases h : b ∈ reachSet A a
  · exact Or.inl (reachSet_eq_of_mem A h)
  · right
    apply Set.disjoint_left.mpr
    intro c hc hd
    exact h (hc.trans (reach_symm A hd))

theorem binary_connected : Connected binaryAlphabet := by
  intro a b
  fin_cases a <;> fin_cases b
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (by simp [binaryAlphabet])
  · exact Relation.ReflTransGen.single (by simp [binaryAlphabet])
  · exact Relation.ReflTransGen.refl

theorem four_connected : Connected fourAlphabet := by
  have h01 : fourAlphabet.adj (0,0) (1,0) := by simp [fourAlphabet, Paper.Height.a4Edge]
  have h02 : fourAlphabet.adj (0,0) (1,1) := by simp [fourAlphabet, Paper.Height.a4Edge]
  have h13 : fourAlphabet.adj (1,0) (0,1) := by simp [fourAlphabet, Paper.Height.a4Edge]
  have hroot (a : Paper.FaceEquation.Bit × Paper.FaceEquation.Bit) :
      Relation.ReflTransGen fourAlphabet.adj (0,0) a := by
    rcases a with ⟨a,b⟩
    fin_cases a <;> fin_cases b
    · exact Relation.ReflTransGen.refl
    · exact (Relation.ReflTransGen.single h01).tail h13
    · exact Relation.ReflTransGen.single h01
    · exact Relation.ReflTransGen.single h02
  intro a b
  exact (reach_symm fourAlphabet (hroot a)).trans (hroot b)

theorem component_reachable {H J : Type*} {A : Alphabet H} {B : Alphabet J}
    (C : Component A B) {s t : J} (h : Relation.ReflTransGen B.adj s t) :
    Relation.ReflTransGen A.adj (C.emb s) (C.emb t) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hxy ih => exact ih.tail ((C.adj_iff x y).2 hxy)

theorem component_range_eq_reachSet {H J : Type*} {A : Alphabet H} {B : Alphabet J}
    (C : Component A B) (hc : Connected B) (t : J) :
    Set.range C.emb = reachSet A (C.emb t) := by
  ext b
  constructor
  · rintro ⟨q,rfl⟩
    exact component_reachable C (hc t q)
  · intro hb
    exact component_closed_reachable A B C t b hb

/-- Explicit disjoint-component classification: every vertex lies in a
canonical reachability class, each class is exactly the image of a closed
binary or A4 copy, and any two classes coincide or are disjoint. -/
theorem reduced_component_partition {H : Type*} [Fintype H] (A : Alphabet H)
    (hA : Encodes A) (hR : Reduced A) :
    (∀ a, a ∈ reachSet A a) ∧
    (∀ a b, reachSet A a = reachSet A b ∨ Disjoint (reachSet A a) (reachSet A b)) ∧
    (∀ a, (∃ C : Component A binaryAlphabet, Set.range C.emb = reachSet A a) ∨
      (∃ C : Component A fourAlphabet, Set.range C.emb = reachSet A a)) := by
  refine ⟨fun _ => Relation.ReflTransGen.refl, reachSets_eq_or_disjoint A, ?_⟩
  intro a
  rcases component_cover A hA hR a with ⟨C,t,ht⟩|⟨C,t,ht⟩
  · left
    exact ⟨C,ht ▸ component_range_eq_reachSet C binary_connected t⟩
  · right
    exact ⟨C,ht ▸ component_range_eq_reachSet C four_connected t⟩

end Paper.HeightModel
