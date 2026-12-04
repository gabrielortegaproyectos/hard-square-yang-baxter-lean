import Paper.Prelude

namespace Paper.Height

/-- The two canonical height lifts of an occupation pattern on a bipartite
    vertex set, encoded as (height parity, occupation). -/
def occupationLift {V : Type*} (π x : V → Fin 2) (t : Fin 2) :
    V → Fin 2 × Fin 2 :=
  fun v => (π v + t, x v)

@[simp] theorem occupationLift_occ {V : Type*} (π x : V → Fin 2)
    (t : Fin 2) (v : V) : (occupationLift π x t v).2 = x v := rfl

private theorem opposite_add (a t : Fin 2) :
    (1 - a) + t = 1 - (a + t) := by
  fin_cases a <;> fin_cases t <;> decide

/-- The A₄ path constraint in parity/occupation coordinates. -/
def a4Edge (h k : Fin 2 × Fin 2) : Prop :=
  k.1 = 1 - h.1 ∧ ¬(h.2 = 1 ∧ k.2 = 1)

/-- Every hard-core occupation pattern on a two-coloured graph has two
    candidate lifts whose adjacent heights follow the A₄ path. -/
theorem occupationLift_edge {V : Type*} (π x : V → Fin 2)
    (E : V → V → Prop)
    (hπ : ∀ u v, E u v → π v = 1 - π u)
    (hx : ∀ u v, E u v → ¬(x u = 1 ∧ x v = 1))
    (t : Fin 2) (u v : V) (hE : E u v) :
    a4Edge (occupationLift π x t u) (occupationLift π x t v) := by
  constructor
  · change π v + t = 1 - (π u + t)
    rw [hπ u v hE]
    exact opposite_add (π u) t
  · exact hx u v hE

private theorem different_shifts (a : Fin 2) :
    a + (0 : Fin 2) ≠ a + 1 := by
  fin_cases a <;> decide

/-- The two canonical lifts are distinct as height configurations whenever
    the base has at least one vertex. Completeness of the fibre is the next theorem. -/
theorem occupationLifts_distinct {V : Type*} [Nonempty V]
    (π x : V → Fin 2) :
    occupationLift π x 0 ≠ occupationLift π x 1 := by
  intro h
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv := congrArg (fun f : V → Fin 2 × Fin 2 => (f v).1) h
  exact (different_shifts (π v)) hv


private theorem bit_add_sub (a b : Fin 2) : a = b + (a - b) := by
  fin_cases a <;> fin_cases b <;> decide

/-- On any graph reachable from a root, the two canonical A₄ lifts exhaust
    the heights with the given occupations and alternating parity along edges.
    Torus connectivity and its two-colouring are separate geometric facts. -/
theorem occupationLift_complete_of_reachable {V : Type*}
    (E : V → V → Prop) (root : V) (π x : V → Fin 2)
    (hπ : ∀ u v, E u v → π v = 1 - π u)
    (reach : ∀ v, Relation.ReflTransGen E root v)
    (h : V → Fin 2 × Fin 2)
    (hocc : ∀ v, (h v).2 = x v)
    (hadj : ∀ u v, E u v → (h v).1 = 1 - (h u).1) :
    ∃ t : Fin 2, h = occupationLift π x t := by
  let t : Fin 2 := (h root).1 - π root
  have hroot : (h root).1 = π root + t :=
    bit_add_sub (h root).1 (π root)
  have step (u v : V) (huv : E u v)
      (hu : (h u).1 = π u + t) : (h v).1 = π v + t := by
    calc
      (h v).1 = 1 - (h u).1 := hadj u v huv
      _ = 1 - (π u + t) := by rw [hu]
      _ = (1 - π u) + t := (opposite_add (π u) t).symm
      _ = π v + t := by rw [hπ u v huv]
  have hparity (v : V) : (h v).1 = π v + t := by
    have hpath : Relation.ReflTransGen E root v := reach v
    induction hpath with
    | refl => exact hroot
    | tail _ hE ih => exact step _ _ hE ih
  refine ⟨t, ?_⟩
  funext v
  apply Prod.ext
  · exact hparity v
  · exact hocc v

end Paper.Height
