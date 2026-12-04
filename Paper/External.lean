import Paper.Prelude

/-!
# External results

Empty on purpose: the formalization assumes no result beyond Lean and Mathlib.
No `axiom` is declared anywhere in `Paper`, and the main theorems depend only on
`propext`, `Classical.choice` and `Quot.sound` (checked by `scripts/PrintAxioms.lean`
in continuous integration). Results the paper cites from the literature
(Baxter's solution of hard hexagons, the RSOS models of Andrews, Baxter and
Forrester) are not assumed: the proofs of Theorems 1 and 2 do not use them, and
the RSOS identities of Example 2.7 are proved here from the explicit weights.
-/
