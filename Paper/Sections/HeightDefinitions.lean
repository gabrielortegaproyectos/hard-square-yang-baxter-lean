import Paper.Sections.HeightModel

namespace Paper.HeightModel

open Paper.FaceEquation

/-- Face Yang–Baxter with a nonvanishing scalar, as in Definition 2.1. -/
def ScalarFYB {H K : Type*} [Fintype H] [CommSemiring K]
    (P Q R : Weight H K) (ρ : K) : Prop := ρ ≠ 0 ∧ FYB P Q R ρ

/-- A nonempty connected open domain, with the family conditions of Definition 2.2.
    The underlying AnalyticFamily predicate is convenient for local arguments. -/
def AnalyticYBFamily {H : Type*} [Fintype H] (A : Alphabet H) (U : Set ℂ)
    (W : ℂ → ℂ → Weight H ℂ) : Prop := U.Nonempty ∧ AnalyticFamily A U W

def PassesThrough {H : Type*} (U : Set ℂ)
    (W : ℂ → ℂ → Weight H ℂ) (Q : Weight H ℂ) : Prop :=
  ∃ p ∈ U, ∃ r ∈ U, W p r = Q

/-- Definition 2.5 is normalized (empty entry 1), unlike a scaled presentation. -/
def PureHardSquareFace {K : Type*} [Field K] (w : BinaryWeights K) (z : K) : Prop :=
  ∃ A B C D : K, A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0 ∧
    A * B * C * D = z ∧ w = pureFace A B C D

end Paper.HeightModel
