import Paper.Sections.HeightPresentationComplete
import Paper.Sections.AnalyticObstruction

namespace Paper.HeightModel

open Paper.FaceEquation Paper.AnalyticObstruction

def corners : Fin 7 → Bit × Bit × Bit × Bit :=
  ![(0,0,0,0),(0,0,0,1),(0,0,1,0),(0,1,0,0),
    (0,1,1,0),(1,0,0,0),(1,0,0,1)]

def readBinary {K : Type*} (W : Weight Bit K) : BinaryWeights K :=
  fun i=>W (corners i).1 (corners i).2.1 (corners i).2.2.1 (corners i).2.2.2

def readFour {K : Type*} (W : Weight (Bit×Bit) K) : Types K :=
  fun t i=>W (t,(corners i).1) (1-t,(corners i).2.1)
    (1-t,(corners i).2.2.1) (t,(corners i).2.2.2)

theorem binary_reconstruct {K : Type*} [Zero K] (W : Weight Bit K)
    (h : Supported binaryAlphabet W) : binary (readBinary W)=W := by
  funext a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
  all_goals first | rfl | symm; apply h; simp [Admissible,binaryAlphabet]

set_option maxHeartbeats 4000000 in
theorem four_reconstruct {K : Type*} [Zero K] (W : Weight (Bit×Bit) K)
    (h : Supported fourAlphabet W) : lift (readFour W)=W := by
  funext a b c d
  rcases a with ⟨ta,a⟩
  rcases b with ⟨tb,b⟩
  rcases c with ⟨tc,c⟩
  rcases d with ⟨td,d⟩
  fin_cases ta <;> fin_cases tb <;> fin_cases tc <;> fin_cases td <;>
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
  all_goals first | rfl | symm; apply h; simp [Admissible,fourAlphabet,Paper.Height.a4Edge]

/-- Theorem 3.4 on the binary alphabet, stated on the original supported
    face functions and the genuine presentation / fibre-sum predicates. -/
theorem no_binary_analytic_presentation {U : Set ℂ}
    (W : ℂ→ℂ→Weight Bit ℂ) (hW : AnalyticFamily binaryAlphabet U W)
    {p r : ℂ} (hp : p∈U) (hr : r∈U) (z : ℂ)
    (h : Presents binaryAlphabet (W p r) z ∨
      ∃ n, 6≤n+1 ∧ Even (n+1) ∧ FibrePresents binaryAlphabet (W p r) n z) : False := by
  let w : ℂ→ℂ→BinaryWeights ℂ := fun u v=>readBinary (W u v)
  have hrec (u : ℂ) (hu : u∈U) (v : ℂ) (hv : v∈U) :
      binary (w u v)=W u v := binary_reconstruct _ (hW.2.2.2.1 u hu v hv)
  have hA : ∀ i, AnalyticOnNhd ℂ (fun (x : ℂ × ℂ) => w x.1 x.2 i) (U ×ˢ U) := by
    intro i
    exact hW.2.2.1 _ _ _ _
  have hloc : ∀ a∈U, ∀ b∈U, ∀ c∈U, ∃ ρ : ℂ, ρ≠0 ∧
      FYB (binary (w a b)) (binary (w a c)) (binary (w b c)) ρ := by
    intro a ha b hb c hc
    obtain ⟨ρ,hρ,hq⟩ := hW.2.2.2.2 a ha b hb c hc
    exact ⟨ρ,hρ,by rw [hrec a ha b hb,hrec a ha c hc,hrec b hb c hc]; exact hq⟩
  have hmid : PureBinary (w p r) z := by
    rcases h with hP|⟨n,hn,he,hF⟩
    · apply presents_binary_pure
      rw [hrec p hp r hr]
      exact hP
    · apply fibre_binary_pure hn he
      rw [hrec p hp r hr]
      exact hF
  obtain ⟨s,A,B,C,D,hs,h1,h2,h3,h4,_,hm⟩ := hmid
  exact no_binary_family_through_pure hW.2.1 w hA hloc hp hr h1 h2 h3 h4 hs hm

/-- Theorem 3.4 on A4: full original height equation, arbitrary complex
    nonzero activity, and the actual fibre sum of any one even torus L≥6. -/
theorem no_four_analytic_presentation {U : Set ℂ}
    (W : ℂ→ℂ→Weight (Bit×Bit) ℂ) (hW : AnalyticFamily fourAlphabet U W)
    {p r : ℂ} (hp : p∈U) (hr : r∈U) (z : ℂ)
    (h : Presents fourAlphabet (W p r) z ∨
      ∃ n, 6≤n+1 ∧ Even (n+1) ∧ FibrePresents fourAlphabet (W p r) n z) : False := by
  let w : ℂ→ℂ→Types ℂ := fun u v=>readFour (W u v)
  have hrec (u : ℂ) (hu : u∈U) (v : ℂ) (hv : v∈U) :
      lift (w u v)=W u v := four_reconstruct _ (hW.2.2.2.1 u hu v hv)
  have hA : ∀ t i, AnalyticOnNhd ℂ (fun (x : ℂ × ℂ) => w x.1 x.2 t i) (U ×ˢ U) := by
    intro t i
    exact hW.2.2.1 _ _ _ _
  have hloc : ∀ a∈U, ∀ b∈U, ∀ c∈U, ∃ ρ : ℂ, ρ≠0 ∧
      FYB (lift (w a b)) (lift (w a c)) (lift (w b c)) ρ := by
    intro a ha b hb c hc
    obtain ⟨ρ,hρ,hq⟩ := hW.2.2.2.2 a ha b hb c hc
    exact ⟨ρ,hρ,by rw [hrec a ha b hb,hrec a ha c hc,hrec b hb c hc]; exact hq⟩
  have hmid : PureStaggered (w p r) z := by
    rcases h with hP|⟨n,hn,he,hF⟩
    · apply presents_four_pure
      rw [hrec p hp r hr]
      exact hP
    · apply fibre_sums_pure hn he
      rw [hrec p hp r hr]
      exact hF
  obtain ⟨s,A,B,C,D,hn,_,hm⟩ := hmid
  exact no_height_family_through_pure hW.2.1 w hA hloc hp hr
    (fun t=>(hn t).2.1) (fun t=>(hn t).2.2.1) (fun t=>(hn t).2.2.2.1)
    (fun t=>(hn t).2.2.2.2) (fun t=>(hn t).1) hm

end Paper.HeightModel
