import Paper.Sections.HeightModel
import Paper.Sections.HeightFibres

namespace Paper.HeightModel

open Paper.FaceEquation Paper.Height

/-- Seven test configurations. The translated copy is displaced by (3,1),
    with the second coordinate increasing downwards. All occupied coordinates
    are strictly positive, so no occupied site crosses a periodic seam. -/
def pattern : Fin 7 → List (ℕ × ℕ) :=
  ![[], [(1,1)], [(1,1),(4,2)], [(1,1),(2,2)],
    [(1,1),(2,2),(4,2),(5,3)], [(2,1),(1,2)],
    [(2,1),(1,2),(5,2),(4,3)]]

def occNat (k : Fin 7) (i j : ℕ) : Bit :=
  if (i,j) ∈ pattern k then 1 else 0

def probe {n : ℕ} (k : Fin 7) (v : Torus n) : Bit :=
  occNat k v.1.val v.2.val

theorem pattern_bounds (k : Fin 7) (i j : ℕ)
    (h : (i,j) ∈ pattern k) : 1 ≤ i ∧ i ≤ 5 ∧ 1 ≤ j ∧ j ≤ 3 := by
  fin_cases k <;> simp [pattern] at h <;> omega

theorem occNat_outside (k : Fin 7) (i j : ℕ)
    (h : i = 0 ∨ 6 ≤ i ∨ j = 0 ∨ 6 ≤ j) : occNat k i j = 0 := by
  unfold occNat
  split
  · have hb := pattern_bounds k i j ‹(i,j) ∈ pattern k›
    omega
  · rfl

theorem next_val {n : ℕ} (hn : 6 ≤ n+1) (i : Fin (n+1)) :
    (i+1).val = if i.val+1 < n+1 then i.val+1 else 0 := by
  rw [Fin.val_add, Fin.val_one']
  rw [Nat.mod_eq_of_lt (show 1 < n+1 by omega)]
  split
  · exact Nat.mod_eq_of_lt ‹i.val+1 < n+1›
  · have he : i.val+1=n+1 := by omega
    rw [he,Nat.mod_self]

theorem occNat_next_first {n : ℕ} (hn : 6 ≤ n+1) (k : Fin 7)
    (i : Fin (n+1)) (j : ℕ) :
    occNat k (i+1).val j = occNat k (i.val+1) j := by
  rw [next_val hn i]
  split
  · rfl
  · rw [occNat_outside k 0 j (Or.inl rfl),
      occNat_outside k (i.val+1) j (Or.inr (Or.inl (by omega)))]

theorem occNat_next_second {n : ℕ} (hn : 6 ≤ n+1) (k : Fin 7)
    (i : ℕ) (j : Fin (n+1)) :
    occNat k i (j+1).val = occNat k i (j.val+1) := by
  rw [next_val hn j]
  split
  · rfl
  · rw [occNat_outside k i 0 (Or.inr (Or.inr (Or.inl rfl))),
      occNat_outside k i (j.val+1) (Or.inr (Or.inr (Or.inr (by omega))))]

theorem pattern_no_right (k : Fin 7) (i j : ℕ) :
    ¬ ((i,j) ∈ pattern k ∧ (i+1,j) ∈ pattern k) := by
  intro h
  fin_cases k <;> simp [pattern] at h <;> omega

theorem pattern_no_down (k : Fin 7) (i j : ℕ) :
    ¬ ((i,j) ∈ pattern k ∧ (i,j+1) ∈ pattern k) := by
  intro h
  fin_cases k <;> simp [pattern] at h <;> omega

theorem probe_valid {n : ℕ} (hn : 6 ≤ n+1) (k : Fin 7) :
    HardCore (probe (n:=n) k) := by
  intro v
  constructor
  · change ¬ (occNat k v.1.val v.2.val=1 ∧ occNat k (v.1+1).val v.2.val=1)
    rw [occNat_next_first hn]
    simpa [occNat] using pattern_no_right k v.1.val v.2.val
  · change ¬ (occNat k v.1.val v.2.val=1 ∧ occNat k v.1.val (v.2+1).val=1)
    rw [occNat_next_second hn]
    simpa [occNat] using pattern_no_down k v.1.val v.2.val

def checkerNat (i j : ℕ) : Bit := ⟨(i+j)%2, Nat.mod_lt _ (by decide)⟩
def checker {n : ℕ} (v : Torus n) : Bit := checkerNat v.1.val v.2.val

theorem checker_right {n : ℕ} (hn : 6 ≤ n+1) (he : Even (n+1)) (v : Torus n) :
    checker (right v) = 1-checker v := by
  obtain ⟨m,hm⟩ := he
  have hval := next_val hn v.1
  change checkerNat (v.1+1).val v.2.val = 1-checkerNat v.1.val v.2.val
  rw [hval]
  split <;> apply Fin.ext
  all_goals simp [checkerNat, Fin.val_sub]
  all_goals omega

theorem checker_down {n : ℕ} (hn : 6 ≤ n+1) (he : Even (n+1)) (v : Torus n) :
    checker (down v) = 1-checker v := by
  obtain ⟨m,hm⟩ := he
  have hval := next_val hn v.2
  change checkerNat v.1.val (v.2+1).val = 1-checkerNat v.1.val v.2.val
  rw [hval]
  split <;> apply Fin.ext
  all_goals simp [checkerNat, Fin.val_sub]
  all_goals omega

private theorem shift_flip (a t : Bit) : (1-a)+t = 1-(a+t) := by
  fin_cases a <;> fin_cases t <;> decide

private theorem flip_flip (a : Bit) : 1-(1-a)=a := by
  fin_cases a <;> decide

def natFace {K : Type*} [Zero K] (w : Types K) (k : Fin 7) (t : Bit) (i j : ℕ) : K :=
  binary (w (checkerNat i j+t)) (occNat k i j) (occNat k (i+1) j)
    (occNat k i (j+1)) (occNat k (i+1) (j+1))

/-- Each physical face agrees with its non-wrapping local index calculation. -/
theorem probe_face {n : ℕ} (hn : 6 ≤ n+1) (he : Even (n+1))
    {K : Type*} [Zero K] (w : Types K) (k : Fin 7) (t : Bit) (v : Torus n) :
    let h := occupationLift checker (probe k) t
    lift w (h v) (h (right v)) (h (down v)) (h (diagonal v)) =
      natFace w k t v.1.val v.2.val := by
  have hr := checker_right hn he v
  have hd := checker_down hn he v
  have hdiag : checker (diagonal v) = checker v := by
    unfold diagonal
    rw [checker_down hn he,hr,flip_flip]
  dsimp only [occupationLift]
  rw [hr,hd,hdiag,shift_flip]
  simp only [lift, true_and, if_true]
  change binary (w (checker v+t)) (probe k v) (probe k (right v))
    (probe k (down v)) (probe k (diagonal v)) = _
  unfold probe natFace checker diagonal right down
  dsimp only
  simp only [occNat_next_first hn,occNat_next_second hn]

def smallEmbed {n : ℕ} (hn : 6 ≤ n+1) : Torus 5 ↪ Torus n where
  toFun v := (⟨v.1.val,lt_of_lt_of_le v.1.isLt hn⟩,
    ⟨v.2.val,lt_of_lt_of_le v.2.isLt hn⟩)
  inj' := by
    intro a b h
    apply Prod.ext
    · exact Fin.ext (congrArg (fun v : Torus n => v.1.val) h)
    · exact Fin.ext (congrArg (fun v : Torus n => v.2.val) h)

theorem outside_small {n : ℕ} (hn : 6 ≤ n+1) (v : Torus n)
    (h : v ∉ Finset.univ.map (smallEmbed hn)) :
    6 ≤ v.1.val ∨ 6 ≤ v.2.val := by
  by_contra hh
  push Not at hh
  apply h
  apply Finset.mem_map.mpr
  refine ⟨(⟨v.1.val,hh.1⟩,⟨v.2.val,hh.2⟩),Finset.mem_univ _,?_⟩
  apply Prod.ext <;> apply Fin.ext <;> rfl

theorem natFace_outside {K : Type*} [CommMonoidWithZero K]
    (w : Types K) (hw : ∀ t, w t 0=1) (k : Fin 7) (t : Bit) (i j : ℕ)
    (h : 6 ≤ i ∨ 6 ≤ j) : natFace w k t i j = 1 := by
  have h1 : occNat k i j = 0 := occNat_outside _ _ _ (by omega)
  have h2 : occNat k (i+1) j = 0 := occNat_outside _ _ _ (by omega)
  have h3 : occNat k i (j+1)=0 := occNat_outside _ _ _ (by omega)
  have h4 : occNat k (i+1) (j+1)=0 := occNat_outside _ _ _ (by omega)
  rw [natFace,h1,h2,h3,h4]
  exact hw _

/-- Reduce every normalized probe on every sufficiently large even torus
    to a fixed 6 by 6 finite product, not a hypothesis about probe weights. -/
theorem probe_product_small {n : ℕ} (hn : 6 ≤ n+1) (he : Even (n+1))
    {K : Type*} [CommMonoidWithZero K] (w : Types K) (hw : ∀ t, w t 0=1)
    (k : Fin 7) (t : Bit) :
    faceProduct (lift w) (occupationLift checker (probe (n:=n) k) t) =
      ∏ v : Torus 5, natFace w k t v.1.val v.2.val := by
  classical
  unfold faceProduct
  simp_rw [probe_face hn he]
  let e := smallEmbed hn
  calc
    (∏ v : Torus n, natFace w k t v.1.val v.2.val) = ∏ v ∈ Finset.univ.map e, natFace w k t v.1.val v.2.val := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro v _ hv
      exact natFace_outside w hw k t _ _ (outside_small hn v hv)
    _ = ∏ v : Torus 5, natFace w k t v.1.val v.2.val := by
      rw [Finset.prod_map]
      apply Finset.prod_congr rfl
      intro v _
      rfl

def expectedCount : Fin 7 → ℕ := ![0,1,2,2,4,2,4]

theorem probe_count {n : ℕ} (hn : 6 ≤ n+1) (k : Fin 7) :
    OccupiedCount (probe (n:=n) k) = expectedCount k := by
  classical
  unfold OccupiedCount
  let e := smallEmbed hn
  calc
    (∑ v : Torus n, (probe (n:=n) k v).val) = ∑ v ∈ Finset.univ.map e, (probe (n:=n) k v).val := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv
      unfold probe
      rw [occNat_outside _ _ _ (by have h := outside_small hn v hv; omega)]
      rfl
    _ = ∑ v : Torus 5, (probe (n:=5) k v).val := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro v _
      rfl
    _ = _ := by fin_cases k <;> decide

end Paper.HeightModel
