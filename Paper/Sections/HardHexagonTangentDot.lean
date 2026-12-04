import Paper.Sections.HardHexagonTangentCore

namespace Paper.Transfer

/-! Exact integer row and column certificates for the additive hard-hexagon
direction. The actual transfer and product-rule derivative are identified
with these tables in HardHexagonTangent. No native computation or untrusted
matrix identity is used in the proof. -/

/-- Recursive dot product on explicit lists; its connection with the finite
matrix sum is proved independently of the numerical certificates. -/
def hhDot : List ℤ → List ℤ → ℤ
  | a::as, b::bs => a*b + hhDot as bs
  | _, _ => 0

theorem hhDot_ofFn {n : ℕ} (f g : Fin n → ℤ) :
    hhDot (List.ofFn f) (List.ofFn g) = ∑ j, f j * g j := by
  induction n with
  | zero => simp [hhDot]
  | succ n ih =>
    simp only [List.ofFn_succ,hhDot,Fin.sum_univ_succ,ih]

theorem hhDot_append (a b c d : List ℤ) (h : a.length=c.length) :
    hhDot (a++b) (c++d) = hhDot a c + hhDot b d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => simp [hhDot]
    | cons y ys => simp at h
  | cons x xs ih =>
    cases c with
    | nil => simp at h
    | cons y ys =>
      have hs : xs.length=ys.length := by simpa using h
      simp only [List.cons_append,hhDot,ih ys hs]
      ring

theorem hhDot_zero_left (n : ℕ) (xs : List ℤ) :
    hhDot (List.replicate n 0) xs = 0 := by
  induction n generalizing xs with
  | zero => simp [hhDot]
  | succ n ih => cases xs <;> simp [List.replicate_succ,hhDot,ih]

theorem hhDot_zero_right (xs : List ℤ) (n : ℕ) :
    hhDot xs (List.replicate n 0) = 0 := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih => cases xs <;> simp [List.replicate_succ,hhDot,ih]

def hhBlock (p : Bool) (m : ℕ) (xs : List ℤ) : List ℤ :=
  if p then List.replicate m 0 ++ xs else xs ++ List.replicate m 0

theorem hhBlockDot (m : ℕ) (a b : List ℤ) (p q : Bool)
    (ha : a.length=m) (hb : b.length=m) :
    hhDot (hhBlock p m a) (hhBlock q m b) = if p=q then hhDot a b else 0 := by
  cases p <;> cases q
  · change hhDot (a++List.replicate m 0) (b++List.replicate m 0) = hhDot a b
    rw [hhDot_append _ _ _ _ (ha.trans hb.symm),hhDot_zero_left,add_zero]
  · change hhDot (a++List.replicate m 0) (List.replicate m 0++b) = 0
    rw [hhDot_append _ _ _ _ (by simpa using ha),hhDot_zero_right,hhDot_zero_left,zero_add]
  · change hhDot (List.replicate m 0++a) (b++List.replicate m 0) = 0
    rw [hhDot_append _ _ _ _ (by simpa using hb.symm),hhDot_zero_left,hhDot_zero_right,zero_add]
  · change hhDot (List.replicate m 0++a) (List.replicate m 0++b) = hhDot a b
    rw [hhDot_append _ _ _ _ rfl,hhDot_zero_left,zero_add]

def hhEmbed {m : ℕ} (hm : 0 < m) (f : Fin m → List ℤ) (i : Fin (m+m)) : List ℤ :=
  hhBlock (decide (i.val < m)) m (f ⟨i.val%m,Nat.mod_lt _ hm⟩)

theorem hhEmbedKernel {m : ℕ} (hm : 0 < m) (A B C D : Fin m → List ℤ)
    (hA : ∀ i,(A i).length=m) (hB : ∀ i,(B i).length=m)
    (hC : ∀ i,(C i).length=m) (hD : ∀ i,(D i).length=m)
    (h : ∀ i k, hhDot (A i) (D k) - hhDot (B i) (C k) = 0)
    (i k : Fin (m+m)) :
    hhDot (hhEmbed hm A i) (hhEmbed hm D k) -
      hhDot (hhEmbed hm B i) (hhEmbed hm C k) = 0 := by
  unfold hhEmbed
  rw [hhBlockDot _ _ _ _ _ (hA _) (hD _),hhBlockDot _ _ _ _ _ (hB _) (hC _)]
  split
  · exact h _ _
  · exact sub_self _

end Paper.Transfer
