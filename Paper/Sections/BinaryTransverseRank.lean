import Paper.Sections.TransferMatrices

namespace Paper.Transfer

/-! Exact finite logarithmic Jacobian certificates on the normalized
binary chart (1,1,a,1,b,c,d), at (a,b,c,d)=(1,1,z,z).
Columns are the logarithmic perturbations of weights 2,4,5,6.
Two minors at each circumference have coprime residual factors. -/

def binaryRankMasks (n : Nat) : List Nat :=
  (List.range (2^n)).filter (fun m =>
    (List.range n).all (fun k => ((m / 2^k)%2)*((m / 2^((k+1)%n))%2)==0))

def binaryRankBit (n i k : Nat) : Nat :=
  ((binaryRankMasks n).getD i 0 / 2^(k%n))%2

def binaryRankCount (n i : Nat) : Nat :=
  ((List.range n).map (binaryRankBit n i)).sum

def binaryRankOK (n i j : Nat) : Bool :=
  (List.range n).all (fun k => binaryRankBit n i k * binaryRankBit n j k == 0)

def binaryRankFace (n i j k : Nat) : Nat :=
  match 8*binaryRankBit n j k + 4*binaryRankBit n j (k+1) +
    2*binaryRankBit n i k + binaryRankBit n i (k+1) with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 4 => 3
  | 6 => 4
  | 8 => 5
  | 9 => 6
  | _ => 7

def binaryRankStrip (n i j c : Nat) : Nat :=
  ((List.range n).filter (fun k => binaryRankFace n i j k == c)).length

def binaryRankCoeff (n i k c e : Nat) : Int :=
  ((List.range (binaryRankMasks n).length).map (fun j =>
    if binaryRankOK n i j && binaryRankOK n j k &&
      (binaryRankCount n j + binaryRankCount n k == e) then
      (binaryRankStrip n j k c : Int) - (binaryRankStrip n i j c : Int)
    else 0)).sum

def binaryRankRow (n i k : Nat) : List (List Int) :=
  [2,4,5,6].map (fun c => (List.range (n+1)).map (binaryRankCoeff n i k c))

def binaryRankEval (z : ℂ) (a : List Int) : ℂ :=
  a.foldr (fun v s => (v : ℂ) + z*s) 0

def binaryRankEquation (n : Nat) (z : ℂ) (xs : Fin 4 → ℂ) (i k : Nat) : ℂ :=
  let a := binaryRankRow n i k
  binaryRankEval z (a.getD 0 []) * xs 0 +
  binaryRankEval z (a.getD 1 []) * xs 1 +
  binaryRankEval z (a.getD 2 []) * xs 2 +
  binaryRankEval z (a.getD 3 []) * xs 3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binaryRankRow5_a0 : binaryRankRow 5 0 10 = [[0,0,0,1,1,0],[0,0,0,2,3,0],[0,0,2,1,-3,0],[0,0,0,2,3,0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binaryRankRow5_a1 : binaryRankRow 5 10 8 = [[0,-2,-2,1,0,0],[0,0,-1,-1,0,0],[0,1,1,0,0,0],[0,0,-1,-2,0,0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binaryRankRow5_a2 : binaryRankRow 5 10 0 = [[-2,-1,3,0,0,0],[0,-2,-3,0,0,0],[0,-1,-1,0,0,0],[0,-2,-3,0,0,0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binaryRankRow5_a3 : binaryRankRow 5 8 7 = [[0,0,-1,-1,0,0],[0,0,0,1,1,0],[0,0,2,1,-1,0],[0,0,0,1,1,0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binaryRankRow5_b0 : binaryRankRow 5 10 5 = [[0,-2,-1,0,0,0],[0,0,-1,0,0,0],[0,1,1,0,0,0],[0,0,-1,0,0,0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binaryRankRow5_b1 : binaryRankRow 5 8 8 = [[0,-1,0,3,0,0],[0,0,0,0,0,0],[0,1,0,-3,0,0],[0,0,0,0,0,0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binaryRankRow5_b2 : binaryRankRow 5 8 10 = [[0,0,-1,-1,0,0],[0,0,0,1,2,0],[0,0,2,2,-1,0],[0,0,0,1,1,0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binaryRankRow5_b3 : binaryRankRow 5 8 0 = [[-1,1,5,0,0,0],[0,-1,-2,0,0,0],[0,-3,-4,0,0,0],[0,-1,-2,0,0,0]] := by decide

set_option maxHeartbeats 12000000 in
theorem binaryRank5_enumerated (z : ℂ) (hz : z ≠ 0) (xs : Fin 4 → ℂ)
    (h : ∀ i k : Nat, i < 11 → k < 11 → binaryRankEquation 5 z xs i k = 0) :
    xs 0 = 0 ∧ xs 1 = 0 ∧ xs 2 = 0 ∧ xs 3 = 0 := by
  have ha0 : ((1 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 0 + ((2 : ℂ) * z^3 + (3 : ℂ) * z^4) * xs 1 + ((2 : ℂ) * z^2 + (1 : ℂ) * z^3 + (-3 : ℂ) * z^4) * xs 2 + ((2 : ℂ) * z^3 + (3 : ℂ) * z^4) * xs 3 = 0 := by
    have he := h 0 10 (by decide) (by decide)
    rw [binaryRankEquation, binaryRankRow5_a0] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have ha1 : ((-2 : ℂ) * z^1 + (-2 : ℂ) * z^2 + (1 : ℂ) * z^3) * xs 0 + ((-1 : ℂ) * z^2 + (-1 : ℂ) * z^3) * xs 1 + ((1 : ℂ) * z^1 + (1 : ℂ) * z^2) * xs 2 + ((-1 : ℂ) * z^2 + (-2 : ℂ) * z^3) * xs 3 = 0 := by
    have he := h 10 8 (by decide) (by decide)
    rw [binaryRankEquation, binaryRankRow5_a1] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have ha2 : ((-2 : ℂ) + (-1 : ℂ) * z^1 + (3 : ℂ) * z^2) * xs 0 + ((-2 : ℂ) * z^1 + (-3 : ℂ) * z^2) * xs 1 + ((-1 : ℂ) * z^1 + (-1 : ℂ) * z^2) * xs 2 + ((-2 : ℂ) * z^1 + (-3 : ℂ) * z^2) * xs 3 = 0 := by
    have he := h 10 0 (by decide) (by decide)
    rw [binaryRankEquation, binaryRankRow5_a2] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have ha3 : ((-1 : ℂ) * z^2 + (-1 : ℂ) * z^3) * xs 0 + ((1 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 1 + ((2 : ℂ) * z^2 + (1 : ℂ) * z^3 + (-1 : ℂ) * z^4) * xs 2 + ((1 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 3 = 0 := by
    have he := h 8 7 (by decide) (by decide)
    rw [binaryRankEquation, binaryRankRow5_a3] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have hb0 : ((-2 : ℂ) * z^1 + (-1 : ℂ) * z^2) * xs 0 + ((-1 : ℂ) * z^2) * xs 1 + ((1 : ℂ) * z^1 + (1 : ℂ) * z^2) * xs 2 + ((-1 : ℂ) * z^2) * xs 3 = 0 := by
    have he := h 10 5 (by decide) (by decide)
    rw [binaryRankEquation, binaryRankRow5_b0] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have hb1 : ((-1 : ℂ) * z^1 + (3 : ℂ) * z^3) * xs 0 + (0 : ℂ) * xs 1 + ((1 : ℂ) * z^1 + (-3 : ℂ) * z^3) * xs 2 + (0 : ℂ) * xs 3 = 0 := by
    have he := h 8 8 (by decide) (by decide)
    rw [binaryRankEquation, binaryRankRow5_b1] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have hb2 : ((-1 : ℂ) * z^2 + (-1 : ℂ) * z^3) * xs 0 + ((1 : ℂ) * z^3 + (2 : ℂ) * z^4) * xs 1 + ((2 : ℂ) * z^2 + (2 : ℂ) * z^3 + (-1 : ℂ) * z^4) * xs 2 + ((1 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 3 = 0 := by
    have he := h 8 10 (by decide) (by decide)
    rw [binaryRankEquation, binaryRankRow5_b2] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have hb3 : ((-1 : ℂ) + (1 : ℂ) * z^1 + (5 : ℂ) * z^2) * xs 0 + ((-1 : ℂ) * z^1 + (-2 : ℂ) * z^2) * xs 1 + ((-3 : ℂ) * z^1 + (-4 : ℂ) * z^2) * xs 2 + ((-1 : ℂ) * z^1 + (-2 : ℂ) * z^2) * xs 3 = 0 := by
    have he := h 8 0 (by decide) (by decide)
    rw [binaryRankEquation, binaryRankRow5_b3] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have ea0 : z^9 * (((2 : ℂ) + (4 : ℂ) * z^1 + (-2 : ℂ) * z^2 + (-8 : ℂ) * z^3 + (-4 : ℂ) * z^4) * xs 0) = 0 := by
    linear_combination ((4 : ℂ) * z^6 + (7 : ℂ) * z^7 + (-1 : ℂ) * z^8 + (-4 : ℂ) * z^9) * ha0 + ((2 : ℂ) * z^8 + (5 : ℂ) * z^9 + (3 : ℂ) * z^10) * ha2 + ((-4 : ℂ) * z^6 + (-6 : ℂ) * z^7 + (8 : ℂ) * z^8 + (12 : ℂ) * z^9) * ha3
  have a0 : ((2 : ℂ) + (4 : ℂ) * z^1 + (-2 : ℂ) * z^2 + (-8 : ℂ) * z^3 + (-4 : ℂ) * z^4) * xs 0 = 0 :=
    (mul_eq_zero.mp ea0).resolve_left (pow_ne_zero _ hz)
  have eb0 : z^9 * (((-1 : ℂ) + (3 : ℂ) * z^2) * xs 0) = 0 := by
    linear_combination ((1 : ℂ) * z^6 + (2 : ℂ) * z^7 + (-3 : ℂ) * z^8 + (-6 : ℂ) * z^9) * hb0 + ((-1 : ℂ) * z^6 + (-6 : ℂ) * z^7 + (-6 : ℂ) * z^8) * hb1 + ((-1 : ℂ) * z^7 + (3 : ℂ) * z^9) * hb3
  have b0 : ((-1 : ℂ) + (3 : ℂ) * z^2) * xs 0 = 0 :=
    (mul_eq_zero.mp eb0).resolve_left (pow_ne_zero _ hz)
  have e0 : (4 : ℂ) * xs 0 = 0 := by
    linear_combination ((18 : ℂ) + (-27 : ℂ) * z^1) * a0 + ((32 : ℂ) + (18 : ℂ) * z^1 + (-48 : ℂ) * z^2 + (-36 : ℂ) * z^3) * b0
  have ea1 : z^9 * (((2 : ℂ) + (4 : ℂ) * z^1 + (-2 : ℂ) * z^2 + (-8 : ℂ) * z^3 + (-4 : ℂ) * z^4) * xs 1) = 0 := by
    linear_combination ((-3 : ℂ) * z^5 + (-6 : ℂ) * z^6 + (-2 : ℂ) * z^7 + (-1 : ℂ) * z^8 + (-2 : ℂ) * z^9) * ha0 + ((2 : ℂ) * z^6 + (4 : ℂ) * z^7 + (-2 : ℂ) * z^8 + (-8 : ℂ) * z^9 + (-4 : ℂ) * z^10) * ha1 + ((-3 : ℂ) * z^7 + (-8 : ℂ) * z^8 + (-4 : ℂ) * z^9 + (3 : ℂ) * z^10 + (2 : ℂ) * z^11) * ha2 + ((2 : ℂ) * z^5 + (2 : ℂ) * z^6 + (-6 : ℂ) * z^7 + (-4 : ℂ) * z^8 + (4 : ℂ) * z^9) * ha3
  have a1 : ((2 : ℂ) + (4 : ℂ) * z^1 + (-2 : ℂ) * z^2 + (-8 : ℂ) * z^3 + (-4 : ℂ) * z^4) * xs 1 = 0 :=
    (mul_eq_zero.mp ea1).resolve_left (pow_ne_zero _ hz)
  have eb1 : z^9 * (((-1 : ℂ) + (3 : ℂ) * z^2) * xs 1) = 0 := by
    linear_combination ((1 : ℂ) * z^7 + (-3 : ℂ) * z^9) * hb0 + ((2 : ℂ) * z^6 + (-2 : ℂ) * z^7 + (-6 : ℂ) * z^8) * hb1 + ((-1 : ℂ) * z^5 + (3 : ℂ) * z^7) * hb2 + ((-1 : ℂ) * z^7 + (3 : ℂ) * z^9) * hb3
  have b1 : ((-1 : ℂ) + (3 : ℂ) * z^2) * xs 1 = 0 :=
    (mul_eq_zero.mp eb1).resolve_left (pow_ne_zero _ hz)
  have e1 : (4 : ℂ) * xs 1 = 0 := by
    linear_combination ((18 : ℂ) + (-27 : ℂ) * z^1) * a1 + ((32 : ℂ) + (18 : ℂ) * z^1 + (-48 : ℂ) * z^2 + (-36 : ℂ) * z^3) * b1
  have ea2 : z^9 * (((2 : ℂ) + (4 : ℂ) * z^1 + (-2 : ℂ) * z^2 + (-8 : ℂ) * z^3 + (-4 : ℂ) * z^4) * xs 2) = 0 := by
    linear_combination ((4 : ℂ) * z^6 + (8 : ℂ) * z^7 + (1 : ℂ) * z^8 + (-3 : ℂ) * z^9) * ha0 + ((2 : ℂ) * z^8 + (6 : ℂ) * z^9 + (5 : ℂ) * z^10 + (1 : ℂ) * z^11) * ha2 + ((-4 : ℂ) * z^6 + (-6 : ℂ) * z^7 + (8 : ℂ) * z^8 + (12 : ℂ) * z^9) * ha3
  have a2 : ((2 : ℂ) + (4 : ℂ) * z^1 + (-2 : ℂ) * z^2 + (-8 : ℂ) * z^3 + (-4 : ℂ) * z^4) * xs 2 = 0 :=
    (mul_eq_zero.mp ea2).resolve_left (pow_ne_zero _ hz)
  have eb2 : z^9 * (((-1 : ℂ) + (3 : ℂ) * z^2) * xs 2) = 0 := by
    linear_combination ((1 : ℂ) * z^6 + (2 : ℂ) * z^7 + (-3 : ℂ) * z^8 + (-6 : ℂ) * z^9) * hb0 + ((-1 : ℂ) * z^6 + (-6 : ℂ) * z^7 + (-7 : ℂ) * z^8) * hb1 + ((-1 : ℂ) * z^7 + (3 : ℂ) * z^9) * hb3
  have b2 : ((-1 : ℂ) + (3 : ℂ) * z^2) * xs 2 = 0 :=
    (mul_eq_zero.mp eb2).resolve_left (pow_ne_zero _ hz)
  have e2 : (4 : ℂ) * xs 2 = 0 := by
    linear_combination ((18 : ℂ) + (-27 : ℂ) * z^1) * a2 + ((32 : ℂ) + (18 : ℂ) * z^1 + (-48 : ℂ) * z^2 + (-36 : ℂ) * z^3) * b2
  have ea3 : z^9 * (((2 : ℂ) + (4 : ℂ) * z^1 + (-2 : ℂ) * z^2 + (-8 : ℂ) * z^3 + (-4 : ℂ) * z^4) * xs 3) = 0 := by
    linear_combination ((-1 : ℂ) * z^5 + (1 : ℂ) * z^6 + (7 : ℂ) * z^7 + (4 : ℂ) * z^8 + (-1 : ℂ) * z^9) * ha0 + ((-2 : ℂ) * z^6 + (-4 : ℂ) * z^7 + (2 : ℂ) * z^8 + (8 : ℂ) * z^9 + (4 : ℂ) * z^10) * ha1 + ((1 : ℂ) * z^7 + (3 : ℂ) * z^8 + (3 : ℂ) * z^9 + (-1 : ℂ) * z^11) * ha2 + ((2 : ℂ) * z^5 + (2 : ℂ) * z^6 + (-6 : ℂ) * z^7 + (-4 : ℂ) * z^8 + (4 : ℂ) * z^9) * ha3
  have a3 : ((2 : ℂ) + (4 : ℂ) * z^1 + (-2 : ℂ) * z^2 + (-8 : ℂ) * z^3 + (-4 : ℂ) * z^4) * xs 3 = 0 :=
    (mul_eq_zero.mp ea3).resolve_left (pow_ne_zero _ hz)
  have eb3 : z^9 * (((-1 : ℂ) + (3 : ℂ) * z^2) * xs 3) = 0 := by
    linear_combination ((-1 : ℂ) * z^5 + (-2 : ℂ) * z^6 + (3 : ℂ) * z^7 + (6 : ℂ) * z^8) * hb0 + ((1 : ℂ) * z^5 + (4 : ℂ) * z^6 + (7 : ℂ) * z^7 + (5 : ℂ) * z^8) * hb1 + ((1 : ℂ) * z^5 + (-3 : ℂ) * z^7) * hb2 + ((1 : ℂ) * z^6 + (1 : ℂ) * z^7 + (-3 : ℂ) * z^8 + (-3 : ℂ) * z^9) * hb3
  have b3 : ((-1 : ℂ) + (3 : ℂ) * z^2) * xs 3 = 0 :=
    (mul_eq_zero.mp eb3).resolve_left (pow_ne_zero _ hz)
  have e3 : (4 : ℂ) * xs 3 = 0 := by
    linear_combination ((18 : ℂ) + (-27 : ℂ) * z^1) * a3 + ((32 : ℂ) + (18 : ℂ) * z^1 + (-48 : ℂ) * z^2 + (-36 : ℂ) * z^3) * b3
  have hc : (4 : ℂ) ≠ 0 := by norm_num
  exact ⟨(mul_eq_zero.mp e0).resolve_left hc, (mul_eq_zero.mp e1).resolve_left hc, (mul_eq_zero.mp e2).resolve_left hc, (mul_eq_zero.mp e3).resolve_left hc⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binaryRankRow6_a0 : binaryRankRow 6 15 14 = [[0,0,-2,-3,0,0,0],[0,0,0,0,0,0,0],[0,0,2,3,-1,0,0],[0,0,0,0,1,0,0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binaryRankRow6_a1 : binaryRankRow 6 15 8 = [[0,-2,-2,1,0,0,0],[0,0,-1,-1,0,0,0],[0,1,1,-1,0,0,0],[0,0,-1,-1,0,0,0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binaryRankRow6_a2 : binaryRankRow 6 17 8 = [[0,-3,-2,1,0,0,0],[0,0,-2,-2,0,0,0],[0,1,2,1,0,0,0],[0,0,-2,-2,0,0,0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binaryRankRow6_a3 : binaryRankRow 6 16 15 = [[0,0,-2,-3,0,0,0],[0,0,0,0,0,0,0],[0,0,2,3,1,0,0],[0,0,0,0,-1,0,0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binaryRankRow6_b0 : binaryRankRow 6 16 3 = [[0,-2,-2,2,0,0,0],[0,0,-1,-2,0,0,0],[0,1,1,0,0,0,0],[0,0,-1,-2,0,0,0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binaryRankRow6_b1 : binaryRankRow 6 16 6 = [[0,0,-2,-3,1,0,0],[0,0,0,0,-1,0,0],[0,0,2,3,0,0,0],[0,0,0,0,0,0,0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binaryRankRow6_b2 : binaryRankRow 6 0 16 = [[0,0,0,2,3,1,0],[0,0,0,2,5,2,0],[0,0,2,2,-5,-3,0],[0,0,0,2,5,2,0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binaryRankRow6_b3 : binaryRankRow 6 13 15 = [[0,0,-1,-1,2,0,0],[0,0,0,1,2,0,0],[0,0,2,3,-2,0,0],[0,0,0,1,2,0,0]] := by decide

set_option maxHeartbeats 12000000 in
theorem binaryRank6_enumerated (z : ℂ) (hz : z ≠ 0) (xs : Fin 4 → ℂ)
    (h : ∀ i k : Nat, i < 18 → k < 18 → binaryRankEquation 6 z xs i k = 0) :
    xs 0 = 0 ∧ xs 1 = 0 ∧ xs 2 = 0 ∧ xs 3 = 0 := by
  have ha0 : ((-2 : ℂ) * z^2 + (-3 : ℂ) * z^3) * xs 0 + (0 : ℂ) * xs 1 + ((2 : ℂ) * z^2 + (3 : ℂ) * z^3 + (-1 : ℂ) * z^4) * xs 2 + ((1 : ℂ) * z^4) * xs 3 = 0 := by
    have he := h 15 14 (by decide) (by decide)
    rw [binaryRankEquation, binaryRankRow6_a0] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have ha1 : ((-2 : ℂ) * z^1 + (-2 : ℂ) * z^2 + (1 : ℂ) * z^3) * xs 0 + ((-1 : ℂ) * z^2 + (-1 : ℂ) * z^3) * xs 1 + ((1 : ℂ) * z^1 + (1 : ℂ) * z^2 + (-1 : ℂ) * z^3) * xs 2 + ((-1 : ℂ) * z^2 + (-1 : ℂ) * z^3) * xs 3 = 0 := by
    have he := h 15 8 (by decide) (by decide)
    rw [binaryRankEquation, binaryRankRow6_a1] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have ha2 : ((-3 : ℂ) * z^1 + (-2 : ℂ) * z^2 + (1 : ℂ) * z^3) * xs 0 + ((-2 : ℂ) * z^2 + (-2 : ℂ) * z^3) * xs 1 + ((1 : ℂ) * z^1 + (2 : ℂ) * z^2 + (1 : ℂ) * z^3) * xs 2 + ((-2 : ℂ) * z^2 + (-2 : ℂ) * z^3) * xs 3 = 0 := by
    have he := h 17 8 (by decide) (by decide)
    rw [binaryRankEquation, binaryRankRow6_a2] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have ha3 : ((-2 : ℂ) * z^2 + (-3 : ℂ) * z^3) * xs 0 + (0 : ℂ) * xs 1 + ((2 : ℂ) * z^2 + (3 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 2 + ((-1 : ℂ) * z^4) * xs 3 = 0 := by
    have he := h 16 15 (by decide) (by decide)
    rw [binaryRankEquation, binaryRankRow6_a3] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have hb0 : ((-2 : ℂ) * z^1 + (-2 : ℂ) * z^2 + (2 : ℂ) * z^3) * xs 0 + ((-1 : ℂ) * z^2 + (-2 : ℂ) * z^3) * xs 1 + ((1 : ℂ) * z^1 + (1 : ℂ) * z^2) * xs 2 + ((-1 : ℂ) * z^2 + (-2 : ℂ) * z^3) * xs 3 = 0 := by
    have he := h 16 3 (by decide) (by decide)
    rw [binaryRankEquation, binaryRankRow6_b0] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have hb1 : ((-2 : ℂ) * z^2 + (-3 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 0 + ((-1 : ℂ) * z^4) * xs 1 + ((2 : ℂ) * z^2 + (3 : ℂ) * z^3) * xs 2 + (0 : ℂ) * xs 3 = 0 := by
    have he := h 16 6 (by decide) (by decide)
    rw [binaryRankEquation, binaryRankRow6_b1] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have hb2 : ((2 : ℂ) * z^3 + (3 : ℂ) * z^4 + (1 : ℂ) * z^5) * xs 0 + ((2 : ℂ) * z^3 + (5 : ℂ) * z^4 + (2 : ℂ) * z^5) * xs 1 + ((2 : ℂ) * z^2 + (2 : ℂ) * z^3 + (-5 : ℂ) * z^4 + (-3 : ℂ) * z^5) * xs 2 + ((2 : ℂ) * z^3 + (5 : ℂ) * z^4 + (2 : ℂ) * z^5) * xs 3 = 0 := by
    have he := h 0 16 (by decide) (by decide)
    rw [binaryRankEquation, binaryRankRow6_b2] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have hb3 : ((-1 : ℂ) * z^2 + (-1 : ℂ) * z^3 + (2 : ℂ) * z^4) * xs 0 + ((1 : ℂ) * z^3 + (2 : ℂ) * z^4) * xs 1 + ((2 : ℂ) * z^2 + (3 : ℂ) * z^3 + (-2 : ℂ) * z^4) * xs 2 + ((1 : ℂ) * z^3 + (2 : ℂ) * z^4) * xs 3 = 0 := by
    have he := h 13 15 (by decide) (by decide)
    rw [binaryRankEquation, binaryRankRow6_b3] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have ea0 : z^10 * (((-8 : ℂ) + (-28 : ℂ) * z^1 + (-32 : ℂ) * z^2 + (-12 : ℂ) * z^3) * xs 0) = 0 := by
    linear_combination ((-1 : ℂ) * z^7 + (-1 : ℂ) * z^8 + (3 : ℂ) * z^9 + (3 : ℂ) * z^10) * ha0 + ((8 : ℂ) * z^8 + (20 : ℂ) * z^9 + (12 : ℂ) * z^10) * ha1 + ((-4 : ℂ) * z^8 + (-10 : ℂ) * z^9 + (-6 : ℂ) * z^10) * ha2 + ((-1 : ℂ) * z^7 + (-1 : ℂ) * z^8 + (3 : ℂ) * z^9 + (3 : ℂ) * z^10) * ha3
  have a0 : ((-8 : ℂ) + (-28 : ℂ) * z^1 + (-32 : ℂ) * z^2 + (-12 : ℂ) * z^3) * xs 0 = 0 :=
    (mul_eq_zero.mp ea0).resolve_left (pow_ne_zero _ hz)
  have eb0 : z^11 * (((-1 : ℂ) + (-8 : ℂ) * z^1 + (-16 : ℂ) * z^2 + (1 : ℂ) * z^3 + (24 : ℂ) * z^4 + (12 : ℂ) * z^5) * xs 0) = 0 := by
    linear_combination ((2 : ℂ) * z^9 + (10 : ℂ) * z^10 + (16 : ℂ) * z^11 + (9 : ℂ) * z^12 + (2 : ℂ) * z^13) * hb0 + ((3 : ℂ) * z^8 + (10 : ℂ) * z^9 + (6 : ℂ) * z^10 + (-4 : ℂ) * z^11) * hb2 + ((-4 : ℂ) * z^8 + (-13 : ℂ) * z^9 + (-6 : ℂ) * z^10 + (11 : ℂ) * z^11 + (6 : ℂ) * z^12) * hb3
  have b0 : ((-1 : ℂ) + (-8 : ℂ) * z^1 + (-16 : ℂ) * z^2 + (1 : ℂ) * z^3 + (24 : ℂ) * z^4 + (12 : ℂ) * z^5) * xs 0 = 0 :=
    (mul_eq_zero.mp eb0).resolve_left (pow_ne_zero _ hz)
  have e0 : (112 : ℂ) * xs 0 = 0 := by
    linear_combination ((-1353 : ℂ) + (-8609 : ℂ) * z^1 + (-8241 : ℂ) * z^2 + (14124 : ℂ) * z^3 + (10404 : ℂ) * z^4) * a0 + ((10712 : ℂ) + (21060 : ℂ) * z^1 + (10404 : ℂ) * z^2) * b0
  have ea1 : z^10 * (((-8 : ℂ) + (-28 : ℂ) * z^1 + (-32 : ℂ) * z^2 + (-12 : ℂ) * z^3) * xs 1) = 0 := by
    linear_combination ((5 : ℂ) * z^6 + (14 : ℂ) * z^7 + (12 : ℂ) * z^8 + (4 : ℂ) * z^9 + (1 : ℂ) * z^10) * ha0 + ((-8 : ℂ) * z^7 + (-20 : ℂ) * z^8 + (-12 : ℂ) * z^9) * ha1 + ((4 : ℂ) * z^7 + (14 : ℂ) * z^8 + (16 : ℂ) * z^9 + (6 : ℂ) * z^10) * ha2 + ((-3 : ℂ) * z^6 + (-14 : ℂ) * z^7 + (-20 : ℂ) * z^8 + (-8 : ℂ) * z^9 + (1 : ℂ) * z^10) * ha3
  have a1 : ((-8 : ℂ) + (-28 : ℂ) * z^1 + (-32 : ℂ) * z^2 + (-12 : ℂ) * z^3) * xs 1 = 0 :=
    (mul_eq_zero.mp ea1).resolve_left (pow_ne_zero _ hz)
  have eb1 : z^11 * (((-1 : ℂ) + (-8 : ℂ) * z^1 + (-16 : ℂ) * z^2 + (1 : ℂ) * z^3 + (24 : ℂ) * z^4 + (12 : ℂ) * z^5) * xs 1) = 0 := by
    linear_combination ((-2 : ℂ) * z^8 + (-13 : ℂ) * z^9 + (-28 : ℂ) * z^10 + (-22 : ℂ) * z^11 + (-3 : ℂ) * z^12 + (2 : ℂ) * z^13) * hb0 + ((1 : ℂ) * z^7 + (8 : ℂ) * z^8 + (16 : ℂ) * z^9 + (-1 : ℂ) * z^10 + (-24 : ℂ) * z^11 + (-12 : ℂ) * z^12) * hb1 + ((-2 : ℂ) * z^7 + (-8 : ℂ) * z^8 + (-10 : ℂ) * z^9 + (-6 : ℂ) * z^10 + (-4 : ℂ) * z^11) * hb2 + ((2 : ℂ) * z^7 + (5 : ℂ) * z^8 + (11 : ℂ) * z^11 + (6 : ℂ) * z^12) * hb3
  have b1 : ((-1 : ℂ) + (-8 : ℂ) * z^1 + (-16 : ℂ) * z^2 + (1 : ℂ) * z^3 + (24 : ℂ) * z^4 + (12 : ℂ) * z^5) * xs 1 = 0 :=
    (mul_eq_zero.mp eb1).resolve_left (pow_ne_zero _ hz)
  have e1 : (112 : ℂ) * xs 1 = 0 := by
    linear_combination ((-1353 : ℂ) + (-8609 : ℂ) * z^1 + (-8241 : ℂ) * z^2 + (14124 : ℂ) * z^3 + (10404 : ℂ) * z^4) * a1 + ((10712 : ℂ) + (21060 : ℂ) * z^1 + (10404 : ℂ) * z^2) * b1
  have ea2 : z^10 * (((-8 : ℂ) + (-28 : ℂ) * z^1 + (-32 : ℂ) * z^2 + (-12 : ℂ) * z^3) * xs 2) = 0 := by
    linear_combination ((-1 : ℂ) * z^7 + (-3 : ℂ) * z^8 + (-1 : ℂ) * z^9 + (1 : ℂ) * z^10) * ha0 + ((8 : ℂ) * z^8 + (20 : ℂ) * z^9 + (12 : ℂ) * z^10) * ha1 + ((-4 : ℂ) * z^8 + (-10 : ℂ) * z^9 + (-6 : ℂ) * z^10) * ha2 + ((-1 : ℂ) * z^7 + (-3 : ℂ) * z^8 + (-1 : ℂ) * z^9 + (1 : ℂ) * z^10) * ha3
  have a2 : ((-8 : ℂ) + (-28 : ℂ) * z^1 + (-32 : ℂ) * z^2 + (-12 : ℂ) * z^3) * xs 2 = 0 :=
    (mul_eq_zero.mp ea2).resolve_left (pow_ne_zero _ hz)
  have eb2 : z^11 * (((-1 : ℂ) + (-8 : ℂ) * z^1 + (-16 : ℂ) * z^2 + (1 : ℂ) * z^3 + (24 : ℂ) * z^4 + (12 : ℂ) * z^5) * xs 2) = 0 := by
    linear_combination ((2 : ℂ) * z^9 + (9 : ℂ) * z^10 + (10 : ℂ) * z^11 + (-1 : ℂ) * z^12 + (-2 : ℂ) * z^13) * hb0 + ((3 : ℂ) * z^8 + (9 : ℂ) * z^9 + (2 : ℂ) * z^10 + (-8 : ℂ) * z^11) * hb2 + ((-4 : ℂ) * z^8 + (-12 : ℂ) * z^9 + (-3 : ℂ) * z^10 + (13 : ℂ) * z^11 + (6 : ℂ) * z^12) * hb3
  have b2 : ((-1 : ℂ) + (-8 : ℂ) * z^1 + (-16 : ℂ) * z^2 + (1 : ℂ) * z^3 + (24 : ℂ) * z^4 + (12 : ℂ) * z^5) * xs 2 = 0 :=
    (mul_eq_zero.mp eb2).resolve_left (pow_ne_zero _ hz)
  have e2 : (112 : ℂ) * xs 2 = 0 := by
    linear_combination ((-1353 : ℂ) + (-8609 : ℂ) * z^1 + (-8241 : ℂ) * z^2 + (14124 : ℂ) * z^3 + (10404 : ℂ) * z^4) * a2 + ((10712 : ℂ) + (21060 : ℂ) * z^1 + (10404 : ℂ) * z^2) * b2
  have ea3 : z^10 * (((-8 : ℂ) + (-28 : ℂ) * z^1 + (-32 : ℂ) * z^2 + (-12 : ℂ) * z^3) * xs 3) = 0 := by
    linear_combination ((-4 : ℂ) * z^6 + (-15 : ℂ) * z^7 + (-19 : ℂ) * z^8 + (-7 : ℂ) * z^9 + (1 : ℂ) * z^10) * ha0 + ((8 : ℂ) * z^8 + (20 : ℂ) * z^9 + (12 : ℂ) * z^10) * ha1 + ((-4 : ℂ) * z^8 + (-10 : ℂ) * z^9 + (-6 : ℂ) * z^10) * ha2 + ((4 : ℂ) * z^6 + (13 : ℂ) * z^7 + (13 : ℂ) * z^8 + (5 : ℂ) * z^9 + (1 : ℂ) * z^10) * ha3
  have a3 : ((-8 : ℂ) + (-28 : ℂ) * z^1 + (-32 : ℂ) * z^2 + (-12 : ℂ) * z^3) * xs 3 = 0 :=
    (mul_eq_zero.mp ea3).resolve_left (pow_ne_zero _ hz)
  have eb3 : z^11 * (((-1 : ℂ) + (-8 : ℂ) * z^1 + (-16 : ℂ) * z^2 + (1 : ℂ) * z^3 + (24 : ℂ) * z^4 + (12 : ℂ) * z^5) * xs 3) = 0 := by
    linear_combination ((5 : ℂ) * z^9 + (23 : ℂ) * z^10 + (27 : ℂ) * z^11 + (-1 : ℂ) * z^12 + (-6 : ℂ) * z^13) * hb0 + ((-1 : ℂ) * z^7 + (-8 : ℂ) * z^8 + (-16 : ℂ) * z^9 + (1 : ℂ) * z^10 + (24 : ℂ) * z^11 + (12 : ℂ) * z^12) * hb1 + ((-1 : ℂ) * z^7 + (11 : ℂ) * z^9 + (14 : ℂ) * z^10) * hb2 + ((2 : ℂ) * z^7 + (5 : ℂ) * z^8 + (-5 : ℂ) * z^9 + (-16 : ℂ) * z^10 + (-6 : ℂ) * z^11) * hb3
  have b3 : ((-1 : ℂ) + (-8 : ℂ) * z^1 + (-16 : ℂ) * z^2 + (1 : ℂ) * z^3 + (24 : ℂ) * z^4 + (12 : ℂ) * z^5) * xs 3 = 0 :=
    (mul_eq_zero.mp eb3).resolve_left (pow_ne_zero _ hz)
  have e3 : (112 : ℂ) * xs 3 = 0 := by
    linear_combination ((-1353 : ℂ) + (-8609 : ℂ) * z^1 + (-8241 : ℂ) * z^2 + (14124 : ℂ) * z^3 + (10404 : ℂ) * z^4) * a3 + ((10712 : ℂ) + (21060 : ℂ) * z^1 + (10404 : ℂ) * z^2) * b3
  have hc : (112 : ℂ) ≠ 0 := by norm_num
  exact ⟨(mul_eq_zero.mp e0).resolve_left hc, (mul_eq_zero.mp e1).resolve_left hc, (mul_eq_zero.mp e2).resolve_left hc, (mul_eq_zero.mp e3).resolve_left hc⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binaryRankRow7_a0 : binaryRankRow 7 28 25 = [[0,0,0,-3,-4,-1,0,0],[0,0,0,0,0,0,0,0],[0,0,0,3,4,1,0,0],[0,0,0,0,0,0,0,0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binaryRankRow7_a1 : binaryRankRow 7 21 14 = [[0,0,-1,-1,1,0,0,0],[0,0,0,1,2,0,0,0],[0,0,2,3,-2,0,0,0],[0,0,0,1,2,0,0,0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binaryRankRow7_a2 : binaryRankRow 7 26 24 = [[0,0,-2,-4,0,1,0,0],[0,0,0,0,0,0,0,0],[0,0,2,4,1,-1,0,0],[0,0,0,0,-1,0,0,0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binaryRankRow7_a3 : binaryRankRow 7 21 19 = [[0,0,0,-1,-2,-1,0,0],[0,0,0,0,2,3,0,0],[0,0,0,3,4,-1,0,0],[0,0,0,0,2,3,0,0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binaryRankRow7_b0 : binaryRankRow 7 28 24 = [[0,0,-3,-5,-1,0,0,0],[0,0,0,-1,-1,0,0,0],[0,0,2,4,2,0,0,0],[0,0,0,-1,-2,0,0,0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binaryRankRow7_b1 : binaryRankRow 7 26 9 = [[0,0,-2,-4,1,1,0,0],[0,0,0,0,-1,0,0,0],[0,0,2,4,0,-1,0,0],[0,0,0,0,0,0,0,0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binaryRankRow7_b2 : binaryRankRow 7 28 20 = [[0,0,0,-3,-2,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,3,2,0,0,0],[0,0,0,0,0,0,0,0]] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem binaryRankRow7_b3 : binaryRankRow 7 21 16 = [[0,0,-1,-1,2,0,0,0],[0,0,0,1,2,0,0,0],[0,0,2,3,-2,0,0,0],[0,0,0,1,2,0,0,0]] := by decide

set_option maxHeartbeats 12000000 in
theorem binaryRank7_enumerated (z : ℂ) (hz : z ≠ 0) (xs : Fin 4 → ℂ)
    (h : ∀ i k : Nat, i < 29 → k < 29 → binaryRankEquation 7 z xs i k = 0) :
    xs 0 = 0 ∧ xs 1 = 0 ∧ xs 2 = 0 ∧ xs 3 = 0 := by
  have ha0 : ((-3 : ℂ) * z^3 + (-4 : ℂ) * z^4 + (-1 : ℂ) * z^5) * xs 0 + (0 : ℂ) * xs 1 + ((3 : ℂ) * z^3 + (4 : ℂ) * z^4 + (1 : ℂ) * z^5) * xs 2 + (0 : ℂ) * xs 3 = 0 := by
    have he := h 28 25 (by decide) (by decide)
    rw [binaryRankEquation, binaryRankRow7_a0] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have ha1 : ((-1 : ℂ) * z^2 + (-1 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 0 + ((1 : ℂ) * z^3 + (2 : ℂ) * z^4) * xs 1 + ((2 : ℂ) * z^2 + (3 : ℂ) * z^3 + (-2 : ℂ) * z^4) * xs 2 + ((1 : ℂ) * z^3 + (2 : ℂ) * z^4) * xs 3 = 0 := by
    have he := h 21 14 (by decide) (by decide)
    rw [binaryRankEquation, binaryRankRow7_a1] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have ha2 : ((-2 : ℂ) * z^2 + (-4 : ℂ) * z^3 + (1 : ℂ) * z^5) * xs 0 + (0 : ℂ) * xs 1 + ((2 : ℂ) * z^2 + (4 : ℂ) * z^3 + (1 : ℂ) * z^4 + (-1 : ℂ) * z^5) * xs 2 + ((-1 : ℂ) * z^4) * xs 3 = 0 := by
    have he := h 26 24 (by decide) (by decide)
    rw [binaryRankEquation, binaryRankRow7_a2] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have ha3 : ((-1 : ℂ) * z^3 + (-2 : ℂ) * z^4 + (-1 : ℂ) * z^5) * xs 0 + ((2 : ℂ) * z^4 + (3 : ℂ) * z^5) * xs 1 + ((3 : ℂ) * z^3 + (4 : ℂ) * z^4 + (-1 : ℂ) * z^5) * xs 2 + ((2 : ℂ) * z^4 + (3 : ℂ) * z^5) * xs 3 = 0 := by
    have he := h 21 19 (by decide) (by decide)
    rw [binaryRankEquation, binaryRankRow7_a3] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have hb0 : ((-3 : ℂ) * z^2 + (-5 : ℂ) * z^3 + (-1 : ℂ) * z^4) * xs 0 + ((-1 : ℂ) * z^3 + (-1 : ℂ) * z^4) * xs 1 + ((2 : ℂ) * z^2 + (4 : ℂ) * z^3 + (2 : ℂ) * z^4) * xs 2 + ((-1 : ℂ) * z^3 + (-2 : ℂ) * z^4) * xs 3 = 0 := by
    have he := h 28 24 (by decide) (by decide)
    rw [binaryRankEquation, binaryRankRow7_b0] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have hb1 : ((-2 : ℂ) * z^2 + (-4 : ℂ) * z^3 + (1 : ℂ) * z^4 + (1 : ℂ) * z^5) * xs 0 + ((-1 : ℂ) * z^4) * xs 1 + ((2 : ℂ) * z^2 + (4 : ℂ) * z^3 + (-1 : ℂ) * z^5) * xs 2 + (0 : ℂ) * xs 3 = 0 := by
    have he := h 26 9 (by decide) (by decide)
    rw [binaryRankEquation, binaryRankRow7_b1] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have hb2 : ((-3 : ℂ) * z^3 + (-2 : ℂ) * z^4) * xs 0 + (0 : ℂ) * xs 1 + ((3 : ℂ) * z^3 + (2 : ℂ) * z^4) * xs 2 + (0 : ℂ) * xs 3 = 0 := by
    have he := h 28 20 (by decide) (by decide)
    rw [binaryRankEquation, binaryRankRow7_b2] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have hb3 : ((-1 : ℂ) * z^2 + (-1 : ℂ) * z^3 + (2 : ℂ) * z^4) * xs 0 + ((1 : ℂ) * z^3 + (2 : ℂ) * z^4) * xs 1 + ((2 : ℂ) * z^2 + (3 : ℂ) * z^3 + (-2 : ℂ) * z^4) * xs 2 + ((1 : ℂ) * z^3 + (2 : ℂ) * z^4) * xs 3 = 0 := by
    have he := h 21 16 (by decide) (by decide)
    rw [binaryRankEquation, binaryRankRow7_b3] at he
    simp [binaryRankEval, List.getD] at he
    linear_combination he
  have ea0 : z^14 * (((3 : ℂ) + (10 : ℂ) * z^1 + (12 : ℂ) * z^2 + (6 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 0) = 0 := by
    linear_combination ((-1 : ℂ) * z^10 + (-2 : ℂ) * z^11 + (2 : ℂ) * z^12 + (4 : ℂ) * z^13) * ha0 + ((6 : ℂ) * z^11 + (17 : ℂ) * z^12 + (14 : ℂ) * z^13 + (3 : ℂ) * z^14) * ha1 + ((-3 : ℂ) * z^10 + (-10 : ℂ) * z^11 + (-9 : ℂ) * z^12 + (-2 : ℂ) * z^13) * ha3
  have a0 : ((3 : ℂ) + (10 : ℂ) * z^1 + (12 : ℂ) * z^2 + (6 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 0 = 0 :=
    (mul_eq_zero.mp ea0).resolve_left (pow_ne_zero _ hz)
  have eb0 : z^13 * (((-3 : ℂ) + (-14 : ℂ) * z^1 + (-20 : ℂ) * z^2 + (-8 : ℂ) * z^3) * xs 0) = 0 := by
    linear_combination ((-3 : ℂ) * z^10 + (-8 : ℂ) * z^11 + (-4 : ℂ) * z^12) * hb0 + ((-3 : ℂ) * z^10 + (-8 : ℂ) * z^11 + (-4 : ℂ) * z^12) * hb1 + ((6 : ℂ) * z^9 + (23 : ℂ) * z^10 + (22 : ℂ) * z^11 + (-1 : ℂ) * z^12 + (-2 : ℂ) * z^13) * hb2 + ((-3 : ℂ) * z^10 + (-8 : ℂ) * z^11 + (-4 : ℂ) * z^12) * hb3
  have b0 : ((-3 : ℂ) + (-14 : ℂ) * z^1 + (-20 : ℂ) * z^2 + (-8 : ℂ) * z^3) * xs 0 = 0 :=
    (mul_eq_zero.mp eb0).resolve_left (pow_ne_zero _ hz)
  have e0 : (75 : ℂ) * xs 0 = 0 := by
    linear_combination ((-1072 : ℂ) + (-3712 : ℂ) * z^1 + (-2176 : ℂ) * z^2) * a0 + ((-1097 : ℂ) + (-2166 : ℂ) * z^1 + (-1416 : ℂ) * z^2 + (-272 : ℂ) * z^3) * b0
  have ea1 : z^14 * (((3 : ℂ) + (10 : ℂ) * z^1 + (12 : ℂ) * z^2 + (6 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 1) = 0 := by
    linear_combination ((-1 : ℂ) * z^9 + (-7 : ℂ) * z^10 + (-15 : ℂ) * z^11 + (-11 : ℂ) * z^12 + (1 : ℂ) * z^14) * ha0 + ((-6 : ℂ) * z^10 + (-20 : ℂ) * z^11 + (-21 : ℂ) * z^12 + (-8 : ℂ) * z^13 + (-1 : ℂ) * z^14) * ha1 + ((3 : ℂ) * z^10 + (10 : ℂ) * z^11 + (12 : ℂ) * z^12 + (6 : ℂ) * z^13 + (1 : ℂ) * z^14) * ha2 + ((3 : ℂ) * z^9 + (13 : ℂ) * z^10 + (16 : ℂ) * z^11 + (7 : ℂ) * z^12 + (1 : ℂ) * z^13) * ha3
  have a1 : ((3 : ℂ) + (10 : ℂ) * z^1 + (12 : ℂ) * z^2 + (6 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 1 = 0 :=
    (mul_eq_zero.mp ea1).resolve_left (pow_ne_zero _ hz)
  have eb1 : z^13 * (((-3 : ℂ) + (-14 : ℂ) * z^1 + (-20 : ℂ) * z^2 + (-8 : ℂ) * z^3) * xs 1) = 0 := by
    linear_combination ((-3 : ℂ) * z^10 + (-8 : ℂ) * z^11 + (-4 : ℂ) * z^12) * hb0 + ((3 : ℂ) * z^9 + (11 : ℂ) * z^10 + (12 : ℂ) * z^11 + (4 : ℂ) * z^12) * hb1 + ((-2 : ℂ) * z^8 + (-6 : ℂ) * z^9 + (-1 : ℂ) * z^10 + (7 : ℂ) * z^11 + (3 : ℂ) * z^12 + (2 : ℂ) * z^13) * hb2 + ((-3 : ℂ) * z^10 + (-8 : ℂ) * z^11 + (-4 : ℂ) * z^12) * hb3
  have b1 : ((-3 : ℂ) + (-14 : ℂ) * z^1 + (-20 : ℂ) * z^2 + (-8 : ℂ) * z^3) * xs 1 = 0 :=
    (mul_eq_zero.mp eb1).resolve_left (pow_ne_zero _ hz)
  have e1 : (75 : ℂ) * xs 1 = 0 := by
    linear_combination ((-1072 : ℂ) + (-3712 : ℂ) * z^1 + (-2176 : ℂ) * z^2) * a1 + ((-1097 : ℂ) + (-2166 : ℂ) * z^1 + (-1416 : ℂ) * z^2 + (-272 : ℂ) * z^3) * b1
  have ea2 : z^14 * (((3 : ℂ) + (10 : ℂ) * z^1 + (12 : ℂ) * z^2 + (6 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 2) = 0 := by
    linear_combination ((-1 : ℂ) * z^10 + (-1 : ℂ) * z^11 + (4 : ℂ) * z^12 + (5 : ℂ) * z^13) * ha0 + ((6 : ℂ) * z^11 + (17 : ℂ) * z^12 + (14 : ℂ) * z^13 + (3 : ℂ) * z^14) * ha1 + ((-3 : ℂ) * z^10 + (-10 : ℂ) * z^11 + (-9 : ℂ) * z^12 + (-2 : ℂ) * z^13) * ha3
  have a2 : ((3 : ℂ) + (10 : ℂ) * z^1 + (12 : ℂ) * z^2 + (6 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 2 = 0 :=
    (mul_eq_zero.mp ea2).resolve_left (pow_ne_zero _ hz)
  have eb2 : z^13 * (((-3 : ℂ) + (-14 : ℂ) * z^1 + (-20 : ℂ) * z^2 + (-8 : ℂ) * z^3) * xs 2) = 0 := by
    linear_combination ((-3 : ℂ) * z^10 + (-8 : ℂ) * z^11 + (-4 : ℂ) * z^12) * hb0 + ((-3 : ℂ) * z^10 + (-8 : ℂ) * z^11 + (-4 : ℂ) * z^12) * hb1 + ((6 : ℂ) * z^9 + (22 : ℂ) * z^10 + (18 : ℂ) * z^11 + (-5 : ℂ) * z^12 + (-2 : ℂ) * z^13) * hb2 + ((-3 : ℂ) * z^10 + (-8 : ℂ) * z^11 + (-4 : ℂ) * z^12) * hb3
  have b2 : ((-3 : ℂ) + (-14 : ℂ) * z^1 + (-20 : ℂ) * z^2 + (-8 : ℂ) * z^3) * xs 2 = 0 :=
    (mul_eq_zero.mp eb2).resolve_left (pow_ne_zero _ hz)
  have e2 : (75 : ℂ) * xs 2 = 0 := by
    linear_combination ((-1072 : ℂ) + (-3712 : ℂ) * z^1 + (-2176 : ℂ) * z^2) * a2 + ((-1097 : ℂ) + (-2166 : ℂ) * z^1 + (-1416 : ℂ) * z^2 + (-272 : ℂ) * z^3) * b2
  have ea3 : z^14 * (((3 : ℂ) + (10 : ℂ) * z^1 + (12 : ℂ) * z^2 + (6 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 3) = 0 := by
    linear_combination ((2 : ℂ) * z^9 + (7 : ℂ) * z^10 + (9 : ℂ) * z^11 + (7 : ℂ) * z^12 + (3 : ℂ) * z^13 + (-1 : ℂ) * z^14) * ha0 + ((6 : ℂ) * z^11 + (17 : ℂ) * z^12 + (14 : ℂ) * z^13 + (3 : ℂ) * z^14) * ha1 + ((-3 : ℂ) * z^10 + (-10 : ℂ) * z^11 + (-12 : ℂ) * z^12 + (-6 : ℂ) * z^13 + (-1 : ℂ) * z^14) * ha2 + ((-3 : ℂ) * z^10 + (-10 : ℂ) * z^11 + (-9 : ℂ) * z^12 + (-2 : ℂ) * z^13) * ha3
  have a3 : ((3 : ℂ) + (10 : ℂ) * z^1 + (12 : ℂ) * z^2 + (6 : ℂ) * z^3 + (1 : ℂ) * z^4) * xs 3 = 0 :=
    (mul_eq_zero.mp ea3).resolve_left (pow_ne_zero _ hz)
  have eb3 : z^13 * (((-3 : ℂ) + (-14 : ℂ) * z^1 + (-20 : ℂ) * z^2 + (-8 : ℂ) * z^3) * xs 3) = 0 := by
    linear_combination ((3 : ℂ) * z^9 + (11 : ℂ) * z^10 + (12 : ℂ) * z^11 + (4 : ℂ) * z^12) * hb0 + ((-3 : ℂ) * z^10 + (-8 : ℂ) * z^11 + (-4 : ℂ) * z^12) * hb1 + ((-4 : ℂ) * z^8 + (-15 : ℂ) * z^9 + (-14 : ℂ) * z^10 + (-2 : ℂ) * z^11 + (-5 : ℂ) * z^12 + (-2 : ℂ) * z^13) * hb2 + ((3 : ℂ) * z^9 + (8 : ℂ) * z^10 + (4 : ℂ) * z^11) * hb3
  have b3 : ((-3 : ℂ) + (-14 : ℂ) * z^1 + (-20 : ℂ) * z^2 + (-8 : ℂ) * z^3) * xs 3 = 0 :=
    (mul_eq_zero.mp eb3).resolve_left (pow_ne_zero _ hz)
  have e3 : (75 : ℂ) * xs 3 = 0 := by
    linear_combination ((-1072 : ℂ) + (-3712 : ℂ) * z^1 + (-2176 : ℂ) * z^2) * a3 + ((-1097 : ℂ) + (-2166 : ℂ) * z^1 + (-1416 : ℂ) * z^2 + (-272 : ℂ) * z^3) * b3
  have hc : (75 : ℂ) ≠ 0 := by norm_num
  exact ⟨(mul_eq_zero.mp e0).resolve_left hc, (mul_eq_zero.mp e1).resolve_left hc, (mul_eq_zero.mp e2).resolve_left hc, (mul_eq_zero.mp e3).resolve_left hc⟩

end Paper.Transfer
