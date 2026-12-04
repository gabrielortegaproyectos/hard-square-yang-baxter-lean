import Paper.Sections.A4ActualRank8

namespace Paper.Transfer

open Paper.FaceEquation

/-- Additive, not logarithmic, coordinates are essential at hard hexagons:
the sixth indexed weight is zero. -/
def hhTangentReference {R : Type*} [CommRing R] : Types R :=
  fun _ => ![1,1,1,1,1,2,0]

def hhTransverse {R : Type*} [Zero R] (xs : Fin 8 → R) : Types R :=
  ![![0,xs 0,0,0,xs 1,xs 2,xs 3],![0,xs 4,0,0,xs 5,xs 6,xs 7]]

def hhBasis {R : Type*} [Zero R] [One R] (c : Fin 8) : Types R :=
  hhTransverse (fun j => if j=c then 1 else 0)

def hhKernelVector {R : Type*} [CommRing R] : Fin 8 → R :=
  ![-1,1,-2,1,-1,1,-2,1]

def hhStripFactor {R : Type*} [Zero R] {n : ℕ}
    (Q : Types R) (x y : Row n × Bit) (i : Fin (n+1)) : R :=
  binary (Q (y.2+⟨i.val%2,Nat.mod_lt _ (by decide)⟩))
    (y.1.val i) (y.1.val (i+1)) (x.1.val i) (x.1.val (i+1))

def hhStripSlope {R : Type*} [CommRing R] {n : ℕ}
    (Q H : Types R) (x y : Row n × Bit) : R :=
  if x.2=1-y.2 then
    ∑ i : Fin (n+1), (∏ j ∈ Finset.univ.erase i, hhStripFactor Q x y j) *
      hhStripFactor H x y i
  else 0

def hhCommSlope {R : Type*} [CommRing R] {n M : ℕ}
    (E : Fin M → Row n × Bit) (Q H : Types R) (i k : Fin M) : R :=
  ∑ j : Fin M, (staggeredTransfer Q (E i) (E j) * hhStripSlope Q H (E j) (E k) -
    hhStripSlope Q H (E i) (E j) * staggeredTransfer Q (E j) (E k))


end Paper.Transfer
