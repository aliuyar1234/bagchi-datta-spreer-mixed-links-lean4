module
public import Bagchi.Example
public import Bagchi.Tight

/-! These functions only propose orders. Each order is checked afresh by
`sweep` and `traceCheck`; the proofs do not depend on the search method. -/

set_option autoImplicit false
@[expose] public section
namespace Bagchi

def orderByPivot (p : Face → Faces → Bool) : ℕ → Faces → Faces
  | 0, L => L
  | k+1, L => match L.find? (fun s => p s (L.erase s)) with
    | none => L
    | some s => s :: orderByPivot p k (L.erase s)

def topOrder (a : Face) : Faces → Faces
  | [] => []
  | s :: L => s :: orderByPivot (fun t l => pivot a t l (fun _ => false)) L.length L

def vertices := List.range 13

def canPeel (v : ℕ) (G L : Faces) (w : ℕ) :=
  let star := L.filter (covers [w])
  w != v && !star.isEmpty && star.all fun s =>
    star.all fun t => s == t || canCancel [v] G L s t

def peel (v : ℕ) (G : Faces) : ℕ → Faces → Faces
  | 0, L => L
  | k+1, L => match vertices.find? (canPeel v G L) with
    | none => L
    | some w => (L.filter (covers [w])) ++ peel v G k (L.filter fun s => !covers [w] s)

abbrev OrderData := Faces × Faces × Faces

def orders (v : ℕ) : OrderData :=
  let through := fun n => (grade X n).filter (covers [v])
  (through 2, peel v (grade X 3) 13 (through 3), topOrder [v] (through 4))

def orderCheck (v : ℕ) (o : OrderData) :=
  pairCheck [v] (grade X 2) o.1 && pairCheck [v] (grade X 3) o.2.1 &&
  lineCheck [v] (grade X 4) Z o.2.2 && reachCheck vertices [v] Z

end Bagchi
