module
public import Bagchi.Orders
public import Bagchi.Local
meta import Bagchi.Orders
meta import Bagchi.Local
import Mathlib.Tactic.Eval

/-! The link at 12, including all 63 tests of reduced homology for its
faces. `eval%` proposes signed chains and orders, not proofs. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
public section
namespace Bagchi

private def degree (upper L : Faces) (s : Face) :=
  (upper.filter fun t => (rows t).contains s && (rows t).all L.contains).length

private def lowerOrder (upper : Faces) : ℕ → Faces → Faces
  | 0, L => L
  | k+1, L =>
    let l := L.mergeSort fun s t => degree upper L s ≤ degree upper L t
    match l.find? (fun s => exactStep upper s (L.erase s)) with
    | none => L
    | some s => s :: lowerOrder upper k (L.erase s)

private def orientAt (z : Signed) (v : ℕ) : Signed :=
  (z.filter fun p => p.1.contains v).map fun (s,w) =>
    (s.erase v, if s.idxOf v % 2 == 0 then w else -w)

private def propose (s : Face) : LocalData :=
  let L := link (link X [12]) s
  let m := 3 - s.length
  ((12 :: s).foldl orientAt Z, topOrder [] (grade L m),
    (List.range m).map fun n =>
      let G := grade L n
      lowerOrder (grade L (n+1)) G.length G)

private def samples : List (Face × LocalData) :=
  eval% (link X [12]).map fun s => (s, propose s)

private theorem all_faces : samples.map Prod.fst = link X [12] := by decide +kernel

private theorem local_tests : samples.all (fun p =>
    localCheck (link (link X [12]) p.1) (3 - p.1.length) p.2) := by decide +kernel

theorem sphere_X (F : Type*) [Field F] : HomologySphere F (link X [12]) 2 := by
  refine ⟨simplicial_link simplicial_X (by decide +kernel), ?_, ?_⟩
  · unfold Pure; decide +kernel
  · intro s hs
    rw [← all_faces, List.mem_map] at hs
    obtain ⟨p,hp,rfl⟩ := hs
    exact local_checked (List.all_eq_true.mp local_tests p hp)

end Bagchi
