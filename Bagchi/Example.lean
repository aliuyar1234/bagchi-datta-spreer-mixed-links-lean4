module
public import Bagchi.Orientation
import Mathlib.Tactic.Eval

/-! A signed list of the 73 tetrahedra. `X` contains exactly their subfaces. -/

set_option autoImplicit false
@[expose] public section
namespace Bagchi

def Z : Signed := [
  ([0,1,2,3],-1), ([0,1,2,7],1), ([0,1,3,6],-1), ([0,1,4,5],-1),
  ([0,1,4,8],1), ([0,1,5,9],-1), ([0,1,6,8],-1), ([0,1,7,9],1),
  ([0,2,3,5],1), ([0,2,4,6],-1), ([0,2,4,7],1), ([0,2,5,6],1),
  ([0,3,4,5],1), ([0,3,4,7],-1), ([0,3,6,7],1), ([0,4,6,8],1),
  ([0,5,6,7],-1), ([0,5,7,10],-1), ([0,5,9,10],1), ([0,7,9,12],-1),
  ([0,7,10,12],1), ([0,9,10,11],-1), ([0,9,11,12],-1), ([0,10,11,12],1),
  ([1,2,3,4],-1), ([1,2,4,5],-1), ([1,2,5,6],-1), ([1,2,6,7],-1),
  ([1,3,4,7],1), ([1,3,5,6],1), ([1,3,5,7],-1), ([1,4,6,7],1),
  ([1,4,6,11],-1), ([1,4,8,11],1), ([1,5,7,9],1), ([1,6,8,12],-1),
  ([1,6,11,12],1), ([1,8,10,11],1), ([1,8,10,12],-1), ([1,10,11,12],-1),
  ([2,3,4,10],-1), ([2,3,5,11],1), ([2,3,6,7],-1), ([2,3,6,10],1),
  ([2,3,7,11],-1), ([2,4,5,7],-1), ([2,4,6,10],-1), ([2,5,7,8],1),
  ([2,5,8,12],1), ([2,5,11,12],-1), ([2,7,8,11],-1), ([2,8,9,11],-1),
  ([2,8,9,12],1), ([2,9,11,12],1), ([3,4,5,6],1), ([3,4,6,9],1),
  ([3,4,9,12],1), ([3,4,10,12],-1), ([3,5,7,11],-1), ([3,6,9,10],-1),
  ([3,8,9,10],1), ([3,8,9,12],-1), ([3,8,10,12],1), ([4,5,6,7],1),
  ([4,6,8,11],1), ([4,6,9,10],1), ([4,9,10,12],-1), ([5,7,8,11],1),
  ([5,7,9,10],1), ([5,8,11,12],-1), ([6,8,11,12],1), ([7,9,10,12],1),
  ([8,9,10,11],1)]

-- Cache the face list as literal data. The kernel checks the cache against the definition.
def X : Faces := eval% (Z.flatMap fun p => p.1.sublists).eraseDups

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem closure_X : X = (Z.flatMap fun p => p.1.sublists).eraseDups := by
  apply eq_of_beq
  decide +kernel

lemma face_iff {s : Face} : s ∈ X ↔ ∃ p ∈ Z, s.Sublist p.1 := by
  simp [closure_X, List.mem_flatMap, List.mem_sublists]

private theorem tetrahedra : ∀ p ∈ Z, p.1.length = 4 ∧ p.1.Pairwise (· < ·) := by
  decide +kernel

theorem simplicial_X : Simplicial X := by
  refine ⟨face_iff.mpr ⟨([0,1,2,3], -1), List.mem_cons_self .., List.nil_sublist _⟩, ?_⟩
  intro s h
  obtain ⟨p, hp, hs⟩ := face_iff.mp h
  exact ⟨(tetrahedra p hp).2.sublist hs, fun t ht =>
    face_iff.mpr ⟨p, hp, (List.mem_sublists.mp ht).trans hs⟩⟩

theorem pure_X : Pure X 4 := by
  intro s h
  obtain ⟨p, hp, hs⟩ := face_iff.mp h
  exact ⟨p.1, face_iff.mpr ⟨p, hp, List.Sublist.refl _⟩, (tetrahedra p hp).1,
    List.mem_sublists.mpr hs⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem oriented_X : cycleCheck X 4 Z := by decide +kernel

end Bagchi
