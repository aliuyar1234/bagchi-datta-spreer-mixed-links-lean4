module
public import Bagchi.Orders
meta import Bagchi.Orders
import Mathlib.Tactic.Eval

/-! `eval%` supplies only witness data. The kernel evaluates the propositions
on these data one vertex at a time to bound peak memory. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
public section
namespace Bagchi

private theorem c0  : ∃ o, orderCheck 0 o  := ⟨eval% orders 0,  by decide +kernel⟩
private theorem c1  : ∃ o, orderCheck 1 o  := ⟨eval% orders 1,  by decide +kernel⟩
private theorem c2  : ∃ o, orderCheck 2 o  := ⟨eval% orders 2,  by decide +kernel⟩
private theorem c3  : ∃ o, orderCheck 3 o  := ⟨eval% orders 3,  by decide +kernel⟩
private theorem c4  : ∃ o, orderCheck 4 o  := ⟨eval% orders 4,  by decide +kernel⟩
private theorem c5  : ∃ o, orderCheck 5 o  := ⟨eval% orders 5,  by decide +kernel⟩
private theorem c6  : ∃ o, orderCheck 6 o  := ⟨eval% orders 6,  by decide +kernel⟩
private theorem c7  : ∃ o, orderCheck 7 o  := ⟨eval% orders 7,  by decide +kernel⟩
private theorem c8  : ∃ o, orderCheck 8 o  := ⟨eval% orders 8,  by decide +kernel⟩
private theorem c9  : ∃ o, orderCheck 9 o  := ⟨eval% orders 9,  by decide +kernel⟩
private theorem c10 : ∃ o, orderCheck 10 o := ⟨eval% orders 10, by decide +kernel⟩
private theorem c11 : ∃ o, orderCheck 11 o := ⟨eval% orders 11, by decide +kernel⟩
private theorem c12 : ∃ o, orderCheck 12 o := ⟨eval% orders 12, by decide +kernel⟩

theorem orders_X : ∀ v ∈ vertices, ∃ o, orderCheck v o := by
  change ∀ v ∈ [0,1,2,3,4,5,6,7,8,9,10,11,12], ∃ o, orderCheck v o
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12⟩

theorem on_vertices : ∀ s ∈ X, s ⊆ vertices := by
  have h : Z.all (fun p => covers p.1 vertices) := by decide +kernel
  intro s hs
  obtain ⟨p, hp, hs⟩ := face_iff.mp hs
  exact hs.subset.trans (covers_iff.mp (List.all_eq_true.mp h p hp))

theorem complete_X {a b : ℕ} (ha : a ∈ vertices) (hb : b ∈ vertices) :
    ∃ s ∈ X, a ∈ s ∧ b ∈ s := by
  obtain ⟨o,ho⟩ := orders_X a ha
  have hr := (Bool.and_eq_true_iff.mp ho).2
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp hr b hb)
  have hsub : [b,a] ⊆ p.1 := covers_iff.mp (Bool.and_eq_true_iff.mp h).1
  exact ⟨p.1, face_iff.mpr ⟨p,hp,List.Sublist.refl _⟩, hsub (by simp), hsub (by simp)⟩

theorem vertex_X (v : ℕ) : [v] ∈ X ↔ v < 13 := by
  rw [← List.mem_range]
  constructor
  · exact fun h => on_vertices _ h (by simp)
  · intro hv
    obtain ⟨s,hs,hv',_⟩ := complete_X hv hv
    exact (simplicial_X.2 _ hs).2 _ (by simpa using hv')

theorem connected_X : Connected X := by
  refine ⟨⟨0, (vertex_X 0).mpr (by decide)⟩, ?_⟩
  intro a ha b hb
  exact Relation.ReflTransGen.single (complete_X (on_vertices _ ha (by simp))
    (on_vertices _ hb (by simp)))

theorem tight_X (F : Type*) [Field F] : Tight F X := by
  apply tight_of_pruning on_vertices connected_X pure_X
  intro v hv
  obtain ⟨o,ho⟩ := orders_X v hv
  simp only [orderCheck, Bool.and_eq_true] at ho
  obtain ⟨⟨⟨h2,h3⟩,h4⟩,hr⟩ := ho
  exact ⟨prune_pair h2, prune_pair h3, prune_top on_vertices oriented_X h4 hr⟩

end Bagchi
