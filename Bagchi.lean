module
public import Bagchi.CheckTight
public import Bagchi.CheckSphere
public import Bagchi.Singular

/-! Bagchi–Datta–Spreer, Problem 1.13. The same finite complex works
over every field. All indices except the argument of `Hred` and the size
argument of `Pure` in the statement below are ordinary dimensions. -/

set_option autoImplicit false
public section
namespace Bagchi

theorem counterexample (F : Type*) [Field F] :
    Simplicial X ∧ Pure X 4 ∧ (∀ v, [v] ∈ X ↔ v < 13) ∧ Tight F X ∧
    HomologySphere F (link X [12]) 2 ∧ ¬ Subsingleton (Hred F (link X [0]) 2) ∧
    ¬ ClosedHomologyManifold F X 3 := by
  refine ⟨simplicial_X, pure_X, vertex_X, tight_X F, sphere_X F, singular_X F, ?_⟩
  intro h
  have atZero := h.2.2 [0] ((vertex_X 0).mpr (by decide)) (by decide)
  exact singular_X F (atZero.2 2 (by decide))

theorem negative_over_every_field (F : Type*) [Field F] :
    ¬ ∀ d : ℕ, 1 ≤ d → ∀ K : Faces, Simplicial K → Tight F K →
      (∃ v, [v] ∈ K ∧ HomologySphere F (link K [v]) (d - 1)) →
      ClosedHomologyManifold F K d := by
  intro h
  obtain ⟨hs, _, hv, ht, hl, _, hn⟩ := counterexample F
  exact hn (h 3 (by decide) X hs ht ⟨12, (hv 12).mpr (by decide), hl⟩)

theorem problem_1_13 :
    ¬ ∀ (F : Type) [Field F] (d : ℕ), 1 ≤ d → ∀ K : Faces, Simplicial K →
      Connected K → (∀ W : Set ℕ, ∀ i : ℕ, Function.Injective (inclusion F K W i)) →
      (∃ v, [v] ∈ K ∧ HomologySphere F (link K [v]) (d - 1)) →
      ClosedHomologyManifold F K d := by
  intro h
  apply negative_over_every_field ℚ
  exact fun d hd K hs ht => h ℚ d hd K hs ht.1 ht.2

#print axioms counterexample
#print axioms negative_over_every_field
#print axioms problem_1_13

end Bagchi
