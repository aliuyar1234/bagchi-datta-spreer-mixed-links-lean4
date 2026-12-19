module
public import Bagchi

/-! A second statement for review. Its type uses only Lean and Mathlib.
It specifies the boundary by indexed deletion and tightness by the equality
of boundary spaces after restriction to an induced subcomplex. -/

set_option autoImplicit false
open scoped Classical
public section
namespace Bagchi

private lemma byIndex (s : Face) : rows s = (List.range s.length).map s.eraseIdx := by
  induction s with
  | nil => rfl
  | cons v s ih => simp [rows, ih, List.range_succ_eq_map, Function.comp_def]

private lemma byAlternatingSum (F : Type*) [Field F] :
    d F = Finsupp.linearCombination F (fun s : List ℕ =>
      ((List.range s.length).map fun j => Finsupp.single (s.eraseIdx j) (1 : F)).alternatingSum) := by
  have alt (l : Faces) : alternating F l = (l.map (simplex F)).alternatingSum := by
    induction l with
    | nil => rfl
    | cons r l ih => simp [alternating, ih]
  unfold d
  congr 1
  funext s
  simp only [column, alt, byIndex, List.map_map, Function.comp_def, simplex]

private theorem restrict_boundaries (F : Type*) [Field F] (W : Set ℕ) (i : ℕ) :
    chains F (induced X W) (i+1) ⊓ boundaries F X (i+1) = boundaries F (induced X W) (i+1) := by
  apply le_antisymm
  · intro c hc
    have hz : c ∈ cycles F (induced X W) (i+1) false :=
      ⟨hc.1, (boundaries_le_cycles simplicial_X (i+1) false hc.2).2⟩
    let a : cycles F (induced X W) (i+1) false := ⟨c,hz⟩
    have h : inclusion F X W i (Submodule.Quotient.mk a) = 0 := by
      change (Submodule.Quotient.mk (⟨c, _⟩ : cycles F X (i+1) false) : H F X i) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr hc.2
    have he := (tight_X F).2 W i (h.trans (map_zero _).symm)
    rw [Submodule.Quotient.mk_eq_zero] at he
    exact he
  · exact le_inf ((boundaries_le_cycles (simplicial_induced simplicial_X W) _ true).trans inf_le_left)
      (Submodule.map_mono (induced_le F X W _))

universe u

theorem explicit_witness :
    ∃ K : List (List ℕ),
      let complex (Y : List (List ℕ)) (m : ℕ) :=
        ([] ∈ Y ∧ ∀ s ∈ Y, s.Pairwise (· < ·) ∧ ∀ t ∈ s.sublists, t ∈ Y) ∧
        ∀ s ∈ Y, ∃ t ∈ Y, t.length = m ∧ s ∈ t.sublists
      let lk (Y : List (List ℕ)) (s : List ℕ) :=
        (Y.filter fun t => s.all t.contains).map fun t => t.filter fun v => !s.contains v
      let L := lk K [12]
      complex K 4 ∧ (∀ v, [v] ∈ K ↔ v < 13) ∧
      (∀ v < 13, ∀ w < 13, ∃ s ∈ K, v ∈ s ∧ w ∈ s) ∧ complex L 3 ∧
      ∀ (F : Type u) [Field F],
        let δ := Finsupp.linearCombination F (fun s : List ℕ =>
          ((List.range s.length).map fun j => Finsupp.single (s.eraseIdx j) (1 : F)).alternatingSum)
        let C (Y : List (List ℕ)) (n : ℕ) :=
          Finsupp.supported F F {s : List ℕ | s ∈ Y ∧ s.length = n}
        let B (Y : List (List ℕ)) (n : ℕ) := (C Y (n+1)).map δ
        let Q {M : Type u} [AddCommGroup M] [Module F M] (Z A : Submodule F M) :=
          Z ⧸ A.comap Z.subtype
        let reduced (Y : List (List ℕ)) (n : ℕ) :=
          Q (C Y n ⊓ LinearMap.ker δ) (B Y n)
        (∀ (W : Set ℕ) (i : ℕ),
          let I := K.filter fun s => decide (∀ v ∈ s, v ∈ W)
          C I (i+1) ⊓ B K (i+1) = B I (i+1)) ∧
        (∀ s ∈ L, let Y := lk L s
          Nonempty (reduced Y (3 - s.length) ≃ₗ[F] F) ∧
          ∀ n, n ≠ 3 - s.length → Subsingleton (reduced Y n)) ∧
        ¬ Subsingleton (reduced (lk K [0]) 2) := by
  have hs := sphere_X ℚ
  refine ⟨X, ⟨simplicial_X, pure_X⟩, vertex_X, ?_, ⟨hs.1, hs.2.1⟩, ?_⟩
  · exact fun _ hv _ hw => complete_X (List.mem_range.mpr hv) (List.mem_range.mpr hw)
  intro F inst
  have hc : (fun (Y : List (List ℕ)) (n : ℕ) =>
      Finsupp.supported F F {s : List ℕ | s ∈ Y ∧ s.length = n}) = chains F := by
    funext Y n
    simp only [chains, mem_grade]
  rw [← byAlternatingSum F, hc]
  refine ⟨?_, (sphere_X F).2.2, singular_X F⟩
  intro W i
  have hi : X.filter (fun s => decide (∀ v ∈ s, v ∈ W)) = induced X W := by
    unfold induced
    apply List.filter_congr
    intro s _
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    rfl
  rw [hi]
  exact restrict_boundaries F W i

#print axioms explicit_witness

end Bagchi
