module
public import Bagchi.Example
public import Bagchi.Local

/-! A functional on edges of the link of 0 vanishes on all triangle
boundaries there, but evaluates to -1 on the boundary of [1,2,4]. -/

set_option autoImplicit false
public section
namespace Bagchi

def witness : Signed :=
  [([1,2],-1), ([2,7],1), ([4,7],1), ([3,4],-1), ([3,5],-1), ([2,3],1)]

private def pairing (w : Signed) (s : Face) := (w.map fun p => p.2 * inc s p.1).sum

private noncomputable def cochain (F : Type*) [Field F] (w : Signed) : Chain F →ₗ[F] F :=
  (w.map fun p => (p.2 : F) • FunLike.evalLinearMap F (Chain F) p.1).sum

variable (F : Type*) [Field F]

private lemma evaluation (w : Signed) (s : Face) :
    cochain F w (column F s) = (pairing w s : F) := by
  unfold cochain pairing
  induction w with
  | nil => simp
  | cons p w ih => simp [ih, column_entry]

private theorem annihilates :
    (grade (link X [0]) 3).all (fun s => pairing witness s == 0) := by decide +kernel

private theorem cocycle {b : Chain F} (hb : b ∈ chains F (link X [0]) 3) :
    cochain F witness (d F b) = 0 := by
  rw [d, Finsupp.apply_linearCombination, Finsupp.linearCombination_apply, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro s hs
  have he := List.all_eq_true.mp annihilates s (mem_chains.mp hb _ (Finsupp.mem_support_iff.mp hs))
  simp [evaluation, beq_iff_eq.mp he]

private theorem sides : (rows [1,2,4]).all (grade (link X [0]) 2).contains := by decide +kernel

theorem singular_X : ¬ Subsingleton (Hred F (link X [0]) 2) := by
  intro h
  have hz : column F [1,2,4] ∈ cycles F (link X [0]) 2 true := by
    refine mem_cycles.mpr ⟨mem_chains.mpr ?_, d_column ..⟩
    exact fun r hr => List.contains_iff_mem.mp (List.all_eq_true.mp sides r (column_row hr))
  obtain ⟨b,hb,he⟩ := mem_boundaries.mp (hom_zero_iff.mp h hz)
  have hzero := cocycle F hb
  have hval : pairing witness [1,2,4] = -1 := by decide +kernel
  rw [he, evaluation, hval] at hzero
  simp at hzero

end Bagchi
