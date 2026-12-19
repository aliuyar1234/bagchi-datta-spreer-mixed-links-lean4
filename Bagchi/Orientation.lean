module
public import Bagchi.Pivots

/-! The integral top cycle and its restrictions. Independence after one
column is removed makes the kernel at the indicated rows a line. -/

set_option autoImplicit false
@[expose] public section
namespace Bagchi

abbrev Signed := List (Face × ℤ)

def weight (z : Signed) (s : Face) : ℤ :=
  (z.map fun p => if s == p.1 then p.2 else 0).sum

def flux (z : Signed) (r : Face) : ℤ :=
  ((z.filter fun p => (rows p.1).contains r).map fun p => p.2 * inc p.1 r).sum

def cycleCheck (K : Faces) (n : ℕ) (z : Signed) :=
  z.all fun p => (grade K n).contains p.1 && (rows p.1).all fun r => flux z r == 0

noncomputable def chainOf (F : Type*) [Field F] (z : Signed) : Chain F :=
  (z.map fun p => (p.2 : F) • simplex F p.1).sum

variable (F : Type*) [Field F] {K : Faces} {n : ℕ} {z : Signed}

lemma chainOf_apply (z : Signed) (s : Face) : chainOf F z s = (weight z s : F) := by
  unfold chainOf weight
  induction z with
  | nil => simp
  | cons p z ih =>
    simp only [List.map_cons, List.sum_cons, add_apply, ih, Int.cast_add, smul_apply]
    simp [simplex, Finsupp.single_apply, apply_ite Int.cast]

lemma d_chainOf (z : Signed) (r : Face) : d F (chainOf F z) r = (flux z r : F) := by
  induction z with
  | nil => simp [chainOf, flux]
  | cons p z ih =>
    have he : chainOf F (p :: z) = (p.2 : F) • simplex F p.1 + chainOf F z := by
      simp [chainOf]
    rw [he, map_add, add_apply, ih]
    by_cases hr : r ∈ rows p.1
    · simp [flux, hr, column_entry]
    · simp [flux, hr, column_entry, inc_zero hr]

private lemma weight_zero (s : Face) (h : ∀ p ∈ z, s ≠ p.1) : weight z s = 0 := by
  unfold weight
  induction z with
  | nil => rfl
  | cons p z ih =>
    rw [List.forall_mem_cons] at h
    rw [List.map_cons, List.sum_cons, ih h.2]
    simp [h.1]

private lemma flux_zero (r : Face) (h : ∀ p ∈ z, r ∉ rows p.1) : flux z r = 0 := by
  unfold flux
  induction z with
  | nil => rfl
  | cons p z ih =>
    rw [List.forall_mem_cons] at h
    simpa [h.1] using ih h.2

lemma checked_cycle (hz : cycleCheck K n z) : chainOf F z ∈ cycles F K n true := by
  simp only [cycleCheck, List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hz
  rw [mem_cycles, mem_chains]
  constructor
  · intro s hs
    by_contra he
    have h : ∀ p ∈ z, s ≠ p.1 := fun p hp e => he (e.symm ▸ (hz p hp).1)
    simp [chainOf_apply, weight_zero s h] at hs
  · ext r
    have h : flux z r = 0 := by
      by_cases hm : ∃ p ∈ z, r ∈ rows p.1
      · obtain ⟨p, hp, hr⟩ := hm
        exact (hz p hp).2 r hr
      · push Not at hm
        exact flux_zero r hm
    simp [d_chainOf, h]

def traceCheck (a : Face) (G L : Faces) := G.all fun s => !covers a s || L.contains s

variable {F} {L : Faces} {a s : Face} {c : Chain F}

lemma trace_check (h : traceCheck a (grade K n) L) (hc : c ∈ chains F K n) : TraceOn a L c := by
  intro t ht hne
  have he := List.all_eq_true.mp h t (mem_chains.mp hc t hne)
  simpa [covers_iff.mpr ht] using he

def lineCheck (a : Face) (G : Faces) (z : Signed) : Faces → Bool
  | [] => false
  | s :: tail => unitSign (weight z s) && traceCheck a G (s :: tail) && independent a tail

lemma line_clear (h : lineCheck a (grade K n) z L) (hz : chainOf F z ∈ cycles F K n true)
    (hc : c ∈ chains F K n) (hd : Clear a (d F c)) :
    ∃ b : F, Clear a (c - b • chainOf F z) := by
  cases L with
  | nil => contradiction
  | cons s L =>
    simp only [lineCheck, Bool.and_eq_true] at h
    obtain ⟨⟨hu, ht⟩, hi⟩ := h
    have hs : chainOf F z s ≠ 0 := by rw [chainOf_apply]; exact unit_ne hu
    obtain ⟨hzc,hzd⟩ := mem_cycles.mp hz
    refine ⟨c s / chainOf F z s, independent_clear hi ?_ ?_⟩
    · exact trace_tail (trace_sub (trace_check ht hc) (trace_check ht hzc) _) (cancel_at hs c)
    · rwa [map_sub, map_smul, hzd, smul_zero, sub_zero]

lemma line_nonzero (h : lineCheck a (grade K n) z L) : chainOf F z ≠ 0 := by
  cases L with
  | nil => contradiction
  | cons s L =>
    simp only [lineCheck, Bool.and_eq_true] at h
    have hs : chainOf F z s ≠ 0 := by rw [chainOf_apply]; exact unit_ne h.1.1
    intro he
    simp [he] at hs

end Bagchi
