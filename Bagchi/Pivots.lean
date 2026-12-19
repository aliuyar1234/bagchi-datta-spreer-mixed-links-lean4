module
public import Bagchi.Homology

/-! Integral incidence tests. A pivot row through `a` forces a second
nonzero column unless the given column already has coefficient zero. -/

set_option autoImplicit false
@[expose] public section
namespace Bagchi

def unitSign (i : ℤ) := (i == 1 || i == -1)

def altAt (r : Face) : Faces → ℤ
  | [] => 0
  | s :: l => (if r == s then 1 else 0) - altAt r l

def inc (s r : Face) := altAt r (rows s)

def covers (s t : Face) := s.all t.contains

@[simp] lemma covers_iff {s t : Face} : covers s t ↔ s ⊆ t := by
  simp [covers, List.subset_def]

lemma row_shape {r s : Face} (h : r ∈ rows s) : r.Sublist s ∧ r.length + 1 = s.length := by
  induction s generalizing r with
  | nil => simp [rows] at h
  | cons v s ih =>
    simp only [rows, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨t,ht,rfl⟩
    · exact ⟨(List.Sublist.refl _).cons _, rfl⟩
    · exact ⟨(ih ht).1.cons_cons _, congrArg Nat.succ (ih ht).2⟩

def pivot (a s : Face) (tail : Faces) (allow : Face → Bool) :=
  (rows s).any fun r => covers a r && unitSign (inc s r) &&
    tail.all fun t => !(rows t).contains r || allow t

def sweep (p : Face → Faces → Bool) : Faces → Bool
  | [] => true
  | s :: tail => p s tail && sweep p tail

def independent (a : Face) := sweep fun s tail => pivot a s tail (fun _ => false)

variable {F : Type*} [Field F] {a r s : Face} {L : Faces} {c : Chain F}

lemma unit_ne {i : ℤ} (h : unitSign i) : (i : F) ≠ 0 := by
  simp [unitSign] at h
  rcases h with rfl | rfl <;> simp

lemma column_entry (F : Type*) [Field F] (s r : Face) : column F s r = (inc s r : F) := by
  unfold column inc
  induction rows s with
  | nil => simp [alternating, altAt]
  | cons t ts ih =>
    by_cases e : r = t
    · subst t; simp [alternating, altAt, simplex, ih]
    · simp [alternating, altAt, simplex, e, ih]

lemma inc_zero (h : r ∉ rows s) : inc s r = 0 := by
  unfold inc
  generalize rows s = l at *
  induction l with
  | nil => rfl
  | cons t ts ih =>
    rw [List.mem_cons, not_or] at h
    simp [altAt, h.1, ih h.2]

lemma column_row (h : column F s r ≠ 0) : r ∈ rows s := by
  by_contra he
  simp [column_entry, inc_zero he] at h

/-- In either convention the denominator of homology is the entire boundary space. -/
theorem boundaries_le_cycles {K : Faces} (h : Simplicial K) (n : ℕ) (aug : Bool) :
    boundaries F K n ≤ cycles F K n aug := by
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [d, Finsupp.linearCombination_apply, Finsupp.sum]
    apply Submodule.sum_mem
    intro s hs
    apply Submodule.smul_mem
    obtain ⟨hm, hl⟩ := mem_grade.mp (mem_chains.mp hc s (Finsupp.mem_support_iff.mp hs))
    apply mem_chains.mpr
    intro r hr
    obtain ⟨hr, he⟩ := row_shape (column_row hr)
    exact mem_grade.mpr ⟨(h.2 s hm).2 r (List.mem_sublists.mpr hr), Nat.succ.inj (he.trans hl)⟩
  · split <;> simp

/-- Only coefficients at faces containing `a` are subject to the trace conditions. -/
def TraceOn (a : Face) (L : Faces) (c : Chain F) := ∀ s, a ⊆ s → c s ≠ 0 → s ∈ L
def Clear (a : Face) (c : Chain F) := ∀ s, a ⊆ s → c s = 0

lemma trace_tail (h : TraceOn a (s :: L) c) (hz : c s = 0) : TraceOn a L c := by
  intro t ht hne
  exact (List.mem_cons.mp (h t ht hne)).resolve_left (by rintro rfl; contradiction)

lemma clear_nil (h : TraceOn a [] c) : Clear a c := by
  intro t ht
  exact by_contra fun hn => List.not_mem_nil (h t ht hn)

lemma pivot_witness {allow : Face → Bool} (hp : pivot a s L allow)
    (hc : TraceOn a (s :: L) c) (hd : Clear a (d F c)) (hs : c s ≠ 0) :
    ∃ t, c t ≠ 0 ∧ allow t := by
  obtain ⟨r, _, hr⟩ := List.any_eq_true.mp hp
  simp only [Bool.and_eq_true, covers_iff, List.all_eq_true] at hr
  obtain ⟨⟨har, hu⟩, ht⟩ := hr
  by_contra! hn
  have he : d F c r = c s * column F s r := by
    rw [d, Finsupp.linearCombination_apply, Finsupp.sum_apply]
    refine Finsupp.sum_eq_single s (fun t hne hts => ?_) (fun _ => by simp)
    by_cases h : r ∈ rows t
    · have hmem := (List.mem_cons.mp (hc t (har.trans (row_shape h).1.subset) hne)).resolve_left hts
      have ht' := ht t hmem
      simp [h, hn t hne] at ht'
    · simp [column_entry, inc_zero h]
  rw [hd r har, column_entry] at he
  exact mul_ne_zero hs (unit_ne hu) he.symm

lemma independent_clear (h : independent a L) (hc : TraceOn a L c)
    (hd : Clear a (d F c)) : Clear a c := by
  induction L with
  | nil => exact clear_nil hc
  | cons s L ih =>
    obtain ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp h
    apply ih ht (trace_tail hc _)
    by_contra hne
    obtain ⟨_, _, e⟩ := pivot_witness hp hc hd hne
    contradiction

lemma cancel_at {z : Chain F} (hu : z s ≠ 0) (c : Chain F) :
    (c - (c s / z s) • z) s = 0 := by
  rw [sub_apply, smul_apply, smul_eq_mul, div_mul_cancel₀ _ hu, sub_self]

lemma trace_sub {z : Chain F} (hc : TraceOn a L c) (hz : TraceOn a L z) (b : F) :
    TraceOn a L (c - b • z) := by
  intro t ht hne
  by_contra hn
  have h1 := not_not.mp (mt (hc t ht) hn)
  have h2 := not_not.mp (mt (hz t ht) hn)
  simp [h1, h2] at hne

end Bagchi
