module
public import Bagchi.Orientation

/-! Eliminate a vertex from a filling without introducing any new vertices.
This is checked in chain indices 2, 3 (simplex boundaries) and 4 (orientation). -/

set_option autoImplicit false
@[expose] public section
namespace Bagchi

def Prune (F : Type*) [Field F] (K : Faces) (n v : ℕ) : Prop :=
  ∀ (W : Set ℕ) (c : Chain F), c ∈ chains F (induced K W) n → Clear [v] (d F c) →
    ∃ b ∈ chains F (induced K W) n, d F b = d F c ∧ Clear [v] b

def addVertex (v : ℕ) : Face → Face
  | [] => [v]
  | w :: f => if v < w then v :: w :: f else if v == w then w :: f else w :: addVertex v f

/-- The formal simplex on `s ∪ t` need not be a face. Its boundary must
consist of available faces, with no previously eliminated face at `a`. -/
def joinFace (s t : Face) : Face := t.foldr addVertex s

def canCancel (a : Face) (G L : Faces) (s t : Face) : Bool :=
  let u := joinFace s t
  unitSign (inc u s) && (rows u).all fun r => G.contains r && covers r (s ++ t) &&
    (!covers a r || L.contains r)

def pairStep (a : Face) (G : Faces) (s : Face) (tail : Faces) :=
  pivot a s tail (canCancel a G (s :: tail) s)

def pairCheck (a : Face) (G L : Faces) := traceCheck a G L && sweep (pairStep a G) L

def reachCheck (V a : Face) (z : Signed) :=
  V.all fun v => z.any fun p => covers (v :: a) p.1 && unitSign (weight z p.1)

variable {F : Type*} [Field F] {K L : Faces} {a s t V : Face} {n v : ℕ}
  {c : Chain F} {W : Set ℕ} {z : Signed}

private lemma cancellation (h : canCancel a (grade K n) L s t)
    (hc : c ∈ chains F (induced K W) n) (hs : c s ≠ 0) (ht : c t ≠ 0) :
    column F (joinFace s t) s ≠ 0 ∧ column F (joinFace s t) ∈ chains F (induced K W) n ∧
      TraceOn a L (column F (joinFace s t)) := by
  obtain ⟨hu, hr⟩ := Bool.and_eq_true_iff.mp h
  have hst : On W (s ++ t) := by
    intro u hmem
    rcases List.mem_append.mp hmem with h' | h'
    · exact (grade_induced.mp (mem_chains.mp hc s hs)).2 u h'
    · exact (grade_induced.mp (mem_chains.mp hc t ht)).2 u h'
  refine ⟨by rw [column_entry]; exact unit_ne hu, mem_chains.mpr ?_, ?_⟩
  · intro r hne
    have hh := List.all_eq_true.mp hr r (column_row hne)
    simp only [Bool.and_eq_true, List.contains_iff_mem, covers_iff] at hh
    exact grade_induced.mpr ⟨hh.1.1, fun u hu => hst u (hh.1.2 hu)⟩
  · intro r har hne
    have hh := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hr r (column_row hne))).2
    simpa [covers_iff.mpr har] using hh

private lemma pair_sweep (h : sweep (pairStep a (grade K n)) L)
    (hc : c ∈ chains F (induced K W) n) (hd : Clear a (d F c)) (hl : TraceOn a L c) :
    ∃ b ∈ chains F (induced K W) n, d F b = d F c ∧ Clear a b := by
  induction L generalizing c with
  | nil => exact ⟨c, hc, rfl, clear_nil hl⟩
  | cons s L ih =>
    obtain ⟨hp, hl'⟩ := Bool.and_eq_true_iff.mp h
    by_cases hs : c s = 0
    · exact ih hl' hc hd (trace_tail hl hs)
    obtain ⟨t, ht, hst⟩ := pivot_witness hp hl hd hs
    obtain ⟨hu, hf, hm⟩ := cancellation hst hc hs ht
    let b := c s / column F (joinFace s t) s
    have he : d F (c - b • column F (joinFace s t)) = d F c := by simp
    rw [← he]
    exact ih hl' (Submodule.sub_mem _ hc (Submodule.smul_mem _ b hf)) (he.symm ▸ hd)
      (trace_tail (trace_sub hl hm b) (cancel_at hu c))

theorem prune_pair (h : pairCheck [v] (grade K n) L) : Prune F K n v := by
  obtain ⟨ht, hp⟩ := Bool.and_eq_true_iff.mp h
  intro W c hc hd
  exact pair_sweep hp hc hd (trace_check ht (induced_le F K W _ hc))

private lemma all_reached (h : reachCheck V a z) (hc : c ∈ chains F (induced K W) n)
    {b : F} (hb : b ≠ 0) (he : Clear a (c - b • chainOf F z)) : On W V := by
  intro u hu
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp (List.all_eq_true.mp h u hu)
  rw [Bool.and_eq_true, covers_iff, List.cons_subset] at hp
  have hne : c p.1 ≠ 0 := by
    have eq := he p.1 hp.1.2
    rw [sub_apply, sub_eq_zero, smul_apply, smul_eq_mul, chainOf_apply] at eq
    rw [eq]
    exact mul_ne_zero hb (unit_ne hp.2)
  exact (grade_induced.mp (mem_chains.mp hc _ hne)).2 u hp.1.1

theorem prune_top (hV : ∀ s ∈ K, s ⊆ V) (hz : cycleCheck K n z)
    (hl : lineCheck [v] (grade K n) z L) (hr : reachCheck V [v] z) : Prune F K n v := by
  intro W c hc hd
  have hz' := checked_cycle F hz
  obtain ⟨b, he⟩ := line_clear hl hz' (induced_le F K W _ hc) hd
  obtain ⟨hzc, hzd⟩ := mem_cycles.mp hz'
  refine ⟨_, Submodule.sub_mem _ hc ?_, ?_, he⟩
  · by_cases hb : b = 0
    · simp [hb]
    have hw := all_reached hr hc hb he
    apply Submodule.smul_mem
    apply mem_chains.mpr
    intro s hs
    have ht := mem_chains.mp hzc s hs
    exact grade_induced.mpr ⟨ht, fun u hu => hw u (hV s (mem_grade.mp ht).1 hu)⟩
  · simp [hzd]

lemma length_le_of_pure {m : ℕ} (h : Pure K m) (hs : s ∈ K) : s.length ≤ m := by
  obtain ⟨t, _, rfl, ht⟩ := h s hs
  exact (List.mem_sublists.mp ht).length_le

private lemma restrict_filling (h : ∀ v ∈ V, Prune F K n v)
    (hc : c ∈ chains F K n) (hs : ∀ s, c s ≠ 0 → On (W ∪ {v | v ∈ V}) s)
    (hd : ∀ r, d F c r ≠ 0 → On W r) : ∃ b ∈ chains F (induced K W) n, d F b = d F c := by
  induction V generalizing c with
  | nil =>
    exact ⟨c, mem_chains.mpr fun s hne => grade_induced.mpr
      ⟨mem_chains.mp hc _ hne, by simpa using hs s hne⟩, rfl⟩
  | cons v V ih =>
    rw [List.forall_mem_cons] at h
    by_cases hv : v ∈ W
    · refine ih h.2 hc (fun s he u hu => ?_) hd
      rcases hs s he u hu with hm | hm
      · exact Or.inl hm
      · rcases List.mem_cons.mp hm with rfl | ht
        · exact Or.inl hv
        · exact Or.inr ht
    have hW : c ∈ chains F (induced K (W ∪ {u | u ∈ v :: V})) n :=
      mem_chains.mpr fun s he => grade_induced.mpr ⟨mem_chains.mp hc s he, hs s he⟩
    have hclear : Clear [v] (d F c) := by
      intro r hr
      by_contra he
      exact hv (hd r he v (hr (by simp)))
    obtain ⟨b, hb, he, hvb⟩ := h.1 _ _ hW hclear
    rw [← he] at hd ⊢
    refine ih h.2 (induced_le F K _ _ hb) (fun s hne u hu => ?_) hd
    rcases (grade_induced.mp (mem_chains.mp hb s hne)).2 u hu with hm | hm
    · exact Or.inl hm
    · rcases List.mem_cons.mp hm with rfl | ht
      · exact (hne (hvb s (by simpa [List.subset_def] using hu))).elim
      · exact Or.inr ht

theorem tight_of_pruning (hV : ∀ s ∈ K, s ⊆ V) (hc : Connected K) (hp : Pure K 4)
    (h : ∀ v ∈ V, Prune F K 2 v ∧ Prune F K 3 v ∧ Prune F K 4 v) : Tight F K := by
  refine ⟨hc, fun W i => inducedMap_injective _ _ ?_⟩
  rintro x hx ⟨c, hc', rfl⟩
  apply mem_boundaries.mpr
  by_cases hi : i + 2 ≤ 4
  · have hd : d F c ∈ chains F (induced K W) (i + 1) := hx.1
    refine restrict_filling (V := V) ?_ hc' (fun s he v hv =>
      Or.inr (hV s (mem_grade.mp (mem_chains.mp hc' s he)).1 hv))
      (fun r hr => (grade_induced.mp (mem_chains.mp hd r hr)).2)
    intro v hv
    obtain ⟨h2,h3,h4⟩ := h v hv
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
    · exact h2
    · exact h3
    · exact h4
  · refine ⟨c, mem_chains.mpr ?_, rfl⟩
    intro s hs
    obtain ⟨hm, hlen⟩ := mem_grade.mp (mem_chains.mp hc' s hs)
    have := length_le_of_pure hp hm
    omega

end Bagchi
