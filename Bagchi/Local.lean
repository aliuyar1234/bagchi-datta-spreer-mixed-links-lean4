module
public import Bagchi.Orientation

/-! Certificates for all reduced homology groups of a link. In the lower
degrees each pivot either forces zero or is cleared by an actual coface. -/

set_option autoImplicit false
@[expose] public section
namespace Bagchi

def exactStep (upper : Faces) (s : Face) (L : Faces) :=
  pivot [] s L (fun _ => false) || upper.any fun t =>
    unitSign (inc t s) && (rows t).all (s :: L).contains

def exactCheck (K : Faces) (n : ℕ) (L : Faces) :=
  traceCheck [] (grade K n) L && sweep (exactStep (grade K (n+1))) L

abbrev LocalData := Signed × Faces × List Faces

def localCheck (K : Faces) (m : ℕ) (p : LocalData) :=
  (K.all fun s => s.length ≤ m) && cycleCheck K m p.1 &&
  lineCheck [] (grade K m) p.1 p.2.1 &&
  (List.range m).all fun n => exactCheck K n (p.2.2[n]?.getD [])

variable {F : Type*} [Field F] {K L : Faces} {c : Chain F} {n m : ℕ}

section Quotient
variable {M : Type*} [AddCommGroup M] [Module F M] {A B : Submodule F M}

lemma hom_zero_iff : Subsingleton (hom A B) ↔ A ≤ B := by
  constructor
  · intro h x hx
    have e : (Submodule.Quotient.mk (⟨x,hx⟩ : A) : hom A B) = 0 := h.elim _ _
    rw [Submodule.Quotient.mk_eq_zero] at e
    exact e
  · intro h
    have hz : ∀ x : hom A B, x = 0 := by
      intro x
      obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [Submodule.Quotient.mk_eq_zero]
      exact h a.property
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩

private lemma hom_line {z : M} (hz : z ∈ A) (hne : z ≠ 0)
    (h : ∀ c ∈ A, ∃ b : F, b • z = c) (hb : B = ⊥) : Nonempty (hom A B ≃ₗ[F] F) := by
  let f := LinearMap.toSpanSingleton F A ⟨z,hz⟩
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro b he
    have he' : b • z = 0 := congrArg Subtype.val he
    by_contra hb
    apply hne
    rw [← inv_smul_smul₀ hb z, he', smul_zero]
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨b,he⟩ := h y.val y.property
    exact ⟨b, Subtype.ext he⟩
  have he : B.comap A.subtype = ⊥ := by rw [hb, Submodule.comap_bot, Submodule.ker_subtype]
  exact ⟨(Submodule.quotEquivOfEqBot _ he).trans (LinearEquiv.ofBijective f ⟨hi,hs⟩).symm⟩

end Quotient

private lemma clear_eq_zero (h : Clear [] c) : c = 0 :=
  Finsupp.ext fun t => h t (List.nil_subset _)

lemma column_boundary {s : Face} (hs : s ∈ grade K (n+1)) :
    column F s ∈ boundaries F K n :=
  mem_boundaries.mpr ⟨simplex F s, Finsupp.single_mem_supported F 1 hs, d_simplex F s⟩

private lemma exact_sweep (h : sweep (exactStep (grade K (n+1))) L)
    (hc : TraceOn [] L c) (hd : d F c = 0) : c ∈ boundaries F K n := by
  induction L generalizing c with
  | nil => rw [clear_eq_zero (clear_nil hc)]; exact Submodule.zero_mem _
  | cons s L ih =>
    obtain ⟨hp, ht⟩ := Bool.and_eq_true_iff.mp h
    by_cases hs : c s = 0
    · exact ih ht (trace_tail hc hs) hd
    rcases Bool.or_eq_true_iff.mp hp with hp | hp
    · obtain ⟨_, _, he⟩ := pivot_witness hp hc (by simp [Clear, hd]) hs
      contradiction
    obtain ⟨t,hm,he⟩ := List.any_eq_true.mp hp
    obtain ⟨hu,hr⟩ := Bool.and_eq_true_iff.mp he
    have ht' : column F t s ≠ 0 := by rw [column_entry]; exact unit_ne hu
    have hl : TraceOn [] (s :: L) (column F t) := fun r _ hn =>
      List.contains_iff_mem.mp (List.all_eq_true.mp hr r (column_row hn))
    let b := c s / column F t s
    apply (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ b (column_boundary hm))).mp
    exact ih ht (trace_tail (trace_sub hc hl b) (cancel_at ht' c)) (by simp [hd])

private lemma exact_checked (h : exactCheck K n L) : Subsingleton (Hred F K n) := by
  obtain ⟨ht,hp⟩ := Bool.and_eq_true_iff.mp h
  refine hom_zero_iff.mpr ?_
  intro c hc
  obtain ⟨hc,hd⟩ := mem_cycles.mp hc
  exact exact_sweep hp (trace_check ht hc) hd

private lemma above_top (h : ∀ s ∈ K, s.length ≤ m) (hm : m < n) (hc : c ∈ chains F K n) :
    c = 0 := by
  ext s
  change c s = 0
  by_contra he
  obtain ⟨hs,hl⟩ := mem_grade.mp (mem_chains.mp hc s he)
  exact (Nat.not_le.mpr hm) (hl ▸ h s hs)

theorem local_checked {p : LocalData} (h : localCheck K m p) : SphereGroups F K m := by
  simp only [localCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hmax,hc⟩,hl⟩,hlow⟩ := h
  have hz := checked_cycle F hc
  constructor
  · apply hom_line hz (line_nonzero hl)
    · intro c he
      obtain ⟨hm,hd⟩ := mem_cycles.mp he
      obtain ⟨b,hb⟩ := line_clear hl hz hm (by simp [Clear, hd])
      exact ⟨b, (sub_eq_zero.mp (clear_eq_zero hb)).symm⟩
    · rw [Submodule.eq_bot_iff]
      rintro _ ⟨c, hm, rfl⟩
      rw [above_top hmax (Nat.lt_succ_self _) hm, map_zero]
  · intro n hn
    rcases Nat.lt_or_gt_of_ne hn with he | he
    · exact exact_checked (hlow n (List.mem_range.mpr he))
    · refine hom_zero_iff.mpr ?_
      intro c hc
      rw [above_top hmax he (mem_cycles.mp hc).1]
      exact Submodule.zero_mem _

end Bagchi
