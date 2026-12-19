module
public import Mathlib.Data.List.Sublists
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! Finite ordered simplicial complexes, augmented simplicial chains, and the
actual induced maps on ordinary homology. Chain indices count vertices: the
empty simplex has index 0, a vertex has index 1, and so on. -/

set_option autoImplicit false

@[expose] public section
namespace Bagchi

abbrev Face := List ℕ
abbrev Faces := List Face

def Simplicial (K : Faces) : Prop :=
  [] ∈ K ∧ ∀ s ∈ K, s.Pairwise (· < ·) ∧ ∀ t ∈ s.sublists, t ∈ K

def Pure (K : Faces) (m : ℕ) : Prop :=
  ∀ s ∈ K, ∃ t ∈ K, t.length = m ∧ s ∈ t.sublists

def Connected (K : Faces) : Prop :=
  (∃ v, [v] ∈ K) ∧ ∀ a, [a] ∈ K → ∀ b, [b] ∈ K →
    Relation.ReflTransGen (fun x y => ∃ s ∈ K, x ∈ s ∧ y ∈ s) a b

def link (K : Faces) (s : Face) : Faces :=
  (K.filter fun t => s.all t.contains).map fun t => t.filter fun v => !s.contains v

def On (W : Set ℕ) (s : Face) : Prop := ∀ v ∈ s, v ∈ W

noncomputable def induced (K : Faces) (W : Set ℕ) : Faces := by
  classical exact K.filter fun s => decide (On W s)

@[simp] lemma mem_induced {s : Face} {K : Faces} {W : Set ℕ} :
    s ∈ induced K W ↔ s ∈ K ∧ On W s := by
  classical simp [induced]

lemma simplicial_induced {K : Faces} (h : Simplicial K) (W : Set ℕ) :
    Simplicial (induced K W) := by
  refine ⟨mem_induced.mpr ⟨h.1, by simp [On]⟩, ?_⟩
  intro s hs
  obtain ⟨hs, hw⟩ := mem_induced.mp hs
  refine ⟨(h.2 s hs).1, fun t ht => mem_induced.mpr ⟨(h.2 s hs).2 t ht, ?_⟩⟩
  exact fun v hv => hw v ((List.mem_sublists.mp ht).subset hv)

lemma simplicial_link {K : Faces} (h : Simplicial K) {s : Face} (hs : s ∈ K) :
    Simplicial (link K s) := by
  simp only [Simplicial, link, List.mem_map, List.mem_filter, List.all_eq_true, List.contains_iff_mem]
  refine ⟨⟨s, ⟨hs, fun _ hv => hv⟩, List.filter_eq_nil_iff.mpr ?_⟩, ?_⟩
  · intro v hv
    simp [hv]
  rintro _ ⟨t, ⟨ht, hst⟩, rfl⟩
  have ho := (h.2 t ht).1.filter (fun v => !s.contains v)
  refine ⟨ho, ?_⟩
  intro u hu
  -- Lift a subface u of t \ s back to the face s ∪ u of K, in the order of t.
  let keep := fun v => s.contains v || u.contains v
  refine ⟨t.filter keep, ⟨(h.2 t ht).2 _ (List.mem_sublists.mpr List.filter_sublist), ?_⟩, ?_⟩
  · exact fun v hv => List.mem_filter.mpr ⟨hst v hv, by simp [keep, hv]⟩
  rw [List.filter_comm]
  have hu' := (List.mem_sublists.mp hu).filter keep
  rw [List.filter_eq_self.mpr (by intro v hv; simp [keep, hv] : ∀ v ∈ u, keep v)] at hu'
  apply (hu'.eq_of_length_le (List.Nodup.length_le_of_subset (ho.nodup.filter keep) ?_)).symm
  intro v hv
  obtain ⟨hm, hk⟩ := List.mem_filter.mp hv
  have hn : v ∉ s := by simpa using (List.mem_filter.mp hm).2
  simpa [keep, hn] using hk

def grade (K : Faces) (n : ℕ) := K.filter fun s => s.length == n

@[simp] lemma mem_grade {s : Face} {K : Faces} {n : ℕ} :
    s ∈ grade K n ↔ s ∈ K ∧ s.length = n := by simp [grade]

/-- Codimension-one faces in deletion order, starting with the first vertex. -/
def rows : Face → Faces
  | [] => []
  | v :: s => s :: (rows s).map (v :: ·)

noncomputable section

variable (F : Type*) [Field F]

abbrev Chain := Face →₀ F

def simplex (s : Face) : Chain F := Finsupp.single s 1

def alternating : Faces → Chain F
  | [] => 0
  | r :: rs => simplex F r - alternating rs

def column (s : Face) : Chain F := alternating F (rows s)

/-- Alternating deletion, including the augmentation on vertices. -/
def d : Chain F →ₗ[F] Chain F := Finsupp.linearCombination F (column F)

@[simp] lemma d_simplex (s : Face) : d F (simplex F s) = column F s := by
  simp [d, simplex]

private def cone (v : ℕ) : Chain F →ₗ[F] Chain F :=
  Finsupp.linearCombination F fun s => simplex F (v :: s)

@[simp] private lemma cone_simplex (v : ℕ) (s : Face) :
    cone F v (simplex F s) = simplex F (v :: s) := by
  simp [cone, simplex]

private lemma cone_alt (v : ℕ) (rs : Faces) :
    cone F v (alternating F rs) = alternating F (rs.map (v :: ·)) := by
  induction rs with
  | nil => simp [alternating]
  | cons _ _ ih => simp [alternating, ih]

private lemma column_cons (v : ℕ) (s : Face) :
    column F (v :: s) = simplex F s - cone F v (column F s) := by
  simp only [column, rows, alternating, cone_alt]

private lemma chain_ext {l r : Chain F →ₗ[F] Chain F}
    (h : ∀ s, l (simplex F s) = r (simplex F s)) : l = r := by
  apply Finsupp.lhom_ext
  intro s a
  have e : Finsupp.single s a = a • simplex F s := by simp [simplex]
  rw [e, map_smul, map_smul, h]

private lemma d_cone (v : ℕ) (c : Chain F) : d F (cone F v c) = c - cone F v (d F c) := by
  have h : (d F).comp (cone F v) = LinearMap.id - (cone F v).comp (d F) := by
    apply chain_ext
    intro s
    simp [column_cons]
  exact LinearMap.congr_fun h c

@[simp] lemma d_column (s : Face) : d F (column F s) = 0 := by
  induction s with
  | nil => simp [column, rows, alternating]
  | cons v s ih => rw [column_cons, map_sub, d_simplex, d_cone, ih, map_zero, sub_zero, sub_self]

@[simp] lemma d_squared (c : Chain F) : d F (d F c) = 0 := by
  have h : (d F).comp (d F) = 0 := by
    apply chain_ext
    intro s
    simp
  exact LinearMap.congr_fun h c

def chains (K : Faces) (n : ℕ) : Submodule F (Chain F) :=
  Finsupp.supported F F {s | s ∈ grade K n}

def cycles (K : Faces) (n : ℕ) (aug : Bool) : Submodule F (Chain F) :=
  chains F K n ⊓ (if aug ∨ n ≠ 1 then LinearMap.ker (d F) else ⊤)

def boundaries (K : Faces) (n : ℕ) : Submodule F (Chain F) :=
  (chains F K (n + 1)).map (d F)

section Quotient
variable {F} {M : Type*} [AddCommGroup M] [Module F M]
variable {Z B Z' B' : Submodule F M}

abbrev hom (Z B : Submodule F M) := Z ⧸ B.comap Z.subtype

def inducedMap (hz : Z ≤ Z') (hb : B ≤ B') : hom Z B →ₗ[F] hom Z' B' :=
  (B.comap Z.subtype).mapQ (B'.comap Z'.subtype) (Submodule.inclusion hz) (fun _ h => hb h)

lemma inducedMap_injective (hz : Z ≤ Z') (hb : B ≤ B')
    (h : ∀ c ∈ Z, c ∈ B' → c ∈ B) : Function.Injective (inducedMap hz hb) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change (Submodule.Quotient.mk (Submodule.inclusion hz z) : hom Z' B') = 0 at hx
  rw [Submodule.Quotient.mk_eq_zero] at hx ⊢
  exact h z.val z.property hx

end Quotient

abbrev H (K : Faces) (i : ℕ) := hom (cycles F K (i + 1) false) (boundaries F K (i + 1))

/-- Reduced homology in degree `n - 1`, including degree `-1` at `n = 0`. -/
abbrev Hred (K : Faces) (n : ℕ) := hom (cycles F K n true) (boundaries F K n)

variable {F} {K : Faces} {n : ℕ} {c : Chain F}

lemma mem_chains : c ∈ chains F K n ↔ ∀ s, c s ≠ 0 → s ∈ grade K n := by
  simp [chains, Finsupp.mem_supported, Set.subset_def]

lemma mem_cycles : c ∈ cycles F K n true ↔ c ∈ chains F K n ∧ d F c = 0 := by
  simp [cycles, Submodule.mem_inf, LinearMap.mem_ker]

lemma mem_boundaries : c ∈ boundaries F K n ↔ ∃ b ∈ chains F K (n + 1), d F b = c := Iff.rfl

lemma grade_induced {s : Face} {W : Set ℕ} :
    s ∈ grade (induced K W) n ↔ s ∈ grade K n ∧ On W s := by
  simp [and_left_comm, and_comm]

variable (F K)

lemma induced_le (W : Set ℕ) (n : ℕ) : chains F (induced K W) n ≤ chains F K n := by
  intro c hc
  exact mem_chains.mpr fun s h => (grade_induced.mp (mem_chains.mp hc s h)).1

/-- The inclusion of induced subcomplexes, acting by identity on chain representatives. -/
def inclusion (W : Set ℕ) (i : ℕ) : H F (induced K W) i →ₗ[F] H F K i :=
  inducedMap (inf_le_inf_right _ (induced_le F K W (i + 1)))
    (Submodule.map_mono (induced_le F K W (i + 2)))

def Tight : Prop := Connected K ∧ ∀ W : Set ℕ, ∀ i : ℕ, Function.Injective (inclusion F K W i)

/-- Exactly one copy of the coefficient field in degree `m - 1`, zero elsewhere. -/
def SphereGroups (m : ℕ) : Prop :=
  Nonempty (Hred F K m ≃ₗ[F] F) ∧ ∀ n, n ≠ m → Subsingleton (Hred F K n)

def HomologySphere (r : ℕ) : Prop :=
  Simplicial K ∧ Pure K (r + 1) ∧ ∀ s ∈ K, SphereGroups F (link K s) (r + 1 - s.length)

def ClosedHomologyManifold (r : ℕ) : Prop :=
  Simplicial K ∧ Pure K (r + 1) ∧
    ∀ s ∈ K, s ≠ [] → SphereGroups F (link K s) (r + 1 - s.length)

end
end Bagchi
