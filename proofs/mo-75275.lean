import OMAStatements.S_mo_75275

-- Problem: sheaves with free abelian stalks over compact space
-- Credit for this Lean implementation: @AgenticEdge-CA
-- Tomás Correia proved the same mathematical result with an unbundled space.
-- https://www.tomdco.com/research/v0.0.202612030007/mo-75275
-- This proof of the bundled statement uses the pair and cardinal induction
-- ideas described there. The Lean implementation is original.
--
-- For a submodule P, intersect the kernels of the tests on pairs of points
-- agreeing on P. The quotient by this intersection inherits a separating family.
-- A finite table determines each element of the intersection, so it stays
-- small. No enlargement of the ambient group by piecewise sections is needed.

open Set Filter TopologicalSpace
open scoped Topology Cardinal

noncomputable section
namespace CompactKernels
universe u
variable {M : Type u} [AddCommGroup M] {X : Type u}

def PureKer (P : Submodule ℤ M) : Prop :=
  ∀ (n : ℤ), n ≠ 0 → ∀ m : M, n • m ∈ P → m ∈ P

lemma tf_quot {P : Submodule ℤ M} (h : PureKer P) :
    Module.IsTorsionFree ℤ (M ⧸ P) := by
  apply Module.isTorsionFree_iff_smul_eq_zero.mpr
  intro n z hz
  obtain ⟨m, rfl⟩ := P.mkQ_surjective z
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
  exact or_iff_not_imp_left.mpr fun hn => (Submodule.Quotient.mk_eq_zero P).mpr (h n hn m hz)

lemma fin_ker {N : Type u} [AddCommGroup N] [Module.Finite ℤ N] (f : M →ₗ[ℤ] N) :
    Module.Finite ℤ (M ⧸ LinearMap.ker f) :=
  Module.Finite.of_surjective _ f.quotKerEquivRange.symm.surjective

lemma fin_larger {P Q : Submodule ℤ M} (h : P ≤ Q) [Module.Finite ℤ (M ⧸ P)] :
    Module.Finite ℤ (M ⧸ Q) :=
  Module.Finite.of_surjective _ (Submodule.factor_surjective h)

lemma pure_ker {N : Type u} [AddCommGroup N] [Module.IsTorsionFree ℤ N]
    (f : M →ₗ[ℤ] N) : PureKer (LinearMap.ker f) := by
  intro n hn m hm
  rw [LinearMap.mem_ker, map_smul] at hm
  exact (smul_eq_zero.mp hm).resolve_left hn

-- These four conditions capture the properties of the kernels of germ maps.
structure Atlas [TopologicalSpace X] (K : X → Submodule ℤ M) : Prop where
  fin : ∀ x, Module.Finite ℤ (M ⧸ K x)
  sat : ∀ x, PureKer (K x)
  sep : ∀ m, (∀ x, m ∈ K x) → m = 0
  loc : ∀ m, IsOpen {x | m ∈ K x}

-- On ultrafilters, the membership sets become clopen. A limit point of p
-- supplies a finite quotient surjecting onto the quotient at p.
def atFilter (K : X → Submodule ℤ M) (p : Ultrafilter X) : Submodule ℤ M where
  carrier := {m | ∀ᶠ x in (p : Filter X), m ∈ K x}
  zero_mem' := Eventually.of_forall fun x => (K x).zero_mem
  add_mem' := by
    intro a b ha hb
    exact (Eventually.and ha hb).mono fun x hx => (K x).add_mem hx.1 hx.2
  smul_mem' := by
    intro n a ha
    exact Eventually.mono ha fun x hx => (K x).smul_mem n hx

variable [TopologicalSpace X] {K : X → Submodule ℤ M}

lemma Atlas.refineStone [CompactSpace X] (h : Atlas K) : Atlas (atFilter K) where
  fin p := by
    obtain ⟨x, _, hx⟩ := isCompact_univ.ultrafilter_le_nhds' p univ_mem
    have := h.fin x
    exact fin_larger (P := K x) (fun {m} hm => hx ((h.loc m).mem_nhds hm))
  sat p n hn m hm := Eventually.mono hm fun x hx => h.sat x n hn m hx
  sep m hm := h.sep m fun x => hm (pure x)
  loc m := ultrafilter_isOpen_basic {x | m ∈ K x}

omit [TopologicalSpace X] in
lemma closedStone (K : X → Submodule ℤ M) (m : M) :
    IsClosed {x | m ∈ atFilter K x} :=
  ultrafilter_isClosed_basic {x | m ∈ K x}

section Pairs
omit [TopologicalSpace X]

def satSpan (P : Submodule ℤ M) : Submodule ℤ M where
  carrier := {m | ∃ n : ℤ, n ≠ 0 ∧ n • m ∈ P}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro a b ⟨n, hn, ha⟩ ⟨k, hk, hb⟩
    refine ⟨n * k, mul_ne_zero hn hk, ?_⟩
    rw [smul_add, mul_smul, mul_smul, smul_comm n k a]
    exact P.add_mem (P.smul_mem k ha) (P.smul_mem n hb)
  smul_mem' := by
    rintro c a ⟨n, hn, ha⟩
    exact ⟨n, hn, by rw [smul_comm]; exact P.smul_mem c ha⟩

lemma intoSat (P : Submodule ℤ M) : P ≤ satSpan P :=
  fun {m} hm => ⟨1, one_ne_zero, by simpa using hm⟩

lemma pureSat (P : Submodule ℤ M) : PureKer (satSpan P) := by
  rintro n hn a ⟨k, hk, ha⟩
  exact ⟨k * n, mul_ne_zero hk hn, by rwa [mul_smul]⟩

lemma satMono {P Q : Submodule ℤ M} (hpq : P ≤ Q) : satSpan P ≤ satSpan Q := by
  rintro m ⟨n, hn, hm⟩
  exact ⟨n, hn, hpq hm⟩

-- Pairs of points with the same vanishing pattern on the reference submodule.
def twins (K : X → Submodule ℤ M) (P : Submodule ℤ M) : Set (X × X) :=
  {p | ∀ a ∈ P, a ∈ K p.1 ↔ a ∈ K p.2}

def test (K : X → Submodule ℤ M) (P : Submodule ℤ M) (p : X × X) :=
  satSpan (P ⊔ (K p.1 ⊓ K p.2))

lemma memTest {P : Submodule ℤ M} {m : M} {p : X × X} :
    m ∈ test K P p ↔ ∃ n : ℤ, n ≠ 0 ∧ ∃ a ∈ P,
      n • m - a ∈ K p.1 ∧ n • m - a ∈ K p.2 := by
  constructor
  · rintro ⟨n, hn, hm⟩
    obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hm
    exact ⟨n, hn, a, ha, by rw [← he, add_sub_cancel_left]; exact hb⟩
  · rintro ⟨n, hn, a, ha, hx, hy⟩
    exact ⟨n, hn, Submodule.mem_sup.mpr ⟨a, ha, n • m - a, ⟨hx, hy⟩, by abel⟩⟩

def hull (K : X → Submodule ℤ M) (P : Submodule ℤ M) : Submodule ℤ M :=
  ⨅ p : twins K P, test K P p.val

lemma memHull {P : Submodule ℤ M} {m : M} :
    m ∈ hull K P ↔ ∀ p ∈ twins K P, m ∈ test K P p := by
  rw [hull, Submodule.mem_iInf]
  exact ⟨fun h p hp => h ⟨p,hp⟩, fun h p => h p.val p.property⟩

lemma intoHull (K : X → Submodule ℤ M) (P : Submodule ℤ M) : P ≤ hull K P :=
  fun {_} hm => memHull.mpr fun _ _ => intoSat _ (Submodule.mem_sup_left hm)

lemma hullMono {P Q : Submodule ℤ M} (h : P ≤ Q) : hull K P ≤ hull K Q := by
  intro m hm
  refine memHull.mpr fun p hp => satMono (sup_le_sup_right h _) ?_
  exact memHull.mp hm p fun a ha => hp a (h ha)

end Pairs

lemma testFin (h : Atlas K) (P : Submodule ℤ M) (p : X × X) :
    Module.Finite ℤ (M ⧸ test K P p) := by
  have := h.fin p.1
  have := h.fin p.2
  have hf := fin_ker ((K p.1).mkQ.prod (K p.2).mkQ)
  rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ] at hf
  exact fin_larger (P := K p.1 ⊓ K p.2) (le_sup_right.trans (intoSat _))

lemma openTest (h : Atlas K) (P : Submodule ℤ M) (m : M) :
    IsOpen {p : X × X | m ∈ test K P p} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨n, hn, a, ha, hx, hy⟩ := memTest.mp hp
  have ho := (h.loc (n • m - a)).prod (h.loc (n • m - a))
  exact mem_of_superset (ho.mem_nhds (show p ∈ _ from ⟨hx, hy⟩)) fun q hq =>
    memTest.mpr ⟨n, hn, a, ha, hq.1, hq.2⟩

lemma closedTwins (h : Atlas K) (hc : ∀ m, IsClosed {x | m ∈ K x}) (P : Submodule ℤ M) :
    IsClosed (twins K P) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  change ¬ ∀ a ∈ P, a ∈ K p.1 ↔ a ∈ K p.2 at hp
  push Not at hp
  obtain ⟨a, ha, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := hp
  · apply mem_of_superset (((h.loc a).prod (hc a).isOpen_compl).mem_nhds
      (show p ∈ _ from ⟨hx, hy⟩))
    exact fun q hq hq' => hq.2 ((hq' a ha).mp hq.1)
  · apply mem_of_superset (((hc a).isOpen_compl.prod (h.loc a)).mem_nhds
      (show p ∈ _ from ⟨hx, hy⟩))
    exact fun q hq hq' => hq.1 ((hq' a ha).mpr hq.2)

-- A new family on every submodule of the quotient by the hull.
def nextK (K : X → Submodule ℤ M) (P : Submodule ℤ M)
    (D : Submodule ℤ (M ⧸ hull K P)) (p : twins K P) : Submodule ℤ D :=
  LinearMap.ker ((Submodule.factor (show hull K P ≤ test K P p.val from
    iInf_le _ p)).comp D.subtype)

omit [TopologicalSpace X] in
lemma memNext {P : Submodule ℤ M} {D : Submodule ℤ (M ⧸ hull K P)}
    (p : twins K P) (d : D) {m : M} (hm : (hull K P).mkQ m = d.val) :
    d ∈ nextK K P D p ↔ m ∈ test K P p.val := by
  rw [nextK, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, ← hm,
    Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

lemma quotientAtlas (h : Atlas K) (P : Submodule ℤ M)
    (D : Submodule ℤ (M ⧸ hull K P)) : Atlas (nextK K P D) where
  fin p := by
    have := testFin h P p.val
    exact fin_ker _
  sat p := by
    have ht : Module.IsTorsionFree ℤ (M ⧸ test K P p.val) := tf_quot (pureSat _)
    exact pure_ker _
  sep d hd := by
    obtain ⟨m, hm⟩ := (hull K P).mkQ_surjective d.val
    refine Subtype.ext (hm.symm.trans ?_)
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact memHull.mpr fun p hp => (memNext ⟨p, hp⟩ d hm).mp (hd ⟨p,hp⟩)
  loc d := by
    obtain ⟨m, hm⟩ := (hull K P).mkQ_surjective d.val
    simp_rw [fun p => memNext p d hm]
    exact (openTest h P m).preimage continuous_subtype_val

section Filtration

-- Quotient layers are represented by their images in the ambient quotient.
abbrev layer (P Q : Submodule ℤ M) := LinearMap.range (P.mkQ.comp Q.subtype)

lemma splitLayer (P Q : Submodule ℤ M) (h : Module.Free ℤ (layer P Q)) :
    ∃ C : Submodule ℤ M, Module.Free ℤ C ∧ C ≤ Q ∧ Disjoint C P ∧ Q ≤ P ⊔ C := by
  let f := P.mkQ.comp Q.subtype
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict LinearMap.id
    f.surjective_rangeRestrict
  let t := Q.subtype.comp s
  have ht (a : layer P Q) : P.mkQ (t a) = a.val :=
    congrArg Subtype.val (LinearMap.congr_fun hs a)
  have hi : Function.Injective t := by
    intro a b hab
    exact Subtype.ext ((ht a).symm.trans ((congrArg P.mkQ hab).trans (ht b)))
  refine ⟨LinearMap.range t, Module.Free.of_equiv (LinearEquiv.ofInjective t hi), ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact (s a).property
  · apply Submodule.disjoint_def.mpr
    rintro _ ⟨a, rfl⟩ ha
    have he : a = 0 := Subtype.ext ((ht a).symm.trans
      ((Submodule.Quotient.mk_eq_zero P).mpr ha))
    rw [he, map_zero]
  · intro m hm
    let a := f.rangeRestrict ⟨m,hm⟩
    refine Submodule.mem_sup.mpr ⟨m - t a, ?_, t a, ⟨a, rfl⟩, sub_add_cancel _ _⟩
    apply (Submodule.Quotient.mk_eq_zero P).mp
    change P.mkQ (m - t a) = 0
    rw [map_sub, ht, sub_eq_zero]
    rfl

-- Split each layer. Independence follows by removing the largest index of
-- any finite relation. Well-founded induction then proves that the layers span.
lemma assemble [LinearOrder M] [WellFoundedLT M]
    (P Q : M → Submodule ℤ M)
    (base : ∀ i, i ∈ Q i)
    (nest : ∀ i j, j < i → Q j ≤ P i)
    (past : ∀ i, P i ≤ ⨆ j < i, Q j)
    (steps : ∀ i, Module.Free ℤ (layer (P i) (Q i))) :
    Module.Free ℤ M := by
  classical
  choose C hc hq hd hs using fun i => splitLayer (P i) (Q i) (steps i)
  have hi : iSupIndep C := by
    apply iSupIndep_iff_supIndep.mpr
    intro s
    induction s using Finset.induction_on_max with
    | empty => exact Finset.supIndep_empty _
    | insert a s hlt ih =>
      exact ih.insert ((hd a).mono_right (Finset.sup_le fun j hj =>
        (hq j).trans (nest a j (hlt j hj))))
  have hgen (i : M) : Q i ≤ ⨆ j, C j := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      exact (hs i).trans (sup_le ((past i).trans (iSup_le fun j =>
        iSup_le fun hj => ih j hj)) (le_iSup C i))
  have ht : iSup C = ⊤ := top_unique fun i _ => hgen i (base i)
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi ht
  exact Module.Free.of_basis (hint.collectedBasis fun i => Module.Free.chooseBasis ℤ (C i))

end Filtration

-- Integer linear forms separate points because the finite quotients are free.
lemma Atlas.tf (h : Atlas K) : Module.IsTorsionFree ℤ M := by
  apply Module.isTorsionFree_iff_smul_eq_zero.mpr
  intro n m he
  refine or_iff_not_imp_left.mpr fun hn => h.sep m fun x => h.sat x n hn m ?_
  rw [he]
  exact (K x).zero_mem

lemma Atlas.byDual (h : Atlas K) (m : M) (hm : ∀ f : Module.Dual ℤ M, f m = 0) :
    m = 0 := by
  refine h.sep m fun x => (Submodule.Quotient.mk_eq_zero _).mp ?_
  have := h.fin x
  have := tf_quot (h.sat x)
  exact (Module.forall_dual_apply_eq_zero_iff ℤ ((K x).mkQ m)).mp
    fun g => hm (g.comp (K x).mkQ)

-- Restrict all linear forms to P and split the resulting surjection onto its image.
-- Evaluation embeds the saturation of P into the dual of this finite image.
lemma finiteSat (h : Atlas K) (P : Submodule ℤ M) [Module.Finite ℤ P] :
    Module.Finite ℤ (satSpan P) := by
  have := h.tf
  let r := P.subtype.dualMap
  obtain ⟨s, hs⟩ := Module.projective_lifting_property r.rangeRestrict LinearMap.id
    r.surjective_rangeRestrict
  let e : satSpan P →ₗ[ℤ] Module.Dual ℤ (LinearMap.range r) :=
    s.dualMap.comp ((Module.Dual.eval ℤ M).comp (satSpan P).subtype)
  apply Module.Finite.of_injective e
  apply (injective_iff_map_eq_zero e).mpr
  intro v hv
  obtain ⟨n, hn, hnP⟩ := v.property
  apply Subtype.ext
  apply h.byDual
  intro f
  let a := r.rangeRestrict f
  have he : s a (n • v.val) = f (n • v.val) := by
    have h' := congrArg Subtype.val (LinearMap.congr_fun hs a)
    exact LinearMap.congr_fun h' (⟨n • v.val, hnP⟩ : P)
  have hz : s a v.val = 0 := LinearMap.congr_fun hv a
  rw [map_smul, map_smul, hz, smul_zero] at he
  exact (smul_eq_zero.mp he.symm).resolve_left hn

section Prefixes
variable [LinearOrder M]

abbrev before (i : M) := Submodule.span ℤ (Iio i)
abbrev through (i : M) := Submodule.span ℤ (Iic i)

lemma earlier {i j : M} (hj : j < i) : through j ≤ before i :=
  Submodule.span_mono fun _ hk => lt_of_le_of_lt hk hj

lemma boundedPrefix {i : M} [Nonempty (Iio i)] {m : M} (hm : m ∈ before i) :
    ∃ j : Iio i, m ∈ through j.val := by
  obtain ⟨s, hs, hms⟩ := Submodule.mem_span_finite_of_mem_span hm
  by_cases hne : s.Nonempty
  · exact ⟨⟨s.max' hne, hs (s.max'_mem hne)⟩, Submodule.span_mono
      (show (s : Set M) ⊆ Iic (s.max' hne) from fun x hx => s.le_max' x hx) hms⟩
  · obtain ⟨j⟩ := ‹Nonempty (Iio i)›
    refine ⟨j, Submodule.span_mono (s := (s : Set M)) ?_ hms⟩
    exact fun x hx => (hne ⟨x,hx⟩).elim

lemma emptyPrefix {i : M} (he : ¬ Nonempty (Iio i)) : before i = ⊥ := by
  have h : Iio i = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => he ⟨⟨x,hx⟩⟩
  rw [before, h, Submodule.span_empty]

lemma smallCase [WellFoundedLT M] (h : Atlas K) (hf : ∀ i : M, (Iio i).Finite) :
    Module.Free ℤ M := by
  apply assemble (fun i => satSpan (before i)) (fun i => satSpan (through i))
  · exact fun i => intoSat _ (Submodule.subset_span (show i ∈ Iic i from le_rfl))
  · exact fun _ _ hij => satMono (earlier hij)
  · rintro i m ⟨n, hn, hm⟩
    by_cases hi : Nonempty (Iio i)
    · obtain ⟨j, hj⟩ := boundedPrefix hm
      exact (le_iSup₂ (f := fun (a : M) (_ : a < i) => satSpan (through a)) j.val j.property)
        (show m ∈ satSpan (through j.val) from ⟨n, hn, hj⟩)
    · have := h.tf
      rw [emptyPrefix hi, Submodule.mem_bot] at hm
      rw [(smul_eq_zero.mp hm).resolve_left hn]
      exact Submodule.zero_mem _
  · intro i
    have hfi : (Iic i).Finite := by rw [← Iio_insert]; exact (hf i).insert i
    have hP : Module.Finite ℤ (through i) :=
      Module.Finite.iff_fg.mpr (Submodule.fg_span hfi)
    have hQ := finiteSat h (through i)
    have ht := tf_quot (pureSat (before i))
    have hL : Module.Finite ℤ (layer (satSpan (before i)) (satSpan (through i))) :=
      Module.Finite.of_surjective _ (LinearMap.surjective_rangeRestrict _)
    infer_instance

end Prefixes

-- A row of a table specifies a finite pattern, a nonzero denominator and a numerator.
abbrev Row (P : Submodule ℤ M) := Finset (P × Bool) × ℤ × P

def gate (K : X → Submodule ℤ M) {P : Submodule ℤ M} (d : P × Bool) : Set X :=
  if d.2 then {x | d.1.val ∈ K x} else {x | d.1.val ∈ K x}ᶜ

def cell (K : X → Submodule ℤ M) {P : Submodule ℤ M} (s : Finset (P × Bool)) :=
  ⋂ d ∈ s, gate K d

def records (K : X → Submodule ℤ M) {P : Submodule ℤ M} (m : M) (r : Row P) : Prop :=
  r.2.1 ≠ 0 ∧ ∀ y ∈ cell K r.1, r.2.1 • m - r.2.2.val ∈ K y

lemma openCell (h : Atlas K) (hc : ∀ m, IsClosed {x | m ∈ K x})
    {P : Submodule ℤ M} (s : Finset (P × Bool)) : IsOpen (cell K s) := by
  apply isOpen_biInter_finset
  rintro ⟨a, _ | _⟩ _
  · exact (hc a.val).isOpen_compl
  · exact h.loc a.val

lemma propagate (h : Atlas K) {P : Submodule ℤ M} {m : M} (hm : m ∈ hull K P)
    {x y : X} (he : (x,y) ∈ twins K P)
    {n : ℤ} {a : M} (ha : a ∈ P) (hx : n • m - a ∈ K x) :
    n • m - a ∈ K y := by
  obtain ⟨k, hk, b, hb, hbx, hby⟩ := memTest.mp (memHull.mp hm _ he)
  have eq : k • (n • m - a) - n • (k • m - b) = n • b - k • a := by
    rw [smul_sub, smul_sub, smul_comm k n m]
    abel
  have hc := (K x).sub_mem ((K x).smul_mem k hx) ((K x).smul_mem n hbx)
  rw [eq] at hc
  have hy := (he _ (P.sub_mem (P.smul_mem n hb) (P.smul_mem k ha))).mp hc
  rw [← eq] at hy
  apply h.sat y k hk
  simpa using (K y).add_mem hy ((K y).smul_mem n hby)

-- Only finitely many questions about P are needed near each point.
lemma findRow [CompactSpace X] (h : Atlas K) (hc : ∀ m, IsClosed {x | m ∈ K x})
    {P : Submodule ℤ M} {m : M} (hm : m ∈ hull K P) (x : X) :
    ∃ r : Row P, x ∈ cell K r.1 ∧ records K m r := by
  classical
  obtain ⟨n, hn, a, ha, hx, _⟩ :=
    memTest.mp (memHull.mp hm (x,x) (fun _ _ => Iff.rfl))
  let mark : P → P × Bool := fun b => (b, decide (b.val ∈ K x))
  have same (b : P) (y : X) :
      y ∈ gate K (mark b) ↔ (b.val ∈ K x ↔ b.val ∈ K y) := by
    by_cases hb : b.val ∈ K x <;> simp [gate, mark, hb]
  let bad : P → Set X := fun b => (gate K (mark b))ᶜ
  have hopen (b : P) : IsOpen (bad b) := by
    by_cases hb : b.val ∈ K x
    · simpa [bad, gate, mark, hb] using (hc b.val).isOpen_compl
    · simpa [bad, gate, mark, hb] using h.loc b.val
  have cover : {y | n • m - a ∈ K y}ᶜ ⊆ ⋃ b, bad b := by
    intro y hy
    by_contra hncover
    refine hy (propagate h hm ?_ ha hx)
    intro b hb
    exact (same ⟨b,hb⟩ y).mp (Classical.byContradiction fun hbad =>
      hncover (mem_iUnion.mpr ⟨⟨b,hb⟩,hbad⟩))
  obtain ⟨s, hs⟩ := (h.loc _).isClosed_compl.isCompact.elim_finite_subcover bad hopen cover
  refine ⟨(s.image mark, n, ⟨a,ha⟩), ?_, hn, ?_⟩
  · apply mem_iInter₂.mpr
    intro d hd
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hd
    exact (same b x).mpr Iff.rfl
  · intro y hy
    by_contra hbad
    obtain ⟨b, hb, hnmem⟩ := mem_iUnion₂.mp (hs (show y ∈ _ from hbad))
    exact hnmem (mem_iInter₂.mp hy (mark b) (Finset.mem_image_of_mem mark hb))

lemma tableBound [CompactSpace X] (h : Atlas K) (hc : ∀ m, IsClosed {x | m ∈ K x})
    (P : Submodule ℤ M) : Cardinal.mk (hull K P) ≤ Cardinal.mk (Finset (Row P)) := by
  classical
  have encoded (m : hull K P) : ∃ t : Finset (Row P),
      (∀ r ∈ t, records K m.val r) ∧ ∀ x : X, ∃ r ∈ t, x ∈ cell K r.1 := by
    choose r hr hrec using findRow h hc m.property
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => cell K (r x).1)
      (fun x => openCell h hc _) (fun x _ => mem_iUnion.mpr ⟨x, hr x⟩)
    refine ⟨s.image r, ?_, ?_⟩
    · intro b hb
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb
      exact hrec x
    · intro x
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
      exact ⟨r y, Finset.mem_image_of_mem r hy, hxy⟩
  choose enc good total using encoded
  apply Cardinal.mk_le_of_injective (f := enc)
  intro a b e
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply h.sep
  intro x
  obtain ⟨r, hr, hrx⟩ := total a x
  obtain ⟨hn, ha⟩ := good a r hr
  have hb := (good b r (e ▸ hr)).2 x hrx
  apply h.sat x r.2.1 hn
  rw [smul_sub]
  simpa only [sub_sub_sub_cancel_right] using (K x).sub_mem (ha x hrx) hb

section Size
open Cardinal

lemma finsetsSmall {A : Type u} {c : Cardinal.{u}} (hc : ℵ₀ < c) (ha : #A < c) :
    #(Finset A) < c := by
  cases finite_or_infinite A with
  | inl hf => exact (lt_aleph0_of_finite _).trans hc
  | inr hi => rwa [mk_finset_of_infinite]

lemma rowsSmall (P : Submodule ℤ M) {c : Cardinal.{u}} (hc : ℵ₀ < c)
    (hp : #P < c) : #(Finset (Row P)) < c := by
  have hb : #(P × Bool) < c := by
    rw [mk_prod, lift_uzero]
    exact mul_lt_of_lt hc.le hp ((lift_lt_aleph0.mpr (lt_aleph0_of_finite Bool)).trans hc)
  have hz : #(ℤ × P) < c := by
    rw [mk_prod, lift_uzero, mk_int, lift_aleph0]
    exact mul_lt_of_lt hc.le hc hp
  apply finsetsSmall hc
  exact mul_lt_of_lt hc.le (finsetsSmall hc hb) hz

lemma spanSmall {s : Set M} [Nonempty s] {c : Cardinal.{u}} (hc : ℵ₀ < c)
    (hs : #s < c) : #(Submodule.span ℤ s) < c := by
  rw [Finsupp.span_eq_range_linearCombination]
  refine (mk_le_of_surjective (LinearMap.surjective_rangeRestrict _)).trans_lt ?_
  rw [mk_finsupp_lift_of_infinite', lift_uzero, mk_int, lift_aleph0]
  exact max_lt hs hc

lemma layerSmall [CompactSpace X] (h : Atlas K) (hc : ∀ m, IsClosed {x | m ∈ K x})
    (P Q : Submodule ℤ M) (hM : ℵ₀ < #M) (hQ : #Q < #M) :
    #(layer (hull K P) (hull K Q)) < #M :=
  (mk_le_of_surjective (LinearMap.surjective_rangeRestrict _)).trans_lt
    ((tableBound h hc Q).trans_lt (rowsSmall Q hM hQ))

end Size

-- A pair passes if an element of P distinguishes its points by vanishing,
-- or if one multiple of m agrees with an element of P at both points.
-- These open conditions increase with the prefix.
def passes (K : X → Submodule ℤ M) (m : M) (P : Submodule ℤ M) : Set (X × X) :=
  (twins K P)ᶜ ∪ {p | m ∈ test K P p}

omit [TopologicalSpace X] in
lemma passMono (m : M) {P Q : Submodule ℤ M} (hp : P ≤ Q) :
    passes K m P ⊆ passes K m Q := by
  rintro p (hne | ht)
  · exact Or.inl fun h => hne fun a ha => h a (hp ha)
  · exact Or.inr (satMono (sup_le_sup_right hp _) ht)

lemma hullBottom (h : Atlas K) : hull K ⊥ ≤ ⊥ := by
  intro m hm
  rw [Submodule.mem_bot]
  apply h.sep
  intro x
  obtain ⟨n, hn, a, ha, hx, _⟩ :=
    memTest.mp (memHull.mp hm (x,x) (fun _ _ => Iff.rfl))
  rw [Submodule.mem_bot] at ha
  change n • m - a ∈ K x at hx
  rw [ha, sub_zero] at hx
  exact h.sat x n hn m hx

section Limits
variable [LinearOrder M] [CompactSpace X]

omit [TopologicalSpace X] [CompactSpace X] in
lemma prefixCover (K : X → Submodule ℤ M) {i : M} [Nonempty (Iio i)]
    {m : M} (hm : m ∈ hull K (before i)) :
    univ ⊆ ⋃ j : Iio i, passes K m (through j.val) := by
  intro p _
  by_contra hmiss
  have he : p ∈ twins K (before i) := by
    intro a ha
    obtain ⟨j, hj⟩ := boundedPrefix ha
    have ht : p ∈ twins K (through j.val) :=
      Classical.byContradiction fun hne => hmiss (mem_iUnion.mpr ⟨j, Or.inl hne⟩)
    exact ht a hj
  obtain ⟨n, hn, a, ha, hx, hy⟩ := memTest.mp (memHull.mp hm p he)
  obtain ⟨j, hj⟩ := boundedPrefix ha
  exact hmiss (mem_iUnion.mpr ⟨j, Or.inr (memTest.mpr ⟨n, hn, a, hj, hx, hy⟩)⟩)

lemma hullPast (h : Atlas K) (hc : ∀ m, IsClosed {x | m ∈ K x}) (i : M) :
    hull K (before i) ≤ ⨆ j < i, hull K (through j) := by
  by_cases hi : Nonempty (Iio i)
  · intro m hm
    let U := fun j : Iio i => passes K m (through j.val)
    have ho (j : Iio i) : IsOpen (U j) :=
      (closedTwins h hc _).isOpen_compl.union (openTest h _ _)
    have hd : Directed (· ⊆ ·) U := by
      apply directed_of_isDirected_le
      intro j k hjk
      exact passMono m (Submodule.span_mono (Iic_subset_Iic.mpr hjk))
    obtain ⟨j, hj⟩ := isCompact_univ.elim_directed_cover U ho (prefixCover K hm) hd
    have hmem : m ∈ hull K (through j.val) := by
      refine memHull.mpr fun p hp => ?_
      exact (hj (mem_univ p)).resolve_left (fun hne => hne hp)
    exact (le_iSup₂ (f := fun (a : M) (_ : a < i) => hull K (through a)) j.val j.property) hmem
  · rw [emptyPrefix hi]
    exact (hullBottom h).trans bot_le

end Limits

open Cardinal

-- Induct on the cardinality of the group, with the testing space allowed to change.
theorem inductionStep (c : Cardinal.{u}) :
    ∀ (A Y : Type u) [AddCommGroup A] [TopologicalSpace Y] [CompactSpace Y]
      (B : Y → Submodule ℤ A), #A = c → Atlas B → Module.Free ℤ A := by
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro A Y _ _ _ B he h
    obtain ⟨lo, wf, horder⟩ := exists_ord_eq_type_lt A
    by_cases ha : #A ≤ ℵ₀
    · exact smallCase h fun i => lt_aleph0_iff_set_finite.mp
        ((mk_Iio_lt i horder).trans_le ha)
    have hlarge := lt_of_not_ge ha
    let F := atFilter B
    have hf : Atlas F := h.refineStone
    have hc : ∀ m, IsClosed {x | m ∈ F x} := closedStone B
    apply assemble (fun i => hull F (before i)) (fun i => hull F (through i))
    · exact fun i => intoHull F _ (Submodule.subset_span (show i ∈ Iic i from le_rfl))
    · exact fun _ _ hj => hullMono (earlier hj)
    · exact hullPast hf hc
    · intro i
      let D := layer (hull F (before i)) (hull F (through i))
      have hD : #D < c := by
        rw [← he]
        exact layerSmall hf hc _ _ hlarge (spanSmall hlarge (mk_Iic_lt i horder hlarge.le))
      have hcmp : CompactSpace (twins F (before i)) :=
        isCompact_iff_compactSpace.mp (closedTwins hf hc (before i)).isCompact
      exact ih #D hD D (twins F (before i)) (nextK F (before i) D) rfl
        (quotientAtlas hf (before i) D)

theorem free [CompactSpace X] (h : Atlas K) : Module.Free ℤ M :=
  inductionStep #M M X K rfl h

end CompactKernels
end

theorem OMA.solution : type_of% @OMA.S_mo_75275.main := by
  intro X _ S hS
  let f := fun x : X => (S.presheaf.germ ⊤ x trivial).hom.toIntLinearMap
  apply CompactKernels.free (K := fun x => LinearMap.ker (f x))
  constructor
  · intro x
    have := (hS x).2
    exact CompactKernels.fin_ker (f x)
  · intro x
    have := (hS x).1
    exact CompactKernels.pure_ker (f x)
  · intro s hs
    apply TopCat.Presheaf.section_ext S ⊤ s 0
    intro x hx
    exact (show f x s = 0 from hs x).trans (map_zero (f x)).symm
  · intro s
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have e : f x s = f x 0 := (show f x s = 0 from hx).trans (map_zero (f x)).symm
    obtain ⟨W, hxW, i, j, he⟩ :=
      S.presheaf.germ_eq (U := ⊤) (V := ⊤) x trivial trivial s 0 e
    apply mem_of_superset (W.isOpen.mem_nhds hxW)
    intro y hy
    have eq : f y s = f y 0 := by
      exact (S.presheaf.germ_res_apply i y hy s).symm.trans
        ((congrArg (fun z => S.presheaf.germ W y hy z) he).trans
          (S.presheaf.germ_res_apply j y hy 0))
    exact eq.trans (map_zero (f y))
