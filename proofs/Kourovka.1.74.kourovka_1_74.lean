import FormalConjectures.Kourovka.«1_74»
import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# An algebraic parametrization by sequences of generating sets

Credit: @Ethant35

The parameters below are attached to an abstract group. Each individual
sequence consists of symmetric generating sets, shrinks under squaring and
separates all points from the identity. The family itself has no countability assumption.
The extra test concerns only translates of arbitrary binary colorings of the
group. In particular it quantifies over neither topologies nor subgroups.

In detail, color the identity level U red and gU blue, then complete the
coloring arbitrarily. At some possibly much finer level V, each pair of distinct
vertices u and v is distinguished by a common right step z: the vertices
uz and vz have different colors. This is the only condition on colorings.

A nontrivial point in extracting the parameters is that *each* sequence can
separate points, even without first countability. Its construction uses two
nested sequences of closed neighborhoods and isolates the first kernel with
the second one. Conversely, the color test detects a proper closed subgroup
by coloring a thickening of that subgroup red. Saturation gives a bijection
on a fixed group and Code.isomorphism_iff gives the relabeling rule.
-/

open Set Filter Topology
open scoped Pointwise

namespace OMA.Platonov

variable {G : Type} [Group G]

/-- A countable separating sequence of symmetric generating sets. -/
structure Scale (b : ℕ → Set G) : Prop where
  unit : ∀ n, (1 : G) ∈ b n
  symm : ∀ n, ∀ x ∈ b n, x⁻¹ ∈ b n
  square : ∀ n, b (n + 1) * b (n + 1) ⊆ b n
  separates : ∀ x, (∀ n, x ∈ b n) → x = 1
  generates : ∀ n, Subgroup.closure (b n) = ⊤
  moves : ∀ n, ∃ x ∈ b n, x ≠ 1

/-- A family of scales supplies a level contained in the indicated set. -/
def Covers (S : Set (ℕ → Set G)) (U : Set G) : Prop :=
  ∃ b ∈ S, ∃ n, b n ⊆ U

/-- If the colors on a level and a translate are opposite, some level has
pairwise distinct translates of this coloring. Colors away from the two
prescribed sets are entirely arbitrary. -/
def Distinguishes (S : Set (ℕ → Set G)) : Prop :=
  ∀ (U A : Set G) (g : G), Covers S U → U ⊆ A → (∀ x ∈ U, g * x ∉ A) →
    ∃ V : Set G, Covers S V ∧
      ∀ u ∈ V, ∀ v ∈ V, (∀ z : G, u * z ∈ A ↔ v * z ∈ A) → u = v

/-- Saturation removes all choices of representatives in the parameter. -/
structure Code (G : Type) [Group G] where
  family : Set (ℕ → Set G)
  inhabited : family.Nonempty
  full : ∀ b, b ∈ family ↔ Scale b ∧ ∀ n, Covers family (b n)
  meet : ∀ U V, Covers family U → Covers family V → Covers family (U ∩ V)
  conjugate : ∀ (g : G) U, Covers family U →
    Covers family ((fun x => g * x * g⁻¹) ⁻¹' U)
  distinguish : Distinguishes family

lemma Covers.mono {X : Type} {S : Set (ℕ → Set X)} {U V : Set X}
    (h : Covers S U) (hUV : U ⊆ V) : Covers S V := by
  obtain ⟨b, hb, n, hn⟩ := h
  exact ⟨b, hb, n, hn.trans hUV⟩

lemma Code.level (D : Code G) {b : ℕ → Set G} (hb : b ∈ D.family) (n : ℕ) :
    Covers D.family (b n) :=
  ⟨b, hb, n, Subset.rfl⟩

lemma Code.scale (D : Code G) {b : ℕ → Set G} (hb : b ∈ D.family) : Scale b :=
  ((D.full b).mp hb).1

/-- Construct the group filter directly from the parameters. -/
abbrev Code.basis (D : Code G) : GroupFilterBasis G where
  sets := {U | Covers D.family U}
  nonempty := by
    obtain ⟨b, hb⟩ := D.inhabited
    exact ⟨b 0, D.level hb 0⟩
  inter_sets := by
    intro U V hU hV
    exact ⟨U ∩ V, D.meet U V hU hV, Subset.rfl⟩
  one' := by
    rintro U ⟨b, hb, n, hn⟩
    exact hn ((D.scale hb).unit n)
  mul' := by
    rintro U ⟨b, hb, n, hn⟩
    exact ⟨b (n + 1), D.level hb _, ((D.scale hb).square n).trans hn⟩
  inv' := by
    rintro U ⟨b, hb, n, hn⟩
    exact ⟨b n, D.level hb _, fun x hx => hn ((D.scale hb).symm n x hx)⟩
  conj' := by
    intro g U hU
    exact ⟨_, D.conjugate g U hU, Subset.rfl⟩

lemma Code.neighborhood (D : Code G) (U : Set G) :
    U ∈ @nhds G D.basis.topology 1 ↔ Covers D.family U := by
  refine ⟨fun h => ?_, fun h => D.basis.mem_nhds_one h⟩
  obtain ⟨V, hV, hVU⟩ := D.basis.nhds_one_hasBasis.mem_iff.mp h
  exact Covers.mono hV hVU

lemma Code.hausdorff (D : Code G) : @T2Space G D.basis.topology := by
  let : TopologicalSpace G := D.basis.topology
  apply (D.basis.t2Space_iff_sInter_subset rfl).mpr
  obtain ⟨b, hb⟩ := D.inhabited
  intro x hx
  exact (D.scale hb).separates x fun n => mem_sInter.mp hx (b n) (D.level hb n)

lemma Code.nondiscrete (D : Code G) : ¬ @DiscreteTopology G D.basis.topology := by
  let : TopologicalSpace G := D.basis.topology
  intro hd
  have h : ({1} : Set G) ∈ 𝓝 (1 : G) :=
    (isOpen_discrete _).mem_nhds (mem_singleton _)
  obtain ⟨b, hb, n, hn⟩ := (D.neighborhood _).mp h
  obtain ⟨x, hx, hne⟩ := (D.scale hb).moves n
  exact hne (hn hx)

/-- Equality of generated topologies forces equality of all the data. -/
theorem Code.unique {D E : Code G} (h : D.basis.topology = E.basis.topology) :
    D = E := by
  have ha : D.family = E.family := by
    ext b
    rw [D.full, E.full]
    have he (U : Set G) : Covers D.family U ↔ Covers E.family U := by
      rw [← D.neighborhood, ← E.neighborhood, h]
    simp only [he]
  cases D
  cases E
  cases ha
  rfl

section Extraction

variable [TopologicalSpace G] [IsTopologicalGroup G]

lemma moves_of_nondiscrete (hd : ¬ DiscreteTopology G) {U : Set G} (hU : U ∈ 𝓝 1) :
    ∃ x ∈ U, x ≠ 1 := by
  by_contra! h
  apply hd
  refine discreteTopology_iff_isOpen_singleton_one.mpr (isOpen_iff_mem_nhds.mpr ?_)
  rintro x (rfl : x = 1)
  exact mem_of_superset hU h

lemma isolates {X : Type} [Group X] [TopologicalSpace X] {H : Subgroup X} (hd : DiscreteTopology H) :
    ∃ U ∈ 𝓝 (1 : X), ∀ x ∈ U, x ∈ H → x = 1 := by
  have hs : IsDiscrete (H : Set X) := isDiscrete_iff_discreteTopology.mpr hd
  obtain ⟨U, hU, he⟩ := nhds_inter_eq_singleton_of_mem_discrete hs H.one_mem
  refine ⟨U, hU, fun x hx hxH => ?_⟩
  have h : x ∈ U ∩ (H : Set X) := ⟨hx, hxH⟩
  rwa [he, mem_singleton_iff] at h

/-- Even levels far down a scale generate the entire abstract group. -/
lemma generates_of_minimal (hd : ¬ DiscreteTopology G)
    (hm : ∀ H : Subgroup G, H ≠ ⊤ → IsClosed (H : Set G) → DiscreteTopology H)
    {U : Set G} (hU : U ∈ 𝓝 1) : Subgroup.closure U = ⊤ := by
  by_contra hn
  let H := Subgroup.closure U
  have hH : (H : Set G) ∈ 𝓝 (1 : G) := mem_of_superset hU Subgroup.subset_closure
  have hc := H.isClosed_of_isOpen (H.isOpen_of_mem_nhds hH)
  obtain ⟨V, hV, hi⟩ := isolates (hm H hn hc)
  obtain ⟨x, hx, hx1⟩ := moves_of_nondiscrete hd (inter_mem hV hH)
  exact hx1 (hi x hx.1 hx.2)

/-- A tower before separating its kernel. -/
structure Tower (b : ℕ → Set G) : Prop where
  near : ∀ n, b n ∈ 𝓝 (1 : G)
  closed : ∀ n, IsClosed (b n)
  symm : ∀ n, ∀ x ∈ b n, x⁻¹ ∈ b n
  square : ∀ n, b (n + 1) * b (n + 1) ⊆ b n

lemma tower_below {U : Set G} (hU : U ∈ 𝓝 1) :
    ∃ b : ℕ → Set G, Tower b ∧ b 0 ⊆ U := by
  let N := {V : Set G // V ∈ 𝓝 (1 : G)}
  have step : ∀ W : N, ∃ V : N, IsClosed V.val ∧
      (∀ x ∈ V.val, x⁻¹ ∈ V.val) ∧ V.val * V.val ⊆ W.val := by
    intro W
    obtain ⟨V, hv, hc, hi, hm⟩ := exists_closed_nhds_one_inv_eq_mul_subset W.property
    refine ⟨⟨V, hv⟩, hc, ?_, hm⟩
    intro x hx
    change x⁻¹ ∈ V
    rw [← Set.mem_inv, hi]
    exact hx
  choose shrink hs using step
  let a : N := ⟨U, hU⟩
  let c : ℕ → N := fun n => shrink^[n] a
  have cs (n : ℕ) : c (n + 1) = shrink (c n) := Function.iterate_succ_apply' _ _ _
  refine ⟨fun n => (c (n + 1)).val, ⟨fun n => (c (n + 1)).property, ?_, ?_, ?_⟩, ?_⟩
  · intro n
    rw [cs n]
    exact (hs _).1
  · intro n
    rw [cs n]
    exact (hs _).2.1
  · intro n
    rw [cs (n + 1)]
    exact (hs _).2.2
  · intro x hx
    have hy : x ∈ (shrink a).val := hx
    have hz := (hs a).2.2 (Set.mul_mem_mul hy (mem_of_mem_nhds (shrink a).property))
    rw [mul_one] at hz
    exact hz

def Tower.kernel {b : ℕ → Set G} (h : Tower b) : Subgroup G where
  carrier := ⋂ n, b n
  one_mem' := mem_iInter.mpr fun n => mem_of_mem_nhds (h.near n)
  mul_mem' := by
    intro x y hx hy
    exact mem_iInter.mpr fun n =>
      h.square n (Set.mul_mem_mul (mem_iInter.mp hx _) (mem_iInter.mp hy _))
  inv_mem' := by
    intro x hx
    exact mem_iInter.mpr fun n => h.symm n x (mem_iInter.mp hx n)

def sequences (G : Type) [Group G] [TopologicalSpace G] : Set (ℕ → Set G) :=
  {b | Scale b ∧ ∀ n, b n ∈ 𝓝 (1 : G)}

/-- Any prescribed identity neighborhood contains the first level of a
countable separating tower. The trick is to intersect two towers. The first
kernel is proper and closed, so one extra neighborhood kills that kernel. -/
theorem separating_scales [T2Space G] (hd : ¬ DiscreteTopology G)
    (hm : ∀ H : Subgroup G, H ≠ ⊤ → IsClosed (H : Set G) → DiscreteTopology H)
    {U : Set G} (hU : U ∈ 𝓝 1) : ∃ b ∈ sequences G, b 0 ⊆ U := by
  obtain ⟨y, -, hy⟩ := moves_of_nondiscrete hd hU
  have hc : ({y} : Set G)ᶜ ∈ 𝓝 (1 : G) :=
    isClosed_singleton.isOpen_compl.mem_nhds (show (1 : G) ≠ y from hy.symm)
  obtain ⟨a, ha, haU⟩ := tower_below (inter_mem hU hc)
  have hn : ha.kernel ≠ ⊤ := by
    intro he
    have hyk : y ∈ ha.kernel := he.symm ▸ Subgroup.mem_top y
    have hy0 : y ∈ a 0 := mem_iInter.mp hyk 0
    exact (haU hy0).2 rfl
  have hclosed : IsClosed (ha.kernel : Set G) := isClosed_iInter ha.closed
  obtain ⟨V, hV, hkill⟩ := isolates (hm ha.kernel hn hclosed)
  obtain ⟨b, hb, hbV⟩ := tower_below hV
  let c : ℕ → Set G := fun n => a n ∩ b n
  have cn (n : ℕ) : c n ∈ 𝓝 (1 : G) := inter_mem (ha.near n) (hb.near n)
  refine ⟨c, ⟨⟨fun n => mem_of_mem_nhds (cn n), ?_, ?_, ?_,
    fun n => generates_of_minimal hd hm (cn n), fun n => moves_of_nondiscrete hd (cn n)⟩,
    cn⟩, fun x hx => (haU hx.1).1⟩
  · intro n x hx
    exact ⟨ha.symm n x hx.1, hb.symm n x hx.2⟩
  · intro n x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_mul.mp hx
    exact ⟨ha.square n (Set.mul_mem_mul hy.1 hz.1),
      hb.square n (Set.mul_mem_mul hy.2 hz.2)⟩
  · intro x hx
    exact hkill x (hbV (hx 0).2) (mem_iInter.mpr fun n => (hx n).1)

/-- The left periods of a binary coloring. -/
def periods (A : Set G) : Subgroup G where
  carrier := {u | ∀ z, u * z ∈ A ↔ z ∈ A}
  one_mem' := by
    intro z
    rw [one_mul]
  mul_mem' := by
    intro u v hu hv z
    rw [mul_assoc]
    exact (hu (v * z)).trans (hv z)
  inv_mem' := by
    intro u hu z
    simpa only [mul_inv_cancel_left] using (hu (u⁻¹ * z)).symm

/-- Two prescribed colors ensure the periods miss a whole neighborhood. -/
lemma period_closure_proper {A U : Set G} {g : G} (hU : U ∈ 𝓝 1)
    (ha : U ⊆ A) (hg : ∀ x ∈ U, g * x ∉ A) : (periods A).topologicalClosure ≠ ⊤ := by
  intro he
  have hc : g ∈ ((periods A).topologicalClosure : Set G) := by
    rw [he]
    exact Subgroup.mem_top g
  rw [Subgroup.topologicalClosure_coe] at hc
  obtain ⟨w, hw, hp⟩ :=
    mem_closure_iff_nhds.mp hc _ (singleton_mul_mem_nhds_of_nhds_one g hU)
  rw [Set.singleton_mul] at hw
  obtain ⟨x, hx, rfl⟩ := hw
  apply hg x hx
  have hz : (g * x) * 1 ∈ A := (hp 1).mpr (ha (mem_of_mem_nhds hU))
  rwa [mul_one] at hz

/-- Distinct sufficiently small shifts cannot give identical colorings.
Only the color at each element of the abstract group enters the test. -/
lemma distinguished_of_minimal
    (hm : ∀ H : Subgroup G, H ≠ ⊤ → IsClosed (H : Set G) → DiscreteTopology H)
    (S : Set (ℕ → Set G)) (hS : ∀ U, Covers S U ↔ U ∈ 𝓝 (1 : G)) :
    Distinguishes S := by
  intro U A g hu ha hg
  have hn := period_closure_proper ((hS U).mp hu) ha hg
  have hd : IsDiscrete ((periods A).topologicalClosure : Set G) :=
    isDiscrete_iff_discreteTopology.mpr (hm _ hn (periods A).isClosed_topologicalClosure)
  obtain ⟨V, hV, -, hsep⟩ := hd.exists_nhds_eq_one_of_image_mulLeft_inter_nonempty _
  refine ⟨V, (hS V).mpr hV, ?_⟩
  intro u hu v hv heq
  have hp : u * v⁻¹ ∈ periods A := by
    intro z
    simpa only [mul_assoc, mul_inv_cancel_left] using heq (v⁻¹ * z)
  have he : u * v⁻¹ = 1 := hsep _ ((periods A).le_topologicalClosure hp)
    ⟨u, ⟨v, hv, by simp [mul_assoc]⟩, hu⟩
  exact mul_inv_eq_one.mp he

/-- Exhaustiveness. Every initial topology is recovered exactly from all its
separating sequences. No countable cofinal subset is assumed. -/
theorem extract [T2Space G] (hd : ¬ DiscreteTopology G)
    (hm : ∀ H : Subgroup G, H ≠ ⊤ → IsClosed (H : Set G) → DiscreteTopology H) :
    ∃ D : Code G, (inferInstance : TopologicalSpace G) = D.basis.topology := by
  have hS (U : Set G) : Covers (sequences G) U ↔ U ∈ 𝓝 (1 : G) := by
    constructor
    · rintro ⟨b, hb, n, hn⟩
      exact mem_of_superset (hb.2 n) hn
    · intro hU
      obtain ⟨b, hb, hbu⟩ := separating_scales hd hm hU
      exact ⟨b, hb, 0, hbu⟩
  let D : Code G := {
    family := sequences G
    inhabited := by
      obtain ⟨b, hb, -⟩ := separating_scales hd hm univ_mem
      exact ⟨b, hb⟩
    full := by
      intro b
      simp only [hS]
      rfl
    meet := by
      intro U V hu hv
      exact (hS _).mpr (inter_mem ((hS _).mp hu) ((hS _).mp hv))
    conjugate := by
      intro g U hu
      apply (hS _).mpr
      have h : Continuous (fun x : G => g * x * g⁻¹) :=
        (continuous_const.mul continuous_id).mul continuous_const
      apply h.continuousAt.preimage_mem_nhds
      simpa using (hS _).mp hu
    distinguish := distinguished_of_minimal hm _ hS }
  refine ⟨D, IsTopologicalGroup.ext inferInstance D.basis.isTopologicalGroup ?_⟩
  apply Filter.ext
  intro U
  exact ((hS U).symm).trans (D.neighborhood U).symm

end Extraction

section Realization

variable [TopologicalSpace G] [IsTopologicalGroup G]

lemma discrete_of_isolated (H : Subgroup G) {V : Set G} (hv : V ∈ 𝓝 1)
    (he : ∀ x ∈ V, x ∈ H → x = 1) : DiscreteTopology H := by
  refine discreteTopology_iff_isOpen_singleton_one.mpr (isOpen_iff_mem_nhds.mpr ?_)
  rintro x (rfl : x = 1)
  have h : ((↑) : H → G) ⁻¹' V ∈ 𝓝 (1 : H) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hv
  exact mem_of_superset h fun x hx => Subtype.ext (he x hx x.property)

/-- Thicken along left cosets without losing a whole ball of the other color. -/
lemma opposite (H : Subgroup G) (hn : H ≠ ⊤) (hc : IsClosed (H : Set G)) :
    ∃ g : G, ∃ U ∈ 𝓝 (1 : G), ∀ x ∈ U, g * x ∉ (H : Set G) * U := by
  obtain ⟨g, hg⟩ := not_forall.mp (mt (Subgroup.eq_top_iff' H).mpr hn)
  have hw : (fun x => g * x) ⁻¹' (H : Set G)ᶜ ∈ 𝓝 (1 : G) := by
    apply (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
    apply hc.isOpen_compl.mem_nhds
    simpa using hg
  obtain ⟨U, hu, -, hi, hs⟩ := exists_closed_nhds_one_inv_eq_mul_subset hw
  refine ⟨g, U, hu, ?_⟩
  intro x hx h
  obtain ⟨a, ha, y, hy, he⟩ := Set.mem_mul.mp h
  have hy' : y⁻¹ ∈ U := by rwa [← Set.mem_inv, hi]
  have hn' : g * (x * y⁻¹) ∉ H := hs (Set.mul_mem_mul hx hy')
  apply hn'
  rwa [← mul_assoc, ← he, mul_inv_cancel_right]

/-- Shift separation splits off each closed proper subgroup at the identity. -/
theorem discrete_of_distinguished (S : Set (ℕ → Set G))
    (hS : ∀ U, Covers S U ↔ U ∈ 𝓝 (1 : G)) (hd : Distinguishes S)
    (H : Subgroup G) (hn : H ≠ ⊤) (hc : IsClosed (H : Set G)) : DiscreteTopology H := by
  obtain ⟨g, U, hu, hg⟩ := opposite H hn hc
  let A := (H : Set G) * U
  have ha : U ⊆ A := by
    intro x hx
    exact Set.mem_mul.mpr ⟨1, H.one_mem, x, hx, one_mul x⟩
  have stable (x : G) (hx : x ∈ H) (z : G) (hz : z ∈ A) : x * z ∈ A := by
    obtain ⟨y, hy, w, hw, rfl⟩ := Set.mem_mul.mp hz
    exact Set.mem_mul.mpr ⟨x * y, H.mul_mem hx hy, w, hw, mul_assoc x y w⟩
  obtain ⟨V, hv, hv'⟩ := hd U A g ((hS U).mpr hu) ha hg
  have hvn := (hS V).mp hv
  refine discrete_of_isolated H hvn ?_
  intro x hx hxH
  apply hv' x hx 1 (mem_of_mem_nhds hvn)
  intro z
  rw [one_mul]
  refine ⟨fun h => ?_, stable x hxH z⟩
  simpa only [inv_mul_cancel_left] using stable x⁻¹ (H.inv_mem hxH) (x * z) h

end Realization

/-- Every code actually realizes a group of the required kind. -/
theorem Code.realize (D : Code G) :
    @Kourovka.«1.74».IsMinimalTopologicalGroup G _ D.basis.topology := by
  let : TopologicalSpace G := D.basis.topology
  have : IsTopologicalGroup G := D.basis.isTopologicalGroup
  exact ⟨this, D.hausdorff, D.nondiscrete,
    discrete_of_distinguished D.family (fun U => (D.neighborhood U).symm) D.distinguish⟩

section Isomorphisms

variable {K : Type} [Group K]

/-- Change of coordinates on a sequence of generating sets. -/
def pull (e : G ≃* K) (b : ℕ → Set K) : ℕ → Set G :=
  fun n => e ⁻¹' b n

lemma Scale.pullback {b : ℕ → Set K} (h : Scale b) (e : G ≃* K) : Scale (pull e b) := by
  constructor
  · intro n
    change e 1 ∈ b n
    rw [map_one]
    exact h.unit n
  · intro n x hx
    change e x⁻¹ ∈ b n
    rw [map_inv]
    exact h.symm n (e x) hx
  · intro n x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_mul.mp hx
    change e (y * z) ∈ b n
    rw [map_mul]
    exact h.square n (Set.mul_mem_mul hy hz)
  · intro x hx
    exact e.injective ((h.separates (e x) hx).trans (map_one e).symm)
  · intro n
    let L := Subgroup.closure (pull e b n)
    have hl : Subgroup.closure (b n) ≤ L.comap e.symm.toMonoidHom := by
      apply (Subgroup.closure_le _).mpr
      intro y hy
      change e.symm y ∈ L
      apply Subgroup.subset_closure
      change e (e.symm y) ∈ b n
      rwa [e.apply_symm_apply]
    rw [h.generates n] at hl
    apply (Subgroup.eq_top_iff' L).mpr
    intro x
    have hx : e.symm (e x) ∈ L := hl (Subgroup.mem_top _)
    rwa [e.symm_apply_apply] at hx
  · intro n
    obtain ⟨y, hy, hn⟩ := h.moves n
    refine ⟨e.symm y, ?_, ?_⟩
    · change e (e.symm y) ∈ b n
      rwa [e.apply_symm_apply]
    · intro he
      exact hn (e.symm.injective (he.trans (map_one e.symm).symm))

lemma Code.continuous_iff (D : Code G) (E : Code K) (e : G ≃* K) :
    @Continuous G K D.basis.topology E.basis.topology e ↔
      ∀ b ∈ E.family, pull e b ∈ D.family := by
  let : TopologicalSpace G := D.basis.topology
  let : TopologicalSpace K := E.basis.topology
  have : IsTopologicalGroup G := D.basis.isTopologicalGroup
  have : IsTopologicalGroup K := E.basis.isTopologicalGroup
  constructor
  · intro h b hb
    refine (D.full _).mpr ⟨(E.scale hb).pullback e, fun n => ?_⟩
    apply (D.neighborhood _).mp
    apply h.continuousAt.preimage_mem_nhds
    rw [map_one]
    exact (E.neighborhood _).mpr (E.level hb n)
  · intro h
    apply continuous_of_tendsto_nhds_one e
    apply tendsto_def.mpr
    intro U hu
    obtain ⟨b, hb, n, hn⟩ := (E.neighborhood U).mp hu
    exact (D.neighborhood _).mpr ⟨pull e b, h b hb, n, fun _ hx => hn hx⟩

/-- Complete invariant up to isomorphism. An abstract group isomorphism
is a topological isomorphism exactly when it identifies the two families
by taking inverse images, with no further continuity test on the data. -/
theorem Code.isomorphism_iff (D : Code G) (E : Code K) (e : G ≃* K) :
    (@Continuous G K D.basis.topology E.basis.topology e ∧
      @Continuous K G E.basis.topology D.basis.topology e.symm) ↔
      ∀ b, b ∈ E.family ↔ pull e b ∈ D.family := by
  rw [D.continuous_iff E e, E.continuous_iff D e.symm]
  constructor
  · rintro ⟨h, k⟩ b
    refine ⟨h b, fun hb => ?_⟩
    have he : pull e.symm (pull e b) = b := by
      ext n x
      change e (e.symm x) ∈ b n ↔ x ∈ b n
      rw [e.apply_symm_apply]
    rw [← he]
    exact k _ hb
  · intro h
    refine ⟨fun b => (h b).mp, fun a ha => ?_⟩
    apply (h _).mpr
    have he : pull e (pull e.symm a) = a := by
      ext n x
      change e.symm (e x) ∈ a n ↔ x ∈ a n
      rw [e.symm_apply_apply]
    rwa [he]

end Isomorphisms

end OMA.Platonov

/-- The topology generated by a unique algebraic code on the underlying group. -/
def OMA.answer : (G : Type) → [Group G] → [TopologicalSpace G] → Prop :=
  fun G _ t => ∃! D : OMA.Platonov.Code G, t = D.basis.topology

theorem OMA.solution : Kourovka.«1.74».kourovka_1_74.answer = OMA.answer → type_of% @Kourovka.«1.74».kourovka_1_74 := by
  intro h
  rw [h]
  intro G group t
  constructor
  · rintro ⟨ht, hT, hd, hm⟩
    obtain ⟨D, hD⟩ := OMA.Platonov.extract hd hm
    exact ⟨D, hD, fun E hE => OMA.Platonov.Code.unique (hE.symm.trans hD)⟩
  · rintro ⟨D, he, -⟩
    subst t
    exact D.realize

