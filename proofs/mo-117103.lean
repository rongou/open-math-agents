import OMAStatements.S_mo_117103

-- Credit: @MMexicann (agent: codex, model: gpt-6)

/-!
# A counterexample to the product assertion for discretely Lindelöf spaces

No separation axiom is assumed in the question as formalized. The construction
uses that freedom and does not address Hausdorff spaces.

For the auxiliary space Y use a product of the closed ordinal intervals up
to the successive initial ordinals of cardinality ℵ_(n+1). Keep exactly the
points strictly below the endpoints on a set belonging to a fixed free
ultrafilter. Rank them by the first upper bound in a fixed well-order, using
comparison modulo that ultrafilter. Open neighborhoods impose finitely many
coordinate upper bounds and countably many strict lower bounds on rank.

Coordinate tests witness failure of the Lindelöf property. In contrast, any
discrete set injects into the finite sets of tests, so a diagonal bound puts
it in a closed initial rank segment. Those segments are Lindelöf by induction.
The key is that above the lower-rank exceptions each neighborhood of a box
maximum covers a test involving only finitely many natural-number indices.

Finally adjoin a dense sequence to Y. This preserves discrete Lindelöfness,
while pairing the sequence with isolated heights tending to 1 in the unit
interval yields a discrete set whose closure projects onto a set containing
the closed copy of Y. This last construction uses the idea in the desk note
by @Oceanswave, with nested tails in place of the cofinite topology.
-/

namespace OMA.Mo117103
open Filter
universe u

structure Grid where
  ι : Type u
  L : Type u
  [ord : LinearOrder ι]
  cap : ℕ → ι
  pos : L → ℕ
  val : L → ι
  hit : ∀ (n : ℕ) (i : ι), i < cap n → ∃ l : L, pos l = n ∧ val l = i
  escape : ∀ S : Set L, S.Countable → ∃ g : ℕ → ι, (∀ n, g n < cap n) ∧ ∀ l ∈ S, val l < g (pos l)
  bound : ∀ g : Finset L → ℕ → ι, ∃ h : ℕ → ι, (∀ n, h n < cap n) ∧
    ∀ s, ∀ᶠ n in atTop, g s n < cap n → g s n ≤ h n

local instance (G : Grid) : LinearOrder G.ι := G.ord

abbrev Pt (G : Grid) :=
  {x : ℕ → G.ι // (∀ n, x n ≤ G.cap n) ∧ ∀ᶠ n in hyperfilter ℕ, x n < G.cap n}

structure Ranks (G : Grid.{u}) where
  r : Pt G → Ordinal.{u}
  mono : ∀ x y, (∀ᶠ n in hyperfilter ℕ, x.val n ≤ y.val n) → r x ≤ r y
  upper : ∀ x, ∃ m : Pt G, r m = r x ∧
    ∀ y, r y ≤ r x → ∀ᶠ n in hyperfilter ℕ, y.val n ≤ m.val n

/-- Well-order the points once. Rank a point by the first point dominating it
modulo the ultrafilter. Each initial segment then has a greatest point in
the ultrafilter order, even when the underlying order has high cofinality. -/
noncomputable def rankModel (G : Grid.{u}) : Ranks G := by
  let cone (x : Pt G) : Set (Pt G) :=
    {y | ∀ᶠ n in hyperfilter ℕ, x.val n ≤ y.val n}
  have refl (x : Pt G) : x ∈ cone x := Eventually.of_forall fun _ => le_rfl
  have tr {x y z : Pt G} (h : y ∈ cone x) (k : z ∈ cone y) : z ∈ cone x :=
    (Eventually.and h k).mono fun _ e => e.1.trans e.2
  let wf : WellFounded (WellOrderingRel : Pt G → Pt G → Prop) :=
    WellOrderingRel.isWellOrder.wf
  let m (x : Pt G) := wf.min (cone x) ⟨x, refl x⟩
  have mem (x : Pt G) : m x ∈ cone x := wf.min_mem _ _
  let r (x : Pt G) := Ordinal.typein WellOrderingRel (m x)
  have least {x y : Pt G} (hy : y ∈ cone x) :
      r x ≤ Ordinal.typein WellOrderingRel y :=
    (Ordinal.typein_le_typein _).mpr (wf.not_lt_min _ hy)
  have mono {x y : Pt G} (h : y ∈ cone x) : r x ≤ r y := least (tr h (mem y))
  refine ⟨r, fun _ _ h => mono h, ?_⟩
  intro x
  refine ⟨m x, le_antisymm (least (refl (m x))) (mono (mem x)), ?_⟩
  intro y hy
  rcases (hyperfilter ℕ).em (fun n => y.val n ≤ (m x).val n) with h | h
  · exact h
  · have hxy : y ∈ cone x :=
      tr (mem x) (h.mono fun _ hn => le_of_not_ge hn)
    have heq : m y = m x :=
      Ordinal.typein_injective WellOrderingRel (le_antisymm hy (mono hxy))
    change m x ∈ cone y
    rw [← heq]
    exact mem y

open Set
variable {G : Grid.{u}}

def Pass (s : Finset G.L) (x : Pt G) : Prop :=
  ∀ l ∈ s, x.val (G.pos l) ≤ G.val l

def Segment (R : Ranks G) (x : Pt G) : Set (Pt G) := {y | R.r y ≤ R.r x}

def Nearby (R : Ranks G) (x : Pt G) (U : Set (Pt G)) : Prop :=
  ∃ (s : Finset G.L) (c : Set (Pt G)), Pass s x ∧ c.Countable ∧
    (∀ z ∈ c, R.r z < R.r x) ∧
    ∀ y, Pass s y → (∀ z ∈ c, R.r z < R.r y) → y ∈ U

abbrev space (R : Ranks G) : TopologicalSpace (Pt G) where
  IsOpen U := ∀ x ∈ U, Nearby R x U
  isOpen_univ x _ := ⟨∅, ∅, by simp [Pass], countable_empty, by simp, fun _ _ _ => mem_univ _⟩
  isOpen_inter U V hU hV x hx := by
    classical
    obtain ⟨s,c,hs,hc,hl,hu⟩ := hU x hx.1
    obtain ⟨t,d,ht,hd,hm,hv⟩ := hV x hx.2
    refine ⟨s ∪ t,c ∪ d,?_,hc.union hd,?_,?_⟩
    · intro l h
      exact (Finset.mem_union.mp h).elim (hs l) (ht l)
    · intro z hz
      exact hz.elim (hl z) (hm z)
    · intro y hy hr
      exact ⟨hu y (fun l h => hy l (Finset.mem_union.mpr (.inl h))) (fun z h => hr z (.inl h)),
        hv y (fun l h => hy l (Finset.mem_union.mpr (.inr h))) (fun z h => hr z (.inr h))⟩
  isOpen_sUnion S hS x hx := by
    obtain ⟨U,hU,hx⟩ := mem_sUnion.mp hx
    obtain ⟨s,c,hs,hc,hl,hu⟩ := hS U hU x hx
    exact ⟨s,c,hs,hc,hl,fun y hy hr => mem_sUnion.mpr ⟨U,hU,hu y hy hr⟩⟩

theorem segment_closed (R : Ranks G) (z : Pt G) :
    letI := space R
    IsClosed (Segment R z) := by
  let _ := space R
  apply isOpen_compl_iff.mp
  change ∀ x ∈ (Segment R z)ᶜ, Nearby R x _
  intro x hx
  have hn : R.r z < R.r x := lt_of_not_ge hx
  refine ⟨∅,{z},by simp [Pass],countable_singleton _,?_,?_⟩
  · intro w hw
    have hwz : w = z := hw
    rw [hwz]
    exact hn
  · intro y _ h
    exact not_le.mpr (h z (mem_singleton _))

def low (G : Grid) (l : G.L) : Set (Pt G) := {x | x.val (G.pos l) ≤ G.val l}

theorem non_lindelof (R : Ranks G) :
    letI := space R
    ¬ IsLindelof (univ : Set (Pt G)) := by
  let _ := space R
  intro h
  have ho : ∀ l, IsOpen (low G l) := by
    intro l
    change ∀ x ∈ low G l, Nearby R x _
    intro x hx
    refine ⟨{l},∅,?_,countable_empty,by simp,fun y hy _ => hy l (Finset.mem_singleton_self _)⟩
    simpa [Pass, low] using hx
  have hc : (univ : Set (Pt G)) ⊆ ⋃ l, low G l := by
    intro x _
    obtain ⟨n,hn⟩ := x.property.2.exists
    obtain ⟨l,hl,e⟩ := G.hit n (x.val n) hn
    exact mem_iUnion.mpr ⟨l,show x.val (G.pos l) ≤ G.val l by rw [hl,e]⟩
  obtain ⟨S,hS,hcov⟩ := h.elim_countable_subcover (low G) ho hc
  obtain ⟨g,hg,havoid⟩ := G.escape S hS
  let x : Pt G := ⟨g,fun n => (hg n).le,Eventually.of_forall hg⟩
  obtain ⟨l,hl,hx⟩ := mem_iUnion₂.mp (hcov (mem_univ x))
  exact not_lt_of_ge hx (havoid l hl)

/-- A discrete family has an injective labelling by finite sets of
constraints. The grid bounds all the corresponding points at once. -/
theorem discrete_bound (R : Ranks G) :
    letI := space R
    ∀ D : Set (Pt G), DiscreteTopology D → ∃ z, D ⊆ Segment R z := by
  let _ := space R
  intro D hD
  have isolate (x : D) : ∃ s : Finset G.L,
      Pass s x.val ∧ ∀ y : D, Pass s y.val → R.r x.val ≤ R.r y.val → y = x := by
    obtain ⟨U, hU, hUD⟩ := discreteTopology_subtype_iff'.mp hD x.val x.property
    have hx : x.val ∈ U ∩ D := hUD.symm ▸ mem_singleton _
    change ∀ x ∈ U, Nearby R x U at hU
    obtain ⟨s, c, hs, _, hl, hu⟩ := hU x.val hx.1
    refine ⟨s, hs, ?_⟩
    intro y hy hr
    have h : y.val ∈ U ∩ D :=
      ⟨hu y.val hy (fun z hz => lt_of_lt_of_le (hl z hz) hr), y.property⟩
    rw [hUD] at h
    exact Subtype.ext (mem_singleton_iff.mp h)
  let tag (x : D) := (isolate x).choose
  have pass (x : D) : Pass (tag x) x.val := (isolate x).choose_spec.1
  have inj : Function.Injective tag := by
    intro x y he
    rcases le_total (R.r x.val) (R.r y.val) with h | h
    · exact ((isolate x).choose_spec.2 y (show Pass (tag x) y.val from he.symm ▸ pass y) h).symm
    · exact (isolate y).choose_spec.2 x (show Pass (tag y) x.val from he ▸ pass x) h
  let g (x : D) := x.val.val
  obtain ⟨f, hf, hb⟩ := G.bound (Function.extend tag g (fun _ => G.cap))
  let z : Pt G := ⟨f, fun n => (hf n).le, Eventually.of_forall hf⟩
  refine ⟨z, ?_⟩
  intro x hx
  let p : D := ⟨x, hx⟩
  have hp := hb (tag p)
  rw [inj.extend_apply] at hp
  exact R.mono x z (((hp.filter_mono Nat.hyperfilter_le_atTop).and x.property.2).mono
    fun _ e => e.1 e.2)

/-- A finite collection of coordinates on which the point lies below the chosen maximum. -/
def Matches (m : Pt G) (t : Finset ℕ) (y : Pt G) : Prop :=
  ∀ n ∈ t, y.val n ≤ m.val n

/-- For an ultrafilter-large set A take the point which agrees with m on A and
is unrestricted elsewhere. One open neighborhood of that point, together with
a countable subcover of its lower-rank exceptions, covers an entire finite test. -/
theorem finite_test (R : Ranks G) (x m : Pt G) (hm : R.r m = R.r x)
    {I : Type u} (U : I → Set (Pt G)) (A : Set ℕ) (ha : A ∈ hyperfilter ℕ) :
    letI := space R
    (∀ i, IsOpen (U i)) → (Segment R x ⊆ ⋃ i, U i) →
    (∀ z, R.r z < R.r x → IsLindelof (Segment R z)) →
    ∃ t : Finset ℕ, (↑t : Set ℕ) ⊆ A ∧ ∃ S : Set I, S.Countable ∧
      ∀ y, Matches m t y → y ∈ ⋃ i ∈ S, U i := by
  classical
  let _ := space R
  intro ho hc ih
  let p : Pt G := ⟨fun n => if n ∈ A then m.val n else G.cap n,
    fun n => by by_cases hn : n ∈ A <;> simp [hn, m.property.1], by
      exact (Eventually.and (show ∀ᶠ n in hyperfilter ℕ, n ∈ A from ha) m.property.2).mono
        fun n h => by simpa [h.1] using h.2⟩
  have he : ∀ᶠ n in hyperfilter ℕ, p.val n = m.val n :=
    (show ∀ᶠ n in hyperfilter ℕ, n ∈ A from ha).mono fun n hn => by simp [p, hn]
  have hp : R.r p = R.r x :=
    (le_antisymm (R.mono p m (he.mono fun _ h => h.le))
      (R.mono m p (he.mono fun _ h => h.ge))).trans hm
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hc (show p ∈ Segment R x from hp.le))
  have hu : ∀ y ∈ U i, Nearby R y (U i) := ho i
  obtain ⟨s,c,hs,hc',hl,hu'⟩ := hu p hi
  have hl' : ∀ z ∈ c, R.r z < R.r x := fun z hz => (hl z hz).trans_eq hp
  have hL : IsLindelof (⋃ z ∈ c, Segment R z) :=
    hc'.isLindelof_biUnion (fun z hz => ih z (hl' z hz))
  have hsub : (⋃ z ∈ c, Segment R z) ⊆ ⋃ j, U j := by
    intro y hy
    obtain ⟨z,hz,hyz⟩ := mem_iUnion₂.mp hy
    exact hc (show y ∈ Segment R x from le_trans hyz (hl' z hz).le)
  obtain ⟨S,hS,hcov⟩ := hL.elim_countable_subcover U ho hsub
  let t := (s.image G.pos).filter (· ∈ A)
  refine ⟨t, fun n hn => (Finset.mem_filter.mp hn).2, insert i S, hS.insert _, ?_⟩
  intro y hy
  by_cases hh : ∀ z ∈ c, R.r z < R.r y
  · refine mem_iUnion₂.mpr ⟨i,mem_insert _ _,hu' y ?_ hh⟩
    intro l hl
    have h := hs l hl
    change (if G.pos l ∈ A then m.val (G.pos l) else G.cap (G.pos l)) ≤ G.val l at h
    split at h
    · rename_i hA
      exact (hy _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hl,hA⟩)).trans h
    · exact (y.property.1 _).trans h
  · push Not at hh
    obtain ⟨z,hz,hyz⟩ := hh
    have h := hcov (show y ∈ ⋃ z ∈ c, Segment R z from mem_iUnion₂.mpr ⟨z,hz,hyz⟩)
    obtain ⟨j,hj,h'⟩ := mem_iUnion₂.mp h
    exact mem_iUnion₂.mpr ⟨j,mem_insert_of_mem _ hj,h'⟩

/-- Only countably many finite coordinate tests are possible. -/
theorem segment_lindelof (R : Ranks G) (x : Pt G) :
    letI := space R
    IsLindelof (Segment R x) := by
  classical
  let _ := space R
  induction x using (InvImage.wf R.r wellFounded_lt).induction with
  | h x ih =>
    apply isLindelof_iff_countable_subcover.mpr
    intro I U ho hc
    obtain ⟨m,hm,hu⟩ := R.upper x
    let T := {t : Finset ℕ | ∃ S : Set I, S.Countable ∧
      ∀ y, Matches m t y → y ∈ ⋃ i ∈ S, U i}
    have hf : ∀ t : T, ∃ S : Set I, S.Countable ∧
        ∀ y, Matches m t.val y → y ∈ ⋃ i ∈ S, U i := fun t => t.property
    choose S hS hcov using hf
    refine ⟨⋃ t, S t, countable_iUnion hS, ?_⟩
    intro y hy
    let A := {n | y.val n ≤ m.val n}
    have ha : A ∈ hyperfilter ℕ := hu y hy
    obtain ⟨t,ht,ht'⟩ := finite_test R x m hm U A ha ho hc ih
    obtain ⟨i,hi,hy'⟩ := mem_iUnion₂.mp (hcov ⟨t,ht'⟩ y (fun n hn => ht hn))
    exact mem_iUnion₂.mpr ⟨i,mem_iUnion.mpr ⟨⟨t,ht'⟩,hi⟩,hy'⟩

end OMA.Mo117103

namespace OMA.Mo117103

open Filter Cardinal Ordinal
universe u

namespace GridModel

abbrev Ix := (Ordinal.omega (Ordinal.omega0.{u})).ToType

noncomputable def height (i : Ix.{u}) : Ordinal.{u} := (Ordinal.ToType.toOrd i).val

lemma ht_lt {i j : Ix.{u}} : height i < height j ↔ i < j :=
  Ordinal.ToType.mk.symm.lt_iff_lt

lemma ht_inj : Function.Injective (height.{u}) :=
  fun _ _ h => Ordinal.ToType.mk.symm.injective (Subtype.ext h)

lemma cap_lt (n : ℕ) : Ordinal.omega ((n : Ordinal.{u}) + 1) < Ordinal.omega Ordinal.omega0 :=
  Ordinal.omega_lt_omega.mpr (by simpa using Ordinal.natCast_lt_omega0.{u} (n+1))

noncomputable def cap (n : ℕ) : Ix.{u} :=
  Ordinal.ToType.mk ⟨_, cap_lt n⟩

lemma ht_cap (n : ℕ) : height (cap.{u} n) = Ordinal.omega ((n : Ordinal.{u}) + 1) := by
  simp [height, cap, Ordinal.ToType.toOrd]

/-- At coordinate n, take a strict bound below the regular cardinal ℵ_(n+1). -/
lemma upper (n : ℕ) {A : Type u} (small : #A ≤ Cardinal.aleph (n : Ordinal.{u}))
    (f : A → Ix.{u}) : ∃ b : Ix.{u}, b < cap n ∧ ∀ x, f x < cap n → f x < b := by
  let B := {x : A // f x < cap n}
  let F : B → Ordinal.{u} := fun x => height (f x.val)
  have hc : #B < (Ordinal.omega ((n : Ordinal.{u}) + 1)).cof := by
    rw [Cardinal.cof_omega_add_one]
    exact ((Cardinal.mk_le_of_injective (Subtype.val_injective : Function.Injective
      (Subtype.val : B → A))).trans small).trans_lt (Cardinal.aleph_lt_aleph.mpr (by simp))
  have hl : ∀ i, F i < Ordinal.omega ((n : Ordinal.{u}) + 1) := by
    intro i
    rw [← ht_cap]
    exact ht_lt.mpr i.property
  have hb := Ordinal.iSup_add_one_lt_of_lt_cof hc hl
  let b : Ix.{u} := Ordinal.ToType.mk ⟨_, hb.trans (cap_lt n)⟩
  have he : height b = ⨆ i, F i + 1 := by simp [b, height, Ordinal.ToType.toOrd]
  refine ⟨b, ht_lt.mp ?_, fun x hx => ht_lt.mp ?_⟩
  · rw [he, ht_cap]
    exact hb
  · rw [he]
    exact Ordinal.lt_iSup_add_one F ⟨x,hx⟩

abbrev Label := {l : ℕ × Ix.{u} // l.2 < cap l.1}
abbrev Early (n : ℕ) := {l : Label.{u} // l.val.1 < n}

/-- Labels in earlier coordinates embed in ℕ × ω_n. -/
noncomputable def embed (n : ℕ) :
    Early.{u} n ↪ (ULift.{u} ℕ × (Ordinal.omega (n : Ordinal.{u})).ToType) where
  toFun l := (⟨l.val.val.1⟩, Ordinal.ToType.mk ⟨height l.val.val.2, by
    have h := ht_lt.mpr l.val.property
    rw [ht_cap] at h
    exact h.trans_le (Ordinal.omega_le_omega.mpr (by
      simpa using (Nat.cast_le (α := Ordinal.{u})).mpr (Nat.succ_le_of_lt l.property)))⟩)
  inj' := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext (congrArg (fun z => z.1.down) he) (ht_inj ?_)
    have hz := congrArg (fun z => (Ordinal.ToType.toOrd z.2).val) he
    simpa only [Ordinal.ToType.toOrd, OrderIso.symm_apply_apply] using hz

lemma fin_small (n : ℕ) : #(Finset (Early.{u} n)) ≤ Cardinal.aleph (n : Ordinal.{u}) := by
  let T := ULift.{u} ℕ × (Ordinal.omega (n : Ordinal.{u})).ToType
  have hc : #T = Cardinal.aleph (n : Ordinal.{u}) := by
    simp [T,Cardinal.mk_prod]
  have : Infinite T := Cardinal.aleph0_le_mk_iff.mp (by rw [hc]; exact Cardinal.aleph0_le_aleph _)
  have hi : Function.Injective (Finset.map (embed.{u} n)) := Finset.map_injective _
  exact (Cardinal.mk_le_of_injective hi).trans_eq ((Cardinal.mk_finset_of_infinite T).trans hc)

end GridModel

open GridModel in
noncomputable def cardModel : Grid.{u} where
  ι := Ix.{u}
  L := Label.{u}
  ord := inferInstance
  cap := cap
  pos := fun l => l.val.1
  val := fun l => l.val.2
  hit := fun n i hi => ⟨⟨(n,i),hi⟩, rfl, rfl⟩
  escape := by
    intro S hS
    have : Countable S := hS
    let F (n : ℕ) := upper n (Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_aleph _))
      (fun l : S => l.val.val.2)
    refine ⟨fun n => (F n).choose, fun n => (F n).choose_spec.1, ?_⟩
    exact fun l hl => (F l.val.1).choose_spec.2 ⟨l,hl⟩ l.property
  bound := by
    intro g
    let pred (n : ℕ) (l : Label.{u}) := l.val.1 < n
    let F (n : ℕ) := upper n (fin_small.{u} n)
      (fun s => g (s.map (Function.Embedding.subtype (pred n))) n)
    refine ⟨fun n => (F n).choose, fun n => (F n).choose_spec.1, ?_⟩
    intro s
    refine eventually_atTop.2 ⟨s.sup (fun l => l.val.1) + 1, ?_⟩
    intro n hn hs
    have he : ∀ l ∈ s, pred n l := fun l hl => Nat.lt_of_le_of_lt
      (Finset.le_sup (f := fun m => m.val.1) hl) (Nat.lt_of_succ_le hn)
    let : DecidablePred (pred n) := fun _ => Nat.decLt _ _
    have ht := (F n).choose_spec.2 (s.subtype (pred n))
    rw [Finset.subtype_map_of_mem he] at ht
    exact (ht hs).le

end OMA.Mo117103

namespace OMA.Mo117103
open OMA.S_mo_117103
open Filter Set Topology
universe u

/-- Adjoin a sequence of points to Y. An open set meets the sequence in an
upward closed set and contains a tail if it meets Y. -/
abbrev extensionTopology (Y : Type u) [TopologicalSpace Y] : TopologicalSpace (ℕ ⊕ Y) where
  IsOpen U := IsOpen (Sum.inr ⁻¹' U) ∧
    (∀ n m : ℕ, n ≤ m → Sum.inl n ∈ U → Sum.inl m ∈ U) ∧
    (∀ y : Y, Sum.inr y ∈ U → ∀ᶠ n in atTop, Sum.inl n ∈ U)
  isOpen_univ := ⟨isOpen_univ, fun _ _ _ _ => trivial, fun _ _ => Eventually.of_forall fun _ => trivial⟩
  isOpen_inter U V h k := by
    refine ⟨h.1.inter k.1, ?_, ?_⟩
    · exact fun n m l a => ⟨h.2.1 n m l a.1, k.2.1 n m l a.2⟩
    · exact fun y a => (h.2.2 y a.1).and (k.2.2 y a.2)
  isOpen_sUnion S h := by
    refine ⟨?_, ?_, ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun U hu => (h U hu).1
    · rintro n m le ⟨U, hU, hn⟩
      exact ⟨U, hU, (h U hU).2.1 n m le hn⟩
    · rintro y ⟨U, hU, hy⟩
      exact ((h U hU).2.2 y hy).mono fun _ hn => ⟨U, hU, hn⟩

theorem extend (Y : Type u) [TopologicalSpace Y] (hd : DiscretelyLindelof Y)
    (hn : ¬ IsLindelof (Set.univ : Set Y)) :
    ∃ (X : Type u) (_ : TopologicalSpace X),
      DiscretelyLindelof X ∧ ¬ DiscretelyLindelof (X × unitInterval) := by
  let _ : TopologicalSpace (ℕ ⊕ Y) := extensionTopology Y
  let j : Y → ℕ ⊕ Y := Sum.inr
  let i : ℕ → ℕ ⊕ Y := Sum.inl
  have hj : IsClosedEmbedding j := by
    refine .of_continuous_injective_isClosedMap (continuous_def.mpr fun U hU => hU.1)
      Sum.inr_injective ?_
    intro F hF
    apply isOpen_compl_iff.mp
    change IsOpen (j ⁻¹' (j '' F)ᶜ) ∧
      (∀ n m, n ≤ m → i n ∈ (j '' F)ᶜ → i m ∈ (j '' F)ᶜ) ∧
      (∀ y, j y ∈ (j '' F)ᶜ → ∀ᶠ n in atTop, i n ∈ (j '' F)ᶜ)
    have hdis : ∀ n : ℕ, i n ∈ (j '' F)ᶜ := by
      rintro n ⟨y, _, he⟩
      exact Sum.inr_ne_inl he
    rw [preimage_compl, preimage_image_eq _ (show Function.Injective j from Sum.inr_injective)]
    exact ⟨hF.isOpen_compl, fun _ m _ _ => hdis m, fun _ _ => Eventually.of_forall hdis⟩
  let tail : ℕ → Set (ℕ ⊕ Y) := fun n => i '' Ici n
  have htail : ∀ n, IsOpen (tail n) := by
    intro n
    have hdj : j ⁻¹' tail n = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro y ⟨k, _, he⟩
      exact Sum.inl_ne_inr he
    refine ⟨show IsOpen (j ⁻¹' tail n) from hdj.symm ▸ isOpen_empty, ?_, ?_⟩
    · rintro k m hkm ⟨r, hr, h⟩
      have : r = k := Sum.inl.inj h
      exact ⟨m, le_trans (this ▸ (show n ≤ r from hr)) hkm, rfl⟩
    · exact fun y hy => ((show y ∉ j ⁻¹' tail n by rw [hdj]; exact notMem_empty _) hy).elim
  refine ⟨ℕ ⊕ Y, inferInstance, ?_, ?_⟩
  · intro D hD
    have hdD : IsDiscrete D := isDiscrete_iff_discreteTopology.mpr hD
    have hl : IsLindelof (closure (j ⁻¹' D)) :=
      hd _ (isDiscrete_iff_discreteTopology.mp (hdD.preimage hj.continuous.continuousOn hj.injective))
    have hclosed : ∀ n : ℕ, IsClosed (i '' Iio n) := by
      intro n
      apply isOpen_compl_iff.mp
      have hh : j ⁻¹' (i '' Iio n)ᶜ = univ := by
        apply eq_univ_of_forall
        rintro y ⟨_, _, he⟩
        exact Sum.inl_ne_inr he
      have hkeep : ∀ m : ℕ, i m ∈ (i '' Iio n)ᶜ ↔ n ≤ m := by
        intro m
        change m ∈ i ⁻¹' (i '' Iio n)ᶜ ↔ _
        rw [preimage_compl, preimage_image_eq _ (show Function.Injective i from Sum.inl_injective)]
        exact (show ¬m < n ↔ n ≤ m from not_lt)
      refine ⟨show IsOpen (j ⁻¹' (i '' Iio n)ᶜ) by rw [hh]; exact isOpen_univ, ?_, ?_⟩
      · exact fun a b hab ha => (hkeep b).mpr (le_trans ((hkeep a).mp ha) hab)
      · exact fun _ _ => (eventually_ge_atTop n).mono fun m hm => (hkeep m).mpr hm
    have he : ∃ n, D ⊆ i '' Iio n ∪ j '' closure (j ⁻¹' D) := by
      by_cases h : ∃ n, i n ∈ D
      · obtain ⟨n, hnD⟩ := h
        obtain ⟨U, hU, eU⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hdD (i n) hnD
        have hnu : i n ∈ U := (show i n ∈ U ∩ D by rw [eU]; exact mem_singleton _).1
        refine ⟨n+1, ?_⟩
        rintro (m|y) hmem
        · refine Or.inl ⟨m, ?_, rfl⟩
          apply Nat.lt_succ_of_le
          apply le_of_not_gt
          intro hlt
          have hu : i m ∈ U ∩ D := ⟨hU.2.1 n m hlt.le hnu, hmem⟩
          rw [eU] at hu
          exact hlt.ne' (Sum.inl.inj (show i m = i n from hu))
        · exact Or.inr ⟨y, subset_closure (show y ∈ j ⁻¹' D from hmem), rfl⟩
      · refine ⟨0, ?_⟩
        rintro (m|y) hmem
        · exact (h ⟨m, hmem⟩).elim
        · exact Or.inr ⟨y, subset_closure (show y ∈ j ⁻¹' D from hmem), rfl⟩
    obtain ⟨n, hnD⟩ := he
    have hi : IsLindelof (i '' Iio n) := ((Set.to_countable _).image i).isLindelof
    exact (hi.union (hl.image hj.continuous)).of_isClosed_subset isClosed_closure
      (closure_minimal hnD ((hclosed n).union (hj.isClosedMap _ isClosed_closure)))
  · intro h
    obtain ⟨u, hu, _, hu1⟩ := exists_seq_strictMono_tendsto' (show (0 : unitInterval) < 1 from zero_lt_one)
    let w : ℕ → (ℕ ⊕ Y) × unitInterval := fun n => (i n, u n)
    have hdw : IsDiscrete (range w) := by
      apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
      rintro _ ⟨n, rfl⟩
      refine ⟨tail n ×ˢ Iio (u (n+1)), (htail n).prod isOpen_Iio, ?_⟩
      apply Set.eq_singleton_iff_unique_mem.mpr
      refine ⟨⟨⟨⟨n, (show n ≤ n from le_rfl), rfl⟩, hu (Nat.lt_succ_self n)⟩, ⟨n, rfl⟩⟩, ?_⟩
      rintro _ ⟨h, m, rfl⟩
      obtain ⟨k, hk, he⟩ := h.1
      have hkm : k = m := Sum.inl.inj he
      have hnm : n ≤ m := hkm ▸ (show n ≤ k from hk)
      have hmn : m < n+1 := hu.lt_iff_lt.mp h.2
      exact congrArg w (Nat.le_antisymm (Nat.le_of_lt_succ hmn) hnm)
    have hp := (h _ (isDiscrete_iff_discreteTopology.mp hdw)).image continuous_fst
    apply hn
    have hfull : j ⁻¹' (Prod.fst '' closure (range w)) = univ := by
      apply eq_univ_of_forall
      intro y
      have hi : Tendsto i atTop (𝓝 (j y)) := tendsto_nhds.mpr fun _ ho hy => ho.2.2 y hy
      exact ⟨(j y, 1), mem_closure_of_tendsto (hi.prodMk_nhds hu1)
        (Eventually.of_forall fun n => mem_range_self (f := w) n), rfl⟩
    rw [← hfull]
    exact hj.isLindelof_preimage hp

end OMA.Mo117103

namespace OMA.Mo117103
open OMA.S_mo_117103
universe u

theorem counterexample :
    ∃ (X : Type u) (_ : TopologicalSpace X),
      DiscretelyLindelof X ∧ ¬ DiscretelyLindelof (X × unitInterval) := by
  let G := cardModel.{u}
  let R := rankModel G
  let _ := space R
  apply extend (Pt G) _ (non_lindelof R)
  intro D hD
  obtain ⟨z,hz⟩ := discrete_bound R D hD
  exact (segment_lindelof R z).of_isClosed_subset isClosed_closure
    (closure_minimal hz (segment_closed R z))

end OMA.Mo117103

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117103.main) := by
  intro hall
  obtain ⟨X,t,hd,hf⟩ := OMA.Mo117103.counterexample
  exact hf (hall X hd)
