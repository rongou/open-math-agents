import OMAStatements.S_mo_401883
/- References:
KP Hart, MathOverflow answer to Existence of a quasi-open map into a Cantor cube, 2024, https://mathoverflow.net/a/484995
Joseph Van Name, MathOverflow answer to Existence of a quasi-open map into a Cantor cube, 2021, https://mathoverflow.net/a/401884
-/

-- Problem: mo-401883 (statement written in this run, statements/mo-401883.lean)
-- Credit: @julianibarz

open Set Filter TopologicalSpace

namespace QuasiOpenCounterexample

-- Equip the cube with the finer topology of countable-coordinate cylinders.
def WideCube := ℝ → Bool

def cylinder (s : Set ℝ) (x : WideCube) : Set WideCube :=
  {y | ∀ i ∈ s, y i = x i}

theorem center_mem (s : Set ℝ) (x : WideCube) : x ∈ cylinder s x :=
  fun _ _ => rfl

theorem cylinder_recenter {s : Set ℝ} {x y : WideCube} (hy : y ∈ cylinder s x) :
    cylinder s y = cylinder s x := by
  ext z
  constructor
  · intro hz i hi
    exact hz i hi |>.trans (hy i hi)
  · intro hz i hi
    exact hz i hi |>.trans (hy i hi).symm

instance : TopologicalSpace WideCube where
  IsOpen U := ∀ x ∈ U, ∃ s : Set ℝ, s.Countable ∧ cylinder s x ⊆ U
  isOpen_univ := fun _ _ => ⟨∅, countable_empty, subset_univ _⟩
  isOpen_inter U V hU hV := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := hU x hx.1
    obtain ⟨t, ht, hxt⟩ := hV x hx.2
    refine ⟨s ∪ t, hs.union ht, fun y hy => ⟨hxs ?_, hxt ?_⟩⟩
    · exact fun i hi => hy i (Or.inl hi)
    · exact fun i hi => hy i (Or.inr hi)
  isOpen_sUnion S hS := by
    intro x hx
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
    obtain ⟨s, hs, hsub⟩ := hS U hU x hxU
    exact ⟨s, hs, hsub.trans (subset_sUnion_of_mem hU)⟩

theorem exists_cylinder {U : Set WideCube} (hU : IsOpen U) {x : WideCube} (hx : x ∈ U) :
    ∃ s : Set ℝ, s.Countable ∧ cylinder s x ⊆ U :=
  hU x hx

theorem cylinder_open {s : Set ℝ} (hs : s.Countable) (x : WideCube) :
    IsOpen (cylinder s x) := by
  intro y hy
  exact ⟨s, hs, (cylinder_recenter hy).subset⟩

theorem cylinder_split {s : Set ℝ} (hs : s.Countable) (x : WideCube) :
    ∃ U V : Set WideCube, IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
      U ⊆ cylinder s x ∧ V ⊆ cylinder s x ∧ Disjoint U V := by
  classical
  have hsu : s ≠ univ := fun h => not_countable_univ (h ▸ hs)
  obtain ⟨i, _, hi⟩ := not_subset.mp (fun h => hsu (eq_univ_of_univ_subset h))
  let y : WideCube := Function.update (β := fun _ : ℝ => Bool) x i (!x i)
  have hy : y ∈ cylinder s x := by
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    exact Function.update_of_ne hji _ _
  refine ⟨cylinder (insert i s) x, cylinder (insert i s) y, cylinder_open (hs.insert i) _,
    cylinder_open (hs.insert i) _, ⟨x, center_mem _ _⟩, ⟨y, center_mem _ _⟩,
    fun z hz j hj => hz j (mem_insert_of_mem _ hj), ?_, ?_⟩
  · intro z hz j hj
    exact (hz j (mem_insert_of_mem _ hj)).trans (hy j hj)
  · rw [Set.disjoint_left]
    intro z hz hz'
    have h := (hz' i (mem_insert _ _)).symm.trans (hz i (mem_insert _ _))
    apply Bool.not_ne_self (x i)
    have hflip : y i = !x i := Function.update_self i (!x i) (show ℝ → Bool from x)
    exact hflip.symm.trans h

structure Cylinder where
  support : Set ℝ
  countable_support : support.Countable
  center : WideCube

def Cylinder.carrier (p : Cylinder) : Set WideCube := cylinder p.support p.center

theorem Cylinder.isOpen (p : Cylinder) : IsOpen p.carrier :=
  cylinder_open p.countable_support p.center

theorem Cylinder.nonempty (p : Cylinder) : p.carrier.Nonempty :=
  ⟨p.center, center_mem _ _⟩

theorem cylinder_refine {U : Set WideCube} (hU : IsOpen U) (h : U.Nonempty) :
    ∃ p : Cylinder, p.carrier ⊆ U := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨s, hs, hsub⟩ := exists_cylinder hU hx
  exact ⟨⟨s, hs, x⟩, hsub⟩

theorem cylinder_lower_bound (p : ℕ → Cylinder) (hp : Antitone fun n => (p n).carrier) :
    ∃ q : Cylinder, ∀ n, q.carrier ⊆ (p n).carrier := by
  classical
  let s := ⋃ n, (p n).support
  have hs : s.Countable := countable_iUnion fun n => (p n).countable_support
  let x : WideCube := fun i => if h : ∃ n, i ∈ (p n).support then
    (p h.choose).center i else false
  refine ⟨⟨s, hs, x⟩, ?_⟩
  intro n y hy i hi
  have he : ∃ k, i ∈ (p k).support := ⟨n, hi⟩
  have hm : (p (max n he.choose)).center ∈ (p n).carrier :=
    hp (le_max_left _ _) (center_mem _ _)
  have hm' : (p (max n he.choose)).center ∈ (p he.choose).carrier :=
    hp (le_max_right _ _) (center_mem _ _)
  have hmatch := (hm' i he.choose_spec).symm.trans (hm i hi)
  exact (hy i (mem_iUnion.mpr ⟨n, hi⟩)).trans (by simpa [x, he] using hmatch)

section Traces

variable {X : Type*}

theorem ultrafilter_mem_open (U : Set X) : IsOpen {u : Ultrafilter X | U ∈ u} := by
  apply isOpen_generateFrom_of_mem (g := ultrafilterBasis X)
  exact ⟨U, rfl⟩

theorem ultrafilter_mem_closed (U : Set X) : IsClosed {u : Ultrafilter X | U ∈ u} := by
  apply isOpen_compl_iff.mp
  convert ultrafilter_mem_open Uᶜ using 1
  ext u
  exact Ultrafilter.compl_mem_iff_notMem.symm

variable [TopologicalSpace X]

-- Requiring all dense opens makes the complement of an open trace an open trace.
def genericSet (X : Type*) [TopologicalSpace X] : Set (Ultrafilter X) :=
  {u | ∀ D : Opens X, Dense (D : Set X) → (D : Set X) ∈ u}

theorem generic_closed : IsClosed (genericSet X) := by
  have h : genericSet X = ⋂ (D : Opens X) (_ : Dense (D : Set X)),
      {u : Ultrafilter X | (D : Set X) ∈ u} := by
    ext u
    simp only [genericSet, mem_ofPred_eq, mem_iInter]
  rw [h]
  exact isClosed_iInter fun D => isClosed_iInter fun _ => ultrafilter_mem_closed (D : Set X)

theorem exists_generic_mem {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ u ∈ genericSet X, U ∈ u := by
  let G := insert U {D : Set X | IsOpen D ∧ Dense D}
  have hfinite (t : Set (Set X)) (ht : t.Finite) :
      t ⊆ G → ∃ D : Set X, IsOpen D ∧ Dense D ∧ U ∩ D ⊆ ⋂₀ t := by
    induction t, ht using Set.Finite.induction_on with
    | empty =>
      exact fun _ => ⟨univ, isOpen_univ, dense_univ, by simp⟩
    | @insert V t _ _ ih =>
      intro hg
      obtain ⟨D, hDo, hDd, hsub⟩ := ih (subset_insert V t |>.trans hg)
      rcases (mem_insert_iff.mp (hg (mem_insert V t))) with h | h
      · refine ⟨D, hDo, hDd, ?_⟩
        rw [sInter_insert, h]
        exact fun x hx => ⟨hx.1, hsub hx⟩
      · refine ⟨D ∩ V, hDo.inter h.1, hDd.inter_of_isOpen_left h.2 hDo, ?_⟩
        rw [sInter_insert]
        exact fun x hx => ⟨hx.2.2, hsub ⟨hx.1, hx.2.1⟩⟩
  have : (Filter.generate G).NeBot := Filter.generate_neBot_iff.mpr fun t hgt ht => by
    obtain ⟨D, _, hD, hsub⟩ := hfinite t ht hgt
    exact (hD.inter_open_nonempty U hU hne).mono hsub
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (Filter.generate G)
  refine ⟨u, ?_, hu (Filter.mem_generate_of_mem (mem_insert _ _))⟩
  intro D hD
  exact hu (Filter.mem_generate_of_mem (mem_insert_of_mem _ ⟨D.isOpen, hD⟩))

noncomputable def trace (u : Ultrafilter X) (U : Opens X) : Bool :=
  open Classical in decide ((U : Set X) ∈ u)

theorem trace_true (u : Ultrafilter X) (U : Opens X) :
    trace u U = true ↔ (U : Set X) ∈ u := by
  classical
  simp [trace]

theorem trace_continuous : Continuous (trace : Ultrafilter X → Opens X → Bool) := by
  apply continuous_pi
  intro U
  apply continuous_discrete_rng.mpr
  intro b
  cases b
  · convert ultrafilter_mem_open (↑U : Set X)ᶜ using 1
    ext u
    change trace u U = false ↔ (↑U : Set X)ᶜ ∈ u
    rw [Ultrafilter.compl_mem_iff_notMem, ← trace_true]
    cases trace u U <;> simp
  · convert ultrafilter_mem_open (↑U : Set X) using 1
    ext u
    exact trace_true u U

abbrev TraceSpace (X : Type*) [TopologicalSpace X] :=
  ↥((trace : Ultrafilter X → Opens X → Bool) '' genericSet X)

instance : CompactSpace (TraceSpace X) :=
  isCompact_iff_compactSpace.mp (generic_closed.isCompact.image trace_continuous)

def basic (U : Opens X) : Set (TraceSpace X) :=
  {x | x.val U = true}

theorem basic_open (U : Opens X) : IsOpen (basic U) := by
  change IsOpen ((fun x : TraceSpace X => x.val U) ⁻¹' ({true} : Set Bool))
  exact (isOpen_discrete _).preimage ((continuous_apply U).comp continuous_subtype_val)

theorem basic_closed (U : Opens X) : IsClosed (basic U) :=
  isClosed_singleton.preimage ((continuous_apply U).comp continuous_subtype_val)

theorem basic_nonempty (U : Opens X) : (basic U).Nonempty ↔ (U : Set X).Nonempty := by
  constructor
  · rintro ⟨⟨_, u, _, rfl⟩, hx⟩
    exact Filter.nonempty_of_mem ((trace_true u U).mp hx : (U : Set X) ∈ (u : Filter X))
  · intro hU
    obtain ⟨u, hu, hmem⟩ := exists_generic_mem U.isOpen hU
    exact ⟨⟨trace u, u, hu, rfl⟩, (trace_true u U).mpr hmem⟩

theorem basic_mono {U V : Opens X} (h : (U : Set X) ⊆ V) : basic U ⊆ basic V := by
  rintro ⟨_, u, _, rfl⟩ hx
  apply (trace_true u V).mpr
  exact Filter.mem_of_superset ((trace_true u U).mp hx : (U : Set X) ∈ (u : Filter X)) h

theorem basic_top : basic (⊤ : Opens X) = univ := by
  apply eq_univ_of_forall
  rintro ⟨_, u, _, rfl⟩
  exact (trace_true u ⊤).mpr Filter.univ_mem

theorem basic_inf (U V : Opens X) : basic (U ⊓ V) = basic U ∩ basic V := by
  ext ⟨_, u, _, rfl⟩
  change trace u (U ⊓ V) = true ↔ trace u U = true ∧ trace u V = true
  rw [trace_true, trace_true, trace_true]
  change (↑U ∩ ↑V : Set X) ∈ (u : Filter X) ↔ _
  exact Filter.inter_mem_iff

def exterior (U : Opens X) : Opens X :=
  ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩

theorem basic_exterior (U : Opens X) : basic (exterior U) = (basic U)ᶜ := by
  ext ⟨_, u, hgen, rfl⟩
  change trace u (exterior U) = true ↔ ¬ trace u U = true
  rw [trace_true, trace_true]
  have hd : Dense ((U : Set X) ∪ exterior U) := by
    intro x
    by_cases hx : x ∈ closure (U : Set X)
    · exact closure_mono subset_union_left hx
    · exact subset_closure (Or.inr hx)
  have hmem : (U : Set X) ∪ exterior U ∈ u :=
    hgen ⟨_, U.isOpen.union (exterior U).isOpen⟩ hd
  constructor
  · intro he hu
    have hne := Filter.nonempty_of_mem (Filter.inter_mem hu he :
      (U : Set X) ∩ exterior U ∈ (u : Filter X))
    obtain ⟨x, hxU, hxE⟩ := hne
    exact hxE (subset_closure hxU)
  · intro hu
    exact (Ultrafilter.union_mem_iff.mp hmem).resolve_left hu

theorem basic_finset_inter {ι : Type*} (I : Finset ι) (g : ι → Opens X) :
    ∃ U : Opens X, ∀ y : TraceSpace X, y ∈ basic U ↔ ∀ i ∈ I, y ∈ basic (g i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨⊤, by simp [basic_top]⟩
  | insert i I _ ih =>
    obtain ⟨U, hU⟩ := ih
    exact ⟨g i ⊓ U, by simp [basic_inf, hU]⟩

theorem exists_basic {O : Set (TraceSpace X)} (hO : IsOpen O) {x : TraceSpace X} (hx : x ∈ O) :
    ∃ U : Opens X, x ∈ basic U ∧ basic U ⊆ O := by
  classical
  obtain ⟨W, hW, hWO⟩ := isOpen_induced_iff.mp hO
  have hxW : x.val ∈ W := by
    change x ∈ Subtype.val ⁻¹' W
    rwa [hWO]
  obtain ⟨I, v, hv, hsub⟩ := isOpen_pi_iff.mp hW _ hxW
  let g (V : Opens X) := if x.val V = true then V else exterior V
  have hg (V : Opens X) (y : TraceSpace X) :
      y ∈ basic (g V) ↔ y.val V = x.val V := by
    cases h : x.val V
    · rw [show g V = exterior V by simp [g, h], basic_exterior]
      change (¬ y.val V = true) ↔ y.val V = false
      cases y.val V <;> simp
    · simp [g, h, basic]
  obtain ⟨U, hU⟩ := basic_finset_inter I g
  refine ⟨U, (hU x).mpr (fun i _ => (hg i x).mpr rfl), ?_⟩
  intro y hy
  rw [← hWO]
  apply hsub
  intro i hi
  rw [(hg i y).mp ((hU y).mp hy i hi)]
  exact (hv i hi).2

-- The closure of a union of basic clopens is the trace of the union of their opens.
instance : ExtremallyDisconnected (TraceSpace X) where
  open_closure O hO := by
    let W : Opens X := ⟨⋃ U : {U : Opens X // basic U ⊆ O}, (U.val : Set X),
      isOpen_iUnion fun U => U.val.isOpen⟩
    have incl (U : Opens X) (hU : basic U ⊆ O) : (U : Set X) ⊆ W :=
      subset_iUnion (fun V : {V : Opens X // basic V ⊆ O} => (V.val : Set X)) ⟨U, hU⟩
    have ho : O ⊆ basic W := by
      intro x hx
      obtain ⟨U, hxU, hU⟩ := exists_basic hO hx
      exact basic_mono (incl U hU) hxU
    have heq : closure O = basic W := by
      refine (closure_minimal ho (basic_closed W)).antisymm ?_
      intro x hx
      apply mem_closure_iff.mpr
      intro V hV hxV
      obtain ⟨D, hxD, hD⟩ := exists_basic hV hxV
      have hex : (basic (D ⊓ W)).Nonempty := ⟨x, by rw [basic_inf]; exact ⟨hxD, hx⟩⟩
      obtain ⟨a, haD, haW⟩ := (basic_nonempty _).mp hex
      obtain ⟨⟨U, hU⟩, haU⟩ := mem_iUnion.mp haW
      obtain ⟨y, hy⟩ := (basic_nonempty (D ⊓ U)).mpr ⟨a, haD, haU⟩
      rw [basic_inf] at hy
      exact ⟨y, hD hy.1, hU hy.2⟩
    rw [heq]
    exact basic_open W

end Traces

abbrev Counterexample := TraceSpace WideCube

def Cylinder.lift (p : Cylinder) : Set Counterexample :=
  basic ⟨p.carrier, p.isOpen⟩

theorem Cylinder.lift_open (p : Cylinder) : IsOpen p.lift :=
  basic_open _

theorem Cylinder.lift_nonempty (p : Cylinder) : p.lift.Nonempty :=
  (basic_nonempty _).mpr p.nonempty

theorem Cylinder.lift_mono {p q : Cylinder} (h : p.carrier ⊆ q.carrier) :
    p.lift ⊆ q.lift :=
  basic_mono h

theorem no_isolated (t : Counterexample) : ¬ IsOpen ({t} : Set Counterexample) := by
  intro ht
  obtain ⟨D, hD, hsub⟩ := exists_basic ht (mem_singleton t)
  obtain ⟨p, hp⟩ := cylinder_refine D.isOpen ((basic_nonempty _).mp ⟨t, hD⟩)
  obtain ⟨U, V, hUo, hVo, hUn, hVn, hU, hV, hdisj⟩ := cylinder_split p.countable_support p.center
  let U' : Opens WideCube := ⟨U, hUo⟩
  let V' : Opens WideCube := ⟨V, hVo⟩
  obtain ⟨u, hu⟩ := (basic_nonempty U').mpr hUn
  obtain ⟨v, hv⟩ := (basic_nonempty V').mpr hVn
  have hut : u = t := mem_singleton_iff.mp (hsub (basic_mono (hU.trans hp) hu))
  have hvt : v = t := mem_singleton_iff.mp (hsub (basic_mono (hV.trans hp) hv))
  have hb : (basic (U' ⊓ V')).Nonempty := by
    rw [basic_inf]
    exact ⟨t, hut ▸ hu, hvt ▸ hv⟩
  obtain ⟨a, haU, haV⟩ := (basic_nonempty _).mp hb
  exact (Set.disjoint_left.mp hdisj) haU haV

theorem refine_constant (p : Cylinder) {g : Counterexample → Bool} (hg : Continuous g) :
    ∃ q : Cylinder, q.carrier ⊆ p.carrier ∧ ∃ b : Bool, ∀ y ∈ q.lift, g y = b := by
  obtain ⟨x, hx⟩ := p.lift_nonempty
  let O := p.lift ∩ g ⁻¹' ({g x} : Set Bool)
  have ho : IsOpen O := p.lift_open.inter ((isOpen_discrete _).preimage hg)
  have hxo : x ∈ O := ⟨hx, mem_singleton _⟩
  obtain ⟨D, hD, hsub⟩ := exists_basic ho hxo
  have hin : (basic (D ⊓ ⟨p.carrier, p.isOpen⟩)).Nonempty := by
    rw [basic_inf]
    exact ⟨x, hD, hx⟩
  have hne : ((D : Set WideCube) ∩ p.carrier).Nonempty := (basic_nonempty _).mp hin
  obtain ⟨q, hq⟩ := cylinder_refine (D.isOpen.inter p.isOpen) hne
  refine ⟨q, hq.trans inter_subset_right, g x, fun y hy => ?_⟩
  exact (hsub (basic_mono (hq.trans inter_subset_left) hy)).2

-- Successively fix one coordinate, then use a lower bound for the countable chain.
theorem simultaneous_constants {g : ℕ → Counterexample → Bool} (hg : ∀ n, Continuous (g n)) :
    ∃ q : Cylinder, ∀ n, ∃ b : Bool, ∀ y ∈ q.lift, g n y = b := by
  classical
  choose refineCylinder hrefine b hb using fun n (p : Cylinder) => refine_constant p (hg n)
  let p : ℕ → Cylinder := fun n =>
    Nat.rec ⟨∅, countable_empty, fun _ => false⟩ (fun k c => refineCylinder k c) n
  have hp (n : ℕ) : p (n + 1) = refineCylinder n (p n) := rfl
  have hant : Antitone fun n => (p n).carrier :=
    antitone_nat_of_succ_le fun n => by
      rw [hp]
      exact hrefine n (p n)
  obtain ⟨q, hq⟩ := cylinder_lower_bound p hant
  refine ⟨q, fun n => ⟨b n (p n), fun y hy => hb n (p n) y ?_⟩⟩
  have hmem := Cylinder.lift_mono (hq (n + 1)) hy
  rwa [hp] at hmem

theorem fixed_coordinates_no_interior {α : Type} (e : ℕ ↪ α) (b : ℕ → Bool)
    {O : Set (α → Bool)} (hO : IsOpen O) (hne : O.Nonempty) :
    ¬ ∀ z ∈ O, ∀ n, z (e n) = b n := by
  classical
  intro hfixed
  obtain ⟨z, hz⟩ := hne
  obtain ⟨I, v, hv, hsub⟩ := isOpen_pi_iff.mp hO z hz
  have hex : ∃ n, e n ∉ I := by
    by_contra! hall
    exact (Set.infinite_range_of_injective e.injective)
      (I.finite_toSet.subset (Set.range_subset_iff.mpr hall))
  obtain ⟨n, hn⟩ := hex
  let w : α → Bool := Function.update z (e n) (!z (e n))
  have hw : w ∈ O := hsub (fun i hi => by
    have hne' : i ≠ e n := by
      intro he
      subst i
      exact hn hi
    rw [show w i = z i from Function.update_of_ne hne' _ _]
    exact (hv i hi).2)
  apply Bool.not_ne_self (z (e n))
  have he := (hfixed w hw n).trans (hfixed z hz n).symm
  rwa [show w (e n) = !z (e n) from Function.update_self _ _ _] at he

universe v

def liftHomeomorph : Counterexample ≃ₜ ULift.{v} Counterexample :=
  Homeomorph.ulift.symm

instance : ExtremallyDisconnected (ULift.{v} Counterexample) where
  open_closure U hU := by
    have h := ExtremallyDisconnected.open_closure (liftHomeomorph ⁻¹' U)
      (liftHomeomorph.isOpen_preimage.mpr hU)
    rw [← liftHomeomorph.preimage_closure] at h
    exact liftHomeomorph.isOpen_preimage.mp h

theorem lifted_no_isolated (t : ULift.{v} Counterexample) :
    ¬ IsOpen ({t} : Set (ULift.{v} Counterexample)) := by
  intro ht
  apply no_isolated t.down
  have h := liftHomeomorph.isOpen_preimage.mpr ht
  have he : liftHomeomorph ⁻¹' {t} = {t.down} := by
    ext x
    change ULift.up x = t ↔ x = t.down
    exact ⟨congrArg ULift.down, fun hx => ULift.down_injective hx⟩
  rwa [he] at h

end QuasiOpenCounterexample

open QuasiOpenCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401883.main) := by
  intro h
  obtain ⟨α, hα, f, hcont, hopen⟩ := h (ULift Counterexample) lifted_no_isolated
  let e := @Infinite.natEmbedding α hα
  obtain ⟨p, hp⟩ := simultaneous_constants
    (g := fun n x => f (liftHomeomorph x) (e n)) fun n =>
      (continuous_apply (e n)).comp (hcont.comp liftHomeomorph.continuous)
  choose b hb using hp
  have hne := hopen (liftHomeomorph '' p.lift)
    (liftHomeomorph.isOpen_image.mpr p.lift_open) (p.lift_nonempty.image liftHomeomorph)
  apply fixed_coordinates_no_interior e b isOpen_interior hne
  intro z hz n
  obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := interior_subset hz
  exact hb n x hx
