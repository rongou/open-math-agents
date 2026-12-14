import OMAStatements.S_mo_320147

open Set Filter Topology

namespace OMA.Counter320147

universe u

abbrev Q := ULift.{u} (Multiplicative ℝ)
abbrev D := WithDiscreteTopology Q.{u}
abbrev de : D.{u} ≃ Q.{u} :=
  ⟨WithTopology.ofTopology, WithTopology.toTopology _,
    WithTopology.toTopology_ofTopology _, WithTopology.ofTopology_toTopology _⟩
instance : Group D.{u} := de.group
instance : IsTopologicalGroup D.{u} where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology
lemma de_mul (a b : D.{u}) : de (a * b) = de a * de b := de.apply_symm_apply _
lemma de_one : de (1 : D.{u}) = 1 := de.apply_symm_apply _
lemma de_inv (a : D.{u}) : de a⁻¹ = (de a)⁻¹ := de.apply_symm_apply _
abbrev K := ℕ → D.{u}

def cyl (I : Set ℕ) (x : K.{u}) : Set K.{u} := I.pi fun i => {x i}

lemma cyl_open {I : Set ℕ} (hI : I.Finite) (x : K.{u}) : IsOpen (cyl I x) :=
  isOpen_set_pi hI fun _ _ => isOpen_discrete _

lemma cyl_exists {U : Set K.{u}} (x : K.{u}) (hU : IsOpen U) (hx : x ∈ U) :
    ∃ I : Set ℕ, I.Finite ∧ cyl I x ⊆ U := by
  have h := hU.mem_nhds hx
  rw [nhds_pi, Filter.mem_pi] at h
  obtain ⟨I, hI, t, ht, htU⟩ := h
  refine ⟨I, hI, fun y hy => htU (fun i hi => ?_)⟩
  have he : y i = x i := hy i hi
  rw [he]
  exact mem_of_mem_nhds (ht i)

lemma off_fin {I : Set ℕ} (hI : I.Finite) : ∀ᶠ i in (↑(hyperfilter ℕ) : Filter ℕ), i ∉ I :=
  hI.compl_mem_hyperfilter

def zeroSet : Set K.{u} := {x | ∀ᶠ i in (↑(hyperfilter ℕ) : Filter ℕ), x i = 1}

lemma zero_dense : Dense zeroSet.{u} := by
  classical
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨I, hI, hxI⟩ := cyl_exists x hU hx
  let y : K.{u} := fun i => if i ∈ I then x i else 1
  have hy : y ∈ cyl I x := fun i hi => if_pos hi
  have hz : y ∈ zeroSet := (off_fin hI).mono fun i hi => if_neg hi
  exact ⟨y, hxI hy, hz⟩

def selector (b : Bool) (I : Set ℕ) [DecidablePred (· ∈ I)] (x : K.{u}) (i : ℕ) (p : D.{u} × Bool) : D.{u} :=
  if i ∈ I then x i else if p.2 = b then p.1 else 1

lemma selector_quotient (b : Bool) {I : Set ℕ} [DecidablePred (· ∈ I)] (hI : I.Finite) (x : K.{u}) :
    IsOpenQuotientMap (fun p : ℕ → D.{u} × Bool =>
      (⟨fun i => selector b I x i (p i), fun i hi => if_pos hi⟩ : cyl I x)) := by
  let f := fun p : ℕ → D.{u} × Bool =>
      (⟨fun i => selector b I x i (p i), fun i hi => if_pos hi⟩ : cyl I x)
  have hoff : ∀ᶠ i in (cofinite : Filter ℕ), i ∉ I := hI.compl_mem_cofinite
  have ho : IsOpenMap (Pi.map (selector b I x)) := IsOpenMap.piMap
    (fun _ V _ => isOpen_discrete _) (hoff.mono fun i hi y =>
      ⟨(y, b), by simp [selector, hi]⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro y
    refine ⟨fun i => (y.val i, b), Subtype.ext (funext fun i => ?_)⟩
    change selector b I x i (y.val i, b) = y.val i
    by_cases hi : i ∈ I
    · rw [selector, if_pos hi]
      exact (y.property i hi).symm
    · simp [selector, hi]
  · exact (continuous_pi fun i => (continuous_of_discreteTopology : Continuous (selector b I x i)).comp
      (continuous_apply i)).subtype_mk _
  · intro U hU
    change IsOpen (f '' U)
    have hEq : f '' U = Subtype.val ⁻¹' (Pi.map (selector b I x) '' U) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, rfl⟩
      · rintro ⟨p, hp, he⟩
        exact ⟨p, hp, Subtype.ext he⟩
    rw [hEq]
    exact (ho U hU).preimage continuous_subtype_val

lemma zero_baire : BaireSpace zeroSet.{u} := by
  classical
  constructor
  intro V hVo hVd
  have hopen : ∀ n, ∃ W : Set K.{u}, IsOpen W ∧ Subtype.val ⁻¹' W = V n :=
    fun n => isOpen_induced_iff.mp (hVo n)
  choose W hWo hWV using hopen
  have hWd (n : ℕ) : Dense (W n) := by
    rw [dense_iff_inter_open]
    intro U hU hne
    obtain ⟨x, hxU, hxS⟩ := (dense_iff_inter_open.mp zero_dense) U hU hne
    obtain ⟨y, hyU, hyV⟩ := (dense_iff_inter_open.mp (hVd n)) (Subtype.val ⁻¹' U)
      (hU.preimage continuous_subtype_val) ⟨⟨x, hxS⟩, hxU⟩
    exact ⟨y.val, hyU, by rw [← hWV n] at hyV; exact hyV⟩
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨U', hU'o, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨x, hx⟩ := hne
  obtain ⟨I, hI, hIU⟩ := cyl_exists x.val hU'o hx
  let f := fun (b : Bool) (p : ℕ → D.{u} × Bool) =>
      (⟨fun i => selector b I x.val i (p i), fun i hi => if_pos hi⟩ : cyl I x.val)
  let A := fun (j : Bool × ℕ) => f j.1 ⁻¹' (Subtype.val ⁻¹' W j.2)
  have hf (b : Bool) : IsOpenQuotientMap (f b) := selector_quotient b hI x.val
  have hAo (j : Bool × ℕ) : IsOpen (A j) :=
    (hWo j.2).preimage (continuous_subtype_val.comp (hf j.1).continuous)
  have hAd (j : Bool × ℕ) : Dense (A j) :=
    ((hWd j.2).preimage (cyl_open hI x.val).isOpenEmbedding_subtypeVal.isOpenMap).preimage (hf j.1).isOpenMap
  obtain ⟨p, hp⟩ := (dense_iInter_of_isOpen hAo hAd).nonempty
  have hex : ∃ b : Bool, (f b p).val ∈ zeroSet := by
    have he := (hyperfilter ℕ).eventually_or.mp (show
        ∀ᶠ i in (↑(hyperfilter ℕ) : Filter ℕ), (f false p).val i = 1 ∨ (f true p).val i = 1 from by
      filter_upwards [off_fin hI] with i hi
      change selector false I x.val i (p i) = 1 ∨ selector true I x.val i (p i) = 1
      cases h : (p i).2 <;> simp [selector, hi, h])
    exact he.elim (fun hf' => ⟨false, hf'⟩) (fun ht' => ⟨true, ht'⟩)
  obtain ⟨b, hb⟩ := hex
  refine ⟨⟨(f b p).val, hb⟩, hIU (f b p).property, mem_iInter.mpr fun n => ?_⟩
  rw [← hWV n]
  exact mem_iInter.mp hp (b, n)

def gp : Subgroup (K.{u} × Q.{u}) where
  carrier := {p | ∀ᶠ i in (↑(hyperfilter ℕ) : Filter ℕ), de (p.1 i) = p.2}
  one_mem' := Eventually.of_forall fun _ => de_one
  mul_mem' {p q} hp hq := by
    change (∀ᶠ i in (↑(hyperfilter ℕ) : Filter ℕ), de (p.1 i) = p.2) at hp
    change (∀ᶠ i in (↑(hyperfilter ℕ) : Filter ℕ), de (q.1 i) = q.2) at hq
    filter_upwards [hp, hq] with i hi hj
    change de (p.1 i * q.1 i) = p.2 * q.2
    rw [de_mul, hi, hj]
  inv_mem' {p} hp := by
    change (∀ᶠ i in (↑(hyperfilter ℕ) : Filter ℕ), de (p.1 i) = p.2) at hp
    filter_upwards [hp] with i hi
    change de (p.1 i)⁻¹ = p.2⁻¹
    rw [de_inv, hi]

def qmap : gp.{u} →* Q.{u} where
  toFun p := p.val.2
  map_one' := rfl
  map_mul' _ _ := rfl

lemma q_cont : Continuous qmap.{u} := continuous_snd.comp continuous_subtype_val

def patch (x : K.{u}) (q : Q.{u}) (I : Set ℕ) [DecidablePred (· ∈ I)] : K.{u} :=
  fun i => if i ∈ I then x i else de.symm q

lemma patch_cyl (x : K.{u}) (q : Q.{u}) (I : Set ℕ) [DecidablePred (· ∈ I)] : patch x q I ∈ cyl I x :=
  fun _ hi => if_pos hi

lemma patch_mem (x : K.{u}) (q : Q.{u}) {I : Set ℕ} (hI : I.Finite) [DecidablePred (· ∈ I)] :
    (patch x q I, q) ∈ gp := by
  filter_upwards [off_fin hI] with i hi
  simp [patch, hi]

def q_section (q : Q.{u}) : gp.{u} :=
  ⟨(fun _ => de.symm q, q), Eventually.of_forall fun _ => de.apply_symm_apply q⟩

lemma q_open : IsOpenMap qmap.{u} := by
  classical
  intro U hU
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hU
  have him : qmap '' (Subtype.val ⁻¹' W) = Prod.snd '' W := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.val, hp, rfl⟩
    · rintro ⟨⟨x, q⟩, hxq, rfl⟩
      obtain ⟨A, B, hA, _, hxA, hqB, hAB⟩ := isOpen_prod_iff.mp hW x q hxq
      obtain ⟨I, hI, hIA⟩ := cyl_exists x hA hxA
      exact ⟨⟨_, patch_mem x q hI⟩, hAB ⟨hIA (patch_cyl x q I), hqB⟩, rfl⟩
  rw [him]
  exact isOpenMap_snd W hW

lemma ker_closed : IsClosed (qmap.{u}.ker : Set gp.{u}) := isClosed_singleton.preimage q_cont

lemma ker_to_zero (p : qmap.{u}.ker) : p.val.val.1 ∈ zeroSet := by
  have h : p.val.val.2 = 1 := p.property
  have hmem : ∀ᶠ i in (↑(hyperfilter ℕ) : Filter ℕ), de (p.val.val.1 i) = p.val.val.2 := p.val.property
  filter_upwards [hmem] with i hi
  exact de.injective (hi.trans (h.trans de_one.symm))

def zker (x : zeroSet.{u}) : qmap.{u}.ker := by
  have hx : ∀ᶠ i in (↑(hyperfilter ℕ) : Filter ℕ), x.val i = 1 := x.property
  exact ⟨⟨(x.val, 1), hx.mono fun i hi => (congrArg de hi).trans de_one⟩, rfl⟩

def zhomeo : zeroSet.{u} ≃ₜ qmap.{u}.ker where
  toFun := zker
  invFun p := ⟨p.val.val.1, ker_to_zero p⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext (Subtype.ext (Prod.ext rfl (show 1 = p.val.val.2 from (show p.val.val.2 = 1 from p.property).symm)))
  continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _ |>.subtype_mk _
  continuous_invFun := (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

lemma ker_baire : BaireSpace qmap.{u}.ker := by
  let := zero_baire.{u}
  exact zhomeo.baireSpace

def q_homeo : (gp.{u} ⧸ qmap.{u}.ker) ≃ₜ Q.{u} := by
  let e := (QuotientGroup.quotientKerEquivOfRightInverse qmap.{u} q_section (fun _ => rfl)).toEquiv
  have he : e ∘ (QuotientGroup.mk : gp.{u} → gp.{u} ⧸ qmap.{u}.ker) = qmap := by
    funext p
    exact QuotientGroup.kerLift_mk qmap p
  have hm := QuotientGroup.isOpenQuotientMap_mk (N := qmap.{u}.ker)
  exact e.toHomeomorphOfContinuousOpen (hm.continuous_comp_iff.mp (he ▸ q_cont))
    (hm.isOpenMap_iff.mpr (he ▸ q_open))

lemma q_nonisolated (q : Q.{u}) : ¬ IsOpen ({q} : Set Q.{u}) := by
  intro h
  have ho := ULift.isOpen_iff.mp h
  have he : ULift.up ⁻¹' ({q} : Set Q.{u}) = ({q.down} : Set (Multiplicative ℝ)) := by
    ext r
    change ULift.up r = q ↔ r = q.down
    cases q
    simp
  rw [he] at ho
  change IsOpen ({Multiplicative.toAdd q.down} : Set ℝ) at ho
  exact not_isOpen_singleton _ ho

def avoid (n : ℕ) : Set gp.{u} := {p | de (p.val.1 n) ≠ p.val.2}

lemma avoid_open (n : ℕ) : IsOpen (avoid.{u} n) := by
  exact (isClosed_eq (((continuous_of_discreteTopology : Continuous (de : D.{u} → Q.{u})).comp
    ((continuous_apply n).comp continuous_fst)).comp continuous_subtype_val) q_cont).isOpen_compl

lemma avoid_dense (n : ℕ) : Dense (avoid.{u} n) := by
  classical
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨p, hp⟩ := hne
  obtain ⟨A, B, hA, hB, hpA, hpB, hAB⟩ := isOpen_prod_iff.mp hW p.val.1 p.val.2 hp
  obtain ⟨I, hI, hIA⟩ := cyl_exists p.val.1 hA hpA
  have hd : Dense ({de (p.val.1 n)} : Set Q.{u})ᶜ := dense_compl_singleton_iff_not_open.mpr (q_nonisolated _)
  obtain ⟨q, hq, hq'⟩ := (dense_iff_inter_open.mp hd) B hB ⟨_, hpB⟩
  let J := insert n I
  have hJ : J.Finite := hI.insert n
  refine ⟨⟨(patch p.val.1 q J, q), patch_mem p.val.1 q hJ⟩, hAB ⟨hIA ?_, hq⟩, ?_⟩
  · exact fun i hi => patch_cyl p.val.1 q J i (mem_insert_of_mem _ hi)
  · change de (patch p.val.1 q J n) ≠ q
    rw [show patch p.val.1 q J n = p.val.1 n from patch_cyl p.val.1 q J n (mem_insert _ _)]
    exact Ne.symm hq'

lemma gp_not_baire : ¬ BaireSpace gp.{u} := by
  intro h
  obtain ⟨p, hp⟩ := (dense_iInter_of_isOpen avoid_open.{u} avoid_dense.{u}).nonempty
  have hmem : ∀ᶠ n in (↑(hyperfilter ℕ) : Filter ℕ), de (p.val.1 n) = p.val.2 := p.property
  obtain ⟨n, hn⟩ := hmem.exists
  exact (mem_iInter.mp hp n) hn

lemma q_baire : BaireSpace (gp.{u} ⧸ qmap.{u}.ker) := by
  let := (Homeomorph.ulift : Q.{u} ≃ₜ Multiplicative ℝ).symm.baireSpace
  exact q_homeo.symm.baireSpace

lemma q_ccc : OMA.S_mo_320147.CountablyCellular (gp.{u} ⧸ qmap.{u}.ker) := by
  let := (q_homeo.trans (Homeomorph.ulift : Q.{u} ≃ₜ Multiplicative ℝ)).secondCountableTopology
  intro F hF hd
  exact Set.PairwiseDisjoint.countable_of_isOpen (s := id) hd
    (fun U hU => (hF U hU).1) (fun U hU => (hF U hU).2)

end OMA.Counter320147

open OMA.Counter320147 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320147.main) := by
  intro h
  exact gp_not_baire (h (↥gp) qmap.ker ker_closed ker_baire q_baire (Or.inr q_ccc))