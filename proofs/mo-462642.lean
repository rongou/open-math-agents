import OMAStatements.S_mo_462642

/-!
The compact ambient group is a product of dihedral groups, with an abelian normal
subgroup of rotations. A probability measure obtained from a club of countable
families of rotations is left invariant. Its extra coordinates record equalities
between rotation coordinates, and a right rotation can break those equalities.
-/

namespace OMA.P_mo_462642

open Set Filter Function MeasureTheory Topology TopologicalSpace
open scoped ENNReal

noncomputable section

private abbrev CountableSets (E : Type) := {s : Set E // s.Countable}

private def unionSeq {E : Type} (s : ℕ → CountableSets E) : CountableSets E :=
  ⟨⋃ n, (s n).1, countable_iUnion fun n => (s n).2⟩

private def SeqClosed {E : Type} (C : Set (CountableSets E)) : Prop :=
  ∀ s : ℕ → CountableSets E, Monotone s → (∀ n, s n ∈ C) → unionSeq s ∈ C

private def Cofinal {E : Type} (C : Set (CountableSets E)) : Prop :=
  ∀ s, ∃ t ∈ C, s ≤ t

/-- A property holds on a club if it holds on a cofinal family closed under
increasing countable unions. -/
private def OnClub {E : Type} (P : CountableSets E → Prop) : Prop :=
  ∃ C : Set (CountableSets E), SeqClosed C ∧ Cofinal C ∧ ∀ s ∈ C, P s

private theorem OnClub.mono {E : Type} {P Q : CountableSets E → Prop}
    (h : OnClub P) (hPQ : ∀ s, P s → Q s) : OnClub Q := by
  obtain ⟨C, hC, hco, h⟩ := h
  exact ⟨C, hC, hco, fun s hs => hPQ s (h s hs)⟩

private theorem onClub_tail {E : Type} (a : CountableSets E) :
    OnClub (fun s => a ≤ s) := by
  refine ⟨{s | a ≤ s}, ?_, ?_, fun _ h => h⟩
  · intro s _ hs
    exact (hs 0 : a ≤ s 0).trans (subset_iUnion (fun n => (s n).1) 0)
  · intro s
    exact ⟨⟨a.1 ∪ s.1, a.2.union s.2⟩, subset_union_left, subset_union_right⟩

private theorem onClub_forall {E J : Type} [Countable J]
    {P : J → CountableSets E → Prop} (h : ∀ j, OnClub (P j)) :
    OnClub (fun s => ∀ j, P j s) := by
  classical
  choose C hC hco hP using h
  refine ⟨⋂ j, C j, ?_, ?_, fun s hs j => hP j s (mem_iInter.mp hs j)⟩
  · intro s hs hsc
    exact mem_iInter.mpr fun j => hC j s hs fun n => mem_iInter.mp (hsc n) j
  · intro a
    choose next hnext hle using hco
    let s : ℕ → CountableSets E := Nat.rec a fun _ t =>
      ⟨t.1 ∪ ⋃ j, (next j t).1, t.2.union (countable_iUnion fun j => (next j t).2)⟩
    have step' (j : J) (n : ℕ) : next j (s n) ≤ s (n + 1) :=
      (subset_iUnion (fun j => (next j (s n)).1) j).trans subset_union_right
    refine ⟨unionSeq s, mem_iInter.mpr fun j => ?_, subset_iUnion (fun n => (s n).1) 0⟩
    have he : unionSeq s = unionSeq (fun n => next j (s n)) := by
      apply Subtype.ext
      apply Subset.antisymm
      · exact iUnion_mono (fun n => hle j (s n))
      · exact iUnion_subset fun n => (step' j n).trans (subset_iUnion (fun n => (s n).1) (n + 1))
    rw [he]
    exact hC j _ (monotone_nat_of_le_succ fun n => (step' j n).trans (hle j _))
      (fun n => hnext j (s n))

private theorem OnClub.and {E : Type} {P Q : CountableSets E → Prop}
    (hP : OnClub P) (hQ : OnClub Q) : OnClub (fun s => P s ∧ Q s) := by
  have h (b : Bool) : OnClub (fun s => if b then P s else Q s) := by
    cases b
    · exact hQ
    · exact hP
  exact (onClub_forall h).mono fun s hs => ⟨hs true, hs false⟩

private theorem OnClub.exists_mem {E : Type} {P : CountableSets E → Prop}
    (h : OnClub P) : ∃ s, P s := by
  obtain ⟨C, -, hco, hp⟩ := h
  obtain ⟨s, hs, -⟩ := hco ⟨∅, countable_empty⟩
  exact ⟨s, hp s hs⟩

private theorem onClub_decide {E : Type} {C : Set (CountableSets E)} (hC : SeqClosed C) :
    OnClub (fun s => s ∈ C) ∨ OnClub (fun s => s ∉ C) := by
  classical
  by_cases h : Cofinal C
  · exact Or.inl ⟨C, hC, h, fun _ hs => hs⟩
  · unfold Cofinal at h
    push Not at h
    obtain ⟨s, hs⟩ := h
    exact Or.inr ((onClub_tail s).mono fun t ht htc => hs t htc ht)

private theorem onClub_const_of_thresholds {E : Type} (f : CountableSets E → ℝ≥0∞)
    (h : ∀ q : ℚ, SeqClosed {s | (Real.toNNReal q : ℝ≥0∞) ≤ f s}) :
    ∃ c, OnClub (fun s => f s = c) := by
  classical
  have hq (q : ℚ) : ∃ b : Prop, OnClub (fun s => ((Real.toNNReal q : ℝ≥0∞) ≤ f s) ↔ b) := by
    rcases onClub_decide (h q) with h' | h'
    · exact ⟨True, h'.mono fun _ hs => iff_true_intro hs⟩
    · exact ⟨False, h'.mono fun _ hs => iff_false_intro hs⟩
  choose b hb using hq
  have hh := onClub_forall hb
  obtain ⟨s, hs⟩ := hh.exists_mem
  refine ⟨f s, hh.mono fun t ht => le_antisymm ?_ ?_⟩
  · by_contra! hlt
    obtain ⟨q, -, hsq, hqt⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hlt
    exact hsq.not_ge ((hs q).mpr ((ht q).mp hqt.le))
  · by_contra! hlt
    obtain ⟨q, -, htq, hqs⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hlt
    exact htq.not_ge ((ht q).mpr ((hs q).mp hqs.le))

section Limit
variable {E X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
variable (m : CountableSets E → Measure X) [∀ s, IsProbabilityMeasure (m s)]

private def Settles (A : Set X) : Prop :=
  ∃ c, OnClub (fun s => m s A = c)

private theorem settles_measurable
    (hc : ∀ A : Set X, IsClosed A → Settles m A)
    {A : Set X} (hA : MeasurableSet A) : Settles m A := by
  refine MeasurableSpace.induction_on_inter (C := fun A _ => Settles m A)
    ((BorelSpace.measurable_eq (α := X)).trans borel_eq_generateFrom_isClosed)
    isPiSystem_isClosed (hc ∅ isClosed_empty) (fun A hA => hc A hA) ?_ ?_ A hA
  · intro A hA h
    obtain ⟨c, hc⟩ := h
    exact ⟨1 - c, hc.mono fun s hs => by rw [prob_compl_eq_one_sub hA, hs]⟩
  · intro f hd hm ih
    choose c hc using ih
    refine ⟨∑' n, c n, (onClub_forall hc).mono fun s hs => ?_⟩
    rw [measure_iUnion hd hm]
    exact tsum_congr hs

private def clubMeasure
    (hc : ∀ A : Set X, IsClosed A → Settles m A) : Measure X :=
  Measure.ofMeasurable (fun A hA => (settles_measurable m hc hA).choose)
    (by
      obtain ⟨s, hs⟩ := (settles_measurable m hc MeasurableSet.empty).choose_spec.exists_mem
      exact hs.symm.trans measure_empty)
    (by
      intro A hA hd
      obtain ⟨s, hs, hs'⟩ := ((settles_measurable m hc (MeasurableSet.iUnion hA)).choose_spec.and
        (onClub_forall fun n => (settles_measurable m hc (hA n)).choose_spec)).exists_mem
      rw [← hs, measure_iUnion hd hA]
      exact tsum_congr hs')

private theorem clubMeasure_eventually
    (hc : ∀ A : Set X, IsClosed A → Settles m A) {A : Set X} (hA : MeasurableSet A) :
    OnClub (fun s => m s A = clubMeasure m hc A) := by
  rw [clubMeasure, Measure.ofMeasurable_apply A hA]
  exact (settles_measurable m hc hA).choose_spec

end Limit

/- For a countable family of rotation vectors, identify coordinates indistinguishable by
that family. The extra coordinates of the ambient group record these identifications. -/

private abbrev D := DihedralGroup 3
private abbrev I := Set (Set (ℕ × ZMod 3))
private abbrev Rot := I → ZMod 3
private abbrev Sample := (I → D) × (I → D)
private abbrev Ambient := (I → D) × (I × I → D)

open DihedralGroup (r sr)

local instance : TopologicalSpace D := ⊥
local instance : DiscreteTopology D := ⟨rfl⟩
local instance : MeasurableSpace D := borel D
local instance : BorelSpace D := ⟨rfl⟩
local instance : MeasurableSpace Sample := borel Sample
local instance : BorelSpace Sample := ⟨rfl⟩
local instance : MeasurableSpace Ambient := borel Ambient
local instance : BorelSpace Ambient := ⟨rfl⟩

private def Same (s : CountableSets Rot) (i j : I) : Prop :=
  ∀ a ∈ s.1, a i = a j

private def coordSetoid (s : CountableSets Rot) : Setoid I where
  r := Same s
  iseqv := ⟨fun _ _ _ => rfl, fun h a ha => (h a ha).symm,
    fun h₁ h₂ a ha => (h₁ a ha).trans (h₂ a ha)⟩

private def rep (s : CountableSets Rot) (i : I) : I :=
  (Quotient.mk (coordSetoid s) i).out

private theorem rep_same (s : CountableSets Rot) (i : I) : Same s (rep s i) i :=
  @Quotient.exact I (coordSetoid s) _ _ (Quotient.out_eq (Quotient.mk (coordSetoid s) i))

private theorem rep_eq_iff (s : CountableSets Rot) (i j : I) :
    rep s i = rep s j ↔ Same s i j := by
  constructor
  · intro h
    exact fun a ha => (rep_same s i a ha).symm.trans (h ▸ rep_same s j a ha)
  · intro h
    exact congrArg Quotient.out (Quotient.sound (s := coordSetoid s) h)

private theorem exists_same_pair (s : CountableSets Rot) :
    ∃ i j : I, i ≠ j ∧ Same s i j := by
  classical
  let : Countable s.1 := s.2
  obtain ⟨e, he⟩ := exists_injective_nat s.1
  let code (i : I) : Set (ℕ × ZMod 3) := range fun a : s.1 => (e a, a.1 i)
  have hc : ¬ Injective code := cantor_injective code
  unfold Injective at hc
  push Not at hc
  obtain ⟨i, j, hij, hne⟩ := hc
  refine ⟨i, j, hne, fun a ha => ?_⟩
  have hm : (e ⟨a, ha⟩, a i) ∈ code i := ⟨⟨a, ha⟩, rfl⟩
  rw [hij] at hm
  obtain ⟨b, hb⟩ := hm
  have hab : b = ⟨a, ha⟩ := he (congrArg Prod.fst hb)
  simpa [hab] using (congrArg Prod.snd hb).symm

private def rotor : D → ZMod 3
  | r a => a
  | sr a => -a

private def sign (q : D) : D :=
  match q with
  | r _ => 1
  | sr _ => sr 0

private theorem rotor_mul_sign (x q : D) : rotor (r (rotor x) * sign q) = rotor x := by
  cases q <;> simp [rotor, sign]

private theorem rotor_left (a : ZMod 3) (x : D) : rotor (r a * x) = a + rotor x := by
  cases x <;> simp [rotor, sub_eq_add_neg]

private def flag (s : CountableSets Rot) (ij : I × I) : D := by
  classical
  exact if Same s ij.1 ij.2 then sr 0 else 1

private theorem flag_eq (s : CountableSets Rot) (ij : I × I) :
    flag s ij = sr 0 ↔ Same s ij.1 ij.2 := by
  classical
  unfold flag
  split_ifs with h
  · simp [h]
  · simp [h, show (1 : D) ≠ sr 0 by decide]

private def draw (s : CountableSets Rot) (x : Sample) : Ambient :=
  (fun i => r (rotor (x.1 (rep s i))) * sign (x.2 i), flag s)

private theorem continuous_draw (s : CountableSets Rot) : Continuous (draw s) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    exact ((continuous_of_discreteTopology (f := fun x : D => r (rotor x))).comp
      ((continuous_apply (rep s i)).comp continuous_fst)).mul
      ((continuous_of_discreteTopology (f := sign)).comp ((continuous_apply i).comp continuous_snd))
  · exact continuous_const

private def baseMeasure : Measure Sample := Measure.haarMeasure (⊤ : PositiveCompacts Sample)

private instance : IsProbabilityMeasure baseMeasure :=
  ⟨by simpa [baseMeasure] using Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts Sample))⟩
private instance : baseMeasure.IsHaarMeasure := by unfold baseMeasure; infer_instance
private instance : baseMeasure.InnerRegular := by
  exact Measure.instInnerRegularOfIsHaarMeasureOfCompactSpace baseMeasure

private def trial (s : CountableSets Rot) : Measure Ambient :=
  baseMeasure.map (draw s)

private instance (s : CountableSets Rot) : IsProbabilityMeasure (trial s) :=
  Measure.isProbabilityMeasure_map (continuous_draw s).measurable.aemeasurable

private def rotations (a : Rot) : Ambient := (fun i => r (a i), 1)

private def rotationHom : (I → Multiplicative (ZMod 3)) →* Ambient where
  toFun a := rotations (fun i => Multiplicative.toAdd (a i))
  map_one' := by
    apply Prod.ext
    · funext i
      exact DihedralGroup.r_zero
    · rfl
  map_mul' a b := by
    apply Prod.ext
    · funext i
      exact (DihedralGroup.r_mul_r _ _).symm
    · simp [rotations]

private def normalSubgroup : Subgroup Ambient := rotationHom.range

private theorem mem_normalSubgroup (g : Ambient) :
    g ∈ normalSubgroup ↔ g.2 = 1 ∧ ∀ i, ∃ a : ZMod 3, g.1 i = r a := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨rfl, fun i => ⟨Multiplicative.toAdd (a i), rfl⟩⟩
  · rintro ⟨h₂, h₁⟩
    choose a ha using h₁
    exact ⟨fun i => Multiplicative.ofAdd (a i), Prod.ext (funext fun i => (ha i).symm) h₂.symm⟩

private theorem normal_normalSubgroup : normalSubgroup.Normal := by
  constructor
  intro g hg x
  rcases (mem_normalSubgroup g).mp hg with ⟨h₂, h₁⟩
  refine (mem_normalSubgroup _).mpr ⟨?_, fun i => ?_⟩
  · change x.2 * g.2 * x.2⁻¹ = 1
    simp [h₂]
  · obtain ⟨a, ha⟩ := h₁ i
    change ∃ b : ZMod 3, x.1 i * g.1 i * (x.1 i)⁻¹ = r b
    rw [ha]
    cases h : x.1 i with
    | r b => exact ⟨b + a + -b, by simp⟩
    | sr b => exact ⟨b - (b + a), by simp⟩

private theorem closed_normalSubgroup : IsClosed (normalSubgroup : Set Ambient) := by
  have he : (normalSubgroup : Set Ambient) =
      {g : Ambient | g.2 = 1} ∩ ⋂ i : I, {g : Ambient | ∃ a : ZMod 3, g.1 i = r a} := by
    ext g
    simp [mem_normalSubgroup]
  rw [he]
  refine (isClosed_eq continuous_snd continuous_const).inter (isClosed_iInter fun i => ?_)
  change IsClosed ((fun g : Ambient => g.1 i) ⁻¹' {d : D | ∃ a : ZMod 3, d = r a})
  exact (isClosed_discrete _).preimage ((continuous_apply i).comp continuous_fst)

private instance : IsMulCommutative normalSubgroup where
  is_comm := by
    constructor
    intro x y
    obtain ⟨a, ha⟩ := x.2
    obtain ⟨b, hb⟩ := y.2
    apply Subtype.ext
    change x.1 * y.1 = y.1 * x.1
    rw [← ha, ← hb, ← map_mul, ← map_mul, mul_comm]

private theorem trial_left (s : CountableSets Rot) {a : Rot} (ha : a ∈ s.1) :
    (trial s).map (fun g => rotations a * g) = trial s := by
  let L : Sample := (fun i => r (a i), 1)
  have h : (fun g => rotations a * g) ∘ draw s = draw s ∘ fun x => L * x := by
    funext x
    apply Prod.ext
    · funext i
      change r (a i) * (r (rotor (x.1 (rep s i))) * sign (x.2 i)) =
        r (rotor (r (a (rep s i)) * x.1 (rep s i))) * sign (1 * x.2 i)
      rw [rotor_left, one_mul, rep_same s i a ha, ← DihedralGroup.r_mul_r, mul_assoc]
    · change 1 * flag s = flag s
      exact one_mul _
  have hd := (continuous_draw s).measurable
  have hl : Measurable (fun g : Ambient => rotations a * g) :=
    (continuous_const.mul continuous_id).measurable
  have hL : Measurable (fun x : Sample => L * x) :=
    (continuous_const.mul continuous_id).measurable
  rw [trial, Measure.map_map hl hd, h, ← Measure.map_map hd hL,
    (measurePreserving_mul_left baseMeasure L).map_eq]

private def witness : Set Ambient :=
  {g | ∀ i j, g.2 (i, j) = sr 0 → rotor (g.1 i) = rotor (g.1 j)}

private theorem witness_closed : IsClosed witness := by
  have he : witness = ⋂ i : I, ⋂ j : I,
      ({g : Ambient | g.2 (i, j) ≠ sr 0} ∪ {g | rotor (g.1 i) = rotor (g.1 j)}) := by
    ext g
    simp [witness, imp_iff_not_or]
  rw [he]
  refine isClosed_iInter fun i => isClosed_iInter fun j => IsClosed.union ?_ ?_
  · change IsClosed ((fun g : Ambient => g.2 (i, j)) ⁻¹' {d : D | d ≠ sr 0})
    exact (isClosed_discrete _).preimage ((continuous_apply (i, j)).comp continuous_snd)
  · change IsClosed ((fun g : Ambient => (g.1 i, g.1 j)) ⁻¹'
      {d : D × D | rotor d.1 = rotor d.2})
    exact (isClosed_discrete _).preimage
      (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply j).comp continuous_fst))

private theorem trial_witness (s : CountableSets Rot) : trial s witness = 1 := by
  rw [trial, Measure.map_apply (continuous_draw s).measurable witness_closed.measurableSet,
    show draw s ⁻¹' witness = univ by
      apply eq_univ_of_forall
      intro x i j hij
      change flag s (i, j) = sr 0 at hij
      have he := (rep_eq_iff s i j).mpr ((flag_eq s (i, j)).mp hij)
      simp only [draw, rotor_mul_sign, he],
    measure_univ]

private def rightShift : Ambient → Ambient := fun g => g * rotations (fun _ => 1)

private theorem continuous_rightShift : Continuous rightShift := continuous_id.mul continuous_const

private theorem trial_shift_witness_ne_one (s : CountableSets Rot) :
    trial s (rightShift ⁻¹' witness) ≠ 1 := by
  classical
  let A := (rightShift ∘ draw s) ⁻¹' witness
  have hA : IsClosed A := witness_closed.preimage (continuous_rightShift.comp (continuous_draw s))
  rw [trial, Measure.map_apply (continuous_draw s).measurable
    (witness_closed.preimage continuous_rightShift).measurableSet]
  change baseMeasure A ≠ 1
  obtain ⟨i, j, hij, hs⟩ := exists_same_pair s
  let x : Sample := (1, fun k => if k = i then sr 0 else 1)
  have hx : x ∈ Aᶜ := by
    intro hx
    have hf : ((rightShift ∘ draw s) x).2 (i, j) = sr 0 := by
      change flag s (i, j) * 1 = sr 0
      rw [mul_one, flag_eq]
      exact hs
    have hh := hx i j hf
    have hji := Ne.symm hij
    change rotor ((r (rotor (1 : D)) * sign (if i = i then sr 0 else 1)) * r 1) =
      rotor ((r (rotor (1 : D)) * sign (if j = i then sr 0 else 1)) * r 1) at hh
    simp only [if_neg hji] at hh
    exact (by decide : rotor ((r 0 * sr 0) * r 1) ≠ rotor ((r 0 * 1) * r 1)) hh
  have hpos : 0 < baseMeasure Aᶜ := hA.isOpen_compl.measure_pos baseMeasure ⟨x, hx⟩
  intro he
  rw [prob_compl_eq_one_sub hA.measurableSet, he, tsub_self] at hpos
  exact (lt_irrefl _ hpos)

/- Finite coordinate distributions stabilize along increasing countable families.
Compactness then gives the upper inequality on any closed set. -/

private def window (u : Finset I) (v : Finset (I × I)) (g : Ambient) :
    (u → D) × (v → D) := (fun i => g.1 i, fun ij => g.2 ij)

private theorem continuous_window (u : Finset I) (v : Finset (I × I)) :
    Continuous (window u v) :=
  (continuous_pi fun i => (continuous_apply i.1).comp continuous_fst).prodMk
    (continuous_pi fun ij => (continuous_apply ij.1).comp continuous_snd)

private theorem exists_window {F U : Set Ambient} (hF : IsCompact F) (hU : IsOpen U)
    (hFU : F ⊆ U) :
    ∃ (u : Finset I) (v : Finset (I × I)),
      window u v ⁻¹' (window u v '' F) ⊆ U := by
  classical
  have hb₁ := isTopologicalBasis_pi (X := fun _ : I => D)
    (fun _ => isTopologicalBasis_opens)
  have hb₂ := isTopologicalBasis_pi (X := fun _ : I × I => D)
    (fun _ => isTopologicalBasis_opens)
  have hloc (x : F) : ∃ (u : Finset I) (v : Finset (I × I)), ∀ y : Ambient,
      window u v y = window u v x → y ∈ U := by
    obtain ⟨W, hW, hxW, hWU⟩ := (hb₁.prod hb₂).exists_subset_of_mem_open (hFU x.2) hU
    obtain ⟨_, ⟨V₁, u, -, rfl⟩, _, ⟨V₂, v, -, rfl⟩, rfl⟩ := hW
    refine ⟨u, v, fun y hy => hWU ⟨?_, ?_⟩⟩
    · intro i hi
      have he := congrFun (congrArg Prod.fst hy) ⟨i, hi⟩
      change y.1 i = x.1.1 i at he
      rw [he]
      exact hxW.1 i hi
    · intro ij hij
      have he := congrFun (congrArg Prod.snd hy) ⟨ij, hij⟩
      change y.2 ij = x.1.2 ij at he
      rw [he]
      exact hxW.2 ij hij
  choose u v huv using hloc
  let O (x : F) : Set Ambient := window (u x) (v x) ⁻¹' {window (u x) (v x) x}
  have ho (x : F) : IsOpen (O x) := (isOpen_discrete _).preimage (continuous_window _ _)
  have hcover : F ⊆ ⋃ x : F, O x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨t, ht⟩ := hF.elim_finite_subcover O ho hcover
  refine ⟨t.biUnion u, t.biUnion v, ?_⟩
  rintro y ⟨x, hx, hxy⟩
  obtain ⟨z, hz⟩ := mem_iUnion.mp (ht hx)
  obtain ⟨hzt, hzx⟩ := mem_iUnion.mp hz
  have hzx' : window (u z) (v z) x = window (u z) (v z) z := hzx
  apply huv z y
  rw [← hzx']
  apply Prod.ext
  · funext i
    exact (congrFun (congrArg Prod.fst hxy)
      ⟨i.1, Finset.mem_biUnion.mpr ⟨z, hzt, i.2⟩⟩).symm
  · funext ij
    exact (congrFun (congrArg Prod.snd hxy)
      ⟨ij.1, Finset.mem_biUnion.mpr ⟨z, hzt, ij.2⟩⟩).symm

private theorem map_eq_of_range_eq {Y : Type} [Group Y] [TopologicalSpace Y]
    [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (f g : Sample →* Y) (hf : Continuous f) (hg : Continuous g) (h : f.range = g.range) :
    baseMeasure.map f = baseMeasure.map g := by
  let f' := f.rangeRestrict
  let g' := g.codRestrict f.range (fun x => h ▸ (show g x ∈ g.range from ⟨x, rfl⟩))
  have hf' : Continuous f' := hf.subtype_mk _
  have hg' : Continuous g' := hg.subtype_mk _
  have hs : Surjective g' := by
    intro x
    have hx : (x : Y) ∈ g.range := h ▸ x.2
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, Subtype.ext hy⟩
  have : (baseMeasure.map f').IsHaarMeasure :=
    Measure.isHaarMeasure_map_of_isFiniteMeasure baseMeasure f' hf' f.rangeRestrict_surjective
  have : (baseMeasure.map g').IsHaarMeasure :=
    Measure.isHaarMeasure_map_of_isFiniteMeasure baseMeasure g' hg' hs
  have : IsProbabilityMeasure (baseMeasure.map f') :=
    Measure.isProbabilityMeasure_map hf'.measurable.aemeasurable
  have : IsProbabilityMeasure (baseMeasure.map g') :=
    Measure.isProbabilityMeasure_map hg'.measurable.aemeasurable
  have he := Measure.isHaarMeasure_eq_of_isProbabilityMeasure (baseMeasure.map f') (baseMeasure.map g')
  calc
    baseMeasure.map f = (baseMeasure.map f').map Subtype.val :=
      (Measure.map_map measurable_subtype_coe hf'.measurable).symm
    _ = (baseMeasure.map g').map Subtype.val := by rw [he]
    _ = baseMeasure.map g := Measure.map_map measurable_subtype_coe hg'.measurable

private def partialDraw (s : CountableSets Rot) (u : Finset I) : Sample →* (u → D) × (u → D) where
  toFun x := (fun i => x.1 (rep s i), fun i => x.2 i)
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem continuous_partialDraw (s : CountableSets Rot) (u : Finset I) :
    Continuous (partialDraw s u) := by
  change Continuous (fun x : Sample => (fun i : u => x.1 (rep s i), fun i : u => x.2 i))
  have hf : Continuous (Prod.fst : Sample → I → D) := continuous_fst
  have hg : Continuous (Prod.snd : Sample → I → D) := continuous_snd
  exact (continuous_pi fun i : u => (continuous_apply (rep s i)).comp hf).prodMk
    (continuous_pi fun i : u => (continuous_apply i.1).comp hg)

private theorem partialDraw_range_subset (s t : CountableSets Rot) (u : Finset I)
    (h : ∀ i j : u, Same t i j → Same s i j) :
    (partialDraw s u).range ≤ (partialDraw t u).range := by
  classical
  rintro z ⟨x, rfl⟩
  let w (a : I) := if ha : ∃ i : u, rep t i = a then x.1 (rep s ha.choose) else 1
  refine ⟨(w, x.2), Prod.ext ?_ rfl⟩
  funext i
  change w (rep t i) = x.1 (rep s i)
  have hi : ∃ k : u, rep t k = rep t i := ⟨i, rfl⟩
  simp only [w, dif_pos hi]
  exact congrArg x.1 ((rep_eq_iff s _ _).mpr (h _ _ ((rep_eq_iff t _ _).mp hi.choose_spec)))

private theorem trial_window_eq (s t : CountableSets Rot) (u : Finset I) (v : Finset (I × I))
    (hu : ∀ i j : u, Same s i j ↔ Same t i j)
    (hv : ∀ ij : v, Same s ij.1.1 ij.1.2 ↔ Same t ij.1.1 ij.1.2) :
    (trial s).map (window u v) = (trial t).map (window u v) := by
  classical
  let finish (x : (u → D) × (u → D)) : (u → D) × (v → D) :=
    (fun i => r (rotor (x.1 i)) * sign (x.2 i), fun ij => flag s ij)
  have hf : Continuous finish := continuous_of_discreteTopology
  let : MeasurableSpace ((u → D) × (u → D)) := borel _
  let : BorelSpace ((u → D) × (u → D)) := ⟨rfl⟩
  have he : baseMeasure.map (partialDraw s u) = baseMeasure.map (partialDraw t u) :=
    map_eq_of_range_eq (partialDraw s u) (partialDraw t u)
      (continuous_partialDraw _ _) (continuous_partialDraw _ _)
      (le_antisymm (partialDraw_range_subset s t u fun i j => (hu i j).mpr)
        (partialDraw_range_subset t s u fun i j => (hu i j).mp))
  have hs : window u v ∘ draw s = finish ∘ partialDraw s u := rfl
  have ht : window u v ∘ draw t = finish ∘ partialDraw t u := by
    funext x
    apply Prod.ext
    · rfl
    · funext ij
      change flag t ij = flag s ij
      simp [flag, hv ij]
  rw [trial, trial, Measure.map_map (continuous_window _ _).measurable (continuous_draw s).measurable,
    Measure.map_map (continuous_window _ _).measurable (continuous_draw t).measurable, hs, ht,
    ← Measure.map_map hf.measurable (continuous_partialDraw s u).measurable,
    ← Measure.map_map hf.measurable (continuous_partialDraw t u).measurable, he]

private theorem same_eventually (s : ℕ → CountableSets Rot) (hs : Monotone s) (i j : I) :
    ∀ᶠ n in atTop, Same (s n) i j ↔ Same (unionSeq s) i j := by
  classical
  by_cases h : Same (unionSeq s) i j
  · exact .of_forall fun n => iff_of_true (fun a ha => h a (mem_iUnion.mpr ⟨n, ha⟩)) h
  · unfold Same at h
    push Not at h
    obtain ⟨a, ha, hne⟩ := h
    obtain ⟨n, hn⟩ := mem_iUnion.mp ha
    exact (eventually_ge_atTop n).mono fun m hm =>
      iff_of_false (fun he => hne (he a (hs hm hn))) (fun he => hne (he a ha))

private theorem trial_window_eventually (s : ℕ → CountableSets Rot) (hs : Monotone s)
    (u : Finset I) (v : Finset (I × I)) :
    ∀ᶠ n in atTop, (trial (s n)).map (window u v) = (trial (unionSeq s)).map (window u v) := by
  filter_upwards [eventually_all.mpr (fun i : u => eventually_all.mpr
    (fun j : u => same_eventually s hs i j)), eventually_all.mpr
    (fun ij : v => same_eventually s hs ij.1.1 ij.1.2)] with n hu hv
  exact trial_window_eq _ _ u v hu hv

private theorem trial_threshold_closed (F : Set Ambient) (hF : IsClosed F) (c : ℝ≥0∞) :
    SeqClosed {s | c ≤ trial s F} := by
  intro s hs hc
  change c ≤ trial (unionSeq s) F
  by_contra! hlt
  have : (trial (unionSeq s)).InnerRegular :=
    Measure.InnerRegular.map_of_continuous (continuous_draw _)
  obtain ⟨U, hFU, hU, hμU⟩ := hF.isCompact.exists_isOpen_lt_of_lt c hlt
  obtain ⟨u, v, huv⟩ := exists_window hF.isCompact hU hFU
  obtain ⟨n, hn⟩ := (trial_window_eventually s hs u v).exists
  let B := window u v '' F
  let V := window u v ⁻¹' B
  have hB : MeasurableSet B := (isOpen_discrete B).measurableSet
  have hV : trial (s n) V = trial (unionSeq s) V := by
    have h := congrArg (fun m : Measure ((u → D) × (v → D)) => m B) hn
    simpa only [Measure.map_apply (continuous_window u v).measurable hB] using h
  exact (hc n).not_gt (calc
    trial (s n) F ≤ trial (s n) V := measure_mono (subset_preimage_image _ _)
    _ = trial (unionSeq s) V := hV
    _ ≤ trial (unionSeq s) U := measure_mono huv
    _ < c := hμU)

private theorem settledTrial (A : Set Ambient) (hA : IsClosed A) : Settles trial A :=
  onClub_const_of_thresholds (fun s => trial s A) (fun _ => trial_threshold_closed A hA _)

private def counterMeasure : Measure Ambient := clubMeasure trial settledTrial

private theorem counterMeasure_eventually {A : Set Ambient} (hA : MeasurableSet A) :
    OnClub (fun s => trial s A = counterMeasure A) :=
  clubMeasure_eventually trial settledTrial hA

private instance : IsProbabilityMeasure counterMeasure where
  measure_univ := by
    obtain ⟨s, hs⟩ := (counterMeasure_eventually MeasurableSet.univ).exists_mem
    exact hs.symm.trans measure_univ

private theorem counterMeasure_left (g : Ambient) (hg : g ∈ normalSubgroup) :
    counterMeasure.map (fun x => g * x) = counterMeasure := by
  obtain ⟨a, rfl⟩ := hg
  let b : Rot := fun i => Multiplicative.toAdd (a i)
  change counterMeasure.map (fun x => rotations b * x) = counterMeasure
  apply Measure.ext
  intro A hA
  have hl : Measurable (fun x : Ambient => rotations b * x) :=
    (continuous_const.mul continuous_id).measurable
  have htail : OnClub (fun s : CountableSets Rot => b ∈ s.1) :=
    (onClub_tail (⟨{b}, countable_singleton b⟩ : CountableSets Rot)).mono
      fun _ hs => hs (mem_singleton b)
  obtain ⟨s, ⟨hsA, hsL⟩, hsb⟩ := (((counterMeasure_eventually hA).and
    (counterMeasure_eventually (hl hA))).and htail).exists_mem
  rw [Measure.map_apply hl hA, ← hsL, ← Measure.map_apply hl hA, trial_left s hsb, hsA]

private theorem disprove : ¬ (type_of% @OMA.S_mo_462642.main) := by
  intro main
  have himp (ν : Measure normalSubgroup) (hν : ν.IsHaarMeasure) :
      ν.IsMulRightInvariant := by
    refine ⟨fun n => ?_⟩
    simp_rw [mul_comm' _ n]
    exact hν.map_mul_left_eq_self n
  have hn : rotations (fun _ => 1) ∈ normalSubgroup :=
    ⟨fun _ => Multiplicative.ofAdd 1, rfl⟩
  have hr : counterMeasure.map rightShift = counterMeasure :=
    main Ambient normalSubgroup normal_normalSubgroup closed_normalSubgroup himp
      counterMeasure inferInstance counterMeasure_left _ hn
  obtain ⟨s, hs⟩ := (counterMeasure_eventually witness_closed.measurableSet).exists_mem
  have hw : counterMeasure witness = 1 := hs.symm.trans (trial_witness s)
  have he : counterMeasure (rightShift ⁻¹' witness) = 1 := by
    rwa [← Measure.map_apply continuous_rightShift.measurable witness_closed.measurableSet, hr]
  obtain ⟨t, ht⟩ := (counterMeasure_eventually
    (witness_closed.preimage continuous_rightShift).measurableSet).exists_mem
  exact trial_shift_witness_ne_one t (ht.trans he)

end

end OMA.P_mo_462642

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462642.main) :=
  OMA.P_mo_462642.disprove
