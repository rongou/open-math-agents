import OMAStatements.S_mo_322039


/-! Conditioning a uniform random assignment on its target.
Source: Gilles Mordant, MathOverflow 322039 (CC BY-SA 4.0). -/
namespace MatchingDensity
open Set Finset MeasureTheory
open scoped ENNReal
noncomputable section

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Sample (n d : ℕ) := Fin n → Point d

def score {n d} (g : Sample n d) (p : Equiv.Perm (Fin n)) (z : Sample n d) : ℝ :=
  ∑ i, ∑ j, z i j * g (p i) j

def cost {n d} (g : Sample n d) (p : Equiv.Perm (Fin n)) (z : Sample n d) : ℝ :=
  ∑ i, ∑ j,(z i j-g (p i) j)^2

def region {n d} (g : Sample n d) (p : Equiv.Perm (Fin n)) : Set (Sample n d) :=
  {z | ∀ q, score g q z ≤ score g p z}

theorem cost_eq {n d} (g : Sample n d) (p : Equiv.Perm (Fin n)) (z : Sample n d) :
    cost g p z = (∑ i,∑ j,(z i j)^2) + (∑ i,∑ j,(g i j)^2) - 2*score g p z := by
  rw [← Equiv.sum_comp p (fun i => ∑ j,(g i j)^2)]
  simp only [cost,score,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  congr 1 with i
  congr 1 with j
  ring

theorem optimal_iff {n d} (g : Sample n d) (p : Equiv.Perm (Fin n)) (z : Sample n d) :
    z ∈ region g p ↔ ∀ q, cost g p z ≤ cost g q z := by
  constructor <;> intro h q
  · rw [cost_eq,cost_eq]
    linarith [h q]
  · have hh := h q
    rw [cost_eq,cost_eq] at hh
    linarith

def linearScore {n d} (g : Sample n d) (p : Equiv.Perm (Fin n)) : Sample n d →ₗ[ℝ] ℝ where
  toFun := score g p
  map_add' a b := by simp [score,add_mul,sum_add_distrib]
  map_smul' t a := by simp [score,mul_assoc,mul_sum]

theorem closed_region {n d} (g : Sample n d) (p : Equiv.Perm (Fin n)) :
    IsClosed (region g p) := by
  have hh (q : Equiv.Perm (Fin n)) : Continuous (score g q) :=
    (linearScore g q).continuous_of_finiteDimensional
  have e : region g p = ⋂ q, {z | score g q z ≤ score g p z} := by ext; simp [region]
  rw [e]
  exact isClosed_iInter fun q => isClosed_le (hh q) (hh p)

theorem convex_region {n d} (g : Sample n d) (p : Equiv.Perm (Fin n)) :
    Convex ℝ (region g p) := by
  intro x hx y hy a b ha hb hab q
  change linearScore g q (a • x + b • y) ≤ linearScore g p (a • x + b • y)
  simp only [map_add,map_smul,smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx q) ha) (mul_le_mul_of_nonneg_left (hy q) hb)

def spike {n d} (i : Fin n) (j : Fin d) : Sample n d :=
  fun k l => if k=i ∧ l=j then 1 else 0

theorem score_spike {n d} (g : Sample n d) (p : Equiv.Perm (Fin n)) (i : Fin n) (j : Fin d) :
    score g p (spike i j) = g (p i) j := by
  classical
  rw [score,sum_eq_single i]
  · simp [spike,ite_mul]
  · intro k hk hki
    simp [spike,hki]
  · simp

theorem tie_null {n d} {g : Sample n d} (hg : Function.Injective g)
    {p q : Equiv.Perm (Fin n)} (hpq : p ≠ q) :
    volume {z : Sample n d | score g p z = score g q z} = 0 := by
  let L := linearScore g p - linearScore g q
  have hk : LinearMap.ker L ≠ ⊤ := by
    intro htop
    apply hpq
    apply Equiv.ext
    intro i
    apply hg
    funext j
    have v : spike i j ∈ LinearMap.ker L := htop.symm ▸ Submodule.mem_top
    change score g p (spike i j)-score g q (spike i j)=0 at v
    simpa only [score_spike,sub_eq_zero] using v
  have eqset : {z : Sample n d | score g p z = score g q z} = LinearMap.ker L := by
    ext z
    change _ ↔ score g p z-score g q z=0
    exact sub_eq_zero.symm
  rw [eqset]
  exact Measure.addHaar_submodule volume _ hk

def box (n d : ℕ) : Set (Sample n d) :=
  Set.pi Set.univ fun _ => Set.Icc (0 : Point d) 1

def cell {n d} (g : Sample n d) (p : Equiv.Perm (Fin n)) := box n d ∩ region g p

theorem measurable_cell {n d} (g : Sample n d) (p : Equiv.Perm (Fin n)) :
    MeasurableSet (cell g p) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Icc).inter (closed_region g p).measurableSet

theorem box_mass (n d : ℕ) : volume (box n d) = 1 := by
  change Measure.pi (fun _ : Fin n => (volume : Measure (Point d))) _ = _
  rw [box,Measure.pi_pi]
  simp [Real.volume_Icc_pi]

def relabel {n d : ℕ} (p : Equiv.Perm (Fin n)) (z : Sample n d) : Sample n d :=
  fun i => z (p i)

theorem relabel_preserves {n d : ℕ} (p : Equiv.Perm (Fin n)) :
    MeasurePreserving (relabel (d:=d) p) := by
  have he : relabel (d:=d) p = (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Point d) p.symm) := by
    funext z i
    obtain ⟨j,rfl⟩ := p.symm.surjective i
    simpa [relabel] using (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin n => Point d) p.symm z j).symm
  rw [he]
  exact volume_measurePreserving_piCongrLeft (fun _ : Fin n => Point d) p.symm

theorem score_relabel {n d : ℕ} (p q : Equiv.Perm (Fin n)) (g z : Sample n d) :
    score g q (relabel p z) = score g (p.symm.trans q) z := by
  simpa [score,relabel] using
    Equiv.sum_comp p (fun i => ∑ j, z i j * g (q (p.symm i)) j)

theorem cell_relabel {n d} (g : Sample n d) (p : Equiv.Perm (Fin n)) :
    relabel p ⁻¹' (cell g (1 : Equiv.Perm (Fin n))) = cell g p.symm := by
  ext z
  have hb : relabel p z ∈ box n d ↔ z ∈ box n d := by
    change (∀ i ∈ Set.univ, z (p i) ∈ Set.Icc 0 1) ↔ (∀ i ∈ Set.univ, z i ∈ Set.Icc 0 1)
    constructor
    · intro h j _
      simpa using h (p.symm j) (Set.mem_univ _)
    · intro h j _
      exact h (p j) (Set.mem_univ _)
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [hb]
  apply and_congr_right
  intro _
  change (∀ q, score g q (relabel p z) ≤ score g 1 (relabel p z)) ↔ _
  simp only [score_relabel,Equiv.Perm.one_def,Equiv.trans_refl]
  constructor
  · intro h q
    simpa [← Equiv.trans_assoc] using h (p.trans q)
  · intro h q
    exact h _

theorem mass_eq {n d} (g : Sample n d) (p : Equiv.Perm (Fin n)) :
    volume (cell g p) = volume (cell g 1) := by
  rw [← show (p.symm).symm=p by rfl, ← cell_relabel g p.symm]
  exact (relabel_preserves p.symm).measure_preimage (measurable_cell g 1).nullMeasurableSet

theorem total_mass {n d} {g : Sample n d} (hg : Function.Injective g) :
    (n.factorial : ℝ≥0∞) * volume (cell g 1) = 1 := by
  classical
  have cover : (⋃ p,cell g p) = box n d := by
    ext z
    simp only [Set.mem_iUnion,cell,Set.mem_inter_iff]
    constructor
    · rintro ⟨p,h,_⟩; exact h
    · intro hz
      obtain ⟨p,_,hp⟩ := Finset.exists_max_image (univ : Finset (Equiv.Perm (Fin n)))
        (fun p => score g p z) univ_nonempty
      exact ⟨p,hz,fun q => hp q (mem_univ q)⟩
  have dis : Pairwise (fun p q : Equiv.Perm (Fin n) => AEDisjoint volume (cell g p) (cell g q)) := by
    intro p q hpq
    apply measure_mono_null _ (tie_null hg hpq)
    intro z hz
    exact le_antisymm (hz.2.2 p) (hz.1.2 q)
  have hs := measure_iUnion₀ dis (fun p => (measurable_cell g p).nullMeasurableSet)
  rw [cover,box_mass] at hs
  simpa [mass_eq g,tsum_fintype,Fintype.card_perm] using hs.symm


/-- The labeled point i is assigned to its own specified target. -/
def assigned {n d} (g : Sample n d) (i : Fin n) : Set (Sample n d) :=
  ⋃ p : {q : Equiv.Perm (Fin n) // q i=i}, cell g p.val

def observe {n d} (i : Fin n) (B : Set (Point d)) : Set (Sample n d) :=
  {z | z i ∈ B}

theorem measurable_observe {n d} (i : Fin n) {B : Set (Point d)} (hB : MeasurableSet B) :
    MeasurableSet (observe i B) := measurable_pi_apply i hB

theorem restricted_mass_eq {n d} (g : Sample n d) (i : Fin n) {p : Equiv.Perm (Fin n)}
    (hp : p i=i) {B : Set (Point d)} (hB : MeasurableSet B) :
    volume (cell g p ∩ observe i B) = volume (cell g 1 ∩ observe i B) := by
  have hi : p.symm i=i := by rw [← hp,Equiv.symm_apply_apply,hp]
  have hs : relabel p.symm ⁻¹' (cell g 1 ∩ observe i B) = cell g p ∩ observe i B := by
    rw [Set.preimage_inter,cell_relabel]
    simp only [Equiv.symm_symm]
    congr 1
    ext z
    change z (p.symm i) ∈ B ↔ z i ∈ B
    rw [hi]
  rw [← hs]
  exact (relabel_preserves p.symm).measure_preimage
    ((measurable_cell g 1).inter (measurable_observe i hB)).nullMeasurableSet

theorem assigned_restrict {n d} {g : Sample n d} (hg : Function.Injective g) (i : Fin n)
    {B : Set (Point d)} (hB : MeasurableSet B) :
    volume (assigned g i ∩ observe i B) =
      Fintype.card {q : Equiv.Perm (Fin n) // q i=i} * volume (cell g 1 ∩ observe i B) := by
  classical
  let f (p : {q : Equiv.Perm (Fin n) // q i=i}) := cell g p.val ∩ observe i B
  have hd : Pairwise (fun p q => AEDisjoint volume (f p) (f q)) := by
    intro p q h
    apply measure_mono_null _ (tie_null hg (Subtype.val_injective.ne h))
    intro z hz
    exact le_antisymm (hz.2.1.2 p.val) (hz.1.1.2 q.val)
  have hu := measure_iUnion₀ hd (fun p =>
    ((measurable_cell g p.val).inter (measurable_observe i hB)).nullMeasurableSet)
  rw [assigned,Set.iUnion_inter]
  convert hu using 1
  simp [f, fun p : {q : Equiv.Perm (Fin n) // q i=i} => restricted_mass_eq g i p.property hB,
    tsum_fintype]

def insertPoint {n d} (i : Fin (n+1)) (x : Point d) (y : Sample n d) : Sample (n+1) d :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Point d) i).symm (x,y)

theorem inserted_self {n d} (i : Fin (n+1)) (x : Point d) (y : Sample n d) :
    insertPoint i x y i = x := congrArg Prod.fst
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Point d) i).apply_symm_apply (x,y))

def slice {n d} (g : Sample (n+1) d) (i : Fin (n+1)) (x : Point d) : ℝ≥0∞ :=
  volume {y : Sample n d | insertPoint i x y ∈ cell g 1}

theorem fiber_mass {n d} (g : Sample (n+1) d) (i : Fin (n+1)) {B : Set (Point d)}
    (hB : MeasurableSet B) : volume (cell g 1 ∩ observe i B) = ∫⁻ x in B, slice g i x := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Point d) i
  let S := cell g 1 ∩ observe i B
  have hS : MeasurableSet S := (measurable_cell g 1).inter (measurable_observe i hB)
  have hpres := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Point d) i).symm
  have hmass : (volume.prod volume) (e.symm ⁻¹' S) = volume S :=
    hpres.measure_preimage hS.nullMeasurableSet
  change volume S = _
  rw [← hmass,Measure.prod_apply (e.symm.measurable hS),← lintegral_indicator hB]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ B
  · rw [Set.indicator_of_mem hx]
    congr 1
    ext y
    change (insertPoint i x y ∈ cell g 1 ∧ insertPoint i x y i ∈ B) ↔ _
    simp [inserted_self,hx]
  · rw [Set.indicator_of_notMem hx]
    apply measure_mono_null (t:=∅) _ (measure_empty)
    intro y hy
    change insertPoint i x y ∈ cell g 1 ∧ insertPoint i x y i ∈ B at hy
    exact hx ((inserted_self i x y) ▸ hy.2)

theorem conditional_density {n d} {g : Sample (n+1) d} (hg : Function.Injective g)
    (i : Fin (n+1)) {B : Set (Point d)} (hB : MeasurableSet B) :
    volume (assigned g i ∩ observe i B) = volume (assigned g i) *
      ((n+1).factorial * ∫⁻ x in B, slice g i x) := by
  have base := assigned_restrict hg i MeasurableSet.univ
  have hobs : observe i (Set.univ : Set (Point d)) = Set.univ := by ext; simp [observe]
  rw [hobs,Set.inter_univ,Set.inter_univ] at base
  rw [assigned_restrict hg i hB,base,← fiber_mass g i hB]
  have hnorm := total_mass hg
  let k : ℝ≥0∞ := Fintype.card {q : Equiv.Perm (Fin (n+1)) // q i=i}
  change k * _ = (k * _) * _
  rw [show (k*volume (cell g 1)) * ((n+1).factorial*volume (cell g 1 ∩ observe i B)) =
    (k*volume (cell g 1 ∩ observe i B)) * ((n+1).factorial*volume (cell g 1)) by ac_rfl,
    hnorm,mul_one]


end
end MatchingDensity

open MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_322039.main := by
  intro n d g hg i
  have hpoly : OMA.S_mo_322039.polytope g = MatchingDensity.cell g 1 := rfl
  have hevent : OMA.S_mo_322039.assigned g i = MatchingDensity.assigned g i := by
    ext z
    change (_ ∧ ∃ p : Equiv.Perm (Fin (n+1)), p i=i ∧ _) ↔ z ∈ ⋃ p : {q : Equiv.Perm (Fin (n+1)) // q i=i}, MatchingDensity.cell g p.val
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨hz,p,hp,ho⟩
      exact ⟨⟨p,hp⟩,hz,(MatchingDensity.optimal_iff g p z).mpr ho⟩
    · rintro ⟨p,hz,ho⟩
      exact ⟨hz,p.val,p.property,(MatchingDensity.optimal_iff g p.val z).mp ho⟩
  have hs : Measurable (MatchingDensity.slice g i) := measurable_measure_prodMk_left
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => MatchingDensity.Point d) i).symm.measurable (MatchingDensity.measurable_cell g 1))
  rw [hpoly,hevent]
  have norm := MatchingDensity.total_mass hg
  have hmass : 0 < volume (MatchingDensity.cell g 1) := by
    by_contra! hzero
    rw [nonpos_iff_eq_zero.mp hzero,mul_zero] at norm
    exact zero_ne_one norm
  have hsub : MatchingDensity.cell g 1 ⊆ MatchingDensity.assigned g i := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨1,rfl⟩,hz⟩
  have hbox : Convex ℝ (MatchingDensity.box (n+1) d) :=
    convex_pi fun _ _ => convex_Icc _ _
  refine ⟨hbox.inter (MatchingDensity.convex_region g 1),lt_of_lt_of_le hmass (measure_mono hsub),
    measurable_const.mul hs,?_,?_⟩
  · change (∫⁻ x, ((n+1).factorial : ℝ≥0∞)*MatchingDensity.slice g i x) = 1
    rw [lintegral_const_mul _ hs]
    have hf := MatchingDensity.fiber_mass g i MeasurableSet.univ
    have hobs : MatchingDensity.observe i (Set.univ : Set (MatchingDensity.Point d)) = Set.univ := by ext; simp [MatchingDensity.observe]
    rw [hobs,Set.inter_univ,Measure.restrict_univ] at hf
    rw [← hf]
    exact norm
  · intro B hB
    change _ = _ * ∫⁻ x in B, ((n+1).factorial : ℝ≥0∞)*MatchingDensity.slice g i x
    rw [lintegral_const_mul _ hs]
    exact MatchingDensity.conditional_density hg i hB

