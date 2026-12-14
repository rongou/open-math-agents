import OMAReductions.R_mo_452181_R1

noncomputable section
namespace MixingExtension
open MeasureTheory Set Filter
open scoped Topology
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]
abbrev Path (X : Type) := ℤ → X

def traj (T : X → X) (k : ℕ) (x : X) (i : ℤ) := (T^[(i+(k:ℤ)).toNat]) x

theorem ctraj {T : X → X} (hT : Continuous T) (k : ℕ) : Continuous (traj T k) :=
  continuous_pi fun _ => hT.iterate _

def coords {I : Type} (j : I → ℤ) (x : Path X) (i : I) := x (j i)
theorem ccoords {I : Type} (j : I → ℤ) : Continuous (coords (X:=X) j) :=
  continuous_pi fun i => continuous_apply (j i)

def push {A B : Type} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
    (f : A → B) (hf : Continuous f) (μ : ProbabilityMeasure A) : ProbabilityMeasure B :=
  μ.map hf.measurable.aemeasurable

def law (T : X → X) (hT : Continuous T) (μ : ProbabilityMeasure X) : ProbabilityMeasure (Path X) :=
  ((Ultrafilter.of (atTop : Filter ℕ)).map (fun n => push (traj T n) (ctraj hT n) μ)).lim

lemma law_limit (T : X → X) (hT : Continuous T) (μ : ProbabilityMeasure X) :
    Tendsto (fun n => push (traj T n) (ctraj hT n) μ) (↑(Ultrafilter.of (atTop : Filter ℕ)) : Filter ℕ) (𝓝 (law T hT μ)) :=
  (Ultrafilter.map _ _).le_nhds_lim

lemma traj_later (T : X → X) (k n : ℕ) (hk : k≤n) (j : ℤ) (hj : 0≤j+k) (x : X) :
    traj T n x j = traj T k (T^[n-k] x) j := by
  unfold traj
  rw [show (j+(n:ℤ)).toNat = (j+(k:ℤ)).toNat + (n-k) by omega,Function.iterate_add_apply]

theorem blockLaw (T : X → X) (hT : Continuous T) (μ : ProbabilityMeasure X)
    (inv : MeasurePreserving T (μ:Measure X) μ) {I : Type} [Fintype I] (j : I → ℤ)
    (k : ℕ) (low : ∀ i, 0≤j i+k) :
    (law T hT μ : Measure (Path X)).map (coords j) =
       (μ:Measure X).map (coords j ∘ traj T k) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let f := coords (X:=X) j
  have cf : Continuous f := ccoords j
  have lim : Tendsto (fun n => push f cf (push (traj T n) (ctraj hT n) μ)) U
      (𝓝 (push f cf (law T hT μ))) :=
    (ProbabilityMeasure.continuous_map (Ω:=Path X) cf).continuousAt.tendsto.comp (law_limit T hT μ)
  have he : ∀ᶠ n in U, push f cf (push (traj T n) (ctraj hT n) μ) =
      push (f ∘ traj T k) (cf.comp (ctraj hT k)) μ := by
    filter_upwards [show ∀ᶠ n in U, k≤n from (Ultrafilter.of_le atTop) (eventually_ge_atTop k)] with n hn
    apply Subtype.ext
    change ((μ:Measure X).map _).map _ = _
    rw [Measure.map_map cf.measurable (ctraj hT n).measurable]
    have eq : f ∘ traj T n = (f ∘ traj T k) ∘ T^[n-k] := by
      funext x i
      exact traj_later T k n hn (j i) (low i) x
    rw [eq,←Measure.map_map (cf.comp (ctraj hT k)).measurable (inv.iterate _).measurable,(inv.iterate _).map_eq]
    rfl
  have ident := tendsto_nhds_unique lim (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm))
  exact congrArg Subtype.val ident

lemma chooseBuffer {I : Type} [Fintype I] (j : I → ℤ) : ∃ k : ℕ, ∀ i, 0≤j i+k := by
  classical
  refine ⟨Finset.univ.sup (fun i => (-(j i)).toNat),fun i => ?_⟩
  have h := Finset.le_sup (f:=fun i => (-(j i)).toNat) (Finset.mem_univ i)
  omega

def shift : Path X ≃ᵐ Path X where
  toFun x i := x (i+1)
  invFun x i := x (i-1)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  measurable_toFun := measurable_pi_lambda _ fun i => measurable_pi_apply _
  measurable_invFun := measurable_pi_lambda _ fun i => measurable_pi_apply _

theorem shift_iter (n : ℕ) (x : Path X) (i : ℤ) :
    (shift^[n] x) i=x (i+n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (shift^[n] x) (i+1) = _
    rw [ih]
    congr 1
    omega
end MixingExtension
end

noncomputable section
namespace MixingExtension
open MeasureTheory Set Filter
open scoped Topology
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]
variable (T : X → X) (hT : Continuous T) (μ : ProbabilityMeasure X)
  (inv : MeasurePreserving T (μ:Measure X) μ)

include inv in
theorem blockEval {I : Type} [Fintype I] (j : I → ℤ) (k : ℕ) (hk : ∀ i, 0≤j i+k)
    (A : Set (I → X)) (hA : MeasurableSet A) :
    (law T hT μ : Measure (Path X)) ((coords j) ⁻¹' A) =
      (μ:Measure X) ((coords j ∘ traj T k) ⁻¹' A) := by
  rw [←Measure.map_apply (ccoords j).measurable hA,blockLaw T hT μ inv j k hk,
    Measure.map_apply ((ccoords j).comp (ctraj hT k)).measurable hA]

include inv in
theorem cyl_single {I : Finset ℤ} (k : ℕ) (hk : ∀ i : I, 0≤(i:ℤ)+k)
    (A : Set (I → X)) (hA : MeasurableSet A) :
    (law T hT μ : Measure (Path X)) (cylinder I A) =
      (μ:Measure X) ((coords (fun i : I => (i:ℤ)) ∘ traj T k) ⁻¹' A) :=
  blockEval T hT μ inv _ k hk A hA

include inv in
theorem shiftPres : MeasurePreserving (shift (X:=X)) (law T hT μ : Measure (Path X)) (law T hT μ) := by
  refine ⟨shift.measurable,?_⟩
  apply ext_of_generate_finite (measurableCylinders (fun _ : ℤ => X))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro s hs
    obtain ⟨I,A,hA,rfl⟩ := (mem_measurableCylinders s).mp hs
    let j (i : I) := (i:ℤ)
    obtain ⟨k,hk⟩ := chooseBuffer j
    rw [Measure.map_apply shift.measurable hA.cylinder]
    change (law T hT μ : Measure (Path X)) (coords (fun i => j i+1) ⁻¹' A) = _
    rw [blockEval T hT μ inv _ k (fun i => by have := hk i; omega) _ hA,
        cyl_single T hT μ inv k hk A hA]
    have e : coords (fun i => j i+1) ∘ traj T k = (coords j ∘ traj T k) ∘ T := by
      funext x i
      change T^[(j i+1+(k:ℤ)).toNat] x = T^[(j i+k).toNat] (T x)
      rw [show (j i+1+(k:ℤ)).toNat = (j i+k).toNat+1 by have := hk i; omega,Function.iterate_succ_apply]
    rw [e]
    exact inv.measure_preimage (hA.preimage ((ccoords j).comp (ctraj hT k)).measurable).nullMeasurableSet
  · simp [Measure.map_apply shift.measurable]

include inv in
theorem cyl_pair {I J : Finset ℤ} (A : Set (I → X)) (B : Set (J → X))
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (k : ℕ) (ha : ∀ i : I, 0≤(i:ℤ)+k) (hb : ∀ j : J, 0≤(j:ℤ)+k) (n : ℕ) :
    (law T hT μ : Measure (Path X)) (cylinder I A ∩ (shift^[n]) ⁻¹' cylinder J B) =
      (μ:Measure X) (((coords (fun i:I => (i:ℤ)) ∘ traj T k) ⁻¹' A) ∩
        (T^[n]) ⁻¹' ((coords (fun i:J => (i:ℤ)) ∘ traj T k) ⁻¹' B)) := by
  let j : I ⊕ J → ℤ := Sum.elim (fun i => (i:ℤ)) (fun l => (l:ℤ)+n)
  let L (w : I ⊕ J → X) := fun i : I => w (.inl i)
  let R (w : I ⊕ J → X) := fun l : J => w (.inr l)
  have hc : MeasurableSet (L ⁻¹' A ∩ R ⁻¹' B) := by
    apply MeasurableSet.inter
    · exact hA.preimage (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
    · exact hB.preimage (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
  have h := blockEval T hT μ inv j k (fun i => by
    cases i with
    | inl i => exact ha i
    | inr i => dsimp [j]; have := hb i; omega) _ hc
  convert h using 2
  · ext x
    change ((_ ∈ A) ∧ (fun l : J => (shift^[n] x) (l:ℤ)) ∈ B) ↔ _
    simp only [shift_iter]; rfl
  · ext x
    change (_ ∈ A ∧ (fun l : J => T^[((l:ℤ)+k).toNat] (T^[n] x)) ∈ B) ↔
      (_ ∈ A ∧ (fun l : J => T^[((l:ℤ)+n+k).toNat] x) ∈ B)
    have e (i : J) : T^[((i:ℤ)+n+k).toNat] x = T^[((i:ℤ)+k).toNat] (T^[n] x) := by
      rw [show ((i:ℤ)+n+k).toNat=((i:ℤ)+k).toNat+n by have := hb i; omega,Function.iterate_add_apply]
    simp only [e]; rfl
end MixingExtension
end

noncomputable section
namespace MixingExtension
open MeasureTheory Set Filter
open scoped Topology symmDiff

theorem mixApprox {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) (p : MeasurePreserving T μ μ) (C : Set (Set X))
    (meas : ∀ A ∈ C, MeasurableSet A)
    (approx : ∀ A, MeasurableSet A → ∀ ε : ℝ, 0<ε → ∃ B ∈ C, μ.real (B ∆ A)<ε)
    (mix : ∀ A ∈ C, ∀ B ∈ C, Tendsto (fun n : ℕ => μ.real (A ∩ (T^[n]) ⁻¹' B))
        atTop (𝓝 (μ.real A * μ.real B))) :
    ∀ A B, MeasurableSet A → MeasurableSet B → Tendsto (fun n : ℕ => μ.real (A ∩ (T^[n]) ⁻¹' B))
        atTop (𝓝 (μ.real A * μ.real B)) := by
  intro A B hA hB
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  obtain ⟨U,hU,ua⟩ := approx A hA (ε/6) (by linarith)
  obtain ⟨V,hV,vb⟩ := approx B hB (ε/6) (by linarith)
  have mU := meas U hU
  have mV := meas V hV
  have t := (Metric.tendsto_nhds.mp (mix U hU V hV)) (ε/6) (by linarith)
  filter_upwards [t] with n hn
  rw [Real.dist_eq] at hn ⊢
  let F := T^[n]
  have pf : MeasurePreserving F μ μ := p.iterate n
  have diff : (U ∩ F ⁻¹' V) ∆ (A ∩ F ⁻¹' B) ⊆ (U ∆ A) ∪ F ⁻¹' (V ∆ B) := by
    intro x; simp only [mem_symmDiff,mem_inter_iff,mem_preimage,mem_union]; tauto
  have bound := (abs_measureReal_sub_le_measureReal_symmDiff (μ:=μ)
    (mU.inter (mV.preimage pf.measurable)).nullMeasurableSet
    (hA.inter (hB.preimage pf.measurable)).nullMeasurableSet).trans
    ((measureReal_mono (μ:=μ) diff).trans (measureReal_union_le _ _))
  rw [pf.measureReal_preimage (mV.symmDiff hB).nullMeasurableSet] at bound
  have da := abs_measureReal_sub_le_measureReal_symmDiff (μ:=μ) mU.nullMeasurableSet hA.nullMeasurableSet
  have db := abs_measureReal_sub_le_measureReal_symmDiff (μ:=μ) mV.nullMeasurableSet hB.nullMeasurableSet
  have product : |μ.real U*μ.real V - μ.real A*μ.real B| ≤ μ.real (U ∆ A)+μ.real (V ∆ B) := by
    have e : μ.real U*μ.real V - μ.real A*μ.real B = (μ.real U-μ.real A)*μ.real V + μ.real A*(μ.real V-μ.real B) := by ring
    rw [e]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg measureReal_nonneg,abs_of_nonneg measureReal_nonneg]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one).trans da)
      ((mul_le_of_le_one_left (abs_nonneg _) measureReal_le_one).trans db)
  change |μ.real (U ∩ F ⁻¹' V)-μ.real U*μ.real V|<ε/6 at hn
  change |μ.real (A ∩ F ⁻¹' B)-μ.real A*μ.real B|<ε
  obtain ⟨h1,h2⟩ := abs_le.mp bound
  obtain ⟨h3,h4⟩ := abs_lt.mp hn
  obtain ⟨h5,h6⟩ := abs_le.mp product
  apply abs_lt.mpr; constructor <;> linarith

end MixingExtension
end

noncomputable section
namespace MixingExtension
open MeasureTheory Set Filter
open scoped Topology symmDiff
open OMA.S_mo_452181
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]
variable (T : X → X) (hT : Continuous T) (μ : ProbabilityMeasure X)
  (inv : MeasurePreserving T (μ:Measure X) μ)

include inv in
theorem lawMix (hm : IsMixing T (μ:Measure X)) :
    IsMixing shift (law T hT μ : Measure (Path X)) := by
  let ν : Measure (Path X) := law T hT μ
  let D := measurableCylinders (fun _ : ℤ => X)
  apply mixApprox ν shift (shiftPres T hT μ inv) D (fun _ h => MeasurableSet.of_mem_measurableCylinders h)
  · intro s hs ε hp
    have hu : (univ : Set (Path X)) ∈ D := univ_mem_measurableCylinders _
    obtain ⟨B,hB,h⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ:=ν)
      isSetRing_measurableCylinders ⟨{univ},countable_singleton _,Set.singleton_subset_iff.mpr hu,by simp⟩
      generateFrom_measurableCylinders.symm hs (ENNReal.ofReal_pos.mpr hp)
    refine ⟨B,hB,?_⟩
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr h |>.trans_le (by simp [hp.le])
  · rintro a ha b hb
    obtain ⟨I,A,ma,rfl⟩ := (mem_measurableCylinders a).mp ha
    obtain ⟨J,B,mb,rfl⟩ := (mem_measurableCylinders b).mp hb
    obtain ⟨k,hk⟩ := chooseBuffer (Sum.elim (fun i : I => (i:ℤ)) (fun j : J => (j:ℤ)))
    have mI (i : I) := hk (.inl i)
    have mJ (j : J) := hk (.inr j)
    let f := coords (X:=X) (fun i : I => (i:ℤ)) ∘ traj T k
    let g := coords (X:=X) (fun i : J => (i:ℤ)) ∘ traj T k
    have e := hm (ma.preimage ((ccoords _).comp (ctraj hT k)).measurable : MeasurableSet (f ⁻¹' A))
      (mb.preimage ((ccoords _).comp (ctraj hT k)).measurable : MeasurableSet (g ⁻¹' B))
    simp only [Measure.real,ν,cyl_single T hT μ inv k mI A ma,cyl_single T hT μ inv k mJ B mb,
      cyl_pair T hT μ inv A B ma mb k mI mJ]
    exact e

include inv in
theorem marginal (A : Set X) (hA : MeasurableSet A) :
    (law T hT μ : Measure (Path X)).real ((fun x => x 0) ⁻¹' A) = (μ:Measure X).real A := by
  let j : Unit → ℤ := fun _ => 0
  have h := blockEval T hT μ inv j 0 (by simp [j]) ((fun w => w ()) ⁻¹' A) (hA.preimage (measurable_pi_apply _))
  have r : (coords j ∘ traj T 0) ⁻¹' ((fun w => w ()) ⁻¹' A) = A := by ext x; simp [coords,j,traj]
  rw [r] at h
  exact congrArg ENNReal.toReal h

end MixingExtension
end

namespace MixingExtension
open MeasureTheory Set Filter
open scoped Topology
open OMA.S_mo_452181
theorem factorStep : OMA.R_mo_452181_R1.H2 := by
  intro X _ _ _ _ _ μ _ T hT inv hm
  let P : ProbabilityMeasure X := ⟨μ,inferInstance⟩
  let ν : Measure (Path X) := law T hT P
  let ev (x : Path X) := x 0
  have mev : Measurable ev := measurable_pi_apply _
  refine ⟨Path X,inferInstance,ν,inferInstance,shift,ev,shiftPres T hT P inv,lawMix T hT P inv hm,⟨mev,?_⟩,?_⟩
  · apply Measure.ext
    intro A hA
    rw [Measure.map_apply mev hA]
    have h := marginal T hT P inv A hA
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h
  · let j : Fin 2 → ℤ := ![0,1]
    let E := {w : Fin 2 → X | w 1 ≠ T (w 0)}
    have mE : MeasurableSet E := (measurableSet_eq_fun (measurable_pi_apply 1)
      (inv.measurable.comp (measurable_pi_apply 0))).compl
    have e := blockEval T hT P inv j 0 (fun i => by fin_cases i <;> simp [j]) E mE
    have ids : (coords j ∘ traj T 0) ⁻¹' E = ∅ := by
      ext x; simp [coords,traj,E,j]
    rw [ids,measure_empty] at e
    rw [ae_iff]
    exact e
end MixingExtension
theorem OMA.solution : OMA.R_mo_452181_R1.H2 := MixingExtension.factorStep
