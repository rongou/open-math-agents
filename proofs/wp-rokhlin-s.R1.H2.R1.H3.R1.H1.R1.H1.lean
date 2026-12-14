import OMAReductions.R_wp_rokhlin_s_R1_H2_R1_H3_R1_H1_R1
/- Adapted from OpenAI, openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
Apache-2.0. The construction is q32 in OAI.Dynamics.MultipleMixing.WeakLimits. -/
namespace RecoveryRokhlin
noncomputable section
namespace Rokhlin
namespace ArrayObjects
open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Topology BigOperators
section
universe u
structure StandardSpace where
  α : Type u
  measurableSpace : MeasurableSpace α
  standardBorel : @StandardBorelSpace α measurableSpace
  nonempty : Nonempty α

instance : CoeSort StandardSpace (Type u) := ⟨StandardSpace.α⟩
instance (S : StandardSpace) : MeasurableSpace S := S.measurableSpace
instance (S : StandardSpace) : StandardBorelSpace S := S.standardBorel
instance (S : StandardSpace) : Nonempty S := S.nonempty

abbrev q0 (I : Type u) (n : ℕ) := Fin n → I
abbrev q1 (I Y : Type u) (n : ℕ) := q0 I n → Y

def q2 {I Y Z : Type u} (f : Y → Z) (n : ℕ) : q1 I Y n → q1 I Z n :=
  fun y v => f (y v)

def q3 {I Y : Type u} (n : ℕ) (a : Fin (n + 1)) (i : I) :
    q1 I Y (n + 1) → q1 I Y n := fun y v => y (a.insertNth i v)

def q4 {I Y : Type u} (n : ℕ) (J : Finset I) :
    q1 I Y (n + 1) → (j : J) → q1 I Y n :=
  fun y j => q3 n (Fin.last n) j y

def q5 (I Y : Type u) [MeasurableSpace Y] : q1 I Y 0 ≃ᵐ Y where
  toFun y := y Fin.elim0
  invFun y := fun _ => y
  left_inv y := by funext v; exact congrArg y (Subsingleton.elim _ _)
  right_inv _ := rfl
  measurable_toFun := measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.mpr (fun _ => measurable_id)

lemma q6 {I Y Z : Type u}
    [MeasurableSpace Y] [MeasurableSpace Z] {f : Y → Z} (hf : Measurable f) (n : ℕ) :
    Measurable (q2 (I := I) f n) :=
  measurable_pi_iff.mpr (fun _ => hf.comp (measurable_pi_apply _))

lemma q7 {I Y : Type u} [MeasurableSpace Y]
    (n : ℕ) (a : Fin (n + 1)) (i : I) : Measurable (q3 (Y := Y) n a i) :=
  measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)

lemma q8 {I Y : Type u} [MeasurableSpace Y]
    (n : ℕ) (J : Finset I) : Measurable (q4 (Y := Y) n J) :=
  measurable_pi_iff.mpr (fun _ => q7 _ _ _)

@[simp] lemma amap_id {I Y : Type u} (n : ℕ) : q2 (I := I) (id : Y → Y) n = id := rfl
@[simp] lemma amap_comp {I X Y Z : Type u} (g : Y → Z) (f : X → Y) (n : ℕ) :
    q2 (I := I) (g ∘ f) n = q2 g n ∘ q2 f n := rfl
@[simp] lemma plane_amap {I Y Z : Type u} (f : Y → Z) (n : ℕ)
    (a : Fin (n + 1)) (i : I) :
    q3 n a i ∘ q2 f (n + 1) = q2 f n ∘ q3 n a i := rfl

variable (I : Type u) [Fintype I]

structure InitialLaws (X : StandardSpace.{u}) (T : X ≃ᵐ X) where
  law : (n : ℕ) → Measure (q1 I X n)
  probability : ∀ n, IsProbabilityMeasure (law n)
  invariant : ∀ n, MeasurePreserving (q2 T n) (law n) (law n)
  consistent : ∀ n (a : Fin (n + 1)) i,
    (law (n + 1)).map (q3 n a i) = law n
  proper : ∀ n (J : Finset I), J ≠ Finset.univ →
    (law (n + 1)).map (q4 n J) = Measure.pi (fun _ : J => law n)




end
universe u
variable {I : Type u} {X : Type u} [TopologicalSpace X]

def q9 (T : X ≃ₜ X) (d : I → ℕ) (n : ℕ) : q1 I X n → q1 I X (n+1) :=
  fun y v => (T^[d (v 0)]) (y (fun j => v j.succ))

lemma q10 (T : X ≃ₜ X) (d : I → ℕ) (n : ℕ) :
    Continuous (q9 T d n) :=
  continuous_pi fun _v => (T.continuous.iterate _).comp (continuous_apply _)

lemma q11 {Y : Type u} [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) (n : ℕ) : Continuous (q2 (I := I) f n) :=
  continuous_pi fun _ => hf.comp (continuous_apply _)

lemma q12 (n : ℕ) (a : Fin (n+1)) (i : I) :
    Continuous (q3 (Y := X) n a i) := continuous_pi fun _ => continuous_apply _

lemma q13 (n : ℕ) (J : Finset I) :
    Continuous (q4 (Y := X) n J) := continuous_pi fun _ => q12 _ _ _

omit [TopologicalSpace X] in
lemma q14 (f : X → X) (m n : ℕ) :
    q2 (I := I) (f^[m]) n = (q2 f n)^[m] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ,amap_comp,ih,Function.iterate_succ]

lemma q15 (T : X ≃ₜ X) (d : I → ℕ) (n : ℕ) (i : I) :
    q3 n 0 i ∘ q9 T d n = q2 (T^[d i]) n := by
  funext y v
  simp [q3,q9,q2,Fin.insertNth_zero']

lemma q16 (T : X ≃ₜ X) (d : I → ℕ) (n : ℕ)
    (a : Fin (n+1)) (i : I) :
    q3 (n+1) a.succ i ∘ q9 T d (n+1) =
      q9 T d n ∘ q3 n a i := by
  funext y v
  have hv : v = Fin.cons (v 0) (fun j => v j.succ) := by
    ext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  conv_lhs => simp only [Function.comp_apply,q3,q9]
  rw [hv,Fin.insertNth_succ_cons]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rfl

lemma q17 (T : X ≃ₜ X) (d : I → ℕ) (n : ℕ) (J : Finset I) :
    q4 (n+1) J ∘ q9 T d (n+1) =
      (fun z j => q9 T d n (z j)) ∘ q4 n J := by
  funext y j
  exact congrFun (q16 T d n (Fin.last n) j) y

section ContinuousPush
variable {A B C : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]

def q18 (f : A → B) (hf : Continuous f) (μ : ProbabilityMeasure A) : ProbabilityMeasure B :=
  let _ : AEMeasurable f (μ : Measure A) := hf.measurable.aemeasurable
  μ.map hf.measurable.aemeasurable
lemma q19 (f : A → B) (hf : Continuous f) :
    Continuous (q18 f hf) := ProbabilityMeasure.continuous_map hf
lemma q20 (f : A → B) (hf : Continuous f) (g : B → C) (hg : Continuous g)
    (μ : ProbabilityMeasure A) :
    q18 g hg (q18 f hf μ) = q18 (g ∘ f) (hg.comp hf) μ := by
  apply Subtype.ext
  exact Measure.map_map hg.measurable hf.measurable
lemma q21 (μ : ProbabilityMeasure A) : q18 id continuous_id μ = μ := by
  apply Subtype.ext
  exact Measure.map_id

lemma q22 {J : Type*} [Fintype J] [SecondCountableTopology A] [SecondCountableTopology B] (f : J → A → B)
    (hf : ∀ j, Continuous (f j)) (ν : J → ProbabilityMeasure A) :
    q18 (fun z : J → A => fun j => f j (z j))
      (continuous_pi fun j => (hf j).comp (continuous_apply j)) (ProbabilityMeasure.pi ν) =
      ProbabilityMeasure.pi (fun j => q18 (f j) (hf j) (ν j)) := by
  apply Subtype.ext
  exact Measure.pi_map_pi (fun j => (hf j).measurable.aemeasurable)
end ContinuousPush

variable [Fintype I] [CompactSpace X] [T2Space X] [SecondCountableTopology X] [MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]
variable (T : X ≃ₜ X) (d : ℕ → I → ℕ) (U : Ultrafilter ℕ) (μ : ProbabilityMeasure X)

def q23 : (n : ℕ) → ProbabilityMeasure (q1 I X n)
  | 0 => q18 (fun x _ => x) (continuous_pi fun _ => continuous_id) μ
  | n+1 => (U.map (fun b => q18 (q9 T (d b) n)
      (q10 T (d b) n) (q23 n))).lim

omit [MetrizableSpace X] in
lemma q24 (n : ℕ) :
    Tendsto (fun b => q18 (q9 T (d b) n)
      (q10 T (d b) n) (q23 T d U μ n)) U
      (𝓝 (q23 T d U μ (n+1))) :=
  (U.map _).le_nhds_lim

omit [Fintype I] [CompactSpace X] [T2Space X] [SecondCountableTopology X] [MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X] in
lemma q25 (b : ℕ) (n : ℕ) :
    q2 T (n+1) ∘ q9 T (d b) n = q9 T (d b) n ∘ q2 T n := by
  funext y v
  exact Function.Commute.iterate_right (Function.Commute.refl (T : X → X)) _ _

lemma q26 (hμ : MeasurePreserving T μ μ) (n : ℕ) :
    q18 (q2 T n) (q11 T.continuous n) (q23 T d U μ n) =
      q23 T d U μ n := by
  induction n with
  | zero =>
    apply Subtype.ext
    change (Measure.map (fun x _ => x) μ).map (q2 T 0) = Measure.map (fun x _ => x) μ
    rw [Measure.map_map (q6 T.measurable 0) (show Measurable (fun x : X => fun _ : q0 I 0 => x) from measurable_pi_iff.mpr fun _ => measurable_id)]
    change μ.toMeasure.map ((fun x _ => x) ∘ T) = _
    rw [←Measure.map_map (show Measurable (fun x : X => fun _ : q0 I 0 => x) from measurable_pi_iff.mpr fun _ => measurable_id) T.measurable,hμ.map_eq]
  | succ n ih =>
    have h := (q19 (q2 T (n+1)) (q11 T.continuous _)).tendsto
      (q23 T d U μ (n+1)) |>.comp (q24 T d U μ n)
    have he (b : ℕ) : q18 (q2 T (n+1)) (q11 T.continuous _)
        (q18 (q9 T (d b) n) (q10 T (d b) n)
          (q23 T d U μ n)) =
        q18 (q9 T (d b) n) (q10 T (d b) n)
          (q23 T d U μ n) := by
      simp only [q20, q25]
      rw [←q20 (q2 T n) (q11 T.continuous n)
        (q9 T (d b) n) (q10 T (d b) n),ih]
    exact tendsto_nhds_unique h ((q24 T d U μ n).congr fun b => (he b).symm)

lemma q27 (hμ : MeasurePreserving T μ μ) (n m : ℕ) :
    q18 (q2 (T^[m]) n) (q11 (T.continuous.iterate m) n)
      (q23 T d U μ n) = q23 T d U μ n := by
  apply Subtype.ext
  have h : MeasurePreserving (q2 (I := I) T n) (q23 T d U μ n : Measure (q1 I X n)) (q23 T d U μ n : Measure (q1 I X n)) :=
    ⟨(q11 T.continuous n).measurable,
      congrArg Subtype.val (q26 T d U μ hμ n)⟩
  change (q23 T d U μ n : Measure (q1 I X n)).map (q2 (T^[m]) n) = _
  rw [q14]
  exact (h.iterate m).map_eq

lemma q28 (hμ : MeasurePreserving T μ μ) (n : ℕ)
    (a : Fin (n+1)) (i : I) :
    q18 (q3 n a i) (q12 n a i) (q23 T d U μ (n+1)) =
      q23 T d U μ n := by
  induction n with
  | zero =>
    have h := (q19 (q3 0 a i) (q12 0 a i)).tendsto
      (q23 T d U μ 1) |>.comp (q24 T d U μ 0)
    have he (b : ℕ) : q18 (q3 0 a i) (q12 0 a i)
        (q18 (q9 T (d b) 0) (q10 T (d b) 0)
          (q23 T d U μ 0)) = q23 T d U μ 0 := by
      have ha : a = 0 := by apply Fin.ext; omega
      subst a
      simpa only [q20,q15] using
        q27 T d U μ hμ 0 (d b i)
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun b => (he b).symm)
  | succ n ih =>
    induction a using Fin.cases with
    | zero =>
      have h := (q19 (q3 (n+1) 0 i) (q12 _ _ _)).tendsto
        (q23 T d U μ (n+2)) |>.comp (q24 T d U μ (n+1))
      have he (b : ℕ) : q18 (q3 (n+1) 0 i) (q12 _ _ _)
          (q18 (q9 T (d b) (n+1)) (q10 T (d b) (n+1))
            (q23 T d U μ (n+1))) = q23 T d U μ (n+1) := by
        simpa only [q20,q15] using
          q27 T d U μ hμ (n+1) (d b i)
      exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun b => (he b).symm)
    | succ a =>
      have h := (q19 (q3 (n+1) a.succ i) (q12 _ _ _)).tendsto
        (q23 T d U μ (n+2)) |>.comp (q24 T d U μ (n+1))
      have he (b : ℕ) : q18 (q3 (n+1) a.succ i) (q12 _ _ _)
          (q18 (q9 T (d b) (n+1)) (q10 T (d b) (n+1))
            (q23 T d U μ (n+1))) =
          q18 (q9 T (d b) n) (q10 T (d b) n)
            (q23 T d U μ n) := by
        simp only [q20,q16]
        rw [←q20 (q3 n a i) (q12 n a i)
          (q9 T (d b) n) (q10 T (d b) n),ih a]
      exact tendsto_nhds_unique h ((q24 T d U μ n).congr fun b => (he b).symm)

lemma q29
    (hproper : ∀ J : Finset I, J ≠ Finset.univ →
      Tendsto (fun b => q18 (q4 0 J) (q13 0 J)
        (q18 (q9 T (d b) 0) (q10 T (d b) 0)
          (q23 T d U μ 0))) U
        (𝓝 (ProbabilityMeasure.pi (fun _ : J => q23 T d U μ 0))))
    (n : ℕ) (J : Finset I) (hJ : J ≠ Finset.univ) :
    q18 (q4 n J) (q13 n J) (q23 T d U μ (n+1)) =
      ProbabilityMeasure.pi (fun _ : J => q23 T d U μ n) := by
  induction n with
  | zero =>
    exact tendsto_nhds_unique
      ((q19 (q4 0 J) (q13 0 J)).tendsto
        _ |>.comp (q24 T d U μ 0)) (hproper J hJ)
  | succ n ih =>
    have h := (q19 (q4 (n+1) J) (q13 _ _)).tendsto
      (q23 T d U μ (n+2)) |>.comp (q24 T d U μ (n+1))
    have he (b : ℕ) : q18 (q4 (n+1) J) (q13 _ _)
        (q18 (q9 T (d b) (n+1)) (q10 T (d b) (n+1))
          (q23 T d U μ (n+1))) =
        ProbabilityMeasure.pi (fun _ : J => q18 (q9 T (d b) n)
          (q10 T (d b) n) (q23 T d U μ n)) := by
      simp only [q20,q17]
      rw [←q20 (q4 n J) (q13 n J)
        (fun z j => q9 T (d b) n (z j))
        (continuous_pi fun j => (q10 T (d b) n).comp (continuous_apply j)),ih]
      exact q22 _ (fun _ => q10 T (d b) n) _
    have hp := (ProbabilityMeasure.continuous_pi (α := fun _ : J => q1 I X (n+1))).tendsto
      (fun _ : J => q23 T d U μ (n+1)) |>.comp
        (tendsto_pi_nhds.mpr (fun _ : J => q24 T d U μ n))
    exact tendsto_nhds_unique h (hp.congr fun b => (he b).symm)

end ArrayObjects

section
open MeasureTheory Filter Set
open scoped Topology BigOperators
variable {I X : Type*} [Fintype I] [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]

lemma q30 (ρ : ℕ → ProbabilityMeasure (I → X))
    (μ : I → ProbabilityMeasure X)
    (h : ∀ s : I → Set X, (∀ i, MeasurableSet (s i)) →
      Tendsto (fun n => (ρ n : Measure (I → X)) (Set.pi Set.univ s)) atTop
        (𝓝 (∏ i, (μ i : Measure X) (s i)))) :
    Tendsto ρ atTop (𝓝 (ProbabilityMeasure.pi μ)) := by
  apply isPiSystem_pi.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨s,hs,rfl⟩
    exact MeasurableSet.univ_pi fun i => hs i (mem_univ i)
  · intro u hu x hx
    obtain ⟨s,hs,hsub⟩ := isOpen_pi_iff'.mp hu x hx
    refine ⟨Set.pi Set.univ s,⟨s,fun i _ => (hs i).1.measurableSet,rfl⟩,?_,hsub⟩
    exact set_pi_mem_nhds Set.finite_univ fun i _ => (hs i).1.mem_nhds (hs i).2
  · rintro _ ⟨s,hs,rfl⟩
    have hh := h s (fun i => hs i (mem_univ i))
    have he : (∏ i, (μ i : Measure X) (s i)) =
        (ProbabilityMeasure.pi μ : Measure (I → X)) (Set.pi Set.univ s) := by
      exact (Measure.pi_pi _ _).symm
    rw [he] at hh
    exact (ENNReal.tendsto_toNNReal (measure_ne_top _ _)).comp hh
end

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Topology BigOperators
namespace ArrayObjects
universe u
variable {I : Type u} [Fintype I] [retained15 : DecidableEq I]
    {X : StandardSpace.{u}} [TopologicalSpace X] [retained16 : CompactSpace X] [retained17 : T2Space X]
    [SecondCountableTopology X] [retained18 : MetrizableSpace X] [BorelSpace X]
    (T : X ≃ₜ X) (d : ℕ → I → ℕ) (μ : ProbabilityMeasure X)

include retained15 retained16 retained17 retained18 in
lemma q31
    (hrect : ∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set X,
      (∀ j, MeasurableSet (s j)) → Tendsto
        (fun b => (μ : Measure X) (⋂ j : J, (T^[d b j]) ⁻¹' s j)) atTop
        (𝓝 (∏ j : J, (μ : Measure X) (s j))))
    (J : Finset I) (hJ : J ≠ Finset.univ) :
    Tendsto (fun b => q18 (q4 0 J) (q13 0 J)
      (q18 (q9 T (d b) 0) (q10 T (d b) 0)
        (q23 T d (Ultrafilter.of atTop) μ 0))) (↑(Ultrafilter.of (atTop : Filter ℕ)))
      (𝓝 (ProbabilityMeasure.pi (fun _ : J => q23 T d (Ultrafilter.of atTop) μ 0))) := by
  let _ := retained15
  let _ := retained16
  let _ := retained17
  let _ := retained18
  let ρ : ℕ → ProbabilityMeasure (J → X) := fun b =>
    q18 (fun x j => (T^[d b j]) x)
      (continuous_pi fun j => T.continuous.iterate (d b j)) μ
  have hρ : Tendsto ρ atTop (𝓝 (ProbabilityMeasure.pi (fun _ : J => μ))) := by
    apply Rokhlin.q30
    intro s hs
    convert hrect J hJ s hs using 1
    ext b
    change ((μ : Measure X).map (fun x => fun j : J => (T^[d b j]) x)) (Set.pi Set.univ s) = _
    rw [Measure.map_apply (show Measurable (fun x : X => fun j : J => (T^[d b j]) x) from
      (continuous_pi fun j : J => T.continuous.iterate (d b j)).measurable)
      (MeasurableSet.univ_pi hs)]
    congr 1
    ext x
    simp
  have hpush := (q19
    (fun z : J → X => fun j : J => fun _ : q0 I 0 => z j)
    (continuous_pi fun j => continuous_pi fun _ => continuous_apply j)).tendsto
      (ProbabilityMeasure.pi (fun _ : J => μ)) |>.comp hρ
  have he : q18 (fun z : J → X => fun j : J => fun _ : q0 I 0 => z j)
      (continuous_pi fun j => continuous_pi fun _ => continuous_apply j)
      (ProbabilityMeasure.pi (fun _ : J => μ)) =
      ProbabilityMeasure.pi (fun _ : J => q23 T d (Ultrafilter.of atTop) μ 0) := by
    exact q22 (fun _ : J => fun x : X => fun _ : q0 I 0 => x)
      (fun _ => continuous_pi fun _ => continuous_id) (fun _ => μ)
  rw [he] at hpush
  have he' (b : ℕ) : q18
      (fun z : J → X => fun j : J => fun _ : q0 I 0 => z j)
      (continuous_pi fun j => continuous_pi fun _ => continuous_apply j) (ρ b) =
      q18 (q4 0 J) (q13 0 J)
        (q18 (q9 T (d b) 0) (q10 T (d b) 0)
          (q23 T d (Ultrafilter.of atTop) μ 0)) := by
    simp only [ρ,q23,q20]
    rfl
  exact (hpush.congr he').mono_left (Ultrafilter.of_le atTop)

variable (hμ : MeasurePreserving T μ μ)
    (hrect : ∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set X,
      (∀ j, MeasurableSet (s j)) → Tendsto
        (fun b => (μ : Measure X) (⋂ j : J, (T^[d b j]) ⁻¹' s j)) atTop
        (𝓝 (∏ j : J, (μ : Measure X) (s j))))

def q32 : InitialLaws I X T.toMeasurableEquiv where
  law n := q23 T d (Ultrafilter.of atTop) μ n
  probability _ := inferInstance
  invariant n := ⟨(q11 T.continuous n).measurable,
    congrArg Subtype.val (q26 T d (Ultrafilter.of atTop) μ hμ n)⟩
  consistent n a i := congrArg Subtype.val (q28 T d (Ultrafilter.of atTop) μ hμ n a i)
  proper n J hJ := congrArg Subtype.val (q29 T d (Ultrafilter.of atTop) μ
    (q31 T d μ hrect) n J hJ)

lemma q33 : ((q32 T d μ hμ hrect).law 0).map (q5 I X) = μ := by
  change ((μ : Measure X).map (fun x _ => x)).map (q5 I X) = μ
  rw [Measure.map_map (q5 I X).measurable (show Measurable (fun x : X => fun _ : q0 I 0 => x) from measurable_pi_iff.mpr fun _ => measurable_id)]
  exact Measure.map_id

lemma q34 (f : I → C(X,ℝ)) (δ : ℝ)
    (hc : ∀ b, δ ≤ ∫ x, ∏ i, f i ((T^[d b i]) x) ∂(μ : Measure X)) :
    δ ≤ ∫ y, ∏ i, f i (q5 I X (q3 0 0 i y))
      ∂(q32 T d μ hμ hrect).law 1 := by
  let F : C(q1 I X 1,ℝ) := ⟨fun y => ∏ i, f i (q5 I X (q3 0 0 i y)),
    continuous_finsetProd _ (fun i _ => (f i).continuous.comp (continuous_apply _))⟩
  have h := (ProbabilityMeasure.continuous_integral_continuousMap F).tendsto
    (q23 T d (Ultrafilter.of atTop) μ 1) |>.comp
      (q24 T d (Ultrafilter.of atTop) μ 0)
  apply ge_of_tendsto h
  apply Eventually.of_forall
  intro b
  change δ ≤ ∫ y, F y ∂(((μ : Measure X).map (fun x _ => x)).map (q9 T (d b) 0))
  rw [Measure.map_map (q10 T (d b) 0).measurable
    (show Measurable (fun x : X => fun _ : q0 I 0 => x) from measurable_pi_iff.mpr fun _ => measurable_id),
    integral_map ((q10 T (d b) 0).measurable.comp
      (show Measurable (fun x : X => fun _ : q0 I 0 => x) from measurable_pi_iff.mpr fun _ => measurable_id)).aemeasurable F.continuous.measurable.aestronglyMeasurable]
  exact hc b


end ArrayObjects
end Rokhlin
end
end RecoveryRokhlin

open RecoveryRokhlin.Rokhlin.ArrayObjects MeasureTheory Filter TopologicalSpace
open scoped Topology BigOperators

theorem OMA.solution : OMA.R_wp_rokhlin_s_R1_H2_R1_H3_R1_H1_R1.H1 := by
  classical
  intro X I _ _ _ _ _ _ _ _ μ _ S hp d hr f δ hc
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  haveI : Nonempty X := nonempty_of_isProbabilityMeasure μ
  haveI : StandardBorelSpace X := inferInstance
  let Y : StandardSpace := ⟨X,inferInstance,inferInstance,inferInstance⟩
  let T : Y ≃ₜ Y := S
  let ν : ProbabilityMeasure Y := ⟨μ,inferInstance⟩
  let base := q32 T d ν hp hr
  let L : (n : ℕ) → ProbabilityMeasure (q1 I X n) := fun n => ⟨base.law n,base.probability n⟩
  refine ⟨L,q33 T d ν hp hr,base.invariant,base.consistent,base.proper,?_⟩
  have hb := q34 T d ν hp hr f δ hc
  convert hb using 1
  apply integral_congr_ae
  filter_upwards with y
  apply Finset.prod_congr rfl
  intro i _
  congr 2
  funext k
  fin_cases k
  rfl
