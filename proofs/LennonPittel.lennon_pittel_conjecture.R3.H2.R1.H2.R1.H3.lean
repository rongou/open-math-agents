import OMAReductions.R_LennonPittel_lennon_pittel_conjecture_R3_H2_R1_H2_R1
import Mathlib
abbrev Fs:=Finset
abbrev Zm:=ZMod
abbrev Ms:=Multiset
abbrev ztM := StableMarriage.Matching
abbrev ztP := StableMarriage.Profile
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CompLP
variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
theorem kP (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ),Function.Injective (x : Fin n->ℝ):=by
  let law : Measure (Fin n->ℝ):=Measure.pi fun _ : Fin n ↦ μ
  have hind : iIndepFun (fun i (x : Fin n->ℝ) ↦ x i) law:=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ _ ↦ hij
  have hi:=(measurable_pi_apply i : Measurable (fun x : Fin n->ℝ ↦ x i))
  have hj:=(measurable_pi_apply j : Measurable (fun x : Fin n->ℝ ↦ x j))
  have pz : law.map (fun x ↦ (x i,x j)) = μ.prod μ:=
    ((indepFun_iff_map_prod_eq_prod_map_map hi.aemeasurable hj.aemeasurable).1
      (hind.indepFun hij)).trans
        (congrArg₂ Measure.prod (measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq
          (measurePreserving_eval (fun _ : Fin n ↦ μ) j).map_eq)
  let diagonal : Set (ℝ × ℝ):={z | z.1 = z.2}
  have hd : MeasurableSet diagonal:=measurableSet_eq_fun measurable_fst measurable_snd
  have rK : (μ.prod μ) diagonal = 0:=by
    rw [Measure.prod_apply hd]
    have qd (u : ℝ) : Prod.mk u ⁻¹' diagonal = {u}:=
      Set.ext fun _ ↦ eq_comm
    simp [qd]
  have sx : law {x | x i = x j} = 0:=by
    rw [← pz,Measure.map_apply (hi.prodMk hj) hd] at rK
    exact rK
  exact ae_iff.2 (by simpa [hij] using sx)
end CompLP
end
section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace CompLP
variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [Fintype A] [Nonempty A]
noncomputable def uniformMarkLaw (A : Type*) [MeasurableSpace A] [Fintype A] [Nonempty A] :
    Measure A:=
  (PMF.uniformOfFintype A).toMeasure
instance uniformMarkLaw_isProbabilityMeasure : IsProbabilityMeasure (uniformMarkLaw A):=
  inferInstanceAs (IsProbabilityMeasure (PMF.uniformOfFintype A).toMeasure)
noncomputable def markedLaw (P : Measure Ω) (E : Set (Ω × A)) : Measure (Ω × A):=
  ProbabilityTheory.cond (P.prod (uniformMarkLaw A)) E
theorem markedLaw_isProbabilityMeasure (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Set (Ω × A)} (ok : (P.prod (uniformMarkLaw A)) E ≠ 0) :
    IsProbabilityMeasure (markedLaw P E):=
  ProbabilityTheory.cond_isProbabilityMeasure ok
variable [MeasurableSingletonClass A]
section StableMarriage
open StableMarriage
scoped instance matchingMeasurableSpace (n : ℕ) : MeasurableSpace (ztM n):=⊤
scoped instance matchingDiscreteMeasurableSpace (n : ℕ) :
    DiscreteMeasurableSpace (ztM n):=
  ⟨fun _ ↦ trivial⟩
scoped instance profileDiscreteMeasurableSpace (n : ℕ) : DiscreteMeasurableSpace (ztP n):=
  ⟨fun _ ↦ trivial⟩
end StableMarriage
end CompLP
end
section
open Function MeasureTheory Set
namespace CompLP
noncomputable def g2 {n : ℕ} (x : Fin n->ℝ) : Fs ℝ:=
  Finset.univ.image x
theorem fP {n : ℕ} {x : Fin n->ℝ} (hx : Injective x) :
    (g2 x).card = n:=by
  rw [g2,Finset.card_image_of_injective _ hx,Finset.card_univ,Fintype.card_fin]
noncomputable def scoreEquiv {n : ℕ} (x : Fin n->ℝ) (hx : Injective x) :
    Fin n ≃ (g2 x : Set ℝ):=
  Equiv.ofBijective (fun i ↦ ⟨x i,Finset.mem_image_of_mem x (Finset.mem_univ i)⟩)
    ⟨fun _ _ h ↦ hx (congrArg Subtype.val h),fun y ↦
      let ⟨i,_,hi⟩:=Finset.mem_image.mp (show y.val ∈ Finset.univ.image x from y.property)
      ⟨i,Subtype.ext hi⟩⟩
noncomputable def c2 {n : ℕ} (x : Fin n->ℝ) : Equiv.Perm (Fin n):=by
  classical
  exact if h : Injective x then
    (scoreEquiv x h).trans ((g2 x).orderIsoOfFin (fP h)).symm.toEquiv
  else Equiv.refl _
theorem aW {n : ℕ} {x : Fin n->ℝ} (hx : Injective x) (i j : Fin n) :
    c2 x i < c2 x j ↔ x i < x j:=by
  classical
  unfold c2
  rw [dif_pos hx]
  exact ((g2 x).orderIsoOfFin (fP hx)).symm.lt_iff_lt
    (x:=scoreEquiv x hx i) (y:=scoreEquiv x hx j)
def gR {n : ℕ} (p : Equiv.Perm (Fin n)) : Set (Fin n->ℝ):=
  {x | ∀ i j,p i < p j->x i < x j}
theorem gH {n : ℕ} (p : Equiv.Perm (Fin n)) :
    MeasurableSet (gR p):=by
  unfold gR
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j ↦ ?_
  by_cases h : p i < p j
  · simpa only [h,true_implies] using
      (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j) :
        MeasurableSet {x : Fin n->ℝ | x i < x j})
  · simp [h]
theorem dz (n : ℕ) :
    MeasurableSet {x : Fin n->ℝ | Injective x}:=by
  unfold Injective
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j ↦ ?_
  by_cases h : i = j
  · simp [h]
  · exact ((measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j) :
      MeasurableSet {x : Fin n->ℝ | x i = x j}).compl).congr (by ext x; simp [h])
theorem jg {n : ℕ} {x : Fin n->ℝ} (hx : Injective x)
    (p : Equiv.Perm (Fin n)) : c2 x = p ↔ x ∈ gR p:=by
  constructor
  · rintro rfl i j hij
    exact (aW hx i j).mp hij
  · intro hp
    have rL : StrictMono (c2 x ∘ p.symm):=fun i j hij ↦
      (aW hx (p.symm i) (p.symm j)).mpr <|
        hp (p.symm i) (p.symm j) (by simpa using hij)
    apply Equiv.ext
    intro i
    simpa only [Function.comp_apply,Equiv.symm_apply_apply,id_eq] using
      le_antisymm (rL.le_id (p i)) (rL.id_le (p i))
theorem gr (n : ℕ) :
    @Measurable (Fin n->ℝ) (Equiv.Perm (Fin n)) inferInstance ⊤ c2:=by
  classical
  let : MeasurableSpace (Equiv.Perm (Fin n)):=⊤
  apply measurable_to_countable'
  intro p
  have pU : c2 ⁻¹' {p} =
      ({x : Fin n->ℝ | Injective x} ∩ gR p) ∪
        ({x : Fin n->ℝ | Injective x}ᶜ ∩ {x : Fin n->ℝ | Equiv.refl (Fin n) = p}):=by
    ext x
    by_cases hx : Injective x
    · simpa only [mem_preimage,mem_singleton_iff,mem_union,mem_inter_iff,mem_ofPred_eq,
        mem_compl_iff,hx,not_true_eq_false,true_and,false_and,or_false] using
          jg hx p
    · simp [c2,hx]
  rw [pU]
  exact ((dz n).inter (gH p)).union
    ((dz n).compl.inter (MeasurableSet.const _))
abbrev aa (n : ℕ):=(Fin n ⊕ Fin n)->Fin n->ℝ
noncomputable def au {n : ℕ} (x : aa n) : StableMarriage.Profile n:=
  ⟨fun m ↦ c2 (x (.inl m)),fun w ↦ c2 (x (.inr w))⟩
theorem bB (n : ℕ) : Measurable (@au n):=by
  let : MeasurableSpace (Equiv.Perm (Fin n)):=⊤
  let : DiscreteMeasurableSpace (Equiv.Perm (Fin n)):=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have qI (r : Fin n ⊕ Fin n) (p : Equiv.Perm (Fin n)) :
      MeasurableSet {x : aa n | c2 (x r) = p}:=
    ((gr n).comp (measurable_pi_apply r)) (measurableSet_singleton p)
  apply measurable_to_countable'
  rintro ⟨men,women⟩
  change MeasurableSet {x | au x = ⟨men,women⟩}
  simp only [au,StableMarriage.Profile.mk.injEq,funext_iff,Set.ofPred_and,
    Set.ofPred_forall]
  exact (MeasurableSet.iInter fun m ↦ qI (.inl m) (men m)).inter
    (MeasurableSet.iInter fun w ↦ qI (.inr w) (women w))
def cy {n : ℕ} (x : aa n) (μ : StableMarriage.Matching n)
    (m w : Fin n) : Prop:=
  μ m ≠ w /\ x (.inl m) w < x (.inl m) (μ m) /\ x (.inr w) m < x (.inr w) (μ.symm w)
def aG {n : ℕ} (x : aa n) (μ : StableMarriage.Matching n) : Prop:=
  ∀ m w,¬ cy x μ m w
theorem eq {n : ℕ} {x : aa n}
    (hx : ∀ r,Injective (x r)) (μ : StableMarriage.Matching n) (m w : Fin n) :
    StableMarriage.IsBlockingPair (au x) μ m w ↔ cy x μ m w:=by
  simp only [StableMarriage.IsBlockingPair,au,cy,
    aW (hx (.inl m)),aW (hx (.inr w))]
theorem bQ {n : ℕ} {x : aa n}
    (hx : ∀ r,Injective (x r)) (μ : StableMarriage.Matching n) :
    StableMarriage.IsStable (au x) μ ↔ aG x μ:=by
  simp only [StableMarriage.IsStable,aG,eq hx]
theorem bX {n : ℕ} (μ : StableMarriage.Matching n) :
    MeasurableSet {x : aa n | aG x μ}:=by
  have pB (r : Fin n ⊕ Fin n) (a : Fin n) : Measurable (fun x : aa n ↦ x r a):=
    (measurable_pi_apply a).comp (measurable_pi_apply r)
  unfold aG
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun m ↦ ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun w ↦ ?_
  by_cases h : μ m = w
  · simp [cy,h]
  · exact ((measurableSet_lt (pB (.inl m) w) (pB (.inl m) (μ m))).inter
      (measurableSet_lt (pB (.inr w) m) (pB (.inr w) (μ.symm w)))).compl.congr
        (Set.ext fun x ↦ by simp [cy,h])
end CompLP
end
section
open scoped BigOperators ENNReal CompLP
open MeasureTheory Set
namespace CompLP
noncomputable def a1 : Measure ℝ:=
  volume.restrict (Icc 0 1)
instance : IsProbabilityMeasure a1:=
  ⟨by simp [a1,Real.volume_Icc]⟩
instance : NullSingletonClass a1:=
  Measure.restrict.instNullSingletonClass _
noncomputable def aE (n : ℕ) : Measure (aa n):=
  Measure.pi fun _ : Fin n ⊕ Fin n ↦ Measure.pi fun _ : Fin n ↦ a1
instance (n : ℕ) : IsProbabilityMeasure (aE n):=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n ⊕ Fin n ↦
    Measure.pi fun _ : Fin n ↦ a1))
theorem dX (n : ℕ) :
    ∀ᵐ x ∂aE n,∀ r,Function.Injective (x r):=
  ae_all_iff.2 fun _ ↦ Measure.tendsto_eval_ae_ae.eventually (kP a1 n)
end CompLP
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal CompLP
namespace CompLP
variable {n : ℕ}
def cK (x : aa n) (μ : ztM n) (i : Fin n) : ℝ:=
  x (.inl i) (μ i)
def aI (x : aa n) (μ : ztM n) (j : Fin n) : ℝ:=
  x (.inr j) (μ.symm j)
def aO (x : aa n) (μ : ztM n) : ℝ:=
  ∑ j,aI x μ j
theorem dD (r : Fin n ⊕ Fin n) (i : Fin n) :
    Measurable (fun x : aa n ↦ x r i):=
  (measurable_pi_apply i).comp (measurable_pi_apply r)
theorem eW (μ : ztM n) (i : Fin n) :
    Measurable (fun x : aa n ↦ cK x μ i):=
  dD (.inl i) (μ i)
theorem dn (μ : ztM n) (j : Fin n) :
    Measurable (fun x : aa n ↦ aI x μ j):=
  dD (.inr j) (μ.symm j)
theorem cu (μ : ztM n) :
    Measurable (fun x : aa n ↦ aO x μ):=
  Finset.measurable_sum _ (fun j _ ↦ dn μ j)
theorem qD (n : ℕ) :
    ∀ᵐ x ∂aE n,∀ r i,x r i ∈ Ioo (0 : ℝ) 1:=by
  have hopen : ∀ᵐ t ∂a1,t ∈ Ioo (0 : ℝ) 1:=by
    rw [a1,← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  exact ae_all_iff.2 fun r ↦ ae_all_iff.2 fun i ↦
    (Measure.tendsto_eval_ae_ae (i:=r)
      (μ:=fun _ : Fin n ⊕ Fin n ↦ Measure.pi fun _ : Fin n ↦ a1)).eventually
      ((Measure.tendsto_eval_ae_ae (i:=i) (μ:=fun _ : Fin n ↦ a1)).eventually hopen)
end CompLP
end
section
open Filter MeasureTheory Set StableMarriage
open scoped ENNReal BigOperators Topology
namespace CompLP
end CompLP
end
section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace CompLP
end CompLP
end
section
open Set
open scoped BigOperators
namespace CompLP
variable {ι : Type*}
section FiniteRows
variable [Fintype ι] [DecidableEq ι]
end FiniteRows
section SuccessorMass
open MeasureTheory
open scoped ENNReal
end SuccessorMass
end CompLP
end
section
open StableMarriage
namespace CompLP
variable {n : ℕ}
def aV (p : ztP n) (μ : ztM n) (m w : Fin n) : Prop:=
  p.manRank m (μ m) < p.manRank m w /\ p.womanRank w m < p.womanRank w (μ.symm w)
abbrev iz {A B : Prop} (_ : A->B):=A
abbrev a4 (p : ztP n) (μ : ztM n) (m w : Fin n) : Prop:=
  iz (@MarkedLP.IsSuccessor.unique n p μ m w w)
theorem a4.mk {p : ztP n} {μ : ztM n} {m w : Fin n}
    (h₁ : aV p μ m w)
    (h₂ : ∀ w',aV p μ m w'->p.manRank m w ≤ p.manRank m w') :
    a4 p μ m w:=by
  constructor
  · exact h₁
  · exact h₂
theorem a4.eligible {p : ztP n} {μ : ztM n} {m w : Fin n}
    (h : a4 p μ m w) : aV p μ m w:=by
  obtain ⟨h₁,_⟩:=h
  exact h₁
theorem a4.min_rank {p : ztP n} {μ : ztM n} {m w : Fin n}
    (h : a4 p μ m w) :
    ∀ w',aV p μ m w'->p.manRank m w ≤ p.manRank m w':=by
  obtain ⟨_,h₂⟩:=h
  exact h₂
abbrev ab (p : ztP n) (μ : ztM n) (ρ : Equiv.Perm (Fin n)) : Prop:=
  iz (@MarkedLP.IsExposedRotation.womanRank_eliminate_le n p μ ρ)
theorem ab.mk {p : ztP n} {μ : ztM n} {ρ : Equiv.Perm (Fin n)}
    (h₁ : ρ.IsCycle) (h₂ : ∀ m,ρ m ≠ m->a4 p μ m (μ (ρ m))) :
    ab p μ ρ:=by
  constructor
  · exact h₁
  · exact h₂
theorem ab.isCycle {p : ztP n} {μ : ztM n} {ρ : Equiv.Perm (Fin n)}
    (h : ab p μ ρ) : ρ.IsCycle:=by
  obtain ⟨h₁,_⟩:=h
  exact h₁
theorem ab.successor {p : ztP n} {μ : ztM n} {ρ : Equiv.Perm (Fin n)}
    (h : ab p μ ρ) : ∀ m,ρ m ≠ m->a4 p μ m (μ (ρ m)):=by
  obtain ⟨_,h₂⟩:=h
  exact h₂
def af (μ : ztM n) (ρ : Equiv.Perm (Fin n)) : ztM n:=
  ρ.trans μ
@[simp] theorem eliminateRotation_apply (μ : ztM n) (ρ : Equiv.Perm (Fin n)) (m : Fin n) :
    af μ ρ m = μ (ρ m):=rfl
variable {p : ztP n} {μ : ztM n} {ρ : Equiv.Perm (Fin n)}
theorem a4.unique {m w w' : Fin n}
    (h : a4 p μ m w) (h' : a4 p μ m w') : w = w':=
  (p.manRank m).injective <| le_antisymm ((a4.min_rank h) w' (a4.eligible h')) ((a4.min_rank h') w (a4.eligible h))
theorem ab.manRank_lt_eliminate_of_moved (hρ : ab p μ ρ)
    {m : Fin n} (hm : ρ m ≠ m) :
    p.manRank m (μ m) < p.manRank m (af μ ρ m):=
  (a4.eligible ((ab.successor hρ) m hm)).1
theorem ab.womanRank_eliminate_le (hρ : ab p μ ρ) (w : Fin n) :
    p.womanRank w ((af μ ρ).symm w) ≤ p.womanRank w (μ.symm w):=
  let ⟨m,hm⟩:=(af μ ρ).surjective w
  have hle : p.womanRank (μ (ρ m)) m ≤ p.womanRank (μ (ρ m)) (ρ m):=
    if h : ρ m = m then
      (congrArg (p.womanRank (μ (ρ m))) h.symm).le
    else by
      simpa only [Equiv.symm_apply_apply] using (a4.eligible ((ab.successor hρ) m h)).2.le
  have oY : p.womanRank (af μ ρ m)
        ((af μ ρ).symm (af μ ρ m)) ≤
      p.womanRank (af μ ρ m) (μ.symm (af μ ρ m)):=by
    have rX : (af μ ρ).symm (μ (ρ m)) = m:=
      (af μ ρ).symm_apply_apply m
    simpa only [eliminateRotation_apply,rX,Equiv.symm_apply_apply] using hle
  hm ▸ oY
theorem ab.isStable_eliminate (hρ : ab p μ ρ)
    (hμ : IsStable p μ) : IsStable p (af μ ρ):=
  fun m w hb ↦
    have qc : p.womanRank w m < p.womanRank w (μ.symm w):=
      hb.2.2.trans_le (hρ.womanRank_eliminate_le w)
    have hne : μ m ≠ w:=fun h ↦ (ne_of_lt qc)
      (congrArg (p.womanRank w) ((μ.symm_apply_apply m).symm.trans (congrArg μ.symm h)))
    have pj : ¬ p.manRank m w < p.manRank m (μ m):=fun h ↦
      hμ m w ⟨hne,h,qc⟩
    if hm : ρ m = m then
      pj (by simpa only [eliminateRotation_apply,hm] using hb.2.1)
    else
      have ri : p.manRank m (μ m) < p.manRank m w:=
        lt_of_le_of_ne (le_of_not_gt pj) (fun he ↦ hne ((p.manRank m).injective he))
      (not_lt_of_ge ((a4.min_rank ((ab.successor hρ) m hm)) w ⟨ri,qc⟩)) hb.2.1
end CompLP
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace CompLP
abbrev az (n : ℕ):=Fin n × Fin n
abbrev al (n : ℕ):={q : az n // q.1 = q.2}->ℝ × ℝ
abbrev bM (n : ℕ):={q : az n // q.1 ≠ q.2}->ℝ × ℝ
def eM {n : ℕ} (μ : ztM n) : az n ≃ az n:=
  Equiv.prodCongr (Equiv.refl _) μ
def fg {n : ℕ} (μ : ztM n) : az n ≃ az n:=
  (eM μ).trans (Equiv.prodComm _ _)
def ix {n : ℕ} (μ : ztM n) :
    aa n ≃ᵐ (az n->ℝ × ℝ):=
  ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ Fin n->ℝ)).trans
    (((MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : az n ↦ ℝ) (eM μ).symm)).prodCongr
    ((MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : az n ↦ ℝ)
        (fg μ).symm)))).trans
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (az n)).symm
theorem fC {n : ℕ} (μ : ztM n) (x : aa n)
    (i j : Fin n) :
    ix μ x (i,j) = (x (.inl i) (μ j),x (.inr (μ j)) i):=by
  change ((MeasurableEquiv.piCongrLeft (fun _ : az n ↦ ℝ)
      (eM μ).symm) (fun q ↦ x (.inl q.1) q.2) (i,j),
    (MeasurableEquiv.piCongrLeft (fun _ : az n ↦ ℝ)
      (fg μ).symm) (fun q ↦ x (.inr q.1) q.2) (i,j)) = _
  simp [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast,
    eM,fg]
def aw {n : ℕ} (μ : ztM n) :
    aa n ≃ᵐ al n × bM n:=
  (ix μ).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : az n ↦ ℝ × ℝ)
      fun q ↦ q.1 = q.2)
def aL {n : ℕ} (d : al n) (i : Fin n) : ℝ × ℝ:=
  d ⟨(i,i),rfl⟩
theorem bq {n : ℕ} (μ : ztM n) (x : aa n)
    (i : Fin n) :
    aL (aw μ x).1 i = (x (.inl i) (μ i),x (.inr (μ i)) i):=
  fC μ x i i
theorem bZ {n : ℕ} (μ : ztM n) (x : aa n)
    (q : {q : az n // q.1 ≠ q.2}) :
    (aw μ x).2 q =
      (x (.inl q.val.1) (μ q.val.2),x (.inr (μ q.val.2)) q.val.1):=
  fC μ x q.val.1 q.val.2
end CompLP
end
section
open Filter MeasureTheory ProbabilityTheory Set StableMarriage
open scoped BigOperators ENNReal Topology
namespace CompLP
def gx {n : ℕ} (μ : ztM n) (x : aa n) : Fin n->ℝ:=
  fun j ↦ aI x μ (μ j)
theorem es {n : ℕ} (μ : ztM n) (x : aa n) :
    aO x μ = ∑ j,gx μ x j:=
  (Equiv.sum_comp μ (aI x μ)).symm
end CompLP
end
section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace CompLP
variable {ι : Type*} [Fintype ι] {Ω : ι->Type*} [∀ i,MeasurableSpace (Ω i)]
end CompLP
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal Topology
namespace CompLP
def dp {n : ℕ} (x : aa n) (μ : ztM n) : ℝ:=
  ∑ i,cK x μ i
theorem ks {n : ℕ} (μ : ztM n) :
    Measurable (fun x : aa n ↦ dp x μ):=
  Finset.measurable_sum _ fun i _ ↦ eW μ i
end CompLP
end
section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace CompLP
def dr (x y : ℝ) : Set (ℝ × ℝ):=
  Ioi x ×ˢ Iio y
def dc (x y : ℝ) (b : Bool) : Set (ℝ × ℝ):=
  if b then dr x y else (dr x y)ᶜ
abbrev ad (n : ℕ):={q : az n // q.1 ≠ q.2}
def fn {n : ℕ} (d : al n)
    (aQ : ad n->Bool) : Set (bM n):=
  univ.pi fun q ↦ dc
    (aL d q.val.1).1 (aL d q.val.2).2 (aQ q)
abbrev cn {n : ℕ} (aQ : ad n->Bool):=
  {q : ad n // aQ q = true}
abbrev cT {n : ℕ} (aQ : ad n->Bool):=
  {q : ad n // aQ q ≠ true}
def gE {n : ℕ} (aQ : ad n->Bool)
    (z : bM n) :
    (cn aQ->ℝ) × (cT aQ->ℝ × ℝ):=
  (fun q ↦ (z q.val).1,fun q ↦ z q.val)
theorem iE {n : ℕ}
    (aQ : ad n->Bool) :
    Measurable (gE aQ):=
  (measurable_pi_iff.2 fun q ↦ measurable_fst.comp (measurable_pi_apply q.val)).prodMk
    (measurable_pi_iff.2 fun q ↦ measurable_pi_apply q.val)
abbrev cp {n : ℕ} (aQ : ad n->Bool)
    (j : Fin n):={q : cT aQ // q.val.val.2 = j}
def ka {n : ℕ} (aQ : ad n->Bool) :
    (cT aQ->ℝ × ℝ) ≃ᵐ
      ((j : Fin n)->cp aQ j->ℝ × ℝ) where
  toFun z _ q:=z q.val
  invFun z q:=z q.val.val.2 ⟨q,rfl⟩
  left_inv _:=rfl
  right_inv z:=by
    funext j q
    obtain ⟨q,rfl⟩:=q
    rfl
  measurable_toFun:=measurable_pi_iff.2 fun _ ↦
    measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  measurable_invFun:=measurable_pi_iff.2 fun q ↦
    (measurable_pi_apply (⟨q,rfl⟩ : cp aQ q.val.val.2)).comp
      (measurable_pi_apply q.val.val.2)
end CompLP
end
section
open StableMarriage
namespace CompLP
variable {n : ℕ} {p : ztP n} {μ : ztM n} {ρ : Equiv.Perm (Fin n)}
def ce (p : ztP n) : ztP n:=
  ⟨p.womanRank,p.manRank⟩
@[simp] theorem swapProfile_swapProfile (p : ztP n) : ce (ce p) = p:=rfl
theorem cR : IsStable (ce p) μ.symm ↔ IsStable p μ:=by
  constructor
  · intro h m w hb
    exact h w m
      ⟨fun he ↦ hb.1 ((congrArg μ he).symm.trans (μ.apply_symm_apply w)),hb.2.2,hb.2.1⟩
  · intro h w m hb
    refine h m w ⟨fun he ↦ hb.1 ?_,hb.2.2,hb.2.1⟩
    simpa only [Equiv.symm_apply_apply] using (congrArg μ.symm he).symm
def aY (μ : ztM n) (ρ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n):=
  μ.symm.trans (ρ.trans μ)
theorem gi (μ : ztM n) (ρ : Equiv.Perm (Fin n)) :
    af (af μ ρ).symm (aY μ ρ) = μ.symm:=by
  ext w
  simp [aY,af]
theorem ko (μ : ztM n) (ρ : Equiv.Perm (Fin n)) :
    aY (af μ ρ).symm (aY μ ρ) = ρ:=by
  ext m
  simp [aY,af]
theorem ab.isExposedRotation_swap_eliminate
    (hρ : ab p μ ρ) (hμ : IsStable p μ) :
    ab (ce p) (af μ ρ).symm
      (aY μ ρ):=by
  refine (ab.mk (?_) (?_))
  · change (μ * ρ * μ⁻¹).IsCycle
    exact (ab.isCycle hρ).conj
  · intro w hw
    obtain ⟨m,rfl⟩:=μ.surjective w
    have hm : ρ m ≠ m:=by
      intro he
      apply hw
      simp [aY,he]
    have hback : ρ (ρ.symm m) ≠ ρ.symm m:=by
      intro he
      have he' : m = ρ.symm m:=by simpa only [Equiv.apply_symm_apply] using he
      exact hm ((congrArg ρ he').trans (ρ.apply_symm_apply m))
    have ol : (af μ ρ).symm (aY μ ρ (μ m)) = m:=by
      simp [aY,af]
    have rM : (af μ ρ).symm (μ m) = ρ.symm m:=by
      simp [af]
    refine a4.mk ?_ ?_
    · have rq:=(a4.eligible ((ab.successor hρ) (ρ.symm m) hback)).2
      have hwlt : p.womanRank (μ m) (ρ.symm m) < p.womanRank (μ m) m:=by
        simpa only [Equiv.apply_symm_apply,Equiv.symm_apply_apply] using rq
      simp only [aV,ce,ol,rM,Equiv.symm_symm,
        eliminateRotation_apply]
      exact ⟨hwlt,(a4.eligible ((ab.successor hρ) m hm)).1⟩
    · intro t ht
      simp only [aV,ce,rM,Equiv.symm_symm,
        eliminateRotation_apply] at ht
      change p.womanRank (μ m) ((af μ ρ).symm
        (aY μ ρ (μ m))) ≤ p.womanRank (μ m) t
      rw [ol]
      by_contra sJ
      have sr:=lt_of_not_ge sJ
      have hne : μ t ≠ μ m:=fun he ↦
        (ne_of_lt sr) (congrArg (p.womanRank (μ m)) (μ.injective he))
      have pj : ¬ p.manRank t (μ m) < p.manRank t (μ t):=fun ht' ↦
        hμ t (μ m) ⟨hne,ht',by simpa only [Equiv.symm_apply_apply] using sr⟩
      have hf : aV p μ t (μ m):=
        ⟨lt_of_le_of_ne (le_of_not_gt pj) (fun he ↦ hne ((p.manRank t).injective he)),
          by simpa only [Equiv.symm_apply_apply] using sr⟩
      by_cases htfix : ρ t = t
      · exact (not_lt_of_ge hf.1.le) (by simpa only [htfix] using ht.2)
      · exact (not_lt_of_ge ((a4.min_rank ((ab.successor hρ) t htfix)) _ hf)) ht.2
end CompLP
end
section
namespace CompLP
theorem nr {α : Type*} [Finite α] {F : Set (Set α)}
    (rg : ∅ ∈ F)
    (rc : ∀ ⦃A B⦄,A ∈ F->B ∈ F->A ∩ B ∈ F)
    (rR : ∀ ⦃A B⦄,A ∈ F->B ∈ F->A ∪ B ∈ F)
    (pM : ∀ a : α,∃ A ∈ F,a ∈ A) {I : Set α}
    (sD : ∀ ⦃a b : α⦄,(∀ A ∈ F,b ∈ A->a ∈ A)->b ∈ I->a ∈ I) :
    I ∈ F:=by
  let P (b : α) : Set α:=⋂₀ {A : Set α | A ∈ F /\ b ∈ A}
  have hInf : InfClosed F:=fun _ hA _ hB ↦ rc hA hB
  have hP (b : α) : P b ∈ F:=by
    obtain ⟨A,hA,hbA⟩:=pM b
    change sInf {A : Set α | A ∈ F /\ b ∈ A} ∈ F
    exact hInf.sInf_mem_of_nonempty (Set.toFinite _) ⟨A,hA,hbA⟩ fun _ h ↦ h.1
  have hEq : I = ⋃ b : I,P b:=by
    ext a
    constructor
    · intro ha
      exact Set.mem_iUnion_of_mem ⟨a,ha⟩ (Set.mem_sInter.mpr fun _ h ↦ h.2)
    · intro ha
      obtain ⟨b,hab⟩:=Set.mem_iUnion.mp ha
      exact sD (fun A hA hb ↦ Set.mem_sInter.mp hab A ⟨hA,hb⟩) b.property
  have hSup : SupClosed F:=fun _ hA _ hB ↦ rR hA hB
  rw [hEq]
  exact hSup.iSup_mem rg fun b : I ↦ hP b
end CompLP
end
section
open StableMarriage
namespace CompLP
variable {n : ℕ} {p : ztP n} {μ : ztM n} {ρ σ : Equiv.Perm (Fin n)}
theorem fD {f : Equiv.Perm (Fin n)} {i : Fin n} (hi : f i ≠ i) :
    f (f i) ≠ f i:=
  f.injective.ne hi
theorem lM (hρ : ab p μ ρ) (hσ : ab p μ σ)
    {m : Fin n} (hmρ : ρ m ≠ m) (hmσ : σ m ≠ m) : ρ = σ:=by
  have oF (i : Fin n) (hiρ : ρ i ≠ i) (hiσ : σ i ≠ i) : ρ i = σ i:=
    μ.injective (((ab.successor hρ) i hiρ).unique ((ab.successor hσ) i hiσ))
  have mA (k : ℕ) :
      (ρ ^ k) m = (σ ^ k) m /\ ρ ((ρ ^ k) m) ≠ (ρ ^ k) m /\ σ ((σ ^ k) m) ≠ (σ ^ k) m:=by
    induction k with
    | zero => simpa using And.intro (rfl : m = m) (And.intro hmρ hmσ)
    | succ k ih => 
      obtain ⟨heq,hmoveρ,hmoveσ⟩:=ih
      have hmoveσ' : σ ((ρ ^ k) m) ≠ (ρ ^ k) m:=heq ▸ hmoveσ
      simp only [pow_succ',Equiv.Perm.mul_apply]
      exact ⟨(oF _ hmoveρ hmoveσ').trans (congrArg σ heq),
        fD hmoveρ,fD hmoveσ⟩
  apply Equiv.ext
  intro i
  by_cases hi : ρ i ≠ i
  · obtain ⟨k,hk⟩:=(ab.isCycle hρ).exists_pow_eq hmρ hi
    have his : σ i ≠ i:=by
      rw [← hk,(mA k).1]
      exact (mA k).2.2
    exact oF i hi his
  · have his : σ i = i:=by
      by_contra hsi
      obtain ⟨k,hk⟩:=(ab.isCycle hσ).exists_pow_eq hmσ hsi
      apply hi
      rw [← hk,← (mA k).1]
      exact (mA k).2.1
    exact (not_ne_iff.mp hi).trans his.symm
theorem ab.disjoint_moved (hρ : ab p μ ρ)
    (hσ : ab p μ σ) (hne : ρ ≠ σ) (m : Fin n) (hm : ρ m ≠ m) : σ m = m:=by
  by_contra hs
  exact hne (lM hρ hσ hm hs)
theorem ab.persist_eliminate (hρ : ab p μ ρ)
    (hσ : ab p μ σ) (hne : ρ ≠ σ) :
    ab p (af μ σ) ρ:=by
  refine (ab.mk ((ab.isCycle hρ)) (fun m hm ↦ ?_))
  let μ':=af μ σ
  have rx : μ' m = μ m:=congrArg μ (hρ.disjoint_moved hσ hne m hm)
  have kw : μ' (ρ m) = μ (ρ m):=
    congrArg μ (hρ.disjoint_moved hσ hne (ρ m) (fD hm))
  have hs:=(ab.successor hρ) m hm
  have sC : aV p μ' m (μ' (ρ m)):=by
    refine ⟨?_,?_⟩
    · simpa only [rx,kw] using (a4.eligible hs).1
    · rw [Equiv.symm_apply_apply,kw]
      simpa only [Equiv.symm_apply_apply] using (a4.eligible hs).2
  refine (a4.mk (sC) (fun w hw ↦ ?_))
  have qU : p.manRank m (μ' m) < p.manRank m w:=hw.1
  rw [rx] at qU
  have pN : aV p μ m w:=
    ⟨qU,hw.2.trans_le (hσ.womanRank_eliminate_le w)⟩
  change p.manRank m (μ' (ρ m)) ≤ p.manRank m w
  rw [kw]
  exact (a4.min_rank hs) w pN
theorem ab.eliminate_comm (hρ : ab p μ ρ)
    (hσ : ab p μ σ) (hne : ρ ≠ σ) :
    af (af μ ρ) σ = af (af μ σ) ρ:=by
  apply Equiv.ext
  intro m
  simp only [eliminateRotation_apply]
  by_cases hr : ρ m = m
  · by_cases hs : σ m = m
    · simp only [hr,hs]
    · have pk:=hσ.disjoint_moved hρ hne.symm (σ m) (fD hs)
      simp only [hr,pk]
  · have pk:=hρ.disjoint_moved hσ hne m hr
    have pk':=hρ.disjoint_moved hσ hne (ρ m) (fD hr)
    simp only [pk,pk']
end CompLP
end
section
open StableMarriage
open scoped BigOperators
namespace CompLP
variable {n : ℕ}
def aJ (p : ztP n) (μ ν : ztM n) : Prop:=
  ∀ m,p.manRank m (μ m) ≤ p.manRank m (ν m)
def am (p : ztP n) (μ : ztM n) : Prop:=
  IsStable p μ /\ ∀ ν,IsStable p ν->aJ p μ ν
def gj (p : ztP n) (μ ν : ztM n) (m : Fin n) : Fin n:=
  if p.manRank m (μ m) ≤ p.manRank m (ν m) then μ m else ν m
theorem dI (p : ztP n) (μ ν : ztM n) (m : Fin n) :
    (gj p μ ν m = μ m \/ gj p μ ν m = ν m) /\
      p.manRank m (gj p μ ν m) ≤ p.manRank m (μ m) /\
      p.manRank m (gj p μ ν m) ≤ p.manRank m (ν m):=by
  unfold gj
  split
  · rename_i h
    exact ⟨Or.inl rfl,le_rfl,h⟩
  · rename_i h
    exact ⟨Or.inr rfl,le_of_not_ge h,le_rfl⟩
theorem jL {p : ztP n} {μ : ztM n}
    (hμ : IsStable p μ) {m w : Fin n}
    (hm : p.manRank m w < p.manRank m (μ m)) :
    p.womanRank w (μ.symm w) < p.womanRank w m:=by
  have hneq : μ m ≠ w:=fun h ↦ hm.ne (congrArg (p.manRank m) h.symm)
  have hn : ¬ p.womanRank w m < p.womanRank w (μ.symm w):=
    fun h ↦ hμ m w ⟨hneq,hm,h⟩
  exact lt_of_le_of_ne (le_of_not_gt hn) fun h ↦
    hneq ((Equiv.symm_apply_eq μ).mp ((p.womanRank w).injective h)).symm
theorem pC {p : ztP n} {μ ν : ztM n}
    (hμ : IsStable p μ) (hν : IsStable p ν) :
    Function.Injective (gj p μ ν):=by
  let f:=gj p μ ν
  have sG (a b : Fin n) (ha : f a = μ a) (hb : f b = ν b) (h : f a = f b) :
      a = b:=by
    by_contra hab
    have haw : μ a = f a:=ha.symm
    have hbw : ν b = f a:=hb.symm.trans h.symm
    have haν : p.manRank a (f a) < p.manRank a (ν a):=
      lt_of_le_of_ne (dI p μ ν a).2.2 fun e ↦
        hab (ν.injective (((p.manRank a).injective e).symm.trans hbw.symm))
    have hbμ : p.manRank b (f a) < p.manRank b (μ b):=
      lt_of_le_of_ne (h.symm ▸ (dI p μ ν b).2.1) fun e ↦
        hab (μ.injective (haw.trans ((p.manRank b).injective e)))
    have hμhusband : μ.symm (f a) = a:=(Equiv.symm_apply_eq μ).2 ha
    have hνhusband : ν.symm (f a) = b:=(Equiv.symm_apply_eq ν).2 hbw.symm
    have hfab : p.womanRank (f a) a < p.womanRank (f a) b:=
      by simpa only [hμhusband] using jL hμ hbμ
    have hfba : p.womanRank (f a) b < p.womanRank (f a) a:=
      by simpa only [hνhusband] using jL hν haν
    exact lt_asymm hfab hfba
  intro a b h
  rcases (dI p μ ν a).1 with ha | ha <;>
    rcases (dI p μ ν b).1 with hb | hb
  · exact μ.injective (ha.symm.trans (h.trans hb))
  · exact sG a b ha hb h
  · exact (sG b a hb ha h.symm).symm
  · exact ν.injective (ha.symm.trans (h.trans hb))
theorem gK {p : ztP n} {μ ν : ztM n}
    (hμ : IsStable p μ) (hν : IsStable p ν) :
    ∃ τ,IsStable p τ /\
      ∀ m,p.manRank m (τ m) = min (p.manRank m (μ m)) (p.manRank m (ν m)):=by
  have qz:=pC hμ hν
  let τ : ztM n:=Equiv.ofBijective (gj p μ ν)
    ⟨qz,Finite.surjective_of_injective qz⟩
  have qv : aJ p τ μ:=fun m ↦ (dI p μ ν m).2.1
  have qe : aJ p τ ν:=fun m ↦ (dI p μ ν m).2.2
  refine ⟨τ,?_,fun m ↦ ?_⟩
  · intro m w hb
    have rQ (σ : ztM n) (hσ : IsStable p σ) (hpref : aJ p τ σ)
        (rv : τ (τ.symm w) = σ (τ.symm w)) : False:=by
      have qg : σ.symm w = τ.symm w:=
        (Equiv.symm_apply_eq σ).2 ((τ.apply_symm_apply w).symm.trans rv)
      have hm : p.manRank m w < p.manRank m (σ m):=hb.2.1.trans_le (hpref m)
      exact hσ m w ⟨fun he ↦ hm.ne (congrArg (p.manRank m) he.symm),hm,
        qg.symm ▸ hb.2.2⟩
    exact ((dI p μ ν (τ.symm w)).1).elim (rQ μ hμ qv)
      (rQ ν hν qe)
  · have rv : τ m = μ m \/ τ m = ν m:=(dI p μ ν m).1
    rcases rv with h | h
    · have hle:=qe m
      rw [h] at hle ⊢
      exact (min_eq_left hle).symm
    · have hle:=qv m
      rw [h] at hle ⊢
      exact (min_eq_right hle).symm
theorem ny {p : ztP n} {μ ν : ztM n}
    (hμ : IsStable p μ) (hν : IsStable p ν) :
    ∃ τ,IsStable p τ /\ aJ p τ μ /\ aJ p τ ν:=by
  obtain ⟨τ,hτ,hmin⟩:=gK hμ hν
  exact ⟨τ,hτ,fun m ↦ (hmin m).le.trans (min_le_left _ _),
    fun m ↦ (hmin m).le.trans (min_le_right _ _)⟩
def pK (p : ztP n) : ztP n:=
  ⟨p.womanRank,p.manRank⟩
theorem ph {p : ztP n} {μ : ztM n}
    (hμ : IsStable p μ) : IsStable (pK p) μ.symm:=by
  intro w m hb
  exact hμ m w ⟨fun h ↦ hb.1 ((Equiv.symm_apply_eq μ).2 h.symm),hb.2.2,hb.2.1⟩
theorem gL {p : ztP n} {μ ν : ztM n}
    (hμ : IsStable p μ) (hν : IsStable p ν) :
    ∃ τ,IsStable p τ /\
      ∀ m,p.manRank m (τ m) = max (p.manRank m (μ m)) (p.manRank m (ν m)):=by
  obtain ⟨σ,hσ,hmin⟩:=gK (ph hμ) (ph hν)
  let τ:=σ.symm
  have hw (w : Fin n) : p.womanRank w (τ.symm w) =
      min (p.womanRank w (μ.symm w)) (p.womanRank w (ν.symm w)):=hmin w
  have sq (δ : ztM n) (hδ : IsStable p δ)
      (hδrank : ∀ w,p.womanRank w (τ.symm w) ≤ p.womanRank w (δ.symm w)) (m : Fin n) :
      p.manRank m (δ m) ≤ p.manRank m (τ m):=by
    by_contra h
    have hh:=jL hδ (lt_of_not_ge h)
    exact (not_lt_of_ge (hδrank (τ m))) (by simpa only [Equiv.symm_apply_apply] using hh)
  refine ⟨τ,ph hσ,fun m ↦ ?_⟩
  have sS : τ m = μ m \/ τ m = ν m:=by
    let w:=τ m
    rcases le_total (p.womanRank w (μ.symm w)) (p.womanRank w (ν.symm w)) with h | h
    · have qg:=(p.womanRank w).injective ((hw w).trans (min_eq_left h))
      exact Or.inl ((Equiv.symm_apply_eq μ).mp (qg.symm.trans (τ.symm_apply_apply m)))
    · have qg:=(p.womanRank w).injective ((hw w).trans (min_eq_right h))
      exact Or.inr ((Equiv.symm_apply_eq ν).mp (qg.symm.trans (τ.symm_apply_apply m)))
  rcases sS with h | h
  · have hle:=sq ν hν (fun w ↦ (hw w).le.trans (min_le_right _ _)) m
    rw [h] at hle ⊢
    exact (max_eq_left hle).symm
  · have hle:=sq μ hμ (fun w ↦ (hw w).le.trans (min_le_left _ _)) m
    rw [h] at hle ⊢
    exact (max_eq_right hle).symm
def iG (p : ztP n) (μ : ztM n) : ℕ:=
  ∑ m : Fin n,(p.manRank m (μ m)).val
theorem lK {p : ztP n}
    (h : ∃ μ,IsStable p μ) : ∃ μ,am p μ:=by
  classical
  let st : Fs (ztM n):=Finset.univ.filter (IsStable p)
  obtain ⟨s,hs⟩:=h
  obtain ⟨μ,hμ,hmin⟩:=st.exists_min_image (iG p)
    ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩⟩
  have hμStable : IsStable p μ:=(Finset.mem_filter.mp hμ).2
  refine ⟨μ,hμStable,?_⟩
  intro ν hν m
  by_contra sJ
  obtain ⟨τ,hτ,hτμ,hτν⟩:=ny hμStable hν
  have hlt : iG p τ < iG p μ:=
    Finset.sum_lt_sum (fun i _ ↦ hτμ i)
      ⟨m,Finset.mem_univ _,(hτν m).trans_lt (lt_of_not_ge sJ)⟩
  exact (not_lt_of_ge (hmin τ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hτ⟩))) hlt
end CompLP
end
section
namespace CompLP
open Function
theorem no {α : Type*} {f : α->α} {x : α} {i j : ℕ}
    (hij : i < j) (heq : f^[i] x = f^[j] x) :
    f^[i] x ∈ periodicPts f:=
  mk_mem_periodicPts (Nat.sub_pos_of_lt hij)
    (show f^[j - i] (f^[i] x) = f^[i] x by
      rw [← iterate_add_apply,Nat.sub_add_cancel hij.le,← heq])
theorem qa {α : Type*} [Finite α] [Nonempty α] (f : α->α) :
    (periodicPts f).Nonempty:=
  let x:=Classical.choice (inferInstance : Nonempty α)
  have sP : ∃ i j,f^[i] x = f^[j] x /\ i ≠ j:=by
    simpa [Injective] using not_injective_infinite_finite (f^[·] x)
  let ⟨i,j,heq,hne⟩:=sP
  (lt_or_gt_of_ne hne).elim
    (fun h ↦ ⟨_,no h heq⟩)
    (fun h ↦ ⟨_,no h heq.symm⟩)
theorem pm {α : Type*} [Finite α] {s : Set α} [Nonempty s]
    (f : s->s) (hnf : ∀ x,f x ≠ x) :
    ∃ ρ : Equiv.Perm α,ρ.IsCycle /\
      ∀ a,ρ a ≠ a->∃ ha : a ∈ s,ρ a = (f ⟨a,ha⟩).1:=by
  classical
  let ⟨a,ha⟩:=qa f
  let hbij:=bijOn_periodicPts f
  let e : Equiv.Perm (periodicPts f):=Equiv.ofBijective _ hbij.bijective
  let τ : Equiv.Perm s:=Equiv.Perm.ofSubtype e
  let σ : Equiv.Perm α:=Equiv.Perm.ofSubtype τ
  have hτ (x : s) (hx : x ∈ periodicPts f) : τ x = f x:=
    Equiv.Perm.ofSubtype_apply_of_mem e hx
  have hσ (x : s) (hx : x ∈ periodicPts f) : σ x.1 = (f x).1:=
    (Equiv.Perm.ofSubtype_apply_coe τ x).trans (congrArg Subtype.val (hτ x hx))
  have pA : σ a.1 ≠ a.1:=fun h ↦ hnf a (Subtype.ext ((hσ a ha).symm.trans h))
  exact ⟨σ.cycleOf a.1,σ.isCycle_cycleOf pA,fun x hne ↦
    have rI : σ.SameCycle a.1 x:=Classical.byContradiction fun h ↦
      hne (Equiv.Perm.cycleOf_apply_of_not_sameCycle h)
    have heq:=rI.cycleOf_apply
    have hσne : σ x ≠ x:=fun h ↦ hne (heq.trans h)
    have hx : x ∈ s:=Classical.byContradiction fun h ↦
      hσne (Equiv.Perm.ofSubtype_apply_of_not_mem τ h)
    have hper : (⟨x,hx⟩ : s) ∈ periodicPts f:=Classical.byContradiction fun h ↦
      hσne <| (Equiv.Perm.ofSubtype_apply_of_mem τ hx).trans <|
        congrArg Subtype.val (Equiv.Perm.ofSubtype_apply_of_not_mem e h)
    ⟨hx,heq.trans (hσ ⟨x,hx⟩ hper)⟩⟩
end CompLP
end
section
open StableMarriage
namespace CompLP
variable {n : ℕ} {p : ztP n} {μ ν : ztM n}
theorem pq (hν : IsStable p ν)
    (hle : ∀ i,p.manRank i (μ i) ≤ p.manRank i (ν i))
    {m : Fin n} (hm : μ m ≠ ν m) : aV p μ m (ν m):=
  let j:=μ.symm (ν m)
  have hjμ : μ j = ν m:=μ.apply_symm_apply _
  have hjm : j ≠ m:=fun h ↦ hm ((congrArg μ h).symm.trans hjμ)
  have hjν : ν j ≠ ν m:=ν.injective.ne hjm
  have hjmove : μ j ≠ ν j:=fun h ↦ hjν (h.symm.trans hjμ)
  have hjrank : p.manRank j (μ j) < p.manRank j (ν j):=
    lt_of_le_of_ne (hle j) ((p.manRank j).injective.ne hjmove)
  have hw : ¬ p.womanRank (ν m) j < p.womanRank (ν m) m:=fun h ↦
    hν j (ν m) ⟨hjν,by simpa only [hjμ] using hjrank,
      by simpa only [Equiv.symm_apply_apply] using h⟩
  ⟨lt_of_le_of_ne (hle m) ((p.manRank m).injective.ne hm),
    lt_of_le_of_ne (le_of_not_gt hw) ((p.womanRank (ν m)).injective.ne hjm.symm)⟩
theorem ps (hν : IsStable p ν) {m w : Fin n}
    (hw : aV p μ m w) (nj : p.manRank m w ≤ p.manRank m (ν m)) :
    μ (μ.symm w) ≠ ν (μ.symm w):=
  let j:=μ.symm w
  have hjμ : μ j = w:=μ.apply_symm_apply w
  have hjm : j ≠ m:=fun h ↦
    (ne_of_lt hw.1) (congrArg (p.manRank m) ((congrArg μ h).symm.trans hjμ))
  fun heq ↦
    have hjν : ν j = w:=heq.symm.trans hjμ
    have hwm : w ≠ ν m:=fun h ↦ hjm (ν.injective (hjν.trans h))
    have hlt : p.manRank m w < p.manRank m (ν m):=
      lt_of_le_of_ne nj ((p.manRank m).injective.ne hwm)
    have hjνsymm : ν.symm w = j:=by
      simpa only [Equiv.symm_apply_apply] using (congrArg ν.symm hjν).symm
    hν m w ⟨hwm.symm,hlt,by simpa only [hjνsymm] using hw.2⟩
theorem mP (_hμ : IsStable p μ) (hν : IsStable p ν)
    (hle : ∀ i,p.manRank i (μ i) ≤ p.manRank i (ν i)) {m : Fin n} (hm : μ m ≠ ν m) :
    ∃ j : Fin n,a4 p μ m (μ j) /\ μ j ≠ ν j /\
      p.manRank m (μ j) ≤ p.manRank m (ν m):=by
  classical
  let rj:=Finset.univ.filter (aV p μ m)
  have oY : ν m ∈ rj:=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,pq hν hle hm⟩
  obtain ⟨w,hw,hmin⟩:=rj.exists_min_image (p.manRank m) ⟨ν m,oY⟩
  have rt : aV p μ m w:=(Finset.mem_filter.mp hw).2
  have rS : a4 p μ m w:=
    (a4.mk (rt) (fun v hv ↦ hmin v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)))
  have nj : p.manRank m w ≤ p.manRank m (ν m):=hmin (ν m) oY
  have hj : μ (μ.symm w) = w:=μ.apply_symm_apply w
  exact ⟨μ.symm w,by simpa only [hj] using rS,
    ps hν rt nj,
    by simpa only [hj] using nj⟩
end CompLP
end
section
open scoped BigOperators
open StableMarriage
namespace CompLP
variable {n : ℕ} {p : ztP n}
inductive aK (p : ztP n) :
    ztM n->List (Equiv.Perm (Fin n))->ztM n->Prop where
  | nil {μ : ztM n} (hμ : IsStable p μ) : aK p μ [] μ
  | cons {μ ν : ztM n} {ρ : Equiv.Perm (Fin n)} {rs : List (Equiv.Perm (Fin n))}
      (hμ : IsStable p μ) (hρ : ab p μ ρ)
      (rest : aK p (af μ ρ) rs ν) :
      aK p μ (ρ :: rs) ν
def kD (p : ztP n) (μ : ztM n) : ℕ:=
  ∑ m : Fin n,(p.manRank m (μ m) : ℕ)
theorem qT {μ ν : ztM n}
    (hle : ∀ m,p.manRank m (μ m) ≤ p.manRank m (ν m)) :
    kD p μ ≤ kD p ν:=
  Finset.sum_le_sum fun m _ ↦ hle m
theorem oM {μ : ztM n} {ρ : Equiv.Perm (Fin n)}
    (hρ : ab p μ ρ) :
    kD p μ < kD p (af μ ρ):=
  have hle (m : Fin n) : p.manRank m (μ m) ≤ p.manRank m (af μ ρ m):=
    if hm : ρ m = m then
      le_of_eq (by simp only [eliminateRotation_apply,hm])
    else (hρ.manRank_lt_eliminate_of_moved hm).le
  let ⟨m,hm,_⟩:=(ab.isCycle hρ)
  Finset.sum_lt_sum (fun i _ ↦ hle i)
    ⟨m,Finset.mem_univ m,hρ.manRank_lt_eliminate_of_moved hm⟩
theorem fM {μ ν : ztM n}
    (hμ : IsStable p μ) (hν : IsStable p ν) (hle : aJ p μ ν) (hne : μ ≠ ν) :
    ∃ ρ,ab p μ ρ /\ aJ p (af μ ρ) ν:=by
  classical
  obtain ⟨m,hm⟩ : ∃ m,μ m ≠ ν m:=by
    simpa only [not_forall] using mt (fun h : ∀ i,μ i = ν i ↦ Equiv.ext h) hne
  let qM : Set (Fin n):={i | μ i ≠ ν i}
  let : Nonempty qM:=⟨⟨m,hm⟩⟩
  choose next hsucc hchanged nj using fun i : qM ↦
    mP hμ hν hle i.property
  let f : qM->qM:=fun i ↦ ⟨next i,hchanged i⟩
  have hnf (i : qM) : f i ≠ i:=fun h ↦
    have he : next i = i.val:=congrArg Subtype.val h
    (lt_irrefl _) (by simpa only [he] using (a4.eligible (hsucc i)).1)
  obtain ⟨ρ,oD,hedge⟩:=pm f hnf
  refine ⟨ρ,(ab.mk (oD) (?_)),?_⟩
  · intro i hi
    obtain ⟨ha,hρ⟩:=hedge i hi
    simpa only [hρ] using hsucc ⟨i,ha⟩
  · intro i
    by_cases hi : ρ i = i
    · simpa only [eliminateRotation_apply,hi] using hle i
    · obtain ⟨ha,hρ⟩:=hedge i hi
      simpa only [eliminateRotation_apply,hρ] using nj ⟨i,ha⟩
theorem bp {μ ν : ztM n}
    (hμ : IsStable p μ) (hν : IsStable p ν) (hle : aJ p μ ν) :
    ∃ rs,aK p μ rs ν:=by
  classical
  let gap:=fun σ : ztM n ↦ kD p ν - kD p σ
  refine (measure gap).wf.induction
    (C:=fun σ ↦ IsStable p σ->
      aJ p σ ν->
      ∃ rs,aK p σ rs ν) μ ?_ hμ hle
  intro σ ih hσ hσν
  by_cases h : σ = ν
  · exact ⟨[],h ▸ aK.nil hσ⟩
  · obtain ⟨ρ,hρ,kw⟩:=fM hσ hν hσν h
    have rd:=oM hρ
    have nj:=qT kw
    have hdrop : gap (af σ ρ) < gap σ:=by
      dsimp only [gap]
      omega
    obtain ⟨rs,hrs⟩:=ih _ hdrop (hρ.isStable_eliminate hσ) kw
    exact ⟨ρ :: rs,.cons hσ hρ hrs⟩
theorem bF {μ ν : ztM n}
    (hopt : am p μ) (hν : IsStable p ν) :
    ∃ rs,aK p μ rs ν:=
  bp hopt.1 hν (hopt.2 ν hν)
end CompLP
end
section
open StableMarriage
namespace CompLP
variable {n : ℕ} {p : ztP n}
structure ee (n : ℕ) where
  cycle : Equiv.Perm (Fin n)
  oldPartner : Fin n->Option (Fin n)
def bf (μ : ztM n) (ρ : Equiv.Perm (Fin n)) : ee n:=
  ⟨ρ,fun m ↦ if ρ m = m then none else some (μ m)⟩
def ap : ztM n->List (Equiv.Perm (Fin n))->List (ee n)
  | _,[] => []
  | μ,ρ :: rs => bf μ ρ :: ap (af μ ρ) rs
theorem cM {μ : ztM n} {ρ σ : Equiv.Perm (Fin n)}
    (pk : ∀ m,ρ m ≠ m->σ m = m) :
    bf (af μ σ) ρ = bf μ ρ:=by
  unfold bf
  congr 1
  funext m
  by_cases hm : ρ m = m
  · simp [hm]
  · simp [hm,pk m hm]
theorem aK.menWeaklyPrefer {μ ν : ztM n} {rs : List (Equiv.Perm (Fin n))}
    (h : aK p μ rs ν) : aJ p μ ν:=by
  induction h with
  | nil => exact fun _ ↦ le_rfl
  | @cons μ ν ρ rs hμ hρ rest ih => 
    intro m
    by_cases hm : ρ m = m
    · simpa only [eliminateRotation_apply,hm] using ih m
    · exact (hρ.manRank_lt_eliminate_of_moved hm).le.trans (ih m)
theorem ab.partner_ne_of_moved_of_rotationSequence {μ ν : ztM n}
    {ρ : Equiv.Perm (Fin n)} {rs : List (Equiv.Perm (Fin n))}
    (hρ : ab p μ ρ) (hpath : aK p (af μ ρ) rs ν)
    {m : Fin n} (hm : ρ m ≠ m) : μ m ≠ ν m:=
  fun he ↦ ((hρ.manRank_lt_eliminate_of_moved hm).trans_le
    (hpath.menWeaklyPrefer m)).ne (congrArg (p.manRank m) he)
end CompLP
end
section
open StableMarriage
namespace CompLP
variable {n : ℕ} {p : ztP n}
theorem aK.pull_rotation_to_front {μ ν : ztM n}
    {rs : List (Equiv.Perm (Fin n))} (hpath : aK p μ rs ν)
    {ρ : Equiv.Perm (Fin n)} (hρ : ab p μ ρ)
    {m : Fin n} (hm : ρ m ≠ m) (qA : μ m ≠ ν m) :
    ∃ ts,aK p (af μ ρ) ts ν /\
      (ap μ rs).Perm
        (bf μ ρ :: ap (af μ ρ) ts):=by
  classical
  induction hpath generalizing ρ with
  | nil _ => exact (qA rfl).elim
  | @cons μ ν σ rs hμ hσ oZ ih => 
    by_cases h : ρ = σ
    · subst σ
      exact ⟨rs,oZ,List.Perm.refl _⟩
    · have qA' : af μ σ m ≠ ν m:=by
        simpa only [eliminateRotation_apply,hρ.disjoint_moved hσ h m hm] using qA
      obtain ⟨ts,hts,hp⟩:=ih (hρ.persist_eliminate hσ h) hm qA'
      have hc:=hρ.eliminate_comm hσ h
      have hts' : aK p (af (af μ ρ) σ) ts ν:=
        hc.symm ▸ hts
      have hlρ:=cM (μ:=μ) (hρ.disjoint_moved hσ h)
      have sv : σ ≠ ρ:=Ne.symm h
      have hlσ:=cM (μ:=μ) (hσ.disjoint_moved hρ sv)
      refine ⟨σ :: ts,.cons (hρ.isStable_eliminate hμ) (hσ.persist_eliminate hρ sv) hts',?_⟩
      simp only [ap,hlσ,hc]
      rw [hlρ] at hp
      exact (List.Perm.cons _ hp).trans (List.Perm.swap _ _ _)
theorem aK.rotationLabels_perm {μ ν : ztM n}
    {rs ss : List (Equiv.Perm (Fin n))}
    (h : aK p μ rs ν) (h' : aK p μ ss ν) :
    (ap μ rs).Perm (ap μ ss):=by
  induction h generalizing ss with
  | nil _ => 
    cases h' with
    | nil _ => exact List.Perm.refl _
    | cons _ hσ oZ => 
      obtain ⟨m,hm,_⟩:=(ab.isCycle hσ)
      exact ((hσ.partner_ne_of_moved_of_rotationSequence oZ hm) rfl).elim
  | cons _ hρ oZ ih => 
    obtain ⟨m,hm,_⟩:=(ab.isCycle hρ)
    have qA:=hρ.partner_ne_of_moved_of_rotationSequence oZ hm
    obtain ⟨ts,hts,hp⟩:=h'.pull_rotation_to_front hρ hm qA
    exact (List.Perm.cons _ (ih hts)).trans hp.symm
end CompLP
end
section
open StableMarriage
namespace CompLP
variable {n : ℕ} {p : ztP n}
def cq (r : ee n) (m : Fin n) : Option (Fin n):=
  r.oldPartner (r.cycle m)
theorem cZ {μ : ztM n} {ρ : Equiv.Perm (Fin n)}
    {m : Fin n} (hm : ρ m ≠ m) :
    cq (bf μ ρ) m = some (af μ ρ m):=by
  have kw : ρ (ρ m) ≠ ρ m:=fun h ↦ hm (ρ.injective h)
  simp [cq,bf,eliminateRotation_apply,kw]
namespace aK
variable {μ ν τ : ztM n} {rs ss : List (Equiv.Perm (Fin n))}
theorem isStable_end (h : aK p μ rs ν) : IsStable p ν:=by
  induction h with
  | nil hμ => exact hμ
  | cons _ _ _ ih => exact ih
theorem append (h : aK p μ rs ν) (k : aK p ν ss τ) :
    aK p μ (rs ++ ss) τ:=by
  induction h with
  | nil _ => exact k
  | cons hμ hρ _ ih => exact .cons hμ hρ (ih k)
theorem rotationLabels_append (h : aK p μ rs ν) :
    ap μ (rs ++ ss) = ap μ rs ++ ap ν ss:=by
  induction h with
  | nil _ => rfl
  | cons _ _ _ ih => simp only [List.cons_append,ap,ih]
theorem label_moves_someone (h : aK p μ rs ν)
    {r : ee n} (hr : r ∈ ap μ rs) : ∃ m,r.cycle m ≠ m:=by
  induction h with
  | nil _ => exact (List.not_mem_nil hr).elim
  | cons _ hρ _ ih => 
    rcases List.mem_cons.mp hr with rfl | hr
    · obtain ⟨m,hm,_⟩:=(ab.isCycle hρ)
      exact ⟨m,hm⟩
    · exact ih hr
theorem label_rank_bounds (h : aK p μ rs ν)
    {r : ee n} (hr : r ∈ ap μ rs)
    {m : Fin n} (hm : r.cycle m ≠ m) :
    ∃ old new,r.oldPartner m = some old /\ cq r m = some new /\
      p.manRank m (μ m) ≤ p.manRank m old /\ p.manRank m old < p.manRank m new /\
      p.manRank m new ≤ p.manRank m (ν m):=by
  induction h with
  | nil _ => exact (List.not_mem_nil hr).elim
  | @cons μ ν ρ rs hμ hρ rest ih => 
    rcases List.mem_cons.mp hr with rfl | hr
    · refine ⟨μ m,af μ ρ m,?_,cZ hm,
        le_rfl,hρ.manRank_lt_eliminate_of_moved hm,rest.menWeaklyPrefer m⟩
      simp [bf,show ρ m ≠ m from hm]
    · obtain ⟨old,new,rx,ol,hle,hlt,qA⟩:=ih hr
      have gD : aK p μ [ρ] (af μ ρ):=
        .cons hμ hρ (.nil (hρ.isStable_eliminate hμ))
      exact ⟨old,new,rx,ol,(gD.menWeaklyPrefer m).trans hle,hlt,qA⟩
theorem partner_eq_or_label_newPartner (h : aK p μ rs ν) (m : Fin n) :
    μ m = ν m \/ ∃ r,r ∈ ap μ rs /\ r.cycle m ≠ m /\
      cq r m = some (ν m):=by
  induction h with
  | nil _ => exact Or.inl rfl
  | @cons μ ν ρ rs _ _ _ ih => 
    rcases ih with he | ⟨r,hr,hm,ol⟩
    · by_cases hm : ρ m = m
      · exact Or.inl (by simpa only [eliminateRotation_apply,hm] using he)
      · exact Or.inr ⟨bf μ ρ,List.mem_cons_self,hm,
          (cZ hm).trans (congrArg some he)⟩
    · exact Or.inr ⟨r,List.mem_cons_of_mem _ hr,hm,ol⟩
theorem separating_prefix (h : aK p μ rs ν) {a b : ee n}
    (hne : a ≠ b) (ls : a ∈ ap μ rs \/ b ∈ ap μ rs) :
    ∃ τ ts,aK p μ ts τ /\
      ((a ∈ ap μ ts /\ b ∉ ap μ ts) \/
        (b ∈ ap μ ts /\ a ∉ ap μ ts)):=by
  classical
  induction h with
  | nil _ => exact (ls.elim (List.not_mem_nil ·) (List.not_mem_nil ·)).elim
  | @cons μ _ ρ _ hμ hρ _ ih => 
    have gD : aK p μ [ρ] (af μ ρ):=
      .cons hμ hρ (.nil (hρ.isStable_eliminate hμ))
    by_cases ha : bf μ ρ = a
    · exact ⟨_,_,gD,Or.inl (by simp [ap,ha,Ne.symm hne])⟩
    · by_cases hb : bf μ ρ = b
      · exact ⟨_,_,gD,Or.inr (by simp [ap,hb,hne])⟩
      · simp only [ap,List.mem_cons,Ne.symm ha,Ne.symm hb,false_or] at ls
        obtain ⟨τ,ts,hts,hsep⟩:=ih ls
        exact ⟨τ,ρ :: ts,.cons hμ hρ hts,by
          simpa only [ap,List.mem_cons,Ne.symm ha,Ne.symm hb,false_or]⟩
end aK
end CompLP
end
section
open StableMarriage
namespace CompLP
variable {n : ℕ} {p : ztP n} {μ₀ : ztM n}
def an (p : ztP n) (μ₀ : ztM n):=
  {r : ee n // ∃ ν rs,aK p μ₀ rs ν /\ r ∈ ap μ₀ rs}
instance : Finite (ee n):=
  Finite.of_injective (fun r : ee n ↦ (r.cycle,r.oldPartner)) (by
    intro a b h
    cases a
    cases b
    cases h
    rfl)
instance : Finite (an p μ₀):=
  Finite.of_injective Subtype.val Subtype.val_injective
def ac (p : ztP n) (μ₀ ν : ztM n) : Set (an p μ₀):=
  {r | ∃ rs,aK p μ₀ rs ν /\ r.val ∈ ap μ₀ rs}
theorem aK.mem_eliminatedRotations_iff {ν : ztM n}
    {rs : List (Equiv.Perm (Fin n))} (h : aK p μ₀ rs ν)
    {r : an p μ₀} :
    r ∈ ac p μ₀ ν ↔ r.val ∈ ap μ₀ rs:=
  ⟨fun ⟨_,hs,hr⟩ ↦ (hs.rotationLabels_perm h).mem_iff.mp hr,fun hr ↦ ⟨rs,h,hr⟩⟩
theorem oT (h : IsStable p μ₀) :
    ac p μ₀ μ₀ = ∅:=by
  ext r
  simp only [(aK.nil h).mem_eliminatedRotations_iff,ap,
    List.not_mem_nil,Set.notMem_empty]
def an.IsPrerequisite (r s : an p μ₀) : Prop:=
  ∀ ν,s ∈ ac p μ₀ ν->r ∈ ac p μ₀ ν
instance : PartialOrder (an p μ₀) where
  le:=an.IsPrerequisite
  le_refl _ _ hr:=hr
  le_trans _ _ _ hrs hst ν ht:=hrs ν (hst ν ht)
  le_antisymm r s hrs hsr:=by
    classical
    apply Subtype.ext
    by_contra hne
    obtain ⟨ν,rs,h,hr⟩:=r.property
    obtain ⟨τ,ts,ht,hsep⟩:=h.separating_prefix hne (Or.inl hr)
    rcases hsep with ⟨hr',hs'⟩ | ⟨hs',hr'⟩
    · exact hs' (ht.mem_eliminatedRotations_iff.mp
        (hsr τ (ht.mem_eliminatedRotations_iff.mpr hr')))
    · exact hr' (ht.mem_eliminatedRotations_iff.mp
        (hrs τ (ht.mem_eliminatedRotations_iff.mpr hs')))
theorem aK.exists_exposed_prefix_of_mem {μ ν : ztM n}
    {rs : List (Equiv.Perm (Fin n))} (h : aK p μ rs ν)
    {r : ee n} (hr : r ∈ ap μ rs) :
    ∃ τ ts us,aK p μ ts τ /\ ab p τ r.cycle /\
      bf τ r.cycle = r /\ rs = ts ++ r.cycle :: us:=by
  induction h with
  | nil => exact (List.not_mem_nil hr).elim
  | @cons μ ν ρ rs hμ hρ oZ ih => 
    rw [ap,List.mem_cons] at hr
    rcases hr with he | hr
    · subst r
      exact ⟨μ,[],rs,.nil hμ,hρ,rfl,rfl⟩
    · obtain ⟨τ,ts,us,ht,he,hl,hs⟩:=ih hr
      exact ⟨τ,ρ :: ts,us,.cons hμ hρ ht,he,hl,congrArg (ρ :: ·) hs⟩
theorem an.lt_iff_before_exposure (hopt : am p μ₀)
    {r s : an p μ₀} (hne : r ≠ s) :
    r < s ↔ ∀ ν,IsStable p ν->ab p ν s.val.cycle->
      bf ν s.val.cycle = s.val->r ∈ ac p μ₀ ν:=by
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨hrs,_⟩ ν hν he hl
    obtain ⟨ts,ht⟩:=bF hopt hν
    have gD : aK p ν [s.val.cycle] (af ν s.val.cycle):=
      .cons hν he (.nil (he.isStable_eliminate hν))
    have kw:=ht.append gD
    have hs : s ∈ ac p μ₀ (af ν s.val.cycle):=by
      apply kw.mem_eliminatedRotations_iff.mpr
      simp [ht.rotationLabels_append,ap,hl]
    have hr:=kw.mem_eliminatedRotations_iff.mp (hrs _ hs)
    rw [ht.rotationLabels_append,List.mem_append,ap,ap,hl,
      List.mem_singleton] at hr
    exact ht.mem_eliminatedRotations_iff.mpr (hr.resolve_right (fun h ↦ hne (Subtype.ext h)))
  · intro pN
    refine ⟨fun ν hν ↦ ?_,hne⟩
    obtain ⟨rs,h,hs⟩:=hν
    obtain ⟨τ,ts,us,ht,he,hl,hsplit⟩:=h.exists_exposed_prefix_of_mem hs
    have hr:=ht.mem_eliminatedRotations_iff.mp (pN τ ht.isStable_end he hl)
    refine h.mem_eliminatedRotations_iff.mpr ?_
    rw [hsplit,ht.rotationLabels_append]
    exact List.mem_append_left _ hr
theorem aF {ν : ztM n} (hopt : am p μ₀)
    (hν : IsStable p ν) {r : an p μ₀} {m w : Fin n} (hm : r.val.cycle m ≠ m)
    (hw : cq r.val m = some w) :
    r ∈ ac p μ₀ ν ↔ p.manRank m w ≤ p.manRank m (ν m):=by
  constructor
  · rintro ⟨rs,h,hr⟩
    obtain ⟨_,w',_,hw',_,_,hle⟩:=h.label_rank_bounds hr hm
    exact (Option.some.inj (hw'.symm.trans hw)) ▸ hle
  · intro hle
    obtain ⟨σ,rs,hσ,hr⟩:=r.property
    obtain ⟨τ,hτ,qR⟩:=gL hν hσ.isStable_end
    obtain ⟨as,ha⟩:=bF hopt hν
    obtain ⟨bs,hb⟩:=bp hν hτ (fun i ↦ by
      rw [qR i]
      exact le_max_left _ _)
    obtain ⟨cs,hc⟩:=bp hσ.isStable_end hτ (fun i ↦ by
      rw [qR i]
      exact le_max_right _ _)
    have hrc : r.val ∈ ap μ₀ (rs ++ cs):=by
      rw [hσ.rotationLabels_append]
      exact List.mem_append_left _ hr
    have hra:=((hσ.append hc).rotationLabels_perm (ha.append hb)).mem_iff.mp hrc
    rw [ha.rotationLabels_append,List.mem_append] at hra
    rcases hra with hr' | hr'
    · exact ⟨as,ha,hr'⟩
    ·
      obtain ⟨_,w',_,hw',hstart,gD,_⟩:=hb.label_rank_bounds hr' hm
      have heq:=Option.some.inj (hw'.symm.trans hw)
      subst w'
      exact ((gD.trans_le (hle.trans hstart)).false).elim
theorem an.exists_newPartner (r : an p μ₀) :
    ∃ m w,r.val.cycle m ≠ m /\ cq r.val m = some w:=by
  obtain ⟨ν,rs,h,hr⟩:=r.property
  obtain ⟨m,hm⟩:=h.label_moves_someone hr
  obtain ⟨_,w,_,hw,_,_,_⟩:=h.label_rank_bounds hr hm
  exact ⟨m,w,hm,hw⟩
theorem mC {μ ν : ztM n} (hopt : am p μ₀)
    (hμ : IsStable p μ) (hν : IsStable p ν) :
    ∃ τ,IsStable p τ /\
      ac p μ₀ τ = ac p μ₀ μ ∩ ac p μ₀ ν:=by
  obtain ⟨τ,hτ,hmin⟩:=gK hμ hν
  refine ⟨τ,hτ,Set.ext fun r ↦ ?_⟩
  obtain ⟨m,w,hm,hw⟩:=r.exists_newPartner
  rw [Set.mem_inter_iff,aF hopt hτ hm hw,
    aF hopt hμ hm hw,
    aF hopt hν hm hw,hmin m,le_min_iff]
theorem fc {μ ν : ztM n} (hopt : am p μ₀)
    (hμ : IsStable p μ) (hν : IsStable p ν) :
    ∃ τ,IsStable p τ /\
      ac p μ₀ τ = ac p μ₀ μ ∪ ac p μ₀ ν:=by
  obtain ⟨τ,hτ,qR⟩:=gL hμ hν
  refine ⟨τ,hτ,Set.ext fun r ↦ ?_⟩
  obtain ⟨m,w,hm,hw⟩:=r.exists_newPartner
  rw [Set.mem_union,aF hopt hτ hm hw,
    aF hopt hμ hm hw,
    aF hopt hν hm hw,qR m,le_max_iff]
theorem ay {μ ν : ztM n} (hopt : am p μ₀)
    (hμ : IsStable p μ) (hν : IsStable p ν) :
    ac p μ₀ μ ⊆ ac p μ₀ ν ↔ aJ p μ ν:=by
  constructor
  · intro fj m
    obtain ⟨rs,h⟩:=bF hopt hμ
    rcases h.partner_eq_or_label_newPartner m with he | ⟨r,hr,hm,hw⟩
    · rw [← he]
      exact hopt.2 ν hν m
    · let r' : an p μ₀:=⟨r,μ,rs,h,hr⟩
      have ls : r' ∈ ac p μ₀ μ:=⟨rs,h,hr⟩
      exact (aF hopt hν hm hw).mp (fj ls)
  · intro hle r hr
    obtain ⟨m,w,hm,hw⟩:=r.exists_newPartner
    exact (aF hopt hν hm hw).mpr
      (((aF hopt hμ hm hw).mp hr).trans (hle m))
def cf (ν : {ν : ztM n // IsStable p ν}) :
    LowerSet (an p μ₀):=
  ⟨ac p μ₀ ν.val,fun _ _ hrs hs ↦ hrs ν.val hs⟩
theorem cI (hopt : am p μ₀) :
    Function.Bijective (cf (p:=p) (μ₀:=μ₀)):=by
  constructor
  · intro μ ν h
    have he : ac p μ₀ μ.val = ac p μ₀ ν.val:=
      congrArg (fun I : LowerSet (an p μ₀) ↦ I.carrier) h
    have hμν:=(ay hopt μ.property ν.property).mp he.le
    have hνμ:=(ay hopt ν.property μ.property).mp he.ge
    exact Subtype.ext (Equiv.ext fun m ↦ (p.manRank m).injective ((hμν m).antisymm (hνμ m)))
  · intro I
    let F:=Set.range fun ν : {ν : ztM n // IsStable p ν} ↦
      ac p μ₀ ν.val
    have rg : ∅ ∈ F:=⟨⟨μ₀,hopt.1⟩,oT hopt.1⟩
    have rc : ∀ ⦃A B⦄,A ∈ F->B ∈ F->A ∩ B ∈ F:=by
      rintro _ _ ⟨μ,rfl⟩ ⟨ν,rfl⟩
      obtain ⟨τ,hτ,he⟩:=mC hopt μ.property ν.property
      exact ⟨⟨τ,hτ⟩,he⟩
    have rR : ∀ ⦃A B⦄,A ∈ F->B ∈ F->A ∪ B ∈ F:=by
      rintro _ _ ⟨μ,rfl⟩ ⟨ν,rfl⟩
      obtain ⟨τ,hτ,he⟩:=fc hopt μ.property ν.property
      exact ⟨⟨τ,hτ⟩,he⟩
    have pM (r : an p μ₀) : ∃ A ∈ F,r ∈ A:=by
      obtain ⟨ν,rs,h,hr⟩:=r.property
      exact ⟨_,⟨⟨ν,h.isStable_end⟩,rfl⟩,⟨rs,h,hr⟩⟩
    have sD : ∀ ⦃r s : an p μ₀⦄,(∀ A ∈ F,s ∈ A->r ∈ A)->s ∈ I->r ∈ I:=by
      intro r s hrs hs
      refine I.lower (show r ≤ s from fun ν hν ↦ ?_) hs
      obtain ⟨rs,h,ls⟩:=hν
      exact hrs _ ⟨⟨ν,h.isStable_end⟩,rfl⟩ ⟨rs,h,ls⟩
    have hI : (I : Set (an p μ₀)) ∈ F:=
      nr rg rc rR pM sD
    obtain ⟨ν,hν⟩:=hI
    exact ⟨ν,LowerSet.ext hν⟩
noncomputable def d9 (hopt : am p μ₀) :
    {ν : ztM n // IsStable p ν} ≃ LowerSet (an p μ₀):=
  Equiv.ofBijective cf (cI hopt)
end CompLP
end
section
open StableMarriage
namespace CompLP
variable {n : ℕ} {p : ztP n} {μ₀ μ : ztM n}
def eP (hopt : am p μ₀) (hμ : IsStable p μ)
    {ρ : Equiv.Perm (Fin n)} (hρ : ab p μ ρ) : an p μ₀:=
  ⟨bf μ ρ,by
    obtain ⟨rs,hrs⟩:=bF hopt hμ
    have gD : aK p μ [ρ] (af μ ρ):=
      .cons hμ hρ (.nil (hρ.isStable_eliminate hμ))
    refine ⟨_,rs ++ [ρ],hrs.append gD,?_⟩
    simp [hrs.rotationLabels_append,ap]⟩
theorem em (hopt : am p μ₀)
    (hμ : IsStable p μ) {ρ : Equiv.Perm (Fin n)} (hρ : ab p μ ρ) :
    eP hopt hμ hρ ∉ ac p μ₀ μ:=by
  obtain ⟨m,hm,_⟩:=(ab.isCycle hρ)
  exact fun hr ↦ (not_le_of_gt (hρ.manRank_lt_eliminate_of_moved hm))
    ((aF hopt hμ (m:=m) hm
      (cZ hm)).mp hr)
end CompLP
end
section
open StableMarriage MeasureTheory
open scoped BigOperators ENNReal
namespace CompLP
def aS {n : ℕ} (p : ztP n) (M σ : ztM n) : Prop:=
  ∀ i ∈ σ.support,a4 p M i (M (σ i))
theorem dv {n : ℕ}
    {p : ztP n} {M σ : ztM n} :
    aS p M σ ↔
      ∀ ρ ∈ σ.cycleFactorsFinset,ab p M ρ:=by
  constructor
  · intro h ρ hρ
    obtain ⟨hc,heq⟩:=Equiv.Perm.mem_cycleFactorsFinset_iff.mp hρ
    refine (ab.mk (hc) (fun i hi ↦ ?_))
    have ls:=Equiv.Perm.mem_support.mpr hi
    rw [heq i ls]
    exact h i (Equiv.Perm.mem_cycleFactorsFinset_support_le hρ ls)
  · intro h i hi
    obtain ⟨ρ,hρ,ls⟩:=
      Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hi
    rw [← (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hρ).2 i ls]
    exact (ab.successor (h ρ hρ)) i (Equiv.Perm.mem_support.mp ls)
theorem jT {n : ℕ} (σ : ztM n) :
    σ.support.card = ∑ ρ ∈ σ.cycleFactorsFinset,ρ.support.card:=by
  have hs : σ.cycleFactorsFinset.biUnion (fun ρ ↦ ρ.support) = σ.support:=by
    ext i
    rw [Finset.mem_biUnion]
    exact Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.symm
  refine (congrArg Finset.card hs.symm).trans (Finset.card_biUnion ?_)
  intro ρ hρ τ hτ hne
  exact Equiv.Perm.disjoint_iff_disjoint_support.mp
    (σ.cycleFactorsFinset_pairwise_disjoint hρ hτ hne)
end CompLP
end
section
open Set
open scoped BigOperators
namespace CompLP
variable {ι : Type*} {J : Fs ι} {a : ι->ℝ} {A b : ℝ}
end CompLP
end
section
open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal
namespace CompLP
section Measures
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α]
variable [Fintype α] [DiscreteMeasurableSpace α]
end Measures
end CompLP
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace CompLP
open scoped Classical in
noncomputable def eS {n : ℕ} (k : ℕ)
    (A : Fs (Fin n)) (F : Fin n->Fs (Fin n)) : Fs (Equiv.Perm (Fin n)):=
  Finset.univ.filter fun σ ↦ σ.support.card = k /\
    ∀ i ∈ σ.support,i ∉ A /\ σ i ∉ F i
theorem lF {n k : ℕ} {A : Fs (Fin n)}
    {F : Fin n->Fs (Fin n)} {σ : ztM n} :
    σ ∈ eS k A F ↔ σ.support.card = k /\
      ∀ i ∈ σ.support,i ∉ A /\ σ i ∉ F i:=by
  classical
  simp [eS]
noncomputable def gQ {n : ℕ} (μ : ztM n)
    (aQ : ad n->Bool) (i : Fin n) : Fs (Fin n):=by
  classical
  exact Finset.univ.filter fun j ↦ ¬ ∃ q : cp aQ (μ.symm i),
    q.val.val.val.1 = μ.symm j
end CompLP
end
section
open StableMarriage
open scoped BigOperators ENNReal
namespace CompLP
end CompLP
end
section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace CompLP
noncomputable def forwardCellFlag (x y : ℝ) (z : ℝ × ℝ) : Bool:=by
  classical
  exact decide (z ∈ dr x y)
@[simp] theorem forwardCellFlag_eq_true {x y : ℝ} {z : ℝ × ℝ} :
    forwardCellFlag x y z = true ↔ z ∈ dr x y:=by
  classical
  simp [forwardCellFlag]
noncomputable def d6 {n : ℕ} (d : al n)
    (z : bM n) (q : ad n) : Bool:=
  forwardCellFlag (aL d q.val.1).1 (aL d q.val.2).2 (z q)
theorem oG {n : ℕ} (d : al n)
    (z : bM n) (aQ : ad n->Bool) :
    d6 d z = aQ ↔ z ∈ fn d aQ:=by
  rw [funext_iff,fn,mem_univ_pi]
  apply forall_congr'
  intro q
  cases aQ q with
  | false => 
    simp [dc,d6,← Bool.not_eq_true]
  | true => 
    simp [dc,d6]
end CompLP
end
section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace CompLP
abbrev bU {n : ℕ} (aQ : ad n->Bool):=
  cn aQ->ℝ
abbrev pP {n : ℕ} (aQ : ad n->Bool):=
  (i : Fin n)->cp aQ i->ℝ × ℝ
def cS {n : ℕ} (aQ : ad n->Bool) :
    bM n->bU aQ × pP aQ:=
  Prod.map id (ka aQ) ∘ gE aQ
theorem ln {n : ℕ} (aQ : ad n->Bool) :
    Measurable (cS aQ):=
  (measurable_id.prodMap (ka aQ).measurable).comp
    (iE aQ)
end CompLP
end
section
open MeasureTheory Set StableMarriage
namespace CompLP
noncomputable def f5 {n : ℕ} (d : al n)
    (aQ : ad n->Bool) (ρ : ztM n)
    (a : bU aQ) (m : Fin n) : ℝ:=
  if hm : ρ m ≠ m then
    let q : ad n:=⟨(m,ρ m),hm.symm⟩
    if hq : aQ q = true then a ⟨q,hq⟩ - (aL d m).1 else 0
  else 0
end CompLP
end
section
namespace CompLP
variable {α : Type*} [PartialOrder α]
def dC (r : α) : LowerSet α:=
  ⟨(Set.Ici r)ᶜ,fun _ _ hst ht hrs ↦ ht (hrs.trans hst)⟩
@[simp] theorem mem_singletonAnchorIdeal {r s : α} :
    s ∈ dC r ↔ ¬ r ≤ s:=
  Iff.rfl
theorem la [Finite α] (I : LowerSet α) (r : α) :
    I = dC r ↔ ∀ s : α,Minimal (fun t : α ↦ t ∉ I) s ↔ s = r:=
  ⟨fun h s ↦ h.symm ▸
    minimal_iff_eq (fun hr ↦ (mem_singletonAnchorIdeal.mp hr) le_rfl)
      (fun _ ht ↦ not_not.mp fun hrt ↦ ht (mem_singletonAnchorIdeal.mpr hrt)),
    fun h ↦ LowerSet.ext (Set.ext fun s ↦
      show s ∈ I ↔ ¬ r ≤ s from
      ⟨fun hs hrs ↦ ((h r).mpr rfl).prop (I.lower hrs hs),
        fun hrs ↦ Classical.byContradiction fun hs ↦
          let ⟨t,hts,ht⟩:=Finite.exists_le_minimal (p:=fun t : α ↦ t ∉ I) hs
          hrs (by simpa only [(h t).mp ht] using hts)⟩)⟩
end CompLP
end
section
open StableMarriage
namespace CompLP
variable {n : ℕ} {p : ztP n} {μ₀ μ : ztM n}
def an.IsExposedAt (r : an p μ₀) (μ : ztM n) : Prop:=
  ab p μ r.val.cycle /\ bf μ r.val.cycle = r.val
theorem an.isExposedAt_iff_minimal (hopt : am p μ₀) (hμ : IsStable p μ)
    (r : an p μ₀) :
    r.IsExposedAt μ ↔ Minimal (fun s ↦ s ∉ ac p μ₀ μ) r:=by
  rw [minimal_iff_forall_lt]
  constructor
  · rintro ⟨he,hl⟩
    have hr : eP hopt hμ he = r:=Subtype.ext hl
    refine ⟨hr ▸ em hopt hμ he,?_⟩
    intro s hsr
    exact not_not_intro
      ((an.lt_iff_before_exposure hopt hsr.ne).mp hsr μ hμ he hl)
  · classical
    rintro ⟨hr,pN⟩
    let I:=cf (μ₀:=μ₀) ⟨μ,hμ⟩
    let J : LowerSet (an p μ₀):=
      ⟨insert r (I : Set (an p μ₀)),by
        intro s t hst ht
        rcases Set.mem_insert_iff.mp ht with rfl | ht
        · rcases eq_or_lt_of_le hst with rfl | hsr
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (not_not.mp (pN hsr))
        · exact Set.mem_insert_of_mem _ (I.lower hst ht)⟩
    let e:=d9 hopt
    let ν:=e.symm J
    have hν : ac p μ₀ ν.val = (J : Set (an p μ₀)):=
      congrArg (fun K : LowerSet (an p μ₀) ↦ (K : Set (an p μ₀)))
        (e.apply_symm_apply J)
    have hle : ac p μ₀ μ ⊆ ac p μ₀ ν.val:=by
      rw [hν]
      exact fun s hs ↦ Set.mem_insert_of_mem _ hs
    have hne : μ ≠ ν.val:=by
      intro h
      apply hr
      rw [h,hν]
      exact Set.mem_insert r _
    obtain ⟨ρ,hρ,kw⟩:=fM hμ ν.property
      ((ay hopt hμ ν.property).mp hle) hne
    let q:=eP hopt hμ hρ
    obtain ⟨rs,hrs⟩:=bF hopt hμ
    have qX:=hρ.isStable_eliminate hμ
    have gD : aK p μ [ρ] (af μ ρ):=
      .cons hμ hρ (.nil qX)
    have hq : q ∈ ac p μ₀ (af μ ρ):=by
      apply (hrs.append gD).mem_eliminatedRotations_iff.mpr
      simp [hrs.rotationLabels_append,ap,q,eP]
    have hq':=(ay hopt qX ν.property).mpr kw hq
    rw [hν] at hq'
    have hqr : q = r:=(Set.mem_insert_iff.mp hq').resolve_right
      (em hopt hμ hρ)
    rw [← hqr]
    exact ⟨hρ,rfl⟩
noncomputable def aD (hopt : am p μ₀) (r : an p μ₀) :
    {ν : ztM n // IsStable p ν}:=
  (d9 hopt).symm (dC r)
theorem cd
    (hopt : am p μ₀) (r : an p μ₀) :
    ac p μ₀ (aD hopt r).val = (Set.Ici r)ᶜ:=
  congrArg (fun I : LowerSet (an p μ₀) ↦ (I : Set (an p μ₀)))
    ((d9 hopt).apply_symm_apply (dC r))
theorem dN (hopt : am p μ₀) (r : an p μ₀)
    (ν : {ν : ztM n // IsStable p ν}) :
    ν = aD hopt r ↔
      ∀ s : an p μ₀,s.IsExposedAt ν.val ↔ s = r:=by
  let e:=d9 hopt
  change ν = e.symm (dC r) ↔ _
  rw [← e.apply_eq_iff_eq,e.apply_symm_apply,la]
  simp only [an.isExposedAt_iff_minimal hopt ν.property]
  rfl
end CompLP
end
section
open StableMarriage
namespace CompLP
variable {n : ℕ} {p : ztP n} {μ₀ μ ν : ztM n} {r : an p μ₀}
def an.IsUndoableAt (r : an p μ₀) (ν : ztM n) : Prop:=
  ∃ μ,IsStable p μ /\ r.IsExposedAt μ /\ af μ r.val.cycle = ν
theorem an.IsExposedAt.eliminatedRotations_eliminate
    (he : r.IsExposedAt μ) (hopt : am p μ₀) (hμ : IsStable p μ) :
    ac p μ₀ (af μ r.val.cycle) =
      insert r (ac p μ₀ μ):=by
  obtain ⟨rs,hrs⟩:=bF hopt hμ
  have gD : aK p μ [r.val.cycle] (af μ r.val.cycle):=
    .cons hμ he.1 (.nil (he.1.isStable_eliminate hμ))
  ext s
  rw [(hrs.append gD).mem_eliminatedRotations_iff,hrs.rotationLabels_append,
    List.mem_append,← hrs.mem_eliminatedRotations_iff]
  simp only [ap,List.mem_singleton,he.2,Set.mem_insert_iff]
  constructor
  · rintro (hs | hs)
    · exact Or.inr hs
    · exact Or.inl (Subtype.ext hs)
  · rintro (hs | hs)
    · exact Or.inr (congrArg (fun x : an p μ₀ ↦ x.val) hs)
    · exact Or.inl hs
theorem an.IsExposedAt.eliminatedRotations_eq_diff
    (he : r.IsExposedAt μ) (hopt : am p μ₀) (hμ : IsStable p μ)
    (gD : af μ r.val.cycle = ν) :
    ac p μ₀ μ = ac p μ₀ ν \ {r}:=by
  have pj:=((r.isExposedAt_iff_minimal hopt hμ).mp he).prop
  rw [← gD,he.eliminatedRotations_eliminate hopt hμ]
  ext s
  simp only [Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff]
  exact ⟨fun hs ↦ ⟨Or.inr hs,fun h ↦ pj (h ▸ hs)⟩,
    fun ⟨hs,hne⟩ ↦ hs.resolve_left hne⟩
theorem an.isUndoableAt_iff_maximal (hopt : am p μ₀) (hν : IsStable p ν)
    (r : an p μ₀) :
    r.IsUndoableAt ν ↔ Maximal (fun s ↦ s ∈ ac p μ₀ ν) r:=by
  constructor
  · rintro ⟨μ,hμ,he,rfl⟩
    rw [he.eliminatedRotations_eliminate hopt hμ,maximal_iff_forall_gt]
    refine ⟨Set.mem_insert _ _,fun s hrs hs ↦ ?_⟩
    have rx:=(Set.mem_insert_iff.mp hs).resolve_left hrs.ne.symm
    exact ((r.isExposedAt_iff_minimal hopt hμ).mp he).prop (hrs.le _ rx)
  · intro qR
    let I:=cf (μ₀:=μ₀) ⟨ν,hν⟩
    let J : LowerSet (an p μ₀):=
      ⟨(I : Set (an p μ₀)) \ {r},by
        intro b a hab hb
        refine ⟨I.lower hab hb.1,?_⟩
        intro ha
        have har : a = r:=Set.mem_singleton_iff.mp ha
        subst a
        exact hb.2 (Set.mem_singleton_iff.mpr ((qR.2 hb.1 hab).antisymm hab))⟩
    let e:=d9 hopt
    let μ:=e.symm J
    have hμI : ac p μ₀ μ.val = (J : Set (an p μ₀)):=
      congrArg (fun K : LowerSet (an p μ₀) ↦ (K : Set (an p μ₀)))
        (e.apply_symm_apply J)
    have he : r.IsExposedAt μ.val:=by
      rw [an.isExposedAt_iff_minimal hopt μ.property,minimal_iff_forall_lt,hμI]
      refine ⟨fun h ↦ h.2 (Set.mem_singleton r),fun s hsr hn ↦ hn ?_⟩
      exact ⟨I.lower hsr.le qR.prop,fun h ↦ hsr.ne (Set.mem_singleton_iff.mp h)⟩
    have rG : ac p μ₀ (af μ.val r.val.cycle) =
        ac p μ₀ ν:=by
      rw [he.eliminatedRotations_eliminate hopt μ.property,hμI]
      change insert r ((I : Set (an p μ₀)) \ {r}) = (I : Set (an p μ₀))
      rw [Set.insert_sdiff_singleton]
      exact Set.insert_eq_of_mem (show r ∈ I from qR.prop)
    have qX:=he.1.isStable_eliminate μ.property
    have sl : (⟨af μ.val r.val.cycle,qX⟩ :
        {τ : ztM n // IsStable p τ}) = ⟨ν,hν⟩:=
      (cI hopt).1 (LowerSet.ext rG)
    exact ⟨μ.val,μ.property,he,congrArg Subtype.val sl⟩
end CompLP
end
section
open StableMarriage
namespace CompLP
variable {n : ℕ} {p : ztP n} {μ₀ ν : ztM n} {σ : Equiv.Perm (Fin n)}
def aq (p : ztP n) (ν : ztM n) (σ : Equiv.Perm (Fin n)) : Prop:=
  ab (ce p) ν.symm σ
def ao (ν : ztM n) (σ : Equiv.Perm (Fin n)) : ztM n:=
  (af ν.symm σ).symm
theorem aq.undo_stable
    (hσ : aq p ν σ) (hν : IsStable p ν) :
    IsStable p (ao ν σ):=by
  apply cR.mp
  simpa only [ao,Equiv.symm_symm] using
    (show ab (ce p) ν.symm σ from hσ).isStable_eliminate
      (cR.mpr hν)
theorem aq.forward_exposed
    (hσ : aq p ν σ) (hν : IsStable p ν) :
    ab p (ao ν σ) (aY ν.symm σ):=by
  simpa only [ao,swapProfile_swapProfile] using
    (show ab (ce p) ν.symm σ from hσ).isExposedRotation_swap_eliminate
      (cR.mpr hν)
theorem cV (ν : ztM n) (σ : Equiv.Perm (Fin n)) :
    af (ao ν σ) (aY ν.symm σ) = ν:=by
  simpa only [ao,Equiv.symm_symm] using
    gi ν.symm σ
def aH (hopt : am p μ₀) (hν : IsStable p ν)
    (σ : {σ : Equiv.Perm (Fin n) // aq p ν σ}) : an p μ₀:=
  eP hopt (σ.property.undo_stable hν) (σ.property.forward_exposed hν)
theorem bx (hopt : am p μ₀) (hν : IsStable p ν)
    (σ : {σ : Equiv.Perm (Fin n) // aq p ν σ}) :
    ac p μ₀ (ao ν σ.val) =
      ac p μ₀ ν \ {aH hopt hν σ}:=
  (show (aH hopt hν σ).IsExposedAt (ao ν σ.val)
    from ⟨σ.property.forward_exposed hν,rfl⟩).eliminatedRotations_eq_diff
      hopt (σ.property.undo_stable hν) (cV ν σ.val)
theorem gf (hopt : am p μ₀) (hν : IsStable p ν)
    (σ : {σ : Equiv.Perm (Fin n) // aq p ν σ}) :
    Maximal (fun s ↦ s ∈ ac p μ₀ ν)
      (aH hopt hν σ):=
  (an.isUndoableAt_iff_maximal hopt hν _).mp
    ⟨ao ν σ.val,σ.property.undo_stable hν,
      ⟨σ.property.forward_exposed hν,rfl⟩,cV ν σ.val⟩
noncomputable def d5 (hopt : am p μ₀)
    (hν : IsStable p ν) :
    {σ : Equiv.Perm (Fin n) // aq p ν σ} ≃
      {r : an p μ₀ // Maximal (fun s ↦ s ∈ ac p μ₀ ν) r}:=by
  let f (σ : {σ : Equiv.Perm (Fin n) // aq p ν σ}) :
      {r : an p μ₀ // Maximal (fun s ↦ s ∈ ac p μ₀ ν) r}:=
    ⟨aH hopt hν σ,gf hopt hν σ⟩
  apply Equiv.ofBijective f
  constructor
  · intro σ τ h
    apply Subtype.ext
    apply Equiv.ext
    intro w
    have he:=congrArg
      (fun r : {r : an p μ₀ //
          Maximal (fun s ↦ s ∈ ac p μ₀ ν) r} ↦
        r.val.val.cycle (ν.symm w)) h
    change aY ν.symm σ.val (ν.symm w) =
      aY ν.symm τ.val (ν.symm w) at he
    exact ν.symm.injective (by simpa [aY] using he)
  · rintro ⟨r,hr⟩
    obtain ⟨μ,hμ,he,gD⟩:=(r.isUndoableAt_iff_maximal hopt hν).mpr hr
    let σ:=aY μ r.val.cycle
    have hσ : aq p ν σ:=by
      rw [← gD]
      exact he.1.isExposedRotation_swap_eliminate hμ
    have hund : ao ν σ = μ:=by
      rw [← gD,ao,gi,Equiv.symm_symm]
    have oD : aY ν.symm σ = r.val.cycle:=by
      rw [← gD]
      exact ko μ r.val.cycle
    refine ⟨⟨σ,hσ⟩,Subtype.ext (Subtype.ext ?_)⟩
    change bf (ao ν σ) (aY ν.symm σ) = r.val
    rw [hund,oD]
    exact he.2
end CompLP
end
section
open StableMarriage
namespace CompLP
variable {n : ℕ} {p : ztP n} {A N : ztM n} {ρ : Equiv.Perm (Fin n)}
theorem lE
    (rZ : ∀ m,ρ m ≠ m->N m = A m) :
    bf N ρ = bf A ρ:=by
  unfold bf
  congr 1
  funext m
  by_cases hm : ρ m = m
  · simp [hm]
  · simp [hm,rZ m hm]
end CompLP
end
section
open StableMarriage
namespace CompLP
variable {n : ℕ} {p : ztP n} {μ ρ σ : ztM n}
theorem aS.womanRank_eliminate_le
    (hσ : aS p μ σ) (w : Fin n) :
    p.womanRank w ((af μ σ).symm w) ≤ p.womanRank w (μ.symm w):=
  let ⟨m,hm⟩:=(af μ σ).surjective w
  have hle : p.womanRank (μ (σ m)) m ≤ p.womanRank (μ (σ m)) (σ m):=
    if he : σ m = m then (congrArg (p.womanRank (μ (σ m))) he.symm).le
    else by simpa only [Equiv.symm_apply_apply] using
      (a4.eligible (hσ m (Equiv.Perm.mem_support.mpr he))).2.le
  have oY : p.womanRank (af μ σ m)
      ((af μ σ).symm (af μ σ m)) ≤
        p.womanRank (af μ σ m) (μ.symm (af μ σ m)):=by
    have rX : (af μ σ).symm (μ (σ m)) = m:=
      (af μ σ).symm_apply_apply m
    simpa only [eliminateRotation_apply,rX,Equiv.symm_apply_apply] using hle
  hm ▸ oY
theorem aS.isStable_eliminate
    (hσ : aS p μ σ) (hμ : IsStable p μ) :
    IsStable p (af μ σ):=
  fun m w hb ↦
    have qc : p.womanRank w m < p.womanRank w (μ.symm w):=
      hb.2.2.trans_le (hσ.womanRank_eliminate_le w)
    have hne : μ m ≠ w:=fun h ↦ (ne_of_lt qc)
      (congrArg (p.womanRank w) ((μ.symm_apply_apply m).symm.trans (congrArg μ.symm h)))
    have pj : ¬ p.manRank m w < p.manRank m (μ m):=fun h ↦
      hμ m w ⟨hne,h,qc⟩
    if hm : σ m = m then
      pj (by simpa only [eliminateRotation_apply,hm] using hb.2.1)
    else
      have ri : p.manRank m (μ m) < p.manRank m w:=
        lt_of_le_of_ne (le_of_not_gt pj) (fun he ↦ hne ((p.manRank m).injective he))
      (not_lt_of_ge ((a4.min_rank (hσ m (Equiv.Perm.mem_support.mpr hm))) w ⟨ri,qc⟩)) hb.2.1
theorem aS.undo_stable
    (hσ : aS (ce p) μ.symm σ) (hμ : IsStable p μ) :
    IsStable p (ao μ σ):=
  cR.mp (hσ.isStable_eliminate (cR.mpr hμ))
theorem iv (μ σ : ztM n) (w : Fin n) :
    (ao μ σ).symm w = μ.symm (σ w):=
  rfl
end CompLP
end
section
open StableMarriage
namespace CompLP
variable {n : ℕ} {p : ztP n} {μ₀ ν : ztM n}
abbrev aR (p : ztP n) (μ₀ ν : ztM n):=
  {r : an p μ₀ // Maximal (fun s ↦ s ∈ ac p μ₀ ν) r}
def jb (hν : IsStable p ν)
    (D : Set (aR p μ₀ ν)) : LowerSet (an p μ₀):=
  ⟨ac p μ₀ ν \ (Subtype.val '' D),by
    let I:=cf (μ₀:=μ₀) ⟨ν,hν⟩
    intro b a hab hb
    refine ⟨I.lower hab hb.1,?_⟩
    rintro ⟨r,hr,rfl⟩
    exact hb.2 ⟨r,hr,hab.antisymm (r.property.2 hb.1 hab)⟩⟩
theorem iC (hν : IsStable p ν)
    (D : Set (aR p μ₀ ν)) (r : aR p μ₀ ν) :
    r.val ∈ jb hν D ↔ r ∉ D:=by
  change (r.val ∈ ac p μ₀ ν /\ r.val ∉ Subtype.val '' D) ↔ r ∉ D
  rw [and_iff_right r.property.1,Subtype.val_injective.mem_set_image]
def mG (hν : IsStable p ν) :
    Set (aR p μ₀ ν) ↪ LowerSet (an p μ₀):=
  ⟨jb hν,by
    intro D E h
    ext r
    apply not_iff_not.mp
    rw [← iC hν D r,
      ← iC hν E r,h]⟩
noncomputable def b5 (hopt : am p μ₀) (hν : IsStable p ν) :
    Set (aR p μ₀ ν) ↪ {μ : ztM n // IsStable p μ}:=
  (mG hν).trans
    (d9 hopt).symm.toEmbedding
theorem bO (hopt : am p μ₀)
    (hν : IsStable p ν) (D : Set (aR p μ₀ ν)) :
    ac p μ₀ (b5 hopt hν D).val =
      ac p μ₀ ν \ (Subtype.val '' D):=
  congrArg (fun I : LowerSet (an p μ₀) ↦ (I : Set (an p μ₀)))
    ((d9 hopt).apply_symm_apply (jb hν D))
end CompLP
end
section
open StableMarriage
namespace CompLP
theorem nc {α : Type*} [PartialOrder α]
    (I : LowerSet α) (D : Set α) (hD : ∀ t ∈ D,Maximal (· ∈ I) t) (s : α) :
    Minimal (· ∉ (I : Set α) \ D) s ↔
      s ∈ D \/ (Minimal (· ∉ I) s /\ ∀ t ∈ D,¬ t < s):=by
  simp only [minimal_iff_forall_lt,not_not]
  constructor
  · rintro ⟨hs,qJ⟩
    by_cases hsD : s ∈ D
    · exact Or.inl hsD
    · exact Or.inr ⟨⟨fun hsI ↦ hs ⟨hsI,hsD⟩,fun _ hts ↦ (qJ hts).1⟩,
        fun _ htD hts ↦ (qJ hts).2 htD⟩
  · rintro (hsD | ⟨⟨hsI,qJ⟩,rB⟩)
    · have hsI:=(hD s hsD).prop
      refine ⟨fun h ↦ h.2 hsD,fun t hts ↦ ⟨I.lower hts.le hsI,?_⟩⟩
      exact fun htD ↦ hts.not_ge ((hD t htD).2 hsI hts.le)
    · exact ⟨fun h ↦ hsI h.1,fun t hts ↦ ⟨qJ hts,fun htD ↦ rB t htD hts⟩⟩
variable {n : ℕ} {p : ztP n} {μ₀ μ : ztM n}
theorem fa
    (hopt : am p μ₀) (hμ : IsStable p μ)
    (D : Set (aR p μ₀ μ)) (s : an p μ₀) :
    s.IsExposedAt (b5 hopt hμ D).val ↔
      s ∈ Subtype.val '' D \/ (s.IsExposedAt μ /\ ∀ t ∈ Subtype.val '' D,¬ t < s):=by
  rw [an.isExposedAt_iff_minimal hopt (b5 hopt hμ D).property,
    an.isExposedAt_iff_minimal hopt hμ,
    bO]
  let I:=cf (μ₀:=μ₀) ⟨μ,hμ⟩
  apply nc I
  rintro _ ⟨t,_,rfl⟩
  exact t.property
theorem go (hopt : am p μ₀) (r : an p μ₀)
    (D : Set (aR p μ₀ (aD hopt r).val)) :
    r.IsExposedAt
      (b5 hopt (aD hopt r).property D).val ↔
      ∀ s ∈ Subtype.val '' D,¬ s < r:=by
  let A:=aD hopt r
  have hA : r.IsExposedAt A.val:=((dN hopt r A).mp rfl r).mpr rfl
  have hrI : r ∉ ac p μ₀ A.val:=
    ((an.isExposedAt_iff_minimal hopt A.property r).mp hA).prop
  have hrD : r ∉ Subtype.val '' D:=by
    rintro ⟨s,_,hs⟩
    exact hrI (hs ▸ s.property.prop)
  rw [fa hopt A.property D r]
  exact ⟨fun h ↦ (h.resolve_left hrD).2,fun h ↦ Or.inr ⟨hA,h⟩⟩
theorem oB (hopt : am p μ₀) (r : an p μ₀)
    (D : Set (aR p μ₀ (aD hopt r).val))
    (hr : r.IsExposedAt
      (b5 hopt (aD hopt r).property D).val)
    (s : an p μ₀) :
    s.IsExposedAt
      (b5 hopt (aD hopt r).property D).val ↔
      s = r \/ s ∈ Subtype.val '' D:=by
  let A:=aD hopt r
  have rB:=(go hopt r D).mp hr
  rw [fa hopt A.property D s,
    (dN hopt r A).mp rfl s]
  constructor
  · rintro (hsD | ⟨hsr,_⟩)
    · exact Or.inr hsD
    · exact Or.inl hsr
  · rintro (rfl | hsD)
    · exact Or.inr ⟨rfl,rB⟩
    · exact Or.inl hsD
end CompLP
end
section
open StableMarriage
namespace CompLP
variable {n : ℕ} {p : ztP n} {μ₀ ν : ztM n} {σ τ : Equiv.Perm (Fin n)}
theorem aq.persist_undo (hτ : aq p ν τ)
    (hσ : aq p ν σ) (hne : τ ≠ σ) :
    aq p (ao ν σ) τ:=by
  simpa only [aq,ao,Equiv.symm_symm] using
    (show ab (ce p) ν.symm τ from hτ).persist_eliminate hσ hne
theorem aq.undo_comm (hσ : aq p ν σ)
    (hτ : aq p ν τ) (hne : σ ≠ τ) :
    ao (ao ν σ) τ =
      ao (ao ν τ) σ:=by
  simpa only [ao,Equiv.symm_symm] using
    congrArg (fun μ : ztM n ↦ μ.symm)
      ((show ab (ce p) ν.symm σ from hσ).eliminate_comm hτ hne)
theorem jM (hopt : am p μ₀)
    (hν : IsStable p ν) (hτ : aq p ν τ)
    (hσ : aq p ν σ) (hne : τ ≠ σ) :
    aH hopt (hσ.undo_stable hν) ⟨τ,hτ.persist_undo hσ hne⟩ =
      aH hopt hν ⟨τ,hτ⟩:=by
  let a:=aH hopt hν ⟨σ,hσ⟩
  let b:=aH hopt hν ⟨τ,hτ⟩
  let b':=aH hopt (hσ.undo_stable hν)
    ⟨τ,hτ.persist_undo hσ hne⟩
  have hba : b ≠ a:=fun he ↦ hne
    (congrArg Subtype.val ((d5 hopt hν).injective
      (Subtype.ext he)))
  have hb:=(gf hopt hν ⟨τ,hτ⟩).prop
  change b' = b
  by_contra hne'
  have hbmem :
      b ∈ ac p μ₀ (ao (ao ν σ) τ):=by
    rw [bx hopt (hσ.undo_stable hν)
      ⟨τ,hτ.persist_undo hσ hne⟩,
      bx hopt hν ⟨σ,hσ⟩]
    exact ⟨⟨hb,fun he ↦ hba (Set.mem_singleton_iff.mp he)⟩,
      fun he ↦ hne' (Set.mem_singleton_iff.mp he).symm⟩
  rw [hσ.undo_comm hτ hne.symm,
    bx hopt (hτ.undo_stable hν)
      ⟨σ,hσ.persist_undo hτ hne.symm⟩,
    bx hopt hν ⟨τ,hτ⟩] at hbmem
  exact hbmem.1.2 (Set.mem_singleton _)
end CompLP
end
section
open StableMarriage
namespace CompLP
variable {n : ℕ} {p : ztP n} {μ₀ μ ν : ztM n} {hopt : am p μ₀}
inductive d3 (hopt : am p μ₀) :
    ztM n->List (an p μ₀)->ztM n->Prop where
  | nil {ν : ztM n} (hν : IsStable p ν) : d3 hopt ν [] ν
  | cons {ν τ : ztM n} {r : an p μ₀} {rs : List (an p μ₀)}
      (hν : IsStable p ν)
      (σ : {σ : Equiv.Perm (Fin n) // aq p ν σ})
      (pL : aH hopt hν σ = r)
      (rest : d3 hopt (ao ν σ.val) rs τ) :
      d3 hopt ν (r :: rs) τ
theorem d3.isStable_end {rs : List (an p μ₀)}
    (h : d3 hopt ν rs μ) : IsStable p μ:=by
  induction h with
  | nil hν => exact hν
  | cons _ _ _ _ ih => exact ih
theorem d3.eliminatedRotations_end {rs : List (an p μ₀)}
    (h : d3 hopt ν rs μ) :
    ac p μ₀ μ = ac p μ₀ ν \ {r | r ∈ rs}:=by
  induction h with
  | nil => simp
  | cons hν σ pL _ ih => 
    rw [ih,bx hopt hν σ,pL,Set.sdiff_sdiff]
    congr 1
    ext r
    simp only [Set.mem_union,Set.mem_singleton_iff,Set.mem_ofPred_eq,List.mem_cons]
theorem ow {α : Type*} [PartialOrder α] {I : Set α} {r s : α}
    (hs : Maximal (fun q ↦ q ∈ I) s) (hne : s ≠ r) :
    Maximal (fun q ↦ q ∈ I \ {r}) s:=
  ⟨⟨hs.prop,fun h ↦ hne (Set.mem_singleton_iff.mp h)⟩,fun _ h hsq ↦ hs.2 h.1 hsq⟩
theorem lc (hopt : am p μ₀) (hν : IsStable p ν)
    (rs : List (an p μ₀)) (hnd : rs.Nodup)
    (qR : ∀ r ∈ rs,Maximal (fun q ↦ q ∈ ac p μ₀ ν) r) :
    ∃ μ,d3 hopt ν rs μ:=by
  induction rs generalizing ν with
  | nil => exact ⟨ν,.nil hν⟩
  | cons r rs ih => 
    have hr:=qR r List.mem_cons_self
    let e:=d5 hopt hν
    let σ:=e.symm ⟨r,hr⟩
    have pL : aH hopt hν σ = r:=
      congrArg Subtype.val (e.apply_symm_apply ⟨r,hr⟩)
    have gD:=bx hopt hν σ
    rw [pL] at gD
    have oZ (s : an p μ₀) (hs : s ∈ rs) :
        Maximal
          (fun q ↦ q ∈ ac p μ₀ (ao ν σ.val)) s:=by
      rw [gD]
      exact ow (qR s (List.mem_cons_of_mem r hs))
        (fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ hs))
    obtain ⟨μ,hpath⟩:=
      ih (σ.property.undo_stable hν) (List.nodup_cons.mp hnd).2 oZ
    exact ⟨μ,.cons hν σ pL hpath⟩
theorem gP
    (hopt : am p μ₀) (hν : IsStable p ν)
    (D : Set (aR p μ₀ ν)) (rs : List (an p μ₀))
    (hnd : rs.Nodup) (rb : {r | r ∈ rs} = Subtype.val '' D) :
    d3 hopt ν rs (b5 hopt hν D).val:=by
  have qR (r : an p μ₀) (hr : r ∈ rs) :
      Maximal (fun q ↦ q ∈ ac p μ₀ ν) r:=by
    obtain ⟨s,_,rfl⟩:=rb ▸ (show r ∈ {r | r ∈ rs} from hr)
    exact s.property
  obtain ⟨μ,hpath⟩:=lc hopt hν rs hnd qR
  have hideal : ac p μ₀ μ =
      ac p μ₀ (b5 hopt hν D).val:=by
    rw [hpath.eliminatedRotations_end,rb,bO]
  have heq : (⟨μ,hpath.isStable_end⟩ : {a : ztM n // IsStable p a}) =
      b5 hopt hν D:=
    (cI hopt).1 (LowerSet.ext hideal)
  exact congrArg Subtype.val heq ▸ hpath
theorem is (hopt : am p μ₀)
    (hν : IsStable p ν) (D : Set (aR p μ₀ ν)) :
    ∃ rs : List (an p μ₀),rs.Nodup /\ {r | r ∈ rs} = Subtype.val '' D /\
      d3 hopt ν rs (b5 hopt hν D).val:=by
  classical
  let A : Fs (an p μ₀):=(Subtype.val '' D).toFinite.toFinset
  have rb : {r | r ∈ A.toList} = Subtype.val '' D:=by
    ext r
    simp [A]
  exact ⟨A.toList,A.nodup_toList,rb,
    gP hopt hν D _ A.nodup_toList rb⟩
theorem nz {α : Type*} (hopt : am p μ₀)
    (hν : IsStable p ν) (rs : List α)
    (cycle : α->Equiv.Perm (Fin n)) (label : α->an p μ₀)
    (hnd : (rs.map cycle).Nodup)
    (he : ∀ x ∈ rs,aq p ν (cycle x))
    (hl : ∀ x (hx : x ∈ rs),aH hopt hν
      ⟨cycle x,he x hx⟩ = label x) :
    ∃ μ,aK (ce p) ν.symm (rs.map cycle) μ.symm /\
      d3 hopt ν (rs.map label) μ:=by
  induction rs generalizing ν with
  | nil => exact ⟨ν,.nil (cR.mpr hν),.nil hν⟩
  | cons a rs ih => 
    have hσ:=he a List.mem_cons_self
    have hν':=hσ.undo_stable hν
    have ru (x : α) (hx : x ∈ rs) : cycle x ≠ cycle a:=fun heq ↦
      (List.nodup_cons.mp hnd).1 (List.mem_map.mpr ⟨x,hx,heq⟩)
    have kw (x : α) (hx : x ∈ rs) :
        aq p (ao ν (cycle a)) (cycle x):=
      (he x (List.mem_cons_of_mem a hx)).persist_undo hσ (ru x hx)
    have rU (x : α) (hx : x ∈ rs) : aH hopt hν'
        ⟨cycle x,kw x hx⟩ = label x:=
      (jM hopt hν (he x (List.mem_cons_of_mem a hx))
        hσ (ru x hx)).trans (hl x (List.mem_cons_of_mem a hx))
    obtain ⟨μ,rA,ry⟩:=
      ih hν' (List.nodup_cons.mp hnd).2 kw rU
    refine ⟨μ,.cons (cR.mpr hν) hσ ?_,
      .cons hν ⟨cycle a,hσ⟩ (hl a List.mem_cons_self) ry⟩
    simpa only [ao,Equiv.symm_symm] using rA
theorem ir
    (hopt : am p μ₀) (hν : IsStable p ν)
    (rs : List {σ : Equiv.Perm (Fin n) // aq p ν σ}) (hnd : rs.Nodup) :
    ∃ μ,aK (ce p) ν.symm (rs.map Subtype.val) μ.symm /\
      d3 hopt ν (rs.map (aH hopt hν)) μ:=
  nz hopt hν rs Subtype.val (aH hopt hν)
    (hnd.map Subtype.val_injective) (fun σ _ ↦ σ.property) (fun _ _ ↦ rfl)
end CompLP
end
section
open StableMarriage
open scoped BigOperators
namespace CompLP
variable {n : ℕ} {p : ztP n} {μ₀ ν μ : ztM n} {hopt : am p μ₀}
def bI (r : an p μ₀) : ℕ:=
  r.val.cycle.support.card
theorem d3.partner_eq_of_fixed {rs : List (an p μ₀)}
    (h : d3 hopt ν rs μ) (m : Fin n)
    (hm : ∀ r ∈ rs,r.val.cycle m = m) : μ m = ν m:=by
  induction h with
  | nil => rfl
  | @cons a b r rs ha σ pL rest ih => 
    have oD : aY a.symm σ.val m = m:=
      congrArg (fun q : an p μ₀ ↦ q.val.cycle m) pL |>.trans
        (hm r List.mem_cons_self)
    have gD:=congrArg (fun M : ztM n ↦ M m)
      (cV a σ.val)
    change af (ao a σ.val)
      (aY a.symm σ.val) m = a m at gD
    rw [eliminateRotation_apply,oD] at gD
    exact (ih (fun q hq ↦ hm q (List.mem_cons_of_mem _ hq))).trans gD
structure a7 (hopt : am p μ₀) (K : ℕ) (r : an p μ₀) where
  removed : Fs (aR p μ₀ (aD hopt r).val)
  totalLength_le : (∑ s ∈ removed,bI s.val) ≤ K
  pivot_exposed : r.IsExposedAt
    (b5 hopt (aD hopt r).property removed).val
namespace a7
variable {K : ℕ} {r : an p μ₀}
theorem ext_removed {D E : a7 hopt K r} (h : D.removed = E.removed) :
    D = E:=by
  cases D
  cases E
  cases h
  rfl
noncomputable def matching (D : a7 hopt K r) : {M : ztM n // IsStable p M}:=
  b5 hopt (aD hopt r).property D.removed
theorem isExposedAt_matching_iff (D : a7 hopt K r) (s : an p μ₀) :
    s.IsExposedAt D.matching.val ↔ s = r \/ s ∈ Subtype.val ''
      (↑D.removed :
        Set (aR p μ₀ (aD hopt r).val)):=
  oB hopt r D.removed D.pivot_exposed s
theorem long_exposed_iff (D : a7 hopt K r) (hr : K < bI r)
    (s : an p μ₀) :
    (s.IsExposedAt D.matching.val /\ K < bI s) ↔ s = r:=by
  constructor
  · rintro ⟨he,hl⟩
    rcases (D.isExposedAt_matching_iff s).mp he with hs | ⟨t,ht,rfl⟩
    · exact hs
    · have ht' : t ∈ D.removed:=ht
      exact (not_lt_of_ge ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ht').trans
        D.totalLength_le) hl).elim
  · rintro rfl
    exact ⟨D.pivot_exposed,hr⟩
end a7
abbrev jK (p : ztP n) (μ₀ : ztM n) (K : ℕ):=
  {r : an p μ₀ // K < bI r}
noncomputable def pivotDecorationEmbedding (hopt : am p μ₀) (K : ℕ) :
    (Σ r : jK p μ₀ K,a7 hopt K r.val) ↪
      {M : ztM n // IsStable p M}:=
  ⟨fun a ↦ a.2.matching,by
    rintro ⟨r,D⟩ ⟨s,E⟩ h
    change D.matching = E.matching at h
    have he : r.val.IsExposedAt E.matching.val:=by
      rw [← h]
      exact D.pivot_exposed
    have hrs : r = s:=Subtype.ext ((E.long_exposed_iff s.property r.val).mp ⟨he,r.property⟩)
    subst s
    let e:=b5 hopt (aD hopt r.val).property
    have rG : (↑D.removed : Set _) = ↑E.removed:=e.injective h
    have hDE : D = E:=a7.ext_removed (Finset.coe_injective rG)
    cases hDE
    rfl⟩
end CompLP
end
section
open StableMarriage
open scoped BigOperators
namespace CompLP
variable {n : ℕ} {p : ztP n} {μ₀ μ ν : ztM n}
theorem aK.eq_mul_listProd {rs : List (Equiv.Perm (Fin n))}
    (h : aK p μ rs ν) : ν = μ * rs.prod:=by
  induction h with
  | nil => simp
  | cons _ _ _ ih => 
    rw [List.prod_cons,← mul_assoc]
    simpa only [af,Equiv.Perm.mul_def] using ih
theorem gn (hopt : am p μ₀) (hμ : IsStable p μ)
    (σ : {σ : Equiv.Perm (Fin n) // aq p μ σ}) :
    bI (aH hopt hμ σ) = σ.val.support.card:=by
  change (μ⁻¹ * σ.val * (μ⁻¹)⁻¹).support.card = _
  exact Equiv.Perm.card_support_conj
def eQ {σ : ztM n}
    (hσ : aS (ce p) μ.symm σ) :
    (↥σ.cycleFactorsFinset) ↪ {τ : Equiv.Perm (Fin n) // aq p μ τ}:=
  ⟨fun τ ↦ ⟨τ.val,dv.mp hσ τ.val τ.property⟩,
    fun _ _ h ↦ Subtype.ext (congrArg
      (fun t : {τ : Equiv.Perm (Fin n) // aq p μ τ} ↦ t.val) h)⟩
noncomputable def c0 (hopt : am p μ₀) (hμ : IsStable p μ)
    {σ : ztM n} (hσ : aS (ce p) μ.symm σ) :
    Fs (aR p μ₀ μ):=
  σ.cycleFactorsFinset.attach.map
    ((eQ hσ).trans (d5 hopt hμ).toEmbedding)
theorem jO (hopt : am p μ₀)
    (hμ : IsStable p μ) {σ : ztM n}
    (hσ : aS (ce p) μ.symm σ) :
    (∑ t ∈ c0 hopt hμ hσ,bI t.val) =
      σ.support.card:=by
  rw [c0,Finset.sum_map,jT]
  calc
    _ = ∑ t ∈ σ.cycleFactorsFinset.attach,t.val.support.card:=
      Finset.sum_congr rfl fun t _ ↦ gn hopt hμ
        (eQ hσ t)
    _ = _:=Finset.sum_attach σ.cycleFactorsFinset
      (fun t : Equiv.Perm (Fin n) ↦ t.support.card)
theorem ke (hopt : am p μ₀) (hμ : IsStable p μ)
    {σ : ztM n} (hσ : aS (ce p) μ.symm σ) (L : ℕ) :
    ((c0 hopt hμ hσ).filter
      (fun r ↦ bI r.val ≤ L)).card = (σ.cycleType.filter (· ≤ L)).card:=by
  rw [c0,Finset.filter_map,Finset.card_map]
  have qf (t : σ.cycleFactorsFinset) :
      bI (((eQ hσ).trans
        (d5 hopt hμ).toEmbedding) t).val = t.val.support.card:=
    gn hopt hμ (eQ hσ t)
  simp only [Function.comp_def,qf,Equiv.Perm.cycleType_def,Multiset.filter_map,Multiset.card_map]
  rw [Finset.filter_attach (fun t : ztM n ↦ t.support.card ≤ L),Finset.card_map,
    Finset.card_attach]
  rfl
theorem dj (hopt : am p μ₀)
    (hμ : IsStable p μ) {σ : ztM n}
    (hσ : aS (ce p) μ.symm σ) :
    (b5 hopt hμ (c0 hopt hμ hσ)).val =
      ao μ σ:=by
  classical
  let S:=σ.cycleFactorsFinset
  let f:=eQ hσ
  let rs:=S.attach.toList.map f
  have hnd : rs.Nodup:=S.attach.nodup_toList.map f.injective
  have rH : (rs.map Subtype.val).toFinset = S:=by
    ext τ
    simp only [List.mem_toFinset,List.mem_map,rs,Finset.mem_toList]
    constructor
    · rintro ⟨_,⟨t,_,rfl⟩,rfl⟩
      exact t.property
    · intro ht
      exact ⟨f ⟨τ,ht⟩,⟨⟨τ,ht⟩,Finset.mem_attach S _,rfl⟩,rfl⟩
  have hprod : (rs.map Subtype.val).prod = σ:=by
    let L:=rs.map Subtype.val
    have hc : (↑L.toFinset : Set (ztM n)).Pairwise (Function.onFun Commute id):=by
      rw [show L.toFinset = S from rH]
      exact σ.cycleFactorsFinset_mem_commute
    calc
      _ = L.toFinset.noncommProd id hc:=by
        simpa only [List.map_id] using
          (Finset.noncommProd_toFinset L id hc (hnd.map Subtype.val_injective)).symm
      _ = S.noncommProd id σ.cycleFactorsFinset_mem_commute:=
        Finset.noncommProd_congr rH (fun _ _ ↦ rfl) hc
      _ = σ:=σ.cycleFactorsFinset_noncommProd
  obtain ⟨M,hseq,hpath⟩:=ir hopt hμ rs hnd
  have hM : M = ao μ σ:=by
    have he:=hseq.eq_mul_listProd
    rw [hprod] at he
    change M.symm = af μ.symm σ at he
    exact congrArg Equiv.symm he
  let D:=c0 hopt hμ hσ
  let N:=b5 hopt hμ D
  let e:=f.trans (d5 hopt hμ).toEmbedding
  have hD : D = S.attach.map e:=rfl
  have ry : {q | q ∈ rs.map (aH hopt hμ)} =
      Subtype.val '' (D : Set (aR p μ₀ μ)):=by
    ext q
    constructor
    · intro hq
      obtain ⟨t,ht,he⟩:=List.mem_map.mp hq
      obtain ⟨s,_,rfl⟩:=List.mem_map.mp ht
      refine ⟨e s,?_,he⟩
      change e s ∈ D
      rw [hD]
      exact Finset.mem_map.mpr ⟨s,Finset.mem_attach S _,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      change t ∈ D at ht
      rw [hD] at ht
      obtain ⟨s,hs,rfl⟩:=Finset.mem_map.mp ht
      exact List.mem_map.mpr ⟨f s,List.mem_map.mpr ⟨s,Finset.mem_toList.mpr hs,rfl⟩,rfl⟩
  have hMI : ac p μ₀ M = ac p μ₀ N.val:=by
    rw [hpath.eliminatedRotations_end,ry,bO]
  have hMN : M = N.val:=
    congrArg Subtype.val ((cI hopt).1
      (LowerSet.ext hMI : cf ⟨M,hpath.isStable_end⟩ =
        cf N))
  exact hMN.symm.trans hM
abbrev iS (hopt : am p μ₀) (K : ℕ)
    (r : an p μ₀) (σ : ztM n) : Prop:=
  let A:=aD hopt r
  aS (ce p) A.val.symm σ /\
    σ.support.card ≤ K /\
    (∀ m ∈ r.val.cycle.support,A.val m ∉ σ.support) /\
    ab p (ao A.val σ) r.val.cycle
abbrev bD (hopt : am p μ₀) (K : ℕ)
    (r : an p μ₀):=
  {σ : ztM n // iS hopt K r σ}
noncomputable def b6 (hopt : am p μ₀)
    (K : ℕ) (r : an p μ₀) (σ : bD hopt K r) :
    a7 hopt K r:=by
  let A:=aD hopt r
  let D:=c0 hopt A.property σ.property.1
  have hN : (b5 hopt A.property D).val =
      ao A.val σ.val:=
    dj hopt A.property σ.property.1
  have pk (m : Fin n) (hm : r.val.cycle m ≠ m) :
      ao A.val σ.val m = A.val m:=by
    have hsm : σ.val (A.val m) = A.val m:=by
      by_contra hn
      exact σ.property.2.2.1 m (Equiv.Perm.mem_support.mpr hm) (Equiv.Perm.mem_support.mpr hn)
    apply (ao A.val σ.val).symm.injective
    rw [Equiv.symm_apply_apply]
    change m = A.val.symm (σ.val (A.val m))
    rw [hsm,Equiv.symm_apply_apply]
  have hpivot:=((dN hopt r A).mp rfl r).mpr rfl
  refine ⟨D,(jO hopt A.property σ.property.1).le.trans
    σ.property.2.1,?_⟩
  change r.IsExposedAt (b5 hopt A.property D).val
  rw [hN]
  exact ⟨σ.property.2.2.2,(lE pk).trans hpivot.2⟩
theorem gM (hopt : am p μ₀)
    (K : ℕ) (r : an p μ₀) (σ : bD hopt K r) :
    (b6 hopt K r σ).removed =
      c0 hopt (aD hopt r).property σ.property.1:=
  rfl
theorem bn (hopt : am p μ₀)
    (K : ℕ) (r : an p μ₀) (σ : bD hopt K r) :
    (b6 hopt K r σ).matching.val =
      ao (aD hopt r).val σ.val:=
  dj hopt
    (aD hopt r).property σ.property.1
noncomputable def compatibleReversePermutationEmbedding (hopt : am p μ₀)
    (K : ℕ) (r : an p μ₀) :
    bD hopt K r ↪ a7 hopt K r:=
  ⟨b6 hopt K r,by
    intro σ τ h
    have he:=congrArg (fun D : a7 hopt K r ↦ D.matching.val) h
    change (b6 hopt K r σ).matching.val =
      (b6 hopt K r τ).matching.val at he
    rw [bn,
      bn] at he
    apply Subtype.ext
    apply Equiv.ext
    intro w
    exact (aD hopt r).val.symm.injective
      (congrArg (fun ν : ztM n ↦ ν.symm w) he)⟩
end CompLP
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace CompLP
def px {α : Type} {S : Fs α} {Q : α->Prop} (_ : ∀ {σ},σ ∈ S ↔ Q σ):=S
noncomputable def f0 {n : ℕ} (S : Fs (ztM n))
    (p : ztP n) (μ ρ : ztM n) : Fs (ztM n):=
  px (@MarkedLP.mem_compatibleReversePermutations n S p μ ρ)
def sc {A B : Prop} (_ : A->B):=A
abbrev qW {n} (p : ztP n) (μ : ztM n) (m w : Fin n) : Prop:=
  sc (@MarkedLP.IsSuccessor.unique n p μ m w w)
lemma kV {n} (p : ztP n) (μ : ztM n) (m w : Fin n) :
    qW p μ m w ↔ a4 p μ m w:=by
  constructor
  · rintro ⟨he,hm⟩
    exact (a4.mk (he) (hm))
  · rintro ⟨he,hm⟩
    constructor <;> assumption
abbrev rn {n} (p : ztP n) (μ ρ : ztM n) : Prop:=
  sc (@MarkedLP.IsExposedRotation.womanRank_eliminate_le n p μ ρ)
lemma qF {n} (p : ztP n) (μ ρ : ztM n) :
    rn p μ ρ ↔ ab p μ ρ:=by
  constructor
  · rintro ⟨hc,hs⟩
    exact (ab.mk (hc) (fun m hm=>(kV ..).mp (hs m hm)))
  · rintro ⟨hc,hs⟩
    constructor
    · exact hc
    · exact fun m hm=>(kV ..).mpr (hs m hm)
theorem mem_compatibleReversePermutations {n : ℕ} {S : Fs (ztM n)}
    {p : ztP n} {μ ρ σ : ztM n} : σ ∈ f0 S p μ ρ ↔
    σ ∈ S /\ aS (ce p) μ.symm σ /\
      ab p (ao μ σ) ρ:=by
  apply (MarkedLP.mem_compatibleReversePermutations (S:=S) (p:=p) (μ:=μ) (ρ:=ρ) (σ:=σ)).trans
  apply and_congr_right
  intro _
  refine and_congr ?_ (qF ..)
  exact forall_congr' fun i=>forall_congr' fun _=>kV ..
noncomputable def eZ {n : ℕ} (μ ρ : ztM n)
    (aQ : ad n->Bool) (k : ℕ) (p : ztP n) : Fs (ztM n):=
  f0
    (eS k (ρ.support.map μ.toEmbedding)
      (gQ μ aQ)) p μ ρ
end CompLP
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace CompLP
def du {n : ℕ} (x : aa n) (μ : ztM n)
    (w j : Fin n) : ℝ:=x (.inr w) j - x (.inr w) (μ.symm w)
theorem mu {n : ℕ} (μ : ztM n) (w j : Fin n) :
    Measurable (fun x : aa n ↦ du x μ w j):=by
  have qI : Measurable (fun x : aa n ↦ x (.inr w)):=measurable_pi_apply _
  exact ((measurable_pi_apply j).comp qI).sub ((measurable_pi_apply (μ.symm w)).comp qI)
noncomputable def d4 (n : ℕ) (X : ℝ) : ℝ:=16 * Real.log (n : ℝ) / X
end CompLP
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace CompLP
def gk (L : ℕ) (T : Ms ℕ) : Prop:=
  (3 / 2 : ℝ) * Real.log (L : ℝ) < ((T.filter (· ≤ L)).card : ℝ)
def bV {n : ℕ} (x : aa n) (μ σ : ztM n)
    (t : ℝ) : Prop:=
  ∀ w ∈ σ.support,du x μ w (μ.symm (σ w)) ≤ t
noncomputable def e6 {n : ℕ} (μ ρ : ztM n)
    (aQ : ad n->Bool) (k L : ℕ) (t : ℝ) (x : aa n) :
    Fs (ztM n):=by
  classical
  exact (eZ μ ρ aQ k (au x)).filter fun σ ↦
    (¬ gk L σ.cycleType) /\ bV x μ σ t
theorem jv {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    (F : Ω->Fs α) (hF : ∀ a,MeasurableSet {z | a ∈ F z}) :
    Measurable (fun z ↦ ((F z).card : ℝ≥0∞)):=by
  classical
  let G (a : α):=({z | a ∈ F z} : Set Ω).indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hG (a : α) : Measurable (G a):=measurable_const.indicator (hF a)
  have he : (fun z ↦ ((F z).card : ℝ≥0∞)) = fun z ↦ ∑ a,G a z:=by
    funext z
    have hs : Finset.univ.filter (fun a ↦ a ∈ F z) = F z:=by ext a; simp
    simp only [G,indicator_apply,mem_ofPred_eq,← Finset.sum_filter,hs]
    simp
  rw [he]
  exact Finset.measurable_sum _ fun a _ ↦ hG a
end CompLP
end
section
open scoped BigOperators ENNReal
namespace CompLP
end CompLP
end
section
open Equiv Equiv.Perm
open scoped BigOperators
namespace CompLP
variable {α : Type*} [Fintype α] [DecidableEq α]
end CompLP
end
section
open StableMarriage
namespace CompLP
variable {n : ℕ} {p : ztP n} {μ₀ μ ν : ztM n} {r : an p μ₀}
theorem aK.womanRank_end_le {rs : List (Equiv.Perm (Fin n))}
    (hpath : aK p μ rs ν) (j : Fin n) :
    p.womanRank j (ν.symm j) ≤ p.womanRank j (μ.symm j):=by
  induction hpath with
  | nil => exact le_rfl
  | cons _ hρ _ ih => exact ih.trans (hρ.womanRank_eliminate_le j)
theorem gu {x : aa n}
    {μ₀ μ ν : ztM n} (ht : ∀ row,Function.Injective (x row))
    (hopt : am (au x) μ₀)
    (hμ : IsStable (au x) μ) (hν : IsStable (au x) ν)
    (fj : ac (au x) μ₀ μ ⊆
      ac (au x) μ₀ ν) :
    aO x ν ≤ aO x μ:=by
  obtain ⟨_,hpath⟩:=bp hμ hν
    ((ay hopt hμ hν).mp fj)
  refine Finset.sum_le_sum fun j _ ↦ le_of_not_gt fun hgt ↦ ?_
  exact (not_lt_of_ge (hpath.womanRank_end_le j))
    ((aW (ht (.inr j)) (μ.symm j) (ν.symm j)).mpr hgt)
end CompLP
end
section
open MeasureTheory Set StableMarriage
namespace CompLP
theorem fz {n : ℕ} (μ : ztM n) (x : aa n)
    (aQ : ad n->Bool) (ht : ∀ r,Function.Injective (x r))
    (qu : (aw μ x).2 ∈ fn (aw μ x).1 aQ)
    (i j : Fin n) (hij : i ≠ j) :
    aV (au x) μ i (μ j) ↔ aQ ⟨(i,j),hij⟩ = true:=by
  let q : ad n:=⟨(i,j),hij⟩
  let d:=(aw μ x).1
  let z:=(aw μ x).2
  have he : aV (au x) μ i (μ j) ↔
      z q ∈ dr (aL d i).1 (aL d j).2:=by
    dsimp only [z,d]
    rw [bZ,bq,
      bq]
    simp only [aV,dr,mem_prod,mem_Ioi,mem_Iio,
      Equiv.symm_apply_apply,au,aW (ht (.inl i)),
      aW (ht (.inr (μ j))),q]
  have hh : z q ∈ dc (aL d i).1 (aL d j).2
      (aQ q):=mem_pi.mp qu q (mem_univ _)
  change _ ↔ aQ q = true
  rw [he]
  by_cases hq : aQ q = true
  · simp only [hq,dc] at hh
    simp only [hq,iff_true]
    exact hh
  · simp only [dc,if_neg hq,mem_compl_iff] at hh
    exact ⟨fun h ↦ (hh h).elim,fun h ↦ (hq h).elim⟩
def dF {n : ℕ} (ρ : ztM n)
    (aQ : ad n->Bool) : Set (bU aQ):=
  {v | ρ.IsCycle /\ ∀ m,ρ m ≠ m->
    ∃ q : cn aQ,q.val.val = (m,ρ m) /\
      ∀ t : cn aQ,t.val.val.1 = m->v q ≤ v t}
theorem gJ {n : ℕ} (μ ρ : ztM n)
    (x : aa n) (aQ : ad n->Bool)
    (ht : ∀ r,Function.Injective (x r))
    (qu : (aw μ x).2 ∈ fn (aw μ x).1 aQ) :
    ab (au x) μ ρ ↔
      (cS aQ (aw μ x).2).1 ∈
        dF ρ aQ:=by
  let v:=(cS aQ (aw μ x).2).1
  let p:=au x
  have qQ (q : cn aQ) :
      v q = x (.inl q.val.val.1) (μ q.val.val.2):=
    congrArg Prod.fst (bZ μ x q.val)
  have hle (m j k : Fin n) :
      p.manRank m (μ j) ≤ p.manRank m (μ k) ↔ x (.inl m) (μ j) ≤ x (.inl m) (μ k):=by
    rw [← not_lt,← not_lt]
    exact not_congr (aW (ht (.inl m)) _ _)
  constructor
  · intro h
    refine ⟨(ab.isCycle h),fun m hm ↦ ?_⟩
    let q₀ : ad n:=⟨(m,ρ m),hm.symm⟩
    let q : cn aQ:=⟨q₀,
      (fz μ x aQ ht qu m (ρ m) hm.symm).mp (a4.eligible ((ab.successor h) m hm))⟩
    refine ⟨q,rfl,fun t htm ↦ ?_⟩
    have htne : m ≠ t.val.val.2:=htm.symm ▸ t.val.property
    have hteq : (⟨(m,t.val.val.2),htne⟩ : ad n) = t.val:=
      Subtype.ext (Prod.ext htm.symm rfl)
    have hflag : aQ ⟨(m,t.val.val.2),htne⟩ = true:=by rw [hteq]; exact t.property
    have htel:=(fz μ x aQ ht qu m t.val.val.2 htne).mpr hflag
    change v q ≤ v t
    rw [qQ q,qQ t,htm]
    exact (hle m (ρ m) t.val.val.2).mp ((a4.min_rank ((ab.successor h) m hm)) _ htel)
  · rintro ⟨qB,htest⟩
    refine (ab.mk (qB) (fun m hm ↦ ?_))
    obtain ⟨q,hq,hmin⟩:=htest m hm
    have hq' : (⟨(m,ρ m),hm.symm⟩ : ad n) = q.val:=Subtype.ext hq.symm
    refine (a4.mk ((fz μ x aQ ht qu m (ρ m) hm.symm).mpr
      (hq' ▸ q.property)) (?_))
    intro w hwel
    let j:=μ.symm w
    have hjw : μ j = w:=μ.apply_symm_apply w
    have hj : m ≠ j:=fun h ↦ (lt_irrefl _ (by simpa only [← hjw,← h] using hwel.1))
    let t : cn aQ:=⟨⟨(m,j),hj⟩,
      (fz μ x aQ ht qu m j hj).mp (hjw.symm ▸ hwel)⟩
    have h:=hmin t rfl
    change v q ≤ v t at h
    rw [qQ q,qQ t,hq] at h
    exact hjw ▸ (hle m (ρ m) j).mpr h
theorem fm {n : ℕ} (ρ : ztM n)
    (aQ : ad n->Bool) : MeasurableSet (dF ρ aQ):=by
  unfold dF
  simp only [ofPred_and,ofPred_forall,ofPred_exists]
  refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun (m : Fin n) ↦
    MeasurableSet.iInter fun (_ : ρ m ≠ m) ↦ MeasurableSet.iUnion
      fun (q : cn aQ) ↦ (MeasurableSet.const _).inter
        (MeasurableSet.iInter fun (t : cn aQ) ↦
          MeasurableSet.iInter fun (_ : t.val.val.1 = m) ↦ ?_))
  exact measurableSet_le (measurable_pi_apply q) (measurable_pi_apply t)
end CompLP
end
section
open StableMarriage
open scoped BigOperators
namespace CompLP
variable {n : ℕ} {p : ztP n} {μ₀ : ztM n} {hopt : am p μ₀}
  {K : ℕ} {r : an p μ₀}
namespace a7
def removedLabels (D : a7 hopt K r) : Set (an p μ₀):=
  Subtype.val '' (↑D.removed :
    Set (aR p μ₀ (aD hopt r).val))
theorem matching_eliminated (D : a7 hopt K r) :
    ac p μ₀ D.matching.val =
      ac p μ₀ (aD hopt r).val \ D.removedLabels:=
  bO hopt
    (aD hopt r).property D.removed
noncomputable def eraseRemovedLabel (D : a7 hopt K r) (γ : an p μ₀) :
    a7 hopt K r:=by
  classical
  let E:=D.removed.filter (fun s ↦ s.val ≠ γ)
  have hE : E ⊆ D.removed:=Finset.filter_subset _ _
  refine ⟨E,?_,?_⟩
  · exact (Finset.sum_le_sum_of_subset_of_nonneg hE
      (fun _ _ _ ↦ Nat.zero_le _)).trans D.totalLength_le
  · apply (go hopt r E).mpr
    rintro _ ⟨s,hs,rfl⟩
    exact (go hopt r D.removed).mp D.pivot_exposed _
      ⟨s,hE hs,rfl⟩
@[simp] theorem mem_eraseRemovedLabel (D : a7 hopt K r) (γ : an p μ₀)
    (s : aR p μ₀ (aD hopt r).val) :
    s ∈ (D.eraseRemovedLabel γ).removed ↔ s ∈ D.removed /\ s.val ≠ γ:=by
  classical
  exact Finset.mem_filter
theorem eraseRemovedLabel_subset (D : a7 hopt K r) (γ : an p μ₀) :
    (D.eraseRemovedLabel γ).removed ⊆ D.removed:=
  fun s hs ↦ ((mem_eraseRemovedLabel D γ s).mp hs).1
theorem notMem_removedLabels_eraseRemovedLabel (D : a7 hopt K r)
    (γ : an p μ₀) : γ ∉ (D.eraseRemovedLabel γ).removedLabels:=by
  rintro ⟨s,hs,hsg⟩
  exact ((mem_eraseRemovedLabel D γ s).mp hs).2 hsg
theorem mV (D : a7 hopt K r)
    (s : aR p μ₀ (aD hopt r).val) :
    s.val ∈ D.removedLabels ↔ s ∈ D.removed:=by
  constructor
  · rintro ⟨t,ht,hts⟩
    exact Subtype.ext hts ▸ ht
  · intro hs
    exact ⟨s,hs,rfl⟩
theorem eq_of_eraseRemovedLabel_eq {D E : a7 hopt K r} (γ : an p μ₀)
    (h : D.eraseRemovedLabel γ = E.eraseRemovedLabel γ)
    (hbit : γ ∈ D.removedLabels ↔ γ ∈ E.removedLabels) : D = E:=by
  have rG : D.removed = E.removed:=by
    ext s
    by_cases hs : s.val = γ
    · rw [← mV,← mV,hs]
      exact hbit
    · have he : s ∈ (D.eraseRemovedLabel γ).removed ↔
          s ∈ (E.eraseRemovedLabel γ).removed:=by rw [h]
      simpa only [mem_eraseRemovedLabel,and_iff_left hs] using he
  cases D
  cases E
  cases rG
  rfl
end a7
abbrev qi (hopt : am p μ₀) (K : ℕ):=
  Σ r : jK p μ₀ K,a7 hopt K r.val
structure a2 (hopt : am p μ₀) (K : ℕ) where
  early : qi hopt K
  late : qi hopt K
  pivot_lt : early.1.val < late.1.val
  shared : ∃ γ ∈ late.2.removedLabels,
    γ ∈ ac p μ₀ (aD hopt early.1.val).val
abbrev bH (p : ztP n) (μ₀ : ztM n):=
  {MN : {M : ztM n // IsStable p M} × {N : ztM n // IsStable p N} //
    (¬ ac p μ₀ MN.1.val ⊆ ac p μ₀ MN.2.val) /\
    (¬ ac p μ₀ MN.2.val ⊆ ac p μ₀ MN.1.val)}
namespace a2
noncomputable def sharedLabel (R : a2 hopt K) : an p μ₀:=
  Classical.choose R.shared
theorem sharedLabel_mem_late (R : a2 hopt K) :
    R.sharedLabel ∈ R.late.2.removedLabels:=
  (Classical.choose_spec R.shared).1
theorem sharedLabel_mem_early_anchor (R : a2 hopt K) :
    R.sharedLabel ∈
      ac p μ₀ (aD hopt R.early.1.val).val:=
  (Classical.choose_spec R.shared).2
noncomputable def toggledEarly (R : a2 hopt K) : qi hopt K:=
  ⟨R.early.1,R.early.2.eraseRemovedLabel R.sharedLabel⟩
noncomputable def toggleImage (R : a2 hopt K) :
    bH p μ₀:=by
  refine ⟨(R.toggledEarly.2.matching,R.late.2.matching),?_,?_⟩
  · intro h
    have he : R.sharedLabel ∈ ac p μ₀ R.toggledEarly.2.matching.val:=by
      rw [a7.matching_eliminated]
      exact ⟨R.sharedLabel_mem_early_anchor,
        R.early.2.notMem_removedLabels_eraseRemovedLabel R.sharedLabel⟩
    have hl:=h he
    rw [a7.matching_eliminated] at hl
    exact hl.2 R.sharedLabel_mem_late
  · intro h
    have hl : R.early.1.val ∈ ac p μ₀ R.late.2.matching.val:=
      (an.lt_iff_before_exposure hopt R.pivot_lt.ne).mp R.pivot_lt
        _ R.late.2.matching.property R.late.2.pivot_exposed.1 R.late.2.pivot_exposed.2
    have he:=h hl
    rw [a7.matching_eliminated,cd] at he
    apply he.1
    change R.toggledEarly.1.val ≤ R.early.1.val
    exact le_rfl
theorem early_anchor_ideal_subset_late_anchor (R : a2 hopt K) :
    ac p μ₀ (aD hopt R.early.1.val).val ⊆
      ac p μ₀ (aD hopt R.late.1.val).val:=by
  rw [cd,
    cd]
  exact fun _ hs hls ↦ hs (R.pivot_lt.le.trans hls)
theorem toggle_early_ideal_diff_late (R : a2 hopt K) :
    ac p μ₀ R.toggledEarly.2.matching.val \
        ac p μ₀ R.late.2.matching.val =
      (R.late.2.removedLabels ∩
        ac p μ₀ (aD hopt R.early.1.val).val) \
          R.toggledEarly.2.removedLabels:=by
  rw [a7.matching_eliminated,a7.matching_eliminated]
  ext s
  simp only [Set.mem_sdiff,Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨ha,he⟩,hn⟩
    refine ⟨⟨?_,ha⟩,he⟩
    by_contra h
    exact hn ⟨R.early_anchor_ideal_subset_late_anchor ha,h⟩
  · rintro ⟨⟨hl,ha⟩,he⟩
    exact ⟨⟨ha,he⟩,fun h ↦ h.2 hl⟩
theorem isExposedAt_late_of_mem_toggle_early_ideal_diff_late (R : a2 hopt K)
    {s : an p μ₀} (hs : s ∈ ac p μ₀ R.toggledEarly.2.matching.val \
      ac p μ₀ R.late.2.matching.val) :
    s.IsExposedAt R.late.2.matching.val:=by
  rw [R.toggle_early_ideal_diff_late] at hs
  exact (R.late.2.isExposedAt_matching_iff s).mpr (Or.inr hs.1.1)
noncomputable def shortOrientationLabels (R : a2 hopt K) :
    Fs (an p μ₀):=by
  classical
  exact (R.late.2.removed.filter fun s ↦
    s.val ∈ ac p μ₀ (aD hopt R.early.1.val).val /\
    s.val ∉ R.toggledEarly.2.removedLabels).map ⟨Subtype.val,Subtype.val_injective⟩
theorem coe_shortOrientationLabels (R : a2 hopt K) :
    (↑R.shortOrientationLabels : Set (an p μ₀)) =
      ac p μ₀ R.toggledEarly.2.matching.val \
        ac p μ₀ R.late.2.matching.val:=by
  classical
  rw [R.toggle_early_ideal_diff_late]
  ext s
  simp only [shortOrientationLabels,Finset.mem_coe,Finset.mem_map,Finset.mem_filter,
    Function.Embedding.coeFn_mk,Set.mem_sdiff,Set.mem_inter_iff]
  constructor
  · rintro ⟨t,⟨ht,ha,he⟩,rfl⟩
    exact ⟨⟨⟨t,ht,rfl⟩,ha⟩,he⟩
  · rintro ⟨⟨⟨t,ht,rfl⟩,ha⟩,he⟩
    exact ⟨t,⟨ht,ha,he⟩,rfl⟩
theorem sum_rotationLength_shortOrientationLabels_le (R : a2 hopt K) :
    (∑ s ∈ R.shortOrientationLabels,bI s) ≤ K:=by
  classical
  rw [shortOrientationLabels,Finset.sum_map]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ ↦ Nat.zero_le _)).trans R.late.2.totalLength_le
noncomputable def shortOrientationMen (R : a2 hopt K) : Fs (Fin n):=
  Finset.univ.filter fun m ↦
    p.manRank m (R.late.2.matching.val m) < p.manRank m (R.toggledEarly.2.matching.val m)
noncomputable def longOrientationMen (R : a2 hopt K) : Fs (Fin n):=
  Finset.univ.filter fun m ↦
    p.manRank m (R.toggledEarly.2.matching.val m) < p.manRank m (R.late.2.matching.val m)
theorem gh {A B : ztM n}
    (hopt : am p μ₀) (hA : IsStable p A) (hB : IsStable p B)
    (hAB : aJ p A B) {m : Fin n}
    (hm : p.manRank m (A m) < p.manRank m (B m)) :
    ∃ s : an p μ₀,
      s ∈ ac p μ₀ B \ ac p μ₀ A /\
        s.val.cycle m ≠ m /\ cq s.val m = some (B m):=by
  obtain ⟨us,hfirst⟩:=bF hopt hA
  obtain ⟨vs,kw⟩:=bp hA hB hAB
  rcases kw.partner_eq_or_label_newPartner m with he | ⟨l,hl,pA,ol⟩
  · exact (hm.ne (congrArg (p.manRank m) he)).elim
  · have hall:=hfirst.append kw
    have hlall : l ∈ ap μ₀ (us ++ vs):=by
      rw [hfirst.rotationLabels_append]
      exact List.mem_append_right _ hl
    let s : an p μ₀:=⟨l,B,us ++ vs,hall,hlall⟩
    refine ⟨s,⟨hall.mem_eliminatedRotations_iff.mpr hlall,?_⟩,pA,ol⟩
    intro ls
    exact hm.not_ge ((aF hopt hA pA ol).mp ls)
theorem shortOrientationMen_subset (R : a2 hopt K) :
    R.shortOrientationMen ⊆ R.shortOrientationLabels.biUnion (fun s ↦ s.val.cycle.support):=by
  classical
  intro m hm
  let A:=R.toggledEarly.2.matching
  let B:=R.late.2.matching
  obtain ⟨J,hJ,hIJ⟩:=fc hopt A.property B.property
  have hAJ : aJ p A.val J:=(ay hopt A.property hJ).mp
    (by rw [hIJ]; exact Set.subset_union_left)
  have hBJ : aJ p B.val J:=(ay hopt B.property hJ).mp
    (by rw [hIJ]; exact Set.subset_union_right)
  have hm' : p.manRank m (B.val m) < p.manRank m (A.val m):=(Finset.mem_filter.mp hm).2
  obtain ⟨s,hs,pA,_⟩:=gh hopt B.property hJ hBJ
    (hm'.trans_le (hAJ m))
  rw [hIJ] at hs
  have ls : s ∈ ac p μ₀ A.val \ ac p μ₀ B.val:=
    ⟨hs.1.resolve_right hs.2,hs.2⟩
  exact Finset.mem_biUnion.mpr
    ⟨s,by simpa only [← Finset.mem_coe,R.coe_shortOrientationLabels] using ls,
      Equiv.Perm.mem_support.mpr pA⟩
theorem card_shortOrientationMen_le (R : a2 hopt K) :
    R.shortOrientationMen.card ≤ K:=by
  classical
  exact (Finset.card_le_card R.shortOrientationMen_subset).trans
    (Finset.card_biUnion_le.trans R.sum_rotationLength_shortOrientationLabels_le)
theorem earlierPivot_support_subset_longOrientationMen (R : a2 hopt K) :
    R.early.1.val.val.cycle.support ⊆ R.longOrientationMen:=by
  intro m hm
  have pA:=Equiv.Perm.mem_support.mp hm
  let A:=R.toggledEarly.2.matching
  let B:=R.late.2.matching
  have hE : R.early.1.val.IsExposedAt A.val:=R.toggledEarly.2.pivot_exposed
  have hB : R.early.1.val ∈ ac p μ₀ B.val:=
    (an.lt_iff_before_exposure hopt R.pivot_lt.ne).mp R.pivot_lt
      _ B.property R.late.2.pivot_exposed.1 R.late.2.pivot_exposed.2
  have ol:=cZ (μ:=A.val) pA
  rw [hE.2] at ol
  have hle:=(aF hopt B.property pA ol).mp hB
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(hE.1.manRank_lt_eliminate_of_moved pA).trans_le hle⟩
theorem rotationLength_early_le_card_longOrientationMen (R : a2 hopt K) :
    bI R.early.1.val ≤ R.longOrientationMen.card:=
  Finset.card_le_card R.earlierPivot_support_subset_longOrientationMen
theorem ld {A B : ztM n}
    (hopt : am p μ₀) (hA : IsStable p A) (hB : IsStable p B) :
    ∃ J,IsStable p J /\ (∀ m,p.manRank m (J m) =
      max (p.manRank m (A m)) (p.manRank m (B m))) /\
      ac p μ₀ J =
        ac p μ₀ A ∪ ac p μ₀ B:=by
  obtain ⟨J,hJ,hIJ⟩:=fc hopt hA hB
  obtain ⟨L,hL,hLrank⟩:=gL hA hB
  have hAL : aJ p A L:=fun m ↦ by rw [hLrank]; exact le_max_left _ _
  have hBL : aJ p B L:=fun m ↦ by rw [hLrank]; exact le_max_right _ _
  have hJL : aJ p J L:=(ay hopt hJ hL).mp
    (by
      rw [hIJ]
      exact Set.union_subset ((ay hopt hA hL).mpr hAL)
        ((ay hopt hB hL).mpr hBL))
  have hAJ : aJ p A J:=(ay hopt hA hJ).mp
    (by rw [hIJ]; exact Set.subset_union_left)
  have hBJ : aJ p B J:=(ay hopt hB hJ).mp
    (by rw [hIJ]; exact Set.subset_union_right)
  refine ⟨J,hJ,fun m ↦ le_antisymm ?_ (max_le (hAJ m) (hBJ m)),hIJ⟩
  simpa only [hLrank] using hJL m
noncomputable def relativePermutation (R : a2 hopt K) : Equiv.Perm (Fin n):=
  R.toggledEarly.2.matching.val.trans R.late.2.matching.val.symm
theorem relativePermutation_apply_of_mem_shortLabel (R : a2 hopt K)
    {s : an p μ₀} (hs : s ∈ R.shortOrientationLabels)
    {m : Fin n} (hm : s.val.cycle m ≠ m) :
    R.relativePermutation m = s.val.cycle m:=by
  let A:=R.toggledEarly.2.matching
  let B:=R.late.2.matching
  have hsD : s ∈ ac p μ₀ A.val \ ac p μ₀ B.val:=
    R.coe_shortOrientationLabels ▸ (Finset.mem_coe.mpr hs)
  have hE : s.IsExposedAt B.val:=R.isExposedAt_late_of_mem_toggle_early_ideal_diff_late hsD
  obtain ⟨J,hJ,hJrank,hIJ⟩:=ld hopt A.property B.property
  have hBJ : aJ p B.val J:=(ay hopt B.property hJ).mp
    (by rw [hIJ]; exact Set.subset_union_right)
  have hJmem : s ∈ ac p μ₀ J:=hIJ ▸ Or.inl hsD.1
  have ol:=cZ (μ:=B.val) hm
  rw [hE.2] at ol
  have hle:=(aF hopt hJ hm ol).mp hJmem
  have hlt:=(hE.1.manRank_lt_eliminate_of_moved hm).trans_le hle
  obtain ⟨t,ht,htm,htn⟩:=gh hopt B.property hJ hBJ hlt
  rw [hIJ] at ht
  have hEt : t.IsExposedAt B.val:=
    R.isExposedAt_late_of_mem_toggle_early_ideal_diff_late ⟨ht.1.resolve_right ht.2,ht.2⟩
  have heq : t = s:=by
    by_contra hts
    have rA : s.val.cycle ≠ t.val.cycle:=fun he ↦ hts (Subtype.ext
      (hEt.2.symm.trans ((congrArg (bf B.val) he).symm.trans hE.2)))
    exact htm (hE.1.disjoint_moved hEt.1 rA m hm)
  rw [heq] at htn
  have sm : af B.val s.val.cycle m = J m:=
    Option.some.inj (ol.symm.trans htn)
  rw [hJrank] at hlt
  have hAgt : p.manRank m (B.val m) < p.manRank m (A.val m):=
    (lt_max_iff.mp hlt).resolve_right (lt_irrefl _)
  have sn : A.val m = J m:=(p.manRank m).injective (by
    rw [hJrank,max_eq_left hAgt.le])
  change B.val.symm (A.val m) = _
  rw [sn,← sm,eliminateRotation_apply,Equiv.symm_apply_apply]
theorem cycle_mem_relativePermutation_cycleFactors (R : a2 hopt K)
    {s : an p μ₀} (hs : s ∈ R.shortOrientationLabels) :
    s.val.cycle ∈ R.relativePermutation.cycleFactorsFinset:=by
  have hsD : s ∈ ac p μ₀ R.toggledEarly.2.matching.val \
      ac p μ₀ R.late.2.matching.val:=
    R.coe_shortOrientationLabels ▸ (Finset.mem_coe.mpr hs)
  have hE:=R.isExposedAt_late_of_mem_toggle_early_ideal_diff_late hsD
  exact Equiv.Perm.mem_cycleFactorsFinset_iff.mpr ⟨(ab.isCycle hE.1),fun _ hm ↦
    (R.relativePermutation_apply_of_mem_shortLabel hs (Equiv.Perm.mem_support.mp hm)).symm⟩
theorem exists_shortLabel_of_cycleFactor (R : a2 hopt K)
    {c : Equiv.Perm (Fin n)} (hc : c ∈ R.relativePermutation.cycleFactorsFinset)
    {m : Fin n} (hm : m ∈ c.support) (hmshort : m ∈ R.shortOrientationMen) :
    ∃ s ∈ R.shortOrientationLabels,s.val.cycle = c:=by
  classical
  obtain ⟨s,hs,hms⟩:=Finset.mem_biUnion.mp (R.shortOrientationMen_subset hmshort)
  exact ⟨s,hs,(Equiv.Perm.cycle_is_cycleOf hms
    (R.cycle_mem_relativePermutation_cycleFactors hs)).trans
      (Equiv.Perm.cycle_is_cycleOf hm hc).symm⟩
noncomputable def toggleBit (R : a2 hopt K) : Bool:=by
  classical
  exact decide (R.sharedLabel ∈ R.early.2.removedLabels)
theorem om {R S : a2 hopt K}
    (hA : R.toggledEarly = S.toggledEarly) (hB : R.late = S.late)
    (hbit : R.toggleBit = S.toggleBit) : R = S:=by
  classical
  rcases R with ⟨⟨a,D⟩,L,hlt,hshared⟩
  rcases S with ⟨⟨b,E⟩,L',hlt',hshared'⟩
  have hab : a = b:=congrArg Sigma.fst hA
  subst b
  change L = L' at hB
  subst L'
  let γ:=Classical.choose hshared
  change (⟨a,D.eraseRemovedLabel γ⟩ : qi hopt K) =
    ⟨a,E.eraseRemovedLabel γ⟩ at hA
  change decide (γ ∈ D.removedLabels) = decide (γ ∈ E.removedLabels) at hbit
  have hdec : γ ∈ D.removedLabels ↔ γ ∈ E.removedLabels:=by
    simpa using hbit
  have hDE : D = E:=a7.eq_of_eraseRemovedLabel_eq γ
    (eq_of_heq (Sigma.mk.inj_iff.mp hA).2) hdec
  subst E
  rfl
theorem toggledEarly_preserves (R : a2 hopt K)
    (F : ∀ a : jK p μ₀ K,a7 hopt K a.val->Prop)
    (hF : ∀ (a : jK p μ₀ K) (D E : a7 hopt K a.val),
      E.removed ⊆ D.removed->F a D->F a E)
    (h : F R.early.1 R.early.2) : F R.toggledEarly.1 R.toggledEarly.2:=
  hF _ _ _ (R.early.2.eraseRemovedLabel_subset R.sharedLabel) h
noncomputable def toggleEmbedding (hopt : am p μ₀) (K : ℕ) :
    a2 hopt K ↪ bH p μ₀ × Bool:=
  ⟨fun R ↦ (R.toggleImage,R.toggleBit),by
    intro R S h
    have pz:=congrArg (fun z : bH p μ₀ × Bool ↦ z.1.val) h
    have hA : R.toggledEarly = S.toggledEarly:=
      (pivotDecorationEmbedding hopt K).injective (congrArg Prod.fst pz)
    have hB : R.late = S.late:=
      (pivotDecorationEmbedding hopt K).injective (congrArg Prod.snd pz)
    exact om hA hB (congrArg Prod.snd h)⟩
instance (hopt : am p μ₀) (K : ℕ) : Finite (a2 hopt K):=
  Finite.of_injective (toggleEmbedding hopt K) (toggleEmbedding hopt K).injective
noncomputable def toggleEmbedding_restrict
    {P : a2 hopt K->Prop} {Q : bH p μ₀->Prop}
    (hQ : ∀ R,P R->Q R.toggleImage) :
    {R // P R} ↪ {MN // Q MN} × Bool:=
  ⟨fun R ↦ (⟨R.val.toggleImage,hQ R.val R.property⟩,R.val.toggleBit),
    fun _ _ h ↦ Subtype.ext ((toggleEmbedding hopt K).injective
      (congrArg (fun z : {MN // Q MN} × Bool ↦ (z.1.val,z.2)) h))⟩
theorem card_le_twice_incomparable_restrict
    {P : a2 hopt K->Prop} {Q : bH p μ₀->Prop}
    (hQ : ∀ R,P R->Q R.toggleImage) :
    Nat.card {R // P R} ≤ 2 * Nat.card {MN // Q MN}:=by
  have h:=Nat.card_le_card_of_injective (toggleEmbedding_restrict hQ)
    (toggleEmbedding_restrict hQ).injective
  simpa [Nat.card_prod,mul_comm] using h
end a2
end CompLP
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace CompLP
variable {n : ℕ} {x : aa n} {μ₀ : ztM n}
  {hopt : am (au x) μ₀} {K : ℕ}
  {r : an (au x) μ₀}
open scoped Classical in
def a7.PassesReverseFilters (D : a7 hopt K r) (L : ℕ) (t : ℝ) : Prop:=
  ((D.removed.filter (fun s ↦ bI s.val ≤ L)).card : ℝ) ≤
    (3 / 2 : ℝ) * Real.log (L : ℝ) /\
  ∀ w,aI x D.matching.val w -
    aI x (aD hopt r).val w ≤ t
abbrev bW (hopt : am (au x) μ₀) (K : ℕ)
    (r : an (au x) μ₀) (L : ℕ) (t : ℝ):=
  {D : a7 hopt K r // D.PassesReverseFilters L t}
theorem a7.PassesReverseFilters.of_removed_subset {D E : a7 hopt K r}
    {L : ℕ} {t : ℝ} (hD : D.PassesReverseFilters L t) (fj : E.removed ⊆ D.removed)
    (hties : ∀ row,Function.Injective (x row)) : E.PassesReverseFilters L t:=by
  classical
  constructor
  · exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ fj))).trans hD.1
  · have hI : ac (au x) μ₀ D.matching.val ⊆
        ac (au x) μ₀ E.matching.val:=by
      rw [a7.matching_eliminated,a7.matching_eliminated]
      exact fun _ hs ↦ ⟨hs.1,fun he ↦ hs.2 (Set.image_mono fj he)⟩
    obtain ⟨rs,hpath⟩:=bp
      D.matching.property E.matching.property
      ((ay hopt D.matching.property E.matching.property).mp hI)
    intro w
    have qQ : aI x E.matching.val w ≤ aI x D.matching.val w:=
      le_of_not_gt fun hw ↦ (not_lt_of_ge (hpath.womanRank_end_le w))
        ((aW (hties (.inr w)) _ _).mpr hw)
    exact (sub_le_sub_right qQ _).trans (hD.2 w)
theorem a2.toggledEarly_passesReverseFilters
    (R : a2 hopt K) (L : ℕ)
    (t : jK (au x) μ₀ K->ℝ)
    (hties : ∀ row,Function.Injective (x row))
    (h : R.early.2.PassesReverseFilters L (t R.early.1)) :
    R.toggledEarly.2.PassesReverseFilters L (t R.toggledEarly.1):=
  R.toggledEarly_preserves (fun a D ↦ D.PassesReverseFilters L (t a))
    (fun _ _ _ fj hD ↦ hD.of_removed_subset fj hties) h
theorem ff
    (σ : bD hopt K r) {L : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (qS : ¬ gk L σ.val.cycleType)
    (rd : bV x (aD hopt r).val σ.val t) :
    (b6 hopt K r σ).PassesReverseFilters L t:=by
  classical
  let A:=aD hopt r
  constructor
  · rw [gM,ke]
    exact not_lt.mp qS
  · intro w
    rw [bn]
    change x (.inr w) ((ao A.val σ.val).symm w) -
      x (.inr w) (A.val.symm w) ≤ t
    rw [iv]
    by_cases hw : w ∈ σ.val.support
    · exact rd w hw
    · rw [Equiv.Perm.notMem_support.mp hw,sub_self]
      exact ht
theorem bW.shortExposed_card_le {L : ℕ} {t : ℝ}
    (D : bW hopt K r L t) (hL : L ≤ K) (hr : K < bI r) :
    (Nat.card {s : an (au x) μ₀ //
      s.IsExposedAt D.val.matching.val /\ bI s ≤ L} : ℝ) ≤
      (3 / 2 : ℝ) * Real.log (L : ℝ):=by
  classical
  let S:=D.val.removed.filter (fun s ↦ bI s.val ≤ L)
  let f (s : S) : {q : an (au x) μ₀ //
      q.IsExposedAt D.val.matching.val /\ bI q ≤ L}:=
    ⟨s.val.val,(D.val.isExposedAt_matching_iff s.val.val).mpr
      (Or.inr ⟨s.val,(Finset.mem_filter.mp s.property).1,rfl⟩),
      (Finset.mem_filter.mp s.property).2⟩
  have hf : Function.Surjective f:=by
    intro q
    rcases (D.val.isExposedAt_matching_iff q.val).mp q.property.1 with hq | ⟨s,hs,he⟩
    · exact (not_lt_of_ge (hL.trans' (hq ▸ q.property.2)) hr).elim
    · have hs' : s ∈ S:=Finset.mem_filter.mpr ⟨hs,he ▸ q.property.2⟩
      exact ⟨⟨s,hs'⟩,Subtype.ext he⟩
  have nb:=Nat.card_le_card_of_surjective f hf
  rw [Nat.card_eq_finsetCard] at nb
  exact (Nat.cast_le.mpr nb).trans D.property.1
theorem a7.exists_changedWomen_cover
    (D : a7 hopt K r) :
    let A:=(aD hopt r).val
    ∃ S : Fs (Fin n),S.card ≤ K /\
      ∀ w ∉ S,D.matching.val.symm w = A.symm w:=by
  classical
  intro A
  let B:=D.removed.biUnion (fun s ↦ s.val.val.cycle.support)
  let S:=B.map A.toEmbedding
  have hB : B.card ≤ K:=Finset.card_biUnion_le.trans D.totalLength_le
  refine ⟨S,(Finset.card_map _).trans_le hB,?_⟩
  intro w hw
  let m:=A.symm w
  have hm : m ∉ B:=fun hm ↦ hw (Finset.mem_map.mpr ⟨m,hm,A.apply_symm_apply w⟩)
  obtain ⟨rs,_,hrs,hpath⟩:=is hopt
    (aD hopt r).property D.removed
  have pk : D.matching.val m = A m:=by
    apply hpath.partner_eq_of_fixed m
    intro q hq
    obtain ⟨s,hs,rfl⟩:=hrs ▸ (show q ∈ {q | q ∈ rs} from hq)
    exact Equiv.Perm.notMem_support.mp fun ls ↦ hm (Finset.mem_biUnion.mpr ⟨s,hs,ls⟩)
  exact (D.matching.val.symm_apply_eq).mpr ((A.apply_symm_apply w).symm.trans pk.symm)
theorem bW.scoreGeometry {L : ℕ} {t d : ℝ}
    (D : bW hopt K r L t)
    (hties : ∀ row,Function.Injective (x row)) (ht : 0 ≤ t)
    (hY : 0 < aO x (aD hopt r).val)
    (hy : ∀ w,0 ≤ aI x (aD hopt r).val w)
    (htd : t ≤ d * aO x (aD hopt r).val)
    (hKd : (K : ℝ) * d ≤ 1) :
    let A:=(aD hopt r).val
    let N:=D.val.matching.val
    (∀ i,cK x N i ≤ cK x A i) /\
      (aO x A ≤ aO x N /\
        aO x N ≤ 2 * aO x A) /\
      (∀ w,aI x N w / aO x N ≤
        aI x A w / aO x A + d):=by
  intro A N
  let Y:=aO x A
  have fj : ac (au x) μ₀ N ⊆
      ac (au x) μ₀ A:=by
    change ac (au x) μ₀
      (b5 hopt (aD hopt r).property
        D.val.removed).val ⊆ _
    rw [bO]
    exact Set.sdiff_subset
  have hmen:=(ay hopt D.val.matching.property
    (aD hopt r).property).mp fj
  have hYle : Y ≤ aO x N:=gu
    hties hopt D.val.matching.property (aD hopt r).property fj
  obtain ⟨S,hS,pk⟩:=D.val.exists_changedWomen_cover
  have rd (w : Fin n) : aI x N w - aI x A w ≤ t:=
    D.property.2 w
  have pT : aO x N - Y ≤ (K : ℝ) * t:=by
    change (∑ j,aI x N j) - (∑ j,aI x A j) ≤ _
    have hzero (w : Fin n) (hw : w ∉ S) :
        aI x N w - aI x A w = 0:=
      sub_eq_zero.mpr (congrArg (x (.inr w)) (pk w hw))
    rw [← Finset.sum_sub_distrib,← Finset.sum_subset (Finset.subset_univ S) (fun w _ ↦ hzero w)]
    calc
      _ ≤ ∑ _w ∈ S,t:=Finset.sum_le_sum fun w _ ↦ rd w
      _ = (S.card : ℝ) * t:=by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _:=mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) ht
  have hKt : (K : ℝ) * t ≤ Y:=calc
    _ ≤ (K : ℝ) * (d * Y):=mul_le_mul_of_nonneg_left htd (Nat.cast_nonneg _)
    _ = ((K : ℝ) * d) * Y:=(mul_assoc ..).symm
    _ ≤ 1 * Y:=mul_le_mul_of_nonneg_right hKd hY.le
    _ = Y:=one_mul _
  refine ⟨?_,⟨hYle,?_⟩,?_⟩
  · intro i
    exact le_of_not_gt fun hi ↦ (not_lt_of_ge (hmen i))
      ((aW (hties (.inl i)) _ _).mpr hi)
  · linarith only [pT,hKt]
  · intro w
    calc
      _ ≤ (aI x A w + t) / aO x N:=
        div_le_div_of_nonneg_right (sub_le_iff_le_add'.mp (rd w)) (hY.le.trans hYle)
      _ ≤ (aI x A w + t) / Y:=
        div_le_div_of_nonneg_left (add_nonneg (hy w) ht) hY hYle
      _ = aI x A w / Y + t / Y:=add_div _ _ _
      _ ≤ _:=add_le_add le_rfl ((div_le_iff₀ hY).mpr htd)
end CompLP
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace CompLP
def eb {n : ℕ} (d : al n) : ℝ:=
  ∑ i,(aL d i).1
def jo {n : ℕ} (d : al n)
    (aQ : ad n->Bool) (ρ : ztM n) (D : ℝ) :
    Set (bU aQ):=
  {v | (∀ τ : ztM n,v ∈ dF τ aQ ↔ τ = ρ) /\
    (∀ m ∈ ρ.support,0 ≤ f5 d aQ ρ v m) /\
    (∑ m ∈ ρ.support,f5 d aQ ρ v m) ≤ D}
namespace ReverseMaskGeometry
variable {n : ℕ} {d : al n} {aQ : ad n->Bool}
  {μ ρ : ztM n} {s u p : ℝ}
end ReverseMaskGeometry
end CompLP
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace CompLP
def cm {n : ℕ} (d : al n) : ℝ:=
  ∑ i,(aL d i).2
def mT (n : ℕ) : Set (al n):=
  {d | let X:=eb d
       let Y:=cm d
       (∀ i,(aL d i).1 ∈ Ico 0 1 /\ (aL d i).2 ∈ Ico 0 1) /\
       2 ≤ Y /\ Y ≤ (n : ℝ) ^ (2 / 5 : ℝ) /\ (n : ℝ) / 128 ≤ X * Y /\
       (∀ i,(aL d i).2 / Y ≤ 12 * Real.log n / n) /\
       ∀ i,(aL d i).1 ≤ 8 * Real.log n / (Y - 1)}
end CompLP
end
section
open scoped BigOperators Classical
namespace CompLP
end CompLP
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace CompLP
end CompLP
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace CompLP
end CompLP
end
section
open Filter MeasureTheory Set
open scoped BigOperators ENNReal
namespace CompLP
end CompLP
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace CompLP
def bR {n : ℕ} (p : ztP n) (μ σ : ztM n) : Prop:=
  ab p μ σ /\ ∀ τ,ab p μ τ->τ = σ
end CompLP
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal Topology
namespace CompLP
def rD {α : Type} [MeasurableSpace α] {t : Set α} (_ : MeasurableSet t):=t
def cw {n : ℕ} (b A B : ℝ) (μ ρ : ztM n)
    (d : al n) (aQ : ad n->Bool) : Prop:=
  d ∈ rD (MarkedLP.measurableSet_localPivotGeometry b A B μ ρ aQ)
theorem cw.length_lower {n : ℕ} {b A B : ℝ} {μ ρ : ztM n}
    {d : al n} {aQ : ad n->Bool}
    (h : cw b A B μ ρ d aQ) : b * Real.sqrt (n : ℝ) ≤ (ρ.support.card : ℝ):=by
  obtain ⟨_,_,he,_,_,_,_,_⟩:=h
  exact he
theorem cw.base {n : ℕ} {b A B : ℝ} {μ ρ : ztM n}
    {d : al n} {aQ : ad n->Bool}
    (h : cw b A B μ ρ d aQ) : d ∈ mT n:=by
  obtain ⟨he,_,_,_,_,_,_,_⟩:=h
  exact he
theorem cw.lower_band {n : ℕ} {b A B : ℝ} {μ ρ : ztM n}
    {d : al n} {aQ : ad n->Bool}
    (h : cw b A B μ ρ d aQ) : (n : ℝ) ^ (1 / 10 : ℝ) ≤ cm d:=by
  obtain ⟨_,he,_,_,_,_,_,_⟩:=h
  exact he
noncomputable def g3 {n : ℕ} (B : ℝ) (d : al n) : ℝ:=
  B * Real.sqrt (n : ℝ) / cm d
def aM {n : ℕ} (b A B : ℝ) (x : aa n)
    (μ ρ : ztM n) : Prop:=
  let z:=aw μ x
  let aQ:=d6 z.1 z.2
  cw b A B μ ρ z.1 aQ /\
    (cS aQ z.2).1 ∈
      jo z.1 aQ ρ (g3 B z.1)
theorem aM.isSoleForwardExposed {n : ℕ} {b A B : ℝ}
    {x : aa n} {μ ρ : ztM n}
    (h : aM b A B x μ ρ)
    (ht : ∀ row,Function.Injective (x row)) :
    bR (au x) μ ρ:=by
  let z:=aw μ x
  let aQ:=d6 z.1 z.2
  have qu : z.2 ∈ fn z.1 aQ:=
    (oG _ _ _).mp rfl
  have he (τ : ztM n):=(gJ μ τ x aQ ht
    qu).trans (h.2.1 τ)
  exact ⟨(he ρ).mpr rfl,fun τ hτ ↦ (he τ).mp hτ⟩
theorem jN {n : ℕ}
    (μ : ztM n) (x : aa n) :
    eb (aw μ x).1 = dp x μ:=
  Finset.sum_congr rfl fun i _ ↦ congrArg Prod.fst (bq μ x i)
theorem jP {n : ℕ}
    (μ : ztM n) (x : aa n) :
    cm (aw μ x).1 = aO x μ:=by
  rw [es]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bq,gx,aI,
    Equiv.symm_apply_apply]
theorem jw {n : ℕ} (i : Fin n) :
    Measurable (fun d : al n ↦ (aL d i).1):=
  (measurable_pi_apply _).fst
theorem iF {n : ℕ} (i : Fin n) :
    Measurable (fun d : al n ↦ (aL d i).2):=
  (measurable_pi_apply _).snd
theorem lm (n : ℕ) :
    Measurable (@cm n):=
  Finset.measurable_sum _ fun i _ ↦ iF i
theorem measurableSet_localPivotGeometry {n : ℕ} (b A B : ℝ) (μ ρ : ztM n)
    (aQ : ad n->Bool) :
    MeasurableSet {d : al n | cw b A B μ ρ d aQ}:=MarkedLP.measurableSet_localPivotGeometry b A B μ ρ aQ
theorem fK {n : ℕ}
    (aQ : ad n->Bool) (ρ : ztM n) (m : Fin n) :
    Measurable (fun z : al n × bU aQ ↦
      f5 z.1 aQ ρ z.2 m):=by
  by_cases hm : ρ m ≠ m
  · let q : ad n:=⟨(m,ρ m),hm.symm⟩
    by_cases hq : aQ q = true
    · have hq' : aQ (⟨(m,ρ m),hm.symm⟩ : ad n) = true:=hq
      simp only [f5,dif_pos hm,dif_pos hq']
      exact (((measurable_pi_apply (⟨q,hq⟩ : cn aQ)).comp
          (measurable_snd : Measurable (@Prod.snd (al n) _))).sub
          ((jw m).comp measurable_fst))
    · have hq' : aQ (⟨(m,ρ m),hm.symm⟩ : ad n) ≠ true:=hq
      simp only [f5,dif_pos hm,dif_neg hq']
      exact measurable_const
  · simp only [f5,dif_neg hm]
    exact measurable_const
theorem kt {n : ℕ}
    (B : ℝ) (aQ : ad n->Bool) (ρ : ztM n) :
    MeasurableSet {z : al n × bU aQ |
      z.2 ∈ jo z.1 aQ ρ (g3 B z.1)}:=by
  have hs : MeasurableSet {v : bU aQ |
      ∀ τ : ztM n,v ∈ dF τ aQ ↔ τ = ρ}:=by
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun τ ↦ ?_
    by_cases ht : τ = ρ
    · simpa only [ht,iff_true,ofPred_mem_eq] using
        fm ρ aQ
    · simpa only [ht,iff_false,← mem_compl_iff,ofPred_mem_eq] using
        (fm τ aQ).compl
  have qS : Measurable (fun z : al n × bU aQ ↦
      g3 B z.1):=
    measurable_const.div ((lm n).comp measurable_fst)
  have pa : MeasurableSet {z : al n × bU aQ |
      ∀ m ∈ ρ.support,0 ≤ f5 z.1 aQ ρ z.2 m}:=by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le measurable_const (fK aQ ρ m)
  have pT : MeasurableSet {z : al n × bU aQ |
      (∑ m ∈ ρ.support,f5 z.1 aQ ρ z.2 m) ≤
        g3 B z.1}:=
    measurableSet_le (Finset.measurable_sum _ fun m _ ↦
      fK aQ ρ m) qS
  exact (measurable_snd hs).inter (pa.inter pT)
theorem ed (n : ℕ) :
    Measurable (fun z : al n × bM n ↦
      d6 z.1 z.2):=by
  apply measurable_pi_iff.2
  intro q
  apply measurable_to_bool
  have hz : Measurable (fun z : al n × bM n ↦ z.2 q):=
    (measurable_pi_apply q).comp measurable_snd
  have he : (fun z : al n × bM n ↦
      d6 z.1 z.2 q) ⁻¹' {true} =
      {z | (aL z.1 q.val.1).1 < (z.2 q).1} ∩
      {z | (z.2 q).2 < (aL z.1 q.val.2).2}:=by
    ext z
    exact forwardCellFlag_eq_true.trans Set.mem_prod
  rw [he]
  exact (measurableSet_lt ((jw _).comp measurable_fst) hz.fst).inter
    (measurableSet_lt hz.snd ((iF _).comp measurable_fst))
theorem fV {n : ℕ} (b A B : ℝ) (μ ρ : ztM n) :
    MeasurableSet {x : aa n | aM b A B x μ ρ}:=by
  let Z:=aw μ
  let mask (x : aa n):=d6 (Z x).1 (Z x).2
  let E (aQ : ad n->Bool):={x : aa n | mask x = aQ /\
    cw b A B μ ρ (Z x).1 aQ /\
    (cS aQ (Z x).2).1 ∈
      jo (Z x).1 aQ ρ (g3 B (Z x).1)}
  have qu : Measurable mask:=(ed n).comp Z.measurable
  have hE : {x : aa n | aM b A B x μ ρ} = ⋃ aQ,E aQ:=by
    ext x
    refine ⟨fun h ↦ mem_iUnion.mpr ⟨mask x,rfl,h.1,h.2⟩,fun h ↦ ?_⟩
    obtain ⟨f,hf,hg,hv⟩:=mem_iUnion.mp h
    subst f
    exact ⟨hg,hv⟩
  rw [hE]
  refine MeasurableSet.iUnion fun aQ ↦ (qu (measurableSet_singleton aQ)).inter
    ((((measurable_fst.comp Z.measurable) (measurableSet_localPivotGeometry b A B μ ρ aQ))).inter ?_)
  exact (kt B aQ ρ).preimage
    ((measurable_fst.comp Z.measurable).prodMk
      (measurable_fst.comp ((ln aQ).comp
        (measurable_snd.comp Z.measurable))))
end CompLP
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace CompLP
variable {n : ℕ}
noncomputable def b3 (μ ρ : ztM n)
    (aQ : ad n->Bool) (K L : ℕ) (t : ℝ) (x : aa n) :
    Fs (ztM n):=by
  classical
  exact Finset.univ.filter fun σ ↦ σ.support.card ≤ K /\
    σ ∈ e6 μ ρ aQ σ.support.card L t x
theorem gG {μ ρ σ : ztM n} {aQ : ad n->Bool}
    {K L : ℕ} {t : ℝ} {x : aa n} :
    σ ∈ b3 μ ρ aQ K L t x ↔ σ.support.card ≤ K /\
      σ ∈ e6 μ ρ aQ σ.support.card L t x:=by
  classical
  simp [b3]
theorem fs (μ ρ σ : ztM n)
    (aQ : ad n->Bool) (K L : ℕ)
    {t : aa n->ℝ} (ht : Measurable t) :
    MeasurableSet {x : aa n | σ ∈ b3 μ ρ aQ K L (t x) x}:=by
  classical
  have rd :
      MeasurableSet {x : aa n | bV x μ σ (t x)}:=by
    have he : {x : aa n | bV x μ σ (t x)} =
        ⋂ w : σ.support,{x : aa n |
          du x μ w.val (μ.symm (σ w.val)) ≤ t x}:=by
      ext x
      exact ⟨fun h ↦ mem_iInter.mpr fun w ↦ h w.val w.property,
        fun h w hw ↦ mem_iInter.mp h ⟨w,hw⟩⟩
    rw [he]
    exact MeasurableSet.iInter fun w ↦
      measurableSet_le (mu μ w.val (μ.symm (σ w.val))) ht
  have rh : MeasurableSet {x : aa n |
      σ ∈ eZ μ ρ aQ σ.support.card (au x)}:=
    bB n (MeasurableSet.of_discrete : MeasurableSet
      {p : ztP n | σ ∈ eZ μ ρ aQ σ.support.card p})
  simp only [gG,e6,Finset.mem_filter,
    ofPred_and]
  exact (MeasurableSet.const _).inter (rh.inter ((MeasurableSet.const _).inter rd))
theorem kG (μ ρ : ztM n)
    (aQ : ad n->Bool) (K L : ℕ)
    {t : aa n->ℝ} (ht : Measurable t) :
    Measurable (fun x ↦ ((b3 μ ρ aQ K L (t x) x).card : ℝ)):=by
  have h:=jv (fun x ↦ b3 μ ρ aQ K L (t x) x)
    (fun σ ↦ fs μ ρ σ aQ K L ht)
  simpa only [Function.comp_def,ENNReal.toReal_natCast] using
    ENNReal.measurable_toReal.comp h
noncomputable def c3 (b A B : ℝ) (K L : ℕ) (μ ρ : ztM n)
    (x : aa n) : ℝ:=by
  classical
  exact if aM b A B x μ ρ then
    ((b3 μ ρ (d6 (aw μ x).1
      (aw μ x).2) K L (d4 n (dp x μ)) x).card : ℝ)
    else 0
theorem pJ {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [Countable β] [MeasurableSingletonClass β] {M : α->β}
    (hM : Measurable M) {f : β->α->γ} (hf : ∀ j,Measurable (f j)) :
    Measurable (fun x ↦ f (M x) x):=by
  intro s hs
  let E (j : β):={x : α | M x = j /\ f j x ∈ s}
  have he : (fun x ↦ f (M x) x) ⁻¹' s = ⋃ j,E j:=by
    ext x
    change f (M x) x ∈ s ↔ x ∈ ⋃ j,E j
    simp only [mem_iUnion,E,mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨M x,rfl,hx⟩,fun ⟨j,hj,hx⟩ ↦ hj.symm ▸ hx⟩
  rw [he]
  exact MeasurableSet.iUnion fun j ↦ (hM (measurableSet_singleton j)).inter (hf j hs)
theorem kh (b A B : ℝ) (K L : ℕ) (μ ρ : ztM n) :
    Measurable (c3 b A B K L μ ρ):=by
  classical
  let M (x : aa n):=
    d6 (aw μ x).1 (aw μ x).2
  let t (x : aa n):=d4 n (dp x μ)
  let f (aQ : ad n->Bool) (x : aa n):=
    ((b3 μ ρ aQ K L (t x) x).card : ℝ)
  have hM : Measurable M:=
    (ed n).comp (aw μ).measurable
  have ht : Measurable t:=measurable_const.div (ks μ)
  have hf (aQ : ad n->Bool) : Measurable (f aQ):=
    kG μ ρ aQ K L ht
  exact (pJ hM hf).ite (fV b A B μ ρ)
    measurable_const
theorem lp (b A B : ℝ) (K L : ℕ)
    (μ ρ : ztM n) (x : aa n) :
    0 ≤ c3 b A B K L μ ρ x:=by
  classical
  unfold c3
  split <;> positivity
theorem jy (b A B : ℝ) (K L : ℕ)
    (μ ρ : ztM n) (x : aa n) :
    c3 b A B K L μ ρ x ≤ (n.factorial : ℝ):=by
  classical
  unfold c3
  split
  · apply Nat.cast_le.mpr
    simpa only [Fintype.card_perm,Fintype.card_fin] using
      Finset.card_le_univ (b3 μ ρ
        (d6 (aw μ x).1 (aw μ x).2)
        K L (d4 n (dp x μ)) x)
  · positivity
section MatchingEndpoints
variable {x : aa n} {μ₀ μ ρ σ : ztM n}
  {aQ : ad n->Bool} {K L : ℕ} {t : ℝ}
theorem bi
    (hopt : am (au x) μ₀) (r : an (au x) μ₀)
    (hμ : (aD hopt r).val = μ) (hρ : r.val.cycle = ρ)
    (hσ : σ ∈ b3 μ ρ aQ K L t x) :
    iS hopt K r σ:=by
  classical
  obtain ⟨qS,hm⟩:=gG.mp hσ
  have hc:=mem_compatibleReversePermutations.mp (Finset.mem_filter.mp hm).1
  have hg:=(lF.mp hc.1).2
  change aS (ce (au x))
    (aD hopt r).val.symm σ /\ σ.support.card ≤ K /\
    (∀ m ∈ r.val.cycle.support,(aD hopt r).val m ∉ σ.support) /\
    ab (au x)
      (ao (aD hopt r).val σ) r.val.cycle
  rw [hμ,hρ]
  exact ⟨hc.2.1,qS,fun m hm ls ↦ (hg _ ls).1
    (Finset.mem_map.mpr ⟨m,hm,rfl⟩),hc.2.2⟩
noncomputable def fd
    (hopt : am (au x) μ₀) (r : an (au x) μ₀)
    (hμ : (aD hopt r).val = μ) (hρ : r.val.cycle = ρ)
    (ht : 0 ≤ t) :
    (↥(b3 μ ρ aQ K L t x)) ↪ bW hopt K r L t:=by
  classical
  let f (σ : ↥(b3 μ ρ aQ K L t x)) :
      bD hopt K r:=
    ⟨σ.val,bi hopt r hμ hρ
      σ.property⟩
  let e:=compatibleReversePermutationEmbedding hopt K r
  refine ⟨fun σ ↦ ⟨e (f σ),?_⟩,?_⟩
  · have hf:=(Finset.mem_filter.mp (gG.mp σ.property).2).2
    exact ff (f σ) ht hf.1
      (by rw [hμ]; exact hf.2)
  · intro σ τ he
    exact Subtype.ext (congrArg (fun a : bD hopt K r ↦ a.val)
      (e.injective (congrArg Subtype.val he)))
end MatchingEndpoints
theorem bu {p : ztP n}
    {μ₀ μ ρ : ztM n} (hopt : am p μ₀) (hμ : IsStable p μ)
    (hsole : bR p μ ρ) :
    ∃ r : an p μ₀,(aD hopt r).val = μ /\ r.val.cycle = ρ:=by
  let r:=eP hopt hμ hsole.1
  refine ⟨r,?_,rfl⟩
  have hanchor:=(dN hopt r ⟨μ,hμ⟩).mpr fun s ↦ by
    constructor
    · intro hs
      exact Subtype.ext (hs.2.symm.trans (congrArg (bf μ) (hsole.2 _ hs.1)))
    · rintro rfl
      exact ⟨hsole.1,rfl⟩
  exact (congrArg Subtype.val hanchor).symm
theorem jR {x : aa n}
    {μ₀ μ μ' ρ ρ' σ σ' : ztM n}
    {aQ aQ' : ad n->Bool} {K L L' : ℕ} {t t' : ℝ}
    (hopt : am (au x) μ₀)
    (hμ : IsStable (au x) μ) (hμ' : IsStable (au x) μ')
    (hs : bR (au x) μ ρ)
    (hs' : bR (au x) μ' ρ')
    (hl : K < ρ.support.card) (hl' : K < ρ'.support.card)
    (hσ : σ ∈ b3 μ ρ aQ K L t x)
    (hσ' : σ' ∈ b3 μ' ρ' aQ' K L' t' x)
    (he : ao μ σ = ao μ' σ') :
    μ = μ' /\ ρ = ρ' /\ σ = σ':=by
  obtain ⟨r,hrμ,hrρ⟩:=bu hopt hμ hs
  obtain ⟨r',hrμ',hrρ'⟩:=
    bu hopt hμ' hs'
  let a : bD hopt K r:=
    ⟨σ,bi hopt r hrμ hrρ hσ⟩
  let a' : bD hopt K r':=
    ⟨σ',bi hopt r' hrμ' hrρ' hσ'⟩
  let q : jK (au x) μ₀ K:=
    ⟨r,by simpa only [bI,hrρ] using hl⟩
  let q' : jK (au x) μ₀ K:=
    ⟨r',by simpa only [bI,hrρ'] using hl'⟩
  let f:=pivotDecorationEmbedding hopt K
  have hf : f ⟨q,b6 hopt K r a⟩ =
      f ⟨q',b6 hopt K r' a'⟩:=by
    apply Subtype.ext
    change (b6 hopt K r a).matching.val =
      (b6 hopt K r' a').matching.val
    rw [bn,
      bn,hrμ,hrμ']
    exact he
  have hr : r = r':=
    congrArg (fun z : Σ s : jK (au x) μ₀ K,a7 hopt K s.val ↦
      z.1.val) (f.injective hf)
  have hm : μ = μ':=
    hrμ.symm.trans ((congrArg (fun s ↦ (aD hopt s).val) hr).trans hrμ')
  refine ⟨hm,hrρ.symm.trans ((congrArg (fun s : an (au x) μ₀ ↦
    s.val.cycle) hr).trans hrρ'),?_⟩
  rw [← hm] at he
  apply Equiv.ext
  intro w
  exact μ.symm.injective (by
    simpa only [iv] using
      congrArg (fun ν : ztM n ↦ ν.symm w) he)
theorem aM.supportCap_lt {b A B κ : ℝ} {K : ℕ} {x : aa n}
    {μ ρ : ztM n} (h : aM b A B x μ ρ)
    (hn : 0 < n) (hκ : κ < b) (hK : (K : ℝ) ≤ κ * Real.sqrt (n : ℝ)) :
    K < ρ.support.card:=by
  have hr : (K : ℝ) < (ρ.support.card : ℝ):=
    hK.trans_lt ((mul_lt_mul_of_pos_right hκ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).trans_le
      (cw.length_lower h.1))
  exact_mod_cast hr
end CompLP
end
section
open StableMarriage
namespace CompLP
variable {n : ℕ} {p : ztP n} {μ₀ μ ν : ztM n}
theorem dt
    (hopt : am p μ₀) (hμ : IsStable p μ) (hν : IsStable p ν)
    (hle : aJ p μ ν)
    (σ : {σ : Equiv.Perm (Fin n) // aq p ν σ})
    {w : Fin n} (hw : w ∈ σ.val.support) :
    aH hopt hν σ ∈ ac p μ₀ μ ↔
      μ.symm w = ν.symm w:=by
  let r:=aH hopt hν σ
  let m:=ν.symm w
  have hm : r.val.cycle m ≠ m:=by
    intro h
    change ν.symm (σ.val (ν m)) = m at h
    exact (Equiv.Perm.mem_support.mp hw) (by simpa [m] using congrArg ν h)
  have ol : cq r.val m = some (ν m):=by
    change cq
      (bf (ao ν σ.val) (aY ν.symm σ.val)) m = _
    have hm' : aY ν.symm σ.val m ≠ m:=hm
    rw [cZ hm',cV]
  constructor
  · intro hr
    have hle':=(aF hopt hμ hm ol).mp hr
    have he:=(p.manRank m).injective (le_antisymm (hle m) hle')
    apply μ.injective
    simpa only [m,Equiv.apply_symm_apply] using he.symm
  · intro rI
    by_contra pj
    have fj : ac p μ₀ μ ⊆
        ac p μ₀ (ao ν σ.val):=by
      rw [bx hopt hν σ]
      intro s hs
      refine ⟨(ay hopt hμ hν).mpr hle hs,?_⟩
      intro he
      exact pj ((Set.mem_singleton_iff.mp he) ▸ hs)
    have hundo:=σ.property.undo_stable hν
    obtain ⟨_,hpath⟩:=bp hμ hundo
      ((ay hopt hμ hundo).mp fj)
    have sN : p.womanRank w (ν.symm w) <
        p.womanRank w ((ao ν σ.val).symm w):=
      (a4.eligible ((ab.successor σ.property) w (Equiv.Perm.mem_support.mp hw))).1
    exact sN.not_ge (by simpa only [rI] using hpath.womanRank_end_le w)
theorem gv
    (hopt : am p μ₀) (hμ : IsStable p μ) (hν : IsStable p ν)
    (hle : aJ p μ ν) {σ : ztM n}
    (hσ : aS (ce p) ν.symm σ) :
    (∃ γ ∈ Subtype.val '' (↑(c0 hopt hν hσ) :
      Set (aR p μ₀ ν)),
      γ ∈ ac p μ₀ μ) ↔
    ∃ w ∈ σ.support,μ.symm w = ν.symm w:=by
  classical
  constructor
  · rintro ⟨γ,⟨a,ha,rfl⟩,hγ⟩
    change a ∈ c0 hopt hν hσ at ha
    rw [c0] at ha
    obtain ⟨c,-,rfl⟩:=Finset.mem_map.mp ha
    let τ : {τ : ztM n // aq p ν τ}:=
      ⟨c.val,dv.mp hσ c.val c.property⟩
    obtain ⟨w,hw⟩:=Finset.card_pos.mp
      ((by decide : 0 < 2).trans_le (ab.isCycle τ.property).two_le_card_support)
    exact ⟨w,Equiv.Perm.mem_cycleFactorsFinset_support_le c.property hw,
      (dt hopt hμ hν hle τ hw).mp hγ⟩
  · rintro ⟨w,hw,rI⟩
    obtain ⟨c,hc,hwc⟩:=
      Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hw
    let τ : {τ : ztM n // aq p ν τ}:=
      ⟨c,dv.mp hσ c hc⟩
    refine ⟨aH hopt hν τ,
      ⟨d5 hopt hν τ,?_,rfl⟩,
      (dt hopt hμ hν hle τ hwc).mpr rI⟩
    change d5 hopt hν τ ∈
      c0 hopt hν hσ
    rw [c0]
    exact Finset.mem_map.mpr ⟨⟨c,hc⟩,Finset.mem_attach _ _,rfl⟩
theorem eH
    (hopt : am p μ₀) (r s : an p μ₀) :
    aJ p (aD hopt r).val (aD hopt s).val
      ↔ r ≤ s:=by
  rw [← ay hopt (aD hopt r).property
      (aD hopt s).property,
    cd,cd]
  constructor
  · intro h
    by_contra hrs
    exact (h (show s ∈ (Set.Ici r)ᶜ from hrs)) (Set.mem_Ici.mpr le_rfl)
  · exact fun h _ ha hb ↦ ha (h.trans hb)
section MarkedChoices
variable {x : aa n} {hopt : am (au x) μ₀}
  {K L : ℕ} {t₁ t₂ : ℝ} {ρ η : ztM n}
  {flag₁ flag₂ : ad n->Bool}
theorem jx
    (r s : an (au x) μ₀) (hμ : (aD hopt r).val = μ)
    (hν : (aD hopt s).val = ν) (hη : s.val.cycle = η)
    (hrs : r ≤ s) (ht₂ : 0 ≤ t₂)
    (τ : ↥(b3 ν η flag₂ K L t₂ x)) :
    (∃ γ ∈ (fd hopt s hν hη ht₂ τ).val.removedLabels,
      γ ∈ ac (au x) μ₀ μ) ↔
    ∃ w ∈ τ.val.support,μ.symm w = ν.symm w:=by
  let A:=aD hopt r
  let B:=aD hopt s
  let hτ:=
    (bi hopt s hν hη τ.property).1
  have hle:=(eH hopt r s).mpr hrs
  have h:=gv hopt A.property B.property hle hτ
  rw [← hμ]
  calc
    _ ↔ ∃ w ∈ τ.val.support,A.val.symm w = B.val.symm w:=h
    _ ↔ _:=by
      dsimp only [A,B]
      rw [hν]
theorem fu
    (r : an (au x) μ₀) (hμ : (aD hopt r).val = μ)
    (hρ : r.val.cycle = ρ) (ht₁ : 0 ≤ t₁)
    (σ : ↥(b3 μ ρ flag₁ K L t₁ x)) :
    (fd hopt r hμ hρ ht₁ σ).val.matching.val =
      ao μ σ.val:=by
  let a : bD hopt K r:=
    ⟨σ.val,
      bi hopt r hμ hρ σ.property⟩
  change (b6 hopt K r a).matching.val = _
  rw [bn,hμ]
noncomputable def residualPivotPairOfMarkedChoices
    (r s : jK (au x) μ₀ K) (hrs : r.val < s.val)
    (hμ : (aD hopt r.val).val = μ)
    (hν : (aD hopt s.val).val = ν)
    (hρ : r.val.val.cycle = ρ) (hη : s.val.val.cycle = η)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (σ : ↥(b3 μ ρ flag₁ K L t₁ x))
    (τ : ↥(b3 ν η flag₂ K L t₂ x))
    (hw : ∃ w ∈ τ.val.support,μ.symm w = ν.symm w) :
    a2 hopt K:=
  ⟨⟨r,(fd hopt r.val hμ hρ ht₁ σ).val⟩,
    ⟨s,(fd hopt s.val hν hη ht₂ τ).val⟩,hrs,by
      rw [hμ]
      exact
        (jx r.val s.val hμ hν hη hrs.le ht₂ τ).mpr hw⟩
end MarkedChoices
section GlobalMarkedPairs
variable {x : aa n} {K L : ℕ}
  {aQ : ztM n->ztM n->ad n->Bool}
  {t : ztM n->ztM n->ℝ}
structure f2 (x : aa n) (K L : ℕ)
    (aQ : ztM n->ztM n->ad n->Bool)
    (t : ztM n->ztM n->ℝ) where
  anchor : ztM n
  cycle : ztM n
  reverse : ztM n
  stable : IsStable (au x) anchor
  sole : bR (au x) anchor cycle
  long : K < cycle.support.card
  cutoff_nonneg : 0 ≤ t anchor cycle
  mem_choices : reverse ∈
    b3 anchor cycle (aQ anchor cycle) K L (t anchor cycle) x
namespace f2
variable (a : f2 x K L aQ t) (hopt : am (au x) μ₀)
noncomputable def pivot : jK (au x) μ₀ K:=by
  let h:=bu hopt a.stable a.sole
  exact ⟨Classical.choose h,
    by simpa only [bI,(Classical.choose_spec h).2] using a.long⟩
theorem pivot_anchor : (aD hopt (a.pivot hopt).val).val = a.anchor:=
  (Classical.choose_spec
    (bu hopt a.stable a.sole)).1
theorem pivot_cycle : (a.pivot hopt).val.val.cycle = a.cycle:=
  (Classical.choose_spec
    (bu hopt a.stable a.sole)).2
theorem eq_of_endpoint_eq (hopt : am (au x) μ₀)
    {a' : f2 x K L aQ t}
    (h : ao a.anchor a.reverse = ao a'.anchor a'.reverse) :
    a = a':=by
  obtain ⟨ha,hc,hr⟩:=jR hopt a.stable a'.stable
    a.sole a'.sole a.long a'.long a.mem_choices a'.mem_choices h
  cases a
  cases a'
  cases ha
  cases hc
  cases hr
  rfl
end f2
structure c5 (x : aa n) (K L : ℕ)
    (aQ : ztM n->ztM n->ad n->Bool)
    (t : ztM n->ztM n->ℝ) where
  early : f2 x K L aQ t
  late : f2 x K L aQ t
  prefer : aJ (au x) early.anchor late.anchor
  ne : early.anchor ≠ late.anchor
  shared : ∃ w ∈ late.reverse.support,early.anchor.symm w = late.anchor.symm w
namespace c5
variable (a : c5 x K L aQ t) (hopt : am (au x) μ₀)
theorem pivot_lt : (a.early.pivot hopt).val < (a.late.pivot hopt).val:=by
  apply lt_of_le_of_ne
  · apply (eH hopt _ _).mp
    rw [a.early.pivot_anchor hopt,a.late.pivot_anchor hopt]
    exact a.prefer
  · intro h
    have heq:=congrArg (fun s ↦ (aD hopt s).val) h
    exact a.ne ((a.early.pivot_anchor hopt).symm.trans (heq.trans (a.late.pivot_anchor hopt)))
noncomputable def toResidualPivotPair : a2 hopt K:=
  residualPivotPairOfMarkedChoices (a.early.pivot hopt) (a.late.pivot hopt)
    (by exact a.pivot_lt hopt) (a.early.pivot_anchor hopt) (a.late.pivot_anchor hopt)
    (a.early.pivot_cycle hopt) (a.late.pivot_cycle hopt)
    a.early.cutoff_nonneg a.late.cutoff_nonneg
    ⟨a.early.reverse,a.early.mem_choices⟩ ⟨a.late.reverse,a.late.mem_choices⟩ a.shared
theorem toResidualPivotPair_early_endpoint :
    (a.toResidualPivotPair hopt).early.2.matching.val =
      ao a.early.anchor a.early.reverse:=
  fu (a.early.pivot hopt).val (a.early.pivot_anchor hopt)
    (a.early.pivot_cycle hopt) a.early.cutoff_nonneg ⟨a.early.reverse,a.early.mem_choices⟩
theorem toResidualPivotPair_late_endpoint :
    (a.toResidualPivotPair hopt).late.2.matching.val =
      ao a.late.anchor a.late.reverse:=
  fu (a.late.pivot hopt).val (a.late.pivot_anchor hopt)
    (a.late.pivot_cycle hopt) a.late.cutoff_nonneg ⟨a.late.reverse,a.late.mem_choices⟩
theorem toResidualPivotPair_toggledEarly_passesReverseFilters
    (hties : ∀ row,Function.Injective (x row)) :
    (a.toResidualPivotPair hopt).toggledEarly.2.PassesReverseFilters L
      (t a.early.anchor a.early.cycle):=
  (a.toResidualPivotPair hopt).toggledEarly_passesReverseFilters L
    (fun _ ↦ t a.early.anchor a.early.cycle) hties
    (fd hopt (a.early.pivot hopt).val (a.early.pivot_anchor hopt)
      (a.early.pivot_cycle hopt) a.early.cutoff_nonneg
      ⟨a.early.reverse,a.early.mem_choices⟩).property
theorem toResidualPivotPair_late_passesReverseFilters :
    (a.toResidualPivotPair hopt).late.2.PassesReverseFilters L
      (t a.late.anchor a.late.cycle):=
  (fd hopt (a.late.pivot hopt).val (a.late.pivot_anchor hopt)
    (a.late.pivot_cycle hopt) a.late.cutoff_nonneg
    ⟨a.late.reverse,a.late.mem_choices⟩).property
theorem toResidualPivotPair_injective (hopt : am (au x) μ₀) :
    Function.Injective
      (fun a : c5 x K L aQ t ↦ a.toResidualPivotPair hopt):=by
  intro a a' h
  have he:=congrArg (fun R : a2 hopt K ↦ R.early.2.matching.val) h
  have hl:=congrArg (fun R : a2 hopt K ↦ R.late.2.matching.val) h
  dsimp only at he hl
  rw [a.toResidualPivotPair_early_endpoint hopt,a'.toResidualPivotPair_early_endpoint hopt] at he
  rw [a.toResidualPivotPair_late_endpoint hopt,a'.toResidualPivotPair_late_endpoint hopt] at hl
  have hae:=a.early.eq_of_endpoint_eq hopt he
  have hal:=a.late.eq_of_endpoint_eq hopt hl
  cases a
  cases a'
  cases hae
  cases hal
  rfl
theorem card_le_twice_incomparable_restrict (hopt : am (au x) μ₀)
    {Q : bH (au x) μ₀->Prop}
    (hQ : ∀ a : c5 x K L aQ t,Q (a.toResidualPivotPair hopt).toggleImage) :
    Nat.card (c5 x K L aQ t) ≤ 2 * Nat.card {MN // Q MN}:=by
  let P (R : a2 hopt K):=
    ∃ a : c5 x K L aQ t,a.toResidualPivotPair hopt = R
  let e (a : c5 x K L aQ t) : {R // P R}:=
    ⟨a.toResidualPivotPair hopt,⟨a,rfl⟩⟩
  have he : Function.Injective e:=fun _ _ h ↦
    toResidualPivotPair_injective hopt (congrArg Subtype.val h)
  refine (Nat.card_le_card_of_injective e he).trans
    (a2.card_le_twice_incomparable_restrict ?_)
  rintro _ ⟨a,rfl⟩
  exact hQ a
end c5
end GlobalMarkedPairs
end CompLP
end
section
open Filter MeasureTheory Set StableMarriage
open scoped Topology
namespace CompLP
variable {n : ℕ}
def aT (x : aa n) (μ : ztM n) : Prop:=
  (n : ℝ) ^ (1 / 10 : ℝ) ≤ aO x μ /\
  aO x μ ≤ 2 * (n : ℝ) ^ (2 / 5 : ℝ) /\
  (∀ w,aI x μ w / aO x μ ≤ 2060 * Real.log n / n) /\
  ∀ m,cK x μ m ≤ 16 * Real.log n / (n : ℝ) ^ (1 / 10 : ℝ)
theorem cb (μ : ztM n) :
    MeasurableSet {x : aa n | aT x μ}:=by
  unfold aT
  simp only [ofPred_and,ofPred_forall]
  exact (measurableSet_le measurable_const (cu μ)).inter <|
    (measurableSet_le (cu μ) measurable_const).inter <|
    (MeasurableSet.iInter fun w ↦ measurableSet_le
      ((dn μ w).div (cu μ))
      measurable_const).inter <|
    MeasurableSet.iInter fun m ↦ measurableSet_le (eW μ m) measurable_const
theorem jn (κ : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ K : ℕ,(K : ℝ) ≤ κ * Real.sqrt (n : ℝ)->
      (K : ℝ) * (2048 * Real.log n / n) ≤ 1:=by
  have kL:=(((isLittleO_log_rpow_atTop (r:=(1 / 2 : ℝ)) (by norm_num)).const_mul_left
    (2048 * κ)).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))).eventuallyLE
  filter_upwards [kL,eventually_gt_atTop (0 : ℕ)] with n kL hn K hK
  have hnR : 0 < (n : ℝ):=Nat.cast_pos.mpr hn
  have hlog₀ : 0 ≤ Real.log (n : ℝ):=Real.log_nonneg (by exact_mod_cast hn)
  have habs : |2048 * κ * Real.log n| ≤ |(n : ℝ) ^ (1 / 2 : ℝ)|:=kL
  rw [← Real.sqrt_eq_rpow,abs_of_nonneg (Real.sqrt_nonneg _)] at habs
  have nj:=(le_abs_self _).trans habs
  calc
    _ ≤ (κ * Real.sqrt (n : ℝ)) * (2048 * Real.log n / n):=
      mul_le_mul_of_nonneg_right hK (by positivity)
    _ = (Real.sqrt (n : ℝ) * (2048 * κ * Real.log n)) / n:=by ring
    _ ≤ (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / n:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left nj (Real.sqrt_nonneg _)) hnR.le
    _ = _:=by rw [← pow_two,Real.sq_sqrt hnR.le,div_self hnR.ne']
theorem bW.inResidualEndpointScoreDomain
    {x : aa n} {μ₀ μ ρ : ztM n} {K L : ℕ} {b A B t : ℝ}
    {hopt : am (au x) μ₀} {r : an (au x) μ₀}
    (D : bW hopt K r L t)
    (hties : ∀ row,Function.Injective (x row)) (hn : 0 < n)
    (hK : (K : ℝ) * (2048 * Real.log n / n) ≤ 1)
    (hμ : (aD hopt r).val = μ)
    (ht : t = d4 n (dp x μ))
    (hE : aM b A B x μ ρ) :
    aT x D.val.matching.val:=by
  let d:=(aw μ x).1
  let X:=dp x μ
  let Y:=aO x μ
  let R : ℝ:=(n : ℝ) ^ (1 / 10 : ℝ)
  have hX : eb d = X:=jN μ x
  have hY : cm d = Y:=jP μ x
  have sF (i : Fin n) :
      aL d i = (cK x μ i,aI x μ (μ i)):=by
    rw [show d = (aw μ x).1 from rfl,bq,
      aI,cK,Equiv.symm_apply_apply]
  have hgeom:=hE.1
  obtain ⟨su,hY2,hYhi,hXY,hshare,hmale⟩:=(cw.base hgeom)
  rw [hY] at hY2 hYhi hXY hshare hmale
  rw [hX] at hXY
  have hYlo:=(cw.lower_band hgeom)
  change R ≤ cm d at hYlo
  rw [hY] at hYlo
  have hnR : 0 < (n : ℝ):=Nat.cast_pos.mpr hn
  have kL : 0 ≤ Real.log (n : ℝ):=Real.log_nonneg (by exact_mod_cast hn)
  have hYpos : 0 < Y:=lt_of_lt_of_le (by norm_num) hY2
  have hXpos : 0 < X:=pos_of_mul_pos_left ((by positivity : 0 < (n : ℝ) / 128).trans_le hXY)
    hYpos.le
  have hRpos : 0 < R:=Real.rpow_pos_of_pos hnR _
  have pa (w : Fin n) : 0 ≤ aI x μ w:=by
    have hw:=(su (μ.symm w)).2.1
    rwa [sF,Equiv.apply_symm_apply] at hw
  have ht₀ : 0 ≤ t:=by
    rw [ht,d4]
    exact div_nonneg (mul_nonneg (by norm_num) kL) hXpos.le
  have htY : t ≤ (2048 * Real.log n / n) * Y:=by
    rw [ht,d4]
    apply (div_le_iff₀ hXpos).2
    calc
      16 * Real.log n = (2048 * Real.log n / n) * ((n : ℝ) / 128):=by
        field_simp
        ring
      _ ≤ (2048 * Real.log n / n) * (X * Y):=
        mul_le_mul_of_nonneg_left hXY (div_nonneg (by positivity) hnR.le)
      _ = (2048 * Real.log n / n) * Y * X:=by ring
  obtain ⟨hm,hYmove,hy⟩:=D.scoreGeometry hties ht₀
    (by rw [hμ]; exact hYpos) (by rw [hμ]; exact pa) (by rw [hμ]; exact htY) hK
  rw [hμ] at hm hYmove hy
  refine ⟨hYlo.trans hYmove.1,hYmove.2.trans (mul_le_mul_of_nonneg_left hYhi (by norm_num)),
    ?_,?_⟩
  · intro w
    have hs:=hshare (μ.symm w)
    rw [sF,Equiv.apply_symm_apply] at hs
    change aI x μ w / aO x μ ≤ _ at hs
    exact (hy w).trans (by
      calc
        _ ≤ 12 * Real.log n / n + 2048 * Real.log n / n:=add_le_add hs le_rfl
        _ = _:=by ring)
  · intro m
    have hs:=hmale m
    rw [sF] at hs
    exact (hm m).trans (hs.trans (by
      have hhalf : R / 2 ≤ Y - 1:=by linarith only [hY2,hYlo]
      calc
        _ ≤ 8 * Real.log n / (R / 2):=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
        _ = _:=by ring))
def aA (p : ztP n) (μ ν : ztM n) : Fs (Fin n):=
  Finset.univ.filter fun m ↦ p.manRank m (ν m) < p.manRank m (μ m)
def ar (μ ν : ztM n) : ztM n:=μ.trans ν.symm
theorem eN (p : ztP n) (μ ν : ztM n) :
    aA p μ ν ∪ aA p ν μ = (ar μ ν).support:=by
  ext m
  simp only [aA,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
    Equiv.Perm.mem_support,ar,Equiv.trans_apply,← ne_iff_lt_or_gt]
  rw [(p.manRank m).injective.ne_iff]
  exact ne_comm.trans (not_congr ν.symm_apply_eq).symm
noncomputable def f4 (p : ztP n) (ν : ztM n) (L : ℕ) :
    Fs (ztM n):=by
  classical
  exact Finset.univ.filter fun c ↦ ab p ν c /\ c.support.card ≤ L
theorem bW.exposedShortCycles_card_le
    {x : aa n} {μ₀ : ztM n} {K L : ℕ} {t : ℝ}
    {hopt : am (au x) μ₀} {r : an (au x) μ₀}
    (D : bW hopt K r L t) (hL : L ≤ K) (hr : K < bI r) :
    ((f4 (au x) D.val.matching.val L).card : ℝ) ≤
      (3 / 2 : ℝ) * Real.log L:=by
  classical
  let f (c : ↥(f4 (au x) D.val.matching.val L)) :
      {s : an (au x) μ₀ //
        s.IsExposedAt D.val.matching.val /\ bI s ≤ L}:=
    let hc:=(Finset.mem_filter.mp c.property).2
    ⟨eP hopt D.val.matching.property hc.1,⟨hc.1,rfl⟩,hc.2⟩
  have hf : Function.Injective f:=fun _ _ h ↦
    Subtype.ext (congrArg (fun s ↦ s.val.val.cycle) h)
  have nb:=Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_finsetCard] at nb
  exact (Nat.cast_le.mpr nb).trans (D.shortExposed_card_le hL hr)
structure bY (b : ℝ) (K L : ℕ) (p : ztP n)
    (μ ν : ztM n) : Prop where
  stable_early : IsStable p μ
  stable_late : IsStable p ν
  short_nonempty : (aA p μ ν).Nonempty
  long_nonempty : (aA p ν μ).Nonempty
  short_size : (aA p μ ν).card ≤ K
  long_size : b * Real.sqrt (n : ℝ) ≤ ((aA p ν μ).card : ℝ)
  cycle_partition : ∀ c ∈ (ar μ ν).cycleFactorsFinset,
    (c.support ⊆ aA p μ ν /\ ab p ν c) \/
      c.support ⊆ aA p ν μ
  short_exposure_cap : ((f4 p ν L).card : ℝ) ≤ (3 / 2 : ℝ) * Real.log L
theorem bY.self_ {n : ℕ} {b : ℝ} {K L : ℕ} {p : ztP n} {μ ν : ztM n} (h : bY b K L p μ ν) : bY b K L p μ ν:=h
namespace bY
variable {b : ℝ} {K L : ℕ} {p : ztP n} {μ ν : ztM n}
end bY
structure b1 (b : ℝ) (K L : ℕ) (x : aa n)
    (μ ν : ztM n) : Prop where
  rank : bY b K L (au x) μ ν
  early_scores : aT x μ
  late_scores : aT x ν
theorem b1.self_ {n : ℕ} {b : ℝ} {K L : ℕ} {x : aa n} {μ ν : ztM n} (h : b1 b K L x μ ν) : b1 b K L x μ ν:=h
theorem dS (b : ℝ) (K L : ℕ) (μ ν : ztM n) :
    MeasurableSet {x : aa n | b1 b K L x μ ν}:=by
  have h : MeasurableSet {x : aa n |
      bY b K L (au x) μ ν}:=
    bB n (MeasurableSet.of_discrete :
      MeasurableSet {p : ztP n | bY b K L p μ ν})
  exact (h.inter ((cb μ).inter
    (cb ν))).congr (Set.ext fun _ ↦
      ⟨fun h ↦ ⟨h.1,h.2.1,h.2.2⟩,fun h ↦ ⟨h.rank,h.early_scores,h.late_scores⟩⟩)
namespace a2
variable {p : ztP n} {μ₀ : ztM n} {K : ℕ} {hopt : am p μ₀}
theorem orientations_nonempty (R : a2 hopt K) :
    R.shortOrientationMen.Nonempty /\ R.longOrientationMen.Nonempty:=by
  let A:=R.toggledEarly.2.matching
  let B:=R.late.2.matching
  constructor
  · by_contra hn
    apply R.toggleImage.property.1
    apply (ay hopt A.property B.property).mpr
    intro m
    exact le_of_not_gt fun hm ↦ hn ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩⟩
  · by_contra hn
    apply R.toggleImage.property.2
    apply (ay hopt B.property A.property).mpr
    intro m
    exact le_of_not_gt fun hm ↦ hn ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩⟩
theorem cycle_partition (R : a2 hopt K)
    {c : ztM n} (hc : c ∈ R.relativePermutation.cycleFactorsFinset) :
    (c.support ⊆ R.shortOrientationMen /\ ab p R.late.2.matching.val c) \/
      c.support ⊆ R.longOrientationMen:=by
  classical
  by_cases h : ∃ m ∈ c.support,m ∈ R.shortOrientationMen
  · obtain ⟨m,hm,hshort⟩:=h
    obtain ⟨s,hs,rfl⟩:=R.exists_shortLabel_of_cycleFactor hc hm hshort
    have hs' : s ∈ ac p μ₀ R.toggledEarly.2.matching.val \
        ac p μ₀ R.late.2.matching.val:=
      R.coe_shortOrientationLabels ▸ (Finset.mem_coe.mpr hs)
    have he:=(R.isExposedAt_late_of_mem_toggle_early_ideal_diff_late hs').1
    refine Or.inl ⟨fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,he⟩
    have pA:=Equiv.Perm.mem_support.mp hm
    have hp:=R.relativePermutation_apply_of_mem_shortLabel hs pA
    have heq : af R.late.2.matching.val s.val.cycle m =
        R.toggledEarly.2.matching.val m:=by
      rw [eliminateRotation_apply,← hp]
      exact R.late.2.matching.val.apply_symm_apply _
    exact heq ▸ he.manRank_lt_eliminate_of_moved pA
  · right
    intro m hm
    have hs:=Equiv.Perm.mem_cycleFactorsFinset_support_le hc hm
    change m ∈ (ar R.toggledEarly.2.matching.val
      R.late.2.matching.val).support at hs
    rw [← eN p R.toggledEarly.2.matching.val
      R.late.2.matching.val] at hs
    exact (Finset.mem_union.mp hs).resolve_left fun hms ↦ h ⟨m,hm,hms⟩
end a2
namespace c5
variable {x : aa n} {μ₀ : ztM n} {K L : ℕ}
  {aQ : ztM n->ztM n->ad n->Bool}
  {t : ztM n->ztM n->ℝ}
theorem toggleImage_geometry (a : c5 x K L aQ t)
    (hopt : am (au x) μ₀)
    (hties : ∀ row,Function.Injective (x row)) (hn : 0 < n) (hL : L ≤ K)
    (hK : (K : ℝ) * (2048 * Real.log n / n) ≤ 1)
    (ht : ∀ μ ρ,t μ ρ = d4 n (dp x μ))
    {b A B : ℝ}
    (hEarly : aM b A B x a.early.anchor a.early.cycle)
    (hLate : aM b A B x a.late.anchor a.late.cycle) :
    b1 b K L x (a.toResidualPivotPair hopt).toggleImage.val.1.val
      (a.toResidualPivotPair hopt).toggleImage.val.2.val:=by
  let R:=a.toResidualPivotPair hopt
  let D₁ : bW hopt K R.early.1.val L (t a.early.anchor a.early.cycle):=
    ⟨R.toggledEarly.2,a.toResidualPivotPair_toggledEarly_passesReverseFilters hopt hties⟩
  let D₂ : bW hopt K R.late.1.val L (t a.late.anchor a.late.cycle):=
    ⟨R.late.2,a.toResidualPivotPair_late_passesReverseFilters hopt⟩
  refine ⟨⟨D₁.val.matching.property,D₂.val.matching.property,
    R.orientations_nonempty.1,R.orientations_nonempty.2,R.card_shortOrientationMen_le,
    ?_,fun c hc ↦ R.cycle_partition hc,D₂.exposedShortCycles_card_le hL R.late.1.property⟩,
    D₁.inResidualEndpointScoreDomain hties hn hK (a.early.pivot_anchor hopt) (ht _ _) hEarly,
    D₂.inResidualEndpointScoreDomain hties hn hK (a.late.pivot_anchor hopt) (ht _ _) hLate⟩
  have qf : a.early.cycle.support.card ≤ R.longOrientationMen.card:=by
    have h:=R.rotationLength_early_le_card_longOrientationMen
    change bI (a.early.pivot hopt).val ≤ _ at h
    simpa only [bI,a.early.pivot_cycle hopt] using h
  exact hEarly.1.length_lower.trans (Nat.cast_le.mpr qf)
end c5
end CompLP
end
section
open StableMarriage
open scoped BigOperators
namespace CompLP
structure f8 (n : ℕ) where
  count : Fin n->ℕ
  held : Fin n->Option (Fin n)
namespace f8
variable {n : ℕ}
def Free (s : f8 n) (m : Fin n) : Prop:=∀ w,s.held w ≠ some m
def initial (n : ℕ) : f8 n:=⟨fun _ ↦ 0,fun _ ↦ none⟩
def proposalTarget (rank : Fin n->Equiv.Perm (Fin n)) (s : f8 n)
    (m : Fin n) (h : s.count m < n) : Fin n:=(rank m).symm ⟨s.count m,h⟩
def chosenHolder (s : f8 n) (m w : Fin n) (accept : Bool) : Fin n:=
  if accept then m else (s.held w).getD m
def applyDecision (s : f8 n) (m w : Fin n) (accept : Bool) : f8 n:=
  ⟨Function.update s.count m (s.count m + 1),
    Function.update s.held w (some (s.chosenHolder m w accept))⟩
def ev (p : ztP n) (s : f8 n) (m w : Fin n) : Bool:=
  (s.held w).elim true fun a ↦ decide (p.womanRank w m < p.womanRank w a)
structure Valid (p : ztP n) (s : f8 n) : Prop where
  count_le : ∀ m,s.count m ≤ n
  held_unique : ∀ {u v m},s.held u = some m->s.held v = some m->u = v
  held_last : ∀ {w m},s.held w = some m->(p.manRank m w).val + 1 = s.count m
  preferred_holder : ∀ {m w},(p.manRank m w).val < s.count m->
    ∃ a,s.held w = some a /\ p.womanRank w a ≤ p.womanRank w m
  not_rejected : ∀ (ν : ztM n),IsStable p ν->∀ m,
    (p.manRank m (ν m)).val < s.count m->s.held (ν m) = some m
theorem rm (p : ztP n) : Valid p (initial n):=by
  constructor
  · simp [initial]
  · simp [initial]
  · simp [initial]
  · simp [initial]
  · simp [initial]
theorem qL (p : ztP n) (s : f8 n) (m w : Fin n) :
    let b:=s.chosenHolder m w (ev p s m w)
    (b = m \/ s.held w = some b) /\ p.womanRank w b ≤ p.womanRank w m /\
      ∀ a,s.held w = some a->p.womanRank w b ≤ p.womanRank w a:=by
  cases h : s.held w with
  | none => simp [chosenHolder,ev,h]
  | some a => 
    by_cases ha : p.womanRank w m < p.womanRank w a
    · simp [chosenHolder,ev,h,ha,ha.le]
    · simp [chosenHolder,ev,h,ha,le_of_not_gt ha]
theorem Valid.apply_proposal {p : ztP n} {s : f8 n}
    (hs : Valid p s) {m w : Fin n} (hm : s.Free m)
    (ol : (p.manRank m w).val = s.count m) :
    Valid p (s.applyDecision m w (ev p s m w)):=by
  let b:=s.chosenHolder m w (ev p s m w)
  let t:=s.applyDecision m w (ev p s m w)
  have rF : (b = m \/ s.held w = some b) /\
      p.womanRank w b ≤ p.womanRank w m /\
      ∀ a,s.held w = some a->p.womanRank w b ≤ p.womanRank w a:=
    qL p s m w
  have oj : t.count m = s.count m + 1:=by simp [t,applyDecision]
  have oj' {i : Fin n} (hi : i ≠ m) : t.count i = s.count i:=by
    simp [t,applyDecision,hi]
  have ni : t.held w = some b:=by simp [t,b,applyDecision]
  have ni' {v : Fin n} (hv : v ≠ w) : t.held v = s.held v:=by
    simp [t,applyDecision,hv]
  have rp {v i : Fin n} (hi : s.held v = some i) : i ≠ m:=by
    rintro rfl
    exact hm v hi
  have qt {v : Fin n} (hv : v ≠ w) (h : s.held v = some b) : False:=by
    rcases rF.1 with hbm | hbw
    · exact hm v (hbm ▸ h)
    · exact hv (hs.held_unique h hbw)
  have qG {i v : Fin n} (hv : v ≠ w)
      (hi : (p.manRank i v).val < t.count i) : (p.manRank i v).val < s.count i:=by
    by_cases him : i = m
    · subst i
      rw [oj,← ol] at hi
      have hne : (p.manRank m v).val ≠ (p.manRank m w).val:=
        fun h ↦ hv ((p.manRank m).injective (Fin.ext h))
      rw [← ol]
      omega
    · exact oj' him ▸ hi
  have qY {ν : ztM n} (hν : IsStable p ν) :
      p.manRank b w ≤ p.manRank b (ν b):=by
    by_contra! hlt
    have hlt' : (p.manRank b (ν b)).val < (p.manRank b w).val:=hlt
    rcases rF.1 with hbm | hbw
    · rw [hbm,ol] at hlt'
      exact hm (ν m) (hs.not_rejected ν hν m hlt')
    · have hp : (p.manRank b (ν b)).val < s.count b:=by
        have:=hs.held_last hbw
        omega
      have heq:=hs.held_unique (hs.not_rejected ν hν b hp) hbw
      exact (not_lt_of_ge (le_of_eq (congrArg (p.manRank b) heq.symm))) hlt
  have ot {i : Fin n} (hi : (p.manRank i w).val < t.count i) :
      p.womanRank w b ≤ p.womanRank w i:=by
    by_cases him : i = m
    · exact him ▸ rF.2.1
    · have hprop : (p.manRank i w).val < s.count i:=oj' him ▸ hi
      obtain ⟨a,ha,hpref⟩:=hs.preferred_holder hprop
      exact (rF.2.2 a ha).trans hpref
  change Valid p t
  constructor
  · intro i
    by_cases h : i = m
    · subst i
      rw [oj,← ol]
      exact Nat.succ_le_of_lt (p.manRank m w).isLt
    · exact (oj' h).trans_le (hs.count_le i)
  · intro u v i hu hv
    by_cases huw : u = w
    · subst u
      have hbi : b = i:=Option.some.inj (ni.symm.trans hu)
      subst i
      by_contra hvw
      exact qt (Ne.symm hvw) ((ni' (Ne.symm hvw)).symm.trans hv)
    · by_cases hvw : v = w
      · subst v
        have hbi : b = i:=Option.some.inj (ni.symm.trans hv)
        subst i
        exact False.elim (qt huw ((ni' huw).symm.trans hu))
      · exact hs.held_unique ((ni' huw).symm.trans hu) ((ni' hvw).symm.trans hv)
  · intro v i hvi
    by_cases hv : v = w
    · subst v
      have hbi : b = i:=Option.some.inj (ni.symm.trans hvi)
      subst i
      rcases rF.1 with hbm | hbw
      · rw [hbm,oj,ol]
      · exact (hs.held_last hbw).trans (oj' (rp hbw)).symm
    · have h:=(ni' hv).symm.trans hvi
      exact (hs.held_last h).trans (oj' (rp h)).symm
  · intro i v hi
    by_cases hv : v = w
    · subst v
      exact ⟨b,ni,ot hi⟩
    · obtain ⟨a,ha,hle⟩:=hs.preferred_holder (qG hv hi)
      exact ⟨a,(ni' hv).trans ha,hle⟩
  · intro ν hν i hi
    by_cases hw : ν i = w
    · rw [hw] at hi ⊢
      by_contra h
      have hbi : b ≠ i:=fun e ↦ h (e ▸ ni)
      have hbν : ν b ≠ w:=fun e ↦ hbi (ν.injective (e.trans hw.symm))
      have hbPref : p.manRank b w < p.manRank b (ν b):=
        lt_of_le_of_ne (qY hν) fun e ↦ hbν ((p.manRank b).injective e).symm
      have hwPref : p.womanRank w b < p.womanRank w (ν.symm w):=by
        rw [← hw,ν.symm_apply_apply,hw]
        exact lt_of_le_of_ne (ot hi) fun e ↦ hbi ((p.womanRank w).injective e)
      exact hν b w ⟨hbν,hbPref,hwPref⟩
    · exact (ni' hw).trans (hs.not_rejected ν hν i (qG hw hi))
theorem Valid.free_count_lt {p : ztP n} {s : f8 n} (hs : Valid p s)
    {m : Fin n} (hm : s.Free m) : s.count m < n:=by
  classical
  by_contra! h
  have hheld (w : Fin n) : ∃ a,s.held w = some a:=by
    obtain ⟨a,ha,_⟩:=hs.preferred_holder ((p.manRank m w).isLt.trans_le h)
    exact ⟨a,ha⟩
  let sy (w : Fin n):=Classical.choose (hheld w)
  have rz (w : Fin n) : s.held w = some (sy w):=Classical.choose_spec (hheld w)
  have hi : Function.Injective sy:=fun u v huv ↦
    hs.held_unique (rz u) (by rw [huv]; exact rz v)
  obtain ⟨w,hw⟩:=Finite.surjective_of_injective hi m
  exact hm w (hw ▸ rz w)
def Complete (s : f8 n) : Prop:=∀ m,∃ w,s.held w = some m
noncomputable def toMatching (s : f8 n) (hc : s.Complete) : ztM n:=by
  let wife (m : Fin n):=Classical.choose (hc m)
  have hw (m : Fin n) : s.held (wife m) = some m:=Classical.choose_spec (hc m)
  have hi : Function.Injective wife:=by
    intro m a h
    exact Option.some.inj ((hw m).symm.trans (h ▸ hw a))
  exact Equiv.ofBijective wife ⟨hi,Finite.surjective_of_injective hi⟩
def readyMen (s : f8 n) : Fs (Fin n):=
  Finset.univ.filter fun m ↦ (∀ w,s.held w ≠ some m) /\ s.count m < n
theorem pH {s : f8 n} {m : Fin n} :
    m ∈ s.readyMen ↔ s.Free m /\ s.count m < n:=by
  simp [readyMen,Free]
def nextProposal (rank : Fin n->Equiv.Perm (Fin n)) (s : f8 n) :
    Option (Fin n × Fin n):=
  if h : s.readyMen.Nonempty then
    let m:=s.readyMen.min' h
    let hm:=pH.mp (Finset.min'_mem _ h)
    some (m,s.proposalTarget rank m hm.2)
  else none
theorem qH {rank : Fin n->Equiv.Perm (Fin n)} {s : f8 n}
    {m w : Fin n} (h : s.nextProposal rank = some (m,w)) :
    s.Free m /\ (rank m w).val = s.count m:=by
  unfold nextProposal at h
  split at h
  · rename_i hne
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj h)
    exact ⟨(pH.mp (Finset.min'_mem _ hne)).1,by simp [proposalTarget]⟩
  · contradiction
theorem Valid.complete_of_nextProposal_none {p : ztP n} {s : f8 n}
    (hs : Valid p s) (hd : s.nextProposal p.manRank = none) : s.Complete:=by
  classical
  intro m
  by_contra! hm
  have hfree : s.Free m:=hm
  have hne : s.readyMen.Nonempty:=⟨m,pH.mpr ⟨hfree,hs.free_count_lt hfree⟩⟩
  simp [nextProposal,hne] at hd
def advance (p : ztP n) (s : f8 n) : f8 n:=
  match s.nextProposal p.manRank with
  | none => s
  | some (m,w) => s.applyDecision m w (ev p s m w)
theorem Valid.advance {p : ztP n} {s : f8 n} (hs : Valid p s) :
    Valid p (advance p s):=by
  cases h : s.nextProposal p.manRank with
  | none => simpa only [f8.advance,h] using hs
  | some a => 
    obtain ⟨m,w⟩:=a
    have hp:=qH h
    simpa only [f8.advance,h] using hs.apply_proposal hp.1 hp.2
def proposalCount (s : f8 n) : ℕ:=∑ m,s.count m
theorem ob (s : f8 n) (m w : Fin n) (accept : Bool) :
    (s.applyDecision m w accept).proposalCount = s.proposalCount + 1:=by
  let t:=s.applyDecision m w accept
  have hm : m ∈ (Finset.univ : Fs (Fin n)):=Finset.mem_univ _
  have he :
      ∑ i ∈ Finset.univ.erase m,t.count i = ∑ i ∈ Finset.univ.erase m,s.count i:=by
    apply Finset.sum_congr rfl
    intro i hi
    simp [t,applyDecision,(Finset.mem_erase.mp hi).1]
  change t.proposalCount = _
  unfold proposalCount
  rw [← Finset.sum_erase_add _ t.count hm,← Finset.sum_erase_add _ s.count hm,he]
  simp [t,applyDecision,add_assoc]
theorem iW {p : ztP n} {s : f8 n} {a : Fin n × Fin n}
    (h : s.nextProposal p.manRank = some a) :
    (advance p s).proposalCount = s.proposalCount + 1:=by
  obtain ⟨m,w⟩:=a
  rw [advance,h]
  exact ob s m w _
theorem Valid.proposalCount_le {p : ztP n} {s : f8 n} (hs : Valid p s) :
    s.proposalCount ≤ n * n:=by
  calc
    _ ≤ ∑ _ : Fin n,n:=Finset.sum_le_sum fun m _ ↦ hs.count_le m
    _ = _:=by simp
def run (p : ztP n) : ℕ->f8 n
  | 0 => initial n
  | k + 1 => advance p (run p k)
theorem ro (p : ztP n) (k : ℕ) : Valid p (run p k):=by
  induction k with
  | zero => exact rm p
  | succ k ih => exact ih.advance
theorem nO {p : ztP n} {k : ℕ}
    (h : (run p k).nextProposal p.manRank ≠ none) : k ≤ (run p k).proposalCount:=by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => 
    cases rq : (run p k).nextProposal p.manRank with
    | none => 
      have he : run p (k + 1) = run p k:=by simp only [run,advance,rq]
      exact False.elim (h (he ▸ rq))
    | some a => 
      have oE:=iW rq
      change k + 1 ≤ (advance p (run p k)).proposalCount
      rw [oE]
      exact Nat.succ_le_succ (ih (by rw [rq]; exact Option.some_ne_none _))
theorem oe (p : ztP n) :
    (run p (n * n)).nextProposal p.manRank = none:=by
  cases h : (run p (n * n)).nextProposal p.manRank with
  | none => rfl
  | some a => 
    have hl:=nO (p:=p) (k:=n * n)
      (by rw [h]; exact Option.some_ne_none _)
    have hu:=(ro p (n * n + 1)).proposalCount_le
    change (advance p (run p (n * n))).proposalCount ≤ n * n at hu
    rw [iW h] at hu
    omega
theorem qV (p : ztP n) : (run p (n * n)).Complete:=
  (ro p (n * n)).complete_of_nextProposal_none (oe p)
noncomputable def matching (p : ztP n) : ztM n:=
  (run p (n * n)).toMatching (qV p)
end f8
end CompLP
end
section
open StableMarriage
namespace CompLP
structure DAStreamState (n : ℕ) where
  da : f8 n
  observed : Fin n->List (Fin n)
namespace DAStreamState
variable {n T : ℕ}
def initial (n : ℕ) : DAStreamState n:=⟨f8.initial n,fun _ ↦ []⟩
end DAStreamState
end CompLP
end
section
open Equiv.Perm Finset
open scoped BigOperators Classical
namespace CompLP
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
end CompLP
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal Topology
namespace CompLP
variable {n : ℕ}
noncomputable def e8 (κ : ℝ) (n : ℕ) : ℕ:=
  ⌊κ * Real.sqrt (n : ℝ)⌋₊
theorem eJ {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop,2 ≤ e8 κ n /\
      (e8 κ n : ℝ) ≤ κ * Real.sqrt (n : ℝ) /\
      κ * Real.sqrt (n : ℝ) / 2 ≤ ((e8 κ n - 1 : ℕ) : ℝ):=by
  have ht : Tendsto (fun n : ℕ ↦ κ * Real.sqrt (n : ℝ)) atTop atTop:=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hκ
  filter_upwards [ht.eventually_ge_atTop 4] with n hn
  let t:=κ * Real.sqrt (n : ℝ)
  let K:=e8 κ n
  change 4 ≤ t at hn
  have hK : t < (K : ℝ) + 1:=Nat.lt_floor_add_one t
  have hK' : (K : ℝ) ≤ t:=Nat.floor_le (by positivity)
  have h₂ : 2 ≤ K:=by
    exact_mod_cast (show (2 : ℝ) ≤ K by linarith)
  refine ⟨h₂,hK',?_⟩
  rw [Nat.cast_sub (by omega : 1 ≤ K)]
  push_cast
  linarith
end CompLP
end
section
open MeasureTheory Set StableMarriage
namespace CompLP
variable {n : ℕ} {μ ρ σ : ztM n} {x y : aa n}
  {aQ : ad n->Bool}
structure SameReverseReveal (μ : ztM n) (aQ : ad n->Bool)
    (x y : aa n) : Prop where
  diagonal : (aw μ x).1 = (aw μ y).1
  observed : cS aQ (aw μ x).2 =
    cS aQ (aw μ y).2
theorem SameReverseReveal.symm (h : SameReverseReveal μ aQ x y) :
    SameReverseReveal μ aQ y x:=⟨h.diagonal.symm,h.observed.symm⟩
end CompLP
end
section
open MeasureTheory Set StableMarriage
namespace CompLP
variable {n : ℕ}
def kB (x : aa n) (A : ztM n) (m w : Fin n) : Prop:=
  x (.inl m) (A m) < x (.inl m) w /\ x (.inr w) m < x (.inr w) (A.symm w)
def pQ (x y : aa n) (m w : Fin n) : Prop:=
  x (.inl m) w = y (.inl m) w /\ x (.inr w) m = y (.inr w) m
structure FullForwardRevealAgrees (x y : aa n) (A : ztM n) : Prop where
  spouse : ∀ m,pQ x y m (A m)
  eligible_iff : ∀ m w,kB x A m w ↔ kB y A m w
  cell : ∀ m w,kB x A m w->pQ x y m w
variable {x y : aa n} {A B : ztM n}
theorem FullForwardRevealAgrees.symm (h : FullForwardRevealAgrees x y A) :
    FullForwardRevealAgrees y x A where
  spouse m:=⟨(h.spouse m).1.symm,(h.spouse m).2.symm⟩
  eligible_iff m w:=(h.eligible_iff m w).symm
  cell m w hw:=
    let hc:=h.cell m w ((h.eligible_iff m w).mpr hw)
    ⟨hc.1.symm,hc.2.symm⟩
end CompLP
end
section
open Filter MeasureTheory Set StableMarriage
namespace CompLP
variable {n : ℕ}
def fX (x : aa n) (μ ν : ztM n) : Prop:=
  aG x ν /\ μ ≠ ν /\ aJ (au x) μ ν
theorem lZ (μ ν : ztM n) :
    MeasurableSet {x : aa n | fX x μ ν}:=
  (bX ν).inter ((MeasurableSet.const _).inter
    (bB n (MeasurableSet.of_discrete :
      MeasurableSet {p : ztP n | aJ p μ ν})))
noncomputable def markedMovedChoices (μ ν σ : ztM n)
    (aQ : ad n->Bool) (K L : ℕ) (t : ℝ) (x : aa n) :
    Fs (ztM n):=by
  classical
  exact (b3 ν σ aQ K L t x).filter
    (fun τ ↦ ∀ w ∈ τ.support,ν.symm w ≠ μ.symm w)
theorem pI {μ ν σ τ : ztM n} {aQ : ad n->Bool}
    {K L : ℕ} {t : ℝ} {x : aa n} :
    τ ∈ markedMovedChoices μ ν σ aQ K L t x ↔
      τ ∈ b3 ν σ aQ K L t x /\
        ∀ w ∈ τ.support,ν.symm w ≠ μ.symm w:=by
  classical
  simp only [markedMovedChoices,Finset.mem_filter]
noncomputable def eh (b A B : ℝ) (K L : ℕ)
    (μ ν σ : ztM n) (x : aa n) : ℝ:=by
  classical
  exact if aM b A B x ν σ then
    ((markedMovedChoices μ ν σ (d6 (aw ν x).1
      (aw ν x).2) K L (d4 n (dp x ν)) x).card : ℝ)
    else 0
theorem mx (b A B : ℝ) (K L : ℕ) (μ ν σ : ztM n)
    (x : aa n) : 0 ≤ eh b A B K L μ ν σ x:=by
  classical
  unfold eh
  split <;> positivity
theorem nM (b A B : ℝ) (K L : ℕ) (μ ν σ : ztM n)
    (x : aa n) :
    eh b A B K L μ ν σ x ≤ c3 b A B K L ν σ x:=by
  classical
  by_cases h : aM b A B x ν σ
  · simp only [eh,c3,if_pos h,Nat.cast_le]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  · simp only [eh,c3,if_neg h,le_refl]
theorem nL {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [Countable β]
    [MeasurableSingletonClass β] {M : α->β} (hM : Measurable M)
    {f : β->α->γ} (hf : ∀ j,Measurable (f j)) :
    Measurable (fun x ↦ f (M x) x):=by
  intro s hs
  let E (j : β):={x : α | M x = j /\ f j x ∈ s}
  have he : (fun x ↦ f (M x) x) ⁻¹' s = ⋃ j,E j:=by
    ext x
    change f (M x) x ∈ s ↔ x ∈ ⋃ j,E j
    simp only [mem_iUnion,E,mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨M x,rfl,hx⟩,fun ⟨j,hj,hx⟩ ↦ hj.symm ▸ hx⟩
  rw [he]
  exact MeasurableSet.iUnion fun j ↦ (hM (measurableSet_singleton j)).inter (hf j hs)
theorem kY (b A B : ℝ) (K L : ℕ) (μ ν σ : ztM n) :
    Measurable (eh b A B K L μ ν σ):=by
  classical
  let M (x : aa n):=
    d6 (aw ν x).1 (aw ν x).2
  let t (x : aa n):=d4 n (dp x ν)
  let f (aQ : ad n->Bool) (x : aa n):=
    ((markedMovedChoices μ ν σ aQ K L (t x) x).card : ℝ)
  have hM : Measurable M:=(ed n).comp
    (aw ν).measurable
  have ht : Measurable t:=measurable_const.div (ks ν)
  have hf (aQ : ad n->Bool) : Measurable (f aQ):=by
    have ls (τ : ztM n) :
        MeasurableSet {x : aa n | τ ∈ markedMovedChoices μ ν σ aQ K L (t x) x}:=by
      simp only [pI,ofPred_and]
      exact (fs ν σ τ aQ K L ht).inter
        (MeasurableSet.const _)
    simpa only [Function.comp_def,ENNReal.toReal_natCast] using
      ENNReal.measurable_toReal.comp (jv _ ls)
  exact (nL hM hf).ite
    (fV b A B ν σ) measurable_const
end CompLP
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace CompLP
structure a0 where
  lowerLength : ℝ
  upperLength : ℝ
  geometryBudget : ℝ
  supportCap : ℕ
  shortCutoff : ℕ
abbrev cj (n : ℕ):=ztM n × ztM n
theorem nQ {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {f : Ω->ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ᵐ x ∂ν,|f x| ≤ C) : Integrable f ν:=
  (integrable_const C).mono' hf.aestronglyMeasurable <|
    hC.mono fun x hx ↦ by simpa only [Real.norm_eq_abs] using hx
theorem mz {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {f g : Ω->ℝ} (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : 0 ≤ C) (hf' : ∀ᵐ x ∂ν,|f x| ≤ C) (hg' : ∀ᵐ x ∂ν,|g x| ≤ D) :
    Integrable (f * g) ν:=by
  apply nQ (hf.mul hg) (C:=C * D)
  filter_upwards [hf',hg'] with x hx hy
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) hC
namespace a0
variable {n : ℕ}
noncomputable def localCount (q : a0) (i : cj n) :
    aa n->ℝ:=
  c3 q.lowerLength q.upperLength q.geometryBudget
    q.supportCap q.shortCutoff i.1 i.2
noncomputable def onStableMark (i : cj n) (f : aa n->ℝ) :
    aa n->ℝ:=
  {x | aG x i.1}.indicator f
noncomputable def count (q : a0) (i : cj n) :
    aa n->ℝ:=
  onStableMark i (q.localCount i)
theorem measurable_localCount (q : a0) (i : cj n) :
    Measurable (q.localCount i):=
  kh _ _ _ _ _ _ _
theorem py (i : cj n) {f : aa n->ℝ} (hf : Measurable f) :
    Measurable (onStableMark i f):=hf.indicator (bX i.1)
theorem measurable_count (q : a0) (i : cj n) : Measurable (q.count i):=
  py i (q.measurable_localCount i)
theorem localCount_mem_Icc (q : a0) (i : cj n) (x : aa n) :
    q.localCount i x ∈ Icc (0 : ℝ) (n.factorial : ℝ):=
  ⟨lp _ _ _ _ _ _ _ _,
    jy _ _ _ _ _ _ _ _⟩
theorem count_mem_Icc (q : a0) (i : cj n) (x : aa n) :
    q.count i x ∈ Icc (0 : ℝ) (n.factorial : ℝ):=by
  by_cases h : x ∈ {y | aG y i.1}
  · simpa only [count,onStableMark,indicator_of_mem h] using q.localCount_mem_Icc i x
  · simp [count,onStableMark,h]
noncomputable def localLaterResidual (q : a0) (i j : cj n)
    (x : aa n) : ℝ:=by
  classical
  exact if fX x i.1 j.1 then q.localCount j x -
    eh q.lowerLength q.upperLength q.geometryBudget q.supportCap
      q.shortCutoff i.1 j.1 j.2 x else 0
theorem localLaterResidual_mem_Icc (q : a0) (i j : cj n)
    (x : aa n) : q.localLaterResidual i j x ∈ Icc (0 : ℝ) (n.factorial : ℝ):=by
  classical
  unfold localLaterResidual
  split
  · exact ⟨sub_nonneg.mpr (nM _ _ _ _ _ _ _ _ _),
      (sub_le_self _ (mx _ _ _ _ _ _ _ _ _)).trans
        (q.localCount_mem_Icc j x).2⟩
  · simp
theorem measurable_localLaterResidual (q : a0) (i j : cj n) :
    Measurable (q.localLaterResidual i j):=
  ((q.measurable_localCount j).sub (kY _ _ _ _ _ _ _ _)).ite
    (lZ i.1 j.1) measurable_const
noncomputable def comparableResidualTerm (q : a0) (i j : cj n)
    (x : aa n) : ℝ:=
  q.count i x * q.localLaterResidual i j x
theorem integrable_comparableResidualTerm (q : a0) (i j : cj n) :
    Integrable (q.comparableResidualTerm i j) (aE n):=
  mz (q.measurable_count i) (q.measurable_localLaterResidual i j)
    (by positivity) (Eventually.of_forall fun x ↦
      (abs_of_nonneg (q.count_mem_Icc i x).1).symm ▸ (q.count_mem_Icc i x).2)
    (Eventually.of_forall fun x ↦
      (abs_of_nonneg (q.localLaterResidual_mem_Icc i j x).1).symm ▸
        (q.localLaterResidual_mem_Icc i j x).2)
end a0
end CompLP
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators
namespace CompLP
variable {n : ℕ}
def dV (p : ztP n) (μ ν : ztM n) : Prop:=
  ¬ aJ p μ ν /\ ¬ aJ p ν μ
theorem eD (μ ν : ztM n) :
    MeasurableSet {x : aa n | dV (au x) μ ν}:=
  bB n (MeasurableSet.of_discrete :
    MeasurableSet {p : ztP n | dV p μ ν})
namespace a0
noncomputable def comparableResidualMass (q : a0) (x : aa n) : ℝ:=
  ∑ i : cj n,∑ j : cj n,q.comparableResidualTerm i j x
end a0
end CompLP
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators
namespace CompLP
namespace a0
variable {n : ℕ}
noncomputable def residualChoiceFlag (x : aa n) (μ _ : ztM n) :
    ad n->Bool:=
  d6 (aw μ x).1 (aw μ x).2
noncomputable def g0 (x : aa n) (μ _ : ztM n) : ℝ:=
  d4 n (dp x μ)
noncomputable def choices (q : a0) (x : aa n)
    (i : cj n) : Fs (ztM n):=
  b3 i.1 i.2 (residualChoiceFlag x i.1 i.2)
    q.supportCap q.shortCutoff (g0 x i.1 i.2) x
noncomputable def eligibleChoices (q : a0) (x : aa n)
    (i : cj n) : Fs (ztM n):=by
  classical
  exact if aG x i.1 /\
    aM q.lowerLength q.upperLength q.geometryBudget x i.1 i.2
    then q.choices x i else ∅
noncomputable def residualLaterChoices (q : a0) (x : aa n)
    (i j : cj n) : Fs (ztM n):=by
  classical
  exact if fX x i.1 j.1 /\
    aM q.lowerLength q.upperLength q.geometryBudget x j.1 j.2 then
    (q.choices x j).filter (fun τ ↦ ¬ ∀ w ∈ τ.support,j.1.symm w ≠ i.1.symm w)
    else ∅
theorem count_eq_card_eligibleChoices (q : a0) (x : aa n)
    (i : cj n) : q.count i x = (q.eligibleChoices x i).card:=by
  classical
  by_cases hs : aG x i.1 <;>
    by_cases he : aM q.lowerLength q.upperLength q.geometryBudget x i.1 i.2 <;>
    simp [count,onStableMark,localCount,c3,
      eligibleChoices,choices,residualChoiceFlag,g0,hs,he]
theorem localLaterResidual_eq_card (q : a0) (x : aa n)
    (i j : cj n) : q.localLaterResidual i j x = (q.residualLaterChoices x i j).card:=by
  classical
  by_cases ho : fX x i.1 j.1
  · by_cases he : aM q.lowerLength q.upperLength q.geometryBudget x j.1 j.2
    · let p (τ : ztM n):=∀ w ∈ τ.support,j.1.symm w ≠ i.1.symm w
      have h:=Finset.card_filter_add_card_filter_not (s:=q.choices x j) p
      have hc : (((q.choices x j).filter p).card : ℝ) +
          (((q.choices x j).filter (fun τ ↦ ¬ p τ)).card : ℝ) =
          ((q.choices x j).card : ℝ):=by exact_mod_cast h
      rw [localLaterResidual,if_pos ho,localCount,c3,if_pos he,
        eh,if_pos he,residualLaterChoices,if_pos ⟨ho,he⟩]
      change ((q.choices x j).card : ℝ) - (((q.choices x j).filter p).card : ℝ) =
        (((q.choices x j).filter (fun τ ↦ ¬ p τ)).card : ℝ)
      linarith only [hc]
    · simp [localLaterResidual,localCount,c3,
        eh,residualLaterChoices,ho,he]
  · simp [localLaterResidual,residualLaterChoices,ho]
noncomputable def residualChoicePairs (q : a0) (x : aa n) :
    Fs (Σ _ : cj n × cj n,ztM n × ztM n):=
  Finset.univ.sigma fun ij ↦ (q.eligibleChoices x ij.1).product
    (q.residualLaterChoices x ij.1 ij.2)
theorem comparableResidualMass_eq_card (q : a0) (x : aa n) :
    q.comparableResidualMass x = (q.residualChoicePairs x).card:=by
  rw [residualChoicePairs,Finset.card_sigma,Nat.cast_sum,Fintype.sum_prod_type]
  unfold comparableResidualMass
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change q.comparableResidualTerm i j x =
    (((q.eligibleChoices x i).product (q.residualLaterChoices x i j)).card : ℝ)
  rw [Finset.product_eq_sprod,Finset.card_product,Nat.cast_mul,comparableResidualTerm,
    q.count_eq_card_eligibleChoices,q.localLaterResidual_eq_card]
theorem lS {q : a0} {x : aa n}
    {i : cj n} {a : ztM n} (h : a ∈ q.eligibleChoices x i) :
    aG x i.1 /\
      aM q.lowerLength q.upperLength q.geometryBudget x i.1 i.2 /\
      a ∈ q.choices x i:=by
  classical
  unfold eligibleChoices at h
  split at h
  · rename_i hi
    exact ⟨hi.1,hi.2,h⟩
  · exact (Finset.notMem_empty _ h).elim
theorem jE {q : a0} {x : aa n}
    {i j : cj n} {a : ztM n} (h : a ∈ q.residualLaterChoices x i j) :
    fX x i.1 j.1 /\
      aM q.lowerLength q.upperLength q.geometryBudget x j.1 j.2 /\
      a ∈ q.choices x j /\ ∃ w ∈ a.support,i.1.symm w = j.1.symm w:=by
  classical
  unfold residualLaterChoices at h
  split at h
  · rename_i hj
    obtain ⟨ha,pj⟩:=Finset.mem_filter.mp h
    push Not at pj
    obtain ⟨w,hw,heq⟩:=pj
    exact ⟨hj.1,hj.2,ha,w,hw,heq.symm⟩
  · exact (Finset.notMem_empty _ h).elim
theorem residualChoicePair_eligible (q : a0) {x : aa n}
    (a : ↥(q.residualChoicePairs x)) :
    aM q.lowerLength q.upperLength q.geometryBudget x a.val.1.1.1 a.val.1.1.2 /\
      aM q.lowerLength q.upperLength q.geometryBudget x
        a.val.1.2.1 a.val.1.2.2:=by
  have h:=Finset.mem_product.mp (Finset.mem_sigma.mp a.property).2
  exact ⟨(lS h.1).2.1,(jE h.2).2.1⟩
noncomputable def residualMarkedPairOfChoice (q : a0) {x : aa n}
    (hties : ∀ row,Function.Injective (x row))
    (lt : ∀ i : cj n,
      aM q.lowerLength q.upperLength q.geometryBudget x i.1 i.2->
        q.supportCap < i.2.support.card)
    (me : ∀ i : cj n,0 ≤ g0 x i.1 i.2)
    (a : ↥(q.residualChoicePairs x)) :
    c5 x q.supportCap q.shortCutoff (residualChoiceFlag x) (g0 x):=
  let h:=Finset.mem_product.mp (Finset.mem_sigma.mp a.property).2
  let he:=lS h.1
  let hl:=jE h.2
  ⟨⟨a.val.1.1.1,a.val.1.1.2,a.val.2.1,(bQ hties _).mpr he.1,
      he.2.1.isSoleForwardExposed hties,lt _ he.2.1,me _,he.2.2⟩,
    ⟨a.val.1.2.1,a.val.1.2.2,a.val.2.2,(bQ hties _).mpr hl.1.1,
      hl.2.1.isSoleForwardExposed hties,lt _ hl.2.1,me _,hl.2.2.1⟩,
    hl.1.2.2,hl.1.2.1,hl.2.2.2⟩
theorem residualMarkedPairOfChoice_eligible (q : a0) {x : aa n}
    (hties : ∀ row,Function.Injective (x row)) (lt) (me)
    (a : ↥(q.residualChoicePairs x)) :
    let R:=q.residualMarkedPairOfChoice hties lt me a
    aM q.lowerLength q.upperLength q.geometryBudget
        x R.early.anchor R.early.cycle /\
      aM q.lowerLength q.upperLength q.geometryBudget
        x R.late.anchor R.late.cycle:=
  q.residualChoicePair_eligible a
theorem residualMarkedPairOfChoice_injective (q : a0) {x : aa n}
    (hties : ∀ row,Function.Injective (x row)) (lt) (me) :
    Function.Injective (q.residualMarkedPairOfChoice hties lt me):=by
  intro a b hab
  apply Subtype.ext
  exact congrArg (fun R ↦ (⟨((R.early.anchor,R.early.cycle),(R.late.anchor,R.late.cycle)),
    (R.early.reverse,R.late.reverse)⟩ :
      Σ _ : cj n × cj n,ztM n × ztM n)) hab
theorem comparableResidualMass_le_twice_restrict (q : a0)
    {x : aa n} {μ₀ : ztM n} (hopt : am (au x) μ₀)
    (hties : ∀ row,Function.Injective (x row)) (lt) (me)
    {Q : bH (au x) μ₀->Prop}
    (hQ : ∀ a : ↥(q.residualChoicePairs x),
      Q ((q.residualMarkedPairOfChoice hties lt me a).toResidualPivotPair hopt).toggleImage) :
    q.comparableResidualMass x ≤ 2 * (Nat.card {MN // Q MN} : ℝ):=by
  let f (a : ↥(q.residualChoicePairs x)):=
    (q.residualMarkedPairOfChoice hties lt me a).toResidualPivotPair hopt
  let P (R : a2 hopt q.supportCap):=∃ a,f a = R
  let e (a : ↥(q.residualChoicePairs x)) : {R // P R}:=⟨f a,⟨a,rfl⟩⟩
  have qz : Function.Injective f:=
    (c5.toResidualPivotPair_injective hopt).comp
      (q.residualMarkedPairOfChoice_injective hties lt me)
  have nb:=Nat.card_le_card_of_injective e
    (fun _ _ h ↦ qz (congrArg Subtype.val h))
  have ht : Nat.card {R // P R} ≤ 2 * Nat.card {MN // Q MN}:=by
    apply a2.card_le_twice_incomparable_restrict
    rintro _ ⟨a,rfl⟩
    exact hQ a
  rw [q.comparableResidualMass_eq_card]
  rw [Nat.card_eq_finsetCard] at nb
  exact_mod_cast nb.trans ht
end a0
end CompLP
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators
namespace CompLP
variable {n : ℕ}
def av (Q : aa n->ztM n->ztM n->Prop)
    (μ ν : ztM n) : Set (aa n):=
  {x | aG x μ /\ aG x ν /\
    dV (au x) μ ν /\ Q x μ ν}
theorem bL
    {Q : aa n->ztM n->ztM n->Prop}
    (hQ : ∀ μ ν,MeasurableSet {x | Q x μ ν}) (μ ν : ztM n) :
    MeasurableSet (av Q μ ν):=
  (bX μ).inter ((bX ν).inter
    ((eD μ ν).inter (hQ μ ν)))
noncomputable def incomparableScorePairs
    (Q : aa n->ztM n->ztM n->Prop)
    (x : aa n) : Fs (ztM n × ztM n):=by
  classical
  exact Finset.univ.filter (fun mn ↦ x ∈ av Q mn.1 mn.2)
noncomputable def fy
    (Q : aa n->ztM n->ztM n->Prop) (x : aa n) : ℝ:=
  (incomparableScorePairs Q x).card
theorem gC
    (Q : aa n->ztM n->ztM n->Prop) (x : aa n) :
    fy Q x =
      ∑ mn : ztM n × ztM n,
        (av Q mn.1 mn.2).indicator (fun _ ↦ (1 : ℝ)) x:=by
  classical
  simp only [fy,incomparableScorePairs,indicator_apply]
  rw [← Finset.sum_filter]
  simp
theorem kK
    {Q : aa n->ztM n->ztM n->Prop}
    (hQ : ∀ μ ν,MeasurableSet {x | Q x μ ν}) :
    Integrable (fy Q) (aE n):=by
  have h (mn : ztM n × ztM n) :
      Integrable ((av Q mn.1 mn.2).indicator (fun _ ↦ (1 : ℝ)))
        (aE n):=
    (integrable_const _).indicator (bL hQ mn.1 mn.2)
  exact (integrable_finsetSum _ fun mn _ ↦ h mn).congr
    (Eventually.of_forall fun x ↦ (gC Q x).symm)
theorem lr
    {Q : aa n->ztM n->ztM n->Prop}
    (hQ : ∀ μ ν,MeasurableSet {x | Q x μ ν}) :
    (∫ x,fy Q x ∂aE n) =
      ∑ μ : ztM n,∑ ν : ztM n,
        (aE n).real (av Q μ ν):=by
  simp_rw [gC]
  rw [integral_finsetSum _ (fun mn _ ↦ (integrable_const _).indicator
    (bL hQ mn.1 mn.2)),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [integral_indicator_const _ (bL hQ μ ν),smul_eq_mul,
    mul_one]
theorem hO
    {Q : aa n->ztM n->ztM n->Prop} {x : aa n}
    (hties : ∀ row,Function.Injective (x row)) {μ₀ : ztM n}
    (hopt : am (au x) μ₀) :
    Nat.card {MN : bH (au x) μ₀ //
        Q x MN.val.1.val MN.val.2.val} ≤ (incomparableScorePairs Q x).card:=by
  classical
  let f (z : {MN : bH (au x) μ₀ //
      Q x MN.val.1.val MN.val.2.val}) : ↥(incomparableScorePairs Q x):=by
    let a:=z.val.val.1
    let b:=z.val.val.2
    refine ⟨(a.val,b.val),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    exact ⟨(bQ hties _).mp a.property,
      (bQ hties _).mp b.property,
      ⟨fun h ↦ z.val.property.1 ((ay hopt a.property b.property).mpr h),
        fun h ↦ z.val.property.2 ((ay hopt b.property a.property).mpr h)⟩,
      z.property⟩
  have h : Function.Injective f:=by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    have hp:=congrArg Subtype.val hab
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp))
  simpa only [Nat.card_eq_finsetCard] using Nat.card_le_card_of_injective f h
namespace a0
theorem oa {x : aa n}
    (hx : ∀ r i,0 ≤ x r i) (i : cj n) :
    0 ≤ g0 x i.1 i.2:=by
  unfold g0 d4
  exact div_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))
    (Finset.sum_nonneg fun m _ ↦ hx (.inl m) (i.1 m))
theorem comparableResidualMass_le_twice_scorePairCount (q : a0)
    {Q : aa n->ztM n->ztM n->Prop} {x : aa n}
    (hties : ∀ row,Function.Injective (x row)) (lt) (me)
    (hQ : ∀ μ₀ (hopt : am (au x) μ₀) (a : ↥(q.residualChoicePairs x)),
      Q x ((q.residualMarkedPairOfChoice hties lt me a).toResidualPivotPair hopt).toggleImage.val.1.val
        ((q.residualMarkedPairOfChoice hties lt me a).toResidualPivotPair hopt).toggleImage.val.2.val) :
    q.comparableResidualMass x ≤ 2 * fy Q x:=by
  classical
  by_cases h : Nonempty ↥(q.residualChoicePairs x)
  · let a:=Classical.choice h
    let R:=q.residualMarkedPairOfChoice hties lt me a
    obtain ⟨μ₀,hopt⟩:=lK ⟨R.early.anchor,R.early.stable⟩
    have hc:=q.comparableResidualMass_le_twice_restrict hopt hties lt me
      (Q:=fun MN ↦ Q x MN.val.1.val MN.val.2.val) (hQ μ₀ hopt)
    exact hc.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hO (Q:=Q) hties hopt))
      (by norm_num))
  · have hz : (q.residualChoicePairs x).card = 0:=by
      rw [Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      exact fun _ hm ↦ h ⟨⟨_,hm⟩⟩
    rw [q.comparableResidualMass_eq_card,hz,Nat.cast_zero]
    exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
theorem integral_comparableResidualMass_le_twice_sum (q : a0)
    {Q : aa n->ztM n->ztM n->Prop}
    (hQ : ∀ μ ν,MeasurableSet {x | Q x μ ν})
    (h : q.comparableResidualMass ≤ᵐ[aE n]
      fun x ↦ 2 * fy Q x) :
    (∫ x,q.comparableResidualMass x ∂aE n) ≤
      2 * ∑ μ : ztM n,∑ ν : ztM n,
        (aE n).real (av Q μ ν):=by
  have hR : Integrable (q.comparableResidualMass (n:=n)) (aE n):=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      q.integrable_comparableResidualTerm i j
  have hi:=integral_mono_ae hR ((kK hQ).const_mul 2) h
  rw [integral_const_mul,lr hQ] at hi
  exact hi
end a0
end CompLP
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace CompLP
end CompLP
end
section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace CompLP
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
section RowLaws
variable [MeasurableSpace (Option ι)]
variable [MeasurableSingletonClass (Option ι)]
end RowLaws
section ReferenceWeights
end ReferenceWeights
section NearRankOne
variable [MeasurableSpace (Option ι)] [MeasurableSingletonClass (Option ι)]
end NearRankOne
end CompLP
end
section
open Finset
namespace CompLP
end CompLP
end
section
open Set StableMarriage
open scoped BigOperators
namespace CompLP
noncomputable def dT (n : ℕ) : ℝ:=
  16 * Real.log n / (n : ℝ) ^ (1 / 10 : ℝ)
noncomputable def d1 (n : ℕ) : ℝ:=
  2060 * Real.log n / n
noncomputable def f6 (n L : ℕ) : ℝ:=
  ((L.choose 2 : ℝ) + L * (2 * n / (Real.log n) ^ 3)) * d1 n
structure a8 (n L : ℕ) : Prop where
  cutoff_two : 2 ≤ L
  log_cutoff : 100 ≤ Real.log (L : ℝ)
  arc : ∀ Y : ℝ,(n : ℝ) ^ (1 / 10 : ℝ) ≤ Y->
    (L : ℝ) * (dT n + 1 / Y) ≤ 1 / 100
  label : f6 n L ≤ 1 / 100
theorem a8.self_ {n L : ℕ} (h : a8 n L) : a8 n L:=h
end CompLP
end
section
open Filter
open scoped Topology BigOperators
namespace CompLP
noncomputable def b2 (n : ℕ) : ℕ:=⌊Real.log (n : ℝ)⌋₊
theorem cB (n : ℕ) :
    (b2 n : ℝ) ≤ Real.log (n : ℝ):=
  Nat.floor_le (Real.log_natCast_nonneg n)
theorem dK : Tendsto b2 atTop atTop:=
  tendsto_nat_floor_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
theorem dd :
    Tendsto (fun n : ℕ ↦ Real.log (b2 n : ℝ)) atTop atTop:=
  Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp dK)
theorem km :
    Tendsto (fun n : ℕ ↦ (Real.log (b2 n : ℝ))⁻¹) atTop (𝓝 0):=
  tendsto_inv_atTop_zero.comp dd
theorem dk (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ k / (n : ℝ) ^ s) atTop (𝓝 0):=by
  have h:=((isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa only [Function.comp_def,Real.rpow_natCast] using h
theorem gX {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop,b2 n ≤ e8 κ n:=by
  have h:=dk 1 (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [(tendsto_order.mp h).2 (κ / 2) (by positivity),
    eJ hκ,eventually_gt_atTop (0 : ℕ)]
    with n hn hK hn0
  have hs : 0 < (n : ℝ) ^ (1 / 2 : ℝ):=Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn0) _
  have nj : Real.log (n : ℝ) ≤ κ * Real.sqrt (n : ℝ) / 2:=by
    rw [pow_one] at hn
    have hh:=(div_le_iff₀ hs).1 hn.le
    rw [Real.sqrt_eq_rpow]
    linarith only [hh]
  have hKm : ((e8 κ n - 1 : ℕ) : ℝ) ≤
      e8 κ n:=Nat.cast_le.mpr (Nat.sub_le _ _)
  exact_mod_cast (cB n).trans (nj.trans (hK.2.2.trans hKm))
class LPHypD : Prop where
  bound : ∀ᶠ n : ℕ in atTop,a8 n (b2 n)
theorem eventually_logarithmic_cycle_budget [h : LPHypD] :
    ∀ᶠ n : ℕ in atTop,a8 n (b2 n):=
  h.bound
end CompLP
end
section
open Filter
open scoped Topology
namespace CompLP
noncomputable def h4 (C : ℝ) (n L : ℕ) : ℝ:=
  2 * (C * (1 + Real.log n)) *
    (2 * (n : ℝ) ^ 2 * (2 + 4 * Real.log (Real.log n)) +
      (1600 / Real.log (L : ℝ)) * ((n : ℝ) ^ 2 * (1 + Real.log n)))
theorem pu {C : ℝ} (hC : 0 ≤ C) {n L : ℕ}
    (ht : 1 ≤ Real.log (n : ℝ)) (hL : 0 < Real.log (L : ℝ)) :
    h4 C n L ≤
      C * (16 / Real.log n + 32 * (Real.log (Real.log n) / Real.log n) +
        12800 / Real.log (L : ℝ)) * ((n : ℝ) * Real.log n) ^ 2:=by
  let t:=Real.log (n : ℝ)
  let u:=Real.log (L : ℝ)
  have ht0 : 0 < t:=zero_lt_one.trans_le ht
  have hu : 0 < u:=hL
  have kL : 0 ≤ Real.log t:=Real.log_nonneg ht
  have htwo : 1 + t ≤ 2 * t:=by change 1 ≤ t at ht; linarith only [ht]
  calc
    _ ≤ 2 * (C * (2 * t)) * (2 * (n : ℝ) ^ 2 * (2 + 4 * Real.log t) +
          (1600 / u) * ((n : ℝ) ^ 2 * (2 * t))):=by
      unfold h4
      change 2 * (C * (1 + t)) * (2 * (n : ℝ) ^ 2 * (2 + 4 * Real.log t) +
        (1600 / u) * ((n : ℝ) ^ 2 * (1 + t))) ≤ _
      gcongr
    _ = _:=by
      dsimp only [t,u] at *
      field_simp
      ring
theorem jd : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop:=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
theorem lL {C e : ℝ} (hC : 0 ≤ C) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop,h4 C n (b2 n) ≤
      e * ((n : ℝ) * Real.log n) ^ 2:=by
  have h1:=(tendsto_inv_atTop_zero.comp jd).const_mul 16
  have h2:=(Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    jd).const_mul 32
  have h3:=km.const_mul 12800
  have hlim : Tendsto (fun n : ℕ ↦ C * (16 / Real.log n +
      32 * (Real.log (Real.log n) / Real.log n) +
      12800 / Real.log (b2 n : ℝ))) atTop (𝓝 0):=by
    simpa only [mul_zero,add_zero,Function.comp_def,id_eq,div_eq_mul_inv] using
      ((h1.add h2).add h3).const_mul C
  filter_upwards [(tendsto_order.mp hlim).2 e he,jd.eventually_ge_atTop 1,
    dd.eventually_gt_atTop 0] with n h ht hL
  exact (pu hC ht hL).trans (mul_le_mul_of_nonneg_right h.le (sq_nonneg _))
end CompLP
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace CompLP
variable {n : ℕ}
end CompLP
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace CompLP
section FiniteOutcomes
variable {n : ℕ} {μ ν : ztM n} [MeasurableSpace (Option (Fin n))]
variable [MeasurableSingletonClass (Option (Fin n))]
end FiniteOutcomes
end CompLP
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators
namespace CompLP
namespace a0
variable {n : ℕ}
theorem ae_comparableResidualMass_le_scoreGeometry (q : a0)
    {κ : ℝ} (hn : 0 < n) (hκ : κ < q.lowerLength)
    (qS : (q.supportCap : ℝ) ≤ κ * Real.sqrt (n : ℝ))
    (hL : q.shortCutoff ≤ q.supportCap)
    (hK : (q.supportCap : ℝ) * (2048 * Real.log n / n) ≤ 1) :
    q.comparableResidualMass ≤ᵐ[aE n] fun x ↦
      2 * fy
        (b1 q.lowerLength q.supportCap q.shortCutoff) x:=by
  filter_upwards [dX n,qD n] with x ht hx
  let lt (i : cj n) (h : aM q.lowerLength q.upperLength
      q.geometryBudget x i.1 i.2) : q.supportCap < i.2.support.card:=
    h.supportCap_lt hn hκ qS
  let me (i : cj n) : 0 ≤ g0 x i.1 i.2:=
    oa (fun r i ↦ (hx r i).1.le) i
  apply q.comparableResidualMass_le_twice_scorePairCount ht lt me
  intro μ₀ hopt a
  have ha:=q.residualMarkedPairOfChoice_eligible ht lt me a
  exact (q.residualMarkedPairOfChoice ht lt me a).toggleImage_geometry
    hopt ht hn hL hK (fun _ _ ↦ rfl) ha.1 ha.2
theorem integral_comparableResidualMass_le_geometry (q : a0)
    {κ : ℝ} (hn : 0 < n) (hκ : κ < q.lowerLength)
    (qS : (q.supportCap : ℝ) ≤ κ * Real.sqrt (n : ℝ))
    (hL : q.shortCutoff ≤ q.supportCap)
    (hK : (q.supportCap : ℝ) * (2048 * Real.log n / n) ≤ 1) :
    (∫ x,q.comparableResidualMass x ∂aE n) ≤
      2 * ∑ μ : ztM n,∑ ν : ztM n,(aE n).real
        (av
          (b1 q.lowerLength q.supportCap q.shortCutoff) μ ν):=
  q.integral_comparableResidualMass_le_twice_sum
    (dS q.lowerLength q.supportCap q.shortCutoff)
    (q.ae_comparableResidualMass_le_scoreGeometry hn hκ qS hL hK)
end a0
variable {n : ℕ}
end CompLP
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace CompLP
variable {n : ℕ} {μ ν : ztM n}
end CompLP
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace CompLP
end CompLP
end
section
open MeasureTheory Set
open scoped ENNReal
namespace CompLP
end CompLP
end
section
open Equiv Equiv.Perm Finset StableMarriage
open scoped BigOperators ENNReal
namespace CompLP
variable {n : ℕ}
namespace a5
variable {μ ν : ztM n} {U V : Fs (Fin n)}
end a5
end CompLP
end
section
open MeasureTheory Set StableMarriage
open scoped ENNReal
namespace CompLP
end CompLP
end
section
open Filter MeasureTheory Set StableMarriage
open scoped ENNReal
namespace CompLP
variable {n : ℕ} {μ ν : ztM n}
end CompLP
end
section
open Filter Finset MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace CompLP
variable {n : ℕ}
end CompLP
end
section
open Filter MeasureTheory Set StableMarriage
open scoped ENNReal
namespace CompLP
variable {n : ℕ}
end CompLP
end
section
open Filter MeasureTheory Set StableMarriage Asymptotics
open scoped BigOperators
namespace CompLP
variable {n : ℕ}
class LPHypC : Prop where
  bound : ∀ {n L : ℕ} (hn : 0 < n)
    (hbudget : a8 n L) (hLt : (L : ℝ) ≤ Real.log n) (b : ℝ) (K : ℕ),
    (∑ μ : ztM n,∑ ν : ztM n,(aE n).real
      (av (b1 b K L) μ ν)) ≤
      (Real.exp 72 * (1 + Real.log n)) *
        (2 * (n : ℝ) ^ 2 * (2 + 4 * Real.log (Real.log n)) +
          (1600 / Real.log (L : ℝ)) * ((n : ℝ) ^ 2 * (1 + Real.log n)))
theorem g4 [h : LPHypC] {n L : ℕ} (hn : 0 < n)
    (hbudget : a8 n L) (hLt : (L : ℝ) ≤ Real.log n) (b : ℝ) (K : ℕ) :
    (∑ μ : ztM n,∑ ν : ztM n,(aE n).real
      (av (b1 b K L) μ ν)) ≤
      (Real.exp 72 * (1 + Real.log n)) *
        (2 * (n : ℝ) ^ 2 * (2 + 4 * Real.log (Real.log n)) +
          (1600 / Real.log (L : ℝ)) * ((n : ℝ) ^ 2 * (1 + Real.log n))):=
  h.bound hn hbudget hLt b K
theorem a0.integral_comparableResidualMass_le_envelope [LPHypC]
    (q : a0) {n : ℕ} {κ : ℝ} (hn : 0 < n)
    (hκb : κ < q.lowerLength) (qS : (q.supportCap : ℝ) ≤ κ * Real.sqrt (n : ℝ))
    (hLK : q.shortCutoff ≤ q.supportCap)
    (rd : (q.supportCap : ℝ) * (2048 * Real.log n / n) ≤ 1)
    (hbudget : a8 n q.shortCutoff)
    (hLt : (q.shortCutoff : ℝ) ≤ Real.log n) :
    (∫ x,q.comparableResidualMass x ∂aE n) ≤
      h4 (Real.exp 72) n q.shortCutoff:=by
  have h:=q.integral_comparableResidualMass_le_geometry hn hκb qS hLK rd
  exact h.trans ((mul_le_mul_of_nonneg_left
    (g4 hn hbudget hLt q.lowerLength q.supportCap)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by unfold h4; ring))
theorem nB (q : a0)
    {n : ℕ} (x : aa n) : 0 ≤ q.comparableResidualMass x:=by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (q.count_mem_Icc i x).1 (q.localLaterResidual_mem_Icc i j x).1
end CompLP
end
noncomputable section
open MeasureTheory Filter CompLP Asymptotics
open scoped Topology CompLP
def sp (b A B κ : ℝ) (n : ℕ) : a0:=
  ⟨b,A,B,e8 κ n,b2 n⟩
def sb (b A B κ : ℝ) : Prop:=
  0 < b /\ b ≤ 1 /\ 1 ≤ A /\ 0 < B /\ 0 < κ /\ κ < b /\
    24*κ^2/2 + (B+1)*κ ≤ 1/4 /\
    Real.exp (κ*(2*(1+B))) * (2*κ*(B/(1/128))) ≤ 3/32
theorem qr [LPHypC] [LPHypD] : ∀ b A B κ : ℝ,sb b A B κ->
  (fun n : ℕ=>∫ x,(sp b A B κ n).comparableResidualMass x ∂aE n) =o[atTop]
    (fun n : ℕ=>((n:ℝ)*Real.log n)^2):=by
  intro b A B κ hq
  obtain ⟨hb,-,-,-,hκ,hκb,-,-⟩:=hq
  apply isLittleO_iff.mpr
  intro e he
  filter_upwards [eventually_logarithmic_cycle_budget,
    gX hκ,
    eJ hκ,
    jn κ,
    eventually_gt_atTop (0 : ℕ),
    lL (Real.exp_pos 72).le he] with n hbudget hL hK rd hn hsmall
  let q : a0:=sp b A B κ n
  have hp:=q.integral_comparableResidualMass_le_envelope hn hκb hK.2.1 hL
      (rd _ hK.2.1) hbudget (cB n)
  have hnon : 0 ≤ ∫ x,q.comparableResidualMass x ∂aE n:=
    integral_nonneg fun x=>nB q x
  change ‖∫ x,q.comparableResidualMass x ∂aE n‖ ≤ e * ‖((n:ℝ)*Real.log n)^2‖
  simpa only [Real.norm_eq_abs,abs_of_nonneg hnon,
    abs_of_nonneg (sq_nonneg ((n:ℝ)*Real.log n))] using hp.trans hsmall
end
noncomputable section
namespace OMA.R_LennonPittel_lennon_pittel_conjecture_R3_H2_R1_H2_R1_H3_R1
open MeasureTheory Filter CompLP Asymptotics StableMarriage
open scoped Topology ENNReal CompLP
def H1 : Prop:=∀ {n L : ℕ} (hn : 0 < n)
    (hbudget : a8 n L) (hLt : (L : ℝ) ≤ Real.log n) (b : ℝ) (K : ℕ),
    (∑ μ : ztM n,∑ ν : ztM n,(aE n).real
      (av (b1 b K L) μ ν)) ≤
      (Real.exp 72 * (1 + Real.log n)) *
        (2 * (n : ℝ) ^ 2 * (2 + 4 * Real.log (Real.log n)) +
          (1600 / Real.log (L : ℝ)) * ((n : ℝ) ^ 2 * (1 + Real.log n)))
def H2 : Prop:=∀ᶠ n : ℕ in atTop,a8 n (b2 n)
theorem main : H1->H2->OMA.R_LennonPittel_lennon_pittel_conjecture_R3_H2_R1_H2_R1.H3:=by
  intro h1 h2
  haveI : LPHypC:=⟨h1⟩
  haveI : LPHypD:=⟨h2⟩
  exact qr
end OMA.R_LennonPittel_lennon_pittel_conjecture_R3_H2_R1_H2_R1_H3_R1
end
namespace OMACombCase1
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace StepC
variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
theorem kP (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ),Function.Injective (x : Fin n->ℝ):=by
  let law : Measure (Fin n->ℝ):=Measure.pi fun _ : Fin n ↦ μ
  have hind : iIndepFun (fun i (x : Fin n->ℝ) ↦ x i) law:=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ _ ↦ hij
  have hi:=(measurable_pi_apply i : Measurable (fun x : Fin n->ℝ ↦ x i))
  have hj:=(measurable_pi_apply j : Measurable (fun x : Fin n->ℝ ↦ x j))
  have pz : law.map (fun x ↦ (x i,x j)) = μ.prod μ:=
    ((indepFun_iff_map_prod_eq_prod_map_map hi.aemeasurable hj.aemeasurable).1
      (hind.indepFun hij)).trans
        (congrArg₂ Measure.prod (measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq
          (measurePreserving_eval (fun _ : Fin n ↦ μ) j).map_eq)
  let diagonal : Set (ℝ × ℝ):={z | z.1 = z.2}
  have hd : MeasurableSet diagonal:=measurableSet_eq_fun measurable_fst measurable_snd
  have rK : (μ.prod μ) diagonal = 0:=by
    rw [Measure.prod_apply hd]
    have qd (u : ℝ) : Prod.mk u ⁻¹' diagonal = {u}:=
      Set.ext fun _ ↦ eq_comm
    simp [qd]
  have sx : law {x | x i = x j} = 0:=by
    rw [← pz,Measure.map_apply (hi.prodMk hj) hd] at rK
    exact rK
  exact ae_iff.2 (by simpa [hij] using sx)
end StepC
end
section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace StepC
variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [Fintype A] [Nonempty A]
noncomputable def uniformMarkLaw (A : Type*) [MeasurableSpace A] [Fintype A] [Nonempty A] :
    Measure A:=
  (PMF.uniformOfFintype A).toMeasure
instance uniformMarkLaw_isProbabilityMeasure : IsProbabilityMeasure (uniformMarkLaw A):=
  inferInstanceAs (IsProbabilityMeasure (PMF.uniformOfFintype A).toMeasure)
variable [MeasurableSingletonClass A]
section StableMarriage
open StableMarriage
scoped instance matchingMeasurableSpace (n : ℕ) : MeasurableSpace (ztM n):=⊤
scoped instance matchingDiscreteMeasurableSpace (n : ℕ) :
    DiscreteMeasurableSpace (ztM n):=
  ⟨fun _ ↦ trivial⟩
scoped instance profileDiscreteMeasurableSpace (n : ℕ) : DiscreteMeasurableSpace (ztP n):=
  ⟨fun _ ↦ trivial⟩
end StableMarriage
end StepC
end
section
open Function MeasureTheory Set
namespace StepC
noncomputable def g2 {n : ℕ} (x : Fin n->ℝ) : Fs ℝ:=
  Finset.univ.image x
theorem fP {n : ℕ} {x : Fin n->ℝ} (hx : Injective x) :
    (g2 x).card = n:=by
  rw [g2,Finset.card_image_of_injective _ hx,Finset.card_univ,Fintype.card_fin]
noncomputable def scoreEquiv {n : ℕ} (x : Fin n->ℝ) (hx : Injective x) :
    Fin n ≃ (g2 x : Set ℝ):=
  Equiv.ofBijective (fun i ↦ ⟨x i,Finset.mem_image_of_mem x (Finset.mem_univ i)⟩)
    ⟨fun _ _ h ↦ hx (congrArg Subtype.val h),fun y ↦
      let ⟨i,_,hi⟩:=Finset.mem_image.mp (show y.val ∈ Finset.univ.image x from y.property)
      ⟨i,Subtype.ext hi⟩⟩
noncomputable def c2 {n : ℕ} (x : Fin n->ℝ) : Equiv.Perm (Fin n):=by
  classical
  exact if h : Injective x then
    (scoreEquiv x h).trans ((g2 x).orderIsoOfFin (fP h)).symm.toEquiv
  else Equiv.refl _
theorem aW {n : ℕ} {x : Fin n->ℝ} (hx : Injective x) (i j : Fin n) :
    c2 x i < c2 x j ↔ x i < x j:=by
  classical
  unfold c2
  rw [dif_pos hx]
  exact ((g2 x).orderIsoOfFin (fP hx)).symm.lt_iff_lt
    (x:=scoreEquiv x hx i) (y:=scoreEquiv x hx j)
def gR {n : ℕ} (p : Equiv.Perm (Fin n)) : Set (Fin n->ℝ):=
  {x | ∀ i j,p i < p j->x i < x j}
theorem gH {n : ℕ} (p : Equiv.Perm (Fin n)) :
    MeasurableSet (gR p):=by
  unfold gR
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j ↦ ?_
  by_cases h : p i < p j
  · simpa only [h,true_implies] using
      (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j) :
        MeasurableSet {x : Fin n->ℝ | x i < x j})
  · simp [h]
theorem dz (n : ℕ) :
    MeasurableSet {x : Fin n->ℝ | Injective x}:=by
  unfold Injective
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j ↦ ?_
  by_cases h : i = j
  · simp [h]
  · exact ((measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j) :
      MeasurableSet {x : Fin n->ℝ | x i = x j}).compl).congr (by ext x; simp [h])
theorem jg {n : ℕ} {x : Fin n->ℝ} (hx : Injective x)
    (p : Equiv.Perm (Fin n)) : c2 x = p ↔ x ∈ gR p:=by
  constructor
  · rintro rfl i j hij
    exact (aW hx i j).mp hij
  · intro hp
    have rL : StrictMono (c2 x ∘ p.symm):=fun i j hij ↦
      (aW hx (p.symm i) (p.symm j)).mpr <|
        hp (p.symm i) (p.symm j) (by simpa using hij)
    apply Equiv.ext
    intro i
    simpa only [Function.comp_apply,Equiv.symm_apply_apply,id_eq] using
      le_antisymm (rL.le_id (p i)) (rL.id_le (p i))
theorem gr (n : ℕ) :
    @Measurable (Fin n->ℝ) (Equiv.Perm (Fin n)) inferInstance ⊤ c2:=by
  classical
  let : MeasurableSpace (Equiv.Perm (Fin n)):=⊤
  apply measurable_to_countable'
  intro p
  have pU : c2 ⁻¹' {p} =
      ({x : Fin n->ℝ | Injective x} ∩ gR p) ∪
        ({x : Fin n->ℝ | Injective x}ᶜ ∩ {x : Fin n->ℝ | Equiv.refl (Fin n) = p}):=by
    ext x
    by_cases hx : Injective x
    · simpa only [mem_preimage,mem_singleton_iff,mem_union,mem_inter_iff,mem_ofPred_eq,
        mem_compl_iff,hx,not_true_eq_false,true_and,false_and,or_false] using
          jg hx p
    · simp [c2,hx]
  rw [pU]
  exact ((dz n).inter (gH p)).union
    ((dz n).compl.inter (MeasurableSet.const _))
abbrev aa (n : ℕ):=(Fin n ⊕ Fin n)->Fin n->ℝ
noncomputable def au {n : ℕ} (x : aa n) : StableMarriage.Profile n:=
  ⟨fun m ↦ c2 (x (.inl m)),fun w ↦ c2 (x (.inr w))⟩
theorem bB (n : ℕ) : Measurable (@au n):=by
  let : MeasurableSpace (Equiv.Perm (Fin n)):=⊤
  let : DiscreteMeasurableSpace (Equiv.Perm (Fin n)):=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have qI (r : Fin n ⊕ Fin n) (p : Equiv.Perm (Fin n)) :
      MeasurableSet {x : aa n | c2 (x r) = p}:=
    ((gr n).comp (measurable_pi_apply r)) (measurableSet_singleton p)
  apply measurable_to_countable'
  rintro ⟨men,women⟩
  change MeasurableSet {x | au x = ⟨men,women⟩}
  simp only [au,StableMarriage.Profile.mk.injEq,funext_iff,Set.ofPred_and,
    Set.ofPred_forall]
  exact (MeasurableSet.iInter fun m ↦ qI (.inl m) (men m)).inter
    (MeasurableSet.iInter fun w ↦ qI (.inr w) (women w))
def cy {n : ℕ} (x : aa n) (μ : StableMarriage.Matching n)
    (m w : Fin n) : Prop:=
  μ m ≠ w /\ x (.inl m) w < x (.inl m) (μ m) /\ x (.inr w) m < x (.inr w) (μ.symm w)
def aG {n : ℕ} (x : aa n) (μ : StableMarriage.Matching n) : Prop:=
  ∀ m w,¬ cy x μ m w
theorem eq {n : ℕ} {x : aa n}
    (hx : ∀ r,Injective (x r)) (μ : StableMarriage.Matching n) (m w : Fin n) :
    StableMarriage.IsBlockingPair (au x) μ m w ↔ cy x μ m w:=by
  simp only [StableMarriage.IsBlockingPair,au,cy,
    aW (hx (.inl m)),aW (hx (.inr w))]
theorem bQ {n : ℕ} {x : aa n}
    (hx : ∀ r,Injective (x r)) (μ : StableMarriage.Matching n) :
    StableMarriage.IsStable (au x) μ ↔ aG x μ:=by
  simp only [StableMarriage.IsStable,aG,eq hx]
theorem bX {n : ℕ} (μ : StableMarriage.Matching n) :
    MeasurableSet {x : aa n | aG x μ}:=by
  have pB (r : Fin n ⊕ Fin n) (a : Fin n) : Measurable (fun x : aa n ↦ x r a):=
    (measurable_pi_apply a).comp (measurable_pi_apply r)
  unfold aG
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun m ↦ ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun w ↦ ?_
  by_cases h : μ m = w
  · simp [cy,h]
  · exact ((measurableSet_lt (pB (.inl m) w) (pB (.inl m) (μ m))).inter
      (measurableSet_lt (pB (.inr w) m) (pB (.inr w) (μ.symm w)))).compl.congr
        (Set.ext fun x ↦ by simp [cy,h])
end StepC
end
section
open scoped BigOperators ENNReal StepC
open MeasureTheory Set
namespace StepC
noncomputable def a1 : Measure ℝ:=
  volume.restrict (Icc 0 1)
instance : IsProbabilityMeasure a1:=
  ⟨by simp [a1,Real.volume_Icc]⟩
instance : NullSingletonClass a1:=
  Measure.restrict.instNullSingletonClass _
noncomputable def aE (n : ℕ) : Measure (aa n):=
  Measure.pi fun _ : Fin n ⊕ Fin n ↦ Measure.pi fun _ : Fin n ↦ a1
instance (n : ℕ) : IsProbabilityMeasure (aE n):=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n ⊕ Fin n ↦
    Measure.pi fun _ : Fin n ↦ a1))
theorem dX (n : ℕ) :
    ∀ᵐ x ∂aE n,∀ r,Function.Injective (x r):=
  ae_all_iff.2 fun _ ↦ Measure.tendsto_eval_ae_ae.eventually (kP a1 n)
end StepC
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal StepC
namespace StepC
variable {n : ℕ}
def cK (x : aa n) (μ : ztM n) (i : Fin n) : ℝ:=
  x (.inl i) (μ i)
def aI (x : aa n) (μ : ztM n) (j : Fin n) : ℝ:=
  x (.inr j) (μ.symm j)
def aO (x : aa n) (μ : ztM n) : ℝ:=
  ∑ j,aI x μ j
theorem dD (r : Fin n ⊕ Fin n) (i : Fin n) :
    Measurable (fun x : aa n ↦ x r i):=
  (measurable_pi_apply i).comp (measurable_pi_apply r)
theorem eW (μ : ztM n) (i : Fin n) :
    Measurable (fun x : aa n ↦ cK x μ i):=
  dD (.inl i) (μ i)
theorem dn (μ : ztM n) (j : Fin n) :
    Measurable (fun x : aa n ↦ aI x μ j):=
  dD (.inr j) (μ.symm j)
theorem cu (μ : ztM n) :
    Measurable (fun x : aa n ↦ aO x μ):=
  Finset.measurable_sum _ (fun j _ ↦ dn μ j)
end StepC
end
section
open Filter MeasureTheory Set StableMarriage
open scoped ENNReal BigOperators Topology
namespace StepC
def cl (n : ℕ) (s : ℝ) : Set (Fin n->ℝ):=
  {y | (∀ i,0 ≤ y i) /\ ∑ i,y i ≤ s}
theorem eY (n : ℕ) (s : ℝ) :
    MeasurableSet (cl n s):=by
  unfold cl
  rw [ofPred_and,ofPred_forall]
  exact (MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)).inter
    (measurableSet_le (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const)
theorem it (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    volume (cl n s) = ENNReal.ofReal (s ^ n / (n.factorial : ℝ)):=by
  induction n generalizing s with
  | zero => 
    simp [cl,hs,volume_pi]
  | succ n ih => 
    let e:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    let S : Set (ℝ × (Fin n->ℝ)):=
      {a | 0 ≤ a.1 /\ a.2 ∈ cl n (s - a.1)}
    have heq : e ⁻¹' S = cl (n + 1) s:=by
      ext y
      simp only [e,MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv_symm_apply,
        Fin.removeNth,Fin.succAbove_zero,Set.mem_preimage,S,cl,mem_ofPred_eq,
        Fin.forall_fin_succ,Fin.sum_univ_succ]
      exact ⟨fun h ↦ ⟨⟨h.1,h.2.1⟩,by linarith [h.2.2]⟩,
        fun h ↦ ⟨h.1.1,h.1.2,by linarith [h.2]⟩⟩
    have hS : MeasurableSet S:=
      e.measurableSet_preimage.mp (heq.symm ▸ eY _ _)
    have he : MeasurePreserving e volume volume:=
      volume_preserving_piFinSuccAbove _ _
    rw [← heq,he.measure_preimage_emb e.measurableEmbedding]
    change ((volume : Measure ℝ).prod (volume : Measure (Fin n->ℝ))) S = _
    rw [Measure.prod_apply hS]
    let f (t : ℝ) : ℝ:=(s - t) ^ n / (n.factorial : ℝ)
    have hslice (t : ℝ) :
        volume (Prod.mk t ⁻¹' S) = (Icc 0 s).indicator (fun t ↦ ENNReal.ofReal (f t)) t:=by
      by_cases ht : t ∈ Icc 0 s
      · rw [indicator_of_mem ht,← ih (sub_nonneg.mpr ht.2)]
        congr 1
        ext y
        change (0 ≤ t /\ y ∈ cl n (s - t)) ↔ y ∈ cl n (s - t)
        exact and_iff_right ht.1
      · rw [indicator_of_notMem ht]
        have rg : Prod.mk t ⁻¹' S = ∅:=by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro y hy
          change 0 ≤ t /\ (∀ i,0 ≤ y i) /\ ∑ i,y i ≤ s - t at hy
          have pT : 0 ≤ ∑ i,y i:=Finset.sum_nonneg fun i _ ↦ hy.2.1 i
          exact ht ⟨hy.1,by linarith [hy.2.2]⟩
        rw [rg,measure_empty]
    rw [lintegral_congr hslice,lintegral_indicator measurableSet_Icc]
    have hfi : IntegrableOn f (Icc 0 s):=(by fun_prop : Continuous f).integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hfi
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
        dsimp only [f]
        exact div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (Nat.cast_nonneg _))]
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hs]
    congr 1
    dsimp only [f]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ n) s,sub_self,
      sub_zero,integral_pow,zero_pow (by omega : n + 1 ≠ 0),sub_zero,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_succ]
    simp [div_eq_mul_inv,mul_inv_rev,mul_comm,mul_left_comm]
end StepC
end
section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace StepC
noncomputable def g6 {n : ℕ} (x : Fin n->ℝ) (i : Fin n) : ℝ:=
  x i / (∑ j,x j)
theorem dg (n : ℕ) : Measurable (@g6 n):=
  measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i).div
    (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
noncomputable def e0 (n : ℕ) : Measure (Fin n->ℝ):=
  (n.factorial : ℝ≥0∞) • Measure.map g6 (volume.restrict (cl n 1))
theorem kJ (n : ℕ) :
    IsProbabilityMeasure (e0 n):=by
  refine ⟨?_⟩
  rw [e0,Measure.smul_apply,Measure.map_apply (dg n)
    MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ,
    it n zero_le_one]
  have hf : (n.factorial : ℝ≥0∞) ≠ 0:=by positivity
  rw [one_pow,one_div,ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_natCast,
    smul_eq_mul,ENNReal.mul_inv_cancel hf (by simp)]
instance (n : ℕ) : IsProbabilityMeasure (e0 n):=
  kJ n
noncomputable def b0 (n : ℕ) : Measure ℝ:=
  (volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun s ↦ ENNReal.ofReal (s ^ (n - 1) / ((n - 1).factorial : ℝ)))
instance (n : ℕ) : SigmaFinite (b0 n):=by
  unfold b0
  infer_instance
theorem jq (n : ℕ) :
    ∀ᵐ s ∂(b0 n),0 < s:=by
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
theorem df (n : ℕ) :
    Measurable (fun x : Fin n->ℝ ↦ ∑ i,x i):=
  Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
theorem jY (n : ℕ) :
    MeasurableSet {x : Fin n->ℝ | ∀ i,0 ≤ x i}:=by
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
theorem qs {n : ℕ} (hn : 0 < n) :
    ∀ᵐ w ∂(e0 n),(∀ i,0 ≤ w i) /\ ∑ i,w i = 1:=by
  have hs0 : volume (cl n 0) = 0:=by
    rw [it n le_rfl,zero_pow hn.ne',zero_div,ENNReal.ofReal_zero]
  have hu:=ae_restrict_mem (μ:=(volume : Measure (Fin n->ℝ)))
    (eY n 1)
  have hz : ∀ᵐ x ∂((volume : Measure (Fin n->ℝ)).restrict (cl n 1)),
      x ∉ cl n 0:=by
    rw [ae_iff]
    change (volume.restrict (cl n 1)) {x | ¬ x ∉ cl n 0} = 0
    simp only [not_not,ofPred_mem_eq]
    rw [Measure.restrict_apply (eY n 0)]
    exact le_antisymm ((measure_mono inter_subset_left).trans_eq hs0) zero_le
  rw [e0]
  apply Measure.ae_smul_measure
  rw [ae_map_iff (dg n).aemeasurable
    (show MeasurableSet {w : Fin n->ℝ | (∀ i,0 ≤ w i) /\ ∑ i,w i = 1} from
      (jY n).inter
        (measurableSet_eq_fun (df n) measurable_const))]
  · filter_upwards [hu,hz] with x hx hx0
    have pT : 0 < ∑ i,x i:=lt_of_not_ge fun h ↦ hx0 ⟨hx.1,h⟩
    exact ⟨fun i ↦ div_nonneg (hx.1 i) pT.le,by
      simp only [g6,← Finset.sum_div,div_self pT.ne']⟩
theorem nU (n : ℕ) {c : ℝ} (hc : 0 < c)
    {s : Set (Fin n->ℝ)} (hs : MeasurableSet s) :
    volume ((fun (x : Fin n->ℝ) i ↦ c⁻¹ * x i) ⁻¹' s) =
      ENNReal.ofReal (c ^ n) * volume s:=by
  let M:=Matrix.diagonal (fun _ : Fin n ↦ c⁻¹)
  have hdet : Matrix.det M = (c⁻¹) ^ n:=by simp [M]
  have hm : Matrix.det M ≠ 0:=by rw [hdet]; positivity
  have h:=Real.map_matrix_volume_pi_eq_smul_volume_pi hm
  have heq : ⇑(Matrix.toLin' M) = fun x i ↦ c⁻¹ * x i:=by
    funext x i
    simp [M,Matrix.diagonal_toLin',LinearMap.smul_apply]
  rw [heq,hdet,← inv_pow,inv_inv,abs_of_nonneg (by positivity)] at h
  rw [← smul_eq_mul,← Measure.smul_apply,← h,Measure.map_apply (by fun_prop) hs]
theorem qn {n : ℕ} (hn : 0 < n) (u : ℝ) :
    b0 n (Iic u) = ENNReal.ofReal ((max u 0) ^ n / (n.factorial : ℝ)):=by
  rw [b0,withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  have heq : Iic u ∩ Ioi (0 : ℝ) = Ioc 0 u:=by ext; simp [and_comm]
  rw [heq]
  by_cases hu : 0 < u
  · rw [max_eq_left hu.le]
    let f : ℝ->ℝ:=fun s ↦ s ^ (n - 1) / ((n - 1).factorial : ℝ)
    have hf : Continuous f:=by fun_prop
    change (∫⁻ s in Ioc 0 u,ENNReal.ofReal (f s)) = _
    rw [← ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
    · rw [← intervalIntegral.integral_of_le hu.le]
      congr 1
      unfold f
      have qJ : n - 1 + 1 = n:=Nat.sub_add_cancel hn
      rw [intervalIntegral.integral_div,integral_pow,qJ,zero_pow hn.ne',sub_zero]
      have hfac : n.factorial = n * (n - 1).factorial:=by
        nth_rw 1 [← qJ]
        rw [Nat.factorial_succ,qJ]
      rw [hfac,Nat.cast_mul,div_div]
      have sI : ((n - 1 : ℕ) : ℝ) + 1 = n:=by exact_mod_cast qJ
      rw [sI]
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        exact div_nonneg (pow_nonneg hs.1.le _) (Nat.cast_nonneg _)
  · have hu' : u ≤ 0:=le_of_not_gt hu
    simp [Ioc_eq_empty_of_le hu',max_eq_right hu',zero_pow hn.ne']
def ei (n : ℕ) (u : ℝ) (t : Set (Fin n->ℝ)) : Set (Fin n->ℝ):=
  cl n u ∩ g6 ⁻¹' t
theorem og {n : ℕ} (u : ℝ) {t : Set (Fin n->ℝ)}
    (ht : MeasurableSet t) : MeasurableSet (ei n u t):=
  (eY n u).inter (ht.preimage (dg n))
theorem qE {n : ℕ} (x : Fin n->ℝ) {c : ℝ} (hc : c ≠ 0) :
    g6 (fun i ↦ c * x i) = g6 x:=by
  funext i
  simp only [g6,← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc
theorem pV {n : ℕ} (u : ℝ) (hu : 0 < u)
    {t : Set (Fin n->ℝ)} (ht : MeasurableSet t) :
    volume (ei n u t) =
      ENNReal.ofReal (u ^ n) * volume (ei n 1 t):=by
  rw [← nU n hu (og 1 ht)]
  congr 1
  ext x
  simp only [ei,mem_inter_iff,mem_preimage,
    qE x (inv_ne_zero hu.ne')]
  have hmul : ∀ z : ℝ,u⁻¹ * z ≤ 1 ↔ z ≤ u:=fun z ↦ by
    rw [inv_mul_eq_div,div_le_iff₀ hu,one_mul]
  simp only [cl,mem_ofPred_eq,← Finset.mul_sum,hmul]
  have hsign : ∀ z : ℝ,0 ≤ u⁻¹ * z ↔ 0 ≤ z:=fun z ↦
    (mul_nonneg_iff_of_pos_left (inv_pos.mpr hu))
  simp only [hsign]
theorem pE {n : ℕ} {t : Set (Fin n->ℝ)} (ht : MeasurableSet t) :
    e0 n t = (n.factorial : ℝ≥0∞) * volume (ei n 1 t):=by
  rw [e0,Measure.smul_apply,Measure.map_apply (dg n) ht,
    Measure.restrict_apply (ht.preimage (dg n))]
  simp only [smul_eq_mul,ei,inter_comm]
theorem nV {n : ℕ} (hn : 0 < n) (u : ℝ)
    {t : Set (Fin n->ℝ)} (ht : MeasurableSet t) :
    volume (ei n u t) = b0 n (Iic u) * e0 n t:=by
  rw [qn hn,pE ht]
  by_cases hu : 0 < u
  · rw [max_eq_left hu.le,pV u hu ht,← mul_assoc]
    congr 1
    have hnR' : (0 : ℝ) < n.factorial:=by positivity
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
      div_mul_cancel₀ _ hnR'.ne']
  · have hu' : u ≤ 0:=le_of_not_gt hu
    have fj : ei n u t ⊆ cl n 0:=
      fun _ hx ↦ ⟨hx.1.1,hx.1.2.trans hu'⟩
    have h0 : volume (cl n 0) = 0:=by
      rw [it n le_rfl,zero_pow hn.ne',zero_div,ENNReal.ofReal_zero]
    simp only [max_eq_right hu',zero_pow hn.ne',zero_div,ENNReal.ofReal_zero,zero_mul]
    exact le_antisymm ((measure_mono fj).trans_eq h0) zero_le
def oK {n : ℕ} (t : Set (Fin n->ℝ)) : Set (Fin n->ℝ):=
  {x | ∀ i,0 ≤ x i} ∩ g6 ⁻¹' t
theorem oP {n : ℕ} (hn : 0 < n)
    {t : Set (Fin n->ℝ)} (ht : MeasurableSet t) :
    Measure.map (fun x : Fin n->ℝ ↦ ∑ i,x i) (volume.restrict (oK t)) =
      e0 n t • b0 n:=by
  let μ:=Measure.map (fun x : Fin n->ℝ ↦ ∑ i,x i) (volume.restrict (oK t))
  let ν:=e0 n t • b0 n
  have hμ (u : ℝ) : μ (Iic u) = volume (ei n u t):=by
    change (Measure.map (fun x : Fin n->ℝ ↦ ∑ i,x i)
      (volume.restrict (oK t))) (Iic u) = _
    rw [Measure.map_apply (df n) measurableSet_Iic,
      Measure.restrict_apply (measurableSet_Iic.preimage (df n))]
    congr 1
    ext x
    simp only [oK,ei,cl,mem_inter_iff,mem_preimage,
      mem_Iic,mem_ofPred_eq]
    tauto
  have hcdf (u : ℝ) : μ (Iic u) = ν (Iic u):=by
    change μ (Iic u) = (e0 n t • b0 n) (Iic u)
    rw [hμ,nV hn u ht,Measure.smul_apply,smul_eq_mul,mul_comm]
  have hfin (u : ℝ) : μ (Iic u) ≠ ∞:=by
    rw [hμ]
    exact ne_top_of_le_ne_top (by rw [it n (le_max_right u 0)]; simp)
      (measure_mono fun x hx ↦ ⟨hx.1.1,hx.1.2.trans (le_max_left u 0)⟩ :
        volume (ei n u t) ≤ volume (cl n (max u 0)))
  apply Measure.ext_of_Ioc' μ ν
  · intro a b _
    exact ne_top_of_le_ne_top (hfin b) (measure_mono fun _ hx ↦ hx.2)
  · intro a b hab
    have hν (u : ℝ) : ν (Iic u) ≠ ∞:=hcdf u ▸ hfin u
    rw [← show Iic b \ Iic a = Ioc a b by ext x; simp [and_comm],
      measure_sdiff (Iic_subset_Iic.mpr hab.le)
      measurableSet_Iic.nullMeasurableSet (hfin a),
      measure_sdiff (Iic_subset_Iic.mpr hab.le) measurableSet_Iic.nullMeasurableSet (hν a),
      hcdf a,hcdf b]
theorem mL {n : ℕ} (hn : 0 < n) :
    Measure.map (fun x : Fin n->ℝ ↦ (∑ i,x i,g6 x))
      (volume.restrict {x : Fin n->ℝ | ∀ i,0 ≤ x i}) =
      (b0 n).prod (e0 n):=by
  symm
  apply Measure.prod_eq
  intro s t hs ht
  have qK : Measurable (fun x : Fin n->ℝ ↦ (∑ i,x i,g6 x)):=
    (df n).prodMk (dg n)
  rw [Measure.map_apply qK (hs.prod ht),Measure.restrict_apply ((hs.prod ht).preimage qK)]
  rw [← mul_comm,← smul_eq_mul,← Measure.smul_apply,← oP hn ht,
    Measure.map_apply (df n) hs,
    Measure.restrict_apply (hs.preimage (df n))]
  congr 1
  ext x
  simp only [mem_inter_iff,mem_preimage,mem_prod,mem_ofPred_eq,oK]
  tauto
theorem nu {n : ℕ} (hn : 0 < n)
    {f : (Fin n->ℝ)->ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x,f x ∂(volume.restrict {x | ∀ i,0 ≤ x i})) =
      ∫⁻ s,∫⁻ w,f (fun i ↦ s * w i) ∂(e0 n) ∂(b0 n):=by
  let rC : ℝ × (Fin n->ℝ)->(Fin n->ℝ):=fun p i ↦ p.1 * p.2 i
  have sg : Measurable rC:=by unfold rC; fun_prop
  have pz : Measurable (fun x : Fin n->ℝ ↦ (∑ i,x i,g6 x)):=
    (df n).prodMk (dg n)
  rw [← lintegral_prod (fun p ↦ f (rC p)) (hf.comp sg).aemeasurable,
    ← mL hn]
  change _ = ∫⁻ z,(f ∘ rC) z ∂(Measure.map (fun x : Fin n->ℝ ↦
    (∑ i,x i,g6 x)) (volume.restrict {x | ∀ i,0 ≤ x i}))
  rw [lintegral_map (hf.comp sg) pz]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=(volume : Measure (Fin n->ℝ)))
    (jY n)] with x hx
  congr 1
  funext i
  change x i = (∑ j,x j) * (x i / ∑ j,x j)
  by_cases h : (∑ j,x j) = 0
  · have hle : x i ≤ ∑ j,x j:=
      Finset.single_le_sum (fun j _ ↦ hx j) (Finset.mem_univ i)
    rw [h,zero_mul]
    exact le_antisymm (h ▸ hle) (hx i)
  · field_simp
end StepC
end
section
open Set
open scoped BigOperators
namespace StepC
variable {ι : Type*}
noncomputable def scoreRowKernel (J : Fs ι) (y : ι->ℝ) (x : ℝ) : ℝ:=
  ∏ j ∈ J,(1 - x * y j)
noncomputable def scoreRowMass (J : Fs ι) (y : ι->ℝ) (a b : ℝ) : ℝ:=
  ∫ x in a..b,scoreRowKernel J y x
theorem kT (J : Fs ι) (y : ι->ℝ) :
    Continuous (scoreRowKernel J y):=by
  unfold scoreRowKernel
  fun_prop
section SuccessorMass
open MeasureTheory
open scoped ENNReal
noncomputable def eL (x y : ℝ) : Measure (ℝ × ℝ):=
  (a1.prod a1).restrict (Iio x ×ˢ Iio y)ᶜ
instance (x y : ℝ) : IsFiniteMeasure (eL x y):=by
  unfold eL
  infer_instance
theorem mh {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    a1 (Iio a) = ENNReal.ofReal a:=by
  rw [a1,Measure.restrict_apply measurableSet_Iio]
  have heq : Iio a ∩ Icc (0 : ℝ) 1 = Ico 0 a:=by
    ext t
    change (t < a /\ 0 ≤ t /\ t ≤ 1) ↔ (0 ≤ t /\ t < a)
    exact ⟨fun h ↦ ⟨h.2.1,h.1⟩,fun h ↦ ⟨h.2,h.1,h.2.le.trans ha.2⟩⟩
  rw [heq,Real.volume_Ico,sub_zero]
theorem mq {x a y : ℝ} (hxa : x ≤ a)
    (ha : a ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    eL x y (Iio a ×ˢ Iio y)ᶜ = ENNReal.ofReal (1 - a * y):=by
  have hs : MeasurableSet (Iio a ×ˢ Iio y):=measurableSet_Iio.prod measurableSet_Iio
  have fj : (Iio x ×ˢ Iio y : Set (ℝ × ℝ)) ⊆ Iio a ×ˢ Iio y:=
    fun _ h ↦ ⟨h.1.trans_le hxa,h.2⟩
  rw [eL,Measure.restrict_apply hs.compl,
    inter_eq_left.mpr (compl_subset_compl.mpr fj),measure_compl hs (measure_ne_top _ _),
    measure_univ,Measure.prod_prod,mh ha,mh hy,
    ← ENNReal.ofReal_mul ha.1,← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (mul_nonneg ha.1 hy.1)]
def ci (x v : ℝ) (y : ι->ℝ) :
    Set ((ℝ × ℝ) × (ι->ℝ × ℝ)):=
  {z | x < z.1.1 /\ z.1.2 < v /\ ∀ h,¬((z.2 h).1 < z.1.1 /\ (z.2 h).2 < y h)}
theorem dM [Fintype ι] (x v : ℝ) (y : ι->ℝ) :
    MeasurableSet (ci x v y):=by
  unfold ci
  simp only [ofPred_and,ofPred_forall]
  refine (measurableSet_lt measurable_const measurable_fst.fst).inter
    ((measurableSet_lt measurable_fst.snd measurable_const).inter
      (MeasurableSet.iInter fun h ↦ ?_))
  have qK : Measurable (fun z : (ℝ × ℝ) × (ι->ℝ × ℝ) ↦ z.2 h):=
    (measurable_pi_apply h).comp measurable_snd
  exact ((measurableSet_lt qK.fst measurable_fst.fst).inter
    (measurableSet_lt qK.snd measurable_const)).compl
theorem ej {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    eL x y univ = ENNReal.ofReal (1 - x * y):=by
  rw [← mq le_rfl hx hy]
  unfold eL
  rw [Measure.restrict_apply_univ,
    Measure.restrict_apply (measurableSet_Iio.prod measurableSet_Iio).compl,inter_self]
end SuccessorMass
end StepC
end
section
open StableMarriage
namespace StepC
variable {n : ℕ}
def aV (p : ztP n) (μ : ztM n) (m w : Fin n) : Prop:=
  p.manRank m (μ m) < p.manRank m w /\ p.womanRank w m < p.womanRank w (μ.symm w)
abbrev iz {A B : Prop} (_ : A->B):=A
abbrev a4 (p : ztP n) (μ : ztM n) (m w : Fin n) : Prop:=
  iz (@MarkedLP.IsSuccessor.unique n p μ m w w)
theorem a4.mk {p : ztP n} {μ : ztM n} {m w : Fin n}
    (h₁ : aV p μ m w)
    (h₂ : ∀ w',aV p μ m w'->p.manRank m w ≤ p.manRank m w') :
    a4 p μ m w:=by
  constructor
  · exact h₁
  · exact h₂
theorem a4.eligible {p : ztP n} {μ : ztM n} {m w : Fin n}
    (h : a4 p μ m w) : aV p μ m w:=by
  obtain ⟨h₁,_⟩:=h
  exact h₁
theorem a4.min_rank {p : ztP n} {μ : ztM n} {m w : Fin n}
    (h : a4 p μ m w) :
    ∀ w',aV p μ m w'->p.manRank m w ≤ p.manRank m w':=by
  obtain ⟨_,h₂⟩:=h
  exact h₂
abbrev ab (p : ztP n) (μ : ztM n) (ρ : Equiv.Perm (Fin n)) : Prop:=
  iz (@MarkedLP.IsExposedRotation.womanRank_eliminate_le n p μ ρ)
theorem ab.mk {p : ztP n} {μ : ztM n} {ρ : Equiv.Perm (Fin n)}
    (h₁ : ρ.IsCycle) (h₂ : ∀ m,ρ m ≠ m->a4 p μ m (μ (ρ m))) :
    ab p μ ρ:=by
  constructor
  · exact h₁
  · exact h₂
theorem ab.isCycle {p : ztP n} {μ : ztM n} {ρ : Equiv.Perm (Fin n)}
    (h : ab p μ ρ) : ρ.IsCycle:=by
  obtain ⟨h₁,_⟩:=h
  exact h₁
theorem ab.successor {p : ztP n} {μ : ztM n} {ρ : Equiv.Perm (Fin n)}
    (h : ab p μ ρ) : ∀ m,ρ m ≠ m->a4 p μ m (μ (ρ m)):=by
  obtain ⟨_,h₂⟩:=h
  exact h₂
def af (μ : ztM n) (ρ : Equiv.Perm (Fin n)) : ztM n:=
  ρ.trans μ
@[simp] theorem eliminateRotation_apply (μ : ztM n) (ρ : Equiv.Perm (Fin n)) (m : Fin n) :
    af μ ρ m = μ (ρ m):=rfl
variable {p : ztP n} {μ : ztM n} {ρ : Equiv.Perm (Fin n)}
theorem a4.unique {m w w' : Fin n}
    (h : a4 p μ m w) (h' : a4 p μ m w') : w = w':=
  (p.manRank m).injective <| le_antisymm ((a4.min_rank h) w' (a4.eligible h')) ((a4.min_rank h') w (a4.eligible h))
theorem ab.manRank_lt_eliminate_of_moved (hρ : ab p μ ρ)
    {m : Fin n} (hm : ρ m ≠ m) :
    p.manRank m (μ m) < p.manRank m (af μ ρ m):=
  (a4.eligible ((ab.successor hρ) m hm)).1
theorem ab.womanRank_eliminate_le (hρ : ab p μ ρ) (w : Fin n) :
    p.womanRank w ((af μ ρ).symm w) ≤ p.womanRank w (μ.symm w):=
  let ⟨m,hm⟩:=(af μ ρ).surjective w
  have hle : p.womanRank (μ (ρ m)) m ≤ p.womanRank (μ (ρ m)) (ρ m):=
    if h : ρ m = m then
      (congrArg (p.womanRank (μ (ρ m))) h.symm).le
    else by
      simpa only [Equiv.symm_apply_apply] using (a4.eligible ((ab.successor hρ) m h)).2.le
  have oY : p.womanRank (af μ ρ m)
        ((af μ ρ).symm (af μ ρ m)) ≤
      p.womanRank (af μ ρ m) (μ.symm (af μ ρ m)):=by
    have rX : (af μ ρ).symm (μ (ρ m)) = m:=
      (af μ ρ).symm_apply_apply m
    simpa only [eliminateRotation_apply,rX,Equiv.symm_apply_apply] using hle
  hm ▸ oY
theorem ab.isStable_eliminate (hρ : ab p μ ρ)
    (hμ : IsStable p μ) : IsStable p (af μ ρ):=
  fun m w hb ↦
    have qc : p.womanRank w m < p.womanRank w (μ.symm w):=
      hb.2.2.trans_le (hρ.womanRank_eliminate_le w)
    have hne : μ m ≠ w:=fun h ↦ (ne_of_lt qc)
      (congrArg (p.womanRank w) ((μ.symm_apply_apply m).symm.trans (congrArg μ.symm h)))
    have pj : ¬ p.manRank m w < p.manRank m (μ m):=fun h ↦
      hμ m w ⟨hne,h,qc⟩
    if hm : ρ m = m then
      pj (by simpa only [eliminateRotation_apply,hm] using hb.2.1)
    else
      have ri : p.manRank m (μ m) < p.manRank m w:=
        lt_of_le_of_ne (le_of_not_gt pj) (fun he ↦ hne ((p.manRank m).injective he))
      (not_lt_of_ge ((a4.min_rank ((ab.successor hρ) m hm)) w ⟨ri,qc⟩)) hb.2.1
end StepC
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepC
abbrev az (n : ℕ):=Fin n × Fin n
abbrev al (n : ℕ):={q : az n // q.1 = q.2}->ℝ × ℝ
abbrev bM (n : ℕ):={q : az n // q.1 ≠ q.2}->ℝ × ℝ
noncomputable def b7 : Measure (ℝ × ℝ):=
  a1.prod a1
instance : IsProbabilityMeasure b7:=
  inferInstanceAs (IsProbabilityMeasure (a1.prod a1))
noncomputable def diagonalScoreLaw (n : ℕ) : Measure (al n):=
  Measure.pi fun _ ↦ b7
noncomputable def offDiagonalScoreLaw (n : ℕ) : Measure (bM n):=
  Measure.pi fun _ ↦ b7
theorem iD (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ a1)
      (Measure.pi fun _ : az n ↦ a1):=by
  refine ⟨(MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm.measurable,?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [MeasurableEquiv.map_apply]
  rw [show (MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i ↦ Set.univ.pi fun j ↦ s (i,j)) by
    ext x
    simp [Set.mem_pi,Prod.forall]]
  simp_rw [Measure.pi_pi]
  rw [← Finset.prod_product']
  simp
def eM {n : ℕ} (μ : ztM n) : az n ≃ az n:=
  Equiv.prodCongr (Equiv.refl _) μ
def fg {n : ℕ} (μ : ztM n) : az n ≃ az n:=
  (eM μ).trans (Equiv.prodComm _ _)
def ix {n : ℕ} (μ : ztM n) :
    aa n ≃ᵐ (az n->ℝ × ℝ):=
  ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ Fin n->ℝ)).trans
    (((MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : az n ↦ ℝ) (eM μ).symm)).prodCongr
    ((MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : az n ↦ ℝ)
        (fg μ).symm)))).trans
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (az n)).symm
theorem fC {n : ℕ} (μ : ztM n) (x : aa n)
    (i j : Fin n) :
    ix μ x (i,j) = (x (.inl i) (μ j),x (.inr (μ j)) i):=by
  change ((MeasurableEquiv.piCongrLeft (fun _ : az n ↦ ℝ)
      (eM μ).symm) (fun q ↦ x (.inl q.1) q.2) (i,j),
    (MeasurableEquiv.piCongrLeft (fun _ : az n ↦ ℝ)
      (fg μ).symm) (fun q ↦ x (.inr q.1) q.2) (i,j)) = _
  simp [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast,
    eM,fg]
theorem ms {n : ℕ} (μ : ztM n) :
    MeasurePreserving (ix μ) (aE n)
      (Measure.pi fun _ : az n ↦ b7):=by
  exact ((measurePreserving_arrowProdEquivProdArrow ℝ ℝ (az n)
    (fun _ ↦ a1) (fun _ ↦ a1)).symm).comp
    ((((measurePreserving_piCongrLeft (fun _ ↦ a1) (eM μ).symm).comp
      (iD n)).prod
      ((measurePreserving_piCongrLeft (fun _ ↦ a1) (fg μ).symm).comp
        (iD n))).comp
      (measurePreserving_sumPiEquivProdPi (fun _ ↦ Measure.pi fun _ : Fin n ↦ a1)))
def aw {n : ℕ} (μ : ztM n) :
    aa n ≃ᵐ al n × bM n:=
  (ix μ).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : az n ↦ ℝ × ℝ)
      fun q ↦ q.1 = q.2)
theorem lX {n : ℕ} (μ : ztM n) :
    MeasurePreserving (aw μ) (aE n)
      ((diagonalScoreLaw n).prod (offDiagonalScoreLaw n)):=
  (measurePreserving_piEquivPiSubtypeProd (fun _ ↦ b7)
    fun q : az n ↦ q.1 = q.2).comp
    (ms μ)
def aL {n : ℕ} (d : al n) (i : Fin n) : ℝ × ℝ:=
  d ⟨(i,i),rfl⟩
theorem bq {n : ℕ} (μ : ztM n) (x : aa n)
    (i : Fin n) :
    aL (aw μ x).1 i = (x (.inl i) (μ i),x (.inr (μ i)) i):=
  fC μ x i i
theorem bZ {n : ℕ} (μ : ztM n) (x : aa n)
    (q : {q : az n // q.1 ≠ q.2}) :
    (aw μ x).2 q =
      (x (.inl q.val.1) (μ q.val.2),x (.inr (μ q.val.2)) q.val.1):=
  fC μ x q.val.1 q.val.2
theorem dx {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    a1 (Set.Iio x) = ENNReal.ofReal x:=by
  rw [a1,Measure.restrict_apply measurableSet_Iio]
  rw [show Set.Iio x ∩ Set.Icc 0 1 = Set.Ico 0 x by
    ext t
    exact ⟨fun ⟨hlt,hlo,_⟩ ↦ ⟨hlo,hlt⟩,
      fun ⟨hlo,hlt⟩ ↦ ⟨hlt,hlo,hlt.le.trans hx.2⟩⟩]
  rw [Real.volume_Ico,sub_zero]
def cN (x y : ℝ) : Set (ℝ × ℝ):=
  (Set.Iio x ×ˢ Set.Iio y)ᶜ
abbrev qh (n : ℕ):=(i : Fin n)->{j : Fin n // i ≠ j}->ℝ × ℝ
def ex (n : ℕ) : bM n ≃ᵐ qh n where
  toFun v i j:=v ⟨(i,j),j.property⟩
  invFun v q:=v q.val.1 ⟨q.val.2,q.property⟩
  left_inv v:=by
    funext q
    cases q
    rfl
  right_inv _:=rfl
  measurable_toFun:=measurable_pi_iff.2 fun _ ↦
    measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  measurable_invFun:=measurable_pi_iff.2 fun q ↦
    (measurable_pi_apply (⟨q.val.2,q.property⟩ : {j : Fin n // q.val.1 ≠ j})).comp
      (measurable_pi_apply q.val.1)
noncomputable def stableScoreRowLaw {n : ℕ} (d : al n) (i : Fin n) :
    Measure ({j : Fin n // i ≠ j}->ℝ × ℝ):=
  Measure.pi fun j ↦ b7.restrict
    (cN (aL d i).1 (aL d j.val).2)
theorem fh {ι X : Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace X] (m : ι->Measure X)
    [∀ i,SigmaFinite (m i)] (j : ι) :
    MeasurePreserving (fun r : ι->X ↦ (r j,fun k : {k : ι // k ≠ j} ↦ r k.val))
      (Measure.pi m) ((m j).prod (Measure.pi fun k : {k : ι // k ≠ j} ↦ m k.val)):=by
  let : Unique {k : ι // k = j}:=
    ⟨⟨⟨j,rfl⟩⟩,fun k ↦ Subtype.ext k.property⟩
  let : Fintype {k : ι // k = j}:=Subtype.fintype (fun k ↦ k = j)
  exact ((measurePreserving_piUnique (fun k : {k : ι // k = j} ↦ m k.val)).prod
    (MeasurePreserving.id _)).comp (measurePreserving_piEquivPiSubtypeProd m fun k ↦ k = j)
def aZ {n : ℕ} (d : al n) (i : Fin n)
    (j : {j : Fin n // i ≠ j}) : Set ({j : Fin n // i ≠ j}->ℝ × ℝ):=
  {r | (aL d i).1 < (r j).1 /\ (r j).2 < (aL d j.val).2 /\
    ∀ k : {k : {k : Fin n // i ≠ k} // k ≠ j},
      ¬ ((r k.val).1 < (r j).1 /\ (r k.val).2 < (aL d k.val.val).2)}
theorem kE {n : ℕ} (μ : ztM n) (x : aa n)
    (hs : aG x μ) (ht : ∀ row,Function.Injective (x row))
    (i : Fin n) (j : {j : Fin n // i ≠ j}) (hj : a4 (au x) μ i (μ j.val)) :
    ex n (aw μ x).2 i ∈
      aZ (aw μ x).1 i j:=by
  have pB (a : {a : Fin n // i ≠ a}) :
      ex n (aw μ x).2 i a =
        (x (.inl i) (μ a.val),x (.inr (μ a.val)) i):=by
    simpa [ex] using
      bZ μ x ⟨(i,a.val),a.property⟩
  simp only [aZ,Set.mem_ofPred_eq,pB,bq]
  have qU (w w' : Fin n) : (au x).manRank i w < (au x).manRank i w'
      ↔ x (.inl i) w < x (.inl i) w':=
    aW (ht (.inl i)) w w'
  have ra (w m m' : Fin n) :
      (au x).womanRank w m < (au x).womanRank w m'
        ↔ x (.inr w) m < x (.inr w) m':=
    aW (ht (.inr w)) m m'
  refine ⟨(qU _ _).1 (a4.eligible hj).1,?_,?_⟩
  · simpa only [Equiv.symm_apply_apply] using (ra _ _ _).1 (a4.eligible hj).2
  · intro k hk
    have hwk : x (.inr (μ k.val.val)) i <
        x (.inr (μ k.val.val)) (μ.symm (μ k.val.val)):=by
      simpa only [Equiv.symm_apply_apply] using hk.2
    have hmle : x (.inl i) (μ i) ≤ x (.inl i) (μ k.val.val):=
      le_of_not_gt fun h ↦ hs i (μ k.val.val) ⟨μ.injective.ne k.val.property,h,hwk⟩
    have hmne:=(ht (.inl i)).ne (μ.injective.ne k.val.property)
    have hel : aV (au x) μ i (μ k.val.val):=
      ⟨(qU _ _).2 (lt_of_le_of_ne hmle hmne),(ra _ _ _).2 hwk⟩
    exact (not_lt_of_ge ((a4.min_rank hj) _ hel)) ((qU _ _).2 hk.1)
theorem fT {n : ℕ} (d : al n)
    (i : Fin n) (j : {j : Fin n // i ≠ j}) :
    MeasurableSet (aZ d i j):=
  (dM (aL d i).1 (aL d j.val).2
    (fun k : {k : {k : Fin n // i ≠ k} // k ≠ j} ↦ (aL d k.val.val).2)).preimage
    (fh
      (fun _ : {k : Fin n // i ≠ k} ↦ b7) j).measurable
end StepC
end
section
open Filter MeasureTheory ProbabilityTheory Set StableMarriage
open scoped BigOperators ENNReal Topology
namespace StepC
def gx {n : ℕ} (μ : ztM n) (x : aa n) : Fin n->ℝ:=
  fun j ↦ aI x μ (μ j)
theorem es {n : ℕ} (μ : ztM n) (x : aa n) :
    aO x μ = ∑ j,gx μ x j:=
  (Equiv.sum_comp μ (aI x μ)).symm
end StepC
end
section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace StepC
variable {ι : Type*} [Fintype ι] {Ω : ι->Type*} [∀ i,MeasurableSpace (Ω i)]
theorem qo (ν : ∀ i,Measure (Ω i)) [∀ i,IsFiniteMeasure (ν i)]
    (c : ι->ℝ≥0∞) (hc : ∀ i,c i ≠ ⊤) :
    Measure.pi (fun i ↦ c i • ν i) = (∏ i,c i) • Measure.pi ν:=by
  let (i : ι) : IsFiniteMeasure (c i • ν i):=⟨by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (hc i)) (measure_lt_top _ _)⟩
  apply Measure.pi_eq
  intro s _
  simp only [Measure.smul_apply,Measure.pi_pi,smul_eq_mul,Finset.prod_mul_distrib]
end StepC
end
section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace StepC
abbrev ad (n : ℕ):={q : az n // q.1 ≠ q.2}
abbrev cT {n : ℕ} (aQ : ad n->Bool):=
  {q : ad n // aQ q ≠ true}
abbrev cp {n : ℕ} (aQ : ad n->Bool)
    (j : Fin n):={q : cT aQ // q.val.val.2 = j}
end StepC
end
section
open StableMarriage
namespace StepC
variable {n : ℕ} {p : ztP n} {μ : ztM n} {ρ : Equiv.Perm (Fin n)}
def ce (p : ztP n) : ztP n:=
  ⟨p.womanRank,p.manRank⟩
@[simp] theorem swapProfile_swapProfile (p : ztP n) : ce (ce p) = p:=rfl
end StepC
end
section
open StableMarriage
namespace StepC
variable {n : ℕ} {p : ztP n} {μ : ztM n} {ρ σ : Equiv.Perm (Fin n)}
theorem fD {f : Equiv.Perm (Fin n)} {i : Fin n} (hi : f i ≠ i) :
    f (f i) ≠ f i:=
  f.injective.ne hi
theorem lM (hρ : ab p μ ρ) (hσ : ab p μ σ)
    {m : Fin n} (hmρ : ρ m ≠ m) (hmσ : σ m ≠ m) : ρ = σ:=by
  have oF (i : Fin n) (hiρ : ρ i ≠ i) (hiσ : σ i ≠ i) : ρ i = σ i:=
    μ.injective (((ab.successor hρ) i hiρ).unique ((ab.successor hσ) i hiσ))
  have mA (k : ℕ) :
      (ρ ^ k) m = (σ ^ k) m /\ ρ ((ρ ^ k) m) ≠ (ρ ^ k) m /\ σ ((σ ^ k) m) ≠ (σ ^ k) m:=by
    induction k with
    | zero => simpa using And.intro (rfl : m = m) (And.intro hmρ hmσ)
    | succ k ih => 
      obtain ⟨heq,hmoveρ,hmoveσ⟩:=ih
      have hmoveσ' : σ ((ρ ^ k) m) ≠ (ρ ^ k) m:=heq ▸ hmoveσ
      simp only [pow_succ',Equiv.Perm.mul_apply]
      exact ⟨(oF _ hmoveρ hmoveσ').trans (congrArg σ heq),
        fD hmoveρ,fD hmoveσ⟩
  apply Equiv.ext
  intro i
  by_cases hi : ρ i ≠ i
  · obtain ⟨k,hk⟩:=(ab.isCycle hρ).exists_pow_eq hmρ hi
    have his : σ i ≠ i:=by
      rw [← hk,(mA k).1]
      exact (mA k).2.2
    exact oF i hi his
  · have his : σ i = i:=by
      by_contra hsi
      obtain ⟨k,hk⟩:=(ab.isCycle hσ).exists_pow_eq hmσ hsi
      apply hi
      rw [← hk,← (mA k).1]
      exact (mA k).2.1
    exact (not_ne_iff.mp hi).trans his.symm
theorem ab.disjoint_moved (hρ : ab p μ ρ)
    (hσ : ab p μ σ) (hne : ρ ≠ σ) (m : Fin n) (hm : ρ m ≠ m) : σ m = m:=by
  by_contra hs
  exact hne (lM hρ hσ hm hs)
theorem ab.persist_eliminate (hρ : ab p μ ρ)
    (hσ : ab p μ σ) (hne : ρ ≠ σ) :
    ab p (af μ σ) ρ:=by
  refine (ab.mk ((ab.isCycle hρ)) (fun m hm ↦ ?_))
  let μ':=af μ σ
  have rx : μ' m = μ m:=congrArg μ (hρ.disjoint_moved hσ hne m hm)
  have kw : μ' (ρ m) = μ (ρ m):=
    congrArg μ (hρ.disjoint_moved hσ hne (ρ m) (fD hm))
  have hs:=(ab.successor hρ) m hm
  have sC : aV p μ' m (μ' (ρ m)):=by
    refine ⟨?_,?_⟩
    · simpa only [rx,kw] using (a4.eligible hs).1
    · rw [Equiv.symm_apply_apply,kw]
      simpa only [Equiv.symm_apply_apply] using (a4.eligible hs).2
  refine (a4.mk (sC) (fun w hw ↦ ?_))
  have qU : p.manRank m (μ' m) < p.manRank m w:=hw.1
  rw [rx] at qU
  have pN : aV p μ m w:=
    ⟨qU,hw.2.trans_le (hσ.womanRank_eliminate_le w)⟩
  change p.manRank m (μ' (ρ m)) ≤ p.manRank m w
  rw [kw]
  exact (a4.min_rank hs) w pN
theorem ab.eliminate_comm (hρ : ab p μ ρ)
    (hσ : ab p μ σ) (hne : ρ ≠ σ) :
    af (af μ ρ) σ = af (af μ σ) ρ:=by
  apply Equiv.ext
  intro m
  simp only [eliminateRotation_apply]
  by_cases hr : ρ m = m
  · by_cases hs : σ m = m
    · simp only [hr,hs]
    · have pk:=hσ.disjoint_moved hρ hne.symm (σ m) (fD hs)
      simp only [hr,pk]
  · have pk:=hρ.disjoint_moved hσ hne m hr
    have pk':=hρ.disjoint_moved hσ hne (ρ m) (fD hr)
    simp only [pk,pk']
end StepC
end
section
open StableMarriage
open scoped BigOperators
namespace StepC
variable {n : ℕ}
def aJ (p : ztP n) (μ ν : ztM n) : Prop:=
  ∀ m,p.manRank m (μ m) ≤ p.manRank m (ν m)
def am (p : ztP n) (μ : ztM n) : Prop:=
  IsStable p μ /\ ∀ ν,IsStable p ν->aJ p μ ν
end StepC
end
section
open scoped BigOperators
open StableMarriage
namespace StepC
variable {n : ℕ} {p : ztP n}
inductive aK (p : ztP n) :
    ztM n->List (Equiv.Perm (Fin n))->ztM n->Prop where
  | nil {μ : ztM n} (hμ : IsStable p μ) : aK p μ [] μ
  | cons {μ ν : ztM n} {ρ : Equiv.Perm (Fin n)} {rs : List (Equiv.Perm (Fin n))}
      (hμ : IsStable p μ) (hρ : ab p μ ρ)
      (rest : aK p (af μ ρ) rs ν) :
      aK p μ (ρ :: rs) ν
end StepC
end
section
open StableMarriage
namespace StepC
variable {n : ℕ} {p : ztP n}
structure ee (n : ℕ) where
  cycle : Equiv.Perm (Fin n)
  oldPartner : Fin n->Option (Fin n)
def bf (μ : ztM n) (ρ : Equiv.Perm (Fin n)) : ee n:=
  ⟨ρ,fun m ↦ if ρ m = m then none else some (μ m)⟩
def ap : ztM n->List (Equiv.Perm (Fin n))->List (ee n)
  | _,[] => []
  | μ,ρ :: rs => bf μ ρ :: ap (af μ ρ) rs
theorem cM {μ : ztM n} {ρ σ : Equiv.Perm (Fin n)}
    (pk : ∀ m,ρ m ≠ m->σ m = m) :
    bf (af μ σ) ρ = bf μ ρ:=by
  unfold bf
  congr 1
  funext m
  by_cases hm : ρ m = m
  · simp [hm]
  · simp [hm,pk m hm]
theorem aK.menWeaklyPrefer {μ ν : ztM n} {rs : List (Equiv.Perm (Fin n))}
    (h : aK p μ rs ν) : aJ p μ ν:=by
  induction h with
  | nil => exact fun _ ↦ le_rfl
  | @cons μ ν ρ rs hμ hρ rest ih => 
    intro m
    by_cases hm : ρ m = m
    · simpa only [eliminateRotation_apply,hm] using ih m
    · exact (hρ.manRank_lt_eliminate_of_moved hm).le.trans (ih m)
theorem ab.partner_ne_of_moved_of_rotationSequence {μ ν : ztM n}
    {ρ : Equiv.Perm (Fin n)} {rs : List (Equiv.Perm (Fin n))}
    (hρ : ab p μ ρ) (hpath : aK p (af μ ρ) rs ν)
    {m : Fin n} (hm : ρ m ≠ m) : μ m ≠ ν m:=
  fun he ↦ ((hρ.manRank_lt_eliminate_of_moved hm).trans_le
    (hpath.menWeaklyPrefer m)).ne (congrArg (p.manRank m) he)
end StepC
end
section
open StableMarriage
namespace StepC
variable {n : ℕ} {p : ztP n}
theorem aK.pull_rotation_to_front {μ ν : ztM n}
    {rs : List (Equiv.Perm (Fin n))} (hpath : aK p μ rs ν)
    {ρ : Equiv.Perm (Fin n)} (hρ : ab p μ ρ)
    {m : Fin n} (hm : ρ m ≠ m) (qA : μ m ≠ ν m) :
    ∃ ts,aK p (af μ ρ) ts ν /\
      (ap μ rs).Perm
        (bf μ ρ :: ap (af μ ρ) ts):=by
  classical
  induction hpath generalizing ρ with
  | nil _ => exact (qA rfl).elim
  | @cons μ ν σ rs hμ hσ oZ ih => 
    by_cases h : ρ = σ
    · subst σ
      exact ⟨rs,oZ,List.Perm.refl _⟩
    · have qA' : af μ σ m ≠ ν m:=by
        simpa only [eliminateRotation_apply,hρ.disjoint_moved hσ h m hm] using qA
      obtain ⟨ts,hts,hp⟩:=ih (hρ.persist_eliminate hσ h) hm qA'
      have hc:=hρ.eliminate_comm hσ h
      have hts' : aK p (af (af μ ρ) σ) ts ν:=
        hc.symm ▸ hts
      have hlρ:=cM (μ:=μ) (hρ.disjoint_moved hσ h)
      have sv : σ ≠ ρ:=Ne.symm h
      have hlσ:=cM (μ:=μ) (hσ.disjoint_moved hρ sv)
      refine ⟨σ :: ts,.cons (hρ.isStable_eliminate hμ) (hσ.persist_eliminate hρ sv) hts',?_⟩
      simp only [ap,hlσ,hc]
      rw [hlρ] at hp
      exact (List.Perm.cons _ hp).trans (List.Perm.swap _ _ _)
theorem aK.rotationLabels_perm {μ ν : ztM n}
    {rs ss : List (Equiv.Perm (Fin n))}
    (h : aK p μ rs ν) (h' : aK p μ ss ν) :
    (ap μ rs).Perm (ap μ ss):=by
  induction h generalizing ss with
  | nil _ => 
    cases h' with
    | nil _ => exact List.Perm.refl _
    | cons _ hσ oZ => 
      obtain ⟨m,hm,_⟩:=(ab.isCycle hσ)
      exact ((hσ.partner_ne_of_moved_of_rotationSequence oZ hm) rfl).elim
  | cons _ hρ oZ ih => 
    obtain ⟨m,hm,_⟩:=(ab.isCycle hρ)
    have qA:=hρ.partner_ne_of_moved_of_rotationSequence oZ hm
    obtain ⟨ts,hts,hp⟩:=h'.pull_rotation_to_front hρ hm qA
    exact (List.Perm.cons _ (ih hts)).trans hp.symm
end StepC
end
section
open StableMarriage
namespace StepC
variable {n : ℕ} {p : ztP n}
namespace aK
variable {μ ν τ : ztM n} {rs ss : List (Equiv.Perm (Fin n))}
theorem separating_prefix (h : aK p μ rs ν) {a b : ee n}
    (hne : a ≠ b) (ls : a ∈ ap μ rs \/ b ∈ ap μ rs) :
    ∃ τ ts,aK p μ ts τ /\
      ((a ∈ ap μ ts /\ b ∉ ap μ ts) \/
        (b ∈ ap μ ts /\ a ∉ ap μ ts)):=by
  classical
  induction h with
  | nil _ => exact (ls.elim (List.not_mem_nil ·) (List.not_mem_nil ·)).elim
  | @cons μ _ ρ _ hμ hρ _ ih => 
    have gD : aK p μ [ρ] (af μ ρ):=
      .cons hμ hρ (.nil (hρ.isStable_eliminate hμ))
    by_cases ha : bf μ ρ = a
    · exact ⟨_,_,gD,Or.inl (by simp [ap,ha,Ne.symm hne])⟩
    · by_cases hb : bf μ ρ = b
      · exact ⟨_,_,gD,Or.inr (by simp [ap,hb,hne])⟩
      · simp only [ap,List.mem_cons,Ne.symm ha,Ne.symm hb,false_or] at ls
        obtain ⟨τ,ts,hts,hsep⟩:=ih ls
        exact ⟨τ,ρ :: ts,.cons hμ hρ hts,by
          simpa only [ap,List.mem_cons,Ne.symm ha,Ne.symm hb,false_or]⟩
end aK
end StepC
end
section
open StableMarriage
namespace StepC
variable {n : ℕ} {p : ztP n} {μ₀ : ztM n}
def an (p : ztP n) (μ₀ : ztM n):=
  {r : ee n // ∃ ν rs,aK p μ₀ rs ν /\ r ∈ ap μ₀ rs}
instance : Finite (ee n):=
  Finite.of_injective (fun r : ee n ↦ (r.cycle,r.oldPartner)) (by
    intro a b h
    cases a
    cases b
    cases h
    rfl)
instance : Finite (an p μ₀):=
  Finite.of_injective Subtype.val Subtype.val_injective
def ac (p : ztP n) (μ₀ ν : ztM n) : Set (an p μ₀):=
  {r | ∃ rs,aK p μ₀ rs ν /\ r.val ∈ ap μ₀ rs}
theorem aK.mem_eliminatedRotations_iff {ν : ztM n}
    {rs : List (Equiv.Perm (Fin n))} (h : aK p μ₀ rs ν)
    {r : an p μ₀} :
    r ∈ ac p μ₀ ν ↔ r.val ∈ ap μ₀ rs:=
  ⟨fun ⟨_,hs,hr⟩ ↦ (hs.rotationLabels_perm h).mem_iff.mp hr,fun hr ↦ ⟨rs,h,hr⟩⟩
def an.IsPrerequisite (r s : an p μ₀) : Prop:=
  ∀ ν,s ∈ ac p μ₀ ν->r ∈ ac p μ₀ ν
instance : PartialOrder (an p μ₀) where
  le:=an.IsPrerequisite
  le_refl _ _ hr:=hr
  le_trans _ _ _ hrs hst ν ht:=hrs ν (hst ν ht)
  le_antisymm r s hrs hsr:=by
    classical
    apply Subtype.ext
    by_contra hne
    obtain ⟨ν,rs,h,hr⟩:=r.property
    obtain ⟨τ,ts,ht,hsep⟩:=h.separating_prefix hne (Or.inl hr)
    rcases hsep with ⟨hr',hs'⟩ | ⟨hs',hr'⟩
    · exact hs' (ht.mem_eliminatedRotations_iff.mp
        (hsr τ (ht.mem_eliminatedRotations_iff.mpr hr')))
    · exact hr' (ht.mem_eliminatedRotations_iff.mp
        (hrs τ (ht.mem_eliminatedRotations_iff.mpr hs')))
end StepC
end
section
open Set
open scoped BigOperators
namespace StepC
variable {ι : Type*} {J : Fs ι} {a : ι->ℝ} {A b : ℝ}
theorem nG (hb : 0 < b) (hA : 0 ≤ A) :
    (∫ z in (0 : ℝ)..1,(1 - b * z) ^ (A / b)) =
      (1 - (1 - b) ^ (1 + A / b)) / (A + b):=by
  have hr : 0 ≤ A / b:=div_nonneg hA hb.le
  have h:=intervalIntegral.mul_integral_comp_sub_mul (a:=0) (b:=1)
    (f:=fun x : ℝ ↦ x ^ (A / b)) b 1
  simp only [mul_one,mul_zero,sub_zero] at h
  rw [integral_rpow (Or.inl (by linarith : -1 < A / b)),Real.one_rpow,
    add_comm (A / b) 1] at h
  apply (eq_div_iff (by positivity : A + b ≠ 0)).2
  have h':=(eq_div_iff (by positivity : 1 + A / b ≠ 0)).1 h
  rw [show A + b = b * (1 + A / b) by field_simp; ring]
  linear_combination h'
theorem pc (hb : 0 < b) (hb1 : b ≤ 1)
    (ha : ∀ j ∈ J,a j ∈ Icc 0 b) (pT : ∑ j ∈ J,a j ≤ A) :
    (1 - (1 - b) ^ (1 + A / b)) / (A + b) ≤ scoreRowMass J a 0 1:=by
  have hA:=(Finset.sum_nonneg fun j hj ↦ (ha j hj).1).trans pT
  have hcont : Continuous fun t : ℝ ↦ (1 - b * t) ^ (A / b):=
    (continuous_const.sub (continuous_const.mul continuous_id)).rpow_const
      fun _ ↦ Or.inr (div_nonneg hA hb.le)
  rw [← nG hb hA]
  refine intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable _ _)
    ((kT J a).intervalIntegrable _ _) fun t ht ↦ ?_
  have hbt : b * t ≤ 1:=(mul_le_of_le_one_left ht.1 hb1).trans ht.2
  have rN:=sub_nonneg.mpr hbt
  have se (j) (hj : j ∈ J) : 0 ≤ a j / b:=div_nonneg (ha j hj).1 hb.le
  calc
    (1 - b * t) ^ (A / b) ≤ (1 - b * t) ^ ((∑ j ∈ J,a j) / b):=
      Real.rpow_le_rpow_of_exponent_ge' rN (sub_le_self _ (mul_nonneg hb.le ht.1))
        (div_nonneg (Finset.sum_nonneg fun j hj ↦ (ha j hj).1) hb.le)
        (div_le_div_of_nonneg_right pT hb.le)
    _ = ∏ j ∈ J,(1 - b * t) ^ (a j / b):=by
      rw [Finset.sum_div,Real.rpow_sum_of_nonneg rN se]
    _ ≤ scoreRowKernel J a t:=by
      refine Finset.prod_le_prod (fun j _ ↦ Real.rpow_nonneg rN _) fun j hj ↦ ?_
      have h:=rpow_one_add_le_one_add_mul_self (s:=-(b * t)) (by linarith only [hbt])
        (se j hj) ((div_le_one hb).mpr (ha j hj).2)
      rw [← sub_eq_add_neg] at h
      refine h.trans_eq ?_
      field_simp
      ring
theorem nl (ha : ∀ j ∈ J,a j ∈ Icc 0 1)
    (pT : ∑ j ∈ J,a j ≤ A) :
    1 / (1 + A) ≤ scoreRowMass J a 0 1:=by
  have hA:=(Finset.sum_nonneg fun j hj ↦ (ha j hj).1).trans pT
  simpa [Real.zero_rpow (by linarith only [hA] : 1 + A ≠ 0),add_comm A 1] using
    pc zero_lt_one le_rfl ha pT
end StepC
end
section
open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal
namespace StepC
section Measures
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α]
theorem qP (μ : Measure α) [IsProbabilityMeasure μ]
    {i j : ι} (hij : i ≠ j) {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (Measure.pi (fun _ : ι ↦ μ)) {x | x i ∈ A /\ x j ∈ B} = μ A * μ B:=by
  have h : iIndepFun (fun i (x : ι->α) ↦ x i) (Measure.pi (fun _ : ι ↦ μ)):=
    iIndepFun_pi (X:=fun _ : ι ↦ id) (fun _ ↦ measurable_id.aemeasurable)
  have hp:=(h.indepFun hij).measure_inter_preimage_eq_mul A B hA hB
  exact hp.trans (congrArg₂ (· * ·)
    ((measurePreserving_eval (fun _ : ι ↦ μ) i).measure_preimage hA.nullMeasurableSet)
    ((measurePreserving_eval (fun _ : ι ↦ μ) j).measure_preimage hB.nullMeasurableSet))
variable [Fintype α] [DiscreteMeasurableSpace α]
theorem jZ (μ : Measure α) [IsProbabilityMeasure μ]
    {i j : ι} (hij : i ≠ j) (F : α->Set α) :
    (Measure.pi (fun _ : ι ↦ μ)) {x | x j ∈ F (x i)} ≤
      ∑ a,μ {a} * μ (F a):=by
  have he : {x : ι->α | x j ∈ F (x i)} =
      ⋃ a : α,{x : ι->α | x i = a /\ x j ∈ F a}:=by
    ext x
    simp
  rw [he]
  refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  exact (qP μ hij (A:={a}) MeasurableSet.of_discrete
    (B:=F a) MeasurableSet.of_discrete).le
theorem nw (μ : Measure α) [IsProbabilityMeasure μ] :
    (Measure.pi (fun _ : ι ↦ μ)) {x | ¬ Function.Injective x} ≤
      ((Fintype.card ι).choose 2 : ℝ≥0∞) * ∑ a,(μ {a}) ^ 2:=by
  classical
  let sd:=(Finset.univ : Fs ι).powersetCard 2
  let C (s : ↥sd) : Set (ι->α):={x | ¬ Set.InjOn x (s.val : Set ι)}
  have fj : {x | ¬ Function.Injective x} ⊆ ⋃ s,C s:=by
    intro x hx
    obtain ⟨i,j,heq,hij⟩:=Function.not_injective_iff.mp hx
    have hm : {i,j} ∈ sd:=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Finset.card_pair hij⟩
    refine Set.mem_iUnion.mpr ⟨⟨{i,j},hm⟩,?_⟩
    change ¬ Set.InjOn x (↑({i,j} : Fs ι))
    rw [Finset.coe_pair,Set.injOn_pair]
    exact fun h ↦ hij (h heq)
  calc
    _ ≤ ∑ s,(Measure.pi (fun _ : ι ↦ μ)) (C s):=
      (measure_mono fj).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _ : ↥sd,∑ a,(μ {a}) ^ 2:=by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      obtain ⟨i,j,hij,hs⟩:=
        Finset.card_eq_two.mp (Finset.mem_powersetCard.mp s.property).2
      have he : C s = {x : ι->α | x j ∈ ({x i} : Set α)}:=by
        ext x
        simp [C,hs,hij,eq_comm]
      rw [he]
      simpa only [pow_two] using jZ μ hij (fun a ↦ {a})
    _ = _:=by simp [sd,Finset.card_powersetCard,nsmul_eq_mul]
def ga (A : Set α) (F : α->Set α) (e : ι->ι) : Set (ι->α):=
  {x | Function.Injective x /\ (∀ i,x i ∉ A) /\ ∀ i,x (e i) ∉ F (x i)}
theorem oC (μ : Measure α) [IsProbabilityMeasure μ]
    (A : Set α) (F : α->Set α) (e : ι->ι) (he : ∀ i,e i ≠ i)
    (η : ℝ≥0∞) (hη : ∀ a,μ (F a) ≤ η) :
    1 - (((Fintype.card ι).choose 2 : ℝ≥0∞) * (∑ a,(μ {a}) ^ 2) +
        (Fintype.card ι : ℝ≥0∞) * μ A + (Fintype.card ι : ℝ≥0∞) * η) ≤
      (Measure.pi (fun _ : ι ↦ μ)) (ga A F e):=by
  classical
  let ν:=Measure.pi (fun _ : ι ↦ μ)
  let C : Set (ι->α):={x | ¬ Function.Injective x}
  let P : Set (ι->α):=⋃ i,{x | x i ∈ A}
  let M : Set (ι->α):=⋃ i,{x | x (e i) ∈ F (x i)}
  have sJ : (ga A F e)ᶜ = C ∪ P ∪ M:=by
    ext x
    simp only [ga,Set.mem_compl_iff,Set.mem_ofPred_eq,Set.mem_union,C,P,M,
      Set.mem_iUnion,not_and_or,not_forall,not_not,or_assoc]
  have hP : ν P ≤ (Fintype.card ι : ℝ≥0∞) * μ A:=by
    calc
      _ ≤ ∑ i : ι,ν {x | x i ∈ A}:=measure_iUnion_fintype_le _ _
      _ = ∑ _ : ι,μ A:=Finset.sum_congr rfl fun i _ ↦
        (measurePreserving_eval (fun _ : ι ↦ μ) i).measure_preimage
          MeasurableSet.of_discrete.nullMeasurableSet
      _ = _:=by simp [nsmul_eq_mul]
  have hM : ν M ≤ (Fintype.card ι : ℝ≥0∞) * η:=by
    calc
      _ ≤ ∑ i : ι,ν {x | x (e i) ∈ F (x i)}:=measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ : ι,η:=by
        refine Finset.sum_le_sum fun i _ ↦
          (jZ μ (he i).symm F).trans ?_
        calc
          _ ≤ ∑ a,μ {a} * η:=Finset.sum_le_sum fun a _ ↦ mul_le_mul_right (hη a) _
          _ = _:=by rw [← Finset.sum_mul]; simp
      _ = _:=by simp [nsmul_eq_mul]
  have rh : ν (ga A F e) = 1 - ν (ga A F e)ᶜ:=by
    rw [← (measure_univ : ν univ = 1),← measure_compl
      MeasurableSet.of_discrete (measure_ne_top ν _),compl_compl]
  rw [← show ν (ga A F e) = _ from rfl,rh,sJ]
  apply tsub_le_tsub_left
  exact (measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add (nw μ) hP)) hM)
omit [Fintype α] in
theorem nx (μ : Measure α) [IsProbabilityMeasure μ]
    (S : Fs (ι->α)) :
    (Measure.pi (fun _ : ι ↦ μ)) (S : Set (ι->α)) = ∑ x ∈ S,∏ i,μ {x i}:=by
  rw [← sum_measure_singleton]
  simp only [Measure.pi_singleton]
end Measures
open scoped Classical in
theorem nh {ι α : Type*} [Fintype ι] [Fintype α]
    (r : α->ℝ≥0∞) (hr : ∑ a,r a = 1) (A : Fs α) (F : α->Fs α)
    (e : ι->ι) (he : ∀ i,e i ≠ i) (η : ℝ≥0∞)
    (hη : ∀ a,∑ b ∈ F a,r b ≤ η) :
    1 - (((Fintype.card ι).choose 2 : ℝ≥0∞) * (∑ a,(r a) ^ 2) +
        (Fintype.card ι : ℝ≥0∞) * (∑ a ∈ A,r a) + (Fintype.card ι : ℝ≥0∞) * η) ≤
      ∑ x ∈ Finset.univ.filter (fun x ↦ x ∈ ga (A : Set α) (fun a ↦ ↑(F a)) e),
        ∏ i,r (x i):=by
  classical
  let : MeasurableSpace α:=⊤
  let : DiscreteMeasurableSpace α:=⟨fun _ ↦ trivial⟩
  let μ:=(PMF.ofFintype r hr).toMeasure
  let G:=ga (A : Set α) (fun a ↦ ↑(F a)) e
  let S:=Finset.univ.filter (fun x ↦ x ∈ G)
  have hS : (S : Set (ι->α)) = G:=by simp [S]
  have rr (s : Fs α) : μ (s : Set α) = ∑ a ∈ s,r a:=
    (PMF.ofFintype r hr).toMeasure_apply_finset s
  have hatom (a : α) : μ {a} = r a:=
    (PMF.ofFintype r hr).toMeasure_apply_singleton a MeasurableSet.of_discrete
  have hg:=oC μ (A : Set α) (fun a ↦ ↑(F a)) e he η
    (fun a ↦ (rr (F a)).symm ▸ hη a)
  change _ ≤ (Measure.pi (fun _ : ι ↦ μ)) G at hg
  rw [← hS,nx μ S,rr A] at hg
  simpa only [hatom] using hg
end StepC
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepC
open scoped Classical in
noncomputable def eS {n : ℕ} (k : ℕ)
    (A : Fs (Fin n)) (F : Fin n->Fs (Fin n)) : Fs (Equiv.Perm (Fin n)):=
  Finset.univ.filter fun σ ↦ σ.support.card = k /\
    ∀ i ∈ σ.support,i ∉ A /\ σ i ∉ F i
noncomputable def gQ {n : ℕ} (μ : ztM n)
    (aQ : ad n->Bool) (i : Fin n) : Fs (Fin n):=by
  classical
  exact Finset.univ.filter fun j ↦ ¬ ∃ q : cp aQ (μ.symm i),
    q.val.val.val.1 = μ.symm j
end StepC
end
section
namespace StepC
variable {α : Type*} [PartialOrder α]
def dC (r : α) : LowerSet α:=
  ⟨(Set.Ici r)ᶜ,fun _ _ hst ht hrs ↦ ht (hrs.trans hst)⟩
@[simp] theorem mem_singletonAnchorIdeal {r s : α} :
    s ∈ dC r ↔ ¬ r ≤ s:=
  Iff.rfl
end StepC
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepC
def px {α : Type} {S : Fs α} {Q : α->Prop} (_ : ∀ {σ},σ ∈ S ↔ Q σ):=S
noncomputable def f0 {n : ℕ} (S : Fs (ztM n))
    (p : ztP n) (μ ρ : ztM n) : Fs (ztM n):=
  px (@MarkedLP.mem_compatibleReversePermutations n S p μ ρ)
noncomputable def eZ {n : ℕ} (μ ρ : ztM n)
    (aQ : ad n->Bool) (k : ℕ) (p : ztP n) : Fs (ztM n):=
  f0
    (eS k (ρ.support.map μ.toEmbedding)
      (gQ μ aQ)) p μ ρ
end StepC
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepC
def du {n : ℕ} (x : aa n) (μ : ztM n)
    (w j : Fin n) : ℝ:=x (.inr w) j - x (.inr w) (μ.symm w)
noncomputable def d4 (n : ℕ) (X : ℝ) : ℝ:=16 * Real.log (n : ℝ) / X
end StepC
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepC
def gk (L : ℕ) (T : Ms ℕ) : Prop:=
  (3 / 2 : ℝ) * Real.log (L : ℝ) < ((T.filter (· ≤ L)).card : ℝ)
def bV {n : ℕ} (x : aa n) (μ σ : ztM n)
    (t : ℝ) : Prop:=
  ∀ w ∈ σ.support,du x μ w (μ.symm (σ w)) ≤ t
noncomputable def e6 {n : ℕ} (μ ρ : ztM n)
    (aQ : ad n->Bool) (k L : ℕ) (t : ℝ) (x : aa n) :
    Fs (ztM n):=by
  classical
  exact (eZ μ ρ aQ k (au x)).filter fun σ ↦
    (¬ gk L σ.cycleType) /\ bV x μ σ t
end StepC
end
section
open scoped BigOperators ENNReal
namespace StepC
theorem oN (k L : ℕ) (hL : 2 ≤ L) :
    (∑ j ∈ Finset.Icc 2 (min L k),(1 : ℝ) / j) ≤ Real.log (L : ℝ):=by
  have h₁ : 1 ∈ Finset.Icc 1 L:=Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have he : (Finset.Icc 1 L).erase 1 = Finset.Icc 2 L:=by
    ext j
    simp only [Finset.mem_erase,Finset.mem_Icc]
    omega
  have hh:=harmonic_le_one_add_log L
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  rw [← Finset.sum_erase_add (Finset.Icc 1 L) (fun j ↦ (j : ℝ)⁻¹) h₁,he,
    Nat.cast_one,inv_one] at hh
  calc
    _ ≤ ∑ j ∈ Finset.Icc 2 L,(1 : ℝ) / j:=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
          (Finset.mem_Icc.mp hj).2.trans (min_le_left _ _)⟩)
        (fun j _ _ ↦ by positivity)
    _ ≤ _:=by
      simp only [one_div]
      linarith only [hh]
end StepC
end
section
open Equiv Equiv.Perm
open scoped BigOperators
namespace StepC
variable {α : Type*} [Fintype α] [DecidableEq α]
def bk (L : ℕ) (σ : Perm α) : ℕ:=
  (σ.cycleType.filter (· ≤ L)).card
abbrev dJ (c : Perm α):={x : α // x ∉ c.support}
theorem lN (c : Perm α)
    (τ : Perm (dJ c)) : Disjoint τ.ofSubtype c:=by
  intro x
  by_cases hx : x ∈ c.support
  · exact Or.inl (ofSubtype_apply_of_not_mem τ (not_not_intro hx))
  · exact Or.inr (notMem_support.mp hx)
theorem jQ (c : Perm α) (hc : c.IsCycle)
    (τ : Perm (dJ c)) : c ∈ (τ.ofSubtype * c).cycleFactorsFinset:=by
  rw [(lN c τ).cycleFactorsFinset_mul_eq_union,
    hc.cycleFactorsFinset_eq_singleton]
  exact Finset.mem_union_right _ (Finset.mem_singleton_self c)
theorem pe {c g : Perm α} (h : c ∈ g.cycleFactorsFinset) :
    (g * c⁻¹).support ≤ c.supportᶜ:=by
  intro x hx
  exact Finset.mem_compl.mpr fun hxc ↦
    Finset.disjoint_left.mp (disjoint_mul_inv_of_mem_cycleFactorsFinset h).disjoint_support hx hxc
noncomputable def markedCycleEquivComplement (c : Perm α) (hc : c.IsCycle) :
    {g : Perm α // c ∈ g.cycleFactorsFinset} ≃ Perm (dJ c):=
  (Equiv.ofBijective
    (fun τ : Perm (dJ c) ↦ ⟨τ.ofSubtype * c,
      jQ c hc τ⟩)
    ⟨fun _ _ h ↦ ofSubtype_injective (mul_right_cancel (congrArg Subtype.val h)),
      fun g ↦ by
        have hs:=pe g.property
        let τ : Perm (dJ c):=
          (g.val * c⁻¹).subtypePerm (fun x ↦ by
            simpa only [Finset.mem_compl] using isInvariant_of_support_le hs x)
        have hτ : τ.ofSubtype = g.val * c⁻¹:=
          ofSubtype_subtypePerm _ (fun x hx ↦
            Finset.mem_compl.mp (hs (mem_support.mpr hx)))
        refine ⟨τ,Subtype.ext ?_⟩
        change τ.ofSubtype * c = g.val
        rw [hτ,inv_mul_cancel_right]⟩).symm
theorem oq {A : Type*} [AddCommMonoid A]
    (c : Perm α) (hc : c.IsCycle) (F : Ms ℕ->A) :
    (∑ g ∈ Finset.univ.filter (fun g : Perm α ↦ c ∈ g.cycleFactorsFinset),
      F (g * c⁻¹).cycleType) =
      ∑ τ : Perm (dJ c),F τ.cycleType:=by
  classical
  rw [Finset.sum_subtype (p:=fun g : Perm α ↦ c ∈ g.cycleFactorsFinset) _ (by simp)]
  let e:=(markedCycleEquivComplement c hc).symm
  symm
  refine Fintype.sum_equiv e _ _ fun τ ↦ ?_
  change F τ.cycleType = F ((τ.ofSubtype * c) * c⁻¹).cycleType
  rw [mul_inv_cancel_right,cycleType_ofSubtype]
open scoped Classical in
theorem jU {A : Type*} [AddCommMonoid A]
    (Q : ℕ->Prop) [DecidablePred Q] (F : Ms ℕ->A) :
    (∑ g : Perm α,∑ c ∈ g.cycleFactorsFinset.filter (fun c ↦ Q c.support.card),
      F (g * c⁻¹).cycleType) =
    ∑ c ∈ Finset.univ.filter (fun c : Perm α ↦ c.IsCycle /\ Q c.support.card),
      ∑ τ : Perm (dJ c),F τ.cycleType:=by
  classical
  calc
    _ = ∑ g : Perm α,∑ c : Perm α,
        if c ∈ g.cycleFactorsFinset /\ Q c.support.card then F (g * c⁻¹).cycleType else 0:=by
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [← Finset.sum_filter]
      congr 1
      ext c
      simp
    _ = ∑ c : Perm α,∑ g : Perm α,
        if c ∈ g.cycleFactorsFinset /\ Q c.support.card then F (g * c⁻¹).cycleType else 0:=
      Finset.sum_comm
    _ = _:=by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc : c.IsCycle /\ Q c.support.card
      · rw [if_pos hc]
        simp only [hc.2,and_true]
        rw [← Finset.sum_filter]
        exact oq c hc.1 F
      · rw [if_neg hc]
        refine Finset.sum_eq_zero fun g _ ↦ if_neg fun hg ↦ ?_
        exact hc ⟨(mem_cycleFactorsFinset_iff.mp hg.1).1,hg.2⟩
theorem lP (L : ℕ) (g : Perm α) :
    bk L g = (g.cycleFactorsFinset.filter (fun c ↦ c.support.card ≤ L)).card:=by
  simp only [bk,Equiv.Perm.cycleType,Multiset.filter_map,Multiset.card_map]
  rfl
theorem nC (c : Perm α) :
    Fintype.card (dJ c) = Fintype.card α - c.support.card:=by
  rw [← Finset.card_compl,← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ Finset.mem_compl.symm)
open scoped Classical in
theorem eO (L : ℕ) :
    (∑ g : Perm α,(bk L g : ℝ)) =
      ∑ c ∈ Finset.univ.filter (fun c : Perm α ↦ c.IsCycle /\ c.support.card ≤ L),
        (Nat.factorial (Fintype.card α - c.support.card) : ℝ):=by
  convert jU (α:=α) (· ≤ L) (fun _ ↦ (1 : ℝ)) using 1
  · refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp [lP]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Fintype.card_perm,
      nC]
open scoped Classical in
theorem mj (j : ℕ) (hj₂ : 2 ≤ j) (hjk : j ≤ Fintype.card α) :
    (∑ c ∈ Finset.univ.filter (fun c : Perm α ↦ c.IsCycle /\ c.support.card = j),
      (Nat.factorial (Fintype.card α - c.support.card) : ℝ)) =
      (Nat.factorial (Fintype.card α) : ℝ) * (1 / (j : ℝ)):=by
  let s:=Finset.univ.filter (fun c : Perm α ↦ c.IsCycle /\ c.support.card = j)
  change ∑ c ∈ s,_ = _
  have hs (c : Perm α) (hc : c ∈ s) : c.support.card = j:=(Finset.mem_filter.mp hc).2.2
  have he : s = Finset.univ.filter (fun c : Perm α ↦ c.cycleType = {j}):=by
    ext c
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hc,hj⟩
      rw [hc.cycleType,hj]
    · intro h
      have hc : c.IsCycle:=card_cycleType_eq_one.mp (by rw [h]; simp)
      rw [hc.cycleType,Multiset.singleton_inj] at h
      exact ⟨hc,h⟩
  have hm : s.card * (Nat.factorial (Fintype.card α - j) * j) =
      Nat.factorial (Fintype.card α):=by
    rw [he]
    simpa [hjk,hj₂] using card_of_cycleType_mul_eq α ({j} : Ms ℕ)
  have hmR : (s.card : ℝ) * ((Nat.factorial (Fintype.card α - j) : ℝ) * (j : ℝ)) =
      (Nat.factorial (Fintype.card α) : ℝ):=by exact_mod_cast hm
  have hjR : (j : ℝ) ≠ 0:=by exact_mod_cast (show j ≠ 0 by omega)
  calc
    _ = ∑ _ ∈ s,(Nat.factorial (Fintype.card α - j) : ℝ):=
      Finset.sum_congr rfl fun c hc ↦ by rw [hs c hc]
    _ = _:=by
      rw [Finset.sum_const,nsmul_eq_mul,mul_one_div,eq_div_iff hjR,mul_assoc]
      exact hmR
theorem fY (L : ℕ) :
    (∑ g : Perm α,(bk L g : ℝ)) =
      (Nat.factorial (Fintype.card α) : ℝ) *
        ∑ j ∈ Finset.Icc 2 (min L (Fintype.card α)),(1 : ℝ) / j:=by
  classical
  let s:=Finset.univ.filter (fun c : Perm α ↦ c.IsCycle /\ c.support.card ≤ L)
  let t:=Finset.Icc 2 (min L (Fintype.card α))
  have hmaps (c : Perm α) (hc : c ∈ s) : c.support.card ∈ t:=by
    obtain ⟨qB,hL⟩:=(Finset.mem_filter.mp hc).2
    exact Finset.mem_Icc.mpr ⟨qB.two_le_card_support,le_min hL (Finset.card_le_univ _)⟩
  rw [eO]
  change (∑ c ∈ s,(Nat.factorial (Fintype.card α - c.support.card) : ℝ)) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj₂,hmin⟩:=Finset.mem_Icc.mp hj
  have hjk : j ≤ Fintype.card α:=hmin.trans (min_le_right _ _)
  have hjL : j ≤ L:=hmin.trans (min_le_left _ _)
  have sa : s.filter (fun c ↦ c.support.card = j) =
      Finset.univ.filter (fun c : Perm α ↦ c.IsCycle /\ c.support.card = j):=by
    ext c
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨hc,_⟩,h⟩
      exact ⟨hc,h⟩
    · rintro ⟨hc,rfl⟩
      exact ⟨⟨hc,hjL⟩,rfl⟩
  rw [sa]
  exact mj (α:=α) j hj₂ hjk
theorem qk (k L : ℕ) :
    (∑ g : Perm (Fin k),(bk L g : ℝ)) =
      (Nat.factorial k : ℝ) * ∑ j ∈ Finset.Icc 2 (min L k),(1 : ℝ) / j:=by
  simpa only [Fintype.card_fin] using fY (α:=Fin k) L
theorem pF {g c : Perm α} {L : ℕ}
    (hc : c ∈ g.cycleFactorsFinset) (hL : c.support.card ≤ L) :
    (bk L (g * c⁻¹) : ℝ) = (bk L g : ℝ) - 1:=by
  have hd:=(disjoint_mul_inv_of_mem_cycleFactorsFinset hc).cycleType_mul
  rw [inv_mul_cancel_right,(mem_cycleFactorsFinset_iff.mp hc).1.cycleType] at hd
  have heq : bk L g = bk L (g * c⁻¹) + 1:=by
    simp [bk,hd,Multiset.filter_add,Multiset.filter_singleton,hL]
  rw [heq,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
open scoped Classical in
theorem je (L : ℕ) :
    (∑ g : Perm α,(bk L g : ℝ) * ((bk L g : ℝ) - 1)) =
      ∑ c ∈ Finset.univ.filter (fun c : Perm α ↦ c.IsCycle /\ c.support.card ≤ L),
        ∑ τ : Perm (dJ c),(bk L τ : ℝ):=by
  calc
    _ = ∑ g : Perm α,∑ c ∈ g.cycleFactorsFinset.filter (fun c ↦ c.support.card ≤ L),
        (bk L (g * c⁻¹) : ℝ):=by
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hconst : ∀ c ∈ g.cycleFactorsFinset.filter (fun c ↦ c.support.card ≤ L),
          (bk L (g * c⁻¹) : ℝ) = (bk L g : ℝ) - 1:=by
        intro c hc
        obtain ⟨hcg,hcL⟩:=Finset.mem_filter.mp hc
        exact pF hcg hcL
      rw [Finset.sum_congr rfl hconst,Finset.sum_const,nsmul_eq_mul,← lP]
    _ = _:=jU (· ≤ L) (fun t ↦ ((t.filter (· ≤ L)).card : ℝ))
theorem pt (L k k' : ℕ) (h : k ≤ k') :
    (∑ j ∈ Finset.Icc 2 (min L k),(1 : ℝ) / j) ≤
      ∑ j ∈ Finset.Icc 2 (min L k'),(1 : ℝ) / j:=by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    obtain ⟨h₂,hjmax⟩:=Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨h₂,hjmax.trans (min_le_min_left L h)⟩
  · intro j _ _
    positivity
theorem nY (L : ℕ) :
    (∑ g : Perm α,(bk L g : ℝ) * ((bk L g : ℝ) - 1)) ≤
      (Nat.factorial (Fintype.card α) : ℝ) *
        (∑ j ∈ Finset.Icc 2 (min L (Fintype.card α)),(1 : ℝ) / j) ^ 2:=by
  classical
  let s:=Finset.univ.filter (fun c : Perm α ↦ c.IsCycle /\ c.support.card ≤ L)
  let H : ℝ:=∑ j ∈ Finset.Icc 2 (min L (Fintype.card α)),(1 : ℝ) / j
  rw [je]
  change (∑ c ∈ s,∑ τ : Perm (dJ c),(bk L τ : ℝ)) ≤
    (Nat.factorial (Fintype.card α) : ℝ) * H ^ 2
  calc
    _ ≤ ∑ c ∈ s,(Nat.factorial (Fintype.card α - c.support.card) : ℝ) * H:=by
      refine Finset.sum_le_sum fun c _ ↦ ?_
      rw [fY,nC]
      exact mul_le_mul_of_nonneg_left (pt L _ _ (Nat.sub_le _ _)) (by positivity)
    _ = _:=by
      rw [← Finset.sum_mul,← eO (α:=α) L,
        fY]
      change (Nat.factorial (Fintype.card α) : ℝ) * H * H = _
      rw [pow_two,mul_assoc]
theorem lA (k L : ℕ) :
    (∑ g : Perm (Fin k),(bk L g : ℝ) * ((bk L g : ℝ) - 1)) ≤
      (Nat.factorial k : ℝ) * (∑ j ∈ Finset.Icc 2 (min L k),(1 : ℝ) / j) ^ 2:=by
  simpa only [Fintype.card_fin] using nY (α:=Fin k) L
end StepC
end
section
open StableMarriage
open scoped BigOperators
namespace StepC
variable {n : ℕ} {p : ztP n} {μ₀ : ztM n} {hopt : am p μ₀}
  {K : ℕ} {r : an p μ₀}
end StepC
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepC
variable {n : ℕ} {x : aa n} {μ₀ : ztM n}
  {hopt : am (au x) μ₀} {K : ℕ}
  {r : an (au x) μ₀}
end StepC
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepC
def eb {n : ℕ} (d : al n) : ℝ:=
  ∑ i,(aL d i).1
namespace ReverseMaskGeometry
variable {n : ℕ} {d : al n} {aQ : ad n->Bool}
  {μ ρ : ztM n} {s u p : ℝ}
end ReverseMaskGeometry
end StepC
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepC
def cm {n : ℕ} (d : al n) : ℝ:=
  ∑ i,(aL d i).2
def mT (n : ℕ) : Set (al n):=
  {d | let X:=eb d
       let Y:=cm d
       (∀ i,(aL d i).1 ∈ Ico 0 1 /\ (aL d i).2 ∈ Ico 0 1) /\
       2 ≤ Y /\ Y ≤ (n : ℝ) ^ (2 / 5 : ℝ) /\ (n : ℝ) / 128 ≤ X * Y /\
       (∀ i,(aL d i).2 / Y ≤ 12 * Real.log n / n) /\
       ∀ i,(aL d i).1 ≤ 8 * Real.log n / (Y - 1)}
end StepC
end
section
open scoped BigOperators Classical
namespace StepC
def cr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι->Option ι) (σ : Equiv.Perm ι) : Prop:=
  σ.IsCycle /\ ∀ i ∈ σ.support,f i = some (σ i)
end StepC
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepC
noncomputable def normalizedStableScoreRowLaw {n : ℕ}
    (d : al n) (i : Fin n) :
    Measure ({j : Fin n // i ≠ j}->ℝ × ℝ):=
  (stableScoreRowLaw d i univ)⁻¹ • stableScoreRowLaw d i
theorem kI {n : ℕ} (μ : ztM n) (x : aa n)
    (ht : ∀ row,Function.Injective (x row))
    (i : Fin n) (j : {j : Fin n // i ≠ j})
    (h : ex n (aw μ x).2 i ∈
      aZ (aw μ x).1 i j) :
    a4 (au x) μ i (μ j.val):=by
  have pB (a : {a : Fin n // i ≠ a}) :
      ex n (aw μ x).2 i a =
        (x (.inl i) (μ a.val),x (.inr (μ a.val)) i):=
    bZ μ x ⟨(i,a.val),a.property⟩
  simp only [aZ,Set.mem_ofPred_eq,pB,bq] at h
  have qU (w w' : Fin n) : (au x).manRank i w < (au x).manRank i w'
      ↔ x (.inl i) w < x (.inl i) w':=
    aW (ht (.inl i)) w w'
  have ra (w m m' : Fin n) :
      (au x).womanRank w m < (au x).womanRank w m'
        ↔ x (.inr w) m < x (.inr w) m':=
    aW (ht (.inr w)) m m'
  refine (a4.mk (⟨(qU _ _).2 h.1,?_⟩) (?_))
  · simpa only [Equiv.symm_apply_apply] using (ra (μ j.val) i j.val).2 h.2.1
  · intro w hw
    apply le_of_not_gt
    intro hlt
    have hi : i ≠ μ.symm w:=by
      intro hi
      have heq : μ i = w:=by rw [hi,Equiv.apply_symm_apply]
      exact (ne_of_lt hw.1) (congrArg ((au x).manRank i) heq)
    let k : {k : Fin n // i ≠ k}:=⟨μ.symm w,hi⟩
    have hk : k ≠ j:=by
      intro heq
      have hwj : w = μ j.val:=by
        have hval:=congrArg (fun k : {k : Fin n // i ≠ k} ↦ μ k.val) heq
        simpa only [k,Equiv.apply_symm_apply] using hval
      exact (ne_of_lt hlt) (congrArg ((au x).manRank i) hwj)
    have hlt' : x (.inl i) w < x (.inl i) (μ j.val):=(qU _ _).1 hlt
    have hel' : x (.inr w) i < x (.inr w) (μ.symm w):=(ra _ _ _).1 hw.2
    exact h.2.2 ⟨k,hk⟩ (by simpa only [k,Equiv.apply_symm_apply] using And.intro hlt' hel')
end StepC
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepC
def ct {n : ℕ} (d : al n) (i : Fin n)
    (j : {j : Fin n // i ≠ j}) : Set ({j : Fin n // i ≠ j}->ℝ × ℝ):=
  aZ d i j ∩ ⋂ k : {k : {k : Fin n // i ≠ k} // k ≠ j},
    (aZ d i k.val)ᶜ
theorem eX {n : ℕ} (d : al n)
    (i : Fin n) (j : {j : Fin n // i ≠ j}) :
    MeasurableSet (ct d i j):=
  (fT d i j).inter
    (MeasurableSet.iInter fun k ↦ (fT d i k.val).compl)
theorem kl {n : ℕ} {d : al n}
    {i : Fin n} {r : {j : Fin n // i ≠ j}->ℝ × ℝ} {j : {j : Fin n // i ≠ j}}
    (hj : r ∈ aZ d i j)
    (huniq : ∀ k,r ∈ aZ d i k->k = j) :
    r ∈ ct d i j:=
  ⟨hj,Set.mem_iInter.mpr fun k hk ↦ k.property (huniq k.val hk)⟩
theorem lg {n : ℕ} {d : al n}
    {i : Fin n} {r : {j : Fin n // i ≠ j}->ℝ × ℝ} {j k : {j : Fin n // i ≠ j}}
    (hj : r ∈ ct d i j)
    (hk : r ∈ aZ d i k) : k = j:=by
  by_contra hne
  exact (Set.mem_iInter.mp hj.2 ⟨k,hne⟩) hk
noncomputable def c9 {n : ℕ} (d : al n) (i : Fin n)
    (r : {j : Fin n // i ≠ j}->ℝ × ℝ) : Option (Fin n):=by
  classical
  exact if h : ∃ j,r ∈ ct d i j then some h.choose.val else none
theorem fb {n : ℕ} (d : al n)
    (i : Fin n) (r : {j : Fin n // i ≠ j}->ℝ × ℝ) (j : {j : Fin n // i ≠ j}) :
    c9 d i r = some j.val ↔ r ∈ ct d i j:=by
  classical
  unfold c9
  split
  · rename_i h
    constructor
    · intro he
      have hej : h.choose = j:=Subtype.ext (Option.some.inj he)
      simpa only [hej] using h.choose_spec
    · intro hj
      rw [lg hj h.choose_spec.1]
  · rename_i h
    constructor
    · intro he
      cases he
    · exact fun hj ↦ (h ⟨j,hj⟩).elim
theorem lb {n : ℕ} (d : al n) (i : Fin n)
    (r : {j : Fin n // i ≠ j}->ℝ × ℝ) : c9 d i r ≠ some i:=by
  classical
  unfold c9
  split
  · rename_i h
    exact fun he ↦ h.choose.property (Option.some.inj he).symm
  · intro he
    cases he
theorem dh {n : ℕ} [MeasurableSpace (Option (Fin n))]
    (d : al n) (i : Fin n) : Measurable (c9 d i):=by
  apply measurable_to_countable'
  intro o
  cases o with
  | none => 
    have rH : c9 d i ⁻¹' {none} =
        (⋃ j,ct d i j)ᶜ:=by
      classical
      ext r
      simp only [mem_preimage,mem_singleton_iff,mem_compl_iff,mem_iUnion]
      unfold c9
      split <;> simp_all
    rw [rH]
    exact (MeasurableSet.iUnion (eX d i)).compl
  | some j => 
    by_cases hj : i = j
    · subst j
      have rH : c9 d i ⁻¹' {some i} = ∅:=
        eq_empty_iff_forall_notMem.mpr fun r ↦ lb d i r
      rw [rH]
      exact MeasurableSet.empty
    · have rH : c9 d i ⁻¹' {some j} =
          ct d i ⟨j,hj⟩:=
        Set.ext fun r ↦ fb d i r ⟨j,hj⟩
      rw [rH]
      exact eX d i ⟨j,hj⟩
theorem jf {n : ℕ} {d : al n}
    {i : Fin n} {r : {j : Fin n // i ≠ j}->ℝ × ℝ}
    (qz : Function.Injective (fun k ↦ (r k).1))
    {j k : {j : Fin n // i ≠ j}} (hj : r ∈ aZ d i j)
    (hk : r ∈ aZ d i k) : k = j:=by
  by_contra hne
  have hle : (r j).1 ≤ (r k).1:=
    le_of_not_gt fun h ↦ hj.2.2 ⟨k,hne⟩ ⟨h,hk.2.1⟩
  have hge : (r k).1 ≤ (r j).1:=
    le_of_not_gt fun h ↦ hk.2.2 ⟨j,fun e ↦ hne e.symm⟩ ⟨h,hj.2.1⟩
  exact hne (qz (le_antisymm hge hle))
theorem gg {n : ℕ} (d : al n)
    (i : Fin n) (r : {j : Fin n // i ≠ j}->ℝ × ℝ) (j : {j : Fin n // i ≠ j})
    (qz : Function.Injective (fun k ↦ (r k).1)) :
    c9 d i r = some j.val ↔ r ∈ aZ d i j:=
  (fb d i r j).trans
    ⟨fun h ↦ h.1,fun hj ↦ kl hj fun _ hk ↦
      jf qz hj hk⟩
theorem nS (ι : Type*) [Fintype ι] :
    ∀ᵐ x ∂(Measure.pi fun _ : ι ↦ a1),Function.Injective (x : ι->ℝ):=by
  let e : ι ≃ Fin (Fintype.card ι):=Fintype.equivFin ι
  have rJ:=measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ a1) e
  filter_upwards [rJ.quasiMeasurePreserving.ae
    (kP a1 (Fintype.card ι))] with x hx
  intro i j hij
  apply e.injective
  apply hx
  simpa only [MeasurableEquiv.piCongrLeft_apply_apply] using hij
theorem iR {n : ℕ}
    (d : al n) (i : Fin n) :
    ∀ᵐ r ∂normalizedStableScoreRowLaw d i,
      Function.Injective (fun k ↦ (r k).1):=by
  let ι:={j : Fin n // i ≠ j}
  let ν:=Measure.pi fun _ : ι ↦ b7
  have hm : Measure.map Prod.fst b7 = a1:=by
    simp [b7]
  have rV : ν.map (fun (r : ι->ℝ × ℝ) k ↦ (r k).1) =
      Measure.pi fun _ : ι ↦ a1:=by
    unfold ν
    rw [Measure.pi_map_pi (fun _ ↦ measurable_fst.aemeasurable)]
    simp only [hm]
  have rJ : MeasurePreserving (fun (r : ι->ℝ × ℝ) k ↦ (r k).1) ν
      (Measure.pi fun _ : ι ↦ a1):=
    ⟨measurable_pi_iff.2 fun k ↦ measurable_fst.comp (measurable_pi_apply k),rV⟩
  have hν : ∀ᵐ r ∂ν,Function.Injective (fun k ↦ (r k).1):=
    rJ.quasiMeasurePreserving.ae (nS ι)
  have fj : stableScoreRowLaw d i ≤ ν:=by
    rw [stableScoreRowLaw,← Measure.restrict_pi_pi]
    exact Measure.restrict_le_self
  exact (Measure.smul_absolutelyContinuous.trans
    (Measure.absolutelyContinuous_of_le fj)).ae_le hν
end StepC
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepC
def bR {n : ℕ} (p : ztP n) (μ σ : ztM n) : Prop:=
  ab p μ σ /\ ∀ τ,ab p μ τ->τ = σ
end StepC
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepC
variable {n : ℕ}
noncomputable def b3 (μ ρ : ztM n)
    (aQ : ad n->Bool) (K L : ℕ) (t : ℝ) (x : aa n) :
    Fs (ztM n):=by
  classical
  exact Finset.univ.filter fun σ ↦ σ.support.card ≤ K /\
    σ ∈ e6 μ ρ aQ σ.support.card L t x
section MatchingEndpoints
variable {x : aa n} {μ₀ μ ρ σ : ztM n}
  {aQ : ad n->Bool} {K L : ℕ} {t : ℝ}
end MatchingEndpoints
end StepC
end
section
open StableMarriage
namespace StepC
variable {n : ℕ} {p : ztP n} {μ₀ μ ν : ztM n}
section MarkedChoices
variable {x : aa n} {hopt : am (au x) μ₀}
  {K L : ℕ} {t₁ t₂ : ℝ} {ρ η : ztM n}
  {flag₁ flag₂ : ad n->Bool}
end MarkedChoices
section GlobalMarkedPairs
variable {x : aa n} {K L : ℕ}
  {aQ : ztM n->ztM n->ad n->Bool}
  {t : ztM n->ztM n->ℝ}
structure f2 (x : aa n) (K L : ℕ)
    (aQ : ztM n->ztM n->ad n->Bool)
    (t : ztM n->ztM n->ℝ) where
  anchor : ztM n
  cycle : ztM n
  reverse : ztM n
  stable : IsStable (au x) anchor
  sole : bR (au x) anchor cycle
  long : K < cycle.support.card
  cutoff_nonneg : 0 ≤ t anchor cycle
  mem_choices : reverse ∈
    b3 anchor cycle (aQ anchor cycle) K L (t anchor cycle) x
structure c5 (x : aa n) (K L : ℕ)
    (aQ : ztM n->ztM n->ad n->Bool)
    (t : ztM n->ztM n->ℝ) where
  early : f2 x K L aQ t
  late : f2 x K L aQ t
  prefer : aJ (au x) early.anchor late.anchor
  ne : early.anchor ≠ late.anchor
  shared : ∃ w ∈ late.reverse.support,early.anchor.symm w = late.anchor.symm w
end GlobalMarkedPairs
end StepC
end
section
open Filter MeasureTheory Set StableMarriage
open scoped Topology
namespace StepC
variable {n : ℕ}
def aT (x : aa n) (μ : ztM n) : Prop:=
  (n : ℝ) ^ (1 / 10 : ℝ) ≤ aO x μ /\
  aO x μ ≤ 2 * (n : ℝ) ^ (2 / 5 : ℝ) /\
  (∀ w,aI x μ w / aO x μ ≤ 2060 * Real.log n / n) /\
  ∀ m,cK x μ m ≤ 16 * Real.log n / (n : ℝ) ^ (1 / 10 : ℝ)
theorem cb (μ : ztM n) :
    MeasurableSet {x : aa n | aT x μ}:=by
  unfold aT
  simp only [ofPred_and,ofPred_forall]
  exact (measurableSet_le measurable_const (cu μ)).inter <|
    (measurableSet_le (cu μ) measurable_const).inter <|
    (MeasurableSet.iInter fun w ↦ measurableSet_le
      ((dn μ w).div (cu μ))
      measurable_const).inter <|
    MeasurableSet.iInter fun m ↦ measurableSet_le (eW μ m) measurable_const
def aA (p : ztP n) (μ ν : ztM n) : Fs (Fin n):=
  Finset.univ.filter fun m ↦ p.manRank m (ν m) < p.manRank m (μ m)
theorem eT {x : aa n}
    (hties : ∀ row,Function.Injective (x row)) (μ ν : ztM n) (m : Fin n) :
    m ∈ aA (au x) μ ν ↔
      cK x ν m < cK x μ m:=by
  rw [aA,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,au,cK,
    aW (hties (.inl m))]
def ar (μ ν : ztM n) : ztM n:=μ.trans ν.symm
theorem lv (p : ztP n) (μ ν : ztM n) :
    Disjoint (aA p μ ν) (aA p ν μ):=by
  refine Finset.disjoint_left.mpr fun m hm hm' ↦ ?_
  exact (Finset.mem_filter.mp hm).2.not_gt (Finset.mem_filter.mp hm').2
theorem eN (p : ztP n) (μ ν : ztM n) :
    aA p μ ν ∪ aA p ν μ = (ar μ ν).support:=by
  ext m
  simp only [aA,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
    Equiv.Perm.mem_support,ar,Equiv.trans_apply,← ne_iff_lt_or_gt]
  rw [(p.manRank m).injective.ne_iff]
  exact ne_comm.trans (not_congr ν.symm_apply_eq).symm
noncomputable def f4 (p : ztP n) (ν : ztM n) (L : ℕ) :
    Fs (ztM n):=by
  classical
  exact Finset.univ.filter fun c ↦ ab p ν c /\ c.support.card ≤ L
abbrev bY {n : ℕ} (b : ℝ) (K L : ℕ) (p : ztP n)
    (μ ν : ztM n) : Prop:=
  iz (@CompLP.bY.self_ n b K L p μ ν)
theorem bY.cycle_partition {n : ℕ} {b : ℝ} {K L : ℕ} {p : ztP n} {μ ν : ztM n} (h : bY b K L p μ ν) :
    ∀ c ∈ (ar μ ν).cycleFactorsFinset,(c.support ⊆ aA p μ ν /\ ab p ν c) \/ c.support ⊆ aA p ν μ:=by
  obtain ⟨_,_,_,_,_,_,hf,_⟩:=h
  exact hf
theorem bY.short_exposure_cap {n : ℕ} {b : ℝ} {K L : ℕ} {p : ztP n} {μ ν : ztM n} (h : bY b K L p μ ν) :
    ((f4 p ν L).card : ℝ) ≤ (3 / 2 : ℝ) * Real.log L:=by
  obtain ⟨_,_,_,_,_,_,_,hf⟩:=h
  exact hf
def cC (p : ztP n) (μ ν : ztM n) (L : ℕ) : Fs (ztM n):=
  (ar μ ν).cycleFactorsFinset.filter fun c ↦
    c.support ⊆ aA p μ ν /\ c.support.card ≤ L
noncomputable def e5 (p : ztP n) (μ ν : ztM n) (L : ℕ) :
    Fs (ztM n):=
  (f4 p ν L).filter fun c ↦
    Disjoint c.support (ar μ ν).support
namespace bY
variable {b : ℝ} {K L : ℕ} {p : ztP n} {μ ν : ztM n}
theorem forcedShortCycles_subset (h : bY b K L p μ ν) :
    cC p μ ν L ⊆ f4 p ν L:=by
  classical
  intro c hc
  obtain ⟨hc,hs,hL⟩:=Finset.mem_filter.mp hc
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_,hL⟩
  rcases h.cycle_partition c hc with hshort | lt
  · exact hshort.2
  · have qB:=(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    obtain ⟨m,hm⟩:=Finset.card_pos.mp
      ((by decide : 0 < 2).trans_le qB.two_le_card_support)
    exact (Finset.disjoint_left.mp (lv p μ ν) (hs hm) (lt hm)).elim
theorem forced_background_card_le (h : bY b K L p μ ν) :
    ((cC p μ ν L).card : ℝ) + ((e5 p μ ν L).card : ℝ) ≤
      (3 / 2 : ℝ) * Real.log L:=by
  classical
  have hd : Disjoint (cC p μ ν L) (e5 p μ ν L):=by
    refine Finset.disjoint_left.mpr fun c hc hb ↦ ?_
    have hf:=(Finset.mem_filter.mp hc).1
    have qB:=(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hf).1
    obtain ⟨m,hm⟩:=Finset.card_pos.mp
      ((by decide : 0 < 2).trans_le qB.two_le_card_support)
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp hb).2 hm
      (Equiv.Perm.mem_cycleFactorsFinset_support_le hf hm)
  have fj : e5 p μ ν L ⊆ f4 p ν L:=
    Finset.filter_subset _ _
  have nb:=Finset.card_le_card (Finset.union_subset h.forcedShortCycles_subset fj)
  rw [Finset.card_union_of_disjoint hd] at nb
  exact (by exact_mod_cast nb :
    ((cC p μ ν L).card : ℝ) + ((e5 p μ ν L).card : ℝ) ≤
      ((f4 p ν L).card : ℝ)).trans h.short_exposure_cap
end bY
abbrev b1 {n : ℕ} (b : ℝ) (K L : ℕ) (x : aa n)
    (μ ν : ztM n) : Prop:=
  iz (@CompLP.b1.self_ n b K L x μ ν)
theorem b1.rank {n : ℕ} {b : ℝ} {K L : ℕ} {x : aa n} {μ ν : ztM n} (h : b1 b K L x μ ν) :
    bY b K L (au x) μ ν:=by
  obtain ⟨hf,_,_⟩:=h
  exact hf
theorem b1.early_scores {n : ℕ} {b : ℝ} {K L : ℕ} {x : aa n} {μ ν : ztM n} (h : b1 b K L x μ ν) :
    aT x μ:=by
  obtain ⟨_,hf,_⟩:=h
  exact hf
theorem b1.late_scores {n : ℕ} {b : ℝ} {K L : ℕ} {x : aa n} {μ ν : ztM n} (h : b1 b K L x μ ν) :
    aT x ν:=by
  obtain ⟨_,_,hf⟩:=h
  exact hf
theorem b1.mk {n : ℕ} {b : ℝ} {K L : ℕ} {x : aa n} {μ ν : ztM n} (h0 : bY b K L (au x) μ ν) (h1 : aT x μ) (h2 : aT x ν) :
    b1 b K L x μ ν:=by
  constructor
  · exact h0
  · exact h1
  · exact h2
theorem dS (b : ℝ) (K L : ℕ) (μ ν : ztM n) :
    MeasurableSet {x : aa n | b1 b K L x μ ν}:=by
  have h : MeasurableSet {x : aa n |
      bY b K L (au x) μ ν}:=
    bB n (MeasurableSet.of_discrete :
      MeasurableSet {p : ztP n | bY b K L p μ ν})
  exact (h.inter ((cb μ).inter
    (cb ν))).congr (Set.ext fun _ ↦
      ⟨fun h ↦ (b1.mk (h.1) (h.2.1) (h.2.2)),fun h ↦ ⟨h.rank,h.early_scores,h.late_scores⟩⟩)
namespace c5
variable {x : aa n} {μ₀ : ztM n} {K L : ℕ}
  {aQ : ztM n->ztM n->ad n->Bool}
  {t : ztM n->ztM n->ℝ}
end c5
end StepC
end
section
open Equiv.Perm Finset
open scoped BigOperators Classical
namespace StepC
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem ky {S : Fs ι} (τ : Equiv.Perm S) :
    τ.cycleType = {S.card} ↔ (ofSubtype τ).IsCycle /\ (ofSubtype τ).support = S:=by
  have htype : (ofSubtype τ).cycleType = τ.cycleType:=
    cycleType_extendDomain (α:=↥S) (p:=fun i ↦ i ∈ S) (Equiv.refl _) (g:=τ)
  rw [← htype]
  constructor
  · intro h
    have hc : (ofSubtype τ).IsCycle:=card_cycleType_eq_one.mp (by rw [h]; rfl)
    have hs : (ofSubtype τ).support.card = S.card:=by
      rw [← sum_cycleType,h,Multiset.sum_singleton]
    refine ⟨hc,eq_of_subset_of_card_le ?_ hs.ge⟩
    intro i hi
    by_contra hn
    exact (mem_support.mp hi) (ofSubtype_apply_of_not_mem τ hn)
  · rintro ⟨hc,hs⟩
    rw [hc.cycleType,hs]
theorem pO (S : Fs ι) (hS : 2 ≤ S.card) :
    (Finset.univ.filter (fun σ : Equiv.Perm ι ↦ σ.IsCycle /\ σ.support = S)).card =
      (S.card - 1).factorial:=by
  let A:=Finset.univ.filter (fun τ : Equiv.Perm S ↦ τ.cycleType = {S.card})
  have oE : A.card = (S.card - 1).factorial:=by
    have nb : Fintype.card S = S.card:=Fintype.card_coe S
    simpa only [A,nb,Nat.choose_self,mul_one] using
      (card_of_cycleType_singleton (α:=S) hS nb.ge)
  rw [← oE]
  symm
  refine Finset.card_bij (fun τ _ ↦ ofSubtype τ) ?_ ?_ ?_
  · intro τ hτ
    exact mem_filter.mpr ⟨mem_univ _,(ky τ).mp (mem_filter.mp hτ).2⟩
  · intro τ₁ _ τ₂ _ h
    exact ofSubtype_injective h
  · intro σ hσ
    obtain ⟨hc,hs⟩:=(mem_filter.mp hσ).2
    have hInv:=isInvariant_of_support_le (show σ.support ⊆ S from hs.le)
    let τ:=σ.subtypePerm hInv
    have heq : ofSubtype τ = σ:=
      (ofSubtype_eq_iff hInv).mpr ⟨hs.le,fun _ ↦ rfl⟩
    refine ⟨τ,mem_filter.mpr ⟨mem_univ _,(ky τ).mpr ?_⟩,heq⟩
    rw [heq]
    exact ⟨hc,hs⟩
end StepC
end
section
open MeasureTheory Set StableMarriage
namespace StepC
variable {n : ℕ} {μ ρ σ : ztM n} {x y : aa n}
  {aQ : ad n->Bool}
end StepC
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators
namespace StepC
variable {n : ℕ}
def dV (p : ztP n) (μ ν : ztM n) : Prop:=
  ¬ aJ p μ ν /\ ¬ aJ p ν μ
theorem eD (μ ν : ztM n) :
    MeasurableSet {x : aa n | dV (au x) μ ν}:=
  bB n (MeasurableSet.of_discrete :
    MeasurableSet {p : ztP n | dV p μ ν})
end StepC
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators
namespace StepC
variable {n : ℕ}
def av (Q : aa n->ztM n->ztM n->Prop)
    (μ ν : ztM n) : Set (aa n):=
  {x | aG x μ /\ aG x ν /\
    dV (au x) μ ν /\ Q x μ ν}
theorem bL
    {Q : aa n->ztM n->ztM n->Prop}
    (hQ : ∀ μ ν,MeasurableSet {x | Q x μ ν}) (μ ν : ztM n) :
    MeasurableSet (av Q μ ν):=
  (bX μ).inter ((bX ν).inter
    ((eD μ ν).inter (hQ μ ν)))
end StepC
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepC
theorem cr.eq_of_mem_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ι->Option ι} {σ τ : Equiv.Perm ι} (hσ : cr f σ)
    (hτ : cr f τ) {i : ι} (hiσ : i ∈ σ.support)
    (hiτ : i ∈ τ.support) : σ = τ:=by
  have oF (j : ι) (hjσ : j ∈ σ.support) (hjτ : j ∈ τ.support) : σ j = τ j:=
    Option.some.inj ((hσ.2 j hjσ).symm.trans (hτ.2 j hjτ))
  have mA (k : ℕ) : (σ ^ k) i = (τ ^ k) i /\
      (σ ^ k) i ∈ σ.support /\ (τ ^ k) i ∈ τ.support:=by
    induction k with
    | zero => simpa using And.intro (rfl : i = i) (And.intro hiσ hiτ)
    | succ k ih => 
      obtain ⟨heq,hs,ht⟩:=ih
      simp only [pow_succ',Equiv.Perm.mul_apply]
      exact ⟨(oF _ hs (heq ▸ ht)).trans (congrArg τ heq),
        Equiv.Perm.apply_mem_support.mpr hs,Equiv.Perm.apply_mem_support.mpr ht⟩
  apply Equiv.ext
  intro j
  by_cases hj : j ∈ σ.support
  · obtain ⟨k,hk⟩:=hσ.1.exists_pow_eq
      (Equiv.Perm.mem_support.mp hiσ) (Equiv.Perm.mem_support.mp hj)
    apply oF j hj
    rw [← hk,(mA k).1]
    exact (mA k).2.2
  · have hjτ : j ∉ τ.support:=by
      intro hjτ
      obtain ⟨k,hk⟩:=hτ.1.exists_pow_eq
        (Equiv.Perm.mem_support.mp hiτ) (Equiv.Perm.mem_support.mp hjτ)
      apply hj
      rw [← hk,← (mA k).1]
      exact (mA k).2.1
    exact (Equiv.Perm.notMem_support.mp hj).trans (Equiv.Perm.notMem_support.mp hjτ).symm
theorem cr.disjoint_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ι->Option ι} {σ τ : Equiv.Perm ι} (hσ : cr f σ)
    (hτ : cr f τ) (hne : σ ≠ τ) : Disjoint σ.support τ.support:=
  Finset.disjoint_left.mpr fun _ hiσ hiτ ↦ hne (hσ.eq_of_mem_support hτ hiσ hiτ)
end StepC
end
section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace StepC
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def f1 (C : Fs ι) (K : Fs ℕ) :
    Fs (Equiv.Perm ι):=by
  classical
  exact Finset.univ.filter fun σ ↦ σ.IsCycle /\ σ.support ⊆ C /\ σ.support.card ∈ K
theorem db {C : Fs ι} {K : Fs ℕ} {σ : Equiv.Perm ι} :
    σ ∈ f1 C K ↔ σ.IsCycle /\ σ.support ⊆ C /\ σ.support.card ∈ K:=by
  classical
  simp [f1]
noncomputable def d7 (S : Fs (Equiv.Perm ι)) (f : ι->Option ι) :
    ℕ:=by
  classical
  exact (S.filter (cr f)).card
noncomputable def d8 (C : Fs ι) (L : ℕ) (f : ι->Option ι) :
    ℕ:=
  d7 (f1 C (Finset.Icc 2 L)) f
def bm (σ : Equiv.Perm ι) : Set (ι->Option ι):=
  {f | cr f σ}
section RowLaws
variable [MeasurableSpace (Option ι)]
theorem kS (ν : ι->Measure (Option ι))
    [∀ i,IsProbabilityMeasure (ν i)] (s : Fs ι) (a : ι->Option ι) :
    (Measure.pi ν).real {f | ∀ i ∈ s,f i = a i} = ∏ i ∈ s,(ν i).real {a i}:=by
  let B (i : ι) : Set (Option ι):=if i ∈ s then {a i} else univ
  have hB : {f | ∀ i ∈ s,f i = a i} = univ.pi B:=by
    ext f
    simp only [Set.mem_ofPred_eq,Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : i ∈ s <;> simp [B,hi,h]
    · intro h i hi
      simpa [B,hi] using h i
  rw [hB,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  have hp (i : ι) : ((ν i) (B i)).toReal = if i ∈ s then (ν i).real {a i} else 1:=by
    by_cases hi : i ∈ s <;> simp [B,hi,measureReal_def]
  simp_rw [hp]
  rw [Finset.prod_ite_mem,Finset.univ_inter]
theorem fE (ν : ι->Measure (Option ι))
    [∀ i,IsProbabilityMeasure (ν i)] {σ : Equiv.Perm ι} (hσ : σ.IsCycle) :
    (Measure.pi ν).real (bm σ) = ∏ i ∈ σ.support,(ν i).real {some (σ i)}:=by
  simp only [bm,cr,hσ,true_and]
  exact kS ν _ _
theorem kr (ν : ι->Measure (Option ι))
    [∀ i,IsProbabilityMeasure (ν i)] {σ τ : Equiv.Perm ι} (hσ : σ.IsCycle)
    (hτ : τ.IsCycle) (hne : σ ≠ τ) :
    (Measure.pi ν).real (bm σ ∩ bm τ) ≤
      (Measure.pi ν).real (bm σ) * (Measure.pi ν).real (bm τ):=by
  classical
  by_cases hd : Disjoint σ.support τ.support
  · let a (i : ι):=if i ∈ σ.support then some (σ i) else some (τ i)
    have he : bm σ ∩ bm τ =
        {f | ∀ i ∈ σ.support ∪ τ.support,f i = a i}:=by
      ext f
      simp only [Set.mem_inter_iff,bm,Set.mem_ofPred_eq,cr,
        hσ,hτ,true_and]
      constructor
      · rintro ⟨hs,ht⟩ i hi
        by_cases hs' : i ∈ σ.support
        · simpa only [a,if_pos hs'] using hs i hs'
        · simpa only [a,if_neg hs'] using ht i ((Finset.mem_union.mp hi).resolve_left hs')
      · intro h
        exact ⟨fun i hi ↦ by simpa only [a,if_pos hi] using h i (Finset.mem_union_left _ hi),
          fun i hi ↦ by
            have pj:=fun ls ↦ Finset.disjoint_left.mp hd ls hi
            simpa only [a,if_neg pj] using h i (Finset.mem_union_right _ hi)⟩
    rw [he,kS,Finset.prod_union hd,
      fE ν hσ,fE ν hτ]
    refine le_of_eq (congrArg₂ (· * ·) ?_ ?_)
    · exact Finset.prod_congr rfl fun i hi ↦ by simp only [a,if_pos hi]
    · exact Finset.prod_congr rfl fun i hi ↦ by
        simp only [a,if_neg (show i ∉ σ.support from fun h ↦ Finset.disjoint_left.mp hd h hi)]
  · have he : bm σ ∩ bm τ = ∅:=by
      refine Set.eq_empty_iff_forall_notMem.mpr fun f hf ↦ hd ?_
      exact hf.1.disjoint_support hf.2 hne
    rw [he,measureReal_empty]
    exact mul_nonneg measureReal_nonneg measureReal_nonneg
noncomputable def cycleIndicator (σ : Equiv.Perm ι) (f : ι->Option ι) : ℝ:=
  (bm σ).indicator (1 : (ι->Option ι)->ℝ) f
omit [MeasurableSpace (Option ι)] in
theorem gb (S : Fs (Equiv.Perm ι)) :
    (fun f ↦ (d7 S f : ℝ)) =
      fun f ↦ ∑ σ ∈ S,cycleIndicator σ f:=by
  classical
  funext f
  simp only [d7,cycleIndicator,Set.indicator_apply,bm,
    Set.mem_ofPred_eq,Pi.one_apply,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
variable [MeasurableSingletonClass (Option ι)]
theorem fI (ν : Measure (ι->Option ι)) [IsFiniteMeasure ν]
    (σ : Equiv.Perm ι) : MemLp (cycleIndicator σ) 2 ν:=by
  unfold cycleIndicator
  exact memLp_indicator_const (μ:=ν) 2
    (MeasurableSet.of_discrete : MeasurableSet (bm σ)) (1 : ℝ)
    (Or.inr (measure_ne_top ν _))
theorem mK (ν : Measure (ι->Option ι)) [IsFiniteMeasure ν]
    (S : Fs (Equiv.Perm ι)) :
    MemLp (fun f ↦ (d7 S f : ℝ)) 2 ν:=by
  rw [gb]
  simpa only [← Finset.sum_apply] using memLp_finsetSum' S fun σ _ ↦ fI ν σ
theorem er (ν : Measure (ι->Option ι)) [IsFiniteMeasure ν]
    (S : Fs (Equiv.Perm ι)) :
    (∫ f,(d7 S f : ℝ) ∂ν) =
      ∑ σ ∈ S,ν.real (bm σ):=by
  rw [gb]
  rw [integral_finsetSum _ fun σ _ ↦ (fI ν σ).integrable (by simp)]
  exact Finset.sum_congr rfl fun σ _ ↦ integral_indicator_one MeasurableSet.of_discrete
omit [MeasurableSpace (Option ι)] [MeasurableSingletonClass (Option ι)] in
theorem mQ (σ τ : Equiv.Perm ι) :
    cycleIndicator σ * cycleIndicator τ =
      (bm σ ∩ bm τ).indicator (1 : (ι->Option ι)->ℝ):=by
  classical
  funext f
  by_cases hσ : f ∈ bm σ <;> by_cases hτ : f ∈ bm τ <;>
    simp [cycleIndicator,hσ,hτ]
theorem kC (ν : ι->Measure (Option ι))
    [∀ i,IsProbabilityMeasure (ν i)] (S : Fs (Equiv.Perm ι))
    (hS : ∀ σ ∈ S,σ.IsCycle) :
    Var[fun f ↦ (d7 S f : ℝ); Measure.pi ν] ≤
      ∫ f,(d7 S f : ℝ) ∂(Measure.pi ν):=by
  classical
  rw [er,gb,
    variance_fun_sum' (fun σ _ ↦ fI (Measure.pi ν) σ)]
  apply Finset.sum_le_sum
  intro σ hσ
  calc
    _ ≤ ∑ τ ∈ S,if τ = σ then (Measure.pi ν).real (bm σ) else 0:=by
      refine Finset.sum_le_sum fun τ hτ ↦ ?_
      rw [covariance_eq_sub (fI (Measure.pi ν) σ)
        (fI (Measure.pi ν) τ),mQ,
        integral_indicator_one MeasurableSet.of_discrete]
      simp only [cycleIndicator,integral_indicator_one MeasurableSet.of_discrete]
      by_cases he : τ = σ
      · subst τ
        simp only [Set.inter_self]
        exact sub_le_self _ (mul_nonneg measureReal_nonneg measureReal_nonneg)
      · rw [if_neg he]
        exact sub_nonpos.mpr (kr ν (hS σ hσ) (hS τ hτ)
          (Ne.symm he))
    _ = _:=by simp [hσ]
end RowLaws
section ReferenceWeights
noncomputable def g8 (C : Fs ι) (k : ℕ) :
    Fs (Fin k->ι):=by
  classical
  exact Finset.univ.filter fun x ↦ Function.Injective x /\ ∀ i,x i ∈ C
theorem dP {C : Fs ι} {k : ℕ} {x : Fin k->ι} :
    x ∈ g8 C k ↔ Function.Injective x /\ ∀ i,x i ∈ C:=by
  classical
  simp [g8]
theorem nE (C : Fs ι) (k : ℕ) (r : ι->ℝ≥0∞) :
    (∑ x ∈ g8 C k,∏ i,r (x i)) =
      (k.factorial : ℝ≥0∞) * ∑ s ∈ C.powersetCard k,∏ i ∈ s,r i:=by
  classical
  let G:=g8 C k
  let rE (x : Fin k->ι):=Finset.univ.image x
  have hm (x : Fin k->ι) (hx : x ∈ G) : rE x ∈ C.powersetCard k:=by
    obtain ⟨qz,hC⟩:=dP.mp hx
    refine Finset.mem_powersetCard.mpr ⟨?_,?_⟩
    · rintro i hi
      obtain ⟨j,-,rfl⟩:=Finset.mem_image.mp hi
      exact hC j
    · rw [show rE x = Finset.univ.image x from rfl,
        Finset.card_image_of_injective _ qz,Finset.card_univ,Fintype.card_fin]
  have nb (s : Fs ι) (hs : s ∈ C.powersetCard k) :
      (G.filter (fun x ↦ rE x = s)).card = k.factorial:=by
    obtain ⟨hsC,hsk⟩:=Finset.mem_powersetCard.mp hs
    let E:=G.filter (fun x ↦ rE x = s)
    let f (x : E) : Fin k ≃ s:=by
      have hx:=Finset.mem_filter.mp x.property
      have hxi:=(dP.mp hx.1).1
      let g (j : Fin k) : s:=⟨x.val j,hx.2 ▸ Finset.mem_image_of_mem x.val (Finset.mem_univ j)⟩
      exact Equiv.ofBijective g ⟨fun _ _ h ↦ hxi (congrArg Subtype.val h),fun i ↦ by
        have hi : i.val ∈ rE x.val:=hx.2.symm ▸ i.property
        obtain ⟨j,-,hj⟩:=Finset.mem_image.mp hi
        exact ⟨j,Subtype.ext hj⟩⟩
    have hf : Function.Bijective f:=by
      refine ⟨?_,?_⟩
      · intro x y h
        exact Subtype.ext (funext fun i ↦ congrArg (fun e : Fin k ≃ s ↦ (e i).val) h)
      · intro e
        let g (i : Fin k):=(e i).val
        have hg : g ∈ G:=dP.mpr
          ⟨Subtype.val_injective.comp e.injective,fun i ↦ hsC (e i).property⟩
        have hgs : rE g = s:=by
          ext i
          constructor
          · intro hi
            obtain ⟨j,-,rfl⟩:=Finset.mem_image.mp hi
            exact (e j).property
          · intro hi
            obtain ⟨j,hj⟩:=e.surjective ⟨i,hi⟩
            exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg Subtype.val hj⟩
        refine ⟨⟨g,Finset.mem_filter.mpr ⟨hg,hgs⟩⟩,?_⟩
        exact Equiv.ext fun i ↦ Subtype.ext rfl
    let t : Fin k ≃ s:=Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_fin,hsk])
    have h:=Fintype.card_congr (Equiv.ofBijective f hf)
    rw [Fintype.card_coe,← Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k)) t),
      Fintype.card_perm,Fintype.card_fin] at h
    exact h
  calc
    _ = ∑ x ∈ G,∏ i ∈ rE x,r i:=by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      exact (Finset.prod_image (dP.mp hx).1.injOn).symm
    _ = ∑ s ∈ C.powersetCard k,∑ x ∈ G.filter (fun x ↦ rE x = s),∏ i ∈ s,r i:=
      (Finset.sum_fiberwise_of_maps_to' hm (fun s ↦ ∏ i ∈ s,r i)).symm
    _ = _:=by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      simp only [Finset.sum_const,nsmul_eq_mul,nb s hs]
theorem lU (C : Fs ι) {k : ℕ} (hk : 2 ≤ k)
    (p : ι->ℝ) :
    (∑ σ ∈ f1 C {k},∏ i ∈ σ.support,p i) =
      ((k - 1).factorial : ℝ) * ∑ s ∈ C.powersetCard k,∏ i ∈ s,p i:=by
  classical
  let S:=f1 C {k}
  have hm (σ : Equiv.Perm ι) (hσ : σ ∈ S) : σ.support ∈ C.powersetCard k:=by
    obtain ⟨-,fj,qf⟩:=db.mp hσ
    exact Finset.mem_powersetCard.mpr ⟨fj,Finset.mem_singleton.mp qf⟩
  rw [← Finset.sum_fiberwise_of_maps_to' hm (fun s ↦ ∏ i ∈ s,p i),Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  obtain ⟨fj,qf⟩:=Finset.mem_powersetCard.mp hs
  have sa : S.filter (fun σ ↦ σ.support = s) =
      Finset.univ.filter (fun σ : Equiv.Perm ι ↦ σ.IsCycle /\ σ.support = s):=by
    ext σ
    simp only [Finset.mem_filter,db,Finset.mem_singleton,
      Finset.mem_univ,true_and,S]
    exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦
      ⟨⟨h.1,h.2.symm ▸ fj,(congrArg Finset.card h.2).trans qf⟩,h.2⟩⟩
  rw [sa,Finset.sum_const,nsmul_eq_mul,pO s (qf.symm ▸ hk),qf]
noncomputable def c8 (C : Fs ι) (p : ι->ℝ) (k : ℕ) : ℝ:=
  (k.choose 2 : ℝ) * (∑ i,(p i) ^ 2) + (k : ℝ) * ∑ i ∈ Cᶜ,p i
theorem kA (C : Fs ι) (p : ι->ℝ) (k : ℕ)
    (hp : ∀ i,0 ≤ p i) (hp₁ : ∑ i,p i = 1) {q : ℝ} (hq : ∀ i,p i ≤ q) :
    c8 C p k ≤ ((k.choose 2 : ℝ) + k * (Cᶜ.card : ℝ)) * q:=by
  have hsq : (∑ i,(p i) ^ 2) ≤ q:=by
    calc
      _ ≤ ∑ i,p i * q:=Finset.sum_le_sum fun i _ ↦ by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (hq i) (hp i)
      _ = _:=by rw [← Finset.sum_mul,hp₁,one_mul]
  have hC : (∑ i ∈ Cᶜ,p i) ≤ (Cᶜ.card : ℝ) * q:=by
    calc
      _ ≤ ∑ _i ∈ Cᶜ,q:=Finset.sum_le_sum fun i _ ↦ hq i
      _ = _:=by rw [Finset.sum_const,nsmul_eq_mul]
  unfold c8
  calc
    _ ≤ (k.choose 2 : ℝ) * q + (k : ℝ) * ((Cᶜ.card : ℝ) * q):=
      add_le_add (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _))
    _ = _:=by ring
theorem kk (C : Fs ι) {k : ℕ} (hk : 2 ≤ k)
    (p : ι->ℝ) (hp : ∀ i,0 ≤ p i) (hp₁ : ∑ i,p i = 1) :
    (1 - c8 C p k) / (k : ℝ) ≤
      ∑ σ ∈ f1 C {k},∏ i ∈ σ.support,p i:=by
  classical
  let r (i : ι):=ENNReal.ofReal (p i)
  let E : ℝ:=∑ s ∈ C.powersetCard k,∏ i ∈ s,p i
  let B:=∑ x ∈ g8 C k,∏ i,r (x i)
  have hr : ∑ i,r i = 1:=by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp i),hp₁,ENNReal.ofReal_one]
  have hB : B = ENNReal.ofReal ((k.factorial : ℝ) * E):=by
    rw [show B = _ from nE C k r,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast]
    congr 1
    unfold E
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ hp i)]
    exact Finset.sum_congr rfl fun s _ ↦
      (ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hp i)).symm
  have sB : ENNReal.ofReal (1 - c8 C p k) ≤ B:=by
    let : NeZero k:=⟨by omega⟩
    have hne : (1 : Fin k) ≠ 0:=by
      intro h
      have hv:=congrArg Fin.val h
      rw [Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (show 1 < k by omega)] at hv
      omega
    let e : Fin k->Fin k:=fun i ↦ i + 1
    have he (i : Fin k) : e i ≠ i:=by
      change i + 1 ≠ i
      intro hi
      have h:=add_left_cancel (b:=(1 : Fin k)) (c:=0) (hi.trans (add_zero i).symm)
      exact hne h
    have h:=nh r hr Cᶜ (fun _ ↦ ∅) e he 0
      (fun _ ↦ by simp)
    simp only [Fintype.card_fin,mul_zero,add_zero] at h
    have pa : 0 ≤ c8 C p k:=add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ hp i))
    have sI : ENNReal.ofReal (c8 C p k) =
        (k.choose 2 : ℝ≥0∞) * (∑ i,(r i) ^ 2) + (k : ℝ≥0∞) * ∑ i ∈ Cᶜ,r i:=by
      rw [c8,ENNReal.ofReal_add (by positivity)
          (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ hp i)),
        ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sq_nonneg (p i)),
        ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp i)]
      simp only [r,ENNReal.ofReal_pow (hp _)]
    rw [ENNReal.ofReal_sub _ pa,ENNReal.ofReal_one,sI]
    refine h.trans_eq (Finset.sum_congr ?_ fun _ _ ↦ rfl)
    ext x
    simp [ga,dP]
  have hE0 : 0 ≤ (k.factorial : ℝ) * E:=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦
      Finset.prod_nonneg fun i _ ↦ hp i)
  have sB':=(ENNReal.ofReal_le_ofReal_iff hE0).mp (hB ▸ sB)
  have hk0 : 0 < (k : ℝ):=by exact_mod_cast (show 0 < k by omega)
  have hf : (k : ℝ) * ((k - 1).factorial : ℝ) = (k.factorial : ℝ):=by
    exact_mod_cast Nat.mul_factorial_pred (show k ≠ 0 by omega)
  rw [lU C hk p]
  apply (div_le_iff₀ hk0).mpr
  calc
    _ ≤ (k.factorial : ℝ) * E:=sB'
    _ = _:=by rw [← hf]; ring
end ReferenceWeights
section NearRankOne
variable [MeasurableSpace (Option ι)] [MeasurableSingletonClass (Option ι)]
def gy (ν : ι->Measure (Option ι)) (C : Fs ι) (p : ι->ℝ)
    (δ : ℝ) : Prop:=
  ∀ i ∈ C,∀ j ∈ C,i ≠ j->(1 - δ) * p j ≤ (ν i).real {some j}
theorem iO (ν : ι->Measure (Option ι))
    [∀ i,IsProbabilityMeasure (ν i)] (C : Fs ι) {k : ℕ} (hk : 2 ≤ k)
    (p : ι->ℝ) (hp : ∀ i,0 ≤ p i) (hp₁ : ∑ i,p i = 1)
    {δ : ℝ} (hδ : δ ≤ 1) (rO : gy ν C p δ) :
    (1 - δ) ^ k * ((1 - c8 C p k) / (k : ℝ)) ≤
      ∫ f,(d7 (f1 C {k}) f : ℝ) ∂Measure.pi ν:=by
  classical
  have h0:=sub_nonneg.mpr hδ
  rw [er]
  calc
    _ ≤ (1 - δ) ^ k * ∑ σ ∈ f1 C {k},∏ i ∈ σ.support,p i:=
      mul_le_mul_of_nonneg_left (kk C hk p hp hp₁)
        (pow_nonneg h0 k)
    _ = _:=Finset.mul_sum ..
    _ ≤ _:=by
      refine Finset.sum_le_sum fun σ hσ ↦ ?_
      obtain ⟨qB,hC,qf⟩:=db.mp hσ
      rw [fE ν qB,← Finset.mem_singleton.mp qf,
        ← Finset.prod_const,← σ.prod_comp σ.support p (fun _ hi ↦ Equiv.Perm.mem_support.mpr hi),
        ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod (fun i _ ↦ mul_nonneg h0 (hp _)) fun i hi ↦
        rO i (hC hi) (σ i) (hC (Equiv.Perm.apply_mem_support.mpr hi))
          (Ne.symm (Equiv.Perm.mem_support.mp hi))
theorem gV (ν : Measure (ι->Option ι))
    [IsFiniteMeasure ν] (C : Fs ι) (L : ℕ) :
    (∫ f,(d8 C L f : ℝ) ∂ν) =
      ∑ k ∈ Finset.Icc 2 L,
        ∫ f,(d7 (f1 C {k}) f : ℝ) ∂ν:=by
  classical
  unfold d8
  simp only [er]
  let S:=f1 C (Finset.Icc 2 L)
  have hm (σ : Equiv.Perm ι) (hσ : σ ∈ S) : σ.support.card ∈ Finset.Icc 2 L:=
    (db.mp hσ).2.2
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun σ ↦ ν.real (bm σ))]
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext σ
  simp only [Finset.mem_filter,db,Finset.mem_singleton,S]
  constructor
  · rintro ⟨⟨hσ,hC,-⟩,qf⟩
    exact ⟨hσ,hC,qf⟩
  · rintro ⟨hσ,hC,rfl⟩
    exact ⟨⟨hσ,hC,hk⟩,rfl⟩
noncomputable def g5 (L : ℕ) : ℝ:=
  ∑ k ∈ Finset.Icc 2 L,(1 : ℝ) / k
omit [MeasurableSpace (Option ι)] [MeasurableSingletonClass (Option ι)] in
theorem on (C : Fs ι) (p : ι->ℝ) (hp : ∀ i,0 ≤ p i) :
    Monotone (c8 C p):=by
  intro a b hab
  unfold c8
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose 2 hab)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (Finset.sum_nonneg fun i _ ↦ hp i))
omit [Fintype ι] [DecidableEq ι] [MeasurableSpace (Option ι)]
    [MeasurableSingletonClass (Option ι)] in
theorem mE {L : ℕ} (hL : 2 ≤ L) :
    Real.log (L : ℝ) - 1 ≤ g5 L:=by
  have h₁ : 1 ∈ Finset.Icc 1 L:=Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have he : (Finset.Icc 1 L).erase 1 = Finset.Icc 2 L:=by
    ext j
    simp only [Finset.mem_erase,Finset.mem_Icc]
    omega
  have hh:=log_add_one_le_harmonic L
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  rw [← Finset.sum_erase_add (Finset.Icc 1 L) (fun j ↦ (j : ℝ)⁻¹) h₁,he,
    Nat.cast_one,inv_one] at hh
  have kL : Real.log (L : ℝ) ≤ Real.log ((L + 1 : ℕ) : ℝ):=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ L)
  unfold g5
  simp only [one_div]
  linarith only [hh,kL]
theorem jl (ν : ι->Measure (Option ι))
    [∀ i,IsProbabilityMeasure (ν i)] (C : Fs ι) {L : ℕ} (hL : 2 ≤ L)
    (p : ι->ℝ) (hp : ∀ i,0 ≤ p i) (hp₁ : ∑ i,p i = 1)
    {δ : ℝ} (hδ : δ ∈ Icc 0 1) (rO : gy ν C p δ)
    (harcLoss : (L : ℝ) * δ ≤ 1 / 100) (hlabelLoss : c8 C p L ≤ 1 / 100)
    (kL : 100 ≤ Real.log (L : ℝ)) :
    (19 / 20 : ℝ) * Real.log (L : ℝ) ≤
      ∫ f,(d8 C L f : ℝ) ∂Measure.pi ν:=by
  let c : ℝ:=99 / 100
  have hc : 0 ≤ c:=by norm_num [c]
  have hpow : c ≤ (1 - δ) ^ L:=by
    have h:=one_add_mul_le_pow (a:=-δ) (by linarith only [hδ.2]) L
    simp only [← sub_eq_add_neg,mul_neg] at h
    dsimp [c]
    linarith only [h,harcLoss]
  rw [gV]
  calc
    _ ≤ (c * c) * (Real.log (L : ℝ) - 1):=by dsimp [c]; linarith only [kL]
    _ ≤ (c * c) * g5 L:=
      mul_le_mul_of_nonneg_left (mE hL) (mul_nonneg hc hc)
    _ ≤ _:=by
      rw [g5,Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      obtain ⟨hk₂,hkL⟩:=Finset.mem_Icc.mp hk
      refine le_trans ?_ (iO ν C hk₂ p hp hp₁ hδ.2 rO)
      rw [mul_assoc,mul_one_div]
      have pL:=(on C p hp hkL).trans hlabelLoss
      exact mul_le_mul (hpow.trans (pow_le_pow_of_le_one (sub_nonneg.mpr hδ.2)
        (sub_le_self _ hδ.1) hkL)) (div_le_div_of_nonneg_right (by dsimp [c]; linarith only [pL])
          (Nat.cast_nonneg k)) (div_nonneg hc (Nat.cast_nonneg k))
          (pow_nonneg (sub_nonneg.mpr hδ.2) _)
theorem kF (ν : ι->Measure (Option ι))
    [∀ i,IsProbabilityMeasure (ν i)] (C : Fs ι) {L : ℕ} (hL : 2 ≤ L)
    (p : ι->ℝ) (hp : ∀ i,0 ≤ p i) (hp₁ : ∑ i,p i = 1)
    {δ : ℝ} (hδ : δ ∈ Icc 0 1) (rO : gy ν C p δ)
    (harcLoss : (L : ℝ) * δ ≤ 1 / 100) (hlabelLoss : c8 C p L ≤ 1 / 100)
    (kL : 100 ≤ Real.log (L : ℝ)) :
    (Measure.pi ν) {f | (d8 C L f : ℝ) < (9 / 10 : ℝ) * Real.log L} ≤
      ENNReal.ofReal (1200 / Real.log (L : ℝ)):=by
  let B:=Real.log (L : ℝ)
  let X (f : ι->Option ι):=(d8 C L f : ℝ)
  let m:=∫ f,X f ∂Measure.pi ν
  have hm : (19 / 20 : ℝ) * B ≤ m:=
    jl ν C hL p hp hp₁ hδ rO harcLoss hlabelLoss kL
  have hB : 0 < B:=by linarith only [kL]
  have hm₀ : 0 < m:=by linarith only [hB,hm]
  have fj : {f | X f < 9 / 10 * B} ⊆ {f | m / 19 ≤ |X f - m|}:=by
    intro f hf
    change X f < 9 / 10 * B at hf
    change m / 19 ≤ |X f - m|
    rw [abs_sub_comm]
    exact le_trans (by linarith only [hf,hm] : m / 19 ≤ m - X f) (le_abs_self _)
  have hvar : Var[X; Measure.pi ν] ≤ m:=
    kC ν _ (fun _ hσ ↦ (db.mp hσ).1)
  refine (measure_mono fj).trans ((meas_ge_le_variance_div_sq
    (mK (Measure.pi ν) _) (by positivity : 0 < m / 19)).trans
    (ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right hvar (sq_nonneg _)).trans ?_)))
  calc
    m / (m / 19) ^ 2 = 361 / m:=by field_simp; ring
    _ ≤ 380 / B:=(div_le_div_iff₀ hm₀ hB).mpr (by linarith only [hm])
    _ ≤ 1200 / B:=div_le_div_of_nonneg_right (by norm_num) hB.le
end NearRankOne
end StepC
end
section
open Finset
namespace StepC
def bc (n : ℕ) (p : ℕ × ℕ) : Prop:=
  2 ≤ p.1 /\ 2 ≤ p.2 /\ p.1 + p.2 ≤ n
noncomputable def a3 (n : ℕ) (p : ℕ × ℕ) : ℝ:=
  (n : ℝ) ^ 3 / ((↑(n - p.1) : ℝ) * ↑(n - p.2)) *
    ((↑((n - p.1).descFactorial p.2) : ℝ) / ↑(n.descFactorial p.2))
theorem fp (n : ℕ) (p : ℕ × ℕ) :
    0 ≤ a3 n p:=by
  unfold a3
  positivity
theorem cx {n k : ℕ} (hk : k ≤ n) :
    (n.descFactorial k : ℝ) = (↑n.factorial : ℝ) / ↑(n - k).factorial:=by
  apply (eq_div_iff (by positivity)).2
  rw [mul_comm]
  exact_mod_cast Nat.factorial_mul_descFactorial hk
theorem nD {n u v : ℕ} (h : u + v ≤ n) :
    a3 n (v,u) = a3 n (u,v):=by
  have hu : u ≤ n:=by omega
  have hv : v ≤ n:=by omega
  have huv : u ≤ n - v:=by omega
  have hvu : v ≤ n - u:=by omega
  have ht : n - v - u = n - u - v:=by omega
  change (n : ℝ) ^ 3 / (↑(n - v) * ↑(n - u)) *
      (↑((n - v).descFactorial u) / ↑(n.descFactorial u)) =
    (n : ℝ) ^ 3 / (↑(n - u) * ↑(n - v)) *
      (↑((n - u).descFactorial v) / ↑(n.descFactorial v))
  rw [cx hu,cx hv,
    cx huv,cx hvu,ht]
  rw [mul_comm (↑(n - v) : ℝ) ↑(n - u)]
  congr 1
  field_simp
noncomputable def cH (n k : ℕ) : ℝ:=
  (↑(k - 1).factorial : ℝ) * ↑(n - k - 1).factorial / ↑(n - 1).factorial
theorem dU {k : ℕ} (hk : 0 < k) :
    (k.factorial : ℝ) = (k : ℝ) * ↑(k - 1).factorial:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [Nat.factorial_succ]
theorem kc {n u v : ℕ} (h : bc n (u,v)) :
    a3 n (u,v) =
      ((n.factorial : ℝ) ^ 2 / ↑(n - u - v).factorial) *
        (cH n u * cH n v /
          ((↑(n - 1).factorial : ℝ) * ↑(u - 1).factorial * ↑(v - 1).factorial)):=by
  obtain ⟨hu,hv,huv⟩:=h
  have hvn : v ≤ n:=by omega
  have hvu : v ≤ n - u:=by omega
  have hnu : 0 < n - u:=by omega
  have hnv : 0 < n - v:=by omega
  have hn : 0 < n:=by omega
  calc
    _ = (n : ℝ) ^ 3 * ↑(n - u - 1).factorial * ↑(n - v - 1).factorial /
        (↑(n - u - v).factorial * ↑n.factorial):=by
      change (n : ℝ) ^ 3 / (↑(n - u) * ↑(n - v)) *
        (↑((n - u).descFactorial v) / ↑(n.descFactorial v)) = _
      rw [cx hvu,cx hvn,
        dU hnu,dU hnv]
      field_simp
    _ = _:=by
      unfold cH
      rw [dU hn]
      field_simp
theorem jF {a b : ℕ} (h : b ≤ a) :
    (a.choose b : ℝ) = (a.factorial : ℝ) / (b.factorial * ((a - b).factorial : ℝ)):=by
  apply (eq_div_iff (by positivity)).2
  rw [← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
theorem lT {n u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hs : u + v ≤ n) :
    a3 n (u,v) =
      (n : ℝ) ^ 2 / (u : ℝ) / ((n - 1).choose u : ℝ) *
        ((n - v - 1).choose (u - 1) : ℝ):=by
  change (n : ℝ) ^ 3 / ((n - u : ℕ) * ((n - v : ℕ) : ℝ)) *
    (((n - u).descFactorial v : ℝ) / (n.descFactorial v : ℝ)) = _
  rw [cx (show v ≤ n - u by omega),
    cx (show v ≤ n by omega),
    jF (show u ≤ n - 1 by omega),
    jF (show u - 1 ≤ n - v - 1 by omega),
    show n - 1 - u = n - u - 1 by omega,
    show n - v - 1 - (u - 1) = n - u - v by omega,
    dU (show 0 < n - u by omega),
    dU (show 0 < n - v by omega),
    dU (show 0 < n by omega),
    dU hu]
  have hnu : 0 < n - u:=by omega
  have hnv : 0 < n - v:=by omega
  field_simp
theorem ql {n u a : ℕ} (hu : 1 ≤ u) (ha : a ≤ n - u)
    (hun : u ≤ n) :
    (∑ v ∈ Icc a (n - u),(n - v - 1).choose (u - 1)) = (n - a).choose u:=by
  calc
    _ = ∑ j ∈ Icc (u - 1) (n - a - 1),j.choose (u - 1):=by
      refine sum_nbij' (fun v ↦ n - v - 1) (fun j ↦ n - j - 1) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
        <;> intro i hi <;> simp only [mem_Icc] at * <;> omega
    _ = _:=by rw [Nat.sum_Icc_choose]; congr 1 <;> omega
theorem qZ {n u : ℕ} (hu : 1 ≤ u) (hun : u < n) :
    (∑ v ∈ Icc 1 (n - u),(n - v - 1).choose (u - 1)) = (n - 1).choose u:=
  ql hu (by omega) hun.le
theorem mH {n u : ℕ} (hu : 1 ≤ u) (hun : u < n) :
    (∑ v ∈ Icc 1 (n - u),a3 n (u,v)) = (n : ℝ)^2 / u:=by
  have ok : 0 < ((n - 1).choose u : ℝ):=by
    exact_mod_cast Nat.choose_pos (by omega : u ≤ n - 1)
  calc
    _ = ((n : ℝ)^2 / u / ((n - 1).choose u : ℝ)) *
        ∑ v ∈ Icc 1 (n-u),((n-v-1).choose (u-1) : ℝ):=by
      rw [mul_sum]
      exact sum_congr rfl fun v hv ↦ lT hu (mem_Icc.mp hv).1
        (by have:=(mem_Icc.mp hv).2; omega)
    _ = _:=by rw [← Nat.cast_sum,qZ hu hun,div_mul_cancel₀ _ ok.ne']
theorem rl {n : ℕ} (s : Fs (ℕ × ℕ))
    (hs : ∀ p ∈ s,bc n p) (t : Fs ℕ) (ht : ∀ p ∈ s,p.1 ∈ t)
    (g : ℕ->ℝ) (hg : ∀ u ∈ t,0 ≤ g u)
    (qI : ∀ u ∈ t,2 ≤ u->u + 2 ≤ n->
      (∑ p ∈ s.filter (fun p ↦ p.1 = u),a3 n p) ≤ g u) :
    (∑ p ∈ s,a3 n p) ≤ ∑ u ∈ t,g u:=by
  rw [← sum_fiberwise_of_maps_to ht]
  refine sum_le_sum fun u hu ↦ ?_
  by_cases he : s.filter (fun p ↦ p.1 = u) = ∅
  · simpa [he] using hg u hu
  obtain ⟨p,hp⟩:=nonempty_iff_ne_empty.mpr he
  obtain ⟨hps,hpu⟩:=mem_filter.mp hp
  obtain ⟨h₁,h₂,h₃⟩:=hs p hps
  subst u
  exact qI _ hu h₁ (by omega)
theorem qm {n u : ℕ} (s : Fs (ℕ × ℕ))
    (hs : ∀ p ∈ s,bc n p) (f : ℕ->ℝ) (hf : ∀ v,0 ≤ f v)
    (h : ∀ p ∈ s,p.1 = u->a3 n p ≤ f p.2) :
    (∑ p ∈ s.filter (fun p ↦ p.1 = u),a3 n p) ≤
      ∑ v ∈ Icc 1 (n-u),f v:=by
  let row:=s.filter (fun p ↦ p.1 = u)
  have hbox : row ⊆ {u} ×ˢ Icc 1 (n-u):=by
    intro p hp
    obtain ⟨hps,hu⟩:=mem_filter.mp hp
    obtain ⟨_,hv,hn⟩:=hs p hps
    exact mem_product.mpr ⟨mem_singleton.mpr hu,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  calc
    _ ≤ ∑ p ∈ row,f p.2:=sum_le_sum fun p hp ↦ h p (mem_filter.mp hp).1 (mem_filter.mp hp).2
    _ ≤ ∑ p ∈ {u} ×ˢ Icc 1 (n-u),f p.2:=sum_le_sum_of_subset_of_nonneg hbox (fun p _ _ ↦ hf p.2)
    _ = _:=by rw [sum_product,sum_singleton]
theorem qw (m : ℕ) :
    (∑ v ∈ Icc 1 m,(v : ℝ)⁻¹) ≤ 1 + Real.log m:=by
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    using harmonic_le_one_add_log m
theorem dZ {n : ℕ} (s : Fs (ℕ × ℕ))
    (hs : ∀ p ∈ s,bc n p) (U : Fs ℕ) (hU : ∀ p ∈ s,p.1 ∈ U) :
    (∑ p ∈ s,a3 n p) ≤ (n : ℝ)^2 * ∑ u ∈ U,(u : ℝ)⁻¹:=by
  calc
    _ ≤ ∑ u ∈ U,(n : ℝ)^2 / u:=by
      apply rl s hs U hU _ (fun _ _ ↦ by positivity)
      intro u _ hu hun
      rw [← mH (by omega : 1 ≤ u) (by omega : u < n)]
      exact qm s hs _ (fun v ↦ fp n (u,v))
        (by rintro ⟨_,v⟩ _ rfl; exact le_rfl)
    _ = _:=by simp [div_eq_mul_inv,mul_sum]
theorem kU {n : ℕ} (_hn : 0 < n) (s : Fs (ℕ × ℕ))
    (hs : ∀ p ∈ s,bc n p) :
    (∑ p ∈ s,a3 n p) ≤ (n : ℝ)^2 * (1 + Real.log n):=by
  calc
    _ ≤ (n : ℝ)^2 * ∑ u ∈ Icc 1 n,(u : ℝ)⁻¹:=
      dZ s hs _ fun p hp ↦
        mem_Icc.mpr ⟨by have:=(hs p hp).1; omega,(Nat.le_add_right _ _).trans (hs p hp).2.2⟩
    _ ≤ (n : ℝ)^2 * (1 + Real.log n):=
      mul_le_mul_of_nonneg_left (qw n) (sq_nonneg _)
theorem pR {α : Type*} (s : Fs α) (f : α->ℝ)
    (P Q : α->Prop) [DecidablePred P] [DecidablePred Q]
    (hf : ∀ p ∈ s,0 ≤ f p) (hcov : ∀ p ∈ s,P p \/ Q p) :
    (∑ p ∈ s,f p) ≤ (∑ p ∈ s.filter P,f p) + ∑ p ∈ s.filter Q,f p:=by
  simp only [sum_filter,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  by_cases hP : P p
  · by_cases hQ : Q p
    · simp only [hP,hQ,ite_true]
      exact le_add_of_nonneg_right (hf p hp)
    · simp [hP,hQ]
  · have hQ:=(hcov p hp).resolve_left hP
    simp [hP,hQ]
def nk (s : Fs (ℕ × ℕ)) : Fs (ℕ × ℕ):=
  s.map (Equiv.prodComm ℕ ℕ).toEmbedding
theorem oW {p : ℕ × ℕ} {s : Fs (ℕ × ℕ)} :
    p ∈ nk s ↔ p.swap ∈ s:=by
  constructor
  · intro hp
    obtain ⟨q,hq,hqp⟩:=mem_map.mp hp
    change q.swap = p at hqp
    rw [← hqp,Prod.swap_swap]
    exact hq
  · intro hp
    exact mem_map.mpr ⟨p.swap,hp,Prod.swap_swap _⟩
theorem ju {n : ℕ} (s : Fs (ℕ × ℕ))
    (hs : ∀ p ∈ s,bc n p) :
    (∑ p ∈ nk s,a3 n p) =
      ∑ p ∈ s,a3 n p:=by
  rw [nk,sum_map]
  exact sum_congr rfl fun p hp ↦ nD (hs p hp).2.2
theorem qj {n : ℕ} {p : ℕ × ℕ} (h : bc n p) :
    bc n p.swap:=by
  exact ⟨h.2.1,h.1,by simpa [add_comm] using h.2.2⟩
theorem kd {n L : ℕ}
    (ht : 1 ≤ Real.log (n : ℝ)) (hLt : (L : ℝ) ≤ Real.log (n : ℝ)) :
    (∑ u ∈ (Icc 1 n).filter (fun u : ℕ ↦ u < L \/ n / (Real.log (n : ℝ)) ^ 3 < (u : ℝ)),
      (u : ℝ)⁻¹) ≤ 2 + 4 * Real.log (Real.log (n : ℝ)):=by
  classical
  let t:=Real.log (n : ℝ)
  let y:=(n : ℝ) / t ^ 3
  let S:=(Icc 1 n).filter (fun u : ℕ ↦ u < L \/ y < (u : ℝ))
  change (∑ u ∈ S,(u : ℝ)⁻¹) ≤ 2 + 4 * Real.log t
  have ht0 : 0 < t:=zero_lt_one.trans_le ht
  have hn : (n : ℝ) ≠ 0:=by
    intro h
    norm_num [h] at ht
  have hy0 : 0 ≤ y:=div_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0.le _)
  have hyn : y ≤ n:=div_le_self (Nat.cast_nonneg _) (one_le_pow₀ ht)
  have hfloor : ⌊y⌋₊ ≤ n:=by exact_mod_cast (Nat.floor_le hy0).trans hyn
  have fj : Icc 1 ⌊y⌋₊ ⊆ Icc 1 n:=Icc_subset_Icc_right hfloor
  have lown : S.filter (· < L) ⊆ Icc 1 ⌊t⌋₊:=by
    intro u hu
    obtain ⟨huS,huL⟩:=mem_filter.mp hu
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp huS).1).1,
      Nat.le_floor ((Nat.cast_le.mpr (Nat.le_of_lt huL)).trans hLt)⟩
  have highn : S.filter (fun u ↦ ¬u < L) ⊆ Icc 1 n \ Icc 1 ⌊y⌋₊:=by
    intro u hu
    obtain ⟨huS,huL⟩:=mem_filter.mp hu
    obtain ⟨hun,huy⟩:=mem_filter.mp huS
    exact mem_sdiff.mpr ⟨hun,fun h ↦ ((Nat.floor_lt hy0).mpr (huy.resolve_left huL)).not_ge
      (mem_Icc.mp h).2⟩
  have hlo:=harmonic_floor_le_one_add_log t ht
  have hhi:=harmonic_le_one_add_log n
  have rf:=log_le_harmonic_floor y hy0
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hlo hhi rf
  rw [show Real.log y = t - 3 * Real.log t by
    dsimp only [y]; rw [Real.log_div hn (pow_ne_zero _ ht0.ne'),Real.log_pow]; norm_num [t]] at rf
  rw [← sum_filter_add_sum_filter_not S (· < L)]
  calc
    _ ≤ (∑ u ∈ Icc 1 ⌊t⌋₊,(u : ℝ)⁻¹) + ∑ u ∈ Icc 1 n \ Icc 1 ⌊y⌋₊,(u : ℝ)⁻¹:=
      add_le_add (sum_le_sum_of_subset_of_nonneg lown fun _ _ _ ↦ by positivity)
        (sum_le_sum_of_subset_of_nonneg highn fun _ _ _ ↦ by positivity)
    _ ≤ _:=by
      rw [sum_sdiff_eq_sub fj]
      change _ ≤ 1 + t at hhi
      linarith only [hlo,hhi,rf]
def dO (n L : ℕ) (p : ℕ × ℕ) : Prop:=
  L ≤ p.1 /\ L ≤ p.2 /\ (p.1 : ℝ) ≤ n / (Real.log n)^3 /\ (p.2 : ℝ) ≤ n / (Real.log n)^3
theorem fv {n L : ℕ}
    (ht : 1 ≤ Real.log (n : ℝ)) (hLt : (L : ℝ) ≤ Real.log (n : ℝ))
    (s : Fs (ℕ × ℕ)) (hs : ∀ p ∈ s,bc n p)
    (he : ∀ p ∈ s,¬dO n L p) :
    (∑ p ∈ s,a3 n p) ≤ 2 * (n : ℝ)^2 * (2 + 4 * Real.log (Real.log n)):=by
  classical
  let U:=(Icc 1 n).filter fun u : ℕ ↦ u < L \/ n / (Real.log (n : ℝ))^3 < (u : ℝ)
  have pM (p) (hp : p ∈ s) : p.1 ∈ U \/ p.2 ∈ U:=by
    obtain ⟨hu,hv,huv⟩:=hs p hp
    have hor : (p.1 < L \/ n / (Real.log (n : ℝ))^3 < (p.1 : ℝ)) \/
        (p.2 < L \/ n / (Real.log (n : ℝ))^3 < (p.2 : ℝ)):=by
      by_contra! h
      exact he p hp ⟨h.1.1,h.2.1,h.1.2,h.2.2⟩
    exact hor.imp
      (fun h ↦ mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h⟩)
      (fun h ↦ mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h⟩)
  let A:=s.filter fun p ↦ p.1 ∈ U
  let B:=s.filter fun p ↦ p.2 ∈ U
  have hB (p) (hp : p ∈ B) : bc n p:=hs p (mem_filter.mp hp).1
  have hA:=dZ A (fun p hp ↦ hs p (mem_filter.mp hp).1) U
    (fun p hp ↦ (mem_filter.mp hp).2)
  have hB':=dZ (nk B)
    (fun p hp ↦ by simpa using qj (hB p.swap (oW.mp hp))) U
    (fun _ hp ↦ (mem_filter.mp (oW.mp hp)).2)
  rw [ju B hB] at hB'
  calc
    _ ≤ (∑ p ∈ A,a3 n p) + ∑ p ∈ B,a3 n p:=
      pR s _ _ _ (fun p _ ↦ fp n p) pM
    _ ≤ 2 * (n : ℝ)^2 * ∑ u ∈ U,(u : ℝ)⁻¹:=by linarith only [hA,hB']
    _ ≤ _:=mul_le_mul_of_nonneg_left (kd ht hLt)
      (by positivity)
theorem il {n : ℕ} (hn : 0 < n)
    (s : Fs (ℕ × ℕ)) (w : ℕ × ℕ->ℝ) {C B : ℝ} (hC : 0 ≤ C)
    (hw : ∀ p ∈ s,w p ≤ C * (1 + Real.log n) * a3 n p)
    (hB : (∑ p ∈ s,a3 n p) ≤ B) :
    (∑ p ∈ s,w p) ≤ C * (1 + Real.log n) * B:=by
  have kL : 0 ≤ Real.log (n : ℝ):=Real.log_nonneg (Nat.one_le_cast.mpr hn)
  calc
    _ ≤ ∑ p ∈ s,(C * (1 + Real.log n)) * a3 n p:=sum_le_sum hw
    _ = (C * (1 + Real.log n)) * ∑ p ∈ s,a3 n p:=(mul_sum ..).symm
    _ ≤ _:=mul_le_mul_of_nonneg_left hB (by positivity)
end StepC
end
section
open Set StableMarriage
open scoped BigOperators
namespace StepC
noncomputable def dT (n : ℕ) : ℝ:=
  16 * Real.log n / (n : ℝ) ^ (1 / 10 : ℝ)
noncomputable def d1 (n : ℕ) : ℝ:=
  2060 * Real.log n / n
noncomputable def f6 (n L : ℕ) : ℝ:=
  ((L.choose 2 : ℝ) + L * (2 * n / (Real.log n) ^ 3)) * d1 n
theorem gZ {n L : ℕ}
    (C : Fs (Fin n)) (p : Fin n->ℝ)
    (hC : (Cᶜ.card : ℝ) ≤ 2 * n / (Real.log n) ^ 3)
    (hp : ∀ i,0 ≤ p i) (hp₁ : ∑ i,p i = 1)
    (hP : ∀ i,p i ≤ d1 n) :
    c8 C p L ≤ f6 n L:=by
  have hP₀ : 0 ≤ d1 n:=by unfold d1; positivity
  exact (kA C p L hp hp₁ hP).trans
    (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg L))) hP₀)
abbrev a8 (n L : ℕ) : Prop:=
  iz (@CompLP.a8.self_ n L)
theorem a8.cutoff_two {n L : ℕ} (h : a8 n L) :
    2 ≤ L:=by
  obtain ⟨hf,_,_,_⟩:=h
  exact hf
theorem a8.log_cutoff {n L : ℕ} (h : a8 n L) :
    100 ≤ Real.log (L : ℝ):=by
  obtain ⟨_,hf,_,_⟩:=h
  exact hf
theorem a8.arc {n L : ℕ} (h : a8 n L) :
    ∀ Y : ℝ,(n : ℝ) ^ (1 / 10 : ℝ) ≤ Y->(L : ℝ) * (dT n + 1 / Y) ≤ 1 / 100:=by
  obtain ⟨_,_,hf,_⟩:=h
  exact hf
theorem a8.label {n L : ℕ} (h : a8 n L) :
    f6 n L ≤ 1 / 100:=by
  obtain ⟨_,_,_,hf⟩:=h
  exact hf
theorem kz {n : ℕ} (μ ν : ztM n) :
    (Finset.univ.filter fun i : Fin n ↦ μ i = ν i)ᶜ =
      (ar μ ν).support:=by
  classical
  ext i
  simp [ar,Equiv.Perm.mem_support,Equiv.symm_apply_eq]
end StepC
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepC
variable {n : ℕ}
def fi (μ ν : ztM n) (q : az n) : Prop:=
  μ q.1 = q.2 \/ ν q.1 = q.2
instance (μ ν : ztM n) (q : az n) : Decidable (fi μ ν q):=
  inferInstanceAs (Decidable (_ \/ _))
abbrev bA (μ ν : ztM n):={q : az n // fi μ ν q}
abbrev br (μ ν : ztM n):={q : az n // ¬ fi μ ν q}
abbrev ag (μ ν : ztM n):=bA μ ν->ℝ × ℝ
abbrev cQ (μ ν : ztM n):=br μ ν->ℝ × ℝ
noncomputable def b8 (μ ν : ztM n) : Measure (ag μ ν):=
  Measure.pi fun _ ↦ b7
noncomputable def b4 (μ ν : ztM n) :
    Measure (cQ μ ν):=
  Measure.pi fun _ ↦ b7
instance (μ ν : ztM n) : IsProbabilityMeasure (b4 μ ν):=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : br μ ν ↦
    b7))
def mm (n : ℕ) : aa n ≃ᵐ (az n->ℝ × ℝ):=
  (aw (Equiv.refl (Fin n))).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : az n ↦ ℝ × ℝ)
      fun q ↦ q.1 = q.2).symm
theorem nd (n : ℕ) :
    MeasurePreserving (mm n) (aE n)
      (Measure.pi fun _ : az n ↦ b7):=
  ((measurePreserving_piEquivPiSubtypeProd (fun _ ↦ b7)
    fun q : az n ↦ q.1 = q.2).symm _).comp
    (lX (Equiv.refl (Fin n)))
theorem or (x : aa n) (q : az n) :
    mm n x q = (x (.inl q.1) q.2,x (.inr q.2) q.1):=by
  classical
  by_cases h : q.1 = q.2
  · obtain ⟨i,j⟩:=q
    change i = j at h
    subst j
    simpa [mm,MeasurableEquiv.piEquivPiSubtypeProd,
      Equiv.piEquivPiSubtypeProd,aL] using
      bq (Equiv.refl (Fin n)) x i
  · simpa [mm,MeasurableEquiv.piEquivPiSubtypeProd,
      Equiv.piEquivPiSubtypeProd,h] using
      bZ (Equiv.refl (Fin n)) x ⟨q,h⟩
def aj (μ ν : ztM n) :
    aa n ≃ᵐ ag μ ν × cQ μ ν:=
  (mm n).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : az n ↦ ℝ × ℝ)
      (fi μ ν))
theorem dw (μ ν : ztM n) :
    MeasurePreserving (aj μ ν) (aE n)
      ((b8 μ ν).prod (b4 μ ν)):=
  (measurePreserving_piEquivPiSubtypeProd (fun _ ↦ b7)
    (fi μ ν)).comp (nd n)
theorem ch (μ ν : ztM n) (x : aa n)
    (q : bA μ ν) :
    (aj μ ν x).1 q = (x (.inl q.val.1) q.val.2,x (.inr q.val.2) q.val.1):=
  or x q.val
theorem cL (μ ν : ztM n) (x : aa n)
    (q : br μ ν) :
    (aj μ ν x).2 q = (x (.inl q.val.1) q.val.2,x (.inr q.val.2) q.val.1):=
  or x q.val
def ax {μ ν : ztM n} (d : ag μ ν) (m : Fin n) : ℝ:=
  (d ⟨(m,μ m),Or.inl rfl⟩).1
def ai {μ ν : ztM n} (d : ag μ ν) (m : Fin n) : ℝ:=
  (d ⟨(m,ν m),Or.inr rfl⟩).1
def ak {μ ν : ztM n} (d : ag μ ν) (w : Fin n) : ℝ:=
  (d ⟨(μ.symm w,w),Or.inl (μ.apply_symm_apply w)⟩).2
def ah {μ ν : ztM n} (d : ag μ ν) (w : Fin n) : ℝ:=
  (d ⟨(ν.symm w,w),Or.inr (ν.apply_symm_apply w)⟩).2
@[simp] theorem jointManSpouseScoreLeft_split (μ ν : ztM n) (x : aa n) (m : Fin n) :
    ax (aj μ ν x).1 m = x (.inl m) (μ m):=by
  rw [ax,ch]
@[simp] theorem jointManSpouseScoreRight_split (μ ν : ztM n) (x : aa n) (m : Fin n) :
    ai (aj μ ν x).1 m = x (.inl m) (ν m):=by
  rw [ai,ch]
@[simp] theorem jointWomanSpouseScoreLeft_split (μ ν : ztM n) (x : aa n) (w : Fin n) :
    ak (aj μ ν x).1 w = x (.inr w) (μ.symm w):=by
  rw [ak,ch]
@[simp] theorem jointWomanSpouseScoreRight_split (μ ν : ztM n) (x : aa n) (w : Fin n) :
    ah (aj μ ν x).1 w = x (.inr w) (ν.symm w):=by
  rw [ah,ch]
def bv (x₁ y₁ x₂ y₂ : ℝ) : Set (ℝ × ℝ):=
  cN x₁ y₁ ∩ cN x₂ y₂
theorem ki (x₁ y₁ x₂ y₂ : ℝ) :
    MeasurableSet (bv x₁ y₁ x₂ y₂):=
  (measurableSet_Iio.prod measurableSet_Iio).compl.inter
    (measurableSet_Iio.prod measurableSet_Iio).compl
def bE {μ ν : ztM n} (d : ag μ ν)
    (q : az n) : Set (ℝ × ℝ):=
  bv (ax d q.1) (ak d q.2)
    (ai d q.1) (ah d q.2)
def bg (μ ν : ztM n) : Set (ag μ ν):=
  {d | ∀ q : bA μ ν,d q ∈ bE d q.val}
def aB {μ ν : ztM n} (d : ag μ ν) :
    Set (cQ μ ν):=
  univ.pi fun q ↦ bE d q.val
theorem fU (μ ν : ztM n) :
    MeasurableSet (bg μ ν):=by
  unfold bg
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun q ↦ ?_
  have sQ (i : bA μ ν) : Measurable (fun d : ag μ ν ↦ (d i).1):=
    measurable_fst.comp (measurable_pi_apply i)
  have sO (i : bA μ ν) : Measurable (fun d : ag μ ν ↦ (d i).2):=
    measurable_snd.comp (measurable_pi_apply i)
  simpa only [bE,bv,cN,
    ax,ak,ai,
    ah,Set.mem_inter_iff,Set.mem_compl_iff,Set.mem_prod,Set.mem_Iio,
    ← Set.ofPred_and,Set.compl_ofPred] using
      (((measurableSet_lt (sQ q) (sQ ⟨(q.val.1,μ q.val.1),Or.inl rfl⟩)).inter
        (measurableSet_lt (sO q) (sO ⟨(μ.symm q.val.2,q.val.2),
          Or.inl (μ.apply_symm_apply q.val.2)⟩))).compl.inter
      ((measurableSet_lt (sQ q) (sQ ⟨(q.val.1,ν q.val.1),Or.inr rfl⟩)).inter
        (measurableSet_lt (sO q) (sO ⟨(ν.symm q.val.2,q.val.2),
          Or.inr (ν.apply_symm_apply q.val.2)⟩))).compl)
theorem ft {μ ν : ztM n} (d : ag μ ν) :
    MeasurableSet (aB d):=
  MeasurableSet.univ_pi fun _ ↦ ki _ _ _ _
theorem en (μ : ztM n)
    (x : aa n) :
    aG x μ ↔ ∀ q : az n,
      (x (.inl q.1) q.2,x (.inr q.2) q.1) ∈
        cN (x (.inl q.1) (μ q.1)) (x (.inr q.2) (μ.symm q.2)):=by
  simp only [cN,Set.mem_compl_iff,Set.mem_prod,Set.mem_Iio]
  constructor
  · intro h q hlt
    have hne : μ q.1 ≠ q.2:=fun heq ↦ (lt_irrefl _) (heq ▸ hlt.1)
    exact h q.1 q.2 ⟨hne,hlt.1,hlt.2⟩
  · intro h m w hblock
    exact h (m,w) ⟨hblock.2.1,hblock.2.2⟩
theorem fQ (μ ν : ztM n) (x : aa n) :
    aG x μ /\ aG x ν ↔
      (aj μ ν x).1 ∈ bg μ ν /\
      (aj μ ν x).2 ∈
        aB (aj μ ν x).1:=by
  let d:=(aj μ ν x).1
  let v:=(aj μ ν x).2
  have qv:=en μ x
  have qe:=en ν x
  have hall : aG x μ /\ aG x ν ↔ ∀ q : az n,
      (x (.inl q.1) q.2,x (.inr q.2) q.1) ∈ bE d q:=by
    simp only [d,bE,bv,Set.mem_inter_iff,
      jointManSpouseScoreLeft_split,jointManSpouseScoreRight_split,
      jointWomanSpouseScoreLeft_split,jointWomanSpouseScoreRight_split,qv,qe,forall_and]
  rw [hall]
  change _ ↔ d ∈ bg μ ν /\ v ∈ aB d
  constructor
  · intro h
    constructor
    · intro q
      rw [show d q = _ from ch μ ν x q]
      exact h q.val
    · refine Set.mem_pi.mpr fun q _ ↦ ?_
      rw [show v q = _ from cL μ ν x q]
      exact h q.val
  · rintro ⟨hd,hv⟩ q
    by_cases hq : fi μ ν q
    · simpa only [d,ch] using hd ⟨q,hq⟩
    · have h:=Set.mem_pi.mp hv ⟨q,hq⟩ (Set.mem_univ _)
      simpa only [v,cL] using h
noncomputable def d0 {μ ν : ztM n} (d : ag μ ν)
    (q : br μ ν) : Measure (ℝ × ℝ):=
  b7.restrict (bE d q.val)
instance {μ ν : ztM n} (d : ag μ ν) (q : br μ ν) :
    IsFiniteMeasure (d0 d q):=
  inferInstanceAs (IsFiniteMeasure (b7.restrict (bE d q.val)))
theorem cc {μ ν : ztM n} (d : ag μ ν) :
    (b4 μ ν).restrict (aB d) =
      Measure.pi (d0 d):=
  Measure.restrict_pi_pi _ _
theorem di {μ ν : ztM n} (d : ag μ ν) :
    b4 μ ν (aB d) =
      ∏ q : br μ ν,b7 (bE d q.val):=
  Measure.pi_pi _ _
noncomputable def cG {μ ν : ztM n}
    (d : ag μ ν) (q : br μ ν) : Measure (ℝ × ℝ):=
  (d0 d q univ)⁻¹ • d0 d q
instance {μ ν : ztM n} (d : ag μ ν) (q : br μ ν) :
    IsFiniteMeasure (cG d q):=by
  constructor
  rw [cG,Measure.smul_apply,smul_eq_mul,mul_comm]
  exact (ENNReal.mul_inv_ne_top _).lt_top
noncomputable def cF {μ ν : ztM n} (d : ag μ ν) :
    Measure (cQ μ ν):=
  (b4 μ ν (aB d))⁻¹ •
    (b4 μ ν).restrict (aB d)
theorem lH {μ ν : ztM n} (d : ag μ ν) :
    cF d = Measure.pi (cG d):=by
  symm
  refine Measure.pi_eq fun s _ ↦ ?_
  rw [cF,di,
    cc,Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
  simp only [cG,d0,Measure.smul_apply,
    smul_eq_mul,Measure.restrict_apply_univ]
  rw [ENNReal.prod_inv_distrib (fun _ _ _ _ _ ↦ Or.inr (measure_ne_top b7 _)),
    Finset.prod_mul_distrib]
theorem fN {μ ν : ztM n}
    (d : ag μ ν)
    (hd : b4 μ ν (aB d) ≠ 0) :
    (b4 μ ν).restrict (aB d) =
      b4 μ ν (aB d) • cF d:=by
  rw [cF,smul_smul,ENNReal.mul_inv_cancel hd (measure_ne_top _ _),
    one_smul]
theorem nW {x : ℝ} (hx : x ∈ Icc 0 1) :
    a1 (Ioi x) = ENNReal.ofReal (1 - x):=by
  rw [a1,Measure.restrict_apply measurableSet_Ioi]
  rw [show Ioi x ∩ Icc 0 1 = Ioc x 1 by
    ext u
    exact ⟨fun ⟨hlt,_,hle⟩ ↦ ⟨hlt,hle⟩,fun ⟨hlt,hle⟩ ↦ ⟨hlt,hx.1.trans hlt.le,hle⟩⟩]
  exact Real.volume_Ioc
theorem fF {μ ν : ztM n} (d : ag μ ν)
    (hL : ∀ m,ax d m ∈ Ico 0 1)
    (hR : ∀ m,ai d m ∈ Ico 0 1) :
    0 < b4 μ ν (aB d):=by
  rw [di]
  refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun q _ ↦ ?_)
  let a:=max (ax d q.val.1) (ai d q.val.1)
  have ha : a ∈ Ico 0 1:=⟨(hL q.val.1).1.trans (le_max_left _ _),
    max_lt (hL q.val.1).2 (hR q.val.1).2⟩
  have fj : Ioi a ×ˢ (univ : Set ℝ) ⊆ bE d q.val:=by
    intro p hp
    have hap : a < p.1:=hp.1
    exact ⟨fun h ↦ ((le_max_left _ _).trans hap.le).not_gt (show p.1 < _ from h.1),
      fun h ↦ ((le_max_right _ _).trans hap.le).not_gt (show p.1 < _ from h.1)⟩
  have hm : b7 (Ioi a ×ˢ (univ : Set ℝ)) = ENNReal.ofReal (1 - a):=by
    rw [b7,Measure.prod_prod,measure_univ,mul_one,
      nW ⟨ha.1,ha.2.le⟩]
  exact ((ENNReal.ofReal_pos.mpr (sub_pos.mpr ha.2)).trans_le
    (hm ▸ measure_mono fj)).ne'
theorem cP {μ ν : ztM n} (d : ag μ ν)
    {m : Fin n} (hm : μ m = ν m) :
    ax d m = ai d m:=by
  unfold ax ai
  exact congrArg (fun q : bA μ ν ↦ (d q).1)
    (Subtype.ext (Prod.ext rfl hm))
theorem lq (x y₁ y₂ : ℝ) :
    bv x y₁ x y₂ = cN x (max y₁ y₂):=by
  ext p
  simp only [bv,cN,Set.mem_inter_iff,Set.mem_compl_iff,
    Set.mem_prod,Set.mem_Iio,lt_max_iff]
  tauto
theorem dG (μ ν : ztM n)
    {C : Set (ag μ ν)} (hC : MeasurableSet C)
    {f : aa n->ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in {x | aG x μ /\ aG x ν /\ (aj μ ν x).1 ∈ C},
      f x ∂aE n) =
      ∫⁻ d in C ∩ bg μ ν,∫⁻ v,f ((aj μ ν).symm (d,v))
        ∂(Measure.pi (d0 d)) ∂b8 μ ν:=by
  let e:=aj μ ν
  let S : Set (aa n):={x | aG x μ /\ aG x ν /\ (e x).1 ∈ C}
  let T:=C ∩ bg μ ν
  let E : Set (ag μ ν × cQ μ ν):=
    {z | z.1 ∈ T /\ z.2 ∈ aB z.1}
  let f':=f ∘ e.symm
  have hS : MeasurableSet S:=(bX μ).inter
    ((bX ν).inter ((measurable_fst.comp e.measurable) hC))
  have hT : MeasurableSet T:=hC.inter (fU μ ν)
  have pU : e ⁻¹' E = S:=by
    ext x
    simp only [Set.mem_preimage,E,S,T,Set.mem_ofPred_eq,Set.mem_inter_iff,e]
    have h:=fQ μ ν x
    tauto
  have hE_pre : E = e.symm ⁻¹' S:=by
    ext z
    have h:=Set.ext_iff.mp pU (e.symm z)
    simpa only [Set.mem_preimage,MeasurableEquiv.apply_symm_apply] using h
  have hE : MeasurableSet E:=hE_pre ▸ hS.preimage e.symm.measurable
  have hf' : Measurable f':=hf.comp e.symm.measurable
  calc
    _ = ∫⁻ z in E,f' z ∂((b8 μ ν).prod (b4 μ ν)):=by
      rw [← (dw μ ν).setLIntegral_comp_preimage hE hf',pU]
      simp [f',S,e]
    _ = _:=by
      rw [← lintegral_indicator hE,lintegral_prod _ (hf'.indicator hE).aemeasurable,
        ← lintegral_indicator hT]
      refine lintegral_congr fun d ↦ ?_
      by_cases hd : d ∈ T
      · rw [Set.indicator_of_mem hd,← cc,
          ← lintegral_indicator (ft d)]
        refine lintegral_congr fun v ↦ ?_
        by_cases hv : v ∈ aB d <;> simp [E,f',hd,hv,e]
      · rw [Set.indicator_of_notMem hd]
        simp [E,hd]
end StepC
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepC
abbrev ds {n : ℕ} (μ ν : ztM n):={i : Fin n // μ i = ν i}
abbrev aU {n : ℕ} {μ ν : ztM n} (i : ds μ ν):=
  {j : Fin n // i.val ≠ j}
def cY {n : ℕ} {μ ν : ztM n} (i : ds μ ν)
    (j : aU i) : br μ ν:=
  ⟨(i.val,ν j.val),by
    rintro (h | h)
    · exact j.property (ν.injective (i.property.symm.trans h))
    · exact j.property (ν.injective h)⟩
def fO {n : ℕ} {μ ν : ztM n} (v : cQ μ ν)
    (i : ds μ ν) (j : aU i) : ℝ × ℝ:=
  v (cY i j)
noncomputable def eg (x b : ℝ) : Measure (ℝ × ℝ):=
  (eL x b univ)⁻¹ • eL x b
instance (x b : ℝ) : IsFiniteMeasure (eg x b):=by
  constructor
  rw [eg,Measure.smul_apply,smul_eq_mul,mul_comm]
  exact (ENNReal.mul_inv_ne_top _).lt_top
theorem na {n : ℕ} {μ ν : ztM n} (d : ag μ ν)
    (i : ds μ ν) (j : aU i) :
    cG d (cY i j) =
      eg (ai d i.val)
        (max (ak d (ν j.val))
          (ah d (ν j.val))):=by
  have h : d0 d (cY i j) =
      eL (ai d i.val)
        (max (ak d (ν j.val))
          (ah d (ν j.val))):=by
    unfold d0 bE
    change b7.restrict (bv
      (ax d i.val) (ak d (ν j.val))
      (ai d i.val) (ah d (ν j.val))) = _
    rw [cP d i.property,lq]
    rfl
  simp only [cG,eg,h]
noncomputable def f3 {n : ℕ} {μ ν : ztM n} (d : ag μ ν)
    (i : ds μ ν) : Measure (aU i->ℝ × ℝ):=
  Measure.pi fun j ↦ cG d (cY i j)
theorem dy
    {n : ℕ} {μ ν : ztM n} (d : ag μ ν)
    (ok : b4 μ ν (aB d) ≠ 0)
    (q : br μ ν) :
    IsProbabilityMeasure (cG d q):=by
  rw [di] at ok
  constructor
  rw [cG,Measure.smul_apply,smul_eq_mul,
    ENNReal.inv_mul_cancel _ (measure_ne_top _ _)]
  rw [d0,Measure.restrict_apply_univ]
  exact Finset.prod_ne_zero_iff.mp ok q (Finset.mem_univ q)
theorem fH {n : ℕ} {μ ν : ztM n}
    (d : ag μ ν)
    (ok : b4 μ ν (aB d) ≠ 0)
    (i : ds μ ν) : IsProbabilityMeasure (f3 d i):=by
  let (j : aU i):=
    dy d ok (cY i j)
  exact inferInstanceAs (IsProbabilityMeasure
    (Measure.pi fun j ↦ cG d (cY i j)))
theorem ll {ι κ X : Type*}
    [Fintype ι] [Fintype κ] [MeasurableSpace X] (m : ι->Measure X)
    [∀ i,IsProbabilityMeasure (m i)] (e : κ ↪ ι) :
    MeasurePreserving (fun v : ι->X ↦ fun k ↦ v (e k)) (Measure.pi m)
      (Measure.pi fun k ↦ m (e k)):=by
  classical
  let : Fintype (Set.range e):=Subtype.fintype (· ∈ Set.range e)
  let E:=Equiv.ofInjective e e.injective
  let m' : κ->Measure X:=fun k ↦ m (e k)
  have hm (i : Set.range e) : m' (E.symm i) = m i.val:=by
    change m ((E (E.symm i)).val) = m i.val
    rw [E.apply_symm_apply]
  have h₁:=measurePreserving_fst.comp
    (measurePreserving_piEquivPiSubtypeProd m (· ∈ Set.range e))
  have h₂:=measurePreserving_piCongrLeft m' E.symm
  simp only [hm] at h₂
  convert h₂.comp h₁ using 1
  funext v k
  change v (e k) = (MeasurableEquiv.piCongrLeft (fun _ : κ ↦ X) E.symm
    (fun i ↦ v i.val)) k
  have hk:=(MeasurableEquiv.piCongrLeft_apply_apply E.symm (β:=fun _ : κ ↦ X)
    (fun i ↦ v i.val) (E k)).symm
  rw [E.symm_apply_apply] at hk
  exact hk
def oV {ι X : Type*} {κ : ι->Type*} [MeasurableSpace X] :
    ((i : ι) × κ i->X) ≃ᵐ ((i : ι)->κ i->X) where
  toFun v i j:=v ⟨i,j⟩
  invFun v q:=v q.1 q.2
  left_inv _:=rfl
  right_inv _:=rfl
  measurable_toFun:=measurable_pi_iff.2 fun _ ↦
    measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  measurable_invFun:=measurable_pi_iff.2 fun q ↦
    (measurable_pi_apply q.2).comp (measurable_pi_apply q.1)
theorem ns {ι X : Type*} {κ : ι->Type*}
    [MeasurableSpace X] [Fintype ι] [∀ i,Fintype (κ i)]
    (m : ((i : ι) × κ i)->Measure X) [∀ q,SigmaFinite (m q)] :
    MeasurePreserving oV (Measure.pi m)
      (Measure.pi fun i : ι ↦ Measure.pi fun j : κ i ↦ m ⟨i,j⟩):=by
  refine MeasurePreserving.symm oV.symm ?_
  refine ⟨oV.symm.measurable,(Measure.pi_eq fun s _ ↦ ?_).symm⟩
  rw [MeasurableEquiv.map_apply]
  have pU : oV.symm ⁻¹' (univ.pi s) =
      univ.pi (fun i ↦ univ.pi fun j ↦ s ⟨i,j⟩):=by
    ext v
    simp only [mem_preimage,mem_pi,mem_univ,forall_true_left]
    exact ⟨fun h i j ↦ h ⟨i,j⟩,fun h q ↦ h q.1 q.2⟩
  rw [pU]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_sigma' _).symm
theorem lY {n : ℕ} {μ ν : ztM n}
    (d : ag μ ν)
    (ok : b4 μ ν (aB d) ≠ 0) :
    MeasurePreserving fO (cF d)
      (Measure.pi (f3 d)):=by
  let e : ((i : ds μ ν) × aU i) ↪ br μ ν:=
    ⟨fun q ↦ cY q.1 q.2,by
      rintro ⟨i,j⟩ ⟨i',j'⟩ h
      have hi : i = i':=
        Subtype.ext (congrArg (fun q : br μ ν ↦ q.val.1) h)
      subst i'
      have hj : j = j':=Subtype.ext (ν.injective
        (congrArg (fun q : br μ ν ↦ q.val.2) h))
      rw [hj]⟩
  let (q : br μ ν) :
    IsProbabilityMeasure (cG d q):=
    dy d ok q
  rw [lH]
  exact (ns (fun q ↦ cG d (e q))).comp
    (ll _ e)
noncomputable def d2 (x y b : ℝ) : ℝ:=
  (1 - x) * y / (1 - x * b)
theorem ii {x b : ℝ} (hx : x ∈ Ico 0 1) (hb : b ∈ Icc 0 1) :
    0 < 1 - x * b:=
  sub_pos.mpr ((mul_le_of_le_one_right hx.1 hb.2).trans_lt hx.2)
theorem kN {x b : ℝ}
    (hx : x ∈ Ico 0 1) (hb : b ∈ Icc 0 1) :
    IsProbabilityMeasure (eg x b):=by
  constructor
  rw [eg,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel]
  · rw [ej ⟨hx.1,hx.2.le⟩ hb]
    exact ENNReal.ofReal_ne_zero_iff.mpr (ii hx hb)
  · exact measure_ne_top _ _
theorem nX {x u : ℝ} (hx : 0 ≤ x) (hu : u ≤ 1) :
    a1 (Ico x u) = ENNReal.ofReal (u - x):=by
  have fj : Ico x u ⊆ Icc 0 1:=fun _ h ↦ ⟨hx.trans h.1,h.2.le.trans hu⟩
  rw [a1,Measure.restrict_apply measurableSet_Ico,
    inter_eq_left.mpr fj,Real.volume_Ico]
theorem lO {x y b u : ℝ} (hx : x ∈ Ico 0 1)
    (hy : y ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hyb : y ≤ b) (hu : u ∈ Icc x 1) :
    eg x b (Iio u ×ˢ Iio y) = ENNReal.ofReal ((u - x) * y / (1 - x * b)):=by
  have rc : (Iio u ×ˢ Iio y) ∩ (Iio x ×ˢ Iio b)ᶜ = Ico x u ×ˢ Iio y:=by
    ext p
    simp only [mem_inter_iff,mem_prod,mem_Iio,mem_Ico,mem_compl_iff]
    exact ⟨fun h ↦ ⟨⟨le_of_not_gt fun hp ↦ h.2 ⟨hp,h.1.2.trans_le hyb⟩,h.1.1⟩,h.1.2⟩,
      fun h ↦ ⟨⟨h.1.2,h.2⟩,fun hp ↦ h.1.1.not_gt hp.1⟩⟩
  rw [eg,Measure.smul_apply,smul_eq_mul,
    ej ⟨hx.1,hx.2.le⟩ hb,eL,
    Measure.restrict_apply (measurableSet_Iio.prod measurableSet_Iio),rc,Measure.prod_prod,
    nX hx.1 hu.2,dx hy,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hu.1),
    ENNReal.ofReal_div_of_pos (ii hx hb),div_eq_mul_inv,mul_comm]
theorem oU {x y b u : ℝ} (hx : x ∈ Ico 0 1)
    (hy : y ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hyb : y ≤ b) (hu : u ∈ Icc x 1) :
    eg x b (Iio u ×ˢ Iio y)ᶜ =
      ENNReal.ofReal (1 - (u - x) * y / (1 - x * b)):=by
  let:=kN hx hb
  rw [measure_compl (measurableSet_Iio.prod measurableSet_Iio) (measure_ne_top _ _),
    measure_univ,lO hx hy hb hyb hu,
    ENNReal.ofReal_sub _ (div_nonneg (mul_nonneg (sub_nonneg.mpr hu.1) hy.1)
      (ii hx hb).le),ENNReal.ofReal_one]
theorem fq {x y b : ℝ} (hx : x ∈ Ico 0 1)
    (hy : y ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    (1 - x) * y ≤ d2 x y b /\ d2 x y b ≤ y:=by
  have hnum : 0 ≤ (1 - x) * y:=mul_nonneg (sub_nonneg.mpr hx.2.le) hy.1
  have hden:=ii hx hb
  unfold d2
  constructor
  · rw [le_div_iff₀ hden]
    exact mul_le_of_le_one_right hnum (sub_le_self _ (mul_nonneg hx.1 hb.1))
  · rw [div_le_iff₀ hden,mul_comm y]
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_left (mul_le_of_le_one_right hx.1 hb.2) _) hy.1
theorem mD {ι : Type*} [Fintype ι] {x v b₀ : ℝ}
    {y b : ι->ℝ} (hx : x ∈ Ico 0 1) (hv : v ∈ Icc 0 1) (hb₀ : b₀ ∈ Icc 0 1)
    (hy : ∀ k,y k ∈ Icc 0 1) (hb : ∀ k,b k ∈ Icc 0 1)
    (hyb : ∀ k,y k ≤ b k) :
    ((eg x b₀).prod (Measure.pi fun k ↦ eg x (b k)))
        (ci x v y) =
      ENNReal.ofReal (d2 x v b₀ *
        scoreRowMass Finset.univ (fun k ↦ d2 x (y k) (b k)) 0 1):=by
  let T : Set (ℝ × ℝ):=Ioi x ×ˢ Iio v
  let m:=eg x b₀
  let m':=Measure.pi fun k ↦ eg x (b k)
  let r (k : ι):=y k / (1 - x * b k)
  let F (u : ℝ):=scoreRowKernel Finset.univ r (u - x)
  have hT : MeasurableSet T:=measurableSet_Ioi.prod measurableSet_Iio
  have hF : Continuous F:=(kT Finset.univ r).comp
    (continuous_id.sub continuous_const)
  have pa (u : ℝ) (hu : u ∈ Icc x 1) : ∀ k,0 ≤ 1 - (u - x) * r k:=by
    intro k
    apply sub_nonneg.mpr
    calc
      _ ≤ (1 - x) * r k:=mul_le_mul_of_nonneg_right (sub_le_sub_right hu.2 _)
        (div_nonneg (hy k).1 (ii hx (hb k)).le)
      _ = d2 x (y k) (b k):=(mul_div_assoc ..).symm
      _ ≤ y k:=(fq hx (hy k) (hb k)).2
      _ ≤ 1:=(hy k).2
  have hsupp : ∀ᵐ uv ∂m,uv ∈ Icc 0 1 ×ˢ Icc 0 1:=by
    apply Measure.ae_smul_measure
    unfold eL a1
    rw [Measure.prod_restrict]
    exact ae_restrict_of_ae (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc))
  have qd :
      (fun uv ↦ m' (Prod.mk uv ⁻¹' ci x v y)) =ᵐ[m]
        T.indicator (fun uv ↦ ENNReal.ofReal (F uv.1)):=by
    filter_upwards [hsupp] with uv huv
    by_cases ht : uv ∈ T
    · have hu : uv.1 ∈ Icc x 1:=⟨(show x < uv.1 from ht.1).le,huv.1.2⟩
      have pU : Prod.mk uv ⁻¹' ci x v y =
          univ.pi (fun k ↦ (Iio uv.1 ×ˢ Iio (y k))ᶜ):=by
        ext z
        simp only [mem_preimage,ci,mem_ofPred_eq,mem_pi,mem_univ,
          true_implies,mem_compl_iff,mem_prod,mem_Iio]
        exact ⟨fun h ↦ h.2.2,fun h ↦ ⟨ht.1,ht.2,h⟩⟩
      rw [pU,Set.indicator_of_mem ht]
      change (Measure.pi _ _) = ENNReal.ofReal (F uv.1)
      rw [Measure.pi_pi]
      simp_rw [oU hx (hy _) (hb _) (hyb _) hu]
      unfold F scoreRowKernel r
      simp only [mul_div_assoc]
      exact (ENNReal.ofReal_prod_of_nonneg fun k _ ↦ pa uv.1 hu k).symm
    · have pU : Prod.mk uv ⁻¹' ci x v y = ∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun z hz ↦ ht ⟨hz.1,hz.2.1⟩
      rw [pU,measure_empty,Set.indicator_of_notMem ht]
  change (m.prod m') (ci x v y) = _
  rw [Measure.prod_apply (dM x v y),
    lintegral_congr_ae qd,lintegral_indicator hT]
  have fj : T ⊆ (Iio x ×ˢ Iio b₀ : Set (ℝ × ℝ))ᶜ:=
    fun _ h h' ↦ (show x < _ from h.1).asymm (show _ < x from h'.1)
  have qv : a1.restrict (Ioi x) = volume.restrict (Ioc x 1):=by
    rw [a1,Measure.restrict_restrict measurableSet_Ioi]
    congr 1
    ext u
    change (x < u /\ 0 ≤ u /\ u ≤ 1) ↔ (x < u /\ u ≤ 1)
    exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,hx.1.trans h.1.le,h.2⟩⟩
  have sk : m.restrict T =
      (ENNReal.ofReal (1 - x * b₀))⁻¹ •
        ((volume.restrict (Ioc x 1)).prod (a1.restrict (Iio v))):=by
    dsimp [m,eg]
    rw [Measure.restrict_smul,ej ⟨hx.1,hx.2.le⟩ hb₀,
      eL,Measure.restrict_restrict_of_subset fj]
    change _ • (a1.prod a1).restrict (Ioi x ×ˢ Iio v) = _
    rw [← Measure.prod_restrict,qv]
  have hoff (t : ℝ) : F (x + (1 - x) * t) =
      scoreRowKernel Finset.univ (fun k ↦ d2 x (y k) (b k)) t:=by
    unfold F scoreRowKernel
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    unfold r d2
    ring
  have haff : (1 - x) *
      scoreRowMass Finset.univ (fun k ↦ d2 x (y k) (b k)) 0 1 =
        ∫ u in x..1,F u:=by
    have h:=intervalIntegral.smul_integral_comp_add_mul (a:=(0 : ℝ)) (b:=1)
      F (1 - x) x
    simp only [smul_eq_mul,mul_zero,add_zero,mul_one,hoff] at h
    simpa only [show x + (1 - x) = 1 by ring,scoreRowMass] using h
  rw [sk,lintegral_smul_measure]
  rw [show (fun uv : ℝ × ℝ ↦ ENNReal.ofReal (F uv.1)) =
      (fun uv : ℝ × ℝ ↦ ENNReal.ofReal (F uv.1) * (1 : ℝ≥0∞)) by simp only [mul_one]]
  rw [lintegral_prod_mul hF.measurable.ennreal_ofReal.aemeasurable measurable_const.aemeasurable,
    lintegral_const,one_mul,Measure.restrict_apply_univ,dx hv,
    smul_eq_mul]
  have rr :
      (∫⁻ u in Ioc x 1,ENNReal.ofReal (F u)) = ENNReal.ofReal (∫ u in x..1,F u):=by
    rw [intervalIntegral.integral_of_le hx.2.le,ofReal_integral_eq_lintegral_ofReal]
    · exact (hF.intervalIntegrable _ _).1
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc x 1))]
        with u hu
      exact Finset.prod_nonneg fun k _ ↦ pa u ⟨hu.1.le,hu.2⟩ k
  rw [rr,← haff,ENNReal.ofReal_mul (sub_nonneg.mpr hx.2.le)]
  have sH :
      ENNReal.ofReal (d2 x v b₀) =
        (ENNReal.ofReal (1 - x * b₀))⁻¹ * (ENNReal.ofReal (1 - x) * ENNReal.ofReal v):=by
    rw [d2,ENNReal.ofReal_div_of_pos (ii hx hb₀),
      ENNReal.ofReal_mul (sub_nonneg.mpr hx.2.le),div_eq_mul_inv,mul_comm]
  rw [ENNReal.ofReal_mul ((mul_nonneg (sub_nonneg.mpr hx.2.le) hv.1).trans
    (fq hx hv hb₀).1),sH]
  ac_rfl
def cv {n : ℕ} {μ ν : ztM n} (d : ag μ ν) :
    al n:=
  fun q ↦ (ai d q.val.1,ah d (ν q.val.1))
@[simp] theorem diagonalPairAt_jointRightDiagonal {n : ℕ} {μ ν : ztM n}
    (d : ag μ ν) (j : Fin n) :
    aL (cv d) j =
      (ai d j,ah d (ν j)):=
  rfl
@[simp] theorem jointRightDiagonal_split {n : ℕ} (μ ν : ztM n) (x : aa n) :
    cv (aj μ ν x).1 = (aw ν x).1:=by
  funext q
  obtain ⟨⟨i,j⟩,h⟩:=q
  change i = j at h
  subst j
  change aL (cv (aj μ ν x).1) i =
    aL (aw ν x).1 i
  simp [bq]
theorem iL {n : ℕ} (μ ν : ztM n)
    (x : aa n) (hs : aG x ν) (ht : ∀ r,Function.Injective (x r))
    (i : ds μ ν) (j : aU i) :
    fO (aj μ ν x).2 i ∈
        aZ (cv (aj μ ν x).1) i.val j ↔
      a4 (au x) ν i.val (ν j.val):=by
  have qI : fO (aj μ ν x).2 i =
      ex n (aw ν x).2 i.val:=by
    funext k
    change (aj μ ν x).2 (cY i k) =
      (aw ν x).2 ⟨(i.val,k.val),k.property⟩
    rw [cL,bZ]
    rfl
  rw [qI,jointRightDiagonal_split]
  exact ⟨kI ν x ht i.val j,
    kE ν x hs ht i.val j⟩
noncomputable def gl {n : ℕ} {μ ν : ztM n}
    (d : ag μ ν) (i : ds μ ν) (j : Fin n) : ℝ:=
  d2 (ai d i.val)
    (ah d (ν j))
    (max (ak d (ν j)) (ah d (ν j)))
theorem mc {n : ℕ} {μ ν : ztM n}
    (d : ag μ ν) (i : ds μ ν) (j : aU i)
    (hx : ai d i.val ∈ Ico 0 1)
    (hL : ∀ w,ak d w ∈ Icc 0 1)
    (hR : ∀ w,ah d w ∈ Icc 0 1) :
    f3 d i (aZ (cv d) i.val j) =
      ENNReal.ofReal (gl d i j.val *
        scoreRowMass Finset.univ
          (fun k : {k : aU i // k ≠ j} ↦
            gl d i k.val.val) 0 1):=by
  let x:=ai d i.val
  let y (k : aU i):=ah d (ν k.val)
  let b (k : aU i):=
    max (ak d (ν k.val)) (y k)
  let m (k : aU i):=eg x (b k)
  have hb (k : aU i) : b k ∈ Icc 0 1:=
    ⟨(hL _).1.trans (le_max_left _ _),max_le (hL _).2 (hR _).2⟩
  have qI : f3 d i = Measure.pi m:=by
    unfold f3
    congr 1
    funext k
    exact na d i k
  rw [qI]
  have rV:=fh m j
  have hevent : aZ (cv d) i.val j =
      (fun r : aU i->ℝ × ℝ ↦
        (r j,fun k : {k : aU i // k ≠ j} ↦ r k.val)) ⁻¹'
        ci x (y j)
          (fun k : {k : aU i // k ≠ j} ↦ y k.val):=by
    ext r
    simp only [aZ,diagonalPairAt_jointRightDiagonal,mem_preimage,
      ci,mem_ofPred_eq]
    rfl
  rw [hevent,rV.measure_preimage
    (dM _ _ _).nullMeasurableSet]
  exact mD hx (hR _) (hb j) (fun _ ↦ hR _)
    (fun k ↦ hb k.val) (fun _ ↦ le_max_right _ _)
theorem fW {n : ℕ} (μ ν : ztM n) :
    ∀ᵐ d ∂b8 μ ν,∀ᵐ v ∂cF d,
      d ∈ bg μ ν->
      let x:=(aj μ ν).symm (d,v)
      (∀ row,Function.Injective (x row)) /\ aG x μ /\ aG x ν:=by
  have ht : ∀ᵐ z ∂((b8 μ ν).prod (b4 μ ν)),
      ∀ row,Function.Injective ((aj μ ν).symm z row):=
    ((dw μ ν).symm).quasiMeasurePreserving.ae
      (dX n)
  filter_upwards [Measure.ae_ae_of_ae_prod ht] with d hd
  have hv : ∀ᵐ v ∂(b4 μ ν).restrict (aB d),
      (∀ row,Function.Injective ((aj μ ν).symm (d,v) row)) /\
        v ∈ aB d:=
    (ae_restrict_of_ae hd).and (ae_restrict_mem (ft d))
  have hv':=Measure.ae_smul_measure hv
    (b4 μ ν (aB d))⁻¹
  filter_upwards [hv'] with v hv'
  intro hm
  let x:=(aj μ ν).symm (d,v)
  exact ⟨hv'.1,(fQ μ ν x).2 (by
    simpa only [x,MeasurableEquiv.apply_symm_apply] using And.intro hm hv'.2)⟩
theorem jH {n : ℕ} (μ ν : ztM n) :
    ∀ᵐ d ∂b8 μ ν,∀ᵐ v ∂cF d,
      d ∈ bg μ ν->
      ∀ (i : ds μ ν) (j : aU i),
        let x:=(aj μ ν).symm (d,v)
        fO v i ∈ aZ (cv d) i.val j ↔
          a4 (au x) ν i.val (ν j.val):=by
  filter_upwards [fW μ ν] with d hd
  filter_upwards [hd] with v hv
  intro hm i j
  let x:=(aj μ ν).symm (d,v)
  obtain ⟨ht,-,hs⟩:=hv hm
  simpa only [x,MeasurableEquiv.apply_symm_apply] using
    iL μ ν x hs ht i j
theorem gN {n : ℕ} (μ ν : ztM n) :
    ∀ᵐ d ∂b8 μ ν,
      (∀ i,ax d i ∈ Ico 0 1) /\
      (∀ i,ai d i ∈ Ico 0 1) /\
      (∀ w,ak d w ∈ Icc 0 1) /\
      (∀ w,ah d w ∈ Icc 0 1):=by
  have hu : ∀ᵐ t ∂a1,t ∈ Icc 0 1:=ae_restrict_mem measurableSet_Icc
  have hne : ∀ᵐ t ∂a1,t ≠ 1:=ae_iff.mpr (by simp)
  have hu' : ∀ᵐ t ∂a1,t ∈ Ico 0 1:=by
    filter_upwards [hu,hne] with t ht ht'
    exact ⟨ht.1,lt_of_le_of_ne ht.2 ht'⟩
  have hp : ∀ᵐ z ∂b7,z.1 ∈ Ico 0 1 /\ z.2 ∈ Icc 0 1:=
    ((Measure.quasiMeasurePreserving_fst (μ:=a1)
      (ν:=a1)).ae hu').and
      ((Measure.quasiMeasurePreserving_snd (μ:=a1)
        (ν:=a1)).ae hu)
  have hd : ∀ᵐ d ∂b8 μ ν,∀ q,(d q).1 ∈ Ico 0 1 /\ (d q).2 ∈ Icc 0 1:=
    ae_all_iff.2 fun q ↦ (Measure.tendsto_eval_ae_ae
      (μ:=fun _ : bA μ ν ↦ b7) (i:=q)).eventually hp
  filter_upwards [hd] with d h
  exact ⟨fun i ↦ (h ⟨(i,μ i),Or.inl rfl⟩).1,
    fun i ↦ (h ⟨(i,ν i),Or.inr rfl⟩).1,
    fun w ↦ (h ⟨(μ.symm w,w),Or.inl (μ.apply_symm_apply w)⟩).2,
    fun w ↦ (h ⟨(ν.symm w,w),Or.inr (ν.apply_symm_apply w)⟩).2⟩
def ng {n : ℕ} {μ ν : ztM n} (d : ag μ ν) :
    al n:=
  fun q ↦ (ai d q.val.1,
    max (ak d (ν q.val.1)) (ah d (ν q.val.1)))
theorem gI
    {n : ℕ} {μ ν : ztM n} (d : ag μ ν) (i : ds μ ν)
    (hx : ai d i.val ∈ Ico 0 1)
    (hL : ∀ w,ak d w ∈ Icc 0 1)
    (hR : ∀ w,ah d w ∈ Icc 0 1) :
    f3 d i = normalizedStableScoreRowLaw (ng d) i.val:=by
  let x:=ai d i.val
  let b (j : aU i):=
    max (ak d (ν j.val)) (ah d (ν j.val))
  let m (j : aU i):=eL x (b j)
  have rN : stableScoreRowLaw (ng d) i.val = Measure.pi m:=rfl
  rw [f3,normalizedStableScoreRowLaw,rN,Measure.pi_univ]
  simp_rw [na,eg]
  change Measure.pi (fun j ↦ (m j univ)⁻¹ • m j) = (∏ j,m j univ)⁻¹ • Measure.pi m
  rw [ENNReal.prod_inv_distrib (fun _ _ _ _ _ ↦ Or.inr (measure_ne_top _ _))]
  refine qo m _ fun j ↦ ENNReal.inv_ne_top.mpr ?_
  have hb : b j ∈ Icc 0 1:=
    ⟨(hL _).1.trans (le_max_left _ _),max_le (hL _).2 (hR _).2⟩
  change eL x (b j) univ ≠ 0
  rw [ej ⟨hx.1,hx.2.le⟩ hb]
  exact ENNReal.ofReal_ne_zero_iff.mpr (ii hx hb)
section FiniteOutcomes
variable {n : ℕ} {μ ν : ztM n} [MeasurableSpace (Option (Fin n))]
noncomputable def fR (d : ag μ ν)
    (v : cQ μ ν) (i : Fin n) : Option (Fin n):=
  if hi : μ i = ν i then c9 (cv d) i
    (fO v ⟨i,hi⟩) else none
noncomputable def e4 (d : ag μ ν) (i : Fin n) :
    Measure (Option (Fin n)):=
  if hi : μ i = ν i then (f3 d ⟨i,hi⟩).map
    (c9 (cv d) i) else Measure.dirac none
theorem iK (d : ag μ ν)
    (ok : b4 μ ν (aB d) ≠ 0) (i : Fin n) :
    IsProbabilityMeasure (e4 d i):=by
  unfold e4
  split
  · rename_i hi
    let:=fH d ok (⟨i,hi⟩ : ds μ ν)
    exact Measure.isProbabilityMeasure_map (dh _ _).aemeasurable
  · infer_instance
theorem nJ {ι : Type*} [Fintype ι]
    [MeasurableSpace (Option ι)] (P : ι->Prop) [DecidablePred P]
    (m : Subtype P->Measure (Option ι)) [∀ i,IsProbabilityMeasure (m i)] :
    MeasurePreserving
      (fun v : Subtype P->Option ι ↦ fun i ↦ if hi : P i then v ⟨i,hi⟩ else none)
      (Measure.pi m)
      (Measure.pi fun i ↦ if hi : P i then m ⟨i,hi⟩ else Measure.dirac none):=by
  classical
  let f (v : Subtype P->Option ι) (i : ι):=if hi : P i then v ⟨i,hi⟩ else none
  let m' (i : ι):=if hi : P i then m ⟨i,hi⟩ else Measure.dirac none
  let (i : ι) : IsProbabilityMeasure (m' i):=by
    dsimp only [m']
    split <;> infer_instance
  have hf : Measurable f:=by
    refine measurable_pi_iff.2 fun i ↦ ?_
    dsimp only [f]
    split
    · exact measurable_pi_apply _
    · exact measurable_const
  refine ⟨hf,(Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs),
    ← Fintype.prod_subtype_mul_prod_subtype P (fun i ↦ m' i (s i))]
  have ok : (∏ i : Subtype P,m' i.val (s i.val)) = ∏ i : Subtype P,m i (s i.val):=
    Finset.prod_congr rfl fun i _ ↦ by simp only [m',dif_pos i.property]
  rw [ok]
  by_cases h : ∀ i : {i // ¬P i},(none : Option ι) ∈ s i.val
  · have pU : f ⁻¹' univ.pi s = univ.pi (fun i : Subtype P ↦ s i.val):=by
      ext v
      simp only [mem_preimage,mem_pi,mem_univ,forall_true_left,f]
      exact ⟨fun hv i ↦ by simpa only [dif_pos i.property] using hv i.val,
        fun hv i ↦ by
          by_cases hi : P i
          · simpa only [dif_pos hi] using hv ⟨i,hi⟩
          · simpa only [dif_neg hi] using h ⟨i,hi⟩⟩
    have hc : (∏ i : {i // ¬P i},m' i.val (s i.val)) = 1:=by
      apply Finset.prod_eq_one
      intro i _
      simp only [m',dif_neg i.property,Measure.dirac_apply' _ (hs i.val),indicator_of_mem (h i),
        Pi.one_apply]
    rw [pU,Measure.pi_pi,hc,mul_one]
  · push Not at h
    obtain ⟨i,hi⟩:=h
    have pU : f ⁻¹' univ.pi s = ∅:=by
      refine eq_empty_iff_forall_notMem.mpr fun v hv ↦ hi ?_
      simpa only [f,dif_neg i.property] using Set.mem_pi.mp hv i.val (Set.mem_univ _)
    have hc : (∏ i : {i // ¬P i},m' i.val (s i.val)) = 0:=by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp only [m',dif_neg i.property,Measure.dirac_apply' _ (hs i.val),indicator_of_notMem hi]
    rw [pU,measure_empty,hc,mul_zero]
theorem kg (d : ag μ ν)
    (ok : b4 μ ν (aB d) ≠ 0) :
    MeasurePreserving (fR d) (cF d)
      (Measure.pi (e4 d)):=by
  let f (i : ds μ ν):=c9 (cv d) i.val
  let m (i : ds μ ν):=(f3 d i).map (f i)
  let (i : ds μ ν):=fH d ok i
  let (i : ds μ ν) : IsProbabilityMeasure (m i):=by
    dsimp [m]
    exact Measure.isProbabilityMeasure_map (dh _ _).aemeasurable
  have rV : MeasurePreserving (fun r i ↦ f i (r i)) (Measure.pi (f3 d))
      (Measure.pi m):=by
    refine measurePreserving_pi _ _ fun i ↦ ⟨?_,rfl⟩
    exact dh _ _
  exact ((nJ (fun i ↦ μ i = ν i) m).comp rV).comp
    (lY d ok)
omit [MeasurableSpace (Option (Fin n))] in
theorem ik (μ ν : ztM n) :
    ∀ᵐ d ∂b8 μ ν,∀ᵐ v ∂cF d,
      d ∈ bg μ ν->
      ∀ (i : ds μ ν) (j : aU i),
        let x:=(aj μ ν).symm (d,v)
        fR d v i.val = some j.val ↔
          a4 (au x) ν i.val (ν j.val):=by
  filter_upwards [fW μ ν,
    jH μ ν] with d hd he
  filter_upwards [hd,he] with v hv hr
  intro hm i j
  let x:=(aj μ ν).symm (d,v)
  have ht:=(hv hm).1
  have qz : Function.Injective (fun k : aU i ↦ (fO v i k).1):=by
    intro k l h
    apply Subtype.ext
    apply ν.injective
    apply ht (Sum.inl i.val)
    have hval (a : aU i) : (fO v i a).1 =
        x (Sum.inl i.val) (ν a.val):=by
      change (v (cY i a)).1 = _
      rw [← show (aj μ ν x).2 = v by
        simp only [x,MeasurableEquiv.apply_symm_apply]]
      rw [cL]
      rfl
    simpa only [hval] using h
  rw [fR,dif_pos i.property,
    gg _ _ _ j qz]
  exact hr hm i j
variable [MeasurableSingletonClass (Option (Fin n))]
theorem nP (d : ag μ ν)
    (i : ds μ ν) (j : aU i)
    (hx : ai d i.val ∈ Ico 0 1)
    (hL : ∀ w,ak d w ∈ Icc 0 1)
    (hR : ∀ w,ah d w ∈ Icc 0 1) :
    e4 d i.val {some j.val} =
      f3 d i (aZ (cv d) i.val j):=by
  rw [e4,dif_pos i.property,
    Measure.map_apply (dh _ _) (measurableSet_singleton _)]
  apply measure_congr
  rw [gI d i hx hL hR]
  filter_upwards [iR (ng d) i.val]
    with r hr
  exact propext (gg (cv d) i.val r j hr)
theorem lJ (d : ag μ ν)
    (i : ds μ ν) (j : aU i)
    (hx : ai d i.val ∈ Ico 0 1)
    (hL : ∀ w,ak d w ∈ Icc 0 1)
    (hR : ∀ w,ah d w ∈ Icc 0 1) {X : ℝ}
    (hX : ai d i.val ≤ X) :
    let y:=fun k : Fin n ↦ ah d (ν k)
    let Y:=∑ k,y k
    0 < Y->ENNReal.ofReal ((1 - (X + 1 / Y)) * (y j.val / Y)) ≤
      e4 d i.val {some j.val}:=by
  intro y Y hY
  let x:=ai d i.val
  let K:={k : aU i // k ≠ j}
  let a (k : K):=gl d i k.val.val
  have hw (k : Fin n) : (1 - x) * y k ≤ gl d i k /\
      gl d i k ≤ y k:=
    fq hx (hR _) ⟨(hL _).1.trans (le_max_left _ _),
      max_le (hL _).2 (hR _).2⟩
  have h₀ (k : Fin n) : 0 ≤ gl d i k:=
    (mul_nonneg (sub_nonneg.mpr hx.2.le) (hR _).1).trans (hw k).1
  have pT : ∑ k : K,a k ≤ Y:=
    by
      have qz : Function.Injective (fun k : K ↦ k.val.val):=fun _ _ h ↦ Subtype.ext (Subtype.ext h)
      calc ∑ k : K,a k ≤ ∑ k : K,y k.val.val:=Finset.sum_le_sum fun k _ ↦ (hw _).2
        _ = ∑ k ∈ Finset.univ.map ⟨_,qz⟩,y k:=(Finset.sum_map Finset.univ ⟨_,qz⟩ y).symm
        _ ≤ Y:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ (hR _).1
  have hm:=nl (J:=Finset.univ) (a:=a)
    (fun k _ ↦ ⟨h₀ _,(hw _).2.trans (hR _).2⟩) pT
  have sH : 1 - (X + 1 / Y) ≤ (1 - x) * Y / (1 + Y):=by
    apply (le_div_iff₀ (by linarith only [hY])).mpr
    have hgap : 0 ≤ (X - x) * Y:=mul_nonneg (sub_nonneg.mpr hX) hY.le
    nlinarith only [hgap,hx.1.trans hX,div_mul_cancel₀ (1 : ℝ) hY.ne',
      one_div_nonneg.mpr hY.le]
  rw [nP d i j hx hL hR,mc d i j hx hL hR]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (1 - x) * Y / (1 + Y) * (y j.val / Y):=
      mul_le_mul_of_nonneg_right sH (div_nonneg (hR _).1 hY.le)
    _ = ((1 - x) * y j.val) * (1 / (1 + Y)):=by field_simp [hY.ne']
    _ ≤ gl d i j.val * scoreRowMass Finset.univ a 0 1:=
      mul_le_mul (hw _).1 hm (by positivity) (h₀ _)
end FiniteOutcomes
theorem jI {n : ℕ} (μ ν : ztM n) :
    ∀ᵐ d ∂b8 μ ν,∀ᵐ v ∂cF d,
      d ∈ bg μ ν->
      ∀ σ : Equiv.Perm (Fin n),σ.IsCycle->(∀ i ∈ σ.support,μ i = ν i)->
        let x:=(aj μ ν).symm (d,v)
        (∀ i ∈ σ.support,fR d v i = some (σ i)) ↔
          ab (au x) ν σ:=by
  filter_upwards [ik μ ν] with d hd
  filter_upwards [hd] with v hv
  intro hm σ hσ hC
  have rO (i : Fin n) (hi : σ i ≠ i):=
    hv hm ⟨i,hC i (Equiv.Perm.mem_support.mpr hi)⟩ ⟨σ i,hi.symm⟩
  exact ⟨fun h ↦ (ab.mk (hσ) (fun i hi ↦ (rO i hi).mp (h i (Equiv.Perm.mem_support.mpr hi)))),
    fun h i hi ↦ (rO i (Equiv.Perm.mem_support.mp hi)).mpr
      ((ab.successor h) i (Equiv.Perm.mem_support.mp hi))⟩
end StepC
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators
namespace StepC
variable {n : ℕ}
def dQ (μ ν : ztM n) (L : ℕ) : Set (aa n):=
  {x | ((cC (au x) μ ν L).card : ℝ) <
    (9 / 10 : ℝ) * Real.log L}
def bh (μ ν : ztM n) (L : ℕ) : Set (aa n):=
  {x | ((e5 (au x) μ ν L).card : ℝ) <
    (9 / 10 : ℝ) * Real.log L}
theorem kj (μ ν : ztM n) (L : ℕ) :
    MeasurableSet (dQ μ ν L):=
  bB n (MeasurableSet.of_discrete :
    MeasurableSet {p : ztP n | ((cC p μ ν L).card : ℝ) <
      (9 / 10 : ℝ) * Real.log L})
theorem eI (μ ν : ztM n) (L : ℕ) :
    MeasurableSet (bh μ ν L):=
  bB n (MeasurableSet.of_discrete :
    MeasurableSet {p : ztP n | ((e5 p μ ν L).card : ℝ) <
      (9 / 10 : ℝ) * Real.log L})
theorem gm {b : ℝ} {K L : ℕ}
    (hL : 2 ≤ L) (μ ν : ztM n) :
    av (b1 b K L) μ ν ⊆
      dQ μ ν L ∪ bh μ ν L:=by
  intro x hx
  by_contra h
  have h1:=not_lt.mp (fun h1 ↦ h (Or.inl h1) :
    ¬ ((cC (au x) μ ν L).card : ℝ) < (9 / 10 : ℝ) * Real.log L)
  have h2:=not_lt.mp (fun h2 ↦ h (Or.inr h2) :
    ¬ ((e5 (au x) μ ν L).card : ℝ) < (9 / 10 : ℝ) * Real.log L)
  have hl : 0 < Real.log (L : ℝ):=Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hc:=hx.2.2.2.rank.forced_background_card_le
  linarith
end StepC
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepC
variable {n : ℕ} {μ ν : ztM n}
def ca (μ ν : ztM n) : Fs (Fin n):=
  Finset.univ.filter fun i ↦ μ i = ν i
@[simp] theorem mem_jointBackgroundLabels {i : Fin n} :
    i ∈ ca μ ν ↔ μ i = ν i:=by
  simp [ca]
def cg (d : ag μ ν) : ℝ:=
  ∑ j : Fin n,ah d (ν j)
noncomputable def eF (d : ag μ ν) (j : Fin n) : ℝ:=
  ah d (ν j) / cg d
noncomputable def jointBackgroundArcError (d : ag μ ν) (X : ℝ) : ℝ:=
  X + 1 / cg d
@[simp] theorem jointBackgroundFemaleTotal_split (μ ν : ztM n) (x : aa n) :
    cg (aj μ ν x).1 = aO x ν:=by
  rw [es]
  unfold cg
  exact Finset.sum_congr rfl fun j _ ↦ jointWomanSpouseScoreRight_split μ ν x (ν j)
@[simp] theorem jointBackgroundWeight_split (μ ν : ztM n) (x : aa n) (j : Fin n) :
    eF (aj μ ν x).1 j =
      aI x ν (ν j) / aO x ν:=by
  rw [eF,jointBackgroundFemaleTotal_split,
    jointWomanSpouseScoreRight_split,aI]
theorem fL (μ ν : ztM n) :
    Measurable (cg (μ:=μ) (ν:=ν)):=
  Finset.measurable_sum _ fun _ _ ↦ measurable_snd.comp (measurable_pi_apply _)
theorem mw (μ ν : ztM n) (j : Fin n) :
    Measurable (fun d : ag μ ν ↦ eF d j):=
  (measurable_snd.comp (measurable_pi_apply _)).div (fL μ ν)
structure e3 (d : ag μ ν) (L : ℕ) (X : ℝ) : Prop where
  total_pos : 0 < cg d
  male_le : ∀ i,ai d i ≤ X
  arc_loss : (L : ℝ) * jointBackgroundArcError d X ≤ 1 / 100
  label_loss : c8 (ca μ ν) (eF d) L ≤
    1 / 100
theorem jC (d : ag μ ν)
    (hR : ∀ w,ah d w ∈ Icc 0 1)
    (hY : 0 < cg d) (i : Fin n) :
    0 ≤ eF d i:=div_nonneg (hR _).1 hY.le
theorem kQ (d : ag μ ν)
    (hY : 0 < cg d) : ∑ i,eF d i = 1:=by
  unfold eF
  rw [← Finset.sum_div]
  exact div_self hY.ne'
theorem e3.arcError_mem {d : ag μ ν} {L : ℕ} {X : ℝ}
    (h : e3 d L X) (hL : 2 ≤ L) (hX : 0 ≤ X) :
    jointBackgroundArcError d X ∈ Icc 0 1:=by
  have hδ:=add_nonneg hX (one_div_nonneg.mpr h.total_pos.le)
  have hL' : 1 ≤ (L : ℝ):=by exact_mod_cast (show 1 ≤ L by omega)
  exact ⟨hδ,(le_mul_of_one_le_left hδ hL').trans (h.arc_loss.trans (by norm_num))⟩
theorem e3.arcLower
    [MeasurableSpace (Option (Fin n))] [MeasurableSingletonClass (Option (Fin n))]
    {d : ag μ ν} {L : ℕ} {X : ℝ} (h : e3 d L X)
    [∀ i,IsProbabilityMeasure (e4 d i)]
    (hmR : ∀ i,ai d i ∈ Ico 0 1)
    (hfL : ∀ w,ak d w ∈ Icc 0 1)
    (hfR : ∀ w,ah d w ∈ Icc 0 1) :
    gy (e4 d) (ca μ ν)
      (eF d) (jointBackgroundArcError d X):=by
  intro i hi j _ hij
  let ic : ds μ ν:=⟨i,mem_jointBackgroundLabels.mp hi⟩
  let jc : aU ic:=⟨j,hij⟩
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
    (lJ d ic jc (hmR i) hfL hfR (h.male_le i) h.total_pos)
theorem fG
    (d : ag μ ν) {L : ℕ} (hL : 2 ≤ L) (kL : 100 ≤ Real.log (L : ℝ))
    {X : ℝ} (hX : 0 ≤ X)
    (hgeo : e3 d L X)
    (hmL : ∀ i,ax d i ∈ Ico 0 1)
    (hmR : ∀ i,ai d i ∈ Ico 0 1)
    (hfL : ∀ w,ak d w ∈ Icc 0 1)
    (hfR : ∀ w,ah d w ∈ Icc 0 1) :
    cF d {v |
      (d8 (ca μ ν) L (fR d v) : ℝ) <
        (9 / 10 : ℝ) * Real.log (L : ℝ)} ≤ ENNReal.ofReal (1200 / Real.log (L : ℝ)):=by
  classical
  let : MeasurableSpace (Option (Fin n)):=⊤
  let : DiscreteMeasurableSpace (Option (Fin n)):=⟨fun _ ↦ trivial⟩
  let C:=ca μ ν
  let p:=eF d
  let r:=e4 d
  have ok:=(fF d hmL hmR).ne'
  let (i : Fin n) : IsProbabilityMeasure (r i):=
    iK d ok i
  have hp : ∀ i,0 ≤ p i:=jC d hfR hgeo.total_pos
  let E : Set (Fin n->Option (Fin n)):={f | (d8 C L f : ℝ) <
    (9 / 10 : ℝ) * Real.log (L : ℝ)}
  change cF d (fR d ⁻¹' E) ≤ _
  rw [(kg d ok).measure_preimage
    (MeasurableSet.of_discrete : MeasurableSet E).nullMeasurableSet]
  exact kF r C hL p hp
    (kQ d hgeo.total_pos) (hgeo.arcError_mem hL hX) (hgeo.arcLower hmR hfL hfR)
    hgeo.arc_loss hgeo.label_loss kL
theorem iQ (μ ν : ztM n) (L : ℕ) :
    ∀ᵐ d ∂b8 μ ν,∀ᵐ v ∂cF d,
      d ∈ bg μ ν->
        d8 (ca μ ν) L (fR d v) =
          (e5 (au ((aj μ ν).symm
            (d,v))) μ ν L).card:=by
  classical
  filter_upwards [jI μ ν] with d hd
  filter_upwards [hd] with v hv
  intro hmark
  unfold d8 d7 e5 f4
  congr 1
  ext σ
  simp only [Finset.mem_filter,db,Finset.mem_Icc,Finset.mem_univ,true_and]
  have hC : σ.support ⊆ ca μ ν ↔
      Disjoint σ.support (ar μ ν).support:=by
    rw [Finset.disjoint_left]
    refine ⟨fun h i hi hrel ↦ Equiv.Perm.mem_support.mp hrel ?_,fun h i hi ↦ ?_⟩
    · simpa only [ar,Equiv.trans_apply,ν.symm_apply_eq] using
        mem_jointBackgroundLabels.mp (h hi)
    · simpa only [mem_jointBackgroundLabels,ar,Equiv.trans_apply,
        ν.symm_apply_eq] using Equiv.Perm.notMem_support.mp (h hi)
  constructor
  · rintro ⟨⟨qB,fj,-,qf⟩,hreal⟩
    exact ⟨⟨(hv hmark σ qB (fun i hi ↦ mem_jointBackgroundLabels.mp (fj hi))).mp hreal.2,
      qf⟩,hC.mp fj⟩
  · rintro ⟨⟨hexp,qf⟩,hdis⟩
    have fj:=hC.mpr hdis
    exact ⟨⟨(ab.isCycle hexp),fj,(ab.isCycle hexp).two_le_card_support,qf⟩,(ab.isCycle hexp),
      (hv hmark σ (ab.isCycle hexp) (fun i hi ↦ mem_jointBackgroundLabels.mp (fj hi))).mpr hexp⟩
theorem eE
    (μ ν : ztM n) {L : ℕ} (hL : 2 ≤ L) (kL : 100 ≤ Real.log (L : ℝ))
    {X : ℝ} (hX : 0 ≤ X) :
    ∀ᵐ d ∂b8 μ ν,d ∈ bg μ ν->
      e3 d L X->
      cF d ((fun v ↦ (aj μ ν).symm (d,v)) ⁻¹'
        bh μ ν L) ≤ ENNReal.ofReal (1200 / Real.log (L : ℝ)):=by
  filter_upwards [gN μ ν,
    iQ μ ν L] with d hd oE
  intro hmark hgeo
  have heq : ((fun v ↦ (aj μ ν).symm (d,v)) ⁻¹'
        bh μ ν L) =ᵐ[cF d]
      {v | (d8 (ca μ ν) L (fR d v) :
        ℝ) < (9 / 10 : ℝ) * Real.log (L : ℝ)}:=by
    filter_upwards [oE] with v hv
    apply propext
    change ((e5 (au ((aj μ ν).symm
      (d,v))) μ ν L).card : ℝ) < (9 / 10 : ℝ) * Real.log (L : ℝ) ↔
        (d8 (ca μ ν) L (fR d v) :
          ℝ) < (9 / 10 : ℝ) * Real.log (L : ℝ)
    rw [hv hmark]
  rw [measure_congr heq]
  exact fG d hL kL hX hgeo
    hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
theorem fA
    (μ ν : ztM n) {L : ℕ} (hL : 2 ≤ L) (kL : 100 ≤ Real.log (L : ℝ))
    {X : ℝ} (hX : 0 ≤ X)
    {D : Set (ag μ ν)} (hD : MeasurableSet D)
    (hgeo : ∀ᵐ d ∂b8 μ ν,d ∈ D->e3 d L X) :
    let A:={x | aG x μ /\ aG x ν /\ (aj μ ν x).1 ∈ D}
    aE n (A ∩ bh μ ν L) ≤
      ENNReal.ofReal (1200 / Real.log (L : ℝ)) * aE n A:=by
  let e:=aj μ ν
  let A:={x | aG x μ /\ aG x ν /\ (e x).1 ∈ D}
  let E:=bh μ ν L
  let g:=E.indicator (1 : aa n->ℝ≥0∞)
  let c:=ENNReal.ofReal (1200 / Real.log (L : ℝ))
  let W (d : ag μ ν):=b4 μ ν (aB d)
  have hE : MeasurableSet E:=eI μ ν L
  have hg : Measurable g:=measurable_const.indicator hE
  have hW (d : ag μ ν) :
      (∫⁻ _v,(1 : ℝ≥0∞) ∂(Measure.pi (d0 d))) = W d:=by
    rw [← cc,lintegral_const,one_mul,
      Measure.restrict_apply_univ]
  have hA : aE n A =
      ∫⁻ d in D ∩ bg μ ν,W d ∂b8 μ ν:=by
    calc
      _ = ∫⁻ _x in A,(1 : ℝ≥0∞) ∂aE n:=by
        rw [lintegral_const,one_mul,Measure.restrict_apply_univ]
      _ = ∫⁻ d in D ∩ bg μ ν,∫⁻ _v,(1 : ℝ≥0∞)
          ∂(Measure.pi (d0 d)) ∂b8 μ ν:=
        dG μ ν hD measurable_const
      _ = _:=lintegral_congr hW
  have hb : ∀ᵐ d ∂(b8 μ ν).restrict (D ∩ bg μ ν),
      (∫⁻ v,g (e.symm (d,v)) ∂(Measure.pi (d0 d))) ≤ c * W d:=by
    rw [ae_restrict_iff' (hD.inter (fU μ ν))]
    filter_upwards [eE μ ν
      hL kL hX,gN μ ν,hgeo] with d hd hu hgd ls
    have ok:=(fF d hu.1 hu.2.1).ne'
    let F:=(fun v ↦ e.symm (d,v)) ⁻¹' E
    have hF : MeasurableSet F:=hE.preimage
      (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
    have hsec :
        (fun v ↦ g (e.symm (d,v))) =
          F.indicator (1 : cQ μ ν->ℝ≥0∞):=by
      funext v
      change E.indicator (1 : aa n->ℝ≥0∞) (e.symm (d,v)) =
        F.indicator (1 : cQ μ ν->ℝ≥0∞) v
      by_cases h : v ∈ F
      · rw [Set.indicator_of_mem (show e.symm (d,v) ∈ E from h) _,Set.indicator_of_mem h]
        rfl
      · rw [Set.indicator_of_notMem (show e.symm (d,v) ∉ E from h) _,Set.indicator_of_notMem h]
    rw [← cc,
      fN d ok,
      lintegral_smul_measure,smul_eq_mul,hsec,lintegral_indicator_one hF,mul_comm]
    exact mul_le_mul_left (hd ls.2 (hgd ls.1)) _
  change aE n (A ∩ E) ≤ c * aE n A
  calc
    _ = ∫⁻ x in A,g x ∂aE n:=by
      change aE n (A ∩ E) =
        ∫⁻ x in A,E.indicator (1 : aa n->ℝ≥0∞) x ∂aE n
      rw [lintegral_indicator_one hE,Measure.restrict_apply hE,inter_comm]
    _ = ∫⁻ d in D ∩ bg μ ν,∫⁻ v,g (e.symm (d,v))
        ∂(Measure.pi (d0 d)) ∂b8 μ ν:=
      dG μ ν hD hg
    _ ≤ ∫⁻ d in D ∩ bg μ ν,c * W d ∂b8 μ ν:=
      lintegral_mono_ae hb
    _ = _:=by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hA]
end StepC
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepC
noncomputable def c4 (s : ℝ) : ℝ:=
  ∫ t,Real.exp (-s * t) ∂a1
theorem jh (s : ℝ) :
    Integrable (fun t ↦ Real.exp (-s * t)) a1:=
  (show Continuous (fun t : ℝ ↦ Real.exp (-s * t)) by fun_prop).integrableOn_Icc
theorem cE (s : ℝ) : 0 ≤ c4 s:=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le
theorem mr {s : ℝ} (hs : s ≠ 0) :
    c4 s = (1 - Real.exp (-s)) / s:=by
  have hderiv (t : ℝ) :
      HasDerivAt (fun x ↦ -(Real.exp (-s * x)) / s) (Real.exp (-s * t)) t:=by
    exact (((Real.hasDerivAt_exp (-s * t)).comp t
      (hasDerivAt_const_mul (-s))).neg.div_const s).congr_deriv (by field_simp)
  unfold c4 a1
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_one,mul_zero,Real.exp_zero]
  ring
theorem gq {s : ℝ} (hs : 0 < s) :
    c4 s = (1 - Real.exp (-s)) / s:=
  mr hs.ne'
theorem ji : Measurable c4:=by
  have heq : c4 = ({0} : Set ℝ).piecewise (fun _ ↦ 1)
      (fun s ↦ (1 - Real.exp (-s)) / s):=by
    funext s
    by_cases h : s = 0
    · subst s
      simp [c4]
    · simpa [h] using mr h
  rw [heq]
  exact measurable_const.piecewise (measurableSet_singleton _) (by fun_prop)
theorem pG {s a : ℝ} (ha : 0 ≤ a) :
    c4 (s - a) ≤ Real.exp a * c4 s:=by
  unfold c4
  rw [← integral_const_mul]
  refine integral_mono_ae (jh _) ((jh _).const_mul _) ?_
  have ht : ∀ᵐ t ∂a1,t ∈ Icc 0 1:=ae_restrict_mem measurableSet_Icc
  filter_upwards [ht] with t ht
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left ht.2 ha]
theorem od {s a : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) (hle : 2 * a ≤ s) :
    c4 (s - a) ≤ Real.exp (2 * a / s) * c4 s:=by
  have hsa : 0 < s - a:=by linarith
  have hnum : 1 - Real.exp (-(s - a)) ≤ 1 - Real.exp (-s):=by
    gcongr
    linarith
  have hrat : s / (s - a) ≤ 1 + 2 * a / s:=by
    apply (div_le_iff₀ hsa).mpr
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    have haux : a ≤ (2 * a * (s - a)) / s:=by
      apply (le_div_iff₀ hs).mpr
      nlinarith only [mul_nonneg ha (sub_nonneg.mpr hle)]
    linarith
  rw [gq hsa,gq hs]
  calc
    _ ≤ (1 - Real.exp (-s)) / (s - a):=div_le_div_of_nonneg_right hnum hsa.le
    _ = (s / (s - a)) * ((1 - Real.exp (-s)) / s):=by field_simp
    _ ≤ _:=mul_le_mul_of_nonneg_right
      (hrat.trans (by simpa only [add_comm] using Real.add_one_le_exp (2 * a / s)))
      (div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) hs.le)
theorem nH {ι : Type*} (I : Fs ι) {s : ℝ}
    (a : ι->ℝ) (ha : ∀ i ∈ I,0 ≤ a i) (qS : ∀ i ∈ I,a i ≤ 6)
    (pT : (∑ i ∈ I,a i) ≤ 2 * s) :
    (∏ i ∈ I,c4 (s - a i)) ≤ Real.exp 24 * c4 s ^ I.card:=by
  by_cases h : s ≤ 12
  · calc
      _ ≤ ∏ i ∈ I,Real.exp (a i) * c4 s:=
        Finset.prod_le_prod (fun _ _ ↦ cE _)
          (fun i hi ↦ pG (ha i hi))
      _ = Real.exp (∑ i ∈ I,a i) * c4 s ^ I.card:=by
        rw [Finset.prod_mul_distrib,Real.exp_sum,Finset.prod_const]
      _ ≤ _:=mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
        (pow_nonneg (cE s) _)
  · have hs' : 0 < s:=lt_of_lt_of_le (by norm_num : (0 : ℝ) < 12) (le_of_not_ge h)
    calc
      _ ≤ ∏ i ∈ I,Real.exp (2 * a i / s) * c4 s:=
        Finset.prod_le_prod (fun _ _ ↦ cE _)
          (fun i hi ↦ od hs' (ha i hi) (by linarith [qS i hi]))
      _ = Real.exp (2 * (∑ i ∈ I,a i) / s) * c4 s ^ I.card:=by
        rw [Finset.prod_mul_distrib,← Real.exp_sum,Finset.prod_const,Finset.mul_sum,
          Finset.sum_div]
      _ ≤ _:=mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          ((div_le_iff₀ hs').mpr (by linarith)))
        (pow_nonneg (cE s) _)
theorem unitScoreLaw_Ico_of_mem_Icc₂ {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    a1 (Ico a b) = ENNReal.ofReal (b - a):=by
  have fj : Ico a b ⊆ Icc 0 1:=fun _ ht ↦ ⟨ha.trans ht.1,ht.2.le.trans hb⟩
  rw [a1,Measure.restrict_apply measurableSet_Ico,inter_eq_left.mpr fj,
    Real.volume_Ico]
theorem kb {x₁ y₁ x₂ y₂ : ℝ}
    (hx₁ : x₁ ∈ Icc 0 1) (hx₂ : x₂ ∈ Icc 0 1) (hy₁ : y₁ ∈ Icc 0 1)
    (hy₂ : y₂ ∈ Icc 0 1) (hx : x₁ ≤ x₂) :
    b7 (bv x₁ y₁ x₂ y₂) =
      1 - ENNReal.ofReal (x₁ * max y₁ y₂ + (x₂ - x₁) * y₂):=by
  let A:=Iio x₁ ×ˢ Iio (max y₁ y₂)
  let B:=Ico x₁ x₂ ×ˢ Iio y₂
  have hA : MeasurableSet A:=measurableSet_Iio.prod measurableSet_Iio
  have hB : MeasurableSet B:=measurableSet_Ico.prod measurableSet_Iio
  have sE : Disjoint A B:=by
    rw [Set.disjoint_left]
    intro p hp hq
    exact (not_lt_of_ge (show x₁ ≤ p.1 from hq.1.1)) (show p.1 < x₁ from hp.1)
  have heq : bv x₁ y₁ x₂ y₂ = (A ∪ B)ᶜ:=by
    ext p
    simp only [bv,cN,A,B,Set.mem_inter_iff,
      Set.mem_union,Set.mem_compl_iff,Set.mem_prod,Set.mem_Iio,Set.mem_Ico,lt_max_iff]
    constructor
    · rintro ⟨h₁,h₂⟩ (⟨hp,h₃ | h₄⟩ | ⟨⟨_,hq⟩,h₄⟩)
      · exact h₁ ⟨hp,h₃⟩
      · exact h₂ ⟨hp.trans_le hx,h₄⟩
      · exact h₂ ⟨hq,h₄⟩
    · intro h
      refine ⟨fun ⟨hp,hq⟩ ↦ h (Or.inl ⟨hp,Or.inl hq⟩),?_⟩
      rintro ⟨hp,hq⟩
      rcases lt_or_ge p.1 x₁ with hlt | hge
      · exact h (Or.inl ⟨hlt,Or.inr hq⟩)
      · exact h (Or.inr ⟨⟨hge,hp⟩,hq⟩)
  have hymax : max y₁ y₂ ∈ Icc 0 1:=⟨hy₁.1.trans (le_max_left _ _),max_le hy₁.2 hy₂.2⟩
  rw [heq,measure_compl (hA.union hB) (measure_ne_top _ _),measure_univ,
    measure_union sE hB]
  dsimp only [A,B]
  rw [b7,Measure.prod_prod,Measure.prod_prod,dx hx₁,
    dx hymax,unitScoreLaw_Ico_of_mem_Icc₂ hx₁.1 hx₂.2,
    dx hy₂,← ENNReal.ofReal_mul hx₁.1,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hx),← ENNReal.ofReal_add (mul_nonneg hx₁.1 hymax.1)
      (mul_nonneg (sub_nonneg.mpr hx) hy₂.1)]
theorem dY {x₁ y₁ x₂ y₂ : ℝ}
    (hx₁ : x₁ ∈ Icc 0 1) (hx₂ : x₂ ∈ Icc 0 1) (hy₁ : y₁ ∈ Icc 0 1)
    (hy₂ : y₂ ∈ Icc 0 1) (hx : x₁ ≤ x₂) :
    b7 (bv x₁ y₁ x₂ y₂) ≤
      ENNReal.ofReal (Real.exp (-(x₁ * max y₁ y₂ + (x₂ - x₁) * y₂))):=by
  rw [kb hx₁ hx₂ hy₁ hy₂ hx,
    ← ENNReal.ofReal_one,← ENNReal.ofReal_sub]
  · exact ENNReal.ofReal_le_ofReal (Real.one_sub_le_exp_neg _)
  · exact add_nonneg (mul_nonneg hx₁.1 (hy₁.1.trans (le_max_left _ _)))
      (mul_nonneg (sub_nonneg.mpr hx) hy₂.1)
def bd {μ ν : ztM n} (A B : Fs (Fin n)) :
    Set (ag μ ν):=
  {d | (∀ m,if m ∈ A then ax d m ≤ ai d m
      else ai d m ≤ ax d m) /\
    ∀ w,if w ∈ B then ah d w ≤ ak d w
      else ak d w ≤ ah d w}
def cJ {μ ν : ztM n} (d : ag μ ν) : Prop:=
  (∀ m,ax d m ∈ Icc 0 1 /\ ai d m ∈ Icc 0 1) /\
  (∀ w,ak d w ∈ Icc 0 1 /\ ah d w ∈ Icc 0 1)
def cA {μ ν : ztM n} (d : ag μ ν) (m : Fin n) : ℝ:=
  min (ax d m) (ai d m)
def bS {μ ν : ztM n} (d : ag μ ν) (m : Fin n) : ℝ:=
  max (ax d m) (ai d m) - cA d m
def ba {μ ν : ztM n} (d : ag μ ν) (w : Fin n) : ℝ:=
  max (ak d w) (ah d w)
def aP {μ ν : ztM n} (d : ag μ ν)
    (A : Fs (Fin n)) (m w : Fin n) : ℝ:=
  if m ∈ A then ah d w else ak d w
theorem jk {μ ν : ztM n}
    {d : ag μ ν} {A B : Fs (Fin n)}
    (hd : cJ d) (ho : d ∈ bd A B)
    (q : az n) :
    b7 (bE d q) ≤ ENNReal.ofReal (Real.exp (-
      (cA d q.1 * ba d q.2 +
        bS d q.1 * aP d A q.1 q.2))):=by
  have hm:=ho.1 q.1
  by_cases h : q.1 ∈ A
  · have hle : ax d q.1 ≤ ai d q.1:=by
      simpa only [if_pos h] using hm
    simpa only [bE,cA,ba,
      bS,aP,if_pos h,min_eq_left hle,max_eq_right hle]
      using dY (hd.1 q.1).1 (hd.1 q.1).2
        (hd.2 q.2).1 (hd.2 q.2).2 hle
  · have hle : ai d q.1 ≤ ax d q.1:=by
      simpa only [if_neg h] using hm
    have hswap : bE d q =
        bv (ai d q.1)
          (ah d q.2) (ax d q.1)
          (ak d q.2):=Set.inter_comm _ _
    rw [hswap]
    simpa only [cA,ba,bS,
      aP,if_neg h,min_eq_right hle,max_eq_left hle,max_comm]
      using dY (hd.1 q.1).2 (hd.1 q.1).1
        (hd.2 q.2).2 (hd.2 q.2).1 hle
def dL (μ ν : ztM n) (m : Fin n) : Fs (Fin n):={μ m,ν m}
def bl (μ ν : ztM n) (m : Fin n) (y : Fin n->ℝ) : ℝ:=
  ∑ w ∈ Finset.univ \ dL μ ν m,y w
def lQ (μ ν : ztM n) (m : Fin n) (y : Fin n->ℝ) : ℝ:=
  ∑ w ∈ dL μ ν m,y w
theorem oO (μ ν : ztM n) (m : Fin n) (y : Fin n->ℝ) :
    bl μ ν m y = (∑ w,y w) - lQ μ ν m y:=by
  rw [bl,lQ,Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
def qq (μ ν : ztM n) :
    br μ ν ≃
      Σ m : Fin n,{w : Fin n // w ∈ Finset.univ \ dL μ ν m} where
  toFun q:=⟨q.val.1,q.val.2,by
    simpa [fi,dL,eq_comm] using q.property⟩
  invFun q:=⟨(q.1,q.2.val),by
    have h:=(Finset.mem_sdiff.mp q.2.property).2
    simpa only [fi,dL,Finset.mem_insert,Finset.mem_singleton,
      eq_comm] using h⟩
  left_inv _:=rfl
  right_inv _:=rfl
theorem pr (μ ν : ztM n) (f : Fin n->Fin n->ℝ) :
    (∑ q : br μ ν,f q.val.1 q.val.2) =
      ∑ m,bl μ ν m (f m):=by
  calc
    _ = ∑ q : Σ m : Fin n,{w : Fin n // w ∈ Finset.univ \ dL μ ν m},
        f q.1 q.2.val:=
      Fintype.sum_equiv (qq μ ν) _ _ (fun _ ↦ rfl)
    _ = _:=?_
  rw [Fintype.sum_sigma]
  congr 1
  funext m
  exact (Finset.sum_subtype (Finset.univ \ dL μ ν m)
    (fun _ ↦ Iff.rfl) (f m)).symm
theorem iI {μ ν : ztM n}
    {d : ag μ ν} {A B : Fs (Fin n)}
    (hd : cJ d) (ho : d ∈ bd A B) :
    b4 μ ν (aB d) ≤ ENNReal.ofReal (Real.exp (-
      ∑ m,(cA d m * bl μ ν m (ba d) +
        bS d m * bl μ ν m (aP d A m)))):=by
  let e (m w : Fin n):=cA d m * ba d w +
    bS d m * aP d A m w
  rw [di]
  calc
    _ ≤ ∏ q : br μ ν,ENNReal.ofReal (Real.exp (-e q.val.1 q.val.2)):=
      Finset.prod_le_prod' fun q _ ↦ jk hd ho q.val
    _ = _:=by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le),← Real.exp_sum]
      simp only [Finset.sum_neg_distrib]
      rw [pr μ ν e]
      congr 3
      apply Finset.sum_congr rfl
      intro m _
      simp only [bl,e,Finset.sum_add_distrib,Finset.mul_sum]
theorem kR (μ ν : ztM n) (m : Fin n)
    {y : Fin n->ℝ} (hy : ∀ w,0 ≤ y w) :
    lQ μ ν m y ≤ y (μ m) + y (ν m):=by
  by_cases h : μ m = ν m
  · simp only [lQ,dL,h,Finset.insert_eq_of_mem,Finset.mem_singleton,
      Finset.sum_singleton]
    linarith [hy (ν m)]
  · simp [lQ,dL,h]
theorem qx (μ ν : ztM n) (I : Fs (Fin n))
    {y : Fin n->ℝ} (hy : ∀ w,0 ≤ y w) :
    (∑ m ∈ I,lQ μ ν m y) ≤ 2 * ∑ w,y w:=by
  calc
    _ ≤ ∑ m ∈ I,(y (μ m) + y (ν m)):=
      Finset.sum_le_sum fun m _ ↦ kR μ ν m hy
    _ ≤ ∑ m,(y (μ m) + y (ν m)):=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ ↦
        add_nonneg (hy (μ m)) (hy (ν m))
    _ = _:=by
      rw [Finset.sum_add_distrib,Equiv.sum_comp μ y,Equiv.sum_comp ν y,two_mul]
theorem eo (μ ν : ztM n) (I : Fs (Fin n))
    {y : Fin n->ℝ} (hy : ∀ w,y w ∈ Icc 0 1) :
    (∏ m ∈ I,c4 (bl μ ν m y)) ≤
      Real.exp 24 * c4 (∑ w,y w) ^ I.card:=by
  simp_rw [oO]
  refine nH I _ (fun m _ ↦ Finset.sum_nonneg fun w _ ↦ (hy w).1)
    (fun m _ ↦ ?_) (qx μ ν I (fun w ↦ (hy w).1))
  have hm:=kR μ ν m (fun w ↦ (hy w).1)
  linarith [(hy (μ m)).2,(hy (ν m)).2]
def bo {μ ν : ztM n} (d : ag μ ν) (w : Fin n) : ℝ:=
  min (ak d w) (ah d w)
def bj {μ ν : ztM n} (d : ag μ ν) (w : Fin n) : ℝ:=
  ba d w - bo d w
def aC {μ ν : ztM n} (d : ag μ ν) (B : Fs (Fin n)) :
    ℝ × ℝ × ℝ:=
  (∑ w,bo d w,
    ∑ w ∈ B,bj d w,
    ∑ w ∈ Finset.univ \ B,bj d w)
theorem kv {μ ν : ztM n}
    {d : ag μ ν} {A B : Fs (Fin n)} (ho : d ∈ bd A B) :
    (∑ w,ak d w) =
        (aC d B).1 + (aC d B).2.1 /\
      (∑ w,ah d w) =
        (aC d B).1 + (aC d B).2.2:=by
  have hL (w : Fin n) : ak d w = bo d w +
      if w ∈ B then bj d w else 0:=by
    have h:=ho.2 w
    by_cases hw : w ∈ B
    · simp only [if_pos hw] at h ⊢
      simp [bj,bo,ba,
        min_eq_right h,max_eq_left h]
    · simp only [if_neg hw] at h ⊢
      simp [bo,min_eq_left h]
  have hR (w : Fin n) : ah d w = bo d w +
      if w ∈ Finset.univ \ B then bj d w else 0:=by
    have h:=ho.2 w
    by_cases hw : w ∈ B
    · simp only [if_pos hw] at h
      simp [bo,hw,min_eq_right h]
    · simp only [if_neg hw] at h
      simp [bj,bo,ba,hw,
        min_eq_left h,max_eq_right h]
  constructor
  · simp_rw [hL,Finset.sum_add_distrib,← Finset.sum_filter]
    simp [aC]
  · simp_rw [hR,Finset.sum_add_distrib,← Finset.sum_filter]
    simp [aC,Finset.sdiff_eq_filter]
theorem mZ {μ ν : ztM n} (d : ag μ ν)
    (B : Fs (Fin n)) :
    (∑ w,ba d w) =
      (aC d B).1 + (aC d B).2.1 +
        (aC d B).2.2:=by
  have h (w : Fin n) :
      ba d w = bo d w + bj d w:=by
    simp [bj]
  simp only [h,Finset.sum_add_distrib,aC]
  rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ B)]
  ring
noncomputable def e9 (n u v : ℕ) (s : ℝ × ℝ × ℝ) : ℝ:=
  c4 (s.1 + s.2.1 + s.2.2) ^ n *
    c4 (s.1 + s.2.2) ^ u * c4 (s.1 + s.2.1) ^ v
theorem nq {μ ν : ztM n} {d : ag μ ν}
    {A B : Fs (Fin n)} (hd : cJ d)
    (ho : d ∈ bd A B) (I J : Fs (Fin n)) :
    (∏ m,c4 (bl μ ν m (ba d))) *
        (∏ m ∈ I,c4 (bl μ ν m (ah d))) *
        (∏ m ∈ J,c4 (bl μ ν m (ak d))) ≤
      Real.exp 72 * e9 n I.card J.card (aC d B):=by
  have hW (w : Fin n) : ba d w ∈ Icc 0 1:=
    ⟨(hd.2 w).1.1.trans (le_max_left _ _),max_le (hd.2 w).1.2 (hd.2 w).2.2⟩
  have h₀:=eo μ ν Finset.univ hW
  have h₁:=eo μ ν I (fun w ↦ (hd.2 w).2)
  have h₂:=eo μ ν J (fun w ↦ (hd.2 w).1)
  rw [Finset.card_univ,Fintype.card_fin,mZ d B] at h₀
  rw [(kv ho).2] at h₁
  rw [(kv ho).1] at h₂
  have hle:=mul_le_mul
    (mul_le_mul h₀ h₁ (Finset.prod_nonneg fun _ _ ↦ cE _)
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg (cE _) _)))
    h₂ (Finset.prod_nonneg fun _ _ ↦ cE _)
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (cE _) _))
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg (cE _) _)))
  apply hle.trans_eq
  rw [show (72 : ℝ) = 24 + 24 + 24 by norm_num,Real.exp_add,Real.exp_add,
    e9]
  ring
theorem ep (μ ν : ztM n) (m : Fin n) :
    Measurable (fun d : ag μ ν ↦ ax d m):=
  measurable_fst.comp (measurable_pi_apply _)
theorem ec (μ ν : ztM n) (m : Fin n) :
    Measurable (fun d : ag μ ν ↦ ai d m):=
  measurable_fst.comp (measurable_pi_apply _)
theorem cW (μ ν : ztM n) (w : Fin n) :
    Measurable (fun d : ag μ ν ↦ ak d w):=
  measurable_snd.comp (measurable_pi_apply _)
theorem cU (μ ν : ztM n) (w : Fin n) :
    Measurable (fun d : ag μ ν ↦ ah d w):=
  measurable_snd.comp (measurable_pi_apply _)
theorem kZ (μ ν : ztM n) (A B : Fs (Fin n)) :
    MeasurableSet (bd (μ:=μ) (ν:=ν) A B):=by
  unfold bd
  rw [Set.ofPred_and,Set.ofPred_forall,Set.ofPred_forall]
  refine (MeasurableSet.iInter fun m ↦ ?_).inter (MeasurableSet.iInter fun w ↦ ?_)
  · by_cases hm : m ∈ A
    · simpa only [if_pos hm] using measurableSet_le (ep μ ν m)
        (ec μ ν m)
    · simpa only [if_neg hm] using measurableSet_le (ec μ ν m)
        (ep μ ν m)
  · by_cases hw : w ∈ B
    · simpa only [if_pos hw] using measurableSet_le (cU μ ν w)
        (cW μ ν w)
    · simpa only [if_neg hw] using measurableSet_le (cW μ ν w)
        (cU μ ν w)
theorem io (μ ν : ztM n) (B : Fs (Fin n)) :
    Measurable (fun d : ag μ ν ↦ aC d B):=by
  have hL:=cW μ ν
  have hR:=cU μ ν
  have hb (w : Fin n) : Measurable (fun d : ag μ ν ↦ bo d w):=
    (hL w).min (hR w)
  have hg (w : Fin n) : Measurable (fun d : ag μ ν ↦ bj d w):=
    ((hL w).max (hR w)).sub (hb w)
  exact (Finset.measurable_sum _ fun w _ ↦ hb w).prodMk
    ((Finset.measurable_sum _ fun w _ ↦ hg w).prodMk (Finset.measurable_sum _ fun w _ ↦ hg w))
theorem jJ (μ ν : ztM n) :
    ∀ᵐ d ∂b8 μ ν,cJ d:=by
  have h : ∀ᵐ p ∂b7,p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1:=by
    have h₁ : ∀ᵐ t ∂a1,t ∈ Icc (0 : ℝ) 1:=ae_restrict_mem measurableSet_Icc
    exact (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).mpr
      (h₁.mono fun _ ht ↦ h₁.mono fun _ hs ↦ ⟨ht,hs⟩)
  have hd : ∀ᵐ d ∂b8 μ ν,
      ∀ q,d q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1:=
    ae_all_iff.mpr fun q ↦ (measurePreserving_eval (fun _ ↦ b7) q).quasiMeasurePreserving.ae h
  filter_upwards [hd] with d h
  exact ⟨fun m ↦ ⟨(h ⟨(m,μ m),Or.inl rfl⟩).1,(h ⟨(m,ν m),Or.inr rfl⟩).1⟩,
    fun w ↦ ⟨(h ⟨(μ.symm w,w),Or.inl (μ.apply_symm_apply w)⟩).2,
      (h ⟨(ν.symm w,w),Or.inr (ν.apply_symm_apply w)⟩).2⟩⟩
def bT (μ ν : ztM n) (A B : Fs (Fin n)) : Set (aa n):=
  {x | aG x μ /\ aG x ν /\
    (aj μ ν x).1 ∈ bd A B}
noncomputable def gs {μ ν : ztM n} (d : ag μ ν)
    (A : Fs (Fin n)) : ℝ≥0∞:=
  ENNReal.ofReal (Real.exp (-
    ∑ m,(cA d m * bl μ ν m (ba d) +
      bS d m * bl μ ν m (aP d A m))))
theorem fo (μ ν : ztM n)
    (A B : Fs (Fin n)) {g : ℝ × ℝ × ℝ->ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x in bT μ ν A B,
      g (aC (aj μ ν x).1 B) ∂aE n) ≤
      ∫⁻ d in bd A B,g (aC d B) * gs d A
        ∂b8 μ ν:=by
  let f (x : aa n):=g (aC (aj μ ν x).1 B)
  have hf : Measurable f:=hg.comp ((io μ ν B).comp
    (measurable_fst.comp (aj μ ν).measurable))
  let C:=bd (μ:=μ) (ν:=ν) A B
  have hC : MeasurableSet C:=kZ μ ν A B
  change (∫⁻ x in _,f x ∂aE n) ≤ _
  rw [bT,dG μ ν hC hf]
  have heq (d : ag μ ν) :
      (∫⁻ v,f ((aj μ ν).symm (d,v))
        ∂(Measure.pi (d0 d))) =
      g (aC d B) *
        b4 μ ν (aB d):=by
    simp only [f,MeasurableEquiv.apply_symm_apply,lintegral_const]
    rw [← cc,Measure.restrict_apply_univ]
  simp_rw [heq]
  calc
    _ ≤ ∫⁻ d in C,g (aC d B) *
        b4 μ ν (aB d) ∂b8 μ ν:=
      lintegral_mono_set Set.inter_subset_left
    _ ≤ _:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae (jJ μ ν),
        ae_restrict_mem hC] with d hd ho
      exact mul_le_mul_right (iI hd ho) _
noncomputable def c6 (ι : Type*) [Fintype ι] : Measure (ι->ℝ):=
  Measure.pi fun _ ↦ a1
instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (c6 ι):=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : ι ↦ a1))
def oc (ι : Type*) : Set (ι->ℝ):=
  univ.pi fun _ ↦ Icc 0 1
theorem dl (ι : Type*) [Fintype ι] :
    c6 ι = (volume : Measure (ι->ℝ)).restrict (oc ι):=
  (Measure.restrict_pi_pi (fun _ : ι ↦ volume) _).symm
theorem fl {ι κ : Type*} [Fintype ι] [Fintype κ]
    (owner : κ->ι) {f : (ι->ℝ) × (κ->ℝ)->ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p in {p : (ι->ℝ) × (κ->ℝ) | ∀ j,p.1 (owner j) ≤ p.2 j},
      f (p.1,fun j ↦ p.2 j - p.1 (owner j))
        ∂((c6 ι).prod (c6 κ))) ≤
      ∫⁻ p,f p ∂((c6 ι).prod (c6 κ)):=by
  let Ω:=(ι->ℝ) × (κ->ℝ)
  let μ:=(volume : Measure (ι->ℝ)).prod (volume : Measure (κ->ℝ))
  let S : Set Ω:={p | ∀ j,p.1 (owner j) ≤ p.2 j}
  let T : Set Ω:=oc ι ×ˢ oc κ
  let F : Ω->Ω:=fun p ↦ (p.1,p.2 - fun j ↦ p.1 (owner j))
  have hS : MeasurableSet S:=by
    rw [show S = ⋂ j : κ,{p : Ω | p.1 (owner j) ≤ p.2 j} from Set.ofPred_forall _]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le
      ((measurable_pi_apply _).comp measurable_fst) ((measurable_pi_apply _).comp measurable_snd)
  have hT : MeasurableSet T:=
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).prod
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
  have hF : MeasurePreserving F μ μ:=by
    have hm : Measurable (fun p : Ω ↦ p.2 - fun j ↦ p.1 (owner j)):=
      measurable_snd.sub (measurable_pi_iff.2 fun _ ↦
        (measurable_pi_apply _).comp measurable_fst)
    exact (MeasurePreserving.id (volume : Measure (ι->ℝ))).skew_product hm
      (Filter.Eventually.of_forall fun x ↦ by
        simpa only [sub_eq_add_neg] using
          (measurePreserving_add_right (volume : Measure (κ->ℝ))
            (-(fun j ↦ x (owner j)))).map_eq)
  have fj : S ∩ T ⊆ F ⁻¹' T:=by
    rintro ⟨x,y⟩ ⟨hxy,hx,hy⟩
    refine ⟨hx,Set.mem_univ_pi.mpr fun j ↦ ?_⟩
    change y j - x (owner j) ∈ Icc 0 1
    exact ⟨sub_nonneg.mpr (hxy j),sub_le_self _ ((Set.mem_univ_pi.mp hx (owner j)).1)
      |>.trans ((Set.mem_univ_pi.mp hy j).2)⟩
  change (∫⁻ p in S,f (F p) ∂_) ≤ _
  rw [dl,dl,Measure.prod_restrict,
    Measure.restrict_restrict hS]
  change (∫⁻ p in S ∩ T,f (F p) ∂μ) ≤ ∫⁻ p in T,f p ∂μ
  exact (lintegral_mono_set fj).trans_eq (hF.setLIntegral_comp_preimage hT hf)
noncomputable def pairExpSum {α : Type*} [Fintype α] (r : α->ℝ) (x : α->ℝ):=
  ENNReal.ofReal (Real.exp (-(∑ i,x i * r i)))
theorem mW {α : Type*} [Fintype α] (r : α->ℝ) :
    Measurable (pairExpSum r):=by
  apply ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Measurable.neg ?_))
  exact Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).mul_const _
theorem gp {α : Type*} [Fintype α] (r : α->ℝ) :
    (∫⁻ x,pairExpSum r x ∂c6 α) = ENNReal.ofReal (∏ i,c4 (r i)):=by
  let k (i : α) (t : ℝ):=ENNReal.ofReal (Real.exp (-(t * r i)))
  have hk (i : α) : Measurable (k i):=by unfold k; fun_prop
  have heq (x : α->ℝ) : pairExpSum r x = ∏ i,k i (x i):=by
    rw [pairExpSum,← Finset.sum_neg_distrib,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg]
    exact fun _ _ ↦ (Real.exp_pos _).le
  have hcoord (i : α) : (∫⁻ x : α->ℝ,k i (x i) ∂c6 α) =
      ENNReal.ofReal (c4 (r i)):=by
    unfold c6
    rw [(measurePreserving_eval (fun _ : α ↦ a1) i).lintegral_comp (hk i)]
    have hk' (t : ℝ) : k i t = ENNReal.ofReal (Real.exp (-r i * t)):=by
      dsimp only [k]
      ring_nf
    simp_rw [hk']
    exact (ofReal_integral_eq_lintegral_ofReal (jh _)
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
  simp_rw [heq]
  change (∫⁻ x : α->ℝ,∏ i,k i (x i) ∂Measure.pi (fun _ : α ↦ a1)) = _
  rw [ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _
    (ProbabilityTheory.iIndepFun_pi fun i ↦ (hk i).aemeasurable)
    (fun i ↦ (hk i).comp (measurable_pi_apply i))]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ cE _)]
  exact Finset.prod_congr rfl fun i _ ↦ hcoord i
theorem lj {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι->ℝ) (b : κ->ℝ) :
    (∫⁻ p : (ι->ℝ) × (κ->ℝ),ENNReal.ofReal (Real.exp
      (-(∑ i,p.1 i * a i) - ∑ j,p.2 j * b j))
      ∂((c6 ι).prod (c6 κ))) =
      ENNReal.ofReal ((∏ i,c4 (a i)) * ∏ j,c4 (b j)):=by
  have heq (p : (ι->ℝ) × (κ->ℝ)) : ENNReal.ofReal (Real.exp
      (-(∑ i,p.1 i * a i) - ∑ j,p.2 j * b j)) = pairExpSum a p.1 * pairExpSum b p.2:=by
    rw [pairExpSum,pairExpSum,sub_eq_add_neg,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [heq]
  rw [lintegral_prod_mul (mW a).aemeasurable (mW b).aemeasurable,
    gp,gp,ENNReal.ofReal_mul]
  exact Finset.prod_nonneg fun _ _ ↦ cE _
abbrev bG (μ ν : ztM n):={m : Fin n // μ m ≠ ν m}
def bK (μ ν : ztM n) (A : Fs (Fin n))
    (m : Fin n) : bA μ ν:=
  if m ∈ A then ⟨(m,μ m),Or.inl rfl⟩ else ⟨(m,ν m),Or.inr rfl⟩
def ck (μ ν : ztM n) (A : Fs (Fin n))
    (m : Fin n) : bA μ ν:=
  if m ∈ A then ⟨(m,ν m),Or.inr rfl⟩ else ⟨(m,μ m),Or.inl rfl⟩
theorem ib (μ ν : ztM n) (A : Fs (Fin n)) (m : Fin n) :
    (bK μ ν A m).val.1 = m:=by
  unfold bK
  split <;> rfl
theorem iB (μ ν : ztM n) (A : Fs (Fin n)) (m : Fin n) :
    (ck μ ν A m).val.1 = m:=by
  unfold ck
  split <;> rfl
theorem iY (μ ν : ztM n) (A : Fs (Fin n))
    {m : Fin n} (hm : μ m ≠ ν m) :
    bK μ ν A m ≠ ck μ ν A m:=by
  by_cases hA : m ∈ A
  · intro h
    have h':=congrArg (fun q : bA μ ν ↦ q.val.2) h
    exact hm (by simpa [bK,ck,hA] using h')
  · intro h
    have h':=congrArg (fun q : bA μ ν ↦ q.val.2) h
    exact hm (by simpa [bK,ck,hA,eq_comm] using h')
noncomputable def pairSpouseCellByRow (μ ν : ztM n) (A : Fs (Fin n)) :
    (Fin n ⊕ bG μ ν) ≃ bA μ ν:=by
  let F : Fin n ⊕ bG μ ν->bA μ ν:=
    Sum.elim (bK μ ν A) (fun m ↦ ck μ ν A m.val)
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro i j hij
    have h:=congrArg (fun q : bA μ ν ↦ q.val.1) hij
    rcases i with i | i <;> rcases j with j | j
    · simpa only [F,Sum.elim_inl,ib,Sum.inl.injEq] using h
    · have h' : i = j.val:=by
        simpa only [F,Sum.elim_inl,Sum.elim_inr,ib,
          iB] using h
      subst i
      exact (iY μ ν A j.property hij).elim
    · have h' : i.val = j:=by
        simpa only [F,Sum.elim_inl,Sum.elim_inr,ib,
          iB] using h
      subst j
      exact (iY μ ν A i.property hij.symm).elim
    · congr 1
      apply Subtype.ext
      simpa only [F,Sum.elim_inr,iB] using h
  · rintro ⟨⟨m,w⟩,hw⟩
    rcases hw with (h : μ m = w) | (h : ν m = w)
    · subst w
      by_cases hm : m ∈ A
      · exact ⟨.inl m,by simp [F,bK,hm]⟩
      · by_cases heq : μ m = ν m
        · exact ⟨.inl m,by simp [F,bK,hm,heq]⟩
        · exact ⟨.inr ⟨m,heq⟩,by simp [F,ck,hm]⟩
    · subst w
      by_cases hm : m ∈ A
      · by_cases heq : μ m = ν m
        · exact ⟨.inl m,by simp [F,bK,hm,heq]⟩
        · exact ⟨.inr ⟨m,heq⟩,by simp [F,ck,hm]⟩
      · exact ⟨.inl m,by simp [F,bK,hm]⟩
def ew (μ ν : ztM n) :
    bA μ.symm ν.symm ≃ bA μ ν where
  toFun q:=⟨q.val.swap,by
    rcases q.property with h | h
    · exact Or.inl ((μ.symm_apply_eq).mp h).symm
    · exact Or.inr ((ν.symm_apply_eq).mp h).symm⟩
  invFun q:=⟨q.val.swap,by
    rcases q.property with h | h
    · exact Or.inl ((μ.symm_apply_eq).mpr h.symm)
    · exact Or.inr ((ν.symm_apply_eq).mpr h.symm)⟩
  left_inv _:=rfl
  right_inv _:=rfl
abbrev bb (μ ν : ztM n):=bG μ.symm ν.symm
noncomputable def pairSpouseCellByColumn (μ ν : ztM n) (B : Fs (Fin n)) :
    (Fin n ⊕ bb μ ν) ≃ bA μ ν:=
  (pairSpouseCellByRow μ.symm ν.symm (Finset.univ \ B)).trans (ew μ ν)
abbrev aX (n : ℕ) (κ : Type*):=(Fin n->ℝ) × (κ->ℝ)
noncomputable def a9 (μ ν : ztM n) (A B : Fs (Fin n)) :
    ag μ ν ≃ᵐ
      aX n (bG μ ν) ×
        aX n (bb μ ν):=
  let J:=bA μ ν
  (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ J).trans <|
    ((MeasurableEquiv.arrowCongr' (pairSpouseCellByRow μ ν A).symm (.refl ℝ)).trans
      (MeasurableEquiv.sumPiEquivProdPi fun _ ↦ ℝ)).prodCongr
    ((MeasurableEquiv.arrowCongr' (pairSpouseCellByColumn μ ν B).symm (.refl ℝ)).trans
      (MeasurableEquiv.sumPiEquivProdPi fun _ ↦ ℝ))
noncomputable def c7 (n : ℕ) (κ : Type*) [Fintype κ] :
    Measure (aX n κ):=
  (c6 (Fin n)).prod (c6 κ)
instance (n : ℕ) (κ : Type*) [Fintype κ] : IsProbabilityMeasure (c7 n κ):=
  inferInstanceAs (IsProbabilityMeasure ((c6 (Fin n)).prod (c6 κ)))
theorem kf (μ ν : ztM n) (A B : Fs (Fin n)) :
    MeasurePreserving (a9 μ ν A B) (b8 μ ν)
      ((c7 n (bG μ ν)).prod
        (c7 n (bb μ ν))):=by
  let J:=bA μ ν
  have hM:=(measurePreserving_sumPiEquivProdPi
    (fun _ : Fin n ⊕ bG μ ν ↦ a1)).comp
      (measurePreserving_arrowCongr' (fun _ ↦ a1)
        (fun _ : Fin n ⊕ bG μ ν ↦ a1)
        (pairSpouseCellByRow μ ν A).symm (.refl ℝ) (fun _ ↦ MeasurePreserving.id _))
  have hW:=(measurePreserving_sumPiEquivProdPi
    (fun _ : Fin n ⊕ bb μ ν ↦ a1)).comp
      (measurePreserving_arrowCongr' (fun _ ↦ a1)
        (fun _ : Fin n ⊕ bb μ ν ↦ a1)
        (pairSpouseCellByColumn μ ν B).symm (.refl ℝ) (fun _ ↦ MeasurePreserving.id _))
  exact (hM.prod hW).comp (measurePreserving_arrowProdEquivProdArrow ℝ ℝ J
    (fun _ ↦ a1) (fun _ ↦ a1))
theorem eR (μ ν : ztM n) (A B : Fs (Fin n))
    (d : ag μ ν) (m : Fin n) :
    (a9 μ ν A B d).1.1 m =
      if m ∈ A then ax d m else ai d m:=by
  change (d (bK μ ν A m)).1 = _
  by_cases h : m ∈ A <;> simp [bK,h,ax,
    ai]
theorem eC (μ ν : ztM n) (A B : Fs (Fin n))
    (d : ag μ ν) (m : bG μ ν) :
    (a9 μ ν A B d).1.2 m =
      if m.val ∈ A then ai d m.val else ax d m.val:=by
  change (d (ck μ ν A m.val)).1 = _
  by_cases h : m.val ∈ A <;> simp [ck,h,ax,
    ai]
theorem cD (μ ν : ztM n) (A B : Fs (Fin n))
    (d : ag μ ν) (w : Fin n) :
    (a9 μ ν A B d).2.1 w =
      if w ∈ B then ah d w else ak d w:=by
  change (d (ew μ ν
    (bK μ.symm ν.symm (Finset.univ \ B) w))).2 = _
  by_cases h : w ∈ B <;> simp [bK,h,ew,
    ak,ah]
theorem cz (μ ν : ztM n) (A B : Fs (Fin n))
    (d : ag μ ν) (w : bb μ ν) :
    (a9 μ ν A B d).2.2 w =
      if w.val ∈ B then ak d w.val else ah d w.val:=by
  change (d (ew μ ν
    (ck μ.symm ν.symm (Finset.univ \ B) w.val))).2 = _
  by_cases h : w.val ∈ B <;> simp [ck,h,ew,
    ak,ah]
def bJ {κ : Type*} (owner : κ->Fin n) :
    Set (aX n κ):=
  {p | ∀ j,p.1 (owner j) ≤ p.2 j}
theorem dq {κ : Type*} [Fintype κ]
    (owner : κ->Fin n) : MeasurableSet (bJ owner):=by
  unfold bJ
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ ↦ measurableSet_le
    ((measurable_pi_apply _).comp measurable_fst) ((measurable_pi_apply _).comp measurable_snd)
theorem bC {μ ν : ztM n} (d : ag μ ν)
    {w : Fin n} (hw : μ.symm w = ν.symm w) :
    ak d w = ah d w:=by
  unfold ak ah
  exact congrArg (fun q : bA μ ν ↦ (d q).2)
    (Subtype.ext (Prod.ext hw rfl))
theorem cO {μ ν : ztM n}
    (A B : Fs (Fin n)) (d : ag μ ν) :
    d ∈ bd A B ↔
      (a9 μ ν A B d).1 ∈
        bJ (fun m : bG μ ν ↦ m.val) /\
      (a9 μ ν A B d).2 ∈
        bJ (fun w : bb μ ν ↦ w.val):=by
  change (_ /\ _) ↔ (_ /\ _)
  apply and_congr
  · change (∀ m,_) ↔ ∀ m : bG μ ν,_
    simp only [eR,eC]
    constructor
    · intro h m
      by_cases hm : m.val ∈ A <;> simpa only [hm,ite_true,ite_false] using h m.val
    · intro h m
      by_cases hne : μ m = ν m
      · simp [cP d hne]
      · by_cases hm : m ∈ A
        · simpa only [if_pos hm] using h ⟨m,hne⟩
        · simpa only [if_neg hm] using h ⟨m,hne⟩
  · change (∀ w,_) ↔ ∀ w : bb μ ν,_
    simp only [cD,cz]
    constructor
    · intro h w
      by_cases hw : w.val ∈ B <;> simpa only [hw,ite_true,ite_false] using h w.val
    · intro h w
      by_cases hne : μ.symm w = ν.symm w
      · simp [bC d hne]
      · by_cases hw : w ∈ B
        · simpa only [if_pos hw] using h ⟨w,hne⟩
        · simpa only [if_neg hw] using h ⟨w,hne⟩
theorem iM {μ ν : ztM n}
    {A B : Fs (Fin n)} {d : ag μ ν} (ho : d ∈ bd A B)
    (m : Fin n) :
    cA d m = (a9 μ ν A B d).1.1 m:=by
  have h:=ho.1 m
  rw [eR,cA]
  by_cases hm : m ∈ A
  · simp only [if_pos hm] at h ⊢
    exact min_eq_left h
  · simp only [if_neg hm] at h ⊢
    exact min_eq_right h
theorem oh {μ ν : ztM n}
    {A B : Fs (Fin n)} {d : ag μ ν} (ho : d ∈ bd A B)
    (m : bG μ ν) :
    bS d m.val =
      (a9 μ ν A B d).1.2 m - (a9 μ ν A B d).1.1 m.val:=by
  have h:=ho.1 m.val
  rw [bS,iM ho,eC]
  by_cases hm : m.val ∈ A
  · simp only [if_pos hm] at h ⊢
    rw [max_eq_right h]
  · simp only [if_neg hm] at h ⊢
    rw [max_eq_left h]
theorem pg {μ ν : ztM n}
    (d : ag μ ν) {m : Fin n} (hm : μ m = ν m) : bS d m = 0:=by
  simp [bS,cA,cP d hm]
theorem cX {μ ν : ztM n}
    (A B : Fs (Fin n)) (p q : aX n (bG μ ν))
    (y : aX n (bb μ ν)) (w : Fin n) :
    let d:=(a9 μ ν A B).symm (p,y)
    let d':=(a9 μ ν A B).symm (q,y)
    ak d w = ak d' w /\
      ah d w = ah d' w:=by
  let e:=a9 μ ν A B
  let d:=e.symm (p,y)
  let d':=e.symm (q,y)
  have h₁:=cD μ ν A B d w
  have h₁':=cD μ ν A B d' w
  change (e (e.symm (p,y))).2.1 w = _ at h₁
  change (e (e.symm (q,y))).2.1 w = _ at h₁'
  rw [MeasurableEquiv.apply_symm_apply] at h₁ h₁'
  by_cases hw : μ.symm w = ν.symm w
  · rw [bC d hw] at h₁
    rw [bC d' hw] at h₁'
    simp only [ite_self] at h₁ h₁'
    exact ⟨(bC d hw).trans
      (h₁.symm.trans (h₁'.trans (bC d' hw).symm)),
      h₁.symm.trans h₁'⟩
  · let j : bb μ ν:=⟨w,hw⟩
    have h₂:=cz μ ν A B d j
    have h₂':=cz μ ν A B d' j
    change (e (e.symm (p,y))).2.2 j = _ at h₂
    change (e (e.symm (q,y))).2.2 j = _ at h₂'
    rw [MeasurableEquiv.apply_symm_apply] at h₂ h₂'
    by_cases hB : w ∈ B
    · simp only [j,if_pos hB] at h₁ h₁' h₂ h₂'
      exact ⟨h₂.symm.trans h₂',h₁.symm.trans h₁'⟩
    · simp only [j,if_neg hB] at h₁ h₁' h₂ h₂'
      exact ⟨h₁.symm.trans h₁',h₂.symm.trans h₂'⟩
theorem pS {μ ν : ztM n} (d : ag μ ν)
    (f : Fin n->ℝ) :
    (∑ m,bS d m * f m) =
      ∑ m : bG μ ν,bS d m.val * f m.val:=by
  have h (m : Fin n) : bS d m * f m =
      if μ m ≠ ν m then bS d m * f m else 0:=by
    by_cases hm : μ m = ν m
    · simp [hm,pg d hm]
    · simp [hm]
  calc
    _ = ∑ m,if μ m ≠ ν m then bS d m * f m else 0:=
      Finset.sum_congr rfl fun m _ ↦ h m
    _ = _:=by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) (fun m ↦ bS d m * f m)
theorem np {μ ν : ztM n}
    (A B : Fs (Fin n)) (y : aX n (bb μ ν))
    (hy : y ∈ bJ (fun w : bb μ ν ↦ w.val)) :
    let e:=a9 μ ν A B
    let d₀:=e.symm ((fun _ ↦ 0,fun _ ↦ 0),y)
    let a m:=bl μ ν m (ba d₀)
    let b (m : bG μ ν):=
      bl μ ν m.val (aP d₀ A m.val)
    (∫⁻ p in bJ (fun m : bG μ ν ↦ m.val),
      gs (e.symm (p,y)) A ∂c7 n (bG μ ν)) ≤
      ENNReal.ofReal ((∏ m,c4 (a m)) * ∏ m,c4 (b m)):=by
  dsimp only
  let e:=a9 μ ν A B
  let d₀:=e.symm ((fun _ ↦ 0,fun _ ↦ 0),y)
  let a m:=bl μ ν m (ba d₀)
  let b (m : bG μ ν):=
    bl μ ν m.val (aP d₀ A m.val)
  let f (p : aX n (bG μ ν)):=
    ENNReal.ofReal (Real.exp (-(∑ m,p.1 m * a m) - ∑ m,p.2 m * b m))
  have hf : Measurable f:=by
    unfold f
    apply ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Measurable.sub
      (Measurable.neg ?_) ?_))
    · exact Finset.measurable_sum _ fun _ _ ↦ ((measurable_pi_apply _).comp measurable_fst).mul_const _
    · exact Finset.measurable_sum _ fun _ _ ↦ ((measurable_pi_apply _).comp measurable_snd).mul_const _
  have hchange : (∫⁻ p in bJ (fun m : bG μ ν ↦ m.val),
      gs (e.symm (p,y)) A ∂c7 n (bG μ ν)) =
      ∫⁻ p in bJ (fun m : bG μ ν ↦ m.val),
        f (p.1,fun m ↦ p.2 m - p.1 m.val) ∂c7 n (bG μ ν):=by
    apply setLIntegral_congr_fun (dq _)
    intro p hp
    let d:=e.symm (p,y)
    have ho : d ∈ bd A B:=(cO A B d).mpr
      (by simpa only [d,e,MeasurableEquiv.apply_symm_apply] using And.intro hp hy)
    have hW : ba d = ba d₀:=by
      funext w
      have h:=cX A B p (fun _ ↦ 0,fun _ ↦ 0) y w
      exact congrArg₂ max h.1 h.2
    have hE (m : Fin n) : aP d A m = aP d₀ A m:=by
      funext w
      have h:=cX A B p (fun _ ↦ 0,fun _ ↦ 0) y w
      unfold aP
      split
      · exact h.2
      · exact h.1
    change gs d A = _
    unfold gs f
    rw [Finset.sum_add_distrib,pS]
    simp only [iM ho,oh ho,
      hW,hE,d,e,MeasurableEquiv.apply_symm_apply,a,b,neg_add_rev,sub_eq_add_neg]
    exact congrArg (fun s ↦ ENNReal.ofReal (Real.exp s)) (add_comm _ _)
  rw [hchange]
  exact (fl (fun m : bG μ ν ↦ m.val) hf).trans_eq
    (lj a b)
def aN (μ ν : ztM n) (A : Fs (Fin n)) : Fs (Fin n):=
  A.filter fun m ↦ μ m ≠ ν m
theorem pv {μ ν : ztM n} (d : ag μ ν)
    (A : Fs (Fin n)) :
    (∏ m : bG μ ν,
      c4 (bl μ ν m.val (aP d A m.val))) =
      (∏ m ∈ aN μ ν A,
        c4 (bl μ ν m (ah d))) *
      (∏ m ∈ aN μ ν (Finset.univ \ A),
        c4 (bl μ ν m (ak d))):=by
  let F m:=c4 (bl μ ν m (aP d A m))
  have h₀ : (∏ m : bG μ ν,F m.val) =
      ∏ m ∈ Finset.univ.filter (fun m ↦ μ m ≠ ν m),F m:=
    (Finset.prod_subtype _ (by simp) F).symm
  rw [h₀,← Finset.prod_filter_mul_prod_filter_not _ (fun m ↦ m ∈ A) F]
  have h₁ : (Finset.univ.filter (fun m ↦ μ m ≠ ν m)).filter (fun m ↦ m ∈ A) =
      aN μ ν A:=by
    ext m
    simp [aN,and_comm]
  have h₂ : (Finset.univ.filter (fun m ↦ μ m ≠ ν m)).filter (fun m ↦ m ∉ A) =
      aN μ ν (Finset.univ \ A):=by
    ext m
    simp [aN,and_comm]
  rw [h₁,h₂]
  congr 1
  · apply Finset.prod_congr rfl
    intro m hm
    have h:=(Finset.mem_filter.mp hm).1
    have he : aP d A m = ah d:=by
      funext w
      simp only [aP,if_pos h]
    simp only [F,he]
  · apply Finset.prod_congr rfl
    intro m hm
    have h:=(Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).2
    have he : aP d A m = ak d:=by
      funext w
      simp only [aP,if_neg h]
    simp only [F,he]
theorem kX {μ ν : ztM n}
    (A B : Fs (Fin n)) (d : ag μ ν)
    (hm₀ : ∀ m,(a9 μ ν A B d).1.1 m ∈ Icc 0 1)
    (hm₁ : ∀ m,(a9 μ ν A B d).1.2 m ∈ Icc 0 1)
    (hw₀ : ∀ w,(a9 μ ν A B d).2.1 w ∈ Icc 0 1)
    (hw₁ : ∀ w,(a9 μ ν A B d).2.2 w ∈ Icc 0 1) :
    cJ d:=by
  constructor
  · intro m
    have h₀:=hm₀ m
    rw [eR] at h₀
    by_cases he : μ m = ν m
    · rw [cP d he,ite_self] at h₀
      simpa only [cP d he] using And.intro h₀ h₀
    · have h₁:=hm₁ ⟨m,he⟩
      rw [eC] at h₁
      by_cases h : m ∈ A
      · exact ⟨by simpa only [if_pos h] using h₀,by simpa only [if_pos h] using h₁⟩
      · exact ⟨by simpa only [if_neg h] using h₁,by simpa only [if_neg h] using h₀⟩
  · intro w
    have h₀:=hw₀ w
    rw [cD] at h₀
    by_cases he : μ.symm w = ν.symm w
    · rw [bC d he,ite_self] at h₀
      simpa only [bC d he] using And.intro h₀ h₀
    · have h₁:=hw₁ ⟨w,he⟩
      rw [cz] at h₁
      by_cases h : w ∈ B
      · exact ⟨by simpa only [if_pos h] using h₁,by simpa only [if_pos h] using h₀⟩
      · exact ⟨by simpa only [if_neg h] using h₀,by simpa only [if_neg h] using h₁⟩
theorem nR (n : ℕ) (κ : Type*) [Fintype κ] :
    ∀ᵐ p ∂c7 n κ,
      (∀ i,p.1 i ∈ Icc 0 1) /\ ∀ j,p.2 j ∈ Icc 0 1:=by
  rw [c7,dl,dl,
    Measure.prod_restrict]
  exact (ae_restrict_mem ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).prod
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc))).mono fun _ h ↦
      ⟨Set.mem_univ_pi.mp h.1,Set.mem_univ_pi.mp h.2⟩
theorem ja (μ ν : ztM n) (A : Fs (Fin n)) :
    Measurable (fun d : ag μ ν ↦ gs d A):=by
  have hx₁:=ep μ ν
  have hx₂:=ec μ ν
  have hy₁:=cW μ ν
  have hy₂:=cU μ ν
  apply ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Measurable.neg ?_))
  refine Finset.measurable_sum _ fun m _ ↦ Measurable.add (Measurable.mul
    ((hx₁ m).min (hx₂ m)) ?_) (Measurable.mul (((hx₁ m).max (hx₂ m)).sub
    ((hx₁ m).min (hx₂ m))) ?_)
  · exact Finset.measurable_sum _ fun w _ ↦ (hy₁ w).max (hy₂ w)
  · refine Finset.measurable_sum _ fun w _ ↦ ?_
    by_cases h : m ∈ A
    · simpa only [aP,if_pos h] using hy₂ w
    · simpa only [aP,if_neg h] using hy₁ w
theorem lI {μ ν : ztM n}
    (A B : Fs (Fin n)) (p q : aX n (bG μ ν))
    (y : aX n (bb μ ν)) :
    aC ((a9 μ ν A B).symm (p,y)) B =
      aC ((a9 μ ν A B).symm (q,y)) B:=by
  simp only [aC,bo,bj,
    ba,(cX A B p q y _).1,
    (cX A B p q y _).2]
noncomputable def g1 {μ ν : ztM n} (A B : Fs (Fin n))
    (y : aX n (bb μ ν)) : ℝ × ℝ × ℝ:=
  aC ((a9 μ ν A B).symm ((fun _ ↦ 0,fun _ ↦ 0),y)) B
theorem ef (μ ν : ztM n)
    (A B : Fs (Fin n)) {g : ℝ × ℝ × ℝ->ℝ≥0∞} (hg : Measurable g) :
    let u:=(aN μ ν A).card
    let v:=(aN μ ν (Finset.univ \ A)).card
    (∫⁻ x in bT μ ν A B,
      g (aC (aj μ ν x).1 B) ∂aE n) ≤
      ∫⁻ y in bJ (fun w : bb μ ν ↦ w.val),
        g (g1 A B y) * ENNReal.ofReal
          (Real.exp 72 * e9 n u v (g1 A B y))
        ∂c7 n (bb μ ν):=by
  dsimp only
  let e:=a9 μ ν A B
  let M:=bG μ ν
  let W:=bb μ ν
  let p₀ : aX n M:=(fun _ ↦ 0,fun _ ↦ 0)
  let S:=bJ (fun m : M ↦ m.val)
  let T:=bJ (fun w : W ↦ w.val)
  let H (z : aX n M × aX n W):=
    g (aC (e.symm z) B) * gs (e.symm z) A
  have hH : Measurable H:=((hg.comp (io μ ν B)).mul
    (ja μ ν A)).comp e.symm.measurable
  have hST : e ⁻¹' (S ×ˢ T) = bd A B:=by
    ext d
    exact (cO A B d).symm
  have hS : MeasurableSet S:=dq _
  have hT : MeasurableSet T:=dq _
  refine (fo μ ν A B hg).trans ?_
  have qy:=(kf μ ν A B).setLIntegral_comp_preimage
    (hS.prod hT) hH
  rw [hST] at qy
  simp only [H,e,MeasurableEquiv.symm_apply_apply] at qy
  rw [qy]
  change (∫⁻ z in S ×ˢ T,H z
    ∂((c7 n M).prod (c7 n W))) ≤ _
  rw [← Measure.prod_restrict,lintegral_prod_symm' H hH]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hT,
    ae_restrict_of_ae (nR n W)] with y hy hyu
  let d₀:=e.symm (p₀,y)
  have su : cJ d₀:=by
    apply kX A B d₀
    · intro m
      simp [d₀,e,p₀]
    · intro m
      simp [d₀,e,p₀]
    · simpa only [d₀,e,MeasurableEquiv.apply_symm_apply] using hyu.1
    · simpa only [d₀,e,MeasurableEquiv.apply_symm_apply] using hyu.2
  have ho₀ : d₀ ∈ bd A B:=by
    apply (cO A B d₀).mpr
    refine ⟨?_,by simpa only [d₀,e,MeasurableEquiv.apply_symm_apply] using hy⟩
    simp [d₀,e,p₀,bJ]
  have hcongr (p : aX n M) :
      H (p,y) = g (aC d₀ B) * gs (e.symm (p,y)) A:=by
    unfold H
    rw [lI A B p p₀ y]
  simp_rw [hcongr]
  have qK : Measurable (fun p : aX n M ↦
      gs (e.symm (p,y)) A):=
    (ja μ ν A).comp
      (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
  rw [lintegral_const_mul _ qK]
  apply mul_le_mul_right
  refine (np A B y hy).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [pv d₀ A,← mul_assoc]
  exact nq su ho₀ _ _
def bt {μ ν : ztM n} (B : Fs (Fin n))
    (z : aX n (bb μ ν)) : ℝ × ℝ × ℝ:=
  (∑ w,z.1 w,
    ∑ w : bb μ ν with w.val ∈ B,z.2 w,
    ∑ w : bb μ ν with w.val ∉ B,z.2 w)
theorem dE (μ ν : ztM n) (B : Fs (Fin n)) :
    Measurable (bt (μ:=μ) (ν:=ν) B):=by
  exact (Finset.measurable_sum _ fun w _ ↦ (measurable_pi_apply w).comp measurable_fst).prodMk
    ((Finset.measurable_sum _ fun w _ ↦ (measurable_pi_apply w).comp measurable_snd).prodMk
      (Finset.measurable_sum _ fun w _ ↦ (measurable_pi_apply w).comp measurable_snd))
theorem gT {μ ν : ztM n}
    {A B : Fs (Fin n)} {d : ag μ ν} (ho : d ∈ bd A B)
    (w : Fin n) :
    bo d w = (a9 μ ν A B d).2.1 w:=by
  have h:=ho.2 w
  rw [cD,bo]
  by_cases hw : w ∈ B
  · simp only [if_pos hw] at h ⊢
    exact min_eq_right h
  · simp only [if_neg hw] at h ⊢
    exact min_eq_left h
theorem nv {μ ν : ztM n}
    {A B : Fs (Fin n)} {d : ag μ ν} (ho : d ∈ bd A B)
    (w : bb μ ν) :
    bj d w.val =
      (a9 μ ν A B d).2.2 w - (a9 μ ν A B d).2.1 w.val:=by
  have h:=ho.2 w.val
  rw [bj,gT ho,cz,
    ba]
  by_cases hw : w.val ∈ B
  · simp only [if_pos hw] at h ⊢
    rw [max_eq_left h]
  · simp only [if_neg hw] at h ⊢
    rw [max_eq_right h]
theorem oA {μ ν : ztM n}
    (d : ag μ ν) {w : Fin n} (hw : μ.symm w = ν.symm w) :
    bj d w = 0:=by
  simp [bj,bo,ba,
    bC d hw]
theorem iJ {μ ν : ztM n} (d : ag μ ν)
    (I : Fs (Fin n)) :
    (∑ w ∈ I,bj d w) =
      ∑ w : bb μ ν with w.val ∈ I,bj d w.val:=by
  let f w:=if w ∈ I then bj d w else 0
  have h (w : Fin n) : f w = if μ.symm w ≠ ν.symm w then f w else 0:=by
    by_cases hw : μ.symm w = ν.symm w
    · simp [f,hw,oA d hw]
    · simp [hw]
  have hI : Finset.univ.filter (fun w : Fin n ↦ w ∈ I) = I:=by
    ext w
    simp
  calc
    _ = ∑ w,f w:=by
      conv_lhs=>rw [← hI,Finset.sum_filter]
    _ = ∑ w,if μ.symm w ≠ ν.symm w then f w else 0:=
      Finset.sum_congr rfl fun w _ ↦ h w
    _ = ∑ w : bb μ ν,f w.val:=by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) f
    _ = _:=by rw [Finset.sum_filter]
theorem lV {μ ν : ztM n} (A B : Fs (Fin n))
    (y : aX n (bb μ ν))
    (hy : y ∈ bJ (fun w : bb μ ν ↦ w.val)) :
    g1 A B y =
      bt B (y.1,fun w ↦ y.2 w - y.1 w.val):=by
  let e:=a9 μ ν A B
  let d:=e.symm ((fun _ ↦ 0,fun _ ↦ 0),y)
  have ho : d ∈ bd A B:=by
    apply (cO A B d).mpr
    refine ⟨?_,by simpa only [d,e,MeasurableEquiv.apply_symm_apply] using hy⟩
    simp [d,e,bJ]
  unfold g1 bt aC
  change (∑ w,bo d w,∑ w ∈ B,bj d w,
    ∑ w ∈ Finset.univ \ B,bj d w) = _
  rw [iJ d B,iJ d (Finset.univ \ B)]
  simp only [gT ho,nv ho,d,e,
    MeasurableEquiv.apply_symm_apply,Finset.mem_sdiff,Finset.mem_univ,true_and]
theorem im (n u v : ℕ) :
    Measurable (e9 n u v):=by
  unfold e9
  let p : ℝ × ℝ × ℝ->ℝ:=Prod.fst
  let q : ℝ × ℝ × ℝ->ℝ:=fun x ↦ x.2.1
  let r : ℝ × ℝ × ℝ->ℝ:=fun x ↦ x.2.2
  have hp : Measurable p:=measurable_fst
  have hq : Measurable q:=measurable_fst.comp measurable_snd
  have hr : Measurable r:=measurable_snd.comp measurable_snd
  exact (((ji.comp ((hp.add hq).add hr)).pow_const _).mul
    ((ji.comp (hp.add hr)).pow_const _)).mul
    ((ji.comp (hp.add hq)).pow_const _)
theorem eA (μ ν : ztM n)
    (A B : Fs (Fin n)) {g : ℝ × ℝ × ℝ->ℝ≥0∞} (hg : Measurable g) :
    let u:=(aN μ ν A).card
    let v:=(aN μ ν (Finset.univ \ A)).card
    (∫⁻ x in bT μ ν A B,
      g (aC (aj μ ν x).1 B) ∂aE n) ≤
      ∫⁻ z,g (bt (μ:=μ) (ν:=ν) B z) * ENNReal.ofReal
          (Real.exp 72 * e9 n u v (bt B z))
        ∂c7 n (bb μ ν):=by
  dsimp only
  let u:=(aN μ ν A).card
  let v:=(aN μ ν (Finset.univ \ A)).card
  let W:=bb μ ν
  let T:=bJ (fun w : W ↦ w.val)
  let F (z : aX n W):=
    g (bt (μ:=μ) (ν:=ν) B z) * ENNReal.ofReal
      (Real.exp 72 * e9 n u v (bt B z))
  have hF : Measurable F:=
    (hg.mul (ENNReal.measurable_ofReal.comp (measurable_const.mul
      (im n u v)))).comp
        (dE μ ν B)
  refine (ef μ ν A B hg).trans ?_
  calc
    _ = ∫⁻ y in T,F (y.1,fun w ↦ y.2 w - y.1 w.val) ∂c7 n W:=by
      apply setLIntegral_congr_fun (dq _)
      intro y hy
      simp only [F,lV A B y hy,u,v]
      rfl
    _ ≤ _:=fl (fun w : W ↦ w.val) hF
noncomputable def gU (ι : Type*) [Fintype ι] : Measure ℝ:=
  (c6 ι).map (fun z ↦ ∑ i,z i)
instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (gU ι):=
  Measure.isProbabilityMeasure_map
    (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).aemeasurable
theorem dR (ι : Type*) [Fintype ι]
    (hι : 0 < Fintype.card ι) :
    gU ι ≤ b0 (Fintype.card ι):=by
  let k:=Fintype.card ι
  let e:=Fintype.equivFin ι
  let T:=MeasurableEquiv.arrowCongr' e (.refl ℝ)
  have hT : MeasurePreserving T (c6 ι) (c6 (Fin k)):=
    measurePreserving_arrowCongr' _ _ _ _ (fun _ ↦ MeasurePreserving.id a1)
  have hs : Measurable (fun x : Fin k->ℝ ↦ ∑ i,x i):=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have rh : (fun x : Fin k->ℝ ↦ ∑ i,x i) ∘ T = (fun z : ι->ℝ ↦ ∑ i,z i):=by
    funext z
    change (∑ i : Fin k,z (e.symm i)) = ∑ i : ι,z i
    exact Equiv.sum_comp e.symm z
  have heq : gU ι = gU (Fin k):=by
    unfold gU
    rw [← rh,← Measure.map_map hs hT.measurable,hT.map_eq]
  have rV :
      ((volume : Measure (Fin k->ℝ)).restrict {z | ∀ i,0 ≤ z i}).map
        (fun z ↦ ∑ i,z i) = b0 k:=by
    ext s hS
    let f:=s.indicator (1 : ℝ->ℝ≥0∞)
    have hf : Measurable f:=measurable_const.indicator hS
    calc
      _ = ∫⁻ t,f t ∂((volume : Measure (Fin k->ℝ)).restrict {z | ∀ i,0 ≤ z i}).map
          (fun z ↦ ∑ i,z i):=(lintegral_indicator_one hS).symm
      _ = ∫⁻ z,f (∑ i,z i) ∂((volume : Measure (Fin k->ℝ)).restrict {z | ∀ i,0 ≤ z i}):=
        lintegral_map hf hs
      _ = ∫⁻ t,∫⁻ w,f (∑ i,t * w i) ∂e0 k ∂b0 k:=
        nu hι (hf.comp hs)
      _ = ∫⁻ t,f t ∂b0 k:=by
        apply lintegral_congr
        intro t
        calc
          _ = ∫⁻ _w : Fin k->ℝ,f t ∂e0 k:=by
            apply lintegral_congr_ae
            filter_upwards [qs hι] with w hw
            rw [← Finset.mul_sum,hw.2,mul_one]
          _ = _:=by rw [lintegral_const,measure_univ,mul_one]
      _ = _:=lintegral_indicator_one hS
  rw [heq,← rV,gU,dl]
  have fj : oc (Fin k) ⊆ {z : Fin k->ℝ | ∀ i,0 ≤ z i}:=
    fun z hz ↦ show ∀ i,0 ≤ z i from fun i ↦ (Set.mem_univ_pi.mp hz i).1
  exact Measure.map_mono (Measure.restrict_mono fj le_rfl) hs
abbrev fr (μ ν : ztM n) (B : Fs (Fin n)):=
  {w : bb μ ν // w.val ∈ B}
abbrev dB (μ ν : ztM n) (B : Fs (Fin n)):=
  {w : bb μ ν // w.val ∉ B}
theorem mN (μ ν : ztM n) (B : Fs (Fin n)) :
    (c7 n (bb μ ν)).map (bt B) =
      (gU (Fin n)).prod
        ((gU (fr μ ν B)).prod
          (gU (dB μ ν B))):=by
  let W:=bb μ ν
  let V:=fr μ ν B
  let U:=dB μ ν B
  let e:=MeasurableEquiv.piEquivPiSubtypeProd (fun _ : W ↦ ℝ) (fun w ↦ w.val ∈ B)
  let E:=(MeasurableEquiv.refl (Fin n->ℝ)).prodCongr e
  have hE : MeasurePreserving E (c7 n W)
      ((c6 (Fin n)).prod ((c6 V).prod (c6 U))):=
    (MeasurePreserving.id _).prod (measurePreserving_piEquivPiSubtypeProd (fun _ ↦ a1) _)
  let s₀ (x : Fin n->ℝ):=∑ i,x i
  let s₁ (x : V->ℝ):=∑ i,x i
  let s₂ (x : U->ℝ):=∑ i,x i
  have hs₀ : Measurable s₀:=Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _
  have hs₁ : Measurable s₁:=Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _
  have hs₂ : Measurable s₂:=Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _
  let F:=Prod.map s₀ (Prod.map s₁ s₂)
  have hF : Measurable F:=hs₀.prodMap (hs₁.prodMap hs₂)
  have heq : F ∘ E = bt (μ:=μ) (ν:=ν) B:=by
    funext p
    unfold bt
    change (∑ w,p.1 w,∑ w : V,p.2 w.val,∑ w : U,p.2 w.val) = _
    congr 1
    exact Prod.ext
      ((Finset.sum_subtype (p:=fun w : W ↦ w.val ∈ B)
        (Finset.univ.filter (fun w : W ↦ w.val ∈ B))
        (fun _ ↦ by simp) p.2).symm)
      ((Finset.sum_subtype (p:=fun w : W ↦ w.val ∉ B)
        (Finset.univ.filter (fun w : W ↦ w.val ∉ B))
        (fun _ ↦ by simp) p.2).symm)
  rw [← heq,← Measure.map_map hF hE.measurable,hE.map_eq]
  unfold F
  rw [← Measure.map_prod_map _ _ hs₀ (hs₁.prodMap hs₂),← Measure.map_prod_map _ _ hs₁ hs₂]
  rfl
def fe (n : ℕ) : Set (ℝ × ℝ × ℝ):=
  {s | s.1 + s.2.1 + s.2.2 ≤ (n : ℝ)}
theorem gB (n : ℕ) :
    MeasurableSet (fe n):=by
  apply measurableSet_le _ measurable_const
  exact (measurable_fst.add (measurable_fst.comp measurable_snd)).add
    (measurable_snd.comp measurable_snd)
theorem mO {μ ν : ztM n} {d : ag μ ν}
    (hd : cJ d) (B : Fs (Fin n)) :
    aC d B ∈ fe n:=by
  change (aC d B).1 + (aC d B).2.1 +
    (aC d B).2.2 ≤ (n : ℝ)
  rw [← mZ d B]
  calc
    _ ≤ ∑ _w : Fin n,(1 : ℝ):=Finset.sum_le_sum fun w _ ↦ max_le (hd.2 w).1.2 (hd.2 w).2.2
    _ = _:=by simp
noncomputable def f7 (n u v : ℕ) : ℝ × ℝ × ℝ->ℝ≥0∞:=
  (fe n).indicator (fun s ↦ ENNReal.ofReal (e9 n u v s))
theorem mv (n u v : ℕ) : Measurable (f7 n u v):=
  (ENNReal.measurable_ofReal.comp (im n u v)).indicator
    (gB n)
theorem gz (μ ν : ztM n)
    (A B : Fs (Fin n)) {u v : ℕ}
    (hu : (aN μ ν A).card = u)
    (hv : (aN μ ν (Finset.univ \ A)).card = v)
    (hB : Fintype.card (fr μ ν B) = u)
    (hBc : Fintype.card (dB μ ν B) = v)
    (hn : 0 < n) (hu₀ : 0 < u) (hv₀ : 0 < v) :
    aE n (bT μ ν A B) ≤ ENNReal.ofReal (Real.exp 72) *
      ∫⁻ ξ,∫⁻ η,∫⁻ ζ,f7 n u v (ξ,η,ζ)
        ∂b0 v ∂b0 u ∂b0 n:=by
  let g:=(fe n).indicator (1 : ℝ × ℝ × ℝ->ℝ≥0∞)
  have hg : Measurable g:=measurable_const.indicator (gB n)
  let E:=bT μ ν A B
  let G:=bt (μ:=μ) (ν:=ν) B
  let F:=f7 n u v
  have hF : Measurable F:=mv n u v
  have rJ : MeasurePreserving (fun x ↦ (aj μ ν x).1)
      (aE n) (b8 μ ν):=
    measurePreserving_fst.comp (dw μ ν)
  have hL : aE n E =
      ∫⁻ x in E,g (aC (aj μ ν x).1 B) ∂aE n:=by
    rw [← setLIntegral_one]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (rJ.quasiMeasurePreserving.ae
      (jJ μ ν))] with x hx
    dsimp only [g]
    rw [Set.indicator_of_mem (mO hx B)]
    rfl
  have hmul (s : ℝ × ℝ × ℝ) :
      g s * ENNReal.ofReal (Real.exp 72 * e9 n u v s) =
      ENNReal.ofReal (Real.exp 72) * F s:=by
    by_cases hs : s ∈ fe n
    · simp only [g,F,f7,Set.indicator_of_mem hs,Pi.one_apply,
        one_mul,ENNReal.ofReal_mul (Real.exp_pos _).le]
    · simp only [g,F,f7,Set.indicator_of_notMem hs,zero_mul,mul_zero]
  rw [hL]
  have h:=eA μ ν A B hg
  dsimp only at h
  rw [hu,hv] at h
  refine h.trans ?_
  simp_rw [hmul]
  have qK : Measurable (fun z ↦ F (G z)):=
    hF.comp (dE μ ν B)
  rw [lintegral_const_mul _ qK]
  apply mul_le_mul_right
  change (∫⁻ z,F (G z) ∂c7 n (bb μ ν)) ≤ _
  rw [← lintegral_map hF (dE μ ν B),
    mN]
  rw [lintegral_prod _ hF.aemeasurable]
  have h₀:=dR (Fin n) (by simpa using hn)
  have h₁:=dR (fr μ ν B) (hB ▸ hu₀)
  have h₂:=dR (dB μ ν B) (hBc ▸ hv₀)
  rw [Fintype.card_fin] at h₀
  rw [hB] at h₁
  rw [hBc] at h₂
  refine lintegral_mono' h₀ fun ξ ↦ ?_
  have hξ : Measurable (fun t : ℝ × ℝ ↦ F (ξ,t)):=
    hF.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hξ.aemeasurable]
  exact lintegral_mono' h₁ fun η ↦ lintegral_mono' h₂ le_rfl
theorem lk (μ ν : ztM n) (m : Fin n) :
    μ m ≠ ν m ↔ μ.symm (μ m) ≠ ν.symm (μ m):=by
  constructor
  · intro hm h
    have he : ν m = μ m:=by
      simpa only [μ.symm_apply_apply,ν.apply_symm_apply] using congrArg ν h
    exact hm he.symm
  · intro h he
    apply h
    simp only [μ.symm_apply_apply]
    rw [he,ν.symm_apply_apply]
theorem pw (μ ν : ztM n) (A B : Fs (Fin n))
    (hAB : ∀ m,μ m ∈ B ↔ m ∈ A) :
    Fintype.card (fr μ ν B) = (aN μ ν A).card:=by
  let P (m : Fin n):=μ m ≠ ν m /\ m ∈ A
  let Q (w : Fin n):=μ.symm w ≠ ν.symm w /\ w ∈ B
  let e : Subtype P ≃ Subtype Q:=μ.subtypeEquiv fun m ↦
    and_congr (lk μ ν m) (hAB m).symm
  let f : fr μ ν B ≃ Subtype Q:=
    Equiv.subtypeSubtypeEquivSubtypeInter _ _
  rw [Fintype.card_congr (f.trans e.symm),Fintype.card_subtype]
  congr 1
  ext m
  simp [aN,and_comm]
theorem nI (μ ν : ztM n) (A B : Fs (Fin n))
    (hAB : ∀ m,μ m ∈ B ↔ m ∈ A) :
    Fintype.card (dB μ ν B) =
      (aN μ ν (Finset.univ \ A)).card:=by
  let P (m : Fin n):=μ m ≠ ν m /\ m ∉ A
  let Q (w : Fin n):=μ.symm w ≠ ν.symm w /\ w ∉ B
  let e : Subtype P ≃ Subtype Q:=μ.subtypeEquiv fun m ↦
    and_congr (lk μ ν m) (not_congr (hAB m).symm)
  let f : dB μ ν B ≃ Subtype Q:=
    Equiv.subtypeSubtypeEquivSubtypeInter (fun w : Fin n ↦ μ.symm w ≠ ν.symm w)
      (fun w : Fin n ↦ w ∉ B)
  rw [Fintype.card_congr (f.trans e.symm),Fintype.card_subtype]
  congr 1
  ext m
  simp [aN,and_comm]
theorem fJ (μ ν : ztM n)
    (A : Fs (Fin n)) {u v : ℕ}
    (hu : (aN μ ν A).card = u)
    (hv : (aN μ ν (Finset.univ \ A)).card = v)
    (hn : 0 < n) (hu₀ : 0 < u) (hv₀ : 0 < v) :
    aE n (bT μ ν A (A.image μ)) ≤
      ENNReal.ofReal (Real.exp 72) *
        ∫⁻ ξ,∫⁻ η,∫⁻ ζ,f7 n u v (ξ,η,ζ)
          ∂b0 v ∂b0 u ∂b0 n:=by
  have hA (m : Fin n) : μ m ∈ A.image μ ↔ m ∈ A:=by
    rw [Finset.mem_image]
    exact ⟨fun ⟨m',hm',h⟩ ↦ μ.injective h ▸ hm',fun hm ↦ ⟨m,hm,rfl⟩⟩
  exact gz μ ν A (A.image μ) hu hv
    ((pw μ ν A _ hA).trans hu)
    ((nI μ ν A _ hA).trans hv) hn hu₀ hv₀
theorem jA (n u v : ℕ) :
    (∫⁻ ξ,∫⁻ η,∫⁻ ζ,f7 n u v (ξ,η,ζ)
        ∂b0 v ∂b0 u ∂b0 n) =
      ∫⁻ ξ,∫⁻ η,∫⁻ ζ,if ξ + η + ζ ≤ (n : ℝ) then
        ENNReal.ofReal (((1 - Real.exp (-(ξ + η + ζ))) / (ξ + η + ζ)) ^ n *
          ((1 - Real.exp (-(ξ + ζ))) / (ξ + ζ)) ^ u *
          ((1 - Real.exp (-(ξ + η))) / (ξ + η)) ^ v) else 0
        ∂b0 v ∂b0 u ∂b0 n:=by
  apply lintegral_congr_ae
  filter_upwards [jq n] with ξ hξ
  apply lintegral_congr_ae
  filter_upwards [jq u] with η hη
  apply lintegral_congr_ae
  filter_upwards [jq v] with ζ hζ
  have h₀ : 0 < ξ + η + ζ:=by positivity
  have h₁ : 0 < ξ + ζ:=by positivity
  have h₂ : 0 < ξ + η:=by positivity
  simp only [f7,Set.indicator,fe,Set.mem_ofPred_eq,
    e9,gq h₀,gq h₁,gq h₂]
theorem ly {μ ν : ztM n} {x : aa n}
    (hμ : aG x μ) (hν : aG x ν)
    (hx : ∀ r,Function.Injective (x r)) (A : Fs (Fin n))
    (hA : ∀ m,μ m ≠ ν m->(m ∈ A ↔ x (.inl m) (μ m) < x (.inl m) (ν m))) :
    x ∈ bT μ ν A (A.image μ) /\ A.image μ = A.image ν:=by
  have hMleft (m : Fin n) (hm : m ∈ A) :
      x (.inl m) (μ m) ≤ x (.inl m) (ν m):=by
    by_cases he : μ m = ν m
    · rw [he]
    · exact ((hA m he).mp hm).le
  have si (m : Fin n) (hm : m ∉ A) :
      x (.inl m) (ν m) ≤ x (.inl m) (μ m):=by
    by_cases he : μ m = ν m
    · rw [he]
    · exact le_of_not_gt fun h ↦ hm ((hA m he).mpr h)
  have sh (m : Fin n) (hm : m ∈ A) :
      x (.inr (μ m)) (ν.symm (μ m)) ≤ x (.inr (μ m)) m:=by
    by_cases he : μ m = ν m
    · rw [he,ν.symm_apply_apply]
    · exact le_of_not_gt fun h ↦
        hν m (μ m) ⟨Ne.symm he,(hA m he).mp hm,h⟩
  have sK (m : Fin n) (hm : m ∉ A) :
      x (.inr (ν m)) (μ.symm (ν m)) ≤ x (.inr (ν m)) m:=by
    by_cases he : μ m = ν m
    · rw [← he,μ.symm_apply_apply]
    · have hlt : x (.inl m) (ν m) < x (.inl m) (μ m):=
        lt_of_le_of_ne (si m hm) fun h ↦ he ((hx (.inl m) h).symm)
      exact le_of_not_gt fun h ↦ hμ m (ν m) ⟨he,hlt,h⟩
  have fj : A.image μ ⊆ A.image ν:=by
    intro w hw
    obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hw
    let j:=ν.symm (μ m)
    have hj : ν j = μ m:=ν.apply_symm_apply _
    refine Finset.mem_image.mpr ⟨j,?_,hj⟩
    by_contra h
    have h₁:=sh m hm
    have h₂:=sK j h
    rw [hj,μ.symm_apply_apply] at h₂
    have hmj : j = m:=hx (.inr (μ m)) (le_antisymm h₁ h₂)
    exact h (hmj ▸ hm)
  have sL : A.image μ = A.image ν:=by
    apply Finset.eq_of_subset_of_card_le fj
    rw [Finset.card_image_of_injective _ μ.injective,Finset.card_image_of_injective _ ν.injective]
  refine ⟨⟨hμ,hν,?_⟩,sL⟩
  constructor
  · intro m
    rw [jointManSpouseScoreLeft_split,jointManSpouseScoreRight_split]
    by_cases hm : m ∈ A
    · simpa only [if_pos hm] using hMleft m hm
    · simpa only [if_neg hm] using si m hm
  · intro w
    rw [jointWomanSpouseScoreLeft_split,jointWomanSpouseScoreRight_split]
    by_cases hw : w ∈ A.image μ
    · simp only [if_pos hw]
      obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hw
      simpa only [μ.symm_apply_apply] using sh m hm
    · simp only [if_neg hw]
      let m:=ν.symm w
      have hνm : ν m = w:=ν.apply_symm_apply w
      have hm : m ∉ A:=fun h ↦ hw (sL ▸ Finset.mem_image.mpr ⟨m,h,hνm⟩)
      have h:=sK m hm
      rwa [hνm] at h
end StepC
end
section
open MeasureTheory Set
open scoped ENNReal
namespace StepC
noncomputable def a6 (x : ℝ) : ℝ:=
  (1 - Real.exp (-x)) / x
theorem nK : Measurable a6:=by
  unfold a6
  fun_prop
theorem fw {x : ℝ} (hx : 0 < x) :
    0 ≤ a6 x:=by
  apply div_nonneg _ hx.le
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le)]
theorem pf {x : ℝ} (hx : 0 < x) :
    a6 x ≤ 1:=by
  apply (div_le_iff₀ hx).2
  linarith [Real.one_sub_le_exp_neg x]
theorem fx {x : ℝ} (hx : 0 < x) :
    a6 x ≤ x⁻¹:=by
  rw [← one_div,a6]
  gcongr
  linarith [Real.exp_nonneg (-x)]
theorem nf (n : ℕ) (hn : 1 ≤ n) :
    (∫⁻ x in Ioc (0 : ℝ) n,ENNReal.ofReal (a6 x)) ≤
      ENNReal.ofReal (1 + Real.log n):=by
  have hn' : (1 : ℝ) ≤ n:=Nat.one_le_cast.mpr hn
  have kL : 0 ≤ Real.log (n : ℝ):=Real.log_nonneg hn'
  have sB : (∫⁻ x in Ioc (0 : ℝ) 1,ENNReal.ofReal (a6 x)) ≤ 1:=by
    calc
      _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1,(1 : ℝ≥0∞):=by
        apply setLIntegral_mono' measurableSet_Ioc
        intro x hx
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (pf hx.1)
      _ = _:=by simp [Real.volume_Ioc]
  have rX : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioc 1 n):=by
    have hc : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Icc 1 n):=
      continuousOn_id.inv₀ fun x hx ↦ (zero_lt_one.trans_le hx.1).ne'
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hhigh : (∫⁻ x in Ioc (1 : ℝ) n,ENNReal.ofReal (a6 x)) ≤
      ENNReal.ofReal (Real.log n):=by
    calc
      _ ≤ ∫⁻ x in Ioc (1 : ℝ) n,ENNReal.ofReal x⁻¹:=by
        exact setLIntegral_mono' measurableSet_Ioc fun x hx ↦
          ENNReal.ofReal_le_ofReal (fx (zero_lt_one.trans hx.1))
      _ = ENNReal.ofReal (∫ x in Ioc (1 : ℝ) n,x⁻¹):=by
        symm
        exact ofReal_integral_eq_lintegral_ofReal rX
          ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx ↦
            inv_nonneg.mpr (zero_le_one.trans hx.1.le)))
      _ = _:=by
        rw [← intervalIntegral.integral_of_le hn',integral_inv_of_pos zero_lt_one
          (zero_lt_one.trans_le hn'),div_one]
  have sE : Disjoint (Ioc (0 : ℝ) 1) (Ioc 1 n):=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (not_lt_of_ge h₁.2) h₂.1
  calc
    _ = (∫⁻ x in Ioc (0 : ℝ) 1,ENNReal.ofReal (a6 x)) +
          ∫⁻ x in Ioc (1 : ℝ) n,ENNReal.ofReal (a6 x):=by
      rw [← Ioc_union_Ioc_eq_Ioc zero_le_one hn',
        lintegral_union measurableSet_Ioc sE]
    _ ≤ 1 + ENNReal.ofReal (Real.log n):=add_le_add sB hhigh
    _ = _:=by rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one kL]
theorem oR (i j : ℕ) :
    (∫ x in (0 : ℝ)..1,x ^ i * (1 - x) ^ j) =
      ((i.factorial : ℝ) * j.factorial) / (i + j + 1).factorial:=by
  have hu : 0 < (((i : ℂ) + 1).re):=by simp; positivity
  have hv : 0 < (((j : ℂ) + 1).re):=by simp; positivity
  have pT : ((i : ℂ) + 1) + ((j : ℂ) + 1) = ((i + j + 1 : ℕ) : ℂ) + 1:=by
    push_cast
    ring
  have hc:=Complex.betaIntegral_eq_Gamma_mul_div ((i : ℂ) + 1) ((j : ℂ) + 1) hu hv
  rw [pT] at hc
  simp only [Complex.Gamma_nat_eq_factorial,Complex.betaIntegral,add_sub_cancel_right,
    Complex.cpow_natCast] at hc
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simpa only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_div,Complex.ofReal_natCast] using hc
noncomputable def e2 (n k : ℕ) (s : ℝ) : ℝ:=
  s ^ (k - 1) * (1 - s) ^ (n - k - 1)
theorem ov (n k : ℕ) : Measurable (e2 n k):=by
  unfold e2
  fun_prop
theorem oQ (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    (∫⁻ s in Ioo (0 : ℝ) 1,ENNReal.ofReal (e2 n k s)) =
      ENNReal.ofReal (cH n k):=by
  have hi : IntegrableOn (e2 n k) (Ioo 0 1):=by
    have hc : Continuous (e2 n k):=by unfold e2; fun_prop
    exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one]
    unfold e2 cH
    rw [oR,show k - 1 + (n - k - 1) + 1 = n - 1 by omega]
  · exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs ↦
      mul_nonneg (pow_nonneg hs.1.le _) (pow_nonneg (sub_nonneg.mpr hs.2.le) _))
theorem qb {x : ℝ} (hx : 0 < x) :
    (volume.restrict (Ioo (0 : ℝ) x)).map (x⁻¹ * ·) =
      ENNReal.ofReal x • volume.restrict (Ioo (0 : ℝ) 1):=by
  have pU : (x⁻¹ * ·) ⁻¹' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) x:=by
    ext y
    change (0 < x⁻¹ * y /\ x⁻¹ * y < 1) ↔ 0 < y /\ y < x
    rw [← div_eq_inv_mul,div_lt_one hx]
    have ok : 0 < y / x ↔ 0 < y:=by
      rw [lt_div_iff₀ hx,zero_mul]
    rw [ok]
  calc
    _ = ((volume : Measure ℝ).map (x⁻¹ * ·)).restrict (Ioo (0 : ℝ) 1):=by
      rw [Measure.restrict_map (measurable_const_mul _) measurableSet_Ioo,pU]
    _ = _:=by
      rw [Real.map_volume_mul_left (inv_ne_zero hx.ne'),inv_inv,abs_of_pos hx,
        Measure.restrict_smul]
noncomputable def e1 (n k : ℕ) (x : ℝ) : ℝ->ℝ≥0∞:=
  (Ioo 0 x).indicator (fun y ↦ ENNReal.ofReal (x⁻¹ * e2 n k (x⁻¹ * y)))
theorem fZ (n k : ℕ) (x : ℝ) :
    Measurable (e1 n k x):=by
  unfold e1
  refine Measurable.indicator ?_ measurableSet_Ioo
  unfold e2
  fun_prop
theorem ku {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    {x : ℝ} (hx : 0 < x) :
    (∫⁻ y,e1 n k x y) = ENNReal.ofReal (cH n k):=by
  have hf : Measurable (fun s ↦ ENNReal.ofReal (e2 n k s)):=
    (ov n k).ennreal_ofReal
  have rh : Measurable (fun y ↦ ENNReal.ofReal (e2 n k (x⁻¹ * y))):=
    hf.comp (measurable_const_mul _)
  rw [e1,lintegral_indicator measurableSet_Ioo]
  simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr hx.le)]
  rw [lintegral_const_mul _ rh]
  rw [← lintegral_map hf (measurable_const_mul x⁻¹),qb hx,
    lintegral_smul_measure,smul_eq_mul,← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hx.le),inv_mul_cancel₀ hx.ne',ENNReal.ofReal_one,
    one_mul,oQ n k hk hkn]
theorem lR {F : ℝ × ℝ × ℝ->ℝ≥0∞} (hF : Measurable F)
    (μ ν ρ : Measure ℝ) [SFinite μ] [SFinite ν] [SFinite ρ] :
    (∫⁻ y,∫⁻ z,∫⁻ x,F (x,y,z) ∂μ ∂ρ ∂ν) =
      ∫⁻ x,∫⁻ y,∫⁻ z,F (x,y,z) ∂ρ ∂ν ∂μ:=by
  have pz : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ F (q.2,q.1)):=
    hF.comp (measurable_snd.prodMk measurable_fst)
  have rY : Measurable (fun q : ℝ × ℝ ↦ ∫⁻ x,F (x,q) ∂μ):=
    pz.lintegral_prod_right'
  calc
    _ = ∫⁻ q : ℝ × ℝ,(∫⁻ x,F (x,q) ∂μ) ∂ν.prod ρ:=
      (lintegral_prod _ rY.aemeasurable).symm
    _ = ∫⁻ x,∫⁻ q : ℝ × ℝ,F (x,q) ∂ν.prod ρ ∂μ:=
      lintegral_lintegral_swap pz.aemeasurable
    _ = _:=by
      refine lintegral_congr fun x ↦ lintegral_prod _ ?_
      exact (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable
theorem oz {F : ℝ × ℝ × ℝ->ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y : ℝ,∫⁻ z : ℝ,∫⁻ w : ℝ,F (w + (y + z),y,z)) =
      ∫⁻ x : ℝ,∫⁻ y : ℝ,∫⁻ z : ℝ,F (x,y,z):=by
  rw [← lR hF volume volume volume]
  refine lintegral_congr fun y ↦ lintegral_congr fun z ↦ ?_
  exact lintegral_add_right_eq_self (fun x : ℝ ↦ F (x,y,z)) (y + z)
noncomputable def b9 (n u v : ℕ) (w y z : ℝ) : ℝ:=
  a6 (w + (y + z)) ^ n * a6 (w + z) ^ u *
    a6 (w + y) ^ v * (w ^ (n - 1) * y ^ (u - 1) * z ^ (v - 1))
theorem gF {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    {x : ℝ} (hx : 0 < x) (y : ℝ) :
    x⁻¹ * e2 n k (x⁻¹ * y) =
      y ^ (k - 1) * (x - y) ^ (n - k - 1) / x ^ (n - 1):=by
  have hdiv : 1 - x⁻¹ * y = (x - y) / x:=by
    rw [← div_eq_inv_mul,sub_div,div_self hx.ne']
  unfold e2
  rw [hdiv,mul_pow,inv_pow,div_pow]
  calc
    _ = y ^ (k - 1) * (x - y) ^ (n - k - 1) / (x * (x ^ (k - 1) * x ^ (n - k - 1))):=by
      field_simp
    _ = _:=by
      rw [← pow_add,← pow_succ',show k - 1 + (n - k - 1) + 1 = n - 1 by omega]
theorem ip {n u v : ℕ}
    (h : bc n (u,v)) {x y z : ℝ} (hy : 0 < y) (hz : 0 < z)
    (hxyz : y + z < x) :
    b9 n u v (x - (y + z)) y z ≤
      a6 x * (x⁻¹ * e2 n u (x⁻¹ * y)) *
        (x⁻¹ * e2 n v (x⁻¹ * z)):=by
  obtain ⟨hu,hv,huv⟩:=h
  have hup : 0 < u:=by omega
  have hvp : 0 < v:=by omega
  have hun : u < n:=by omega
  have hvn : v < n:=by omega
  have hn : 1 ≤ n:=by omega
  have hx : 0 < x:=by linarith
  have hxy : 0 < x - y:=by linarith
  have hxz : 0 < x - z:=by linarith
  have sj : 0 ≤ x - (y + z):=(sub_pos.mpr hxyz).le
  have sj' : x - (y + z) ≤ (x - y) * (x - z) / x:=by
    apply (le_div_iff₀ hx).2
    nlinarith only [mul_nonneg hy.le hz.le]
  have hφ:=fw hx
  have hφyn:=fw hxy
  have hφzn:=fw hxz
  have hφx : a6 x ^ n ≤ a6 x * x⁻¹ ^ (n - 1):=calc
    _ = a6 x * a6 x ^ (n - 1):=by
      rw [← pow_succ',Nat.sub_add_cancel hn]
    _ ≤ _:=mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hφ (fx hx) _) hφ
  have hφy:=pow_le_pow_left₀ hφyn (fx hxy) u
  have hφz:=pow_le_pow_left₀ hφzn (fx hxz) v
  have hβu : (x - y) ^ (n - 1) = (x - y) ^ u * (x - y) ^ (n - u - 1):=by
    rw [← pow_add,show u + (n - u - 1) = n - 1 by omega]
  have hβv : (x - z) ^ (n - 1) = (x - z) ^ v * (x - z) ^ (n - v - 1):=by
    rw [← pow_add,show v + (n - v - 1) = n - 1 by omega]
  unfold b9
  rw [sub_add_cancel,show x - (y + z) + z = x - y by ring,
    show x - (y + z) + y = x - z by ring]
  calc
    _ ≤ (a6 x * x⁻¹ ^ (n - 1) * (x - y)⁻¹ ^ u * (x - z)⁻¹ ^ v) *
          ((x - (y + z)) ^ (n - 1) * y ^ (u - 1) * z ^ (v - 1)):=by
      gcongr
    _ ≤ (a6 x * x⁻¹ ^ (n - 1) * (x - y)⁻¹ ^ u * (x - z)⁻¹ ^ v) *
          (((x - y) * (x - z) / x) ^ (n - 1) * y ^ (u - 1) * z ^ (v - 1)):=by
      gcongr
    _ = _:=by
      rw [gF hup hun hx,gF hvp hvn hx,
        div_pow,mul_pow,hβu,hβv]
      simp only [inv_pow]
      field_simp
def gO (N : ℝ) : Set (ℝ × ℝ × ℝ):=
  {p | 0 < p.2.1 /\ 0 < p.2.2 /\ p.2.1 + p.2.2 < p.1 /\ p.1 ≤ N}
theorem lG (N : ℝ) :
    MeasurableSet (gO N):=by
  have hy : Measurable (fun p : ℝ × ℝ × ℝ ↦ p.2.1):=by fun_prop
  have hz : Measurable (fun p : ℝ × ℝ × ℝ ↦ p.2.2):=by fun_prop
  exact (measurableSet_lt measurable_const hy).inter
    ((measurableSet_lt measurable_const hz).inter
      ((measurableSet_lt (hy.add hz) measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const)))
noncomputable def f9 (n u v : ℕ) : ℝ × ℝ × ℝ->ℝ≥0∞:=
  (gO n).indicator fun p ↦ ENNReal.ofReal
    (b9 n u v (p.1 - (p.2.1 + p.2.2)) p.2.1 p.2.2)
theorem mM (n u v : ℕ) :
    Measurable (f9 n u v):=by
  unfold f9 b9
  refine Measurable.indicator ?_ (lG n)
  unfold a6
  fun_prop
theorem oL (n u v : ℕ) (w y z : ℝ) :
    f9 n u v (w + (y + z),y,z) =
      if 0 < y /\ 0 < z /\ 0 < w /\ w + (y + z) ≤ n then
        ENNReal.ofReal (b9 n u v w y z) else 0:=by
  have sM : y + z < w + (y + z) ↔ 0 < w:=by
    constructor <;> intro hh <;> linarith
  simp [f9,gO,indicator_apply,sM]
theorem kH (n u v : ℕ) :
    (∫⁻ y in Ioi (0 : ℝ),∫⁻ z in Ioi (0 : ℝ),∫⁻ w in Ioi (0 : ℝ),
      if w + (y + z) ≤ n then
        ENNReal.ofReal (b9 n u v w y z) else 0) =
      ∫⁻ x : ℝ,∫⁻ y : ℝ,∫⁻ z : ℝ,f9 n u v (x,y,z):=by
  rw [← oz (mM n u v)]
  simp_rw [← lintegral_indicator measurableSet_Ioi,indicator_apply,mem_Ioi,
    oL]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : 0 < y
  · simp only [hy,ite_true,true_and]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : 0 < z
    · simp only [hz,ite_true,true_and]
      refine lintegral_congr fun w ↦ ?_
      by_cases hw : 0 < w <;> simp [hw]
    · simp [hz]
  · simp [hy]
noncomputable def gA (n : ℕ) : ℝ->ℝ≥0∞:=
  (Ioc (0 : ℝ) n).indicator (fun x ↦ ENNReal.ofReal (a6 x))
theorem jX (n : ℕ) : Measurable (gA n):=
  nK.ennreal_ofReal.indicator measurableSet_Ioc
theorem pp {n u v : ℕ} (h : bc n (u,v))
    (x y z : ℝ) :
    f9 n u v (x,y,z) ≤
      (gA n x * e1 n u x y) * e1 n v x z:=by
  by_cases hp : (x,y,z) ∈ gO n
  · have hp':=hp
    obtain ⟨hy,hz,sM,hn⟩:=hp'
    change 0 < y at hy
    change 0 < z at hz
    change y + z < x at sM
    have hx : 0 < x:=by linarith
    have hyx : 0 < x - y:=by linarith
    have hxD : x ∈ Ioc (0 : ℝ) n:=⟨hx,hn⟩
    have hyD : y ∈ Ioo 0 x:=⟨hy,by linarith⟩
    have hzD : z ∈ Ioo 0 x:=⟨hz,by linarith⟩
    have hφ:=fw hx
    have hβ : 0 ≤ x⁻¹ * e2 n u (x⁻¹ * y):=by
      rw [gF
        (show 0 < u by obtain ⟨hu,hv,huv⟩:=h; omega)
        (show u < n by obtain ⟨hu,hv,huv⟩:=h; omega) hx]
      positivity
    rw [f9,indicator_of_mem hp,gA,indicator_of_mem hxD,
      e1,e1,indicator_of_mem hyD,indicator_of_mem hzD,
      ← ENNReal.ofReal_mul hφ,← ENNReal.ofReal_mul (mul_nonneg hφ hβ)]
    exact ENNReal.ofReal_le_ofReal
      (ip h hy hz sM)
  · rw [f9,indicator_of_notMem hp]
    exact zero_le
theorem nN {n u v : ℕ} (h : bc n (u,v)) :
    (∫⁻ x : ℝ,∫⁻ y : ℝ,∫⁻ z : ℝ,
      (gA n x * e1 n u x y) * e1 n v x z) =
    (∫⁻ x in Ioc (0 : ℝ) n,ENNReal.ofReal (a6 x)) *
      ENNReal.ofReal (cH n u) * ENNReal.ofReal (cH n v):=by
  obtain ⟨hu,hv,huv⟩:=h
  have hup : 0 < u:=by omega
  have hvp : 0 < v:=by omega
  have hun : u < n:=by omega
  have hvn : v < n:=by omega
  have houter (x : ℝ) :
      (∫⁻ y : ℝ,∫⁻ z : ℝ,
        (gA n x * e1 n u x y) * e1 n v x z) =
      gA n x * ENNReal.ofReal (cH n u) *
        ENNReal.ofReal (cH n v):=by
    by_cases hx : x ∈ Ioc (0 : ℝ) n
    · have hm : Measurable (fun y ↦ gA n x * e1 n u x y):=
        measurable_const.mul (fZ n u x)
      simp_rw [lintegral_const_mul _ (fZ n v x),
        ku hvp hvn hx.1]
      rw [lintegral_mul_const _ hm,lintegral_const_mul _ (fZ n u x),
        ku hup hun hx.1]
    · have hz : gA n x = 0:=indicator_of_notMem hx _
      simp [hz]
  simp_rw [houter]
  rw [lintegral_mul_const _ ((jX n).mul_const _),
    lintegral_mul_const _ (jX n),gA,
    lintegral_indicator measurableSet_Ioc]
theorem iH {n u v : ℕ}
    (h : bc n (u,v)) :
    (∫⁻ y in Ioi (0 : ℝ),∫⁻ z in Ioi (0 : ℝ),∫⁻ w in Ioi (0 : ℝ),
      if w + (y + z) ≤ n then
        ENNReal.ofReal (b9 n u v w y z) else 0) ≤
      ENNReal.ofReal ((1 + Real.log n) * cH n u * cH n v):=by
  have hn : 1 ≤ n:=by obtain ⟨hu,hv,huv⟩:=h; omega
  have kL : 0 ≤ 1 + Real.log (n : ℝ):=
    add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hn))
  have hbu : 0 ≤ cH n u:=by unfold cH; positivity
  rw [kH]
  calc
    _ ≤ ∫⁻ x : ℝ,∫⁻ y : ℝ,∫⁻ z : ℝ,
          (gA n x * e1 n u x y) * e1 n v x z:=
      lintegral_mono fun x ↦ lintegral_mono fun y ↦ lintegral_mono (pp h x y)
    _ = _:=nN h
    _ ≤ (ENNReal.ofReal (1 + Real.log n) * ENNReal.ofReal (cH n u)) *
          ENNReal.ofReal (cH n v):=by
      gcongr
      exact nf n hn
    _ = _:=by rw [← ENNReal.ofReal_mul kL,← ENNReal.ofReal_mul (mul_nonneg kL hbu)]
theorem mY {F : ℝ × ℝ × ℝ->ℝ≥0∞} (hF : Measurable F)
    (μ ν ρ : Measure ℝ) [SFinite ν] [SFinite ρ] :
    (∫⁻ p,F p ∂μ.prod (ν.prod ρ)) =
      ∫⁻ x,∫⁻ y,∫⁻ z,F (x,y,z) ∂ρ ∂ν ∂μ:=by
  rw [lintegral_prod _ hF.aemeasurable]
  refine lintegral_congr fun x ↦ lintegral_prod _ ?_
  exact (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable
theorem jz {n u v : ℕ}
    (h : bc n (u,v)) :
    (∫⁻ w,∫⁻ y,∫⁻ z,(if w + y + z ≤ n then ENNReal.ofReal
        (a6 (w + y + z) ^ n * a6 (w + z) ^ u *
          a6 (w + y) ^ v) else 0)
        ∂b0 v ∂b0 u ∂b0 n) ≤
      ENNReal.ofReal ((1 + Real.log n) * cH n u * cH n v /
        ((↑(n - 1).factorial : ℝ) * ↑(u - 1).factorial * ↑(v - 1).factorial)):=by
  let R:=(volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let F (p : ℝ × ℝ × ℝ) : ℝ≥0∞:=
    if p.1 + p.2.1 + p.2.2 ≤ n then ENNReal.ofReal
      (a6 (p.1 + p.2.1 + p.2.2) ^ n * a6 (p.1 + p.2.2) ^ u *
        a6 (p.1 + p.2.1) ^ v) else 0
  let G (p : ℝ × ℝ × ℝ) : ℝ≥0∞:=
    if p.1 + (p.2.1 + p.2.2) ≤ n then ENNReal.ofReal
      (b9 n u v p.1 p.2.1 p.2.2) else 0
  let D (k : ℕ) (s : ℝ) : ℝ:=s ^ (k - 1) / ↑(k - 1).factorial
  let ρ (k : ℕ) (s : ℝ) : ℝ≥0∞:=ENNReal.ofReal (D k s)
  let H (p : ℝ × ℝ × ℝ) : ℝ≥0∞:=ρ n p.1 * (ρ u p.2.1 * ρ v p.2.2)
  let C : ℝ:=((↑(n - 1).factorial : ℝ) * ↑(u - 1).factorial * ↑(v - 1).factorial)⁻¹
  have hC : 0 ≤ C:=by dsimp [C]; positivity
  have hF : Measurable F:=by
    dsimp [F]
    refine Measurable.ite (measurableSet_le (by fun_prop) measurable_const) ?_ measurable_const
    unfold a6
    fun_prop
  have hG : Measurable G:=by
    dsimp [G]
    refine Measurable.ite (measurableSet_le (by fun_prop) measurable_const) ?_ measurable_const
    unfold b9 a6
    fun_prop
  have hρ (k : ℕ) : Measurable (ρ k):=by
    dsimp [ρ,D]
    fun_prop
  have hH : Measurable H:=
    ((hρ n).comp measurable_fst).mul
      (((hρ u).comp (measurable_fst.comp measurable_snd)).mul
        ((hρ v).comp (measurable_snd.comp measurable_snd)))
  have sA :
      (b0 n).prod ((b0 u).prod (b0 v)) =
        (R.prod (R.prod R)).withDensity H:=by
    change (R.withDensity (ρ n)).prod ((R.withDensity (ρ u)).prod (R.withDensity (ρ v))) = _
    have rY : Measurable (fun p : ℝ × ℝ ↦ ρ u p.1 * ρ v p.2):=
      ((hρ u).comp measurable_fst).mul ((hρ v).comp measurable_snd)
    rw [prod_withDensity (hρ u) (hρ v),prod_withDensity (hρ n) rY]
  have hpoint (w y z : ℝ) (hw : 0 < w) (hy : 0 < y) (hz : 0 < z) :
      (H * F) (w,y,z) = ENNReal.ofReal C * G (w,y,z):=by
    by_cases me : w + (y + z) ≤ n
    · have me' : w + y + z ≤ n:=by simpa only [add_assoc] using me
      let P:=a6 (w + y + z) ^ n * a6 (w + z) ^ u *
        a6 (w + y) ^ v
      have hwn : 0 ≤ D n w:=by dsimp [D]; positivity
      have hyn : 0 ≤ D u y:=by dsimp [D]; positivity
      have hzn : 0 ≤ D v z:=by dsimp [D]; positivity
      simp only [Pi.mul_apply,H,F,G,me,me',ite_true]
      change (ENNReal.ofReal (D n w) * (ENNReal.ofReal (D u y) * ENNReal.ofReal (D v z))) *
          ENNReal.ofReal P = ENNReal.ofReal C *
            ENNReal.ofReal (b9 n u v w y z)
      rw [← ENNReal.ofReal_mul hyn,← ENNReal.ofReal_mul hwn,
        ← ENNReal.ofReal_mul (mul_nonneg hwn (mul_nonneg hyn hzn)),← ENNReal.ofReal_mul hC]
      congr 1
      dsimp [D,C,P,b9]
      rw [add_assoc]
      ring
    · have me' : ¬w + y + z ≤ n:=by simpa only [add_assoc] using me
      simp [F,G,me,me']
  change (∫⁻ w,∫⁻ y,∫⁻ z,F (w,y,z) ∂b0 v ∂b0 u
    ∂b0 n) ≤ _
  calc
    _ = ∫⁻ p,F p ∂(b0 n).prod ((b0 u).prod (b0 v)):=
      (mY hF _ _ _).symm
    _ = ∫⁻ p,(H * F) p ∂(R.prod (R.prod R)):=by
      rw [sA,lintegral_withDensity_eq_lintegral_mul _ hH hF]
    _ = ∫⁻ w,∫⁻ y,∫⁻ z,(H * F) (w,y,z) ∂ R ∂ R ∂ R:=by
      exact mY (hH.mul hF) R R R
    _ = ∫⁻ w,∫⁻ y,∫⁻ z,ENNReal.ofReal C * G (w,y,z) ∂ R ∂ R ∂ R:=by
      refine setLIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
      refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      exact setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ hpoint w y z hw hy hz
    _ = ENNReal.ofReal C * (∫⁻ w,∫⁻ y,∫⁻ z,G (w,y,z) ∂ R ∂ R ∂ R):=by
      simp_rw [lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal C * (∫⁻ y,∫⁻ z,∫⁻ w,G (w,y,z) ∂ R ∂ R ∂ R):=by
      rw [lR hG R R R]
    _ ≤ ENNReal.ofReal C *
        ENNReal.ofReal ((1 + Real.log n) * cH n u * cH n v):=by
      gcongr
      exact iH h
    _ = _:=by rw [← ENNReal.ofReal_mul hC,div_eq_inv_mul]
end StepC
end
section
open Equiv Equiv.Perm Finset StableMarriage
open scoped BigOperators ENNReal
namespace StepC
variable {n : ℕ}
structure a5 (μ ν : ztM n) (U V : Fs (Fin n)) : Prop where
  disjoint : Disjoint U V
  union_support : U ∪ V = (ar μ ν).support
  preserves_left : ∀ i,ar μ ν i ∈ U ↔ i ∈ U
  preserves_right : ∀ i,ar μ ν i ∈ V ↔ i ∈ V
namespace a5
variable {μ ν : ztM n} {U V : Fs (Fin n)}
def leftPerm (h : a5 μ ν U V) : Perm U:=
  (ar μ ν).subtypePerm h.preserves_left
def rightPerm (h : a5 μ ν U V) : Perm V:=
  (ar μ ν).subtypePerm h.preserves_right
theorem leftPerm_apply_ne (h : a5 μ ν U V) (i : U) :
    h.leftPerm i ≠ i:=by
  intro he
  apply mem_support.mp (h.union_support ▸ mem_union_left V i.property)
  exact congrArg Subtype.val he
theorem rightPerm_apply_ne (h : a5 μ ν U V) (i : V) :
    h.rightPerm i ≠ i:=by
  intro he
  apply mem_support.mp (h.union_support ▸ mem_union_right U i.property)
  exact congrArg Subtype.val he
end a5
abbrev js (n u v : ℕ):=
  Σ U : ↥((univ : Fs (Fin n)).powersetCard u),↥(U.valᶜ.powersetCard v)
theorem op (n u v : ℕ) :
    Nat.card (js n u v) = n.choose u * (n - u).choose v:=by
  rw [Nat.card_sigma]
  have nb (U : ↥((univ : Fs (Fin n)).powersetCard u)) : U.val.card = u:=
    (mem_powersetCard.mp U.property).2
  simp only [Nat.card_eq_finsetCard,card_powersetCard,card_compl,Fintype.card_fin,nb,
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
  rfl
abbrev bw (k : ℕ) (P : Ms ℕ->Prop):=
  {f : Perm (Fin k) // (∀ i,f i ≠ i) /\ P f.cycleType}
abbrev bz (n u v : ℕ) (P Q : Ms ℕ->Prop):=
  {z : (ztM n × ztM n) × (Fs (Fin n) × Fs (Fin n)) //
    ∃ h : a5 z.1.1 z.1.2 z.2.1 z.2.2,
      z.2.1.card = u /\ z.2.2.card = v /\ P h.leftPerm.cycleType /\ Q h.rightPerm.cycleType}
noncomputable def relabelOrientationSide {k : ℕ} {S : Fs (Fin n)}
    (hS : S.card = k) : Fin k ≃ S:=
  Fintype.equivOfCardEq (by simp [hS])
theorem kx {S : Fs (Fin n)} (p : Perm S) :
    p.ofSubtype.cycleType = p.cycleType:=
  cycleType_ofSubtype (g:=p)
theorem mS {k : ℕ} {S : Fs (Fin n)}
    (e : Fin k ≃ S) (p : Perm S) : (e.permCongr.symm p).cycleType = p.cycleType:=by
  rw [← cycleType_extendDomain e]
  change (ofSubtype (e.permCongr (e.permCongr.symm p))).cycleType = _
  rw [e.permCongr.apply_symm_apply,kx]
theorem nn {k : ℕ} {S : Fs (Fin n)}
    (e : Fin k ≃ S) {p : Perm S} (hp : ∀ i,p i ≠ i) (j : Fin k) :
    e.permCongr.symm p j ≠ j:=by
  intro he
  apply hp (e j)
  simpa only [Equiv.permCongr_symm_apply,Equiv.apply_symm_apply] using congrArg e he
noncomputable def labeledOrientationPairsEmbedding (n u v : ℕ) (P Q : Ms ℕ->Prop) :
    bz n u v P Q ↪
      ztM n × js n u v ×
        bw u P × bw v Q:=by
  let encode (z : bz n u v P Q) :
      ztM n × js n u v ×
        bw u P × bw v Q:=by
    let h:=z.property.choose
    have hU:=z.property.choose_spec.1
    have hV:=z.property.choose_spec.2.1
    have hP:=z.property.choose_spec.2.2.1
    have hQ:=z.property.choose_spec.2.2.2
    let eU:=relabelOrientationSide hU
    let eV:=relabelOrientationSide hV
    exact ⟨z.val.1.1,⟨⟨z.val.2.1,mem_powersetCard.mpr ⟨subset_univ _,hU⟩⟩,
      ⟨z.val.2.2,mem_powersetCard.mpr
        ⟨fun _ hi ↦ mem_compl.mpr fun hU' ↦ disjoint_left.mp h.disjoint hU' hi,hV⟩⟩⟩,
      ⟨eU.permCongr.symm h.leftPerm,nn eU h.leftPerm_apply_ne,
        (mS eU h.leftPerm).symm ▸ hP⟩,
      ⟨eV.permCongr.symm h.rightPerm,nn eV h.rightPerm_apply_ne,
        (mS eV h.rightPerm).symm ▸ hQ⟩⟩
  refine ⟨encode,?_⟩
  rintro ⟨⟨⟨μ,ν⟩,U,V⟩,hz⟩ ⟨⟨⟨μ',ν'⟩,U',V'⟩,hw⟩ he
  have hμ : μ = μ':=congrArg (fun z ↦ z.1) he
  have hU : U = U':=congrArg (fun z ↦ z.2.1.1.val) he
  have hV : V = V':=congrArg (fun z ↦ z.2.1.2.val) he
  subst μ' U' V'
  have qv : hz.choose.leftPerm = hw.choose.leftPerm:=by
    have hp:=congrArg (fun z ↦ z.2.2.1.val) he
    exact (relabelOrientationSide hz.choose_spec.1).permCongr.symm.injective hp
  have qe : hz.choose.rightPerm = hw.choose.rightPerm:=by
    have hp:=congrArg (fun z ↦ z.2.2.2.val) he
    exact (relabelOrientationSide hz.choose_spec.2.1).permCongr.symm.injective hp
  have hrel : ar μ ν = ar μ ν':=by
    apply Equiv.ext
    intro i
    by_cases hiU : i ∈ U
    · exact congrArg (fun f : Perm U ↦ (f ⟨i,hiU⟩).val) qv
    by_cases hiV : i ∈ V
    · exact congrArg (fun f : Perm V ↦ (f ⟨i,hiV⟩).val) qe
    have hi : i ∉ U ∪ V:=fun h ↦ (mem_union.mp h).elim hiU hiV
    exact (notMem_support.mp (hz.choose.union_support ▸ hi)).trans
      (notMem_support.mp (hw.choose.union_support ▸ hi)).symm
  have hνsymm : ν.symm = ν'.symm:=by
    apply Equiv.ext
    intro i
    simpa only [ar,Equiv.trans_apply,Equiv.apply_symm_apply] using
      congrArg (fun f : ztM n ↦ f (μ.symm i)) hrel
  have hν : ν = ν':=congrArg Equiv.symm hνsymm
  exact Subtype.ext (congrArg (fun m ↦ ((μ,m),U,V)) hν)
theorem mR (n u v : ℕ) (P Q : Ms ℕ->Prop) :
    Nat.card (bz n u v P Q) ≤
      n.factorial * (n.choose u * (n - u).choose v) *
        (Nat.card (bw u P) * Nat.card (bw v Q)):=by
  have h:=Nat.card_le_card_of_injective _ (labeledOrientationPairsEmbedding n u v P Q).injective
  refine h.trans_eq ?_
  rw [Nat.card_prod,Nat.card_prod,Nat.card_prod,op,
    Nat.card_eq_fintype_card (α:=ztM n)]
  simp only [ztM,Fintype.card_perm,Fintype.card_fin,mul_assoc]
theorem lW {n u v : ℕ} :
    (n.choose u * (n - u).choose v) * u.factorial * v.factorial =
      n.descFactorial (u + v):=by
  calc
    _ = ((n - u).choose v * v.factorial) * (n.choose u * u.factorial):=by ring
    _ = (n - u).descFactorial v * n.descFactorial u:=by
      simp only [Nat.descFactorial_eq_factorial_mul_choose,mul_comm]
    _ = _:=by
      simpa only [Nat.add_sub_cancel_left] using
        (Nat.descFactorial_mul_descFactorial (n:=n) (Nat.le_add_right u v))
theorem lf {n u v : ℕ} (h : u + v ≤ n)
    (P Q : Ms ℕ->Prop) :
    (Nat.card (bz n u v P Q) : ℝ) ≤
      ((n.factorial : ℝ) ^ 2 / (n - u - v).factorial) *
        ((Nat.card (bw u P) : ℝ) / u.factorial) *
          ((Nat.card (bw v Q) : ℝ) / v.factorial):=by
  have hdesc : (n.factorial : ℝ) / (n - u - v).factorial =
      (n.descFactorial (u + v) : ℝ):=by
    apply (div_eq_iff (by positivity)).mpr
    rw [← Nat.sub_add_eq,mul_comm]
    exact_mod_cast (Nat.factorial_mul_descFactorial h).symm
  have hc : (n.choose u : ℝ) * (n - u).choose v * u.factorial * v.factorial =
      (n.descFactorial (u + v) : ℝ):=by exact_mod_cast lW
  calc
    _ ≤ (n.factorial : ℝ) * ((n.choose u : ℝ) * (n - u).choose v) *
        ((Nat.card (bw u P) : ℝ) *
          Nat.card (bw v Q)):=by
      exact_mod_cast mR n u v P Q
    _ = _:=by
      rw [pow_two,mul_div_assoc,hdesc,← hc]
      field_simp
noncomputable def e7 (k : ℕ) (P : Ms ℕ->Prop) : ℝ≥0∞:=
  (Nat.card {f : Perm (Fin k) // P f.cycleType} : ℝ≥0∞) / k.factorial
theorem dH {n u v : ℕ} (h : u + v ≤ n)
    (P Q : Ms ℕ->Prop) :
    (Nat.card (bz n u v P Q) : ℝ≥0∞) ≤
      ((n.factorial : ℝ≥0∞) ^ 2 / (n - u - v).factorial) *
        e7 u P * e7 v Q:=by
  let B (k : ℕ) (F : Ms ℕ->Prop):=Nat.card {f : Perm (Fin k) // F f.cycleType}
  have hB (k : ℕ) (F : Ms ℕ->Prop) : Nat.card (bw k F) ≤ B k F:=
    Nat.card_le_card_of_injective (fun f : bw k F ↦ ⟨f.val,f.property.2⟩)
      (fun _ _ he ↦ Subtype.ext (congrArg (fun f : {f : Perm (Fin k) // F f.cycleType} ↦ f.val) he))
  have hr:=lf h P Q
  have ht : (Nat.card (bz n u v P Q) : ℝ) ≤
      ((n.factorial : ℝ) ^ 2 / (n - u - v).factorial) *
        ((B u P : ℝ) / u.factorial) * ((B v Q : ℝ) / v.factorial):=by
    refine hr.trans ?_
    gcongr
    · exact_mod_cast hB u P
    · exact_mod_cast hB v Q
  have he:=ENNReal.ofReal_le_ofReal ht
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow (by positivity)] at he
  simpa only [ENNReal.ofReal_natCast,e7,B] using he
@[simp] theorem orientationCycleTypeFraction_true (k : ℕ) :
    e7 k (fun _ ↦ True) = 1:=by
  unfold e7
  have e : {f : Perm (Fin k) // True} ≃ Perm (Fin k):=
    Equiv.subtypeUnivEquiv (fun _ ↦ trivial)
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
  exact ENNReal.div_self (by positivity) (ENNReal.natCast_ne_top _)
theorem eB {n u v : ℕ} (h : u + v ≤ n) :
    (Nat.card (bz n u v (fun _ ↦ True) (fun _ ↦ True)) : ℝ≥0∞) ≤
      (n.factorial : ℝ≥0∞) ^ 2 / (n - u - v).factorial:=by
  simpa only [orientationCycleTypeFraction_true,mul_one] using
    dH h (fun _ ↦ True) (fun _ ↦ True)
theorem iu {p : ztP n} {μ ν : ztM n}
    (hν : IsStable p ν) {i : Fin n} (hi : i ∈ aA p ν μ) :
    p.womanRank (μ i) (ν.symm (μ i)) < p.womanRank (μ i) i:=by
  have hm:=(mem_filter.mp hi).2
  have hne : ν i ≠ μ i:=fun h ↦ hm.ne (congrArg (p.manRank i) h).symm
  have hj : ν.symm (μ i) ≠ i:=fun h ↦ hne (ν.symm_apply_eq.mp h).symm
  refine lt_of_le_of_ne (le_of_not_gt ?_) ((p.womanRank (μ i)).injective.ne hj)
  exact fun h ↦ hν i (μ i) ⟨hne,hm,h⟩
theorem eG {p : ztP n} {μ ν : ztM n}
    (hμ : IsStable p μ) (hν : IsStable p ν) {i : Fin n} (hi : i ∈ aA p ν μ) :
    ar μ ν i ∈ aA p ν μ:=by
  let j:=ν.symm (μ i)
  have hνj : ν j = μ i:=ν.apply_symm_apply _
  have hw : p.womanRank (μ i) j < p.womanRank (μ i) i:=
    iu hν hi
  have hμj : μ j ≠ ν j:=by
    intro h
    have hj : j = i:=μ.injective (h.trans hνj)
    exact hw.ne (congrArg (p.womanRank (μ i)) hj)
  refine mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (le_of_not_gt ?_)
    ((p.manRank j).injective.ne hμj)⟩
  intro h
  exact hμ j (μ i) ⟨fun h' ↦ hμj (h'.trans hνj.symm),hνj ▸ h,
    by simpa only [Equiv.symm_apply_apply] using hw⟩
theorem jV (f : ztM n) (S : Fs (Fin n))
    (hf : ∀ i ∈ S,f i ∈ S) (i : Fin n) : f i ∈ S ↔ i ∈ S:=by
  have he : S.image f = S:=eq_of_subset_of_card_le (by
    intro j hj
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hj
    exact hf k hk) ((card_image_of_injective S f.injective).ge)
  refine ⟨fun h ↦ ?_,hf i⟩
  obtain ⟨k,hk,heq⟩:=mem_image.mp (he.symm ▸ h)
  exact f.injective heq ▸ hk
theorem gS {p : ztP n} {μ ν : ztM n}
    (hμ : IsStable p μ) (hν : IsStable p ν) :
    a5 μ ν (aA p μ ν) (aA p ν μ):=by
  have qe:=jV (ar μ ν) (aA p ν μ)
    (fun _ hi ↦ eG hμ hν hi)
  have qv':=jV (ar ν μ) (aA p μ ν)
    (fun _ hi ↦ eG hν hμ hi)
  refine ⟨lv p μ ν,eN p μ ν,?_,qe⟩
  intro i
  have hi:=qv' (ar μ ν i)
  have he : ar ν μ (ar μ ν i) = i:=by
    simp only [ar,Equiv.trans_apply,Equiv.apply_symm_apply,
      Equiv.symm_apply_apply]
  rw [he] at hi
  exact hi.symm
theorem a5.cycleFactorsFinset_ofSubtype_leftPerm
    {μ ν : ztM n} {U V : Fs (Fin n)} (h : a5 μ ν U V) :
    h.leftPerm.ofSubtype.cycleFactorsFinset =
      (ar μ ν).cycleFactorsFinset.filter fun c ↦ c.support ⊆ U:=by
  classical
  let f:=ar μ ν
  let g:=h.leftPerm.ofSubtype
  have fj : g.support ⊆ U:=by
    intro i hi
    by_contra hn
    exact mem_support.mp hi (ofSubtype_apply_of_not_mem h.leftPerm hn)
  have oF (i : Fin n) (hi : i ∈ U) : g i = f i:=
    ofSubtype_apply_of_mem h.leftPerm hi
  ext c
  rw [mem_filter]
  constructor
  · intro hc
    have hcu:=(mem_cycleFactorsFinset_support_le hc).trans fj
    obtain ⟨qB,hcg⟩:=mem_cycleFactorsFinset_iff.mp hc
    exact ⟨mem_cycleFactorsFinset_iff.mpr ⟨qB,fun i hi ↦
      (hcg i hi).trans (oF i (hcu hi))⟩,hcu⟩
  · rintro ⟨hc,hcu⟩
    obtain ⟨qB,hcf⟩:=mem_cycleFactorsFinset_iff.mp hc
    exact mem_cycleFactorsFinset_iff.mpr ⟨qB,fun i hi ↦
      (hcf i hi).trans (oF i (hcu hi)).symm⟩
theorem gt
    {p : ztP n} {μ ν : ztM n} (L : ℕ)
    (h : a5 μ ν (aA p μ ν) (aA p ν μ)) :
    (cC p μ ν L).card = bk L h.leftPerm:=by
  unfold bk
  rw [← kx h.leftPerm]
  simp only [Equiv.Perm.cycleType,Multiset.filter_map,Multiset.card_map]
  change (cC p μ ν L).card =
    (h.leftPerm.ofSubtype.cycleFactorsFinset.filter (fun c ↦ c.support.card ≤ L)).card
  rw [h.cycleFactorsFinset_ofSubtype_leftPerm,filter_filter]
  apply congrArg Finset.card
  ext c
  simp only [cC,mem_filter]
def co (L : ℕ) (T : Ms ℕ) : Prop:=
  (((T.filter (· ≤ L)).card : ℕ) : ℝ) < (9 / 10 : ℝ) * Real.log (L : ℝ)
theorem jm
    {p : ztP n} {μ ν : ztM n} (L : ℕ)
    (h : a5 μ ν (aA p μ ν) (aA p ν μ)) :
    co L h.leftPerm.cycleType ↔
      ((cC p μ ν L).card : ℝ) < (9 / 10 : ℝ) * Real.log (L : ℝ):=by
  rw [gt L h]
  rfl
open scoped Classical in
theorem oH {α : Type*} [Fintype α] [Nonempty α]
    (C : α->ℕ) {H T : ℝ} (hT : T < H)
    (hmean : (∑ i,(C i : ℝ)) = (Fintype.card α : ℝ) * H)
    (pz : (∑ i,(C i : ℝ) * ((C i : ℝ) - 1)) ≤ (Fintype.card α : ℝ) * H ^ 2) :
    ((univ.filter (fun i ↦ (C i : ℝ) < T)).card : ℝ) / (Fintype.card α : ℝ) ≤
      H / (H - T) ^ 2:=by
  let S:=univ.filter (fun i ↦ (C i : ℝ) < T)
  have hs : (∑ i,((C i : ℝ) - H) ^ 2) ≤ (Fintype.card α : ℝ) * H:=by
    calc
      _ = ∑ i,((C i : ℝ) * ((C i : ℝ) - 1) + (C i : ℝ) -
          2 * H * (C i : ℝ) + H ^ 2):=sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i,(C i : ℝ) * ((C i : ℝ) - 1)) + (∑ i,(C i : ℝ)) -
          2 * H * (∑ i,(C i : ℝ)) + (Fintype.card α : ℝ) * H ^ 2:=by
        simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
      _ ≤ _:=by rw [hmean]; nlinarith only [pz]
  have ht : (S.card : ℝ) * (H - T) ^ 2 ≤ (Fintype.card α : ℝ) * H:=by
    calc
      _ = ∑ i ∈ S,(H - T) ^ 2:=by simp only [sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ S,((C i : ℝ) - H) ^ 2:=by
        refine sum_le_sum fun i hi ↦ ?_
        have hci:=(mem_filter.mp hi).2
        rw [show ((C i : ℝ) - H) ^ 2 = (H - (C i : ℝ)) ^ 2 by ring]
        exact pow_le_pow_left₀ (sub_nonneg.mpr hT.le) (sub_le_sub_left hci.le H) 2
      _ ≤ ∑ i,((C i : ℝ) - H) ^ 2:=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
      _ ≤ _:=hs
  have hc : 0 < (Fintype.card α : ℝ):=by exact_mod_cast Fintype.card_pos
  exact (div_le_div_iff₀ hc (pow_pos (sub_pos.mpr hT) _)).mpr (by simpa [mul_comm] using ht)
theorem mb {k L : ℕ} (hL : 2 ≤ L) (hk : L ≤ k) :
    Real.log (L : ℝ) - 1 ≤ ∑ j ∈ Icc 2 (min L k),(1 : ℝ) / j:=by
  have h₁ : 1 ∈ Icc 1 L:=mem_Icc.mpr ⟨le_rfl,by omega⟩
  have he : (Icc 1 L).erase 1 = Icc 2 L:=by
    ext j
    simp only [mem_erase,mem_Icc]
    omega
  have hh:=log_le_harmonic_floor (L : ℝ) (by positivity)
  rw [Nat.floor_natCast] at hh
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  rw [← sum_erase_add (Icc 1 L) (fun j ↦ (j : ℝ)⁻¹) h₁,he,Nat.cast_one,inv_one] at hh
  rw [min_eq_left hk]
  simpa only [one_div] using (sub_le_iff_le_add.mpr hh)
theorem jD {k L : ℕ} (hL : 2 ≤ L) (hk : L ≤ k)
    (kL : 100 ≤ Real.log (L : ℝ)) :
    e7 k (co L) ≤
      ENNReal.ofReal (400 / Real.log (L : ℝ)):=by
  classical
  let H:=∑ j ∈ Icc 2 (min L k),(1 : ℝ) / j
  let ell:=Real.log (L : ℝ)
  let T:=(9 / 10 : ℝ) * ell
  have hl : 0 < ell:=by linarith
  have hHlo : ell - 1 ≤ H:=mb hL hk
  have hHhi : H ≤ ell:=oN k L hL
  have hgap : ell / 20 ≤ H - T:=by dsimp [T]; linarith
  have hT : T < H:=by linarith
  have hc : Fintype.card (Perm (Fin k)) = k.factorial:=by rw [Fintype.card_perm,Fintype.card_fin]
  have h:=oH (bk L) hT
    (by rw [hc]; exact qk k L)
    (by rw [hc]; exact lA k L)
  rw [hc] at h
  have nj : H / (H - T) ^ 2 ≤ 400 / ell:=calc
    _ ≤ ell / (H - T) ^ 2:=
      div_le_div_of_nonneg_right hHhi (sq_nonneg _)
    _ ≤ ell / (ell / 20) ^ 2:=
      div_le_div_of_nonneg_left hl.le (by positivity)
        (pow_le_pow_left₀ (by positivity) hgap 2)
    _ = _:=by field_simp; ring
  have hb:=ENNReal.ofReal_le_ofReal (h.trans nj)
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast] at hb
  unfold e7
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [ENNReal.ofReal_natCast,co,bk,T,ell] at hb ⊢
  exact hb
theorem gc {n u v L : ℕ} (h : u + v ≤ n)
    (hL : 2 ≤ L) (hu : L ≤ u) (kL : 100 ≤ Real.log (L : ℝ)) :
    (Nat.card (bz n u v (co L) (fun _ ↦ True)) :
      ℝ≥0∞) ≤ ((n.factorial : ℝ≥0∞) ^ 2 / (n - u - v).factorial) *
        ENNReal.ofReal (400 / Real.log (L : ℝ)):=by
  have hc:=dH h
    (co L) (fun _ ↦ True)
  rw [orientationCycleTypeFraction_true,mul_one] at hc
  exact hc.trans (mul_le_mul_right (jD hL hu kL) _)
end StepC
end
section
open MeasureTheory Set StableMarriage
open scoped ENNReal
namespace StepC
noncomputable def de (n u v : ℕ) : ℝ:=
  Real.exp 72 * ((1 + Real.log n) * cH n u * cH n v /
    ((↑(n - 1).factorial : ℝ) * ↑(u - 1).factorial * ↑(v - 1).factorial))
theorem eK
    {n u v : ℕ} (h : bc n (u,v)) (μ ν : ztM n) (A : Fs (Fin n))
    (hu : (aN μ ν A).card = u)
    (hv : (aN μ ν (Finset.univ \ A)).card = v) :
    aE n (bT μ ν A (A.image μ)) ≤
      ENNReal.ofReal (de n u v):=by
  have hn : 0 < n:=by have:=h.1; have:=h.2.2; omega
  have hu₀ : 0 < u:=by have:=h.1; omega
  have hv₀ : 0 < v:=by have:=h.2.1; omega
  have hp:=fJ μ ν A hu hv hn hu₀ hv₀
  rw [jA] at hp
  refine hp.trans ?_
  rw [de,ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul_right
    (by simpa only [a6] using jz h) _
theorem iX {n : ℕ} {μ ν : ztM n}
    {U V : Fs (Fin n)} (hUV : a5 μ ν U V) :
    aN ν μ U = U /\
      aN ν μ (Finset.univ \ U) = V:=by
  have hm (i : Fin n) : ν i ≠ μ i ↔ i ∈ U \/ i ∈ V:=by
    rw [← Finset.mem_union,hUV.union_support]
    simp only [ar,Equiv.Perm.mem_support,Equiv.trans_apply]
    exact ne_comm.trans (not_congr ν.symm_apply_eq).symm
  constructor
  · ext i
    simp only [aN,Finset.mem_filter,hm,and_iff_left_iff_imp]
    exact fun hi ↦ Or.inl hi
  · ext i
    simp only [aN,Finset.mem_filter,Finset.mem_sdiff,
      Finset.mem_univ,true_and,hm]
    exact ⟨fun ⟨hi,h⟩ ↦ h.resolve_left hi,
      fun hi ↦ ⟨fun hj ↦ Finset.disjoint_left.mp hUV.disjoint hj hi,Or.inr hi⟩⟩
theorem dm {n u v : ℕ}
    {μ ν : ztM n} {U V : Fs (Fin n)}
    (h : bc n (u,v)) (hUV : a5 μ ν U V)
    (hu : U.card = u) (hv : V.card = v)
    {E : Set (aa n)}
    (hE : ∀ᵐ x ∂aE n,x ∈ E->
      aG x μ /\ aG x ν /\
        U = aA (au x) μ ν) :
    aE n E ≤ ENNReal.ofReal (de n u v):=by
  have fj : aE n E ≤
      aE n (bT ν μ U (U.image ν)):=by
    apply measure_mono_ae
    filter_upwards [dX n,hE] with x hx hs he
    obtain ⟨hμ,hν,hU⟩:=hs he
    exact (ly hν hμ hx U
      (fun m _ ↦ hU ▸ eT hx μ ν m)).1
  exact fj.trans (eK
    h ν μ U ((congrArg Finset.card (iX hUV).1).trans hu)
    ((congrArg Finset.card (iX hUV).2).trans hv))
theorem jB {n u v : ℕ}
    (h : bc n (u,v)) :
    ((n.factorial : ℝ) ^ 2 / ↑(n - u - v).factorial) * de n u v =
      Real.exp 72 * (1 + Real.log n) * a3 n (u,v):=by
  rw [kc h,de]
  ring
end StepC
end
section
open Filter MeasureTheory Set StableMarriage
open scoped ENNReal
namespace StepC
variable {n : ℕ} {μ ν : ztM n}
def gw (U : Fs (Fin n)) :
    Set (ag μ ν):=
  {d | (∀ i,if i ∈ U then ai d i ≤ ax d i
      else ax d i ≤ ai d i) /\
    (n : ℝ) ^ (1 / 10 : ℝ) ≤ cg d /\
    (∀ i,eF d i ≤ d1 n) /\
    ∀ i,ai d i ≤ dT n}
theorem lo (U : Fs (Fin n)) :
    MeasurableSet (gw (μ:=μ) (ν:=ν) U):=by
  have hR (i : Fin n) : Measurable (fun d : ag μ ν ↦
      ai d i):=by unfold ai; fun_prop
  have hL (i : Fin n) : Measurable (fun d : ag μ ν ↦
      ax d i):=by unfold ax; fun_prop
  have hOrder : MeasurableSet {d : ag μ ν | ∀ i,
      if i ∈ U then ai d i ≤ ax d i
      else ax d i ≤ ai d i}:=by
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i ∈ U
    · simpa only [hi,ite_true] using measurableSet_le (hR i) (hL i)
    · simpa only [hi,ite_false] using measurableSet_le (hL i) (hR i)
  have hWeight : MeasurableSet {d : ag μ ν |
      ∀ i,eF d i ≤ d1 n}:=by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le (mw μ ν i) measurable_const
  have hMale : MeasurableSet {d : ag μ ν |
      ∀ i,ai d i ≤ dT n}:=by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (hR i) measurable_const
  exact hOrder.inter ((measurableSet_le measurable_const
    (fL μ ν)).inter (hWeight.inter hMale))
theorem mI {x : aa n} {U : Fs (Fin n)}
    (ht : ∀ row,Function.Injective (x row))
    (hU : U = aA (au x) μ ν)
    (hs : aT x ν) :
    (aj μ ν x).1 ∈ gw U:=by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have hi:=eT ht μ ν i
    rw [← hU] at hi
    by_cases hm : i ∈ U
    · simp only [hm,ite_true,jointManSpouseScoreRight_split,jointManSpouseScoreLeft_split]
      exact (hi.mp hm).le
    · simp only [hm,ite_false,jointManSpouseScoreRight_split,jointManSpouseScoreLeft_split]
      exact le_of_not_gt (fun he ↦ hm (hi.mpr he))
  · rw [jointBackgroundFemaleTotal_split]
    exact hs.1
  · intro i
    rw [jointBackgroundWeight_split]
    exact hs.2.2.1 (ν i)
  · intro i
    rw [jointManSpouseScoreRight_split]
    exact hs.2.2.2 i
theorem gY {x : aa n}
    {U V : Fs (Fin n)} (hUV : a5 μ ν U V)
    (ht : ∀ row,Function.Injective (x row))
    (hs : (aj μ ν x).1 ∈ gw U) :
    U = aA (au x) μ ν:=by
  ext i
  rw [eT ht μ ν i]
  have hi:=hs.1 i
  simp only [jointManSpouseScoreRight_split,jointManSpouseScoreLeft_split] at hi
  by_cases hm : i ∈ U
  · have hne : ν i ≠ μ i:=by
      have hh:=Equiv.Perm.mem_support.mp
        (hUV.union_support ▸ Finset.mem_union.mpr (Or.inl hm))
      exact Ne.symm ((not_congr ν.symm_apply_eq).mp (show ν.symm (μ i) ≠ i from hh))
    rw [if_pos hm] at hi
    exact iff_of_true hm (lt_of_le_of_ne hi fun he ↦ hne (ht (.inl i) he))
  · rw [if_neg hm] at hi
    exact iff_of_false hm (not_lt_of_ge hi)
theorem ey
    {L : ℕ} (hn : 0 < n) (hbudget : a8 n L)
    {μ ν : ztM n} {U V : Fs (Fin n)}
    (hUV : a5 μ ν U V)
    (hValid : bc n (U.card,V.card))
    (rT : dO n L (U.card,V.card))
    {E : Set (aa n)}
    (hE : ∀ᵐ x ∂aE n,x ∈ E->aG x μ /\ aG x ν /\
      U = aA (au x) μ ν /\ aT x ν) :
    aE n (E ∩ bh μ ν L) ≤
      ENNReal.ofReal (1200 / Real.log (L : ℝ)) *
        ENNReal.ofReal (de n U.card V.card):=by
  let D:=gw (μ:=μ) (ν:=ν) U
  let A : Set (aa n):=
    {x | aG x μ /\ aG x ν /\ (aj μ ν x).1 ∈ D}
  have hC : ((ca μ ν)ᶜ.card : ℝ) ≤
      2 * n / (Real.log n) ^ 3:=by
    rw [ca,kz,← hUV.union_support,
      Finset.card_union_of_disjoint hUV.disjoint,Nat.cast_add]
    simpa only [two_mul,add_div] using add_le_add rT.2.2.1 rT.2.2.2
  have hGeom : ∀ᵐ d ∂b8 μ ν,d ∈ D->
      e3 d L (dT n):=by
    filter_upwards [gN μ ν] with d hd hD
    have hY:=(Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (1 / 10 : ℝ)).trans_le hD.2.1
    exact ⟨hY,hD.2.2.2,hbudget.arc _ hD.2.1,
      (gZ _ _ hC
        (jC d hd.2.2.2 hY)
        (kQ d hY) hD.2.2.1).trans hbudget.label⟩
  have hX : 0 ≤ dT n:=by unfold dT; positivity
  have hA : aE n A ≤
      ENNReal.ofReal (de n U.card V.card):=by
    apply dm hValid hUV rfl rfl
    filter_upwards [dX n] with x ht hx
    exact ⟨hx.1,hx.2.1,gY hUV ht hx.2.2⟩
  calc
    _ ≤ aE n (A ∩ bh μ ν L):=by
      apply measure_mono_ae
      filter_upwards [dX n,hE] with x ht hEx hx
      obtain ⟨hμ,hν,hU,hs⟩:=hEx hx.1
      exact ⟨⟨hμ,hν,mI ht hU hs⟩,hx.2⟩
    _ ≤ ENNReal.ofReal (1200 / Real.log (L : ℝ)) *
          aE n A:=
      fA μ ν hbudget.cutoff_two
        hbudget.log_cutoff hX
        (lo U) hGeom
    _ ≤ _:=mul_le_mul_right hA _
end StepC
end
section
open Filter Finset MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepC
variable {n : ℕ}
abbrev bP (n : ℕ):=
  (ztM n × ztM n) × (Fs (Fin n) × Fs (Fin n))
noncomputable def ek (x : aa n) (μ ν : ztM n) :
    Fs (Fin n) × Fs (Fin n):=
  (aA (au x) μ ν,aA (au x) ν μ)
noncomputable def ez (x : aa n) (μ ν : ztM n) : ℕ × ℕ:=
  ((ek x μ ν).1.card,(ek x μ ν).2.card)
theorem jj (μ ν : ztM n)
    (uv : Fs (Fin n) × Fs (Fin n)) :
    MeasurableSet {x : aa n | ek x μ ν = uv}:=
  bB n (MeasurableSet.of_discrete :
    MeasurableSet {p : ztP n | (aA p μ ν,aA p ν μ) = uv})
theorem fS (μ ν : ztM n) :
    Measurable (fun x : aa n ↦ ez x μ ν):=
  (Measurable.of_discrete (f:=fun p : ztP n ↦
    ((aA p μ ν).card,(aA p ν μ).card))).comp
      (bB n)
def be (R : aa n->ztM n->ztM n->Prop)
    (z : bP n) : Set (aa n):=
  av R z.1.1 z.1.2 ∩
    {x | ek x z.1.1 z.1.2 = z.2}
theorem bN
    {R : aa n->ztM n->ztM n->Prop}
    {z : bP n} {x : aa n}
    (hx : x ∈ be R z) :
    aG x z.1.1 /\ aG x z.1.2 /\
      z.2.1 = aA (au x) z.1.1 z.1.2 /\
      z.2.2 = aA (au x) z.1.2 z.1.1:=by
  have he : ek x z.1.1 z.1.2 = z.2:=hx.2
  exact ⟨hx.1.1,hx.1.2.1,(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩
noncomputable def c1 (R : aa n->ztM n->ztM n->Prop)
    (s : ℕ × ℕ) : ℝ≥0∞:=
  ∑ μ : ztM n,∑ ν : ztM n,aE n
    (av R μ ν ∩ {x | ez x μ ν = s})
theorem ea (R : aa n->ztM n->ztM n->Prop)
    (s : ℕ × ℕ) : c1 R s ≠ ⊤:=
  ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _
theorem jW {Ω α : Type*} [MeasurableSpace Ω]
    {m : Measure Ω} {E : Set Ω} {f : Ω->α}
    (hE : MeasurableSet E) (hf : ∀ a,MeasurableSet {x | f x = a}) (s : Fs α)
    (hc : ∀ᵐ x ∂m,x ∈ E->f x ∈ s) :
    m E = ∑ a ∈ s,m (E ∩ {x | f x = a}):=by
  have hu : E =ᵐ[m] ⋃ a ∈ s,E ∩ {x | f x = a}:=by
    filter_upwards [hc] with x hx
    apply propext
    change x ∈ E ↔ x ∈ ⋃ a ∈ s,E ∩ {x | f x = a}
    simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨f x,hx h,h,rfl⟩,fun ⟨_,_,h,_⟩ ↦ h⟩
  rw [measure_congr hu]
  refine measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_left.mpr ?_) fun a _ ↦
    hE.inter (hf a)
  exact fun _ ha hb ↦ hab (ha.2.symm.trans hb.2)
noncomputable def orientationSupportsOfSizes (n : ℕ) (s : ℕ × ℕ) :
    Fs (Fs (Fin n) × Fs (Fin n)):=by
  classical
  exact univ.filter fun uv ↦ (uv.1.card,uv.2.card) = s
noncomputable def g7 (n : ℕ) (s : ℕ × ℕ) :
    Fs (bP n):=
  (univ : Fs (ztM n × ztM n)).product (orientationSupportsOfSizes n s)
theorem iZ {z : bP n} {s : ℕ × ℕ} :
    z ∈ g7 n s ↔ (z.2.1.card,z.2.2.card) = s:=by
  classical
  simp [g7,orientationSupportsOfSizes,product_eq_sprod]
theorem lh
    {R : aa n->ztM n->ztM n->Prop}
    (hR : ∀ μ ν,MeasurableSet {x | R x μ ν}) (s : ℕ × ℕ) :
    c1 R s =
      ∑ z ∈ g7 n s,aE n
        (be R z):=by
  classical
  unfold c1 g7
  rw [product_eq_sprod,sum_product,Fintype.sum_prod_type]
  refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
  let E:=av R μ ν
  let G:={x | ez x μ ν = s}
  let f (x : aa n):=ek x μ ν
  have hmG : MeasurableSet G:=
    (fS μ ν) (measurableSet_singleton s)
  have hc : ∀ᵐ x ∂aE n,x ∈ E ∩ G->f x ∈ orientationSupportsOfSizes n s:=
    Eventually.of_forall fun x hx ↦ mem_filter.mpr ⟨mem_univ _,hx.2⟩
  rw [jW ((bL hR μ ν).inter hmG)
    (jj μ ν) _ hc]
  refine sum_congr rfl fun uv huv ↦ congrArg (aE n) ?_
  have sf:=(mem_filter.mp huv).2
  ext x
  change (x ∈ E /\ x ∈ G) /\ f x = uv ↔ x ∈ E /\ f x = uv
  refine ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,?_⟩,h.2⟩⟩
  exact (congrArg (fun uv : Fs (Fin n) × Fs (Fin n) ↦ (uv.1.card,uv.2.card))
    h.2).trans sf
theorem jG
    (R : aa n->ztM n->ztM n->Prop) (z : bP n) :
    ∀ᵐ x ∂aE n,x ∈ be R z->
      a5 z.1.1 z.1.2 z.2.1 z.2.2:=by
  filter_upwards [dX n] with x ht hx
  have hs : IsStable (au x) z.1.1:=
    (bQ ht _).mpr hx.1.1
  have hs' : IsStable (au x) z.1.2:=
    (bQ ht _).mpr hx.1.2.1
  have h:=gS hs hs'
  have he : ek x z.1.1 z.1.2 = z.2:=hx.2
  change a5 z.1.1 z.1.2
    (ek x z.1.1 z.1.2).1 (ek x z.1.1 z.1.2).2 at h
  rwa [he] at h
noncomputable def g9 (n : ℕ) (s : ℕ × ℕ) (P T : Ms ℕ->Prop) :
    Fs (bP n):=by
  classical
  exact univ.filter fun z ↦
    ∃ h : a5 z.1.1 z.1.2 z.2.1 z.2.2,
      z.2.1.card = s.1 /\ z.2.2.card = s.2 /\ P h.leftPerm.cycleType /\ T h.rightPerm.cycleType
theorem fk {s : ℕ × ℕ} {P T : Ms ℕ->Prop}
    {z : bP n} :
    z ∈ g9 n s P T ↔
      ∃ h : a5 z.1.1 z.1.2 z.2.1 z.2.2,
        z.2.1.card = s.1 /\ z.2.2.card = s.2 /\ P h.leftPerm.cycleType /\ T h.rightPerm.cycleType:=by
  classical
  simp [g9]
theorem oJ (n : ℕ) (s : ℕ × ℕ) (P T : Ms ℕ->Prop) :
    (g9 n s P T).card = Nat.card (bz n s.1 s.2 P T):=by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ fk)
theorem mo
    {R : aa n->ztM n->ztM n->Prop}
    (hR : ∀ μ ν,MeasurableSet {x | R x μ ν}) (s : ℕ × ℕ) (P T : Ms ℕ->Prop)
    (oD : ∀ (z : bP n)
      (h : a5 z.1.1 z.1.2 z.2.1 z.2.2),
      ∀ᵐ x ∂aE n,x ∈ be R z->
        P h.leftPerm.cycleType /\ T h.rightPerm.cycleType) :
    c1 R s = ∑ z ∈ g9 n s P T,
      aE n (be R z):=by
  rw [lh hR]
  symm
  refine sum_subset (fun z hz ↦ ?_) fun z hz pj ↦ ?_
  · obtain ⟨_,hu,hv,_,_⟩:=fk.mp hz
    exact iZ.mpr (Prod.ext hu hv)
  have sf:=iZ.mp hz
  rw [measure_eq_zero_iff_ae_notMem]
  by_cases h : a5 z.1.1 z.1.2 z.2.1 z.2.2
  · filter_upwards [oD z h] with x hx he
    exact pj (fk.mpr
      ⟨h,congrArg Prod.fst sf,congrArg Prod.snd sf,hx he⟩)
  · filter_upwards [jG R z] with x hx he
    exact h (hx he)
theorem fB
    {R : aa n->ztM n->ztM n->Prop}
    (hR : ∀ μ ν,MeasurableSet {x | R x μ ν}) (s : ℕ × ℕ) (P T : Ms ℕ->Prop)
    (oD : ∀ (z : bP n)
      (h : a5 z.1.1 z.1.2 z.2.1 z.2.2),
      ∀ᵐ x ∂aE n,x ∈ be R z->
        P h.leftPerm.cycleType /\ T h.rightPerm.cycleType)
    {U : ℝ≥0∞}
    (hU : ∀ z : bz n s.1 s.2 P T,
      aE n (be R z.val) ≤ U) :
    c1 R s ≤ (Nat.card (bz n s.1 s.2 P T) : ℝ≥0∞) * U:=by
  rw [mo hR s P T oD]
  calc
    _ ≤ ∑ _z ∈ g9 n s P T,U:=
      sum_le_sum fun z hz ↦ hU ⟨z,fk.mp hz⟩
    _ = _:=by rw [sum_const,nsmul_eq_mul,oJ]
theorem gW
    {R : aa n->ztM n->ztM n->Prop} (L : ℕ)
    (hrare : ∀ μ ν : ztM n,∀ᵐ x ∂aE n,
      x ∈ av R μ ν->
        ((cC (au x) μ ν L).card : ℝ) <
          (9 / 10 : ℝ) * Real.log (L : ℝ))
    (z : bP n) (h : a5 z.1.1 z.1.2 z.2.1 z.2.2) :
    ∀ᵐ x ∂aE n,x ∈ be R z->
      co L h.leftPerm.cycleType /\ True:=by
  rcases z with ⟨⟨μ,ν⟩,U,V⟩
  filter_upwards [hrare μ ν] with x hx he
  obtain ⟨_,_,hU,hV⟩:=bN he
  change U = aA (au x) μ ν at hU
  change V = aA (au x) ν μ at hV
  subst U V
  exact ⟨(jm L h).mpr (hx he.1),trivial⟩
theorem pd
    {R R₁ R₂ : aa n->ztM n->ztM n->Prop} (s : ℕ × ℕ)
    (pM : ∀ μ ν : ztM n,∀ᵐ x ∂aE n,
      x ∈ av R μ ν->ez x μ ν = s->
        R₁ x μ ν \/ R₂ x μ ν) :
    c1 R s ≤ c1 R₁ s + c1 R₂ s:=by
  unfold c1
  rw [← sum_add_distrib]
  refine sum_le_sum fun μ _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun ν _ ↦ ?_
  refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
  filter_upwards [pM μ ν] with x hx he
  obtain ⟨he,hs⟩:=he
  rcases hx he hs with h | h
  · exact Or.inl ⟨⟨he.1,he.2.1,he.2.2.1,h⟩,hs⟩
  · exact Or.inr ⟨⟨he.1,he.2.1,he.2.2.1,h⟩,hs⟩
theorem mJ
    {R R₁ R₂ : aa n->ztM n->ztM n->Prop} (s : ℕ × ℕ)
    (pM : ∀ μ ν : ztM n,∀ᵐ x ∂aE n,
      x ∈ av R μ ν->ez x μ ν = s->
        R₁ x μ ν \/ R₂ x μ ν) :
    (c1 R s).toReal ≤ (c1 R₁ s).toReal +
      (c1 R₂ s).toReal:=by
  rw [← ENNReal.toReal_add (ea R₁ s) (ea R₂ s)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ea R₁ s,ea R₂ s⟩)
    (pd s pM)
noncomputable def validPairSizeFinset (n : ℕ) : Fs (ℕ × ℕ):=by
  classical
  exact ((range (n + 1)).product (range (n + 1))).filter (bc n)
@[simp] theorem mem_validPairSizeFinset {s : ℕ × ℕ} :
    s ∈ validPairSizeFinset n ↔ bc n s:=by
  classical
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · intro h
    have hs:=h.2.2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_range.mpr (by omega)⟩,h⟩
theorem gd {α : Type*} {s : Fs α}
    (hs : s.Nonempty) (f : Equiv.Perm s) (hf : ∀ i,f i ≠ i) : 2 ≤ s.card:=by
  obtain ⟨i,hi⟩:=hs
  exact one_lt_card.mpr ⟨(f ⟨i,hi⟩).val,(f ⟨i,hi⟩).property,i,hi,
    fun h ↦ hf _ (Subtype.ext h)⟩
theorem dW {p : ztP n} {μ ν : ztM n}
    (h : ¬ aJ p μ ν) : (aA p μ ν).Nonempty:=by
  by_contra h0
  apply h
  intro m
  exact le_of_not_gt fun hm ↦ h0 ⟨m,mem_filter.mpr ⟨mem_univ _,hm⟩⟩
theorem a5.validPairSizes_of_nonempty {μ ν : ztM n}
    {U V : Fs (Fin n)} (h : a5 μ ν U V)
    (hU : U.Nonempty) (hV : V.Nonempty) : bc n (U.card,V.card):=by
  refine ⟨gd hU h.leftPerm h.leftPerm_apply_ne,
    gd hV h.rightPerm h.rightPerm_apply_ne,?_⟩
  rw [← card_union_of_disjoint h.disjoint,h.union_support]
  exact (card_le_univ _).trans_eq (Fintype.card_fin n)
theorem hZ
    (R : aa n->ztM n->ztM n->Prop) (μ ν : ztM n) :
    ∀ᵐ x ∂aE n,x ∈ av R μ ν->
      bc n (ez x μ ν):=by
  filter_upwards [dX n] with x ht hx
  have h:=gS
    ((bQ ht μ).mpr hx.1)
    ((bQ ht ν).mpr hx.2.1)
  exact h.validPairSizes_of_nonempty
    (dW hx.2.2.1.1)
    (dW hx.2.2.1.2)
theorem nm
    {R : aa n->ztM n->ztM n->Prop}
    (hR : ∀ μ ν,MeasurableSet {x | R x μ ν}) (S : Fs (ℕ × ℕ))
    (hS : ∀ μ ν : ztM n,∀ᵐ x ∂aE n,
      x ∈ av R μ ν->ez x μ ν ∈ S) :
    (∑ μ : ztM n,∑ ν : ztM n,
      aE n (av R μ ν)) =
        ∑ s ∈ S,c1 R s:=by
  let g (μ ν : ztM n) (s : ℕ × ℕ):=
    aE n (av R μ ν ∩
      {x | ez x μ ν = s})
  calc
    _ = ∑ μ : ztM n,∑ ν : ztM n,∑ s ∈ S,g μ ν s:=by
      refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
      exact jW (bL hR μ ν)
        (fun s ↦ (fS μ ν) (measurableSet_singleton s))
        S (hS μ ν)
    _ = ∑ μ : ztM n,∑ s ∈ S,∑ ν : ztM n,g μ ν s:=
      sum_congr rfl fun _ _ ↦ sum_comm
    _ = _:=sum_comm
theorem lD
    {R : aa n->ztM n->ztM n->Prop}
    (hR : ∀ μ ν,MeasurableSet {x | R x μ ν}) (S : Fs (ℕ × ℕ))
    (hS : ∀ μ ν : ztM n,∀ᵐ x ∂aE n,
      x ∈ av R μ ν->ez x μ ν ∈ S) :
    (∑ μ : ztM n,∑ ν : ztM n,
      (aE n).real (av R μ ν)) =
        ∑ s ∈ S,(c1 R s).toReal:=by
  have h:=congrArg ENNReal.toReal (nm hR S hS)
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _),
    ENNReal.toReal_sum (fun s _ ↦ ea R s)] at h
  simp_rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)] at h
  exact h
theorem iT
    {R : aa n->ztM n->ztM n->Prop}
    (hR : ∀ μ ν,MeasurableSet {x | R x μ ν}) :
    (∑ μ : ztM n,∑ ν : ztM n,
      (aE n).real (av R μ ν)) =
        ∑ s ∈ validPairSizeFinset n,(c1 R s).toReal:=
  lD hR _ fun μ ν ↦
    (hZ R μ ν).mono fun _ hx he ↦
      mem_validPairSizeFinset.mpr (hx he)
end StepC
end
section
open Filter MeasureTheory Set StableMarriage
open scoped ENNReal
namespace StepC
variable {n : ℕ}
theorem mf {u v : ℕ}
    (hs : bc n (u,v)) :
    ((n.factorial : ℝ≥0∞) ^ 2 / (n - u - v).factorial) *
        ENNReal.ofReal (de n u v) =
      ENNReal.ofReal (Real.exp 72 * (1 + Real.log n) * a3 n (u,v)):=by
  have he : (n.factorial : ℝ≥0∞) ^ 2 / (n - u - v).factorial =
      ENNReal.ofReal ((n.factorial : ℝ) ^ 2 / (n - u - v).factorial):=by
    rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
  rw [he,← ENNReal.ofReal_mul (by positivity),jB hs]
theorem dA
    {R : aa n->ztM n->ztM n->Prop} {u v : ℕ}
    (hs : bc n (u,v)) {a : ℝ} (ha : 0 ≤ a)
    (h : c1 R (u,v) ≤ ENNReal.ofReal a *
      (((n.factorial : ℝ≥0∞) ^ 2 / (n - u - v).factorial) *
        ENNReal.ofReal (de n u v))) :
    (c1 R (u,v)).toReal ≤
      a * (Real.exp 72 * (1 + Real.log n) * a3 n (u,v)):=by
  rw [mf hs,← ENNReal.ofReal_mul ha] at h
  have kL:=Real.log_natCast_nonneg n
  have hk:=fp n (u,v)
  have hn : 0 ≤ a * (Real.exp 72 * (1 + Real.log n) * a3 n (u,v)):=by
    positivity
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hn)
theorem el
    {R : aa n->ztM n->ztM n->Prop} {u v : ℕ}
    (hs : bc n (u,v)) {P T : Ms ℕ->Prop}
    (z : bz n u v P T) :
    aE n (be R z.val) ≤
      ENNReal.ofReal (de n u v):=by
  obtain ⟨hor,hu,hv,_,_⟩:=z.property
  apply dm hs hor hu hv
  exact Eventually.of_forall fun _ hx ↦
    ⟨(bN hx).1,(bN hx).2.1,
      (bN hx).2.2.1⟩
theorem lB
    {R : aa n->ztM n->ztM n->Prop}
    (hR : ∀ μ ν,MeasurableSet {x | R x μ ν}) {s : ℕ × ℕ} (hs : bc n s) :
    (c1 R s).toReal ≤
      Real.exp 72 * (1 + Real.log n) * a3 n s:=by
  rcases s with ⟨u,v⟩
  have h:=fB hR (u,v) (fun _ ↦ True) (fun _ ↦ True)
    (fun _ _ ↦ Eventually.of_forall fun _ _ ↦ ⟨trivial,trivial⟩)
    (el hs)
  have oE:=eB hs.2.2
  have rr:=h.trans (mul_le_mul_left oE _)
  exact (dA hs (a:=1) zero_le_one
    (by simpa only [ENNReal.ofReal_one,one_mul] using rr)).trans_eq (one_mul _)
theorem lC
    {R : aa n->ztM n->ztM n->Prop}
    (hR : ∀ μ ν,MeasurableSet {x | R x μ ν}) {s : ℕ × ℕ} (hs : bc n s)
    {L : ℕ} (hL : 2 ≤ L) (hu : L ≤ s.1) (kL : 100 ≤ Real.log (L : ℝ)) :
    (c1 (fun x μ ν ↦ R x μ ν /\ x ∈ dQ μ ν L) s).toReal ≤
      (400 / Real.log (L : ℝ)) *
        (Real.exp 72 * (1 + Real.log n) * a3 n s):=by
  rcases s with ⟨u,v⟩
  let Q : aa n->ztM n->ztM n->Prop:=
    fun x μ ν ↦ R x μ ν /\ x ∈ dQ μ ν L
  have hQ : ∀ μ ν,MeasurableSet {x | Q x μ ν}:=fun μ ν ↦
    (hR μ ν).inter (kj μ ν L)
  have oD:=gW (R:=Q) L (fun _ _ ↦
    Eventually.of_forall fun _ hx ↦ hx.2.2.2.2)
  have h:=fB hQ (u,v)
    (co L) (fun _ ↦ True) oD
    (el hs)
  have oE:=gc hs.2.2 hL hu kL
  have sR : 0 ≤ (400 : ℝ) / Real.log (L : ℝ):=by
    exact div_nonneg (by norm_num) (by linarith)
  apply dA hs sR
  exact (h.trans (mul_le_mul_left oE _)).trans_eq (by ac_rfl)
theorem ia
    {L : ℕ} (hn : 0 < n) (hbudget : a8 n L)
    {R : aa n->ztM n->ztM n->Prop}
    (hR : ∀ μ ν,MeasurableSet {x | R x μ ν})
    (hdom : ∀ x μ ν,R x μ ν->aT x ν)
    {s : ℕ × ℕ} (hs : bc n s) (rT : dO n L s) :
    (c1
      (fun x μ ν ↦ R x μ ν /\ x ∈ bh μ ν L) s).toReal ≤
      (1200 / Real.log (L : ℝ)) *
        (Real.exp 72 * (1 + Real.log n) * a3 n s):=by
  rcases s with ⟨u,v⟩
  let Q : aa n->ztM n->ztM n->Prop:=
    fun x μ ν ↦ R x μ ν /\ x ∈ bh μ ν L
  have hQ : ∀ μ ν,MeasurableSet {x | Q x μ ν}:=fun μ ν ↦
    (hR μ ν).inter (eI μ ν L)
  let a:=(1200 : ℝ) / Real.log (L : ℝ)
  have rZ (z : bz n u v (fun _ ↦ True) (fun _ ↦ True)) :
      aE n (be Q z.val) ≤
        ENNReal.ofReal a * ENNReal.ofReal (de n u v):=by
    obtain ⟨hor,hu,hv,_,_⟩:=z.property
    let E:=be R z.val
    have fj : be Q z.val ⊆ E ∩
        bh z.val.1.1 z.val.1.2 L:=by
      intro x hx
      exact ⟨⟨⟨hx.1.1,hx.1.2.1,hx.1.2.2.1,hx.1.2.2.2.1⟩,hx.2⟩,hx.1.2.2.2.2⟩
    refine (measure_mono fj).trans ?_
    have h:=ey hn hbudget hor
      (by simpa only [hu,hv] using hs)
      (by simpa only [hu,hv] using rT) (E:=E) (Eventually.of_forall fun _ hx ↦
        ⟨(bN hx).1,(bN hx).2.1,
          (bN hx).2.2.1,hdom _ _ _ hx.1.2.2.2⟩)
    simpa only [hu,hv] using h
  have h:=fB hQ (u,v) (fun _ ↦ True) (fun _ ↦ True)
    (fun _ _ ↦ Eventually.of_forall fun _ _ ↦ ⟨trivial,trivial⟩) rZ
  have oE:=eB hs.2.2
  have ha : 0 ≤ a:=div_nonneg (by norm_num) (by have:=hbudget.log_cutoff; linarith)
  apply dA hs ha
  exact (h.trans (mul_le_mul_left oE _)).trans_eq (mul_left_comm _ _ _)
end StepC
end
section
open Filter MeasureTheory Set StableMarriage Asymptotics
open scoped BigOperators
namespace StepC
variable {n : ℕ}
theorem g4 {n L : ℕ} (hn : 0 < n)
    (hbudget : a8 n L) (hLt : (L : ℝ) ≤ Real.log n) (b : ℝ) (K : ℕ) :
    (∑ μ : ztM n,∑ ν : ztM n,(aE n).real
      (av (b1 b K L) μ ν)) ≤
      (Real.exp 72 * (1 + Real.log n)) *
        (2 * (n : ℝ) ^ 2 * (2 + 4 * Real.log (Real.log n)) +
          (1600 / Real.log (L : ℝ)) * ((n : ℝ) ^ 2 * (1 + Real.log n))):=by
  classical
  let R:=b1 (n:=n) b K L
  let w (s : ℕ × ℕ):=(c1 R s).toReal
  let S:=validPairSizeFinset n
  let G:=S.filter (dO n L)
  let J:=S.filter fun s ↦ ¬ dO n L s
  have hR (μ ν : ztM n) : MeasurableSet {x | R x μ ν}:=
    dS b K L μ ν
  have hG (s : ℕ × ℕ) (hs : s ∈ G) : bc n s:=
    mem_validPairSizeFinset.mp (Finset.mem_filter.mp hs).1
  have hJ (s : ℕ × ℕ) (hs : s ∈ J) : bc n s:=
    mem_validPairSizeFinset.mp (Finset.mem_filter.mp hs).1
  have hgood (s : ℕ × ℕ) (hs : s ∈ G) :
      w s ≤ (Real.exp 72 * (1600 / Real.log (L : ℝ))) *
        (1 + Real.log n) * a3 n s:=by
    have rT:=(Finset.mem_filter.mp hs).2
    have me : L ≤ s.1:=rT.1
    have hf:=lC hR (hG s hs) hbudget.cutoff_two me
      hbudget.log_cutoff
    have hb:=ia hn hbudget hR
      (fun _ _ _ h ↦ h.late_scores) (hG s hs) rT
    calc
      _ ≤ (c1 (fun x μ ν ↦ R x μ ν /\ x ∈ dQ μ ν L) s).toReal +
          (c1
            (fun x μ ν ↦ R x μ ν /\ x ∈ bh μ ν L) s).toReal:=by
        apply mJ
        intro μ ν
        exact Eventually.of_forall fun x hx _ ↦
          (gm hbudget.cutoff_two μ ν hx).imp
            (fun h ↦ ⟨hx.2.2.2,h⟩) (fun h ↦ ⟨hx.2.2.2,h⟩)
      _ ≤ _:=(add_le_add hf hb).trans_eq (by ring)
  have sw : (∑ s ∈ G,w s) ≤
      (Real.exp 72 * (1 + Real.log n)) *
        ((1600 / Real.log (L : ℝ)) * ((n : ℝ) ^ 2 * (1 + Real.log n))):=by
    have kL : 0 ≤ Real.log (L : ℝ):=by linarith [hbudget.log_cutoff]
    calc
      _ ≤ (Real.exp 72 * (1600 / Real.log (L : ℝ))) *
            (1 + Real.log n) * ((n : ℝ) ^ 2 * (1 + Real.log n)):=
        il hn G w (by positivity) hgood
          (kU hn G hG)
      _ = _:=by ring
  have ht : 1 ≤ Real.log (n : ℝ):=
    (Nat.one_le_cast.mpr (Nat.le_trans (by decide : 1 ≤ 2) hbudget.cutoff_two)).trans hLt
  have rW : (∑ s ∈ J,w s) ≤
      (Real.exp 72 * (1 + Real.log n)) * (2 * (n : ℝ) ^ 2 * (2 + 4 * Real.log (Real.log n))):=
    il hn J w (Real.exp_pos 72).le
      (fun s hs ↦ lB hR (hJ s hs))
      (fv ht hLt J hJ
        (fun s hs ↦ (Finset.mem_filter.mp hs).2))
  rw [iT hR]
  change (∑ s ∈ S,w s) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not S (dO n L)]
  exact (add_le_add sw rW).trans_eq (by ring)
end StepC
end
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem eu : OMA.R_LennonPittel_lennon_pittel_conjecture_R3_H2_R1_H2_R1_H3_R1.H1:=by
  intro n L hn hbudget hLt b K
  exact StepC.g4 hn hbudget hLt b K
end OMACombCase1
namespace OMACombCase2
section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace StepD
variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [Fintype A] [Nonempty A]
variable [MeasurableSingletonClass A]
section StableMarriage
open StableMarriage
scoped instance matchingMeasurableSpace (n : ℕ) : MeasurableSpace (ztM n):=⊤
scoped instance matchingDiscreteMeasurableSpace (n : ℕ) :
    DiscreteMeasurableSpace (ztM n):=
  ⟨fun _ ↦ trivial⟩
scoped instance profileDiscreteMeasurableSpace (n : ℕ) : DiscreteMeasurableSpace (ztP n):=
  ⟨fun _ ↦ trivial⟩
end StableMarriage
end StepD
end
section
open Function MeasureTheory Set
namespace StepD
noncomputable def g2 {n : ℕ} (x : Fin n->ℝ) : Fs ℝ:=
  Finset.univ.image x
theorem fP {n : ℕ} {x : Fin n->ℝ} (hx : Injective x) :
    (g2 x).card = n:=by
  rw [g2,Finset.card_image_of_injective _ hx,Finset.card_univ,Fintype.card_fin]
noncomputable def scoreEquiv {n : ℕ} (x : Fin n->ℝ) (hx : Injective x) :
    Fin n ≃ (g2 x : Set ℝ):=
  Equiv.ofBijective (fun i ↦ ⟨x i,Finset.mem_image_of_mem x (Finset.mem_univ i)⟩)
    ⟨fun _ _ h ↦ hx (congrArg Subtype.val h),fun y ↦
      let ⟨i,_,hi⟩:=Finset.mem_image.mp (show y.val ∈ Finset.univ.image x from y.property)
      ⟨i,Subtype.ext hi⟩⟩
noncomputable def c2 {n : ℕ} (x : Fin n->ℝ) : Equiv.Perm (Fin n):=by
  classical
  exact if h : Injective x then
    (scoreEquiv x h).trans ((g2 x).orderIsoOfFin (fP h)).symm.toEquiv
  else Equiv.refl _
abbrev aa (n : ℕ):=(Fin n ⊕ Fin n)->Fin n->ℝ
noncomputable def au {n : ℕ} (x : aa n) : StableMarriage.Profile n:=
  ⟨fun m ↦ c2 (x (.inl m)),fun w ↦ c2 (x (.inr w))⟩
end StepD
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal StepD
namespace StepD
variable {n : ℕ}
end StepD
end
section
open StableMarriage
namespace StepD
variable {n : ℕ}
abbrev iz {A B : Prop} (_ : A->B):=A
abbrev ab (p : ztP n) (μ : ztM n) (ρ : Equiv.Perm (Fin n)) : Prop:=
  iz (@MarkedLP.IsExposedRotation.womanRank_eliminate_le n p μ ρ)
def af (μ : ztM n) (ρ : Equiv.Perm (Fin n)) : ztM n:=
  ρ.trans μ
@[simp] theorem eliminateRotation_apply (μ : ztM n) (ρ : Equiv.Perm (Fin n)) (m : Fin n) :
    af μ ρ m = μ (ρ m):=rfl
variable {p : ztP n} {μ : ztM n} {ρ : Equiv.Perm (Fin n)}
end StepD
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepD
abbrev az (n : ℕ):=Fin n × Fin n
abbrev al (n : ℕ):={q : az n // q.1 = q.2}->ℝ × ℝ
end StepD
end
section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace StepD
abbrev ad (n : ℕ):={q : az n // q.1 ≠ q.2}
abbrev cT {n : ℕ} (aQ : ad n->Bool):=
  {q : ad n // aQ q ≠ true}
abbrev cp {n : ℕ} (aQ : ad n->Bool)
    (j : Fin n):={q : cT aQ // q.val.val.2 = j}
end StepD
end
section
open StableMarriage
open scoped BigOperators
namespace StepD
variable {n : ℕ}
def aJ (p : ztP n) (μ ν : ztM n) : Prop:=
  ∀ m,p.manRank m (μ m) ≤ p.manRank m (ν m)
def am (p : ztP n) (μ : ztM n) : Prop:=
  IsStable p μ /\ ∀ ν,IsStable p ν->aJ p μ ν
end StepD
end
section
open scoped BigOperators
open StableMarriage
namespace StepD
variable {n : ℕ} {p : ztP n}
inductive aK (p : ztP n) :
    ztM n->List (Equiv.Perm (Fin n))->ztM n->Prop where
  | nil {μ : ztM n} (hμ : IsStable p μ) : aK p μ [] μ
  | cons {μ ν : ztM n} {ρ : Equiv.Perm (Fin n)} {rs : List (Equiv.Perm (Fin n))}
      (hμ : IsStable p μ) (hρ : ab p μ ρ)
      (rest : aK p (af μ ρ) rs ν) :
      aK p μ (ρ :: rs) ν
end StepD
end
section
open StableMarriage
namespace StepD
variable {n : ℕ} {p : ztP n}
structure ee (n : ℕ) where
  cycle : Equiv.Perm (Fin n)
  oldPartner : Fin n->Option (Fin n)
def bf (μ : ztM n) (ρ : Equiv.Perm (Fin n)) : ee n:=
  ⟨ρ,fun m ↦ if ρ m = m then none else some (μ m)⟩
def ap : ztM n->List (Equiv.Perm (Fin n))->List (ee n)
  | _,[] => []
  | μ,ρ :: rs => bf μ ρ :: ap (af μ ρ) rs
end StepD
end
section
open StableMarriage
namespace StepD
variable {n : ℕ} {p : ztP n} {μ₀ : ztM n}
def an (p : ztP n) (μ₀ : ztM n):=
  {r : ee n // ∃ ν rs,aK p μ₀ rs ν /\ r ∈ ap μ₀ rs}
end StepD
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepD
open scoped Classical in
noncomputable def eS {n : ℕ} (k : ℕ)
    (A : Fs (Fin n)) (F : Fin n->Fs (Fin n)) : Fs (Equiv.Perm (Fin n)):=
  Finset.univ.filter fun σ ↦ σ.support.card = k /\
    ∀ i ∈ σ.support,i ∉ A /\ σ i ∉ F i
noncomputable def gQ {n : ℕ} (μ : ztM n)
    (aQ : ad n->Bool) (i : Fin n) : Fs (Fin n):=by
  classical
  exact Finset.univ.filter fun j ↦ ¬ ∃ q : cp aQ (μ.symm i),
    q.val.val.val.1 = μ.symm j
end StepD
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepD
def px {α : Type} {S : Fs α} {Q : α->Prop} (_ : ∀ {σ},σ ∈ S ↔ Q σ):=S
noncomputable def f0 {n : ℕ} (S : Fs (ztM n))
    (p : ztP n) (μ ρ : ztM n) : Fs (ztM n):=
  px (@MarkedLP.mem_compatibleReversePermutations n S p μ ρ)
noncomputable def eZ {n : ℕ} (μ ρ : ztM n)
    (aQ : ad n->Bool) (k : ℕ) (p : ztP n) : Fs (ztM n):=
  f0
    (eS k (ρ.support.map μ.toEmbedding)
      (gQ μ aQ)) p μ ρ
end StepD
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepD
def du {n : ℕ} (x : aa n) (μ : ztM n)
    (w j : Fin n) : ℝ:=x (.inr w) j - x (.inr w) (μ.symm w)
end StepD
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepD
def gk (L : ℕ) (T : Ms ℕ) : Prop:=
  (3 / 2 : ℝ) * Real.log (L : ℝ) < ((T.filter (· ≤ L)).card : ℝ)
def bV {n : ℕ} (x : aa n) (μ σ : ztM n)
    (t : ℝ) : Prop:=
  ∀ w ∈ σ.support,du x μ w (μ.symm (σ w)) ≤ t
noncomputable def e6 {n : ℕ} (μ ρ : ztM n)
    (aQ : ad n->Bool) (k L : ℕ) (t : ℝ) (x : aa n) :
    Fs (ztM n):=by
  classical
  exact (eZ μ ρ aQ k (au x)).filter fun σ ↦
    (¬ gk L σ.cycleType) /\ bV x μ σ t
end StepD
end
section
open StableMarriage
open scoped BigOperators
namespace StepD
variable {n : ℕ} {p : ztP n} {μ₀ : ztM n} {hopt : am p μ₀}
  {K : ℕ} {r : an p μ₀}
end StepD
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepD
variable {n : ℕ} {x : aa n} {μ₀ : ztM n}
  {hopt : am (au x) μ₀} {K : ℕ}
  {r : an (au x) μ₀}
end StepD
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepD
namespace ReverseMaskGeometry
variable {n : ℕ} {d : al n} {aQ : ad n->Bool}
  {μ ρ : ztM n} {s u p : ℝ}
end ReverseMaskGeometry
end StepD
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepD
end StepD
end
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepD
def bR {n : ℕ} (p : ztP n) (μ σ : ztM n) : Prop:=
  ab p μ σ /\ ∀ τ,ab p μ τ->τ = σ
end StepD
end
section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace StepD
variable {n : ℕ}
noncomputable def b3 (μ ρ : ztM n)
    (aQ : ad n->Bool) (K L : ℕ) (t : ℝ) (x : aa n) :
    Fs (ztM n):=by
  classical
  exact Finset.univ.filter fun σ ↦ σ.support.card ≤ K /\
    σ ∈ e6 μ ρ aQ σ.support.card L t x
section MatchingEndpoints
variable {x : aa n} {μ₀ μ ρ σ : ztM n}
  {aQ : ad n->Bool} {K L : ℕ} {t : ℝ}
end MatchingEndpoints
end StepD
end
section
open StableMarriage
namespace StepD
variable {n : ℕ} {p : ztP n} {μ₀ μ ν : ztM n}
section MarkedChoices
variable {x : aa n} {hopt : am (au x) μ₀}
  {K L : ℕ} {t₁ t₂ : ℝ} {ρ η : ztM n}
  {flag₁ flag₂ : ad n->Bool}
end MarkedChoices
section GlobalMarkedPairs
variable {x : aa n} {K L : ℕ}
  {aQ : ztM n->ztM n->ad n->Bool}
  {t : ztM n->ztM n->ℝ}
structure f2 (x : aa n) (K L : ℕ)
    (aQ : ztM n->ztM n->ad n->Bool)
    (t : ztM n->ztM n->ℝ) where
  anchor : ztM n
  cycle : ztM n
  reverse : ztM n
  stable : IsStable (au x) anchor
  sole : bR (au x) anchor cycle
  long : K < cycle.support.card
  cutoff_nonneg : 0 ≤ t anchor cycle
  mem_choices : reverse ∈
    b3 anchor cycle (aQ anchor cycle) K L (t anchor cycle) x
structure c5 (x : aa n) (K L : ℕ)
    (aQ : ztM n->ztM n->ad n->Bool)
    (t : ztM n->ztM n->ℝ) where
  early : f2 x K L aQ t
  late : f2 x K L aQ t
  prefer : aJ (au x) early.anchor late.anchor
  ne : early.anchor ≠ late.anchor
  shared : ∃ w ∈ late.reverse.support,early.anchor.symm w = late.anchor.symm w
end GlobalMarkedPairs
end StepD
end
section
open Filter MeasureTheory Set StableMarriage
open scoped Topology
namespace StepD
variable {n : ℕ}
namespace c5
variable {x : aa n} {μ₀ : ztM n} {K L : ℕ}
  {aQ : ztM n->ztM n->ad n->Bool}
  {t : ztM n->ztM n->ℝ}
end c5
end StepD
end
section
open MeasureTheory Set StableMarriage
namespace StepD
variable {n : ℕ} {μ ρ σ : ztM n} {x y : aa n}
  {aQ : ad n->Bool}
end StepD
end
section
open Set StableMarriage
open scoped BigOperators
namespace StepD
noncomputable def dT (n : ℕ) : ℝ:=
  16 * Real.log n / (n : ℝ) ^ (1 / 10 : ℝ)
noncomputable def d1 (n : ℕ) : ℝ:=
  2060 * Real.log n / n
noncomputable def f6 (n L : ℕ) : ℝ:=
  ((L.choose 2 : ℝ) + L * (2 * n / (Real.log n) ^ 3)) * d1 n
abbrev a8 (n L : ℕ) : Prop:=
  iz (@CompLP.a8.self_ n L)
theorem a8.mk {n L : ℕ} (h0 : 2 ≤ L) (h1 : 100 ≤ Real.log (L : ℝ)) (h2 : ∀ Y : ℝ,(n : ℝ) ^ (1 / 10 : ℝ) ≤ Y->(L : ℝ) * (dT n + 1 / Y) ≤ 1 / 100) (h3 : f6 n L ≤ 1 / 100) :
    a8 n L:=by
  constructor
  · exact h0
  · exact h1
  · exact h2
  · exact h3
end StepD
end
section
open Filter
open scoped Topology BigOperators
namespace StepD
noncomputable def b2 (n : ℕ) : ℕ:=⌊Real.log (n : ℝ)⌋₊
theorem cB (n : ℕ) :
    (b2 n : ℝ) ≤ Real.log (n : ℝ):=
  Nat.floor_le (Real.log_natCast_nonneg n)
theorem dK : Tendsto b2 atTop atTop:=
  tendsto_nat_floor_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
theorem dd :
    Tendsto (fun n : ℕ ↦ Real.log (b2 n : ℝ)) atTop atTop:=
  Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp dK)
theorem nT :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop:=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
theorem dk (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ k / (n : ℝ) ^ s) atTop (𝓝 0):=by
  have h:=((isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa only [Function.comp_def,Real.rpow_natCast] using h
theorem ma {n : ℕ} (hn : 0 < n) :
    ((b2 n).choose 2 : ℝ) * (2060 * Real.log (n : ℝ) / n) ≤
      2060 * (Real.log (n : ℝ)) ^ 3 / n:=by
  have hL:=cB n
  have ht:=Real.log_natCast_nonneg n
  have hc : ((b2 n).choose 2 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2:=by
    rw [Nat.cast_choose_two]
    have hsq:=pow_le_pow_left₀ (Nat.cast_nonneg (b2 n)) hL 2
    nlinarith only [hsq,Nat.cast_nonneg (α:=ℝ) (b2 n),
      sq_nonneg (b2 n : ℝ)]
  calc
    _ ≤ (Real.log (n : ℝ)) ^ 2 * (2060 * Real.log (n : ℝ) / n):=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _:=by ring
theorem lz :
    Tendsto (fun n : ℕ ↦ 2060 * (Real.log (n : ℝ)) ^ 3 / n +
      4120 / Real.log (n : ℝ)) atTop (𝓝 0):=by
  have h1:=(dk 3 (by norm_num : (0 : ℝ) < 1)).const_mul 2060
  have h2:=(tendsto_inv_atTop_zero.comp nT).const_mul 4120
  simpa only [Real.rpow_one,mul_zero,add_zero,Function.comp_def,
    ← div_eq_mul_inv,mul_div_assoc] using h1.add h2
theorem lu :
    ∀ᶠ n : ℕ in atTop,f6 n (b2 n) ≤ 1 / 100:=by
  filter_upwards [(tendsto_order.mp lz).2
    (1 / 100) (by norm_num),nT.eventually_gt_atTop 0,
    eventually_gt_atTop (0 : ℕ)] with n he ht hn
  have hn' : (0 : ℝ) < n:=Nat.cast_pos.mpr hn
  have sz :
      (b2 n : ℝ) * (2 * n / (Real.log n) ^ 3) * d1 n ≤
        4120 / Real.log n:=by
    unfold d1
    calc
      _ ≤ Real.log n * (2 * n / (Real.log n) ^ 3) * (2060 * Real.log n / n):=by
        gcongr
        exact cB n
      _ = _:=by field_simp; ring
  unfold f6
  rw [add_mul]
  exact (add_le_add (ma hn) sz).trans he.le
theorem mi :
    Tendsto (fun n : ℕ ↦ 16 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 10 : ℝ) +
      Real.log (n : ℝ) / (n : ℝ) ^ (1 / 10 : ℝ)) atTop (𝓝 0):=by
  have h:=(dk 2 (by norm_num : (0 : ℝ) < 1 / 10)).const_mul 16
  simpa only [mul_zero,add_zero,pow_one,mul_div_assoc] using
    h.add (dk 1 (by norm_num : (0 : ℝ) < 1 / 10))
theorem mg :
    ∀ᶠ n : ℕ in atTop,∀ Y : ℝ,(n : ℝ) ^ (1 / 10 : ℝ) ≤ Y->
      (b2 n : ℝ) * (dT n + 1 / Y) ≤ 1 / 100:=by
  filter_upwards [(tendsto_order.mp mi).2
    (1 / 100) (by norm_num),eventually_gt_atTop (0 : ℕ)] with n he hn Y hY
  have hU : 0 < (n : ℝ) ^ (1 / 10 : ℝ):=Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  calc
    _ ≤ Real.log (n : ℝ) * (dT n + 1 / (n : ℝ) ^ (1 / 10 : ℝ)):=
      mul_le_mul (cB n)
        (add_le_add_right (one_div_le_one_div_of_le hU hY) _)
        (add_nonneg (by unfold dT; positivity)
          (one_div_nonneg.mpr (hU.trans_le hY).le)) (Real.log_natCast_nonneg n)
    _ = 16 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 10 : ℝ) +
        Real.log (n : ℝ) / (n : ℝ) ^ (1 / 10 : ℝ):=by unfold dT; ring
    _ ≤ _:=he.le
theorem eventually_logarithmic_cycle_budget :
    ∀ᶠ n : ℕ in atTop,a8 n (b2 n):=by
  filter_upwards [dK.eventually_ge_atTop 2,
    dd.eventually_ge_atTop 100,
    mg,lu] with n hL kL ha hl
  exact (a8.mk (hL) (kL) (ha) (hl))
end StepD
end
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem et : OMA.R_LennonPittel_lennon_pittel_conjecture_R3_H2_R1_H2_R1_H3_R1.H2:=
  StepD.eventually_logarithmic_cycle_budget
end OMACombCase2
theorem OMA.solution : OMA.R_LennonPittel_lennon_pittel_conjecture_R3_H2_R1_H2_R1.H3:=
  OMA.R_LennonPittel_lennon_pittel_conjecture_R3_H2_R1_H2_R1_H3_R1.main OMACombCase1.eu OMACombCase2.et
