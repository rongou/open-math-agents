import OMAStatements.S_mo_113922

noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped Pointwise NNReal ENNReal
namespace OMA.S_mo_113922

section
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]

theorem mass_infinite_index (μ : Measure G) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (H : Subgroup G) (hH : MeasurableSet (H : Set G)) (hi : ¬ H.FiniteIndex) :
    μ (H : Set G) = 0 := by
  classical
  obtain ⟨s,hs,-⟩ := H.exists_isComplement_left 1
  have : Infinite s := not_finite_iff_infinite.mp fun h => hi (hs.finite_left_iff.mp h)
  let e := Infinite.natEmbedding s
  let A : ℕ → Set G := fun n => (e n).val • (H : Set G)
  have disj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    exact hs.pairwiseDisjoint_smul (e i).property (e j).property
      (Subtype.val_injective.ne (e.injective.ne hij))
  have count : μ (⋃ n, A n) = ∑' _ : ℕ, μ (H : Set G) := by
    rw [measure_iUnion disj (fun n => hH.const_smul (e n).val)]
    simp [A,measure_smul]
  by_contra nz
  have ht := ENNReal.tsum_const_eq_top_of_ne_zero (α:=ℕ) nz
  exact (measure_ne_top μ _) (count.trans ht)

theorem mass_finite_index (μ : Measure G) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (H : Subgroup G) [H.FiniteIndex] (hH : MeasurableSet (H : Set G)) :
    μ (H : Set G) = ((H.index : ℝ≥0∞))⁻¹ := by
  have h := H.index_mul_measure hH μ
  rw [measure_univ] at h
  calc
    μ (H : Set G) = (H.index : ℝ≥0∞)⁻¹ * ((H.index : ℝ≥0∞) * μ (H : Set G)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast (Subgroup.FiniteIndex.index_ne_zero (H := H))) (by simp), one_mul]
    _ = _ := by rw [h,mul_one]
end

section
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsGalois k K]
  [MeasurableSpace Gal(K/k)] [BorelSpace Gal(K/k)]

theorem field_mass (μ : Measure Gal(K/k)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (L : IntermediateField k K) :
    (FiniteDimensional k L → μ (L.fixingSubgroup : Set Gal(K/k)) = ((Module.finrank k L : ℝ≥0∞))⁻¹) ∧
    (¬ FiniteDimensional k L → μ (L.fixingSubgroup : Set Gal(K/k)) = 0) := by
  have hmeas := (InfiniteGalois.fixingSubgroup_isClosed L).measurableSet
  have degree := L.finrank_eq_fixingSubgroup_index
  constructor
  · intro hf
    have : L.fixingSubgroup.FiniteIndex := ⟨degree ▸ Nat.ne_of_gt (Module.finrank_pos (R:=k) (M:=L))⟩
    rw [degree]
    exact mass_finite_index μ L.fixingSubgroup hmeas
  · intro hi
    apply mass_infinite_index μ L.fixingSubgroup hmeas
    intro index
    apply index.index_ne_zero
    rw [← degree,Module.finrank_of_infinite_dimensional hi]
end

section
variable {G D : Type*} [Group G] [Group D] [TopologicalSpace G] [TopologicalSpace D]
    [IsTopologicalGroup G] [IsTopologicalGroup D] [CompactSpace D]
    [MeasurableSpace G] [MeasurableSpace D] [BorelSpace G] [BorelSpace D]

theorem compact_quotient (μ : Measure G) (ν : Measure D) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : G →* D) (hc : Continuous f) (hs : Function.Surjective f) : μ.map f = ν :=
  (f.measurePreserving hc hs (by simp : μ univ = ν univ)).map_eq

theorem finite_cylinder (μ : Measure G) (ν : Measure D) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [Finite D] [DiscreteTopology D]
    (f : G →* D) (hc : Continuous f) (hs : Function.Surjective f) (d : D) :
    μ (f ⁻¹' {d}) = ((Nat.card D : ℝ≥0∞))⁻¹ := by
  have one : ν ({1} : Set D) = ((Nat.card D : ℝ≥0∞))⁻¹ := by
    simpa using mass_finite_index ν (⊥ : Subgroup D) (by simpa using measurableSet_singleton (1:D))
  have tr := measure_smul (μ:=ν) d ({1}:Set D)
  calc
    μ (f ⁻¹' {d}) = (μ.map f) {d} := (Measure.map_apply hc.measurable (measurableSet_singleton d)).symm
    _ = ν {d} := by rw [compact_quotient μ ν f hc hs]
    _ = ν ({1} : Set D) := by simpa using tr
    _ = _ := one
end

section
local instance proof_ratDiscreteFibres : MeasurableSpace ℚˣ := ⊤
variable {U : Type*} [MeasurableSpace U]

theorem window_mass : kernelMeasure unitWindow = 1 := by
  simp [kernelMeasure,unitWindow,Measure.prod_prod,Real.volume_Icc]

theorem window_measurable : MeasurableSet unitWindow :=
  (measurableSet_singleton _).prod measurableSet_Icc

theorem kernel_infinite : kernelMeasure univ = ∞ := by
  change (Measure.count.prod (volume : Measure ℝ)) (univ : Set (ℚˣ × ℝ)) = ∞
  rw [← univ_prod_univ,Measure.prod_prod,Real.volume_univ]
  apply ENNReal.mul_top
  have bound := measure_mono (μ := (Measure.count : Measure ℚˣ)) (subset_univ ({1} : Set ℚˣ))
  rw [Measure.count_singleton] at bound
  exact (lt_of_lt_of_le zero_lt_one bound).ne'

theorem raw_mass (ν : Measure U) [IsProbabilityMeasure ν] :
    ((kernelMeasure.prod ν).map Prod.snd) univ = ∞ := by
  simp [Measure.map_snd_prod,kernel_infinite]

theorem raw_projection (ν : Measure U) [IsProbabilityMeasure ν] :
    (kernelMeasure.prod ν).map Prod.snd = (∞:ℝ≥0∞) • ν := by
  rw [Measure.map_snd_prod,kernel_infinite]

theorem cutoff_projection (ν : Measure U) [IsProbabilityMeasure ν] :
    ((kernelMeasure.restrict unitWindow).prod ν).map Prod.snd = ν := by
  rw [Measure.map_snd_prod,Measure.restrict_apply_univ,window_mass,one_smul]

theorem quotient_rectangle (ν : Measure U) [IsProbabilityMeasure ν] (s : Set U) :
    kernelMeasure.prod ν (unitWindow ×ˢ s) = ν s := by
  rw [Measure.prod_prod,window_mass,one_mul]

theorem quotient_unique (ν η : Measure U) [IsProbabilityMeasure ν] [SFinite η]
    (hp : kernelMeasure.prod ν = kernelMeasure.prod η) : ν = η := by
  ext s hs
  simpa [Measure.prod_prod,window_mass] using
    congrArg (fun m : Measure (KernelCoord × U) => m (unitWindow ×ˢ s)) hp
end

section
local instance proof_primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

def divisorRat (s : Finset Nat.Primes) (d : Nat.Primes → ℤ) : ℚ :=
  ∏ p ∈ s, (p.val : ℚ) ^ (d p)

theorem divisorRat_pos (s : Finset Nat.Primes) (d : Nat.Primes → ℤ) :
    0 < divisorRat s d := by
  apply Finset.prod_pos; intro p hp
  exact zpow_pos (by exact_mod_cast p.property.pos) _

theorem prime_val (p r : Nat.Primes) : padicValRat p.val (r.val : ℚ) = if r=p then 1 else 0 := by
  split
  · next h => subst r; exact padicValRat.self p.property.one_lt
  · next h =>
      have hd : ¬ p.val ∣ r.val := by
        intro dv
        exact h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property r.property).mp dv).symm)
      simp [padicValNat.eq_zero_of_not_dvd hd]

theorem divisorRat_val (s : Finset Nat.Primes) (d : Nat.Primes → ℤ) (p : Nat.Primes) :
    padicValRat p.val (divisorRat s d) = if p ∈ s then d p else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [divisorRat]
  | @insert a s ha ih =>
    have ins : divisorRat (insert a s) d = (a.val : ℚ)^(d a) * divisorRat s d := by
      simp [divisorRat,ha]
    have pos : 0 < (a.val : ℚ)^(d a) := zpow_pos (by exact_mod_cast a.property.pos) _
    rw [ins,padicValRat.mul pos.ne' (divisorRat_pos s d).ne',padicValRat.zpow,prime_val,ih]
    by_cases he : a=p
    · subst a; simp [ha]
    · simp [he,Ne.symm he]

theorem pos_rat_eq_one {x : ℚ} (hx : 0 < x)
    (hv : ∀ p : Nat.Primes, padicValRat p.val x = 0) : x=1 := by
  have hn : 0 < x.num := Rat.num_pos.mpr hx
  have eq : x.num.natAbs = x.den := by
    apply Nat.eq_of_factorization_eq (by omega) x.den_ne_zero
    intro n
    by_cases hp : n.Prime
    · rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp]
      have h := hv ⟨n,hp⟩
      change (padicValNat n x.num.natAbs : ℤ) - (padicValNat n x.den : ℤ) = 0 at h
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have eq' : x.num = (x.den:ℤ) := by omega
  rw [← Rat.num_div_den x]; simp [eq',x.den_ne_zero]
end

section
local instance proof_primeFact' (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

def Normalizes (x : RationalIdele) (q : ℚ) : Prop :=
  q ≠ 0 ∧ 0 < x.arch / (q:ℝ) ∧ ∀ p : Nat.Primes, (x.finite p / (q : ℚ_[p.val])).valuation = 0

theorem normalized_iff (x : RationalIdele) {q : ℚ} (hq : q ≠ 0) :
    Normalizes x q ↔ 0 < x.arch / (q:ℝ) ∧
      ∀ p : Nat.Primes, (x.finite p).valuation = padicValRat p.val q := by
  have aux (p : Nat.Primes) :
      (x.finite p / (q : ℚ_[p.val])).valuation = 0 ↔
        (x.finite p).valuation = padicValRat p.val q := by
    rw [div_eq_mul_inv,Padic.valuation_mul (x.finite_ne p) (inv_ne_zero (Rat.cast_ne_zero.mpr hq)),
      Padic.valuation_inv,Padic.valuation_ratCast]
    omega
  simp only [Normalizes,aux]
  exact ⟨And.right,fun h => ⟨hq,h⟩⟩

theorem exists_unique_normalizer (x : RationalIdele) : ∃! q : ℚ, Normalizes x q := by
  classical
  let s := x.support_finite.toFinset
  let d := fun p : Nat.Primes => (x.finite p).valuation
  let a := divisorRat s d
  have ha : 0 < a := divisorRat_pos _ _
  have hv (p : Nat.Primes) : padicValRat p.val a = d p := by
    rw [show a = divisorRat s d from rfl,divisorRat_val]
    by_cases h : p ∈ s
    · simp [h]
    · have hz : ¬(x.finite p).valuation ≠ 0 := fun hn => h ((x.support_finite.mem_toFinset).mpr hn)
      simp [h,d,not_not.mp hz]
  let q : ℚ := if 0 < x.arch then a else -a
  have hq : q ≠ 0 := by dsimp [q]; split <;> simp [ha.ne']
  have qr : Normalizes x q := by
    apply (normalized_iff x hq).mpr
    constructor
    · dsimp [q]; split
      · next h => exact div_pos h (by exact_mod_cast ha)
      · next h =>
          apply div_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt h) x.arch_ne)
          simpa using (show (0:ℝ) < (a:ℝ) by exact_mod_cast ha)
    · intro p; dsimp [q]; split <;> simpa [padicValRat.neg] using (hv p).symm
  refine ⟨q,qr,?_⟩
  intro r hr
  have rne := hr.1
  obtain ⟨rpos,rv⟩ := (normalized_iff x rne).mp hr
  obtain ⟨qpos,qv⟩ := (normalized_iff x hq).mp qr
  apply (div_eq_one_iff_eq hq).mp
  apply pos_rat_eq_one
  · have h := div_pos qpos rpos
    have eq : (x.arch / (q:ℝ)) / (x.arch / (r:ℝ)) = (r:ℝ) / (q:ℝ) := by
      field_simp [x.arch_ne,Rat.cast_ne_zero.mpr hq,Rat.cast_ne_zero.mpr rne]
    rw [eq] at h
    exact_mod_cast h
  · intro p
    rw [padicValRat.div rne hq,← rv,← qv,sub_self]
end

section
local instance proof_pf (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem rational_support {q : ℚ} (hq : q ≠ 0) : {p : Nat.Primes | padicValRat p.val q ≠ 0}.Finite := by
  apply Set.Finite.of_injOn (f := fun p : Nat.Primes => p.val) _ Subtype.val_injective.injOn
    (Set.finite_le_nat (max q.num.natAbs q.den))
  intro p hp
  change p.val ≤ max q.num.natAbs q.den
  by_contra! h
  have hn : q.num.natAbs ≠ 0 := by simpa using hq
  have h1 : ¬ p.val ∣ q.num.natAbs := fun dv => (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) dv).not_gt
    (lt_of_le_of_lt (le_max_left _ _) h)
  have h2 : ¬ p.val ∣ q.den := fun dv => (Nat.le_of_dvd q.pos dv).not_gt
    (lt_of_le_of_lt (le_max_right _ _) h)
  apply hp
  simp [padicValRat,padicValInt,padicValNat.eq_zero_of_not_dvd h1,padicValNat.eq_zero_of_not_dvd h2]

theorem unitVal (p : Nat.Primes) (u : ℤ_[p.val]ˣ) : (u : ℚ_[p.val]).valuation = 0 := by
  have hn : ‖(u : ℚ_[p.val])‖ = 1 := PadicInt.norm_units u
  have hne : (u : ℚ_[p.val]) ≠ 0 := by intro h; simp [h] at hn
  rw [Padic.norm_eq_zpow_neg_valuation hne] at hn
  have hbase : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have hz := (zpow_right_injective₀ (zero_lt_one.trans hbase) hbase.ne') (show (p.val:ℝ)^(-(u:ℚ_[p.val]).valuation) = (p.val:ℝ)^(0:ℤ) by simpa using hn)
  omega

def assemble (w : SplitCoord) : RationalIdele where
  arch := ((w.1.1.val:ℚ):ℝ) * Real.exp w.1.2
  arch_ne := mul_ne_zero (Rat.cast_ne_zero.mpr w.1.1.ne_zero) (Real.exp_pos _).ne'
  finite p := (w.1.1.val : ℚ_[p.val]) * (w.2 p : ℚ_[p.val])
  finite_ne p := mul_ne_zero (Rat.cast_ne_zero.mpr w.1.1.ne_zero)
    (fun h => by have h1 := PadicInt.norm_units (w.2 p); rw [PadicInt.norm_def] at h1; simp [h] at h1)
  support_finite := by
    apply (rational_support w.1.1.ne_zero).subset
    intro p hp
    change padicValRat p.val w.1.1.val ≠ 0
    change ((w.1.1.val : ℚ_[p.val]) * (w.2 p : ℚ_[p.val])).valuation ≠ 0 at hp
    have nz : (w.2 p : ℚ_[p.val]) ≠ 0 := by
      have hn : ‖(w.2 p : ℚ_[p.val])‖ = 1 := PadicInt.norm_units _
      intro h; simp [h] at hn
    rwa [Padic.valuation_mul (Rat.cast_ne_zero.mpr w.1.1.ne_zero) nz,Padic.valuation_ratCast,unitVal,add_zero] at hp
end

section
local instance proof_primeFactSplit (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem idele_ext {x y : RationalIdele} (ha : x.arch=y.arch) (hf : x.finite=y.finite) : x=y := by
  cases x; cases y; congr

theorem assembled_normal (w : SplitCoord) : Normalizes (assemble w) w.1.1.val := by
  refine ⟨w.1.1.ne_zero,?_,?_⟩
  · change 0 < (w.1.1.val : ℝ) * Real.exp _ / (w.1.1.val : ℝ)
    rw [mul_comm,mul_div_cancel_right₀ _ (Rat.cast_ne_zero.mpr w.1.1.ne_zero)]
    exact Real.exp_pos _
  · intro p
    change (((w.1.1.val : ℚ_[p.val]) * (w.2 p : ℚ_[p.val])) / (w.1.1.val : ℚ_[p.val])).valuation = 0
    rw [mul_comm,mul_div_cancel_right₀ _ (Rat.cast_ne_zero.mpr w.1.1.ne_zero),unitVal]

theorem split_injective : Function.Injective assemble := by
  rintro ⟨⟨q,t⟩,u⟩ ⟨⟨r,s⟩,v⟩ h
  have n1 := assembled_normal ((q,t),u)
  rw [h] at n1
  have eq : q = r := Units.ext ((exists_unique_normalizer _).unique n1 (assembled_normal ((r,s),v)))
  subst r
  have he := congrArg RationalIdele.arch h
  change (q.val : ℝ) * Real.exp t = (q.val : ℝ) * Real.exp s at he
  obtain rfl : t=s := Real.exp_injective (mul_left_cancel₀ (Rat.cast_ne_zero.mpr q.ne_zero) he)
  congr 1
  funext p
  apply Units.ext
  apply Subtype.ext
  have hf := congrArg (fun x : RationalIdele => x.finite p) h
  change (q.val : ℚ_[p.val]) * (u p : ℚ_[p.val]) = (q.val : ℚ_[p.val]) * (v p : ℚ_[p.val]) at hf
  exact mul_left_cancel₀ (Rat.cast_ne_zero.mpr q.ne_zero) hf

theorem split_surjective : Function.Surjective assemble := by
  intro x
  obtain ⟨q,⟨hq,hpos,hv⟩,-⟩ := exists_unique_normalizer x
  let t := Real.log (x.arch / (q:ℝ))
  have hn (p : Nat.Primes) : ‖x.finite p / (q : ℚ_[p.val])‖ = 1 := by
    rw [Padic.norm_eq_zpow_neg_valuation (div_ne_zero (x.finite_ne p) (Rat.cast_ne_zero.mpr hq)), hv]
    simp
  let u : LocalUnits := fun p => PadicInt.mkUnits (hn p)
  refine ⟨((Units.mk0 q hq,t),u),idele_ext ?_ ?_⟩
  · change (q : ℝ) * Real.exp (Real.log _) = x.arch
    rw [Real.exp_log hpos,mul_comm,div_mul_cancel₀ _ (Rat.cast_ne_zero.mpr hq)]
  · funext p
    change (q : ℚ_[p.val]) * (x.finite p / (q : ℚ_[p.val])) = x.finite p
    rw [mul_comm,div_mul_cancel₀ _ (Rat.cast_ne_zero.mpr hq)]

def splitIdele : RationalIdele ≃ SplitCoord :=
  (Equiv.ofBijective assemble ⟨split_injective,split_surjective⟩).symm
end

section
local instance proof_ratDiscreteReciprocity : MeasurableSpace ℚˣ := ⊤

instance ideleMeas : MeasurableSpace RationalIdele :=
  MeasurableSpace.comap splitIdele (inferInstanceAs (MeasurableSpace SplitCoord))

def splitMeas : RationalIdele ≃ᵐ SplitCoord where
  toEquiv := splitIdele
  measurable_toFun := Measurable.of_comap_le le_rfl
  measurable_invFun := by
    intro s hs
    obtain ⟨u,hu,rfl⟩ := hs
    simpa using hu

def project (x : RationalIdele) : LocalUnits := (splitMeas x).2

def ideleMeasure (κ : Measure KernelCoord) (ν : Measure LocalUnits) : Measure RationalIdele :=
  (κ.prod ν).map splitMeas.symm

theorem push_idele (κ : Measure KernelCoord) (ν : Measure LocalUnits) [SFinite ν] :
    (ideleMeasure κ ν).map project = (κ univ) • ν := by
  have mp : Measurable project := measurable_snd.comp splitMeas.measurable
  rw [ideleMeasure,Measure.map_map mp splitMeas.symm.measurable]
  have hp : project ∘ splitMeas.symm = Prod.snd := by funext x; simp [project]
  rw [hp,Measure.map_snd_prod]

theorem scale_kernel (ν : Measure LocalUnits) [IsProbabilityMeasure ν] (c : ℝ≥0) (hc : c ≠ 0) :
    ideleMeasure (c • kernelMeasure) (c⁻¹ • ν) = ideleMeasure kernelMeasure ν := by
  unfold ideleMeasure
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,mul_inv_cancel₀ hc,one_smul]

theorem measures_agree {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) (ν : Measure LocalUnits) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : G →* LocalUnits) (hc : Continuous f) (hs : Function.Surjective f) :
    (ideleMeasure kernelMeasure ν).map project = (∞:ℝ≥0∞) • ν ∧
    (ideleMeasure (kernelMeasure.restrict unitWindow) ν).map project = ν ∧
    μ.map f = ν := by
  refine ⟨?_,?_,compact_quotient μ ν f hc hs⟩
  · rw [push_idele,kernel_infinite]
  · rw [push_idele,Measure.restrict_apply_univ,window_mass,one_smul]
end

section
local instance proof_ratDiscreteConsequences : MeasurableSpace ℚˣ := ⊤

theorem normalized_haar_unique (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    ∃! μ : Measure G, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ := by
  let K : PositiveCompacts G := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  let μ : Measure G := Measure.haarMeasure K
  have prob : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  refine ⟨μ,⟨inferInstance,prob⟩,?_⟩
  rintro ν ⟨hν,pν⟩
  have hh : ν.map (MonoidHom.id G) = μ := compact_quotient ν μ _ continuous_id Function.surjective_id
  simpa using hh

theorem closed_arithmetic {k K : Type*} [Field k] [Field K] [Algebra k K] [IsGalois k K]
    [MeasurableSpace Gal(K/k)] [BorelSpace Gal(K/k)]
    (μ : Measure Gal(K/k)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (H : ClosedSubgroup Gal(K/k)) :
    (0 < μ (H : Set Gal(K/k)) ↔ FiniteDimensional k (IntermediateField.fixedField H.1)) ∧
    (0 < μ (H : Set Gal(K/k)) ↔ IsOpen (H : Set Gal(K/k))) ∧
    (FiniteDimensional k (IntermediateField.fixedField H.1) →
      μ (H : Set Gal(K/k)) = ((Module.finrank k (IntermediateField.fixedField H.1) : ℝ≥0∞))⁻¹) ∧
    (¬ FiniteDimensional k (IntermediateField.fixedField H.1) → μ (H : Set Gal(K/k)) = 0) := by
  let L := IntermediateField.fixedField H.1
  have hm := field_mass μ L
  have eq : L.fixingSubgroup = H.1 := InfiniteGalois.fixingSubgroup_fixedField H
  rw [eq] at hm
  have ho := InfiniteGalois.isOpen_iff_finite L
  change IsOpen (L.fixingSubgroup : Set Gal(K/k)) ↔ FiniteDimensional k L at ho
  rw [eq] at ho
  have hpos : 0 < μ (H : Set Gal(K/k)) ↔ FiniteDimensional k L := by
    constructor
    · intro hp; by_contra hn; exact hp.ne' (hm.2 hn)
    · intro hf
      change 0 < μ (H.1 : Set Gal(K/k))
      rw [hm.1 hf]; simp
  exact ⟨hpos,hpos.trans ho.symm,hm⟩

theorem scale_product (ν : Measure LocalUnits) [IsProbabilityMeasure ν] (c : ℝ≥0) (hc : c ≠ 0) :
    (c • kernelMeasure).prod (c⁻¹ • ν) = kernelMeasure.prod ν := by
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,mul_inv_cancel₀ hc,one_smul]
end

section
local instance proof_ratDiscreteFull : MeasurableSpace ℚˣ := ⊤
local instance proof_primeFull (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem full :
    (∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
      ∃! μ : Measure G, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ) ∧
    (∀ {k K : Type*} [Field k] [Field K] [Algebra k K] [IsGalois k K]
      [MeasurableSpace Gal(K/k)] [BorelSpace Gal(K/k)] (μ : Measure Gal(K/k))
      [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] (H : ClosedSubgroup Gal(K/k)),
      (0 < μ (H : Set Gal(K/k)) ↔ FiniteDimensional k (IntermediateField.fixedField H.1)) ∧
      (0 < μ (H : Set Gal(K/k)) ↔ IsOpen (H : Set Gal(K/k))) ∧
      (FiniteDimensional k (IntermediateField.fixedField H.1) →
        μ (H : Set Gal(K/k)) = ((Module.finrank k (IntermediateField.fixedField H.1) : ℝ≥0∞))⁻¹) ∧
      (¬ FiniteDimensional k (IntermediateField.fixedField H.1) → μ (H : Set Gal(K/k)) = 0)) ∧
    (∀ {G D : Type*} [Group G] [Group D] [TopologicalSpace G] [TopologicalSpace D]
      [IsTopologicalGroup G] [IsTopologicalGroup D] [CompactSpace D]
      [MeasurableSpace G] [MeasurableSpace D] [BorelSpace G] [BorelSpace D]
      (μ : Measure G) (ν : Measure D) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [Finite D] [DiscreteTopology D]
      (f : G →* D), Continuous f → Function.Surjective f → ∀ d : D,
        μ (f ⁻¹' {d}) = ((Nat.card D : ℝ≥0∞))⁻¹) ∧
    (∃ e : RationalIdele ≃ SplitCoord, ∀ w : SplitCoord,
      (e.symm w).arch = (w.1.1.val:ℝ) * Real.exp w.1.2 ∧
      ∀ p : Nat.Primes, (e.symm w).finite p = (w.1.1.val:ℚ_[p.val]) * (w.2 p:ℚ_[p.val])) ∧
    (∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
      [BorelSpace G] (μ : Measure G) (ν : Measure LocalUnits) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (f : G →* LocalUnits), Continuous f → Function.Surjective f →
      μ.map f = ν ∧ (kernelMeasure.prod ν).map Prod.snd = (∞:ℝ≥0∞) • ν ∧
      ((kernelMeasure.restrict unitWindow).prod ν).map Prod.snd = ν ∧
      (∀ η : Measure LocalUnits, SFinite η → kernelMeasure.prod ν = kernelMeasure.prod η → ν = η) ∧
      (∀ c : ℝ≥0, c ≠ 0 → (c • kernelMeasure).prod (c⁻¹ • ν) = kernelMeasure.prod ν)) := by
  refine ⟨normalized_haar_unique,@closed_arithmetic,@finite_cylinder,⟨splitIdele,fun _ => ⟨rfl,fun _ => rfl⟩⟩,?_⟩
  intro G _ _ _ _ _ μ ν _ _ _ _ f hc hs
  exact ⟨compact_quotient μ ν f hc hs,raw_projection ν,cutoff_projection ν,
    fun η _ h => quotient_unique ν η h,scale_product ν⟩
end

end OMA.S_mo_113922

theorem OMA.solution : type_of% @OMA.S_mo_113922.main := by
  exact OMA.S_mo_113922.full
