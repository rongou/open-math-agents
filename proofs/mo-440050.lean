import OMAStatements.S_mo_440050

/- The denominator subdivision uses the argument in Mathlib.NumberTheory.WellApproximable.
Portions adapted from Oliver Nash’s formalization. Copyright (c) 2022 Oliver Nash.
Released under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0). -/

noncomputable section
open AddCircle MeasureTheory MeasureTheory.Measure Filter Set Metric Function
open scoped Topology Pointwise
namespace OMA.S_mo_440050

section
local instance proof_primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem character_conductor (k : ℤ) (p : Nat.Primes) (n : ℕ) :
    residue p n (diagonal k) = 0 ↔ ((p.val:ℤ)^n) ∣ k := by
  simp [residue,diagonal,ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem local_annihilator (k : ℤ) (p : Nat.Primes) :
    (∀ n : ℕ, residue p n (diagonal k) = 0) ↔ k=0 := by
  constructor
  · intro h
    by_contra nz
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt k.natAbs p.property.one_lt
    have hd := (character_conductor k p n).mp (h n)
    have ha := Int.natAbs_dvd_natAbs.mpr hd
    have hp : p.val^n ∣ k.natAbs := by simpa using ha
    exact hn.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) hp)
  · rintro rfl n; simp [character_conductor]

theorem global_annihilator (k : ℤ) :
    (∀ p : Nat.Primes, residue p 1 (diagonal k) = 0) ↔ k=0 := by
  constructor
  · intro h
    by_contra nz
    obtain ⟨n,hn,pr⟩ := Nat.exists_infinite_primes (k.natAbs+1)
    let p : Nat.Primes := ⟨n,pr⟩
    have hd := (character_conductor k p 1).mp (h p)
    have ha := Int.natAbs_dvd_natAbs.mpr hd
    have hp : n ∣ k.natAbs := by simpa [p] using ha
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) hp
    omega
  · rintro rfl p; simp [character_conductor]
end

section


theorem large_factor (K n : ℕ) (hn : K.factorial < n) :
    ∃ p : Nat.Primes, K < p.val^(n.factorization p.val) := by
  by_contra! h
  have nz : n ≠ 0 := by have := Nat.factorial_pos K; omega
  have hd : n ∣ K.factorial := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
    intro p e hp he
    apply Nat.dvd_factorial (pow_pos hp.pos _)
    exact (Nat.pow_le_pow_right hp.pos ((hp.pow_dvd_iff_le_factorization nz).mp he)).trans (h ⟨p,hp⟩)
  exact hn.not_ge (Nat.le_of_dvd (Nat.factorial_pos K) hd)

theorem nearby_coprime (p : Nat.Primes) (z : ℤ) :
    ∃ u : ℤ, u.natAbs.Coprime p.val ∧ (u=z ∨ u=z+1) := by
  by_cases h : (p.val:ℤ) ∣ z
  · refine ⟨z+1,(p.property.coprime_iff_not_dvd.mpr ?_).symm,Or.inr rfl⟩
    intro bad
    have hz : (p.val:ℤ) ∣ z+1 := Int.natAbs_dvd_natAbs.mp (by simpa using bad)
    have ho : (p.val:ℤ) ∣ 1 := by simpa using dvd_sub hz h
    have hnat : p.val ∣ 1 := by exact_mod_cast ho
    exact p.property.not_dvd_one hnat
  · refine ⟨z,(p.property.coprime_iff_not_dvd.mpr ?_).symm,Or.inl rfl⟩
    intro hd; apply h; exact Int.natAbs_dvd_natAbs.mp (by simpa using hd)

theorem prime_grid (p : Nat.Primes) (e : ℕ) (x : UnitAddCircle) :
    ∃ u : UnitAddCircle, addOrderOf u = p.val^e ∧ dist x u ≤ 1 / ((p.val ^ e : ℕ) : ℝ) := by
  induction x using QuotientAddGroup.induction_on with
  | _ a =>
    let N := p.val^e
    have pos : (0:ℝ)<N := by exact_mod_cast pow_pos p.property.pos e
    obtain ⟨b,hb,hcase⟩ := nearby_coprime p ⌊a*(N:ℝ)⌋
    have ord := AddCircle.addOrderOf_div_of_gcd_eq_one' (p:=(1:ℝ)) (m:=b) (n:=N)
      (pow_pos p.property.pos e) (hb.pow_right e)
    refine ⟨((b:ℝ)/(N:ℝ):ℝ),by simpa using ord,?_⟩
    have near : |a*(N:ℝ)-(b:ℝ)| ≤ 1 := by
      have h1 := Int.floor_le (a*(N:ℝ))
      have h2 := Int.lt_floor_add_one (a*(N:ℝ))
      rcases hcase with rfl | rfl <;> push_cast <;> apply abs_le.mpr <;> constructor <;> linarith
    have normbound : ‖(((a-(b:ℝ)/(N:ℝ) : ℝ) : UnitAddCircle))‖ ≤ |a-(b:ℝ)/(N:ℝ)| :=
      QuotientAddGroup.norm_mk_le_norm
    rw [dist_eq_norm]
    change ‖(((a-(b:ℝ)/(N:ℝ):ℝ) : UnitAddCircle))‖ ≤ 1/(N:ℝ)
    apply normbound.trans
    rw [show a-(b:ℝ)/(N:ℝ)=(a*(N:ℝ)-(b:ℝ))/(N:ℝ) by field_simp,abs_div,abs_of_pos pos]
    exact div_le_div_of_nonneg_right near pos.le
end

section


theorem meshes (r : ℝ) (hr : 0<r) :
    ∀ᶠ n : ℕ in atTop, ∀ x : UnitAddCircle, ∃ y : UnitAddCircle, addOrderOf y=n ∧ dist x y<r := by
  obtain ⟨K,hK⟩ := exists_nat_gt (1/r)
  filter_upwards [eventually_gt_atTop K.factorial] with n hn
  intro x
  obtain ⟨p,hp⟩ := large_factor K n hn
  let m := n/(p.val^(n.factorization p.val))
  have nz : n≠0 := by have := Nat.factorial_pos K; omega
  have hm : 0 < m := Nat.ordCompl_pos p.val nz
  let z : UnitAddCircle := (((1:ℝ)/m:ℝ):UnitAddCircle)
  have hz : addOrderOf z = m := by
    simpa [z] using (AddCircle.addOrderOf_div_of_gcd_eq_one (p:=(1:ℝ)) hm (Nat.gcd_one_left m))
  obtain ⟨u,hu,hd⟩ := prime_grid p (n.factorization p.val) (x-z)
  refine ⟨u+z,?_,?_⟩
  · rw [(AddCommute.all u z).addOrderOf_add_eq_mul_addOrderOf_of_coprime (by
      rw [hu,hz]; exact (Nat.coprime_ordCompl p.property nz).pow_left _),hu,hz]
    exact Nat.ordProj_mul_ordCompl_eq_self n p.val
  · have heq : dist x (u+z) = dist (x-z) u := by
      rw [← dist_add_right (x-z) u z,sub_add_cancel]
    rw [heq]; apply lt_of_le_of_lt hd
    have hb : 1/r < ((p.val ^ n.factorization p.val : ℕ):ℝ) :=
      hK.trans (by exact_mod_cast hp)
    have hpos : 0 < ((p.val ^ n.factorization p.val : ℕ):ℝ) := by exact_mod_cast pow_pos p.property.pos _
    apply (div_lt_iff₀ hpos).mpr
    simpa [mul_comm] using (div_lt_iff₀ hr).mp hb

theorem extend_radii (δ : ℕ → ℝ)
    (shrinking : ∀ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) →
      (∀ᵐ x, x ∉ addWellApproximable UnitAddCircle a) ∨ ∀ᵐ x, x ∈ addWellApproximable UnitAddCircle a) :
    (∀ᵐ x, x ∉ addWellApproximable UnitAddCircle δ) ∨ ∀ᵐ x, x ∈ addWellApproximable UnitAddCircle δ := by
  let a := fun n => max (δ n) 0
  have same : addWellApproximable UnitAddCircle a = addWellApproximable UnitAddCircle δ := by
    have levels (n : ℕ) : approxAddOrderOf UnitAddCircle n (a n) = approxAddOrderOf UnitAddCircle n (δ n) := by
      by_cases h : 0 ≤ δ n
      · simp [a,max_eq_left h]
      · have hh := le_of_not_ge h
        change thickening (max (δ n) 0) _ = thickening (δ n) _
        rw [max_eq_right hh,thickening_of_nonpos le_rfl,thickening_of_nonpos hh]
    unfold addWellApproximable
    simp_rw [levels]
  by_cases ht : Tendsto a atTop (𝓝 0)
  · simpa only [same] using shrinking a ht
  · right
    rw [Metric.tendsto_nhds] at ht
    push Not at ht
    obtain ⟨r,hr,hi⟩ := ht
    apply Filter.Eventually.of_forall
    intro x
    apply (UnitAddCircle.mem_addWellApproximable_iff _ x).mpr
    rw [← Nat.frequently_atTop_iff_infinite]
    apply (hi.and_eventually ((meshes r hr).and (eventually_gt_atTop 0))).mono
    rintro n ⟨hn,hmesh,hn0⟩
    have hδ : r ≤ δ n := by
      have ha : 0 ≤ a n := le_max_right _ _
      rw [Real.dist_eq,sub_zero,abs_of_nonneg ha] at hn
      exact (le_max_iff.mp hn).resolve_right (not_le.mpr hr)
    obtain ⟨y,hy,hd⟩ := hmesh x
    apply (UnitAddCircle.mem_approxAddOrderOf_iff hn0).mp
    apply mem_approx_add_orderOf_iff.mpr
    exact ⟨y,hy,hd.trans_le hδ⟩
end

section


theorem shift_order (p : Nat.Primes) (e : ℕ) : addOrderOf (shift p e) = p.val^e := by
  simpa [shift] using AddCircle.addOrderOf_div_of_gcd_eq_one (p:=(1:ℝ)) (m:=1)
    (pow_pos p.property.pos e) (Nat.gcd_one_left _)

theorem frequency_restriction (f : UnitAddCircle → ℂ) (u : UnitAddCircle)
    (h : ∀ᵐ x ∂haarAddCircle, f (u+x) = f x) (k : ℤ) (hk : fourierCoeff f k ≠ 0) :
    (addOrderOf u : ℤ) ∣ k := by
  have mulchar (a b : UnitAddCircle) :
      fourier (-k) (a+b) = fourier (-k) a * fourier (-k) b := by
    simp only [fourier_apply,smul_add,toCircle_add,Circle.coe_mul]
  have lock : fourierCoeff f k = fourier (-k) u * fourierCoeff f k := by
    unfold fourierCoeff
    calc
      _ = ∫ x : UnitAddCircle, fourier (-k) (u+x) • f (u+x) ∂haarAddCircle :=
        (integral_add_left_eq_self (fun x : UnitAddCircle => fourier (-k) x • f x) u).symm
      _ = ∫ x : UnitAddCircle, fourier (-k) u * (fourier (-k) x • f x) ∂haarAddCircle := by
        apply integral_congr_ae
        filter_upwards [h] with x hx
        simp [hx,mulchar,smul_eq_mul,mul_assoc,-fourier_apply]
      _ = _ := integral_const_mul _ _
  have hc : fourier (-k) u = 1 := by
    apply mul_right_cancel₀ hk
    simpa using lock.symm
  have hcirc : toCircle ((-k) • u) = toCircle (0 : UnitAddCircle) := by
    apply Subtype.ext
    rw [toCircle_zero,Circle.coe_one]
    exact hc
  have hz := (injective_toCircle (T:=(1:ℝ)) one_ne_zero) hcirc
  exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr (by simpa using hz)

theorem spectral_residue (f : UnitAddCircle → ℂ) (p : Nat.Primes) (e : ℕ)
    (h : ∀ᵐ x ∂haarAddCircle, f (shift p e+x) = f x) (k : ℤ) (hk : fourierCoeff f k ≠ 0) :
    residue p e (diagonal k) = 0 := by
  apply (character_conductor k p e).2
  simpa only [shift_order, Nat.cast_pow] using frequency_restriction f (shift p e) h k hk
end

section


theorem event_zero_one {s : Set UnitAddCircle} (hs : MeasurableSet s)
    (hf : ∀ k : ℤ, fourierCoeff (eventFunction s) k ≠ 0 → k=0) :
    unitHaar s = 0 ∨ unitHaar s = 1 := by
  let f := eventFunction s
  have mem : MemLp f 2 unitHaar := (memLp_const (1:ℂ)).indicator hs
  have parseval := tsum_sq_fourierCoeff mem.toLp
  have eqc := fourierCoeff_congr_ae mem.coeFn_toLp
  rw [eqc,tsum_eq_single (0:ℤ) (fun k hk => by
    have hz : fourierCoeff f k = 0 := by_contra (fun hn => hk (hf k hn))
    simp [hz])] at parseval
  have c0 : fourierCoeff f 0 = (unitHaar.real s : ℂ) := by
    simp [fourierCoeff,f,eventFunction,integral_indicator hs,Measure.real_def]
  have en : (∫ x, ‖f x‖^2 ∂unitHaar) = unitHaar.real s := by
    have eq : (fun x => ‖f x‖^2) = s.indicator (fun _ => (1:ℝ)) := by
      funext x; by_cases h : x ∈ s <;> simp [f,eventFunction,h]
    rw [eq,integral_indicator hs]; simp
  have aeint : (∫ x, ‖(MemLp.toLp f mem : Lp ℂ 2 unitHaar) x‖^2 ∂unitHaar) = ∫ x, ‖f x‖^2 ∂unitHaar := by
    apply integral_congr_ae
    filter_upwards [mem.coeFn_toLp] with x hx; rw [hx]
  rw [c0,aeint,en,Complex.norm_real,Real.norm_of_nonneg measureReal_nonneg] at parseval
  have cases : unitHaar.real s=0 ∨ unitHaar.real s=1 := by
    apply (mul_eq_zero.mp (by linarith [parseval] : unitHaar.real s * (unitHaar.real s-1)=0)).imp id
    exact fun h => sub_eq_zero.mp h
  rcases cases with hz | ho
  · left; simpa [measureReal_def,ENNReal.toReal_eq_zero_iff,measure_ne_top] using hz
  · right; calc
      unitHaar s = ENNReal.ofReal (unitHaar.real s) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ = 1 := by rw [ho,ENNReal.ofReal_one]

theorem local_zero_one (p : Nat.Primes) {s : Set UnitAddCircle} (hs : MeasurableSet s)
    (h : ∀ e : ℕ, ∀ᵐ x ∂unitHaar, eventFunction s (shift p e+x) = eventFunction s x) :
    unitHaar s = 0 ∨ unitHaar s = 1 :=
  event_zero_one hs fun k hk => (local_annihilator k p).mp fun e => spectral_residue _ p e (h e) k hk

theorem global_zero_one {s : Set UnitAddCircle} (hs : MeasurableSet s)
    (h : ∀ p : Nat.Primes, ∀ᵐ x ∂unitHaar, eventFunction s (shift p 1+x) = eventFunction s x) :
    unitHaar s = 0 ∨ unitHaar s = 1 :=
  event_zero_one hs fun k hk => (global_annihilator k).mp fun p => spectral_residue _ p 1 (h p) k hk
end

section


theorem affine_preserves (p : Nat.Primes) (b : UnitAddCircle) :
    MeasurePreserving (affine p b) haarAddCircle haarAddCircle := by
  have h := Measure.measurePreserving_zsmul (G:=UnitAddCircle) haarAddCircle
    (show (p.val:ℤ) ≠ 0 by exact_mod_cast p.property.ne_zero)
  have hh := (measurePreserving_add_right haarAddCircle b).comp h
  change MeasurePreserving (fun x : UnitAddCircle => p.val • x + b) _ _
  simpa only [Function.comp_def,natCast_zsmul] using hh

theorem iterate_ae {T : UnitAddCircle → UnitAddCircle}
    (mp : MeasurePreserving T haarAddCircle haarAddCircle) (f : UnitAddCircle → ℂ)
    (h : ∀ᵐ x ∂haarAddCircle, f (T x) = f x) :
    ∀ n : ℕ, ∀ᵐ x ∂haarAddCircle, f (T^[n] x) = f x := by
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    have hh := (mp.iterate n).quasiMeasurePreserving.ae h
    filter_upwards [hh,ih] with x hx hi
    rw [Function.iterate_succ_apply',hx,hi]

theorem iterate_shift (p : Nat.Primes) (b u x : UnitAddCircle) (e : ℕ) :
    (affine p b)^[e] (u+x) = (p.val^e) • u + (affine p b)^[e] x := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    simp [affine,smul_add,smul_smul,pow_succ',add_assoc]

theorem local_invariance (p : Nat.Primes) (b : UnitAddCircle) (f : UnitAddCircle → ℂ)
    (h : ∀ᵐ x ∂haarAddCircle, f (affine p b x) = f x) (e : ℕ) :
    ∀ᵐ x ∂haarAddCircle, f (shift p e+x) = f x := by
  have hi := iterate_ae (affine_preserves p b) f h e
  have hu := (measurePreserving_add_left haarAddCircle (shift p e)).quasiMeasurePreserving.ae hi
  have hz : (p.val^e) • shift p e = 0 := by rw [← shift_order p e]; exact addOrderOf_nsmul_eq_zero _
  filter_upwards [hu,hi] with x hh hx
  rw [← hh,iterate_shift,hz,zero_add,hx]
end

section


theorem volume_unit : (volume : Measure UnitAddCircle) = unitHaar := by
  simp [volume_eq_smul_haarAddCircle,unitHaar]

theorem ae_cases_of_mass {s : Set UnitAddCircle} (hs : MeasurableSet s)
    (h : unitHaar s=0 ∨ unitHaar s=1) :
    s =ᵐ[unitHaar] (∅:Set _) ∨ s =ᵐ[unitHaar] univ := by
  rcases h with hn | hp
  · left; rw [eventuallyEq_empty,ae_iff]; simpa using hn
  · right; rw [eventuallyEq_univ,mem_ae_iff,prob_compl_eq_one_sub hs,hp,tsub_self]

theorem adelic_ergodic (p : Nat.Primes) (b : UnitAddCircle) : Ergodic (affine p b) volume := by
  rw [volume_unit]
  refine { affine_preserves p b with aeconst_set := ?_ }
  intro s hs heq
  have h : ∀ᵐ x ∂unitHaar, eventFunction s (affine p b x) = eventFunction s x := by
    apply Eventually.of_forall
    intro x
    have hh : affine p b x ∈ s ↔ x ∈ s := Set.ext_iff.mp heq x
    by_cases hx : x ∈ s
    · simp [eventFunction,hx,hh.mpr hx]
    · simp [eventFunction,hx,mt hh.mp hx]
  have cases := ae_cases_of_mass hs (local_zero_one p hs (local_invariance p b _ h))
  exact eventuallyConst_set'.mpr cases

theorem global_vadd {s : Set UnitAddCircle} (hs : MeasurableSet s)
    (h : ∀ p : Nat.Primes, shift p 1 +ᵥ s =ᵐ[volume] s) :
    s =ᵐ[volume] (∅:Set _) ∨ s =ᵐ[volume] univ := by
  simp only [volume_unit] at h ⊢
  apply ae_cases_of_mass hs
  apply global_zero_one hs
  intro p
  let u := shift p 1
  have hu := (measurePreserving_add_left unitHaar u).quasiMeasurePreserving.ae (h p)
  filter_upwards [hu] with x hx
  have mem : u+x ∈ s ↔ x ∈ s := by
    change (u +ᵥ s : Set UnitAddCircle) (u+x) = s (u+x) at hx
    have hmem : (u+x ∈ u +ᵥ s) ↔ (u+x ∈ s) := iff_of_eq hx
    simpa [Set.mem_vadd_set_iff_neg_vadd_mem] using hmem.symm
  by_cases hi : x ∈ s
  · simp [eventFunction,← show u = shift p 1 from rfl,hi,mem.mpr hi]
  · simp [eventFunction,← show u = shift p 1 from rfl,hi,mt mem.mp hi]
end

section


def slice (δ : ℕ → ℝ) (P : ℕ → Prop) : Set UnitAddCircle :=
  blimsup (fun n => approxAddOrderOf UnitAddCircle n (δ n)) atTop P

theorem slice_measurable (δ : ℕ → ℝ) (P : ℕ → Prop) : MeasurableSet (slice δ P) :=
  MeasurableSet.measurableSet_blimsup fun _ _ => isOpen_thickening.measurableSet

theorem slice_cases (δ : ℕ → ℝ) (hd : Tendsto δ atTop (𝓝 0)) (P : ℕ → Prop)
    (p : Nat.Primes) (b : UnitAddCircle)
    (step : ∀ n, P n → affine p b '' approxAddOrderOf UnitAddCircle n (δ n) ⊆
      approxAddOrderOf UnitAddCircle n (p.val * δ n)) :
    slice δ P =ᵐ[volume] (∅:Set _) ∨ slice δ P =ᵐ[volume] univ := by
  apply (adelic_ergodic p b).ae_empty_or_univ_of_image_ae_le (slice_measurable δ P).nullMeasurableSet
  have inc : affine p b '' slice δ P ⊆ slice (fun n => p.val * δ n) P :=
    (sSupHom.setImage (affine p b)).apply_blimsup_le.trans (mono_blimsup step)
  apply (LE.le.eventuallyLE inc).congr EventuallyEq.rfl
  exact blimsup_thickening_mul_ae_eq volume P (fun n => {y : UnitAddCircle | addOrderOf y=n})
    (Nat.cast_pos.mpr p.property.pos) _ hd

theorem prime_step (p : Nat.Primes) (n : ℕ) (d : ℝ) (hn : ¬p.val ∣ n) :
    affine p 0 '' approxAddOrderOf UnitAddCircle n d ⊆ approxAddOrderOf UnitAddCircle n (p.val*d) := by
  rw [show affine p 0 = fun x : UnitAddCircle => p.val • x by funext x; simp [affine]]
  exact
    (approxAddOrderOf.image_nsmul_subset_of_coprime (A:=UnitAddCircle) d p.property.pos
      (p.property.coprime_iff_not_dvd.mpr hn).symm)

theorem single_prime_step (p : Nat.Primes) (n : ℕ) (d : ℝ) (hn : p.val ∣ n) (hh : ¬p.val^2 ∣ n) :
    affine p (shift p 1) '' approxAddOrderOf UnitAddCircle n d ⊆
      approxAddOrderOf UnitAddCircle n (p.val*d) := by
  obtain ⟨m,rfl⟩ := hn
  have cp : p.val.Coprime m := p.property.coprime_iff_not_dvd.mpr <| by
    rintro ⟨l,rfl⟩; exact hh ⟨l,by ring⟩
  rintro z ⟨x,hx,rfl⟩
  have hx' : p.val • x ∈ approxAddOrderOf UnitAddCircle m (p.val*d) :=
    approxAddOrderOf.image_nsmul_subset d m p.property.pos ⟨x,by simpa [Nat.mul_comm] using hx,rfl⟩
  have hc : (addOrderOf (shift p 1)).Coprime m := by simpa [shift_order] using cp
  have tr := approxAddOrderOf.vadd_subset_of_coprime (p.val*d) hc
    (Set.vadd_mem_vadd_set hx')
  simpa [affine,shift_order,add_comm] using tr

theorem repeated_prime_step (p : Nat.Primes) (δ : ℕ → ℝ) :
    shift p 1 +ᵥ slice δ (fun n => 0<n ∧ p.val^2 ∣ n) =
      slice δ (fun n => 0<n ∧ p.val^2 ∣ n) := by
  let v := (AddAction.toPerm (shift p 1) : Equiv.Perm UnitAddCircle).toOrderIsoSet
  change v (blimsup _ _ _) = _
  rw [OrderIso.apply_blimsup]
  apply blimsup_congr (Eventually.of_forall ?_)
  intro n hn
  apply approxAddOrderOf.vadd_eq_of_mul_dvd (δ n) hn.1
  simpa [shift_order] using hn.2
end

section


theorem adelic_shrinking (δ : ℕ → ℝ) (hd : Tendsto δ atTop (𝓝 0)) :
    (∀ᵐ x, x ∉ addWellApproximable UnitAddCircle δ) ∨ ∀ᵐ x, x ∈ addWellApproximable UnitAddCircle δ := by
  let E := addWellApproximable UnitAddCircle δ
  let A := fun p : Nat.Primes => slice δ (fun n => 0<n ∧ ¬p.val ∣ n)
  let B := fun p : Nat.Primes => slice δ (fun n => 0<n ∧ p.val ∣ n ∧ ¬p.val^2 ∣ n)
  let C := fun p : Nat.Primes => slice δ (fun n => 0<n ∧ p.val^2 ∣ n)
  have split (p : Nat.Primes) : E = A p ∪ B p ∪ C p := by
    simp only [E,A,B,C,slice,addWellApproximable,← sup_eq_union,← blimsup_or_eq_sup,← and_or_left]
    congr
    ext n
    tauto
  have mE : MeasurableSet E := slice_measurable δ (fun n => 0<n)
  have first (p : Nat.Primes) : A p =ᵐ[volume] (∅:Set _) ∨ A p =ᵐ[volume] univ :=
    slice_cases δ hd _ p 0 (fun n hn => prime_step p n _ hn.2)
  have second (p : Nat.Primes) : B p =ᵐ[volume] (∅:Set _) ∨ B p =ᵐ[volume] univ :=
    slice_cases δ hd _ p (shift p 1) (fun n hn => single_prime_step p n _ hn.2.1 hn.2.2)
  change (∀ᵐ x, x ∉ E) ∨ E ∈ ae volume
  rw [← eventuallyEq_empty,← eventuallyEq_univ]
  by_cases h : ∃ p : Nat.Primes, A p =ᵐ[volume] univ ∨ B p =ᵐ[volume] univ
  · obtain ⟨p,hp⟩ := h
    right; rw [split p]
    rcases hp with a | b
    · exact union_ae_eq_univ_of_ae_eq_univ_left (union_ae_eq_univ_of_ae_eq_univ_left a)
    · exact union_ae_eq_univ_of_ae_eq_univ_left (union_ae_eq_univ_of_ae_eq_univ_right b)
  · apply global_vadd mE
    intro p
    have a := (first p).resolve_right (fun v => h ⟨p,Or.inl v⟩)
    have b := (second p).resolve_right (fun v => h ⟨p,Or.inr v⟩)
    have ec : E =ᵐ[volume] C p := by
      rw [split p]
      exact union_ae_eq_right_of_ae_eq_empty ((union_ae_eq_right_of_ae_eq_empty a).trans b)
    have qmp := (measurePreserving_vadd (-(shift p 1)) (volume : Measure UnitAddCircle)).quasiMeasurePreserving
    exact (qmp.vadd_ae_eq_of_ae_eq _ ec).trans (((repeated_prime_step p δ).eventuallyEq).trans ec.symm)

theorem full_radii (δ : ℕ → ℝ) :
    (∀ᵐ x, x ∉ addWellApproximable UnitAddCircle δ) ∨ ∀ᵐ x, x ∈ addWellApproximable UnitAddCircle δ :=
  extend_radii δ adelic_shrinking
end

section
local instance proof_primeAdeles (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem coordinate_kernel (p : Nat.Primes) (a : IntegralAdeles) :
    (∀ e : ℕ, residue p e a = 0) ↔ a p = 0 := by
  simpa only [residue,map_zero] using (PadicInt.ext_of_toZModPow (x:=a p) (y:=0))

theorem off_diagonal : ∃ a : IntegralAdeles, a ≠ 0 ∧ ∀ p : Nat.Primes, residue p 1 a=0 := by
  let a : IntegralAdeles := fun p => (p.val : ℤ_[p.val])
  refine ⟨a,?_,?_⟩
  · intro eq
    let pr : Nat.Primes := ⟨2,Nat.prime_two⟩
    have h := congrFun eq pr
    change ((2:ℕ) : ℤ_[2]) = 0 at h
    norm_num at h
  · intro p
    have hz : residue p 1 (diagonal (p.val:ℤ)) = 0 := (character_conductor _ _ _).mpr (by simp)
    simpa only [a,residue,diagonal,Int.cast_natCast] using hz
end

section
local instance proof_primeFull (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem full :
    (∀ δ : ℕ → ℝ, (∀ᵐ x, x ∉ addWellApproximable UnitAddCircle δ) ∨
      ∀ᵐ x, x ∈ addWellApproximable UnitAddCircle δ) ∧
    (∀ p : Nat.Primes, ∀ b : UnitAddCircle, Ergodic (affine p b) volume) ∧
    (∀ (s : Set UnitAddCircle), MeasurableSet s →
      (∀ p : Nat.Primes, ∀ᵐ x ∂unitHaar, eventFunction s (shift p 1+x) = eventFunction s x) →
      unitHaar s=0 ∨ unitHaar s=1) ∧
    (∀ (f : UnitAddCircle → ℂ) (p : Nat.Primes) (e : ℕ),
      (∀ᵐ x ∂unitHaar, f (shift p e+x) = f x) →
      ∀ k : ℤ, fourierCoeff f k ≠ 0 → residue p e (diagonal k) = 0) ∧
    (∀ (k : ℤ) (p : Nat.Primes), (∀ e : ℕ, residue p e (diagonal k)=0) ↔ k=0) ∧
    (∀ k : ℤ, (∀ p : Nat.Primes, residue p 1 (diagonal k)=0) ↔ k=0) ∧
    (∀ (p : Nat.Primes) (a : IntegralAdeles), (∀ e : ℕ, residue p e a=0) ↔ a p=0) ∧
    (∃ a : IntegralAdeles, a ≠ 0 ∧ ∀ p : Nat.Primes, residue p 1 a=0) := by
  exact ⟨full_radii,adelic_ergodic,fun _ hs h => global_zero_one hs h,spectral_residue,
    local_annihilator,global_annihilator,coordinate_kernel,off_diagonal⟩
end

end OMA.S_mo_440050

theorem OMA.solution : type_of% @OMA.S_mo_440050.main := by
  exact OMA.S_mo_440050.full
