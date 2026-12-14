import OMAReductions.R_Erdos50_erdos_50_R3
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace OMA.R_Erdos50_erdos_50_R3_H4_R2
open Finset Set Real
open scoped BigOperators Classical

private def primeSet (D : Finset ℕ) : Prop := ∀ p ∈ D,Nat.Prime p
private noncomputable def atom (D : Finset ℕ) := ∑ p ∈ D,-Real.log (1-1/(p:ℝ))
private def num (D : Finset ℕ) := ∏ p ∈ D,(p-1)
private def den (D : Finset ℕ) := ∏ p ∈ D,p

private theorem den_pos {D : Finset ℕ} (h : primeSet D) : 0 < den D := prod_pos fun p hp => (h p hp).pos

private theorem atom_ratio {D : Finset ℕ} (h : primeSet D) :
    Real.exp (-(atom D)) = (num D:ℝ)/(den D:ℝ) := by
  unfold atom num den
  rw [← sum_neg_distrib,Real.exp_sum]
  push_cast
  rw [←prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  have pr := h _ hp
  have two := pr.two_le
  have pp : (1:ℝ) < p := by exact_mod_cast (show 1 < p from two)
  have ppos : 0 < (p:ℝ) := by linarith
  have small : 0 < 1-1/(p:ℝ) := sub_pos.mpr ((div_lt_one ppos).mpr pp)
  rw [neg_neg,Real.exp_log small,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
  field_simp

/-- The greatest prime of a nonempty subset is forced by its atom.
It divides the denominator of its totient product, and cannot divide
any numerator factor coming from that same subset. -/
private theorem greatest_mem {S T : Finset ℕ} (hs : primeSet S) (ht : primeSet T)
    (nonempty : S.Nonempty) (eq : atom S=atom T) : S.max' nonempty ∈ T := by
  let p := S.max' nonempty
  have pin : p ∈ S := max'_mem _ _
  have prime := hs _ pin
  have hratio : (num S:ℝ)/(den S:ℝ)=(num T:ℝ)/(den T:ℝ) :=
    (atom_ratio hs).symm.trans ((congrArg (fun x => Real.exp (-x)) eq).trans (atom_ratio ht))
  have ds : (den S:ℝ) ≠ 0 := by exact_mod_cast (den_pos hs).ne'
  have dt : (den T:ℝ) ≠ 0 := by exact_mod_cast (den_pos ht).ne'
  have mulNat : num S*den T=num T*den S := by exact_mod_cast (div_eq_div_iff ds dt).mp hratio
  have d : p ∣ den S := dvd_prod_of_mem (fun q : ℕ => q) pin
  have both : p ∣ num S*den T := mulNat ▸ dvd_mul_of_dvd_right d _
  rcases prime.dvd_mul.mp both with top | bottom
  · obtain ⟨q,hq,dq⟩ := prime.prime.exists_mem_finset_dvd top
    have bound : q ≤ p := S.le_max' _ hq
    have two := (hs _ hq).two_le
    have impossible := Nat.le_of_dvd (by omega : 0 < q-1) dq
    omega
  · obtain ⟨q,hq,dq⟩ := prime.prime.exists_mem_finset_dvd bottom
    change p ∈ T
    rw [(Nat.prime_dvd_prime_iff_eq prime (ht _ hq)).mp dq]
    exact hq

/-- Distinct sets of primes yield distinct logarithmic totient atoms,
even though numerator factors can cancel smaller denominator primes. -/
theorem atom_injective (S T : Finset ℕ) (hs : primeSet S) (ht : primeSet T) (eq : atom S=atom T) : S=T := by
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with empty | ne
    · subst S
      rcases T.eq_empty_or_nonempty with empty | ne
      · exact empty.symm
      · exact False.elim (notMem_empty _ (greatest_mem ht hs ne eq.symm))
    · let p := S.max' ne
      have sp : p ∈ S := max'_mem _ _
      have tp : p ∈ T := greatest_mem hs ht ne eq
      have ls := sum_erase_add S (fun q : ℕ => -Real.log (1-1/(q:ℝ))) sp
      have lt' := sum_erase_add T (fun q : ℕ => -Real.log (1-1/(q:ℝ))) tp
      have small : atom (S.erase p)=atom (T.erase p) := by
        unfold atom at eq ⊢
        exact add_right_cancel (ls.trans (eq.trans lt'.symm))
      have same := ih (S.erase p) (erase_ssubset sp) (T.erase p)
        (fun _ h => hs _ (mem_of_mem_erase h)) (fun _ h => ht _ (mem_of_mem_erase h)) small
      simpa [insert_erase sp,insert_erase tp] using congrArg (insert p) same


private noncomputable def primes (z : ℝ) := Nat.primesBelow (⌊z⌋₊+1)
private noncomputable def factor (D : Finset ℕ) : ℝ := ∏ p ∈ D,((p:ℝ)-1)
private noncomputable def normalizer (z : ℝ) := ∏ p ∈ primes z,(1-1/(p:ℝ))
private noncomputable def mass (z : ℝ) (J : Set ℝ) := ∑ D ∈ (primes z).powerset,
  if atom D ∈ J then normalizer z/factor D else 0

private theorem subset_primes {z : ℝ} {D : Finset ℕ} (hd : D ⊆ primes z) : primeSet D :=
  fun _ h => Nat.prime_of_mem_primesBelow (hd h)

/-- No other subset can contribute to the mass at this point. -/
theorem singleton_mass (z : ℝ) (D : Finset ℕ) (hd : D ⊆ primes z) :
    mass z {atom D} = normalizer z/factor D := by
  classical
  unfold mass
  rw [sum_eq_single D]
  · simp
  · intro E he ne
    have diff : atom E ≠ atom D := fun eq => ne (atom_injective E D (subset_primes (mem_powerset.mp he)) (subset_primes hd) eq)
    simp only [Set.mem_singleton_iff, diff, if_false]
  · exact fun h => False.elim (h (mem_powerset.mpr hd))

private def cut (b : Bool) (x : ℝ) : Set ℝ := if b then Iic x else Iio x
private def band (a b : Bool) (s t : ℝ) : Set ℝ := {x | x ∉ cut a s ∧ x ∈ cut b t}
private def intervals (s t : ℝ) : Set (Set ℝ) := {Icc s t,Ico s t,Ioc s t,Ioo s t}

private theorem interval_modes (s t : ℝ) (J : Set ℝ) :
    J ∈ intervals s t ↔ ∃ a b : Bool, J=band a b s t := by
  have cc : band false true s t=Icc s t := by ext x; simp [band,cut]
  have co : band false false s t=Ico s t := by ext x; simp [band,cut]
  have oc : band true true s t=Ioc s t := by ext x; simp [band,cut]
  have oo : band true false s t=Ioo s t := by ext x; simp [band,cut]
  simp only [intervals,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨false,true,cc.symm⟩
    · exact ⟨false,false,co.symm⟩
    · exact ⟨true,true,oc.symm⟩
    · exact ⟨true,false,oo.symm⟩
  · rintro ⟨a,b,rfl⟩
    cases a <;> cases b <;> simp [cc,co,oc,oo]

private theorem cut_inclusion (a b : Bool) {s t : ℝ} (st : s < t) : cut a s ⊆ cut b t := by
  cases a <;> cases b <;> intro x hx <;> simp [cut] at hx ⊢ <;> linarith

private theorem band_mass (z : ℝ) (a b : Bool) {s t : ℝ} (st : s < t) :
    mass z (band a b s t) = mass z (cut b t)-mass z (cut a s) := by
  classical
  unfold mass
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro D _
  by_cases left : atom D ∈ cut a s
  · have right := cut_inclusion a b st left
    simp [band,left,right]
  · by_cases right : atom D ∈ cut b t <;> simp [band,left,right]

private theorem cut_jump (z x : ℝ) : mass z {x} = mass z (cut true x)-mass z (cut false x) := by
  classical
  unfold mass
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro D _
  rcases lt_trichotomy (atom D) x with h|h|h
  · simp [cut,h,h.le,h.ne]
  · simp [cut,h]
  · simp [cut,not_le.mpr h,not_lt.mpr h.le,h.ne']

/-- At the lower edge only the inclusive cumulative function can be
used. At the upper edge only its strict version can be used. -/
private def goodCut (y v x : ℝ) (b : Bool) : Prop :=
  (y-24*v < x ∨ (x=y-24*v ∧ b=true)) ∧ (x < y+24*v ∨ (x=y+24*v ∧ b=false))

private theorem interior_cut {y v x : ℝ} (h : |x-y| < 24*v) (b : Bool) : goodCut y v x b := by
  obtain ⟨lo,hi⟩ := abs_lt.mp h
  exact ⟨Or.inl (by linarith),Or.inl (by linarith)⟩

private theorem cut_range {y v x : ℝ} {b : Bool} (h : goodCut y v x b) : y-24*v ≤ x ∧ x ≤ y+24*v :=
  ⟨h.1.elim le_of_lt (fun e => e.1.ge),h.2.elim le_of_lt (fun e => e.1.le)⟩

private theorem inner_band (a b : Bool) (s t : ℝ) : Ioo s t ⊆ band a b s t := by
  intro x h
  obtain ⟨lo,hi⟩ := h
  cases a <;> cases b <;> simp [band,cut,lo,lo.le,hi,hi.le]

private theorem band_fits (a b : Bool) {s t y v : ℝ} (st : s < t) :
    band a b s t ⊆ Ioo (y-24*v) (y+24*v) ↔ goodCut y v s a ∧ goodCut y v t b := by
  constructor
  · intro incl
    have cin := (inner_band a b s t).trans incl
    have sl : y-24*v ≤ s := by
      by_contra! h
      let w := (s+min t (y-24*v))/2
      have sm : s < min t (y-24*v) := lt_min st h
      have il : w ∈ Ioo s t := ⟨by dsimp [w]; linarith, by dsimp [w]; linarith [min_le_left t (y-24*v)]⟩
      have lo := (cin il).1
      dsimp [w] at lo
      linarith [min_le_right t (y-24*v)]
    have tr : t ≤ y+24*v := by
      by_contra! h
      let w := (t+max s (y+24*v))/2
      have mt : max s (y+24*v) < t := max_lt st h
      have ir : w ∈ Ioo s t := ⟨by dsimp [w]; linarith [le_max_left s (y+24*v)],by dsimp [w]; linarith⟩
      have hi := (cin ir).2
      dsimp [w] at hi
      linarith [le_max_right s (y+24*v)]
    refine ⟨⟨?_,Or.inl (st.trans_le tr)⟩,⟨Or.inl (sl.trans_lt st),?_⟩⟩
    · rcases sl.lt_or_eq with lt|eq
      · exact Or.inl lt
      · apply Or.inr; refine ⟨eq.symm,?_⟩
        cases a
        · have inside : s ∈ band false b s t := by cases b <;> simp [band,cut,st,st.le]
          have := (incl inside).1
          linarith
        · rfl
    · rcases tr.lt_or_eq with lt|eq
      · exact Or.inl lt
      · apply Or.inr; refine ⟨eq,?_⟩
        cases b
        · rfl
        · have inside : t ∈ band a true s t := by cases a <;> simp [band,cut,st,st.le]
          have := (incl inside).2
          linarith
  · rintro ⟨hs,ht⟩ x hx
    have sx : s ≤ x := by cases a <;> simp only [band,cut,Bool.false_eq_true,if_false,if_true,Set.mem_ofPred_eq,Set.mem_Iic,Set.mem_Iio,not_lt,not_le] at hx <;> first | exact hx.1 | exact hx.1.le
    have xt : x ≤ t := by cases b <;> simp only [band,cut,Bool.false_eq_true,if_false,if_true,Set.mem_ofPred_eq,Set.mem_Iic,Set.mem_Iio] at hx <;> first | exact hx.2 | exact hx.2.le
    constructor
    · rcases hs.1 with low|⟨eq,rfl⟩
      · exact low.trans_le sx
      · have g : s < x := by simpa [band,cut] using hx.1
        linarith
    · rcases ht.2 with high|⟨eq,rfl⟩
      · exact xt.trans_lt high
      · have g : x < t := by simpa [band,cut] using hx.2
        linarith

private def intervalLaw (y L v k : ℝ) : Prop :=
  ∀ s t : ℝ,∀ J ∈ intervals s t,J ⊆ Ioo (y-24*v) (y+24*v) → v/100 ≤ t-s → t-s ≤ 48*v →
    |mass v⁻¹ J-L*(t-s)| ≤ k*(t-s)

private def window (y L : ℝ) : Prop := ∀ k > 0, ∃ v₀ > 0, ∀ v : ℝ,0 < v → v < v₀ →
  (∀ x,|x-y|<24*v → mass v⁻¹ {x} ≤ k*v) ∧ intervalLaw y L v k

private def traceBound (y L v k : ℝ) : Prop := ∀ x b,goodCut y v x b →
    |mass v⁻¹ (cut b x)-mass v⁻¹ (cut true y)-L*(x-y)| ≤ k*v

private def centeredTrace (y L : ℝ) : Prop := ∀ k > 0, ∃ v₀ > 0,∀ v : ℝ,0 < v → v < v₀ → traceBound y L v k

private theorem trace_from_intervals {y L v k : ℝ} (vp : 0 < v) (kp : 0 ≤ k) (law : intervalLaw y L v k) :
    traceBound y L v (48*k) := by
  have estimate (s t : ℝ) (a b : Bool) (gs : goodCut y v s a) (gt : goodCut y v t b)
      (long : v/100 ≤ t-s) (short : t-s ≤ 48*v) :
      |mass v⁻¹ (cut b t)-mass v⁻¹ (cut a s)-L*(t-s)| ≤ k*(t-s) := by
    have st : s < t := by linarith
    have e := law s t (band a b s t) ((interval_modes _ _ _).mpr ⟨a,b,rfl⟩)
      ((band_fits _ _ st).mpr ⟨gs,gt⟩) long short
    rwa [band_mass _ _ _ st] at e
  intro x b gx
  have rangeX := cut_range gx
  have gy : goodCut y v y true := interior_cut (by rw [sub_self,abs_zero]; linarith) _
  by_cases xy : x ≤ y
  · let u := y+12*v
    have gu : goodCut y v u true := ⟨Or.inl (by dsimp [u]; linarith),Or.inl (by dsimp [u]; linarith)⟩
    have first := abs_le.mp (estimate x u b true gx gu (by dsimp [u];linarith) (by dsimp [u];linarith))
    have second := abs_le.mp (estimate y u true true gy gu (by dsimp [u];linarith) (by dsimp [u];linarith))
    have size := mul_le_mul_of_nonneg_left (show (u-x)+(u-y) ≤ 48*v by dsimp [u]; linarith) kp
    apply abs_le.mpr
    constructor <;> linarith only [size,first.1,first.2,second.1,second.2]
  · let u := y-12*v
    have gu : goodCut y v u true := ⟨Or.inl (by dsimp [u]; linarith),Or.inl (by dsimp [u];linarith)⟩
    have first := abs_le.mp (estimate u x true b gu gx (by dsimp [u];linarith) (by dsimp [u];linarith))
    have second := abs_le.mp (estimate u y true true gu gy (by dsimp [u];linarith) (by dsimp [u];linarith))
    have size := mul_le_mul_of_nonneg_left (show (x-u)+(y-u) ≤ 48*v by dsimp [u];linarith) kp
    apply abs_le.mpr
    constructor <;> linarith only [size,first.1,first.2,second.1,second.2]

/-- Four interval conventions and the small-atom bound are equivalent
to local flatness of centered cumulative functions. The permissible
cut at either outer edge is explicitly retained. -/
theorem trace_equivalent (y L : ℝ) : window y L ↔ centeredTrace y L := by
  constructor
  · intro W k hk
    obtain ⟨v₀,hv₀,update⟩ := W (k/48) (by positivity)
    refine ⟨v₀,hv₀,?_⟩
    intro v vp lt
    simpa only [show 48*(k/48)=k by ring] using trace_from_intervals vp (by positivity : 0 ≤ k/48) (update v vp lt).2
  · intro C k hk
    obtain ⟨v₀,hv₀,update⟩ := C (k/200) (by positivity)
    refine ⟨v₀,hv₀,?_⟩
    intro v vp lt
    have bound := update v vp lt
    constructor
    · intro x hx
      have t := abs_le.mp (bound x true (interior_cut hx _))
      have f := abs_le.mp (bound x false (interior_cut hx _))
      rw [cut_jump]
      nlinarith [t.2,f.1,mul_pos hk vp]
    · intro s t J hj inside long short
      obtain ⟨a,b,rfl⟩ := (interval_modes _ _ _).mp hj
      have st : s < t := by linarith
      obtain ⟨gs,gt⟩ := (band_fits a b st).mp inside
      have left := abs_le.mp (bound s a gs)
      have right := abs_le.mp (bound t b gt)
      rw [band_mass _ _ _ st]
      have sz := mul_le_mul_of_nonneg_left long hk.le
      apply abs_le.mpr
      constructor <;> linarith only [sz,left.1,left.2,right.1,right.2]


private def discrepancy (G : ℝ → ℝ) (y : ℝ) : Prop :=
  ∀ k>0,∃ v₀>0,∀ v : ℝ,0 < v → v < v₀ → ∀ x b,goodCut y v x b →
    |(mass v⁻¹ (cut b x)-G x)-(mass v⁻¹ (cut true y)-G y)| ≤ k*v

private theorem derivative_window {G : ℝ → ℝ} {y L k : ℝ} (d : HasDerivAt G L y) (kp : 0 < k) :
    ∃ v₀>0,∀ v : ℝ,0 < v → v < v₀ → ∀ x b,goodCut y v x b → |G x-G y-L*(x-y)| ≤ k*v := by
  have localEstimate := d.isLittleO.bound (show 0 < k/24 by positivity)
  obtain ⟨r,rp,small⟩ := Metric.eventually_nhds_iff.mp localEstimate
  refine ⟨r/25,by positivity,?_⟩
  intro v vp vr x b gx
  have bounds := cut_range gx
  have near : |x-y| ≤ 24*v := abs_le.mpr ⟨by linarith,by linarith⟩
  have estimate := small (show dist x y < r by rw [Real.dist_eq]; linarith)
  simp only [Real.norm_eq_abs,smul_eq_mul] at estimate
  rw [mul_comm L]
  exact estimate.trans (by nlinarith [mul_le_mul_of_nonneg_left near (show 0 ≤ k/24 by positivity)])

/-- At a differentiability point the transfer condition is equivalent to
uniform control of the oscillation of the truncation error. -/
theorem discrepancy_equivalent (G : ℝ → ℝ) (y L : ℝ) (d : HasDerivAt G L y) :
    window y L ↔ discrepancy G y := by
  rw [trace_equivalent]
  constructor
  · intro C k kp
    obtain ⟨v₁,p₁,c⟩ := C (k/2) (by positivity)
    obtain ⟨v₂,p₂,g⟩ := derivative_window d (show 0 < k/2 by positivity)
    refine ⟨min v₁ v₂,lt_min p₁ p₂,?_⟩
    intro v vp small x b gx
    have first := abs_le.mp (c v vp (lt_min_iff.mp small).1 x b gx)
    have second := abs_le.mp (g v vp (lt_min_iff.mp small).2 x b gx)
    apply abs_le.mpr
    constructor <;> linarith only [first.1,first.2,second.1,second.2]
  · intro C k kp
    obtain ⟨v₁,p₁,c⟩ := C (k/2) (by positivity)
    obtain ⟨v₂,p₂,g⟩ := derivative_window d (show 0 < k/2 by positivity)
    refine ⟨min v₁ v₂,lt_min p₁ p₂,?_⟩
    intro v vp small x b gx
    have first := abs_le.mp (c v vp (lt_min_iff.mp small).1 x b gx)
    have second := abs_le.mp (g v vp (lt_min_iff.mp small).2 x b gx)
    apply abs_le.mpr
    constructor <;> linarith only [first.1,first.2,second.1,second.2]


private theorem log_derivative {f : ℝ → ℝ} {x D : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (h : HasDerivWithinAt f D (Icc (0:ℝ) 1) x) :
    HasDerivAt (fun s : ℝ => -f (Real.exp (-s))) (x*D) (-Real.log x) := by
  let y := -Real.log x
  have e : Real.exp (-y)=x := by dsimp [y]; rw [neg_neg,Real.exp_log hx.1]
  have linear : HasDerivAt (fun s : ℝ => -s) (-1) y := (hasDerivAt_id y).neg
  have slope := (Real.hasDerivAt_exp (-y)).comp y linear
  have deriv : HasDerivAt f D (Real.exp (-y)) := by rw [e]; exact h.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have eqSlope : -(D*(Real.exp (-y)*(-1)))=x*D := by rw [e]; ring
  rw [←eqSlope]
  exact (deriv.comp y slope).neg


private theorem factor_pos {D : Finset ℕ} (hd : primeSet D) : 0 < factor D := by
  apply prod_pos
  intro p hp
  have h := (hd p hp).two_le
  exact sub_pos.mpr (by exact_mod_cast (show 1 < p from h))

/-- The small-atom condition is exactly a lower bound on the product
of p−1 over every subset whose logarithmic atom lies in the window. -/
theorem atom_test (y v k : ℝ) (vp : 0 < v) (kp : 0 ≤ k) :
    (∀ x, |x-y|<24*v → mass v⁻¹ {x} ≤ k*v) ↔
    ∀ D ⊆ primes v⁻¹, |atom D-y|<24*v → normalizer v⁻¹ ≤ k*v*factor D := by
  classical
  constructor
  · intro law D hd hit
    have upper := law (atom D) hit
    rw [singleton_mass _ _ hd] at upper
    exact (div_le_iff₀ (factor_pos (subset_primes hd))).mp upper
  · intro law x hit
    by_cases occurs : ∃ D ⊆ primes v⁻¹,atom D=x
    · obtain ⟨D,hd,rfl⟩ := occurs
      rw [singleton_mass _ _ hd]
      exact (div_le_iff₀ (factor_pos (subset_primes hd))).mpr (law D hd hit)
    · have vanish : mass v⁻¹ {x}=0 := by
        unfold mass
        apply sum_eq_zero
        intro D hd
        have ne : atom D ≠ x := fun eq => occurs ⟨D,mem_powerset.mp hd,eq⟩
        simp [ne]
      rw [vanish]
      exact mul_nonneg kp vp.le

/-- Quantitative separation of two different totient products. -/
theorem ratio_separation (S T : Finset ℕ) (hs : primeSet S) (ht : primeSet T) (ne : S≠T) :
    1/((den S:ℝ)*(den T:ℝ)) ≤ |Real.exp (-atom S)-Real.exp (-atom T)| := by
  have ds : 0 < (den S:ℝ) := by exact_mod_cast den_pos hs
  have dt : 0 < (den T:ℝ) := by exact_mod_cast den_pos ht
  have dp := mul_pos ds dt
  have ei : Real.exp (-atom S) ≠ Real.exp (-atom T) := by
    intro e
    apply ne
    exact atom_injective _ _ hs ht (neg_injective (Real.exp_injective e))
  rw [atom_ratio hs,atom_ratio ht] at ei ⊢
  have intNe : num S*den T ≠ num T*den S := by
    intro h
    exact ei ((div_eq_div_iff ds.ne' dt.ne').mpr (by exact_mod_cast h))
  have unit : (1:ℝ) ≤ |(num S:ℝ)*(den T:ℝ)-(num T:ℝ)*(den S:ℝ)| := by
    rcases lt_or_gt_of_ne intNe with low|high
    · have c : (num S:ℝ)*(den T:ℝ)+1 ≤ (num T:ℝ)*(den S:ℝ) := by exact_mod_cast low
      rw [abs_of_nonpos (by linarith)]; linarith
    · have c : (num T:ℝ)*(den S:ℝ)+1 ≤ (num S:ℝ)*(den T:ℝ) := by exact_mod_cast high
      rw [abs_of_nonneg (by linarith)]; linarith
  rw [div_sub_div _ _ ds.ne' dt.ne',abs_div,abs_of_pos dp]
  exact div_le_div_of_nonneg_right (by simpa only [mul_comm (den S:ℝ) (num T:ℝ)] using unit) dp.le


private noncomputable def increment (p : ℕ) := -log (1-1/(p:ℝ))
private noncomputable def probabilityFactor (P : Finset ℕ) := ∏ p ∈ P,(1-1/(p:ℝ))
private noncomputable def average (P : Finset ℕ) (f : ℝ → ℝ) :=
  ∑ D ∈ P.powerset, (probabilityFactor P/factor D)*f (atom D)

private theorem increment_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ increment p := by
  have one : (1:ℝ) < p := by exact_mod_cast hp.two_le
  have pos : (0:ℝ) < p := by linarith
  apply neg_nonneg.mpr
  exact Real.log_nonpos (sub_nonneg.mpr ((div_le_one pos).mpr one.le))
    (sub_le_self _ (by positivity))

private theorem probability_pos {P : Finset ℕ} (hp : primeSet P) : 0 < probabilityFactor P := by
  apply prod_pos
  intro p h
  have one : (1:ℝ) < p := by exact_mod_cast (hp _ h).two_le
  exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < p)).mpr one)

/-- Inserting a prime makes an independent logarithmic jump with
probability exactly 1/p. -/
theorem insert_prime (P : Finset ℕ) (p : ℕ) (fresh : p ∉ P) (hp : p.Prime) (f : ℝ → ℝ) :
    average (insert p P) f=(1-1/(p:ℝ))*average P f+(1/(p:ℝ))*average P (fun x => f (x+increment p)) := by
  unfold average
  rw [sum_powerset_insert fresh,mul_sum,mul_sum]
  have nm : probabilityFactor (insert p P)=(1-1/(p:ℝ))*probabilityFactor P := by
    unfold probabilityFactor; rw [prod_insert fresh]
  have one : (1:ℝ) < p := by exact_mod_cast hp.two_le
  apply congrArg₂ (·+·)
  · apply sum_congr rfl; intro D _; rw [nm]; ring
  · apply sum_congr rfl; intro D hd
    have newD : p ∉ D := fun h => fresh (mem_powerset.mp hd h)
    have F : factor (insert p D)=((p:ℝ)-1)*factor D := by unfold factor; rw [prod_insert newD]
    have A : atom (insert p D)=atom D+increment p := by unfold atom increment; rw [sum_insert newD,add_comm]
    rw [nm,F,A,div_mul_eq_div_div]
    have cancel : ((1-1/(p:ℝ))*probabilityFactor P)/((p:ℝ)-1)=(1/(p:ℝ))*probabilityFactor P := by
      field_simp [(by linarith : (p:ℝ) ≠ 0),(by linarith : (p:ℝ)-1 ≠ 0)]
    rw [cancel]
    ring

private theorem average_const (P : Finset ℕ) (hp : primeSet P) (c : ℝ) : average P (fun _ => c)=c := by
  induction P using Finset.induction_on with
  | empty => simp [average,probabilityFactor,factor]
  | @insert p P fresh ih =>
    rw [insert_prime P p fresh (hp _ (mem_insert_self _ _))]
    have old := ih (fun q h => hp q (mem_insert_of_mem h))
    rw [old]; ring

private theorem average_sub (P : Finset ℕ) (f g : ℝ → ℝ) :
    average P (fun x => f x-g x)=average P f-average P g := by
  simp [average,mul_sub,sum_sub_distrib]

private theorem average_mono (P : Finset ℕ) (hp : primeSet P) {f g : ℝ → ℝ} (fg : ∀ x,f x ≤ g x) :
    average P f ≤ average P g := by
  apply sum_le_sum
  intro D hd
  have pd : primeSet D := fun q h => hp q (mem_powerset.mp hd h)
  exact mul_le_mul_of_nonneg_left (fg _) (div_pos (probability_pos hp) (factor_pos pd)).le

private theorem shifted_average (P : Finset ℕ) (hp : primeSet P) (f : ℝ → ℝ) {d k : ℝ}
    (hyp : ∀ x, |f (x+d)-f x| ≤ k) : |average P (fun x => f (x+d))-average P f| ≤ k := by
  rw [←average_sub]
  apply abs_le.mpr
  constructor
  · calc
      -k = average P (fun _ => -k) := (average_const _ hp _).symm
      _ ≤ _ := average_mono _ hp (fun x => (abs_le.mp (hyp x)).1)
  · calc
      _ ≤ average P (fun _ => k) := average_mono _ hp (fun x => (abs_le.mp (hyp x)).2)
      _ = k := average_const _ hp _

private theorem prime_step_bound (P : Finset ℕ) (hp : primeSet P) (q : ℕ) (hq : q.Prime) (fresh : q ∉ P)
    (f : ℝ → ℝ) (lip : ∀ x y,|f x-f y| ≤ |x-y|) :
    |average (insert q P) f-average P f| ≤ increment q/(q:ℝ) := by
  have yp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have radius := increment_nonneg hq
  have shifted := shifted_average P hp f (d:=increment q) (k:=increment q) (fun x => by
    simpa only [add_sub_cancel_left,abs_of_nonneg radius] using lip (x+increment q) x)
  rw [insert_prime P q fresh hq]
  have eq (a b : ℝ) : (1-1/(q:ℝ))*a+(1/(q:ℝ))*b-a=(b-a)/(q:ℝ) := by ring
  rw [eq,abs_div,abs_of_pos yp]
  exact div_le_div_of_nonneg_right shifted yp.le

/-- Exact cost of adding any disjoint set of primes for the mean. The
same cost bounds the change for every 1-Lipschitz test function. -/
theorem prime_tail (P T : Finset ℕ) (hp : primeSet P) (ht : primeSet T) (sep : Disjoint P T) :
    average (P ∪ T) id-average P id = ∑ q ∈ T,increment q/(q:ℝ) ∧
    ∀ f : ℝ → ℝ, (∀ x y,|f x-f y| ≤ |x-y|) →
    |average (P ∪ T) f-average P f| ≤ ∑ q ∈ T,increment q/(q:ℝ) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T fresh ih =>
    have hq := ht q (mem_insert_self _ _)
    have oldPrime : primeSet T := fun i hi => ht _ (mem_insert_of_mem hi)
    have oldSep : Disjoint P T := disjoint_left.mpr fun i hi hT => (disjoint_left.mp sep hi (mem_insert_of_mem hT))
    have newQ : q ∉ P ∪ T := fun h => (mem_union.mp h).elim
      (fun hin => disjoint_left.mp sep hin (mem_insert_self _ _)) fresh
    have oldP : primeSet (P ∪ T) := fun i hi => (mem_union.mp hi).elim (hp i) (oldPrime i)
    obtain ⟨mean,bounded⟩ := ih oldPrime oldSep
    have eqset : P ∪ insert q T=insert q (P ∪ T) := by ext i; simp
    rw [eqset,sum_insert fresh]
    constructor
    · rw [insert_prime (P ∪ T) q newQ hq]
      have shift : average (P ∪ T) (fun x => id (x+increment q))=average (P ∪ T) id+increment q := by
        have diff := average_sub (P ∪ T) (fun x : ℝ => x+increment q) id
        simp only [id_eq,add_sub_cancel_left] at diff ⊢
        rw [average_const _ oldP] at diff
        linarith
      rw [shift]
      rw [←mean]; ring
    · intro f lip
      calc
        _ = |(average (insert q (P ∪ T)) f-average (P ∪ T) f)+(average (P ∪ T) f-average P f)| := by congr 1;ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (prime_step_bound (P ∪ T) oldP q hq newQ f lip) (bounded f lip))


private noncomputable def telescopeWeight (q : ℕ) : ℝ := 1/((q:ℝ)-1)-1/(q:ℝ)

private theorem increment_le_telescope (q : ℕ) (h : 2 ≤ q) :
    increment q/(q:ℝ) ≤ telescopeWeight q := by
  have one : (1:ℝ) < q := by exact_mod_cast h
  have qp : 0 < (q:ℝ) := by linarith
  have d : 0 < (q:ℝ)-1 := by linarith
  have u : 0 < 1-1/(q:ℝ) := sub_pos.mpr ((div_lt_one qp).mpr one)
  have lower := Real.one_sub_inv_le_log_of_pos u
  have reciprocal : (1-1/(q:ℝ))⁻¹-1=1/((q:ℝ)-1) := by
    field_simp [qp.ne',d.ne',u.ne']
    ring
  have inc : increment q ≤ 1/((q:ℝ)-1) := by unfold increment; linarith
  calc
    _ ≤ (1/((q:ℝ)-1))/(q:ℝ) := div_le_div_of_nonneg_right inc qp.le
    _ = telescopeWeight q := by unfold telescopeWeight; field_simp [qp.ne',d.ne']; ring

private theorem telescope_interval (K j : ℕ) (_hk : 0 < K) :
    (∑ q ∈ Finset.Ioc K (K+j),telescopeWeight q) = 1/(K:ℝ)-1/((K:ℝ)+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have seteq : Finset.Ioc K (K+(j+1))=insert (K+j+1) (Finset.Ioc K (K+j)) := by
      ext q; simp only [Finset.mem_Ioc,Finset.mem_insert]; omega
    have fresh : K+j+1 ∉ Finset.Ioc K (K+j) := by simp
    rw [seteq,sum_insert fresh,ih]
    unfold telescopeWeight
    push_cast
    rw [add_sub_cancel_right,←add_assoc (K:ℝ) (j:ℝ) 1]
    ring

/-- A uniform tail bound at a numerical prime cutoff. The proof
telescopes over the enclosing interval of integers. -/
theorem tail_cutoff (K : ℕ) (hk : 0 < K) (T : Finset ℕ) (ht : primeSet T) (above : ∀ q ∈ T,K < q) :
    (∑ q ∈ T,increment q/(q:ℝ)) ≤ 1/(K:ℝ) := by
  let j := T.sup id
  have sub : T ⊆ Finset.Ioc K (K+j) := by
    intro q h
    exact Finset.mem_Ioc.mpr ⟨above q h,(le_sup (f:=id) h).trans (Nat.le_add_left _ _)⟩
  calc
    _ ≤ ∑ q ∈ T,telescopeWeight q := sum_le_sum fun q h => increment_le_telescope _ (ht q h).two_le
    _ ≤ ∑ q ∈ Finset.Ioc K (K+j),telescopeWeight q := sum_le_sum_of_subset_of_nonneg sub (by
      intro q hq _
      have n := (Finset.mem_Ioc.mp hq).1
      have one : (1:ℝ) < q := by exact_mod_cast (by omega : 1 < q)
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)))
    _ = _ := telescope_interval K j hk
    _ ≤ _ := sub_le_self _ (by positivity)


theorem measure_as_average (z : ℝ) (J : Set ℝ) :
    mass z J=average (primes z) (fun x => if x ∈ J then 1 else 0) := by
  classical
  apply sum_congr rfl
  intro D _
  by_cases hit : atom D ∈ J <;> simp [normalizer,probabilityFactor,hit]

private noncomputable def oddProduct (n : ℕ) : ℝ :=
  ∏ j ∈ range n, ((2*(j:ℝ)+2)/(2*(j:ℝ)+3))

private theorem odd_product_bound (n : ℕ) : 1 ≤ (2*(n:ℝ)+1)*(oddProduct n)^2 := by
  induction n with
  | zero => simp [oddProduct]
  | succ n ih =>
    have step : oddProduct (n+1)=oddProduct n*((2*(n:ℝ)+2)/(2*(n:ℝ)+3)) := prod_range_succ _ _
    rw [step]
    push_cast
    have pos : 0 < 2*(n:ℝ)+3 := by positivity
    have gain : (2*(n:ℝ)+1) ≤ (2*((n:ℝ)+1)+1)*((2*(n:ℝ)+2)/(2*(n:ℝ)+3))^2 := by
      field_simp
      nlinarith [show (0:ℝ) ≤ n by positivity]
    exact ih.trans (by nlinarith only [mul_le_mul_of_nonneg_right gain (sq_nonneg (oddProduct n))])

private theorem factor_step_le (P : Finset ℕ) (p : ℕ) (newP : p ∉ P) :
    probabilityFactor (insert p P)=(1-1/(p:ℝ))*probabilityFactor P := by
  unfold probabilityFactor
  exact prod_insert newP

private theorem odd_prime_lower (n : ℕ) : oddProduct n/2 ≤ probabilityFactor (Nat.primesLE (2*n+1)) := by
  induction n with
  | zero => norm_num [oddProduct,probabilityFactor]
  | succ n ih =>
    let q := 2*n+3
    have qpos : 0 < (q:ℝ) := by dsimp [q]; positivity
    have oddEq : 2*(n+1)+1=q := by dsimp [q]; omega
    have step : oddProduct (n+1) = oddProduct n * ((2*(n:ℝ)+2)/(2*(n:ℝ)+3)) := prod_range_succ _ _
    have oddpos : 0 < oddProduct n := by unfold oddProduct; exact prod_pos fun j _ => by positivity
    rw [oddEq,step]
    by_cases zero : n=0
    · subst n
      have e : Nat.primesLE q={2,3}  := by change Nat.primesLE 3={2,3}; decide
      rw [e]
      norm_num [probabilityFactor,oddProduct]
    · have evenComposite : ¬(2*n+2).Prime := by
        intro h
        have d : 2 ∣ 2*n+2 := ⟨n+1,by omega⟩
        have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h).mp d
        omega
      have eqset : Nat.primesLE q = if q.Prime then insert q (Nat.primesLE (2*n+1)) else Nat.primesLE (2*n+1) := by
        ext p
        by_cases hq : q.Prime
        · rw [if_pos hq]
          simp only [Nat.mem_primesLE,Finset.mem_insert]
          dsimp [q] at *
          constructor
          · rintro ⟨le,pr⟩
            by_cases last : p=2*n+3
            · exact Or.inl last
            · exact Or.inr ⟨by have mid : p ≠ 2*n+2 := fun e => evenComposite (e ▸ pr); omega,pr⟩
          · rintro (rfl|⟨h,pr⟩) <;> exact ⟨by omega,by assumption⟩
        · rw [if_neg hq]
          simp only [Nat.mem_primesLE]
          dsimp [q] at *
          constructor
          · rintro ⟨h,pr⟩
            have last : p ≠ 2*n+3 := fun e => hq (e ▸ pr)
            have mid : p ≠ 2*n+2 := fun e => evenComposite (e ▸ pr)
            exact ⟨by omega,pr⟩
          · rintro ⟨h,pr⟩; exact ⟨by omega,pr⟩
      have fracNon : 0 ≤ (2*(n:ℝ)+2)/(2*(n:ℝ)+3) := by positivity
      have fracLe : (2*(n:ℝ)+2)/(2*(n:ℝ)+3) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have identity : 1-1/(q:ℝ)=(2*(n:ℝ)+2)/(2*(n:ℝ)+3) := by dsimp [q]; push_cast; field_simp; ring
      rw [eqset]
      by_cases pr : q.Prime
      · rw [if_pos pr,factor_step_le _ _ (by intro h; have := (Nat.mem_primesLE.mp h).1; dsimp [q] at this; omega),identity]
        linarith only [mul_le_mul_of_nonneg_left ih fracNon]
      · rw [if_neg pr]
        exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_right fracLe oddpos.le]) ih

/-- An elementary sieve lower bound that uses just the missing even
composite factors. -/
theorem normalizer_lower (z : ℝ) (hz : 2 ≤ z) : 1 ≤ 4*z*(normalizer z)^2 := by
  let n := ⌊z⌋₊
  let k := (n-1)/2
  have le : (n:ℝ) ≤ z := Nat.floor_le (by linarith)
  have two : 2 ≤ n := (Nat.le_floor_iff (by linarith : 0 ≤ z)).mpr (by simpa using hz)
  have hk : 2*k+1 ≤ n := by dsimp [k];omega
  have ncase : n=2*k+1 ∨ n=2*k+2 := by dsimp [k];omega
  have primeSetEq : Nat.primesLE n=Nat.primesLE (2*k+1) ∨ n=2 := by
    rcases ncase with en|en
    · exact Or.inl (congrArg Nat.primesLE en)
    · by_cases small : n=2
      · exact Or.inr small
      · apply Or.inl; ext p
        simp only [Nat.mem_primesLE]
        constructor
        · rintro ⟨h,pr⟩
          have diff : p≠n := by
            intro eqn
            have d : 2 ∣ p := ⟨k+1,by omega⟩
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp d
            omega
          exact ⟨by omega,pr⟩
        · exact fun ⟨h,pr⟩ => ⟨h.trans hk,pr⟩
  change 1 ≤ 4*z*(probabilityFactor (Nat.primesLE n))^2
  rcases primeSetEq with eq|eq
  · rw [eq]
    have oddpos : 0 ≤ oddProduct k := by unfold oddProduct; exact prod_nonneg fun j _ => by positivity
    have sq := sq_le_sq' (show -(probabilityFactor (Nat.primesLE (2*k+1))) ≤ oddProduct k/2 by
      linarith [odd_prime_lower k]) (odd_prime_lower k)
    have cast : (2*(k:ℝ)+1) ≤ z := (by exact_mod_cast hk : (2*(k:ℝ)+1) ≤ (n:ℝ)).trans le
    have first := mul_le_mul_of_nonneg_left sq (show 0 ≤ 4*(2*(k:ℝ)+1) by positivity)
    have last := mul_le_mul_of_nonneg_right cast (sq_nonneg (probabilityFactor (Nat.primesLE (2*k+1))))
    nlinarith only [odd_product_bound k,first,last]
  · rw [eq]
    have e : Nat.primesLE 2={2} := by decide
    rw [e]; norm_num [probabilityFactor]; linarith


private theorem selected_prime_bound (D : Finset ℕ) (hd : primeSet D) {p : ℕ} (h : p ∈ D) :
    (p:ℝ) ≤ factor D+1 := by
  have f : (num D:ℝ)=factor D := by
    unfold num factor
    rw [Nat.cast_prod]
    apply prod_congr rfl
    intro q hq
    rw [Nat.cast_sub (hd _ hq).one_le,Nat.cast_one]
  have nz : 0 < num D := by exact_mod_cast (show 0 < (num D:ℝ) by rw [f]; exact factor_pos hd)
  have d : p-1 ∣ num D := dvd_prod_of_mem (fun q : ℕ => q-1) h
  have le := Nat.le_of_dvd nz d
  rw [←f]
  exact_mod_cast (by omega : p ≤ num D+1)

private theorem included_at {D : Finset ℕ} (hd : primeSet D) {z : ℝ} (big : factor D+1 ≤ z) : D ⊆ primes z := by
  have pos := factor_pos hd
  intro p hp
  apply Nat.mem_primesBelow.mpr
  exact ⟨Nat.lt_succ_of_le ((Nat.le_floor_iff (by linarith : 0 ≤ z)).mpr ((selected_prime_bound D hd hp).trans big)),hd p hp⟩

/-- At a flat point, the logarithmic distance to every large finite
prime subset times the square of its totient numerator tends uniformly
to infinity.  -/
theorem quadratic_exclusion (y L : ℝ) (flat : window y L) (A : ℝ) (ha : 0 < A) :
    ∃ B : ℝ,∀ D : Finset ℕ,primeSet D → B ≤ factor D → A < |atom D-y| * (factor D)^2 := by
  let κ := 1/(4*(A+1))
  have kp : 0 < κ := by dsimp [κ]; positivity
  have tiny : 4*κ^2*A < 1 := by
    dsimp [κ]
    field_simp
    nlinarith [sq_nonneg A]
  obtain ⟨v₀,vpos,law⟩ := flat κ kp
  refine ⟨max (2*(A+1)) (A/v₀+2),?_⟩
  intro D hd large
  let F := factor D
  have size : 2*(A+1) ≤ F := (le_max_left _ _).trans large
  have lower : A/v₀+2 ≤ F := (le_max_right _ _).trans large
  have fp : 0 < F := factor_pos hd
  let v := A/F^2
  have vp : 0 < v := by dsimp [v]; positivity
  have sq : F ≤ F^2 := by nlinarith [mul_nonneg fp.le (show 0 ≤ F-1 by linarith)]
  have small : v < v₀ := by
    apply (div_lt_iff₀ (sq_pos_of_pos fp)).mpr
    have lt : A/v₀ < F := by linarith
    have raw := (div_lt_iff₀ vpos).mp lt
    nlinarith [mul_le_mul_of_nonneg_left sq vpos.le]
  have invEq : v⁻¹=F^2/A := by dsimp [v]; rw [inv_div]
  have cover : F+1 ≤ v⁻¹ := by
    rw [invEq,le_div_iff₀ ha]
    nlinarith [mul_nonneg fp.le (show 0 ≤ F-2*A-2 by linarith)]
  have incl := included_at hd cover
  by_contra! close
  have hit : |atom D-y| < 24*v := by
    have near : |atom D-y| ≤ v := (le_div_iff₀ (sq_pos_of_pos fp)).mpr close
    linarith
  have upper : normalizer v⁻¹ ≤ κ*v*F := (atom_test y v κ vp kp.le).mp (law v vp small).1 D incl hit
  have mz : 0 < normalizer v⁻¹ := probability_pos (fun _ h => Nat.prime_of_mem_primesBelow h)
  have upperSq : (normalizer v⁻¹)^2 ≤ (κ*v*F)^2 := sq_le_sq' (by linarith) upper
  have base := normalizer_lower v⁻¹ (by linarith)
  have value : 4*v⁻¹*(κ*v*F)^2=4*κ^2*A := by
    rw [invEq]
    dsimp [v]
    field_simp [fp.ne',ha.ne']
  have h := mul_le_mul_of_nonneg_left upperSq (show 0 ≤ 4*v⁻¹ by positivity)
  linarith only [base,h,value,tiny]


/-- No logarithmic totient atom can itself be a flat point. -/
theorem finite_atom_excluded (y L : ℝ) (flat : window y L) (D : Finset ℕ) (hd : primeSet D) : y ≠ atom D := by
  intro same
  obtain ⟨v₀,vp,law⟩ := flat 1 zero_lt_one
  let F := factor D
  let Z := max (2/v₀) (max (F+1) (4*F^2+2))
  have zr : 2/v₀ ≤ Z := le_max_left _ _
  have zf : F+1 ≤ Z := (le_max_left _ _).trans (le_max_right _ _)
  have zz : 4*F^2+2 ≤ Z := (le_max_right _ _).trans (le_max_right _ _)
  have zpos : 0<Z := by nlinarith [sq_nonneg F]
  have invp := inv_pos.mpr zpos
  have vsmall : Z⁻¹<v₀ := by
    rw [←one_div,div_lt_iff₀ zpos]
    have h := (div_le_iff₀ vp).mp zr
    linarith only [h]
  have bound := (atom_test y Z⁻¹ 1 invp zero_le_one).mp (law Z⁻¹ invp vsmall).1 D
    (by rw [inv_inv];exact included_at hd zf) (by rw [same,sub_self,abs_zero]; positivity)
  simp only [inv_inv,one_mul] at bound
  have non := probability_pos (fun p (h : p ∈ primes Z) => Nat.prime_of_mem_primesBelow h)
  have posM : 0<normalizer Z := non
  have estimate := sq_le_sq' (show -(Z⁻¹*F) ≤ normalizer Z by change normalizer Z ≤ Z⁻¹*F at bound;linarith) bound
  have lb := normalizer_lower Z (by nlinarith [sq_nonneg F])
  have hi := mul_le_mul_of_nonneg_left estimate (show 0≤4*Z by positivity)
  have calcZ : 4*Z*(Z⁻¹*F)^2=4*F^2/Z := by field_simp [zpos.ne']
  have far : 4*F^2/Z<1 := (div_lt_one zpos).mpr (by linarith)
  change (normalizer Z)^2 ≤ (Z⁻¹*F)^2 at estimate
  change 4*Z*(normalizer Z)^2 ≤ 4*Z*(Z⁻¹*F)^2 at hi
  linarith only [lb,hi,calcZ,far]

private def core (op : ℝ → ℝ → (ℝ → ℝ) → ℝ) (regular : ℝ → ℝ → Prop) : Prop :=
  let g := fun (Φ t : ℝ) (B : Set ℝ) => ∑ D ∈ (Nat.primesBelow ⌈t⌉₊).powerset,
    if Φ ≤ factor D * (t - 1) ∧ atom D + (-log (1-1/t)) ∈ B then 1 / (factor D * (t - 1)) else 0
  (∃ β : ℝ, β < 4 / 7 ∧ ∀ ε > 0, ∃ x₀, ∀ x h : ℝ, x₀ ≤ x → x ^ β ≤ h → h ≤ 3 * x ^ β →
    (Nat.primeCounting ⌊x + h⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ ≤ (1 + ε) * h / log x) →
  ∀ y L, 0 < y → 0 < L → regular y L →
  (∃ a₀ u₅, 0 < u₅ ∧ ∀ u : ℝ, 0 < u → u < u₅ → let Z := u⁻¹;
    ∀ s t, ∀ I ∈ intervals s t, I ⊆ Ioo (y - 4 * u) (y + 4 * u) → u / 100 ≤ t - s → t - s ≤ 8 * u →
    ∀ W : ℤ, a₀ * log Z ≤ W → W ≤ 3 * log Z / log (log Z) * log Z →
    normalizer Z * ∑ p ∈ primes (Z ^ (0.7 : ℝ)) with 31 ≤ p, g (exp W) p I ≤
    2 * (normalizer Z * op (31 : ℝ) (Z ^ (0.7 : ℝ) + log Z ^ 3) (fun r => g (exp W) r (Icc (s - (t - s) / 20) (t + (t - s) / 20)) / log r)) +
    L * (t - s) * log (log Z) / log Z) →
  ∃ c > 0, ∃ j₁ : ℕ, ∀ j ≥ j₁,
    let Z := exp j; let u := Z⁻¹; let Φ := Z / log Z ^ 2; let T := Z ^ (0.7 : ℝ);
    ∀ s t, ∀ I ∈ intervals s t, I ⊆ Ioo (y - 4 * u) (y + 4 * u) → u / 100 ≤ t - s → t - s ≤ 8 * u →
    let A := normalizer Z * op (31 : ℝ) T (fun r => g Φ r I / log r);
    A ≤ 0.7 * L * (t - s) ∧ c * L * (t - s) ≤ normalizer Z * ∑ p ∈ primes T with 31 ≤ p, g Φ p I - A

private noncomputable def intervalOperator (a b : ℝ) (f : ℝ → ℝ) : ℝ := ∫ r in a..b, f r

def H1 : Prop := ∀ (f : ℝ → ℝ) (x D : ℝ),x ∈ Set.Ioo (0:ℝ) 1 →
    HasDerivWithinAt f D (Set.Icc (0:ℝ) 1) x →
    (window (-log x) (x*D) ↔ discrepancy (fun s => -f (exp (-s))) (-log x))

theorem H1_holds : H1 := fun f x D hx d =>
  discrepancy_equivalent (fun s => -f (exp (-s))) (-log x) (x*D) (log_derivative hx d)

def H2 : Prop := ∀ f, Erdos50.IsDistributionOfPhiRatio f → ∀ x D : ℝ, x ∈ Set.Ioo (0:ℝ) 1 → 0 < D →
    HasDerivWithinAt f D (Set.Icc (0:ℝ) 1) x → discrepancy (fun s => -f (exp (-s))) (-log x)

def H3 : Prop := core intervalOperator centeredTrace

theorem main : H1 → H2 → H3 → OMA.R_Erdos50_erdos_50_R3.H4 := by
  intro identity transfer analysisBound
  change (∀ f, Erdos50.IsDistributionOfPhiRatio f → ∀ x D : ℝ,x ∈ Set.Ioo (0:ℝ) 1 → 0 < D →
    HasDerivWithinAt f D (Set.Icc (0:ℝ) 1) x → window (-log x) (x*D)) ∧ core intervalOperator window
  constructor
  · intro f hf x D hx dp fd
    exact (identity f x D hx fd).mpr (transfer f hf x D hx dp fd)
  · intro short y L yp lp wwin
    exact analysisBound short y L yp lp ((trace_equivalent _ _).mp wwin)

theorem equivalent : (H2 ∧ H3) ↔ OMA.R_Erdos50_erdos_50_R3.H4 := by
  refine ⟨fun h => main H1_holds h.1 h.2,?_⟩
  intro h
  change (∀ f, Erdos50.IsDistributionOfPhiRatio f → ∀ x D : ℝ,x ∈ Set.Ioo (0:ℝ) 1 → 0 < D →
    HasDerivWithinAt f D (Set.Icc (0:ℝ) 1) x → window (-log x) (x*D)) ∧ core intervalOperator window at h
  constructor
  · intro f hf x D hx dp fd
    exact (H1_holds f x D hx fd).mp (h.1 f hf x D hx dp fd)
  · intro short y L yp lp trace
    exact h.2 short y L yp lp ((trace_equivalent _ _).mpr trace)

end OMA.R_Erdos50_erdos_50_R3_H4_R2
