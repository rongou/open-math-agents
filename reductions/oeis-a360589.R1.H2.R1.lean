import OMAReductions.R_oeis_a360589_R1
-- Credit: @ordinarybob. The smooth nondivisor identity follows @minimumnz in the parent reduction.
/-! Descent by replacing the largest prime with the first missing prime. -/

namespace SolverB.Record
open OMA.S_oeis_a360589
private def bad (P : Finset ℕ) (S : ℕ) : Finset ℕ :=
  (Finset.Icc 1 S).filter (fun d => d.primeFactors ⊆ P ∧ ¬d ∣ S)

theorem radpos (n : ℕ) : 0 < rad n := by
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem rad_factors (n : ℕ) : (rad n).primeFactors=n.primeFactors :=
  Nat.primeFactors_prod_primeFactors n

theorem rad_iff {a b : ℕ} : rad a=rad b ↔ a.primeFactors=b.primeFactors := by
  refine ⟨fun h => ?_, fun h => by simp [rad,h]⟩
  simpa only [rad_factors] using congrArg Nat.primeFactors h

theorem rad_factor (n : ℕ) : rad n*(n/rad n)=n := by
  exact Nat.mul_div_cancel' (Nat.prod_primeFactors_dvd n)

theorem smooth_nondivisors {n S : ℕ} (hn : 0 < n) (hs : rad n*S=n) :
    f n=(bad n.primeFactors S).card := by
  classical
  let R := rad n
  have hr : 0 < R := radpos n
  have him : ((bad n.primeFactors S).image (fun x => R*x)) =
      (Finset.Ico 1 n).filter (fun k => rad k = rad n ∧ ¬k ∣ n) := by
    ext k
    constructor
    · intro hk
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hdI,hdP,hnd⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd1,hdS⟩ := Finset.mem_Icc.mp hdI
      have hdlt : d < S := lt_of_le_of_ne hdS (fun e => hnd (e ▸ dvd_rfl))
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.mul_pos hr hd1,?_⟩,rad_iff.mpr ?_,?_⟩
      · rw [←hs]; exact Nat.mul_lt_mul_of_pos_left hdlt hr
      · rw [Nat.primeFactors_mul hr.ne' (by omega),show R.primeFactors=n.primeFactors from rad_factors n]
        exact Finset.union_eq_left.mpr hdP
      · rw [←hs]; change ¬ R*d ∣ R*S; simpa only [Nat.mul_dvd_mul_iff_left hr] using hnd
    · intro hk
      obtain ⟨hkI,he,hnd⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk1,hkn⟩ := Finset.mem_Ico.mp hkI
      have eqP := rad_iff.mp he
      have hR : R ∣ k := (Nat.prod_primeFactors_dvd_iff (by omega)).mpr eqP.symm.subset
      obtain ⟨d,rfl⟩ := hR
      have hd1 : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hk1)
      have hrd : R*d < R*S := by change R*d < rad n*S; rwa [hs]
      have hds : d < S := (Nat.mul_lt_mul_left hr).mp hrd
      refine Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1,hds.le⟩,?_,?_⟩,rfl⟩
      · exact (Nat.primeFactors_mono (dvd_mul_left d R) (by positivity)).trans eqP.subset
      · intro hh; exact hnd (hs ▸ Nat.mul_dvd_mul_left R hh)
  rw [f,←him,Finset.card_image_of_injective]
  exact fun _ _ h => Nat.eq_of_mul_eq_mul_left hr h


private def smooth (P : Finset ℕ) (X : ℕ) := (Finset.Icc 1 X).filter fun x => x.primeFactors ⊆ P
private def base (P : Finset ℕ) := ∏ r ∈ P, r

lemma supports_base {P : Finset ℕ} (hp : ∀ r ∈ P, Nat.Prime r) : (base P).primeFactors=P := by
  induction P using Finset.induction_on with
  | empty => simp [base]
  | @insert r P hr ih =>
    have h := hp r (by simp)
    have ppos : 0 < base P := Finset.prod_pos fun s hs => (hp s (by simp [hs])).pos
    have hb : base (insert r P)=r*base P := Finset.prod_insert hr
    rw [hb,Nat.primeFactors_mul h.ne_zero ppos.ne',h.primeFactors,ih (fun s hs => hp s (by simp [hs]))]
    ext s; simp

lemma supports_product {P : Finset ℕ} {X : ℕ} (hp : ∀ r ∈ P, Nat.Prime r) (hX : 0<X)
    (hs : X.primeFactors ⊆ P) : (base P*X).primeFactors=P := by
  have hb : 0<base P := Finset.prod_pos fun r hr => (hp r hr).pos
  rw [Nat.primeFactors_mul hb.ne' hX.ne',supports_base hp,Finset.union_eq_left.mpr hs]

lemma bad_add_tau {P : Finset ℕ} {X : ℕ} (hX : 0<X) (hs : X.primeFactors ⊆ P) :
    (bad P X).card+X.divisors.card=(smooth P X).card := by
  have hd : X.divisors ⊆ smooth P X := by
    intro t ht
    obtain ⟨htd,_⟩ := Nat.mem_divisors.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos htd hX,Nat.le_of_dvd hX htd⟩,
      (Nat.primeFactors_mono htd hX.ne').trans hs⟩
  have he : bad P X = smooth P X \ X.divisors := by
    ext t
    simp [bad,smooth,Nat.mem_divisors,hX.ne',and_assoc]
  rw [he,Finset.card_sdiff_of_subset hd]
  have h := Finset.card_le_card hd
  omega

lemma score {P : Finset ℕ} {X : ℕ} (hp : ∀ r ∈ P, Nat.Prime r) (hX : 0<X)
    (hs : X.primeFactors ⊆ P) :
    f (base P*X)+X.divisors.card=(smooth P X).card := by
  have hb : 0<base P := Finset.prod_pos fun r hr => (hp r hr).pos
  have hP := supports_product hp hX hs
  have hr : rad (base P*X)=base P := by unfold rad; rw [hP]; rfl
  rw [smooth_nondivisors (Nat.mul_pos hb hX) (S:=X) (by rw [hr]),hP]
  exact bad_add_tau hX hs

end SolverB.Record

namespace SolverB.Record
private def relabel (p q : ℕ) (g : ℕ → ℕ) (x : ℕ) := p^(g (x.factorization q)) * ordCompl[q] x

lemma common_support {A : Finset ℕ} {q x : ℕ} (hq : q.Prime) (hx : 0 < x)
    (hs : x.primeFactors ⊆ insert q A) : (ordCompl[q] x).primeFactors ⊆ A := by
  intro r hr
  have h := hs (Nat.primeFactors_mono (Nat.ordCompl_dvd x q) hx.ne' hr)
  rcases Finset.mem_insert.mp h with he|h
  · subst r
    exact False.elim (Nat.not_dvd_ordCompl hq hx.ne' (Nat.mem_primeFactors.mp hr).2.1)
  · exact h

lemma relabel_support {A : Finset ℕ} {p q x : ℕ} (g : ℕ → ℕ) (hp : p.Prime)
    (hq : q.Prime) (hx : 0 < x) (hs : x.primeFactors ⊆ insert q A) :
    (relabel p q g x).primeFactors ⊆ insert p A := by
  rw [relabel,Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (Nat.ordCompl_pos q hx.ne').ne']
  apply Finset.union_subset
  · intro r hr
    have h := (Nat.prime_of_mem_primeFactors hr).dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hr)
    exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hr) hp).mp h))
  · exact (common_support hq hx hs).trans (Finset.subset_insert ..)

lemma relabel_pos {p x : ℕ} (q : ℕ) (g : ℕ → ℕ) (hp : 0 < p) (hx : 0 < x) :
    0 < relabel p q g x := Nat.mul_pos (pow_pos hp _) (Nat.ordCompl_pos q hx.ne')

lemma relabel_inj {p q x y : ℕ} {g : ℕ → ℕ} (hp : p.Prime) (hg : Function.Injective g)
    (hx : 0 < x) (hy : 0 < y) (hX : ¬ p ∣ ordCompl[q] x) (hY : ¬ p ∣ ordCompl[q] y)
    (he : relabel p q g x=relabel p q g y) : x=y := by
  have hC:=congrArg (fun z => ordCompl[p] z) he
  simp only [relabel,Nat.ordCompl_pow_mul_of_not_dvd _ hp hX,Nat.ordCompl_pow_mul_of_not_dvd _ hp hY] at hC
  have he' : p^(g (x.factorization q))=p^(g (y.factorization q)) := by
    unfold relabel at he;rw [hC] at he
    exact Nat.eq_of_mul_eq_mul_right (Nat.ordCompl_pos q hy.ne') he
  have e := hg (Nat.pow_right_injective hp.one_lt he')
  exact (Nat.ordProj_mul_ordCompl_eq_self x q).symm.trans ((congrArg₂ (· * ·) (congrArg (q ^ ·) e) hC).trans (Nat.ordProj_mul_ordCompl_eq_self y q))

private def shift (s t j : ℕ) := if j ≤ s then j else t+(j-s)
lemma shift_inj {s t : ℕ} (h : s ≤ t) : Function.Injective (shift s t) := by
  intro i j he
  unfold shift at he; split_ifs at he <;> omega

lemma bounded_relabel {p q s t U x : ℕ} (hpq : p ≤ q) (hq : 0 < q)
    (hpow : q^s ≤ p^t) (hx : x ≤ q^s*U) :
    relabel p q (shift s t) x  ≤  p^t*U := by
  let j := x.factorization q
  let V := ordCompl[q] x
  have eq : q^j*V=x := Nat.ordProj_mul_ordCompl_eq_self x q
  change p^(shift s t j)*V  ≤  p^t*U
  by_cases h : j ≤ s
  · rw [shift,if_pos h]
    exact (Nat.mul_le_mul_right V (Nat.pow_le_pow_left hpq _)).trans
      (eq ▸ hx.trans (Nat.mul_le_mul_right U hpow))
  · rw [shift,if_neg h,pow_add,mul_assoc]
    apply Nat.mul_le_mul_left
    have he : j=s+(j-s) := by omega
    have hV : q^(j-s)*V ≤ U := by
      apply (mul_le_mul_iff_right₀ (pow_pos hq s)).mp
      calc q^s*(q^(j-s)*V) = x := by rw [←mul_assoc,←pow_add,←he,eq]
           _  ≤  _ := hx
    exact (Nat.mul_le_mul_right V (Nat.pow_le_pow_left hpq _)).trans hV

lemma relabel_bad {p q s t U x : ℕ} (hp : p.Prime) (hU : 0 < U) (hnU : ¬ p ∣ U)
    (hV : ¬ p ∣ ordCompl[q] x) (hbad : ¬ x ∣ q^s*U) :
    ¬ relabel p q (shift s t) x  ∣  p^t*U := by
  intro hd
  let j := x.factorization q
  let V := ordCompl[q] x
  change p^(shift s t j)*V  ∣  p^t*U at hd
  by_cases h : j ≤ s
  · have hco : V.Coprime (p^t) := (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hV)).pow_right _
    have hVU : V ∣ U := hco.dvd_mul_left.mp ((dvd_mul_left V _).trans hd)
    apply hbad
    rw [←Nat.ordProj_mul_ordCompl_eq_self x q]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ h) hVU
  · have hD : p^(shift s t j)  ∣  p^t := ((hp.coprime_iff_not_dvd.mpr hnU).pow_left _).dvd_mul_right.mp
        ((dvd_mul_right (p^(shift s t j)) V).trans hd)
    have hl := Nat.le_of_dvd (pow_pos hp.pos t) hD
    have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hl
    rw [shift,if_neg h] at this
    omega

lemma no_missing {p q x : ℕ} {A : Finset ℕ} (hp : p.Prime) (hq : q.Prime)
    (hx : 0 < x) (hpA : p∉A) (hs : x.primeFactors ⊆ insert q A) : ¬ p ∣ ordCompl[q] x :=
  fun hd => hpA (common_support hq hx hs (hp.mem_primeFactors hd (Nat.ordCompl_pos q hx.ne').ne'))
end SolverB.Record

namespace SolverB.Record
open OMA.S_oeis_a360589

lemma base_pos {A : Finset ℕ} (hA : ∀ r ∈ A, Nat.Prime r) : 0 < base A :=
  Finset.prod_pos fun r hr => (hA r hr).pos

lemma insert_primes {p : ℕ} {A : Finset ℕ} (hp : p.Prime) (hA : ∀ r ∈ A, Nat.Prime r) :
    ∀ r ∈ insert p A, Nat.Prime r := by
  intro r hr;rcases Finset.mem_insert.mp hr with rfl|h;exact hp;exact hA _ h

lemma mem_bad {A : Finset ℕ} {S x : ℕ} : x ∈ bad A S ↔
    0 < x ∧ x ≤ S ∧ x.primeFactors ⊆ A ∧ ¬ x ∣ S := by
  simp [bad,and_assoc,show 1 ≤ x ↔ 0 < x by omega]

lemma mem_smooth {A : Finset ℕ} {S x : ℕ} : x ∈ smooth A S ↔
    0 < x ∧ x ≤ S ∧ x.primeFactors ⊆ A := by simp [smooth,and_assoc,show 1 ≤ x ↔ 0 < x by omega]

lemma via_shift {A : Finset ℕ} {p q S : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hA : ∀ r ∈ A, Nat.Prime r) (hpA : p ∉ A) (hqA : q ∉ A)
    (hw : p^2 ≤ q) (hS : 0 < S) (hs : S.primeFactors ⊆ insert q A) :
    ∃ m, 0 < m ∧ m < base (insert q A)*S ∧ (bad (insert q A) S).card ≤ f m := by
  let s := S.factorization q
  let U := ordCompl[q] S
  let t := Nat.clog p (q^s)
  let T := p^t*U
  have hU : 0 < U := Nat.ordCompl_pos q hS.ne'
  have hNU : ¬ p ∣ U := no_missing hp hq hS hpA hs
  have hEq : q^s*U=S := Nat.ordProj_mul_ordCompl_eq_self S q
  have hpow : q^s ≤ p^t := Nat.le_pow_clog hp.one_lt _
  have hpq : p ≤ q := by nlinarith [hp.two_le]
  have hst : s ≤ t := (Nat.pow_le_pow_iff_right hp.one_lt).mp ((Nat.pow_le_pow_left hpq s).trans hpow)
  have hlt : p^t < p*q^s := by
    by_cases e : t=0
    · rw [e,pow_zero]; have := pow_pos hq.pos s; nlinarith [hp.two_le]
    · have hs' : 1 < q^s := by
        by_contra! hx
        have he : q^s=1 := by have := pow_pos hq.pos s; omega
        exact e (by simp [t,he])
      have h := Nat.pow_pred_clog_lt_self hp.one_lt hs'
      have he : t=(t-1)+1 := by omega
      calc p^t = p*p^(t-1) := by nth_rw 1 [he]; ring
           _ < _ := Nat.mul_lt_mul_of_pos_left h hp.pos
  have hT : 0 < T := Nat.mul_pos (pow_pos hp.pos t) hU
  have hTsup : T.primeFactors ⊆ insert p A := by
    exact relabel_support (fun _ => t) hp hq hS hs
  let P := insert q A
  let Q := insert p A
  have hcmp : base Q*T < base P*S := by
    have hb := base_pos hA
    have h1 : p*T < q*S := by
      dsimp [T]; rw [←hEq]
      calc p*(p^t*U) < p*((p*q^s)*U) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hlt hU) hp.pos
           _ = p^2*(q^s*U) := by ring
           _ ≤ q*(q^s*U) := Nat.mul_le_mul_right _ hw
    have hqbase : base P=q*base A := Finset.prod_insert hqA
    have hpbase : base Q=p*base A := Finset.prod_insert hpA
    rw [hqbase,hpbase]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_lt_mul_of_pos_left h1 hb
  refine ⟨base Q*T,Nat.mul_pos (base_pos (insert_primes hp hA)) hT,hcmp,?_⟩
  have sf := score (insert_primes hp hA) hT hTsup
  have bb := bad_add_tau hT hTsup
  have ec : f (base Q*T) = (bad Q T).card := by change f (base (insert p A)*T) = (bad (insert p A) T).card; omega
  rw [ec]
  apply Finset.card_le_card_of_injOn (relabel p q (shift s t))
  · intro x hx
    obtain ⟨hx0,hxS,hxP,hxb⟩ := mem_bad.mp hx
    apply mem_bad.mpr
    have hxS' : x≤q^s*U := hEq ▸ hxS
    exact ⟨relabel_pos _ _ hp.pos hx0,bounded_relabel hpq hq.pos hpow hxS',
      relabel_support _ hp hq hx0 hxP,relabel_bad hp hU hNU (no_missing hp hq hx0 hpA hxP) (hEq ▸ hxb)⟩
  · intro x hx y hy eq
    obtain ⟨hx0,_,hxP,_⟩ := mem_bad.mp hx
    obtain ⟨hy0,_,hyP,_⟩ := mem_bad.mp hy
    exact relabel_inj hp (shift_inj hst) hx0 hy0 (no_missing hp hq hx0 hpA hxP) (no_missing hp hq hy0 hpA hyP) eq

end SolverB.Record

namespace SolverB.Record
open OMA.S_oeis_a360589
private def extra (p q S : ℕ) :=
  (smooth {2,p} S).filter fun y => S  <  relabel q p id y

lemma inverse_relabel {p q x : ℕ} (hp : Nat.Prime p) (hx : 0 < x)
    (hU : ¬p ∣ ordCompl[q] x) : relabel q p id (relabel p q id x)=x := by
  let U := ordCompl[q] x
  let j := x.factorization q
  have hu : U ≠ 0 := (Nat.ordCompl_pos q hx.ne').ne'
  have he : (p^j*U).factorization p=j := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu,hp.factorization_pow]
    simp [Nat.factorization_eq_zero_of_not_dvd hU,U]
  change q^((p^j*U).factorization p) * ordCompl[p] (p^j*U) = x
  rw [Nat.ordCompl_pow_mul_of_not_dvd j hp hU,he]
  exact Nat.ordProj_mul_ordCompl_eq_self x q

lemma surplus {A : Finset ℕ} {p q S T : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p  ≤  q)
    (hpA : p ∉ A) (h2 : 2 ∈ A) (hST : S  ≤  T) :
    (smooth (insert q A) S).card + (extra p q S).card  ≤  (smooth (insert p A) T).card := by
  let f := relabel p q id
  let D := smooth (insert q A) S
  let E := extra p q S
  have inj : Set.InjOn f (D : Set ℕ) := by
    intro x hx y hy eq
    obtain ⟨hx0,_,hxP⟩ := mem_smooth.mp hx
    obtain ⟨hy0,_,hyP⟩ := mem_smooth.mp hy
    exact relabel_inj hp Function.injective_id hx0 hy0 (no_missing hp hq hx0 hpA hxP) (no_missing hp hq hy0 hpA hyP) eq
  have disj : Disjoint (D.image f) E := by
    apply Finset.disjoint_left.mpr
    intro y hy he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hx0,hxS,hxP⟩ := mem_smooth.mp hx
    have hh := (Finset.mem_filter.mp he).2
    dsimp only [f] at hh
    rw [inverse_relabel hp hx0 (no_missing hp hq hx0 hpA hxP)] at hh
    omega
  have incl : (D.image f) ∪ E ⊆ smooth (insert p A) T := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy|hy
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hx0,hxS,hxP⟩ := mem_smooth.mp hx
      apply mem_smooth.mpr
      have he : f x  ≤  x := by
        calc f x  ≤  q^(x.factorization q)*ordCompl[q] x := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hpq _)
             _ = x := Nat.ordProj_mul_ordCompl_eq_self x q
      exact ⟨relabel_pos _ _ hp.pos hx0,he.trans (hxS.trans hST),relabel_support _ hp hq hx0 hxP⟩
    · obtain ⟨hy0,hyS,hyP⟩ := mem_smooth.mp (Finset.mem_filter.mp hy).1
      apply mem_smooth.mpr
      refine ⟨hy0,hyS.trans hST,hyP.trans ?_⟩
      intro r hr; simp at hr;rcases hr with rfl|rfl  <;> simp [h2]
  have h := Finset.card_le_card incl
  rw [Finset.card_union_of_disjoint disj,Finset.card_image_of_injOn inj] at h
  exact h

theorem close_descent {A : Finset ℕ} {p q S T : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hA : ∀ r ∈ A, Nat.Prime r) (hpq : p < q) (hpA : p ∉ A) (hqA : q ∉ A) (h2 : 2 ∈ A)
    (hS : 0 < S) (hs : S.primeFactors ⊆ insert q A) (hST : S ≤ T)
    (ht : T.primeFactors ⊆ insert p A) (hlt : p*T < q*S)
    (hdiv : T.divisors.card  ≤  S.divisors.card + (extra p q S).card) :
    ∃ m, 0 < m ∧ m < base (insert q A)*S ∧ (bad (insert q A) S).card  ≤  f m := by
  let Q := insert p A
  have hT := hS.trans_le hST
  refine ⟨base Q*T,Nat.mul_pos (base_pos (insert_primes hp hA)) hT,?_,?_⟩
  · have hqbase : base (insert q A)=q*base A := Finset.prod_insert hqA
    have hpbase : base Q=p*base A := Finset.prod_insert hpA
    rw [hqbase,hpbase]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_lt_mul_of_pos_left hlt (base_pos hA)
  · have h := surplus hp hq hpq.le hpA h2 hST
    have h1 := bad_add_tau hS hs
    have h2' := score (insert_primes hp hA) hT ht
    dsimp only [Q]; omega

end SolverB.Record

namespace SolverB.Record
open OMA.S_oeis_a360589
lemma prod_linear (P : Finset ℕ) (z : ℕ → ℕ) :
    2^P.card * (2 + P.sum z) ≤ 2 * P.prod (fun r => 2+z r) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a P ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Finset.prod_insert ha, pow_succ]
    have h0 : 2^P.card ≤ P.prod (fun r => 2+z r) := by
      calc _ = P.prod (fun _ => 2) := by simp
           _ ≤ _ := Finset.prod_le_prod' (fun r _ => by omega)
    nlinarith [Nat.mul_le_mul_right (z a) h0]

lemma size_bounds {S q : ℕ} (hS : 0 < S) (hmax : ∀ r ∈ S.primeFactors, r ≤ q) :
    let P := S.primeFactors
    let Z := P.sum (fun r => S.factorization r-1)
    S ≤ base P*q^Z ∧ 2^P.card*(2+Z) ≤ 2*S.divisors.card := by
  dsimp only
  let z (r : ℕ) := S.factorization r-1
  have e (r : ℕ) (hr : r ∈ S.primeFactors) : S.factorization r=z r+1 := by
    have hn : S.factorization r≠0 := Finsupp.mem_support_iff.mp (show r ∈ S.factorization.support by exact hr)
    dsimp [z];omega
  constructor
  · calc S = S.primeFactors.prod (fun r => r^(S.factorization r)) := (Nat.prod_factorization_pow_eq_self hS.ne').symm
         _ ≤ S.primeFactors.prod (fun r => r*q^(z r)) := by
           apply Finset.prod_le_prod'; intro r hr
           rw [e r hr,pow_succ,mul_comm]
           exact Nat.mul_le_mul_left r (Nat.pow_le_pow_left (hmax r hr) _)
         _ = base S.primeFactors*q^(S.primeFactors.sum z) := by
           rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum];rfl
  · rw [Nat.card_divisors hS.ne']
    have he : S.primeFactors.prod (fun r => S.factorization r+1) = S.primeFactors.prod (fun r => 2+z r) := by
      apply Finset.prod_congr rfl; intro r hr;rw [e r hr];omega
    rw [he];exact prod_linear _ _

theorem dyadic_divisor_bound {S q B : ℕ} (hS : 0 < S)
    (hm : ∀ r ∈ S.primeFactors, r ≤ q) (hk : 0 < S.primeFactors.card)
    (hbase : (4*base S.primeFactors)^B ≤ 2^(2^S.primeFactors.card))
    (hslope : q^B ≤ 2^(2^(S.primeFactors.card-1))) :
    B*(Nat.log 2 S+2) ≤ S.divisors.card := by
  let k := S.primeFactors.card
  let Z := S.primeFactors.sum (fun r => S.factorization r-1)
  let R := base S.primeFactors
  obtain ⟨hs,hd⟩ := size_bounds hS hm
  have hZ : S ≤ R*q^Z := hs
  have hx : 2^(B*(Nat.log 2 S+2)) ≤ 2^(2^k + 2^(k-1)*Z) := by
    calc 2^(B*(Nat.log 2 S+2)) = (4*2^(Nat.log 2 S))^B := by rw [mul_comm B,pow_mul,pow_add];ring
         _ ≤ (4*(R*q^Z))^B := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ((Nat.pow_log_le_self _ hS.ne').trans hZ)) _
         _ = (4*R)^B*(q^B)^Z := by rw [← mul_assoc,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm Z B]
         _ ≤ 2^(2^k)*(2^(2^(k-1)))^Z := Nat.mul_le_mul hbase (Nat.pow_le_pow_left hslope _)
         _ = 2^(2^k + 2^(k-1)*Z) := by rw [pow_add,pow_mul]
  have he : 2^k=2*2^(k-1) := by
    have eq : k=(k-1)+1 := by dsimp [k];omega
    nth_rw 1 [eq];rw [pow_succ,mul_comm]
  have hh := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hx
  change 2^k*(2+Z) ≤ 2*S.divisors.card at hd
  nlinarith [he,congrArg (fun x : ℕ => x*Z) he]
end SolverB.Record

namespace OMA.R_oeis_a360589_R1_H2_R1
open SolverB.Record OMA.S_oeis_a360589
/-- For nine or more primes the dyadic grid suffices without using the surplus. -/
def H1 : Prop := ∀ (A : Finset ℕ) (p q S : ℕ), p.Prime → q.Prime → (∀ r ∈ A, Nat.Prime r) →
  p ∉ A → q ∉ A → p < q → q < p^2 → 2 ∈ A →
  (∀ r : ℕ, r.Prime → r < p → r ∈ A) → (∀ r ∈ A, r < q) →
  0 < S → S.primeFactors = insert q A → 8 ≤ A.card →
  ∃ T : ℕ, S ≤ T ∧ p*T < q*S ∧ T.primeFactors ⊆ insert p A ∧ T.divisors.card ≤ S.divisors.card

/-- For at most eight primes the two-prime surplus covers any extra divisors. -/
def H2 : Prop := ∀ (A : Finset ℕ) (p q S : ℕ), p.Prime → q.Prime → (∀ r ∈ A, Nat.Prime r) →
  p ∉ A → q ∉ A → p < q → q < p^2 → 2 ∈ A →
  (∀ r : ℕ, r.Prime → r < p → r ∈ A) → (∀ r ∈ A, r < q) →
  0 < S → S.primeFactors = insert q A → A.card < 8 →
  ∃ T : ℕ, S ≤ T ∧ p*T < q*S ∧ T.primeFactors ⊆ insert p A ∧
    T.divisors.card ≤ S.divisors.card + (((Finset.Icc 1 S).filter (fun y : ℕ => y.primeFactors ⊆ {2,p})).filter
      (fun y => S < q^(y.factorization p)*ordCompl[p] y)).card

private lemma one_support {q y : ℕ} (hq : q.Prime) (hy : 0 < y) (hs : y.primeFactors ⊆ {q}) :
    y = q^(y.factorization q) := by
  have h := common_support (A := ∅) hq hy (by simpa using hs)
  have hu := Nat.primeFactors_eq_empty.mp (Finset.subset_empty.mp h)
  have he : ordCompl[q] y = 1 := hu.resolve_left (Nat.ordCompl_pos q hy.ne').ne'
  simpa only [he,mul_one] using (Nat.ordProj_mul_ordCompl_eq_self y q).symm

private lemma singleton_bad {q S : ℕ} (hq : q.Prime) (hS : 0 < S) (hs : S.primeFactors ⊆ {q}) :
    bad {q} S = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hx0,hxS,hxq,hxb⟩ := mem_bad.mp hx
  have he := one_support hq hx0 hxq
  have hE := one_support hq hS hs
  have hl := (Nat.pow_le_pow_iff_right hq.one_lt).mp (he ▸ hE ▸ hxS : q^(x.factorization q) ≤ q^(S.factorization q))
  apply hxb
  exact he.symm ▸ hE.symm ▸ pow_dvd_pow q hl

theorem main : H1 → H2 → OMA.R_oeis_a360589_R1.H2 := by
  classical
  intro large small n S hn hRS hdiv gap many
  change ¬ (∀ q ∈ n.primeFactors, ∀ p : ℕ, p.Prime → p < q → p ∣ n) at gap
  change 2 ≤ (bad n.primeFactors S).card at many
  change ∃ m : ℕ, 0 < m ∧ m < n ∧ (bad n.primeFactors S).card ≤ f m
  push Not at gap
  obtain ⟨q0,hq0,p0,hp0,hpq0,hnd0⟩ := gap
  have hmissing : ∃ r : ℕ, r.Prime ∧ r ∉ n.primeFactors := ⟨p0,hp0,fun h => hnd0 (Nat.dvd_of_mem_primeFactors h)⟩
  let p := Nat.find hmissing
  have hps : p.Prime ∧ p ∉ n.primeFactors := Nat.find_spec hmissing
  have hnear : p ≤ p0 := Nat.find_min' hmissing ⟨hp0,fun h => hnd0 (Nat.dvd_of_mem_primeFactors h)⟩
  let q := n.primeFactors.max' ⟨q0,hq0⟩
  have hq : q ∈ n.primeFactors := Finset.max'_mem _ _
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hpq : p < q := hnear.trans_lt (hpq0.trans_le (Finset.le_max' _ _ hq0))
  let A := n.primeFactors.erase q
  have eP : insert q A=n.primeFactors := Finset.insert_erase hq
  have hA : ∀ r ∈ A, Nat.Prime r := fun _ hr => Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)
  have hpA : p ∉ A := fun h => hps.2 (Finset.mem_of_mem_erase h)
  have hqA : q ∉ A := Finset.notMem_erase _ _
  have hS : 0 < S := by
    by_contra! hz
    have he : S=0 := by omega
    rw [he,Nat.mul_zero] at hRS
    omega
  have hdS : S ∣ n := hRS ▸ dvd_mul_left S (rad n)
  have eS : S.primeFactors = insert q A := by
    rw [eP]
    exact Finset.Subset.antisymm (Nat.primeFactors_mono hdS hn.ne') ((Nat.prod_primeFactors_dvd_iff hS.ne').mp hdiv)
  have eN : base (insert q A)*S=n := by rw [eP]; exact hRS
  have low (r : ℕ) (hr : r.Prime) (hlt : r < p) : r ∈ A := by
    apply Finset.mem_erase.mpr
    exact ⟨(hlt.trans hpq).ne,by by_contra h; exact Nat.find_min hmissing hlt ⟨hr,h⟩⟩
  have hi : ∀ r ∈ A, r < q := by
    intro r hr
    obtain ⟨hd,hin⟩ := Finset.mem_erase.mp hr
    exact lt_of_le_of_ne (Finset.le_max' _ _ hin) hd
  rw [← eP]
  by_cases wide : p^2 ≤ q
  · rw [←eN]
    exact via_shift hps.1 hqp hA hpA hqA wide hS eS.subset
  have two : 2 ∈ A := by
    by_cases h : 2 < p
    · exact low 2 Nat.prime_two h
    have ep : p=2 := by have := hps.1.two_le;omega
    have eq : q=3 := by rw [ep] at wide hpq; omega
    have ea : A=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      have h1 := (hA r hr).two_le
      have h2 := hi r hr
      have e : r=p := by omega
      exact hpA (e ▸ hr)
    have hsingle : n.primeFactors={q} := by rw [←eP,ea];simp
    rw [hsingle,singleton_bad hqp hS (by simpa [eS,ea])] at many
    simp at many
  have ex : ∃ T : ℕ, S ≤ T ∧ p*T < q*S ∧ T.primeFactors ⊆ insert p A ∧
      T.divisors.card ≤ S.divisors.card + (extra p q S).card := by
    by_cases h : 8 ≤ A.card
    · obtain ⟨T,h1,h2,h3,h4⟩ := large A p q S hps.1 hqp hA hpA hqA hpq (by omega) two low hi hS eS h
      exact ⟨T,h1,h2,h3,by omega⟩
    · exact small A p q S hps.1 hqp hA hpA hqA hpq (by omega) two low hi hS eS (by omega)
  obtain ⟨T,h1,h2,h3,h4⟩ := ex
  rw [←eN]
  exact close_descent hps.1 hqp hA hpq hpA hqA two hS eS.subset h1 h3 h2 h4
end OMA.R_oeis_a360589_R1_H2_R1
