import OMAReductions.R_oeis_a360589_R1
-- Credit: @ordinarybob. The identity for smooth nondivisors follows @minimumnz in the parent reduction.
/-! A smaller integer with at least as many nondivisors for every squareful candidate whose prime support skips a prime. -/

namespace SolverB.Record
open OMA.S_oeis_a360589
def bad (P : Finset ℕ) (S : ℕ) : Finset ℕ :=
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


def smooth (P : Finset ℕ) (X : ℕ) := (Finset.Icc 1 X).filter fun x => x.primeFactors ⊆ P
def base (P : Finset ℕ) := ∏ r ∈ P, r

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
def relabel (p q : ℕ) (g : ℕ → ℕ) (x : ℕ) := p^(g (x.factorization q)) * ordCompl[q] x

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

def shift (s t j : ℕ) := if j ≤ s then j else t+(j-s)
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
def extra (p q S : ℕ) :=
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

namespace SolverB.Record
lemma divisor_product {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    (u*v).divisors.card ≤ u.divisors.card*v.divisors.card := by
  let D := u.divisors ×ˢ v.divisors
  have h : (u*v).divisors ⊆ D.image (fun t => t.1*t.2) := by
    intro x hx
    obtain ⟨d,e,hd,he,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hx).1
    exact Finset.mem_image.mpr ⟨(d,e),Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd,hu.ne'⟩,Nat.mem_divisors.mpr ⟨he,hv.ne'⟩⟩,rfl⟩
  simpa [D] using (Finset.card_le_card h).trans Finset.card_image_le

lemma tau_pow2 (a : ℕ) : (2^a).divisors.card=a+1 := by
  rw [Nat.divisors_prime_pow Nat.prime_two]
  simp

lemma supported_small {A : Finset ℕ} {p t : ℕ} (ht : 0 < t) (hle : t ≤ p)
    (hprime : ∀ r : ℕ, r.Prime → r < p → r ∈ A) : t.primeFactors ⊆ insert p A := by
  intro r hr
  have hl := (Nat.le_of_dvd ht (Nat.dvd_of_mem_primeFactors hr)).trans hle
  rcases hl.eq_or_lt with h|h
  · exact Finset.mem_insert.mpr (Or.inl h)
  · exact Finset.mem_insert.mpr (Or.inr (hprime r (Nat.prime_of_mem_primeFactors hr) h))

lemma supported_twos {A : Finset ℕ} (a : ℕ) (h2 : 2 ∈ A) : (2^a).primeFactors ⊆ A := by
  intro r hr
  have h := (Nat.prime_of_mem_primeFactors hr).dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hr)
  exact ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hr) Nat.prime_two).mp h) ▸ h2

theorem dyad_grid {A : Finset ℕ} {p q S B : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp3 : 2 < p) (hpq : p < q) (hpS : p ≤ S) (h2 : 2 ∈ A)
    (hsmall : ∀ r : ℕ, r.Prime → r < p → r ∈ A)
    (hB : ∀ t : ℕ, 0 < t → t ≤ p → t.divisors.card ≤ B) :
    ∃ T : ℕ, S ≤ T ∧ p*T < q*S ∧ T.primeFactors ⊆ insert p A ∧
        T.divisors.card ≤ B*(Nat.log 2 S+2) := by
  have hS : 0 < S := hp.pos.trans_le hpS
  have hex : ∃ a : ℕ, S ≤ p*2^a := by
    refine ⟨Nat.clog 2 S,(Nat.le_pow_clog (by decide : 1<2) S).trans ?_⟩
    have h := Nat.mul_le_mul_right (2^(Nat.clog 2 S)) (show 1 ≤ p from hp.pos)
    simpa using h
  let a := Nat.find hex
  let w := 2^a
  have hw : 0 < w := pow_pos (by decide) _
  have ha : S ≤ p*w := Nat.find_spec hex
  have hshort : p*w ≤ 2*S := by
    by_cases zero : a=0
    · dsimp [w];rw [zero,pow_zero,mul_one];omega
    · have he : a=a-1+1 := by omega
      have h : ¬ S ≤ p*2^(a-1) := Nat.find_min hex (show a-1 < a by omega)
      dsimp [w];rw [he,pow_succ,←mul_assoc]
      omega
  have hwS : w ≤ S := by nlinarith [Nat.mul_le_mul_right w hp.two_le]
  have alog : a ≤ Nat.log 2 S := Nat.le_log_of_pow_le (by decide) hwS
  have htE : ∃ t : ℕ, S ≤ t*w := ⟨p,ha⟩
  let t := Nat.find htE
  have htS : S ≤ t*w := Nat.find_spec htE
  have htP : t ≤ p := Nat.find_min' htE ha
  have ht0 : 0 < t := by
    by_contra! h
    have he : t=0 := by omega
    rw [he,zero_mul] at htS;omega
  have htlt : t*w < S+w := by
    have h : ¬ S ≤ (t-1)*w := Nat.find_min htE (show t-1<t by omega)
    have h' : t*w = (t-1)*w+w := by nth_rw 1 [show t=t-1+1 by omega];ring
    omega
  have hp2q : p+2 ≤ q := by
    obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨v,hv⟩ := hq.odd_of_ne_two (by omega)
    omega
  have hcomp : p*(t*w) < q*S := by
    calc p*(t*w) < p*(S+w) := Nat.mul_lt_mul_of_pos_left htlt hp.pos
         _ ≤ (p+2)*S := by rw [mul_add,add_mul];omega
         _ ≤ q*S := Nat.mul_le_mul_right S hp2q
  refine ⟨t*w,htS,hcomp,?_,?_⟩
  · rw [Nat.primeFactors_mul ht0.ne' hw.ne']
    apply Finset.union_subset (supported_small ht0 htP hsmall)
    exact supported_twos a (Finset.mem_insert_of_mem h2)
  · apply (divisor_product ht0 hw).trans
    dsimp [w];rw [tau_pow2]
    exact Nat.mul_le_mul (hB t ht0 htP) (by omega)

theorem power_grid {A : Finset ℕ} {p q S : ℕ} (hp : 0 < p) (hS : 0 < S) (h2 : 2 ∈ A)
    (hgap : 2*p ≤ q) : ∃ T : ℕ, S ≤ T ∧ p*T < q*S ∧ T.primeFactors ⊆ insert p A ∧
        T.divisors.card ≤ Nat.log 2 S+2 := by
  let a := Nat.clog 2 S
  have hle : S ≤ 2^a := Nat.le_pow_clog (by decide) _
  have hlt : 2^a < 2*S := by
    by_cases h : S=1
    · simp [a,h]
    · have H := Nat.pow_pred_clog_lt_self (by decide : 1<2) (show 1<S by omega)
      have ha : 0<a := Nat.clog_pos (by decide) (by omega)
      change 2^a.pred < S at H
      calc 2^a = 2^a.pred*2 := by conv_lhs => rw [←Nat.succ_pred_eq_of_pos ha,pow_succ]
           _ < 2*S := by omega
  have ha : a ≤ Nat.log 2 S+1 := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    exact (Nat.lt_pow_succ_log_self (by decide) _).le
  refine ⟨2^a,hle,?_,supported_twos a (Finset.mem_insert_of_mem h2),?_⟩
  · calc p*2^a < p*(2*S) := Nat.mul_lt_mul_of_pos_left hlt hp
         _ = (2*p)*S := by ring
         _ ≤ q*S := Nat.mul_le_mul_right _ hgap
  · rw [tau_pow2];omega
end SolverB.Record

namespace SolverB.Record
open OMA.S_oeis_a360589
lemma divisor_pair_bound {t N : ℕ} (ht : 0 < t) (h : t ≤ N*N) :
    t.divisors.card ≤ 2*N := by
  let D := Finset.Icc 1 N
  have incl : t.divisors ⊆ D ∪ (D.image (fun e => t/e)) := by
    intro d hd
    have hdt := (Nat.mem_divisors.mp hd).1
    have hd0 := Nat.pos_of_dvd_of_pos hdt ht
    by_cases hs : d ≤ N
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hd0,hs⟩)
    · obtain ⟨e,he⟩ := hdt
      have e0 : 0 < e := by by_contra! hz; have z : e=0 := Nat.eq_zero_of_le_zero hz; simp [he,z] at ht
      have eN : e ≤ N := by
        by_contra! h'
        have := Nat.mul_lt_mul_of_lt_of_le (show N<d by omega) h'.le (by omega : 0<e)
        nlinarith [Nat.mul_le_mul_left N h'.le,Nat.mul_lt_mul_of_pos_right (show N<d by omega) e0]
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨e,Finset.mem_Icc.mpr ⟨e0,eN⟩,by simp [he,Nat.mul_div_cancel _ e0]⟩
  calc _ ≤ (D ∪ (D.image (fun e => t/e))).card := Finset.card_le_card incl
       _ ≤ D.card + (D.image (fun e => t/e)).card := Finset.card_union_le ..
       _ ≤ D.card + D.card := Nat.add_le_add_left Finset.card_image_le _
       _ = 2*N := by simp [D];omega

lemma missing_size {A : Finset ℕ} {p : ℕ} (hfirst : ∀ r : ℕ, r.Prime → r < p → r ∈ A) :
    p ≤ 2^(A.card+1) := by
  classical
  let g (i : ℕ) := (Nat.bertrand (2^i) (by positivity)).choose
  have gg (i : ℕ) : (g i).Prime ∧ 2^i < g i ∧ g i ≤ 2*2^i :=
    (Nat.bertrand (2^i) (by positivity)).choose_spec
  have gi : StrictMono g := strictMono_nat_of_lt_succ (fun i => (gg i).2.2.trans_lt (by simpa [pow_succ,mul_comm] using (gg (i+1)).2.1))
  by_contra! hp
  have incl : (Finset.range (A.card+1)).image g ⊆ A := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    have hle : i+1 ≤ A.card+1 := Finset.mem_range.mp hi
    apply hfirst _ (gg i).1
    calc g i ≤ 2*2^i := (gg i).2.2
         _ = 2^(i+1) := by ring
         _ ≤ 2^(A.card+1) := Nat.pow_le_pow_right (by decide) hle
         _ < p := hp
  have hl := Finset.card_le_card incl
  rw [Finset.card_image_of_injective _ gi.injective,Finset.card_range] at hl
  omega

lemma coarse_div {S q B L : ℕ} (hS : 0 < S) (hmax : ∀ r ∈ S.primeFactors, r ≤ q)
    (hL : q ≤ 2^L) (hk : 0<S.primeFactors.card)
    (hbase : B*(L*S.primeFactors.card+2) ≤ 2^S.primeFactors.card)
    (hslope : B*L ≤ 2^(S.primeFactors.card-1)) :
    B*(Nat.log 2 S+2) ≤ S.divisors.card := by
  apply dyadic_divisor_bound hS hmax hk
  · have hb : base S.primeFactors ≤ (2^L)^S.primeFactors.card := by
      calc base S.primeFactors ≤ S.primeFactors.prod (fun _ => 2^L) :=
             Finset.prod_le_prod' (fun r hr => (hmax r hr).trans hL)
           _ = _ := by simp
    calc (4*base S.primeFactors)^B ≤ (4*(2^L)^S.primeFactors.card)^B :=
              Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hb) _
         _ = 2^(B*(L*S.primeFactors.card+2)) := by rw [mul_comm B,pow_mul,pow_add,pow_mul];ring
         _ ≤ _ := Nat.pow_le_pow_right (by decide) hbase
  · calc q^B ≤ (2^L)^B := Nat.pow_le_pow_left hL _
         _ = 2^(B*L) := by rw [mul_comm B,pow_mul]
         _ ≤ _ := Nat.pow_le_pow_right (by decide) hslope

lemma large_exponential (k : ℕ) (hk : 24 ≤ k) : 4*k^2+4 ≤ 2^(k/2) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hl : k < 26
    · interval_cases k <;> decide
    · have h := ih (k-2) (by omega) (by omega)
      have e : k/2 = (k-2)/2+1 := by omega
      have ek := Nat.sub_add_cancel (show 2≤k by omega)
      have hx : 4*k^2+4 ≤ 2*(4*(k-2)^2+4) := by
        let m := k-2
        have hm : 24 ≤ m := by dsimp [m];omega
        have em : k=m+2 := ek.symm
        change 4*k^2+4 ≤ 2*(4*m^2+4)
        rw [em]
        nlinarith [Nat.mul_le_mul_right m (show 12 ≤ m by omega)]
      calc 4*k^2+4 ≤ 2*(4*(k-2)^2+4) := hx
           _ ≤ 2*2^((k-2)/2) := Nat.mul_le_mul_left _ h
           _ = 2^(k/2) := by rw [e,pow_succ,mul_comm]

lemma high_constants {k : ℕ} (hk : 24 ≤ k) :
    let B := 2*2^((k+1)/2)
    B*((2*k)*k+2) ≤ 2^k ∧ B*(2*k) ≤ 2^(k-1) := by
  let d := (k+1)/2
  have eq : k=d+k/2 := by dsimp [d];omega
  have b := large_exponential k hk
  have hb : (2*2^d)*(2*k*k+2) ≤ 2^k := by
    calc _ = (4*k^2+4)*2^d := by ring
         _ ≤ (2^(k/2))*2^d := Nat.mul_le_mul_right _ b
         _ = 2^k := by rw [←pow_add];congr 1;omega
  refine ⟨hb,?_⟩
  have he : 2^k=2*2^(k-1) := by nth_rw 1 [show k=k-1+1 by omega];rw [pow_succ,mul_comm]
  have : 2*(2*k) ≤ 2*k*k+2 := by nlinarith [Nat.zero_le ((k-1)^2)]
  have hmul := (Nat.mul_le_mul_left (2*2^d) this).trans hb
  dsimp only [d] at *
  nlinarith [he]
end SolverB.Record

namespace SolverB.Record
def cutoffPrime : ℕ → ℕ
  | 1 => 2
  | 2 => 3
  | 3 => 5
  | 4 => 7
  | 5 => 11
  | 6 => 13
  | 7 => 17
  | 8 => 19
  | 9 => 23
  | 10 => 29
  | 11 => 31
  | 12 => 37
  | 13 => 41
  | 14 => 43
  | 15 => 47
  | 16 => 53
  | 17 => 59
  | 18 => 61
  | 19 => 67
  | 20 => 71
  | 21 => 73
  | 22 => 79
  | 23 => 83
  | _ => 1
def maxTau (h : ℕ) := (Finset.range (h+1)).sup fun t => t.divisors.card

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem finite_high (k : ℕ) (h1 : 9 ≤ k) (h2 : k ≤ 23) :
    let h := cutoffPrime k
    let L := Nat.log 2 (2*h)+1
    let M := Nat.log 2 (h*h)+1
    let B := maxTau h
    k ≤ (Nat.primesLE h).card ∧
    B*(L*k+2) ≤ 2^k ∧ B*L ≤ 2^(k-1) ∧ (M*k+2) ≤ 2^k ∧ M ≤ 2^(k-1) := by
  interval_cases k <;> decide

theorem large_grid_case (A : Finset ℕ) (p q S : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hpA : p ∉ A) (hqA : q ∉ A) (hpq : p < q) (hnear : q<p^2)
    (h2 : 2 ∈ A) (low : ∀ r : ℕ, r.Prime → r < p → r ∈ A)
    (hi : ∀ r ∈ A, r < q) (hS : 0<S) (eS : S.primeFactors=insert q A) (hcard : 8 ≤ A.card) :
    ∃ T : ℕ, S ≤ T ∧ p*T < q*S ∧ T.primeFactors ⊆ insert p A ∧ T.divisors.card ≤ S.divisors.card := by
  let k := A.card+1
  have ke : S.primeFactors.card=k := by rw [eS,Finset.card_insert_of_notMem hqA]
  have hm : ∀ r ∈ S.primeFactors, r ≤ q := by
    intro r hr; rw [eS] at hr;rcases Finset.mem_insert.mp hr with rfl|hh;exact le_rfl;exact (hi r hh).le
  have hp3 : 2 < p := by
    have := hp.two_le
    by_contra! hh;have he : p=2 := by omega
    exact hpA (he ▸ h2)
  have hqS : q ≤ S := Nat.le_of_dvd hS (Nat.dvd_of_mem_primeFactors (by rw [eS];simp))
  have hsize : 0 < S.primeFactors.card := by rw [ke];dsimp [k];omega
  have usegrid (B L : ℕ) (hL : q ≤ 2^L) (hbase : B*(L*k+2) ≤ 2^k) (hslope : B*L ≤ 2^(k-1))
      (hs : ∀ t : ℕ, 0 < t → t ≤ p → t.divisors.card ≤ B) :
      ∃ T : ℕ, S ≤ T ∧ p*T < q*S ∧ T.primeFactors ⊆ insert p A ∧ T.divisors.card ≤ S.divisors.card := by
    obtain ⟨T,ht1,ht2,ht3,ht4⟩ := dyad_grid hp hq hp3 hpq (hpq.le.trans hqS) h2 low hs
    exact ⟨T,ht1,ht2,ht3,ht4.trans (coarse_div hS hm hL hsize (by rwa [ke]) (by rwa [ke]))⟩
  by_cases hk : 24 ≤ k
  · have hP := missing_size low
    let d := (k+1)/2
    have hd : k ≤ 2*d := by dsimp [d]; omega
    have hL : q ≤ 2^(2*k) := by
      calc q ≤ p^2 := hnear.le
           _ ≤ (2^k)^2 := Nat.pow_le_pow_left hP _
           _ = 2^(2*k) := by rw [mul_comm 2 k,pow_mul]
    obtain ⟨hb,hh⟩ := high_constants hk
    apply usegrid (2*2^d) (2*k) hL hb hh
    intro t ht0 ht
    apply divisor_pair_bound ht0
    calc t ≤ p := ht
         _ ≤ 2^k := hP
         _ ≤ 2^(2*d) := Nat.pow_le_pow_right (by decide) hd
         _ = 2^d*2^d := by rw [two_mul,pow_add]
  · have hk9 : 9 ≤ k := by dsimp [k];omega
    obtain ⟨hc,hb,hl,hb',hl'⟩ := finite_high k hk9 (by omega)
    let h := cutoffPrime k
    have hP : p ≤ h := by
      by_contra! hlt
      have sub : Nat.primesLE h ⊆ A := by
        intro r hr
        obtain ⟨ha,hb⟩ := Nat.mem_primesLE.mp hr
        exact low _ hb (ha.trans_lt hlt)
      have := Finset.card_le_card sub
      dsimp only [h] at this
      dsimp only [k] at hc
      dsimp only [k] at this
      omega
    by_cases gap : 2*p ≤ q
    · have hL : q ≤ 2^(Nat.log 2 (h*h)+1) := by
        have hqle : q ≤ h*h := hnear.le.trans (by simpa [pow_two] using (Nat.mul_le_mul hP hP))
        exact hqle.trans (Nat.lt_pow_succ_log_self (by decide) _).le
      obtain ⟨T,ht1,ht2,ht3,ht4⟩ := power_grid hp.pos hS h2 gap
      have hdiv := coarse_div (B:=1) hS hm hL hsize (by simpa only [ke,one_mul,h] using hb') (by simpa only [ke,one_mul,h] using hl')
      exact ⟨T,ht1,ht2,ht3,ht4.trans (by simpa only [one_mul] using hdiv)⟩
    · have hL : q ≤ 2^(Nat.log 2 (2*h)+1) := by
        have hqle : q ≤ 2*h := by omega
        exact hqle.trans (Nat.lt_pow_succ_log_self (by decide) _).le
      apply usegrid (maxTau h) _ hL hb hl
      intro t ht0 ht
      exact Finset.le_sup (f := fun t : ℕ => t.divisors.card) (Finset.mem_range.mpr (by omega : t<h+1))
end SolverB.Record

namespace SolverB.Record
def gridWitness (p q B d : ℕ) : Prop := ∀ v : Fin (2^(d+1)+1),
  2^d < v.val → ∃ t : Fin (p+1), ∃ j : Fin (d+2), 0 < t.val ∧
    t.val.divisors.card ≤ B ∧ v.val ≤ t.val*2^j.val ∧ p*(t.val*2^j.val) ≤ q*(v.val-1)
instance (p q B d : ℕ) : Decidable (gridWitness p q B d) :=
  inferInstanceAs (Decidable (∀ v : Fin (2^(d+1)+1), _ → ∃ t : Fin (p+1), ∃ j : Fin (d+2), _ ∧ _ ∧ _ ∧ _))

theorem finite_grid {A : Finset ℕ} {p q S B d : ℕ} (hp : 0 < p) (hpq : p < q)
    (hS : 0 < S) (hbase : 2^d ≤ S) (h2 : 2 ∈ A) (hB : 1 ≤ B)
    (hsmall : ∀ r : ℕ, r.Prime → r < p → r ∈ A) (hwit : gridWitness p q B d) :
    ∃ T : ℕ, S ≤ T ∧ p*T < q*S ∧ T.primeFactors ⊆ insert p A ∧
      T.divisors.card ≤ B*(Nat.log 2 S+2) := by
  let x := Nat.log 2 S
  let a := x-d
  let w := 2^a
  have hd : d ≤ x := Nat.le_log_of_pow_le (by decide) hbase
  have ex : d+a=x := by dsimp [a];omega
  have he : 2^d*w=2^x := by dsimp [w];rw [←pow_add,ex]
  have hL : 2^d*w ≤ S := he ▸ Nat.pow_log_le_self _ hS.ne'
  have hR : S < 2^(d+1)*w := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) S
    have eq : 2^(d+1)*w=2^(x+1) := by dsimp [w];rw [←pow_add];congr 1;omega
    exact eq.symm ▸ h
  have hw : 0 < w := pow_pos (by decide) _
  let ee : ∃ v : ℕ, S ≤ v*w := ⟨2^(d+1),hR.le⟩
  let v := Nat.find ee
  have hv : S ≤ v*w := Nat.find_spec ee
  have vmax : v ≤ 2^(d+1) := Nat.find_min' ee hR.le
  have vmin : 2^d ≤ v := Nat.le_of_mul_le_mul_right (hL.trans hv) hw
  by_cases edge : v=2^d
  · have eqS : S=2^x := by apply le_antisymm;simpa only [edge,he] using hv;exact Nat.pow_log_le_self _ hS.ne'
    refine ⟨2^x,eqS.le,?_,supported_twos x (Finset.mem_insert_of_mem h2),?_⟩
    · rw [←eqS];exact Nat.mul_lt_mul_of_pos_right hpq hS
    · rw [tau_pow2];change x+1 ≤ B*(x+2)
      calc x+1 ≤ x+2 := by omega
           _ = 1*(x+2) := by simp
           _ ≤ _ := Nat.mul_le_mul_right _ hB
  · obtain ⟨t,j,ht0,htB,htv,htq⟩ := hwit ⟨v,by omega⟩ (by change 2^d < v;omega)
    let T := t.val*2^(j.val+a)
    have eT : T=(t.val*2^j.val)*w := by dsimp [T,w];rw [pow_add,mul_assoc]
    have hTv : v*w ≤ T := eT.symm ▸ Nat.mul_le_mul_right w htv
    have vlast : (v-1)*w < S := by
      have h := Nat.find_min ee (m:=v-1) (by have hp' : 0 < 2^d := pow_pos (by decide) _;omega)
      omega
    have hb : p*T < q*S := by
      calc p*T = (p*(t.val*2^j.val))*w := by rw [eT];ring
           _ ≤ (q*(v-1))*w := Nat.mul_le_mul_right w htq
           _ = q*((v-1)*w) := by ring
           _ < q*S := Nat.mul_lt_mul_of_pos_left vlast (hp.trans hpq)
    refine ⟨T,hv.trans hTv,hb,?_,?_⟩
    · dsimp [T];rw [Nat.primeFactors_mul ht0.ne' (by positivity)]
      exact Finset.union_subset (supported_small ht0 (by omega) hsmall)
        (supported_twos _ (Finset.mem_insert_of_mem h2))
    · apply (divisor_product ht0 (pow_pos (by decide : 0 < 2) _)).trans
      rw [tau_pow2]
      apply Nat.mul_le_mul htB
      change j.val+a+1 ≤ x+2;omega

def smallB (p q : ℕ) := if 2*p ≤ q then 1 else
  if p=11 ∧ q=13 then 3 else if p=17 ∧ q=19 then 4 else 2

set_option maxRecDepth 12000 in
private theorem grid_table : ∀ p q : Fin 39, (p.val).Prime → (q.val).Prime →
    2 < p.val → p.val ≤ 19 → p.val < q.val → q.val < 2*p.val →
    gridWitness p.val q.val (smallB p.val q.val) (Nat.log 2 p.val + 1) := by decide

lemma small_grid_case {A : Finset ℕ} {p q S : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : 2<p)
    (hpq : p<q) (hp19 : p ≤ 19) (hS : 0<S) (h2p : 2*p ≤ S) (h2 : 2 ∈ A)
    (low : ∀ r : ℕ, r.Prime → r < p → r ∈ A) :
    ∃ T : ℕ, S ≤ T ∧ p*T < q*S ∧ T.primeFactors ⊆ insert p A ∧
      T.divisors.card ≤ smallB p q*(Nat.log 2 S+2) := by
  by_cases gap : 2*p ≤ q
  · simpa [smallB,gap] using power_grid hp.pos hS h2 gap
  · have w := grid_table ⟨p,by omega⟩ ⟨q,by omega⟩ hp hq hp3 hp19 hpq (show q < 2*p by omega)
    apply finite_grid hp.pos hpq hS (d:=Nat.log 2 p+1) ?_ h2 ?_ low w
    · rw [pow_succ]
      have hl := Nat.pow_log_le_self 2 hp.ne_zero
      omega
    · simp only [smallB,if_neg gap];split_ifs <;> decide
end SolverB.Record

namespace SolverB.Record
def exceptional (p q k : ℕ) : Prop :=
 (p=3 ∧ (k=2 ∧ (q=5 ∨ q=7) ∨ k=3 ∧ q=7)) ∨
 (p=5 ∧ k=3 ∧ (q=7 ∨ q=11 ∨ q=13 ∨ q=17 ∨ q=19 ∨ q=23)) ∨
 (p=7 ∧ k=4 ∧ (q=11 ∨ q=13)) ∨ (p=11 ∧ k=5 ∧ q=13)
instance (p q k : ℕ) : Decidable (exceptional p q k) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))
def worstBase (p q k : ℕ) := base (Nat.primesBelow p) * q^(k-(Nat.primesBelow p).card)
def Arithmetic (p q k : ℕ) : Prop :=
    (4*worstBase p q k)^(smallB p q) ≤ 2^(2^k) ∧ q^(smallB p q) ≤ 2^(2^(k-1))
instance (p q k : ℕ) : Decidable (Arithmetic p q k) := inferInstanceAs (Decidable (_ ∧ _))

private def Row (p q : ℕ) : Prop := ∀ k : Fin 9, 2 ≤ k.val → p.Prime → q.Prime →
  2 < p → p ≤ 19 → p < q → q < p^2 →
  (Nat.primesBelow p).card < k.val → k.val < (Nat.primesLE q).card →
  exceptional p q k.val ∨ Arithmetic p q k.val
private instance (p q : ℕ) : Decidable (Row p q) := inferInstanceAs (Decidable (∀ k : Fin 9, _ → _ → _ → _ → _ → _ → _ → _ → _ → _))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem range0 : ∀ p : Fin 20, ∀ r : Fin 32, Row p.val (0+r.val) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem range1 : ∀ p : Fin 20, ∀ r : Fin 32, Row p.val (32+r.val) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem range2 : ∀ p : Fin 20, ∀ r : Fin 32, Row p.val (64+r.val) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem range3 : ∀ p : Fin 20, ∀ r : Fin 32, Row p.val (96+r.val) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem range4 : ∀ p : Fin 20, ∀ r : Fin 32, Row p.val (128+r.val) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem range5 : ∀ p : Fin 20, ∀ r : Fin 32, Row p.val (160+r.val) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem range6 : ∀ p : Fin 20, ∀ r : Fin 32, Row p.val (192+r.val) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem range7 : ∀ p : Fin 20, ∀ r : Fin 32, Row p.val (224+r.val) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem range8 : ∀ p : Fin 20, ∀ r : Fin 32, Row p.val (256+r.val) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem range9 : ∀ p : Fin 20, ∀ r : Fin 32, Row p.val (288+r.val) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem range10 : ∀ p : Fin 20, ∀ r : Fin 32, Row p.val (320+r.val) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem range11 : ∀ p : Fin 20, ∀ r : Fin 32, Row p.val (352+r.val) := by decide
private theorem all_ranges (j : Fin 12) (p : Fin 20) (r : Fin 32) : Row p.val (32*j.val+r.val) := by
  fin_cases j
  · exact range0 p r
  · exact range1 p r
  · exact range2 p r
  · exact range3 p r
  · exact range4 p r
  · exact range5 p r
  · exact range6 p r
  · exact range7 p r
  · exact range8 p r
  · exact range9 p r
  · exact range10 p r
  · exact range11 p r
private theorem row {p q : ℕ} (hp : p ≤ 19) (hq : q < 362) : Row p q := by
  let r : Fin 32 := ⟨q%32,by omega⟩
  let j : Fin 12 := ⟨q/32,by omega⟩
  have he : q=32*j.val+r.val := by dsimp [j,r];omega
  rw [he];exact all_ranges j ⟨p,by omega⟩ r

lemma support_product {P : Finset ℕ} {p q : ℕ} (low : Nat.primesBelow p ⊆ P)
    (hi : ∀ r ∈ P, r ≤ q) : base P ≤ worstBase p q P.card := by
  have e := Finset.prod_sdiff low (f:=fun x : ℕ => x)
  unfold worstBase base
  rw [←e,mul_comm]
  apply Nat.mul_le_mul_left
  calc (P \ Nat.primesBelow p).prod (fun r => r) ≤ (P \ Nat.primesBelow p).prod (fun _ => q) :=
         Finset.prod_le_prod' (fun r hr => hi r (Finset.mem_sdiff.mp hr).1)
       _ = _ := by simp [Finset.card_sdiff_of_subset low]

theorem small_profiles {A : Finset ℕ} {p q S : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpA : p ∉ A) (hqA : q ∉ A) (hpq : p < q) (hnear : q < p^2)
    (h2 : 2 ∈ A) (low : ∀ r : ℕ, r.Prime → r < p → r ∈ A)
    (hi : ∀ r ∈ A, r < q) (hS : 0 < S) (eS : S.primeFactors=insert q A) (hk : A.card < 8) :
    exceptional p q S.primeFactors.card ∨
      ∃ T : ℕ, S ≤ T ∧ p*T < q*S ∧ T.primeFactors ⊆ insert p A ∧ T.divisors.card ≤ S.divisors.card := by
  have ecard : S.primeFactors.card=A.card+1 := by rw [eS,Finset.card_insert_of_notMem hqA]
  have hp19 : p ≤ 19 := by
    by_contra! h
    have sub : Nat.primesLE 19 ⊆ A := fun r hr => low r (Nat.mem_primesLE.mp hr).2 ((Nat.mem_primesLE.mp hr).1.trans_lt h)
    have hc := Finset.card_le_card sub
    have ee : (Nat.primesLE 19).card=8 := by decide
    omega
  have hp3 : 2<p := by
    have := hp.two_le
    by_contra! h;have e : p=2 := by omega
    exact hpA (e ▸ h2)
  have hq19 : q<362 := by nlinarith [Nat.pow_le_pow_left hp19 2]
  have hmax : ∀ r ∈ S.primeFactors, r ≤ q := by
    intro r hr;rw [eS] at hr;rcases Finset.mem_insert.mp hr with rfl|h;exact le_rfl;exact (hi r h).le
  have hlo : Nat.primesBelow p ⊆ A := fun r hr => low r (Nat.mem_primesBelow.mp hr).2 (Nat.mem_primesBelow.mp hr).1
  have hsub : A ⊆ S.primeFactors := eS ▸ Finset.subset_insert q A
  have hsup : S.primeFactors ⊆ (Nat.primesLE q).erase p := by
    intro r hr
    apply Finset.mem_erase.mpr
    refine ⟨?_,Nat.mem_primesLE.mpr ⟨hmax r hr,Nat.prime_of_mem_primeFactors hr⟩⟩
    rintro rfl;rw [eS] at hr
    exact (Finset.mem_insert.mp hr).elim hpq.ne hpA
  have hecard := Finset.card_erase_of_mem (Nat.mem_primesLE.mpr ⟨hpq.le,hp⟩)
  have h2p : 2*p ≤ S := by
    have d2 : 2 ∣ S := Nat.dvd_of_mem_primeFactors (hsub h2)
    have dq : q ∣ S := Nat.dvd_of_mem_primeFactors (by rw [eS];simp)
    have dc : Nat.Coprime 2 q := Nat.coprime_primes Nat.prime_two hq |>.mpr (by omega)
    exact (Nat.mul_le_mul_left 2 hpq.le).trans (Nat.le_of_dvd hS (dc.mul_dvd_of_dvd_of_dvd d2 dq))
  have hx : 0<A.card := Finset.card_pos.mpr ⟨2,h2⟩
  obtain h|h := row hp19 hq19 ⟨S.primeFactors.card,by omega⟩ (by change 2 ≤ S.primeFactors.card;omega) hp hq hp3 hp19 hpq hnear
      (by change _ < S.primeFactors.card; have := Finset.card_le_card hlo;omega)
      (by change S.primeFactors.card < _;have := Finset.card_le_card hsup;omega)
  · exact Or.inl h
  · right
    obtain ⟨T,ht1,ht2,ht3,ht4⟩ := small_grid_case hp hq hp3 hpq hp19 hS h2p h2 low
    refine ⟨T,ht1,ht2,ht3,ht4.trans ?_⟩
    apply dyadic_divisor_bound hS hmax (by omega) ?_ h.2
    apply le_trans _ h.1
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 (support_product (hlo.trans hsub) hmax)) _
end SolverB.Record

namespace SolverB.Record
def exactCount (p q S : ℕ) := (Finset.range (Nat.log 2 S+1)).sum (fun i =>
  Nat.log p (S/2^i)-Nat.log q (S/2^i))
def binTerm (p q t : ℕ) := Nat.log p (2^t) - Nat.log q (2^(t+1))
def binCount (p q x : ℕ) := (Finset.range (x+1)).sum (binTerm p q)

lemma exact_surplus {p q S : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : 2 < p) (hS : 0 < S) :
    exactCount p q S ≤ (extra p q S).card := by
  let x := Nat.log 2 S
  let J (i : ℕ) := Finset.Ioc (Nat.log q (S/2^i)) (Nat.log p (S/2^i))
  let D := (Finset.range (x+1)).sigma J
  let f (t : Σ _ : ℕ, ℕ) := p^t.2*2^t.1
  have hn (i : ℕ) : ¬ p ∣ 2^i := by
    intro h
    have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
    omega
  have he (i j : ℕ) : (p^j*2^i).factorization p=j := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by positivity),hp.factorization_pow]
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd (hn i),add_zero]
  have hin : Set.MapsTo f (D : Set (Σ _ : ℕ, ℕ)) ↑(extra p q S) := by
    rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := Finset.mem_sigma.mp h
    obtain ⟨hjL,hjR⟩ := Finset.mem_Ioc.mp hj
    have hix : i ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hw : 0 < 2^i := pow_pos (by decide) _
    have hwS : 2^i ≤ S := (Nat.pow_le_pow_right (by decide) hix).trans (Nat.pow_log_le_self _ hS.ne')
    have hV : 0 < S/2^i := Nat.div_pos hwS hw
    have hyS : p^j*2^i ≤ S := (Nat.le_div_iff_mul_le hw).mp (Nat.pow_le_of_le_log hV.ne' hjR)
    have hqS : S < q^j*2^i := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_pow_of_log_lt hq.one_lt hjL)
    apply Finset.mem_filter.mpr
    constructor
    · apply mem_smooth.mpr
      refine ⟨Nat.mul_pos (pow_pos hp.pos _) hw,hyS,?_⟩
      rw [show f ⟨i,j⟩=p^j*2^i from rfl,Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hw.ne']
      apply Finset.union_subset
      · intro r hr
        have e := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hr) hp).mp
          ((Nat.prime_of_mem_primeFactors hr).dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hr))
        simp [e]
      · exact supported_twos _ (by simp)
    · change S < q^((p^j*2^i).factorization p)*ordCompl[p] (p^j*2^i)
      rwa [Nat.ordCompl_pow_mul_of_not_dvd j hp (hn i),he i j]
  have inj : Set.InjOn f (D : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨i,j⟩ _ ⟨a,b⟩ _ h
    change p^j*2^i=p^b*2^a at h
    have eh := congrArg (fun z : ℕ => z.factorization p) h
    simp only [he] at eh
    subst b
    have ie := Nat.pow_right_injective (by decide : 1 < 2) (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h)
    subst a;rfl
  have h := Finset.card_le_card_of_injOn f hin inj
  simpa [D,J,exactCount,x,Finset.card_sigma,Nat.card_Ioc] using h

lemma bin_le_exact {p q S : ℕ} (hS : 0 < S) : binCount p q (Nat.log 2 S) ≤ exactCount p q S := by
  let x := Nat.log 2 S
  change (Finset.range (x+1)).sum (binTerm p q) ≤ _
  rw [←Finset.sum_range_reflect (binTerm p q) (x+1)]
  apply Finset.sum_le_sum
  intro i hi
  have hix : i ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have e : x+1-1-i=x-i := by omega
  have e' : x+1-1-i+i=x := by omega
  have dlo : 2^(x-i) ≤ S/2^i := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [←pow_add,show x-i+i=x by omega]
    exact Nat.pow_log_le_self _ hS.ne'
  have dhi : S/2^i ≤ 2^(x-i+1) := by
    apply Nat.le_of_lt
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [←pow_add,show x-i+1+i=x+1 by omega]
    exact Nat.lt_pow_succ_log_self (by decide) _
  dsimp [binTerm]
  have h1:=Nat.log_mono_right (b:=p) dlo
  have h2:=Nat.log_mono_right (b:=q) dhi
  omega
end SolverB.Record

namespace SolverB.Record
def needed (R q x : ℕ) := Nat.clog q ((2^x+(R-1))/R)
def covered (p q k B R x : ℕ) := B*(x+2) ≤ 2^k+2^(k-1)*needed R q x+binCount p q x
instance (p q k B R x : ℕ) : Decidable (covered p q k B R x) := inferInstanceAs (Decidable (_ ≤ _))

lemma needed_le {R q x z : ℕ} (hR : 0 < R) (hq : 1 < q) (h : 2^x ≤ R*q^z) :
    needed R q x ≤ z := by
  apply (Nat.clog_le_iff_le_pow hq).mpr
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hR).mpr
  rw [Nat.succ_mul,mul_comm (q^z)]
  omega

lemma term_shift {p q L a : ℕ} (hp : 1 < p) (hq : 1 < q) (hL : p^a ≤ 2^L) (hR : 2^L ≤ q^a) (t : ℕ) :
    binTerm p q t ≤ binTerm p q (t+L) := by
  have h1 : Nat.log p (2^t)+a ≤ Nat.log p (2^(t+L)) := by
    apply Nat.le_log_of_pow_le hp
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.pow_log_le_self p (by positivity)) hL
  have h2 : Nat.log q (2^(t+L+1)) ≤ Nat.log q (2^(t+1))+a := by
    apply Nat.lt_succ_iff.mp
    apply Nat.log_lt_of_lt_pow (by positivity)
    calc 2^(t+L+1) = 2^(t+1)*2^L := by rw [←pow_add];congr 1;omega
         _ < q^(Nat.log q (2^(t+1))+1)*q^a :=
           Nat.mul_lt_mul_of_lt_of_le (Nat.lt_pow_succ_log_self hq _) hR (by positivity)
         _ = q^(Nat.log q (2^(t+1))+a+1) := by rw [←pow_add];congr 1;omega
  unfold binTerm;omega

lemma bin_succ (p q x : ℕ) : binCount p q (x+1) = binCount p q x + binTerm p q (x+1) := by
  unfold binCount
  exact Finset.sum_range_succ _ _
lemma bin_mono (p q : ℕ) : Monotone (binCount p q) := monotone_nat_of_le_succ (fun x => by rw [bin_succ];omega)

lemma block_floor {p q L X w : ℕ} (h : ∀ t : ℕ, binTerm p q t ≤ binTerm p q (t+L))
    (hb : binCount p q X+w ≤ binCount p q (X+L)) {x : ℕ} (hx : X ≤ x) :
    binCount p q x+w ≤ binCount p q (x+L) := by
  induction x, hx using Nat.le_induction with
  | base => exact hb
  | succ x hx ih =>
    rw [show x+1+L=x+L+1 by omega,bin_succ,bin_succ]
    have ht := h (x+1)
    rw [show x+1+L=x+L+1 by omega] at ht
    omega

structure Tail (p q k B R X L d a : ℕ) : Prop where
  step_pos : 0 < L
  started : R ≤ 2^X
  growth : q^d ≤ 2^L
  gain : B*L ≤ 2^(k-1)*d ∨
    p^a ≤ 2^L ∧ 2^L ≤ q^a ∧
    binCount p q X+(B*L-2^(k-1)*d) ≤ binCount p q (X+L)
  first : ∀ r : Fin L, covered p q k B R (X+r.val)

theorem tail_budget {p q k B R X L d a : ℕ} (hp : 1 < p) (hq : 1 < q) (hR : 0 < R)
    (h : Tail p q k B R X L d a) :
    ∀ x : ℕ, X ≤ x → ∀ z : ℕ, 2^x ≤ R*q^z →
    B*(x+2) ≤ 2^k+2^(k-1)*z+binCount p q x := by
  intro x;induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx z hz
    by_cases H : x < X+L
    · have hh := h.first ⟨x-X,by omega⟩
      change B*(X+(x-X)+2) ≤ 2^k+2^(k-1)*needed R q (X+(x-X))+binCount p q (X+(x-X)) at hh
      rw [show X+(x-X)=x by omega] at hh
      have hle := Nat.mul_le_mul_left (2^(k-1)) (needed_le hR hq hz)
      omega
    · let y:=x-L
      have hXy : X ≤ y := by dsimp [y]; omega
      have hyx : y < x := by dsimp [y];have := h.step_pos;omega
      have he : y+L=x := by dsimp [y];omega
      have hRy : R ≤ 2^y := h.started.trans (Nat.pow_le_pow_right (by decide) hXy)
      have hPow : 2^y*q^d ≤ R*q^z := by
        calc 2^y*q^d ≤ 2^y*2^L := Nat.mul_le_mul_left _ h.growth
             _ = 2^x := by rw [←pow_add,he]
             _ ≤ _ := hz
      have hdz : d ≤ z := (Nat.pow_le_pow_iff_right hq).mp (Nat.le_of_mul_le_mul_left
        ((Nat.mul_le_mul_right (q^d) hRy).trans hPow) hR)
      have hnext : 2^y ≤ R*q^(z-d) := by
        apply Nat.le_of_mul_le_mul_right ?_ (pow_pos (show 0 < q by omega) d)
        calc 2^y*q^d ≤ R*q^z := hPow
             _ = (R*q^(z-d))*q^d := by rw [mul_assoc,←pow_add,show z-d+d=z by omega]
      have hb := ih y hyx hXy (z-d) hnext
      have hg : binCount p q y+(B*L-2^(k-1)*d) ≤ binCount p q x := by
        rcases h.gain with hsmall|⟨h1,h2,h3⟩
        · rw [Nat.sub_eq_zero_of_le hsmall,add_zero];exact bin_mono p q hyx.le
        · exact he ▸ block_floor (term_shift hp hq h1 h2) h3 hXy
      have e1 : B*(x+2)=B*(y+2)+B*L := by rw [←he];ring
      have e2 : 2^(k-1)*z=2^(k-1)*(z-d)+2^(k-1)*d := by rw [←mul_add,show z-d+d=z by omega]
      omega
end SolverB.Record

namespace SolverB.Record
def smallWin (p q S D : ℕ) : Prop := ∃ t : Fin (p+1), 0 < t.val ∧
  let j := Nat.clog 2 ((S+t.val-1)/t.val)
  S ≤ t.val*2^j ∧ p*(t.val*2^j)<q*S ∧ t.val.divisors.card*(j+1) ≤ D+exactCount p q S
instance (p q S D : ℕ) : Decidable (smallWin p q S D) := inferInstanceAs (Decidable (∃ t : Fin (p+1), _ ∧ _))

def Enough (p q S : ℕ) := smallB p q*(Nat.log 2 S+2) ≤ S.divisors.card+exactCount p q S
def Closed (p q S : ℕ) : Prop := Enough p q S ∨ smallWin p q S S.divisors.card

lemma factor_extra {S : ℕ} (hS : 0<S) :
    S=base S.primeFactors*S.primeFactors.prod (fun r => r^(S.factorization r-1)) := by
  calc S=S.primeFactors.prod (fun r => r^(S.factorization r)) := (Nat.prod_factorization_pow_eq_self hS.ne').symm
       _ = S.primeFactors.prod (fun r => r*r^(S.factorization r-1)) := by
         apply Finset.prod_congr rfl
         intro r hr
         have hn : S.factorization r≠0 := Finsupp.mem_support_iff.mp (show r ∈ S.factorization.support by exact hr)
         conv_lhs => rw [show S.factorization r=(S.factorization r-1)+1 by omega,pow_succ,mul_comm]
       _ = _ := by rw [Finset.prod_mul_distrib];rfl

lemma exponent_limit {S r R X N : ℕ} (hS : 0<S) (hr : r ∈ S.primeFactors) (hR : base S.primeFactors=R)
    (hX : S<2^X) (hN : 2^X ≤ R*r^N) : S.factorization r-1 < N := by
  by_contra! hz
  have he : r^(S.factorization r-1) ≤ S.primeFactors.prod (fun t => t^(S.factorization t-1)) := by
    exact Finset.single_le_prod' (fun t ht => Nat.one_le_pow (S.factorization t-1) t (Nat.prime_of_mem_primeFactors ht).pos) hr
  have hw := Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hr).pos hz
  have hle := Nat.mul_le_mul_left R (hw.trans he)
  rw [←hR,←factor_extra hS,hR] at hle
  omega

lemma tail_enough {p q S B R k X L d a : ℕ} (hp : 1<p) (hq : 1<q) (hS : 0<S)
    (hmax : ∀ r ∈ S.primeFactors, r ≤ q) (hR : base S.primeFactors=R)
    (hk : S.primeFactors.card=k) (hk0 : 0<k) (hB : smallB p q=B)
    (ht : Tail p q k B R X L d a) (hX : X ≤ Nat.log 2 S) : Enough p q S := by
  let z := S.primeFactors.sum (fun r => S.factorization r-1)
  obtain ⟨hs,hd⟩ := size_bounds hS hmax
  change S ≤ base S.primeFactors*q^z at hs
  change 2^S.primeFactors.card*(2+z) ≤ 2*S.divisors.card at hd
  rw [hR] at hs;rw [hk] at hd
  have hRp : 0 < R := hR ▸ base_pos (fun r hr => Nat.prime_of_mem_primeFactors hr)
  have hb := tail_budget hp hq hRp ht _ hX z ((Nat.pow_log_le_self _ hS.ne').trans hs)
  have he : 2^k=2*2^(k-1) := by nth_rw 1 [show k=k-1+1 by omega];rw [pow_succ,mul_comm]
  have hlo : 2^k+2^(k-1)*z ≤ S.divisors.card := by nlinarith [congrArg (fun v : ℕ => v*z) he]
  have hh := bin_le_exact (p:=p) (q:=q) hS
  unfold Enough;rw [hB];omega

lemma from_closed {A : Finset ℕ} {p q S : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 2<p) (hpq : p<q) (hp19 : p≤19) (hS : 0<S) (h2p : 2*p ≤ S) (h2 : 2∈A)
    (low : ∀ r : ℕ, r.Prime → r < p → r ∈ A) (cl : Closed p q S) :
    ∃ T : ℕ, S ≤ T ∧ p*T < q*S ∧ T.primeFactors ⊆ insert p A ∧
       T.divisors.card ≤ S.divisors.card+(extra p q S).card := by
  have hs := exact_surplus hp hq hp3 hS
  rcases cl with hg|hw
  · obtain ⟨T,h1,h2',h3,h4⟩ := small_grid_case hp hq hp3 hpq hp19 hS h2p h2 low
    unfold Enough at hg
    exact ⟨T,h1,h2',h3,by omega⟩
  · obtain ⟨t,ht0,h1,h2',h3⟩ := hw
    let j := Nat.clog 2 ((S+t.val-1)/t.val)
    refine ⟨t.val*2^j,h1,h2',?_,?_⟩
    · rw [Nat.primeFactors_mul ht0.ne' (by positivity)]
      exact Finset.union_subset (supported_small ht0 (by omega) low) (supported_twos j (Finset.mem_insert_of_mem h2))
    · have hd := divisor_product ht0 (pow_pos (by decide : 0 < 2) j)
      rw [tau_pow2] at hd
      change _*(j+1) ≤ _ at h3
      omega
end SolverB.Record

namespace SolverB.Record
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem tail_0 : Tail 3 5 2 2 10 16 2 0 1 := by constructor <;> decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem small_0 : ∀ u0 : Fin 13, ∀ u1 : Fin 6, 10*(2^u0.val*5^u1.val) < 2^16 → smallWin 3 5 (10*(2^u0.val*5^u1.val)) ((u0.val+2)*(u1.val+2)) := by decide
theorem closed_0 {S : ℕ} (hS : 0 < S) (hP : S.primeFactors={2,5}) : Closed 3 5 S := by
  have hR : base S.primeFactors=10 := by norm_num [base,hP]
  have hc : S.primeFactors.card=2 := by norm_num [hP]
  have hmax : ∀ r ∈ S.primeFactors, r ≤ 5 := by intro r hr;simp [hP] at hr;omega
  by_cases large : 16 ≤ Nat.log 2 S
  · exact Or.inl (tail_enough (by decide) (by decide) hS hmax hR hc (by decide) (by decide) tail_0 large)
  · have hX : S < 2^16 := Nat.lt_pow_of_log_lt (by decide) (by omega)
    have mem0 : 2 ∈ S.primeFactors := by simp [hP]
    let u0 : Fin 13 := ⟨S.factorization 2-1,exponent_limit hS mem0 hR hX (by decide)⟩
    have exponent0 : S.factorization 2 = u0.val+1 := by
      have hn : S.factorization 2 ≠ 0 := Finsupp.mem_support_iff.mp (show 2 ∈ S.factorization.support from mem0)
      dsimp [u0];omega
    have mem1 : 5 ∈ S.primeFactors := by simp [hP]
    let u1 : Fin 6 := ⟨S.factorization 5-1,exponent_limit hS mem1 hR hX (by decide)⟩
    have exponent1 : S.factorization 5 = u1.val+1 := by
      have hn : S.factorization 5 ≠ 0 := Finsupp.mem_support_iff.mp (show 5 ∈ S.factorization.support from mem1)
      dsimp [u1];omega
    have eqS : S = 10*(2^u0.val*5^u1.val) := by
      calc S = base S.primeFactors * S.primeFactors.prod (fun r => r^(S.factorization r-1)) := factor_extra hS
           _ = _ := by rw [hR,hP];dsimp only [u0,u1];norm_num <;> ring
    have eqD : S.divisors.card = (u0.val+2)*(u1.val+2) := by
      rw [Nat.card_divisors hS.ne',hP]
      norm_num [exponent0,exponent1] <;> ring
    exact Or.inr (by simpa only [←eqS,←eqD] using small_0 u0 u1 (by rwa [←eqS]))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem tail_1 : Tail 3 7 2 1 14 4 2 0 1 := by constructor <;> decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem small_1 : ∀ u0 : Fin 1, ∀ u1 : Fin 1, 14*(2^u0.val*7^u1.val) < 2^4 → smallWin 3 7 (14*(2^u0.val*7^u1.val)) ((u0.val+2)*(u1.val+2)) := by decide
theorem closed_1 {S : ℕ} (hS : 0 < S) (hP : S.primeFactors={2,7}) : Closed 3 7 S := by
  have hR : base S.primeFactors=14 := by norm_num [base,hP]
  have hc : S.primeFactors.card=2 := by norm_num [hP]
  have hmax : ∀ r ∈ S.primeFactors, r ≤ 7 := by intro r hr;simp [hP] at hr;omega
  by_cases large : 4 ≤ Nat.log 2 S
  · exact Or.inl (tail_enough (by decide) (by decide) hS hmax hR hc (by decide) (by decide) tail_1 large)
  · have hX : S < 2^4 := Nat.lt_pow_of_log_lt (by decide) (by omega)
    have mem0 : 2 ∈ S.primeFactors := by simp [hP]
    let u0 : Fin 1 := ⟨S.factorization 2-1,exponent_limit hS mem0 hR hX (by decide)⟩
    have exponent0 : S.factorization 2 = u0.val+1 := by
      have hn : S.factorization 2 ≠ 0 := Finsupp.mem_support_iff.mp (show 2 ∈ S.factorization.support from mem0)
      dsimp [u0];omega
    have mem1 : 7 ∈ S.primeFactors := by simp [hP]
    let u1 : Fin 1 := ⟨S.factorization 7-1,exponent_limit hS mem1 hR hX (by decide)⟩
    have exponent1 : S.factorization 7 = u1.val+1 := by
      have hn : S.factorization 7 ≠ 0 := Finsupp.mem_support_iff.mp (show 7 ∈ S.factorization.support from mem1)
      dsimp [u1];omega
    have eqS : S = 14*(2^u0.val*7^u1.val) := by
      calc S = base S.primeFactors * S.primeFactors.prod (fun r => r^(S.factorization r-1)) := factor_extra hS
           _ = _ := by rw [hR,hP];dsimp only [u0,u1];norm_num <;> ring
    have eqD : S.divisors.card = (u0.val+2)*(u1.val+2) := by
      rw [Nat.card_divisors hS.ne',hP]
      norm_num [exponent0,exponent1] <;> ring
    exact Or.inr (by simpa only [←eqS,←eqD] using small_1 u0 u1 (by rwa [←eqS]))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem tail_2 : Tail 3 7 3 1 70 7 2 0 1 := by constructor <;> decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem small_2 : ∀ u0 : Fin 1, ∀ u1 : Fin 1, ∀ u2 : Fin 1, 70*(2^u0.val*5^u1.val*7^u2.val) < 2^7 → smallWin 3 7 (70*(2^u0.val*5^u1.val*7^u2.val)) ((u0.val+2)*(u1.val+2)*(u2.val+2)) := by decide
theorem closed_2 {S : ℕ} (hS : 0 < S) (hP : S.primeFactors={2,5,7}) : Closed 3 7 S := by
  have hR : base S.primeFactors=70 := by norm_num [base,hP]
  have hc : S.primeFactors.card=3 := by norm_num [hP]
  have hmax : ∀ r ∈ S.primeFactors, r ≤ 7 := by intro r hr;simp [hP] at hr;omega
  by_cases large : 7 ≤ Nat.log 2 S
  · exact Or.inl (tail_enough (by decide) (by decide) hS hmax hR hc (by decide) (by decide) tail_2 large)
  · have hX : S < 2^7 := Nat.lt_pow_of_log_lt (by decide) (by omega)
    have mem0 : 2 ∈ S.primeFactors := by simp [hP]
    let u0 : Fin 1 := ⟨S.factorization 2-1,exponent_limit hS mem0 hR hX (by decide)⟩
    have exponent0 : S.factorization 2 = u0.val+1 := by
      have hn : S.factorization 2 ≠ 0 := Finsupp.mem_support_iff.mp (show 2 ∈ S.factorization.support from mem0)
      dsimp [u0];omega
    have mem1 : 5 ∈ S.primeFactors := by simp [hP]
    let u1 : Fin 1 := ⟨S.factorization 5-1,exponent_limit hS mem1 hR hX (by decide)⟩
    have exponent1 : S.factorization 5 = u1.val+1 := by
      have hn : S.factorization 5 ≠ 0 := Finsupp.mem_support_iff.mp (show 5 ∈ S.factorization.support from mem1)
      dsimp [u1];omega
    have mem2 : 7 ∈ S.primeFactors := by simp [hP]
    let u2 : Fin 1 := ⟨S.factorization 7-1,exponent_limit hS mem2 hR hX (by decide)⟩
    have exponent2 : S.factorization 7 = u2.val+1 := by
      have hn : S.factorization 7 ≠ 0 := Finsupp.mem_support_iff.mp (show 7 ∈ S.factorization.support from mem2)
      dsimp [u2];omega
    have eqS : S = 70*(2^u0.val*5^u1.val*7^u2.val) := by
      calc S = base S.primeFactors * S.primeFactors.prod (fun r => r^(S.factorization r-1)) := factor_extra hS
           _ = _ := by rw [hR,hP];dsimp only [u0,u1,u2];norm_num <;> ring
    have eqD : S.divisors.card = (u0.val+2)*(u1.val+2)*(u2.val+2) := by
      rw [Nat.card_divisors hS.ne',hP]
      norm_num [exponent0,exponent1,exponent2] <;> ring
    exact Or.inr (by simpa only [←eqS,←eqD] using small_2 u0 u1 u2 (by rwa [←eqS]))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem tail_3 : Tail 5 7 3 2 42 26 5 1 2 := by constructor <;> decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem block_3_0 : ∀ u1 : Fin 14, ∀ u2 : Fin 8, 42*(2^0*3^u1.val*7^u2.val) < 2^26 → smallWin 5 7 (42*(2^0*3^u1.val*7^u2.val)) ((0+2)*(u1.val+2)*(u2.val+2)) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem block_3_1 : ∀ u1 : Fin 14, ∀ u2 : Fin 8, 42*(2^1*3^u1.val*7^u2.val) < 2^26 → smallWin 5 7 (42*(2^1*3^u1.val*7^u2.val)) ((1+2)*(u1.val+2)*(u2.val+2)) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem block_3_2 : ∀ u1 : Fin 14, ∀ u2 : Fin 8, 42*(2^2*3^u1.val*7^u2.val) < 2^26 → smallWin 5 7 (42*(2^2*3^u1.val*7^u2.val)) ((2+2)*(u1.val+2)*(u2.val+2)) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem block_3_3 : ∀ u1 : Fin 14, ∀ u2 : Fin 8, 42*(2^3*3^u1.val*7^u2.val) < 2^26 → smallWin 5 7 (42*(2^3*3^u1.val*7^u2.val)) ((3+2)*(u1.val+2)*(u2.val+2)) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem block_3_4 : ∀ u1 : Fin 14, ∀ u2 : Fin 8, 42*(2^4*3^u1.val*7^u2.val) < 2^26 → smallWin 5 7 (42*(2^4*3^u1.val*7^u2.val)) ((4+2)*(u1.val+2)*(u2.val+2)) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem block_3_5 : ∀ u1 : Fin 14, ∀ u2 : Fin 8, 42*(2^5*3^u1.val*7^u2.val) < 2^26 → smallWin 5 7 (42*(2^5*3^u1.val*7^u2.val)) ((5+2)*(u1.val+2)*(u2.val+2)) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem block_3_6 : ∀ u1 : Fin 14, ∀ u2 : Fin 8, 42*(2^6*3^u1.val*7^u2.val) < 2^26 → smallWin 5 7 (42*(2^6*3^u1.val*7^u2.val)) ((6+2)*(u1.val+2)*(u2.val+2)) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem block_3_7 : ∀ u1 : Fin 14, ∀ u2 : Fin 8, 42*(2^7*3^u1.val*7^u2.val) < 2^26 → smallWin 5 7 (42*(2^7*3^u1.val*7^u2.val)) ((7+2)*(u1.val+2)*(u2.val+2)) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem block_3_8 : ∀ u1 : Fin 14, ∀ u2 : Fin 8, 42*(2^8*3^u1.val*7^u2.val) < 2^26 → smallWin 5 7 (42*(2^8*3^u1.val*7^u2.val)) ((8+2)*(u1.val+2)*(u2.val+2)) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem block_3_9 : ∀ u1 : Fin 14, ∀ u2 : Fin 8, 42*(2^9*3^u1.val*7^u2.val) < 2^26 → smallWin 5 7 (42*(2^9*3^u1.val*7^u2.val)) ((9+2)*(u1.val+2)*(u2.val+2)) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem block_3_10 : ∀ u1 : Fin 14, ∀ u2 : Fin 8, 42*(2^10*3^u1.val*7^u2.val) < 2^26 → smallWin 5 7 (42*(2^10*3^u1.val*7^u2.val)) ((10+2)*(u1.val+2)*(u2.val+2)) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem block_3_11 : ∀ u1 : Fin 14, ∀ u2 : Fin 8, 42*(2^11*3^u1.val*7^u2.val) < 2^26 → smallWin 5 7 (42*(2^11*3^u1.val*7^u2.val)) ((11+2)*(u1.val+2)*(u2.val+2)) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem block_3_12 : ∀ u1 : Fin 14, ∀ u2 : Fin 8, 42*(2^12*3^u1.val*7^u2.val) < 2^26 → smallWin 5 7 (42*(2^12*3^u1.val*7^u2.val)) ((12+2)*(u1.val+2)*(u2.val+2)) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem block_3_13 : ∀ u1 : Fin 14, ∀ u2 : Fin 8, 42*(2^13*3^u1.val*7^u2.val) < 2^26 → smallWin 5 7 (42*(2^13*3^u1.val*7^u2.val)) ((13+2)*(u1.val+2)*(u2.val+2)) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem block_3_14 : ∀ u1 : Fin 14, ∀ u2 : Fin 8, 42*(2^14*3^u1.val*7^u2.val) < 2^26 → smallWin 5 7 (42*(2^14*3^u1.val*7^u2.val)) ((14+2)*(u1.val+2)*(u2.val+2)) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem block_3_15 : ∀ u1 : Fin 14, ∀ u2 : Fin 8, 42*(2^15*3^u1.val*7^u2.val) < 2^26 → smallWin 5 7 (42*(2^15*3^u1.val*7^u2.val)) ((15+2)*(u1.val+2)*(u2.val+2)) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem block_3_16 : ∀ u1 : Fin 14, ∀ u2 : Fin 8, 42*(2^16*3^u1.val*7^u2.val) < 2^26 → smallWin 5 7 (42*(2^16*3^u1.val*7^u2.val)) ((16+2)*(u1.val+2)*(u2.val+2)) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem block_3_17 : ∀ u1 : Fin 14, ∀ u2 : Fin 8, 42*(2^17*3^u1.val*7^u2.val) < 2^26 → smallWin 5 7 (42*(2^17*3^u1.val*7^u2.val)) ((17+2)*(u1.val+2)*(u2.val+2)) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem block_3_18 : ∀ u1 : Fin 14, ∀ u2 : Fin 8, 42*(2^18*3^u1.val*7^u2.val) < 2^26 → smallWin 5 7 (42*(2^18*3^u1.val*7^u2.val)) ((18+2)*(u1.val+2)*(u2.val+2)) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem block_3_19 : ∀ u1 : Fin 14, ∀ u2 : Fin 8, 42*(2^19*3^u1.val*7^u2.val) < 2^26 → smallWin 5 7 (42*(2^19*3^u1.val*7^u2.val)) ((19+2)*(u1.val+2)*(u2.val+2)) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem block_3_20 : ∀ u1 : Fin 14, ∀ u2 : Fin 8, 42*(2^20*3^u1.val*7^u2.val) < 2^26 → smallWin 5 7 (42*(2^20*3^u1.val*7^u2.val)) ((20+2)*(u1.val+2)*(u2.val+2)) := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem small_3 : ∀ u0 : Fin 21, ∀ u1 : Fin 14, ∀ u2 : Fin 8, 42*(2^u0.val*3^u1.val*7^u2.val) < 2^26 → smallWin 5 7 (42*(2^u0.val*3^u1.val*7^u2.val)) ((u0.val+2)*(u1.val+2)*(u2.val+2)) := by
  intro u0
  fin_cases u0
  · exact block_3_0
  · exact block_3_1
  · exact block_3_2
  · exact block_3_3
  · exact block_3_4
  · exact block_3_5
  · exact block_3_6
  · exact block_3_7
  · exact block_3_8
  · exact block_3_9
  · exact block_3_10
  · exact block_3_11
  · exact block_3_12
  · exact block_3_13
  · exact block_3_14
  · exact block_3_15
  · exact block_3_16
  · exact block_3_17
  · exact block_3_18
  · exact block_3_19
  · exact block_3_20
theorem closed_3 {S : ℕ} (hS : 0 < S) (hP : S.primeFactors={2,3,7}) : Closed 5 7 S := by
  have hR : base S.primeFactors=42 := by norm_num [base,hP]
  have hc : S.primeFactors.card=3 := by norm_num [hP]
  have hmax : ∀ r ∈ S.primeFactors, r ≤ 7 := by intro r hr;simp [hP] at hr;omega
  by_cases large : 26 ≤ Nat.log 2 S
  · exact Or.inl (tail_enough (by decide) (by decide) hS hmax hR hc (by decide) (by decide) tail_3 large)
  · have hX : S < 2^26 := Nat.lt_pow_of_log_lt (by decide) (by omega)
    have mem0 : 2 ∈ S.primeFactors := by simp [hP]
    let u0 : Fin 21 := ⟨S.factorization 2-1,exponent_limit hS mem0 hR hX (by decide)⟩
    have exponent0 : S.factorization 2 = u0.val+1 := by
      have hn : S.factorization 2 ≠ 0 := Finsupp.mem_support_iff.mp (show 2 ∈ S.factorization.support from mem0)
      dsimp [u0];omega
    have mem1 : 3 ∈ S.primeFactors := by simp [hP]
    let u1 : Fin 14 := ⟨S.factorization 3-1,exponent_limit hS mem1 hR hX (by decide)⟩
    have exponent1 : S.factorization 3 = u1.val+1 := by
      have hn : S.factorization 3 ≠ 0 := Finsupp.mem_support_iff.mp (show 3 ∈ S.factorization.support from mem1)
      dsimp [u1];omega
    have mem2 : 7 ∈ S.primeFactors := by simp [hP]
    let u2 : Fin 8 := ⟨S.factorization 7-1,exponent_limit hS mem2 hR hX (by decide)⟩
    have exponent2 : S.factorization 7 = u2.val+1 := by
      have hn : S.factorization 7 ≠ 0 := Finsupp.mem_support_iff.mp (show 7 ∈ S.factorization.support from mem2)
      dsimp [u2];omega
    have eqS : S = 42*(2^u0.val*3^u1.val*7^u2.val) := by
      calc S = base S.primeFactors * S.primeFactors.prod (fun r => r^(S.factorization r-1)) := factor_extra hS
           _ = _ := by rw [hR,hP];dsimp only [u0,u1,u2];norm_num <;> ring
    have eqD : S.divisors.card = (u0.val+2)*(u1.val+2)*(u2.val+2) := by
      rw [Nat.card_divisors hS.ne',hP]
      norm_num [exponent0,exponent1,exponent2] <;> ring
    exact Or.inr (by simpa only [←eqS,←eqD] using small_3 u0 u1 u2 (by rwa [←eqS]))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem tail_4 : Tail 5 11 3 1 66 7 3 0 1 := by constructor <;> decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem small_4 : ∀ u0 : Fin 1, ∀ u1 : Fin 1, ∀ u2 : Fin 1, 66*(2^u0.val*3^u1.val*11^u2.val) < 2^7 → smallWin 5 11 (66*(2^u0.val*3^u1.val*11^u2.val)) ((u0.val+2)*(u1.val+2)*(u2.val+2)) := by decide
theorem closed_4 {S : ℕ} (hS : 0 < S) (hP : S.primeFactors={2,3,11}) : Closed 5 11 S := by
  have hR : base S.primeFactors=66 := by norm_num [base,hP]
  have hc : S.primeFactors.card=3 := by norm_num [hP]
  have hmax : ∀ r ∈ S.primeFactors, r ≤ 11 := by intro r hr;simp [hP] at hr;omega
  by_cases large : 7 ≤ Nat.log 2 S
  · exact Or.inl (tail_enough (by decide) (by decide) hS hmax hR hc (by decide) (by decide) tail_4 large)
  · have hX : S < 2^7 := Nat.lt_pow_of_log_lt (by decide) (by omega)
    have mem0 : 2 ∈ S.primeFactors := by simp [hP]
    let u0 : Fin 1 := ⟨S.factorization 2-1,exponent_limit hS mem0 hR hX (by decide)⟩
    have exponent0 : S.factorization 2 = u0.val+1 := by
      have hn : S.factorization 2 ≠ 0 := Finsupp.mem_support_iff.mp (show 2 ∈ S.factorization.support from mem0)
      dsimp [u0];omega
    have mem1 : 3 ∈ S.primeFactors := by simp [hP]
    let u1 : Fin 1 := ⟨S.factorization 3-1,exponent_limit hS mem1 hR hX (by decide)⟩
    have exponent1 : S.factorization 3 = u1.val+1 := by
      have hn : S.factorization 3 ≠ 0 := Finsupp.mem_support_iff.mp (show 3 ∈ S.factorization.support from mem1)
      dsimp [u1];omega
    have mem2 : 11 ∈ S.primeFactors := by simp [hP]
    let u2 : Fin 1 := ⟨S.factorization 11-1,exponent_limit hS mem2 hR hX (by decide)⟩
    have exponent2 : S.factorization 11 = u2.val+1 := by
      have hn : S.factorization 11 ≠ 0 := Finsupp.mem_support_iff.mp (show 11 ∈ S.factorization.support from mem2)
      dsimp [u2];omega
    have eqS : S = 66*(2^u0.val*3^u1.val*11^u2.val) := by
      calc S = base S.primeFactors * S.primeFactors.prod (fun r => r^(S.factorization r-1)) := factor_extra hS
           _ = _ := by rw [hR,hP];dsimp only [u0,u1,u2];norm_num <;> ring
    have eqD : S.divisors.card = (u0.val+2)*(u1.val+2)*(u2.val+2) := by
      rw [Nat.card_divisors hS.ne',hP]
      norm_num [exponent0,exponent1,exponent2] <;> ring
    exact Or.inr (by simpa only [←eqS,←eqD] using small_4 u0 u1 u2 (by rwa [←eqS]))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem tail_5 : Tail 5 13 3 1 78 7 3 0 1 := by constructor <;> decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem small_5 : ∀ u0 : Fin 1, ∀ u1 : Fin 1, ∀ u2 : Fin 1, 78*(2^u0.val*3^u1.val*13^u2.val) < 2^7 → smallWin 5 13 (78*(2^u0.val*3^u1.val*13^u2.val)) ((u0.val+2)*(u1.val+2)*(u2.val+2)) := by decide
theorem closed_5 {S : ℕ} (hS : 0 < S) (hP : S.primeFactors={2,3,13}) : Closed 5 13 S := by
  have hR : base S.primeFactors=78 := by norm_num [base,hP]
  have hc : S.primeFactors.card=3 := by norm_num [hP]
  have hmax : ∀ r ∈ S.primeFactors, r ≤ 13 := by intro r hr;simp [hP] at hr;omega
  by_cases large : 7 ≤ Nat.log 2 S
  · exact Or.inl (tail_enough (by decide) (by decide) hS hmax hR hc (by decide) (by decide) tail_5 large)
  · have hX : S < 2^7 := Nat.lt_pow_of_log_lt (by decide) (by omega)
    have mem0 : 2 ∈ S.primeFactors := by simp [hP]
    let u0 : Fin 1 := ⟨S.factorization 2-1,exponent_limit hS mem0 hR hX (by decide)⟩
    have exponent0 : S.factorization 2 = u0.val+1 := by
      have hn : S.factorization 2 ≠ 0 := Finsupp.mem_support_iff.mp (show 2 ∈ S.factorization.support from mem0)
      dsimp [u0];omega
    have mem1 : 3 ∈ S.primeFactors := by simp [hP]
    let u1 : Fin 1 := ⟨S.factorization 3-1,exponent_limit hS mem1 hR hX (by decide)⟩
    have exponent1 : S.factorization 3 = u1.val+1 := by
      have hn : S.factorization 3 ≠ 0 := Finsupp.mem_support_iff.mp (show 3 ∈ S.factorization.support from mem1)
      dsimp [u1];omega
    have mem2 : 13 ∈ S.primeFactors := by simp [hP]
    let u2 : Fin 1 := ⟨S.factorization 13-1,exponent_limit hS mem2 hR hX (by decide)⟩
    have exponent2 : S.factorization 13 = u2.val+1 := by
      have hn : S.factorization 13 ≠ 0 := Finsupp.mem_support_iff.mp (show 13 ∈ S.factorization.support from mem2)
      dsimp [u2];omega
    have eqS : S = 78*(2^u0.val*3^u1.val*13^u2.val) := by
      calc S = base S.primeFactors * S.primeFactors.prod (fun r => r^(S.factorization r-1)) := factor_extra hS
           _ = _ := by rw [hR,hP];dsimp only [u0,u1,u2];norm_num <;> ring
    have eqD : S.divisors.card = (u0.val+2)*(u1.val+2)*(u2.val+2) := by
      rw [Nat.card_divisors hS.ne',hP]
      norm_num [exponent0,exponent1,exponent2] <;> ring
    exact Or.inr (by simpa only [←eqS,←eqD] using small_5 u0 u1 u2 (by rwa [←eqS]))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem tail_6 : Tail 5 17 3 1 102 7 3 0 1 := by constructor <;> decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem small_6 : ∀ u0 : Fin 1, ∀ u1 : Fin 1, ∀ u2 : Fin 1, 102*(2^u0.val*3^u1.val*17^u2.val) < 2^7 → smallWin 5 17 (102*(2^u0.val*3^u1.val*17^u2.val)) ((u0.val+2)*(u1.val+2)*(u2.val+2)) := by decide
theorem closed_6 {S : ℕ} (hS : 0 < S) (hP : S.primeFactors={2,3,17}) : Closed 5 17 S := by
  have hR : base S.primeFactors=102 := by norm_num [base,hP]
  have hc : S.primeFactors.card=3 := by norm_num [hP]
  have hmax : ∀ r ∈ S.primeFactors, r ≤ 17 := by intro r hr;simp [hP] at hr;omega
  by_cases large : 7 ≤ Nat.log 2 S
  · exact Or.inl (tail_enough (by decide) (by decide) hS hmax hR hc (by decide) (by decide) tail_6 large)
  · have hX : S < 2^7 := Nat.lt_pow_of_log_lt (by decide) (by omega)
    have mem0 : 2 ∈ S.primeFactors := by simp [hP]
    let u0 : Fin 1 := ⟨S.factorization 2-1,exponent_limit hS mem0 hR hX (by decide)⟩
    have exponent0 : S.factorization 2 = u0.val+1 := by
      have hn : S.factorization 2 ≠ 0 := Finsupp.mem_support_iff.mp (show 2 ∈ S.factorization.support from mem0)
      dsimp [u0];omega
    have mem1 : 3 ∈ S.primeFactors := by simp [hP]
    let u1 : Fin 1 := ⟨S.factorization 3-1,exponent_limit hS mem1 hR hX (by decide)⟩
    have exponent1 : S.factorization 3 = u1.val+1 := by
      have hn : S.factorization 3 ≠ 0 := Finsupp.mem_support_iff.mp (show 3 ∈ S.factorization.support from mem1)
      dsimp [u1];omega
    have mem2 : 17 ∈ S.primeFactors := by simp [hP]
    let u2 : Fin 1 := ⟨S.factorization 17-1,exponent_limit hS mem2 hR hX (by decide)⟩
    have exponent2 : S.factorization 17 = u2.val+1 := by
      have hn : S.factorization 17 ≠ 0 := Finsupp.mem_support_iff.mp (show 17 ∈ S.factorization.support from mem2)
      dsimp [u2];omega
    have eqS : S = 102*(2^u0.val*3^u1.val*17^u2.val) := by
      calc S = base S.primeFactors * S.primeFactors.prod (fun r => r^(S.factorization r-1)) := factor_extra hS
           _ = _ := by rw [hR,hP];dsimp only [u0,u1,u2];norm_num <;> ring
    have eqD : S.divisors.card = (u0.val+2)*(u1.val+2)*(u2.val+2) := by
      rw [Nat.card_divisors hS.ne',hP]
      norm_num [exponent0,exponent1,exponent2] <;> ring
    exact Or.inr (by simpa only [←eqS,←eqD] using small_6 u0 u1 u2 (by rwa [←eqS]))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem tail_7 : Tail 5 19 3 1 114 7 3 0 1 := by constructor <;> decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem small_7 : ∀ u0 : Fin 1, ∀ u1 : Fin 1, ∀ u2 : Fin 1, 114*(2^u0.val*3^u1.val*19^u2.val) < 2^7 → smallWin 5 19 (114*(2^u0.val*3^u1.val*19^u2.val)) ((u0.val+2)*(u1.val+2)*(u2.val+2)) := by decide
theorem closed_7 {S : ℕ} (hS : 0 < S) (hP : S.primeFactors={2,3,19}) : Closed 5 19 S := by
  have hR : base S.primeFactors=114 := by norm_num [base,hP]
  have hc : S.primeFactors.card=3 := by norm_num [hP]
  have hmax : ∀ r ∈ S.primeFactors, r ≤ 19 := by intro r hr;simp [hP] at hr;omega
  by_cases large : 7 ≤ Nat.log 2 S
  · exact Or.inl (tail_enough (by decide) (by decide) hS hmax hR hc (by decide) (by decide) tail_7 large)
  · have hX : S < 2^7 := Nat.lt_pow_of_log_lt (by decide) (by omega)
    have mem0 : 2 ∈ S.primeFactors := by simp [hP]
    let u0 : Fin 1 := ⟨S.factorization 2-1,exponent_limit hS mem0 hR hX (by decide)⟩
    have exponent0 : S.factorization 2 = u0.val+1 := by
      have hn : S.factorization 2 ≠ 0 := Finsupp.mem_support_iff.mp (show 2 ∈ S.factorization.support from mem0)
      dsimp [u0];omega
    have mem1 : 3 ∈ S.primeFactors := by simp [hP]
    let u1 : Fin 1 := ⟨S.factorization 3-1,exponent_limit hS mem1 hR hX (by decide)⟩
    have exponent1 : S.factorization 3 = u1.val+1 := by
      have hn : S.factorization 3 ≠ 0 := Finsupp.mem_support_iff.mp (show 3 ∈ S.factorization.support from mem1)
      dsimp [u1];omega
    have mem2 : 19 ∈ S.primeFactors := by simp [hP]
    let u2 : Fin 1 := ⟨S.factorization 19-1,exponent_limit hS mem2 hR hX (by decide)⟩
    have exponent2 : S.factorization 19 = u2.val+1 := by
      have hn : S.factorization 19 ≠ 0 := Finsupp.mem_support_iff.mp (show 19 ∈ S.factorization.support from mem2)
      dsimp [u2];omega
    have eqS : S = 114*(2^u0.val*3^u1.val*19^u2.val) := by
      calc S = base S.primeFactors * S.primeFactors.prod (fun r => r^(S.factorization r-1)) := factor_extra hS
           _ = _ := by rw [hR,hP];dsimp only [u0,u1,u2];norm_num <;> ring
    have eqD : S.divisors.card = (u0.val+2)*(u1.val+2)*(u2.val+2) := by
      rw [Nat.card_divisors hS.ne',hP]
      norm_num [exponent0,exponent1,exponent2] <;> ring
    exact Or.inr (by simpa only [←eqS,←eqD] using small_7 u0 u1 u2 (by rwa [←eqS]))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem tail_8 : Tail 5 23 3 1 138 8 3 0 1 := by constructor <;> decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem small_8 : ∀ u0 : Fin 1, ∀ u1 : Fin 1, ∀ u2 : Fin 1, 138*(2^u0.val*3^u1.val*23^u2.val) < 2^8 → smallWin 5 23 (138*(2^u0.val*3^u1.val*23^u2.val)) ((u0.val+2)*(u1.val+2)*(u2.val+2)) := by decide
theorem closed_8 {S : ℕ} (hS : 0 < S) (hP : S.primeFactors={2,3,23}) : Closed 5 23 S := by
  have hR : base S.primeFactors=138 := by norm_num [base,hP]
  have hc : S.primeFactors.card=3 := by norm_num [hP]
  have hmax : ∀ r ∈ S.primeFactors, r ≤ 23 := by intro r hr;simp [hP] at hr;omega
  by_cases large : 8 ≤ Nat.log 2 S
  · exact Or.inl (tail_enough (by decide) (by decide) hS hmax hR hc (by decide) (by decide) tail_8 large)
  · have hX : S < 2^8 := Nat.lt_pow_of_log_lt (by decide) (by omega)
    have mem0 : 2 ∈ S.primeFactors := by simp [hP]
    let u0 : Fin 1 := ⟨S.factorization 2-1,exponent_limit hS mem0 hR hX (by decide)⟩
    have exponent0 : S.factorization 2 = u0.val+1 := by
      have hn : S.factorization 2 ≠ 0 := Finsupp.mem_support_iff.mp (show 2 ∈ S.factorization.support from mem0)
      dsimp [u0];omega
    have mem1 : 3 ∈ S.primeFactors := by simp [hP]
    let u1 : Fin 1 := ⟨S.factorization 3-1,exponent_limit hS mem1 hR hX (by decide)⟩
    have exponent1 : S.factorization 3 = u1.val+1 := by
      have hn : S.factorization 3 ≠ 0 := Finsupp.mem_support_iff.mp (show 3 ∈ S.factorization.support from mem1)
      dsimp [u1];omega
    have mem2 : 23 ∈ S.primeFactors := by simp [hP]
    let u2 : Fin 1 := ⟨S.factorization 23-1,exponent_limit hS mem2 hR hX (by decide)⟩
    have exponent2 : S.factorization 23 = u2.val+1 := by
      have hn : S.factorization 23 ≠ 0 := Finsupp.mem_support_iff.mp (show 23 ∈ S.factorization.support from mem2)
      dsimp [u2];omega
    have eqS : S = 138*(2^u0.val*3^u1.val*23^u2.val) := by
      calc S = base S.primeFactors * S.primeFactors.prod (fun r => r^(S.factorization r-1)) := factor_extra hS
           _ = _ := by rw [hR,hP];dsimp only [u0,u1,u2];norm_num <;> ring
    have eqD : S.divisors.card = (u0.val+2)*(u1.val+2)*(u2.val+2) := by
      rw [Nat.card_divisors hS.ne',hP]
      norm_num [exponent0,exponent1,exponent2] <;> ring
    exact Or.inr (by simpa only [←eqS,←eqD] using small_8 u0 u1 u2 (by rwa [←eqS]))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem tail_9 : Tail 7 11 4 2 330 12 4 1 1 := by constructor <;> decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem small_9 : ∀ u0 : Fin 4, ∀ u1 : Fin 3, ∀ u2 : Fin 2, ∀ u3 : Fin 2, 330*(2^u0.val*3^u1.val*5^u2.val*11^u3.val) < 2^12 → smallWin 7 11 (330*(2^u0.val*3^u1.val*5^u2.val*11^u3.val)) ((u0.val+2)*(u1.val+2)*(u2.val+2)*(u3.val+2)) := by decide
theorem closed_9 {S : ℕ} (hS : 0 < S) (hP : S.primeFactors={2,3,5,11}) : Closed 7 11 S := by
  have hR : base S.primeFactors=330 := by norm_num [base,hP]
  have hc : S.primeFactors.card=4 := by norm_num [hP]
  have hmax : ∀ r ∈ S.primeFactors, r ≤ 11 := by intro r hr;simp [hP] at hr;omega
  by_cases large : 12 ≤ Nat.log 2 S
  · exact Or.inl (tail_enough (by decide) (by decide) hS hmax hR hc (by decide) (by decide) tail_9 large)
  · have hX : S < 2^12 := Nat.lt_pow_of_log_lt (by decide) (by omega)
    have mem0 : 2 ∈ S.primeFactors := by simp [hP]
    let u0 : Fin 4 := ⟨S.factorization 2-1,exponent_limit hS mem0 hR hX (by decide)⟩
    have exponent0 : S.factorization 2 = u0.val+1 := by
      have hn : S.factorization 2 ≠ 0 := Finsupp.mem_support_iff.mp (show 2 ∈ S.factorization.support from mem0)
      dsimp [u0];omega
    have mem1 : 3 ∈ S.primeFactors := by simp [hP]
    let u1 : Fin 3 := ⟨S.factorization 3-1,exponent_limit hS mem1 hR hX (by decide)⟩
    have exponent1 : S.factorization 3 = u1.val+1 := by
      have hn : S.factorization 3 ≠ 0 := Finsupp.mem_support_iff.mp (show 3 ∈ S.factorization.support from mem1)
      dsimp [u1];omega
    have mem2 : 5 ∈ S.primeFactors := by simp [hP]
    let u2 : Fin 2 := ⟨S.factorization 5-1,exponent_limit hS mem2 hR hX (by decide)⟩
    have exponent2 : S.factorization 5 = u2.val+1 := by
      have hn : S.factorization 5 ≠ 0 := Finsupp.mem_support_iff.mp (show 5 ∈ S.factorization.support from mem2)
      dsimp [u2];omega
    have mem3 : 11 ∈ S.primeFactors := by simp [hP]
    let u3 : Fin 2 := ⟨S.factorization 11-1,exponent_limit hS mem3 hR hX (by decide)⟩
    have exponent3 : S.factorization 11 = u3.val+1 := by
      have hn : S.factorization 11 ≠ 0 := Finsupp.mem_support_iff.mp (show 11 ∈ S.factorization.support from mem3)
      dsimp [u3];omega
    have eqS : S = 330*(2^u0.val*3^u1.val*5^u2.val*11^u3.val) := by
      calc S = base S.primeFactors * S.primeFactors.prod (fun r => r^(S.factorization r-1)) := factor_extra hS
           _ = _ := by rw [hR,hP];dsimp only [u0,u1,u2,u3];norm_num <;> ring
    have eqD : S.divisors.card = (u0.val+2)*(u1.val+2)*(u2.val+2)*(u3.val+2) := by
      rw [Nat.card_divisors hS.ne',hP]
      norm_num [exponent0,exponent1,exponent2,exponent3] <;> ring
    exact Or.inr (by simpa only [←eqS,←eqD] using small_9 u0 u1 u2 u3 (by rwa [←eqS]))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem tail_10 : Tail 7 13 4 2 390 9 4 1 1 := by constructor <;> decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem small_10 : ∀ u0 : Fin 1, ∀ u1 : Fin 1, ∀ u2 : Fin 1, ∀ u3 : Fin 1, 390*(2^u0.val*3^u1.val*5^u2.val*13^u3.val) < 2^9 → smallWin 7 13 (390*(2^u0.val*3^u1.val*5^u2.val*13^u3.val)) ((u0.val+2)*(u1.val+2)*(u2.val+2)*(u3.val+2)) := by decide
theorem closed_10 {S : ℕ} (hS : 0 < S) (hP : S.primeFactors={2,3,5,13}) : Closed 7 13 S := by
  have hR : base S.primeFactors=390 := by norm_num [base,hP]
  have hc : S.primeFactors.card=4 := by norm_num [hP]
  have hmax : ∀ r ∈ S.primeFactors, r ≤ 13 := by intro r hr;simp [hP] at hr;omega
  by_cases large : 9 ≤ Nat.log 2 S
  · exact Or.inl (tail_enough (by decide) (by decide) hS hmax hR hc (by decide) (by decide) tail_10 large)
  · have hX : S < 2^9 := Nat.lt_pow_of_log_lt (by decide) (by omega)
    have mem0 : 2 ∈ S.primeFactors := by simp [hP]
    let u0 : Fin 1 := ⟨S.factorization 2-1,exponent_limit hS mem0 hR hX (by decide)⟩
    have exponent0 : S.factorization 2 = u0.val+1 := by
      have hn : S.factorization 2 ≠ 0 := Finsupp.mem_support_iff.mp (show 2 ∈ S.factorization.support from mem0)
      dsimp [u0];omega
    have mem1 : 3 ∈ S.primeFactors := by simp [hP]
    let u1 : Fin 1 := ⟨S.factorization 3-1,exponent_limit hS mem1 hR hX (by decide)⟩
    have exponent1 : S.factorization 3 = u1.val+1 := by
      have hn : S.factorization 3 ≠ 0 := Finsupp.mem_support_iff.mp (show 3 ∈ S.factorization.support from mem1)
      dsimp [u1];omega
    have mem2 : 5 ∈ S.primeFactors := by simp [hP]
    let u2 : Fin 1 := ⟨S.factorization 5-1,exponent_limit hS mem2 hR hX (by decide)⟩
    have exponent2 : S.factorization 5 = u2.val+1 := by
      have hn : S.factorization 5 ≠ 0 := Finsupp.mem_support_iff.mp (show 5 ∈ S.factorization.support from mem2)
      dsimp [u2];omega
    have mem3 : 13 ∈ S.primeFactors := by simp [hP]
    let u3 : Fin 1 := ⟨S.factorization 13-1,exponent_limit hS mem3 hR hX (by decide)⟩
    have exponent3 : S.factorization 13 = u3.val+1 := by
      have hn : S.factorization 13 ≠ 0 := Finsupp.mem_support_iff.mp (show 13 ∈ S.factorization.support from mem3)
      dsimp [u3];omega
    have eqS : S = 390*(2^u0.val*3^u1.val*5^u2.val*13^u3.val) := by
      calc S = base S.primeFactors * S.primeFactors.prod (fun r => r^(S.factorization r-1)) := factor_extra hS
           _ = _ := by rw [hR,hP];dsimp only [u0,u1,u2,u3];norm_num <;> ring
    have eqD : S.divisors.card = (u0.val+2)*(u1.val+2)*(u2.val+2)*(u3.val+2) := by
      rw [Nat.card_divisors hS.ne',hP]
      norm_num [exponent0,exponent1,exponent2,exponent3] <;> ring
    exact Or.inr (by simpa only [←eqS,←eqD] using small_10 u0 u1 u2 u3 (by rwa [←eqS]))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem tail_11 : Tail 11 13 5 3 2730 16 4 1 1 := by constructor <;> decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem small_11 : ∀ u0 : Fin 5, ∀ u1 : Fin 3, ∀ u2 : Fin 2, ∀ u3 : Fin 2, ∀ u4 : Fin 2, 2730*(2^u0.val*3^u1.val*5^u2.val*7^u3.val*13^u4.val) < 2^16 → smallWin 11 13 (2730*(2^u0.val*3^u1.val*5^u2.val*7^u3.val*13^u4.val)) ((u0.val+2)*(u1.val+2)*(u2.val+2)*(u3.val+2)*(u4.val+2)) := by decide
theorem closed_11 {S : ℕ} (hS : 0 < S) (hP : S.primeFactors={2,3,5,7,13}) : Closed 11 13 S := by
  have hR : base S.primeFactors=2730 := by norm_num [base,hP]
  have hc : S.primeFactors.card=5 := by norm_num [hP]
  have hmax : ∀ r ∈ S.primeFactors, r ≤ 13 := by intro r hr;simp [hP] at hr;omega
  by_cases large : 16 ≤ Nat.log 2 S
  · exact Or.inl (tail_enough (by decide) (by decide) hS hmax hR hc (by decide) (by decide) tail_11 large)
  · have hX : S < 2^16 := Nat.lt_pow_of_log_lt (by decide) (by omega)
    have mem0 : 2 ∈ S.primeFactors := by simp [hP]
    let u0 : Fin 5 := ⟨S.factorization 2-1,exponent_limit hS mem0 hR hX (by decide)⟩
    have exponent0 : S.factorization 2 = u0.val+1 := by
      have hn : S.factorization 2 ≠ 0 := Finsupp.mem_support_iff.mp (show 2 ∈ S.factorization.support from mem0)
      dsimp [u0];omega
    have mem1 : 3 ∈ S.primeFactors := by simp [hP]
    let u1 : Fin 3 := ⟨S.factorization 3-1,exponent_limit hS mem1 hR hX (by decide)⟩
    have exponent1 : S.factorization 3 = u1.val+1 := by
      have hn : S.factorization 3 ≠ 0 := Finsupp.mem_support_iff.mp (show 3 ∈ S.factorization.support from mem1)
      dsimp [u1];omega
    have mem2 : 5 ∈ S.primeFactors := by simp [hP]
    let u2 : Fin 2 := ⟨S.factorization 5-1,exponent_limit hS mem2 hR hX (by decide)⟩
    have exponent2 : S.factorization 5 = u2.val+1 := by
      have hn : S.factorization 5 ≠ 0 := Finsupp.mem_support_iff.mp (show 5 ∈ S.factorization.support from mem2)
      dsimp [u2];omega
    have mem3 : 7 ∈ S.primeFactors := by simp [hP]
    let u3 : Fin 2 := ⟨S.factorization 7-1,exponent_limit hS mem3 hR hX (by decide)⟩
    have exponent3 : S.factorization 7 = u3.val+1 := by
      have hn : S.factorization 7 ≠ 0 := Finsupp.mem_support_iff.mp (show 7 ∈ S.factorization.support from mem3)
      dsimp [u3];omega
    have mem4 : 13 ∈ S.primeFactors := by simp [hP]
    let u4 : Fin 2 := ⟨S.factorization 13-1,exponent_limit hS mem4 hR hX (by decide)⟩
    have exponent4 : S.factorization 13 = u4.val+1 := by
      have hn : S.factorization 13 ≠ 0 := Finsupp.mem_support_iff.mp (show 13 ∈ S.factorization.support from mem4)
      dsimp [u4];omega
    have eqS : S = 2730*(2^u0.val*3^u1.val*5^u2.val*7^u3.val*13^u4.val) := by
      calc S = base S.primeFactors * S.primeFactors.prod (fun r => r^(S.factorization r-1)) := factor_extra hS
           _ = _ := by rw [hR,hP];dsimp only [u0,u1,u2,u3,u4];norm_num <;> ring
    have eqD : S.divisors.card = (u0.val+2)*(u1.val+2)*(u2.val+2)*(u3.val+2)*(u4.val+2) := by
      rw [Nat.card_divisors hS.ne',hP]
      norm_num [exponent0,exponent1,exponent2,exponent3,exponent4] <;> ring
    exact Or.inr (by simpa only [←eqS,←eqD] using small_11 u0 u1 u2 u3 u4 (by rwa [←eqS]))

end SolverB.Record

namespace SolverB.Record
lemma exceptional_case {p q k S : ℕ} (hS : 0<S) (hk : S.primeFactors.card=k)
    (lower : insert q (Nat.primesBelow p) ⊆ S.primeFactors) (upper : S.primeFactors ⊆ (Nat.primesLE q).erase p)
    (he : exceptional p q k) : Closed p q S := by
  rcases he with ⟨rfl,ha⟩|⟨rfl,rfl,ha⟩|⟨rfl,rfl,ha⟩|⟨rfl,rfl,rfl⟩
  · rcases ha with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩
    · apply closed_0 hS
      have e : insert 5 (Nat.primesBelow 3)={2,5} := by decide
      symm
      apply Finset.eq_of_subset_of_card_le (e ▸ lower)
      rw [hk];decide
    · apply closed_1 hS
      have e : insert 7 (Nat.primesBelow 3)={2,7} := by decide
      symm
      apply Finset.eq_of_subset_of_card_le (e ▸ lower)
      rw [hk];decide
    · apply closed_2 hS
      have e : (Nat.primesLE 7).erase 3={2,5,7} := by decide
      apply Finset.eq_of_subset_of_card_le (e ▸ upper)
      rw [hk];decide
  · rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
    · apply closed_3 hS
      have e : insert 7 (Nat.primesBelow 5)={2,3,7} := by decide
      symm
      apply Finset.eq_of_subset_of_card_le (e ▸ lower)
      rw [hk];decide
    · apply closed_4 hS
      have e : insert 11 (Nat.primesBelow 5)={2,3,11} := by decide
      symm
      apply Finset.eq_of_subset_of_card_le (e ▸ lower)
      rw [hk];decide
    · apply closed_5 hS
      have e : insert 13 (Nat.primesBelow 5)={2,3,13} := by decide
      symm
      apply Finset.eq_of_subset_of_card_le (e ▸ lower)
      rw [hk];decide
    · apply closed_6 hS
      have e : insert 17 (Nat.primesBelow 5)={2,3,17} := by decide
      symm
      apply Finset.eq_of_subset_of_card_le (e ▸ lower)
      rw [hk];decide
    · apply closed_7 hS
      have e : insert 19 (Nat.primesBelow 5)={2,3,19} := by decide
      symm
      apply Finset.eq_of_subset_of_card_le (e ▸ lower)
      rw [hk];decide
    · apply closed_8 hS
      have e : insert 23 (Nat.primesBelow 5)={2,3,23} := by decide
      symm
      apply Finset.eq_of_subset_of_card_le (e ▸ lower)
      rw [hk];decide
  · rcases ha with rfl|rfl
    · apply closed_9 hS
      have e : insert 11 (Nat.primesBelow 7)={2,3,5,11} := by decide
      symm
      apply Finset.eq_of_subset_of_card_le (e ▸ lower)
      rw [hk];decide
    · apply closed_10 hS
      have e : insert 13 (Nat.primesBelow 7)={2,3,5,13} := by decide
      symm
      apply Finset.eq_of_subset_of_card_le (e ▸ lower)
      rw [hk];decide
  · apply closed_11 hS
    have e : insert 13 (Nat.primesBelow 11)={2,3,5,7,13} := by decide
    symm
    apply Finset.eq_of_subset_of_card_le (e ▸ lower)
    rw [hk];decide

theorem small_complete (A : Finset ℕ) (p q S : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpA : p ∉ A) (hqA : q ∉ A) (hpq : p < q) (hnear : q < p^2) (h2 : 2 ∈ A)
    (low : ∀ r : ℕ, r.Prime → r < p → r ∈ A) (hi : ∀ r ∈ A, r < q)
    (hS : 0 < S) (eS : S.primeFactors=insert q A) (hk : A.card < 8) :
    ∃ T : ℕ, S ≤ T ∧ p*T < q*S ∧ T.primeFactors ⊆ insert p A ∧
      T.divisors.card ≤ S.divisors.card+(extra p q S).card := by
  obtain he|⟨T,ht1,ht2,ht3,ht4⟩ := small_profiles hp hq hpA hqA hpq hnear h2 low hi hS eS hk
  · have lower : insert q (Nat.primesBelow p) ⊆ S.primeFactors := by
      rw [eS]; apply Finset.insert_subset_insert
      intro r hr;exact low r (Nat.mem_primesBelow.mp hr).2 (Nat.mem_primesBelow.mp hr).1
    have upper : S.primeFactors ⊆ (Nat.primesLE q).erase p := by
      intro r hr
      have hr' := hr
      rw [eS] at hr'
      refine Finset.mem_erase.mpr ⟨?_,Nat.mem_primesLE.mpr ⟨?_,Nat.prime_of_mem_primeFactors hr⟩⟩
      · rintro rfl; exact (Finset.mem_insert.mp hr').elim hpq.ne hpA
      · rcases Finset.mem_insert.mp hr' with rfl|h;exact le_rfl;exact (hi r h).le
    have closed := exceptional_case hS rfl lower upper he
    have hp19 : p ≤ 19 := by rcases he with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
    have hp3 : 2 < p := by rcases he with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
    have d2 : 2 ∣ S := Nat.dvd_of_mem_primeFactors (by rw [eS];simp [h2])
    have dq : q ∣ S := Nat.dvd_of_mem_primeFactors (by rw [eS];simp)
    have dc : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
    have h2p := (Nat.mul_le_mul_left 2 hpq.le).trans (Nat.le_of_dvd hS (dc.mul_dvd_of_dvd_of_dvd d2 dq))
    exact from_closed hp hq hp3 hpq hp19 hS h2p h2 low closed
  · exact ⟨T,ht1,ht2,ht3,by omega⟩
end SolverB.Record

namespace SolverB.Record.Descent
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
end SolverB.Record.Descent

theorem OMA.solution : OMA.R_oeis_a360589_R1.H2 := by
  apply SolverB.Record.Descent.main
  · intro A p q S hp hq _ hpA hqA hpq hn h2 lo hi hS hs hk
    exact SolverB.Record.large_grid_case A p q S hp hq hpA hqA hpq hn h2 lo hi hS hs hk
  · intro A p q S hp hq _ hpA hqA hpq hn h2 lo hi hS hs hk
    exact SolverB.Record.small_complete A p q S hp hq hpA hqA hpq hn h2 lo hi hS hs hk
