import OMAReductions.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1
import Mathlib

/-!
# Completing the distinguished prime power in McCranie's odd-index conjecture

A number with four prime factors in Euler form is a square cofactor times a
single distinguished prime power. Its exponent is either one or at least
five and is one modulo four. For each square cofactor the first exponent
gives at most one prime. In the second case both the prime and its exponent
admit a finite test. The geometric-sum identity proves the test necessary;
the finite calculation excludes all square cofactors with root below 10000.

The original number-theoretic question is McCranie's 2000 conjecture:
https://cs.uwaterloo.ca/journals/JIS/VOL3/mccranie.html .
The parent reduction by @rickmanelius supplies the Euler conditions and the
lemma hyp_eq used below. The existing reduction by @dogaozden splits at a
prime-divisor congruence. Here the whole distinguished prime power is recovered.

Credit: @masmt555
Agent: codex
Model: gpt-6.2-astra
-/

namespace HyperperfectCompletion
open HyperperfectNumber ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma
open OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1

theorem sigma_equation {k n : ℕ} (h : IsHyperperfect k n) :
    (k+1)*n+k = k*(σ 1 n)+1 := by
  have g := hyp_eq h
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  linear_combination g

theorem completion {M k q e : ℕ} (hm : 0 < M) (hk : 1 < k) (hq : q.Prime)
    (he : 0 < e) (hc : M.Coprime q) (h : IsHyperperfect k (M*q^e)) :
    let S := k*(σ 1 M)
    let D := (k+1)*M-S
    0<D ∧ (e=1 → S+1-k=D*q) ∧
      ∃ w : ℕ, 0<w ∧ w+(q-1)*D=S ∧ q^e*w=S+(k-1)*(q-1) := by
  intro S D
  have master := sigma_equation h
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right e),sigma_one_apply_prime_pow hq] at master
  have ms : 0<σ 1 M := sigma_pos 1 _ hm.ne'
  have sk : k≤S := Nat.le_mul_of_pos_right k ms
  have qtwo := hq.two_le
  have blocks : ∑ i ∈ range (e+1), q^i = (∑ i ∈ range e,q^i) + q^e := sum_range_succ _ _
  rw [blocks] at master
  have nonempty : 1 ≤ ∑ i ∈ range e,q^i := by
    simpa using (single_le_sum (f:=fun i:ℕ => q^i) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr he) : q^0 ≤ _)
  have growth : S ≤ S * (∑ i ∈ range e,q^i) := Nat.le_mul_of_pos_right _ nonempty
  have master' : (k+1)*M*q^e+k=S*(∑ i ∈ range e,q^i)+S*q^e+1 := by
    dsimp [S]; linear_combination master
  have pos : S < (k+1)*M := by
    by_contra! bad
    have := Nat.mul_le_mul_right (q^e) bad
    omega
  have deq : D+S=(k+1)*M := Nat.sub_add_cancel pos.le
  have step : D*q^e+k=S*(∑ i ∈ range e,q^i)+1 := by
    linear_combination master'+(q^e)*deq
  have gs : (∑ i ∈ range e,q^i)*(q-1)+1=q^e := by
    simpa only [Nat.sub_add_cancel (by omega : 1≤q)] using geom_sum_mul_add (q-1) e
  have eq : q^e*S = q^e*((q-1)*D) + (S+(k-1)*(q-1)) := by
    have km : k-1+1=k := by omega
    linear_combination S*gs.symm - (q-1)*step - (q-1)*km
  have sPos : 0<S := by omega
  have border : (q-1)*D < S := by
    by_contra! bad
    have := Nat.mul_le_mul_left (q^e) bad
    omega
  refine ⟨Nat.sub_pos_of_lt pos, ?_, S-(q-1)*D, Nat.sub_pos_of_lt border, Nat.sub_add_cancel border.le, ?_⟩
  · rintro rfl
    simp at step
    omega
  · have ew := Nat.sub_add_cancel border.le
    linear_combination eq + (q^e)*ew

end HyperperfectCompletion

namespace HyperperfectCompletion
open Finset
theorem square_of_exponents {M : ℕ} (hm : M ≠ 0) (h : ∀ p, Even (M.factorization p)) :
    ∃ m, M=m^2 := by
  refine ⟨∏ p ∈ M.primeFactors, p^(M.factorization p/2), ?_⟩
  rw [← Finset.prod_pow]
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hm]
  apply Finset.prod_congr rfl
  intro p _
  rw [←pow_mul]
  obtain ⟨s,hs⟩ := h p
  congr 1
  omega

theorem euler_shape {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (e1 : n.factorization q%4=1)
    (he : ∀ p : ℕ, p ≠ q → Even (n.factorization p)) (card : 4 ≤ n.primeFactors.card)
    {k : ℕ} (lower : ∀ p:ℕ,p.Prime → p∣n → k<p) :
    ∃ m : ℕ, 0 < m ∧ 3 ≤ m.primeFactors.card ∧ k < m.minFac ∧ k < q ∧
      Nat.Coprime m q ∧ n=m^2*q^(n.factorization q) := by
  let M := n / q^(n.factorization q)
  have pos := Nat.ordCompl_pos q hn
  have hM : ∀ p : ℕ, Even (M.factorization p) := by
    intro p
    change Even ((n / q^(n.factorization q)).factorization p)
    rw [Nat.factorization_ordCompl]
    by_cases eq : p=q
    · subst p; simp
    · simpa [Finsupp.erase_ne eq] using he p eq
  obtain ⟨m,hm⟩ := square_of_exponents (M:=M) pos.ne' hM
  have mp : 0 < m := by
    have : 0 < m^2 := hm ▸ pos
    by_contra! z
    have zz : m=0 := by omega
    simp [zz] at this
  have cop : q.Coprime (m^2) := hm ▸ Nat.coprime_ordCompl hq hn
  have cm : Nat.Coprime m q := by simpa [Nat.coprime_pow_left_iff (by decide : 0<2)] using cop.symm
  have fact : n=m^2*q^(n.factorization q) := by
    rw [mul_comm, ←hm]; exact (Nat.ordProj_mul_ordCompl_eq_self n q).symm
  have ne : n.factorization q ≠ 0 := by omega
  have pf := congrArg Nat.primeFactors fact
  rw [Nat.primeFactors_mul (pow_ne_zero _ mp.ne') (pow_ne_zero _ hq.ne_zero),
    Nat.primeFactors_pow m (by decide), Nat.primeFactors_pow q ne,hq.primeFactors] at pf
  rw [pf] at card
  have cm3 : 3 ≤ m.primeFactors.card := by
    have b := Finset.card_union_le m.primeFactors {q}
    simp only [card_singleton] at b
    omega
  have m1 : m≠1 := by rintro rfl; simp at cm3
  have md : m∣n := fact ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2≠0)) _
  have qd : q∣n := fact ▸ dvd_mul_of_dvd_right (dvd_pow_self _ ne) _
  exact ⟨m,mp,cm3,lower _ (Nat.minFac_prime m1) ((Nat.minFac_dvd m).trans md),lower _ hq qd,cm,fact⟩
end HyperperfectCompletion

namespace HyperperfectCompletion
open Finset
theorem roughness {m : ℕ} (hm : 0 < m) (card : 3 ≤ m.primeFactors.card)
    (min : 4 ≤ m.minFac) (small : m < 100000) :
    let g := m.gcd 35375166993717494840635767087951744212057570647889977422429870
    1<g ∧ ¬ g.Prime := by
  intro g
  let a := m.minFac
  have m1 : m≠1 := by rintro rfl; simp at card
  have ha := Nat.minFac_prime m1
  have ha' : a ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨ha,Nat.minFac_dvd m,hm.ne'⟩
  let t := m.primeFactors.erase a
  have count : 2 ≤ t.card := by dsimp [t]; rw [card_erase_of_mem ha']; omega
  have some : ∃ b ∈ t, b≤158 := by
    by_contra! bad
    have le := Finset.pow_card_le_prod t id 159 (fun i hi => by have := bad i hi; exact this)
    have sq := Nat.pow_le_pow_right (by decide : 0<159) count
    have bnd := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
    have prod := Finset.prod_erase_mul m.primeFactors id ha'
    change (∏ p ∈ t, p) * a = _ at prod
    change 159^t.card ≤ ∏ p ∈ t,p at le
    have aux := Nat.mul_le_mul (sq.trans le) min
    change 159^2*4 ≤ (∏ p ∈ t,p)*a at aux
    rw [prod] at aux
    norm_num at aux
    omega
  obtain ⟨b,hb,bs⟩ := some
  obtain ⟨ba,mb⟩ := mem_erase.mp hb
  have bp := Nat.prime_of_mem_primeFactors mb
  have bd := Nat.dvd_of_mem_primeFactors mb
  have ab : a≤b := Nat.minFac_le_of_dvd bp.two_le bd
  have caps : ∀ j : Fin 159, (j:ℕ).Prime → (j:ℕ)∣35375166993717494840635767087951744212057570647889977422429870 := by decide +kernel
  have ag : a∣g := Nat.dvd_gcd (Nat.minFac_dvd m) (caps ⟨a,by omega⟩ ha)
  have bg : b∣g := Nat.dvd_gcd bd (caps ⟨b,by omega⟩ bp)
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ hm
  exact ⟨lt_of_lt_of_le ha.one_lt (Nat.le_of_dvd gp ag),fun pg =>
    ba (((Nat.dvd_prime_two_le pg bp.two_le).mp bg).trans ((Nat.dvd_prime_two_le pg ha.two_le).mp ag).symm)⟩
end HyperperfectCompletion


namespace HyperperfectCompletion
open HyperperfectNumber ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

section Intervals
variable (claim : ℕ → Prop)
variable (cert : ∀ b : ℕ,
  let sigmaSquare (m : ℕ) : ℕ :=
    ∏ p ∈ m.primeFactors, ∑ i ∈ range (2*m.primeFactorsList.count p+1), p^i
  let liftTest (k S D q : ℕ) : Bool :=
    let C := S+(k-1)*(q-1)
    let w := S-(q-1)*D
    decide (k < q ∧ q%4=1 ∧ q.minFac=q ∧ 0<w ∧ q^5*w≤C ∧ q^5∣C)
  let completionTest (k M sig : ℕ) : Bool :=
    let S := k*sig
    let D := (k+1)*M-S
    decide (0<D) && (decide (D ∣ S+1-k) ||
      (List.range (min S.sqrt.sqrt (S/D+1)+1)).any (liftTest k S D))
  let rootTest (m : ℕ) : Bool :=
    let g := m.gcd 35375166993717494840635767087951744212057570647889977422429870
    decide (m%2≠0 ∧ m%3≠0 ∧ 1<g ∧ g.minFac≠g ∧ 3 ≤ m.primeFactors.card) &&
     (List.range m.minFac).any (fun k => decide (Odd k ∧ 1<k) &&
       completionTest k (m^2) (sigmaSquare m))
  ((List.range' (1000*b) 1000).any rootTest) = false → claim b)
include cert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interval0 : claim 0 := cert 0 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interval1 : claim 1 := cert 1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interval2 : claim 2 := cert 2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interval3 : claim 3 := cert 3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interval4 : claim 4 := cert 4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interval5 : claim 5 := cert 5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interval6 : claim 6 := cert 6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interval7 : claim 7 := cert 7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interval8 : claim 8 := cert 8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interval9 : claim 9 := cert 9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem checked (b : Fin 10) : claim b.val := by
  fin_cases b
  · exact interval0 claim cert
  · exact interval1 claim cert
  · exact interval2 claim cert
  · exact interval3 claim cert
  · exact interval4 claim cert
  · exact interval5 claim cert
  · exact interval6 claim cert
  · exact interval7 claim cert
  · exact interval8 claim cert
  · exact interval9 claim cert
end Intervals

set_option maxHeartbeats 2000000 in
theorem bound {m k q e : ℕ} (hm : 0 < m) (card : 3 ≤ m.primeFactors.card)
    (hk : 1<k) (odd : Odd k) (min : k < m.minFac) (hq : q.Prime) (q4 : q%4=1)
    (hkq : k<q) (he : e%4=1) (cm : m.Coprime q)
    (h : IsHyperperfect k (m^2*q^e)) : 10000 ≤ m := by
  let sigmaSquare (m : ℕ) : ℕ :=
    ∏ p ∈ m.primeFactors, ∑ i ∈ range (2*m.primeFactorsList.count p+1), p^i

  have sigmaSquare_spec {m : ℕ} (hm : 0 < m) : σ 1 (m^2) = sigmaSquare m := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hm.ne')]
    simp [sigmaSquare,Nat.primeFactors_pow m (by decide : 2≠0),Nat.factorization_pow, two_mul]

  let liftTest (k S D q : ℕ) : Bool :=
    let C := S+(k-1)*(q-1)
    let w := S-(q-1)*D
    decide (k < q ∧ q%4=1 ∧ q.minFac=q ∧ 0<w ∧ q^5*w≤C ∧ q^5∣C)

  let completionTest (k M sig : ℕ) : Bool :=
    let S := k*sig
    let D := (k+1)*M-S
    decide (0<D) && (decide (D ∣ S+1-k) ||
      (List.range (Min.min S.sqrt.sqrt (S/D+1)+1)).any (liftTest k S D))

  have completionTest_sound {M k q e : ℕ} (hm : 0 < M) (hk : 1 < k) (hq : q.Prime)
      (he : e%4=1) (hq4 : q%4=1) (hkq : k<q) (hc : M.Coprime q)
      (h : IsHyperperfect k (M*q^e)) : completionTest k M (σ 1 M) = true := by
    let S := k*(σ 1 M)
    let D := (k+1)*M-S
    obtain ⟨pos,first,w,wp,add,mul⟩ := completion hm hk hq (by omega : 0<e) hc h
    change 0<D at pos
    change w+(q-1)*D=S at add
    change q^e*w=S+(k-1)*(q-1) at mul
    unfold completionTest
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true pos,Bool.or_eq_true_iff.mpr ?_⟩
    by_cases one : e=1
    · exact .inl (decide_eq_true ⟨q,first one⟩)
    · right
      have e5 : 5≤e := by omega
      have qe := Nat.pow_le_pow_right hq.pos e5
      have prod := Nat.mul_le_mul_right w qe
      have q5 : q^5≤S+(k-1)*(q-1) := by
        have := Nat.le_mul_of_pos_right (q^5) wp
        omega
      have sq : (k-1)*(q-1) ≤ q^2 := by
        rw [pow_two]
        exact Nat.mul_le_mul (by omega) (by omega)
      have qlarge : q^4+q^2≤q^5 := by
        have sq4 := Nat.pow_le_pow_right hq.pos (by decide : 2≤4)
        have twice := Nat.mul_le_mul_right (q^4) hq.two_le
        rw [pow_succ]
        nlinarith
      have bound : q ≤ S.sqrt.sqrt := by
        rw [Nat.le_sqrt',Nat.le_sqrt', ← pow_mul]
        change q^4 ≤ S
        omega
      have qrange : q-1 ≤ S/D := (Nat.le_div_iff_mul_le pos).mpr (by omega)
      have bound' : q ≤ Min.min S.sqrt.sqrt (S/D+1) := le_min bound (by omega)
      apply List.any_eq_true.mpr
      refine ⟨q,List.mem_range.mpr (Nat.lt_succ_of_le bound'),?_⟩
      apply decide_eq_true
      change k<q ∧ q%4=1 ∧ q.minFac=q ∧ 0<S-(q-1)*D ∧ q^5*(S-(q-1)*D)≤S+(k-1)*(q-1) ∧ q^5∣S+(k-1)*(q-1)
      have ew : S-(q-1)*D=w := by omega
      rw [ew]
      exact ⟨hkq,hq4,hq.minFac_eq,wp,mul ▸ prod,mul ▸ dvd_mul_of_dvd_left (pow_dvd_pow q e5) w⟩

  let rootTest (m : ℕ) : Bool :=
    let g := m.gcd 35375166993717494840635767087951744212057570647889977422429870
    decide (m%2≠0 ∧ m%3≠0 ∧ 1<g ∧ g.minFac≠g ∧ 3 ≤ m.primeFactors.card) &&
     (List.range m.minFac).any (fun k => decide (Odd k ∧ 1<k) &&
       completionTest k (m^2) (sigmaSquare m))

  have rootTest_sound {m k q e : ℕ} (hm : 0 < m) (card : 3 ≤ m.primeFactors.card)
      (hk : 1<k) (odd : Odd k) (min : k < m.minFac) (hq : q.Prime) (q4 : q%4=1)
      (hkq : k<q) (he : e%4=1) (cm : m.Coprime q)
      (h : IsHyperperfect k (m^2*q^e)) (small : m<100000) : rootTest m = true := by
    have k3 : 3≤k := by obtain ⟨j,hj⟩ := odd; omega
    have n2 : m%2≠0 := by
      intro eq
      have := Nat.minFac_le_of_dvd (by decide : 2≤2) (Nat.dvd_of_mod_eq_zero eq)
      omega
    have n3 : m%3≠0 := by
      intro eq
      have := Nat.minFac_le_of_dvd (by decide : 2≤3) (Nat.dvd_of_mod_eq_zero eq)
      omega
    have ⟨gp,ng⟩ := roughness hm card (by omega) small
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true ⟨n2,n3,gp,(fun eq => ng (Nat.prime_def_minFac.mpr ⟨by omega,eq⟩)),card⟩, List.any_eq_true.mpr ⟨k,List.mem_range.mpr min,?_⟩⟩
    apply Bool.and_eq_true_iff.mpr
    exact ⟨decide_eq_true ⟨odd,hk⟩, sigmaSquare_spec hm ▸
      completionTest_sound (pow_pos hm _) hk hq he q4 hkq (cm.pow_left _) h⟩
  by_contra! small
  have pass := rootTest_sound hm card hk odd min hq q4 hkq he cm h (by omega)
  have z := checked (fun b => (List.range' (1000*b) 1000).any rootTest=false) (fun _ h => h) ⟨m/1000,by omega⟩
  change (List.range' (1000*(m/1000)) 1000).any rootTest=false at z
  have incl : m ∈ List.range' (1000*(m/1000)) 1000 :=
    List.mem_range'.mpr ⟨m%1000,Nat.mod_lt _ (by decide),by omega⟩
  have hit := List.any_eq_true.mpr ⟨m,incl,pass⟩
  rw [z] at hit
  contradiction
end HyperperfectCompletion

namespace OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1_H2_R2
open HyperperfectNumber ArithmeticFunction HyperperfectCompletion
open scoped ArithmeticFunction.sigma

/-- The Euler prime has exponent one. Check the unique linear candidate. -/
def H1 : Prop := ∀ m k : ℕ, 10000 ≤ m → 3 ≤ m.primeFactors.card →
    Odd k → 1 < k → k < m.minFac →
    let s := k*(σ 1 (m^2))
    let d := (k+1)*m^2-s
    let b := s+1-k
    let p := b/d
    0 < d → d ∣ b → k < p → p.Prime → m.Coprime p → p%4≠1

/-- For higher Euler exponents, division by the geometric sum gives the
single candidate power (s+(k-1)(p-1))/(s-(p-1)d). -/
def H2 : Prop := ∀ m k p : ℕ, 10000 ≤ m → 3 ≤ m.primeFactors.card →
    Odd k → 1 < k → k < m.minFac → k < p → p.Prime → p%4=1 → m.Coprime p →
    let s := k*(σ 1 (m^2))
    let d := (k+1)*m^2-s
    let w := s-(p-1)*d
    let c := s+(k-1)*(p-1)
    0 < d → 0 < w → w ∣ c → ¬ ∃ a : ℕ, c/w=p^(4*a+5)

theorem main : H1 → H2 → OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1.H2 := by
  intro h1 h2 k n odd hk hyp lower _ euler
  by_contra! many
  obtain ⟨q,hq,hq4,he,par⟩ := euler
  obtain ⟨m,mp,card,min,kq,cm,hn⟩ := euler_shape (by have:=hyp.2.1;omega) hq he par many lower
  have h := hn ▸ hyp
  have large := bound mp card hk odd min hq hq4 kq he cm h
  let S := k*(σ 1 (m^2))
  let D := (k+1)*m^2-S
  obtain ⟨pos,first,w,wp,add,power⟩ := completion (pow_pos mp _) hk hq (by omega : 0 < n.factorization q)
    (cm.pow_left 2) h
  change 0 < D at pos
  change _ → S+1-k=D*q at first
  change w+(q-1)*D=S at add
  change q^(n.factorization q)*w=S+(k-1)*(q-1) at power
  by_cases one : n.factorization q=1
  · have bq : (S+1-k)/D=q := by rw [first one, Nat.mul_div_cancel_left _ pos]
    have refuse := h1 m k large card odd hk min pos (show D ∣ S+1-k from ⟨q,first one⟩)
    change k < (S+1-k)/D → _ at refuse
    rw [bq] at refuse
    exact refuse kq hq cm hq4
  · have ew : S-(q-1)*D=w := by omega
    have refuse := h2 m k q large card odd hk min kq hq hq4 cm pos
    change 0<S-(q-1)*D → S-(q-1)*D ∣ S+(k-1)*(q-1) → ¬ ∃ a:ℕ, (S+(k-1)*(q-1))/(S-(q-1)*D)=q^(4*a+5) at refuse
    rw [ew] at refuse
    apply refuse wp ⟨q^(n.factorization q),by rw [←power,mul_comm]⟩
    refine ⟨n.factorization q/4-1,?_⟩
    rw [←power,Nat.mul_div_cancel _ wp]
    congr 1
    omega
end OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1_H2_R2
