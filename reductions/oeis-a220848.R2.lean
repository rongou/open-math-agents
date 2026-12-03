import OMAStatements.S_oeis_a220848
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
Inverse tests for A220848. The first two terms below the complete divisor product
recover the least prime factor once there are at least five divisors. Fewer
divisors give explicit cubic and quadratic tests. All smaller indices through
1024 are certified against arbitrary larger inputs.

The prefix-sum peeling, product-square identity, bounds between consecutive
powers, and increasing-divisor-count argument are adapted from @tongjingqi
in PR 103238. The inverse criteria and the finite certificate are developed here.
-/

namespace OMA.T67Third

set_option maxHeartbeats 2000000 in
lemma third_shape {n q : ℕ} (hn : 1 < n) (hq : q ∣ n) (hpq : n.minFac < q)
    (third : ∀ d : ℕ, d ∣ n → d < q → d = 1 ∨ d = n.minFac) :
    q.Prime ∨ q = n.minFac ^ 2 := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := by omega
  by_cases prime : q.Prime
  · exact Or.inl prime
  · right
    have hrp : q.minFac.Prime := Nat.minFac_prime (by omega)
    have hrlt : q.minFac < q := (Nat.not_prime_iff_minFac_lt hq2).mp prime
    have hrd : q.minFac ∣ n := (Nat.minFac_dvd q).trans hq
    have hr : q.minFac = p := (third q.minFac hrd hrlt).resolve_left hrp.ne_one
    have hpd : p ∣ q := by rw [← hr]; exact Nat.minFac_dvd q
    have hquotdiv : q / p ∣ n := (Nat.div_dvd_of_dvd hpd).trans hq
    have hqlt : q / p < q := Nat.div_lt_self (by omega) hp.one_lt
    have hlow : p ≤ q / p := by
      have hh := Nat.minFac_le_div (n := q) (by omega) prime
      simpa [hr] using hh
    have he : q / p = p := (third (q/p) hquotdiv hqlt).resolve_left (by omega)
    have eq := Nat.mul_div_cancel' hpd
    rw [he] at eq
    dsimp [p] at *
    nlinarith

set_option maxHeartbeats 2000000 in
private lemma prime_card {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  rw [hp.divisors]
  simp [hp.ne_one, Ne.symm hp.ne_one]

set_option maxHeartbeats 2000000 in
private lemma power_card {p k : ℕ} (hp : p.Prime) : (p^k).divisors.card = k+1 := by
  rw [Nat.divisors_prime_pow hp]
  simp

set_option maxHeartbeats 2000000 in
lemma third_divisor_bound {n q : ℕ} (hn : 1 < n) (hcard : 5 ≤ n.divisors.card)
    (hq : q ∣ n) (hpq : n.minFac < q)
    (third : ∀ d : ℕ, d ∣ n → d < q → d = 1 ∨ d = n.minFac) :
    2 * n.minFac * q ≤ n := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ n := Nat.minFac_dvd n
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := by omega
  have shape := third_shape hn hq hpq third
  have n_ne_q : n ≠ q := by
    intro he
    subst n
    rcases shape with hprime | hsquare
    · have hh := prime_card hprime
      omega
    · have hh := power_card (k := 2) hp
      rw [← hsquare] at hh
      omega
  have n_ne_pq : n ≠ p*q := by
    intro he
    rcases shape with hprime | hsquare
    · have hne : p ≠ q := by omega
      have cop : p.Coprime q := hp.coprime_iff_not_dvd.mpr (by
        intro h
        have h' := (Nat.dvd_prime hprime).mp h
        rcases h' with h' | h'
        · exact hp.ne_one h'
        · exact hne h')
      have hpc := cop.card_divisors_mul
      rw [prime_card hp, prime_card hprime] at hpc
      rw [he] at hcard
      omega
    · have eq : p*q = p^3 := by rw [hsquare]; ring
      have hpc := power_card (k := 3) hp
      rw [he,eq] at hcard
      omega
  by_cases pdq : p ∣ q
  · have hqmul : 2*p ≤ q := by
      obtain ⟨t,ht⟩ := pdq
      have ht2 : 2 ≤ t := by nlinarith
      nlinarith
    have quotd : n/q ∣ n := Nat.div_dvd_of_dvd hq
    have quotbig : q ≤ n/q := by
      by_contra neg
      have hsmall : n/q < q := by omega
      rcases third (n/q) quotd hsmall with h1 | h2
      · have he := Nat.mul_div_cancel' hq
        rw [h1] at he
        apply n_ne_q
        simpa using he.symm
      · have he := Nat.mul_div_cancel' hq
        rw [h2] at he
        apply n_ne_pq
        nlinarith
    have he := Nat.mul_div_cancel' hq
    nlinarith
  · have cop : p.Coprime q := hp.coprime_iff_not_dvd.mpr pdq
    have hdvd : p*q ∣ n := cop.mul_dvd_of_dvd_of_dvd hpd hq
    obtain ⟨t,ht⟩ := hdvd
    have ht2 : 2 ≤ t := by
      have prodpos : 0 < p*q := Nat.mul_pos (by omega) (by omega)
      by_contra bad
      have : t = 0 ∨ t = 1 := by omega
      rcases this with rfl | rfl
      · simp at ht; omega
      · simp at ht; exact n_ne_pq ht
    nlinarith
end OMA.T67Third

namespace OMA.T67Recovery
open Finset OMA.S_oeis_a220848

-- Prefix peeling and geometric bound from the proof in PR 103238.
private lemma peel {s : Finset ℕ} {z : ℕ} (hz : z ∈ s) (hm : ∀ x ∈ s, x ≤ z) :
    (∑ d ∈ s, ∏ e ∈ s.filter (· ≤ d), e) = (∏ e ∈ s, e) +
      ∑ d ∈ s.erase z, ∏ e ∈ (s.erase z).filter (· ≤ d), e := by
  rw [← add_sum_erase _ _ hz, filter_eq_self.mpr hm]
  congr 1
  apply sum_congr rfl
  intro d hd
  obtain ⟨hdz, hds⟩ := mem_erase.mp hd
  have hlt := lt_of_le_of_ne (hm d hds) hdz
  congr 1
  ext e
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨hes, hed⟩
    exact ⟨⟨by omega, hes⟩, hed⟩
  · tauto

private lemma geometric_tail (s : Finset ℕ) (hs : ∀ x ∈ s, 0 < x) :
    (∑ d ∈ s, ∏ e ∈ s.filter (· ≤ d), e) < 2 * (∏ e ∈ s, e) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert z s hz ih =>
    have hnot : z ∉ s := fun h => (hz z h).false
    have hmax : ∀ d ∈ insert z s, d ≤ z := by
      intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · rfl
      · exact (hz _ hd).le
    rw [peel (mem_insert_self _ _) hmax, erase_insert hnot, prod_insert hnot]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp; have := hs z (mem_insert_self _ _); omega
    · obtain ⟨x, hx⟩ := hne
      have hz2 : 2 ≤ z := by have := hs x (mem_insert_of_mem hx); have := hz x hx; omega
      have h := ih (fun x hx => hs x (mem_insert_of_mem hx))
      have := Nat.mul_le_mul_right (∏ e ∈ s, e) hz2
      omega


lemma leading_prefixes {n q : ℕ} (hn : 1 < n) (hc : 5 ≤ n.divisors.card)
    (hq : q ∣ n) (hpq : n.minFac < q)
    (third : ∀ d : ℕ, d ∣ n → d < q → d = 1 ∨ d = n.minFac) :
    let P := ∏ d ∈ n.divisors, d
    let R := a n - P - P/n
    n.minFac * P ≤ R*n^2 ∧ R*n^2 < (n.minFac+1)*P := by
  let p := n.minFac
  let z := n/p
  let w := n/q
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp2 := hp.two_le
  have pd : p ∣ n := Nat.minFac_dvd n
  have hzn : z*p = n := Nat.div_mul_cancel pd
  have hwn : w*q = n := Nat.div_mul_cancel hq
  have bound := OMA.T67Third.third_divisor_bound hn hc hq hpq third
  change 2*p*q ≤ n at bound
  have hwp : 2*p ≤ w := (Nat.le_div_iff_mul_le (by omega : 0<q)).mpr bound
  have hzpos : 0 < z := by nlinarith
  have hznlt : z < n := Nat.div_lt_self (by omega) hp2
  have hwz : w < z := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_right p h
    have h₂ : w*p < w*q := Nat.mul_lt_mul_of_pos_left hpq (by omega : 0 < w)
    omega
  let S := n.divisors.erase n
  let T := S.erase z
  let U := T.erase w
  have nmem := Nat.mem_divisors_self n (by omega)
  have zmem : z ∈ S := mem_erase.mpr ⟨hznlt.ne,Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd pd,by omega⟩⟩
  have wmem : w ∈ T := mem_erase.mpr ⟨hwz.ne,mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hq,by omega⟩⟩⟩
  have zmax (d : ℕ) (hd : d ∈ S) : d ≤ z := by
    obtain ⟨hne,hd⟩ := mem_erase.mp hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    have he := Nat.div_mul_cancel hdvd
    have hdp := Nat.pos_of_mem_divisors hd
    have hcomp : 1 < n/d := by
      by_contra! small
      interval_cases h : n/d <;> simp_all
    have hprime := Nat.minFac_le_of_dvd hcomp (Nat.div_dvd_of_dvd hdvd)
    exact (Nat.le_div_iff_mul_le (by omega : 0<p)).mpr (by nlinarith only [Nat.mul_le_mul_right d hprime, he])
  have wmax (d : ℕ) (hd : d ∈ T) : d ≤ w := by
    obtain ⟨hnez,hd⟩ := mem_erase.mp hd
    obtain ⟨hnen,hd⟩ := mem_erase.mp hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    have he := Nat.div_mul_cancel hdvd
    have hcomp : q ≤ n/d := by
      by_contra! small
      rcases third _ (Nat.div_dvd_of_dvd hdvd) small with h|h
      · rw [h,one_mul] at he; exact hnen he
      · apply hnez
        change n/d = p at h
        rw [h] at he
        exact (Nat.eq_of_mul_eq_mul_left (by omega : 0<p) (he.trans (by simpa [mul_comm] using hzn.symm)))
    exact (Nat.le_div_iff_mul_le (by omega : 0<q)).mpr (by nlinarith only [Nat.mul_le_mul_right d hcomp, he])
  let B := ∏ d ∈ S, d
  let C := ∏ d ∈ T, d
  let D := ∏ d ∈ U, d
  let E := ∑ d ∈ U, ∏ e ∈ U.filter (· ≤ d), e
  have prodN : n*B = ∏ d ∈ n.divisors, d := mul_prod_erase _ id nmem
  have prodZ : z*C = B := mul_prod_erase _ id zmem
  have prodW : w*D = C := mul_prod_erase _ id wmem
  have eSmall : E < 2*D := geometric_tail U (fun _ h => Nat.pos_of_mem_divisors
    (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase h))))
  have es : E*p < C := calc
    E*p < 2*D*p := Nat.mul_lt_mul_of_pos_right eSmall (by omega)
    _ = (2*p)*D := by ring
    _ ≤ w*D := Nat.mul_le_mul_right D hwp
    _ = C := prodW
  have hA : a n = n*B + B + C + E := by
    unfold a
    rw [peel nmem (fun d hd => Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)), ←prodN]
    change n*B + (∑ d ∈ S, ∏ e ∈ S.filter (· ≤ d), e) = _
    rw [peel zmem zmax]
    change n*B + (B + (∑ d ∈ T, ∏ e ∈ T.filter (· ≤ d), e)) = _
    rw [peel wmem wmax]
    change n*B + (B + (C+E)) = n*B + B + C + E
    omega
  dsimp only
  rw [←prodN, Nat.mul_div_cancel_left B (by omega : 0 < n), hA]
  have hr : n*B+B+C+E-n*B-B = C+E := by omega
  rw [hr]
  change p * (n*B) ≤ (C+E)*n^2 ∧ (C+E)*n^2 < (p+1)*(n*B)
  rw [←prodZ,←hzn]
  constructor
  · nlinarith only [Nat.zero_le (E*(z*p)^2)]
  · have h := Nat.mul_lt_mul_of_pos_right es (Nat.mul_pos (Nat.mul_pos hzpos hzpos) (by omega : 0<p))
    nlinarith only [h]

lemma recover_minFac {n : ℕ} (hn : 1 < n) (hc : 5 ≤ n.divisors.card) :
    let P := ∏ d ∈ n.divisors, d
    (a n - P - P/n)*n^2/P = n.minFac := by
  let p := n.minFac
  let S := (n.divisors.erase 1).erase p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have h1 : 1 ∈ n.divisors := by simp [show n ≠ 0 by omega]
  have hpd : p ∣ n := Nat.minFac_dvd n
  have hpm : p ∈ n.divisors.erase 1 := mem_erase.mpr
    ⟨hp.ne_one, Nat.mem_divisors.mpr ⟨hpd,by omega⟩⟩
  have hne : S.Nonempty := by
    apply Finset.card_pos.mp
    dsimp [S]; rw [card_erase_of_mem hpm,card_erase_of_mem h1]; omega
  let q := S.min' hne
  have hqm : q ∈ S := S.min'_mem _
  obtain ⟨hnep,hqm⟩ := mem_erase.mp hqm
  obtain ⟨hneone,hqm⟩ := mem_erase.mp hqm
  have qpos := Nat.pos_of_mem_divisors hqm
  have qd := Nat.dvd_of_mem_divisors hqm
  have pq : p < q := lt_of_le_of_ne (Nat.minFac_le_of_dvd (by omega) qd) (Ne.symm hnep)
  have third (d : ℕ) (hd : d ∣ n) (hlt : d < q) : d = 1 ∨ d = p := by
    by_contra! h
    have hm : d ∈ S := mem_erase.mpr ⟨h.2,mem_erase.mpr
      ⟨h.1,Nat.mem_divisors.mpr ⟨hd,by omega⟩⟩⟩
    exact (not_le_of_gt hlt) (S.min'_le _ hm)
  obtain ⟨lo,hi⟩ := leading_prefixes hn hc qd pq third
  exact Nat.div_eq_of_lt_le lo hi

lemma residual_value {n : ℕ} (hn : 1 < n) :
    let p := n.minFac
    let S := (n.divisors.erase n).erase (n/p)
    let P := ∏ d ∈ n.divisors, d
    a n = P + P/n + ∑ d ∈ S, ∏ e ∈ S.filter (· ≤ d), e := by
  let p := n.minFac
  let z := n/p
  let F := n.divisors.erase n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpos := hp.two_le
  have pd := Nat.minFac_dvd n
  have nmem := Nat.mem_divisors_self n (by omega)
  have zsmall : z < n := Nat.div_lt_self (by omega) hpos
  have zmem : z ∈ F := mem_erase.mpr ⟨zsmall.ne,Nat.mem_divisors.mpr
    ⟨Nat.div_dvd_of_dvd pd,by omega⟩⟩
  have zmax (d : ℕ) (hd : d ∈ F) : d ≤ z := by
    obtain ⟨hne,hd⟩ := mem_erase.mp hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    have he := Nat.div_mul_cancel hdvd
    have hdp := Nat.pos_of_mem_divisors hd
    have hcomp : 1 < n/d := by
      by_contra! small
      interval_cases h : n/d <;> simp_all
    have hprime := Nat.minFac_le_of_dvd hcomp (Nat.div_dvd_of_dvd hdvd)
    exact (Nat.le_div_iff_mul_le (by omega : 0<p)).mpr (by nlinarith only [Nat.mul_le_mul_right d hprime,he])
  let B := ∏ d ∈ F, d
  have prodN : n*B = ∏ d ∈ n.divisors, d := mul_prod_erase _ id nmem
  dsimp only
  unfold a
  rw [peel nmem (fun _ hd => Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)),←prodN,
    Nat.mul_div_cancel_left B (by omega : 0 < n)]
  change n*B + (∑ d ∈ F, ∏ e ∈ F.filter (· ≤ d), e) = _
  rw [peel zmem zmax]
  exact (Nat.add_assoc _ _ _).symm

end OMA.T67Recovery

-- Prefix estimates and ordering of divisor counts by @tongjingqi, PR 103238.
namespace OMA.T67Bounds
open Finset OMA.S_oeis_a220848

lemma product_square (n : ℕ) :
    (∏ d ∈ n.divisors, d)^2 = n^n.divisors.card := by
  have swap : (∏ d ∈ n.divisors, d) = ∏ d ∈ n.divisors, n / d := by
    simpa using (Nat.prod_divisorsAntidiagonal (n := n) (fun x _ => x)).symm.trans
      (Nat.prod_divisorsAntidiagonal' (n := n) (fun x _ => x))
  rw [pow_two]
  conv_lhs => rhs; rw [swap]
  rw [← prod_mul_distrib]
  calc
    _ = ∏ _ ∈ n.divisors, n := prod_congr rfl fun d hd =>
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    _ = _ := by simp

/-- Apart from the last prefix, each prefix product is at most half the full product. -/
private lemma prefix_bound (s : Finset ℕ) (hpos : ∀ x ∈ s, 0 < x) :
    2 * (∑ d ∈ s, ∏ e ∈ s.filter (· ≤ d), e) ≤ (s.card + 1) * (∏ e ∈ s, e) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let z := s.max' hs
  have hz : z ∈ s := s.max'_mem hs
  let f := fun d : ℕ => ∏ e ∈ s.filter (· ≤ d), e
  let B := ∏ e ∈ s, e
  have last : f z = B := by
    dsimp [f, B]
    rw [filter_eq_self.mpr (fun i hi => s.le_max' i hi)]
  have cap (d : ℕ) (hd : d ∈ s.erase z) : 2 * f d ≤ B := by
    obtain ⟨hne, hds⟩ := mem_erase.mp hd
    have hlt := lt_of_le_of_ne (s.le_max' d hds) hne
    have hz2 : 2 ≤ z := by have := hpos d hds; omega
    have sub : s.filter (· ≤ d) ⊆ s.erase z := by
      intro x hx
      obtain ⟨hxs, hxd⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨by omega, hxs⟩
    have hp := prod_dvd_prod_of_subset _ _ id sub
    have hB : 0 < ∏ e ∈ s.erase z, e := prod_pos fun e he => hpos e (mem_of_mem_erase he)
    have hle : f d ≤ ∏ e ∈ s.erase z, e := Nat.le_of_dvd hB hp
    exact (Nat.mul_le_mul hz2 hle).trans_eq (mul_prod_erase s id hz)
  change 2 * (∑ d ∈ s, f d) ≤ (s.card + 1) * B
  rw [← add_sum_erase s f hz, last, Nat.mul_add, Finset.mul_sum]
  have hc := sum_le_sum cap
  have hc' : (∑ d ∈ s.erase z, 2 * f d) ≤ (s.erase z).card * B := by simpa using hc
  have hcard := card_erase_add_one hz
  rw [← hcard]
  nlinarith only [hc']

private lemma split_last (n : ℕ) (hn : 0 < n) :
    a n = (∏ d ∈ n.divisors, d) +
      ∑ d ∈ n.divisors.erase n, ∏ e ∈ (n.divisors.erase n).filter (· ≤ d), e := by
  have htop := Nat.mem_divisors_self n hn.ne'
  unfold a
  rw [← add_sum_erase _ _ htop]
  congr 1
  · rw [filter_eq_self.mpr (fun d hd => Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd))]
  · apply sum_congr rfl
    intro d hd
    have h := mem_erase.mp hd
    have hdn : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors h.2)) h.1
    congr 1
    ext e
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨he, hed⟩
      exact ⟨⟨by omega, he⟩, hed⟩
    · tauto

private lemma power_bound (n t : ℕ) (ht : 2 ≤ t) :
    (2*n+t)^2 * n^t ≤ 4*n^2*(n+1)^t := by
  induction t, ht using Nat.le_induction with
  | base => ring_nf; omega
  | succ t ht ih =>
    have step : n*(2*n+(t+1))^2 ≤ (n+1)*(2*n+t)^2 := by
      nlinarith [Nat.mul_le_mul_left n ht, Nat.zero_le (t*t)]
    calc
      _ = (n*(2*n+(t+1))^2)*n^t := by ring
      _ ≤ ((n+1)*(2*n+t)^2)*n^t := Nat.mul_le_mul_right _ step
      _ = (n+1)*((2*n+t)^2*n^t) := by ring
      _ ≤ (n+1)*(4*n^2*(n+1)^t) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

lemma lower (n : ℕ) (hn : 1 < n) : n^n.divisors.card < (a n)^2 := by
  rw [← product_square, split_last n (by omega)]
  have hone : 1 ∈ n.divisors.erase n := by simp [hn.ne, show n ≠ 0 by omega]
  have hpos : 0 < ∑ d ∈ n.divisors.erase n, ∏ e ∈ (n.divisors.erase n).filter (· ≤ d), e := by
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨1, hone, prod_pos fun e he =>
      Nat.pos_of_mem_divisors (mem_of_mem_erase (mem_filter.mp he).1)⟩
  exact Nat.pow_lt_pow_left (by omega) (by decide)

lemma upper (n : ℕ) (hn : 0 < n) : (a n)^2 ≤ (n+1)^n.divisors.card := by
  by_cases h1 : n = 1
  · subst n; decide +kernel
  let s := n.divisors.erase n
  let B := ∏ e ∈ s, e
  let D := ∏ e ∈ n.divisors, e
  let t := n.divisors.card
  let S := ∑ d ∈ s, ∏ e ∈ s.filter (· ≤ d), e
  have htop := Nat.mem_divisors_self n hn.ne'
  have hcard : s.card + 1 = t := card_erase_add_one htop
  have hs : 1 ∈ s := by simp [s, hn.ne', Ne.symm h1]
  have ht : 2 ≤ t := by have := card_pos.mpr ⟨1, hs⟩; omega
  have hD : n*B = D := mul_prod_erase _ id htop
  have ha : a n = D + S := split_last n hn
  have hcap : 2*S ≤ t*B := by
    rw [← hcard]
    exact prefix_bound s (fun _ h => Nat.pos_of_mem_divisors (mem_of_mem_erase h))
  have hb : 2*n*a n ≤ (2*n+t)*D := by
    rw [ha, ← hD]
    nlinarith only [Nat.mul_le_mul_left n hcap]
  have hp := Nat.pow_le_pow_left hb 2
  have ps : D^2 = n^t := product_square n
  rw [Nat.mul_pow, Nat.mul_pow (2*n+t), ps] at hp
  have res := hp.trans (power_bound n t ht)
  rw [show (2*n)^2 = 4*n^2 by ring] at res
  exact Nat.le_of_mul_le_mul_left res (by positivity)

lemma increasing (m n : ℕ) (hm : 0 < m) (hmn : m < n)
    (hc : m.divisors.card ≤ n.divisors.card) : a m < a n := by
  have step := calc
    (a m)^2 ≤ (m+1)^m.divisors.card := upper m hm
    _ ≤ n^m.divisors.card := Nat.pow_le_pow_left hmn _
    _ ≤ n^n.divisors.card := Nat.pow_le_pow_right (by omega) hc
    _ < (a n)^2 := lower n (by omega)
  exact lt_of_not_ge (fun h => (not_lt_of_ge (Nat.pow_le_pow_left h 2)) step)

lemma prime_value {p : ℕ} (hp : p.Prime) : a p = 1 + p := by
  simp [a, hp.divisors, hp.one_lt.not_ge, hp.ne_one.symm, hp.one_lt.le,
    Finset.filter_insert, Finset.filter_singleton]

lemma minFac_dvd_sub_one {m : ℕ} (hm : 0 < m) : m.minFac ∣ a m - 1 := by
  let f := fun d : ℕ => ∏ e ∈ m.divisors.filter (· ≤ d), e
  have one : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr hm.ne'
  have f1 : f 1 = 1 := by
    apply prod_eq_one
    intro x hx
    obtain ⟨hx, hle⟩ := mem_filter.mp hx
    have := Nat.pos_of_mem_divisors hx
    omega
  have hdvd : m.minFac ∣ ∑ d ∈ m.divisors.erase 1, f d := by
    apply Finset.dvd_sum
    intro d hd
    obtain ⟨hd1, hdm⟩ := mem_erase.mp hd
    have := Nat.pos_of_mem_divisors hdm
    apply Finset.dvd_prod_of_mem id
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.minFac_dvd m, hm.ne'⟩,
      Nat.minFac_le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hdm)⟩
  change m.minFac ∣ (∑ d ∈ m.divisors,f d) - 1
  rw [← add_sum_erase _ _ one, f1]
  simpa using hdvd

lemma avoids_larger_prime {m n : ℕ} (hm : 0 < m) (hmn : m < n)
    (hn : n.Prime) : a m ≠ a n := by
  by_cases h1 : m = 1
  · subst m
    rw [prime_value hn, show a 1 = 1 by decide +kernel]
    omega
  intro h
  have hd := minFac_dvd_sub_one hm
  rw [h, prime_value hn] at hd
  have hd' : m.minFac ∣ n := by simpa using hd
  have hor := hn.eq_one_or_self_of_dvd _ hd'
  have hlo := (Nat.minFac_prime h1).two_le
  have hhi := Nat.minFac_le (n := m) hm
  omega

end OMA.T67Bounds

namespace OMA.T67Four

open Finset OMA.S_oeis_a220848

private lemma square_divisors {p : ℕ} (hp : p.Prime) :
    (p^2).divisors = {1, p, p^2} := by
  rw [Nat.divisors_prime_pow hp]
  norm_num [show Finset.range 3 = {0,1,2} by decide, Finset.map_insert]

private lemma square_divisors_card {p : ℕ} (hp : p.Prime) :
    (p^2).divisors.card = 3 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private lemma composite_factors {n : ℕ} (hn : 1 < n) (hc : ¬n.Prime) :
    let p := n.minFac
    let q := n/p
    p.Prime ∧ 1 < q ∧ p ≤ q ∧ q < n ∧ p*q = n ∧
      ({1,p,q,n} : Finset ℕ) ⊆ n.divisors := by
  let p := n.minFac
  let q := n/p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ n := Nat.minFac_dvd n
  have hqd : q ∣ n := Nat.div_dvd_of_dvd hpd
  have hpn : p < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun h => hc (h ▸ hp))
  have he : p*q=n := Nat.mul_div_cancel' hpd
  have hq1 : 1 < q := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  refine ⟨hp,hq1,Nat.minFac_le_of_dvd hq1 hqd,Nat.div_lt_self (by omega) hp.one_lt,he,?_⟩
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
  · exact Nat.mem_divisors.mpr ⟨hpd,by omega⟩
  · exact Nat.mem_divisors.mpr ⟨hqd,by omega⟩
  · exact Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩

private lemma card_four_of_ordered {p q n : ℕ} (hp : 1 < p) (hpq : p < q) (hqn : q < n) :
    ({1,p,q,n} : Finset ℕ).card = 4 := by
  have h₁ : (1 : ℕ) ∉ ({p,q,n} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h₂ : p ∉ ({q,n} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h₃ : q ∉ ({n} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  simp only [Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂,
    Finset.card_insert_of_notMem h₃, Finset.card_singleton]

private lemma nonprime_of_card_three_or_four {n : ℕ} (hcard : 3 ≤ n.divisors.card) :
    1 < n ∧ ¬ n.Prime := by
  have hn : 1 < n := by have := Nat.card_divisors_le_self n; omega
  refine ⟨hn,fun hp => ?_⟩
  rw [hp.divisors, Finset.card_insert_of_notMem, Finset.card_singleton] at hcard
  · omega
  · simp [hp.ne_one.symm]

/-- The divisors of an index with four divisors are its least prime factor,
the complementary factor, and the two endpoints. -/
lemma four_divisors {n : ℕ} (hcard : n.divisors.card = 4) :
    let p := n.minFac
    let q := n/p
    p.Prime ∧ p < q ∧ q < n ∧ p*q=n ∧ n.divisors = {1,p,q,n} := by
  obtain ⟨hn,hc⟩ := nonprime_of_card_three_or_four (by omega : 3 ≤ n.divisors.card)
  let p := n.minFac
  let q := n/p
  obtain ⟨hp,hq1,hpq,hqn,he,hsub⟩ := composite_factors hn hc
  change p.Prime at hp
  change p ≤ q at hpq
  change q < n at hqn
  change p*q = n at he
  change ({1,p,q,n} : Finset ℕ) ⊆ n.divisors at hsub
  have hlt : p < q := by
    by_contra! h
    have hh : q = p := by omega
    have hn' : n = p^2 := by simpa [hh, pow_two] using he.symm
    rw [hn',square_divisors_card hp] at hcard
    omega
  change p.Prime ∧ p < q ∧ q < n ∧ p*q=n ∧ n.divisors = {1,p,q,n}
  have hsize := card_four_of_ordered hp.one_lt hlt hqn
  exact ⟨hp,hlt,hqn,he,(Finset.eq_of_subset_of_card_le hsub (by omega)).symm⟩

/-- Four divisors force either the product of two distinct primes or a prime cube. -/
lemma four_divisor_shape {n : ℕ} (hcard : n.divisors.card = 4) :
    let p := n.minFac
    let q := n/p
    p.Prime ∧ p*q=n ∧ ((q.Prime ∧ p < q) ∨ q=p^2) := by
  let p := n.minFac
  let q := n/p
  obtain ⟨hp,hpq,hqn,he,hs⟩ := four_divisors hcard
  change p.Prime at hp
  change p < q at hpq
  change q < n at hqn
  change p*q = n at he
  change n.divisors = {1,p,q,n} at hs
  change p.Prime ∧ p*q=n ∧ ((q.Prime ∧ p < q) ∨ q=p^2)
  refine ⟨hp,he,?_⟩
  by_cases hq : q.Prime
  · exact Or.inl ⟨hq,hpq⟩
  · have hp1 := hp.one_lt
    obtain ⟨hqp,hq1,hr,hlt,hprod,_⟩ := composite_factors (by omega : 1 < q) hq
    let r := q/q.minFac
    have hqd : q ∣ n := ⟨p, by simpa [Nat.mul_comm] using he.symm⟩
    have hd₁ : q.minFac ∣ n := (Nat.minFac_dvd q).trans hqd
    have hd₂ : r ∣ n := (Nat.div_dvd_of_dvd (Nat.minFac_dvd q)).trans hqd
    have hn : n ≠ 0 := by omega
    have h₁ := Nat.mem_divisors.mpr ⟨hd₁,hn⟩
    have h₂ := Nat.mem_divisors.mpr ⟨hd₂,hn⟩
    rw [hs] at h₁ h₂
    simp only [Finset.mem_insert,Finset.mem_singleton] at h₁ h₂
    change q.minFac * r = q at hprod
    have hqmf : q.minFac < q := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun e => hq (e ▸ hqp))
    have hp₁ : q.minFac = p := by have := hqp.one_lt; omega
    have hp₂ : r = p := by change 1 < r at hq1; change r < q at hlt; omega
    right
    rw [hp₁,hp₂,← pow_two] at hprod
    exact hprod.symm

/-- Explicit prefix-product sum for any index with four divisors. -/
lemma value_four {n : ℕ} (hcard : n.divisors.card = 4) :
    a n = 1 + n.minFac + n + n^2 := by
  obtain ⟨hp,hpq,hqn,he,hs⟩ := four_divisors hcard
  let p := n.minFac
  let q := n/p
  change p < q at hpq
  change q < n at hqn
  change p*q = n at he
  change n.divisors = {1,p,q,n} at hs
  change a n = 1+p+n+n^2
  have hp1 : 1 < p := hp.one_lt
  have h₁ : (1 : ℕ) ∉ ({p,q,n} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h₂ : p ∉ ({q,n} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h₃ : q ∉ ({n} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have h₄ : (1 : ℕ) ∉ ({p} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have h₅ : (1 : ℕ) ∉ ({p,q} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h₆ : p ∉ ({q} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  rw [a, hs]
  simp (disch := omega) [sum_insert h₁, sum_insert h₂, sum_insert h₃,
    Finset.filter_insert, Finset.filter_singleton,
    prod_insert h₁, prod_insert h₂, prod_insert h₃, prod_insert h₄, prod_insert h₅, prod_insert h₆,
    show ¬p ≤ 1 by omega, show ¬q ≤ 1 by omega, show ¬n ≤ 1 by omega,
    show ¬q ≤ p by omega, show ¬n ≤ p by omega, show ¬n ≤ q by omega,
    show p ≤ q by omega, show p ≤ n by omega, show q ≤ n by omega,
    show 1 ≤ p by omega, show 1 ≤ q by omega, show 1 ≤ n by omega]
  nlinarith [congrArg (· * n) he]

/-- The full value recovers the four-divisor index and its first nontrivial divisor. -/
lemma invert_four {n N : ℕ} (hcard : n.divisors.card = 4) (he : a n = N) :
    N.sqrt = n ∧ N-(N.sqrt^2 + N.sqrt + 1) = n.minFac := by
  have v := value_four hcard
  have hlt := (four_divisors hcard).2.1.trans (four_divisors hcard).2.2.1
  have hs : N.sqrt = n := (Nat.eq_sqrt'.2 ⟨by omega, by nlinarith⟩).symm
  exact ⟨hs, by rw [hs]; omega⟩

/-- Exactly three divisors force a prime square and give its explicit value. -/
lemma value_three {n : ℕ} (hcard : n.divisors.card = 3) :
    let p := n.minFac
    p.Prime ∧ n = p^2 ∧ a n = 1+p+p^3 := by
  obtain ⟨hn,hc⟩ := nonprime_of_card_three_or_four (by omega : 3 ≤ n.divisors.card)
  let p := n.minFac
  let q := n/p
  obtain ⟨hp,_,hpq,hqn,he,hsub⟩ := composite_factors hn hc
  change p.Prime at hp
  change p ≤ q at hpq
  change q < n at hqn
  change ({1,p,q,n} : Finset ℕ) ⊆ n.divisors at hsub
  have hqp : q = p := by
    by_contra h
    have := card_four_of_ordered hp.one_lt (lt_of_le_of_ne hpq (Ne.symm h)) hqn
    have := Finset.card_le_card hsub
    omega
  change p*q=n at he
  have e : n = p^2 := by simpa [hqp, pow_two] using he.symm
  have hp1 : 1 < p := hp.one_lt
  have hpn : p < p^2 := by rw [pow_two]; nlinarith
  change p.Prime ∧ n = p^2 ∧ a n = 1+p+p^3
  refine ⟨hp,e,?_⟩
  rw [e, a, show (p^2).divisors = {1,p,p^2} from square_divisors hp]
  have h₁ : (1 : ℕ) ∉ ({p,p^2} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h₂ : p ∉ ({p^2} : Finset ℕ) := by simp [hpn.ne]
  have h₃ : (1 : ℕ) ∉ ({p} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  simp (disch := omega) [sum_insert h₁, sum_insert h₂, Finset.filter_insert, Finset.filter_singleton,
    prod_insert h₁, prod_insert h₂, prod_insert h₃,
    show ¬p ≤ 1 by omega, show ¬p^2 ≤ 1 by omega,
    show p ≤ p^2 by omega, show ¬p^2 ≤ p by omega, show 1 ≤ p by omega,
    show 1 ≤ p^2 by omega]
  ring

/-- The floor cube root of the value recovers the prime underlying a three-divisor index. -/
lemma invert_three {n N : ℕ} (hcard : n.divisors.card = 3) (he : a n = N) :
    let r := Nat.findGreatest (fun r : ℕ => r^3 ≤ N) N
    r = n.minFac ∧ n = r^2 ∧ N - r^3 - 1 = r := by
  obtain ⟨hp, hn, hv⟩ := value_three hcard
  let p := n.minFac
  change p.Prime at hp
  change n=p^2 at hn
  change a n=1+p+p^3 at hv
  have hN : Nat.findGreatest (fun r : ℕ => r^3 ≤ N) N = p := by
    refine Nat.findGreatest_eq_iff.mpr ⟨by omega, fun _ => by omega, ?_⟩
    intro r hpr _ hr
    have hstep : (p+1)^3 ≤ r^3 := Nat.pow_le_pow_left (by omega) 3
    have hp1 := hp.one_lt
    rw [show (p+1)^3 = p^3 + 3*p^2 + 3*p + 1 by ring] at hstep
    omega
  dsimp only
  rw [hN]
  exact ⟨rfl,hn,by omega⟩

private lemma prime_card {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  rw [hp.divisors, Finset.card_insert_of_notMem, Finset.card_singleton]
  simp [hp.ne_one.symm]

private lemma prime_product_minFac {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) : (p*q).minFac = p := by
  let r := (p*q).minFac
  have hle : r ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right _ _)
  have hg : 1 < p*q := hp.one_lt.trans_le (Nat.le_mul_of_pos_right p hq.pos)
  have hr : r.Prime := Nat.minFac_prime (by omega)
  rcases hr.dvd_mul.mp (Nat.minFac_dvd (p*q)) with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hr hp).mp h
  · have he := (Nat.prime_dvd_prime_iff_eq hr hq).mp h
    omega

/-- A value has a four-divisor preimage exactly when its square root and
residual give an ordered semiprime or a prime cube. -/
lemma four_preimage_iff (N : ℕ) :
    (∃ n : ℕ, n.divisors.card = 4 ∧ a n = N) ↔
      let r := N.sqrt
      let p := N - (r^2+r+1)
      let q := r/p
      p.Prime ∧ p*q = r ∧ ((q.Prime ∧ p < q) ∨ q = p^2) := by
  let r := N.sqrt
  let p := N - (r^2+r+1)
  let q := r/p
  change (∃ n : ℕ, n.divisors.card = 4 ∧ a n = N) ↔
    p.Prime ∧ p*q=r ∧ ((q.Prime ∧ p<q) ∨ q=p^2)
  constructor
  · rintro ⟨n,hcard,he⟩
    obtain ⟨hr,hp⟩ := invert_four hcard he
    change r = n at hr
    change p = n.minFac at hp
    dsimp only [q]
    rw [hr,hp]
    exact four_divisor_shape hcard
  · rintro ⟨hp,he,hq⟩
    have hs : r.divisors.card = 4 ∧ r.minFac = p := by
      rcases hq with ⟨hq,hpq⟩ | hq
      · rw [← he]
        exact ⟨by rw [((Nat.coprime_primes hp hq).2 hpq.ne).card_divisors_mul,
          prime_card hp, prime_card hq], prime_product_minFac hp hq hpq⟩
      · have hh : p^3 = r := by rw [← he, hq]; ring
        rw [← hh]
        exact ⟨by rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range],
          hp.pow_minFac (by decide)⟩
    refine ⟨r, hs.1, ?_⟩
    rw [value_four hs.1, hs.2]
    have hp1 := hp.one_lt
    change 1 < N - (r^2+r+1) at hp1
    change 1 + (N-(r^2+r+1)) + r + r^2 = N
    omega

end OMA.T67Four

namespace OMA.T67FiniteFinal

open OMA.S_oeis_a220848 Finset

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma finite_1024 {m n : ℕ} (hm : 0 < m) (hbound : m ≤ 1024) (hmn : m < n) :
    a m ≠ a n := by
  let rootBits := fun (c A f lo : ℕ) =>
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun low => low)
      (fun i rec low =>
        let mid := low + 2^i
        if mid^c ≤ A then rec mid else rec low) f lo

  have rootBits_spec {c A : ℕ} (f lo : ℕ) (hlo : lo^c ≤ A)
      (hhi : A < (lo+2^f)^c) : rootBits c A f lo = Nat.nthRoot c A := by
    induction f generalizing lo with
    | zero =>
      change lo = Nat.nthRoot c A
      exact (Nat.nthRoot_eq_of_le_of_lt hlo (by simpa only [pow_zero] using hhi)).symm
    | succ f ih =>
      change (if (lo + 2^f)^c ≤ A then rootBits c A f (lo+2^f)
        else rootBits c A f lo) = _
      split
      · apply ih _ (by assumption)
        simpa only [Nat.add_assoc, ← Nat.mul_two, pow_succ] using hhi
      · exact ih _ hlo (Nat.lt_of_not_ge (by assumption))

  let fastRoot := fun (c A : ℕ) =>
    if c = 0 then 1 else rootBits c A (A.log2/c+1) 0

  have fastRoot_eq (c A : ℕ) : fastRoot c A = Nat.nthRoot c A := by
    by_cases hc : c = 0
    · simp [fastRoot,hc]
    simp only [fastRoot, if_neg hc]
    apply rootBits_spec (c := c) (A := A) (A.log2/c+1) 0
    · simp [zero_pow hc]
    · rw [zero_add, ← pow_mul]
      have hf : A.log2+1 ≤ (A.log2/c+1)*c := by
        have ht := Nat.mod_add_div' A.log2 c
        have hm := Nat.mod_lt A.log2 (Nat.pos_of_ne_zero hc)
        rw [Nat.add_mul,one_mul]
        omega
      exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hf)

  let fastDivisors := fun (m : ℕ) =>
    let small := (Finset.Icc 1 m.sqrt).filter (· ∣ m)
    small ∪ small.image (m/·)

  have fastDivisors_eq (m : ℕ) : fastDivisors m = m.divisors := by
    by_cases hm : m = 0
    · subst m
      simp [fastDivisors]
    ext d
    simp only [fastDivisors,Finset.mem_union,Finset.mem_filter,Finset.mem_Icc,
      Finset.mem_image,Nat.mem_divisors]
    constructor
    · rintro (⟨_,hd⟩ | ⟨e,⟨_,he⟩,rfl⟩)
      · exact ⟨hd,hm⟩
      · exact ⟨Nat.div_dvd_of_dvd he,hm⟩
    · rintro ⟨hd,_⟩
      have hdpos := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm)
      by_cases hle : d ≤ m.sqrt
      · exact Or.inl ⟨⟨hdpos,hle⟩,hd⟩
      · right
        let e := m/d
        have hed : e ∣ m := Nat.div_dvd_of_dvd hd
        have hepos := Nat.pos_of_dvd_of_pos hed (Nat.pos_of_ne_zero hm)
        have heq : d*e = m := Nat.mul_div_cancel' hd
        have hele : e ≤ m.sqrt := by
          by_contra! h
          have bound : (m.sqrt+1)^2 ≤ m := calc
            (m.sqrt+1)^2 ≤ d*e := by
              rw [pow_two]
              exact Nat.mul_le_mul (by omega) (by omega)
            _ = m := heq
          exact (not_le_of_gt (Nat.lt_succ_sqrt' m)) bound
        exact ⟨e,⟨⟨hepos,hele⟩,hed⟩,Nat.div_div_self hd hm⟩

  let fastValue := fun (m : ℕ) =>
    ∑ d ∈ fastDivisors m, ∏ e ∈ (fastDivisors m).filter (· ≤ d), e

  have fastValue_eq (m : ℕ) : fastValue m = a m := by
    simp only [fastValue,fastDivisors_eq,a]

  let reject := fun (m c : ℕ) =>
    let A := fastValue m
    let n := fastRoot c (A^2-1)
    if n ≤ m then true else
    if c = 3 then
      let p := fastRoot 3 A
      decide (n ≠ p^2 ∨ A ≠ 1+p+p^3)
    else if c = 4 then
      let p := A-(n^2+n+1)
      decide (A.sqrt ≠ n ∨ p < 2 ∨ n % p ≠ 0 ∨ (A-1) % p ≠ 0)
    else
      let P := (n^c).sqrt
      let p := (A-P-P/n)*n^2/P
      decide (P^2 ≠ n^c ∨ p < 2 ∨ n % p ≠ 0 ∨ (A-1) % p ≠ 0)

  let rejectAll := fun (m : ℕ) =>
    (List.range (fastDivisors m).card).all fun c => if 3 ≤ c then reject m c else true

  have cube_root_three {n : ℕ} (hc : n.divisors.card = 3) :
      Nat.nthRoot 3 (a n) = n.minFac := by
    obtain ⟨hp,_,hv⟩ := OMA.T67Four.value_three hc
    apply Nat.nthRoot_eq_of_le_of_lt
    · omega
    · rw [hv, show (n.minFac+1)^3 = n.minFac^3 + 3*n.minFac^2 + 3*n.minFac + 1 by ring]
      have h := hp.one_lt
      omega

  have reject_of_all {m c : ℕ} (hc : 3 ≤ c) (hlt : c < m.divisors.card)
      (h : rejectAll m = true) : reject m c = true := by
    simp only [rejectAll,fastDivisors_eq] at h
    have hh := List.all_eq_true.mp h c (List.mem_range.mpr hlt)
    simpa only [if_pos hc] using hh

  have window_reject {m n : ℕ} (checked : rejectAll m = true) (hm : m < n)
      (hn : 1 < n) (hc : 3 ≤ n.divisors.card)
      (hlt : n.divisors.card < m.divisors.card)
      (lower : n^n.divisors.card < (a n)^2)
      (upper : (a n)^2 ≤ (n+1)^n.divisors.card)
      (prod_sq : (∏ d ∈ n.divisors, d)^2 = n^n.divisors.card)
      (fac : n.minFac ∣ a n - 1) : a m ≠ a n := by
    intro he
    let c := n.divisors.card
    have hroot : Nat.nthRoot c ((a m)^2-1) = n := by
      apply Nat.nthRoot_eq_of_le_of_lt
      · rw [he]
        exact Nat.le_sub_one_of_lt lower
      · rw [he]
        have hpos : 0 < (a n)^2 := by omega
        exact (Nat.sub_lt hpos (by decide)).trans_le upper
    have hh := reject_of_all (m:=m) (c:=c) hc hlt checked
    have hpf : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
    have hpd : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    have haf : (a n - 1) % n.minFac = 0 := Nat.mod_eq_zero_of_dvd fac
    dsimp only [reject] at hh
    rw [fastValue_eq,fastRoot_eq,hroot, if_neg (not_le_of_gt hm)] at hh
    by_cases h3 : c = 3
    · rw [if_pos h3, fastRoot_eq, he, cube_root_three h3] at hh
      obtain ⟨_,hshape,hval⟩ := OMA.T67Four.value_three h3
      exact (of_decide_eq_true hh).elim (fun h => h hshape) (fun h => h hval)
    · rw [if_neg h3] at hh
      by_cases h4 : c = 4
      · rw [if_pos h4] at hh
        have ⟨hs,hres⟩ := OMA.T67Four.invert_four h4 (rfl : a n = a n)
        rw [hs] at hres
        rw [he,hs,hres] at hh
        rcases of_decide_eq_true hh with h | h | h | h
        · exact h rfl
        · exact (not_lt_of_ge hpf) h
        · exact h hpd
        · exact h haf
      · rw [if_neg h4] at hh
        have hc5 : 5 ≤ n.divisors.card := by change 3 ≤ c at hc; omega
        have hsq : (n^c).sqrt = ∏ d ∈ n.divisors, d := by
          change (n^n.divisors.card).sqrt = _
          rw [←prod_sq, Nat.sqrt_eq']
        have hr := OMA.T67Recovery.recover_minFac hn hc5
        rw [hsq, he, hr] at hh
        rcases of_decide_eq_true hh with h | h | h | h
        · exact h prod_sq
        · exact (not_lt_of_ge hpf) h
        · exact h hpd
        · exact h haf

  have composite_count {n : ℕ} (hn : 1 < n) (hp : ¬ n.Prime) :
      3 ≤ n.divisors.card := by
    let p := n.minFac
    have hpr : p.Prime := Nat.minFac_prime (by omega)
    have hp1 : 1 < p := hpr.one_lt
    have hpn : p < n :=
      lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun h => hp (h ▸ hpr))
    have hsubset : ({1,p,n} : Finset ℕ) ⊆ n.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.minFac_dvd _,by omega⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩
    have h₁ : (1 : ℕ) ∉ ({p,n} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have h₂ : p ∉ ({n} : Finset ℕ) := by simp [hpn.ne]
    have hcard := Finset.card_le_card hsubset
    rw [Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂,
      Finset.card_singleton] at hcard
    exact hcard

  have all_larger {m n : ℕ} (checked : rejectAll m = true) (hm : 0 < m) (hmn : m < n) :
      a m ≠ a n := by
    have hn : 1 < n := by omega
    by_cases nprime : n.Prime
    · exact OMA.T67Bounds.avoids_larger_prime hm hmn nprime
    by_cases order : m.divisors.card ≤ n.divisors.card
    · exact (OMA.T67Bounds.increasing m n hm hmn order).ne
    exact window_reject checked hmn hn (composite_count hn nprime) (lt_of_not_ge order)
      (OMA.T67Bounds.lower n hn) (OMA.T67Bounds.upper n (by omega)) (OMA.T67Bounds.product_square n)
      (OMA.T67Bounds.minFac_dvd_sub_one (by omega))

  have row_0 : ∀ d : Fin 64, rejectAll (0+d.val) = true := by
    dsimp only [rejectAll, reject, fastRoot, rootBits, fastValue, fastDivisors]
    as_aux_lemma => decide +kernel
  have row_1 : ∀ d : Fin 64, rejectAll (64+d.val) = true := by
    dsimp only [rejectAll, reject, fastRoot, rootBits, fastValue, fastDivisors]
    as_aux_lemma => decide +kernel
  have row_2 : ∀ d : Fin 64, rejectAll (128+d.val) = true := by
    dsimp only [rejectAll, reject, fastRoot, rootBits, fastValue, fastDivisors]
    as_aux_lemma => decide +kernel
  have row_3 : ∀ d : Fin 64, rejectAll (192+d.val) = true := by
    dsimp only [rejectAll, reject, fastRoot, rootBits, fastValue, fastDivisors]
    as_aux_lemma => decide +kernel
  have row_4 : ∀ d : Fin 64, rejectAll (256+d.val) = true := by
    dsimp only [rejectAll, reject, fastRoot, rootBits, fastValue, fastDivisors]
    as_aux_lemma => decide +kernel
  have row_5 : ∀ d : Fin 64, rejectAll (320+d.val) = true := by
    dsimp only [rejectAll, reject, fastRoot, rootBits, fastValue, fastDivisors]
    as_aux_lemma => decide +kernel
  have row_6 : ∀ d : Fin 64, rejectAll (384+d.val) = true := by
    dsimp only [rejectAll, reject, fastRoot, rootBits, fastValue, fastDivisors]
    as_aux_lemma => decide +kernel
  have row_7 : ∀ d : Fin 64, rejectAll (448+d.val) = true := by
    dsimp only [rejectAll, reject, fastRoot, rootBits, fastValue, fastDivisors]
    as_aux_lemma => decide +kernel
  have row_8 : ∀ d : Fin 64, rejectAll (512+d.val) = true := by
    dsimp only [rejectAll, reject, fastRoot, rootBits, fastValue, fastDivisors]
    as_aux_lemma => decide +kernel
  have row_9 : ∀ d : Fin 64, rejectAll (576+d.val) = true := by
    dsimp only [rejectAll, reject, fastRoot, rootBits, fastValue, fastDivisors]
    as_aux_lemma => decide +kernel
  have row_10 : ∀ d : Fin 64, rejectAll (640+d.val) = true := by
    dsimp only [rejectAll, reject, fastRoot, rootBits, fastValue, fastDivisors]
    as_aux_lemma => decide +kernel
  have row_11 : ∀ d : Fin 64, rejectAll (704+d.val) = true := by
    dsimp only [rejectAll, reject, fastRoot, rootBits, fastValue, fastDivisors]
    as_aux_lemma => decide +kernel
  have row_12 : ∀ d : Fin 64, rejectAll (768+d.val) = true := by
    dsimp only [rejectAll, reject, fastRoot, rootBits, fastValue, fastDivisors]
    as_aux_lemma => decide +kernel
  have row_13 : ∀ d : Fin 64, rejectAll (832+d.val) = true := by
    dsimp only [rejectAll, reject, fastRoot, rootBits, fastValue, fastDivisors]
    as_aux_lemma => decide +kernel
  have row_14 : ∀ d : Fin 64, rejectAll (896+d.val) = true := by
    dsimp only [rejectAll, reject, fastRoot, rootBits, fastValue, fastDivisors]
    as_aux_lemma => decide +kernel
  have row_15 : ∀ d : Fin 64, rejectAll (960+d.val) = true := by
    dsimp only [rejectAll, reject, fastRoot, rootBits, fastValue, fastDivisors]
    as_aux_lemma => decide +kernel
  have row_end : rejectAll 1024 = true := by
    dsimp only [rejectAll, reject, fastRoot, rootBits, fastValue, fastDivisors]
    as_aux_lemma => decide +kernel
  apply all_larger _ hm hmn
  by_cases htop : m = 1024
  · simpa only [htop] using row_end
  let i := m / 64
  let d : Fin 64 := ⟨m % 64, Nat.mod_lt _ (by decide)⟩
  have hi : i < 16 := by dsimp [i]; omega
  have hsplit : m = 64*i+d.val := by dsimp [i,d]; omega
  rw [hsplit]
  interval_cases i
  · exact row_0 d
  · exact row_1 d
  · exact row_2 d
  · exact row_3 d
  · exact row_4 d
  · exact row_5 d
  · exact row_6 d
  · exact row_7 d
  · exact row_8 d
  · exact row_9 d
  · exact row_10 d
  · exact row_11 d
  · exact row_12 d
  · exact row_13 d
  · exact row_14 d
  · exact row_15 d

end OMA.T67FiniteFinal

namespace OMA.R_oeis_a220848_R2
open Finset OMA.S_oeis_a220848

def H1 : Prop :=
  ∀ m : ℕ, 1024 < m →
    let A := a m
    let p := Nat.nthRoot 3 A
    m < p^2 → p.Prime → A ≠ 1+p+p^3

def H2 : Prop :=
  ∀ m : ℕ, 1024 < m →
    let A := a m
    let n := A.sqrt
    let p := A-(n^2+n+1)
    let q := n/p
    m < n → p.Prime → p*q = n → ¬ ((q.Prime ∧ p<q) ∨ q=p^2)

def H3 : Prop :=
  ∀ m c : ℕ, 1024 < m → 5 ≤ c → c < m.divisors.card →
    let A := a m
    let n := Nat.nthRoot c (A^2-1)
    let P := (n^c).sqrt
    let p := (A-P-P/n)*n^2/P
    let S := (n.divisors.erase n).erase (n/p)
    m < n → P^2 = n^c → p.Prime → p ∣ n → p ∣ A-1 →
    n.divisors.card = c → p = n.minFac →
    A ≠ P + P/n + ∑ d ∈ S, ∏ e ∈ S.filter (· ≤ d), e

section

private lemma composite_card {n : ℕ} (hn : 1 < n) (hp : ¬ n.Prime) :
    3 ≤ n.divisors.card := by
  let p := n.minFac
  have hpr : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun h => hp (h ▸ hpr))
  have hpo := hpr.one_lt
  have sub : ({1,p,n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.minFac_dvd _,by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩
  have h := card_le_card sub
  have ha : (1 : ℕ) ≠ p := by omega
  have hb : (1 : ℕ) ≠ n := by omega
  simpa [ha,hb,hpn.ne] using h

private lemma separate {m n : ℕ} (hm : 0 < m) (hlt : m < n)
    (small : ∀ x y : ℕ, 0 < x → x ≤ 1024 → x < y → a x ≠ a y)
    (h₁ : H1) (h₂ : H2) (h₃ : H3) : a m ≠ a n := by
  by_cases sm : m ≤ 1024
  · exact small m n hm sm hlt
  have hm' : 1024 < m := by omega
  have hn : 1 < n := by omega
  by_cases prime : n.Prime
  · exact OMA.T67Bounds.avoids_larger_prime hm hlt prime
  by_cases ord : m.divisors.card ≤ n.divisors.card
  · exact (OMA.T67Bounds.increasing m n hm hlt ord).ne
  have hc := composite_card hn prime
  intro he
  by_cases c3 : n.divisors.card = 3
  · obtain ⟨hp,hnp,hv⟩ := OMA.T67Four.value_three c3
    have hi := hp.two_le
    have hroot : Nat.nthRoot 3 (a m) = n.minFac := by
      rw [he,hv]
      apply Nat.nthRoot_eq_of_le_of_lt <;> nlinarith
    have h := h₁ m hm'
    dsimp only at h
    rw [hroot,←hnp] at h
    exact h hlt hp (he.trans hv)
  by_cases c4 : n.divisors.card = 4
  · obtain ⟨hs,hp⟩ := OMA.T67Four.invert_four c4 he.symm
    have h := h₂ m hm'
    dsimp only at h
    rw [hs] at h hp
    rw [hp] at h
    exact h hlt (OMA.T67Four.four_divisor_shape c4).1 (OMA.T67Four.four_divisor_shape c4).2.1
      (OMA.T67Four.four_divisor_shape c4).2.2
  have c5 : 5 ≤ n.divisors.card := by omega
  have hroot : Nat.nthRoot n.divisors.card ((a m)^2-1) = n := by
    rw [he]
    apply Nat.nthRoot_eq_of_le_of_lt
    · have h := OMA.T67Bounds.lower n hn; omega
    · have h := OMA.T67Bounds.upper n (by omega)
      have h' := OMA.T67Bounds.lower n hn
      omega
  have hP : (n^n.divisors.card).sqrt = ∏ d ∈ n.divisors,d := by
    rw [←OMA.T67Bounds.product_square n,Nat.sqrt_eq']
  have h := h₃ m n.divisors.card hm' c5 (by omega)
  dsimp only at h
  rw [hroot,hP,he,OMA.T67Recovery.recover_minFac hn c5] at h
  exact h hlt (OMA.T67Bounds.product_square n) (Nat.minFac_prime (by omega))
    (Nat.minFac_dvd n) (OMA.T67Bounds.minFac_dvd_sub_one (by omega)) rfl rfl
    (OMA.T67Recovery.residual_value hn)

lemma necessary (injective : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a m = a n → m = n) :
    H1 ∧ H2 ∧ H3 := by
  constructor
  · intro m hm
    let p := Nat.nthRoot 3 (a m)
    change m < p^2 → p.Prime → a m ≠ 1+p+p^3
    intro hlt hp eq
    have count : (p^2).divisors.card = 3 := by
      rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    obtain ⟨hf,hs,hv⟩ := OMA.T67Four.value_three count
    have matchp : (p^2).minFac = p := by nlinarith
    rw [matchp] at hv
    exact hlt.ne (injective _ _ (by omega) (by omega) (eq.trans hv.symm))
  constructor
  · intro m hm
    let r := (a m).sqrt
    let p := a m - (r^2+r+1)
    let q := r/p
    change m < r → p.Prime → p*q = r → ¬ ((q.Prime ∧ p<q) ∨ q=p^2)
    intro hlt hp hpq hform
    obtain ⟨n,hc,he⟩ := (OMA.T67Four.four_preimage_iff (a m)).mpr ⟨hp,hpq,hform⟩
    have hs : r = n := (OMA.T67Four.invert_four hc he).1
    exact hlt.ne (hs ▸ injective _ _ (by omega) (by omega) he.symm)
  · intro m c hm hc hcm
    let A := a m
    let n := Nat.nthRoot c (A^2-1)
    let P := (n^c).sqrt
    let p := (A-P-P/n)*n^2/P
    dsimp only
    intro hlt hsq _ _ _ hcount hmin he
    change m < n at hlt
    change n.divisors.card = c at hcount
    change p = n.minFac at hmin
    have hP : P = ∏ d ∈ n.divisors,d := by
      change (n^c).sqrt = _
      rw [←hcount,←OMA.T67Bounds.product_square n,Nat.sqrt_eq']
    have hv := OMA.T67Recovery.residual_value (n := n) (by omega)
    dsimp only at hv
    change A = P + P/n + ∑ d ∈ (n.divisors.erase n).erase (n/p),
      ∏ e ∈ ((n.divisors.erase n).erase (n/p)).filter (· ≤ d), e at he
    rw [hmin,hP] at he
    exact hlt.ne (injective _ _ (by omega) (by omega) (he.trans hv.symm))

end
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a220848.main := by
  intro h₁ h₂ h₃ m n hm hn he
  have small (x y : ℕ) (hx : 0 < x) (hb : x ≤ 1024) (hy : x < y) : a x ≠ a y :=
    OMA.T67FiniteFinal.finite_1024 hx hb hy
  rcases lt_trichotomy m n with hlt|eq|hgt
  · exact False.elim (separate hm hlt small h₁ h₂ h₃ he)
  · exact eq
  · exact False.elim (separate hn hgt small h₁ h₂ h₃ he.symm)

end OMA.R_oeis_a220848_R2
