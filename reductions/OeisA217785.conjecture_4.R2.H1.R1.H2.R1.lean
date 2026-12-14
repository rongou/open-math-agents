import OMAReductions.R_OeisA217785_conjecture_4_R2_H1_R1
import Mathlib

/-!
## Wild inertia for Sun's polynomial in degree 2p−1

For p an odd prime we prove rational irreducibility and a full cycle.
An integer factorization would split 2p into factors at least three.
For a reciprocal root x, the equation is x^(2p+1) = (2p+1)x - 2p.
The product of x+1 over the roots is -p, so some x reduces to -1.
Expanding (1+t)^p at t = x²-1 shows that x t^p is p times a local unit.
Thus p divides the ramification index and the Galois group order.
A p-cycle is large enough to force primitivity and just short enough
for the multiple transitivity argument proving containment of A_n.

The hypotheses at the end isolate the remaining odd composite degrees
and the full-cycle specialization theorem shared with the first tree.
-/

/- A unit-leading divisor of X^e−1 over a commutative ring has an e-th
power relation between its leading and constant coefficients. Applied modulo
divisors of n+1 and n+2 this constrains both leading coefficients and excludes
absolute leading coefficient two. The coefficient and sparse polynomial
identities are due to @MrSeizy. -/
namespace SunResultantProof
open Polynomial OeisA217785
open private series_coeff series_sparse series_degree_le from OMAReductions.R_OeisA217785_conjecture_4_R2

theorem sunDegree (n : ℕ) : (polyS n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · simpa using series_degree_le ℤ n
  · have hc := series_coeff ℤ n n
    simp at hc
    rw [hc]
    positivity

private theorem telescope (n : ℕ) (z : ℂ) :
    (1-z) * (∑ k ∈ Finset.range (n+1), ((k:ℂ)+1)*z^k) =
      (∑ k ∈ Finset.range (n+1), z^k) - ((n:ℂ)+1)*z^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (n := n+1), Finset.sum_range_succ (n := n+1)]
    push_cast
    rw [mul_add, ih, pow_succ z (n+1)]
    ring

/-- Every complex root of Sun's polynomial lies strictly inside the unit circle. -/
theorem root_norm_lt_one (n : ℕ) (z : ℂ) (hz : aeval z (polyS n) = 0) : ‖z‖ < 1 := by
  classical
  have hz' : (∑ k ∈ Finset.range (n+1), ((k:ℂ)+1)*z^k) = 0 := by
    simpa [polyS] using hz
  have hg := telescope n z
  rw [hz', mul_zero] at hg
  have hw : (∑ k ∈ Finset.range (n+1), (((n:ℂ)+1)-(k:ℂ))*z^k) =
      ((n:ℂ)+2)*((n:ℂ)+1)*z^(n+1) := by
    calc
      _ = ∑ k ∈ Finset.range (n+1), (((n:ℂ)+2)*z^k - ((k:ℂ)+1)*z^k) := by
        apply Finset.sum_congr rfl; intros; ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hz', sub_zero, sub_eq_zero.mp hg.symm]; ring
  by_contra! H
  have hle : ‖((n:ℂ)+2)*((n:ℂ)+1)*z^(n+1)‖ ≤ ((n:ℝ)+1)^2 * ‖z‖^n := by
    rw [← hw]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _k ∈ Finset.range (n+1), ((n:ℝ)+1)*‖z‖^n := by
        apply Finset.sum_le_sum
        intro k hk
        have hkn : k ≤ n := by simpa using Finset.mem_range.mp hk
        have hh : 0 ≤ (n:ℝ)+1-k := by exact_mod_cast (show (k:ℤ) ≤ n+1 by omega) |> sub_nonneg.mpr
        have hnrm : ‖((n:ℂ)+1)-(k:ℂ)‖ = (n:ℝ)+1-k := by
          rw [show ((n:ℂ)+1)-(k:ℂ) = (( (n:ℝ)+1-k : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
        rw [norm_mul, hnrm, norm_pow]
        exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) k]) (pow_le_pow_right₀ H hkn)
          (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ = _ := by simp; ring
  have N (a : ℕ) : ‖(a : ℂ)‖ = (a:ℝ) := by simp
  rw [norm_mul, norm_mul, norm_pow, show (n:ℂ)+2 = ((n+2:ℕ):ℂ) by push_cast; rfl,
    show (n:ℂ)+1 = ((n+1:ℕ):ℂ) by push_cast; rfl, N, N, pow_succ] at hle
  push_cast at hle
  have hp : 0 < ‖z‖^n := pow_pos (by linarith) _
  have hl := mul_le_mul_of_nonneg_left H (show 0 ≤ ((n:ℝ)+2)*((n:ℝ)+1)*‖z‖^n by positivity)
  nlinarith [mul_pos (show 0 < (n:ℝ)+1 by positivity) hp]

private lemma norm_prod_lt_one (s : Multiset ℂ) (hs : s ≠ 0) (h : ∀ z ∈ s, ‖z‖ < 1) :
    ‖s.prod‖ < 1 := by
  induction s using Multiset.induction_on with
  | empty => contradiction
  | cons z t ih =>
    have hz := h z (Multiset.mem_cons_self _ _)
    have ht : ‖t.prod‖ ≤ 1 := by
      by_cases he : t = 0
      · simp [he]
      · exact (ih he (fun x hx => h x (Multiset.mem_cons_of_mem hx))).le
    rw [Multiset.prod_cons, norm_mul]
    exact (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans_lt (by simpa using hz)

private lemma c0 (n : ℕ) : (polyS n).coeff 0 = 1 := by simpa using series_coeff ℤ n 0

/-- A divisor of Sun's polynomial with unit leading coefficient is a unit.
Indeed, a nonconstant such factor would have nonzero integer constant term
of absolute value strictly less than one. -/
theorem unit_of_unit_leading (n : ℕ) {a : ℤ[X]} (ha : a ∣ polyS n) (hl : IsUnit a.leadingCoeff) :
    IsUnit a := by
  by_cases hdeg : a.natDegree = 0
  · have h : a = C a.leadingCoeff := by simpa [leadingCoeff, hdeg] using eq_C_of_natDegree_eq_zero hdeg
    rw [h]; exact isUnit_C.mpr hl
  obtain ⟨b,hb⟩ := ha
  have hunit : IsUnit (a.coeff 0) := isUnit_of_dvd_one ⟨b.coeff 0, by simpa [hb, coeff_mul] using (c0 n).symm⟩
  let j := Int.castRingHom ℂ
  let A := a.map j
  have hsplit : A.Splits := IsAlgClosed.splits _
  have had : A.natDegree = a.natDegree := natDegree_map_eq_of_injective Int.cast_injective a
  have hne : A.roots ≠ 0 := by
    intro h
    rw [← had, hsplit.natDegree_eq_card_roots, h, Multiset.card_zero] at hdeg
    contradiction
  have hsmall : ‖A.roots.prod‖ < 1 := by
    apply norm_prod_lt_one _ hne
    intro z hz
    apply root_norm_lt_one n z
    rw [hb, map_mul]
    have he := (mem_roots'.mp hz).2
    have hev : aeval z a = 0 := by simpa [A, j, IsRoot.def, eval_map, aeval_def] using he
    simp [hev]
  have habs {m : ℤ} (hm : IsUnit m) : ‖j m‖ = 1 := by
    rcases Int.isUnit_iff.mp hm with h | h <;> simp [j,h]
  have he := congrArg norm hsplit.coeff_zero_eq_leadingCoeff_mul_prod_roots
  have hlead : A.leadingCoeff = j a.leadingCoeff := leadingCoeff_map_of_injective Int.cast_injective a
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hlead, habs hl, one_mul] at he
  have hc : A.coeff 0 = j (a.coeff 0) := coeff_map ..
  rw [hc] at he
  rw [habs hunit] at he
  linarith

private theorem coeff_at (n i : ℕ) (hi : i ≤ n) : (polyS n).coeff i = i+1 := by
  simpa [hi] using series_coeff ℤ n i

private theorem lc_abs (n : ℕ) : (polyS n).leadingCoeff.natAbs = n+1 := by
  rw [leadingCoeff, sunDegree, coeff_at n n le_rfl, ← Int.natCast_succ]
  rfl

private theorem unit_constant {n : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n) : IsUnit (a.coeff 0) := by
  obtain ⟨b,h⟩ := ha
  apply isUnit_of_dvd_one
  refine ⟨b.coeff 0, ?_⟩
  simpa [h, coeff_mul] using (coeff_at n 0 (Nat.zero_le _)).symm

/-- Each prime divisor of the leading coefficient belongs to only one side of
an integral factorization. The coefficient just below the leading term is n. -/
theorem coprime_leading {n : ℕ} {a b : ℤ[X]} (hab : polyS n = a*b) :
    a.leadingCoeff.natAbs.Coprime b.leadingCoeff.natAbs := by
  by_contra h
  obtain ⟨p,hp,hpa,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  let : Fact p.Prime := ⟨hp⟩
  let j := Int.castRingHom (ZMod p)
  have drop (v : ℤ[X]) (hv : v ∣ polyS n) (hpd : p ∣ v.leadingCoeff.natAbs) :
      (v.map j).natDegree < v.natDegree := by
    have hvconst : v.natDegree ≠ 0 := by
      intro h0
      have hunit := unit_constant hv
      have hl : IsUnit v.leadingCoeff := by simpa [leadingCoeff,h0] using hunit
      exact hp.not_dvd_one ((Int.isUnit_iff_natAbs_eq.mp hl) ▸ hpd)
    have hj : j v.leadingCoeff = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      (Int.natAbs_dvd_natAbs.mp (by simpa using hpd))
    exact lt_of_le_of_ne natDegree_map_le (fun he => ((natDegree_map_eq_iff.mp he).resolve_right hvconst) hj)
  have ha := drop a ⟨b,hab⟩ hpa
  have hb := drop b ⟨a,hab.trans (mul_comm ..)⟩ hpb
  have hf : polyS n ≠ 0 := by
    intro he
    have hc := coeff_at n 0 (Nat.zero_le _)
    simp [he] at hc
  have ha0 : a ≠ 0 := fun he => hf (by simp [hab,he])
  have hb0 : b ≠ 0 := fun he => hf (by simp [hab,he])
  have hd := sunDegree n
  rw [hab, natDegree_mul ha0 hb0] at hd
  have hpn : p ∣ n+1 := by
    rw [← lc_abs, hab, leadingCoeff_mul, Int.natAbs_mul]
    exact dvd_mul_of_dvd_left hpa _
  have hnz : j (n:ℤ) ≠ 0 := by
    intro he
    have hdn : p ∣ n := Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp he)
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hdn).mpr hpn)
  have low : n-1 ≤ ((polyS n).map j).natDegree := by
    apply le_natDegree_of_ne_zero
    rw [coeff_map, coeff_at _ _ (Nat.sub_le ..)]
    have he : ((n-1 : ℕ):ℤ)+1 = n := by omega
    rwa [he]
  rw [hab, Polynomial.map_mul] at low
  have hi : (a.map j * b.map j).natDegree ≤ _ := natDegree_mul_le
  omega

private theorem two_le_leading (n : ℕ) {a : ℤ[X]} (ha : a ∣ polyS n)
    (h : 0 < a.natDegree) : 2 ≤ a.leadingCoeff.natAbs := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at h
  have hlpos := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr ha0)
  have hl1 : a.leadingCoeff.natAbs ≠ 1 := by
    intro h1
    have hu := unit_of_unit_leading n ha (Int.isUnit_iff_natAbs_eq.mpr h1)
    simp [natDegree_eq_zero_of_isUnit hu] at h
  omega

/-- Take the resultant with X^m or with 1. The answers agree whenever a
unit-leading polynomial divides their difference. -/
theorem coeff_relation {R : Type*} [CommRing R] (A : R[X]) (m : ℕ) (hm : 0 < m)
    (hl : IsUnit A.leadingCoeff) (hd : A ∣ X^m-1) :
    A.leadingCoeff^m = (-1)^(A.natDegree*m) * (A.coeff 0)^m := by
  nontriviality R
  obtain ⟨q,hq⟩ := hd
  have hM : (X^m-1 : R[X]).natDegree = m := by
    apply natDegree_eq_of_degree_eq_some
    simpa using degree_sub_eq_left_of_degree_lt (show (1 : R[X]).degree < (X^m).degree by simp [hm])
  have q0 : q ≠ 0 := by intro he; simp [hq,he] at hM; omega
  have hlead : A.leadingCoeff*q.leadingCoeff ≠ 0 := by
    intro h
    exact (leadingCoeff_ne_zero.mpr q0) ((hl.mul_right_inj).mp (h.trans (mul_zero _).symm))
  have hsum : q.natDegree + A.natDegree ≤ m := by
    rw [Nat.add_comm, ← natDegree_mul' hlead, ← hq, hM]
  have he := resultant_add_mul_right A (1:R[X]) q A.natDegree m hsum le_rfl
  rw [← hq, add_sub_cancel, resultant_X_pow_right _ _ _ le_rfl,
    resultant_one_right] at he
  exact he.symm

/-- Either arithmetic neighbor of n makes a power of X congruent to 1
modulo the whole Sun polynomial. -/
theorem divides_torsion {n e u : ℕ} (hn : e = n+1 ∨ e = n+2) (hu : u ∣ e) :
    (polyS n).map (Int.castRingHom (ZMod u)) ∣ X^e-1 := by
  have hz := (ZMod.natCast_eq_zero_iff e u).mpr hu
  have hs := series_sparse (ZMod u) n
  rcases hn with rfl | rfl
  · have h1 : (n:ZMod u)+1 = 0 := by simpa using hz
    have h2 : (n:ZMod u)+2 = 1 := by linear_combination h1
    rw [h1,h2,C_0,C_1,one_mul,zero_mul,add_zero] at hs
    refine ⟨-((1-X)^2), ?_⟩
    rw [mul_neg,mul_comm,hs]; ring
  · have h2 : (n:ZMod u)+2 = 0 := by simpa using hz
    have h1 : (n:ZMod u)+1 = -1 := by linear_combination h2
    rw [h1,h2,C_0,zero_mul,sub_zero,map_neg,C_1,neg_one_mul] at hs
    refine ⟨-((1-X)^2), ?_⟩
    rw [mul_neg,mul_comm,hs]; ring


private theorem sign_power {R : Type*} [CommRing R] (k : ℕ) :
    (-1:R)^k = 1 ∨ (-1:R)^k = -1 := by
  rcases Nat.even_or_odd k with h | h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow

/-- The residue of the e-th power of a factor's absolute leading coefficient
is the e-th power of an integer unit, for composite moduli as well as primes. -/
theorem leading_sign {n e u : ℕ} (hn : e = n+1 ∨ e = n+2) (hu : u ∣ e)
    {a : ℤ[X]} (ha : a ∣ polyS n) (hcop : a.leadingCoeff.natAbs.Coprime u) :
    (a.leadingCoeff.natAbs : ZMod u)^e = 1 ∨ (a.leadingCoeff.natAbs : ZMod u)^e = (-1)^e := by
  let j := Int.castRingHom (ZMod u)
  let A := a.map j
  nontriviality ZMod u
  have he : 0 < e := by rcases hn with rfl | rfl <;> omega
  have hv : IsUnit (a.leadingCoeff.natAbs : ZMod u) := (ZMod.isUnit_iff_coprime ..).mpr hcop
  have hab : j a.leadingCoeff = (a.leadingCoeff.natAbs : ZMod u) ∨
      j a.leadingCoeff = -(a.leadingCoeff.natAbs : ZMod u) := by
    rcases Int.natAbs_eq a.leadingCoeff with h | h
    · exact Or.inl (by simpa [j] using congrArg j h)
    · exact Or.inr (by simpa [j] using congrArg j h)
  have hl : IsUnit (j a.leadingCoeff) := hab.elim (fun h => h ▸ hv) (fun h => h ▸ hv.neg)
  have hlead : A.leadingCoeff = j a.leadingCoeff := leadingCoeff_map_of_leadingCoeff_ne_zero _ hl.ne_zero
  have hrel := coeff_relation A e he (hlead ▸ hl) ((map_dvd j ha).trans (divides_torsion hn hu))
  have hconst : A.coeff 0 = 1 ∨ A.coeff 0 = -1 := by
    change (a.map j).coeff 0 = 1 ∨ (a.map j).coeff 0 = -1
    rw [coeff_map]
    rcases Int.isUnit_iff.mp (unit_constant ha) with h | h <;> simp [h]
  rw [hlead, pow_mul, ← mul_pow] at hrel
  have hsign : (-1:ZMod u)^A.natDegree * A.coeff 0 = 1 ∨
      (-1:ZMod u)^A.natDegree * A.coeff 0 = -1 := by
    rcases sign_power (R := ZMod u) A.natDegree with h | h <;> rcases hconst with hc | hc <;> simp [h,hc]
  rcases hab with h | h
  · rw [h] at hrel
    rcases hsign with h' | h' <;> simp_all
  · rw [h] at hrel
    have heq := congrArg (fun z : ZMod u => (-1)^e * z) hrel
    rw [← mul_pow, neg_one_mul, neg_neg, ← mul_pow, neg_one_mul] at heq
    rcases hsign with h' | h' <;> simp_all

theorem leading_even {n e u : ℕ} (hn : e = n+1 ∨ e = n+2) (hu : u ∣ e) (he : Even e)
    {a : ℤ[X]} (ha : a ∣ polyS n) (hcop : a.leadingCoeff.natAbs.Coprime u) :
    (a.leadingCoeff.natAbs : ZMod u)^e = 1 := by
  simpa only [he.neg_one_pow, or_self] using leading_sign hn hu ha hcop

private theorem cancel_minFac_power {M : ℕ} (hM : 1 < M) {x : ZMod M.minFac}
    (hx : x^M = 1) : x = 1 := by
  let q := M.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  let : Fact q.Prime := ⟨hq⟩
  change (x : ZMod q) = 1
  have hne : x ≠ 0 := by intro he; rw [he, zero_pow (by omega : M ≠ 0)] at hx; exact zero_ne_one hx
  have hco : M.Coprime (q-1) := Nat.coprime_of_lt_minFac (by have := hq.two_le; omega)
    (by change q-1<q; have := hq.two_le; omega)
  have ho := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx)
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne))
  change orderOf x ∣ M.gcd (q-1) at ho
  rw [hco.gcd_eq_one] at ho
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp ho)

/-- Every factor's leading coefficient is ±1 modulo the smallest prime
dividing n+2. -/
theorem next_minFac {n : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n) :
    (a.leadingCoeff.natAbs : ZMod (n+2).minFac) = 1 ∨
      (a.leadingCoeff.natAbs : ZMod (n+2).minFac) = -1 := by
  obtain ⟨b,h⟩ := ha
  have hprod : a.leadingCoeff.natAbs*b.leadingCoeff.natAbs = n+1 := by rw [← lc_abs n,h,leadingCoeff_mul,Int.natAbs_mul]
  have hdiv : a.leadingCoeff.natAbs ∣ n+1 := ⟨_,hprod.symm⟩
  have hc : (n+1).Coprime (n+2) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hq := Nat.minFac_dvd (n+2)
  have hpow := leading_sign (Or.inr rfl) hq (show a ∣ polyS n from ⟨b,h⟩)
    ((hc.coprime_dvd_left hdiv).coprime_dvd_right hq)
  rcases hpow with hh | hh
  · left; exact cancel_minFac_power (by omega) hh
  · right
    have hz : (-(a.leadingCoeff.natAbs : ZMod (n+2).minFac))^(n+2) = 1 := by
      rw [neg_eq_neg_one_mul, mul_pow,hh, ← mul_pow]; simp
    have := cancel_minFac_power (by omega) hz
    exact neg_eq_iff_eq_neg.mp this

private theorem three_of_two_sq {q : ℕ} (hq : q.Prime) (h : (2 : ZMod q)^2 = 1) : q = 3 := by
  have hz : (3:ZMod q) = 0 := by linear_combination h
  have hd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using hz)
  exact ((Nat.prime_three.dvd_iff_eq hq.ne_one).mp hd).symm

/-- No factor of positive degree can have absolute leading coefficient two
when its complementary factor also has positive degree. -/
theorem no_two {n : ℕ} {a b : ℤ[X]} (hab : polyS n = a*b) (hb : 0 < b.natDegree) :
    a.leadingCoeff.natAbs ≠ 2 := by
  intro he
  let B := b.leadingCoeff.natAbs
  have hB : 2 ≤ B := two_le_leading n ⟨a,hab.trans (mul_comm ..)⟩ hb
  have hn : n+1 = 2*B := by rw [← lc_abs n,hab,leadingCoeff_mul,Int.natAbs_mul,he]
  have hco : a.leadingCoeff.natAbs.Coprime B := coprime_leading hab
  have hp : B.minFac.Prime := Nat.minFac_prime (by omega)
  have hd := Nat.minFac_dvd B
  have hdN : B.minFac ∣ n+1 := hn ▸ dvd_mul_of_dvd_right hd 2
  have heven : Even (n+1) := hn ▸ even_two_mul _
  have hh := leading_even (Or.inl rfl) hdN heven
    (show a ∣ polyS n from ⟨b,hab⟩) (hco.coprime_dvd_right hd)
  rw [he,hn,pow_mul] at hh
  have h3 := three_of_two_sq hp (cancel_minFac_power (by omega) (by simpa using hh))
  have hs := next_minFac (show a ∣ polyS n from ⟨b,hab⟩)
  rw [he] at hs
  have hp' : (n+2).minFac.Prime := Nat.minFac_prime (by omega)
  have h3' := three_of_two_sq hp' (by rcases hs with h | h <;> norm_cast at h <;> simp [h])
  rw [h3] at hd
  have h3N : 3 ∣ n+1 := hn ▸ dvd_mul_of_dvd_right hd 2
  have h3N' := Nat.minFac_dvd (n+2)
  rw [h3'] at h3N'
  exact Nat.prime_three.not_dvd_one ((Nat.dvd_add_iff_right h3N).mpr h3N')

lemma rational_twice {n p : ℕ} (hn : 4 ≤ n) (hp : p.Prime) (he : n+1 = 2*p) :
    Irreducible ((polyS n).map (Int.castRingHom ℚ)) := by
  let f := polyS n
  have hd : f.natDegree = n := sunDegree n
  have hc : f.coeff 0 = 1 := by simpa [f] using series_coeff ℤ n 0
  have hunit (a : ℤ[X]) (ha : a ∣ f) (h : a.natDegree = 0) : IsUnit a := by
    obtain ⟨b,hb⟩ := ha
    rw [eq_C_of_natDegree_eq_zero h]
    apply isUnit_C.mpr
    exact isUnit_of_dvd_one ⟨b.coeff 0, by simpa [hb,coeff_mul] using hc.symm⟩
  have hprim : f.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro r hr
    exact isUnit_C.mp (hunit _ hr (natDegree_C _))
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp
  refine ⟨fun hu => (show 0 < n by omega).ne' (hd ▸ natDegree_eq_zero_of_isUnit hu), ?_⟩
  intro a b hab
  by_contra! hu
  have ha := Nat.pos_of_ne_zero (fun h => hu.1 (hunit a ⟨b,hab⟩ h))
  have hb := Nat.pos_of_ne_zero (fun h => hu.2 (hunit b ⟨a,hab.trans (mul_comm ..)⟩ h))
  have hab' : polyS n = b*a := hab.trans (mul_comm ..)
  have hA := two_le_leading n (a := a) ⟨b,hab⟩ ha
  have hB := two_le_leading n (a := b) ⟨a,hab'⟩ hb
  have hna := no_two (n := n) hab hb
  have hnb := no_two hab' ha
  have hprod : a.leadingCoeff.natAbs * b.leadingCoeff.natAbs = 2*p := by
    rw [← Int.natAbs_mul, ← leadingCoeff_mul, ← hab]
    exact (lc_abs n).trans he
  have hdiv : p ∣ a.leadingCoeff.natAbs * b.leadingCoeff.natAbs := hprod ▸ dvd_mul_left _ _
  rcases hp.dvd_mul.mp hdiv with h | h
  · have := Nat.le_of_dvd (by omega) h
    nlinarith [show 3 ≤ b.leadingCoeff.natAbs by omega]
  · have := Nat.le_of_dvd (by omega) h
    nlinarith [show 3 ≤ a.leadingCoeff.natAbs by omega]
end SunResultantProof

/- The reciprocal trinomial has a wild branch at -1. -/
namespace SunWild
open NumberField Finset

lemma expand_prime {R : Type} [CommRing R] {p : ℕ} (hp : p.Prime) (t : R) :
    ∃ d : R, (t+1)^p = t^p + 1 + p*t*d := by
  let b (k : ℕ) := p.choose (k+1) / p
  refine ⟨∑ k ∈ range (p-1), t^k * (b k : R), ?_⟩
  have h : (p : R)*t*(∑ k ∈ range (p-1), t^k * (b k : R)) =
      ∑ k ∈ range (p-1), t^(k+1) * (p.choose (k+1) : R) := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    have hd : p*b k = p.choose (k+1) :=
      Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) (by omega))
    rw [← hd, Nat.cast_mul, pow_succ]
    ring
  rw [h, add_pow, sum_range_succ]
  simp only [one_pow,mul_one,Nat.choose_self,Nat.cast_one]
  have hh := sum_range_succ' (fun k => t^k * (p.choose k : R)) (p-1)
  rw [Nat.sub_add_cancel hp.pos] at hh
  rw [hh]
  simp only [pow_zero,Nat.choose_zero_right,Nat.cast_one]
  ring

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- An exact p-th power up to a local unit forces p to divide inertia. -/
lemma wild_index {p : ℕ} [hp : Fact p.Prime] (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (x y z : 𝓞 L)
    (hx : x ∉ Q) (hz : z ∉ Q) (he : x*y^p = p*z) :
    p ∣ Nat.card Gal(L/ℚ) := by
  let P := Ideal.span {(p : ℤ)}
  let : Field (ℤ ⧸ P) := Ideal.Quotient.field _
  let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field _
  have hmap : P.map (algebraMap ℤ (𝓞 L)) = Ideal.span {(p : 𝓞 L)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have hne : P.map (algebraMap ℤ (𝓞 L)) ≠ ⊥ := by
    rw [hmap]; simpa using hp.out.ne_zero
  have hq : Prime Q := Ideal.prime_of_isPrime (by
    intro h
    exact hne (bot_unique (h ▸ (Ideal.map_le_iff_le_comap.mpr (le_of_eq (Q.over_def P)) :
      P.map (algebraMap ℤ (𝓞 L)) ≤ Q)))) hQ.isPrime
  have hu (a : 𝓞 L) (ha : a ∉ Q) : emultiplicity Q (Ideal.span {a}) = 0 := by
    rwa [emultiplicity_eq_zero, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  have hm := congrArg (fun a : 𝓞 L => emultiplicity Q (Ideal.span {a})) he
  simp only [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow,
    emultiplicity_mul hq, emultiplicity_pow hq, hu x hx, hu z hz, zero_add, add_zero] at hm
  apply dvd_trans _ (Subgroup.card_subgroup_dvd_card (Q.inertia Gal(L/ℚ)))
  rw [Ideal.card_inertia_eq_ramificationIdxIn P Q,
    Ideal.ramificationIdxIn_eq_ramificationIdx P Q Gal(L/ℚ),
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity P Q hne, hmap]
  rw [hmap] at hne
  rw [(FiniteMultiplicity.of_prime_left hq hne).emultiplicity_eq_multiplicity] at hm
  have ht := congrArg ENat.toNat hm
  rw [ENat.toNat_mul, ENat.toNat_natCast, ENat.toNat_natCast] at ht
  exact ⟨_,ht.symm⟩

lemma wild_card {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (x : 𝓞 L) (hx : x+1 ∈ Q) (he : x^(2*p+1) = (2*p+1 : 𝓞 L)*x-2*p) :
    p ∣ Nat.card Gal(L/ℚ) := by
  let t := x^2-1
  obtain ⟨d,hd⟩ := expand_prime hp.out t
  rw [show t+1 = x^2 by unfold t; ring, ← pow_mul] at hd
  let z := 2*(x-1)-x*t*d
  have eq : x*t^p = p*z := by
    rw [pow_succ] at he
    unfold z
    linear_combination he - x * hd
  have h2 : (2 : 𝓞 L) ∉ Q := by
    intro h
    have ha := (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) (2 : ℤ)).mpr (by simpa using h)
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp2 (by exact_mod_cast Ideal.mem_span_singleton.mp ha)
  apply wild_index Q x t z _ _ eq
  · intro h
    exact hQ.isPrime.one_notMem (by simpa using Q.sub_mem hx h)
  · intro hz
    have ht : t ∈ Q := by
      rw [show t = (x-1)*(x+1) by unfold t; ring]
      exact Q.mul_mem_left _ hx
    have hh : 2*(x-1) ∈ Q := by
      simpa [z] using Q.add_mem hz (Q.mul_mem_right d (Q.mul_mem_left x ht))
    have h1 := (hQ.isPrime.mem_or_mem hh).resolve_left h2
    exact h2 (by convert Q.sub_mem hx h1 using 1; ring)
end SunWild

/- A reciprocal root reduces to -1 at a prime above p. -/
namespace SunWild
open Polynomial NumberField OeisA217785 Finset
open private series_sparse from OMAReductions.R_OeisA217785_conjecture_4_R2

lemma split_eval {L : Type} [Field L] [Algebra ℚ L] {f : ℚ[X]} (hs : f.Separable)
    (hsp : (f.map (algebraMap ℚ L)).Splits) (a : L) :
    aeval a f = (f.map (algebraMap ℚ L)).leadingCoeff * ∏ i : f.rootSet L, (a - i.val) := by
  classical
  rw [aeval_def, ← eval_map, hsp.eval_eq_prod_roots]
  congr 1
  rw [← Finset.prod_subtype (f.aroots L).toFinset
    (show ∀ i, i ∈ (f.aroots L).toFinset ↔ i ∈ f.rootSet L by simp [rootSet_def]) (fun i => a - i)]
  rw [Finset.prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (show (f.aroots L).Nodup from nodup_roots hs.map)]

lemma integral_recip {L : Type} [Field L] (x : L) {N : ℕ} (hn : 0 < N)
    (hx : x^(N+1) = ((N : L)+1)*x - N) : IsIntegral ℤ x := by
  let g : ℤ[X] := C ((N : ℤ)+1) * X - C (N : ℤ)
  have hd : g.degree < ↑(N+1) := by
    apply degree_le_natDegree.trans_lt
    suffices g.natDegree ≤ 1 by exact_mod_cast (show g.natDegree < N+1 by omega)
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans natDegree_X.le
    · simp
  refine ⟨_, monic_X_pow_sub hd, ?_⟩
  simp [g,hx]

lemma zero_value {L : Type} [Field L] [CharZero L] (n : ℕ) :
    aeval (0 : L) ((polyS n).map (Int.castRingHom ℚ)) = 1 := by
  have h := congrArg (aeval (0 : L)) (series_sparse ℚ n)
  simpa using h

lemma recip_eq {L : Type} [Field L] [CharZero L] {n : ℕ} (r : L)
    (hr : aeval r ((polyS n).map (Int.castRingHom ℚ)) = 0) :
    r⁻¹^(n+2) = (((n+1 : ℕ) : L)+1)*r⁻¹ - ((n+1 : ℕ) : L) := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact one_ne_zero ((zero_value n).symm.trans hr)
  have hv := congrArg (aeval r) (series_sparse ℚ n)
  simp only [map_mul, hr, mul_zero, map_add, map_sub, map_one, map_pow, aeval_X,
    map_ofNat, map_natCast] at hv
  rw [inv_pow]
  apply mul_left_cancel₀ (pow_ne_zero (n+2) hr0)
  rw [mul_inv_cancel₀ (pow_ne_zero _ hr0)]
  push_cast
  simp only [pow_succ] at hv ⊢
  field_simp
  linear_combination -hv

lemma minus_value {L : Type} [Field L] [CharZero L] {n p : ℕ} (he : n+1 = 2*p) :
    aeval (-1 : L) ((polyS n).map (Int.castRingHom ℚ)) = -(p : L) := by
  have hv := congrArg (aeval (-1 : L)) (series_sparse ℚ n)
  have h : Even (n+1) := he ▸ even_two_mul _
  have ho : Odd (n+2) := h.add_one
  simp only [map_mul, map_add, map_sub, map_one, map_pow, aeval_X, map_ofNat,
    map_natCast, h.neg_one_pow, ho.neg_one_pow] at hv
  have hn : (n : L)+1 = 2*p := by exact_mod_cast he
  linear_combination hv / 4 - hn / 2

lemma recip_prod {L : Type} [Field L] [CharZero L] {n p : ℕ} (he : n+1 = 2*p) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    f.Separable → (f.map (algebraMap ℚ L)).Splits →
    (∏ i : f.rootSet L, (i.val⁻¹ + 1)) = -(p : L) := by
  classical
  intro f hs hsp
  have hz : aeval (0 : L) f = 1 := zero_value n
  have hm : aeval (-1 : L) f = -(p : L) := minus_value he
  have hv (i : f.rootSet L) : (i.val⁻¹ + 1) * (0 - i.val) = -1 - i.val := by
    have hi : i.val ≠ 0 := by
      intro hi
      have ht := (mem_rootSet.mp i.prop).2
      rw [hi, hz] at ht
      exact one_ne_zero ht
    field_simp
    ring
  rw [split_eval hs hsp] at hz hm
  have ht := congrArg (fun t => (∏ i : f.rootSet L, (i.val⁻¹ + 1)) * t) hz
  rw [mul_one, mul_left_comm (∏ i : f.rootSet L, (i.val⁻¹ + 1)), ← prod_mul_distrib] at ht
  simp_rw [hv] at ht
  exact ht.symm.trans hm

lemma prime_divides {n p : ℕ} (hn : 4 ≤ n) (hp : p.Prime) (he : n+1 = 2*p)
    (hs : ((polyS n).map (Int.castRingHom ℚ)).Separable) :
    p ∣ Nat.card ((polyS n).map (Int.castRingHom ℚ)).Gal := by
  classical
  let f := (polyS n).map (Int.castRingHom ℚ)
  let L := f.SplittingField
  let A := f.rootSet L
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  have hroot (i : A) := recip_eq (n := n) i.val (mem_rootSet.mp i.prop).2
  let x (i : A) : 𝓞 L := ⟨i.val⁻¹, integral_recip _ (Nat.succ_pos n) (hroot i)⟩
  have hprod : (∏ i : A, (x i+1)) = -(p : 𝓞 L) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_prod,map_neg,map_natCast]
    simp only [map_add,map_one]
    exact recip_prod he hs (SplittingField.splits f)
  have hm : (∏ i : A, (x i+1)) ∈ Q := by
    rw [hprod]
    apply Q.neg_mem
    simpa using (Ideal.mem_of_liesOver Q P (p : ℤ)).mp (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hm
  apply wild_card (p := p) (by omega) Q (x i) hi
  apply FaithfulSMul.algebraMap_injective (𝓞 L) L
  rw [map_pow,map_sub,map_mul,map_add,map_mul,map_natCast,map_one,map_ofNat]
  have hv := hroot i
  rw [show n+2 = 2*p+1 by omega,he, Nat.cast_mul, Nat.cast_ofNat] at hv
  exact hv
end SunWild

/- A transitive group of degree less than twice a prime divisor of its order
is primitive. Apply this to the period of a block through a moved point. -/
namespace SunWild
open MulAction Equiv Equiv.Perm
open scoped Pointwise

lemma orbit_bound {G X : Type} [Group G] [MulAction G X] [Finite X]
    (g : G) {p : ℕ} (hp : p.Prime) (hg : orderOf g = p) (x : X)
    (hx : g • x ≠ x) : p ≤ (orbit G x).ncard := by
  classical
  let := Fintype.ofFinite (orbit (Subgroup.zpowers g) x)
  have h := period_dvd_orderOf g x
  rw [hg] at h
  have he : period g x = p := (hp.eq_one_or_self_of_dvd _ h).resolve_left (by
    intro h1
    apply hx; simpa using (pow_smul_eq_iff_period_dvd.mpr (by rw [h1]) :
      g ^ 1 • x = x))
  rw [period_eq_minimalPeriod, minimalPeriod_eq_card, Set.fintypeCard_eq_ncard] at he
  rw [← he]
  refine Set.ncard_le_ncard ?_
  rintro y ⟨s,rfl⟩
  exact ⟨s.val,rfl⟩

lemma primitive_large {G A : Type} [Group G] [Finite A] [MulAction G A]
    [IsPretransitive G A] (g : G) {p : ℕ} (hp : p.Prime) (hg : orderOf g = p)
    (hn : Nat.card A < 2*p) (x : A) (hx : g • x ≠ x) : IsPreprimitive G A := by
  apply IsPreprimitive.of_isTrivialBlock_base x
  intro B hB hb
  by_cases hs : g • B = B
  · right
    let s : stabilizer G B := ⟨g,hs⟩
    have ho : orderOf s = p := (orderOf_injective (stabilizer G B).subtype
      (stabilizer G B).subtype_injective s).symm.trans hg
    have hk := orbit_bound s hp ho x hx
    rw [hb.orbit_stabilizer_eq hB] at hk
    exact hb.eq_univ_of_card_lt (by omega)
  · left
    have hk := orbit_bound g hp hg B hs
    exact hb.subsingleton_of_card_lt (by omega)
end SunWild

/- Short prime cycles in a primitive permutation group. -/
namespace SunCycles
open MulAction Equiv Equiv.Perm
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)}

/-- A sufficiently transitive group contains the conjugate by any permutation
of any of its elements whose support is small enough. -/
lemma conjugate_mem {g : Perm A} (hg : g ∈ G)
    (hm : IsMultiplyPretransitive G A g.support.card) (s : Perm A) :
    s * g * s⁻¹ ∈ G := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe g.support)).symm
  let x := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ g.support))
  obtain ⟨h,he⟩ := exists_smul_eq G x (s • x)
  have hd : Disjoint (s⁻¹ * h.val) g := by
    intro a
    by_cases ha : g a = a
    · exact Or.inr ha
    left
    obtain ⟨i,hi⟩ := e.surjective ⟨a,mem_support.mpr ha⟩
    have hxi : x i = a := congrArg Subtype.val hi
    have hh : h.val (x i) = s (x i) :=
      congrArg (fun t : Fin g.support.card ↪ A => t i) he
    rw [mul_apply, ← hxi, hh]
    exact s.symm_apply_apply _
  have eq : s * g * s⁻¹ = h.val * g * h.val⁻¹ := by
    have hh := hd.commute.eq
    calc
      _ = s * (g * (s⁻¹ * h.val)) * h.val⁻¹ := by group
      _ = _ := by rw [← hh]; group
  rw [eq]
  exact G.mul_mem (G.mul_mem h.prop hg) (G.inv_mem h.prop)

lemma short_cycle {g : Perm A} (hG : IsPreprimitive G A) (hg : g ∈ G) (hc : g.IsCycle)
    (hp : g.support.card.Prime) (hs : 2 * g.support.card ≤ Nat.card A + 1) :
    alternatingGroup A ≤ G := by
  classical
  have hp2 := hp.two_le
  let k := Nat.card A - g.support.card - 1
  have hk : k + 1 + g.support.card = Nat.card A := by unfold k; omega
  have hm : IsMultiplyPretransitive G A (k+2) := by
    suffices IsMultiplyPreprimitive G A (k+2) from
      IsMultiplyPreprimitive.isMultiplyPretransitive ..
    apply hG.isMultiplyPreprimitive (s := (g.supportᶜ : Set A))
    · apply Nat.add_left_cancel (n := g.support.card)
      rw [← Set.ncard_coe_finset, Set.ncard_add_ncard_compl, Set.ncard_coe_finset]
      omega
    · omega
    have := isPretransitive_of_isCycle_mem hc hg
    apply IsPreprimitive.of_prime_card
    convert! hp
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply congr_arg
    ext x
    simp [SubMulAction.mem_ofFixingSubgroup_iff]
  have ht : IsMultiplyPretransitive G A g.support.card :=
    isMultiplyPretransitive_of_le (n := k+2) (by omega) (by omega)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hp.pos
  obtain ⟨b, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show g.support.card < (Finset.univ : Finset A).card by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; omega)
  have hb' := notMem_support.mp hb.2
  have hcj := G.mul_mem (conjugate_mem hg ht (swap b a)) (G.inv_mem hg)
  rw [swap_inv, mul_assoc _ g (swap b a), mul_swap_eq_swap_mul, hb', ← mul_assoc, mul_inv_cancel_right] at hcj
  apply alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG _ hcj
  apply isThreeCycle_swap_mul_swap_same
  · exact fun h => hb.2 (h.symm ▸ ha)
  · exact fun h => hb.2 (h.symm ▸ apply_mem_support.mpr ha)
  · exact (mem_support.mp ha).symm
end SunCycles

/- From a short cycle and the sign character to the required action. -/
namespace SunCycles
open MulAction Equiv Equiv.Perm Polynomial
variable {A : Type} [Fintype A] [DecidableEq A]

lemma full_cycle {G : Subgroup (Perm A)} (ha : alternatingGroup A ≤ G)
    (hn : 2 ≤ Fintype.card A) (hs : Even (Fintype.card A) → ¬ G ≤ alternatingGroup A) :
    ∃ g ∈ G, g.IsCycleOn (Finset.univ : Finset A) := by
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨g,hg,_⟩ := Finset.exists_cycleOn (Finset.univ : Finset A)
  refine ⟨g, ?_, hg⟩
  by_cases he : Even (Fintype.card A)
  · by_cases h : g ∈ alternatingGroup A
    · exact ha h
    obtain ⟨s,hs',ho⟩ := Set.not_subset.mp (hs he)
    have hm : s⁻¹ * g ∈ alternatingGroup A := by
      rw [Subgroup.mul_mem_iff_of_index_two alternatingGroup.index_eq_two,
        Subgroup.inv_mem_iff]
      exact iff_of_false ho h
    exact (G.mul_mem_cancel_left (G.inv_mem hs')).mp (ha hm)
  · have hnt : (↑(Finset.univ : Finset A) : Set A).Nontrivial := by
      simpa using (Set.nontrivial_univ (α := A))
    have hm (a : A) : g a ≠ a := hg.apply_ne hnt (Finset.mem_univ _)
    have hc : g.IsCycle := by
      obtain ⟨a⟩ := (inferInstance : Nonempty A)
      exact ⟨a,hm a,fun b _ => hg.2 (Finset.mem_univ a) (Finset.mem_univ b)⟩
    have hsup : g.support = Finset.univ :=
      Finset.eq_univ_of_forall fun a => mem_support.mpr (hm a)
    apply ha
    rw [mem_alternatingGroup, hc.sign, hsup, Finset.card_univ,
      (Nat.not_even_iff_odd.mp he).neg_one_pow, neg_neg]

omit [DecidableEq A] in
lemma lift_cycle {B : Type} [Group B] [MulAction B A] {g : Perm A}
    (hg : g ∈ (MulAction.toPermHom B A).range) (hc : g.IsCycleOn (Finset.univ : Finset A)) :
    ∃ σ : B, ∀ x y : A, ∃ j : ℕ, (σ ^ j) • x = y := by
  obtain ⟨σ,rfl⟩ := hg
  refine ⟨σ, fun x y => ?_⟩
  obtain ⟨j, _, hj⟩ := hc.exists_pow_eq (Finset.mem_univ x) (Finset.mem_univ y)
  rw [← map_pow] at hj
  exact ⟨j,hj⟩

end SunCycles

/- Full cycles in degree 2p-1. -/
namespace SunWild
open Polynomial OeisA217785 MulAction Equiv Equiv.Perm

/-- In degree 2p−1 a transitive Galois group of order divisible by p
contains the alternating group, hence a full cycle. -/
lemma group_cycle (f : ℚ[X]) (hi : Irreducible f) {p : ℕ} (hp : p.Prime)
    (he : f.natDegree + 1 = 2*p) (hd : p ∣ Nat.card f.Gal) :
    ∃ σ : f.Gal, ∀ x y : f.rootSet f.SplittingField, ∃ j : ℕ, (σ ^ j) • x = y := by
  classical
  let A := f.rootSet f.SplittingField
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ,hσ⟩ := exists_prime_orderOf_dvd_card' p hd
  let rep := MulAction.toPermHom f.Gal A
  have hrep : Function.Injective rep := by
    rw [injective_iff_map_eq_one]
    intro g heq
    ext (x hx)
    exact congrArg Subtype.val (Equiv.Perm.ext_iff.mp heq ⟨x,hx⟩)
  let π := rep σ
  let G := rep.range
  have hord : orderOf π = p := (orderOf_injective rep hrep σ).trans hσ
  have hc : Fintype.card A = f.natDegree :=
    card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)
  have hcy : π.IsCycle := isCycle_of_prime_order' (hord.symm ▸ hp) (by omega)
  have hmem : π ∈ G := ⟨σ,rfl⟩
  have hsize : π.support.card = p := hcy.orderOf.symm.trans hord
  have hcard : Nat.card A = f.natDegree := (Nat.card_eq_fintype_card).trans hc
  have : IsPretransitive G A := by
    constructor
    intro i j
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    let : IsGalois ℚ f.SplittingField := IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hi.separable
    have hxi := minpoly.eq_of_irreducible hi (mem_rootSet.mp i.prop).2
    have hxj := minpoly.eq_of_irreducible hi (mem_rootSet.mp j.prop).2
    obtain ⟨τ,hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit f.SplittingField).mp (hxj.symm.trans hxi)
    exact ⟨⟨rep τ,τ,rfl⟩,Subtype.ext hτ⟩
  have hprim : IsPreprimitive G A := by
    obtain ⟨x,hx,_⟩ := hcy
    let g : G := ⟨π,hmem⟩
    have ho : orderOf g = p := (orderOf_injective G.subtype G.subtype_injective g).symm.trans hord
    exact primitive_large g hp ho (by omega) x hx
  have ha : alternatingGroup A ≤ G := SunCycles.short_cycle hprim hmem hcy
    (hsize.symm ▸ hp) (by omega)
  have := hp.two_le
  obtain ⟨τ,ht,htc⟩ := SunCycles.full_cycle ha (by omega) (by
    rintro ⟨k,hk⟩
    omega)
  exact SunCycles.lift_cycle ht htc

theorem twice_prime_cycle {n p : ℕ} (hn : 4 ≤ n) (hp : p.Prime) (he : n+1 = 2*p) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    ∃ σ : f.Gal, ∀ x y : f.rootSet f.SplittingField, ∃ j : ℕ, (σ ^ j) • x = y := by
  intro f
  have hi := SunResultantProof.rational_twice hn hp he
  apply group_cycle f hi hp _ (prime_divides hn hp he hi.separable)
  unfold f
  rw [natDegree_map_eq_of_injective Int.cast_injective, SunResultantProof.sunDegree, he]
end SunWild

/- Residual hypotheses for the odd composite degrees. -/
namespace OMA.R_OeisA217785_conjecture_4_R2_H1_R1_H2_R1
open Polynomial OeisA217785

/-- The rational irreducibility problem in the remaining odd composite degrees. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Odd n → ¬ n.Prime → (¬ ∃ p : ℕ, p.Prime ∧ n+1 = 2*p) →
    Irreducible ((polyS n).map (Int.castRingHom ℚ))

/-- Once transitivity is known, find a cyclic transitive subgroup in these degrees. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Odd n → ¬ n.Prime → (¬ ∃ p : ℕ, p.Prime ∧ n+1 = 2*p) →
    let f := (polyS n).map (Int.castRingHom ℚ)
    Irreducible f →
    ∃ σ : f.Gal, ∀ x y : f.rootSet f.SplittingField, ∃ j : ℕ, (σ ^ j) • x = y

/-- Full-cycle specialization, shared with the first reduction tree
(OeisA217785.conjecture_4.R1.H1.R1.H2). -/
def H3 : Prop :=
  ∀ P : ℤ[X], 0 < P.natDegree →
    let f := P.map (Int.castRingHom ℚ)
    f.Separable →
    (∃ σ : f.Gal, ∀ x y : f.rootSet f.SplittingField, ∃ j : ℕ, (σ ^ j) • x = y) →
    ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ P.leadingCoeff ∧
      Irreducible (P.map (Int.castRingHom (ZMod p)))

theorem main : H1 → H2 → H3 → OMA.R_OeisA217785_conjecture_4_R2_H1_R1.H2 := by
  intro rat cyc specialize n hn ho hc
  let f := (polyS n).map (Int.castRingHom ℚ)
  have hall : Irreducible f ∧
      ∃ σ : f.Gal, ∀ x y : f.rootSet f.SplittingField, ∃ j : ℕ, (σ ^ j) • x = y := by
    by_cases h : ∃ p : ℕ, p.Prime ∧ n+1 = 2*p
    · obtain ⟨p,hp,he⟩ := h
      exact ⟨SunResultantProof.rational_twice hn hp he, SunWild.twice_prime_cycle hn hp he⟩
    · have hi := rat n hn ho hc h
      exact ⟨hi,cyc n hn ho hc h hi⟩
  obtain ⟨q,hq,_,hq'⟩ := specialize (polyS n) (by rw [SunResultantProof.sunDegree]; omega)
    hall.1.separable hall.2
  exact ⟨q,hq,hq'⟩
end OMA.R_OeisA217785_conjecture_4_R2_H1_R1_H2_R1
