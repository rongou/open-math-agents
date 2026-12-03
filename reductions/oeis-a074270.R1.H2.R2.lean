import OMAReductions.R_oeis_a074270_R1
import Mathlib

/-!
David W. Wilson asks for one smooth value of each nonzero integer polynomial.
Passing to the squarefree radical preserves all value-prime divisors. Every
divisor of a translated difference of powers has arbitrarily large smooth
arguments: choose m with φ(dm)<m and evaluate its cyclotomic factors at b.
This removes the translated cyclotomic family and leaves one irreducible
factor, or a simultaneous smoothness question for two coprime squarefree
factors. Schinzel's binomial smooth-values theorem also gives the unshifted
family (Dartyge, Martin and Tenenbaum, Polynomial values free of large prime
factors, p. 2). The explicit Φ₁₁ witness uses the Cunningham Project table
of factorizations of 2^n−1, reformatted by Chai Wah Wu (April 2022 data).
-/

open scoped BigOperators
open Polynomial

namespace OMA.R_oeis_a074270_R1_H2_R2

private theorem product_bound (s : Finset ℕ) (hs : ∀ i ∈ s, 1 ≤ i) :
    (1 + ∑ i ∈ s, (i : ℝ)⁻¹) * (∏ i ∈ s, (1 - (i : ℝ)⁻¹)) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs' : ∀ i ∈ s, 1 ≤ i := fun i hi => hs i (Finset.mem_insert_of_mem hi)
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast hs a (Finset.mem_insert_self a s)
    have hx : 0 ≤ (a : ℝ)⁻¹ := by positivity
    have hsum : 0 ≤ ∑ i ∈ s, (i : ℝ)⁻¹ := Finset.sum_nonneg (fun _ _ => by positivity)
    have hprod : 0 ≤ ∏ i ∈ s, (1 - (i : ℝ)⁻¹) := by
      refine Finset.prod_nonneg fun i hi => sub_nonneg.mpr ?_
      exact inv_le_one_of_one_le₀ (by exact_mod_cast hs' i hi)
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_right _ hprod) (ih hs')
    nlinarith [mul_nonneg hsum hx, sq_nonneg ((a : ℝ)⁻¹)]

theorem thin_degree (d : ℕ) (hd : 0 < d) :
    ∃ m : ℕ, 0 < m ∧ (d*m).totient < m := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : Finset Nat.Primes, (d : ℝ) < ∑ p ∈ t, 1 / (p : ℝ) := by
    by_contra! hn
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun _ => by positivity) hn)
  let emb : Nat.Primes ↪ ℕ := ⟨fun p => p.val, fun p q h => Subtype.ext h⟩
  let u : Finset ℕ := t.map emb
  let m := ∏ i ∈ u, i
  have hu : ∀ i ∈ u, Nat.Prime i := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hi
    exact p.property
  have hm : 0 < m := Finset.prod_pos fun i hi => (hu i hi).pos
  have hdm := Nat.mul_pos hd hm
  have hsub : u ⊆ (d*m).primeFactors := by
    intro i hi
    exact (hu i hi).mem_primeFactors ((Finset.dvd_prod_of_mem id hi).trans (dvd_mul_left m d)) hdm.ne'
  have hsum : (d : ℝ) < ∑ i ∈ (d*m).primeFactors, (i : ℝ)⁻¹ := by
    apply lt_of_lt_of_le _ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
    change (d : ℝ) < (t.map emb).sum (fun i : ℕ => (i : ℝ)⁻¹)
    rw [Finset.sum_map]
    change (d : ℝ) < ∑ p ∈ t, (p.val : ℝ)⁻¹
    simpa only [one_div] using ht
  have he := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors (d*m))
  push_cast at he
  have hbound := product_bound (d*m).primeFactors (fun _ hi => Nat.pos_of_mem_primeFactors hi)
  have hbound' :
      (1 + ∑ i ∈ (d*m).primeFactors, (i : ℝ)⁻¹) * ((d*m).totient : ℝ) ≤ (d : ℝ)*m := by
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left hbound (show 0 ≤ (d : ℝ)*m by positivity)]
  refine ⟨m, hm, ?_⟩
  by_contra! hbad
  have hbad' : (m : ℝ) ≤ (d*m).totient := by exact_mod_cast hbad
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlt : (d : ℝ) * m < (1 + ∑ i ∈ (d*m).primeFactors, (i : ℝ)⁻¹) * ((d*m).totient : ℝ) :=
    mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (by linarith) hbad' (by positivity) (lt_of_lt_of_le hm' hbad')
  linarith

private theorem eval_bound (P : ℤ[X]) (b : ℤ) (hb : 1 ≤ b) :
    |P.eval b| ≤ (∑ i ∈ Finset.range (P.natDegree+1), |P.coeff i|) * b^P.natDegree := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul, abs_pow, abs_of_nonneg (by omega : 0 ≤ b)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by simpa using hi)) (abs_nonneg _)

theorem smooth_from_split (P : ℤ[X]) (m : ℕ) (hm : 0 < m) (a : ℤ)
    (s : Finset ℕ) (F : ℕ → ℤ[X]) (hF : ∀ i ∈ s, F i ≠ 0 ∧ (F i).natDegree < m)
    (hdvd : P.comp (X^m + C a) ∣ ∏ i ∈ s, F i) (L : ℕ) :
    ∃ x : ℕ, L < x ∧ P.eval (x : ℤ) ≠ 0 ∧
      ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ P.eval (x : ℤ) → p ≤ x := by
  classical
  let B (i : ℕ) : ℤ := ∑ j ∈ Finset.range ((F i).natDegree+1), |(F i).coeff j|
  have hB (i : ℕ) : 0 ≤ B i := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hprod : (∏ i ∈ s, F i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => (hF i hi).1
  obtain ⟨r,hr⟩ := exists_max_root _ hprod
  let b : ℤ := 2 + L + |r| + |a| + ∑ i ∈ s, B i
  have hsum : 0 ≤ ∑ i ∈ s, B i := Finset.sum_nonneg fun i _ => hB i
  have hb : 1 ≤ b := by dsimp [b]; linarith [abs_nonneg r, abs_nonneg a, Nat.cast_nonneg (α := ℤ) L]
  have hbp : b ≤ b^m := by simpa using pow_le_pow_right₀ hb (show 1 ≤ m by omega)
  have hL : (L : ℤ) < b^m + a := by
    dsimp [b] at hbp
    linarith [abs_nonneg r, neg_abs_le a]
  let x := (b^m+a).toNat
  have hx : (x : ℤ) = b^m+a := Int.toNat_of_nonneg (by linarith [Nat.cast_nonneg (α := ℤ) L])
  have hval : (∏ i ∈ s, F i).eval b ≠ 0 := by
    intro he
    have := hr b he
    dsimp [b] at this
    linarith [le_abs_self r, abs_nonneg a, Nat.cast_nonneg (α := ℤ) L]
  have hd := map_dvd (evalRingHom b) hdvd
  change (P.comp (X^m + C a)).eval b ∣ (∏ i ∈ s, F i).eval b at hd
  simp only [eval_comp, eval_add, eval_pow, eval_X, eval_C, ← hx] at hd
  refine ⟨x, ?_, fun he => hval (zero_dvd_iff.mp (he ▸ hd)), ?_⟩
  · exact_mod_cast hx.symm ▸ hL
  intro p hp hdiv
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hfac := hdiv.trans hd
  rw [eval_prod, hpr.dvd_finsetProd_iff] at hfac
  obtain ⟨i,hi,hpi⟩ := hfac
  have hni : (F i).eval b ≠ 0 := by
    rw [eval_prod] at hval
    exact (Finset.prod_ne_zero_iff.mp hval) i hi
  have hp' : p ≤ ((F i).eval b).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hni) (by
    simpa using Int.natAbs_dvd_natAbs.mpr hpi)
  have hlow : (p : ℤ) ≤ |(F i).eval b| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hp'
  have hBi : B i ≤ ∑ j ∈ s, B j := Finset.single_le_sum (fun j _ => hB j) hi
  have hcoeff : B i + |a| ≤ b := by dsimp [b]; linarith [abs_nonneg r, Nat.cast_nonneg (α := ℤ) L]
  have hstep := pow_le_pow_right₀ hb (show (F i).natDegree + 1 ≤ m by have := (hF i hi).2; omega)
  have hbig : 1 ≤ b^(F i).natDegree := one_le_pow₀ hb
  have hmul := mul_le_mul_of_nonneg_right hcoeff (le_trans (by decide : (0 : ℤ) ≤ 1) hbig)
  have hshift := mul_le_mul_of_nonneg_left hbig (abs_nonneg a)
  have hv := eval_bound (F i) b hb
  change |(F i).eval b| ≤ B i * b^(F i).natDegree at hv
  rw [pow_succ] at hstep
  have hout : (p : ℤ) ≤ (x : ℤ) := by rw [hx]; nlinarith [neg_abs_le a]
  exact_mod_cast hout

theorem shifted_cyclotomic_split (P : ℤ[X]) (a : ℤ) (d : ℕ) (hd : 0 < d)
    (hP : P ∣ (X - C a)^d - 1) :
    ∃ (m : ℕ) (s : Finset ℕ) (F : ℕ → ℤ[X]), 0 < m ∧
      (∀ i ∈ s, F i ≠ 0 ∧ (F i).natDegree < m) ∧
      P.comp (X^m + C a) ∣ ∏ i ∈ s, F i := by
  obtain ⟨m,hm,hthin⟩ := thin_degree d hd
  have hdm := Nat.mul_pos hd hm
  refine ⟨m,(d*m).divisors,fun i => cyclotomic i ℤ,hm,?_,?_⟩
  · intro i hi
    refine ⟨cyclotomic_ne_zero i ℤ, ?_⟩
    rw [natDegree_cyclotomic]
    exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.totient_pos.mpr hdm)
      (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hi))) hthin
  · rw [prod_cyclotomic_eq_X_pow_sub_one hdm]
    have hh := map_dvd (compRingHom (X^m + C a)) hP
    change P.comp (X^m + C a) ∣ (((X - C a)^d - 1).comp (X^m+C a)) at hh
    simpa [sub_comp, pow_comp, C_comp, ← pow_mul, Nat.mul_comm] using hh

/-- An explicit upper bound for the least positive Φ₁₁-smooth argument in
OEIS A074270. The Cunningham factors of 2^1716−1 have been grouped into
bounded (possibly composite) factors; their product and bounds are checked here. -/
theorem phi_eleven_witness :
    ∀ p : ℕ, Nat.Prime p → p ∣ ∑ i ∈ Finset.range 11, ((2:ℕ)^156)^i → p ≤ 2^156 := by
  let s : Finset ℕ := {66804727731776014598415130227999451683274598089,
    50575306180109241980532422790196398714185480929,
    59834531104483556176822025456988070283861755621,
    73441139668663464167061029096600405400629773763,
    12228867580020708606369099577697459594206294063,
    26155341292689128343437056326067316466420966881,
    50162516011829412379133633304801460331380635421,
    90626484453634689922374911606446086302136367153,
    55100140764556099441102475356473996327121268737,
    5701086377684337976698325152926741778205741783,
    5963}
  have hprod : (∑ i ∈ Finset.range 11, ((2:ℕ)^156)^i) = ∏ j ∈ s, j := by decide
  have hbound : ∀ j ∈ s, 0 < j ∧ j ≤ (2:ℕ)^156 := by decide
  intro p hp hd
  rw [hprod, hp.prime.dvd_finsetProd_iff] at hd
  obtain ⟨j,hj,hpj⟩ := hd
  exact (Nat.le_of_dvd (hbound j hj).1 hpj).trans (hbound j hj).2

open UniqueFactorizationMonoid

/-- The single irreducible factor case remaining after the translated
cyclotomic divisors have been handled. -/
def H1 : Prop :=
  ∀ A : ℤ[X], Irreducible A →
    (∀ (a : ℤ) (d : ℕ), 0 < d → ¬ A ∣ (X - C a)^d - 1) →
    ∃ x : ℕ, 0 < x ∧ A.eval (x : ℤ) ≠ 0 ∧
      ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ A.eval (x : ℤ) → p ≤ x

/-- Find a common smooth argument for two relatively prime squarefree factors.
The individual factors may each be smooth at unrelated arguments. -/
def H2 : Prop :=
  ∀ A B : ℤ[X], ¬ IsUnit A → ¬ IsUnit B → IsRelPrime A B →
    Squarefree A → Squarefree B →
    (∀ (a : ℤ) (d : ℕ), 0 < d → ¬ A*B ∣ (X - C a)^d - 1) →
    ∃ x : ℕ, 0 < x ∧ A.eval (x : ℤ) ≠ 0 ∧ B.eval (x : ℤ) ≠ 0 ∧
      ∀ p : ℕ, Nat.Prime p →
        ((p : ℤ) ∣ A.eval (x : ℤ) ∨ (p : ℤ) ∣ B.eval (x : ℤ)) → p ≤ x

theorem smooth_squarefree (h1 : H1) (h2 : H2) (Q : ℤ[X]) (hsq : Squarefree Q) :
    ∃ x : ℕ, 0 < x ∧ Q.eval (x : ℤ) ≠ 0 ∧
      ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ Q.eval (x : ℤ) → p ≤ x := by
  classical
  by_cases hs : ∃ (a : ℤ) (d : ℕ), 0 < d ∧ Q ∣ (X - C a)^d - 1
  · obtain ⟨a,d,hd,hdiv⟩ := hs
    obtain ⟨m,s,F,hm,hF,he⟩ := shifted_cyclotomic_split Q a d hd hdiv
    exact smooth_from_split Q m hm a s F hF he 0
  push Not at hs
  by_cases hir : Irreducible Q
  · exact h1 Q hir hs
  have hnu : ¬ IsUnit Q := fun hu => hs 0 1 (by decide) hu.dvd
  obtain ⟨A,B,he,ha,hb⟩ : ∃ A B, Q = A*B ∧ ¬IsUnit A ∧ ¬IsUnit B := by
    by_contra! hn
    exact hir ⟨hnu,fun {A B} h => or_iff_not_imp_left.mpr (hn A B h)⟩
  subst Q
  obtain ⟨hc,hA,hB⟩ := squarefree_mul_iff.mp hsq
  obtain ⟨x,hx,hax,hbx,hp⟩ := h2 A B ha hb hc hA hB hs
  refine ⟨x,hx,?_,?_⟩
  · simpa using mul_ne_zero hax hbx
  · intro p hpr hd
    apply hp p hpr
    exact (Nat.prime_iff_prime_int.mp hpr).dvd_or_dvd (by simpa using hd)

theorem main : H1 → H2 → OMA.R_oeis_a074270_R1.H2 := by
  intro h1 h2 P hP _
  obtain ⟨x,hx,hq,hs⟩ := smooth_squarefree h1 h2 (radical P) squarefree_radical
  obtain ⟨k,hk⟩ := exists_dvd_radical_self_pow hP
  have hdiv := map_dvd (evalRingHom (x : ℤ)) hk
  change P.eval (x : ℤ) ∣ ((radical P)^k).eval (x : ℤ) at hdiv
  rw [eval_pow] at hdiv
  refine ⟨x,hx,fun he => pow_ne_zero k hq (zero_dvd_iff.mp (he ▸ hdiv)),?_⟩
  intro p hpr hp
  exact hs p hpr ((Nat.prime_iff_prime_int.mp hpr).dvd_of_dvd_pow (hp.trans hdiv))

end OMA.R_oeis_a074270_R1_H2_R2
