import OMAReductions.R_oeis_a352098_R1
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a352098.lean (authors @kelanok, @shtorin, @max-otc as credited below)
-- Copied verbatim except: the embedded copy of the R1 reduction is dropped (imported instead), the lemma
-- `noforbid` repeats the body of `cover` with its forbiddance step as a hypothesis, and the final theorem
-- proves R1.H2 from it with `late_cross` and `exact_greedy`. (proverF2v for @YevhenDiachenko0)

/-!
# OEIS A352098 enumerates the integers with at least two distinct prime factors

The incorporated prior proof code is copyright 2026 the Left to Solve
contributors, licensed under Apache-2.0. This file combines that code
with the new counting argument and updates three deprecated Lean names.

Source: https://oeis.org/A352098

The proof uses the recurrence lemmas of @kelanok (PR 118170) and
the two-prime admissibility proof of @shtorin (PR 163265), included
below with their original credits. The registered statement is by
@max-otc (PR 55791).

The new argument shows that an omitted support would make terms
outside that support sparse. The same scarcity bounds occurrences
of each fixed outside prime. Varying exponents on a fixed set of
such primes then gives more small admissible candidates than the
prefix can already have used, contradicting injectivity.
-/

namespace A352098Proof

abbrev support (v : ℕ) := v.primeFactors

def Cross (A B : Finset ℕ) : Prop :=
  (A ∩ B).Nonempty ∧ ¬ A ⊆ B ∧ ¬ B ⊆ A

structure Greedy (b : ℕ → ℕ) : Prop where
  seed0 : b 0 = 6
  seed1 : b 1 = 15
  positive : ∀ i, 0 < b i
  large_support : ∀ i, 2 ≤ (support (b i)).card
  injective : Function.Injective b
  adjacent : ∀ i, 0 < i → Disjoint (support (b i)) (support (b (i + 1)))
  crosses : ∀ i, Cross (support (b i)) (support (b (i + 2)))
  minimal : ∀ i k, 0 < k →
    (∀ j < i + 2, b j ≠ k) →
    Disjoint (support (b (i + 1))) (support k) →
    Cross (support (b i)) (support k) →
    b (i + 2) ≤ k

variable {b : ℕ → ℕ} {S : Finset ℕ}

def Outside (S A : Finset ℕ) : Prop := Disjoint A S

def Inner (S A : Finset ℕ) : Prop := A ⊆ S

def Full (S A : Finset ℕ) : Prop := S ⊆ A

variable {A B : Finset ℕ}

lemma support_class (S A : Finset ℕ) :
    Outside S A ∨ Inner S A ∨ Full S A ∨ Cross A S := by
  classical
  by_cases h₀ : Disjoint A S
  · exact Or.inl h₀
  by_cases h₁ : A ⊆ S
  · exact Or.inr (Or.inl h₁)
  by_cases h₂ : S ⊆ A
  · exact Or.inr (Or.inr (Or.inl h₂))
  exact Or.inr (Or.inr (Or.inr
    ⟨Finset.nonempty_iff_ne_empty.2 (fun h => h₀ (Finset.disjoint_iff_inter_eq_empty.2 h)),
      h₁, h₂⟩))

lemma not_full_of_overlap (h : (A ∩ S).Nonempty) (hAB : Disjoint A B) :
    ¬ Full S B := by
  intro hS
  obtain ⟨p, hp⟩ := h
  obtain ⟨hpA, hpS⟩ := Finset.mem_inter.mp hp
  exact Finset.disjoint_left.mp hAB hpA (hS hpS)

lemma not_inside_outside_cross (hA : Inner S A) (hB : Outside S B) :
    ¬ Cross A B := by
  rintro ⟨⟨p, hp⟩, _, _⟩
  obtain ⟨hpA, hpB⟩ := Finset.mem_inter.mp hp
  exact Finset.disjoint_left.mp hB hpB (hA hpA)

lemma disjoint_of_full (hB : Full S B) (hAB : Disjoint A B) : Outside S A :=
  Finset.disjoint_left.2 (fun _ hpA hpS => Finset.disjoint_left.mp hAB hpA (hB hpS))

lemma tail_states
    (g : Greedy b) (J : ℕ) (hJ : 0 < J)
    (hmix : Cross (support (b J)) S)
    (hforbid : ∀ i ≥ J, Cross (support (b i)) S →
      ¬ Outside S (support (b (i + 1)))) :
    ∀ i ≥ J, ¬ Full S (support (b i)) ∧
      (Outside S (support (b i)) → J < i ∧ Inner S (support (b (i - 1)))) := by
  classical
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h₀ : i = J
    · subst i
      refine ⟨hmix.2.2, ?_⟩
      rintro ho
      obtain ⟨p, hp⟩ := hmix.1
      obtain ⟨hpA, hpS⟩ := Finset.mem_inter.mp hp
      exact (Finset.disjoint_left.mp ho hpA hpS).elim
    by_cases h₁ : i = J + 1
    · subst i
      exact ⟨not_full_of_overlap hmix.1 (g.adjacent J hJ),
        fun ho => (hforbid J le_rfl hmix ho).elim⟩
    have v := ih (i - 1) (by omega) (by omega)
    have hAdj := g.adjacent (i - 1) (by omega)
    have hC := g.crosses (i - 2)
    have hp : i - 1 + 1 = i := by omega
    have hq : i - 2 + 2 = i := by omega
    have hr : i - 1 - 1 = i - 2 := by omega
    rw [hp] at hAdj
    rw [hq] at hC
    refine ⟨?_, ?_⟩
    · intro hFull
      have ho := disjoint_of_full hFull hAdj
      have hInner := (v.2 ho).2
      rw [hr] at hInner
      exact hC.2.1 (fun _ ht => hFull (hInner ht))
    · intro ho
      refine ⟨by omega, ?_⟩
      rcases support_class S (support (b (i - 1))) with hv | hv | hv | hv
      · have hInner := (v.2 hv).2
        rw [hr] at hInner
        exact (not_inside_outside_cross hInner ho hC).elim
      · exact hv
      · exact (v.1 hv).elim
      · exact (hforbid (i - 1) (by omega) hv (by simpa only [hp] using ho)).elim

end A352098Proof

namespace A352098Proof

/-- A finite set of naturals excludes fewer than all primes up to this cubic bound. -/
theorem prime_outside (s : Finset ℕ) :
    ∃ q : ℕ, q.Prime ∧ q ∉ s ∧ q ≤ (s.card + 2) ^ 3 := by
  classical
  let k := s.card
  let x := (k + 2) ^ 3
  let h := 3 * (k + 1) + 1
  have hx : 0 < x := by dsimp [x]; positivity
  have hpow : x ≤ 2 ^ (3 * (k + 1)) := by
    have hk : k + 2 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self
    calc
      x ≤ (2 ^ (k + 1)) ^ 3 := Nat.pow_le_pow_left hk 3
      _ = 2 ^ (3 * (k + 1)) := by rw [← pow_mul, Nat.mul_comm]
  have hsucc : x + 1 ≤ 2 ^ h := by
    rw [show 2 ^ h = 2 ^ (3 * (k + 1)) * 2 by dsimp [h]; rw [pow_succ]]
    have hp : 0 < 2 ^ (3 * (k + 1)) := by positivity
    omega
  by_contra! hmissing
  have hchoose (j : ℕ) (hj : j ≤ x) : x.choose j ≤ 2 ^ (h * k) := by
    let b := x.choose j
    have hsub : b.primeFactors ⊆ s := by
      intro q hq
      have hprime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqx : q ≤ x := by
        have hne : b.factorization q ≠ 0 := by
          rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact le_of_not_gt (fun hlt ↦ hne (Nat.factorization_choose_eq_zero_of_lt hlt))
      by_contra hqn
      exact (not_le_of_gt (hmissing q hprime hqn)) hqx
    have hc : b.primeFactors.card ≤ k := Finset.card_le_card hsub
    calc
      b = ∏ p ∈ b.primeFactors, p ^ b.factorization p :=
        Nat.prod_primeFactors_pow_factorization (Nat.choose_ne_zero hj)
      _ ≤ ∏ _p ∈ b.primeFactors, 2 ^ h := by
        apply Finset.prod_le_prod
        · simp
        · intro p _
          exact (Nat.pow_factorization_choose_le hx).trans ((Nat.le_succ x).trans hsucc)
      _ = 2 ^ (h * b.primeFactors.card) := by rw [Finset.prod_const, pow_mul]
      _ ≤ 2 ^ (h * k) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left h hc)
  have hfinal : 2 ^ x ≤ 2 ^ (h * (k + 1)) := by
    calc
      2 ^ x = ∑ j ∈ Finset.range (x + 1), x.choose j := (Nat.sum_range_choose x).symm
      _ ≤ ∑ _j ∈ Finset.range (x + 1), 2 ^ (h * k) :=
        Finset.sum_le_sum (fun j hj ↦ hchoose j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      _ = (x + 1) * 2 ^ (h * k) := by simp
      _ ≤ 2 ^ h * 2 ^ (h * k) := Nat.mul_le_mul_right _ hsucc
      _ = 2 ^ (h * (k + 1)) := by rw [← pow_add, Nat.mul_succ, Nat.add_comm]
  have hxle : x ≤ h * (k + 1) := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hfinal
  have hx_eq : x = h * (k + 1) + (k ^ 3 + 3 * k ^ 2 + 5 * k + 4) := by
    dsimp [x, h]
    ring
  omega

end A352098Proof

/-! Finite pools of integers with prescribed prime support. -/

namespace A352098Proof

/-- Positive integers bounded by `2 ^ L` with prime support in `S` fit in a pool of
at most `(L + 1) ^ S.card` values. -/
theorem smooth_pool (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (L : ℕ) :
    ∃ V : Finset ℕ, V.card ≤ (L + 1) ^ S.card ∧
      ∀ n : ℕ, 0 < n → n ≤ 2 ^ L → n.primeFactors ⊆ S → n ∈ V := by
  classical
  let product (e : S → Fin (L + 1)) : ℕ := ∏ q : S, (q : ℕ) ^ (e q : ℕ)
  refine ⟨Finset.univ.image product, ?_, ?_⟩
  · calc
      (Finset.univ.image product).card ≤ (Finset.univ : Finset (S → Fin (L + 1))).card :=
        Finset.card_image_le
      _ = (L + 1) ^ S.card := by simp
  · intro n hn hbound hsupp
    let e (q : S) : Fin (L + 1) :=
      ⟨n.factorization q, Nat.lt_succ_of_le <|
        Nat.factorization_le_of_le_pow (hbound.trans <|
          Nat.pow_le_pow_left (hS q q.property).two_le L)⟩
    refine Finset.mem_image.mpr ⟨e, Finset.mem_univ _, ?_⟩
    change (∏ q : S, (q : ℕ) ^ n.factorization q) = n
    rw [Finset.univ_eq_attach S, Finset.prod_attach S (fun q : ℕ ↦ q ^ n.factorization q)]
    calc
      (∏ q ∈ S, q ^ n.factorization q) = ∏ q ∈ n.primeFactors, q ^ n.factorization q := by
        symm
        apply Finset.prod_subset hsupp
        intro q _ hq
        have hz : n.factorization q = 0 := Finsupp.notMem_support_iff.mp hq
        rw [hz, pow_zero]
      _ = n := (Nat.prod_primeFactors_pow_factorization hn.ne').symm

private theorem factorization_product (R : Finset ℕ) (hR : ∀ r ∈ R, r.Prime)
    (e : R → ℕ) (q : ℕ) :
    (∏ r : R, (r : ℕ) ^ e r).factorization q = if h : q ∈ R then e ⟨q, h⟩ else 0 := by
  classical
  rw [Nat.factorization_prod_apply (p := q) (S := (Finset.univ : Finset R))
    (g := fun r ↦ (r : ℕ) ^ e r) (fun r _ ↦ pow_ne_zero _ (hR r r.property).ne_zero)]
  by_cases hq : q ∈ R
  · rw [dif_pos hq, Finset.sum_eq_single (⟨q, hq⟩ : R)]
    · rw [(hR q hq).factorization_pow]
      simp
    · intro r _ hr
      have hne : (r : ℕ) ≠ q := fun heq ↦ hr (Subtype.ext heq)
      rw [(hR r r.property).factorization_pow]
      simp [Ne.symm hne]
    · simp
  · rw [dif_neg hq]
    apply Finset.sum_eq_zero
    intro r _
    have hne : (r : ℕ) ≠ q := fun heq ↦ hq (heq ▸ r.property)
    rw [(hR r r.property).factorization_pow]
    simp [Ne.symm hne]

/-- Choosing a positive exponent at most `u` for each prime of `R` gives `u ^ R.card`
distinct products. Multiplying each product by `p` gives the required support. -/
theorem candidate_pool (R : Finset ℕ) (hR : ∀ r ∈ R, r.Prime) (p : ℕ)
    (hp : p.Prime) (u : ℕ) (_hu : 0 < u) :
    ∃ V : Finset ℕ, V.card = u ^ R.card ∧
      ∀ v ∈ V, 0 < v ∧ v.primeFactors = insert p R ∧ v ≤ p * (∏ r ∈ R, r) ^ u := by
  classical
  let product (e : R → Fin u) : ℕ := ∏ r : R, (r : ℕ) ^ ((e r : ℕ) + 1)
  let value (e : R → Fin u) : ℕ := p * product e
  have hfactor (e : R → Fin u) (q : ℕ) :
      (product e).factorization q = if h : q ∈ R then (e ⟨q, h⟩ : ℕ) + 1 else 0 :=
    factorization_product R hR (fun r ↦ (e r : ℕ) + 1) q
  have hinj : Function.Injective value := by
    intro e f h
    have hprod : product e = product f := Nat.mul_left_cancel hp.pos h
    funext r
    apply Fin.ext
    have hexp := congrArg (fun n : ℕ ↦ n.factorization r) hprod
    exact Nat.add_right_cancel (by simpa only [hfactor, dif_pos r.property] using hexp)
  refine ⟨Finset.univ.image value, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    simp
  · intro v hv
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hv
    have hpos : 0 < product e := by
      apply Finset.prod_pos
      intro r _
      exact pow_pos (hR r r.property).pos _
    have hsupp : (product e).primeFactors = R := by
      ext q
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfactor]
      by_cases hq : q ∈ R <;> simp [hq]
    refine ⟨Nat.mul_pos hp.pos hpos, ?_, ?_⟩
    · change (p * product e).primeFactors = insert p R
      rw [Nat.primeFactors_mul hp.ne_zero hpos.ne', hp.primeFactors, hsupp]
      simp
    · apply Nat.mul_le_mul_left
      calc
        product e ≤ ∏ r : R, (r : ℕ) ^ u := by
          apply Finset.prod_le_prod
          · simp
          · intro r _
            exact Nat.pow_le_pow_right (hR r r.property).pos (Nat.succ_le_of_lt (e r).isLt)
        _ = (∏ r ∈ R, r) ^ u := by
          rw [Finset.univ_eq_attach R, Finset.prod_attach R (fun r : ℕ ↦ r ^ u),
            Finset.prod_pow]

end A352098Proof

namespace A352098Proof

/-- A single horizon at which the candidate count and the prefix length
both exceed their respective polynomial bounds. -/
theorem choose_horizon (d C b c : Nat) (hb : 0 < b) (hd : 0 < d) :
    ∃ u h : Nat, 0 < u ∧ h = 2 * (b * u + c) ∧ 2 ≤ h ∧
      C * (h + 1) ^ (d - 1) < u ^ d ∧
      C * (h + 1) ^ (d - 1) + 2 ^ (b * u + c) + 10 < 2 ^ h := by
  let K := 2 * b + 2 * c + 1
  let m := 2 * d + C * K ^ (d - 1) + 4
  let v := 2 * m
  let u := 2 ^ v
  let t := b * u + c
  let h := 2 * t
  have huv : v < u := Nat.lt_two_pow_self
  have hum : C * K ^ (d - 1) < u := by
    dsimp only [v, m] at huv
    omega
  have hu4 : 4 ≤ u := by
    dsimp only [v, m] at huv
    omega
  have hut : u ≤ t := by
    calc
      u = 1 * u := (Nat.one_mul u).symm
      _ ≤ b * u := Nat.mul_le_mul_right u hb
      _ ≤ t := Nat.le_add_right _ _
  have hscale : h + 1 ≤ K * u := by
    have hmul : 2 * c + 1 ≤ (2 * c + 1) * u := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 * c + 1) (show 1 ≤ u by omega)
    calc
      h + 1 = (2 * b) * u + (2 * c + 1) := by
        dsimp only [h, t]
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
      _ ≤ (2 * b) * u + (2 * c + 1) * u := Nat.add_le_add_left hmul _
      _ = K * u := by simp only [K, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  have hd_succ : d - 1 + 1 = d := by omega
  have hsmall : C * (h + 1) ^ (d - 1) < u ^ d := by
    calc
      C * (h + 1) ^ (d - 1) ≤ C * (K * u) ^ (d - 1) :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_left hscale _)
      _ = (C * K ^ (d - 1)) * u ^ (d - 1) := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ < u * u ^ (d - 1) := Nat.mul_lt_mul_of_pos_right hum (Nat.pow_pos (by omega))
      _ = u ^ (d - 1 + 1) := Nat.pow_add_one'.symm
      _ = u ^ d := by rw [hd_succ]
  have hlinear : v * d < u := by
    have hm : 2 * d ≤ m := by dsimp only [m]; omega
    calc
      v * d = m * (2 * d) := by dsimp only [v]; rw [Nat.mul_comm 2 m, Nat.mul_assoc]
      _ ≤ m * m := Nat.mul_le_mul_left m hm
      _ = m ^ 2 := (Nat.pow_two m).symm
      _ < (2 ^ m) ^ 2 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
      _ = u := by dsimp only [u, v]; rw [← Nat.pow_mul, Nat.mul_comm m 2]
  have hexp : u ^ d < 2 ^ t := by
    calc
      u ^ d = 2 ^ (v * d) := (Nat.pow_mul 2 v d).symm
      _ < 2 ^ t := Nat.pow_lt_pow_right (by decide) (Nat.lt_of_lt_of_le hlinear hut)
  have hpow : 16 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_trans hu4 hut)
  have hbudget : C * (h + 1) ^ (d - 1) + 2 ^ t + 10 < 2 ^ h := by
    have hpoly := Nat.lt_trans hsmall hexp
    calc
      C * (h + 1) ^ (d - 1) + 2 ^ t + 10 < 2 ^ t + 2 ^ t + 2 ^ t := by omega
      _ = 2 ^ t * 3 := by rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_one]
      _ ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ h := by rw [← Nat.pow_add]; dsimp only [h]; rw [Nat.two_mul]
  exact ⟨u, h, by omega, rfl, by dsimp only [h]; omega, hsmall, hbudget⟩

end A352098Proof

namespace A352098Proof

lemma support_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    support (p * q) = {p, q} := by
  change (p * q).primeFactors = {p, q}
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero]
  simp [hp, hq]

lemma support_six : support 6 = {2, 3} :=
  support_pair (by decide : Nat.Prime 2) (by decide : Nat.Prime 3)

lemma support_fifteen : support 15 = {3, 5} :=
  support_pair (by decide : Nat.Prime 3) (by decide : Nat.Prime 5)

lemma pair_cross {A : Finset ℕ} {p q : ℕ}
    (hp : p ∈ A) (hq : q ∉ A) (hA : 2 ≤ A.card) : Cross A {p, q} := by
  refine ⟨⟨p, by simp [hp]⟩, ?_, ?_⟩
  · intro hab
    have sub : A ⊆ {p} := by
      intro r hr
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hab hr :
          r = p ∨ r = q) with h | h
      · simpa using h
      · exact (hq (h ▸ hr)).elim
    have := Finset.card_le_card sub
    simpa using (show 2 ≤ ({p} : Finset ℕ).card from hA.trans this)
  · exact fun h => hq (h (by simp))

def prefixPrimes (b : ℕ → ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.range N).biUnion fun i => support (b i)

lemma in_prefixPrimes {b : ℕ → ℕ} {p i N : ℕ}
    (hi : i < N) (hp : p ∈ support (b i)) : p ∈ prefixPrimes b N :=
  Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hp⟩

variable {b : ℕ → ℕ}

lemma new_prime_pair (g : Greedy b) {i q : ℕ}
    (hnew : q ∉ prefixPrimes b (i + 2)) (hq : q ∈ support (b (i + 2))) :
    ∃ p ∈ prefixPrimes b (i + 2), support (b (i + 2)) = {p, q} := by
  obtain ⟨p, hp⟩ := (g.crosses i).1
  obtain ⟨hpi, hpk⟩ := Finset.mem_inter.mp hp
  have pp := Nat.prime_of_mem_primeFactors hpi
  have qp := Nat.prime_of_mem_primeFactors hq
  have hi : i < i + 2 := by omega
  have hqA : q ∉ support (b i) := fun h => hnew (in_prefixPrimes hi h)
  have hqB : q ∉ support (b (i + 1)) := fun h => hnew (in_prefixPrimes (by omega) h)
  have hpB : p ∉ support (b (i + 1)) :=
    fun h => Finset.disjoint_left.mp (g.adjacent (i + 1) (by omega)) h hpk
  have pne : p ≠ q := fun h => hqA (h ▸ hpi)
  have hd : p * q ∣ b (i + 2) := by
    have pc : p.Coprime q := (Nat.coprime_primes pp qp).2 pne
    exact pc.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hpk)
      (Nat.dvd_of_mem_primeFactors hq)
  have hFresh : ∀ j < i + 2, b j ≠ p * q := by
    intro j hj eq
    apply hnew
    apply in_prefixPrimes hj
    rw [eq, support_pair pp qp]
    simp
  have hDisj : Disjoint (support (b (i + 1))) (support (p * q)) := by
    rw [support_pair pp qp, Finset.disjoint_right]
    intro x hx hxB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hpB hxB
    · exact hqB hxB
  have hC : Cross (support (b i)) (support (p * q)) := by
    rw [support_pair pp qp]
    exact pair_cross hpi hqA (g.large_support i)
  have eq := le_antisymm (g.minimal i (p * q) (Nat.mul_pos pp.pos qp.pos) hFresh hDisj hC)
    (Nat.le_of_dvd (g.positive _) hd)
  exact ⟨p, in_prefixPrimes hi hpi, by rw [eq, support_pair pp qp]⟩

lemma prefixPrimes_succ (b : ℕ → ℕ) (N : ℕ) :
    prefixPrimes b (N + 1) = prefixPrimes b N ∪ support (b N) := by
  classical
  ext p
  simp only [prefixPrimes, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
  constructor
  · rintro ⟨i, hi, hp⟩
    by_cases h : i < N
    · exact Or.inl ⟨i, h, hp⟩
    · have hEq : i = N := by omega
      exact Or.inr (hEq ▸ hp)
  · rintro (⟨i, hi, hp⟩ | hp)
    · exact ⟨i, by omega, hp⟩
    · exact ⟨N, by omega, hp⟩

lemma prefix_prime_bound (g : Greedy b) (N : ℕ) :
    (prefixPrimes b N).card ≤ N + 1 := by
  classical
  induction N with
  | zero => simp [prefixPrimes]
  | succ N ih =>
    by_cases h₀ : N = 0
    · subst N
      rw [prefixPrimes_succ, g.seed0, support_six, show prefixPrimes b 0 = ∅ by simp [prefixPrimes]]
      decide
    by_cases h₁ : N = 1
    · subst N
      rw [prefixPrimes_succ, prefixPrimes_succ, g.seed0, g.seed1, support_six,
        support_fifteen, show prefixPrimes b 0 = ∅ by simp [prefixPrimes]]
      decide
    rw [prefixPrimes_succ]
    by_cases hsub : support (b N) ⊆ prefixPrimes b N
    · rw [Finset.union_eq_left.mpr hsub]
      omega
    obtain ⟨q, hq, hnew⟩ := Finset.not_subset.mp hsub
    have hEq : N - 2 + 2 = N := by omega
    obtain ⟨p, hp, hpair⟩ := new_prime_pair g
      (i := N - 2) (by rwa [hEq]) (by rwa [hEq])
    rw [hEq] at hp hpair
    have hle : (prefixPrimes b N ∪ support (b N)).card ≤ (insert q (prefixPrimes b N)).card := by
      apply Finset.card_le_card
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_insert_of_mem hx
      · rw [hpair] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_insert_of_mem hp
        · simp
    rw [Finset.card_insert_of_notMem hnew] at hle
    omega

lemma small_factor (g : Greedy b) (i : ℕ) :
    ∃ p ∈ support (b i), p ^ 2 ≤ b i := by
  have hOne : b i ≠ 1 := by
    intro he
    have hc := g.large_support i
    simp [he] at hc
  have hPrime : ¬ (b i).Prime := by
    intro hp
    have hc := g.large_support i
    simp [hp] at hc
  let p := (b i).minFac
  have hp : p.Prime := Nat.minFac_prime hOne
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd _, (g.positive i).ne'⟩,
    Nat.minFac_sq_le_self (by have := g.positive i; omega) hPrime⟩

lemma bound_from_pair (g : Greedy b) {i p q : ℕ}
    (hp : p ∈ support (b i)) (hq : q.Prime)
    (hpB : p ∉ support (b (i + 1))) (hqB : q ∉ support (b (i + 1)))
    (hqA : q ∉ support (b i)) (hfresh : ∀ j < i + 2, b j ≠ p * q) :
    b (i + 2) ≤ p * q := by
  have pp := Nat.prime_of_mem_primeFactors hp
  apply g.minimal i _ (Nat.mul_pos pp.pos hq.pos) hfresh
  · rw [support_pair pp hq, Finset.disjoint_right]
    intro r hr hrB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hpB hrB
    · exact hqB hrB
  · rw [support_pair pp hq]
    exact pair_cross hp hqA (g.large_support i)

lemma prefix_growth (g : Greedy b) {N i : ℕ} (hN : 2 ≤ N) (hi : i < N) :
    b i ≤ (N + 3) ^ 6 := by
  obtain ⟨q, hq, hAbs, hqBound⟩ := prime_outside (prefixPrimes b N)
  have q_le : q ≤ (N + 3) ^ 3 :=
    hqBound.trans (Nat.pow_le_pow_left (by have := prefix_prime_bound g N; omega) _)
  suffices ht : ∀ j < N, b j ≤ q ^ 2 by
    calc
      b i ≤ q ^ 2 := ht i hi
      _ ≤ ((N + 3) ^ 3) ^ 2 := Nat.pow_le_pow_left q_le _
      _ = (N + 3) ^ 6 := by rw [← pow_mul]
  have q_abs : ∀ j < N, q ∉ support (b j) :=
    fun _ hj h => hAbs (in_prefixPrimes hj h)
  have q_ne2 : q ≠ 2 := by
    intro eq
    have h := q_abs 0 (by omega)
    rw [g.seed0, support_six, eq] at h
    exact h (by decide)
  have q_ne3 : q ≠ 3 := by
    intro eq
    have h := q_abs 0 (by omega)
    rw [g.seed0, support_six, eq] at h
    exact h (by decide)
  have q_ge : 4 ≤ q := by have := hq.two_le; omega
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases j0 : j = 0
    · rw [j0, g.seed0]
      nlinarith
    by_cases j1 : j = 1
    · rw [j1, g.seed1]
      nlinarith
    let k := j - 2
    have hk : k + 2 = j := by dsimp [k]; omega
    have hqA := q_abs k (by omega)
    have hqB := q_abs (k + 1) (by omega)
    have hCandidate : ∀ p ∈ support (b k),
        p ∉ support (b (k + 1)) → p ≤ q → b (k + 2) ≤ q ^ 2 := by
      intro p hp hpB hpq
      have hFresh : ∀ t < k + 2, b t ≠ p * q := by
        intro t ht e
        apply q_abs t (by omega)
        rw [e, support_pair (Nat.prime_of_mem_primeFactors hp) hq]
        simp
      calc
        b (k + 2) ≤ p * q := bound_from_pair g hp hq hpB hqB hqA hFresh
        _ ≤ q ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul_right q hpq
    rw [← hk]
    by_cases h0 : k = 0
    · refine hCandidate 2 ?_ ?_ (by omega)
      · rw [h0, g.seed0, support_six]; decide
      · rw [h0, g.seed1, support_fifteen]; decide
    obtain ⟨p, hp, hp2⟩ := small_factor g k
    have hpx : p ^ 2 ≤ q ^ 2 := hp2.trans (ih k (by omega) (by omega))
    apply hCandidate p hp
    · exact fun h => Finset.disjoint_left.mp (g.adjacent k (by omega)) hp h
    · nlinarith

lemma dyadic_growth (g : Greedy b) {h j : ℕ}
    (hh : 2 ≤ h) (hj : j < 2 ^ h) : b j ≤ 2 ^ (6 * h + 6) := by
  have nh : 4 ≤ (2 : ℕ) ^ h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hh
  calc
    b j ≤ (2 ^ h + 3) ^ 6 := prefix_growth g (by omega) hj
    _ ≤ (2 ^ (h + 1)) ^ 6 := Nat.pow_le_pow_left (by rw [pow_succ]; omega) _
    _ = 2 ^ (6 * h + 6) := by rw [← pow_mul]; congr 1; omega

lemma support_card_le_exp {x L : ℕ} (hx : 0 < x) (hL : x ≤ 2 ^ L) :
    (support x).card ≤ L := by
  have hh : (2 : ℕ) ^ (support x).card ≤ x := calc
    (2 : ℕ) ^ (support x).card = ∏ _p ∈ support x, 2 := by simp
    _ ≤ ∏ p ∈ support x, p := by
      apply Finset.prod_le_prod'
      intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ x := Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd x)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hh.trans hL)

end A352098Proof

namespace A352098Proof

variable {b : ℕ → ℕ} {S : Finset ℕ} {J h : ℕ}

noncomputable def outsideIndices (S : Finset ℕ) (b : ℕ → ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter (fun i ↦ Outside S (support (b i)))

noncomputable def innerIndices (S : Finset ℕ) (b : ℕ → ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter (fun i ↦ Inner S (support (b i)))

@[simp] lemma mem_outsideIndices {N i : ℕ} :
    i ∈ outsideIndices S b N ↔ i < N ∧ Outside S (support (b i)) := by
  classical
  simp [outsideIndices]

@[simp] lemma mem_innerIndices {N i : ℕ} :
    i ∈ innerIndices S b N ↔ i < N ∧ Inner S (support (b i)) := by
  classical
  simp [innerIndices]

lemma inner_count (g : Greedy b) (hS : ∀ p ∈ S, p.Prime) (hh : 2 ≤ h) :
    (innerIndices S b (2 ^ h)).card ≤ (6 * h + 6 + 1) ^ S.card := by
  obtain ⟨V, hCard, hMem⟩ := smooth_pool S hS (6 * h + 6)
  refine le_trans (Finset.card_le_card_of_injOn b ?_ g.injective.injOn) hCard
  intro i hi
  obtain ⟨hiN, hiS⟩ := mem_innerIndices.mp hi
  exact hMem (b i) (g.positive i) (dyadic_growth g hh hiN) hiS

lemma outside_count (g : Greedy b) (hS : ∀ p ∈ S, p.Prime) (hh : 2 ≤ h)
    (hTail : ∀ i ≥ J, Outside S (support (b i)) →
      J < i ∧ Inner S (support (b (i - 1)))) :
    (outsideIndices S b (2 ^ h)).card ≤ J + (6 * h + 6 + 1) ^ S.card := by
  have hSub : outsideIndices S b (2 ^ h) ⊆
      Finset.range J ∪ (innerIndices S b (2 ^ h)).image (fun j ↦ j + 1) := by
    intro i hi
    obtain ⟨hiN, hiOut⟩ := mem_outsideIndices.mp hi
    by_cases hBefore : i < J
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hBefore)
    · obtain ⟨hAfter, hInner⟩ := hTail i (by omega) hiOut
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i - 1, ?_, by omega⟩)
      exact mem_innerIndices.mpr ⟨by omega, hInner⟩
  calc
    (outsideIndices S b (2 ^ h)).card ≤
        (Finset.range J ∪ (innerIndices S b (2 ^ h)).image (fun j ↦ j + 1)).card :=
      Finset.card_le_card hSub
    _ ≤ (Finset.range J).card + ((innerIndices S b (2 ^ h)).image (fun j ↦ j + 1)).card :=
      Finset.card_union_le _ _
    _ ≤ J + (6 * h + 6 + 1) ^ S.card := by
      rw [Finset.card_range]
      exact Nat.add_le_add_left (Finset.card_image_le.trans (inner_count g hS hh)) _

/-- When each late outside index follows an inside index, any fixed outside prime
appears in only a polynomial in the logarithm of the prefix length. -/
theorem rare_prime_count (g : Greedy b) (hS : ∀ p ∈ S, p.Prime) (hh : 2 ≤ h)
    (hTail : ∀ i ≥ J, Outside S (support (b i)) →
      J < i ∧ Inner S (support (b (i - 1)))) {t : ℕ} (ht : t.Prime) (htS : t ∉ S) :
    let L := 6 * h + 6
    let B := J + (L + 1) ^ S.card
    let M := (S.card + 2 * L + B * L + 2) ^ 3
    ((Finset.range (2 ^ h)).filter (fun i ↦ t ∈ support (b i))).card ≤ 3 + t * M := by
  classical
  let N := 2 ^ h
  let L := 6 * h + 6
  let B := J + (L + 1) ^ S.card
  let M := (S.card + 2 * L + B * L + 2) ^ 3
  change ((Finset.range N).filter (fun i ↦ t ∈ support (b i))).card ≤ 3 + t * M
  let O := outsideIndices S b N
  let outsidePrimes := O.biUnion (fun i ↦ support (b i))
  have hSupport {i : ℕ} (hi : i < N) : (support (b i)).card ≤ L :=
    support_card_le_exp (g.positive i) (dyadic_growth g hh hi)
  have hOutside : O.card ≤ B := outside_count g hS hh hTail
  have hOutsidePrimes : outsidePrimes.card ≤ B * L := by
    calc
      outsidePrimes.card ≤ ∑ i ∈ O, (support (b i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ O, L := by
        apply Finset.sum_le_sum
        intro i hi
        exact hSupport (mem_outsideIndices.mp hi).1
      _ = O.card * L := by simp
      _ ≤ B * L := Nat.mul_le_mul_right L hOutside
  have hBound {i : ℕ} (hi : 0 < i) (hiN : i + 2 < N) (hit : t ∈ support (b i)) :
      b (i + 2) ≤ t * M := by
    let A := support (b i)
    let C := support (b (i + 1))
    let bad := S ∪ A ∪ C ∪ outsidePrimes
    have hBad : bad.card ≤ S.card + 2 * L + B * L := by
      calc
        bad.card ≤ (S ∪ A ∪ C).card + outsidePrimes.card := Finset.card_union_le _ _
        _ ≤ ((S ∪ A).card + C.card) + outsidePrimes.card := by
          exact Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ ((S.card + A.card) + C.card) + outsidePrimes.card := by
          exact Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
        _ ≤ S.card + 2 * L + B * L := by
          have hA : A.card ≤ L := hSupport (by omega)
          have hC : C.card ≤ L := hSupport (by omega)
          omega
    obtain ⟨q, hq, hAvoid, hqBound⟩ := prime_outside bad
    have hqS : q ∉ S := fun hm ↦ hAvoid (by simp [bad, hm])
    have hqA : q ∉ A := fun hm ↦ hAvoid (by simp [bad, hm])
    have hqC : q ∉ C := fun hm ↦ hAvoid (by simp [bad, hm])
    have hqOut : q ∉ outsidePrimes := fun hm ↦ hAvoid (by simp [bad, hm])
    have htC : t ∉ C := fun hm ↦ Finset.disjoint_left.mp (g.adjacent i hi) hit hm
    have hFresh : ∀ j < i + 2, b j ≠ t * q := by
      intro j hj he
      have hPair : support (b j) = {t, q} := by rw [he, support_pair ht hq]
      have hOut : Outside S (support (b j)) := by
        rw [Outside, hPair, Finset.disjoint_left]
        intro p hp hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact htS hpS
        · exact hqS hpS
      apply hqOut
      apply Finset.mem_biUnion.mpr
      refine ⟨j, mem_outsideIndices.mpr ⟨by omega, hOut⟩, ?_⟩
      rw [hPair]
      simp
    have hqM : q ≤ M := hqBound.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hBad 2) 3)
    exact (bound_from_pair g hit hq htC hqC hqA hFresh).trans (Nat.mul_le_mul_left t hqM)
  let short := (Finset.range N).filter (fun i ↦ b (i + 2) ∈ Finset.Icc 1 (t * M))
  have hShort : short.card ≤ t * M := by
    have hInj : Function.Injective (fun i : ℕ ↦ b (i + 2)) := fun i j he ↦ by
      have := g.injective he
      omega
    have hc : short.card ≤ (Finset.Icc 1 (t * M)).card := by
      refine Finset.card_le_card_of_injOn (fun i ↦ b (i + 2)) ?_ hInj.injOn
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    simpa using hc
  have hSub : (Finset.range N).filter (fun i ↦ t ∈ support (b i)) ⊆
      Finset.range 1 ∪ Finset.Ico (N - 2) N ∪ short := by
    intro i hi
    obtain ⟨hiN, hit⟩ := Finset.mem_filter.mp hi
    have hiN' := Finset.mem_range.mp hiN
    by_cases h0 : i = 0
    · simp [h0]
    by_cases hn : i + 2 < N
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨hiN, Finset.mem_Icc.mpr ⟨g.positive _, hBound (by omega) hn hit⟩⟩
    · apply Finset.mem_union_left
      exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, hiN'⟩)
  calc
    ((Finset.range N).filter (fun i ↦ t ∈ support (b i))).card ≤
        (Finset.range 1 ∪ Finset.Ico (N - 2) N ∪ short).card := Finset.card_le_card hSub
    _ ≤ ((Finset.range 1 ∪ Finset.Ico (N - 2) N).card) + short.card := Finset.card_union_le _ _
    _ ≤ (Finset.range 1).card + (Finset.Ico (N - 2) N).card + short.card := by
      exact Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 3 + t * M := by
      rw [Finset.card_range, Nat.card_Ico]
      omega

end A352098Proof

namespace A352098Proof

open Finset

lemma outside_primes (S : Finset ℕ) (d : ℕ) :
    ∃ R : Finset ℕ, R.card = d ∧ (∀ r ∈ R, r.Prime) ∧ Disjoint R S := by
  classical
  induction d with
  | zero => exact ⟨∅, by simp⟩
  | succ d ih =>
    obtain ⟨R, hc, hp, hd⟩ := ih
    obtain ⟨q, hq, habs, _⟩ := prime_outside (R ∪ S)
    have hqR : q ∉ R := fun h => habs (mem_union_left _ h)
    have hqS : q ∉ S := fun h => habs (mem_union_right _ h)
    refine ⟨insert q R, by rw [card_insert_of_notMem hqR, hc], ?_, ?_⟩
    · intro r hr
      rcases mem_insert.mp hr with rfl | h
      · exact hq
      · exact hp r h
    · exact disjoint_left.mpr fun r hr hs =>
        (mem_insert.mp hr).elim (fun e => hqS (e ▸ hs))
          (fun h => disjoint_left.mp hd h hs)

lemma smooth_envelope (k J h : ℕ) :
    J + (6 * h + 7) ^ k ≤ (J + 7 ^ k) * (h + 1) ^ (3 * (k + 1)) := by
  have h₁ : 1 ≤ (h + 1) ^ k := Nat.one_le_pow _ _ (by omega)
  have h₂ : (h + 1) ^ k ≤ (h + 1) ^ (3 * (k + 1)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  calc
    J + (6 * h + 7) ^ k ≤ J + (7 * (h + 1)) ^ k := by
      exact Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) _) J
    _ ≤ (J + 7 ^ k) * (h + 1) ^ k := by
      rw [mul_pow, Nat.add_mul]
      exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left J h₁) _
    _ ≤ _ := Nat.mul_le_mul_left _ h₂

lemma prime_envelope (k J h : ℕ) :
    (k + 2 * (6 * h + 6) + (J + (6 * h + 7) ^ k) * (6 * h + 6) + 2) ^ 3 ≤
      (k + 14 + 6 * (J + 7 ^ k)) ^ 3 * (h + 1) ^ (3 * (k + 1)) := by
  let x := h + 1
  let y := x ^ (k + 1)
  have hx : 0 < x := by dsimp [x]; omega
  have hxy : x ≤ y := by
    simpa only [pow_one, y] using (Nat.pow_le_pow_right hx (show 1 ≤ k+1 by omega))
  have h1y : 1 ≤ y := (by dsimp [x]; omega : 1 ≤ x).trans hxy
  have hpre : J + (6 * h + 7) ^ k ≤ (J + 7 ^ k) * x ^ k := by
    have h1 : 1 ≤ x ^ k := Nat.one_le_pow _ _ (by omega)
    calc
      J + (6 * h + 7) ^ k ≤ J + (7 * x) ^ k := by
        exact Nat.add_le_add_left (Nat.pow_le_pow_left (by dsimp [x]; omega) _) J
      _ ≤ _ := by
        rw [mul_pow, Nat.add_mul]
        exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left J h1) _
  have hx6 : 6 * h + 6 = 6 * x := by dsimp [x]; omega
  have hl : (J + (6 * h + 7) ^ k) * (6 * h + 6) ≤ (6 * (J + 7 ^ k)) * y := by
    rw [hx6]
    calc
      _ ≤ ((J + 7 ^ k) * x ^ k) * (6 * x) := Nat.mul_le_mul_right _ hpre
      _ = _ := by dsimp [y]; rw [pow_succ]; ac_rfl
  have hc : k + 2 ≤ (k + 2) * y := by simpa using Nat.mul_le_mul_left (k+2) h1y
  have hsmall : 2 * (6 * h + 6) ≤ 12 * y := by
    rw [hx6, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left 12 hxy
  have hSum : k + 2 * (6 * h + 6) + (J + (6 * h + 7) ^ k) * (6 * h + 6) + 2 ≤
      (k + 14 + 6 * (J + 7 ^ k)) * y := by
    calc
      _ = (k + 2) + 2 * (6 * h + 6) + (J + (6 * h + 7) ^ k) * (6 * h + 6) := by omega
      _ ≤ (k+2)*y + 12*y + (6*(J+7^k))*y := Nat.add_le_add (Nat.add_le_add hc hsmall) hl
      _ = _ := by rw [← Nat.add_mul, ← Nat.add_mul]
  have hY : y ^ 3 = (h + 1) ^ (3 * (k + 1)) := by
    dsimp [y, x]
    rw [← pow_mul, Nat.mul_comm (k+1) 3]
  calc
    _ ≤ ((k + 14 + 6 * (J + 7 ^ k)) * y) ^ 3 := Nat.pow_le_pow_left hSum 3
    _ = _ := by rw [mul_pow, hY]

lemma good_step {b : ℕ → ℕ} (g : Greedy b) {S R : Finset ℕ} {N i u B C t : ℕ}
    (hR : ∀ r ∈ R, r.Prime) (ht : t ∈ R) (hu : 0 < u)
    (hi : 0 < i) (hiN : i + 2 ≤ N)
    (hCross : Cross (support (b i)) S)
    (hAvoidA : Disjoint (support (b i)) R)
    (hAvoidB : Disjoint (support (b (i+1))) R)
    (hPBound : ∀ p ∈ S, p ≤ C)
    (hProd : (∏ r ∈ R, r) ≤ B)
    (hSparse : ((range N).filter fun j => t ∈ support (b j)).card < u ^ R.card) :
    b (i + 2) ≤ C * B ^ u := by
  classical
  obtain ⟨p, hp⟩ := hCross.1
  obtain ⟨hpA, hpS⟩ := mem_inter.mp hp
  have hpPrime := Nat.prime_of_mem_primeFactors hpA
  obtain ⟨V, hc, hV⟩ := candidate_pool R hR p hpPrime u hu
  let taken := (range N).filter fun j => t ∈ support (b j)
  have hproper : ¬ V ⊆ taken.image b := by
    intro h
    have hle := (card_le_card h).trans (card_image_le (s := taken) (f := b))
    dsimp [taken] at hle
    omega
  obtain ⟨v, hv, hNot⟩ := Finset.not_subset.mp hproper
  obtain ⟨hvpos, hvSupp, hvSize⟩ := hV v hv
  change support v = insert p R at hvSupp
  have hvFresh : ∀ j < i + 2, b j ≠ v := by
    intro j hj he
    apply hNot
    refine mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, he⟩
    rw [he, hvSupp]
    exact mem_insert_of_mem ht
  have hvDisj : Disjoint (support (b (i + 1))) (support v) := by
    rw [hvSupp, disjoint_right]
    intro r hr hrB
    rcases mem_insert.mp hr with rfl | hr
    · exact disjoint_left.mp (g.adjacent i hi) hpA hrB
    · exact disjoint_left.mp hAvoidB hrB hr
  have hvCross : Cross (support (b i)) (support v) := by
    rw [hvSupp]
    refine ⟨⟨p, by simp [hpA]⟩, ?_, ?_⟩
    · intro h
      obtain ⟨q, hqA, hqS⟩ := Finset.not_subset.mp hCross.2.1
      rcases mem_insert.mp (h hqA) with rfl | hr
      · exact hqS hpS
      · exact disjoint_left.mp hAvoidA hqA hr
    · intro h
      exact disjoint_left.mp hAvoidA (h (mem_insert_of_mem ht)) ht
  calc
    b (i + 2) ≤ v := g.minimal i v hvpos hvFresh hvDisj hvCross
    _ ≤ _ := hvSize.trans (Nat.mul_le_mul (hPBound p hpS) (Nat.pow_le_pow_left hProd _))

lemma cover {b : ℕ → ℕ} (g : Greedy b) {m : ℕ} (hm : 0 < m)
    (hLate : ∀ J, ∃ i ≥ J, Cross (support (b i)) (support m)) :
    ∃ i, b i = m := by
  classical
  by_contra! hMiss
  obtain ⟨j, hj⟩ := Filter.eventually_atTop.mp
    (g.injective.nat_tendsto_atTop.eventually_gt_atTop m)
  let S := support m
  obtain ⟨J, hJ, hJcross⟩ := hLate (j+1)
  have jpos : 0 < J := by omega
  have hS : ∀ p ∈ S, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hforbid : ∀ i ≥ J, Cross (support (b i)) S →
      ¬ Outside S (support (b (i+1))) := by
    intro i hi hc ho
    have hle := g.minimal i m hm (fun r _ => hMiss r) ho hc
    exact (not_le_of_gt (hj (i+2) (by omega))) hle
  have hTail := tail_states g J jpos hJcross hforbid
  have hTailO := fun i hi => (hTail i hi).2
  let k := S.card
  let e := 3 * (k + 1)
  let d := e + 1
  have dpos : 0 < d := by dsimp [d]; omega
  obtain ⟨R, hRcard, hR, hRdisj⟩ := outside_primes S d
  obtain ⟨t, ht⟩ : R.Nonempty := card_pos.mp (hRcard ▸ dpos)
  let rMax := R.sup id
  let K := J + 7 ^ k
  let A := (k + 14 + 6 * K) ^ 3
  let C₀ := 3 + rMax * A
  let C := 2 * K + 2 * d * C₀
  let β := (∏ q ∈ R, q) + 1
  let γ := S.sup id
  have βpos : 0 < β := by dsimp [β]; omega
  have hRm : (∏ q ∈ R, q) ≤ 2 ^ β := by
    apply (show (∏ q ∈ R, q) < 2 ^ (∏ q ∈ R, q) from Nat.lt_two_pow_self).le.trans
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by dsimp [β]; omega)
  have hSm : ∀ p ∈ S, p ≤ 2 ^ γ := by
    intro p hp
    exact (Finset.le_sup (f := id) hp).trans (show γ < 2 ^ γ from Nat.lt_two_pow_self).le
  obtain ⟨u, h, hu, _, hh, hSmall, hBig⟩ := choose_horizon d C β γ βpos dpos
  let X := (h+1)^e
  have hExp : d - 1 = e := by simp [d]
  rw [hExp] at hSmall hBig
  change C * X < u ^ d at hSmall
  change C * X + 2 ^ (β*u+γ) + 10 < 2 ^ h at hBig
  have Xone : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  let N := 2 ^ h
  let V := 2 ^ (β*u+γ)
  let inner := innerIndices S b N
  let outer := outsideIndices S b N
  have hInner : inner.card ≤ (6*h+7)^k := by
    simpa [inner, N, k] using inner_count g hS hh
  have hOuter : outer.card ≤ J + (6*h+7)^k := by
    simpa [outer, N, k] using outside_count g hS hh hTailO
  have hShapeCard : J + outer.card + inner.card ≤ (2*K)*X := by
    have hK : J + (6*h+7)^k ≤ K * X := smooth_envelope k J h
    rw [Nat.mul_assoc]
    omega
  have hRare : ∀ r ∈ R, ((range N).filter fun i => r ∈ support (b i)).card ≤ C₀ * X := by
    intro r hr
    have hrS : r ∉ S := fun h => disjoint_left.mp hRdisj hr h
    have hRmax : r ≤ rMax := Finset.le_sup (f := id) hr
    have hRCount := rare_prime_count g hS hh hTailO (hR r hr) hrS
    let M := (k + 2*(6*h+6) + (J+(6*h+7)^k)*(6*h+6) + 2)^3
    have hbnd : ((range N).filter fun i => r ∈ support (b i)).card ≤ 3+r*M := by
      simpa [N, M, k] using hRCount
    have hM : M ≤ A*X := prime_envelope k J h
    calc
      _ ≤ 3+r*M := hbnd
      _ ≤ 3+rMax*(A*X) := Nat.add_le_add_left (Nat.mul_le_mul hRmax hM) _
      _ ≤ C₀*X := by
        dsimp [C₀]
        rw [Nat.add_mul, Nat.mul_assoc]
        exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left 3 Xone) _
  have hRareSmall : ((range N).filter fun i => t ∈ support (b i)).card < u^R.card := by
    rw [hRcard]
    have hC₀ : C₀ * X ≤ C * X := Nat.mul_le_mul_right X (by dsimp [C]; nlinarith)
    exact (hRare t ht).trans_lt (hC₀.trans_lt hSmall)
  let hits := R.biUnion fun r => (range N).filter fun i => r ∈ support (b i)
  let precedingHits := hits.image (fun i => i-1)
  have hMemHits : ∀ {i r : ℕ}, i < N → r ∈ R → r ∈ support (b i) → i ∈ hits := by
    intro i r hi hr hiR
    exact mem_biUnion.mpr ⟨r, hr, mem_filter.mpr ⟨mem_range.mpr hi, hiR⟩⟩
  have hHits : hits.card ≤ d*(C₀*X) := by
    calc
      _ ≤ ∑ r ∈ R, ((range N).filter fun i => r ∈ support (b i)).card := card_biUnion_le
      _ ≤ ∑ _r ∈ R, C₀*X := sum_le_sum hRare
      _ = _ := by simp [hRcard, Nat.mul_comm]
  have hPre : precedingHits.card ≤ hits.card := card_image_le
  let bad := range J ∪ outer ∪ inner ∪ hits ∪ precedingHits ∪ {N-2,N-1}
  have hBad : bad.card ≤ C*X+2 := by
    have h₁ := card_union_le (range J) outer
    rw [card_range] at h₁
    have h₂ := card_union_le (range J ∪ outer) inner
    have h₃ := card_union_le (range J ∪ outer ∪ inner) hits
    have h₄ := card_union_le (range J ∪ outer ∪ inner ∪ hits) precedingHits
    have h₅ := card_union_le (range J ∪ outer ∪ inner ∪ hits ∪ precedingHits) {N-2,N-1}
    have hhpair : ({N-2,N-1} : Finset ℕ).card ≤ 2 := by
      exact (card_insert_le _ _).trans (by simp)
    have hCX : C*X = (2*K)*X + 2*(d*(C₀*X)) := by
      dsimp [C]
      rw [Nat.add_mul, Nat.mul_assoc (2*d) C₀ X, Nat.mul_assoc 2 d (C₀*X)]
    dsimp [bad]
    rw [hCX]
    omega
  have useful : ∀ i < N, i ∉ bad → b (i+2) ≤ V := by
    intro i hi notBad
    have pieces : i ∉ range J ∧ i ∉ outer ∧ i ∉ inner ∧ i ∉ hits ∧
        i ∉ precedingHits ∧ i ≠ N-2 ∧ i ≠ N-1 := by
      simpa only [bad, mem_union, mem_insert, mem_singleton, not_or, and_assoc] using notBad
    obtain ⟨hIndex, hOut, hIn, hHit, hPrev, hLast, hLast'⟩ := pieces
    have ji : J ≤ i := by rw [mem_range] at hIndex; omega
    have iN : i+2 < N := by omega
    have hCross : Cross (support (b i)) S := by
      rcases support_class S (support (b i)) with h | h | h | h
      · exact (hOut (mem_outsideIndices.mpr ⟨hi,h⟩)).elim
      · exact (hIn (mem_innerIndices.mpr ⟨hi,h⟩)).elim
      · exact ((hTail i ji).1 h).elim
      · exact h
    have hAvoidA : Disjoint (support (b i)) R := by
      exact disjoint_left.mpr fun r hr hrR => hHit (hMemHits hi hrR hr)
    have hAvoidB : Disjoint (support (b (i+1))) R := by
      refine disjoint_left.mpr fun r hr hrR => hPrev ?_
      exact mem_image.mpr ⟨i+1, hMemHits (by omega) hrR hr, by omega⟩
    calc
      b (i+2) ≤ 2^γ * (2^β)^u :=
        good_step g hR ht hu (by omega) (by omega) hCross hAvoidA hAvoidB hSm hRm hRareSmall
      _ = V := by dsimp [V]; rw [← pow_mul, ← pow_add, Nat.add_comm]
  let low := (range N).filter fun i => b (i+2) ≤ V
  have hLow : low.card ≤ V+1 := by
    let f := fun i : ℕ => b (i+2)
    have hf : Function.Injective f := by
      intro i j he
      have := g.injective he
      omega
    have hs : low.image f ⊆ range (V+1) := by
      rintro v hv
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      have := (mem_filter.mp hi).2
      exact mem_range.mpr (by dsimp [f]; omega)
    calc
      _ = (low.image f).card := (card_image_of_injective low hf).symm
      _ ≤ (range (V+1)).card := card_le_card hs
      _ = _ := card_range _
  have hAll : range N ⊆ bad ∪ low := by
    intro i hi
    by_cases hb : i ∈ bad
    · exact mem_union_left _ hb
    · exact mem_union_right _ (mem_filter.mpr ⟨hi, useful i (mem_range.mp hi) hb⟩)
  have hCount := (card_le_card hAll).trans (card_union_le bad low)
  rw [card_range] at hCount
  change C*X+V+10 < N at hBig
  omega


/-- The body of `cover` above, with its forbiddance step taken as a hypothesis (proverF2v). -/
lemma noforbid {b : ℕ → ℕ} (g : Greedy b) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {J : ℕ} (jpos : 0 < J)
    (hJcross : Cross (support (b J)) S)
    (hforbid : ∀ i ≥ J, Cross (support (b i)) S → ¬ Outside S (support (b (i+1)))) : False := by
  classical
  have hTail := tail_states g J jpos hJcross hforbid
  have hTailO := fun i hi => (hTail i hi).2
  let k := S.card
  let e := 3 * (k + 1)
  let d := e + 1
  have dpos : 0 < d := by dsimp [d]; omega
  obtain ⟨R, hRcard, hR, hRdisj⟩ := outside_primes S d
  obtain ⟨t, ht⟩ : R.Nonempty := card_pos.mp (hRcard ▸ dpos)
  let rMax := R.sup id
  let K := J + 7 ^ k
  let A := (k + 14 + 6 * K) ^ 3
  let C₀ := 3 + rMax * A
  let C := 2 * K + 2 * d * C₀
  let β := (∏ q ∈ R, q) + 1
  let γ := S.sup id
  have βpos : 0 < β := by dsimp [β]; omega
  have hRm : (∏ q ∈ R, q) ≤ 2 ^ β := by
    apply (show (∏ q ∈ R, q) < 2 ^ (∏ q ∈ R, q) from Nat.lt_two_pow_self).le.trans
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by dsimp [β]; omega)
  have hSm : ∀ p ∈ S, p ≤ 2 ^ γ := by
    intro p hp
    exact (Finset.le_sup (f := id) hp).trans (show γ < 2 ^ γ from Nat.lt_two_pow_self).le
  obtain ⟨u, h, hu, _, hh, hSmall, hBig⟩ := choose_horizon d C β γ βpos dpos
  let X := (h+1)^e
  have hExp : d - 1 = e := by simp [d]
  rw [hExp] at hSmall hBig
  change C * X < u ^ d at hSmall
  change C * X + 2 ^ (β*u+γ) + 10 < 2 ^ h at hBig
  have Xone : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  let N := 2 ^ h
  let V := 2 ^ (β*u+γ)
  let inner := innerIndices S b N
  let outer := outsideIndices S b N
  have hInner : inner.card ≤ (6*h+7)^k := by
    simpa [inner, N, k] using inner_count g hS hh
  have hOuter : outer.card ≤ J + (6*h+7)^k := by
    simpa [outer, N, k] using outside_count g hS hh hTailO
  have hShapeCard : J + outer.card + inner.card ≤ (2*K)*X := by
    have hK : J + (6*h+7)^k ≤ K * X := smooth_envelope k J h
    rw [Nat.mul_assoc]
    omega
  have hRare : ∀ r ∈ R, ((range N).filter fun i => r ∈ support (b i)).card ≤ C₀ * X := by
    intro r hr
    have hrS : r ∉ S := fun h => disjoint_left.mp hRdisj hr h
    have hRmax : r ≤ rMax := Finset.le_sup (f := id) hr
    have hRCount := rare_prime_count g hS hh hTailO (hR r hr) hrS
    let M := (k + 2*(6*h+6) + (J+(6*h+7)^k)*(6*h+6) + 2)^3
    have hbnd : ((range N).filter fun i => r ∈ support (b i)).card ≤ 3+r*M := by
      simpa [N, M, k] using hRCount
    have hM : M ≤ A*X := prime_envelope k J h
    calc
      _ ≤ 3+r*M := hbnd
      _ ≤ 3+rMax*(A*X) := Nat.add_le_add_left (Nat.mul_le_mul hRmax hM) _
      _ ≤ C₀*X := by
        dsimp [C₀]
        rw [Nat.add_mul, Nat.mul_assoc]
        exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left 3 Xone) _
  have hRareSmall : ((range N).filter fun i => t ∈ support (b i)).card < u^R.card := by
    rw [hRcard]
    have hC₀ : C₀ * X ≤ C * X := Nat.mul_le_mul_right X (by dsimp [C]; nlinarith)
    exact (hRare t ht).trans_lt (hC₀.trans_lt hSmall)
  let hits := R.biUnion fun r => (range N).filter fun i => r ∈ support (b i)
  let precedingHits := hits.image (fun i => i-1)
  have hMemHits : ∀ {i r : ℕ}, i < N → r ∈ R → r ∈ support (b i) → i ∈ hits := by
    intro i r hi hr hiR
    exact mem_biUnion.mpr ⟨r, hr, mem_filter.mpr ⟨mem_range.mpr hi, hiR⟩⟩
  have hHits : hits.card ≤ d*(C₀*X) := by
    calc
      _ ≤ ∑ r ∈ R, ((range N).filter fun i => r ∈ support (b i)).card := card_biUnion_le
      _ ≤ ∑ _r ∈ R, C₀*X := sum_le_sum hRare
      _ = _ := by simp [hRcard, Nat.mul_comm]
  have hPre : precedingHits.card ≤ hits.card := card_image_le
  let bad := range J ∪ outer ∪ inner ∪ hits ∪ precedingHits ∪ {N-2,N-1}
  have hBad : bad.card ≤ C*X+2 := by
    have h₁ := card_union_le (range J) outer
    rw [card_range] at h₁
    have h₂ := card_union_le (range J ∪ outer) inner
    have h₃ := card_union_le (range J ∪ outer ∪ inner) hits
    have h₄ := card_union_le (range J ∪ outer ∪ inner ∪ hits) precedingHits
    have h₅ := card_union_le (range J ∪ outer ∪ inner ∪ hits ∪ precedingHits) {N-2,N-1}
    have hhpair : ({N-2,N-1} : Finset ℕ).card ≤ 2 := by
      exact (card_insert_le _ _).trans (by simp)
    have hCX : C*X = (2*K)*X + 2*(d*(C₀*X)) := by
      dsimp [C]
      rw [Nat.add_mul, Nat.mul_assoc (2*d) C₀ X, Nat.mul_assoc 2 d (C₀*X)]
    dsimp [bad]
    rw [hCX]
    omega
  have useful : ∀ i < N, i ∉ bad → b (i+2) ≤ V := by
    intro i hi notBad
    have pieces : i ∉ range J ∧ i ∉ outer ∧ i ∉ inner ∧ i ∉ hits ∧
        i ∉ precedingHits ∧ i ≠ N-2 ∧ i ≠ N-1 := by
      simpa only [bad, mem_union, mem_insert, mem_singleton, not_or, and_assoc] using notBad
    obtain ⟨hIndex, hOut, hIn, hHit, hPrev, hLast, hLast'⟩ := pieces
    have ji : J ≤ i := by rw [mem_range] at hIndex; omega
    have iN : i+2 < N := by omega
    have hCross : Cross (support (b i)) S := by
      rcases support_class S (support (b i)) with h | h | h | h
      · exact (hOut (mem_outsideIndices.mpr ⟨hi,h⟩)).elim
      · exact (hIn (mem_innerIndices.mpr ⟨hi,h⟩)).elim
      · exact ((hTail i ji).1 h).elim
      · exact h
    have hAvoidA : Disjoint (support (b i)) R := by
      exact disjoint_left.mpr fun r hr hrR => hHit (hMemHits hi hrR hr)
    have hAvoidB : Disjoint (support (b (i+1))) R := by
      refine disjoint_left.mpr fun r hr hrR => hPrev ?_
      exact mem_image.mpr ⟨i+1, hMemHits (by omega) hrR hr, by omega⟩
    calc
      b (i+2) ≤ 2^γ * (2^β)^u :=
        good_step g hR ht hu (by omega) (by omega) hCross hAvoidA hAvoidB hSm hRm hRareSmall
      _ = V := by dsimp [V]; rw [← pow_mul, ← pow_add, Nat.add_comm]
  let low := (range N).filter fun i => b (i+2) ≤ V
  have hLow : low.card ≤ V+1 := by
    let f := fun i : ℕ => b (i+2)
    have hf : Function.Injective f := by
      intro i j he
      have := g.injective he
      omega
    have hs : low.image f ⊆ range (V+1) := by
      rintro v hv
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      have := (mem_filter.mp hi).2
      exact mem_range.mpr (by dsimp [f]; omega)
    calc
      _ = (low.image f).card := (card_image_of_injective low hf).symm
      _ ≤ (range (V+1)).card := card_le_card hs
      _ = _ := card_range _
  have hAll : range N ⊆ bad ∪ low := by
    intro i hi
    by_cases hb : i ∈ bad
    · exact mem_union_left _ hb
    · exact mem_union_right _ (mem_filter.mpr ⟨hi, useful i (mem_range.mp hi) hb⟩)
  have hCount := (card_le_card hAll).trans (card_union_le bad low)
  rw [card_range] at hCount
  change C*X+V+10 < N at hBig
  omega

end A352098Proof

-- (the embedded copy of reductions/oeis-a352098.R1.lean is dropped here: this file imports it)

-- Step oeis-a352098.R1.H1: hypothesis H1 of reduction oeis-a352098.R1
-- Credit: @shtorin
-- uses note #765928 (proof plan: case split on alternation, removing a prime power, three pairs)
-- H1 := ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → S.card = 2 →   (∀ p ∈ S, {n : ℕ | p ∣ a (n+1)}.Infinite) →   {n : ℕ | Disjoint (a (n+2)).primeFactors S ∧     ((a (n+1)).primeFactors ∩ S).Nonempty ∧     ((a (n+1)).primeFactors ∩ S).card < om (a (n+1)) ∧     ((a (n+1)).primeFactors ∩ S).card < S.card}.Infinite

namespace OMA.H1aux
open OMA.S_oeis_a352098

section

lemma size_prefix (n : ℕ) : (prefixList n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixList, ih]

lemma stable (r n m : ℕ) (hr : r < n+2) (hm : n ≤ m) :
    (prefixList m).getD r 0 = (prefixList n).getD r 0 := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [prefixList, List.getD_append, ih]
    rw [size_prefix]; omega

lemma read_at (n r : ℕ) (hr : r < n+2) : (prefixList n).getD r 0 = a (r+1) := by
  unfold a
  rw [Nat.add_sub_cancel]
  exact (stable r n (n+r+1) hr (by omega)).symm.trans
    (stable r (r+1) (n+r+1) (by omega) (by omega))

lemma appended (n : ℕ) : next (prefixList n) = a (n+3) := by
  have h := read_at (n+1) (n+2) (by omega)
  rw [prefixList, List.getD_append_right, size_prefix, Nat.sub_self] at h
  · exact h
  · rw [size_prefix]

lemma last_two (n : ℕ) : ∃ t, (prefixList n).reverse = a (n+2) :: a (n+1) :: t := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨a (n+1) :: t, by simp [prefixList, ht, appended]⟩

lemma fresh (l : List ℕ) {i j p : ℕ} (hi : 2 ≤ om i) (hj : 0 < j)
    (hp : p.Prime) (hpi : p ∣ i) (hpj : ¬p ∣ j) :
    ∃ k : ℕ, k ∉ l ∧ Nat.gcd j k = 1 ∧ 1 < Nat.gcd i k ∧
      om (Nat.gcd i k) < om i ∧ om (Nat.gcd i k) < om k := by
  let bound := l.toFinset.sup id
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (bound+i+j+p+1)
  have hipos : 0 < i := by
    by_contra! z
    have hi0 : i = 0 := by omega
    simp [hi0, om] at hi
  have hqi : ¬q ∣ i := fun h => by have := Nat.le_of_dvd hipos h; omega
  have hqj : ¬q ∣ j := fun h => by have := Nat.le_of_dvd hj h; omega
  have hqp : q ≠ p := by omega
  have hbig : q ≤ q*p := Nat.le_mul_of_pos_right q hp.pos
  have hg : Nat.gcd i (q*p) = p := by
    rw [Nat.gcd_comm]; exact Nat.gcd_mul_of_coprime_of_dvd (hprime.coprime_iff_not_dvd.mpr hqi) hpi
  have hom : om (q*p) = 2 := by
    simp [om, Nat.primeFactors_mul hprime.ne_zero hp.ne_zero, hprime, hp, hqp]
  refine ⟨q*p, ?_, ?_, by rw [hg]; exact hp.one_lt, ?_, ?_⟩
  · intro h
    have hle : q*p ≤ bound := Finset.le_sup (f := id) (List.mem_toFinset.mpr h)
    omega
  · exact ((hprime.coprime_iff_not_dvd.mpr hqj).mul_left (hp.coprime_iff_not_dvd.mpr hpj)).symm
  · have hone : om (Nat.gcd i (q*p)) = 1 := by simp [hg, om, hp]
    omega
  · rw [hg, hom]; simp [om, hp]

lemma shape (n : ℕ) : (prefixList n).Nodup ∧ (∀ x ∈ prefixList n, 2 ≤ om x) ∧
    (∃ p : ℕ, p.Prime ∧ p ∣ a (n+1) ∧ ¬p ∣ a (n+2)) ∧
    (n = 0 ∨ (a (n+1)).Coprime (a (n+2))) := by
  induction n with
  | zero =>
    refine ⟨by decide, ?_, ⟨2, by decide, ?_, ?_⟩, Or.inl rfl⟩
    · intro x hx
      change x ∈ [6,15] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · change 2 ≤ (2*3 : ℕ).primeFactors.card
        rw [Nat.primeFactors_mul (by decide : 2 ≠ 0) (by decide : 3 ≠ 0)]
        simp [show Nat.Prime 2 by decide, show Nat.Prime 3 by decide]
      · change 2 ≤ (3*5 : ℕ).primeFactors.card
        rw [Nat.primeFactors_mul (by decide : 3 ≠ 0) (by decide : 5 ≠ 0)]
        simp [show Nat.Prime 3 by decide, show Nat.Prime 5 by decide]
    · change 2 ∣ 6; decide
    · change ¬2 ∣ 15; decide
  | succ n ih =>
    obtain ⟨nd, valid, ⟨p, hp, hpi, hpj⟩, _⟩ := ih
    obtain ⟨t, ht⟩ := last_two n
    have hi : a (n+1) ∈ prefixList n := by
      apply List.mem_reverse.mp; rw [ht]; simp
    have hj : a (n+2) ∈ prefixList n := by
      apply List.mem_reverse.mp; rw [ht]; simp
    have hjpos : 1 < a (n+2) := by
      have h := valid _ hj
      by_contra! hsmall
      interval_cases a (n+2) <;> simp [om] at h
    let k := next (prefixList n)
    have hk : k ∉ prefixList n ∧ Nat.gcd (a (n+2)) k = 1 ∧ 1 < Nat.gcd (a (n+1)) k ∧
        om (Nat.gcd (a (n+1)) k) < om (a (n+1)) ∧ om (Nat.gcd (a (n+1)) k) < om k := by
      dsimp only [k, next]; rw [ht]
      exact Nat.sInf_mem (fresh _ (valid _ hi) (by omega) hp hpi hpj)
    have omk : 2 ≤ om k := by
      have hg := Nat.nonempty_primeFactors.mpr hk.2.2.1
      have := Finset.card_pos.mpr hg
      have h := hk.2.2.2.2
      unfold om at h ⊢; omega
    refine ⟨?_, ?_, ⟨(a (n+2)).minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd _, ?_⟩, Or.inr ?_⟩
    · rw [prefixList, List.nodup_append_comm]; simpa [k] using And.intro hk.1 nd
    · intro x hx
      rw [prefixList, List.mem_append, List.mem_singleton] at hx
      exact hx.elim (valid x) (fun e => e ▸ omk)
    · change ¬(a (n+2)).minFac ∣ a (n+3)
      rw [← appended]
      intro hd
      have h := Nat.dvd_gcd (Nat.minFac_dvd _) hd
      change (a (n+2)).minFac ∣ Nat.gcd (a (n+2)) k at h
      rw [hk.2.1] at h
      have := (Nat.minFac_prime (by omega : a (n+2) ≠ 1)).one_lt
      have := Nat.le_of_dvd Nat.one_pos h; omega

    · change (a (n+2)).Coprime (a (n+3))
      rw [← appended]; exact hk.2.1

lemma distinct {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (eq : a m = a n) : m = n := by
  let l := prefixList (m+n)
  have hlen : l.length = m+n+2 := size_prefix _
  have hread (r : ℕ) (hr : 1 ≤ r) (hs : r ≤ m+n) : l[r-1]'(by omega) = a r := by
    rw [← List.getD_eq_getElem l 0]
    simpa [l, Nat.sub_add_cancel hr] using read_at (m+n) (r-1) (by omega)
  have aux := ((shape (m+n)).1.getElem_inj_iff (i := m-1) (j := n-1) (hi := by rw [size_prefix]; omega) (hj := by rw [size_prefix]; omega)).mp
    ((hread m hm (by omega)).trans (eq.trans (hread n hn (by omega)).symm))
  omega

lemma appears (k : ℕ) (h :
    {n : ℕ | Nat.gcd (a (n+2)) k = 1 ∧ 1 < Nat.gcd (a (n+1)) k ∧
      om (Nat.gcd (a (n+1)) k) < om (a (n+1)) ∧ om (Nat.gcd (a (n+1)) k) < om k}.Infinite) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
  by_contra miss
  have inj : Function.Injective (fun n : ℕ => a (n+3)) := by
    intro i j e; have := distinct (by omega : 1 ≤ i+3) (by omega : 1 ≤ j+3) e; omega
  apply h
  apply ((Set.finite_Iic k).preimage inj.injOn).subset
  intro n hn
  have absent : k ∉ prefixList n := by
    intro hk
    obtain ⟨r, hr, er⟩ := List.mem_iff_getElem.mp hk
    have sz := size_prefix n
    apply miss
    refine ⟨r+1, by omega, ?_⟩
    rw [← read_at n r (by omega), List.getD_eq_getElem _ _ hr, er]
  change a (n+3) ≤ k
  rw [← appended]
  obtain ⟨t, ht⟩ := last_two n
  unfold next; rw [ht]
  exact Nat.sInf_le ⟨absent, hn⟩

end

lemma term_card (n : ℕ) (hn : 1 ≤ n) : 2 ≤ om (a n) := by
  apply (shape n).2.1
  unfold a; rw [List.getD_eq_getElem _ _ (by rw [size_prefix]; omega)]
  exact List.getElem_mem ..

lemma term_gt_one (n : ℕ) (hn : 1 ≤ n) : 1 < a n := by
  have card := term_card n hn
  by_contra! hs
  interval_cases a n <;> simp [om] at card


def Adm (n k : ℕ) : Prop := k ∉ prefixList n ∧ Nat.gcd (a (n+2)) k = 1 ∧ 1 < Nat.gcd (a (n+1)) k ∧
      om (Nat.gcd (a (n+1)) k) < om (a (n+1)) ∧ om (Nat.gcd (a (n+1)) k) < om k

lemma chosen (n : ℕ) : Adm n (a (n+3)) := by
  obtain ⟨nd, valid, ⟨p, hp, hpi, hpj⟩, _⟩ := shape n
  obtain ⟨t, ht⟩ := last_two n
  have hi : a (n+1) ∈ prefixList n := by apply List.mem_reverse.mp; rw [ht]; simp
  have hjpos : 1 < a (n+2) := term_gt_one _ (by omega)
  rw [← appended]
  unfold next; rw [ht]
  exact Nat.sInf_mem (fresh _ (valid _ hi) (by omega) hp hpi hpj)

lemma minimal (n k : ℕ) (h : Adm n k) : a (n+3) ≤ k := by
  rw [← appended]; obtain ⟨t, ht⟩ := last_two n; unfold next; rw [ht]; exact Nat.sInf_le h

lemma not_mem (n k : ℕ) (h : ∀ r, r < n+2 → a (r+1) ≠ k) : k ∉ prefixList n := by
  intro hk
  obtain ⟨r, hr, er⟩ := List.mem_iff_getElem.mp hk
  have sz := size_prefix n
  apply h r (by omega)
  rw [← read_at n r (by omega), List.getD_eq_getElem _ _ hr, er]

lemma cop (n : ℕ) : (a (n+2)).Coprime (a (n+3)) := (shape (n+1)).2.2.2.resolve_left (by omega)

lemma pf_remove {X q : ℕ} (hq : q.Prime) (hX : X ≠ 0) (i : ℕ) (hi : i ≠ 0) :
    (Nat.gcd i (X / q ^ X.factorization q)).primeFactors = (Nat.gcd i X).primeFactors.erase q := by
  have hk : X / q ^ X.factorization q ≠ 0 := (Nat.ordCompl_pos q hX).ne'
  ext r
  simp only [Finset.mem_erase, Nat.mem_primeFactors, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨hr, ⟨hri, hrk⟩, _⟩
    refine ⟨?_, hr, ⟨hri, hrk.trans (Nat.ordCompl_dvd X q)⟩, Nat.gcd_ne_zero_left hi⟩
    rintro rfl
    exact Nat.not_dvd_ordCompl hq hX hrk
  · rintro ⟨hrq, hr, ⟨hri, hrX⟩, _⟩
    refine ⟨hr, ⟨hri, Nat.dvd_ordCompl_of_dvd_not_dvd hrX ?_⟩, Nat.gcd_ne_zero_left hi⟩
    intro h
    exact hrq ((Nat.prime_dvd_prime_iff_eq hq hr).mp h).symm

lemma pf_remove' {X q : ℕ} (hq : q.Prime) (hX : X ≠ 0) :
    (X / q ^ X.factorization q).primeFactors = X.primeFactors.erase q := by
  have h := pf_remove hq hX X hX
  rwa [Nat.gcd_self, Nat.gcd_eq_right (Nat.ordCompl_dvd X q)] at h

lemma remove_contra {p q N M m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hB : ∀ n ≥ N, (p ∣ a n ↔ q ∣ a n)) (hM : ∀ r ≤ N, a r ≤ M) (hm : N ≤ m)
    (hpX : p ∣ a (m+3)) (hk : M < a (m+3) / q ^ (a (m+3)).factorization q) : False := by
  have hX0 : a (m+3) ≠ 0 := by have := term_gt_one (m+3) (by omega); omega
  have hqX : q ∣ a (m+3) := (hB (m+3) (by omega)).mp hpX
  obtain ⟨_, hjX, hgi, hom1, hom2⟩ := chosen m
  have hi0 : a (m+1) ≠ 0 := by have := term_gt_one (m+1) (by omega); omega
  have hpfk := pf_remove' hq hX0
  have hpfg := pf_remove hq hX0 (a (m+1)) hi0
  set X := a (m+3) with hXdef
  set k := X / q ^ X.factorization q with hkdef
  have hkX : k ∣ X := Nat.ordCompl_dvd X q
  have hk0 : k ≠ 0 := (Nat.ordCompl_pos q hX0).ne'
  have hpk : p ∣ k := by
    have : p ∈ k.primeFactors := by rw [hpfk]; simp [hpq, hp, hpX, hX0]
    exact Nat.dvd_of_mem_primeFactors this
  have hqk : ¬ q ∣ k := Nat.not_dvd_ordCompl hq hX0
  have hkX_lt : k < X := by
    have h1 := Nat.ordProj_mul_ordCompl_eq_self X q
    have hv : 1 ≤ X.factorization q := (hq.dvd_iff_one_le_factorization hX0).mp hqX
    have h2 : q ≤ q ^ X.factorization q := Nat.le_self_pow (by omega) q
    have := hq.two_le
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    rw [← hkdef] at h1
    nlinarith
  have hadm : Adm m k := by
    refine ⟨not_mem m k ?_, Nat.Coprime.coprime_dvd_right hkX hjX, ?_, ?_, ?_⟩
    · intro r hr he
      by_cases hrN : r + 1 ≤ N
      · have := hM (r+1) hrN; omega
      · have := hB (r+1) (by omega); rw [he] at this; exact hqk (this.mp hpk)
    · rw [← Nat.nonempty_primeFactors, hpfg]
      obtain ⟨r, hr⟩ := Nat.nonempty_primeFactors.mpr hgi
      by_cases hrq : r = q
      · subst hrq
        refine ⟨p, ?_⟩
        have hqi : r ∣ a (m+1) := (Nat.dvd_of_mem_primeFactors hr).trans (Nat.gcd_dvd_left _ _)
        have hpi := (hB (m+1) (by omega)).mpr hqi
        rw [Finset.mem_erase, Nat.mem_primeFactors]
        exact ⟨hpq, hp, Nat.dvd_gcd hpi hpX, Nat.gcd_ne_zero_left hi0⟩
      · exact ⟨r, Finset.mem_erase.mpr ⟨hrq, hr⟩⟩
    · unfold om at hom1 ⊢; rw [hpfg]
      exact lt_of_le_of_lt (Finset.card_erase_le) hom1
    · unfold om at hom2 ⊢; rw [hpfg, hpfk]
      by_cases hqG : q ∈ (Nat.gcd (a (m+1)) X).primeFactors
      · rw [Finset.card_erase_of_mem hqG, Finset.card_erase_of_mem (Nat.mem_primeFactors.mpr ⟨hq, hqX, hX0⟩)]
        have : 1 ≤ (Nat.gcd (a (m+1)) X).primeFactors.card := Finset.card_pos.mpr ⟨q, hqG⟩
        omega
      · apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨p, Finset.mem_erase.mpr ⟨hpq, Nat.mem_primeFactors.mpr ⟨hp, hpX, hX0⟩⟩, ?_⟩
          intro hpG
          apply hqG
          have hpG' := (Finset.mem_erase.mp hpG).2
          have hpi : p ∣ a (m+1) := (Nat.dvd_of_mem_primeFactors hpG').trans (Nat.gcd_dvd_left _ _)
          have hqi := (hB (m+1) (by omega)).mp hpi
          exact Nat.mem_primeFactors.mpr ⟨hq, Nat.dvd_gcd hqi hqX, Nat.gcd_ne_zero_left hi0⟩
        · apply Finset.erase_subset_erase
          exact Nat.primeFactors_mono (Nat.gcd_dvd_right _ _) hX0
  have := minimal m k hadm
  omega

lemma caseB {p q N : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hB : ∀ n ≥ N, (p ∣ a n ↔ q ∣ a n)) : False := by
  let M := (Finset.range (N+1)).sup a
  have hM : ∀ r ≤ N, a r ≤ M := fun r hr => Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega))
  have inj : Function.Injective (fun r : ℕ => a (r+3)) := by
    intro x y e; have := distinct (by omega : 1 ≤ x+3) (by omega : 1 ≤ y+3) e; omega
  have hfin : {m : ℕ | a (m+3) ≤ M*M}.Finite := (Set.finite_Iic (M*M)).preimage inj.injOn
  obtain ⟨K0, hK0⟩ := hfin.bddAbove
  obtain ⟨n, hpn, hn⟩ := (OMA.R_oeis_a352098_R1.prime_recurs hp).exists_gt (N + K0 + 3)
  have hpX : p ∣ a ((n-2)+3) := by rw [show n - 2 + 3 = n + 1 by omega]; exact hpn
  have hbig : M*M < a ((n-2)+3) := by
    by_contra h
    have := hK0 (show n - 2 ∈ {m : ℕ | a (m+3) ≤ M*M} from by simpa using h)
    omega
  have hm : N ≤ n - 2 := by omega
  set X := a ((n-2)+3) with hX
  have hX0 : X ≠ 0 := by have := term_gt_one ((n-2)+3) (by omega); omega
  have hqX : q ∣ X := (hB _ (by omega)).mp hpX
  by_cases hk1 : M < X / q ^ X.factorization q
  · exact remove_contra hp hq hpq hB hM hm hpX hk1
  by_cases hk2 : M < X / p ^ X.factorization p
  · exact remove_contra hq hp hpq.symm (fun n hn => (hB n hn).symm) hM hm hqX hk2
  have h1 := Nat.ordProj_mul_ordCompl_eq_self X q
  have h2 := Nat.ordProj_mul_ordCompl_eq_self X p
  have hcop : (q ^ X.factorization q).Coprime (p ^ X.factorization p) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hq hp).mpr hpq.symm)
  have hdvd : q ^ X.factorization q ∣ X / p ^ X.factorization p := by
    apply hcop.dvd_of_dvd_mul_left
    rw [h2]
    exact Nat.ordProj_dvd X q
  have hle := Nat.le_of_dvd (Nat.ordCompl_pos p hX0) hdvd
  have : X ≤ M * M := by
    calc X = q ^ X.factorization q * (X / q ^ X.factorization q) := h1.symm
      _ ≤ (X / p ^ X.factorization p) * (X / q ^ X.factorization q) := Nat.mul_le_mul_right _ hle
      _ ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
  omega

def G (p q : ℕ) : Set ℕ :=
  {n | ¬ p ∣ a (n+2) ∧ ¬ q ∣ a (n+2) ∧ Xor (p ∣ a (n+1)) (q ∣ a (n+1))}

lemma not_both {p x y : ℕ} (hp : p.Prime) (hc : x.Coprime y) (hx : p ∣ x) (hy : p ∣ y) : False :=
  hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd ((hc.coprime_dvd_left hx).coprime_dvd_right hy) dvd_rfl)

lemma dich {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (G p q).Infinite ∨ ∃ N, ∀ n ≥ N, Xor (p ∣ a n) (q ∣ a n) := by
  by_cases hG : (G p q).Infinite
  · exact Or.inl hG
  right
  rw [Set.not_infinite] at hG
  obtain ⟨N0, hN0⟩ := hG.bddAbove
  have step : ∀ n ≥ N0, Xor (p ∣ a (n+2)) (q ∣ a (n+2)) → Xor (p ∣ a (n+3)) (q ∣ a (n+3)) := by
    intro n hn hx
    have hnot : n+1 ∉ G p q := fun hm => by have := hN0 hm; omega
    have hc := cop n
    simp only [G, Set.mem_ofPred_eq, not_and_or, not_not] at hnot
    rcases hx with ⟨hp2, hq2⟩ | ⟨hq2, hp2⟩
    · have : ¬ p ∣ a (n+3) := fun h => not_both hp hc hp2 h
      rcases hnot with h | h | h
      · exact absurd h this
      · exact Or.inr ⟨h, this⟩
      · exact absurd (Or.inl ⟨hp2, hq2⟩) h
    · have : ¬ q ∣ a (n+3) := fun h => not_both hq hc hq2 h
      rcases hnot with h | h | h
      · exact Or.inl ⟨h, this⟩
      · exact absurd h this
      · exact absurd (Or.inr ⟨hq2, hp2⟩) h
  by_cases hex : ∃ n ≥ N0 + 2, Xor (p ∣ a n) (q ∣ a n)
  · obtain ⟨n0, hn0, hx0⟩ := hex
    refine ⟨n0, fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => exact hx0
    | succ m hm ih =>
      have := step (m-2) (by omega) (by rw [show m - 2 + 2 = m by omega]; exact ih)
      rwa [show m - 2 + 3 = m + 1 by omega] at this
  · push Not at hex
    exfalso
    exact caseB hp hq hpq (N := N0 + 2) (fun n hn => by
      have := hex n hn
      constructor <;> intro h <;> by_contra h' <;>
        exact this (by first | exact Or.inl ⟨h, h'⟩ | exact Or.inr ⟨h, h'⟩))

lemma inter_single {p q x : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hx0 : x ≠ 0)
    (hx : Xor (p ∣ x) (q ∣ x)) : (x.primeFactors ∩ {p, q}).card = 1 := by
  rw [Finset.card_eq_one]
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨p, ?_⟩
    ext r; simp only [Finset.mem_inter, Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl | rfl⟩
      · rfl
      · tauto
    · rintro rfl; exact ⟨⟨hp, h1, hx0⟩, Or.inl rfl⟩
  · refine ⟨q, ?_⟩
    ext r; simp only [Finset.mem_inter, Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl | rfl⟩
      · tauto
      · rfl
    · rintro rfl; exact ⟨⟨hq, h1, hx0⟩, Or.inr rfl⟩

lemma appear_pair {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s) (hG : (G r s).Infinite)
    (j : ℕ) : ∃ n, 1 ≤ n ∧ a n = r^(j+1) * s := by
  have hk0 : r^(j+1) * s ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ hr.ne_zero) hs.ne_zero
  have hpfk : (r^(j+1) * s).primeFactors = {r, s} := by
    rw [Nat.primeFactors_mul (pow_ne_zero _ hr.ne_zero) hs.ne_zero,
      Nat.primeFactors_prime_pow (by omega) hr, hs.primeFactors]; rfl
  apply appears
  apply hG.mono
  rintro n ⟨hr2, hs2, hx⟩
  have hi0 : a (n+1) ≠ 0 := by have := term_gt_one (n+1) (by omega); omega
  have hcard := inter_single hr hs hrs hi0 hx
  have hpg : (Nat.gcd (a (n+1)) (r^(j+1) * s)).primeFactors = (a (n+1)).primeFactors ∩ {r, s} := by
    rw [Nat.primeFactors_gcd hi0 hk0, hpfk]
  have hic := term_card (n+1) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Nat.Coprime.mul_right (((hr.coprime_iff_not_dvd.mpr hr2).symm).pow_right _)
      (hs.coprime_iff_not_dvd.mpr hs2).symm
  · rw [← Nat.nonempty_primeFactors, hpg]; exact Finset.card_pos.mp (by omega)
  · unfold om at hic ⊢; rw [hpg]; omega
  · unfold om; rw [hpg, hpfk, hcard, Finset.card_pair hrs]; omega

lemma alt_of_far {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime) (hu : u.Prime) (hv : v.Prime)
    (huv : u ≠ v) (hpu : p < u) (hpv : p < v) (hqu : q < u) (hqv : q < v)
    {N : ℕ} (hN : ∀ n ≥ N, Xor (p ∣ a n) (q ∣ a n)) :
    ∃ N', ∀ n ≥ N', Xor (u ∣ a n) (v ∣ a n) := by
  rcases dich hu hv huv with h | h
  swap; exact h
  exfalso
  let M := (Finset.range N).sup a
  obtain ⟨n, hn1, hn⟩ := appear_pair hu hv huv h M
  have hbig : M < u^(M+1) * v := by
    have h1 : M < u^(M+1) := lt_of_lt_of_le (Nat.lt_pow_self hu.one_lt) (Nat.pow_le_pow_right hu.pos (by omega))
    exact lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ hv.pos)
  have hnN : N ≤ n := by
    by_contra hlt
    have := Finset.le_sup (f := a) (Finset.mem_range.mpr (show n < N by omega))
    rw [hn] at this; omega
  have far : ∀ w, w.Prime → w < u → w < v → ¬ w ∣ a n := by
    intro w hw hwu hwv hd
    rw [hn] at hd
    rcases (Nat.Prime.dvd_mul hw).mp hd with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hw hu).mp (hw.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq hw hv).mp h; omega
  have := hN n hnN
  rcases this with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact far p hp hpu hpv h1
  · exact far q hq hqu hqv h1

end OMA.H1aux

open OMA.S_oeis_a352098 OMA.H1aux in
theorem OMA.priorH1 : OMA.R_oeis_a352098_R1.H1 := by
  intro S hS hc _
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hc
  have hp := hS p (by simp)
  have hq := hS q (by simp)
  have key : (G p q).Infinite := by
    rcases dich hp hq hpq with h | ⟨N, hN⟩
    · exact h
    exfalso
    obtain ⟨r, hr1, hr⟩ := Nat.exists_infinite_primes (p+q+1)
    obtain ⟨s, hs1, hs⟩ := Nat.exists_infinite_primes (r+1)
    obtain ⟨t, ht1, ht⟩ := Nat.exists_infinite_primes (s+1)
    obtain ⟨N1, h1⟩ := alt_of_far hp hq hr hs (by omega) (by omega) (by omega) (by omega) (by omega) hN
    obtain ⟨N2, h2⟩ := alt_of_far hp hq hr ht (by omega) (by omega) (by omega) (by omega) (by omega) hN
    obtain ⟨N3, h3⟩ := alt_of_far hp hq hs ht (by omega) (by omega) (by omega) (by omega) (by omega) hN
    have x1 := h1 (N1+N2+N3) (by omega)
    have x2 := h2 (N1+N2+N3) (by omega)
    have x3 := h3 (N1+N2+N3) (by omega)
    rcases x1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases x2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases x3 with ⟨_, _⟩ | ⟨_, _⟩ <;> contradiction
  apply key.mono
  rintro n ⟨hp2, hq2, hx⟩
  have hi0 : a (n+1) ≠ 0 := by have := OMA.H1aux.term_gt_one (n+1) (by omega); omega
  have hcard := inter_single hp hq hpq hi0 hx
  have hic := OMA.H1aux.term_card (n+1) (by omega)
  refine ⟨?_, Finset.card_pos.mp (by omega), by unfold om at hic ⊢; omega, by rw [Finset.card_pair hpq]; omega⟩
  rw [Finset.disjoint_right]
  intro r hr hr'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact hp2 (Nat.dvd_of_mem_primeFactors hr')
  · exact hq2 (Nat.dvd_of_mem_primeFactors hr')

/-!
# Adapter for the public A352098 statement and two-prime reduction

The sequence is the definition by @max-otc. The proof uses the prior
R1 recurrence by @kelanok and the H1 coverage argument by @shtorin.
-/

namespace A352098Proof

open OMA.S_oeis_a352098

private lemma inter_card_lt_iff (A B : Finset ℕ) :
    (A ∩ B).card < A.card ↔ ¬ A ⊆ B := by
  constructor
  · intro h hAB
    rw [Finset.inter_eq_left.mpr hAB] at h
    exact (lt_irrefl _ h)
  · intro h
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.inter_subset_left, fun e => h (Finset.inter_eq_left.mp e)⟩

private lemma cross_iff_gcd {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Cross (support x) (support y) ↔
      1 < Nat.gcd x y ∧ om (Nat.gcd x y) < om x ∧ om (Nat.gcd x y) < om y := by
  have hg := Nat.primeFactors_gcd hx hy
  have hnon : (support x ∩ support y).Nonempty ↔ 1 < Nat.gcd x y := by
    rw [← hg, Nat.nonempty_primeFactors]
  have hleft := inter_card_lt_iff (support x) (support y)
  have hright := inter_card_lt_iff (support y) (support x)
  have hs : support y ∩ support x = support x ∩ support y := Finset.inter_comm _ _
  rw [hs] at hright
  unfold Cross om
  rw [hg, hnon, hleft, hright]

theorem exact_greedy : Greedy (fun n => a (n + 1)) := by
  have ha (i : ℕ) : 0 < a (i + 1) :=
    Nat.zero_lt_of_lt (OMA.H1aux.term_gt_one _ (by omega))
  refine ⟨rfl, rfl, ha, fun i => OMA.H1aux.term_card _ (by omega), ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h := OMA.H1aux.distinct (m := i + 1) (n := j + 1) (by omega) (by omega) hij
    exact Nat.succ.inj h
  · intro i hi
    have h := (OMA.H1aux.shape i).2.2.2.resolve_left (Nat.ne_of_gt hi)
    exact h.disjoint_primeFactors
  · intro i
    exact (cross_iff_gcd (ha i).ne' (ha (i + 2)).ne').mpr (OMA.H1aux.chosen i).2.2
  · intro i k hk hnew hdis hcross
    apply OMA.H1aux.minimal i k
    refine ⟨OMA.H1aux.not_mem i k hnew, ?_, (cross_iff_gcd (ha i).ne' hk.ne').mp hcross⟩
    exact (Nat.disjoint_primeFactors (ha (i + 1)).ne' hk.ne').mp hdis

private lemma appears_two_primes (k : ℕ) (hk : k ≠ 0) (hc : (support k).card = 2) :
    ∃ n ≥ 1, a n = k := by
  have hp : ∀ p ∈ support k, p.Prime := fun _ h => Nat.prime_of_mem_primeFactors h
  have hstages := OMA.priorH1 (support k) hp hc
    (fun p hp' => OMA.R_oeis_a352098_R1.prime_recurs (hp p hp'))
  apply OMA.H1aux.appears k (hstages.mono ?_)
  intro i hi
  obtain ⟨hdis, hne, hleft, hright⟩ := hi
  refine ⟨(Nat.disjoint_primeFactors (exact_greedy.positive (i + 1)).ne' hk).mp hdis,
    (cross_iff_gcd (exact_greedy.positive i).ne' hk).mp ⟨hne, ?_, ?_⟩⟩
  · intro hs
    rw [Finset.inter_eq_left.mpr hs] at hleft
    exact (lt_irrefl _ hleft)
  · intro hs
    rw [Finset.inter_eq_right.mpr hs] at hright
    exact (lt_irrefl _ hright)

theorem late_cross (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (hc : 2 ≤ S.card) :
    ∀ J : ℕ, ∃ i ≥ J, Cross (support (a (i + 1))) S := by
  intro J
  obtain ⟨p, hpS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hp := hS p hpS
  obtain ⟨q, hq_large, hq⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  have hqS : q ∉ S := by
    intro h
    have hq_small : q ≤ S.sup id := Finset.le_sup (f := id) h
    omega
  have hpq : p ≠ q := fun h => hqS (h ▸ hpS)
  let B := (Finset.range J).sup (fun i => a (i + 1))
  let k := p * q ^ (B + 1)
  have hk0 : k ≠ 0 := Nat.mul_ne_zero hp.ne_zero (pow_ne_zero _ hq.ne_zero)
  have hk_support : support k = {p, q} := by
    dsimp only [support, k]
    rw [Nat.primeFactors_mul hp.ne_zero (pow_ne_zero _ hq.ne_zero), hp.primeFactors,
      Nat.primeFactors_prime_pow (Nat.succ_ne_zero B) hq, Finset.singleton_union]
  have hkB : B < k := by
    calc
      B < B + 1 := Nat.lt_succ_self B
      _ < q ^ (B + 1) := Nat.lt_pow_self hq.one_lt
      _ ≤ k := Nat.le_mul_of_pos_left _ hp.pos
  obtain ⟨n, hn, heq⟩ := appears_two_primes k hk0 (by rw [hk_support, Finset.card_pair hpq])
  let i := n - 1
  have hi : i + 1 = n := Nat.sub_add_cancel hn
  have ha : a (i + 1) = k := by rw [hi, heq]
  refine ⟨i, ?_, ?_⟩
  · by_contra! hj
    have hbound : a (i + 1) ≤ B :=
      Finset.le_sup (f := fun j => a (j + 1)) (Finset.mem_range.mpr hj)
    rw [ha] at hbound
    exact (not_le_of_gt hkB) hbound
  · rw [ha, hk_support]
    refine ⟨⟨p, Finset.mem_inter.mpr ⟨by simp, hpS⟩⟩,
      fun hs => hqS (hs (by simp)), ?_⟩
    intro hs
    have hsub : S ⊆ {p} := by
      intro r hr
      rcases Finset.mem_insert.mp (hs hr) with heq | heq
      · exact Finset.mem_singleton.mpr heq
      · exact (hqS (Finset.mem_singleton.mp heq ▸ hr)).elim
    have hsmall := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hsmall
    omega

end A352098Proof

open OMA.S_oeis_a352098 A352098Proof in
theorem OMA.solution : OMA.R_oeis_a352098_R1.H2 := by
  intro S hS hc _
  by_contra hfin
  obtain ⟨J0, hJ0⟩ := (Set.not_infinite.mp hfin).bddAbove
  obtain ⟨J, hJ, hJc⟩ := late_cross S hS (by omega) (J0 + 1)
  apply noforbid exact_greedy S hS (J := J) (by omega) hJc
  intro i hi hcross hout
  obtain ⟨hne, hnsub, hnsup⟩ := hcross
  have hmem : i ∈ {n : ℕ | Disjoint (a (n+2)).primeFactors S ∧
      ((a (n+1)).primeFactors ∩ S).Nonempty ∧
      ((a (n+1)).primeFactors ∩ S).card < om (a (n+1)) ∧
      ((a (n+1)).primeFactors ∩ S).card < S.card} := by
    refine ⟨hout, hne, ?_, ?_⟩
    · apply Finset.card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,
        fun h => hnsub (Finset.inter_eq_left.mp h)⟩
    · apply Finset.card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,
        fun h => hnsup (Finset.inter_eq_right.mp h)⟩
  have := hJ0 hmem
  omega
