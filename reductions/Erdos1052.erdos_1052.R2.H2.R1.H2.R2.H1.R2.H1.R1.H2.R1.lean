import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H1_R1
import Mathlib

/-!
# Reduction of `Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H1.R1.H2`

Reduces the bounded single-prime `Even a` Cunningham-chain target (`5 <= q < 400 * e`, `2 <= e`)
into four pairwise-disjoint, strictly sharpened hypotheses using:
1. Finite low-exponent closure (`a < 20`, directly bounded via `S subset Icc 3 u`).
2. `a % 4 = 2` with `7 <= q`: 5-adic LTE (`not (5 | a)`), forced `3, 5 in S`, automatic
   `r % 3 != 2` core-leaf quadrupling, and single-prime Quadratic Core-Leaf Collapse slashing
   `q < 400 * e` to `q < 600 or q ^ 2 < 1460 * e` (`q < 300 or q ^ 2 < 1460 * e` when `q % 3 = 2`)
   plus the exact single-prime quadratic weight lower bound (with sharper `q = 7` factor).
3. `a % 4 = 2` with `q = 5`: isolated 1-dimensional prime-power slice with 5-adic LTE
   `not (5 ^ e | a)`.
4. `4 | a` non-locked: 2-adic multiplicative-order filtering (`q | 2 ^ a + 1 -> q % 8 = 1`),
   forced seed prime `p0 % 24 = 17, 41 <= p0` (`beta 3 = 56/41`), `Odd e` `3 | 1 + q ^ e`
   (no parent of 3, subsumed under `beta 3 = 56/41`), tightened `beta 7 = 52/45` for `q = 13`, and single-prime quadratic collapse
   slashing `q < 400 * e` to `q ^ 2 < 56 * e` plus the exact quadratic weight lower bound.
5. `4 | a` locked slice (`q % 24 = 17`, `Even e`, `q | 2 ^ a + 1`, `3 in S`,
   `exists p1 in {5, 11, 23, 29, 41, 47}, p1 in S`): uniform one-step parent bound `beta 3 = 64/45`
   for `23 <= p1`, slashing `p1 in {23, 29, 41, 47}` to `q ^ 2 < 102 * e`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H1_R1_H2_R1

section RationalBounds

private theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)
    (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

private theorem B_anti {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
  have hx' : (2 : ℚ) ≤ x := by exact_mod_cast hx
  have hxy' : (x : ℚ) ≤ y := by exact_mod_cast hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem step_ge {c t p : ℕ} {x y : ℚ} (ht : 2 ≤ t) (hpt : t ≤ p)
    (hx : x ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hy : (1 + 1 / (c : ℚ)) * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ≤ y) :
    (1 + 1 / (c : ℚ)) * x ≤ y :=
  (mul_le_mul_of_nonneg_left (hx.trans (B_anti ht hpt)) (by positivity)).trans hy

private theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ r ∈ P.filter (fun r => g r ∉ P), β r := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hrP, hrmin⟩ : ∃ r ∈ P, ∀ p ∈ P, r ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgr : g r ∉ P := fun h => absurd (hrmin _ h) (not_le.mpr (hlt r hrP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase r → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase r) (by rw [Finset.card_erase_of_mem hrP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hrL : r ∈ P.filter (fun r => g r ∉ P) := Finset.mem_filter.mpr ⟨hrP, hgr⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun r => g r ∉ P)).erase r, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hr0 : (0 : ℚ) ≤ 1 + 1 / (r : ℚ) := by positivity
    have key : (1 + 1 / (r : ℚ)) * ∏ x ∈ (P.erase r).filter (fun x => g x ∉ P.erase r), β x ≤
        β r * ∏ x ∈ (P.filter (fun r => g r ∉ P)).erase r, β x := by
      by_cases hpar : ∃ p ∈ P, g p = r
      · obtain ⟨p, hpP, hpr⟩ := hpar
        have hpne : p ≠ r := by
          intro h
          have := hlt p hpP (hpr ▸ hrP)
          omega
        have hset : (P.erase r).filter (fun x => g x ∉ P.erase r) =
            insert p ((P.filter (fun r => g r ∉ P)).erase r) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxr, hxP⟩, hx⟩
            by_cases hgx : g x = r
            · left
              exact (hinj p hpP x hxP (hpr ▸ hrP) (hpr.trans hgx.symm)).symm
            · right
              exact ⟨hxr, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxr, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpr h⟩
            · exact ⟨⟨hxr, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun r => g r ∉ P)).erase r := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpr ▸ hrP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpr ▸ hrP)
        rwa [hpr] at this
      · have hset : (P.erase r).filter (fun x => g x ∉ P.erase r) =
            (P.filter (fun r => g r ∉ P)).erase r := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxr, hxP⟩, hx⟩
            exact ⟨hxr, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxr, hxP, hx⟩
            exact ⟨⟨hxr, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ r hrP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (r : ℚ)) * ∏ p ∈ P.erase r, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hrP).symm
      _ ≤ (1 + 1 / (r : ℚ)) * ∏ x ∈ (P.erase r).filter (fun x => g x ∉ P.erase r), β x :=
          mul_le_mul_of_nonneg_left ih' hr0
      _ ≤ β r * ∏ x ∈ (P.filter (fun r => g r ∉ P)).erase r, β x := key
      _ = ∏ r ∈ P.filter (fun r => g r ∉ P), β r := Finset.mul_prod_erase _ β hrL

private theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a →
    (∀ r ∈ Q, a ≤ r) →
    (∀ r ∈ Q, ∀ r' ∈ Q, r < r' → 2 * r + 1 ≤ r') →
    ∏ r ∈ Q, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hrQ, hrmin⟩ : ∃ r ∈ Q, ∀ p ∈ Q, r ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have har : a ≤ r := hge r hrQ
    have ih' := ih (Q.erase r) (2 * r + 1) (by rw [Finset.card_erase_of_mem hrQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl r hrQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hrmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have har' : (a : ℚ) ≤ r := by exact_mod_cast har
    have hB0 : (0 : ℚ) ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hrQ]
    calc ((r : ℚ) + 1) / ((r : ℚ) - 1) * ∏ x ∈ Q.erase r, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) *
            ((((2 * r + 1 : ℕ) : ℚ) + 1) / (((2 * r + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((r : ℚ) + 1) / ((r : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

private theorem quad_tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 3 ≤ a →
    (∀ r ∈ Q, a ≤ r) →
    (∀ r ∈ Q, ∀ r' ∈ Q, r < r' → 4 * r + 3 ≤ r') →
    ∏ r ∈ Q, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤ (3 * (a : ℚ) + 3) / (3 * (a : ℚ) - 5) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (3 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hquad
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hrQ, hrmin⟩ : ∃ r ∈ Q, ∀ p ∈ Q, r ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have har : a ≤ r := hge r hrQ
    have ih' := ih (Q.erase r) (4 * r + 3) (by rw [Finset.card_erase_of_mem hrQ, hcard]; rfl)
      (by omega)
      (fun x hx => hquad r hrQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hrmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hquad x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (3 : ℚ) ≤ a := by exact_mod_cast ha
    have har' : (a : ℚ) ≤ r := by exact_mod_cast har
    have hB0 : (0 : ℚ) ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hrQ]
    calc ((r : ℚ) + 1) / ((r : ℚ) - 1) * ∏ x ∈ Q.erase r, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) *
            ((3 * ((4 * r + 3 : ℕ) : ℚ) + 3) / (3 * ((4 * r + 3 : ℕ) : ℚ) - 5)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ (3 * (r : ℚ) + 3) / (3 * (r : ℚ) - 5) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ (3 * (a : ℚ) + 3) / (3 * (a : ℚ) - 5) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

private theorem bernoulli_sub_one_div {m : ℕ} (hm : 2 ≤ m) :
    ∀ k : ℕ, 1 - (k : ℚ) / (m : ℚ) ≤ (1 - 1 / (m : ℚ)) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
    have hpos : (0 : ℚ) ≤ 1 - 1 / (m : ℚ) := by
      have : (1 : ℚ) / m ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_right ih hpos
    rw [pow_succ]
    have hstep : 1 - ((k + 1 : ℕ) : ℚ) / (m : ℚ) ≤ (1 - (k : ℚ) / (m : ℚ)) * (1 - 1 / (m : ℚ)) := by
      push_cast
      have hsq : (0 : ℚ) ≤ (k : ℚ) / (m : ℚ) * (1 / (m : ℚ)) := by positivity
      linarith [show (1 - (k : ℚ) / (m : ℚ)) * (1 - 1 / (m : ℚ)) =
          1 - ((k : ℚ) + 1) / (m : ℚ) + (k : ℚ) / (m : ℚ) * (1 / (m : ℚ)) by ring]
    exact hstep.trans hmul

private theorem bernoulli_inv_pow {m e : ℕ} (hm : 2 ≤ m) (hge : e + 1 ≤ m) :
    ((m : ℚ) / ((m : ℚ) - 1)) ^ e ≤ (m : ℚ) / ((m : ℚ) - e) := by
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hge' : (e : ℚ) + 1 ≤ m := by exact_mod_cast hge
  have hmpos : (0 : ℚ) < m := by linarith
  have hmme : (0 : ℚ) < (m : ℚ) - e := by linarith
  have hbern := bernoulli_sub_one_div hm e
  have hlhs : 1 - (e : ℚ) / (m : ℚ) = ((m : ℚ) - e) / (m : ℚ) := by field_simp
  have hbase : 1 - 1 / (m : ℚ) = ((m : ℚ) - 1) / (m : ℚ) := by field_simp
  rw [hlhs, hbase] at hbern
  have hdiv_pos : (0 : ℚ) < ((m : ℚ) - e) / (m : ℚ) := div_pos hmme hmpos
  have hrec : ((((m : ℚ) - 1) / (m : ℚ)) ^ e)⁻¹ ≤ (((m : ℚ) - e) / (m : ℚ))⁻¹ :=
    inv_anti₀ hdiv_pos hbern
  have heq1 : ((((m : ℚ) - 1) / (m : ℚ)) ^ e)⁻¹ = ((m : ℚ) / ((m : ℚ) - 1)) ^ e := by
    rw [← inv_pow, inv_div]
  have heq2 : (((m : ℚ) - e) / (m : ℚ))⁻¹ = (m : ℚ) / ((m : ℚ) - e) := inv_div _ _
  rwa [heq1, heq2] at hrec

private theorem exists_minOddFac :
    ∃ g : ℕ → ℕ, ∀ p : ℕ,
      g p ∣ p + 1 ∧
      (g p = 1 → ∃ k, p + 1 = 2 ^ k) ∧
      (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → g p ≤ c) := by
  refine ⟨fun p => Nat.minFac ((p + 1) / 2 ^ (p + 1).factorization 2), fun p => ?_⟩
  beta_reduce
  have hN : p + 1 ≠ 0 := by omega
  have hmul := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
  have hodvd : (p + 1) / 2 ^ (p + 1).factorization 2 ∣ p + 1 := Dvd.intro_left _ hmul
  refine ⟨(Nat.minFac_dvd _).trans hodvd, ?_, ?_, ?_⟩
  · intro h
    have h1 : (p + 1) / 2 ^ (p + 1).factorization 2 = 1 := Nat.minFac_eq_one_iff.mp h
    exact ⟨(p + 1).factorization 2, by rw [h1, mul_one] at hmul; exact hmul.symm⟩
  · intro h
    have ho1 : (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 :=
      fun h' => h (Nat.minFac_eq_one_iff.mpr h')
    refine ⟨Nat.minFac_prime ho1, fun h2 => ?_⟩
    have hd := Nat.minFac_dvd ((p + 1) / 2 ^ (p + 1).factorization 2)
    rw [h2] at hd
    exact Nat.not_dvd_ordCompl Nat.prime_two hN hd
  · intro c hc hc2 hcd
    apply Nat.minFac_le_of_dvd hc.two_le
    have h1 : c ∣ 2 ^ (p + 1).factorization 2 * ((p + 1) / 2 ^ (p + 1).factorization 2) := by
      rw [hmul]; exact hcd
    exact (Nat.Coprime.dvd_mul_left
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes hc Nat.prime_two).mpr hc2))).mp h1

private theorem mersenne_small {r k : ℕ} (hr : r.Prime) (hk : r + 1 = 2 ^ k) (hlt : r < 8191) :
    r = 3 ∨ r = 7 ∨ r = 31 ∨ r = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hr)


private theorem quad_weight_single_le {q e K : ℕ} (hq5 : 5 ≤ q) (he2 : 2 ≤ e)
    (hK2 : 2 ≤ K) (hKe : K * e ≤ q ^ 2) :
    ((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ e ≤ (K : ℚ) / ((K : ℚ) - 1) := by
  have hm2 : 2 ≤ q ^ 2 := by nlinarith
  have hge : e + 1 ≤ q ^ 2 := by nlinarith
  have hbern := bernoulli_inv_pow hm2 hge
  push_cast at hbern
  have hq2' : (25 : ℚ) ≤ (q : ℚ) ^ 2 := by
    have : (5 : ℚ) ≤ q := by exact_mod_cast hq5
    nlinarith
  have hK' : (2 : ℚ) ≤ K := by exact_mod_cast hK2
  have hKe' : (K : ℚ) * (e : ℚ) ≤ (q : ℚ) ^ 2 := by exact_mod_cast hKe
  have he' : (2 : ℚ) ≤ e := by exact_mod_cast he2
  have hden1 : (0 : ℚ) < (q : ℚ) ^ 2 - (e : ℚ) := by nlinarith
  have hden2 : (0 : ℚ) < (K : ℚ) - 1 := by linarith
  refine hbern.trans ?_
  rw [div_le_div_iff₀ hden1 hden2]
  nlinarith

private theorem W_quad_single_le {q e Q0 K : ℕ} (hQ0 : 5 ≤ Q0) (hqQ : Q0 ≤ q)
    (he2 : 2 ≤ e) (hK2 : 2 ≤ K) (hKe : K * e ≤ q ^ 2) :
    (1 + 1 / ((q : ℚ) ^ e)) *
      (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
      (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ e) ≤
    (1 + 1 / ((Q0 : ℚ) ^ 2)) *
      (if q % 3 = 1 then 3 * (Q0 : ℚ) / (3 * (Q0 : ℚ) - 4) else 3 * (Q0 : ℚ) / (3 * (Q0 : ℚ) - 2)) *
      ((K : ℚ) / ((K : ℚ) - 1)) := by
  have hq5 : 5 ≤ q := le_trans hQ0 hqQ
  have hQ0' : (5 : ℚ) ≤ Q0 := by exact_mod_cast hQ0
  have hq' : (Q0 : ℚ) ≤ q := by exact_mod_cast hqQ
  have hcore : 1 + 1 / ((q : ℚ) ^ e) ≤ 1 + 1 / ((Q0 : ℚ) ^ 2) := by
    have hp1 : (Q0 : ℚ) ^ 2 ≤ (q : ℚ) ^ 2 := pow_le_pow_left₀ (by linarith) hq' 2
    have hp2 : (q : ℚ) ^ 2 ≤ (q : ℚ) ^ e := pow_le_pow_right₀ (by linarith) he2
    linarith [one_div_le_one_div_of_le (by positivity) (hp1.trans hp2)]
  have hPq : (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) ≤
      (if q % 3 = 1 then 3 * (Q0 : ℚ) / (3 * (Q0 : ℚ) - 4) else 3 * (Q0 : ℚ) / (3 * (Q0 : ℚ) - 2)) := by
    split_ifs
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hQq := quad_weight_single_le hq5 he2 hK2 hKe
  have hPq_pos : (0 : ℚ) ≤ if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2) := by
    split_ifs <;> exact div_nonneg (by linarith) (by linarith)
  have hPqQ_pos : (0 : ℚ) ≤ if q % 3 = 1 then 3 * (Q0 : ℚ) / (3 * (Q0 : ℚ) - 4) else 3 * (Q0 : ℚ) / (3 * (Q0 : ℚ) - 2) := by
    split_ifs <;> exact div_nonneg (by linarith) (by linarith)
  have hQq_pos : (0 : ℚ) ≤ ((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ e :=
    pow_nonneg (div_nonneg (by positivity) (by nlinarith)) _
  exact mul_le_mul (mul_le_mul hcore hPq hPq_pos (by positivity)) hQq hQq_pos
    (mul_nonneg (by positivity) hPqQ_pos)

end RationalBounds

section ModularAndLTE

private theorem pow2_dvd_sub_one_of_dvd_two_pow_add_one {q j k : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hk : 1 ≤ k) (hd : q ∣ 2 ^ (2 ^ j * k) + 1) :
    2 ^ (j + 1) ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hq_gt : 2 < q := lt_of_le_of_ne hq.two_le hq2.symm
  have hcast : ((2 ^ (2 ^ j * k) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hcast
  have hpow : (2 : ZMod q) ^ (2 ^ j * k) = -1 := eq_neg_of_add_eq_zero_left hcast
  have hneg_ne : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2zero : ((2 : ℕ) : ZMod q) = 0 := by
      have : (2 : ZMod q) = 0 := by linear_combination -h
      simpa using this
    have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2zero
    exact absurd (Nat.le_of_dvd (by norm_num) h2dvd) (by omega)
  have hpow2 : (2 : ZMod q) ^ (2 ^ (j + 1) * k) = 1 := by
    rw [show 2 ^ (j + 1) * k = (2 ^ j * k) * 2 by ring, pow_mul, hpow]
    norm_num
  have h2j_pos : 0 < 2 ^ j := Nat.pos_of_ne_zero (by positivity)
  have h2j1_pos : 0 < 2 ^ (j + 1) := Nat.pos_of_ne_zero (by positivity)
  have hprod1_ne0 : 2 ^ j * k ≠ 0 := by positivity
  have hprod2_ne0 : 2 ^ (j + 1) * k ≠ 0 := by positivity
  have hdvd : orderOf (2 : ZMod q) ∣ 2 ^ (j + 1) * k := orderOf_dvd_iff_pow_eq_one.mpr hpow2
  have hndvd : ¬ orderOf (2 : ZMod q) ∣ 2 ^ j * k := fun h =>
    hneg_ne (hpow.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have ho0 : orderOf (2 : ZMod q) ≠ 0 := ne_zero_of_dvd_ne_zero hprod2_ne0 hdvd
  have h2pow_dvd : 2 ^ (j + 1) ∣ orderOf (2 : ZMod q) := by
    by_contra hnot
    have hlt : (orderOf (2 : ZMod q)).factorization 2 < j + 1 := by
      by_contra hge
      exact hnot ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ho0).mpr (by omega))
    have hfac_le : ∀ r : ℕ, (orderOf (2 : ZMod q)).factorization r ≤ (2 ^ j * k).factorization r := by
      intro r
      by_cases hr2 : r = 2
      · subst hr2
        have hgej : j ≤ (2 ^ j * k).factorization 2 :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hprod1_ne0).mp (dvd_mul_right _ _)
        omega
      · have hle := (Nat.factorization_le_iff_dvd ho0 hprod2_ne0).mpr hdvd r
        rw [Nat.factorization_mul h2j1_pos.ne' (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne hr2, zero_add] at hle
        rw [Nat.factorization_mul h2j_pos.ne' (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne hr2, zero_add]
        exact hle
    exact hndvd ((Nat.factorization_le_iff_dvd ho0 hprod1_ne0).mp hfac_le)
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h2zero : ((2 : ℕ) : ZMod q) = 0 := by simpa using h0
    have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2zero
    exact absurd (Nat.le_of_dvd (by norm_num) h2dvd) (by omega)
  exact h2pow_dvd.trans (ZMod.orderOf_dvd_card_sub_one h2ne0)

private theorem mod_eight_of_dvd_two_pow_four_dvd {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (ha_pos : 1 ≤ a) (h4 : 4 ∣ a) (hd : q ∣ 2 ^ a + 1) : q % 8 = 1 := by
  obtain ⟨k, hk⟩ := h4
  have h4k : a = 2 ^ 2 * k := by omega
  have h8 := pow2_dvd_sub_one_of_dvd_two_pow_add_one (j := 2) hq hq2 (by omega) (h4k ▸ hd)
  have hq2' := hq.two_le
  omega

private theorem five_pow_dvd_four_pow_add_one : ∀ (k m : ℕ), Odd m → 5 ^ k ∣ m →
    5 ^ (k + 1) ∣ 4 ^ m + 1 := by
  intro k
  induction k with
  | zero =>
    intro m hm _
    simpa only [zero_add, pow_one, one_pow] using hm.nat_add_dvd_pow_add_pow 4 1
  | succ k ih =>
    intro m hm h5k1
    have h5m : 5 ∣ m := (dvd_pow_self 5 (Nat.succ_ne_zero k)).trans h5k1
    obtain ⟨u, rfl⟩ := h5m
    have hu_odd : Odd u := by
      rw [Nat.odd_iff] at hm ⊢; omega
    have h5k_u : 5 ^ k ∣ u := by
      rw [pow_succ'] at h5k1
      exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 5)).mp h5k1
    have hprev : 5 ^ (k + 1) ∣ 4 ^ u + 1 := ih u hu_odd h5k_u
    have h5_prev : 5 ∣ 4 ^ u + 1 := (dvd_pow_self 5 (Nat.succ_ne_zero k)).trans hprev
    have h4u_mod : 4 ^ u % 5 = 4 := by omega
    obtain ⟨t, ht⟩ : ∃ t, 4 ^ u = 5 * t + 4 := ⟨4 ^ u / 5, by omega⟩
    have hfactor : 4 ^ (5 * u) + 1 =
        (4 ^ u + 1) * (5 * (125 * t ^ 4 + 375 * t ^ 3 + 425 * t ^ 2 + 215 * t + 41)) := by
      rw [mul_comm 5 u, pow_mul, ht]
      ring
    rw [hfactor, pow_succ]
    exact mul_dvd_mul hprev (dvd_mul_right 5 _)

private theorem five_pow_dvd_two_pow_add_one {k a : ℕ} (h4 : a % 4 = 2) (h5k : 5 ^ k ∣ a) :
    5 ^ (k + 1) ∣ 2 ^ a + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, a = 2 * m := ⟨a / 2, by omega⟩
  have hm_odd : Odd m := by rw [Nat.odd_iff]; omega
  have h5k_m : 5 ^ k ∣ m := by
    have hcop : Nat.Coprime (5 ^ k) 2 :=
      ((Nat.coprime_primes (by norm_num) Nat.prime_two).mpr (by norm_num)).pow_left k
    exact (Nat.Coprime.dvd_mul_left hcop).mp (hm ▸ h5k)
  have h := five_pow_dvd_four_pow_add_one k m hm_odd h5k_m
  rwa [hm, pow_mul]

private theorem two_pow_even_mod_three {a : ℕ} (ha : Even a) : (2 ^ a + 1) % 3 = 2 := by
  obtain ⟨m, rfl⟩ := ha
  have h : 4 ^ m % 3 = 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
  rw [show m + m = 2 * m by ring, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
  omega

private theorem exists_prime_mod3_eq2_of_mod3_eq2 {N : ℕ} (hN : N % 3 = 2) :
    ∃ p ∈ N.primeFactors, p % 3 = 2 := by
  by_contra h
  push Not at h
  have hN0 : N ≠ 0 := by omega
  have hprod : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := (Nat.prod_factorization_pow_eq_self hN0).symm
  have hall1 : ∀ p ∈ N.primeFactors, p % 3 = 1 := by
    intro p hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have h3n : p % 3 ≠ 0 := fun h0 => by
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h0).trans hpd
      omega
    have := h p hp
    omega
  have hpow1 : ∀ p ∈ N.primeFactors, (p ^ N.factorization p) % 3 = 1 := by
    intro p hp
    have hp1 := hall1 p hp
    induction N.factorization p with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hp1]
  have hprod_mod : ∀ s : Finset ℕ, (∀ p ∈ s, (p ^ N.factorization p) % 3 = 1) →
      (∏ p ∈ s, p ^ N.factorization p) % 3 = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha, Nat.mul_mod, hs a (Finset.mem_insert_self a s),
        ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))]
  have hmod1 := hprod_mod N.primeFactors hpow1
  rw [← hprod] at hmod1
  omega

private theorem three_dvd_one_add_pow_of_odd {q e : ℕ} (hq : q % 3 = 2) (he : Odd e) :
    3 ∣ 1 + q ^ e := by
  have h1 : 3 ∣ q + 1 := by omega
  have h2 : q + 1 ∣ q ^ e + 1 := by
    simpa only [one_pow] using he.nat_add_dvd_pow_add_pow q 1
  rw [add_comm]
  exact h1.trans h2

end ModularAndLTE

section BalanceAndChildBounds

private theorem two_dvd_succ_of_prime_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 2 ∣ p + 1 := by
  rcases hp.eq_two_or_odd with h | h
  · exact absurd h hp2
  · omega

private theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 := two_dvd_succ_of_prime_ne_two hp hp2
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

private theorem child_cases_self {N d : ℕ} (hN0 : N ≠ 0) (hN : 2 ∣ N)
    (hd : d.Prime) (hd2 : d ≠ 2) (hdN : d ∣ N)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ N → d ≤ r) :
    (∃ i, N = d * 2 ^ i) ∨ 2 * d * d ≤ N := by
  obtain ⟨k, rfl⟩ := hdN
  have hk0 : k ≠ 0 := by rintro rfl; simp at hN0
  have hmul := Nat.ordProj_mul_ordCompl_eq_self k 2
  by_cases ho1 : k / 2 ^ k.factorization 2 = 1
  · left
    refine ⟨k.factorization 2, ?_⟩
    rw [ho1, mul_one] at hmul
    rw [hmul]
  · right
    have hq := Nat.minFac_prime ho1
    have hqo : (k / 2 ^ k.factorization 2).minFac ∣ k / 2 ^ k.factorization 2 := Nat.minFac_dvd _
    have hodd : ¬ 2 ∣ k / 2 ^ k.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hk0
    have hq2 : (k / 2 ^ k.factorization 2).minFac ≠ 2 := fun h => by
      have h' := hqo; rw [h] at h'; exact hodd h'
    have hok : k / 2 ^ k.factorization 2 ∣ k := Dvd.intro_left _ hmul
    have hopos : 0 < k / 2 ^ k.factorization 2 :=
      Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; exact hk0 hmul.symm
    have hdq : d ≤ (k / 2 ^ k.factorization 2).minFac :=
      hmin _ hq hq2 ((hqo.trans hok).mul_left d)
    have hdo : d ≤ k / 2 ^ k.factorization 2 := hdq.trans (Nat.minFac_le hopos)
    have hcop2d : Nat.Coprime 2 d := (Nat.coprime_primes Nat.prime_two hd).mpr (Ne.symm hd2)
    have h2k : 2 ∣ k := (Nat.Coprime.dvd_mul_left hcop2d).mp hN
    have hcop : Nat.Coprime 2 (k / 2 ^ k.factorization 2) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h2o : 2 * (k / 2 ^ k.factorization 2) ≤ k :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2k hok)
    calc 2 * d * d = d * (2 * d) := by ring
      _ ≤ d * (2 * (k / 2 ^ k.factorization 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hdo)
      _ ≤ d * k := Nat.mul_le_mul_left _ h2o

private theorem R7_basic {p : ℕ} (hp : p.Prime) (h7 : 7 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1)
    (h5 : ¬ 5 ∣ p + 1) (h49 : ¬ 7 ^ 2 ∣ p + 1) (hne : p ≠ 13) : 181 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  have h14 : 14 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := h14
  have hj13 : j < 13 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 14 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

private theorem R13_basic {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 13 ≤ r) : 103 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi3 : i < 3 := by
      by_contra hc; have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem R13_no103 {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1) (h169 : ¬ 13 ^ 2 ∣ p + 1)
    (hne : p ≠ 103) (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 13 ≤ r) : 883 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by rintro rfl; omega
  have hmul := Nat.ordProj_mul_ordCompl_eq_self k 2
  set s := k.factorization 2
  set m := k / 2 ^ s
  have h2k : 2 ∣ k := by omega
  have hs1 : 1 ≤ s := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hk0).mp (by simpa using h2k)
  by_cases hm1 : m = 1
  · have hpow : p + 1 = 13 * 2 ^ s := by rw [hk, ← hmul, hm1, mul_one]
    have hs7 : s < 7 := by
      by_contra hc
      have : 2 ^ 7 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases s <;> (obtain rfl : p = _ := Nat.succ_injective hpow) <;>
      first | exact hne rfl | norm_num at hp
  · have hmp := Nat.minFac_prime hm1
    have hmd := Nat.minFac_dvd m
    have hodd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hk0
    have hm2 : m.minFac ≠ 2 := fun h => hodd (h ▸ hmd)
    have hmk : m ∣ k := Dvd.intro_left _ hmul
    have h13m : ¬ 13 ∣ m := fun h => h169 (by rw [hk, pow_two]; exact mul_dvd_mul_left 13 (h.trans hmk))
    have hm13 : m.minFac ≠ 13 := fun h => h13m (h ▸ hmd)
    have hge13 : 13 ≤ m.minFac := hmin _ hmp hm2 (by rw [hk]; exact (hmd.trans hmk).mul_left 13)
    have hge17 : 17 ≤ m.minFac := by
      by_contra h17
      interval_cases hmf : m.minFac <;> first | omega | norm_num at hmp
    have hmpos : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; exact hk0 hmul.symm
    have hm17 : 17 ≤ m := hge17.trans (Nat.minFac_le hmpos)
    by_cases hs2 : 2 ≤ s
    · have h4 : 4 ≤ 2 ^ s := by
        have : 2 ^ 2 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs2; omega
      have hprod : 4 * 17 ≤ 2 ^ s * m := Nat.mul_le_mul h4 hm17
      rw [hmul] at hprod
      omega
    · have hs_eq1 : s = 1 := by omega
      have hp1 : p + 1 = 26 * m := by rw [hk, ← hmul, hs_eq1]; ring
      have hm34 : m < 34 := by omega
      have h3n : ¬ 3 ∣ m := fun h => by
        have := hmin 3 (by norm_num) (by norm_num) (by rw [hp1]; exact h.mul_left 26); omega
      have h5n : ¬ 5 ∣ m := fun h => by
        have := hmin 5 (by norm_num) (by norm_num) (by rw [hp1]; exact h.mul_left 26); omega
      interval_cases m <;> first | omega | (obtain rfl : p = _ := Nat.succ_injective hp1; norm_num at hp)

private theorem R103 {p : ℕ} (hp : p.Prime) (hd : 103 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 103 ≤ r) : 823 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi3 : i < 3 := by
      by_contra hc; have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem R31_no61 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1) (hne : p ≠ 61)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r) : 991 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi5 : i < 5 := by
      by_contra hc; have : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> first | exact hne rfl | norm_num at hp
  · omega

private theorem R61 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 61 ≤ r) : 487 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi3 : i < 3 := by
      by_contra hc; have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem R127 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 127 ≤ r) : 32257 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 8 := by
      by_contra hc; have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem p1_small_mem {p₁ : ℕ} (hp : p₁.Prime) (hpne2 : p₁ ≠ 2) (h3 : 3 ∣ p₁ + 1)
    (h9 : ¬ 3 ^ 2 ∣ p₁ + 1) (hlt : p₁ < 59) : p₁ ∈ ({5, 11, 23, 29, 41, 47} : Finset ℕ) := by
  have hp2 : 2 ≤ p₁ := hp.two_le
  interval_cases p₁ <;> first | omega | (norm_num at hp; done) | simp

private theorem no_sq_dvd_lhs_multi {a c r : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) :
    ¬ r ^ 2 ∣ (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        ∏ x ∈ S, (1 + x) := by
  intro hsq
  rw [hbal] at hsq
  have hcop2 : Nat.Coprime (r ^ 2) (2 ^ (a + 1)) :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow _ _
  have hcopc : Nat.Coprime (r ^ 2) c := (hr.coprime_iff_not_dvd.mpr hrc).pow_left 2
  have hsqS : r ^ 2 ∣ ∏ x ∈ S, x :=
    (Nat.Coprime.dvd_mul_left (hcop2.mul_right hcopc)).mp hsq
  have hrS : r ∈ S := by
    have hd : r ∣ ∏ x ∈ S, x := (dvd_pow_self r (by norm_num)).trans hsqS
    obtain ⟨x, hxS, hrx⟩ := hr.prime.exists_mem_finset_dvd hd
    rwa [(Nat.prime_dvd_prime_iff_eq hr (hS x hxS).1).mp hrx]
  rw [← Finset.mul_prod_erase S (fun x => x) hrS, pow_two] at hsqS
  have hdrest : r ∣ ∏ x ∈ S.erase r, x :=
    (Nat.mul_dvd_mul_iff_left hr.pos).mp hsqS
  obtain ⟨x, hxE, hrx⟩ := hr.prime.exists_mem_finset_dvd hdrest
  exact (Finset.ne_of_mem_erase hxE).symm
    ((Nat.prime_dvd_prime_iff_eq hr (hS x (Finset.mem_of_mem_erase hxE)).1).mp hrx)

private theorem no_sq_dvd_shift_multi {a c r p : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) (hp : p ∈ S) : ¬ r ^ 2 ∣ p + 1 := fun h =>
  no_sq_dvd_lhs_multi hS hbal hr hr2 hrc
    (dvd_mul_of_dvd_right ((by rwa [add_comm] : r ^ 2 ∣ 1 + p).trans
      (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)) _)

private theorem mem_S_of_dvd_lhs_multi {a c r : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c)
    (hd : r ∣ (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        ∏ x ∈ S, (1 + x)) : r ∈ S := by
  rw [hbal] at hd
  have hcop2 : Nat.Coprime r (2 ^ (a + 1)) :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right _
  have hcopc : Nat.Coprime r c := hr.coprime_iff_not_dvd.mpr hrc
  have hdS : r ∣ ∏ x ∈ S, x :=
    (Nat.Coprime.dvd_mul_left (hcop2.mul_right hcopc)).mp hd
  obtain ⟨x, hxS, hrx⟩ := hr.prime.exists_mem_finset_dvd hdS
  rwa [(Nat.prime_dvd_prime_iff_eq hr (hS x hxS).1).mp hrx]

private theorem child_mem_S_multi {a c r p : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hp : p ∈ S) (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) (hd : r ∣ p + 1) : r ∈ S :=
  mem_S_of_dvd_lhs_multi hS hbal hr hr2 hrc
    (dvd_mul_of_dvd_right ((by rwa [add_comm] : r ∣ 1 + p).trans
      (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)) _)

private theorem child_inj_multi {a c r p p' : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hp : p ∈ S) (hp' : p' ∈ S) (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c)
    (hd : r ∣ p + 1) (hd' : r ∣ p' + 1) : p = p' := by
  by_contra hne
  apply no_sq_dvd_lhs_multi hS hbal hr hr2 hrc
  apply dvd_mul_of_dvd_right
  have h1 : r ∣ 1 + p := by rwa [add_comm]
  have h2 : r ∣ 1 + p' := by rwa [add_comm]
  have hp'E : p' ∈ S.erase p := Finset.mem_erase.mpr ⟨Ne.symm hne, hp'⟩
  have hprod : (1 + p) * (1 + p') ∣ ∏ x ∈ S, (1 + x) := by
    rw [← Finset.mul_prod_erase S (fun x => 1 + x) hp]
    exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem (fun x => 1 + x) hp'E)
  rw [pow_two]
  exact (mul_dvd_mul h1 h2).trans hprod

private theorem seed_disjoint_child_multi {a c r p : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) (hseed : r ∣ 2 ^ a + 1) (hp : p ∈ S) :
    ¬ r ∣ p + 1 := by
  intro hd
  apply no_sq_dvd_lhs_multi hS hbal hr hr2 hrc
  have h1 : r ∣ (2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
    dvd_mul_of_dvd_left hseed _
  have h2 : r ∣ ∏ x ∈ S, (1 + x) :=
    (by rwa [add_comm] at hd : r ∣ 1 + p).trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)
  rw [pow_two]
  exact mul_dvd_mul h1 h2

private theorem core_disjoint_child_multi {a c r p : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c)
    (hσ : r ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) (hp : p ∈ S) :
    ¬ r ∣ p + 1 := by
  intro hd
  apply no_sq_dvd_lhs_multi hS hbal hr hr2 hrc
  have h1 : r ∣ (2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
    dvd_mul_of_dvd_right hσ _
  have h2 : r ∣ ∏ x ∈ S, (1 + x) :=
    (by rwa [add_comm] at hd : r ∣ 1 + p).trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)
  rw [pow_two]
  exact mul_dvd_mul h1 h2

private theorem core_leaf_prod_dvd_c {a c m : ℕ} {S Lc : Finset ℕ} {g : ℕ → ℕ}
    (hLc_sub : Lc ⊆ S) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (hm_seed : m ∣ 2 ^ a + 1)
    (hm_cop2 : Nat.Coprime m (2 ^ (a + 1)))
    (hm_copS : Nat.Coprime m (∏ p ∈ S, p))
    (hLc : ∀ r ∈ Lc, (g r).Prime ∧ g r ≠ 2 ∧ g r ∣ c ∧ g r ∣ r + 1) :
    m * ∏ r ∈ Lc, g r ∣ c := by
  have hdvd_shift : ∏ r ∈ Lc, g r ∣ ∏ p ∈ S, (1 + p) := by
    have h1 : ∏ r ∈ Lc, g r ∣ ∏ r ∈ Lc, (1 + r) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun r hr => by rw [add_comm]; exact (hLc r hr).2.2.2
    exact h1.trans (Finset.prod_dvd_prod_of_subset Lc S (fun p => 1 + p) hLc_sub)
  have hdvd_lhs : m * ∏ r ∈ Lc, g r ∣
      (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) * ∏ p ∈ S, (1 + p) :=
    mul_dvd_mul (dvd_mul_of_dvd_left hm_seed _) hdvd_shift
  rw [hbal] at hdvd_lhs
  have hcop2 : Nat.Coprime (∏ r ∈ Lc, g r) (2 ^ (a + 1)) :=
    Nat.coprime_prod_left_iff.mpr fun r hr =>
      ((Nat.coprime_primes (hLc r hr).1 Nat.prime_two).mpr (hLc r hr).2.1).pow_right _
  have hcopS : Nat.Coprime (∏ r ∈ Lc, g r) (∏ p ∈ S, p) :=
    Nat.coprime_prod_left_iff.mpr fun r hr =>
      Nat.coprime_prod_right_iff.mpr fun p hp =>
        (Nat.coprime_primes (hLc r hr).1 (hS p hp).1).mpr fun heq =>
          (hS p hp).2.2 (heq ▸ (hLc r hr).2.2.1)
  have hcop : Nat.Coprime (m * ∏ r ∈ Lc, g r) (2 ^ (a + 1) * ∏ p ∈ S, p) :=
    (hm_cop2.mul_left hcop2).mul_right (hm_copS.mul_left hcopS)
  have hrearr : 2 ^ (a + 1) * c * ∏ p ∈ S, p = c * (2 ^ (a + 1) * ∏ p ∈ S, p) := by ring
  rw [hrearr] at hdvd_lhs
  exact (Nat.Coprime.dvd_mul_right hcop).mp hdvd_lhs

private theorem not_five_pow_fac_dvd_a {a c : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (h5c : 5 ∣ c) (h4 : a % 4 = 2)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) :
    ¬ 5 ^ c.factorization 5 ∣ a := by
  intro hdiv
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  have h5pow : 5 ^ (c.factorization 5 + 1) ∣ 2 ^ a + 1 := five_pow_dvd_two_pow_add_one h4 hdiv
  have hcop2 : Nat.Coprime (5 ^ (c.factorization 5 + 1)) (2 ^ (a + 1)) :=
    ((Nat.coprime_primes (by norm_num) Nat.prime_two).mpr (by norm_num)).pow _ _
  have hcopS : Nat.Coprime (5 ^ (c.factorization 5 + 1)) (∏ p ∈ S, p) :=
    Nat.Coprime.pow_left _ (Nat.coprime_prod_right_iff.mpr fun p hp =>
      (Nat.coprime_primes (by norm_num) (hS p hp).1).mpr fun heq => (hS p hp).2.2 (heq ▸ h5c))
  have hdvd_c : 5 ^ (c.factorization 5 + 1) ∣ c := by
    have h := core_leaf_prod_dvd_c (Lc := ∅) (g := id) (Finset.empty_subset S) hS hbal
      h5pow hcop2 hcopS (by simp)
    simpa only [Finset.prod_empty, mul_one] using h
  have hle := ((by norm_num : Nat.Prime 5).pow_dvd_iff_le_factorization hc0).mp hdvd_c
  omega

private theorem not_five_dvd_a_of_not_five_dvd_c {a c : ℕ} {S : Finset ℕ}
    (h5c : ¬ 5 ∣ c) (h4 : a % 4 = 2)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) : ¬ 5 ∣ a := by
  intro hdiv
  have h25 : 5 ^ 2 ∣ 2 ^ a + 1 := five_pow_dvd_two_pow_add_one (k := 1) h4 (by simpa using hdiv)
  exact no_sq_dvd_lhs_multi hS hbal (by norm_num) (by norm_num) h5c
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h25 _) _)

private theorem fiber_card_le_fac {c q : ℕ} {Lc : Finset ℕ} {g : ℕ → ℕ}
    (hc0 : c ≠ 0) (hq : q.Prime) (hdvd : ∏ r ∈ Lc, g r ∣ c) :
    (Lc.filter (fun r => g r = q)).card ≤ c.factorization q := by
  have hsub : Lc.filter (fun r => g r = q) ⊆ Lc := Finset.filter_subset _ _
  have hqpow : q ^ (Lc.filter (fun r => g r = q)).card ∣ ∏ r ∈ Lc, g r := by
    have h1 : ∏ r ∈ Lc.filter (fun r => g r = q), g r = q ^ (Lc.filter (fun r => g r = q)).card := by
      rw [Finset.prod_congr rfl (fun r hr => (Finset.mem_filter.mp hr).2), Finset.prod_const]
    rw [← h1]
    exact Finset.prod_dvd_prod_of_subset _ _ g hsub
  exact (hq.pow_dvd_iff_le_factorization hc0).mp (hqpow.trans hdvd)

private theorem multi_balance_rat {a c : ℕ} {S : Finset ℕ} (hc0 : c ≠ 0)
    (hpos : ∀ p ∈ S, 0 < p)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) :
    ((1 + 1 / (2 : ℚ) ^ a) *
      ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) = 2 := by
  have hcast : ((2 : ℚ) ^ a + 1) *
      (∏ q ∈ c.primeFactors, (1 + (q : ℚ) ^ c.factorization q)) *
      (∏ p ∈ S, (1 + (p : ℚ))) = (2 : ℚ) ^ (a + 1) * (c : ℚ) * ∏ p ∈ S, (p : ℚ) := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) hbal
    push_cast at h
    exact h
  have hprodS_pos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have eprodS : ∏ p ∈ S, (1 + 1 / (p : ℚ)) =
      (∏ p ∈ S, (1 + (p : ℚ))) / ∏ p ∈ S, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
    field_simp
    ring
  have hcfac : (c : ℚ) = ∏ q ∈ c.primeFactors, (q : ℚ) ^ c.factorization q := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) (Nat.prod_factorization_pow_eq_self hc0).symm
    push_cast at h
    exact h
  have eprodC : ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) =
      (∏ q ∈ c.primeFactors, (1 + (q : ℚ) ^ c.factorization q)) / (c : ℚ) := by
    rw [hcfac, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos.ne'
    field_simp
    ring
  have hcpos : (0 : ℚ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  rw [eprodS, eprodC]
  field_simp
  rw [pow_succ] at hcast
  linarith

private theorem S_abund_multi {a c : ℕ} {S T : Finset ℕ} (hc0 : c ≠ 0)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (hsub : T ⊆ S) : ∏ p ∈ T, (1 + p) < 2 * ∏ p ∈ T, p := by
  have hpos : ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos
  have hEq := multi_balance_rat hc0 hpos hbal
  have hT_le_S : ∏ p ∈ T, (1 + 1 / (p : ℚ)) ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le hsub (fun p _ => by positivity) fun p _ _ => by
      have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith
  have hgt1 : (1 : ℚ) < (1 + 1 / (2 : ℚ) ^ a) *
      ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) := by
    have h1 : (1 : ℚ) < 1 + 1 / (2 : ℚ) ^ a := by
      have : (0 : ℚ) < 1 / (2 : ℚ) ^ a := by positivity
      linarith
    have h2 : (1 : ℚ) ≤ ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) :=
      Finset.one_le_prod fun q _ => by
        have : (0 : ℚ) ≤ 1 / ((q : ℚ) ^ c.factorization q) := by positivity
        linarith
    nlinarith
  have hS_pos : (0 : ℚ) < ∏ p ∈ S, (1 + 1 / (p : ℚ)) :=
    Finset.prod_pos fun p hp => by
      have : (0 : ℚ) < 1 / (p : ℚ) := by
        have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
        positivity
      linarith
  have hT_lt2 : ∏ p ∈ T, (1 + 1 / (p : ℚ)) < 2 := by nlinarith
  have hT_pos : (0 : ℚ) < ∏ p ∈ T, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p (hsub hp)
  have eprodT : ∏ p ∈ T, (1 + 1 / (p : ℚ)) =
      (∏ p ∈ T, (1 + (p : ℚ))) / ∏ p ∈ T, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hpos p (hsub hp)).ne'
    field_simp
    ring
  rw [eprodT, div_lt_iff₀ hT_pos] at hT_lt2
  have hcast : ((∏ p ∈ T, (1 + p) : ℕ) : ℚ) < ((2 * ∏ p ∈ T, p : ℕ) : ℚ) := by
    push_cast
    exact hT_lt2
  exact_mod_cast hcast

end BalanceAndChildBounds

section UnifiedQuadraticCollapse

private theorem quad_leaf_bound_q {q e : ℕ} {Qq : Finset ℕ} {β : ℕ → ℚ}
    (hq : q.Prime) (hq5 : 5 ≤ q) (hcard : Qq.card ≤ e)
    (hspec : ∀ r ∈ Qq, r.Prime ∧ r ≠ 2 ∧ q ∣ r + 1 ∧
      (∀ r' : ℕ, r'.Prime → r' ≠ 2 → r' ∣ r + 1 → q ≤ r') ∧
      0 ≤ β r ∧ β r ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1))
    (hnp2 : ∀ r ∈ Qq, ¬ ∃ t, r + 1 = q * 2 ^ t) :
    ∏ r ∈ Qq, β r ≤ ((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ e := by
  have hq' : (5 : ℚ) ≤ q := by exact_mod_cast hq5
  have hbase_ge1 : (1 : ℚ) ≤ (q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1) := by
    rw [one_le_div (by nlinarith)]; nlinarith
  have heach : ∀ r ∈ Qq, β r ≤ (q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1) := by
    intro r hr
    have h2 := two_dvd_succ_of_prime_ne_two (hspec r hr).1 (hspec r hr).2.1
    have hge2 : 2 * q * q ≤ r + 1 := by
      rcases child_cases_self (by omega) h2 hq (by omega) (hspec r hr).2.2.1 (hspec r hr).2.2.2.1 with h | h
      · exact absurd h (hnp2 r hr)
      · exact h
    have h1 := (hspec r hr).2.2.2.2.2
    have h2qq50 : 50 ≤ 2 * q * q := by nlinarith
    have h2' := B_anti (x := 2 * q * q - 1) (y := r) (by omega) (by omega)
    have h3' : (((2 * q * q - 1 : ℕ) : ℚ) + 1) / (((2 * q * q - 1 : ℕ) : ℚ) - 1) =
        (q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1) := by
      have hcast : ((2 * q * q - 1 : ℕ) : ℚ) = 2 * (q : ℚ) ^ 2 - 1 := by
        rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
      rw [hcast, div_eq_div_iff (by nlinarith) (by nlinarith)]
      ring
    exact h1.trans (h2'.trans (le_of_eq h3'))
  have h1 : ∏ r ∈ Qq, β r ≤ ∏ _r ∈ Qq, ((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) :=
    Finset.prod_le_prod (fun r hr => (hspec r hr).2.2.2.2.1) heach
  rw [Finset.prod_const] at h1
  exact h1.trans (pow_le_pow_right₀ hbase_ge1 hcard)

private theorem fiber_quad_bound_q {q e : ℕ} {Fq : Finset ℕ} {β : ℕ → ℚ}
    (hq : q.Prime) (hq5 : 5 ≤ q) (hcard : Fq.card ≤ e)
    (hspec : ∀ r ∈ Fq, r.Prime ∧ r ≠ 2 ∧ q ∣ r + 1 ∧
      (∀ r' : ℕ, r'.Prime → r' ≠ 2 → r' ∣ r + 1 → q ≤ r') ∧
      0 ≤ β r ∧ β r ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1))
    (hmod3 : ∀ r ∈ Fq, r % 3 ≠ 2) :
    ∏ r ∈ Fq, β r ≤
      (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ e) := by
  classical
  have hsplit := Finset.prod_filter_mul_prod_filter_not Fq (fun r => ∃ t, r + 1 = q * 2 ^ t) β
  set Pq := Fq.filter (fun r => ∃ t, r + 1 = q * 2 ^ t)
  set Qq := Fq.filter (fun r => ¬ ∃ t, r + 1 = q * 2 ^ t)
  have hq_mod3 : q % 3 = 1 ∨ q % 3 = 2 := by
    have h3 : ¬ 3 ∣ q := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp hd
      omega
    omega
  have hPq_step : ∀ r ∈ Pq, ∀ r' ∈ Pq, r < r' → 4 * r + 3 ≤ r' := by
    intro r hr r' hr' hlt
    obtain ⟨hrF, t, ht⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr'F, t', ht'⟩ := Finset.mem_filter.mp hr'
    have hrm1 : r % 3 = 1 := by
      have hrp := (hspec r hrF).1
      have hge := two_mul_le hq (by omega) hrp (hspec r hrF).2.1 (hspec r hrF).2.2.1
      have hne3 : r ≠ 3 := by omega
      have h3n : r % 3 ≠ 0 := fun h => hne3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hrp).mp (Nat.dvd_of_mod_eq_zero h)).symm
      have := hmod3 r hrF
      omega
    have hr'm1 : r' % 3 = 1 := by
      have hrp := (hspec r' hr'F).1
      have hge := two_mul_le hq (by omega) hrp (hspec r' hr'F).2.1 (hspec r' hr'F).2.2.1
      have hne3 : r' ≠ 3 := by omega
      have h3n : r' % 3 ≠ 0 := fun h => hne3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hrp).mp (Nat.dvd_of_mod_eq_zero h)).symm
      have := hmod3 r' hr'F
      omega
    have htt' : t < t' := by
      by_contra hcon
      have : 2 ^ t' ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    have hmod_pow : ∀ k : ℕ, 2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Nat.mul_mod, ih]
        by_cases hk : k % 2 = 0
        · rw [if_pos hk, if_neg (by omega)]
        · rw [if_neg hk, if_pos (by omega)]
    have hpar : t % 2 = t' % 2 := by
      have h1 : (q * 2 ^ t) % 3 = 2 := by rw [← ht]; omega
      have h2 : (q * 2 ^ t') % 3 = 2 := by rw [← ht']; omega
      rw [Nat.mul_mod, hmod_pow t] at h1
      rw [Nat.mul_mod, hmod_pow t'] at h2
      rcases hq_mod3 with hq1 | hq2
      · by_cases ht2 : t % 2 = 0 <;> by_cases ht'2 : t' % 2 = 0 <;> first | omega | simp [hq1, ht2, ht'2] at h1 h2
      · by_cases ht2 : t % 2 = 0 <;> by_cases ht'2 : t' % 2 = 0 <;> first | omega | simp [hq2, ht2, ht'2] at h1 h2
    have ht2le : t + 2 ≤ t' := by omega
    have hpow4 : 4 * 2 ^ t ≤ 2 ^ t' := by
      have : 2 ^ (t + 2) ≤ 2 ^ t' := Nat.pow_le_pow_right (by norm_num) ht2le
      rw [pow_add] at this
      linarith
    nlinarith
  have hPq_bound : ∏ r ∈ Pq, β r ≤
      if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2) := by
    have hle : ∏ r ∈ Pq, β r ≤ ∏ r ∈ Pq, (((r : ℚ) + 1) / ((r : ℚ) - 1)) :=
      Finset.prod_le_prod (fun r hr => (hspec r (Finset.mem_filter.mp hr).1).2.2.2.2.1)
        (fun r hr => (hspec r (Finset.mem_filter.mp hr).1).2.2.2.2.2)
    have hq' : (5 : ℚ) ≤ q := by exact_mod_cast hq5
    by_cases hq1 : q % 3 = 1
    · rw [if_pos hq1]
      have hmin : ∀ r ∈ Pq, 2 * q - 1 ≤ r := by
        intro r hr
        have hrF := (Finset.mem_filter.mp hr).1
        have := two_mul_le hq (by omega) (hspec r hrF).1 (hspec r hrF).2.1 (hspec r hrF).2.2.1
        omega
      have htb := quad_tail_bound _ Pq (2 * q - 1) rfl (by omega) hmin hPq_step
      refine hle.trans (htb.trans (le_of_eq ?_))
      have hcast : ((2 * q - 1 : ℕ) : ℚ) = 2 * (q : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hcast, div_eq_div_iff (by linarith) (by linarith)]
      ring
    · rw [if_neg hq1]
      have hq2 : q % 3 = 2 := by omega
      have hmin : ∀ r ∈ Pq, 4 * q - 1 ≤ r := by
        intro r hr
        obtain ⟨hrF, t, ht⟩ := Finset.mem_filter.mp hr
        have hrp := (hspec r hrF).1
        have hge := two_mul_le hq (by omega) hrp (hspec r hrF).2.1 (hspec r hrF).2.2.1
        have hrm1 : r % 3 = 1 := by
          have hne3 : r ≠ 3 := by omega
          have h3n : r % 3 ≠ 0 := fun h => hne3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hrp).mp (Nat.dvd_of_mod_eq_zero h)).symm
          have := hmod3 r hrF
          omega
        have ht2 : 2 ≤ t := by
          by_contra hlt
          interval_cases t
          · simp at ht; omega
          · simp at ht; omega
        have h4 : 4 ≤ 2 ^ t := by
          have : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht2
          omega
        have h4q : q * 4 ≤ q * 2 ^ t := Nat.mul_le_mul_left q h4
        omega
      have htb := quad_tail_bound _ Pq (4 * q - 1) rfl (by omega) hmin hPq_step
      refine hle.trans (htb.trans (le_of_eq ?_))
      have hcast : ((4 * q - 1 : ℕ) : ℚ) = 4 * (q : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hcast, div_eq_div_iff (by linarith) (by linarith)]
      ring
  have hQq_bound := quad_leaf_bound_q hq hq5 ((Finset.card_filter_le _ _).trans hcard)
    (fun r hr => hspec r (Finset.mem_filter.mp hr).1)
    (fun r hr => (Finset.mem_filter.mp hr).2)
  rw [← hsplit]
  refine mul_le_mul hPq_bound hQq_bound
    (Finset.prod_nonneg fun r hr => (hspec r (Finset.mem_filter.mp hr).1).2.2.2.2.1) ?_
  have hq' : (5 : ℚ) ≤ q := by exact_mod_cast hq5
  split_ifs <;> exact div_nonneg (by linarith) (by linarith)

private theorem graham_not3_of_beta {a c : ℕ} {S : Finset ℕ} (β : ℕ → ℚ)
    (hc_odd : Odd c) (h3c : ¬ 3 ∣ c) (ha20 : 20 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (h1β : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hstep : ∀ p ∈ S, ∀ d ∈ S, d ∣ p + 1 →
      (∀ d' : ℕ, d'.Prime → d' ≠ 2 → d' ∣ p + 1 → d ≤ d') →
      (1 + 1 / (d : ℚ)) * β p ≤ β d) :
    (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
      (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) *
      ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) := by
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  obtain ⟨g, hg⟩ := exists_minOddFac
  have hpos : ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos
  have hβpos : ∀ p ∈ S, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ S, g p ∈ S → g p ≠ 1 := fun p _ h h1' => by
    have := (hS _ h).1; rw [h1'] at this; exact Nat.not_prime_one this
  have hpath := path_bound g β S.card S rfl hpos
    (fun p hp hgS => by
      have hc' := (hg p).2.2.1 (hg1 p hp hgS)
      have h2 := two_mul_le hc'.1 hc'.2 (hS p hp).1 (hS p hp).2.1 (hg p).1
      have := hc'.1.two_le; omega)
    (fun p hp p' hp' hgS heq => by
      have hc' := (hg p).2.2.1 (hg1 p hp hgS)
      exact child_inj_multi hS hbal hp hp' hc'.1 hc'.2 (hS _ hgS).2.2 (hg p).1 (heq ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp hgS => hstep p hp (g p) hgS (hg p).1 (hg p).2.2.2)
  set L := S.filter (fun r => g r ∉ S)
  have hLP : ∀ r ∈ L, r ∈ S := fun r hr => (Finset.mem_filter.mp hr).1
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not L (fun r => g r = 1) β
  set LM := L.filter (fun r => g r = 1)
  set Lc := L.filter (fun r => ¬ g r = 1)
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not LM (fun r => r < 8191) β
  have hLM_small : ∏ r ∈ LM.filter (fun r => r < 8191), β r ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : LM.filter (fun r => r < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro r hr
      obtain ⟨hrLM, hlt⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrL, hg1r⟩ := Finset.mem_filter.mp hrLM
      obtain ⟨k, hk⟩ := (hg r).2.1 hg1r
      have := mersenne_small (hS r (hLP r hrL)).1 hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hβpos i (hLP i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)).le)
      (fun i hi _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact h1β.1
        · exact h1β.2.1
        · exact h1β.2.2.1
        · exact h1β.2.2.2)
    have eprod : ∏ r ∈ ({3, 7, 31, 127} : Finset ℕ), β r = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]; ring
    rwa [eprod] at h
  have hLM_tail : ∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r ≤ 2048 / 2047 := by
    have hmemT : ∀ r ∈ LM.filter (fun r => ¬ r < 8191), r ∈ LM ∧ 8191 ≤ r := fun r hr => by
      obtain ⟨h1', h2'⟩ := Finset.mem_filter.mp hr; exact ⟨h1', by omega⟩
    have hle : ∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r ≤
        ∏ r ∈ LM.filter (fun r => ¬ r < 8191), (((r : ℚ) + 1) / ((r : ℚ) - 1)) :=
      Finset.prod_le_prod
        (fun r hr => (hβpos r (hLP r (Finset.mem_filter.mp (hmemT r hr).1).1)).le)
        (fun r hr => (hB r (hLP r (Finset.mem_filter.mp (hmemT r hr).1).1)).2)
    have htb := tail_bound _ _ 8191 rfl (by norm_num) (fun r hr => (hmemT r hr).2)
      (fun r hr r' hr' hlt => by
        obtain ⟨k, hk⟩ := (hg r).2.1 (Finset.mem_filter.mp (hmemT r hr).1).2
        obtain ⟨k', hk'⟩ := (hg r').2.1 (Finset.mem_filter.mp (hmemT r' hr').1).2
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this; omega)
    exact hle.trans (htb.trans (by norm_num))
  have hBpos : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    have h3 : (0 : ℚ) ≤ β 3 := by linarith [h1β.1]
    have h7 : (0 : ℚ) ≤ β 7 := by linarith [h1β.2.1]
    have h31 : (0 : ℚ) ≤ β 31 := by linarith [h1β.2.2.1]
    have h127 : (0 : ℚ) ≤ β 127 := by linarith [h1β.2.2.2]
    positivity
  have hLM_prod : ∏ r ∈ LM, β r ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    rw [← hsplit2]
    refine mul_le_mul hLM_small hLM_tail
      (Finset.prod_nonneg fun r hr => (hβpos r (hLP r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)).le)
      (by
        have h3 : (0 : ℚ) ≤ β 3 := by linarith [h1β.1]
        have h7 : (0 : ℚ) ≤ β 7 := by linarith [h1β.2.1]
        have h31 : (0 : ℚ) ≤ β 31 := by linarith [h1β.2.2.1]
        have h127 : (0 : ℚ) ≤ β 127 := by linarith [h1β.2.2.2]
        positivity)
  have hLc_sub : Lc ⊆ S := fun r hr => hLP r (Finset.mem_filter.mp hr).1
  have hLc_spec : ∀ r ∈ Lc, (g r).Prime ∧ g r ≠ 2 ∧ g r ∣ c ∧ g r ∣ r + 1 := by
    intro r hr
    obtain ⟨hrL, hgne1⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrS, hgnS⟩ := Finset.mem_filter.mp hrL
    have hc' := (hg r).2.2.1 hgne1
    have hgc : g r ∣ c := by
      by_contra hndvd
      exact hgnS (child_mem_S_multi hS hbal hrS hc'.1 hc'.2 hndvd (hg r).1)
    exact ⟨hc'.1, hc'.2, hgc, (hg r).1⟩
  have hLc_mod3 : ∀ r ∈ Lc, r % 3 ≠ 2 := by
    intro r hr hmod
    have h3d : 3 ∣ r + 1 := by omega
    have hle3 : g r ≤ 3 := (hg r).2.2.2 3 (by norm_num) (by norm_num) h3d
    have hgp := (hLc_spec r hr).1.two_le
    have hg2 := (hLc_spec r hr).2.1
    have hg3 : g r = 3 := by omega
    exact h3c (hg3 ▸ (hLc_spec r hr).2.2.1)
  have hLc_dvd : ∏ r ∈ Lc, g r ∣ c := by
    have h := core_leaf_prod_dvd_c (m := 1) hLc_sub hS hbal (one_dvd _)
      (Nat.coprime_one_left _) (Nat.coprime_one_left _) hLc_spec
    simpa only [one_mul] using h
  have hLc_fiber : ∏ r ∈ Lc, β r = ∏ q ∈ c.primeFactors, ∏ r ∈ Lc.filter (fun r => g r = q), β r := by
    symm
    exact Finset.prod_fiberwise_of_maps_to
      (fun r hr => Nat.mem_primeFactors.mpr ⟨(hLc_spec r hr).1, (hLc_spec r hr).2.2.1, hc0⟩) β
  have hLc_prod : ∏ r ∈ Lc, β r ≤ ∏ q ∈ c.primeFactors,
      (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q) := by
    rw [hLc_fiber]
    refine Finset.prod_le_prod (fun q _ => Finset.prod_nonneg fun r hr => (hβpos r (hLc_sub (Finset.mem_filter.mp hr).1)).le) ?_
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := fun h => by
      have : 2 ∣ c := h ▸ Nat.dvd_of_mem_primeFactors hq
      obtain ⟨k, hk⟩ := hc_odd; omega
    have hq3 : q ≠ 3 := fun h => h3c (h ▸ Nat.dvd_of_mem_primeFactors hq)
    have hq5 : 5 ≤ q := by
      have := hqp.two_le
      by_contra hlt; interval_cases q <;> first | exact hq2 rfl | exact hq3 rfl | norm_num at hqp
    have hcard := fiber_card_le_fac hc0 hqp hLc_dvd
    refine fiber_quad_bound_q hqp hq5 hcard ?_ (fun r hr => hLc_mod3 r (Finset.mem_filter.mp hr).1)
    intro r hr
    obtain ⟨hrLc, hgr⟩ := Finset.mem_filter.mp hr
    have hrS := hLc_sub hrLc
    exact ⟨(hS r hrS).1, (hS r hrS).2.1, hgr ▸ (hg r).1,
      fun r' hr' hr'2 hr'd => hgr ▸ (hg r).2.2.2 r' hr' hr'2 hr'd,
      (hβpos r hrS).le, (hB r hrS).2⟩
  have hS_bound : ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤
      ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) *
        ∏ q ∈ c.primeFactors,
          (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
            (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q) :=
    hpath.trans (by
      rw [← hsplit1]
      exact mul_le_mul hLM_prod hLc_prod (Finset.prod_nonneg fun r hr => (hβpos r (hLc_sub hr)).le) hBpos)
  have hEqQ := multi_balance_rat hc0 hpos hbal
  have hT2 : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 20 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha20
    linarith [one_div_le_one_div_of_le (by positivity) h2]
  have hcomb : (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
      (∏ q ∈ c.primeFactors,
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
          (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) =
      ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => by ring
  have hstep1 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
      (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
      (((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) *
        ∏ q ∈ c.primeFactors,
          (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
            (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) := by
    calc (2 : ℚ)
        = ((1 + 1 / (2 : ℚ) ^ a) *
            ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
            ∏ p ∈ S, (1 + 1 / (p : ℚ)) := hEqQ.symm
      _ ≤ ((1 + 1 / (2 : ℚ) ^ 20) *
            ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
            (((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) *
              ∏ q ∈ c.primeFactors,
                (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
                  (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hT2 (Finset.prod_nonneg fun _ _ => by positivity))
            hS_bound
            (Finset.prod_nonneg fun _ _ => by positivity)
            (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))
  have hrearr : (1 + 1 / (2 : ℚ) ^ 20) *
      (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
      (((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) *
        ∏ q ∈ c.primeFactors,
          (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
            (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) =
      (1 + 1 / (2 : ℚ) ^ 20) *
        (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) *
          (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
          (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) *
        ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) := by
    rw [← hcomb]; ring
  linarith

private theorem graham_2mod4_not35 {a c : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (h3c : ¬ 3 ∣ c) (h5c : ¬ 5 ∣ c) (ha20 : 20 ≤ a) (h4 : a % 4 = 2)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) :
    (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
      (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) *
      (if 7 ∣ c then
        (8 / 5) * (if 31 ∣ c then (1 : ℚ) else 256 / 243) *
          (if 127 ∣ c then 1 else 127 / 126) * (2048 / 2047)
       else 8388608 / 4206585) := by
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  have h5seed : 5 ∣ 2 ^ a + 1 := by
    simpa using five_pow_dvd_two_pow_add_one (k := 0) h4 (one_dvd a)
  have h5S : 5 ∈ S :=
    mem_S_of_dvd_lhs_multi hS hbal (by norm_num) (by norm_num) h5c
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h5seed _) _)
  have h3S : 3 ∈ S := child_mem_S_multi hS hbal h5S (by norm_num) (by norm_num) h3c (by norm_num)
  have T3 : ∀ p ∈ S, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    child_inj_multi hS hbal hp h5S (by norm_num) (by norm_num) h3c hd (by norm_num)
  have T5 : ∀ p ∈ S, ¬ 5 ∣ p + 1 := fun p hp =>
    seed_disjoint_child_multi hS hbal (by norm_num) (by norm_num) h5c h5seed hp
  have h31_not : 7 ∈ S → 13 ∈ S → 31 ∉ S := fun h7 h13 h31 => by
    have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have h := S_abund_multi hc0 hS hbal hsub
    revert h; decide
  have h127_not : 7 ∈ S → 13 ∈ S → 103 ∈ S → 127 ∉ S := fun h7 h13 h103 h127 => by
    have hsub : ({3, 5, 7, 13, 103, 127} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have h := S_abund_multi hc0 hS hbal hsub
    revert h; decide
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 8 / 5
    else if p = 5 then 6 / 5
    else if p = 7 then
      (if 7 ∉ S then 1
       else if 13 ∉ S then 8 / 7 * (182 / 180)
       else if 103 ∉ S then 8 / 7 * (14 / 13 * (884 / 882))
       else 8 / 7 * (14 / 13 * (104 / 103 * (824 / 822))))
    else if p = 13 then
      (if 103 ∉ S then 14 / 13 * (884 / 882)
       else 14 / 13 * (104 / 103 * (824 / 822)))
    else if p = 103 then 104 / 103 * (824 / 822)
    else if p = 31 then (if 31 ∣ c ∨ (7 ∈ S ∧ 13 ∈ S) then 1 else 256 / 243)
    else if p = 61 then 62 / 61 * (488 / 486)
    else if p = 127 then (if 127 ∣ c ∨ (7 ∈ S ∧ 13 ∈ S ∧ 103 ∈ S) then 1 else 127 / 126)
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have b3 : β 3 = 8 / 5 := by simp [β]
  have b5 : β 5 = 6 / 5 := by simp [β]
  have b7 : β 7 = if 7 ∉ S then 1
      else if 13 ∉ S then 8 / 7 * (182 / 180)
      else if 103 ∉ S then 8 / 7 * (14 / 13 * (884 / 882))
      else 8 / 7 * (14 / 13 * (104 / 103 * (824 / 822))) := by simp [β]
  have b13 : β 13 = if 103 ∉ S then 14 / 13 * (884 / 882)
      else 14 / 13 * (104 / 103 * (824 / 822)) := by simp [β]
  have b103 : β 103 = 104 / 103 * (824 / 822) := by simp [β]
  have b31 : β 31 = if 31 ∣ c ∨ (7 ∈ S ∧ 13 ∈ S) then 1 else 256 / 243 := by simp [β]
  have b61 : β 61 = 62 / 61 * (488 / 486) := by simp [β]
  have b127 : β 127 = if 127 ∣ c ∨ (7 ∈ S ∧ 13 ∈ S ∧ 103 ∈ S) then 1 else 127 / 126 := by simp [β]
  have bd : ∀ d, d ≠ 3 → d ≠ 5 → d ≠ 7 → d ≠ 13 → d ≠ 103 → d ≠ 31 → d ≠ 61 → d ≠ 127 →
      β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) := fun d e3 e5 e7 e13 e103 e31 e61 e127 => by
    dsimp [β]
    rw [if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e31, if_neg e61, if_neg e127]
  have h1β : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 := by
    rw [b3, b7, b31, b127]
    refine ⟨by norm_num, ?_, ?_, ?_⟩ <;> split_ifs <;> norm_num
  have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7, if_neg (not_not.mpr hp)]; split_ifs <;> norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; split_ifs <;> norm_num
    by_cases e103 : p = 103
    · subst e103; rw [b103]; norm_num
    by_cases e31 : p = 31
    · subst e31
      have hcond : ¬ (31 ∣ c ∨ (7 ∈ S ∧ 13 ∈ S)) := by
        rintro (h | ⟨h7, h13⟩)
        · exact (hS 31 hp).2.2 h
        · exact h31_not h7 h13 hp
      rw [b31, if_neg hcond]; norm_num
    by_cases e61 : p = 61
    · subst e61; rw [b61]; norm_num
    by_cases e127 : p = 127
    · subst e127
      have hcond : ¬ (127 ∣ c ∨ (7 ∈ S ∧ 13 ∈ S ∧ 103 ∈ S)) := by
        rintro (h | ⟨h7, h13, h103⟩)
        · exact (hS 127 hp).2.2 h
        · exact h127_not h7 h13 h103 hp
      rw [b127, if_neg hcond]; norm_num
    rw [bd p e3 e5 e7 e13 e103 e31 e61 e127]
    exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
  have hstep : ∀ p ∈ S, ∀ d ∈ S, d ∣ p + 1 →
      (∀ d' : ℕ, d'.Prime → d' ≠ 2 → d' ∣ p + 1 → d ≤ d') →
      (1 + 1 / (d : ℚ)) * β p ≤ β d := by
    intro p hp d hdS hd hmin
    by_cases e3 : d = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : d = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : d = 7
    · subst e7
      rw [b7, if_neg (not_not.mpr hdS)]
      by_cases h13 : 13 ∈ S
      · rw [if_neg (not_not.mpr h13)]
        obtain rfl : p = 13 :=
          child_inj_multi hS hbal hp h13 (by norm_num) (by norm_num) (hS 7 hdS).2.2 hd (by norm_num)
        rw [b13]; split_ifs <;> norm_num
      · rw [if_pos h13]
        have hpne13 : p ≠ 13 := fun h => h13 (h ▸ hp)
        have hge := R7_basic (hS p hp).1 hd
          (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
          (fun h => by have := hmin 5 (by norm_num) (by norm_num) h; omega)
          (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) (hS 7 hdS).2.2 hp) hpne13
        exact step_ge (t := 181) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e13 : d = 13
    · subst e13
      rw [b13]
      by_cases h103 : 103 ∈ S
      · rw [if_neg (not_not.mpr h103)]
        obtain rfl : p = 103 :=
          child_inj_multi hS hbal hp h103 (by norm_num) (by norm_num) (hS 13 hdS).2.2 hd (by norm_num)
        rw [b103]; norm_num
      · rw [if_pos h103]
        have hpne103 : p ≠ 103 := fun h => h103 (h ▸ hp)
        have hge := R13_no103 (hS p hp).1 hd
          (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) (hS 13 hdS).2.2 hp) hpne103 hmin
        exact step_ge (t := 883) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e103 : d = 103
    · subst e103
      rw [b103]
      exact step_ge (t := 823) (by norm_num) (R103 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
    by_cases e31 : d = 31
    · subst e31
      have hcond : ¬ (31 ∣ c ∨ (7 ∈ S ∧ 13 ∈ S)) := by
        rintro (h | ⟨h7, h13⟩)
        · exact (hS 31 hdS).2.2 h
        · exact h31_not h7 h13 hdS
      rw [b31, if_neg hcond]
      by_cases hp61 : p = 61
      · subst hp61; rw [b61]; norm_num
      · exact step_ge (t := 991) (by norm_num) (R31_no61 (hS p hp).1 hd hp61 hmin) (hB p hp).2 (by norm_num)
    by_cases e61 : d = 61
    · subst e61
      rw [b61]
      exact step_ge (t := 487) (by norm_num) (R61 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
    by_cases e127 : d = 127
    · subst e127
      have hcond : ¬ (127 ∣ c ∨ (7 ∈ S ∧ 13 ∈ S ∧ 103 ∈ S)) := by
        rintro (h | ⟨h7, h13, h103⟩)
        · exact (hS 127 hdS).2.2 h
        · exact h127_not h7 h13 h103 hdS
      rw [b127, if_neg hcond]
      exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
    rw [bd d e3 e5 e7 e13 e103 e31 e61 e127]
    exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans
      (B_step (hS d hdS).1.two_le (two_mul_le (hS d hdS).1 (hS d hdS).2.1 (hS p hp).1 (hS p hp).2.1 hd))
  have hmain := graham_not3_of_beta β hc_odd h3c ha20 hS hbal h1β hB hstep
  have hMle : (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) ≤
      if 7 ∣ c then
        (8 / 5) * (if 31 ∣ c then (1 : ℚ) else 256 / 243) *
          (if 127 ∣ c then 1 else 127 / 126) * (2048 / 2047)
      else 8388608 / 4206585 := by
    rw [b3, b7, b31, b127]
    by_cases h7c : 7 ∣ c
    · have h7n : 7 ∉ S := fun h => (hS 7 h).2.2 h7c
      rw [if_pos h7c, if_pos h7n]
      have h1 : ¬ (7 ∈ S ∧ 13 ∈ S) := fun h => h7n h.1
      have h2 : ¬ (7 ∈ S ∧ 13 ∈ S ∧ 103 ∈ S) := fun h => h7n h.1
      simp only [h1, h2, or_false]
      split_ifs <;> norm_num
    · rw [if_neg h7c]
      by_cases h7S : 7 ∈ S
      · by_cases h13S : 13 ∈ S
        · by_cases h103S : 103 ∈ S
          · simp only [h7S, h13S, h103S, not_true_eq_false, ↓reduceIte, and_self, or_true]
            norm_num
          · simp only [h7S, h13S, h103S, not_true_eq_false, not_false_eq_true, ↓reduceIte, and_self, and_false, or_true, or_false]
            split_ifs <;> norm_num
        · simp only [h7S, h13S, not_true_eq_false, not_false_eq_true, ↓reduceIte, and_false, false_and, or_false]
          split_ifs <;> norm_num
      · simp only [h7S, not_false_eq_true, ↓reduceIte, false_and, or_false]
        split_ifs <;> norm_num
  have hWpos : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
      ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q) := by
    refine mul_nonneg (by positivity) (Finset.prod_nonneg fun q hq => ?_)
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := fun h => by
      have : 2 ∣ c := h ▸ Nat.dvd_of_mem_primeFactors hq
      obtain ⟨k, hk⟩ := hc_odd; omega
    have hq3 : q ≠ 3 := fun h => h3c (h ▸ Nat.dvd_of_mem_primeFactors hq)
    have hq5 : 5 ≤ q := by
      have := hqp.two_le
      by_contra hlt; interval_cases q <;> first | exact hq2 rfl | exact hq3 rfl | norm_num at hqp
    have hq' : (5 : ℚ) ≤ q := by exact_mod_cast hq5
    refine mul_nonneg (mul_nonneg (by positivity) ?_) (pow_nonneg (div_nonneg (by positivity) (by nlinarith)) _)
    split_ifs <;> exact div_nonneg (by linarith) (by linarith)
  exact hmain.trans (mul_le_mul_of_nonneg_left hMle hWpos)


private theorem graham_0mod4_param {a c : ℕ} {S : Finset ℕ} (b3 : ℚ)
    (hc_odd : Odd c) (h3c : ¬ 3 ∣ c) (ha20 : 20 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (hb3_lo : 4 / 3 ≤ b3) (hb3_hi : b3 ≤ 2)
    (h3ok : (3 ∉ S ∨ (∀ p ∈ S, ¬ 3 ∣ p + 1)) ∨
      (56 / 41 ≤ b3 ∧ ∃ p₀ ∈ S, p₀ ∣ 2 ^ a + 1 ∧ p₀ % 3 = 2 ∧ 41 ≤ p₀) ∨
      (40 / 29 ≤ b3 ∧ ∃ p₁ ∈ S, 3 ∣ p₁ + 1 ∧ 59 ≤ p₁) ∨
      (64 / 45 ≤ b3 ∧ ∃ p₁ ∈ S, 3 ∣ p₁ + 1 ∧ 23 ≤ p₁)) :
    (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
      (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) *
      (b3 * (if 7 ∣ c then 1 else if 13 ∣ c then 52 / 45 else 64 / 51) *
        (if 31 ∣ c then 1 else 256 / 243) *
        (if 127 ∣ c then 1 else 127 / 126) * (2048 / 2047)) := by
  classical
  have hmk : ∃ β : ℕ → ℚ,
      β 3 = b3 ∧
      β 7 = (if 7 ∣ c then 1 else if 13 ∣ c then 52 / 45 else 64 / 51) ∧
      β 31 = (if 31 ∣ c then 1 else 256 / 243) ∧
      β 127 = (if 127 ∣ c then 1 else 127 / 126) ∧
      (∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) ∧
      (∀ p ∈ S, ∀ d ∈ S, d ∣ p + 1 →
        (∀ d' : ℕ, d'.Prime → d' ≠ 2 → d' ∣ p + 1 → d ≤ d') →
        (1 + 1 / (d : ℚ)) * β p ≤ β d) := by
    let hasSeed : Prop := ∃ p₀ ∈ S, p₀ ∣ 2 ^ a + 1 ∧ p₀ % 3 = 2 ∧ 41 ≤ p₀
    let hasP1 : Prop := ∃ p₁ ∈ S, 3 ∣ p₁ + 1 ∧ 23 ≤ p₁
    let opt : ℕ := if h : hasSeed then h.choose else if h1 : hasP1 then h1.choose else 0
    have hopt_ne : ∀ d ∈ ({3, 7, 13, 31, 61, 127} : Finset ℕ), opt ≠ d := by
      intro d hd
      by_cases h : hasSeed
      · have hspec := h.choose_spec
        have heq : opt = h.choose := dif_pos h
        rw [heq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · by_cases h1 : hasP1
        · have hspec := h1.choose_spec
          have heq : opt = h1.choose := by dsimp [opt]; rw [dif_neg h, dif_pos h1]
          rw [heq]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        · have heq : opt = 0 := by dsimp [opt]; rw [dif_neg h, dif_neg h1]
          rw [heq]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    let β : ℕ → ℚ := fun p =>
      if p = 3 then b3
      else if p = 7 then (if 7 ∣ c then 1 else if 13 ∣ c then 52 / 45 else 64 / 51)
      else if p = 13 then 14 / 13 * (104 / 102)
      else if p = 31 then (if 31 ∣ c then 1 else 256 / 243)
      else if p = 61 then 62 / 61 * (488 / 486)
      else if p = 127 then (if 127 ∣ c then 1 else 127 / 126)
      else if p = opt ∧ opt ≠ 0 then
        (if hasSeed then 1 + 1 / (p : ℚ) else 2 * ((p : ℚ) + 1) / (2 * (p : ℚ) - 1))
      else ((p : ℚ) + 1) / ((p : ℚ) - 1)
    have b3_eq : β 3 = b3 := by simp [β]
    have b7 : β 7 = if 7 ∣ c then 1 else if 13 ∣ c then 52 / 45 else 64 / 51 := by simp [β]
    have b13 : β 13 = 14 / 13 * (104 / 102) := by simp [β]
    have b31 : β 31 = if 31 ∣ c then 1 else 256 / 243 := by simp [β]
    have b61 : β 61 = 62 / 61 * (488 / 486) := by simp [β]
    have b127 : β 127 = if 127 ∣ c then 1 else 127 / 126 := by simp [β]
    have bopt : opt ≠ 0 → β opt =
        if hasSeed then 1 + 1 / (opt : ℚ) else 2 * ((opt : ℚ) + 1) / (2 * (opt : ℚ) - 1) := fun h0 => by
      dsimp [β]
      rw [if_neg (hopt_ne 3 (by decide)), if_neg (hopt_ne 7 (by decide)),
        if_neg (hopt_ne 13 (by decide)), if_neg (hopt_ne 31 (by decide)),
        if_neg (hopt_ne 61 (by decide)), if_neg (hopt_ne 127 (by decide)),
        if_pos ⟨rfl, h0⟩]
    have bd : ∀ d, d ≠ 3 → d ≠ 7 → d ≠ 13 → d ≠ 31 → d ≠ 61 → d ≠ 127 → d ≠ opt →
        β d = ((d : ℚ) + 1) / ((d : ℚ) - 1) := fun d e3 e7 e13 e31 e61 e127 eopt => by
      dsimp [β]
      rw [if_neg e3, if_neg e7, if_neg e13, if_neg e31, if_neg e61, if_neg e127,
        if_neg (fun h => eopt h.1)]
    have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      intro p hp
      by_cases e3 : p = 3
      · subst e3; rw [b3_eq]; constructor <;> linarith
      by_cases e7 : p = 7
      · subst e7; rw [b7, if_neg (hS 7 hp).2.2]; split_ifs <;> norm_num
      by_cases e13 : p = 13
      · subst e13; rw [b13]; norm_num
      by_cases e31 : p = 31
      · subst e31; rw [b31, if_neg (hS 31 hp).2.2]; norm_num
      by_cases e61 : p = 61
      · subst e61; rw [b61]; norm_num
      by_cases e127 : p = 127
      · subst e127; rw [b127, if_neg (hS 127 hp).2.2]; norm_num
      by_cases eopt : p = opt
      · have h0 : opt ≠ 0 := eopt ▸ (hS p hp).1.pos.ne'
        have hp2 : (2 : ℚ) ≤ opt := by exact_mod_cast (eopt ▸ (hS p hp).1.two_le)
        rw [eopt, bopt h0]
        by_cases hs : hasSeed
        · rw [if_pos hs]
          exact ⟨le_refl _, one_add_le_B (eopt ▸ (hS p hp).1.two_le)⟩
        · rw [if_neg hs]
          constructor
          · rw [show (1 : ℚ) + 1 / (opt : ℚ) = ((opt : ℚ) + 1) / (opt : ℚ) by field_simp]
            rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
          · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      rw [bd p e3 e7 e13 e31 e61 e127 eopt]
      exact ⟨one_add_le_B (hS p hp).1.two_le, le_refl _⟩
    refine ⟨β, b3_eq, b7, b31, b127, hB, ?_⟩
    intro p hp d hdS hd hmin
    by_cases e3 : d = 3
    · subst e3
      rw [b3_eq]
      have hseed_step : hasSeed → 56 / 41 ≤ b3 → (1 + 1 / ((3 : ℕ) : ℚ)) * β p ≤ b3 := fun hs hb => by
        have heq : opt = hs.choose := dif_pos hs
        have hspec := hs.choose_spec
        have h3o : 3 ∣ opt + 1 := by rw [heq]; omega
        have hp_opt : p = opt :=
          child_inj_multi hS hbal hp (heq ▸ hspec.1) (by norm_num) (by norm_num) h3c hd h3o
        have h41 : 41 ≤ opt := by rw [heq]; exact hspec.2.2.2
        have h0 : opt ≠ 0 := by omega
        rw [hp_opt, bopt h0, if_pos hs]
        have hp' : (41 : ℚ) ≤ opt := by exact_mod_cast h41
        have hinv : 1 / (opt : ℚ) ≤ 1 / 41 := one_div_le_one_div_of_le (by norm_num) hp'
        push_cast; linarith
      rcases h3ok with (h3n | hno3) | ⟨hb, hex⟩ | ⟨hb, p₁, hp₁S, h3p₁, hp₁59⟩ | ⟨hb, p₁, hp₁S, h3p₁, hp₁23⟩
      · exact absurd hdS h3n
      · exact absurd hd (hno3 p hp)
      · exact hseed_step hex hb
      · obtain rfl : p = p₁ :=
          child_inj_multi hS hbal hp hp₁S (by norm_num) (by norm_num) h3c hd h3p₁
        exact (step_ge (t := 59) (by norm_num) hp₁59 (hB p hp).2 (by norm_num)).trans hb
      · by_cases hs : hasSeed
        · exact hseed_step hs (by linarith)
        · have h1 : hasP1 := ⟨p₁, hp₁S, h3p₁, hp₁23⟩
          have heq : opt = h1.choose := by dsimp [opt]; rw [dif_neg hs, dif_pos h1]
          have hspec := h1.choose_spec
          have hp_opt : p = opt :=
            child_inj_multi hS hbal hp (heq ▸ hspec.1) (by norm_num) (by norm_num) h3c hd (heq ▸ hspec.2.1)
          have h23 : 23 ≤ opt := by rw [heq]; exact hspec.2.2
          have h0 : opt ≠ 0 := by omega
          rw [hp_opt, bopt h0, if_neg hs]
          have hp' : (23 : ℚ) ≤ opt := by exact_mod_cast h23
          have hle64 : (1 + 1 / ((3 : ℕ) : ℚ)) * (2 * ((opt : ℚ) + 1) / (2 * (opt : ℚ) - 1)) ≤ 64 / 45 := by
            push_cast
            have hden : (0 : ℚ) < 2 * (opt : ℚ) - 1 := by linarith
            rw [show (1 : ℚ) + 1 / 3 = 4 / 3 by norm_num, div_mul_div_comm,
              div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith
          exact hle64.trans hb
    by_cases e7 : d = 7
    · subst e7
      rw [b7, if_neg (hS 7 hdS).2.2]
      by_cases hp13 : p = 13
      · subst hp13
        have h13nc : ¬ 13 ∣ c := (hS 13 hp).2.2
        rw [if_neg h13nc, b13]; norm_num
      · have hge := R7_basic (hS p hp).1 hd
          (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
          (fun h => by have := hmin 5 (by norm_num) (by norm_num) h; omega)
          (no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) (hS 7 hdS).2.2 hp) hp13
        have hle52 : (1 + 1 / ((7 : ℕ) : ℚ)) * β p ≤ 52 / 45 :=
          step_ge (t := 181) (by norm_num) hge (hB p hp).2 (by norm_num)
        refine hle52.trans ?_
        split_ifs <;> norm_num
    by_cases e13 : d = 13
    · subst e13
      rw [b13]
      exact step_ge (t := 103) (by norm_num) (R13_basic (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
    by_cases e31 : d = 31
    · subst e31
      rw [b31, if_neg (hS 31 hdS).2.2]
      by_cases hp61 : p = 61
      · subst hp61; rw [b61]; norm_num
      · exact step_ge (t := 991) (by norm_num) (R31_no61 (hS p hp).1 hd hp61 hmin) (hB p hp).2 (by norm_num)
    by_cases e61 : d = 61
    · subst e61
      rw [b61]
      exact step_ge (t := 487) (by norm_num) (R61 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
    by_cases e127 : d = 127
    · subst e127
      rw [b127, if_neg (hS 127 hdS).2.2]
      exact step_ge (t := 32257) (by norm_num) (R127 (hS p hp).1 hd hmin) (hB p hp).2 (by norm_num)
    by_cases eopt : d = opt
    · by_cases hs : hasSeed
      · have heq : d = hs.choose := eopt.trans (dif_pos hs)
        have hspec := hs.choose_spec
        exact absurd hd (seed_disjoint_child_multi hS hbal (hS d hdS).1 (hS d hdS).2.1
          (hS d hdS).2.2 (heq ▸ hspec.2.1) hp)
      · by_cases h1 : hasP1
        · have heq : opt = h1.choose := by dsimp [opt]; rw [dif_neg hs, dif_pos h1]
          have hspec := h1.choose_spec
          have hd3 : 3 ∣ opt + 1 := heq ▸ hspec.2.1
          have hd23 : 23 ≤ opt := heq ▸ hspec.2.2
          have h0 : opt ≠ 0 := by omega
          have hp2 := two_dvd_succ_of_prime_ne_two (hS p hp).1 (hS p hp).2.1
          have hcop2d : Nat.Coprime 2 d :=
            (Nat.coprime_primes Nat.prime_two (hS d hdS).1).mpr (hS d hdS).2.1.symm
          have h2d : 2 * d ∣ p + 1 := hcop2d.mul_dvd_of_dvd_of_dvd hp2 hd
          obtain ⟨k, hk⟩ := h2d
          have hk2 : 2 ≤ k := by
            by_contra hlt
            have hk1 : k = 1 := by
              have : 0 < p + 1 := Nat.succ_pos p
              have : k ≠ 0 := fun h0' => by rw [h0', mul_zero] at hk; omega
              omega
            rw [hk1, mul_one] at hk
            have hp_eq : p = 2 * opt - 1 := by rw [← eopt]; omega
            have h3p : 3 ∣ p := by omega
            have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) (hS p hp).1).mp h3p).symm
            omega
          have h4d_add : 4 * d ≤ p + 1 := by nlinarith
          have h4d : 4 * opt - 1 ≤ p := by rw [← eopt]; omega
          have hB_le : β p ≤ ((4 * opt - 1 : ℕ) + 1 : ℚ) / (((4 * opt - 1 : ℕ) : ℚ) - 1) :=
            (hB p hp).2.trans (B_anti (by omega) h4d)
          rw [eopt, bopt h0, if_neg hs]
          have hd' : (23 : ℚ) ≤ opt := by exact_mod_cast hd23
          have hcast : ((4 * opt - 1 : ℕ) : ℚ) = 4 * (opt : ℚ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; rfl
          rw [hcast] at hB_le
          have hopt0 : (opt : ℚ) ≠ 0 := by linarith
          have hden1 : 4 * (opt : ℚ) - 1 - 1 ≠ 0 := by linarith
          have hden2 : 2 * (opt : ℚ) - 1 ≠ 0 := by linarith
          have hsimp : (1 + 1 / (opt : ℚ)) * ((4 * (opt : ℚ) - 1 + 1) / (4 * (opt : ℚ) - 1 - 1)) =
              2 * ((opt : ℚ) + 1) / (2 * (opt : ℚ) - 1) := by
            rw [one_add_div hopt0, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hopt0 hden1) hden2]
            ring
          exact (mul_le_mul_of_nonneg_left hB_le (by positivity)).trans (le_of_eq hsimp)
        · have heq : d = 0 := eopt.trans (by dsimp [opt]; rw [dif_neg hs, dif_neg h1])
          exact absurd heq (hS d hdS).1.pos.ne'
    rw [bd d e3 e7 e13 e31 e61 e127 eopt]
    exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans
      (B_step (hS d hdS).1.two_le (two_mul_le (hS d hdS).1 (hS d hdS).2.1 (hS p hp).1 (hS p hp).2.1 hd))
  obtain ⟨β, b3_eq, b7, b31, b127, hB, hstep⟩ := hmk
  have h1β : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 := by
    rw [b3_eq, b7, b31, b127]
    refine ⟨by linarith, ?_, ?_, ?_⟩ <;> split_ifs <;> norm_num
  have hmain := graham_not3_of_beta β hc_odd h3c ha20 hS hbal h1β hB hstep
  rw [b3_eq, b7, b31, b127] at hmain
  exact hmain

private theorem single_prime_setup {q e a : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq5 : 5 ≤ q) (he2 : 2 ≤ e) (ha1 : 1 ≤ a)
    (hSprime : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * q ^ e)
    (hbal : (∏ p ∈ (2 ^ a * q ^ e).primeFactors, (1 + p ^ (2 ^ a * q ^ e).factorization p)) *
        (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * q ^ e)) * ∏ p ∈ S, p) :
    Odd (q ^ e) ∧ ¬ 3 ∣ q ^ e ∧ (q ^ e).primeFactors = {q} ∧ (q ^ e).factorization q = e ∧
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ q ^ e) ∧
    (2 ^ a + 1) * (∏ r ∈ (q ^ e).primeFactors, (1 + r ^ (q ^ e).factorization r)) *
      (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p := by
  have hq2 : q ≠ 2 := by omega
  have hodd : Odd (q ^ e) := (hq.odd_of_ne_two hq2).pow
  have h3c : ¬ 3 ∣ q ^ e := fun hd => by
    have h3q : 3 ∣ q := Nat.Prime.dvd_of_dvd_pow (by norm_num) hd
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp h3q
    omega
  have hpf : (q ^ e).primeFactors = {q} := Nat.primeFactors_prime_pow (by omega) hq
  have hfac : (q ^ e).factorization q = e := by
    rw [hq.factorization_pow, Finsupp.single_eq_same]
  have hS' : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ q ^ e := fun p hp => by
    obtain ⟨hpp, hpnd⟩ := hSprime p hp
    refine ⟨hpp, fun h2 => by subst h2; exact hpnd (dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.ne_of_gt ha1)) _),
      fun hd => hpnd (dvd_mul_of_dvd_right hd _)⟩
  have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2.u_eq_mul_of_prime_pow
    ha1 hq hq2 (by omega : 1 ≤ e)
  dsimp only at hu
  have hbal' : (2 ^ a + 1) * (∏ r ∈ (q ^ e).primeFactors, (1 + r ^ (q ^ e).factorization r)) *
      (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p := by
    rw [hpf, Finset.prod_singleton, hfac]
    rw [hu, show 2 * (2 ^ a * q ^ e) = 2 ^ (a + 1) * q ^ e by ring] at hbal
    exact hbal
  exact ⟨hodd, h3c, hpf, hfac, hS', hbal'⟩

end UnifiedQuadraticCollapse

/-- Hypothesis 1: `a % 4 = 2` Cunningham-chain bound for single primes `7 <= q < 400 * e`,
slashed to `q < 600 or q ^ 2 < 1460 * e` (`q < 300 or q ^ 2 < 1460 * e` when `q % 3 = 2`),
exact single-prime quadratic weight `>= 2` (with sharper `q = 7` factor), `20 <= a`,
`not (5 | a)`, `3, 5 in S`, `forall p in S, p % 5 != 4 and (p != 5 -> p % 3 != 2)`. -/
def H1 : Prop :=
  ∀ q e : ℕ, q.Prime → 7 ≤ q → 2 ≤ e → q < 400 * e →
    (q < 600 ∨ q ^ 2 < 1460 * e) →
    (q % 3 = 2 → q < 300 ∨ q ^ 2 < 1460 * e) →
    (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
      ((1 + 1 / ((q : ℚ) ^ e)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ e)) *
      (if q = 7 then (266338304 : ℚ) / 156687615 else 8388608 / 4206585) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * q ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      20 ≤ a → a % 4 = 2 → ¬ 5 ∣ a → 3 ∈ S → 5 ∈ S →
      (∀ p ∈ S, p % 5 ≠ 4 ∧ (p ≠ 5 → p % 3 ≠ 2)) →
      ¬ 3 ∣ 2 ^ a + 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)).card ≤ M2

/-- Hypothesis 2: `a % 4 = 2` Cunningham-chain bound for the single prime `q = 5` (`2 <= e`),
with `20 <= a` and 5-adic LTE exclusion `not (5 ^ e | a)`. -/
def H2 : Prop :=
  ∀ e : ℕ, 2 ≤ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → ¬ r ^ 2 ∣ 1 + 5 ^ e) →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * 5 ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      20 ≤ a → a % 4 = 2 → ¬ 5 ^ e ∣ a →
      ¬ 3 ∣ 2 ^ a + 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)).card ≤ M2

/-- Hypothesis 3: `4 | a` non-locked Cunningham-chain bound for single primes `5 <= q`, `2 <= e`,
slashed from linear `q < 400 * e` to quadratic `q ^ 2 < 56 * e` and exact quadratic weight `>= 2`
(with sharpened `q = 7`, `q = 13`, and seed-decoupled vs non-locked factors), `20 <= a`, and
explicit exclusion of the `q % 24 = 17` locked slice. -/
def H3 : Prop :=
  ∀ q e : ℕ, q.Prime → 5 ≤ q → 2 ≤ e → q ^ 2 < 56 * e →
    (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
      ((1 + 1 / ((q : ℚ) ^ e)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ e)) *
      (if q = 7 then (266338304 : ℚ) / 183548349
       else if q = 13 then 13849591808 / 8259675705
       else if q % 24 = 17 ∧ Even e then 85228257280 / 46348196517
       else 17045651456 / 9360965799) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * q ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      20 ≤ a → 4 ∣ a →
      ¬ (q % 24 = 17 ∧ Even e ∧ q ∣ 2 ^ a + 1 ∧ 3 ∈ S ∧
        ∃ p₁ ∈ ({5, 11, 23, 29, 41, 47} : Finset ℕ), p₁ ∈ S) →
      ¬ 3 ∣ 2 ^ a + 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)).card ≤ M2

/-- Hypothesis 4: `4 | a` locked-slice Cunningham-chain bound (`q % 24 = 17`, `Even e`,
`q < 400 * e`, `20 <= a`, `q | 2 ^ a + 1`, `3 in S`, `exists p1 in {5, 11, 23, 29, 41, 47}, p1 in S`),
with `p1 in {23, 29, 41, 47}` slashed to `q ^ 2 < 102 * e`. -/
def H4 : Prop :=
  ∀ q e : ℕ, q.Prime → 2 ≤ e → q < 400 * e → q % 24 = 17 → Even e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * q ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      20 ≤ a → 4 ∣ a → q ∣ 2 ^ a + 1 → 3 ∈ S →
      (∃ p₁ ∈ ({5, 11, 23, 29, 41, 47} : Finset ℕ), p₁ ∈ S) →
      ((∃ p₁ ∈ ({5, 11} : Finset ℕ), p₁ ∈ S) ∨ q ^ 2 < 102 * e) →
      ¬ 3 ∣ 2 ^ a + 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)).card ≤ M2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H1_R1.H2 := by
  intro h1 h2 h3 h4 q e hq hq5 he2 hq400 hnosq
  have hq_mod3 : q % 3 = 1 ∨ q % 3 = 2 := by
    have h3q : ¬ 3 ∣ q := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp hd; omega
    omega
  -- Collect conditional M2 bounds for each of the four branches.
  have hM1 : ∃ M1 : ℕ, ∀ a S,
      let b := 2 ^ a * q ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      20 ≤ a → a % 4 = 2 → q ≠ 5 →
      ¬ 3 ∣ 2 ^ a + 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)).card ≤ M1 := by
    by_cases hcond : 7 ≤ q ∧ (q < 600 ∨ q ^ 2 < 1460 * e) ∧
        (q % 3 = 2 → q < 300 ∨ q ^ 2 < 1460 * e) ∧
        (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
          ((1 + 1 / ((q : ℚ) ^ e)) *
            (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
            (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ e)) *
          (if q = 7 then (266338304 : ℚ) / 156687615 else 8388608 / 4206585)
    · obtain ⟨M1, hM1⟩ := h1 q e hq hcond.1 he2 hq400 hcond.2.1 hcond.2.2.1 hcond.2.2.2 hnosq
      refine ⟨M1, fun a S ha20 ha42 hqne5 hnot3 hS4 hSsub hSprime hbal => ?_⟩
      obtain ⟨hodd, h3c, hpf, hfac, hS', hbal'⟩ :=
        single_prime_setup hq hq5 he2 (by omega) hSprime hbal
      have h5c : ¬ 5 ∣ q ^ e := fun hd => by
        have h5q := Nat.Prime.dvd_of_dvd_pow (by norm_num) hd
        exact hqne5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp h5q).symm
      have hnot5a := not_five_dvd_a_of_not_five_dvd_c h5c ha42 hS' hbal'
      have h5seed : 5 ∣ 2 ^ a + 1 := by
        simpa using five_pow_dvd_two_pow_add_one (k := 0) ha42 (one_dvd a)
      have h5S : 5 ∈ S := mem_S_of_dvd_lhs_multi hS' hbal' (by norm_num) (by norm_num) h5c
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h5seed _) _)
      have h3S : 3 ∈ S := child_mem_S_multi hS' hbal' h5S (by norm_num) (by norm_num) h3c (by norm_num)
      have hmodS : ∀ p ∈ S, p % 5 ≠ 4 ∧ (p ≠ 5 → p % 3 ≠ 2) := fun p hp => by
        refine ⟨fun hm => seed_disjoint_child_multi hS' hbal' (by norm_num) (by norm_num) h5c h5seed hp (by omega),
          fun hne5 hm => hne5 (child_inj_multi hS' hbal' hp h5S (by norm_num) (by norm_num) h3c (by omega) (by norm_num))⟩
      exact hM1 a S ha20 ha42 hnot5a h3S h5S hmodS hnot3 hS4 hSsub hSprime hbal
    · refine ⟨0, fun a S ha20 ha42 hqne5 _ _ _ hSprime hbal => False.elim ?_⟩
      have hq7 : 7 ≤ q := by
        by_contra hlt; interval_cases q <;> first | exact hqne5 rfl | norm_num at hq
      obtain ⟨hodd, h3c, hpf, hfac, hS', hbal'⟩ :=
        single_prime_setup hq hq5 he2 (by omega) hSprime hbal
      have h5c : ¬ 5 ∣ q ^ e := fun hd => by
        have h5q := Nat.Prime.dvd_of_dvd_pow (by norm_num) hd
        exact hqne5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp h5q).symm
      have hg := graham_2mod4_not35 hodd h3c h5c ha20 ha42 hS' hbal'
      rw [hpf, Finset.prod_singleton, hfac] at hg
      have h7iff : 7 ∣ q ^ e ↔ q = 7 :=
        ⟨fun hd => ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp (Nat.Prime.dvd_of_dvd_pow (by norm_num) hd)).symm,
         fun heq => by rw [heq]; exact dvd_pow_self 7 (by omega)⟩
      have hW : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
          ((1 + 1 / ((q : ℚ) ^ e)) *
            (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
            (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ e)) *
          (if q = 7 then (266338304 : ℚ) / 156687615 else 8388608 / 4206585) := by
        have hWpos : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
            ((1 + 1 / ((q : ℚ) ^ e)) *
              (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
              (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ e)) := by
          have hq' : (5 : ℚ) ≤ q := by exact_mod_cast hq5
          refine mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) ?_)
            (pow_nonneg (div_nonneg (by positivity) (by nlinarith)) _))
          split_ifs <;> exact div_nonneg (by linarith) (by linarith)
        refine hg.trans (mul_le_mul_of_nonneg_left ?_ hWpos)
        by_cases h7 : q = 7
        · rw [if_pos (h7iff.mpr h7), if_pos h7]; split_ifs <;> norm_num
        · rw [if_neg (mt h7iff.mp h7), if_neg h7]
      have h600 : q < 600 ∨ q ^ 2 < 1460 * e := by
        by_contra hnot
        push Not at hnot
        have hqne7 : q ≠ 7 := by omega
        rw [if_neg hqne7] at hW
        have hle := W_quad_single_le (Q0 := 600) (K := 1460) (by norm_num) hnot.1 he2 (by norm_num) hnot.2
        have h2 := hW.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle (by positivity)) (by norm_num))
        split_ifs at h2 <;> norm_num at h2
      have h300 : q % 3 = 2 → q < 300 ∨ q ^ 2 < 1460 * e := by
        intro hq2'
        by_contra hnot
        push Not at hnot
        have hqne7 : q ≠ 7 := by omega
        have hqne1 : q % 3 ≠ 1 := by omega
        rw [if_neg hqne7, if_neg hqne1] at hW
        have hle := W_quad_single_le (Q0 := 300) (K := 1460) (by norm_num) hnot.1 he2 (by norm_num) hnot.2
        rw [if_neg hqne1, if_neg hqne1] at hle
        have h2 := hW.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle (by positivity)) (by norm_num))
        norm_num at h2
      exact hcond ⟨hq7, h600, h300, hW⟩
  have hM2 : ∃ M2' : ℕ, ∀ a S,
      let b := 2 ^ a * q ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      20 ≤ a → a % 4 = 2 → q = 5 →
      ¬ 3 ∣ 2 ^ a + 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)).card ≤ M2' := by
    by_cases hqeq5 : q = 5
    · subst hqeq5
      obtain ⟨M2', hM2'⟩ := h2 e he2 hnosq
      refine ⟨M2', fun a S ha20 ha42 _ hnot3 hS4 hSsub hSprime hbal => ?_⟩
      obtain ⟨hodd, _, _, hfac, hS', hbal'⟩ :=
        single_prime_setup hq hq5 he2 (by omega) hSprime hbal
      have h5c : 5 ∣ 5 ^ e := dvd_pow_self 5 (by omega)
      have hnot5e := not_five_pow_fac_dvd_a hodd h5c ha42 hS' hbal'
      rw [hfac] at hnot5e
      exact hM2' a S ha20 ha42 hnot5e hnot3 hS4 hSsub hSprime hbal
    · exact ⟨0, fun _ _ _ _ hq5' => absurd hq5' hqeq5⟩
  have hM3 : ∃ M3 : ℕ, ∀ a S,
      let b := 2 ^ a * q ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      20 ≤ a → 4 ∣ a →
      ¬ (q % 24 = 17 ∧ Even e ∧ q ∣ 2 ^ a + 1 ∧ 3 ∈ S ∧
        ∃ p₁ ∈ ({5, 11, 23, 29, 41, 47} : Finset ℕ), p₁ ∈ S) →
      ¬ 3 ∣ 2 ^ a + 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)).card ≤ M3 := by
    by_cases hcond : q ^ 2 < 56 * e ∧
        (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
          ((1 + 1 / ((q : ℚ) ^ e)) *
            (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
            (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ e)) *
          (if q = 7 then (266338304 : ℚ) / 183548349
           else if q = 13 then 13849591808 / 8259675705
           else if q % 24 = 17 ∧ Even e then 85228257280 / 46348196517
           else 17045651456 / 9360965799)
    · obtain ⟨M3, hM3⟩ := h3 q e hq hq5 he2 hcond.1 hcond.2 hnosq
      exact ⟨M3, hM3⟩
    · refine ⟨0, fun a S ha20 h4a hnl _ _ _ hSprime hbal => False.elim ?_⟩
      obtain ⟨hodd, h3c, hpf, hfac, hS', hbal'⟩ :=
        single_prime_setup hq hq5 he2 (by omega) hSprime hbal
      have ha_even : Even a := by obtain ⟨k, rfl⟩ := h4a; exact ⟨2 * k, by ring⟩
      have h7iff : 7 ∣ q ^ e ↔ q = 7 :=
        ⟨fun hd => ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp (Nat.Prime.dvd_of_dvd_pow (by norm_num) hd)).symm,
         fun heq => by rw [heq]; exact dvd_pow_self 7 (by omega)⟩
      have h13iff : 13 ∣ q ^ e ↔ q = 13 :=
        ⟨fun hd => ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp (Nat.Prime.dvd_of_dvd_pow (by norm_num) hd)).symm,
         fun heq => by rw [heq]; exact dvd_pow_self 13 (by omega)⟩
      -- Helper to extract seed prime p0 % 24 = 17, 41 <= p0 when q % 24 != 17 or ¬ q | 2^a+1.
      have hseed_of : (q % 24 ≠ 17 ∨ ¬ q ∣ 2 ^ a + 1) →
          ∃ p₀ ∈ S, p₀ ∣ 2 ^ a + 1 ∧ p₀ % 3 = 2 ∧ 41 ≤ p₀ := fun hdec => by
        obtain ⟨p₀, hp₀pf, hp₀3⟩ := exists_prime_mod3_eq2_of_mod3_eq2 (two_pow_even_mod_three ha_even)
        have hp₀p : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀pf
        have hp₀d : p₀ ∣ 2 ^ a + 1 := Nat.dvd_of_mem_primeFactors hp₀pf
        have hp₀2 : p₀ ≠ 2 := fun h2 => by
          have : 2 ∣ 2 ^ a + 1 := h2 ▸ hp₀d
          have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
          omega
        have hp₀8 : p₀ % 8 = 1 := mod_eight_of_dvd_two_pow_four_dvd hp₀p hp₀2 (by omega) h4a hp₀d
        have hp₀24 : p₀ % 24 = 17 := by omega
        have hp₀nq : p₀ ≠ q := by
          rcases hdec with h24 | hnd
          · omega
          · intro heq; exact hnd (heq ▸ hp₀d)
        have hp₀nc : ¬ p₀ ∣ q ^ e := fun hd =>
          hp₀nq ((Nat.prime_dvd_prime_iff_eq hp₀p hq).mp (hp₀p.dvd_of_dvd_pow hd))
        have hp₀S : p₀ ∈ S := mem_S_of_dvd_lhs_multi hS' hbal' hp₀p hp₀2 hp₀nc
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp₀d _) _)
        have hp₀41 : 41 ≤ p₀ := by
          by_contra hlt
          have hp₀17 : p₀ = 17 := by omega
          have h9 : 3 ^ 2 ∣ p₀ + 1 := by rw [hp₀17]; norm_num
          exact no_sq_dvd_shift_multi hS' hbal' (by norm_num) (by norm_num) h3c hp₀S h9
        exact ⟨p₀, hp₀S, hp₀d, hp₀3, hp₀41⟩
      have hWpos : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
          ((1 + 1 / ((q : ℚ) ^ e)) *
            (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
            (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ e)) := by
        have hq' : (5 : ℚ) ≤ q := by exact_mod_cast hq5
        refine mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) ?_)
          (pow_nonneg (div_nonneg (by positivity) (by nlinarith)) _))
        split_ifs <;> exact div_nonneg (by linarith) (by linarith)
      have hW : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
          ((1 + 1 / ((q : ℚ) ^ e)) *
            (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4) else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
            (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ e)) *
          (if q = 7 then (266338304 : ℚ) / 183548349
           else if q = 13 then 13849591808 / 8259675705
           else if q % 24 = 17 ∧ Even e then 85228257280 / 46348196517
           else 17045651456 / 9360965799) := by
        by_cases hlockq : q % 24 = 17 ∧ Even e
        · have hqne7 : q ≠ 7 := by omega
          have hqne13 : q ≠ 13 := by omega
          have h3ok : (3 ∉ S ∨ (∀ p ∈ S, ¬ 3 ∣ p + 1)) ∨
              (56 / 41 ≤ (40 / 29 : ℚ) ∧ ∃ p₀ ∈ S, p₀ ∣ 2 ^ a + 1 ∧ p₀ % 3 = 2 ∧ 41 ≤ p₀) ∨
              (40 / 29 ≤ (40 / 29 : ℚ) ∧ ∃ p₁ ∈ S, 3 ∣ p₁ + 1 ∧ 59 ≤ p₁) ∨
              (64 / 45 ≤ (40 / 29 : ℚ) ∧ ∃ p₁ ∈ S, 3 ∣ p₁ + 1 ∧ 23 ≤ p₁) := by
            by_cases hqd : q ∣ 2 ^ a + 1
            · by_cases h3S : 3 ∈ S
              · by_cases hex : ∃ p₁ ∈ S, 3 ∣ p₁ + 1
                · obtain ⟨p₁, hp₁S, h3p₁⟩ := hex
                  have hp₁59 : 59 ≤ p₁ := by
                    by_contra hlt
                    have h9 : ¬ 3 ^ 2 ∣ p₁ + 1 :=
                      no_sq_dvd_shift_multi hS' hbal' (by norm_num) (by norm_num) h3c hp₁S
                    have hmem := p1_small_mem (hS' p₁ hp₁S).1 (hS' p₁ hp₁S).2.1 h3p₁ h9 (by omega)
                    exact hnl ⟨hlockq.1, hlockq.2, hqd, h3S, p₁, hmem, hp₁S⟩
                  exact Or.inr (Or.inr (Or.inl ⟨le_refl _, p₁, hp₁S, h3p₁, hp₁59⟩))
                · push Not at hex; exact Or.inl (Or.inr hex)
              · exact Or.inl (Or.inl h3S)
            · exact Or.inr (Or.inl ⟨by norm_num, hseed_of (Or.inr hqd)⟩)
          have hg := graham_0mod4_param (40 / 29) hodd h3c ha20 hS' hbal' (by norm_num) (by norm_num) h3ok
          rw [hpf, Finset.prod_singleton, hfac] at hg
          refine hg.trans (mul_le_mul_of_nonneg_left ?_ hWpos)
          rw [if_neg hqne7, if_neg hqne13, if_pos hlockq,
            if_neg (mt h7iff.mp hqne7), if_neg (mt h13iff.mp hqne13)]
          split_ifs <;> norm_num
        · have h3ok : (3 ∉ S ∨ (∀ p ∈ S, ¬ 3 ∣ p + 1)) ∨
              (56 / 41 ≤ (56 / 41 : ℚ) ∧ ∃ p₀ ∈ S, p₀ ∣ 2 ^ a + 1 ∧ p₀ % 3 = 2 ∧ 41 ≤ p₀) ∨
              (40 / 29 ≤ (56 / 41 : ℚ) ∧ ∃ p₁ ∈ S, 3 ∣ p₁ + 1 ∧ 59 ≤ p₁) ∨
              (64 / 45 ≤ (56 / 41 : ℚ) ∧ ∃ p₁ ∈ S, 3 ∣ p₁ + 1 ∧ 23 ≤ p₁) := by
            by_cases h24 : q % 24 = 17
            · have hodd_e : Odd e := Nat.not_even_iff_odd.mp fun he => hlockq ⟨h24, he⟩
              have h3σ : 3 ∣ ∏ r ∈ (q ^ e).primeFactors, (1 + r ^ (q ^ e).factorization r) := by
                rw [hpf, Finset.prod_singleton, hfac]
                exact three_dvd_one_add_pow_of_odd (by omega) hodd_e
              exact Or.inl (Or.inr fun p hp =>
                core_disjoint_child_multi hS' hbal' (by norm_num) (by norm_num) h3c h3σ hp)
            · exact Or.inr (Or.inl ⟨le_refl _, hseed_of (Or.inl h24)⟩)
          have hg := graham_0mod4_param (56 / 41) hodd h3c ha20 hS' hbal' (by norm_num) (by norm_num) h3ok
          rw [hpf, Finset.prod_singleton, hfac] at hg
          refine hg.trans (mul_le_mul_of_nonneg_left ?_ hWpos)
          by_cases h7 : q = 7
          · rw [if_pos (h7iff.mpr h7), if_pos h7]; split_ifs <;> norm_num
          · by_cases h13 : q = 13
            · rw [if_neg (mt h7iff.mp h7), if_pos (h13iff.mpr h13), if_neg h7, if_pos h13]
              split_ifs <;> norm_num
            · rw [if_neg (mt h7iff.mp h7), if_neg (mt h13iff.mp h13),
                if_neg h7, if_neg h13, if_neg hlockq]
              split_ifs <;> norm_num
      have hq2lt : q ^ 2 < 56 * e := by
        by_contra hnot
        push Not at hnot
        have hq11 : 11 ≤ q := by
          have : 112 ≤ q ^ 2 := by nlinarith
          by_contra hlt; interval_cases q <;> norm_num at this
        by_cases h11 : q = 11
        · subst h11
          have hle := W_quad_single_le (Q0 := 11) (K := 56) (by norm_num) (le_refl 11) he2 (by norm_num) hnot
          have hnot24 : ¬ ((11 : ℕ) % 24 = 17 ∧ Even e) := fun h => by omega
          rw [if_neg (by decide : (11 : ℕ) ≠ 7), if_neg (by decide : (11 : ℕ) ≠ 13),
            if_neg hnot24, if_neg (by decide : (11 : ℕ) % 3 ≠ 1)] at hW
          rw [if_neg (by decide : (11 : ℕ) % 3 ≠ 1)] at hle
          have h2 := hW.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hle (by positivity)) (by norm_num))
          norm_num at h2
        by_cases h13 : q = 13
        · subst h13
          have hle := W_quad_single_le (Q0 := 13) (K := 56) (by norm_num) (le_refl 13) he2 (by norm_num) hnot
          rw [if_neg (by decide : (13 : ℕ) ≠ 7), if_pos (rfl : (13 : ℕ) = 13),
            if_pos (by decide : (13 : ℕ) % 3 = 1)] at hW
          rw [if_pos (by decide : (13 : ℕ) % 3 = 1)] at hle
          have h2 := hW.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hle (by positivity)) (by norm_num))
          norm_num at h2
        have hq17 : 17 ≤ q := by
          by_contra hlt; interval_cases q <;> first | exact h11 rfl | exact h13 rfl | norm_num at hq
        have hqne7 : q ≠ 7 := by omega
        rcases hq_mod3 with hqm1 | hqm2
        · have hq19 : 19 ≤ q := by
            by_contra hlt; interval_cases q <;> omega
          have hnot24 : ¬ (q % 24 = 17 ∧ Even e) := fun h => by omega
          rw [if_neg hqne7, if_neg h13, if_neg hnot24, if_pos hqm1] at hW
          have hle := W_quad_single_le (Q0 := 19) (K := 56) (by norm_num) hq19 he2 (by norm_num) hnot
          rw [if_pos hqm1, if_pos hqm1] at hle
          have h2 := hW.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hle (by positivity)) (by norm_num))
          norm_num at h2
        · have hqne1 : q % 3 ≠ 1 := by omega
          rw [if_neg hqne7, if_neg h13, if_neg hqne1] at hW
          rw [if_neg hqne1] at hWpos
          have hle := W_quad_single_le (Q0 := 17) (K := 56) (by norm_num) hq17 he2 (by norm_num) hnot
          rw [if_neg hqne1, if_neg hqne1] at hle
          have hfac_le : (if q % 24 = 17 ∧ Even e then (85228257280 : ℚ) / 46348196517
              else 17045651456 / 9360965799) ≤ 85228257280 / 46348196517 := by
            split_ifs <;> norm_num
          have h2 := hW.trans ((mul_le_mul_of_nonneg_left hfac_le hWpos).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) (by norm_num)))
          norm_num at h2
      exact hcond ⟨hq2lt, hW⟩
  have hM4 : ∃ M4 : ℕ, ∀ a S,
      let b := 2 ^ a * q ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      20 ≤ a → 4 ∣ a → q % 24 = 17 → Even e → q ∣ 2 ^ a + 1 → 3 ∈ S →
      (∃ p₁ ∈ ({5, 11, 23, 29, 41, 47} : Finset ℕ), p₁ ∈ S) →
      ¬ 3 ∣ 2 ^ a + 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)).card ≤ M4 := by
    by_cases hlock : q % 24 = 17 ∧ Even e
    · obtain ⟨M4, hM4⟩ := h4 q e hq he2 hq400 hlock.1 hlock.2 hnosq
      refine ⟨M4, fun a S ha20 h4a _ _ hqd h3S hex hnot3 hS4 hSsub hSprime hbal => ?_⟩
      have hsmall_or : (∃ p₁ ∈ ({5, 11} : Finset ℕ), p₁ ∈ S) ∨ q ^ 2 < 102 * e := by
        by_contra hnot
        push Not at hnot
        obtain ⟨hno511, hge102⟩ := hnot
        obtain ⟨p₁, hp₁mem, hp₁S⟩ := hex
        have hp₁_props : 3 ∣ p₁ + 1 ∧ 23 ≤ p₁ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp₁mem
          rcases hp₁mem with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hp₁S (hno511 5 (by decide))
          · exact absurd hp₁S (hno511 11 (by decide))
          · exact ⟨by norm_num, by norm_num⟩
          · exact ⟨by norm_num, by norm_num⟩
          · exact ⟨by norm_num, by norm_num⟩
          · exact ⟨by norm_num, by norm_num⟩
        obtain ⟨hodd, h3c, hpf, hfac, hS', hbal'⟩ :=
          single_prime_setup hq hq5 he2 (by omega) hSprime hbal
        have hg := graham_0mod4_param (64 / 45) hodd h3c ha20 hS' hbal' (by norm_num) (by norm_num)
          (Or.inr (Or.inr (Or.inr ⟨le_refl _, p₁, hp₁S, hp₁_props.1, hp₁_props.2⟩)))
        rw [hpf, Finset.prod_singleton, hfac] at hg
        have hq17 : 17 ≤ q := by omega
        have hqne1 : q % 3 ≠ 1 := by omega
        rw [if_neg hqne1] at hg
        have hle := W_quad_single_le (Q0 := 17) (K := 102) (by norm_num) hq17 he2 (by norm_num) hge102
        rw [if_neg hqne1, if_neg hqne1] at hle
        have hWpos : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
            ((1 + 1 / ((q : ℚ) ^ e)) * (3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
              (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ e)) := by
          have hq' : (17 : ℚ) ≤ q := by exact_mod_cast hq17
          exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity)
            (div_nonneg (by linarith) (by linarith)))
            (pow_nonneg (div_nonneg (by positivity) (by nlinarith)) _))
        have hfac_le : (64 / 45 : ℚ) *
            (if 7 ∣ q ^ e then 1 else if 13 ∣ q ^ e then 52 / 45 else 64 / 51) *
            (if 31 ∣ q ^ e then 1 else 256 / 243) *
            (if 127 ∣ q ^ e then 1 else 127 / 126) * (2048 / 2047) ≤
            136365211648 / 71919615285 := by
          split_ifs <;> norm_num
        have h2 := hg.trans ((mul_le_mul_of_nonneg_left hfac_le hWpos).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) (by norm_num)))
        norm_num at h2
      exact hM4 a S ha20 h4a hqd h3S hex hsmall_or hnot3 hS4 hSsub hSprime hbal
    · exact ⟨0, fun _ _ _ _ h24 he => absurd ⟨h24, he⟩ hlock⟩
  obtain ⟨M1, hM1⟩ := hM1
  obtain ⟨M2', hM2'⟩ := hM2
  obtain ⟨M3, hM3⟩ := hM3
  obtain ⟨M4, hM4⟩ := hM4
  refine ⟨max ((2 ^ 20 + 1) * (1 + q ^ e)) (max (max M1 M2') (max M3 M4)), fun a S => ?_⟩
  dsimp only
  intro ha5 ha_even hnot3 hS4 hSsub hSprime hbal
  by_cases ha20 : 20 ≤ a
  · have hmod4 : a % 4 = 0 ∨ a % 4 = 2 := by obtain ⟨m, rfl⟩ := ha_even; omega
    rcases hmod4 with h40 | h42
    · have h4a : 4 ∣ a := Nat.dvd_of_mod_eq_zero h40
      by_cases hlock : q % 24 = 17 ∧ Even e ∧ q ∣ 2 ^ a + 1 ∧ 3 ∈ S ∧
          ∃ p₁ ∈ ({5, 11, 23, 29, 41, 47} : Finset ℕ), p₁ ∈ S
      · exact (hM4 a S ha20 h4a hlock.1 hlock.2.1 hlock.2.2.1 hlock.2.2.2.1 hlock.2.2.2.2
          hnot3 hS4 hSsub hSprime hbal).trans
          ((le_max_right M3 M4).trans ((le_max_right _ _).trans (le_max_right _ _)))
      · exact (hM3 a S ha20 h4a hlock hnot3 hS4 hSsub hSprime hbal).trans
          ((le_max_left M3 M4).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · by_cases hq5' : q = 5
      · exact (hM2' a S ha20 h42 hq5' hnot3 hS4 hSsub hSprime hbal).trans
          ((le_max_right M1 M2').trans ((le_max_left _ _).trans (le_max_right _ _)))
      · exact (hM1 a S ha20 h42 hq5' hnot3 hS4 hSsub hSprime hbal).trans
          ((le_max_left M1 M2').trans ((le_max_left _ _).trans (le_max_right _ _)))
  · have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2.u_eq_mul_of_prime_pow
      (by omega : 1 ≤ a) hq (by omega) (by omega : 1 ≤ e)
    dsimp only at hu
    have hcard : (S.filter (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)).card ≤
        (2 ^ 20 + 1) * (1 + q ^ e) := by
      have h1 := Finset.card_filter_le S (fun p => ∃ r ∈ S, p < r ∧ p ∣ r + 1)
      have h2 := Finset.card_le_card hSsub
      rw [Nat.card_Icc, hu] at h2
      have hpow : 2 ^ a ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmul : (2 ^ a + 1) * (1 + q ^ e) ≤ (2 ^ 20 + 1) * (1 + q ^ e) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    exact hcard.trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H1_R1_H2_R1
