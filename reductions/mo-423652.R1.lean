import OMAStatements.S_mo_423652

-- Reduction mo-423652.R1 of mo-423652
-- Credit: @JeremyDevs

/-!
Zhi-Wei Sun's Two Conjectures for Primes `p ≡ 1 (mod 8)`:
Reciprocal Wilson Product Theorem, Involution Equivalence, and Small-Prime Verification

Credit: @JeremyDevs

This reduction proves unconditional algebraic, quadratic-reciprocity, and Wilson-product identities
for `OMA.S_mo_423652.P` over every prime `p ≡ 1 (mod 8)`, verifies both conjectures completely for
all primes `p < 73` with `p ≡ 1 (mod 8)` (`p = 17` and `p = 41`), and cuts each conjecture from a
pair of congruences (`±b`) down to a single congruence (`+b`) for `p ≥ 73`:

1. **Wilson product over punctured `ZMod p` and half-system reflection
   (`prod_erase_zero_eq_neg_one`, `prod_sub_erase_eq_neg_one`, `prod_quad_erase_zero`,
   `prod_erase_zero_eq_mul_Icc`, `prod_Icc_half_pow_four`)**:
   for distinct nonzero roots `a, b ∈ ZMod p`, removing `{0, a, b}` from `ZMod p` yields
   `-(a * b * (a - b) ^ 2) * ∏_{x ≠ 0} (if (x - a)(x - b) = 0 then 1 else (x - a)(x - b)) = 1`;
   partitioning `(ZMod p) \ {0}` into `{1, ..., (p-1)/2}` and `{-1, ..., -(p-1)/2}` also gives
   `(∏_{j=1}^{(p-1)/2} j) ^ 4 = 1` whenever `p ≡ 1 (mod 8)`.
2. **Reciprocal Wilson product theorem and involutive RHS equivalence for all `p ≡ 1 (mod 8)`
   (`mul_P_six_one_modEq_one`, `mul_P_four_two_modEq_one`, `P_six_iff_neg_six`,
   `P_four_iff_neg_four`)**:
   using `IsSquare (2 : ZMod p)` to split `x^2 ± 6xj + j^2` and `x^2 ± 4xj + 2j^2` over `ZMod p`,
   we prove `P p 6 1 * P p (-6) 1 ≡ 1 [ZMOD p]` and `P p 4 2 * P p (-4) 2 ≡ 1 [ZMOD p]`, while
   `(±2^((p-1)/4))^2 ≡ 2^((p-1)/2) ≡ 1 [ZMOD p]`, so the `+b` congruence is equivalent to the
   `-b` congruence in both conjectures.
3. **Mod-16 sign law on `p = x^2 + 2y^2` (`even_y_and_sign_mod_sixteen`) and complete verification
   for `p = 17` and `p = 41` (`sun_seventeen`, `sun_forty_one`)**, leaving for `73 ≤ p`:
   - `H1`: `P p 6 1 ≡ -2 ^ ((p - 1) / 4) [ZMOD p]` for primes `p ≡ 1 (mod 8)` with `73 ≤ p`.
   - `H2`: `P p 4 2 ≡ (-1)^((x+3)/4) * 2 ^ ((p - 1) / 4) [ZMOD p]` for primes `p ≡ 1 (mod 8)`
     with `73 ≤ p` and `p = x^2 + 2y^2`, `x ≡ 1 (mod 4)`.
-/

namespace OMA.R_mo_423652_R1

open OMA.S_mo_423652
open scoped Classical

private lemma prime_mod_eight_cases {p : ℕ} (hp : p.Prime) (hm8 : p % 8 = 1) :
    p = 17 ∨ p = 41 ∨ 73 ≤ p := by
  by_cases h73 : 73 ≤ p
  · exact Or.inr (Or.inr h73)
  · have hk : p / 8 < 9 := by omega
    have hp_eq : p = 8 * (p / 8) + 1 := by omega
    rcases (by omega : p / 8 = 0 ∨ p / 8 = 1 ∨ p / 8 = 2 ∨ p / 8 = 3 ∨ p / 8 = 4 ∨
        p / 8 = 5 ∨ p / 8 = 6 ∨ p / 8 = 7 ∨ p / 8 = 8) with
      h | h | h | h | h | h | h | h | h <;> rw [h] at hp_eq
    · exfalso; rw [hp_eq] at hp; exact Nat.not_prime_one hp
    · exfalso; rw [hp_eq] at hp; exact absurd hp (by decide)
    · exact Or.inl hp_eq
    · exfalso; rw [hp_eq] at hp; exact absurd hp (by decide)
    · exfalso; rw [hp_eq] at hp; exact absurd hp (by decide)
    · exact Or.inr (Or.inl hp_eq)
    · exfalso; rw [hp_eq] at hp; exact absurd hp (by decide)
    · exfalso; rw [hp_eq] at hp; exact absurd hp (by decide)
    · exfalso; rw [hp_eq] at hp; exact absurd hp (by decide)

private lemma ge_seventeen_of_prime_mod_eight {p : ℕ} (hp : p.Prime) (hm8 : p % 8 = 1) :
    17 ≤ p := by
  rcases prime_mod_eight_cases hp hm8 with rfl | rfl | h73 <;> omega

private lemma cast_P_eq (p : ℕ) (b c : ℤ) :
    (P p b c : ZMod p) =
      ∏ i ∈ Finset.Icc 1 ((p - 1) / 2), ∏ j ∈ Finset.Icc 1 ((p - 1) / 2),
        if ((i : ZMod p) ^ 2 + (b : ZMod p) * (i : ZMod p) * (j : ZMod p) +
              (c : ZMod p) * (j : ZMod p) ^ 2) = 0
        then 1
        else (i : ZMod p) ^ 2 + (b : ZMod p) * (i : ZMod p) * (j : ZMod p) +
              (c : ZMod p) * (j : ZMod p) ^ 2 := by
  unfold P
  simp only [Int.cast_prod]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  let q : ℤ := (i : ℤ) ^ 2 + b * (i : ℤ) * (j : ℤ) + c * (j : ℤ) ^ 2
  have hq : (q : ZMod p) =
      (i : ZMod p) ^ 2 + (b : ZMod p) * (i : ZMod p) * (j : ZMod p) +
        (c : ZMod p) * (j : ZMod p) ^ 2 := by
    simp only [q, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  by_cases hdvd : (p : ℤ) ∣ q
  · have hz : (q : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd q p).mpr hdvd
    change (↑(if (p : ℤ) ∣ q then (1 : ℤ) else q) : ZMod p) = _
    rw [if_pos hdvd, Int.cast_one, ← hq, if_pos hz]
  · have hz : (q : ZMod p) ≠ 0 := fun h0 => hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd q p).mp h0)
    change (↑(if (p : ℤ) ∣ q then (1 : ℤ) else q) : ZMod p) = _
    rw [if_neg hdvd, ← hq, if_neg hz]

private lemma prod_erase_zero_eq_neg_one {p : ℕ} [Fact p.Prime] :
    (∏ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, x) = -1 := by
  have hunits : (∏ u : (ZMod p)ˣ, (u : ZMod p)) = -1 := by
    simp_rw [← Units.coeHom_apply, ← map_prod (Units.coeHom (ZMod p)),
      FiniteField.prod_univ_units_id_eq_neg_one, Units.coeHom_apply, Units.val_neg, Units.val_one]
  rw [← hunits]
  symm
  refine Finset.prod_bij (fun (u : (ZMod p)ˣ) _ => (u : ZMod p)) ?_ ?_ ?_ ?_
  · intro u _
    exact Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩
  · intro u₁ _ u₂ _ h
    exact Units.ext h
  · intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    exact ⟨Units.mk0 x hx0, Finset.mem_univ _, Units.val_mk0 hx0⟩
  · intro _ _
    rfl

private lemma prod_sub_erase_eq_neg_one {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    (∏ x ∈ (Finset.univ : Finset (ZMod p)).erase a, (x - a)) = -1 := by
  rw [← @prod_erase_zero_eq_neg_one p _]
  refine Finset.prod_bij (fun x _ => x - a) ?_ ?_ ?_ ?_
  · intro x hx
    have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
    exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hxa, Finset.mem_univ _⟩
  · intro x₁ _ x₂ _ h
    exact sub_left_inj.mp h
  · intro y hy
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
    refine ⟨y + a, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, add_sub_cancel_right y a⟩
    intro hya
    apply hy0
    calc
      y = (y + a) - a := (add_sub_cancel_right y a).symm
      _ = a - a := by rw [hya]
      _ = 0 := sub_self a
  · intro _ _
    rfl

private lemma prod_sub_erase_three {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (-a) * (b - a) * (∏ x ∈ (((Finset.univ : Finset (ZMod p)).erase 0).erase a).erase b, (x - a)) =
      -1 := by
  have hset : (((Finset.univ : Finset (ZMod p)).erase 0).erase a).erase b =
      (((Finset.univ : Finset (ZMod p)).erase a).erase 0).erase b := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  rw [hset]
  have hb_mem : b ∈ ((Finset.univ : Finset (ZMod p)).erase a).erase 0 :=
    Finset.mem_erase.mpr ⟨hb, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩⟩
  have h0_mem : (0 : ZMod p) ∈ (Finset.univ : Finset (ZMod p)).erase a :=
    Finset.mem_erase.mpr ⟨ha.symm, Finset.mem_univ _⟩
  have h1 := Finset.mul_prod_erase (((Finset.univ : Finset (ZMod p)).erase a).erase 0)
    (fun x => x - a) hb_mem
  have h2 := Finset.mul_prod_erase ((Finset.univ : Finset (ZMod p)).erase a)
    (fun x => x - a) h0_mem
  rw [zero_sub] at h2
  rw [mul_assoc, h1, h2]
  exact prod_sub_erase_eq_neg_one a

private lemma prod_quad_erase_zero {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    -(a * b * (a - b) ^ 2) *
      (∏ x ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        if (x - a) * (x - b) = 0 then 1 else (x - a) * (x - b)) = 1 := by
  let S0 : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).erase 0
  let S1 : Finset (ZMod p) := S0.erase a
  let S2 : Finset (ZMod p) := S1.erase b
  let g : ZMod p → ZMod p := fun x => if (x - a) * (x - b) = 0 then 1 else (x - a) * (x - b)
  have ha_mem : a ∈ S0 := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩
  have hb_mem : b ∈ S1 := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩⟩
  have hga : g a = 1 := by simp [g]
  have hgb : g b = 1 := by simp [g]
  have h_peel1 := Finset.mul_prod_erase S0 g ha_mem
  rw [hga, one_mul] at h_peel1
  have h_peel2 := Finset.mul_prod_erase S1 g hb_mem
  rw [hgb, one_mul] at h_peel2
  have h_on_S2 : (∏ x ∈ S2, g x) = ∏ x ∈ S2, (x - a) * (x - b) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hnz : (x - a) * (x - b) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hxa) (sub_ne_zero.mpr hxb)
    exact if_neg hnz
  change -(a * b * (a - b) ^ 2) * (∏ x ∈ S0, g x) = 1
  rw [← h_peel1, ← h_peel2, h_on_S2, Finset.prod_mul_distrib]
  have hS2_swap : S2 = (((Finset.univ : Finset (ZMod p)).erase 0).erase b).erase a := by
    ext x
    simp only [S2, S1, S0, Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  have hpa := prod_sub_erase_three ha hb hab
  have hpb := prod_sub_erase_three hb ha hab.symm
  rw [← hS2_swap] at hpb
  calc
    -(a * b * (a - b) ^ 2) * ((∏ x ∈ S2, (x - a)) * (∏ x ∈ S2, (x - b)))
        = ((-a) * (b - a) * (∏ x ∈ S2, (x - a))) * ((-b) * (a - b) * (∏ x ∈ S2, (x - b))) := by
          ring
    _ = (-1) * (-1) := by rw [hpa, hpb]
    _ = 1 := by ring

private lemma prod_erase_zero_eq_mul_Icc {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (F : ZMod p → ZMod p) :
    (∏ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, F x) =
      ∏ i ∈ Finset.Icc 1 ((p - 1) / 2), (F (i : ZMod p) * F (-(i : ZMod p))) := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp2
  let m : ℕ := (p - 1) / 2
  have hp_eq : p = 2 * m + 1 := by omega
  have h_to_Icc : (∏ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, F x) =
      ∏ k ∈ Finset.Icc 1 (2 * m), F (k : ZMod p) := by
    refine Finset.prod_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      have hv_pos : 0 < x.val := Nat.pos_of_ne_zero fun hv => hx0 (by
        rw [← ZMod.natCast_zmod_val x, hv, Nat.cast_zero])
      have hv_lt : x.val < p := x.val_lt
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro x₁ _ x₂ _ hval
      exact ZMod.val_injective p hval
    · intro k hk
      have hk_bounds := Finset.mem_Icc.mp hk
      have hk_lt : k < p := by omega
      have hk_val : ((k : ZMod p)).val = k := ZMod.val_cast_of_lt hk_lt
      have hk_ne : (k : ZMod p) ≠ 0 := by
        intro h0
        rw [h0, ZMod.val_zero] at hk_val
        omega
      exact ⟨(k : ZMod p), Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ _⟩, hk_val⟩
    · intro x _
      rw [ZMod.natCast_zmod_val]
  have h_union : Finset.Icc 1 (2 * m) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have h_disj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m)) := by
    refine Finset.disjoint_left.mpr fun k h1 h2 => ?_
    simp only [Finset.mem_Icc] at h1 h2
    omega
  have h_upper : (∏ k ∈ Finset.Icc (m + 1) (2 * m), F (k : ZMod p)) =
      ∏ i ∈ Finset.Icc 1 m, F (-(i : ZMod p)) := by
    symm
    refine Finset.prod_bij (fun i _ => p - i) ?_ ?_ ?_ ?_
    · intro i hi
      have hi_b := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := Finset.mem_Icc.mp hi₁
      have h2 := Finset.mem_Icc.mp hi₂
      omega
    · intro k hk
      have hk_b := Finset.mem_Icc.mp hk
      refine ⟨p - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      have hi_le : i ≤ p := by
        have := Finset.mem_Icc.mp hi
        omega
      have hcast : ((p - i : ℕ) : ZMod p) = -(i : ZMod p) := by
        rw [Nat.cast_sub hi_le, ZMod.natCast_self, zero_sub]
      rw [hcast]
  change (∏ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, F x) =
    ∏ i ∈ Finset.Icc 1 m, (F (i : ZMod p) * F (-(i : ZMod p)))
  rw [h_to_Icc, h_union, Finset.prod_union h_disj, h_upper, ← Finset.prod_mul_distrib]

private lemma prod_Icc_half_pow_four {p : ℕ} [Fact p.Prime] (hm8 : p % 8 = 1) :
    (∏ j ∈ Finset.Icc 1 ((p - 1) / 2), (j : ZMod p)) ^ 4 = 1 := by
  have hp_prime : p.Prime := Fact.out
  have hp17 : 17 ≤ p := ge_seventeen_of_prime_mod_eight hp_prime hm8
  have hp2 : p ≠ 2 := by omega
  let m : ℕ := (p - 1) / 2
  let q : ℕ := (p - 1) / 4
  have hm_eq : m = 2 * q := by omega
  have hw := @prod_erase_zero_eq_neg_one p _
  rw [prod_erase_zero_eq_mul_Icc hp2 (fun x => x)] at hw
  have hprod_neg : (∏ i ∈ Finset.Icc 1 m, ((i : ZMod p) * (-(i : ZMod p)))) =
      (-1 : ZMod p) ^ m * (∏ i ∈ Finset.Icc 1 m, (i : ZMod p)) ^ 2 := by
    have hterm : ∀ i ∈ Finset.Icc 1 m,
        (i : ZMod p) * (-(i : ZMod p)) = (-1 : ZMod p) * ((i : ZMod p) ^ 2) := by
      intro i _
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
      Nat.card_Icc, ← Finset.prod_pow]
    have hcard : m + 1 - 1 = m := by omega
    rw [hcard]
  change (∏ i ∈ Finset.Icc 1 m, ((i : ZMod p) * (-(i : ZMod p)))) = -1 at hw
  rw [hprod_neg] at hw
  have hneg_m : (-1 : ZMod p) ^ m = 1 := by
    rw [hm_eq, pow_mul]
    norm_num
  rw [hneg_m, one_mul] at hw
  calc
    (∏ j ∈ Finset.Icc 1 m, (j : ZMod p)) ^ 4
        = ((∏ j ∈ Finset.Icc 1 m, (j : ZMod p)) ^ 2) ^ 2 := by ring
    _ = (-1 : ZMod p) ^ 2 := by rw [hw]
    _ = 1 := by ring

private lemma reciprocal_P_eq_one_of_roots {p : ℕ} [Fact p.Prime] (hm8 : p % 8 = 1)
    (b c : ℤ) (r₁ r₂ : ZMod p)
    (hsum : r₁ + r₂ = -(b : ZMod p)) (hmul : r₁ * r₂ = (c : ZMod p))
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hdiff : r₁ ≠ r₂)
    (hpow_c : (c : ZMod p) ^ ((p - 1) / 2) = 1) :
    (P p b c : ZMod p) * (P p (-b) c : ZMod p) = 1 := by
  have hp_prime : p.Prime := Fact.out
  have hp17 : 17 ≤ p := ge_seventeen_of_prime_mod_eight hp_prime hm8
  have hp2 : p ≠ 2 := by omega
  let m : ℕ := (p - 1) / 2
  let q : ℕ := (p - 1) / 4
  have hm_eq : m = 2 * q := by omega
  have h2m : 2 * m = p - 1 := by omega
  have hcard_Icc : (Finset.Icc 1 m).card = m := by
    rw [Nat.card_Icc]
    omega
  have hquad_fac : ∀ x y : ZMod p,
      x ^ 2 + (b : ZMod p) * x * y + (c : ZMod p) * y ^ 2 = (x - r₁ * y) * (x - r₂ * y) := by
    intro x y
    have hb_eq : (b : ZMod p) = -(r₁ + r₂) := by
      calc
        (b : ZMod p) = -(-(b : ZMod p)) := (neg_neg _).symm
        _ = -(r₁ + r₂) := by rw [hsum]
    rw [hb_eq, ← hmul]
    ring
  have hP_pos : (P p b c : ZMod p) =
      ∏ j ∈ Finset.Icc 1 m, ∏ i ∈ Finset.Icc 1 m,
        if ((i : ZMod p) ^ 2 + (b : ZMod p) * (i : ZMod p) * (j : ZMod p) +
              (c : ZMod p) * (j : ZMod p) ^ 2) = 0
        then 1
        else (i : ZMod p) ^ 2 + (b : ZMod p) * (i : ZMod p) * (j : ZMod p) +
              (c : ZMod p) * (j : ZMod p) ^ 2 := by
    rw [cast_P_eq, Finset.prod_comm]
  have hP_neg : (P p (-b) c : ZMod p) =
      ∏ j ∈ Finset.Icc 1 m, ∏ i ∈ Finset.Icc 1 m,
        if ((-(i : ZMod p)) ^ 2 + (b : ZMod p) * (-(i : ZMod p)) * (j : ZMod p) +
              (c : ZMod p) * (j : ZMod p) ^ 2) = 0
        then 1
        else (-(i : ZMod p)) ^ 2 + (b : ZMod p) * (-(i : ZMod p)) * (j : ZMod p) +
              (c : ZMod p) * (j : ZMod p) ^ 2 := by
    rw [cast_P_eq, Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
    have hsign : (i : ZMod p) ^ 2 + ((-b : ℤ) : ZMod p) * (i : ZMod p) * (j : ZMod p) +
          (c : ZMod p) * (j : ZMod p) ^ 2 =
        (-(i : ZMod p)) ^ 2 + (b : ZMod p) * (-(i : ZMod p)) * (j : ZMod p) +
          (c : ZMod p) * (j : ZMod p) ^ 2 := by
      rw [Int.cast_neg]
      ring
    rw [hsign]
  have hrow : ∀ j ∈ Finset.Icc 1 m,
      (-((c : ZMod p) * (r₁ - r₂) ^ 2 * (j : ZMod p) ^ 4)) *
        ((∏ i ∈ Finset.Icc 1 m,
            if ((i : ZMod p) ^ 2 + (b : ZMod p) * (i : ZMod p) * (j : ZMod p) +
                  (c : ZMod p) * (j : ZMod p) ^ 2) = 0
            then 1
            else (i : ZMod p) ^ 2 + (b : ZMod p) * (i : ZMod p) * (j : ZMod p) +
                  (c : ZMod p) * (j : ZMod p) ^ 2) *
         (∏ i ∈ Finset.Icc 1 m,
            if ((-(i : ZMod p)) ^ 2 + (b : ZMod p) * (-(i : ZMod p)) * (j : ZMod p) +
                  (c : ZMod p) * (j : ZMod p) ^ 2) = 0
            then 1
            else (-(i : ZMod p)) ^ 2 + (b : ZMod p) * (-(i : ZMod p)) * (j : ZMod p) +
                  (c : ZMod p) * (j : ZMod p) ^ 2)) = 1 := by
    intro j hj
    have hj_b := Finset.mem_Icc.mp hj
    have hj_lt : j < p := by omega
    have hj_ne : (j : ZMod p) ≠ 0 := by
      intro h0
      have hv : ((j : ZMod p)).val = j := ZMod.val_cast_of_lt hj_lt
      rw [h0, ZMod.val_zero] at hv
      omega
    let F : ZMod p → ZMod p := fun x =>
      if (x - r₁ * (j : ZMod p)) * (x - r₂ * (j : ZMod p)) = 0 then 1
      else (x - r₁ * (j : ZMod p)) * (x - r₂ * (j : ZMod p))
    have hprod_F :
        (∏ i ∈ Finset.Icc 1 m,
            if ((i : ZMod p) ^ 2 + (b : ZMod p) * (i : ZMod p) * (j : ZMod p) +
                  (c : ZMod p) * (j : ZMod p) ^ 2) = 0
            then 1
            else (i : ZMod p) ^ 2 + (b : ZMod p) * (i : ZMod p) * (j : ZMod p) +
                  (c : ZMod p) * (j : ZMod p) ^ 2) *
        (∏ i ∈ Finset.Icc 1 m,
            if ((-(i : ZMod p)) ^ 2 + (b : ZMod p) * (-(i : ZMod p)) * (j : ZMod p) +
                  (c : ZMod p) * (j : ZMod p) ^ 2) = 0
            then 1
            else (-(i : ZMod p)) ^ 2 + (b : ZMod p) * (-(i : ZMod p)) * (j : ZMod p) +
                  (c : ZMod p) * (j : ZMod p) ^ 2) =
        ∏ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, F x := by
      simp_rw [hquad_fac]
      change (∏ i ∈ Finset.Icc 1 m, F (i : ZMod p)) * (∏ i ∈ Finset.Icc 1 m, F (-(i : ZMod p))) = _
      rw [← Finset.prod_mul_distrib, ← prod_erase_zero_eq_mul_Icc hp2 F]
    rw [hprod_F]
    have ha_ne : r₁ * (j : ZMod p) ≠ 0 := mul_ne_zero hr₁ hj_ne
    have hb_ne : r₂ * (j : ZMod p) ≠ 0 := mul_ne_zero hr₂ hj_ne
    have hab_ne : r₁ * (j : ZMod p) ≠ r₂ * (j : ZMod p) := by
      intro heq
      exact hdiff (mul_right_cancel₀ hj_ne heq)
    have hq := prod_quad_erase_zero ha_ne hb_ne hab_ne
    have hpre : -((r₁ * (j : ZMod p)) * (r₂ * (j : ZMod p)) *
          (r₁ * (j : ZMod p) - r₂ * (j : ZMod p)) ^ 2) =
        -((c : ZMod p) * (r₁ - r₂) ^ 2 * (j : ZMod p) ^ 4) := by
      calc
        -((r₁ * (j : ZMod p)) * (r₂ * (j : ZMod p)) *
            (r₁ * (j : ZMod p) - r₂ * (j : ZMod p)) ^ 2)
            = -((r₁ * r₂) * (r₁ - r₂) ^ 2 * (j : ZMod p) ^ 4) := by ring
        _ = -((c : ZMod p) * (r₁ - r₂) ^ 2 * (j : ZMod p) ^ 4) := by rw [hmul]
    rw [← hpre]
    exact hq
  have hprod_rows :
      (∏ j ∈ Finset.Icc 1 m, (-((c : ZMod p) * (r₁ - r₂) ^ 2 * (j : ZMod p) ^ 4))) *
        ((P p b c : ZMod p) * (P p (-b) c : ZMod p)) = 1 := by
    rw [hP_pos, hP_neg, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one hrow
  have hpref_eq_one :
      (∏ j ∈ Finset.Icc 1 m, (-((c : ZMod p) * (r₁ - r₂) ^ 2 * (j : ZMod p) ^ 4))) = 1 := by
    have hrewrite : ∀ j ∈ Finset.Icc 1 m,
        (-((c : ZMod p) * (r₁ - r₂) ^ 2 * (j : ZMod p) ^ 4)) =
          ((-1 : ZMod p) * (c : ZMod p) * (r₁ - r₂) ^ 2) * (j : ZMod p) ^ 4 := by
      intro j _
      ring
    rw [Finset.prod_congr rfl hrewrite, Finset.prod_mul_distrib, Finset.prod_const, hcard_Icc,
      Finset.prod_pow, prod_Icc_half_pow_four hm8, mul_one, mul_pow, mul_pow]
    have hneg_m : (-1 : ZMod p) ^ m = 1 := by
      rw [hm_eq, pow_mul]
      norm_num
    have hdiff_pow : ((r₁ - r₂) ^ 2) ^ m = 1 := by
      rw [← pow_mul, h2m]
      exact ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr hdiff)
    rw [hneg_m, one_mul, hpow_c, one_mul, hdiff_pow]
  rw [hpref_eq_one, one_mul] at hprod_rows
  exact hprod_rows

private lemma exists_sq_two_and_pow_quarter {p : ℕ} [Fact p.Prime] (hm8 : p % 8 = 1) :
    (∃ s : ZMod p, s ^ 2 = 2 ∧ s ≠ 0) ∧ ((2 : ZMod p) ^ ((p - 1) / 4)) ^ 2 = 1 := by
  have hp_prime : p.Prime := Fact.out
  have hp17 : 17 ≤ p := ge_seventeen_of_prime_mod_eight hp_prime hm8
  have hp2 : p ≠ 2 := by omega
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  obtain ⟨s, hs_mul⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl hm8)
  have hs_sq : s ^ 2 = 2 := by
    rw [sq, ← hs_mul]
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0] at hs_sq
    norm_num at hs_sq
    exact h2_ne hs_sq.symm
  refine ⟨⟨s, hs_sq, hs_ne⟩, ?_⟩
  have h4q : 4 * ((p - 1) / 4) = p - 1 := by omega
  calc
    ((2 : ZMod p) ^ ((p - 1) / 4)) ^ 2
        = (s ^ 2) ^ (((p - 1) / 4) * 2) := by rw [← hs_sq, pow_mul]
    _ = s ^ (4 * ((p - 1) / 4)) := by
      rw [← pow_mul]
      congr 1
      omega
    _ = s ^ (p - 1) := by rw [h4q]
    _ = 1 := ZMod.pow_card_sub_one_eq_one hs_ne

private lemma mul_P_six_one_eq_one {p : ℕ} [Fact p.Prime] (hm8 : p % 8 = 1) :
    (P p 6 1 : ZMod p) * (P p (-6) 1 : ZMod p) = 1 := by
  have hp : p.Prime := Fact.out
  have hp17 : 17 ≤ p := ge_seventeen_of_prime_mod_eight hp hm8
  have h4_ne : (4 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp h0
    have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    omega
  obtain ⟨⟨s, hs_sq, hs_ne⟩, _⟩ := exists_sq_two_and_pow_quarter hm8
  let r₁ : ZMod p := -3 + 2 * s
  let r₂ : ZMod p := -3 - 2 * s
  have hsum : r₁ + r₂ = -((6 : ℤ) : ZMod p) := by
    dsimp [r₁, r₂]
    rw [Int.cast_ofNat]
    ring
  have hmul : r₁ * r₂ = ((1 : ℤ) : ZMod p) := by
    dsimp [r₁, r₂]
    calc
      (-3 + 2 * s) * (-3 - 2 * s) = 9 - 4 * s ^ 2 := by ring
      _ = 9 - 4 * 2 := by rw [hs_sq]
      _ = ((1 : ℤ) : ZMod p) := by norm_num
  have hr₁ : r₁ ≠ 0 := fun h0 => by
    rw [h0, zero_mul, Int.cast_one] at hmul
    exact one_ne_zero hmul.symm
  have hr₂ : r₂ ≠ 0 := fun h0 => by
    rw [h0, mul_zero, Int.cast_one] at hmul
    exact one_ne_zero hmul.symm
  have hdiff : r₁ ≠ r₂ := by
    intro heq
    have hsub : r₁ - r₂ = 0 := sub_eq_zero.mpr heq
    have h4s : r₁ - r₂ = 4 * s := by
      dsimp [r₁, r₂]
      ring
    rw [h4s] at hsub
    exact mul_ne_zero h4_ne hs_ne hsub
  have hpow1 : (((1 : ℤ) : ZMod p)) ^ ((p - 1) / 2) = 1 := by simp
  exact reciprocal_P_eq_one_of_roots hm8 6 1 r₁ r₂ hsum hmul hr₁ hr₂ hdiff hpow1

private lemma mul_P_six_one_modEq_one {p : ℕ} (hp : p.Prime) (hm8 : p % 8 = 1) :
    P p 6 1 * P p (-6) 1 ≡ 1 [ZMOD p] := by
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_one]
  exact @mul_P_six_one_eq_one p ⟨hp⟩ hm8

private lemma mul_P_four_two_eq_one {p : ℕ} [Fact p.Prime] (hm8 : p % 8 = 1) :
    (P p 4 2 : ZMod p) * (P p (-4) 2 : ZMod p) = 1 := by
  have hp : p.Prime := Fact.out
  have hp17 : 17 ≤ p := ge_seventeen_of_prime_mod_eight hp hm8
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  obtain ⟨⟨s, hs_sq, hs_ne⟩, hpow2_q⟩ := exists_sq_two_and_pow_quarter hm8
  let r₁ : ZMod p := -2 + s
  let r₂ : ZMod p := -2 - s
  have hsum : r₁ + r₂ = -((4 : ℤ) : ZMod p) := by
    dsimp [r₁, r₂]
    rw [Int.cast_ofNat]
    ring
  have hmul : r₁ * r₂ = ((2 : ℤ) : ZMod p) := by
    dsimp [r₁, r₂]
    calc
      (-2 + s) * (-2 - s) = 4 - s ^ 2 := by ring
      _ = 4 - 2 := by rw [hs_sq]
      _ = ((2 : ℤ) : ZMod p) := by norm_num
  have hr₁ : r₁ ≠ 0 := fun h0 => by
    rw [h0, zero_mul, Int.cast_ofNat] at hmul
    exact h2_ne hmul.symm
  have hr₂ : r₂ ≠ 0 := fun h0 => by
    rw [h0, mul_zero, Int.cast_ofNat] at hmul
    exact h2_ne hmul.symm
  have hdiff : r₁ ≠ r₂ := by
    intro heq
    have hsub : r₁ - r₂ = 0 := sub_eq_zero.mpr heq
    have h2s : r₁ - r₂ = 2 * s := by
      dsimp [r₁, r₂]
      ring
    rw [h2s] at hsub
    exact mul_ne_zero h2_ne hs_ne hsub
  have hpow2 : (((2 : ℤ) : ZMod p)) ^ ((p - 1) / 2) = 1 := by
    have hm_eq : (p - 1) / 2 = ((p - 1) / 4) * 2 := by omega
    rw [Int.cast_ofNat, hm_eq, pow_mul]
    exact hpow2_q
  exact reciprocal_P_eq_one_of_roots hm8 4 2 r₁ r₂ hsum hmul hr₁ hr₂ hdiff hpow2

private lemma mul_P_four_two_modEq_one {p : ℕ} (hp : p.Prime) (hm8 : p % 8 = 1) :
    P p 4 2 * P p (-4) 2 ≡ 1 [ZMOD p] := by
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_one]
  exact @mul_P_four_two_eq_one p ⟨hp⟩ hm8

private lemma P_six_iff_neg_six {p : ℕ} (hp : p.Prime) (hm8 : p % 8 = 1) :
    P p 6 1 ≡ -2 ^ ((p - 1) / 4) [ZMOD p] ↔ P p (-6) 1 ≡ -2 ^ ((p - 1) / 4) [ZMOD p] := by
  simp only [← ZMod.intCast_eq_intCast_iff]
  have hprod : (P p 6 1 : ZMod p) * (P p (-6) 1 : ZMod p) = 1 := by
    have hm := mul_P_six_one_modEq_one hp hm8
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_one] at hm
    exact hm
  obtain ⟨_, hpow2_q⟩ := @exists_sq_two_and_pow_quarter p ⟨hp⟩ hm8
  let R : ZMod p := ((-2 ^ ((p - 1) / 4) : ℤ) : ZMod p)
  have hR_sq : R * R = 1 := by
    dsimp [R]
    rw [Int.cast_neg, Int.cast_pow, Int.cast_ofNat]
    calc
      (-(2 : ZMod p) ^ ((p - 1) / 4)) * (-(2 : ZMod p) ^ ((p - 1) / 4))
          = ((2 : ZMod p) ^ ((p - 1) / 4)) ^ 2 := by ring
      _ = 1 := hpow2_q
  change (P p 6 1 : ZMod p) = R ↔ (P p (-6) 1 : ZMod p) = R
  constructor
  · intro h1
    calc
      (P p (-6) 1 : ZMod p) = 1 * (P p (-6) 1 : ZMod p) := (one_mul _).symm
      _ = (R * R) * (P p (-6) 1 : ZMod p) := by rw [hR_sq]
      _ = R * ((P p 6 1 : ZMod p) * (P p (-6) 1 : ZMod p)) := by rw [← h1, mul_assoc]
      _ = R * 1 := by rw [hprod]
      _ = R := mul_one R
  · intro h2
    calc
      (P p 6 1 : ZMod p) = (P p 6 1 : ZMod p) * 1 := (mul_one _).symm
      _ = (P p 6 1 : ZMod p) * (R * R) := by rw [hR_sq]
      _ = ((P p 6 1 : ZMod p) * (P p (-6) 1 : ZMod p)) * R := by rw [← h2, mul_assoc]
      _ = 1 * R := by rw [hprod]
      _ = R := one_mul R

private lemma P_four_iff_neg_four {p : ℕ} (hp : p.Prime) (hm8 : p % 8 = 1)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    P p 4 2 ≡ ε * 2 ^ ((p - 1) / 4) [ZMOD p] ↔
      P p (-4) 2 ≡ ε * 2 ^ ((p - 1) / 4) [ZMOD p] := by
  simp only [← ZMod.intCast_eq_intCast_iff]
  have hprod : (P p 4 2 : ZMod p) * (P p (-4) 2 : ZMod p) = 1 := by
    have hm := mul_P_four_two_modEq_one hp hm8
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_one] at hm
    exact hm
  obtain ⟨_, hpow2_q⟩ := @exists_sq_two_and_pow_quarter p ⟨hp⟩ hm8
  let R : ZMod p := ((ε * 2 ^ ((p - 1) / 4) : ℤ) : ZMod p)
  have hε_sq : (ε : ZMod p) ^ 2 = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  have hR_sq : R * R = 1 := by
    dsimp [R]
    rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    calc
      ((ε : ZMod p) * (2 : ZMod p) ^ ((p - 1) / 4)) *
          ((ε : ZMod p) * (2 : ZMod p) ^ ((p - 1) / 4))
          = (ε : ZMod p) ^ 2 * ((2 : ZMod p) ^ ((p - 1) / 4)) ^ 2 := by ring
      _ = 1 * 1 := by rw [hε_sq, hpow2_q]
      _ = 1 := one_mul 1
  change (P p 4 2 : ZMod p) = R ↔ (P p (-4) 2 : ZMod p) = R
  constructor
  · intro h1
    calc
      (P p (-4) 2 : ZMod p) = 1 * (P p (-4) 2 : ZMod p) := (one_mul _).symm
      _ = (R * R) * (P p (-4) 2 : ZMod p) := by rw [hR_sq]
      _ = R * ((P p 4 2 : ZMod p) * (P p (-4) 2 : ZMod p)) := by rw [← h1, mul_assoc]
      _ = R * 1 := by rw [hprod]
      _ = R := mul_one R
  · intro h2
    calc
      (P p 4 2 : ZMod p) = (P p 4 2 : ZMod p) * 1 := (mul_one _).symm
      _ = (P p 4 2 : ZMod p) * (R * R) := by rw [hR_sq]
      _ = ((P p 4 2 : ZMod p) * (P p (-4) 2 : ZMod p)) * R := by rw [← h2, mul_assoc]
      _ = 1 * R := by rw [hprod]
      _ = R := one_mul R

private lemma even_y_and_sign_mod_sixteen {p : ℕ} {x y : ℤ} (hm8 : p % 8 = 1)
    (hrep : (p : ℤ) = x ^ 2 + 2 * y ^ 2) (hx4 : x % 4 = 1) :
    y % 2 = 0 ∧ (((x + 3) % 8 = 0) ↔ (p % 16 = 9 ↔ y % 4 = 0)) := by
  let qx : ℤ := x / 8
  let rx : ℤ := x % 8
  have hx_eq : x = 8 * qx + rx := by omega
  have hrx_cases : rx = 1 ∨ rx = 5 := by omega
  let qy : ℤ := y / 4
  let ry : ℤ := y % 4
  have hy_eq : y = 4 * qy + ry := by omega
  have hry_cases : ry = 0 ∨ ry = 1 ∨ ry = 2 ∨ ry = 3 := by omega
  have hp16_cases : p % 16 = 1 ∨ p % 16 = 9 := by omega
  have hmod16 : (p : ℤ) % 16 = (rx ^ 2 + 2 * ry ^ 2) % 16 := by
    have hexp : x ^ 2 + 2 * y ^ 2 =
        16 * (4 * qx ^ 2 + qx * rx + 2 * qy ^ 2 + qy * ry) + (rx ^ 2 + 2 * ry ^ 2) := by
      rw [hx_eq, hy_eq]
      ring
    rw [hrep, hexp]
    omega
  rcases hrx_cases with hrx | hrx <;> rcases hry_cases with hry | hry | hry | hry <;>
    rcases hp16_cases with hp16 | hp16 <;> rw [hrx, hry] at hmod16 <;> omega

private lemma sun_seventeen :
    (P 17 6 1 ≡ -2 ^ ((17 - 1) / 4) [ZMOD 17] ∧ P 17 (-6) 1 ≡ -2 ^ ((17 - 1) / 4) [ZMOD 17]) ∧
    ∀ x y : ℤ, (17 : ℤ) = x ^ 2 + 2 * y ^ 2 → x % 4 = 1 →
      P 17 4 2 ≡ (if (x + 3) % 8 = 0 then 1 else -1) * 2 ^ ((17 - 1) / 4) [ZMOD 17] ∧
      P 17 (-4) 2 ≡ (if (x + 3) % 8 = 0 then 1 else -1) * 2 ^ ((17 - 1) / 4) [ZMOD 17] := by
  have hp17 : Nat.Prime 17 := by decide
  have hm17 : 17 % 8 = 1 := by decide
  have h6_pos : P 17 6 1 ≡ -2 ^ ((17 - 1) / 4) [ZMOD 17] := by
    change Int.ModEq ((17 : ℕ) : ℤ) _ _
    rw [← ZMod.intCast_eq_intCast_iff, cast_P_eq]
    decide
  have h6_neg : P 17 (-6) 1 ≡ -2 ^ ((17 - 1) / 4) [ZMOD 17] :=
    (P_six_iff_neg_six hp17 hm17).mp h6_pos
  have h4_pos : P 17 4 2 ≡ (1 : ℤ) * 2 ^ ((17 - 1) / 4) [ZMOD 17] := by
    change Int.ModEq ((17 : ℕ) : ℤ) _ _
    rw [← ZMod.intCast_eq_intCast_iff, cast_P_eq]
    decide
  have h4_neg : P 17 (-4) 2 ≡ (1 : ℤ) * 2 ^ ((17 - 1) / 4) [ZMOD 17] :=
    (P_four_iff_neg_four hp17 hm17 (Or.inl rfl)).mp h4_pos
  refine ⟨⟨h6_pos, h6_neg⟩, fun x y hrep hx4 => ?_⟩
  have hx_lo : -4 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg (x + 5)]
  have hx_hi : x ≤ 4 := by nlinarith [sq_nonneg y, sq_nonneg (x - 5)]
  have hy_lo : -3 ≤ y := by nlinarith [sq_nonneg x, sq_nonneg (y + 4)]
  have hy_hi : y ≤ 3 := by nlinarith [sq_nonneg x, sq_nonneg (y - 4)]
  have hx_eq : x = -3 := by
    rcases (by omega : x = -3 ∨ x = 1) with rfl | rfl
    · rfl
    · exfalso
      rcases (by omega : y = -3 ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hrep
  subst hx_eq
  have hcond : ((-3 : ℤ) + 3) % 8 = 0 := by decide
  rw [if_pos hcond]
  exact ⟨h4_pos, h4_neg⟩

private lemma sun_forty_one :
    (P 41 6 1 ≡ -2 ^ ((41 - 1) / 4) [ZMOD 41] ∧ P 41 (-6) 1 ≡ -2 ^ ((41 - 1) / 4) [ZMOD 41]) ∧
    ∀ x y : ℤ, (41 : ℤ) = x ^ 2 + 2 * y ^ 2 → x % 4 = 1 →
      P 41 4 2 ≡ (if (x + 3) % 8 = 0 then 1 else -1) * 2 ^ ((41 - 1) / 4) [ZMOD 41] ∧
      P 41 (-4) 2 ≡ (if (x + 3) % 8 = 0 then 1 else -1) * 2 ^ ((41 - 1) / 4) [ZMOD 41] := by
  have hp41 : Nat.Prime 41 := by decide
  have hm41 : 41 % 8 = 1 := by decide
  have h6_pos : P 41 6 1 ≡ -2 ^ ((41 - 1) / 4) [ZMOD 41] := by
    change Int.ModEq ((41 : ℕ) : ℤ) _ _
    rw [← ZMod.intCast_eq_intCast_iff, cast_P_eq]
    decide
  have h6_neg : P 41 (-6) 1 ≡ -2 ^ ((41 - 1) / 4) [ZMOD 41] :=
    (P_six_iff_neg_six hp41 hm41).mp h6_pos
  have h4_pos : P 41 4 2 ≡ (1 : ℤ) * 2 ^ ((41 - 1) / 4) [ZMOD 41] := by
    change Int.ModEq ((41 : ℕ) : ℤ) _ _
    rw [← ZMod.intCast_eq_intCast_iff, cast_P_eq]
    decide
  have h4_neg : P 41 (-4) 2 ≡ (1 : ℤ) * 2 ^ ((41 - 1) / 4) [ZMOD 41] :=
    (P_four_iff_neg_four hp41 hm41 (Or.inl rfl)).mp h4_pos
  refine ⟨⟨h6_pos, h6_neg⟩, fun x y hrep hx4 => ?_⟩
  have hx_lo : -6 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg (x + 7)]
  have hx_hi : x ≤ 6 := by nlinarith [sq_nonneg y, sq_nonneg (x - 7)]
  have hy_lo : -4 ≤ y := by nlinarith [sq_nonneg x, sq_nonneg (y + 5)]
  have hy_hi : y ≤ 4 := by nlinarith [sq_nonneg x, sq_nonneg (y - 5)]
  have hx_eq : x = -3 := by
    rcases (by omega : x = -3 ∨ x = 1 ∨ x = 5) with rfl | rfl | rfl
    · rfl
    · exfalso
      rcases (by omega : y = -4 ∨ y = -3 ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨
          y = 4) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hrep
    · exfalso
      rcases (by omega : y = -4 ∨ y = -3 ∨ y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨
          y = 4) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hrep
  subst hx_eq
  have hcond : ((-3 : ℤ) + 3) % 8 = 0 := by decide
  rw [if_pos hcond]
  exact ⟨h4_pos, h4_neg⟩

/-- Zhi-Wei Sun's first congruence (`b = +6, c = 1`) for primes `p ≡ 1 (mod 8)` with `73 ≤ p`
(from which the `b = -6` congruence follows automatically by `P_six_iff_neg_six`). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 8 = 1 → 73 ≤ p →
    P p 6 1 ≡ -2 ^ ((p - 1) / 4) [ZMOD p]

/-- Zhi-Wei Sun's second congruence (`b = +4, c = 2`) for primes `p ≡ 1 (mod 8)` with `73 ≤ p`
(from which the `b = -4` congruence follows automatically by `P_four_iff_neg_four`). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 8 = 1 → 73 ≤ p →
    ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 2 * y ^ 2 → x % 4 = 1 →
      P p 4 2 ≡ (if (x + 3) % 8 = 0 then 1 else -1) * 2 ^ ((p - 1) / 4) [ZMOD p]

theorem main : H1 → H2 → type_of% @OMA.S_mo_423652.main := by
  intro h1 h2 p hp hm8
  rcases prime_mod_eight_cases hp hm8 with rfl | rfl | h73
  · exact sun_seventeen
  · exact sun_forty_one
  · refine ⟨?_, ?_⟩
    · have h6 := h1 p hp hm8 h73
      exact ⟨h6, (P_six_iff_neg_six hp hm8).mp h6⟩
    · intro x y hrep hx4
      have h4 := h2 p hp hm8 h73 x y hrep hx4
      have hε : (if (x + 3) % 8 = 0 then (1 : ℤ) else -1) = 1 ∨
          (if (x + 3) % 8 = 0 then (1 : ℤ) else -1) = -1 := by
        split_ifs with hc
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact ⟨h4, (P_four_iff_neg_four hp hm8 hε).mp h4⟩

end OMA.R_mo_423652_R1
