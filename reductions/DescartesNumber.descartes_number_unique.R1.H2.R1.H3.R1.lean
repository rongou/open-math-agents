import OMAReductions.R_DescartesNumber_descartes_number_unique_R1_H2_R1

-- Reduction DescartesNumber.descartes_number_unique.R1.H2.R1.H3.R1 of step DescartesNumber.descartes_number_unique.R1.H2.R1.H3
-- Credit: @jrobert1430-cyber

/-!
# Sharpened prime-support, abundancy, and non-cube-free magnitude bounds for DescartesNumber.R1.H2.R1.H3

For any Descartes factorization `(m, w)` (`w` odd composite, `w % 4 = 1`, `m` odd square,
`m.Coprime w`, `σ(m) * (w + 1) = 2 * m * w`) with `¬ 3 ∣ m`, `9 ≤ w`, `5 ≤ m.primeFactors.card`,
`σ(m) < 2 * m`, and `(2 * m - σ(m)) * w = σ(m)`:

1. **Deficient-perfect factorization:** `(2 * m - σ(m)) * ((w + 1) / 2) = m`, so in particular
   `w = 9` forces `5 * σ(m) = 9 * m` and `5 ∣ m`. Hence `¬ 5 ∣ m` unconditionally eliminates
   `w = 9` and forces `21 ≤ w`.
2. **Branch `H1` (`5 ∣ m ∧ w = 9`):**
   - Exact abundancy `5 * σ(m) = 9 * m` and exact 3-adic valuation `9 ∣ σ(m) ∧ ¬ 27 ∣ σ(m)`.
   - Eliminates `m.primeFactors.card = 5`: if `card = 5` and some prime `r ∈ m.primeFactors`
     satisfies `29 ≤ r`, then the Euler product is at most `(29/28)(5/4)(7/6)(11/10)(13/12) =
     145145/80640 < 9/5`, contradiction. Thus every prime factor of `m` is `≤ 23`. Writing
     `e = m.factorization 5` (even, `e ≥ 2`), any prime `q ∣ σ(5^e)` divides `9 * m` and satisfies
     `q ∈ {3, 7, 11, 13, 17, 19, 23}` with `5 ^ (e + 1) ≡ 1 (mod q)`. Since `e + 1` is odd, `5`
     must be a quadratic residue mod `q`, eliminating `{3, 7, 13, 17, 23}`; `q = 11` forces
     `5 ∣ e + 1` and `71 ∣ σ(5^e) ∣ 9 * m` (`71 ∣ m`), while `q = 19` forces `3 ∣ e + 1` and
     `31 ∣ σ(5^e) ∣ 9 * m` (`31 ∣ m`), both contradicting `p ≤ 23`.
   - Hence `6 ≤ m.primeFactors.card` and `2613444058225 ≤ m` (`(5·7·11·13·17·19)^2`).
3. **Branch `H2` (`5 ∣ m ∧ 21 ≤ w`):**
   - If `¬ 7 ∣ m`, six primes `{5, 11, 13, 17, 19, 23}` give Euler product `< 21 / 11`.
   - If `7 ∣ m`, coprimality with `5` and `7` rules out `w ∈ {21, 25, 45, 49}`, leaving `w = 33`
     (which forces `¬ 11 ∣ m`, six-prime product `< 33 / 17`) or `57 ≤ w` (six-prime product
     `< 57 / 29`).
   - Hence `7 ≤ m.primeFactors.card` and `1382511906801025 ≤ m` (`(5·7·11·13·17·19·23)^2`).
4. **Branch `H3` (`¬ 5 ∣ m ∧ 7 ∣ m`):**
   - `w ≠ 9` (`¬ 5 ∣ m`) and `w ≠ 21` (`7 ∣ m`, `m.Coprime w`) force `25 ≤ w` and `σ(m)/m ≥ 25/13`.
   - Twelve primes `≥ 7` give Euler product `< 25 / 13`, forcing `13 ≤ m.primeFactors.card` and
     `1180059166946008616862681632688223081 ≤ m` (`(∏_{7 ≤ p ≤ 53} p)^2 > 1.18 × 10^36`).
5. **Branch `H4` (`¬ 5 ∣ m ∧ ¬ 7 ∣ m`):**
   - `w ≠ 9` forces `21 ≤ w` and `σ(m)/m ≥ 21/11` with all prime factors of `m` at least `11`.
   - Twenty-one primes `≥ 11` give Euler product `< 21 / 11`, forcing `22 ≤ m.primeFactors.card`
     and `1229589132304525669442634494541096300383165977239310682759489720192399089 ≤ m`
     (`(∏_{11 ≤ p ≤ 101} p)^2 > 1.229 × 10^72`).
-/

namespace OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H3_R1

open ArithmeticFunction Finset DescartesNumber

private theorem sigma_prime_pow_ratio_lt {p e : ℕ} (hp : p.Prime) :
    (sigma 1 (p ^ e) : ℚ) / ((p ^ e : ℕ) : ℚ) < (p : ℚ) / ((p : ℚ) - 1) := by
  rw [sigma_one_apply_prime_pow hp]
  have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hpe : (0 : ℚ) < (p : ℚ) ^ e := by positivity
  have hgeom : (∑ i ∈ range (e + 1), (p : ℚ) ^ i) * ((p : ℚ) - 1) = (p : ℚ) ^ (e + 1) - 1 :=
    geom_sum_mul (p : ℚ) (e + 1)
  have hcast : ((∑ i ∈ range (e + 1), p ^ i : ℕ) : ℚ) = ∑ i ∈ range (e + 1), (p : ℚ) ^ i := by
    push_cast; rfl
  rw [hcast, Nat.cast_pow, div_lt_div_iff₀ hpe hpm1, hgeom, pow_succ]
  linarith

private theorem sigma_eq_prod_primeFactors {m : ℕ} (hm0 : m ≠ 0) :
    sigma 1 m = ∏ p ∈ m.primeFactors, sigma 1 (p ^ m.factorization p) := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hm0]
  exact isMultiplicative_sigma.map_prod (fun p => p ^ m.factorization p) m.primeFactors
    (fun p hp q hq hpq =>
      Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq))

private theorem sigma_ratio_lt_euler_prod {m : ℕ} (hm : 1 < m) :
    (sigma 1 m : ℚ) / (m : ℚ) < ∏ p ∈ m.primeFactors, (p : ℚ) / ((p : ℚ) - 1) := by
  have hm0 : m ≠ 0 := by omega
  have hfact : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
    Nat.prod_primeFactors_pow_factorization hm0
  have hprod_m : (m : ℚ) = ∏ p ∈ m.primeFactors, ((p ^ m.factorization p : ℕ) : ℚ) := by
    conv_lhs => rw [hfact]
    rw [Nat.cast_prod]
  have hprod_sig : (sigma 1 m : ℚ) =
      ∏ p ∈ m.primeFactors, (sigma 1 (p ^ m.factorization p) : ℚ) := by
    rw [sigma_eq_prod_primeFactors hm0, Nat.cast_prod]
  rw [hprod_sig, hprod_m, ← Finset.prod_div_distrib]
  have hne : m.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpm, hm0⟩⟩
  refine Finset.prod_lt_prod_of_nonempty ?_ ?_ hne
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpos : (0 : ℚ) < ((p ^ m.factorization p : ℕ) : ℚ) := by
      exact_mod_cast pow_pos hpp.pos _
    have hsp : (0 : ℚ) < (sigma 1 (p ^ m.factorization p) : ℚ) := by
      have : 0 < sigma 1 (p ^ m.factorization p) := by
        rw [sigma_one_apply_prime_pow hpp]
        exact Finset.sum_pos (fun i _ => pow_pos hpp.pos i) ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
      exact_mod_cast this
    exact div_pos hsp hpos
  · intro p hp
    exact sigma_prime_pow_ratio_lt (Nat.prime_of_mem_primeFactors hp)

private theorem ratio_antitone {p q : ℕ} (hp : 2 ≤ p) (hle : p ≤ q) :
    (q : ℚ) / ((q : ℚ) - 1) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
  have hpq : (p : ℚ) ≤ (q : ℚ) := by exact_mod_cast hle
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  have hq1 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
  rw [div_le_div_iff₀ hq1 hp1]
  linarith

private theorem ratio_ge_one {p : ℕ} (hp : 2 ≤ p) : (1 : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  rw [le_div_iff₀ (by linarith)]
  linarith

private theorem two_mul_div_succ_mono {a b : ℕ} (hab : a ≤ b) :
    (2 * (a : ℚ)) / ((a : ℚ) + 1) ≤ (2 * (b : ℚ)) / ((b : ℚ) + 1) := by
  have habq : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private theorem list_ratio_prod_ge_one :
    ∀ (qs : List ℕ), (∀ q ∈ qs, 2 ≤ q) →
      (1 : ℚ) ≤ (qs.map (fun q : ℕ => (q : ℚ) / ((q : ℚ) - 1))).prod
  | [], _ => by simp
  | q :: rest, hq => by
    simp only [List.map_cons, List.prod_cons]
    have h1 : (1 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := ratio_ge_one (hq q (by simp))
    have h2 : (1 : ℚ) ≤ (rest.map (fun x : ℕ => (x : ℚ) / ((x : ℚ) - 1))).prod :=
      list_ratio_prod_ge_one rest (fun x hx => hq x (by simp [hx]))
    nlinarith only [h1, h2]

private theorem list_ratio_prod_eq_div :
    ∀ (qs : List ℕ), (∀ q ∈ qs, 2 ≤ q) →
      (qs.map (fun q : ℕ => (q : ℚ) / ((q : ℚ) - 1))).prod =
        (qs.prod : ℚ) / (((qs.map (fun q : ℕ => q - 1)).prod : ℕ) : ℚ)
  | [], _ => by simp
  | q :: rest, hq => by
    have hq1 : 1 ≤ q := by have := hq q (by simp); omega
    have hcast : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
      rw [Nat.cast_sub hq1, Nat.cast_one]
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [list_ratio_prod_eq_div rest (fun x hx => hq x (by simp [hx])), ← hcast,
      div_mul_div_comm]

private theorem list_sub_one_prod_pos :
    ∀ (qs : List ℕ), (∀ q ∈ qs, 2 ≤ q) → 0 < (qs.map (fun q => q - 1)).prod
  | [], _ => by simp
  | q :: rest, hq => by
    simp only [List.map_cons, List.prod_cons]
    have h1 : 0 < q - 1 := by have := hq q (by simp); omega
    have h2 : 0 < (rest.map (fun x => x - 1)).prod :=
      list_sub_one_prod_pos rest (fun x hx => hq x (by simp [hx]))
    exact Nat.mul_pos h1 h2

private theorem prod_ratio_le_of_zip :
    ∀ (qs : List ℕ) (s : Finset ℕ) (P : ℕ → Prop),
      s.card ≤ qs.length →
      (∀ p ∈ s, P p) →
      (∀ q ∈ qs, 2 ≤ q) →
      (∀ q, qs.head? = some q → ∀ p, P p → q ≤ p) →
      (∀ ab ∈ qs.zip qs.tail, ∀ p, P p → ab.1 < p → ab.2 ≤ p) →
      (∏ p ∈ s, (p : ℚ) / ((p : ℚ) - 1)) ≤
        (qs.map (fun q : ℕ => (q : ℚ) / ((q : ℚ) - 1))).prod
  | [], s, _, hcard, _, _, _, _ => by
    simp only [List.length_nil] at hcard
    have hs0 : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hs0
    simp
  | q :: rest, s, P, hcard, hs, hq2, hmin, hzip => by
    rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [Finset.prod_empty]
      exact list_ratio_prod_ge_one (q :: rest) hq2
    · set x := s.min' hne
      have hx_mem : x ∈ s := min'_mem s hne
      have hqx : q ≤ x := hmin q rfl x (hs x hx_mem)
      have hq_ge2 : 2 ≤ q := hq2 q (by simp)
      have hsplit : s = insert x (s.erase x) := (insert_erase hx_mem).symm
      rw [hsplit, Finset.prod_insert (notMem_erase x s)]
      simp only [List.map_cons, List.prod_cons]
      have h1 : (x : ℚ) / ((x : ℚ) - 1) ≤ (q : ℚ) / ((q : ℚ) - 1) :=
        ratio_antitone hq_ge2 hqx
      have hq_nn : (0 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
        have := ratio_ge_one hq_ge2; linarith
      have ht_card : (s.erase x).card ≤ rest.length := by
        have := card_erase_of_mem hx_mem
        simp only [List.length_cons] at hcard
        omega
      have ht_nn : (0 : ℚ) ≤ ∏ p ∈ s.erase x, (p : ℚ) / ((p : ℚ) - 1) := by
        apply Finset.prod_nonneg
        intro p hp
        have hpx : q ≤ p := hmin q rfl p (hs p (mem_of_mem_erase hp))
        have := ratio_ge_one (by omega : 2 ≤ p)
        linarith
      cases rest with
      | nil =>
        simp only [List.length_nil] at ht_card
        have ht0 : s.erase x = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [ht0, Finset.prod_empty, List.map_nil, List.prod_nil, mul_one, mul_one]
        exact h1
      | cons q' rest' =>
        have hstep : ∀ p, P p → q < p → q' ≤ p :=
          hzip (q, q') (by simp)
        have hzip' : ∀ ab ∈ (q' :: rest').zip rest', ∀ p, (P p ∧ q' ≤ p) → ab.1 < p → ab.2 ≤ p := by
          intro ab hab p hp hlt
          exact hzip ab (by simp [hab]) p hp.1 hlt
        have ht_P : ∀ p ∈ s.erase x, P p ∧ q' ≤ p := by
          intro p hp
          have hps : P p := hs p (mem_of_mem_erase hp)
          have hne_x : p ≠ x := ne_of_mem_erase hp
          have hle_x : x ≤ p := min'_le s p (mem_of_mem_erase hp)
          exact ⟨hps, hstep p hps (by omega)⟩
        have h2 := prod_ratio_le_of_zip (q' :: rest') (s.erase x) (fun p => P p ∧ q' ≤ p)
          ht_card ht_P (fun r hr => hq2 r (by simp [hr]))
          (fun r hr _ hp => by cases hr; exact hp.2) hzip'
        exact mul_le_mul h1 h2 ht_nn hq_nn

private theorem prod_list_le_prod_finset :
    ∀ (qs : List ℕ) (s : Finset ℕ) (P : ℕ → Prop),
      qs.length ≤ s.card →
      (∀ p ∈ s, P p) →
      (∀ p, P p → 1 ≤ p) →
      (match qs with
        | [] => True
        | q :: _ => ∀ p, P p → q ≤ p) →
      (∀ ab ∈ qs.zip qs.tail, ∀ p, P p → ab.1 < p → ab.2 ≤ p) →
      qs.prod ≤ ∏ p ∈ s, p
  | [], s, P, _, hs, hpos, _, _ => by
    simp only [List.prod_nil]
    exact Finset.one_le_prod' (fun p hp => hpos p (hs p hp))
  | q :: rest, s, P, hcard, hs, hpos, hmin, hzip => by
    have hne : s.Nonempty := Finset.card_pos.mp (by simp at hcard; omega)
    set x := s.min' hne
    have hx_mem : x ∈ s := min'_mem s hne
    have hqx : q ≤ x := hmin x (hs x hx_mem)
    have hsplit : s = insert x (s.erase x) := (insert_erase hx_mem).symm
    rw [hsplit, Finset.prod_insert (notMem_erase x s), List.prod_cons]
    have ht_card : rest.length ≤ (s.erase x).card := by
      have := card_erase_of_mem hx_mem
      simp only [List.length_cons] at hcard
      omega
    cases rest with
    | nil =>
      simp only [List.prod_nil, mul_one]
      have h1 : 1 ≤ ∏ p ∈ s.erase x, p :=
        Finset.one_le_prod' (fun p hp => hpos p (hs p (mem_of_mem_erase hp)))
      exact le_trans (by omega : q ≤ x * 1) (Nat.mul_le_mul_left x h1)
    | cons q' rest' =>
      have hstep : ∀ p, P p → q < p → q' ≤ p :=
        hzip (q, q') (by simp)
      have hzip' : ∀ ab ∈ (q' :: rest').zip rest', ∀ p, (P p ∧ q' ≤ p) → ab.1 < p → ab.2 ≤ p := by
        intro ab hab p hp hlt
        exact hzip ab (by simp [hab]) p hp.1 hlt
      have ht_P : ∀ p ∈ s.erase x, P p ∧ q' ≤ p := by
        intro p hp
        have hps : P p := hs p (mem_of_mem_erase hp)
        have hne_x : p ≠ x := ne_of_mem_erase hp
        have hle_x : x ≤ p := min'_le s p (mem_of_mem_erase hp)
        exact ⟨hps, hstep p hps (by omega)⟩
      have h2 := prod_list_le_prod_finset (q' :: rest') (s.erase x) (fun p => P p ∧ q' ≤ p)
        ht_card ht_P (fun p hp => hpos p hp.1) (fun _ hp => hp.2) hzip'
      exact Nat.mul_le_mul hqx h2

private theorem sq_prod_primeFactors_le_of_isSquare {m : ℕ} (hm0 : m ≠ 0) (hsq : IsSquare m) :
    (∏ p ∈ m.primeFactors, p) ^ 2 ≤ m := by
  obtain ⟨r, rfl⟩ := hsq
  have hr0 : r ≠ 0 := fun h => hm0 (by simp [h])
  have heven : ∀ p ∈ (r * r).primeFactors, 2 ≤ (r * r).factorization p := by
    intro p hp
    have hpos : 0 < (r * r).factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp))
    have hfac : (r * r).factorization p = r.factorization p + r.factorization p := by
      rw [Nat.factorization_mul hr0 hr0, Finsupp.add_apply]
    omega
  calc (∏ p ∈ (r * r).primeFactors, p) ^ 2
      = ∏ p ∈ (r * r).primeFactors, p ^ 2 := by rw [Finset.prod_pow]
    _ ≤ ∏ p ∈ (r * r).primeFactors, p ^ (r * r).factorization p := by
        refine Finset.prod_le_prod' (fun p hp => ?_)
        have hpp := Nat.prime_of_mem_primeFactors hp
        exact Nat.pow_le_pow_right hpp.pos (heven p hp)
    _ = r * r := (Nat.prod_primeFactors_pow_factorization hm0).symm

private theorem prod_ratio_le_frac_of_list {qs : List ℕ} {s : Finset ℕ} {P : ℕ → Prop}
    {num den : ℕ} (hden : 0 < den)
    (hcard : s.card ≤ qs.length)
    (hs : ∀ p ∈ s, P p)
    (hq2 : ∀ q ∈ qs, 2 ≤ q)
    (hmin : match qs with | [] => True | q :: _ => ∀ p, P p → q ≤ p)
    (hzip : ∀ ab ∈ qs.zip qs.tail, ∀ p, P p → ab.1 < p → ab.2 ≤ p)
    (hineq : den * qs.prod ≤ num * (qs.map (fun q : ℕ => q - 1)).prod) :
    (∏ p ∈ s, (p : ℚ) / ((p : ℚ) - 1)) ≤ (num : ℚ) / (den : ℚ) := by
  have hmin' : ∀ q, qs.head? = some q → ∀ p, P p → q ≤ p := by
    cases qs with
    | nil => intro _ h; cases h
    | cons q rest => intro q' hq'; cases hq'; exact hmin
  have hle := prod_ratio_le_of_zip qs s P hcard hs hq2 hmin' hzip
  rw [list_ratio_prod_eq_div qs hq2] at hle
  refine le_trans hle ?_
  have hQpos : (0 : ℚ) < (((qs.map (fun q : ℕ => q - 1)).prod : ℕ) : ℚ) := by
    exact_mod_cast list_sub_one_prod_pos qs hq2
  have hdenpos : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
  rw [div_le_div_iff₀ hQpos hdenpos]
  have hcast :
      (den : ℚ) * (qs.prod : ℚ) ≤
        (num : ℚ) * (((qs.map (fun q : ℕ => q - 1)).prod : ℕ) : ℚ) := by
    exact_mod_cast hineq
  linarith only [hcast]

private theorem zip_prime_step {qs : List ℕ}
    (h : ∀ ab ∈ qs.zip qs.tail, ∀ k ∈ Finset.Ioo ab.1 ab.2, ¬ k.Prime) :
    ∀ ab ∈ qs.zip qs.tail, ∀ p, p.Prime → ab.1 < p → ab.2 ≤ p := by
  intro ab hab p hp hlt
  by_contra hge
  exact h ab hab p (Finset.mem_Ioo.mpr ⟨hlt, by omega⟩) hp

private theorem zip_prime_skip_step {qs : List ℕ} {skip : ℕ}
    (h : ∀ ab ∈ qs.zip qs.tail, ∀ k ∈ Finset.Ioo ab.1 ab.2, k ≠ skip → ¬ k.Prime) :
    ∀ ab ∈ qs.zip qs.tail, ∀ p, (p.Prime ∧ p ≠ skip) → ab.1 < p → ab.2 ≤ p := by
  intro ab hab p hp hlt
  by_contra hge
  exact h ab hab p (Finset.mem_Ioo.mpr ⟨hlt, by omega⟩) hp.2 hp.1

private theorem w_ge_21_of_ne_nine {w : ℕ} (hcomp : w.Composite) (hmod : w % 4 = 1)
    (hw9 : 9 ≤ w) (hne9 : w ≠ 9) : 21 ≤ w := by
  rcases hcomp with ⟨_, hw_np⟩
  by_contra hlt
  have hw20 : w ≤ 20 := by omega
  interval_cases w <;> (try omega) <;> exact hw_np (by decide)

private theorem w_ge_25_of_not_dvd_seven {w : ℕ} (hcomp : w.Composite) (hmod : w % 4 = 1)
    (hw21 : 21 ≤ w) (h7 : ¬ 7 ∣ w) : 25 ≤ w := by
  rcases hcomp with ⟨_, hw_np⟩
  rw [Nat.dvd_iff_mod_eq_zero] at h7
  by_contra hlt
  have hw24 : w ≤ 24 := by omega
  interval_cases w <;> omega

private theorem w_eq_33_or_ge_57_of_not_dvd_5_7 {w : ℕ} (hcomp : w.Composite) (hmod : w % 4 = 1)
    (hw21 : 21 ≤ w) (h5 : ¬ 5 ∣ w) (h7 : ¬ 7 ∣ w) : w = 33 ∨ 57 ≤ w := by
  rcases hcomp with ⟨_, hw_np⟩
  rw [Nat.dvd_iff_mod_eq_zero] at h5 h7
  by_cases h57 : 57 ≤ w
  · exact Or.inr h57
  · left
    by_contra hne
    have hw56 : w ≤ 56 := by omega
    interval_cases w <;> (try omega) <;> exact hw_np (by decide)

private theorem sub_one_dvd_pow_sub_one (a n : ℕ) : a - 1 ∣ a ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · have h1 : 1 ≤ a := by omega
      have h2 : 1 ≤ a ^ k := Nat.one_le_pow k a h1
      have h3 : 1 ≤ a * a ^ k := Nat.mul_pos h1 h2
      have hsplit : a ^ (k + 1) - 1 = a * (a ^ k - 1) + (a - 1) := by
        rw [pow_succ']
        zify [h1, h2, h3]
        ring
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_right ih a) (dvd_refl _)

private theorem pow_five_mod_eleven_eq_one {n : ℕ} (h : 5 ^ n % 11 = 1) : 5 ∣ n := by
  have hdiv : n = 5 * (n / 5) + n % 5 := (Nat.div_add_mod n 5).symm
  have hred : 5 ^ n % 11 = 5 ^ (n % 5) % 11 := by
    conv_lhs => rw [hdiv, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod, show 5 ^ 5 % 11 = 1 by decide, one_pow,
      show 1 % 11 = 1 by decide, one_mul, Nat.mod_mod]
  rw [hred] at h
  have hlt : n % 5 < 5 := Nat.mod_lt n (by decide)
  have hr0 : n % 5 = 0 := by
    interval_cases hmod : n % 5
    · rfl
    all_goals norm_num at h
  exact Nat.dvd_of_mod_eq_zero hr0

private theorem pow_five_mod_nineteen_eq_one {n : ℕ} (h : 5 ^ n % 19 = 1) : 3 ∣ n := by
  have hdiv : n = 9 * (n / 9) + n % 9 := (Nat.div_add_mod n 9).symm
  have hred : 5 ^ n % 19 = 5 ^ (n % 9) % 19 := by
    conv_lhs => rw [hdiv, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod, show 5 ^ 9 % 19 = 1 by decide, one_pow,
      show 1 % 19 = 1 by decide, one_mul, Nat.mod_mod]
  rw [hred] at h
  have hlt : n % 9 < 9 := Nat.mod_lt n (by decide)
  have hr0 : n % 9 = 0 := by
    interval_cases hmod : n % 9
    · rfl
    all_goals norm_num at h
  have h9 : 9 ∣ n := Nat.dvd_of_mod_eq_zero hr0
  exact dvd_trans (by decide : 3 ∣ 9) h9

private theorem not_five_pow_odd_mod_eq_one {q k : ℕ}
    (hqr : ∀ x < q, (x * x) % q ≠ 5 % q) (hq0 : 0 < q)
    (h : 5 ^ (2 * k + 1) % q = 1) : False := by
  set x := (5 * 5 ^ k) % q
  have hxlt : x < q := Nat.mod_lt _ hq0
  have hsq : (x * x) % q = 5 % q := by
    have hmul : (5 * 5 ^ k) * (5 * 5 ^ k) = 5 * 5 ^ (2 * k + 1) := by
      rw [pow_succ, two_mul, pow_add]; ring
    calc (x * x) % q
        = ((5 * 5 ^ k) * (5 * 5 ^ k)) % q := by rw [← Nat.mul_mod]
      _ = (5 * 5 ^ (2 * k + 1)) % q := by rw [hmul]
      _ = ((5 % q) * (5 ^ (2 * k + 1) % q)) % q := by rw [Nat.mul_mod]
      _ = ((5 % q) * 1) % q := by rw [h]
      _ = 5 % q := by rw [mul_one, Nat.mod_mod]
  exact hqr x hxlt hsq

private theorem card_ge_six_of_w_eq_nine {m : ℕ}
    (hm_gt1 : 1 < m) (hsq : IsSquare m) (h5m : 5 ∣ m)
    (hall_ge5 : ∀ p ∈ m.primeFactors, p.Prime ∧ 5 ≤ p)
    (h5sig : 5 * sigma 1 m = 9 * m)
    (hcard5 : 5 ≤ m.primeFactors.card)
    (hratio : (9 / 5 : ℚ) < ∏ p ∈ m.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) :
    6 ≤ m.primeFactors.card := by
  by_contra hlt
  have hcard_eq : m.primeFactors.card = 5 := by omega
  have hm0 : m ≠ 0 := by omega
  have hle23 : ∀ p ∈ m.primeFactors, p ≤ 23 := by
    intro r hr
    by_contra hgt
    have hrp := (hall_ge5 r hr).1
    have hr29 : 29 ≤ r := by
      have : r ≠ 24 ∧ r ≠ 25 ∧ r ≠ 26 ∧ r ≠ 27 ∧ r ≠ 28 :=
        ⟨fun h => absurd (h ▸ hrp) (by decide), fun h => absurd (h ▸ hrp) (by decide),
         fun h => absurd (h ▸ hrp) (by decide), fun h => absurd (h ▸ hrp) (by decide),
         fun h => absurd (h ▸ hrp) (by decide)⟩
      omega
    have hsplit : m.primeFactors = insert r (m.primeFactors.erase r) := (insert_erase hr).symm
    have herase_card : (m.primeFactors.erase r).card ≤ 4 := by
      rw [card_erase_of_mem hr, hcard_eq]
    have h4 : (∏ p ∈ m.primeFactors.erase r, (p : ℚ) / ((p : ℚ) - 1)) ≤ (1001 : ℚ) / 576 := by
      refine prod_ratio_le_frac_of_list (qs := [5, 7, 11, 13]) (P := fun p => p.Prime ∧ 5 ≤ p)
        (by decide) (by simpa using herase_card)
        (fun p hp => hall_ge5 p (mem_of_mem_erase hp)) (by decide)
        (fun _ hp => hp.2)
        (fun ab hab p hp hlt' => zip_prime_step (by decide) ab hab p hp.1 hlt')
        (by decide)
    have hr_le : (r : ℚ) / ((r : ℚ) - 1) ≤ 29 / 28 := by
      have := ratio_antitone (by decide : 2 ≤ 29) hr29
      norm_num at this
      exact this
    have h4_nn : (0 : ℚ) ≤ ∏ p ∈ m.primeFactors.erase r, (p : ℚ) / ((p : ℚ) - 1) := by
      apply Finset.prod_nonneg
      intro p hp
      have := ratio_ge_one (by have := (hall_ge5 p (mem_of_mem_erase hp)).2; omega : 2 ≤ p)
      linarith
    have hmul : (∏ p ∈ m.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) ≤ (29 / 28 : ℚ) * (1001 / 576) := by
      rw [hsplit, Finset.prod_insert (notMem_erase r m.primeFactors)]
      exact mul_le_mul hr_le h4 h4_nn (by norm_num)
    linarith only [hratio, hmul]
  have h5mem : 5 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5m, hm0⟩
  set e := m.factorization 5
  have he_pos : 0 < e :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using h5mem))
  have he_even : ∃ k, e = 2 * k := by
    obtain ⟨r, rfl⟩ := hsq
    have hr0 : r ≠ 0 := fun h => hm0 (by simp [h])
    refine ⟨r.factorization 5, ?_⟩
    change (r * r).factorization 5 = 2 * r.factorization 5
    rw [Nat.factorization_mul hr0 hr0, Finsupp.add_apply]
    omega
  obtain ⟨k, hk⟩ := he_even
  have he2 : 2 ≤ e := by omega
  set S := sigma 1 (5 ^ e)
  have hS_eq : S = ∑ i ∈ range (e + 1), 5 ^ i := sigma_one_apply_prime_pow (by decide)
  have h4S : 4 * S = 5 ^ (e + 1) - 1 := by
    have hgeom : (∑ i ∈ range (e + 1), (5 : ℤ) ^ i) * ((5 : ℤ) - 1) = (5 : ℤ) ^ (e + 1) - 1 :=
      geom_sum_mul (5 : ℤ) (e + 1)
    have hcast : ((∑ i ∈ range (e + 1), 5 ^ i : ℕ) : ℤ) = ∑ i ∈ range (e + 1), (5 : ℤ) ^ i := by
      push_cast; rfl
    have h1 : 1 ≤ 5 ^ (e + 1) := Nat.one_le_pow (e + 1) 5 (by decide)
    zify [h1]
    rw [hS_eq, hcast]
    linarith only [hgeom]
  have hS_gt1 : 1 < S := by
    have h5e : 5 ^ 3 ≤ 5 ^ (e + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨q, hqp, hqS⟩ := Nat.exists_prime_and_dvd (by omega : S ≠ 1)
  have hS_dvd_sig : S ∣ sigma 1 m := by
    rw [sigma_eq_prod_primeFactors hm0]
    exact Finset.dvd_prod_of_mem (fun p => sigma 1 (p ^ m.factorization p)) h5mem
  have hS_dvd_9m : S ∣ 9 * m := by
    have h1 : S ∣ 5 * sigma 1 m := dvd_mul_of_dvd_right hS_dvd_sig 5
    rwa [h5sig] at h1
  have hq9m : q ∣ 9 * m := dvd_trans hqS hS_dvd_9m
  have hq_ne5 : q ≠ 5 := by
    intro h5q
    subst h5q
    have h5_dvd_4S : 5 ∣ 4 * S := dvd_mul_of_dvd_right hqS 4
    rw [h4S] at h5_dvd_4S
    have h5_dvd_pow : 5 ∣ 5 ^ (e + 1) := dvd_pow_self 5 (by omega)
    have h5_dvd_1 : 5 ∣ 1 := by
      have h1 : 1 ≤ 5 ^ (e + 1) := Nat.one_le_pow (e + 1) 5 (by decide)
      have := Nat.dvd_sub h5_dvd_pow h5_dvd_4S
      rwa [show 5 ^ (e + 1) - (5 ^ (e + 1) - 1) = 1 by omega] at this
    exact (by decide : ¬ 5 ∣ 1) h5_dvd_1
  have hq_mod : 5 ^ (e + 1) % q = 1 := by
    have hq_sub : q ∣ 5 ^ (e + 1) - 1 := h4S ▸ dvd_mul_of_dvd_right hqS 4
    obtain ⟨c, hc⟩ := hq_sub
    have h1 : 1 ≤ 5 ^ (e + 1) := Nat.one_le_pow (e + 1) 5 (by decide)
    have heq : 5 ^ (e + 1) = q * c + 1 := by omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hqp.one_lt]
  have hq_cases : q = 3 ∨ q ∈ m.primeFactors := by
    rcases hqp.dvd_mul.mp hq9m with hq9 | hqm
    · left
      have h3 : q ∣ 3 ^ 2 := by simpa using hq9
      exact (Nat.prime_dvd_prime_iff_eq hqp (by decide)).mp (hqp.dvd_of_dvd_pow h3)
    · right
      exact Nat.mem_primeFactors.mpr ⟨hqp, hqm, hm0⟩
  have hq_le23 : q ≤ 23 := by
    rcases hq_cases with rfl | hqm
    · omega
    · exact hle23 q hqm
  have hq_ge3 : 3 ≤ q := by
    rcases hq_cases with rfl | hqm
    · omega
    · have := (hall_ge5 q hqm).2; omega
  have hq_mem : q = 3 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 := by
    interval_cases q <;> (try omega) <;> exact absurd hqp (by decide)
  rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_five_pow_odd_mod_eq_one (q := 3) (k := k) (by decide) (by decide) (hk ▸ hq_mod)
  · exact not_five_pow_odd_mod_eq_one (q := 7) (k := k) (by decide) (by decide) (hk ▸ hq_mod)
  · have h5_dvd_e1 : 5 ∣ e + 1 := pow_five_mod_eleven_eq_one hq_mod
    obtain ⟨t, ht⟩ := h5_dvd_e1
    have hsub : 5 ^ 5 - 1 ∣ 5 ^ (e + 1) - 1 := by
      rw [ht, pow_mul]
      exact sub_one_dvd_pow_sub_one (5 ^ 5) t
    have h71_4S : 71 ∣ 4 * S := by
      rw [h4S]
      exact dvd_trans (by decide : 71 ∣ 5 ^ 5 - 1) hsub
    have h71_S : 71 ∣ S := (by decide : Nat.Coprime 71 4).dvd_of_dvd_mul_left h71_4S
    have h71_9m : 71 ∣ 9 * m := dvd_trans h71_S hS_dvd_9m
    have h71_m : 71 ∣ m := (by decide : Nat.Coprime 71 9).dvd_of_dvd_mul_left h71_9m
    have h71_mem : 71 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71_m, hm0⟩
    have := hle23 71 h71_mem
    omega
  · exact not_five_pow_odd_mod_eq_one (q := 13) (k := k) (by decide) (by decide) (hk ▸ hq_mod)
  · exact not_five_pow_odd_mod_eq_one (q := 17) (k := k) (by decide) (by decide) (hk ▸ hq_mod)
  · have h3_dvd_e1 : 3 ∣ e + 1 := pow_five_mod_nineteen_eq_one hq_mod
    obtain ⟨t, ht⟩ := h3_dvd_e1
    have hsub : 5 ^ 3 - 1 ∣ 5 ^ (e + 1) - 1 := by
      rw [ht, pow_mul]
      exact sub_one_dvd_pow_sub_one (5 ^ 3) t
    have h31_4S : 31 ∣ 4 * S := by
      rw [h4S]
      exact dvd_trans (by decide : 31 ∣ 5 ^ 3 - 1) hsub
    have h31_S : 31 ∣ S := (by decide : Nat.Coprime 31 4).dvd_of_dvd_mul_left h31_4S
    have h31_9m : 31 ∣ 9 * m := dvd_trans h31_S hS_dvd_9m
    have h31_m : 31 ∣ m := (by decide : Nat.Coprime 31 9).dvd_of_dvd_mul_left h31_9m
    have h31_mem : 31 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h31_m, hm0⟩
    have := hle23 31 h31_mem
    omega
  · exact not_five_pow_odd_mod_eq_one (q := 23) (k := k) (by decide) (by decide) (hk ▸ hq_mod)

/-- Branch `5 ∣ m ∧ w = 9` (exact abundancy `9/5`): forces `5 * σ(m) = 9 * m`, exact 3-adic
valuation `9 ∣ σ(m) ∧ ¬ 27 ∣ σ(m)`, `6 ≤ m.primeFactors.card` (eliminating `ω(m) = 5` via the
quadratic-nonresidue and multiplicative-order obstruction on `σ(5^e)`), and
`2613444058225 ≤ m` (`(5·7·11·13·17·19)^2 > 2.61 × 10^12`). -/
def H1 : Prop :=
  ∀ m : ℕ, IsDescartesFactorization m 9 → IsSquare m →
    ¬ 3 ∣ m → 5 ∣ m → 5 * sigma 1 m = 9 * m →
    9 ∣ sigma 1 m → ¬ 27 ∣ sigma 1 m →
    6 ≤ m.primeFactors.card → 2613444058225 ≤ m →
    False

/-- Branch `5 ∣ m ∧ 21 ≤ w`: eliminates `w = 21` (`7 ∤ m`), `w = 33` (`11 ∤ m`), and `57 ≤ w`
below `7` prime factors, upgrading the support bound to `7 ≤ m.primeFactors.card` and
`1382511906801025 ≤ m` (`(5·7·11·13·17·19·23)^2 > 1.38 × 10^15`), together with the
deficient-perfect identity `(2 * m - σ(m)) * ((w + 1) / 2) = m`. -/
def H2 : Prop :=
  ∀ m w : ℕ, IsDescartesFactorization m w → IsSquare m → w % 4 = 1 →
    ¬ 3 ∣ m → 5 ∣ m → 21 ≤ w → 7 ≤ m.primeFactors.card →
    1382511906801025 ≤ m →
    sigma 1 m < 2 * m → (2 * m - sigma 1 m) * w = sigma 1 m →
    (2 * m - sigma 1 m) * ((w + 1) / 2) = m →
    False

/-- Branch `¬ 5 ∣ m ∧ 7 ∣ m` (`gcd(m, 15) = 1` with smallest prime factor `7`): `w = 9` is
impossible (forces `5 ∣ m`) and `w = 21` is coprime-excluded (`7 ∣ 21`), forcing `25 ≤ w`,
`13 ≤ m.primeFactors.card`, and the unconditional non-cube-free lower bound
`1180059166946008616862681632688223081 ≤ m` (`(∏_{7 ≤ p ≤ 53} p)^2 > 1.18 × 10^36`). -/
def H3 : Prop :=
  ∀ m w : ℕ, IsDescartesFactorization m w → IsSquare m → w % 4 = 1 →
    ¬ 3 ∣ m → ¬ 5 ∣ m → 7 ∣ m → 25 ≤ w → 13 ≤ m.primeFactors.card →
    1180059166946008616862681632688223081 ≤ m →
    sigma 1 m < 2 * m → (2 * m - sigma 1 m) * w = sigma 1 m →
    (2 * m - sigma 1 m) * ((w + 1) / 2) = m →
    False

/-- Branch `¬ 5 ∣ m ∧ ¬ 7 ∣ m` (`gcd(m, 105) = 1`, all prime factors `≥ 11`): `w = 9` is
impossible (forces `5 ∣ m`), forcing `21 ≤ w`, `22 ≤ m.primeFactors.card`, and the unconditional
non-cube-free lower bound
`1229589132304525669442634494541096300383165977239310682759489720192399089 ≤ m`
(`(∏_{11 ≤ p ≤ 101} p)^2 > 1.229 × 10^72`). -/
def H4 : Prop :=
  ∀ m w : ℕ, IsDescartesFactorization m w → IsSquare m → w % 4 = 1 →
    ¬ 3 ∣ m → ¬ 5 ∣ m → ¬ 7 ∣ m → 21 ≤ w → 22 ≤ m.primeFactors.card →
    1229589132304525669442634494541096300383165977239310682759489720192399089 ≤ m →
    sigma 1 m < 2 * m → (2 * m - sigma 1 m) * w = sigma 1 m →
    (2 * m - sigma 1 m) * ((w + 1) / 2) = m →
    False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 m w hf hsq hw4 h3m hw9 hcard5 hsig_lt hdef_eq
  have ⟨hcomp, hodd_mw, hcop, hsig_eq⟩ := hf
  have hodd_m : Odd m := hodd_mw.of_dvd_nat (dvd_mul_right m w)
  have hm_pos : 0 < m := by obtain ⟨k, hk⟩ := hodd_m; omega
  have hm0 : m ≠ 0 := hm_pos.ne'
  have hm_gt1 : 1 < m := by
    by_contra hle
    have hm1 : m = 1 := by omega
    subst hm1
    have hs1 : sigma 1 1 = 1 := by decide
    rw [hs1] at hsig_eq
    omega
  have hdp_eq : (2 * m - sigma 1 m) * ((w + 1) / 2) = m := by
    have hw_even : 2 * ((w + 1) / 2) = w + 1 := by omega
    have hmul : 2 * ((2 * m - sigma 1 m) * ((w + 1) / 2)) = 2 * m := by
      calc 2 * ((2 * m - sigma 1 m) * ((w + 1) / 2))
          = (2 * m - sigma 1 m) * (2 * ((w + 1) / 2)) := by ring
        _ = (2 * m - sigma 1 m) * (w + 1) := by rw [hw_even]
        _ = (2 * m - sigma 1 m) * w + (2 * m - sigma 1 m) := by ring
        _ = sigma 1 m + (2 * m - sigma 1 m) := by rw [hdef_eq]
        _ = 2 * m := by omega
    omega
  have hratio_eq : (sigma 1 m : ℚ) / (m : ℚ) = (2 * (w : ℚ)) / ((w : ℚ) + 1) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have hq : (sigma 1 m : ℚ) * ((w : ℚ) + 1) = 2 * (m : ℚ) * (w : ℚ) := by exact_mod_cast hsig_eq
    linarith only [hq]
  have hratio_lt := sigma_ratio_lt_euler_prod hm_gt1
  rw [hratio_eq] at hratio_lt
  have hall_ge5 : ∀ p ∈ m.primeFactors, p.Prime ∧ 5 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpm := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      intro h2; subst h2
      have h2m := Nat.mod_eq_zero_of_dvd hpm
      have := Nat.odd_iff.mp hodd_m
      omega
    have hp3 : p ≠ 3 := fun h3p => h3m (h3p ▸ hpm)
    have hp4 : p ≠ 4 := fun h4p => absurd (h4p ▸ hpp) (by decide)
    exact ⟨hpp, by have := hpp.two_le; omega⟩
  have hsq_le := sq_prod_primeFactors_le_of_isSquare hm0 hsq
  by_cases h5m : 5 ∣ m
  · by_cases hw_eq9 : w = 9
    · subst hw_eq9
      have h5sig : 5 * sigma 1 m = 9 * m := by omega
      have h9sig : 9 ∣ sigma 1 m := by
        have h9_5s : 9 ∣ 5 * sigma 1 m := ⟨m, h5sig⟩
        exact (by decide : Nat.Coprime 9 5).dvd_of_dvd_mul_left h9_5s
      have h27sig : ¬ 27 ∣ sigma 1 m := by
        intro h27
        obtain ⟨c, hc⟩ := h27
        have h3m' : 3 ∣ m := ⟨5 * c, by omega⟩
        exact h3m h3m'
      have hratio9 : (9 / 5 : ℚ) < ∏ p ∈ m.primeFactors, (p : ℚ) / ((p : ℚ) - 1) := by
        have hval : (2 * ((9 : ℕ) : ℚ)) / (((9 : ℕ) : ℚ) + 1) = 9 / 5 := by norm_num
        linarith only [hratio_lt, hval]
      have hcard6 : 6 ≤ m.primeFactors.card :=
        card_ge_six_of_w_eq_nine hm_gt1 hsq h5m hall_ge5 h5sig hcard5 hratio9
      have hprod6 : ([5, 7, 11, 13, 17, 19] : List ℕ).prod ≤ ∏ p ∈ m.primeFactors, p :=
        prod_list_le_prod_finset [5, 7, 11, 13, 17, 19] m.primeFactors
          (fun p => p.Prime ∧ 5 ≤ p) (by simpa using hcard6) hall_ge5
          (fun _ hp => by omega) (fun _ hp => hp.2)
          (fun ab hab p hp hlt' => zip_prime_step (by decide) ab hab p hp.1 hlt')
      have hm_lb : 2613444058225 ≤ m := by
        calc 2613444058225
            = (([5, 7, 11, 13, 17, 19] : List ℕ).prod) ^ 2 := by decide
          _ ≤ (∏ p ∈ m.primeFactors, p) ^ 2 := Nat.pow_le_pow_left hprod6 2
          _ ≤ m := hsq_le
      exact h1 m hf hsq h3m h5m h5sig h9sig h27sig hcard6 hm_lb
    · have hw21 : 21 ≤ w := w_ge_21_of_ne_nine hcomp hw4 hw9 hw_eq9
      have hcard7 : 7 ≤ m.primeFactors.card := by
        by_contra hlt
        have hc6 : m.primeFactors.card ≤ 6 := by omega
        by_cases h7m : 7 ∣ m
        · have h5notw : ¬ 5 ∣ w := fun h5w =>
            (by decide : ¬ 5 ∣ 1) (hcop.gcd_eq_one ▸ Nat.dvd_gcd h5m h5w)
          have h7notw : ¬ 7 ∣ w := fun h7w =>
            (by decide : ¬ 7 ∣ 1) (hcop.gcd_eq_one ▸ Nat.dvd_gcd h7m h7w)
          rcases w_eq_33_or_ge_57_of_not_dvd_5_7 hcomp hw4 hw21 h5notw h7notw with rfl | hw57
          · have h11notm : ¬ 11 ∣ m := fun h11m =>
              (by decide : ¬ 11 ∣ 1) (hcop.gcd_eq_one ▸ Nat.dvd_gcd h11m (by decide : 11 ∣ 33))
            have hle : (∏ p ∈ m.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) ≤ (33 : ℚ) / 17 :=
              prod_ratio_le_frac_of_list (qs := [5, 7, 13, 17, 19, 23])
                (P := fun p => p.Prime ∧ 5 ≤ p ∧ p ≠ 11)
                (by decide) (by simpa using hc6)
                (fun p hp => ⟨(hall_ge5 p hp).1, (hall_ge5 p hp).2,
                  fun h11p => h11notm (h11p ▸ Nat.dvd_of_mem_primeFactors hp)⟩)
                (by decide) (fun _ hp => hp.2.1)
                (fun ab hab p hp hlt' =>
                  zip_prime_skip_step (skip := 11) (by decide) ab hab p ⟨hp.1, hp.2.2⟩ hlt')
                (by decide)
            have hval33 : (2 * ((33 : ℕ) : ℚ)) / (((33 : ℕ) : ℚ) + 1) = (33 : ℚ) / 17 := by
              norm_num
            linarith only [hratio_lt, hval33, hle]
          · have hge57 : (57 / 29 : ℚ) ≤ (2 * (w : ℚ)) / ((w : ℚ) + 1) := by
              have hmono := two_mul_div_succ_mono hw57
              norm_num at hmono
              exact hmono
            have hle : (∏ p ∈ m.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) ≤ (57 : ℚ) / 29 :=
              prod_ratio_le_frac_of_list (qs := [5, 7, 11, 13, 17, 19])
                (P := fun p => p.Prime ∧ 5 ≤ p)
                (by decide) (by simpa using hc6) hall_ge5 (by decide)
                (fun _ hp => hp.2)
                (fun ab hab p hp hlt' => zip_prime_step (by decide) ab hab p hp.1 hlt')
                (by decide)
            linarith only [hge57, hratio_lt, hle]
        · have hge21 : (21 / 11 : ℚ) ≤ (2 * (w : ℚ)) / ((w : ℚ) + 1) := by
            have hmono := two_mul_div_succ_mono hw21
            norm_num at hmono
            exact hmono
          have hle : (∏ p ∈ m.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) ≤ (21 : ℚ) / 11 :=
            prod_ratio_le_frac_of_list (qs := [5, 11, 13, 17, 19, 23])
              (P := fun p => p.Prime ∧ 5 ≤ p ∧ p ≠ 7)
              (by decide) (by simpa using hc6)
              (fun p hp => ⟨(hall_ge5 p hp).1, (hall_ge5 p hp).2,
                fun h7p => h7m (h7p ▸ Nat.dvd_of_mem_primeFactors hp)⟩)
              (by decide) (fun _ hp => hp.2.1)
              (fun ab hab p hp hlt' =>
                zip_prime_skip_step (skip := 7) (by decide) ab hab p ⟨hp.1, hp.2.2⟩ hlt')
              (by decide)
          linarith only [hge21, hratio_lt, hle]
      have hprod7 : ([5, 7, 11, 13, 17, 19, 23] : List ℕ).prod ≤ ∏ p ∈ m.primeFactors, p :=
        prod_list_le_prod_finset [5, 7, 11, 13, 17, 19, 23] m.primeFactors
          (fun p => p.Prime ∧ 5 ≤ p) (by simpa using hcard7) hall_ge5
          (fun _ hp => by omega) (fun _ hp => hp.2)
          (fun ab hab p hp hlt' => zip_prime_step (by decide) ab hab p hp.1 hlt')
      have hm_lb : 1382511906801025 ≤ m := by
        calc 1382511906801025
            = (([5, 7, 11, 13, 17, 19, 23] : List ℕ).prod) ^ 2 := by decide
          _ ≤ (∏ p ∈ m.primeFactors, p) ^ 2 := Nat.pow_le_pow_left hprod7 2
          _ ≤ m := hsq_le
      exact h2 m w hf hsq hw4 h3m h5m hw21 hcard7 hm_lb hsig_lt hdef_eq hdp_eq
  · have hw_ne9 : w ≠ 9 := by
      intro h9
      subst h9
      have h5m' : 5 ∣ m := ⟨2 * m - sigma 1 m, by omega⟩
      exact h5m h5m'
    have hw21 : 21 ≤ w := w_ge_21_of_ne_nine hcomp hw4 hw9 hw_ne9
    have hall_ge7 : ∀ p ∈ m.primeFactors, p.Prime ∧ 7 ≤ p := by
      intro p hp
      have h5 := hall_ge5 p hp
      have hp5 : p ≠ 5 := fun h5p => h5m (h5p ▸ Nat.dvd_of_mem_primeFactors hp)
      have hp6 : p ≠ 6 := fun h6p => absurd (h6p ▸ h5.1) (by decide)
      exact ⟨h5.1, by omega⟩
    by_cases h7m : 7 ∣ m
    · have h7notw : ¬ 7 ∣ w := fun h7w =>
        (by decide : ¬ 7 ∣ 1) (hcop.gcd_eq_one ▸ Nat.dvd_gcd h7m h7w)
      have hw25 : 25 ≤ w := w_ge_25_of_not_dvd_seven hcomp hw4 hw21 h7notw
      have hge25 : (25 / 13 : ℚ) ≤ (2 * (w : ℚ)) / ((w : ℚ) + 1) := by
        have hmono := two_mul_div_succ_mono hw25
        norm_num at hmono
        exact hmono
      have hcard13 : 13 ≤ m.primeFactors.card := by
        by_contra hlt
        have hle : (∏ p ∈ m.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) ≤ (25 : ℚ) / 13 :=
          prod_ratio_le_frac_of_list
            (qs := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47])
            (P := fun p => p.Prime ∧ 7 ≤ p)
            (by decide) (by simpa using (by omega : m.primeFactors.card ≤ 12))
            hall_ge7 (by decide) (fun _ hp => hp.2)
            (fun ab hab p hp hlt' => zip_prime_step (by decide) ab hab p hp.1 hlt')
            (by decide)
        linarith only [hge25, hratio_lt, hle]
      have hprod13 :
          ([7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] : List ℕ).prod ≤
            ∏ p ∈ m.primeFactors, p :=
        prod_list_le_prod_finset
          [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] m.primeFactors
          (fun p => p.Prime ∧ 7 ≤ p) (by simpa using hcard13) hall_ge7
          (fun _ hp => by omega) (fun _ hp => hp.2)
          (fun ab hab p hp hlt' => zip_prime_step (by decide) ab hab p hp.1 hlt')
      have hm_lb : 1180059166946008616862681632688223081 ≤ m := by
        calc 1180059166946008616862681632688223081
            = (([7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] : List ℕ).prod) ^ 2 := by
              norm_num
          _ ≤ (∏ p ∈ m.primeFactors, p) ^ 2 := Nat.pow_le_pow_left hprod13 2
          _ ≤ m := hsq_le
      exact h3 m w hf hsq hw4 h3m h5m h7m hw25 hcard13 hm_lb hsig_lt hdef_eq hdp_eq
    · have hall_ge11 : ∀ p ∈ m.primeFactors, p.Prime ∧ 11 ≤ p := by
        intro p hp
        have h7 := hall_ge7 p hp
        have hp7 : p ≠ 7 := fun h7p => h7m (h7p ▸ Nat.dvd_of_mem_primeFactors hp)
        have hnc : p ≠ 8 ∧ p ≠ 9 ∧ p ≠ 10 :=
          ⟨fun h => absurd (h ▸ h7.1) (by decide),
           fun h => absurd (h ▸ h7.1) (by decide),
           fun h => absurd (h ▸ h7.1) (by decide)⟩
        exact ⟨h7.1, by omega⟩
      have hge21 : (21 / 11 : ℚ) ≤ (2 * (w : ℚ)) / ((w : ℚ) + 1) := by
        have hmono := two_mul_div_succ_mono hw21
        norm_num at hmono
        exact hmono
      have hcard22 : 22 ≤ m.primeFactors.card := by
        by_contra hlt
        have hle : (∏ p ∈ m.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) ≤ (21 : ℚ) / 11 :=
          prod_ratio_le_frac_of_list
            (qs := [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97])
            (P := fun p => p.Prime ∧ 11 ≤ p)
            (by decide) (by simpa using (by omega : m.primeFactors.card ≤ 21))
            hall_ge11 (by decide) (fun _ hp => hp.2)
            (fun ab hab p hp hlt' => zip_prime_step (by decide) ab hab p hp.1 hlt')
            (by norm_num)
        linarith only [hge21, hratio_lt, hle]
      have hprod22 :
          ([11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).prod ≤
            ∏ p ∈ m.primeFactors, p :=
        prod_list_le_prod_finset
          [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]
          m.primeFactors
          (fun p => p.Prime ∧ 11 ≤ p) (by simpa using hcard22) hall_ge11
          (fun _ hp => by omega) (fun _ hp => hp.2)
          (fun ab hab p hp hlt' => zip_prime_step (by decide) ab hab p hp.1 hlt')
      have hm_lb :
          1229589132304525669442634494541096300383165977239310682759489720192399089 ≤ m := by
        calc 1229589132304525669442634494541096300383165977239310682759489720192399089
            = (([11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101] : List ℕ).prod) ^ 2 := by
              norm_num
          _ ≤ (∏ p ∈ m.primeFactors, p) ^ 2 := Nat.pow_le_pow_left hprod22 2
          _ ≤ m := hsq_le
      exact h4 m w hf hsq hw4 h3m h5m h7m hw21 hcard22 hm_lb hsig_lt hdef_eq hdp_eq

end OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1_H3_R1
