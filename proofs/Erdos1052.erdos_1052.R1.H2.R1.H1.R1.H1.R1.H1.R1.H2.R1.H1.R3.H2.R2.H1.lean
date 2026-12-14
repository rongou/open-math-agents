import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R2
/- References:
S. W. Graham, Unitary perfect numbers with squarefree odd part, Fibonacci Quarterly 27 (1989), 317–322. https://www.fq.math.ca/27-4.html
adammcarter, Lean path and Mersenne tail bounds (2026), proofs/Erdos1052.erdos_1052.R1.H1.lean.
Path certificates adapted from the sibling proof (2026), proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R3.H3.R2.H1.lean.
Repository mod-nine and valuation argument (2026), reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R3.H3.R1.lean.
-/

open Finset
namespace Prefix1052
theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2 * q + 1 ≤ q') →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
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
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (2 * q + 1) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) * ((((2 * q + 1 : ℕ) : ℚ) + 1) / (((2 * q + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((q : ℚ) + 1) / ((q : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

theorem exists_child : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧ (g p = 1 → ∃ k, p + 1 = 2 ^ k) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2) ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → g p ≤ c) := by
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
    have ho1 : (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 := fun h' => h (Nat.minFac_eq_one_iff.mpr h')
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

theorem mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)
private lemma mod_nine {a : ℕ} (hmod : a % 6 = 5) : (2 ^ a + 1) % 9 = 6 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 6 * k + 5 := ⟨a / 6, by omega⟩
  rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

private lemma fac_three_of_mod_nine {N : ℕ} (h : N % 9 = 6) : N.factorization 3 = 1 := by
  have hne : N ≠ 0 := by omega
  have h1 : 3 ^ 1 ∣ N := by norm_num; omega
  have h2 : ¬ 3 ^ 2 ∣ N := by norm_num; omega
  rw [Nat.prime_three.pow_dvd_iff_le_factorization hne] at h1 h2
  omega

private def A (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
private def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private def cost (p : ℕ) : ℕ := if 9 ∣ p+1 then 2 else if 3 ∣ p+1 then 1 else 0

private structure Context (P : Finset ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)
  closed : ∀ c, c.Prime → 3 < c → ∀ p ∈ P, c ∣ p+1 → c ∈ P
  uniqueParent : ∀ c ∈ P, ∀ p ∈ P, ∀ r ∈ P, c ∣ p+1 → c ∣ r+1 → p = r
  budget : ∑ p ∈ P, cost p ≤ 4
  reserve : ∃ r ∈ P, 2000001 ≤ r ∧ 1 ≤ cost r
  lower : 1897 / 1000 < ∏ p ∈ P, A p

private lemma contextOf {a : ℕ} {P : Finset ℕ} (hbig : 2^80 < a)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (E : (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p)) (floor : ∀ q ∈ P, q ∣ 2^a+1 → 2^81 ≤ q) (hmod : a % 6 = 5) : Context P := by
  have hPne : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
  have hP1ne : ∀ p ∈ P, p + 1 ≠ 0 := fun p _ => Nat.succ_ne_zero p
  have hA : 2 ^ a + 1 ≠ 0 := by positivity
  have hB : 2 ^ (a + 1) ≠ 0 := by positivity
  have hprod1 : (∏ p ∈ P, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP1ne
  have hprod : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hPne
  have hfacL : ∀ r, ((2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1))).factorization r =
      (2 ^ a + 1).factorization r + (256 : ℕ).factorization r +
        ∑ p ∈ P, (p + 1).factorization r := by
    intro r
    rw [Nat.factorization_mul (by positivity) hprod1, Nat.factorization_mul hA (by norm_num),
      Nat.factorization_prod hP1ne]
    simp [Finsupp.coe_finset_sum, Finset.sum_apply]
  have hfacR : ∀ r, (2 ^ (a + 1) * 243 * (∏ p ∈ P, p)).factorization r =
      (2 ^ (a + 1)).factorization r + (243 : ℕ).factorization r +
        ∑ p ∈ P, p.factorization r := by
    intro r
    rw [Nat.factorization_mul (by positivity) hprod, Nat.factorization_mul hB (by norm_num),
      Nat.factorization_prod hPne]
    simp [Finsupp.coe_finset_sum, Finset.sum_apply]
  -- valuations at 3
  have E3 : ((2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1))).factorization 3 =
      (2 ^ (a + 1) * 243 * (∏ p ∈ P, p)).factorization 3 := by rw [E]
  have v3A : (2 ^ a + 1).factorization 3 = 1 := fac_three_of_mod_nine (mod_nine hmod)
  have v3C : (256 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have v3B : (2 ^ (a + 1)).factorization 3 = 0 := by
    simp [Nat.factorization_pow, Nat.prime_two.factorization]
  have v3D : (243 : ℕ).factorization 3 = 5 := by
    rw [show (243 : ℕ) = 3 ^ 5 by norm_num, Nat.factorization_pow, Nat.prime_three.factorization]
    simp
  have v3p : ∑ p ∈ P, p.factorization 3 = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h3
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp h3
    have := (hP p hp).2.1
    omega
  rw [hfacL, hfacR, v3A, v3B, v3C, v3D, v3p] at E3
  have S3 : ∑ p ∈ P, (p + 1).factorization 3 = 4 := by omega

  have other : ∀ c, c.Prime → 3 < c → (∑ p ∈ P, (p+1).factorization c) ≤
      ∑ p ∈ P, p.factorization c := by
    intro c hc hc3
    have hc2 : c ≠ 2 := by omega
    have hc3' : c ≠ 3 := by omega
    have H := (hfacL c).symm.trans ((congrArg (fun n : ℕ => n.factorization c) E).trans (hfacR c))
    have hzero : (2^(a+1)).factorization c = 0 := by
      simp [Nat.factorization_pow, Nat.prime_two.factorization, Finsupp.single_apply, hc2, Ne.symm hc2]
    have hzero' : (243:ℕ).factorization c = 0 := by
      rw [show (243:ℕ) = 3^5 by decide, Nat.factorization_pow, Nat.prime_three.factorization]
      simp [Finsupp.single_apply, hc3', Ne.symm hc3']
    omega
  have sumP : ∀ c, c.Prime → (∑ p ∈ P, p.factorization c) = if c ∈ P then 1 else 0 := by
    intro c hc
    simp only [Finset.sum_congr rfl (fun p hp => congrArg (fun f : ℕ →₀ ℕ => f c) (hP p hp).1.factorization), Finsupp.single_apply]
    simp
  have vone : ∀ c, c.Prime → ∀ p, c ∣ p+1 → 1 ≤ (p+1).factorization c := by
    intro c hc p hd
    exact hc.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p) |>.mp (by simpa using hd)
  constructor
  · exact hP
  · intro c hc hc3 p hp hd
    have h := other c hc hc3
    rw [sumP c hc] at h
    have := Finset.single_le_sum (f := fun p : ℕ => (p+1).factorization c) (fun _ _ => Nat.zero_le _) hp
    have := vone c hc p hd
    split at h <;> omega
  · intro c hc p hp r hr hdp hdr
    by_contra hne
    have h := other c (hP c hc).1 (hP c hc).2.1
    rw [sumP c (hP c hc).1, if_pos hc] at h
    have hs : ({p,r}:Finset ℕ) ⊆ P := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hl := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => (x+1).factorization c) hs (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair hne] at hl
    have := vone c (hP c hc).1 p hdp
    have := vone c (hP c hc).1 r hdr
    omega
  · rw [← S3]
    apply Finset.sum_le_sum
    intro p hp
    unfold cost
    split
    · apply (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp
      assumption
    · split
      · exact vone 3 Nat.prime_three p (by assumption)
      · omega
  · have h9 := mod_nine hmod
    let N := (2^a+1)/3
    have hN : N % 3 = 2 := by dsimp [N]; omega
    have he : 2^a+1 = 3*N := by dsimp [N]; omega
    obtain ⟨r,hr,hd,hm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 N hN
    have hdiv : r ∣ 2^a+1 := by rw [he]; exact dvd_mul_of_dvd_right hd 3
    have hne : r ≠ 2 := by
      rintro rfl
      obtain ⟨a', rfl⟩ : ∃ b, a = b+1 := ⟨a-1, by omega⟩
      rw [pow_succ] at hdiv
      omega
    have hR : r ∣ 2^(a+1)*243*(∏ p ∈ P, p) := by rw [← E]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv _) _
    have hmem : r ∈ P := by
      rcases hr.dvd_mul.mp hR with h | h
      · rcases hr.dvd_mul.mp h with h | h
        · exact (hne ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))).elim
        · rw [show (243:ℕ) = 3^5 by decide] at h
          have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow h)
          omega
      · obtain ⟨p,hp,hq⟩ := (hr.prime.dvd_finset_prod_iff _).mp h
        exact ((Nat.prime_dvd_prime_iff_eq hr (hP p hp).1).mp hq).symm ▸ hp
    refine ⟨r,hmem,(by decide : 2000001 ≤ (2:ℕ)^81).trans (floor r hmem hdiv), ?_⟩
    have h3 : 3 ∣ r+1 := by omega
    simp only [cost, if_pos h3]
    split <;> decide
  · have hpos : (0:ℚ) < ∏ p ∈ P, (p:ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast (hP p hp).1.pos
    have eq : (((2:ℚ)^a + 1) * 256) * (∏ p ∈ P, ((p:ℚ)+1)) =
        (2:ℚ)^(a+1) * 243 * (∏ p ∈ P, (p:ℚ)) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_prod] using congrArg (fun n : ℕ => (n:ℚ)) E
    have he : (∏ p ∈ P, A p) * (∏ p ∈ P, (p:ℚ)) = ∏ p ∈ P, ((p:ℚ)+1) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have h : (p:ℚ) ≠ 0 := by exact_mod_cast (hP p hp).1.ne_zero
      unfold A
      field_simp
      <;> ring
    rw [← he, ← mul_assoc, pow_succ] at eq
    have ee := mul_right_cancel₀ hpos.ne' eq
    have h256 : (4096:ℚ) ≤ 2^a := by
      calc (4096:ℚ) = 2^12 := by norm_num
           _ ≤ 2^a := pow_le_pow_right₀ (by norm_num) (by omega)
    by_contra! h
    have hu := mul_le_mul_of_nonneg_left h (by positivity : (0:ℚ) ≤ (2^a+1)*256)
    linarith


-- Each path contributes at most its starting weight. The adjustment factors
-- account for the finitely many starts exceeding the uniform charge per factor of three.
private structure Certificate (T : ℚ) (ban : Finset ℕ) where
  rate : 1 ≤ T
  w : ℕ → ℚ
  d : ℕ → ℚ
  S : Finset ℕ
  bounds : ∀ p, 3 < p → A p ≤ w p ∧ w p ≤ B p
  step : ∀ c p, c ∉ ban → p ∉ ban → p ∉ ({23,137,547}:Finset ℕ) → 3 < c → 3 < p →
    p.Prime → c ∣ p+1 → 2*c ≤ p+1 → ¬ 3 ∣ p+1 → A c * w p ≤ w c
  unit : ∀ p, 1 ≤ d p
  support : ∀ p, p ∉ S → d p = 1
  charged : ∀ p, p ∉ ban → p ∉ ({23,137,547}:Finset ℕ) → p.Prime → 3 < p → 3 ∣ p+1 →
    w p ≤ d p * T ^ cost p
  mers : ∀ p, p ∉ ban → p = 7 ∨ p = 31 ∨ p = 127 → w p ≤ d p
  cap : (∏ p ∈ S, d p) * T^3 * (1000001/1000000) * (2048/2047) ≤ 1897/1000

private theorem exclude {T : ℚ} {ban P : Finset ℕ} (K : Certificate T ban) (C : Context P)
    (avoid : ∀ p ∈ P, p ∉ ban) : False := by
  classical
  have ht := K.rate
  have ht0 : 0 ≤ T := by linarith
  obtain ⟨g,hg⟩ := exists_child
  have gp : ∀ q ∈ P, g q ∈ P → (g q).Prime ∧ g q ≠ 2 := by
    intro q hq h
    exact (hg q).2.2.1 (by have := (C.prime _ h).2.1; omega)
  have double : ∀ q ∈ P, g q ∈ P → 2*g q ≤ q+1 := by
    intro q hq h
    exact two_mul_le (gp q hq h).1 (gp q hq h).2 (C.prime q hq).1
      (by have := (C.prime q hq).2.1; omega) (hg q).1
  have path := path_bound g K.w P.card P rfl (fun q hq => (C.prime q hq).1.pos)
    (fun q hq h => by have := double q hq h; have := (C.prime _ h).2.1; omega)
    (fun q hq r hr h he => C.uniqueParent _ h q hq r hr (hg q).1 (he ▸ (hg r).1))
    (fun q hq => (K.bounds q (C.prime q hq).2.1).1)
    (fun q hq h => K.step _ _ (avoid _ h) (avoid q hq) (C.prime q hq).2.2
      (C.prime _ h).2.1 (C.prime q hq).2.1 (C.prime q hq).1 (hg q).1 (double q hq h)
      (fun hd => by have := (hg q).2.2.2 3 Nat.prime_three (by decide) hd
                    have := (C.prime _ h).2.1
                    omega))
  let L := P.filter (fun q => g q ∉ P)
  let R := L.filter (fun q => g q = 1 ∧ 8191 ≤ q)
  let U := L.filter (fun q => ¬ (g q = 1 ∧ 8191 ≤ q))
  have lmem {q} (h : q ∈ L) : q ∈ P := (mem_filter.mp h).1
  have rmem {q} (h : q ∈ R) : q ∈ L ∧ g q = 1 ∧ 8191 ≤ q := mem_filter.mp h
  have umem {q} (h : q ∈ U) : q ∈ P := lmem (mem_filter.mp h).1
  have wpos {q} (h : q ∈ P) : 0 ≤ K.w q := by
    apply le_trans _ (K.bounds q (C.prime q h).2.1).1
    unfold A
    positivity
  have tail : (∏ q ∈ R, K.w q) ≤ 2048/2047 := by
    calc
      _ ≤ ∏ q ∈ R, B q := prod_le_prod (fun q h => wpos (lmem (rmem h).1))
        (fun q h => (K.bounds q (C.prime q (lmem (rmem h).1)).2.1).2)
      _ ≤ ((8191 : ℚ)+1)/(8191-3) := by
        apply tail_bound R.card R 8191 rfl (by decide) (fun q h => (rmem h).2.2)
        intro q h q' h' hlt
        obtain ⟨k,hk⟩ := (hg q).2.1 (rmem h).2.1
        obtain ⟨k',hk'⟩ := (hg q').2.1 (rmem h').2.1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k+1) ≤ 2^k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega
      _ = _ := by norm_num
  have chargeBound (q) (hq : q ∈ U) : K.w q ≤ K.d q * T ^ cost q := by
    have hp := C.prime q (umem hq)
    by_cases hg1 : g q = 1
    · obtain ⟨k,hk⟩ := (hg q).2.1 hg1
      have hsm : q < 8191 := by
        have := (mem_filter.mp hq).2
        change ¬ (g q = 1 ∧ 8191 ≤ q) at this
        omega
      have hcase := mersenne_small hp.1 hk hsm
      have := K.mers q (avoid q (umem hq)) (by have := hp.2.1; omega)
      exact this.trans (le_mul_of_one_le_right (by linarith [K.unit q]) (one_le_pow₀ ht))
    · have hh := (hg q).2.2.1 hg1
      have ng := (mem_filter.mp (show q ∈ L from (mem_filter.mp hq).1)).2
      have small : g q ≤ 3 := by
        by_contra! h
        exact ng (C.closed _ hh.1 h q (umem hq) (hg q).1)
      have eq3 : g q = 3 := by have := hh.1.two_le; omega
      exact K.charged q (avoid q (umem hq)) hp.2.2 hp.1 hp.2.1 (eq3 ▸ (hg q).1)
  obtain ⟨r,hr,hrbig,hrcost⟩ := C.reserve
  have bound (V : Finset ℕ) (hV : V ⊆ U) (hn : r ∉ V) :
      (∏ q ∈ V, K.w q) ≤ (∏ q ∈ K.S, K.d q) * T^3 := by
    have hsub : insert r V ⊆ P := insert_subset hr (fun q h => umem (hV h))
    have hs := sum_le_sum_of_subset_of_nonneg (f := cost) hsub (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert hn] at hs
    have hcost : ∑ q ∈ V, cost q ≤ 3 := by have := C.budget; omega
    have hd : (∏ q ∈ V, K.d q) ≤ ∏ q ∈ K.S, K.d q := by
      calc
        _ = ∏ q ∈ V.filter (fun q => q ∈ K.S), K.d q := by
          symm
          apply prod_subset (filter_subset _ _)
          intro i hi hn
          apply K.support
          simpa [hi] using hn
        _ ≤ _ := prod_le_prod_of_subset_of_one_le (fun i hi => (mem_filter.mp hi).2)
          (fun i _ => by linarith [K.unit i]) (fun i _ _ => K.unit i)
    have hvhead : (∏ q ∈ V, K.w q) ≤ (∏ q ∈ K.S, K.d q) * T^3 := by
      calc
        _ ≤ ∏ q ∈ V, (K.d q * T ^ cost q) := prod_le_prod (fun q h => wpos (umem (hV h))) (fun q h => chargeBound q (hV h))
        _ = (∏ q ∈ V, K.d q) * T^(∑ q ∈ V, cost q) := by rw [prod_mul_distrib, prod_pow_eq_pow_sum]
        _ ≤ _ := mul_le_mul hd (pow_le_pow_right₀ ht hcost)
          (pow_nonneg ht0 _) (prod_nonneg fun q _ => by linarith [K.unit q])
    exact hvhead
  have head : (∏ q ∈ U, K.w q) ≤ (∏ q ∈ K.S, K.d q) * T^3 * (1000001/1000000) := by
    by_cases hrU : r ∈ U
    · rw [← prod_erase_mul U K.w hrU]
      have hrw : K.w r ≤ 1000001/1000000 := calc
        _ ≤ B r := (K.bounds r (C.prime r hr).2.1).2
        _ ≤ B 2000001 := B_anti (by decide) hrbig
        _ = _ := by norm_num [B]
      exact mul_le_mul (bound _ (erase_subset _ _) (notMem_erase _ _)) hrw
        (wpos hr) (mul_nonneg (prod_nonneg fun q _ => by linarith [K.unit q]) (by positivity))
    · exact (bound U Subset.rfl hrU).trans
        (le_mul_of_one_le_right (mul_nonneg (prod_nonneg fun q _ => by linarith [K.unit q]) (by positivity)) (by norm_num))
  have splitProd : (∏ q ∈ U, K.w q) * (∏ q ∈ R, K.w q) = ∏ q ∈ L, K.w q := by
    rw [mul_comm]
    exact prod_filter_mul_prod_filter_not L _ _
  have cap := (mul_le_mul head tail (prod_nonneg fun q h => wpos (lmem (rmem h).1))
    (mul_nonneg (mul_nonneg (prod_nonneg fun q _ => by linarith [K.unit q]) (pow_nonneg ht0 _)) (by norm_num))).trans K.cap
  rw [splitProd] at cap
  exact (not_lt_of_ge (path.trans cap)) C.lower

-- For a fixed child c, test the parents c*k-1 below the cutoff.
-- Above the cutoff monotonicity of B gives the same edge inequality.
private lemma checkStep {w : ℕ → ℚ} {ban : Finset ℕ} {c p cutoff : ℕ}
    (hc : 3 < c) (hp : 3 < p) (hban : p ∉ ban) (hallowed : p ∉ ({23,137,547}:Finset ℕ))
    (hprime : p.Prime) (hd : c ∣ p+1) (h3 : ¬3 ∣ p+1) (hw : w p ≤ B p)
    (hcut : 2 ≤ cutoff) (hlarge : A c * B cutoff ≤ w c)
    (small : ∀ k : Fin (cutoff/c+2), let q := c*k.val-1
      3 < q → q.Prime → q ∉ ban → q ∉ ({23,137,547}:Finset ℕ) → ¬3 ∣ q+1 →
      A c * w q ≤ w c) : A c * w p ≤ w c := by
  by_cases h : cutoff ≤ p
  · have ha : 0 ≤ A c := by unfold A; positivity
    exact (mul_le_mul_of_nonneg_left (hw.trans (B_anti hcut h)) ha).trans hlarge
  · obtain ⟨k,hk⟩ := hd
    have he : p = c*k-1 := by omega
    have hdiv : k ≤ cutoff/c := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
    simpa only [← he] using small ⟨k,by omega⟩ (by simpa only [← he] using hp)
      (by simpa only [← he] using hprime) (by simpa only [← he] using hban)
      (by simpa only [← he] using hallowed) (by simpa only [← he] using h3)

private lemma largeCharge {p : ℕ} {w d T : ℚ} {k : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ T) (he : B k ≤ T) (hp : k ≤ p) (h3 : 3 ∣ p+1)
    (hw : w ≤ B p) (hd : 1 ≤ d) : w ≤ d*T^cost p := by
  have hc : 1 ≤ cost p := by simp [cost,h3]; split <;> decide
  have ht : T ≤ T^cost p := by simpa using pow_le_pow_right₀ (a := T) ht hc
  calc
    _ ≤ B k := hw.trans (B_anti hk hp)
    _ ≤ T := he
    _ ≤ T^cost p := ht
    _ ≤ _ := le_mul_of_one_le_left (pow_nonneg (by linarith : 0 ≤ T) _) hd



namespace Omit5
private def T : ℚ := 26/25
private def weight (p : ℕ) : ℚ :=
  if p = 7 then (125491/100000 : ℚ) else
  if p = 11 then (57143/50000 : ℚ) else
  if p = 13 then (27451/25000 : ℚ) else
  B p

private def adjust (p : ℕ) : ℚ :=
  if p = 7 then (125491/100000 : ℚ) else
  if p = 11 then (57143/52000 : ℚ) else
  if p = 17 then (5625/5408 : ℚ) else
  if p = 29 then (375/364 : ℚ) else
  if p = 31 then (16/15 : ℚ) else
  if p = 41 then (105/104 : ℚ) else
  if p = 47 then (300/299 : ℚ) else
  if p = 127 then (64/63 : ℚ) else
  1

private lemma bounds (p : ℕ) (hp : 3 < p) : A p ≤ weight p ∧ weight p ≤ B p := by
  by_cases h13 : p = 13
  · subst p
    decide +kernel
  by_cases h11 : p = 11
  · subst p
    decide +kernel
  by_cases h7 : p = 7
  · subst p
    decide +kernel
  simp [weight, *, show A p ≤ B p from one_add_le_B (by omega)]
private lemma unitBound (p : ℕ) : 1 ≤ adjust p := by
  by_cases h7 : p = 7
  · subst p
    norm_num [adjust]
  by_cases h31 : p = 31
  · subst p
    norm_num [adjust]
  by_cases h127 : p = 127
  · subst p
    norm_num [adjust]
  by_cases h11 : p = 11
  · subst p
    norm_num [adjust]
  by_cases h17 : p = 17
  · subst p
    norm_num [adjust]
  by_cases h29 : p = 29
  · subst p
    norm_num [adjust]
  by_cases h41 : p = 41
  · subst p
    norm_num [adjust]
  by_cases h47 : p = 47
  · subst p
    norm_num [adjust]
  simp [adjust, *]
set_option maxRecDepth 3000 in
private def cert : Certificate T {5} where
  rate := by norm_num [T]
  w := weight
  d := adjust
  S := {7,31,127,11,17,29,41,47}
  bounds := bounds
  unit := unitBound
  support := by
    intro p h
    simp only [mem_insert, mem_singleton, not_or] at h
    simp [adjust, *]
  step := by
    intro c p hcb hpb hex hc hp hpr hd hdouble h3
    by_cases h13 : c = 13
    · subst c
      exact checkStep (cutoff := 103) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h11 : c = 11
    · subst c
      exact checkStep (cutoff := 43) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h7 : c = 7
    · subst c
      exact checkStep (cutoff := 22) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    have he : weight c = B c := by simp [weight, *]
    rw [he]
    exact (mul_le_mul_of_nonneg_left (bounds p hp).2 (by unfold A; positivity)).trans (B_step (by omega) hdouble)
  charged := by
    intro p hb he hp hbig hd
    by_cases h : 51 ≤ p
    · exact largeCharge (by decide) (by norm_num [T]) (by norm_num [B,T]) h hd (bounds p hbig).2 (unitBound p)
    have small : ∀ q : Fin 51, q.val ∉ ({5}:Finset ℕ) → q.val ∉ ({23,137,547}:Finset ℕ) → q.val.Prime → 3 < q.val → 3 ∣ q.val+1 → weight q.val ≤ adjust q.val * T^cost q.val := by decide +kernel
    exact small ⟨p,by omega⟩ hb he hp hbig hd
  mers := by
    intro p hb hs
    rcases hs with rfl | rfl | rfl <;> first | norm_num [weight, B, adjust] <;> done | exact False.elim (hb (by decide))
  cap := by decide +kernel
end Omit5

namespace Omit7
private def T : ℚ := 26/25
private def weight (p : ℕ) : ℚ :=
  if p = 5 then (66667/50000 : ℚ) else
  if p = 11 then (57143/50000 : ℚ) else
  B p

private def adjust (p : ℕ) : ℚ :=
  if p = 5 then (66667/52000 : ℚ) else
  if p = 11 then (57143/52000 : ℚ) else
  if p = 17 then (5625/5408 : ℚ) else
  if p = 29 then (375/364 : ℚ) else
  if p = 31 then (16/15 : ℚ) else
  if p = 41 then (105/104 : ℚ) else
  if p = 47 then (300/299 : ℚ) else
  if p = 127 then (64/63 : ℚ) else
  1

private lemma bounds (p : ℕ) (hp : 3 < p) : A p ≤ weight p ∧ weight p ≤ B p := by
  by_cases h11 : p = 11
  · subst p
    decide +kernel
  by_cases h5 : p = 5
  · subst p
    decide +kernel
  simp [weight, *, show A p ≤ B p from one_add_le_B (by omega)]
private lemma unitBound (p : ℕ) : 1 ≤ adjust p := by
  by_cases h31 : p = 31
  · subst p
    norm_num [adjust]
  by_cases h127 : p = 127
  · subst p
    norm_num [adjust]
  by_cases h5 : p = 5
  · subst p
    norm_num [adjust]
  by_cases h11 : p = 11
  · subst p
    norm_num [adjust]
  by_cases h17 : p = 17
  · subst p
    norm_num [adjust]
  by_cases h29 : p = 29
  · subst p
    norm_num [adjust]
  by_cases h41 : p = 41
  · subst p
    norm_num [adjust]
  by_cases h47 : p = 47
  · subst p
    norm_num [adjust]
  simp [adjust, *]
set_option maxRecDepth 3000 in
private def cert : Certificate T {7} where
  rate := by norm_num [T]
  w := weight
  d := adjust
  S := {31,127,5,11,17,29,41,47}
  bounds := bounds
  unit := unitBound
  support := by
    intro p h
    simp only [mem_insert, mem_singleton, not_or] at h
    simp [adjust, *]
  step := by
    intro c p hcb hpb hex hc hp hpr hd hdouble h3
    by_cases h11 : c = 11
    · subst c
      exact checkStep (cutoff := 43) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h5 : c = 5
    · subst c
      exact checkStep (cutoff := 19) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    have he : weight c = B c := by simp [weight, *]
    rw [he]
    exact (mul_le_mul_of_nonneg_left (bounds p hp).2 (by unfold A; positivity)).trans (B_step (by omega) hdouble)
  charged := by
    intro p hb he hp hbig hd
    by_cases h : 51 ≤ p
    · exact largeCharge (by decide) (by norm_num [T]) (by norm_num [B,T]) h hd (bounds p hbig).2 (unitBound p)
    have small : ∀ q : Fin 51, q.val ∉ ({7}:Finset ℕ) → q.val ∉ ({23,137,547}:Finset ℕ) → q.val.Prime → 3 < q.val → 3 ∣ q.val+1 → weight q.val ≤ adjust q.val * T^cost q.val := by decide +kernel
    exact small ⟨p,by omega⟩ hb he hp hbig hd
  mers := by
    intro p hb hs
    rcases hs with rfl | rfl | rfl <;> first | norm_num [weight, B, adjust] <;> done | exact False.elim (hb (by decide))
  cap := by decide +kernel
end Omit7

namespace Omit11
private def T : ℚ := 26/25
private def weight (p : ℕ) : ℚ :=
  if p = 5 then (16471/12500 : ℚ) else
  if p = 7 then (4983/4000 : ℚ) else
  if p = 13 then (109003/100000 : ℚ) else
  if p = 17 then (107693/100000 : ℚ) else
  if p = 19 then (54903/50000 : ℚ) else
  if p = 29 then (103897/100000 : ℚ) else
  if p = 31 then (105351/100000 : ℚ) else
  if p = 37 then (20863/20000 : ℚ) else
  if p = 41 then (12963/12500 : ℚ) else
  if p = 61 then (51029/50000 : ℚ) else
  if p = 67 then (10171/10000 : ℚ) else
  if p = 73 then (101569/100000 : ℚ) else
  if p = 103 then (101217/100000 : ℚ) else
  if p = 127 then (100901/100000 : ℚ) else
  B p

private def adjust (p : ℕ) : ℚ :=
  if p = 5 then (1267/1000 : ℚ) else
  if p = 7 then (4983/4000 : ℚ) else
  if p = 31 then (105351/100000 : ℚ) else
  if p = 47 then (300/299 : ℚ) else
  if p = 127 then (100901/100000 : ℚ) else
  1

private lemma bounds (p : ℕ) (hp : 3 < p) : A p ≤ weight p ∧ weight p ≤ B p := by
  by_cases h127 : p = 127
  · subst p
    decide +kernel
  by_cases h103 : p = 103
  · subst p
    decide +kernel
  by_cases h73 : p = 73
  · subst p
    decide +kernel
  by_cases h67 : p = 67
  · subst p
    decide +kernel
  by_cases h61 : p = 61
  · subst p
    decide +kernel
  by_cases h41 : p = 41
  · subst p
    decide +kernel
  by_cases h37 : p = 37
  · subst p
    decide +kernel
  by_cases h31 : p = 31
  · subst p
    decide +kernel
  by_cases h29 : p = 29
  · subst p
    decide +kernel
  by_cases h19 : p = 19
  · subst p
    decide +kernel
  by_cases h17 : p = 17
  · subst p
    decide +kernel
  by_cases h13 : p = 13
  · subst p
    decide +kernel
  by_cases h7 : p = 7
  · subst p
    decide +kernel
  by_cases h5 : p = 5
  · subst p
    decide +kernel
  simp [weight, *, show A p ≤ B p from one_add_le_B (by omega)]
private lemma unitBound (p : ℕ) : 1 ≤ adjust p := by
  by_cases h7 : p = 7
  · subst p
    norm_num [adjust]
  by_cases h31 : p = 31
  · subst p
    norm_num [adjust]
  by_cases h127 : p = 127
  · subst p
    norm_num [adjust]
  by_cases h5 : p = 5
  · subst p
    norm_num [adjust]
  by_cases h47 : p = 47
  · subst p
    norm_num [adjust]
  simp [adjust, *]
set_option maxRecDepth 3000 in
private def cert : Certificate T {11} where
  rate := by norm_num [T]
  w := weight
  d := adjust
  S := {7,31,127,5,47}
  bounds := bounds
  unit := unitBound
  support := by
    intro p h
    simp only [mem_insert, mem_singleton, not_or] at h
    simp [adjust, *]
  step := by
    intro c p hcb hpb hex hc hp hpr hd hdouble h3
    by_cases h127 : c = 127
    · subst c
      exact checkStep (cutoff := 1776) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h103 : c = 103
    · subst c
      exact checkStep (cutoff := 822) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h73 : c = 73
    · subst c
      exact checkStep (cutoff := 1020) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h67 : c = 67
    · subst c
      exact checkStep (cutoff := 935) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h61 : c = 61
    · subst c
      exact checkStep (cutoff := 487) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h41 : c = 41
    · subst c
      exact checkStep (cutoff := 163) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h37 : c = 37
    · subst c
      exact checkStep (cutoff := 129) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h31 : c = 31
    · subst c
      exact checkStep (cutoff := 99) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h29 : c = 29
    · subst c
      exact checkStep (cutoff := 463) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h19 : c = 19
    · subst c
      exact checkStep (cutoff := 48) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h17 : c = 17
    · subst c
      exact checkStep (cutoff := 118) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h13 : c = 13
    · subst c
      exact checkStep (cutoff := 166) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h7 : c = 7
    · subst c
      exact checkStep (cutoff := 24) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h5 : c = 5
    · subst c
      exact checkStep (cutoff := 22) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    have he : weight c = B c := by simp [weight, *]
    rw [he]
    exact (mul_le_mul_of_nonneg_left (bounds p hp).2 (by unfold A; positivity)).trans (B_step (by omega) hdouble)
  charged := by
    intro p hb he hp hbig hd
    by_cases h : 51 ≤ p
    · exact largeCharge (by decide) (by norm_num [T]) (by norm_num [B,T]) h hd (bounds p hbig).2 (unitBound p)
    have small : ∀ q : Fin 51, q.val ∉ ({11}:Finset ℕ) → q.val ∉ ({23,137,547}:Finset ℕ) → q.val.Prime → 3 < q.val → 3 ∣ q.val+1 → weight q.val ≤ adjust q.val * T^cost q.val := by decide +kernel
    exact small ⟨p,by omega⟩ hb he hp hbig hd
  mers := by
    intro p hb hs
    rcases hs with rfl | rfl | rfl <;> first | norm_num [weight, B, adjust] <;> done | exact False.elim (hb (by decide))
  cap := by decide +kernel
end Omit11

namespace Omit13
private def T : ℚ := 26/25
private def weight (p : ℕ) : ℚ :=
  if p = 5 then (16471/12500 : ℚ) else
  if p = 7 then (58107/50000 : ℚ) else
  if p = 11 then (112001/100000 : ℚ) else
  if p = 17 then (107693/100000 : ℚ) else
  if p = 19 then (54903/50000 : ℚ) else
  if p = 29 then (103897/100000 : ℚ) else
  if p = 31 then (105187/100000 : ℚ) else
  if p = 37 then (20863/20000 : ℚ) else
  if p = 41 then (12963/12500 : ℚ) else
  if p = 43 then (102667/100000 : ℚ) else
  if p = 47 then (128/125 : ℚ) else
  if p = 61 then (101899/100000 : ℚ) else
  if p = 67 then (10171/10000 : ℚ) else
  if p = 73 then (101569/100000 : ℚ) else
  if p = 97 then (101687/100000 : ℚ) else
  if p = 127 then (100901/100000 : ℚ) else
  if p = 193 then (100649/100000 : ℚ) else
  if p = 487 then (20051/20000 : ℚ) else
  B p

private def adjust (p : ℕ) : ℚ :=
  if p = 5 then (1267/1000 : ℚ) else
  if p = 7 then (58107/50000 : ℚ) else
  if p = 11 then (112001/104000 : ℚ) else
  if p = 31 then (105187/100000 : ℚ) else
  if p = 127 then (100901/100000 : ℚ) else
  1

private lemma bounds (p : ℕ) (hp : 3 < p) : A p ≤ weight p ∧ weight p ≤ B p := by
  by_cases h487 : p = 487
  · subst p
    decide +kernel
  by_cases h193 : p = 193
  · subst p
    decide +kernel
  by_cases h127 : p = 127
  · subst p
    decide +kernel
  by_cases h97 : p = 97
  · subst p
    decide +kernel
  by_cases h73 : p = 73
  · subst p
    decide +kernel
  by_cases h67 : p = 67
  · subst p
    decide +kernel
  by_cases h61 : p = 61
  · subst p
    decide +kernel
  by_cases h47 : p = 47
  · subst p
    decide +kernel
  by_cases h43 : p = 43
  · subst p
    decide +kernel
  by_cases h41 : p = 41
  · subst p
    decide +kernel
  by_cases h37 : p = 37
  · subst p
    decide +kernel
  by_cases h31 : p = 31
  · subst p
    decide +kernel
  by_cases h29 : p = 29
  · subst p
    decide +kernel
  by_cases h19 : p = 19
  · subst p
    decide +kernel
  by_cases h17 : p = 17
  · subst p
    decide +kernel
  by_cases h11 : p = 11
  · subst p
    decide +kernel
  by_cases h7 : p = 7
  · subst p
    decide +kernel
  by_cases h5 : p = 5
  · subst p
    decide +kernel
  simp [weight, *, show A p ≤ B p from one_add_le_B (by omega)]
private lemma unitBound (p : ℕ) : 1 ≤ adjust p := by
  by_cases h7 : p = 7
  · subst p
    norm_num [adjust]
  by_cases h31 : p = 31
  · subst p
    norm_num [adjust]
  by_cases h127 : p = 127
  · subst p
    norm_num [adjust]
  by_cases h5 : p = 5
  · subst p
    norm_num [adjust]
  by_cases h11 : p = 11
  · subst p
    norm_num [adjust]
  simp [adjust, *]
set_option maxRecDepth 3000 in
private def cert : Certificate T {13} where
  rate := by norm_num [T]
  w := weight
  d := adjust
  S := {7,31,127,5,11}
  bounds := bounds
  unit := unitBound
  support := by
    intro p h
    simp only [mem_insert, mem_singleton, not_or] at h
    simp [adjust, *]
  step := by
    intro c p hcb hpb hex hc hp hpr hd hdouble h3
    by_cases h487 : c = 487
    · subst c
      exact checkStep (cutoff := 4037) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h193 : c = 193
    · subst c
      exact checkStep (cutoff := 1538) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h127 : c = 127
    · subst c
      exact checkStep (cutoff := 1776) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h97 : c = 97
    · subst c
      exact checkStep (cutoff := 309) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h73 : c = 73
    · subst c
      exact checkStep (cutoff := 1020) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h67 : c = 67
    · subst c
      exact checkStep (cutoff := 935) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h61 : c = 61
    · subst c
      exact checkStep (cutoff := 784) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h47 : c = 47
    · subst c
      exact checkStep (cutoff := 751) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h43 : c = 43
    · subst c
      exact checkStep (cutoff := 601) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h41 : c = 41
    · subst c
      exact checkStep (cutoff := 163) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h37 : c = 37
    · subst c
      exact checkStep (cutoff := 129) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h31 : c = 31
    · subst c
      exact checkStep (cutoff := 107) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h29 : c = 29
    · subst c
      exact checkStep (cutoff := 463) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h19 : c = 19
    · subst c
      exact checkStep (cutoff := 48) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h17 : c = 17
    · subst c
      exact checkStep (cutoff := 118) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h11 : c = 11
    · subst c
      exact checkStep (cutoff := 76) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h7 : c = 7
    · subst c
      exact checkStep (cutoff := 120) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h5 : c = 5
    · subst c
      exact checkStep (cutoff := 22) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    have he : weight c = B c := by simp [weight, *]
    rw [he]
    exact (mul_le_mul_of_nonneg_left (bounds p hp).2 (by unfold A; positivity)).trans (B_step (by omega) hdouble)
  charged := by
    intro p hb he hp hbig hd
    by_cases h : 51 ≤ p
    · exact largeCharge (by decide) (by norm_num [T]) (by norm_num [B,T]) h hd (bounds p hbig).2 (unitBound p)
    have small : ∀ q : Fin 51, q.val ∉ ({13}:Finset ℕ) → q.val ∉ ({23,137,547}:Finset ℕ) → q.val.Prime → 3 < q.val → 3 ∣ q.val+1 → weight q.val ≤ adjust q.val * T^cost q.val := by decide +kernel
    exact small ⟨p,by omega⟩ hb he hp hbig hd
  mers := by
    intro p hb hs
    rcases hs with rfl | rfl | rfl <;> first | norm_num [weight, B, adjust] <;> done | exact False.elim (hb (by decide))
  cap := by decide +kernel
end Omit13

namespace Omit19
private def T : ℚ := 26/25
private def weight (p : ℕ) : ℚ :=
  if p = 5 then (122783/100000 : ℚ) else
  if p = 7 then (4983/4000 : ℚ) else
  if p = 11 then (112001/100000 : ℚ) else
  if p = 13 then (109003/100000 : ℚ) else
  if p = 17 then (107693/100000 : ℚ) else
  if p = 29 then (103897/100000 : ℚ) else
  if p = 31 then (105351/100000 : ℚ) else
  if p = 41 then (12963/12500 : ℚ) else
  if p = 43 then (102667/100000 : ℚ) else
  if p = 47 then (128/125 : ℚ) else
  if p = 61 then (51029/50000 : ℚ) else
  if p = 67 then (10171/10000 : ℚ) else
  if p = 79 then (102319/100000 : ℚ) else
  if p = 103 then (101217/100000 : ℚ) else
  if p = 127 then (100901/100000 : ℚ) else
  if p = 157 then (1263/1250 : ℚ) else
  if p = 313 then (251/250 : ℚ) else
  B p

private def adjust (p : ℕ) : ℚ :=
  if p = 5 then (122783/104000 : ℚ) else
  if p = 7 then (4983/4000 : ℚ) else
  if p = 11 then (112001/104000 : ℚ) else
  if p = 31 then (105351/100000 : ℚ) else
  if p = 127 then (100901/100000 : ℚ) else
  1

private lemma bounds (p : ℕ) (hp : 3 < p) : A p ≤ weight p ∧ weight p ≤ B p := by
  by_cases h313 : p = 313
  · subst p
    decide +kernel
  by_cases h157 : p = 157
  · subst p
    decide +kernel
  by_cases h127 : p = 127
  · subst p
    decide +kernel
  by_cases h103 : p = 103
  · subst p
    decide +kernel
  by_cases h79 : p = 79
  · subst p
    decide +kernel
  by_cases h67 : p = 67
  · subst p
    decide +kernel
  by_cases h61 : p = 61
  · subst p
    decide +kernel
  by_cases h47 : p = 47
  · subst p
    decide +kernel
  by_cases h43 : p = 43
  · subst p
    decide +kernel
  by_cases h41 : p = 41
  · subst p
    decide +kernel
  by_cases h31 : p = 31
  · subst p
    decide +kernel
  by_cases h29 : p = 29
  · subst p
    decide +kernel
  by_cases h17 : p = 17
  · subst p
    decide +kernel
  by_cases h13 : p = 13
  · subst p
    decide +kernel
  by_cases h11 : p = 11
  · subst p
    decide +kernel
  by_cases h7 : p = 7
  · subst p
    decide +kernel
  by_cases h5 : p = 5
  · subst p
    decide +kernel
  simp [weight, *, show A p ≤ B p from one_add_le_B (by omega)]
private lemma unitBound (p : ℕ) : 1 ≤ adjust p := by
  by_cases h7 : p = 7
  · subst p
    norm_num [adjust]
  by_cases h31 : p = 31
  · subst p
    norm_num [adjust]
  by_cases h127 : p = 127
  · subst p
    norm_num [adjust]
  by_cases h5 : p = 5
  · subst p
    norm_num [adjust]
  by_cases h11 : p = 11
  · subst p
    norm_num [adjust]
  simp [adjust, *]
set_option maxRecDepth 3000 in
private def cert : Certificate T {19} where
  rate := by norm_num [T]
  w := weight
  d := adjust
  S := {7,31,127,5,11}
  bounds := bounds
  unit := unitBound
  support := by
    intro p h
    simp only [mem_insert, mem_singleton, not_or] at h
    simp [adjust, *]
  step := by
    intro c p hcb hpb hex hc hp hpr hd hdouble h3
    by_cases h313 : c = 313
    · subst c
      exact checkStep (cutoff := 2494) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h157 : c = 157
    · subst c
      exact checkStep (cutoff := 501) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h127 : c = 127
    · subst c
      exact checkStep (cutoff := 1776) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h103 : c = 103
    · subst c
      exact checkStep (cutoff := 822) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h79 : c = 79
    · subst c
      exact checkStep (cutoff := 194) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h67 : c = 67
    · subst c
      exact checkStep (cutoff := 935) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h61 : c = 61
    · subst c
      exact checkStep (cutoff := 487) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h47 : c = 47
    · subst c
      exact checkStep (cutoff := 751) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h43 : c = 43
    · subst c
      exact checkStep (cutoff := 601) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h41 : c = 41
    · subst c
      exact checkStep (cutoff := 163) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h31 : c = 31
    · subst c
      exact checkStep (cutoff := 99) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h29 : c = 29
    · subst c
      exact checkStep (cutoff := 463) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h17 : c = 17
    · subst c
      exact checkStep (cutoff := 118) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h13 : c = 13
    · subst c
      exact checkStep (cutoff := 166) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h11 : c = 11
    · subst c
      exact checkStep (cutoff := 76) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h7 : c = 7
    · subst c
      exact checkStep (cutoff := 24) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h5 : c = 5
    · subst c
      exact checkStep (cutoff := 88) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    have he : weight c = B c := by simp [weight, *]
    rw [he]
    exact (mul_le_mul_of_nonneg_left (bounds p hp).2 (by unfold A; positivity)).trans (B_step (by omega) hdouble)
  charged := by
    intro p hb he hp hbig hd
    by_cases h : 51 ≤ p
    · exact largeCharge (by decide) (by norm_num [T]) (by norm_num [B,T]) h hd (bounds p hbig).2 (unitBound p)
    have small : ∀ q : Fin 51, q.val ∉ ({19}:Finset ℕ) → q.val ∉ ({23,137,547}:Finset ℕ) → q.val.Prime → 3 < q.val → 3 ∣ q.val+1 → weight q.val ≤ adjust q.val * T^cost q.val := by decide +kernel
    exact small ⟨p,by omega⟩ hb he hp hbig hd
  mers := by
    intro p hb hs
    rcases hs with rfl | rfl | rfl <;> first | norm_num [weight, B, adjust] <;> done | exact False.elim (hb (by decide))
  cap := by decide +kernel
end Omit19

namespace Omit31
private def T : ℚ := 51/50
private def weight (p : ℕ) : ℚ :=
  if p = 5 then (65851/50000 : ℚ) else
  if p = 7 then (62243/50000 : ℚ) else
  if p = 11 then (112001/100000 : ℚ) else
  if p = 13 then (4357/4000 : ℚ) else
  if p = 19 then (109751/100000 : ℚ) else
  if p = 37 then (104263/100000 : ℚ) else
  if p = 43 then (102667/100000 : ℚ) else
  if p = 47 then (51163/50000 : ℚ) else
  if p = 59 then (25463/25000 : ℚ) else
  if p = 73 then (101519/100000 : ℚ) else
  if p = 83 then (101819/100000 : ℚ) else
  if p = 103 then (12643/12500 : ℚ) else
  if p = 127 then (100901/100000 : ℚ) else
  if p = 751 then (100183/100000 : ℚ) else
  if p = 823 then (100171/100000 : ℚ) else
  if p = 1021 then (100147/100000 : ℚ) else
  B p

private def adjust (p : ℕ) : ℚ :=
  if p = 5 then (65851/51000 : ℚ) else
  if p = 7 then (62243/50000 : ℚ) else
  if p = 11 then (112001/102000 : ℚ) else
  if p = 47 then (51163/51000 : ℚ) else
  if p = 127 then (100901/100000 : ℚ) else
  1

private lemma bounds (p : ℕ) (hp : 3 < p) : A p ≤ weight p ∧ weight p ≤ B p := by
  by_cases h1021 : p = 1021
  · subst p
    decide +kernel
  by_cases h823 : p = 823
  · subst p
    decide +kernel
  by_cases h751 : p = 751
  · subst p
    decide +kernel
  by_cases h127 : p = 127
  · subst p
    decide +kernel
  by_cases h103 : p = 103
  · subst p
    decide +kernel
  by_cases h83 : p = 83
  · subst p
    decide +kernel
  by_cases h73 : p = 73
  · subst p
    decide +kernel
  by_cases h59 : p = 59
  · subst p
    decide +kernel
  by_cases h47 : p = 47
  · subst p
    decide +kernel
  by_cases h43 : p = 43
  · subst p
    decide +kernel
  by_cases h37 : p = 37
  · subst p
    decide +kernel
  by_cases h19 : p = 19
  · subst p
    decide +kernel
  by_cases h13 : p = 13
  · subst p
    decide +kernel
  by_cases h11 : p = 11
  · subst p
    decide +kernel
  by_cases h7 : p = 7
  · subst p
    decide +kernel
  by_cases h5 : p = 5
  · subst p
    decide +kernel
  simp [weight, *, show A p ≤ B p from one_add_le_B (by omega)]
private lemma unitBound (p : ℕ) : 1 ≤ adjust p := by
  by_cases h7 : p = 7
  · subst p
    norm_num [adjust]
  by_cases h127 : p = 127
  · subst p
    norm_num [adjust]
  by_cases h5 : p = 5
  · subst p
    norm_num [adjust]
  by_cases h11 : p = 11
  · subst p
    norm_num [adjust]
  by_cases h47 : p = 47
  · subst p
    norm_num [adjust]
  simp [adjust, *]
set_option maxRecDepth 3000 in
private def cert : Certificate T {31,17,29,41} where
  rate := by norm_num [T]
  w := weight
  d := adjust
  S := {7,127,5,11,47}
  bounds := bounds
  unit := unitBound
  support := by
    intro p h
    simp only [mem_insert, mem_singleton, not_or] at h
    simp [adjust, *]
  step := by
    intro c p hcb hpb hex hc hp hpr hd hdouble h3
    by_cases h1021 : c = 1021
    · subst c
      exact checkStep (cutoff := 4082) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h823 : c = 823
    · subst c
      exact checkStep (cutoff := 4047) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h751 : c = 751
    · subst c
      exact checkStep (cutoff := 4019) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h127 : c = 127
    · subst c
      exact checkStep (cutoff := 1776) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h103 : c = 103
    · subst c
      exact checkStep (cutoff := 1168) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h83 : c = 83
    · subst c
      exact checkStep (cutoff := 331) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h73 : c = 73
    · subst c
      exact checkStep (cutoff := 1361) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h59 : c = 59
    · subst c
      exact checkStep (cutoff := 1296) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h47 : c = 47
    · subst c
      exact checkStep (cutoff := 1031) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h43 : c = 43
    · subst c
      exact checkStep (cutoff := 601) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h37 : c = 37
    · subst c
      exact checkStep (cutoff := 133) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h19 : c = 19
    · subst c
      exact checkStep (cutoff := 48) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h13 : c = 13
    · subst c
      exact checkStep (cutoff := 176) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h11 : c = 11
    · subst c
      exact checkStep (cutoff := 76) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h7 : c = 7
    · subst c
      exact checkStep (cutoff := 24) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h5 : c = 5
    · subst c
      exact checkStep (cutoff := 22) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    have he : weight c = B c := by simp [weight, *]
    rw [he]
    exact (mul_le_mul_of_nonneg_left (bounds p hp).2 (by unfold A; positivity)).trans (B_step (by omega) hdouble)
  charged := by
    intro p hb he hp hbig hd
    by_cases h : 101 ≤ p
    · exact largeCharge (by decide) (by norm_num [T]) (by norm_num [B,T]) h hd (bounds p hbig).2 (unitBound p)
    have small : ∀ q : Fin 101, q.val ∉ ({31,17,29,41}:Finset ℕ) → q.val ∉ ({23,137,547}:Finset ℕ) → q.val.Prime → 3 < q.val → 3 ∣ q.val+1 → weight q.val ≤ adjust q.val * T^cost q.val := by decide +kernel
    exact small ⟨p,by omega⟩ hb he hp hbig hd
  mers := by
    intro p hb hs
    rcases hs with rfl | rfl | rfl <;> first | norm_num [weight, B, adjust] <;> done | exact False.elim (hb (by decide))
  cap := by decide +kernel
end Omit31

namespace Omit37
private def T : ℚ := 51/50
private def weight (p : ℕ) : ℚ :=
  if p = 5 then (5091/4000 : ℚ) else
  if p = 7 then (62243/50000 : ℚ) else
  if p = 11 then (55097/50000 : ℚ) else
  if p = 13 then (4357/4000 : ℚ) else
  if p = 19 then (53031/50000 : ℚ) else
  if p = 31 then (105187/100000 : ℚ) else
  if p = 47 then (20463/20000 : ℚ) else
  if p = 59 then (25463/25000 : ℚ) else
  if p = 61 then (101899/100000 : ℚ) else
  if p = 83 then (101819/100000 : ℚ) else
  if p = 103 then (12643/12500 : ℚ) else
  if p = 109 then (101011/100000 : ℚ) else
  if p = 127 then (100901/100000 : ℚ) else
  if p = 151 then (50379/50000 : ℚ) else
  if p = 487 then (20051/20000 : ℚ) else
  if p = 751 then (100183/100000 : ℚ) else
  if p = 823 then (100171/100000 : ℚ) else
  if p = 1033 then (50073/50000 : ℚ) else
  B p

private def adjust (p : ℕ) : ℚ :=
  if p = 5 then (1697/1360 : ℚ) else
  if p = 7 then (62243/50000 : ℚ) else
  if p = 11 then (3241/3000 : ℚ) else
  if p = 31 then (105187/100000 : ℚ) else
  if p = 47 then (6821/6800 : ℚ) else
  if p = 127 then (100901/100000 : ℚ) else
  1

private lemma bounds (p : ℕ) (hp : 3 < p) : A p ≤ weight p ∧ weight p ≤ B p := by
  by_cases h1033 : p = 1033
  · subst p
    decide +kernel
  by_cases h823 : p = 823
  · subst p
    decide +kernel
  by_cases h751 : p = 751
  · subst p
    decide +kernel
  by_cases h487 : p = 487
  · subst p
    decide +kernel
  by_cases h151 : p = 151
  · subst p
    decide +kernel
  by_cases h127 : p = 127
  · subst p
    decide +kernel
  by_cases h109 : p = 109
  · subst p
    decide +kernel
  by_cases h103 : p = 103
  · subst p
    decide +kernel
  by_cases h83 : p = 83
  · subst p
    decide +kernel
  by_cases h61 : p = 61
  · subst p
    decide +kernel
  by_cases h59 : p = 59
  · subst p
    decide +kernel
  by_cases h47 : p = 47
  · subst p
    decide +kernel
  by_cases h31 : p = 31
  · subst p
    decide +kernel
  by_cases h19 : p = 19
  · subst p
    decide +kernel
  by_cases h13 : p = 13
  · subst p
    decide +kernel
  by_cases h11 : p = 11
  · subst p
    decide +kernel
  by_cases h7 : p = 7
  · subst p
    decide +kernel
  by_cases h5 : p = 5
  · subst p
    decide +kernel
  simp [weight, *, show A p ≤ B p from one_add_le_B (by omega)]
private lemma unitBound (p : ℕ) : 1 ≤ adjust p := by
  by_cases h7 : p = 7
  · subst p
    norm_num [adjust]
  by_cases h31 : p = 31
  · subst p
    norm_num [adjust]
  by_cases h127 : p = 127
  · subst p
    norm_num [adjust]
  by_cases h5 : p = 5
  · subst p
    norm_num [adjust]
  by_cases h11 : p = 11
  · subst p
    norm_num [adjust]
  by_cases h47 : p = 47
  · subst p
    norm_num [adjust]
  simp [adjust, *]
set_option maxRecDepth 3000 in
private def cert : Certificate T {37,43,17,29,41} where
  rate := by norm_num [T]
  w := weight
  d := adjust
  S := {7,31,127,5,11,47}
  bounds := bounds
  unit := unitBound
  support := by
    intro p h
    simp only [mem_insert, mem_singleton, not_or] at h
    simp [adjust, *]
  step := by
    intro c p hcb hpb hex hc hp hpr hd hdouble h3
    by_cases h1033 : c = 1033
    · subst c
      exact checkStep (cutoff := 4071) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h823 : c = 823
    · subst c
      exact checkStep (cutoff := 4047) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h751 : c = 751
    · subst c
      exact checkStep (cutoff := 4019) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h487 : c = 487
    · subst c
      exact checkStep (cutoff := 4037) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h151 : c = 151
    · subst c
      exact checkStep (cutoff := 2104) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h127 : c = 127
    · subst c
      exact checkStep (cutoff := 1776) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h109 : c = 109
    · subst c
      exact checkStep (cutoff := 2159) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h103 : c = 103
    · subst c
      exact checkStep (cutoff := 1168) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h83 : c = 83
    · subst c
      exact checkStep (cutoff := 331) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h61 : c = 61
    · subst c
      exact checkStep (cutoff := 784) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h59 : c = 59
    · subst c
      exact checkStep (cutoff := 1296) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h47 : c = 47
    · subst c
      exact checkStep (cutoff := 1092) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h31 : c = 31
    · subst c
      exact checkStep (cutoff := 107) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h19 : c = 19
    · subst c
      exact checkStep (cutoff := 265) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h13 : c = 13
    · subst c
      exact checkStep (cutoff := 176) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h11 : c = 11
    · subst c
      exact checkStep (cutoff := 199) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h7 : c = 7
    · subst c
      exact checkStep (cutoff := 24) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    by_cases h5 : c = 5
    · subst c
      exact checkStep (cutoff := 34) hc hp hpb hex hpr hd h3 (bounds _ hp).2 (by decide) (by decide +kernel) (by decide +kernel)
    have he : weight c = B c := by simp [weight, *]
    rw [he]
    exact (mul_le_mul_of_nonneg_left (bounds p hp).2 (by unfold A; positivity)).trans (B_step (by omega) hdouble)
  charged := by
    intro p hb he hp hbig hd
    by_cases h : 101 ≤ p
    · exact largeCharge (by decide) (by norm_num [T]) (by norm_num [B,T]) h hd (bounds p hbig).2 (unitBound p)
    have small : ∀ q : Fin 101, q.val ∉ ({37,43,17,29,41}:Finset ℕ) → q.val ∉ ({23,137,547}:Finset ℕ) → q.val.Prime → 3 < q.val → 3 ∣ q.val+1 → weight q.val ≤ adjust q.val * T^cost q.val := by decide +kernel
    exact small ⟨p,by omega⟩ hb he hp hbig hd
  mers := by
    intro p hb hs
    rcases hs with rfl | rfl | rfl <;> first | norm_num [weight, B, adjust] <;> done | exact False.elim (hb (by decide))
  cap := by decide +kernel
end Omit37

end Prefix1052
open Prefix1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R2.H1 := by
  intro a P _ hbig hP E floor hmod
  have C := contextOf hbig hP E floor hmod
  have h5 : 5 ∈ P := by
    by_contra h
    apply exclude Omit5.cert C
    simpa using h
  have h7 : 7 ∈ P := by
    by_contra h
    apply exclude Omit7.cert C
    simpa using h
  have h11 : 11 ∈ P := by
    by_contra h
    apply exclude Omit11.cert C
    simpa using h
  have h13 : 13 ∈ P := by
    by_contra h
    apply exclude Omit13.cert C
    simpa using h
  have h19 : 19 ∈ P := by
    by_contra h
    apply exclude Omit19.cert C
    simpa using h

  have n17 : 17 ∉ P := by
    intro h17
    obtain ⟨r,hr,hrbig,hcost⟩ := C.reserve
    let S : Finset ℕ := {5,11,17}
    have hs : S ⊆ P := by
      intro x hx
      simp only [S,mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hsub : insert r S ⊆ P := insert_subset hr hs
    have hn : r ∉ S := by simp only [S,mem_insert,mem_singleton]; omega
    have h := sum_le_sum_of_subset_of_nonneg (f := cost) hsub (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert hn, show ∑ q ∈ S, cost q = 4 by dsimp only [S]; decide +kernel] at h
    have := C.budget
    omega
  have n29 : 29 ∉ P := by
    intro h
    have := C.uniqueParent 5 h5 19 h19 29 h (by decide) (by decide)
    omega
  have n41 : 41 ∉ P := by
    intro h
    have := C.uniqueParent 7 h7 13 h13 41 h (by decide) (by decide)
    omega
  have h31 : 31 ∈ P := by
    by_contra hn
    apply exclude Omit31.cert C
    intro p hp
    simp only [mem_insert,mem_singleton]
    rintro (rfl | rfl | rfl | rfl) <;> contradiction
  have fin : ∀ p : Fin 44, p.val.Prime → 3 < p.val → p.val ≠ 17 → p.val ≠ 23 →
      p.val ≠ 29 → p.val ≠ 41 → p.val ∈ ({5,7,11,13,19,31,37,43} : Finset ℕ) := by decide
  have small (p) (hp : p ∈ P) (hlt : p < 44) : p ∈ ({5,7,11,13,19,31,37,43} : Finset ℕ) := by
    have n23 : p ≠ 23 := by rintro rfl; exact (hP 23 hp).2.2 (by decide)
    exact fin ⟨p,hlt⟩ (hP p hp).1 (hP p hp).2.1 (fun h => n17 (h ▸ hp)) n23
      (fun h => n29 (h ▸ hp)) (fun h => n41 (h ▸ hp))
  by_cases h37 : 37 ∈ P
  · refine ⟨37, by decide, ?_, ?_⟩
    · intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro p hp hlt
      have h := small p hp (by omega)
      simp only [mem_insert,mem_singleton] at h ⊢
      omega
  · have h43 : 43 ∈ P := by
      by_contra hn
      apply exclude Omit37.cert C
      intro p hp
      simp only [mem_insert,mem_singleton]
      rintro (rfl | rfl | rfl | rfl | rfl) <;> contradiction
    refine ⟨43, by decide, ?_, ?_⟩
    · intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro p hp hlt
      have h := small p hp (by omega)
      have hn : p ≠ 37 := fun h => h37 (h ▸ hp)
      simp only [mem_insert,mem_singleton] at h ⊢
      omega
