import OMAStatements.S_oeis_a065204
/- References:
Vladeta Jovovic, OEIS A065204, 2001, https://oeis.org/A065204
Jeffrey C. Lagarias, Eric M. Rains and N. J. A. Sloane, The EKG Sequence, 2002, Lemma 2.1, https://arxiv.org/abs/math/0204011
Piotr Hofman and Marcin Pilipczuk, A Few New Facts about the EKG Sequence, 2008, Lemma 4.5, https://cs.uwaterloo.ca/journals/JIS/VOL11/Hofman/hofman1.html
Peter Graham, Sharp linear bounds for the EKG sequence, 2026, early evens, https://doi.org/10.5281/zenodo.23562177
Pafnuty Chebyshev, Bertrand's postulate, 1852, Mathlib formulation, https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Bertrand.html
-/

namespace OMA.EkgPrimorial

open S_oeis_a065204

private noncomputable abbrev a (i : ℕ) := ekg (i + 1)
private abbrev Used (i x : ℕ) := ∃ j ≤ i, a j = x

private lemma a_zero : a 0 = 1 := rfl
private lemma a_one : a 1 = 2 := rfl

private lemma terms_cons (t : ℕ) : terms (t + 1) = a t :: terms t := by
  cases t with
  | zero => rfl
  | succ t => cases t <;> rfl

private lemma mem_terms (x t : ℕ) : x ∈ terms t ↔ ∃ i < t, a i = x := by
  induction t with
  | zero => simp [terms]
  | succ t ih =>
    rw [terms_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, h⟩)
      · exact ⟨t, by omega, rfl⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      obtain ht | rfl : i < t ∨ i = t := by omega
      · exact Or.inr ⟨i, ht, h⟩
      · exact Or.inl h.symm

private lemma used_iff (i x : ℕ) : x ∈ terms (i + 1) ↔ Used i x := by
  rw [mem_terms]
  simp only [Nat.lt_succ_iff]

private lemma used_mono {i j x : ℕ} (h : i ≤ j) : Used i x → Used j x :=
  fun ⟨k, hk, hx⟩ => ⟨k, hk.trans h, hx⟩

private lemma a_rule (i : ℕ) (hi : 1 ≤ i) (hpos : 1 < a i) :
    let S := {x : ℕ | 0 < x ∧ ¬ Used i x ∧ 1 < Nat.gcd x (a i)}
    a (i + 1) ∈ S ∧ ∀ x ∈ S, a (i + 1) ≤ x := by
  dsimp only
  let S := {x : ℕ | 0 < x ∧ x ∉ terms (i + 1) ∧ 1 < Nat.gcd x (a i)}
  have ha : a (i + 1) = sInf S := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rfl
  let M := ((Finset.range (i + 1)).image a).sup id + 1
  have hM : 0 < M := Nat.succ_pos _
  have hle (j : ℕ) (hj : j ≤ i) : a j < M := by
    apply Nat.lt_succ_of_le
    exact Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)
  have hne : S.Nonempty := by
    refine ⟨a i * M, Nat.mul_pos (by omega) hM, ?_, ?_⟩
    · intro hm
      obtain ⟨j, hj, he⟩ := (used_iff i _).mp hm
      have hlt := hle j hj
      have hge : M ≤ a i * M := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · rwa [Nat.gcd_eq_right (dvd_mul_right _ _)]
  have hs (x : ℕ) : x ∈ S ↔ 0 < x ∧ ¬ Used i x ∧ 1 < Nat.gcd x (a i) := by
    change (0 < x ∧ x ∉ terms (i + 1) ∧ 1 < Nat.gcd x (a i)) ↔ _
    rw [used_iff]
  constructor
  · apply (hs _).mp
    rw [ha]
    exact Nat.sInf_mem hne
  · intro x hx
    rw [ha]
    exact Nat.sInf_le ((hs x).mpr hx)

private lemma a_gt_one (i : ℕ) (hi : 1 ≤ i) : 1 < a i := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hz : i = 0
    · subst i
      change 1 < a 1
      rw [a_one]; decide
    · have h := (a_rule i (by omega) (ih (by omega))).1
      exact h.2.2.trans_le (Nat.gcd_le_left _ h.1)

private lemma a_step (i : ℕ) (hi : 1 ≤ i) :
    (0 < a (i+1) ∧ ¬ Used i (a (i+1)) ∧ 1 < Nat.gcd (a (i+1)) (a i)) ∧
    ∀ x : ℕ, (0 < x ∧ ¬ Used i x ∧ 1 < Nat.gcd x (a i)) → a (i+1) ≤ x :=
  a_rule i hi (a_gt_one i hi)

private lemma shared_prime {x y : ℕ} (h : 1 < Nat.gcd x y) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ y := by
  let p := (Nat.gcd x y).minFac
  have hp := Nat.minFac_prime (by omega : Nat.gcd x y ≠ 1)
  have hd := Nat.minFac_dvd (Nat.gcd x y)
  exact ⟨p, hp, hd.trans (Nat.gcd_dvd_left _ _), hd.trans (Nat.gcd_dvd_right _ _)⟩

private lemma a_le {i d x : ℕ} (hi : 1 ≤ i) (hd : 1 < d)
    (hda : d ∣ a i) (hx : 0 < x) (hdx : d ∣ x) (hu : ¬ Used i x) : a (i + 1) ≤ x :=
  (a_step i hi).2 x ⟨hx, hu, hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx)
    (Nat.dvd_gcd hdx hda))⟩

private lemma used_of_lt {i d x : ℕ} (hi : 1 ≤ i) (hd : 1 < d)
    (hda : d ∣ a i) (hx : 0 < x) (hdx : d ∣ x) (hlt : x < a (i + 1)) : Used i x := by
  by_contra h
  exact (Nat.not_le_of_lt hlt) (a_le hi hd hda hx hdx h)

private lemma a_inj : Function.Injective a := by
  have h (i j : ℕ) (hij : i < j) : a i ≠ a j := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    intro he
    by_cases hk : k = 0
    · obtain rfl : i = 0 := by omega
      subst k
      simp [a_zero, a_one] at he
    · exact (a_step k (by omega)).1.2.1 ⟨i, by omega, he⟩
  intro i j e
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (h i j hij e).elim
  · exact hij
  · exact (h j i hij e.symm).elim

private noncomputable abbrev p (k : ℕ) := Nat.nth Nat.Prime k
private noncomputable abbrev P := primorialFirst

private lemma p_prime (k : ℕ) : (p k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

private lemma p_strict : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma P_succ (k : ℕ) : P (k+1) = P k * p k := Finset.prod_range_succ _ _

private lemma P_pos (k : ℕ) : 0 < P k := by
  induction k with
  | zero => decide
  | succ k ih => rw [P_succ]; exact Nat.mul_pos ih (p_prime k).pos

private lemma prime_index {q : ℕ} (hq : q.Prime) : ∃ i, p i = q :=
  ⟨Nat.count Nat.Prime q, Nat.nth_count hq⟩

private lemma p_dvd_P {j k : ℕ} (h : j < k) : p j ∣ P k :=
  Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr h)

private lemma prime_dvd_P {q k : ℕ} (hq : q.Prime) (hle : q ≤ p k) : q ∣ P (k+1) := by
  obtain ⟨i, rfl⟩ := prime_index hq
  exact p_dvd_P (Nat.lt_succ_of_le (p_strict.le_iff_le.mp hle))

private lemma primeFactors_P (k : ℕ) :
    (P k).primeFactors = (Finset.range k).image p := by
  induction k with
  | zero => simp [primorialFirst]
  | succ k ih =>
    rw [P_succ, Nat.primeFactors_mul (P_pos k).ne' (p_prime k).ne_zero, ih,
      (p_prime k).primeFactors, Finset.range_add_one, Finset.image_insert, Finset.union_comm]; simp

private lemma card_P (k : ℕ) : (P k).primeFactors.card = k := by
  rw [primeFactors_P, Finset.card_image_of_injective _ p_strict.injective, Finset.card_range]

private lemma P_min_prod (k : ℕ) (s : Finset ℕ) (hs : s.card = k)
    (hprime : ∀ q ∈ s, q.Prime) : P k ≤ ∏ q ∈ s, q := by
  induction k generalizing s with
  | zero =>
    rw [Finset.card_eq_zero.mp hs]
    simp [primorialFirst]
  | succ k ih =>
    have hex : ∃ q ∈ s, p k ≤ q := by
      by_contra! h
      have hsub : s ⊆ (Finset.range k).image p := by
        intro q hq
        obtain ⟨i, rfl⟩ := prime_index (hprime q hq)
        exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (p_strict.lt_iff_lt.mp (h (p i) hq)), rfl⟩
      have hc := Finset.card_le_card hsub
      rw [hs, Finset.card_image_of_injective _ p_strict.injective, Finset.card_range] at hc
      omega
    obtain ⟨q, hq, hqk⟩ := hex
    have he : (s.erase q).card = k := by
      rw [Finset.card_erase_of_mem hq, hs]
      omega
    rw [P_succ, ← Finset.prod_erase_mul _ _ hq]
    exact Nat.mul_le_mul (ih _ he (fun r hr => hprime r (Finset.mem_of_mem_erase hr))) hqk

private lemma P_min {x k : ℕ} (hx : 0 < x) (hcard : x.primeFactors.card = k) : P k ≤ x :=
  (P_min_prod k _ hcard (fun _ hq => (Nat.mem_primeFactors.mp hq).1)).trans
    (Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd x))

private lemma P_mul_le {x k q : ℕ} (hx : 0 < x) (hq : q ∈ x.primeFactors)
    (hcard : x.primeFactors.card = k+1) : P k * q ≤ x := by
  have he : (x.primeFactors.erase q).card = k := by
    rw [Finset.card_erase_of_mem hq, hcard]
    omega
  have hle := P_min_prod k _ he (fun r hr => (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hr)).1)
  refine (Nat.mul_le_mul_right q hle).trans ?_
  rw [Finset.prod_erase_mul _ _ hq]
  exact Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd x)

private lemma p_two : p 2 = 5 := by
  have h := Nat.nth_count (p := Nat.Prime) (show Nat.Prime 5 by decide)
  rwa [show Nat.count Nat.Prime 5 = 2 by decide] at h

private lemma p_three : p 3 = 7 := by
  have h := Nat.nth_count (p := Nat.Prime) (show Nat.Prime 7 by decide)
  rwa [show Nat.count Nat.Prime 7 = 3 by decide] at h

private lemma p_four : p 4 = 11 := by
  have h := Nat.nth_count (p := Nat.Prime) (show Nat.Prime 11 by decide)
  rwa [show Nat.count Nat.Prime 11 = 4 by decide] at h

private lemma p_five : p 5 = 13 := by
  have h := Nat.nth_count (p := Nat.Prime) (show Nat.Prime 13 by decide)
  rwa [show Nat.count Nat.Prime 13 = 5 by decide] at h

private lemma P_zero : P 0 = 1 := by simp [primorialFirst]
private lemma P_one : P 1 = 2 := by
  rw [P_succ, P_zero]
  simp [p, Nat.nth_prime_zero_eq_two]
private lemma P_two : P 2 = 6 := by
  rw [P_succ, P_one]
  norm_num [p, Nat.nth_prime_one_eq_three]
private lemma P_three : P 3 = 30 := by rw [P_succ, P_two, p_two]
private lemma P_four : P 4 = 210 := by rw [P_succ, P_three, p_three]
private lemma P_five : P 5 = 2310 := by rw [P_succ, P_four, p_four]

private lemma p_next_le (k : ℕ) : p (k+1) ≤ 2 * p k := by
  obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (p k) (p_prime k).ne_zero
  obtain ⟨i, rfl⟩ := prime_index hq
  exact (p_strict.monotone (Nat.succ_le_of_lt (p_strict.lt_iff_lt.mp hlt))).trans hle

private lemma P_large {k : ℕ} (hk : 5 ≤ k) : p k ^ 3 ≤ P k := by
  induction k, hk using Nat.le_induction with
  | base => rw [p_five, P_five]; decide
  | succ k hk ih =>
    have hp : 13 ≤ p k := p_five ▸ p_strict.monotone hk
    calc
      p (k+1)^3 ≤ (2 * p k)^3 := Nat.pow_le_pow_left (p_next_le k) _
      _ = p k ^ 3 * 8 := by ring
      _ ≤ P k * p k := Nat.mul_le_mul ih (by omega)
      _ = P (k+1) := (P_succ k).symm

private def smallPrimes (p level : ℕ) : Finset ℕ :=
  (Finset.range (Nat.sqrt level + 1)).filter fun q => q.Prime ∧ p < q

private lemma smallPrimes_mem {p level q : ℕ} :
    q ∈ smallPrimes p level ↔ q*q ≤ level ∧ q.Prime ∧ p < q := by
  simp [smallPrimes, Nat.le_sqrt]

private lemma sqrt_eq_of_bounds {x r : ℕ} (hl : r*r ≤ x) (hr : x < (r+1)*(r+1)) :
    Nat.sqrt x = r :=
  le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr hr)) (Nat.le_sqrt.mpr hl)

private lemma enough_multiples (k : ℕ) (hk : 2 ≤ k) :
    ∃ L : ℕ, (smallPrimes (p k) (P (k+1))).card < L ∧
      2 ≤ P k / 2 + 1 - L ∧ L ≤ P k / 2 ∧
      P (k+1) < (p k+2) * (2 * (P k / 2 + 1 - L)) := by
  by_cases h : k < 5
  · interval_cases k
    · rw [p_two, P_two, P_three]
      refine ⟨1, ?_, by decide, by decide, by decide⟩
      rw [smallPrimes, sqrt_eq_of_bounds (x := 30) (r := 5) (by decide) (by decide)]
      decide
    · rw [p_three, P_three, P_four]
      refine ⟨4, ?_, by decide, by decide, by decide⟩
      rw [smallPrimes, sqrt_eq_of_bounds (x := 210) (r := 14) (by decide) (by decide)]
      decide
    · rw [p_four, P_four, P_five]
      refine ⟨12, ?_, by decide, by decide, by decide⟩
      rw [smallPrimes, sqrt_eq_of_bounds (x := 2310) (r := 48) (by decide) (by decide)]
      decide
  · have hk5 : 5 ≤ k := by omega
    let q := p k
    let Q := P k
    let u := Q / q
    have hq : 13 ≤ q := p_five ▸ p_strict.monotone hk5
    have hqpos : 0 < q := by omega
    have hu : q^2 ≤ u := (Nat.le_div_iff_mul_le hqpos).mpr (by
      simpa [pow_succ] using P_large hk5)
    have h169 : 169 ≤ u := (show 13^2 ≤ q^2 from Nat.pow_le_pow_left hq 2).trans hu
    have hQu : u*q ≤ Q := Nat.div_mul_le_self _ _
    have hQu' : Q < (u+1)*q := (Nat.div_lt_iff_lt_mul hqpos).mp (Nat.lt_succ_self _)
    have h2Q : 2 ∣ Q := by
      rw [← Nat.nth_prime_zero_eq_two]
      exact p_dvd_P (by omega : 0 < k)
    have hbound : Q*q < (u+1)*(u+1) := calc
      Q*q < ((u+1)*q)*q := Nat.mul_lt_mul_of_pos_right hQu' hqpos
      _ = (u+1)*(q^2) := by ring
      _ < (u+1)*(u+1) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.succ_pos _)
    refine ⟨u/2+1, ?_, ?_, ?_, ?_⟩
    · have hc : (smallPrimes (p k) (P (k+1))).card ≤ (Finset.range (u/2)).card := by
        apply Finset.card_le_card_of_injOn (fun r => r/2-1)
        · intro r hr
          obtain ⟨hs, _, hqr⟩ := smallPrimes_mem.mp hr
          change q < r at hqr
          rw [P_succ] at hs
          have hrle : r ≤ u := by
            by_contra! hn
            have hmul : (u+1)*(u+1) ≤ r*r :=
              Nat.mul_le_mul (by omega) (by omega)
            exact (not_lt_of_ge (hmul.trans hs)) hbound
          apply Finset.mem_range.mpr
          change r/2-1 < u/2
          omega
        · intro r hr s hs he
          obtain ⟨_, hrp, hrq⟩ := smallPrimes_mem.mp hr
          obtain ⟨_, hsp, hsq⟩ := smallPrimes_mem.mp hs
          have ⟨a, ha⟩ := hrp.odd_of_ne_two (by change q < r at hrq; omega)
          have ⟨b, hb⟩ := hsp.odd_of_ne_two (by change q < s at hsq; omega)
          change r/2-1 = s/2-1 at he
          omega
      simpa using hc
    · change 2 ≤ Q / 2 + 1 - (u/2+1)
      have hmul : u*2 ≤ u*q := Nat.mul_le_mul_left u (by omega)
      omega
    · change u/2+1 ≤ Q/2
      have hmul : u*2 ≤ u*q := Nat.mul_le_mul_left u (by omega)
      omega
    · rw [P_succ]
      change Q*q < (q+2)*(2*(Q/2+1-(u/2+1)))
      have hmul : u*2 ≤ u*q := Nat.mul_le_mul_left u (by omega)
      have harg : Q-u ≤ 2*(Q/2+1-(u/2+1)) := by omega
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_left (q+2) harg)
      have huQ : u ≤ Q := by omega
      have hl : (q+2)*u < 2*Q := calc
        (q+2)*u < (2*q)*u := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        _ = 2*(u*q) := by ring
        _ ≤ 2*Q := Nat.mul_le_mul_left _ hQu
      rw [Nat.mul_sub_left_distrib]
      have hd : (q+2)*Q = Q*q + 2*Q := by ring
      omega

private lemma a_two : a 2 = 4 := by
  have hle : a 2 ≤ 4 := a_le (i := 1) (d := 2) (by decide) (by decide)
    (a_one ▸ dvd_refl 2) (by decide) (by decide) (by
      rintro ⟨j, hj, h⟩
      interval_cases j <;> norm_num [a_zero, a_one] at h)
  have hgt := a_gt_one 2 (by decide)
  have hne : a 2 ≠ 2 := fun h => (by decide : (2 : ℕ) ≠ 1) (a_inj (h.trans a_one.symm))
  have hg := (a_step 1 (by decide)).1.2.2
  change 1 < Nat.gcd (a 2) (a 1) at hg
  rw [a_one] at hg
  interval_cases h : a 2 <;> norm_num [h] at *

private lemma a_three : a 3 = 6 := by
  have hle : a 3 ≤ 6 := a_le (i := 2) (d := 2) (by decide) (by decide)
    (a_two ▸ (show 2 ∣ (4 : ℕ) by decide)) (by decide) (by decide) (by
      rintro ⟨j, hj, h⟩
      interval_cases j <;> norm_num [a_zero, a_one, a_two] at h)
  have hgt := a_gt_one 3 (by decide)
  have hne₂ : a 3 ≠ 2 := fun h => (by decide : (3 : ℕ) ≠ 1) (a_inj (h.trans a_one.symm))
  have hne₄ : a 3 ≠ 4 := fun h => (by decide : (3 : ℕ) ≠ 2) (a_inj (h.trans a_two.symm))
  have hg := (a_step 2 (by decide)).1.2.2
  change 1 < Nat.gcd (a 3) (a 2) at hg
  rw [a_two] at hg
  interval_cases h : a 3 <;> norm_num [h] at *

-- The first occurrence of a multiple of a new prime forces that prime next.
private lemma first_prime_next {i q : ℕ} (hi : 2 ≤ i) (hq : q.Prime) (hd : q ∣ a i)
    (hnew : ∀ j < i, ¬ q ∣ a j) : a (i+1) = q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hk : 1 ≤ k := by omega
  have hstep := (a_step k hk).1
  obtain ⟨r, hr, hra, hrk⟩ := shared_prime hstep.2.2
  have hrq : ¬ r ∣ q := by
    intro h
    have hre : r = q := ((Nat.dvd_prime hq).mp h).resolve_left hr.ne_one
    exact hnew k (by omega) (hre ▸ hrk)
  have hcandidate : ¬ Used k (q*r) := by
    rintro ⟨j, hj, hjr⟩
    exact hnew j (by omega) (hjr ▸ dvd_mul_right q r)
  have hle : a (k+1) ≤ q*r :=
    a_le hk hr.one_lt hrk (Nat.mul_pos hq.pos hr.pos) (dvd_mul_left r q) hcandidate
  have he : a (k+1) = q*r := by
    refine le_antisymm hle (Nat.le_of_dvd hstep.1 ?_)
    obtain ⟨s, hh⟩ := hd
    have hs : r ∣ s := (hr.dvd_mul.mp (hh ▸ hra)).resolve_left hrq
    obtain ⟨b, hb⟩ := hs
    exact ⟨b, by rw [hh, hb, Nat.mul_assoc]⟩
  have hun : ¬ Used (k+1) q := by
    rintro ⟨j, hj, h⟩
    obtain hj' | rfl : j < k+1 ∨ j = k+1 := by omega
    · exact hnew j hj' (h ▸ dvd_refl q)
    · rw [he] at h
      have hlt : q < q*r := by
        simpa using Nat.mul_lt_mul_of_pos_left hr.one_lt hq.pos
      omega
  have hnext := (a_step (k+1) (by omega)).1
  have hle' := a_le (i := k+1) (d := q) (by omega) hq.one_lt hd hq.pos (dvd_refl q) hun
  obtain ⟨s, hs, hsa, hsb⟩ := shared_prime hnext.2.2
  rcases hs.dvd_mul.mp (he ▸ hsb) with hsq | hsr
  · have hs' : s = q := ((Nat.dvd_prime hq).mp hsq).resolve_left hs.ne_one
    exact le_antisymm hle' (Nat.le_of_dvd hnext.1 (hs' ▸ hsa))
  · have hs' : s = r := ((Nat.dvd_prime hr).mp hsr).resolve_left hs.ne_one
    have hlt : a (k+1+1) < a (k+1) := by
      rw [he]
      exact hle'.trans_lt (by simpa using Nat.mul_lt_mul_of_pos_left hr.one_lt hq.pos)
    exact (hnext.2.1 (used_mono (Nat.le_succ k)
      (used_of_lt hk hr.one_lt hrk hnext.1 (hs' ▸ hsa) hlt))).elim

private lemma prime_next {i q : ℕ} (hi : 2 ≤ i) (hq : q.Prime) (ha : a i = q) :
    a (i+1) = q*2 ∨ a (i+1) = q*3 := by
  have hq2 : q ≠ 2 := by
    intro h
    have hi1 := a_inj (ha.trans (h.trans a_one.symm))
    omega
  have hfind : ∃ j, q ∣ a j := ⟨i, ha ▸ dvd_refl q⟩
  let j := Nat.find hfind
  have hjd : q ∣ a j := Nat.find_spec hfind
  have hjnew (s : ℕ) (hs : s < j) : ¬ q ∣ a s := Nat.find_min hfind hs
  have hj : 2 ≤ j := by
    by_contra! h
    interval_cases j
    · rw [a_zero] at hjd
      exact hq.not_dvd_one hjd
    · rw [a_one] at hjd
      exact hq2 (((Nat.dvd_prime Nat.prime_two).mp hjd).resolve_left hq.ne_one)
  have hji : j+1 = i := a_inj ((first_prime_next hj hq hjd hjnew).trans ha.symm)
  have hused (b : ℕ) (hb : 1 < b) (hu : Used i (q*b)) : a j = q*b := by
    obtain ⟨l, hl, he⟩ := hu
    obtain hlt | rfl | heq : l < j ∨ l = j ∨ l = i := by omega
    · exact (hjnew l hlt (he ▸ dvd_mul_right q b)).elim
    · exact he
    · subst l
      have hq_lt : q < q*b := by simpa using Nat.mul_lt_mul_of_pos_left hb hq.pos
      omega
  have hnext := (a_step i (by omega)).1
  have hle : a (i+1) ≤ q*3 := by
    by_cases h2 : Used i (q*2)
    · apply a_le (by omega : 1 ≤ i) hq.one_lt (ha ▸ dvd_refl q) (Nat.mul_pos hq.pos (by decide))
        (dvd_mul_right q 3)
      intro h3
      have hex := (hused 2 (by decide) h2).symm.trans (hused 3 (by decide) h3)
      have hlt : q*2 < q*3 := Nat.mul_lt_mul_of_pos_left (by decide) hq.pos
      omega
    · exact (a_le (by omega : 1 ≤ i) hq.one_lt (ha ▸ dvd_refl q) (Nat.mul_pos hq.pos (by decide))
        (dvd_mul_right q 2) h2).trans (Nat.mul_le_mul_left q (by decide))
  obtain ⟨r, hr, hra, hri⟩ := shared_prime hnext.2.2
  have hrq : r = q := ((Nat.dvd_prime hq).mp (ha ▸ hri)).resolve_left hr.ne_one
  obtain ⟨b, hb⟩ := hrq ▸ hra
  have hb' : b ≤ 3 := by
    by_contra! h
    have hh : q*3 < q*b := Nat.mul_lt_mul_of_pos_left h hq.pos
    omega
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hnext.1.ne' (by simpa using hb)
  have hb1 : b ≠ 1 := by
    rintro rfl
    have he : a i = a (i+1) := ha.trans (by simpa using hb.symm)
    have := a_inj he
    omega
  interval_cases b <;> simp_all

private noncomputable def earlyEvens (t level : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (t+1)).filter fun i =>
    level < a i ∧ 2 ∣ a i ∧ ¬ ∃ q : ℕ, q.Prime ∧ a i = q*2

private lemma earlyEvens_mem {t level i : ℕ} :
    i ∈ earlyEvens t level ↔
      i ≤ t ∧ level < a i ∧ 2 ∣ a i ∧ ¬ ∃ q : ℕ, q.Prime ∧ a i = q*2 := by
  classical
  simp [earlyEvens]

-- A large even which is not twice a prime ends an excursion that began at a composite.
private lemma count_early {t k : ℕ} (hk : 2 ≤ k) (hun : ¬ Used t (P (k+1))) :
    (earlyEvens t (P (k+1))).card ≤ (smallPrimes (p k) (P (k+1))).card := by
  classical
  let level := P (k+1)
  have hlev : 4 ≤ level := by
    have h := Nat.le_of_dvd (P_pos (k+1)) (p_dvd_P (j := 2) (by omega : 2 < k+1))
    rw [p_two] at h
    exact (by decide : 4 ≤ 5).trans h
  have htwo : 2 ∣ level := by
    rw [← Nat.nth_prime_zero_eq_two]
    exact p_dvd_P (by omega : 0 < k+1)
  have hthree : 3 ∣ level := by
    rw [← Nat.nth_prime_one_eq_three]
    exact p_dvd_P (by omega : 1 < k+1)
  have havoid {i : ℕ} (hi : i ≤ t) : ¬ Used i level :=
    fun h => hun (used_mono hi h)
  have hneq {i : ℕ} (hi : i ≤ t) : a i ≠ level :=
    fun h => hun ⟨i, hi, h⟩
  let j (i : ℕ) := Nat.findGreatest (fun d => a d ≤ level) i
  have facts {i : ℕ} (hi : i ∈ earlyEvens t level) :
      2 ≤ j i ∧ j i < i ∧ a (j i) < level ∧
        ∀ z, j i < z → z ≤ i → level < a z := by
    obtain ⟨hit, hil, _, _⟩ := earlyEvens_mem.mp hi
    have hi₂ : 2 ≤ i := by
      by_contra! h
      interval_cases i <;> simp only [a_zero, a_one] at hil <;> omega
    have hseed : a 2 ≤ level := a_two ▸ hlev
    have hj₂ : 2 ≤ j i := Nat.le_findGreatest hi₂ hseed
    have hjle : j i ≤ i := Nat.findGreatest_le _
    have hjval : a (j i) ≤ level :=
      Nat.findGreatest_spec (P := fun d => a d ≤ level) hi₂ hseed
    have hjlt : j i < i := by
      by_contra! h
      have he : j i = i := by omega
      rw [he] at hjval
      omega
    refine ⟨hj₂, hjlt, lt_of_le_of_ne hjval (hneq (hjle.trans hit)), ?_⟩
    intro z hz hzi
    by_contra! hl
    exact hz.not_ge (Nat.le_findGreatest hzi hl)
  have comp {i : ℕ} (hi : i ∈ earlyEvens t level) : ¬ (a (j i)).Prime := by
    intro hp
    obtain ⟨hit, _, h2i, hnot⟩ := earlyEvens_mem.mp hi
    obtain ⟨hj₂, hjlt, _, hhigh⟩ := facts hi
    have ht : j i+1 ≤ t := (Nat.succ_le_of_lt hjlt).trans hit
    have hcases := prime_next hj₂ hp rfl
    obtain he | hlt : j i+1 = i ∨ j i+1 < i := by omega
    · rcases hcases with htwo' | hthree'
      · exact hnot ⟨a (j i), hp, (congrArg a he.symm).trans htwo'⟩
      · have hval : a i = a (j i)*3 := (congrArg a he.symm).trans hthree'
        have hd : 2 ∣ a (j i)*3 := hval ▸ h2i
        have hpr := (Nat.prime_two.dvd_mul.mp hd).resolve_right (by decide)
        have hq := ((Nat.dvd_prime hp).mp hpr).resolve_left (by decide)
        have hj1 := a_inj (hq.symm.trans a_one.symm)
        omega
    · have hh : a (j i+1+1) ≤ level := by
        rcases hcases with htwo' | hthree'
        · exact a_le (by omega) (by decide) (htwo' ▸ dvd_mul_left 2 (a (j i)))
            (P_pos _) htwo (havoid ht)
        · exact a_le (by omega) (by decide) (hthree' ▸ dvd_mul_left 3 (a (j i)))
            (P_pos _) hthree (havoid ht)
      exact (hhigh (j i+1+1) (by omega) (by omega)).not_ge hh
  let r (i : ℕ) := (a (j i)).minFac
  have r_props {i : ℕ} (hi : i ∈ earlyEvens t level) :
      (r i).Prime ∧ r i ∣ a (j i) := by
    have hgt := a_gt_one (j i) (by have := (facts hi).1; omega)
    exact ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _⟩
  change (earlyEvens t level).card ≤ (smallPrimes (p k) level).card
  apply Finset.card_le_card_of_injOn r
  · intro i hi
    obtain ⟨hit, _, _, _⟩ := earlyEvens_mem.mp hi
    obtain ⟨hj₂, hjlt, hjlow, hhigh⟩ := facts hi
    obtain ⟨hr, hrd⟩ := r_props hi
    refine smallPrimes_mem.mpr ⟨?_, hr, ?_⟩
    · have hpos : 0 < a (j i) := (a_gt_one _ (by omega)).pos
      exact (by simpa [r, pow_two] using Nat.minFac_sq_le_self hpos (comp hi) :
        r i * r i ≤ a (j i)).trans hjlow.le
    · by_contra! h
      have hle := a_le (by omega : 1 ≤ j i) hr.one_lt hrd (P_pos _)
        (prime_dvd_P hr h) (havoid (by omega))
      exact (hhigh _ (by omega) (by omega)).not_ge hle
  · intro i hi s hs he
    have hsame : j i = j s := by
      have horder {i s : ℕ} (hi : i ∈ earlyEvens t level) (hs : s ∈ earlyEvens t level)
          (he : r i = r s) (hlt : j i < j s) : False := by
        obtain ⟨hj₂, hjlt, _, hhigh⟩ := facts hi
        obtain ⟨hs₂, _, hslow, _⟩ := facts hs
        obtain ⟨hr, hrd⟩ := r_props hi
        have hrd' : r i ∣ a (j s) := he.symm ▸ (r_props hs).2
        have hu := used_of_lt (by omega : 1 ≤ j i) hr.one_lt hrd
          ((a_gt_one _ (by omega : 1 ≤ j s)).pos) hrd'
          (hslow.trans (hhigh _ (by omega) (by omega)))
        obtain ⟨b, hbl, hb⟩ := hu
        have hbs := a_inj hb
        omega
      rcases lt_trichotomy (j i) (j s) with h | h | h
      · exact (horder hi hs he h).elim
      · exact h
      · exact (horder hs hi he.symm h).elim
    have horder {i s : ℕ} (hi : i ∈ earlyEvens t level) (hs : s ∈ earlyEvens t level)
        (he : j i = j s) (hlt : i < s) : False := by
      obtain ⟨hit, _, hdi, _⟩ := earlyEvens_mem.mp hi
      obtain ⟨hj₂, hjlt, _, _⟩ := facts hi
      obtain ⟨_, _, _, hhigh⟩ := facts hs
      have hle := a_le (by omega : 1 ≤ i) (by decide : 1 < 2) hdi (P_pos _) htwo (havoid hit)
      exact (hhigh (i+1) (by omega) (by omega)).not_ge hle
    rcases lt_trichotomy i s with h | h | h
    · exact (horder hi hs hsame h).elim
    · exact h
    · exact (horder hs hi hsame.symm h).elim

private lemma primorial_first {k m : ℕ} (hk : 2 ≤ k)
    (hm : (a m).primeFactors.card = k+1)
    (hprev : ∀ j < m, (a j).primeFactors.card ≠ k+1) : a m = P (k+1) := by
  classical
  by_contra hne
  have hlarge : P (k+1) < a m := by
    have hpos : 0 < a m := by
      cases m with
      | zero => rw [a_zero]; decide
      | succ j => exact (a_gt_one _ (by omega)).pos
    exact lt_of_le_of_ne (P_min hpos hm) (fun h => hne h.symm)
  have hun : ¬ Used m (P (k+1)) := by
    rintro ⟨j, hj, he⟩
    obtain hj' | rfl : j < m ∨ j = m := by omega
    · exact hprev j hj' (he ▸ card_P (k+1))
    · exact hne he
  have hm₂ : 2 ≤ m := by
    by_contra! h
    interval_cases m <;> norm_num [a_zero, a_one, Nat.prime_two.primeFactors] at hm <;> omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hi : 1 ≤ i := by omega
  have hstep := (a_step i hi).1
  obtain ⟨q, hq, hqi, hqa⟩ := shared_prime hstep.2.2
  have hqk : p k < q := by
    by_contra! h
    have hle := a_le hi hq.one_lt hqa (P_pos _) (prime_dvd_P hq h)
      (fun h => hun (used_mono (Nat.le_succ i) h))
    exact hlarge.not_ge hle
  have hpk : 5 ≤ p k := p_two ▸ p_strict.monotone hk
  have hgap : p k + 2 ≤ q := by
    have h1 := ((p_prime k).eq_two_or_odd).resolve_left (by omega)
    have h2 := hq.eq_two_or_odd.resolve_left (by omega)
    omega
  have hmul : P k * q ≤ a (i+1) :=
    P_mul_le hstep.1 (Nat.mem_primeFactors.mpr ⟨hq, hqi, hstep.1.ne'⟩) hm
  obtain ⟨L, hcard, hlo, hhi, hval⟩ := enough_multiples k hk
  let I := Finset.Icc (P k / 2 + 1 - L) (P k / 2)
  have hI : I.card = L := by
    dsimp [I]
    rw [Nat.card_Icc]
    omega
  have hK {r : ℕ} (hr : r ∈ I) : 2 ≤ r ∧ P (k+1) < q*(2*r) ∧ q*(2*r) ≤ P k*q := by
    obtain ⟨hrl, hrh⟩ := Finset.mem_Icc.mp hr
    have hr₂ : 2 ≤ r := hlo.trans hrl
    have hlt : P (k+1) < q*(2*r) := hval.trans_le
      (Nat.mul_le_mul hgap (Nat.mul_le_mul_left 2 hrl))
    have hle : q*(2*r) ≤ P k*q := by
      rw [Nat.mul_comm (P k) q]
      exact Nat.mul_le_mul_left q (by omega)
    exact ⟨hr₂, hlt, hle⟩
  have hused (r : ℕ) (hr : r ∈ I) : Used (i+1) (q*(2*r)) := by
    have hle := (hK hr).2.2.trans hmul
    obtain hlt | he := lt_or_eq_of_le hle
    · exact used_mono (Nat.le_succ i)
        (used_of_lt hi hq.one_lt hqa (by have := (hK hr).2.1; omega) (dvd_mul_right q _) hlt)
    · exact ⟨i+1, le_rfl, he.symm⟩
  let f (r : ℕ) := if h : r ∈ I then Classical.choose (hused r h) else 0
  have hf {r : ℕ} (hr : r ∈ I) : f r ≤ i+1 ∧ a (f r) = q*(2*r) := by
    simpa only [f, dif_pos hr] using Classical.choose_spec (hused r hr)
  have hc : I.card ≤ (earlyEvens (i+1) (P (k+1))).card := by
    apply Finset.card_le_card_of_injOn f
    · intro r hr
      have hrI : r ∈ I := hr
      obtain ⟨hfr, he⟩ := hf hrI
      obtain ⟨hr₂, hbig, _⟩ := hK hrI
      apply earlyEvens_mem.mpr
      refine ⟨hfr, he ▸ hbig, ?_, ?_⟩
      · rw [he, ← Nat.mul_assoc]
        exact (dvd_mul_left 2 q).trans (dvd_mul_right _ r)
      · rintro ⟨b, hb, heq⟩
        have h : (q*r)*2 = b*2 := by
          calc
            (q*r)*2 = q*(2*r) := by ring
            _ = b*2 := he.symm.trans heq
        have hqr : q*r = b := by omega
        have hbq := ((Nat.dvd_prime hb).mp (hqr ▸ dvd_mul_right q r)).resolve_left hq.ne_one
        have hlt : q < q*r := by
          simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < r) hq.pos
        omega
    · intro r hr s hs he
      have hre := (hf hr).2
      have hse := (hf hs).2
      rw [he, hse] at hre
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
        (Nat.eq_of_mul_eq_mul_left hq.pos hre.symm)
  have htot := hc.trans (count_early hk hun)
  rw [hI] at htot
  exact (not_lt_of_ge htot) hcard

end OMA.EkgPrimorial

open OMA.EkgPrimorial

theorem OMA.solution : type_of% @OMA.S_oeis_a065204.main := by
  intro n m hn hm hcard hprev
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  change (a i).primeFactors.card = n at hcard
  change a i = P n
  have hp (j : ℕ) (hj : j < i) : (a j).primeFactors.card ≠ n :=
    hprev (j+1) (by omega) (by omega)
  by_cases hn' : n ≤ 2
  · interval_cases n
    · have hc : (a 1).primeFactors.card = 1 := by
        simp [a_one, Nat.prime_two.primeFactors]
      have hi : i ≤ 1 := by by_contra! h; exact hp 1 h hc
      interval_cases i
      · norm_num [a_zero] at hcard
      · rw [a_one, P_one]
    · have hc : (a 3).primeFactors.card = 2 := by rw [a_three, ← P_two, card_P]
      have hi : i ≤ 3 := by by_contra! h; exact hp 3 h hc
      interval_cases i
      · norm_num [a_zero] at hcard
      · norm_num [a_one, Nat.prime_two.primeFactors] at hcard
      · rw [a_two] at hcard
        have hfour : (4 : ℕ).primeFactors.card = 1 := by
          rw [show (4 : ℕ) = 2*2 from rfl, Nat.primeFactors_mul (by decide) (by decide)]
          simp [Nat.prime_two.primeFactors]
        omega
      · rw [a_three, P_two]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact primorial_first (by omega) hcard hp
