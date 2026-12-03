import OMAStatements.S_oeis_a350085

/-!
# A350085 R2

Dirichlet's theorem gives a totient multiplier for every odd integer greater
than one. The multiplier two also handles all even nontotients that stay
outside the totient range after doubling. The two residuals partition the
remaining cases by the divisibility of the nontotient by four.

Source https://oeis.org/A350085 (Jianing Song).
Credit to @SudharsanAnimations for the statement and @tarnhold for the
related classification of totients congruent to two modulo four in #164888.
-/

namespace A350085

private theorem splitPrime {p : ℕ} (hp : p.Prime) {x : ℕ} (hx : 0 < x) :
    ∃ e y : ℕ, x = p ^ e * y ∧ ¬ p ∣ y := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hd : p ∣ x
    · obtain ⟨y, rfl⟩ := hd
      have hy : 0 < y := by
        by_contra! hh
        have : y = 0 := by omega
        simp [this] at hx
      have hy' : y < p * y := by nlinarith [hp.two_le]
      obtain ⟨e, z, rfl, hn⟩ := ih y hy' hy
      exact ⟨e + 1, z, by rw [pow_succ']; ring, hn⟩
    · exact ⟨0, x, by simp, hd⟩

/-- For a totient larger than two and congruent to two modulo four, only
one odd prime can contribute, and the power of two contributes one. -/
private theorem totient_mod4_two {x : ℕ} (hx : 2 < x.totient)
    (h4 : x.totient % 4 = 2) :
    ∃ s e : ℕ, s.Prime ∧ x.totient = s ^ e * (s - 1) := by
  have hx0 : 0 < x := by
    by_contra! h
    interval_cases x
    simp at hx
  obtain ⟨a, u, rfl, hodd⟩ := splitPrime Nat.prime_two hx0
  have hu : 0 < u := by
    by_contra! hh
    have : u = 0 := by omega
    simp [this] at hx0
  have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left a
  rw [Nat.totient_mul hcop] at hx h4 ⊢
  have ha : a ≤ 2 := by
    by_contra! hh
    have hdiv : 4 ∣ (2 ^ a).totient := by
      rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
      simpa using (Nat.pow_dvd_pow 2 (show 2 ≤ a - 1 by omega))
    have hzero := Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left hdiv u.totient)
    omega
  have hu3 : 2 < u := by
    by_contra! h
    interval_cases u
    all_goals try norm_num at hodd
    interval_cases a <;> norm_num [show Nat.totient 4 = 2 by decide] at hx
  have ha' : a ≤ 1 := by
    by_contra! hh
    have : a = 2 := by omega
    subst a
    have ht : (2 ^ 2 : ℕ).totient = 2 := by decide
    rw [ht] at h4
    obtain ⟨z, hz⟩ := Nat.totient_even hu3
    omega
  have ht : (2 ^ a : ℕ).totient = 1 := by
    interval_cases a <;> decide
  rw [ht, one_mul]
  obtain ⟨s, hs, hsdu⟩ := Nat.exists_prime_and_dvd (show u ≠ 1 by omega)
  have hsne : s ≠ 2 := fun he => hodd (he ▸ hsdu)
  obtain ⟨b, v, rfl, hsv⟩ := splitPrime hs hu
  have hb : 0 < b := by
    by_contra! hh
    have : b = 0 := by omega
    subst b
    apply hsv
    simpa using hsdu
  have hv : 0 < v := by
    by_contra! hh
    have : v = 0 := by omega
    simp [this] at hu
  have hv2 : v ≠ 2 := by
    rintro rfl
    exact hodd (dvd_mul_left _ _)
  have hv1 : v = 1 := by
    by_contra h
    have hv3 : 2 < v := by omega
    have hsp3 : 2 < s ^ b := by
      have hle : s ≤ s ^ b := Nat.le_self_pow (by omega) s
      have := hs.two_le
      omega
    have hcp := (hs.coprime_iff_not_dvd.mpr hsv).pow_left b
    have heq : (s ^ b * v).totient = (s ^ b).totient * v.totient := Nat.totient_mul hcp
    obtain ⟨i, hi⟩ := Nat.totient_even hsp3
    obtain ⟨j, hj⟩ := Nat.totient_even hv3
    rw [ht, one_mul, heq, hi, hj, show (i+i)*(j+j) = 4*(i*j) by ring] at h4
    omega
  subst v
  rw [mul_one, Nat.totient_prime_pow hs hb]
  exact ⟨s, b - 1, hs, rfl⟩

theorem odd_witness {m : ℕ} (hm : 1 < m) (hmo : m % 2 = 1) :
    ∃ k : ℕ, 1 < k ∧ (∃ x : ℕ, x.totient = k) ∧ ¬ ∃ x : ℕ, x.totient = m * k := by
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (n := 2 * m + 1) (by omega)
  have hr2 : r ≠ 2 := by
    intro he
    rw [he] at hrd
    omega
  have h2r : (2 : ℕ).Coprime r :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by
      rcases hr.eq_two_or_odd with h | h <;> omega)
  have h4r : (4 : ℕ).Coprime r := by simpa using h2r.pow_left 2
  let a := Nat.chineseRemainder h4r 3 2
  have ha4 : a.val.Coprime 4 := by
    rw [Nat.coprime_iff_gcd_eq_one, a.prop.1.gcd_eq]
    decide
  have har : a.val.Coprime r := by
    rw [Nat.coprime_iff_gcd_eq_one, a.prop.2.gcd_eq]
    exact Nat.coprime_iff_gcd_eq_one.mp h2r
  obtain ⟨q, hqgt, hq, hqa⟩ := Nat.forall_exists_prime_gt_and_modEq (max m r)
    (q := 4 * r) (a := a.val) (Nat.mul_ne_zero (by decide) hr.ne_zero) (ha4.mul_right har)
  have hq4 := (hqa.of_dvd (dvd_mul_right 4 r)).trans a.prop.1
  have hqr := (hqa.of_dvd (dvd_mul_left r 4)).trans a.prop.2
  have hqm : m < q := lt_of_le_of_lt (le_max_left _ _) hqgt
  have hqr' : r < q := lt_of_le_of_lt (le_max_right _ _) hqgt
  have hq3 : q % 4 = 3 := hq4
  have hq1 : 1 < q := hq.one_lt
  have hqP : 0 < q - 1 := by omega
  have hk : 1 < q * (q - 1) := by nlinarith
  refine ⟨q * (q - 1), hk, ⟨q ^ 2, ?_⟩, ?_⟩
  · rw [Nat.totient_prime_pow_succ hq 1, pow_one]
  · rintro ⟨x, hx⟩
    have hmod : (m * (q * (q - 1))) % 4 = 2 := by
      have hmt : m % 4 = 1 ∨ m % 4 = 3 := by omega
      have hqt : (q - 1) % 4 = 2 := by omega
      rw [Nat.mul_mod m, Nat.mul_mod q, hq3, hqt]
      rcases hmt with h | h <;> rw [h] <;> try decide
    obtain ⟨s, e, hs, hes⟩ := totient_mod4_two (x := x)
      (hx ▸ (show 2 < m * (q * (q - 1)) by nlinarith)) (hx ▸ hmod)
    rw [hx] at hes
    have hqs : q ∣ s ^ e * (s - 1) := by
      rw [← hes]
      exact ⟨m * (q - 1), by ring⟩
    by_cases he : e = 0
    · subst e
      simp only [pow_zero, one_mul] at hes
      have h1 := hqr.sub (show 1 ≤ q by omega) (by decide : 1 ≤ 2) (Nat.ModEq.refl 1)
      have hc : m * (q * (q - 1)) + 1 ≡ 2 * m + 1 [MOD r] := by
        simpa [mul_comm] using (((hqr.mul h1).mul_left m).add_right 1)
      have hd : r ∣ s := by
        have heq : m * (q * (q - 1)) + 1 = s := by omega
        rw [← heq]
        exact (hc.dvd_iff dvd_rfl).mpr hrd
      have hss : s = r := (hs.eq_one_or_self_of_dvd r hd).resolve_left hr.ne_one |>.symm
      have : q ≤ m * (q * (q - 1)) := by
        calc
          q = 1 * (q * 1) := by simp
          _ ≤ m * (q * (q - 1)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
      omega
    · have hsD : s ∣ m * (q * (q - 1)) := by
        rw [hes]
        exact dvd_mul_of_dvd_left (by simpa using (Nat.pow_dvd_pow s (show 1 ≤ e by omega))) _
      by_cases hsQ : s = q
      · subst s
        have hcan : m * q = q ^ e := by
          apply Nat.eq_of_mul_eq_mul_right hqP
          simpa [mul_assoc] using hes
        have hc : m = q ^ (e - 1) := by
          apply Nat.eq_of_mul_eq_mul_left hq.pos
          rw [← pow_succ', show e - 1 + 1 = e by omega, mul_comm q m, hcan]
        cases e with
        | zero => exact he rfl
        | succ j =>
          cases j with
          | zero => simp at hc; omega
          | succ j =>
            have := Nat.le_self_pow (show (j + 1 + 1) - 1 ≠ 0 by omega) q
            omega
      · have hsq : s < q := by
          rcases hs.dvd_mul.mp hsD with h | h
          · exact (Nat.le_of_dvd (by omega) h).trans_lt hqm
          rcases hs.dvd_mul.mp h with h | h
          · exact (hsQ ((hq.eq_one_or_self_of_dvd s h).resolve_left hs.ne_one)).elim
          · exact (Nat.le_of_dvd hqP h).trans_lt (by omega)
        rcases hq.dvd_mul.mp hqs with h | h
        · have := Nat.le_of_dvd hs.pos (hq.dvd_of_dvd_pow h)
          omega
        · have := Nat.le_of_dvd (show 0 < s - 1 by have := hs.two_le; omega) h
          omega

end A350085

namespace OMA.R_oeis_a350085_R2

open OMA.S_oeis_a350085

private theorem infinite_nontotients : {m : ℕ | IsNontotient m}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  refine ⟨2 * n + 3, ⟨by omega, ?_⟩, by omega⟩
  rintro ⟨x, hx⟩
  by_cases h : 2 < x
  · obtain ⟨w, hw⟩ := Nat.totient_even h
    omega
  · interval_cases x <;> norm_num at hx

private theorem nth_ne_zero_iff (m : ℕ) :
    (sInf {k : ℕ | 1 < k ∧ IsTotient k ∧ ¬ IsTotient (m * k)}) ≠ 0 ↔
      ∃ k : ℕ, 1 < k ∧ IsTotient k ∧ ¬ IsTotient (m * k) := by
  let S := {k : ℕ | 1 < k ∧ IsTotient k ∧ ¬ IsTotient (m * k)}
  change sInf S ≠ 0 ↔ ∃ k, k ∈ S
  constructor
  · intro hs
    by_contra! he
    have hempty : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr he
    simp [hempty] at hs
  · intro hs
    have hm := (Nat.sInf_mem hs : sInf S ∈ S)
    change 1 < sInf S ∧ _ at hm
    omega

/-- Even nontotients with 2-adic valuation one that become totients after doubling. -/
def H1 : Prop :=
  ∀ m : ℕ, IsNontotient m → m % 4 = 2 → IsTotient (m * 2) →
    ∃ k : ℕ, 1 < k ∧ IsTotient k ∧ ¬ IsTotient (m * k)

/-- Nontotients divisible by four that become totients after doubling. -/
def H2 : Prop :=
  ∀ m : ℕ, IsNontotient m → 4 ∣ m → IsTotient (m * 2) →
    ∃ k : ℕ, 1 < k ∧ IsTotient k ∧ ¬ IsTotient (m * k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350085.main := by
  intro h₁ h₂ n hn
  have hm : IsNontotient (A007617 n) := by
    unfold A007617
    exact Nat.nth_mem_of_infinite infinite_nontotients (n - 1)
  unfold a
  apply (nth_ne_zero_iff _).2
  by_cases he : Even (A007617 n)
  · by_cases h2 : IsTotient (A007617 n * 2)
    · rw [Nat.even_iff] at he
      by_cases h4 : 4 ∣ A007617 n
      · exact h₂ _ hm h4 h2
      · exact h₁ _ hm (by omega) h2
    · exact ⟨2, by decide, ⟨3, by decide⟩, h2⟩
  · have hm1 : 1 < A007617 n := by
      have hne : A007617 n ≠ 1 := by
        intro h1
        exact hm.2 ⟨1, by simp [h1]⟩
      have := hm.1
      omega
    apply A350085.odd_witness hm1
    rw [Nat.even_iff] at he
    omega

private theorem residual_necessary (h : type_of% @OMA.S_oeis_a350085.main) : H1 ∧ H2 := by
  have aux (m : ℕ) (hm : IsNontotient m) :
      ∃ k : ℕ, 1 < k ∧ IsTotient k ∧ ¬ IsTotient (m * k) := by
    classical
    let n := Nat.count IsNontotient m + 1
    have hA : A007617 n = m := by
      unfold A007617 n
      rw [Nat.add_sub_cancel]
      exact Nat.nth_count hm
    have hz := h n (by dsimp [n]; omega)
    unfold a at hz
    rw [hA] at hz
    exact (nth_ne_zero_iff _).1 hz
  exact ⟨fun m hm _ _ ↦ aux m hm, fun m hm _ _ ↦ aux m hm⟩

end OMA.R_oeis_a350085_R2
