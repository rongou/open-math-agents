import OMAReductions.R_oeis_a341658_R3

/-!
Formalizes the classification of OEIS A341658.
Source: https://oeis.org/A341658
The two neighbors of a large qualifying prime each supply a distinct prime
factor above 3. Their product times 24 already has 32 divisors. A finite
certificate handles neighbors supported on 2 and 3.
-/
namespace PrimePatterns

theorem coprime24 {q : ℕ} (hq : q.Prime) (h : 3 < q) : Nat.Coprime 24 q := by
  apply Nat.Coprime.symm
  rw [hq.coprime_iff_not_dvd]
  intro hd
  have hu := Nat.le_of_dvd (by decide : 0 < 24) hd
  interval_cases q <;> contradiction

theorem card24 {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hq3 : 3 < q) (hr3 : 3 < r)
    (hne : q ≠ r) : (24*q*r).divisors.card = 32 := by
  have hqr := (Nat.coprime_primes hq hr).mpr hne
  rw [((coprime24 hr hr3).mul_left hqr).card_divisors_mul,
    (coprime24 hq hq3).card_divisors_mul, hq.divisors, hr.divisors]
  have h24 : (24 : ℕ).divisors.card = 8 := by decide
  simp [h24, Ne.symm hq.ne_one, Ne.symm hr.ne_one]

theorem dvd24 {p : ℕ} (hp : p.Prime) (h : 3 < p) : 24 ∣ p^2 - 1 := by
  have h2 : ¬ 2 ∣ p := by simpa [Nat.prime_dvd_prime_iff_eq Nat.prime_two hp] using (show 2 ≠ p by omega)
  have h3 : ¬ 3 ∣ p := by simpa [Nat.prime_dvd_prime_iff_eq Nat.prime_three hp] using (show 3 ≠ p by omega)
  have hres : p^2 % 24 = 1 := by
    rw [Nat.pow_mod]
    have hb := Nat.mod_lt p (by decide : 0 < 24)
    have hdiv : 24 ∣ p - p % 24 := by omega
    interval_cases v : p % 24 <;> first | decide | omega
  omega


/-- At these trial divisors and their complements the finite certificate can already
exhibit more than 32 divisors whenever the small composite-factor test is silent. -/
private def trialDivisors : Finset ℕ :=
  {1,2,3,4,5,6,8,9,12,16,18,23,24,27,32,36,37,43,48,54,64,72,81,96,108,
    128,144,162,191,192,256}

/-- Try small proper factors of the candidate prime; otherwise count divisors of its square minus one,
including their complementary divisors. Only used on the finite list of smooth neighbors. -/
def probe (p : ℕ) : Prop :=
  p ≤ 193 ∨ (∃ d ∈ Finset.Icc 2 29, d ∣ p) ∨
    let n := p^2-1
    let s := trialDivisors.filter (fun d => d ∣ n)
    32 < (s ∪ s.image (fun d => n/d)).card

instance (p : ℕ) : Decidable (probe p) := by unfold probe; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem finite_test :
    ∀ (i : Fin 16) (j : Fin 8), probe (2^i.val*3^j.val-1) ∧ probe (2^i.val*3^j.val+1) := by
  decide +kernel

theorem excluded {p : ℕ} (hp : p.Prime) (hb : 193 < p)
    (hc : (p^2-1).divisors.card = 32) : ¬ probe p := by
  rintro (h | ⟨d,hd,hdiv⟩ | h)
  · omega
  · rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> simp only [Finset.mem_Icc] at hd <;> omega
  · let n := p^2-1
    have hn : n ≠ 0 := by
      dsimp [n]
      have : 1 < p^2 := by nlinarith
      omega
    let s := trialDivisors.filter (fun d => d ∣ n)
    have hsub : s ⊆ n.divisors := by
      intro d hd; exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, hn⟩
    have hi : s.image (fun d => n/d) ⊆ n.divisors :=
      (Finset.image_subset_image hsub).trans (Nat.image_div_divisors_eq_divisors n).le
    have := Finset.card_le_card (Finset.union_subset hsub hi)
    change 32 < (s ∪ s.image (fun d => n/d)).card at h
    change n.divisors.card = 32 at hc
    omega

theorem neighbor_factor {p n : ℕ} (hp : p.Prime) (hb : 193 < p)
    (hc : (p^2-1).divisors.card = 32) (hn : n ∣ p^2-1) (ha : p = n-1 ∨ p = n+1) :
    ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ n := by
  by_contra! h
  have hnz : p^2-1 ≠ 0 := by
    have : 1 < p^2 := by nlinarith
    omega
  have cap (d : ℕ) (hd : d ∣ p^2-1) : d.divisors.card ≤ 32 :=
    (Finset.card_le_card (Nat.divisors_subset_of_dvd hnz hd)).trans hc.le
  have h24 := dvd24 hp (by omega)
  have no2 : ¬ 2^16 ∣ p^2-1 := by
    intro hd
    have hcop : Nat.Coprime (2^16) 3 := by decide
    have bad := cap _ (hcop.mul_dvd_of_dvd_of_dvd hd ((by decide : 3 ∣ 24).trans h24))
    rw [hcop.card_divisors_mul, Nat.divisors_prime_pow Nat.prime_two, Finset.card_map,
      Finset.card_range, show (3:ℕ).divisors.card = 2 by decide] at bad
    omega
  have no3 : ¬ 3^8 ∣ p^2-1 := by
    intro hd
    have hcop : Nat.Coprime (3^8) 8 := by decide
    have bad := cap _ (hcop.mul_dvd_of_dvd_of_dvd hd ((by decide : 8 ∣ 24).trans h24))
    rw [hcop.card_divisors_mul, Nat.divisors_prime_pow Nat.prime_three, Finset.card_map,
      Finset.card_range, show (8:ℕ).divisors.card = 4 by decide] at bad
    omega
  have hd : n ∣ 2^15*3^7 := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro q k hq hk
    rcases k with _ | k
    · simp
    have hqn : q ∣ n := dvd_trans (dvd_pow_self _ (by omega : k+1 ≠ 0)) hk
    have hsmall : q ≤ 3 := by by_contra! hl; exact h q hq hl hqn
    have hcases : q = 2 ∨ q = 3 := by have := hq.two_le; omega
    rcases hcases with rfl | rfl
    · have hlt : k+1 ≤ 15 := by
        by_contra! hl; exact no2 ((pow_dvd_pow 2 hl).trans (hk.trans hn))
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hlt) _
    · have hlt : k+1 ≤ 7 := by
        by_contra! hl; exact no3 ((pow_dvd_pow 3 hl).trans (hk.trans hn))
      exact dvd_mul_of_dvd_right (pow_dvd_pow 3 hlt) _
  obtain ⟨x,y,hx,hy,hxy⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hx
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hy
  have f := finite_test ⟨i,by omega⟩ ⟨j,by omega⟩
  have e := excluded hp hb hc
  rcases ha with ha | ha
  · exact e (by simpa only [ha,hxy] using f.1)
  · exact e (by simpa only [ha,hxy] using f.2)

/-- For every prime above 193, exactly 32 divisors forces one of four neighbor factorizations. -/
theorem neighbors {p : ℕ} (hp : p.Prime) (hb : 193 < p)
    (hc : (p^2-1).divisors.card = 32) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 3 < q ∧ 3 < r ∧
      ((p-1 = 2*q ∧ p+1 = 12*r) ∨ (p-1 = 4*q ∧ p+1 = 6*r) ∨
       (p-1 = 6*q ∧ p+1 = 4*r) ∨ (p-1 = 12*q ∧ p+1 = 2*r)) := by
  have hp3 : 3 < p := by omega
  have he : p^2-1 = (p-1)*(p+1) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := p) (by omega)
    simp only [Nat.succ_sub_one]; apply Nat.sub_eq_of_eq_add; simp only [Nat.succ_eq_add_one]; ring
  have hn : p^2-1 ≠ 0 := by rw [he]; exact Nat.mul_ne_zero (by omega) (by omega)
  obtain ⟨q, hq, hq3, hqD⟩ := neighbor_factor (n := p-1) hp hb hc
    (he ▸ dvd_mul_right _ _) (Or.inr (by omega))
  obtain ⟨r, hr, hr3, hrD⟩ := neighbor_factor (n := p+1) hp hb hc
    (he ▸ dvd_mul_left _ _) (Or.inl (by omega))
  have hqr : q ≠ r := by
    rintro rfl
    have d := Nat.dvd_sub hrD hqD
    rw [show p+1-(p-1) = 2 by omega] at d
    have := Nat.le_of_dvd (by decide : 0 < 2) d
    omega
  obtain ⟨a, ha⟩ := hqD
  obtain ⟨b, hb'⟩ := hrD
  have prod : p^2-1 = (q*r)*(a*b) := by rw [he, ha, hb']; ring
  have hsmall : 24 ∣ a*b := (Nat.Coprime.mul_right (coprime24 hq hq3)
    (coprime24 hr hr3)).dvd_of_dvd_mul_left (prod ▸ dvd24 hp hp3)
  have hd : 24*q*r ∣ p^2-1 := by
    obtain ⟨c, hc'⟩ := hsmall
    exact ⟨c, by rw [prod, hc']; ring⟩
  have heq : 24*q*r = p^2-1 := Nat.divisors_inj.mp (Finset.eq_of_subset_of_card_le
    (Nat.divisors_subset_of_dvd hn hd) (by rw [hc, card24 hq hr hq3 hr3 hqr]))
  have hab : a*b = 24 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hq.pos hr.pos)
    rw [← prod, ← heq]; ring
  have hop := hp.eq_two_or_odd.resolve_left (by omega)
  have hqa := hq.eq_two_or_odd.resolve_left (by omega)
  have hra := hr.eq_two_or_odd.resolve_left (by omega)
  have ha2 : 2 ∣ a := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hqa)).dvd_of_dvd_mul_left
    (show 2 ∣ q*a by omega)
  have hb2 : 2 ∣ b := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hra)).dvd_of_dvd_mul_left
    (show 2 ∣ r*b by omega)
  have hpab : 0 < b := by by_contra! h; simp [show b = 0 by omega] at hab
  have hal : a ≤ 24 := hab ▸ Nat.le_mul_of_pos_right a hpab
  have cases : (a = 2 ∧ b = 12) ∨ (a = 4 ∧ b = 6) ∨
      (a = 6 ∧ b = 4) ∨ (a = 12 ∧ b = 2) := by
    interval_cases a <;> omega
  refine ⟨q, r, hq, hr, hq3, hr3, ?_⟩
  rcases cases with h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;> omega

def Pattern (p : ℕ) : Prop :=
  ∃ t : ℕ, (t.Prime ∧ (6*t-1).Prime ∧ p = 12*t-1) ∨
    ((3*t+1).Prime ∧ (2*t+1).Prime ∧ p = 12*t+5) ∨
    ((2*t+1).Prime ∧ (3*t+2).Prime ∧ p = 12*t+7) ∨
    (t.Prime ∧ (6*t+1).Prime ∧ p = 12*t+1)

theorem pattern_of_count {p : ℕ} (hp : p.Prime) (hb : 193 < p)
    (hc : (p^2-1).divisors.card = 32) : Pattern p := by
  obtain ⟨q,r,hq,hr,hq3,hr3,h | h | h | h⟩ := neighbors hp hb hc
  · obtain ⟨ha,hb'⟩ := h
    exact ⟨r, Or.inl ⟨hr, (show q = 6*r-1 by omega) ▸ hq, by omega⟩⟩
  · obtain ⟨ha,hb'⟩ := h
    obtain ⟨t, ht⟩ := Nat.odd_iff.mpr (hr.eq_two_or_odd.resolve_left (by omega))
    exact ⟨t, Or.inr (Or.inl ⟨(show q = 3*t+1 by omega) ▸ hq, ht ▸ hr, by omega⟩)⟩
  · obtain ⟨ha,hb'⟩ := h
    obtain ⟨t, ht⟩ := Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left (by omega))
    exact ⟨t, Or.inr (Or.inr (Or.inl ⟨ht ▸ hq, (show r = 3*t+2 by omega) ▸ hr, by omega⟩))⟩
  · obtain ⟨ha,hb'⟩ := h
    exact ⟨q, Or.inr (Or.inr (Or.inr ⟨hq, (show r = 6*q+1 by omega) ▸ hr, by omega⟩))⟩

theorem count_of_pattern {p : ℕ} (hp : 73 < p) (h : Pattern p) :
    (p^2-1).divisors.card = 32 := by
  obtain ⟨t,h | h | h | h⟩ := h
  · obtain ⟨ht,hq,he⟩ := h
    have e : p^2-1 = 24*t*(6*t-1) := by
      have h₁ : p+1 = 12*t := by omega
      have h₂ : (6*t-1)+1 = 6*t := by omega
      apply Nat.sub_eq_of_eq_add
      nlinarith [congrArg (fun x : ℕ => x^2) h₁, congrArg (fun x : ℕ => x*t) h₂]
    rw [e]; exact card24 ht hq (by omega) (by omega) (by omega)
  · obtain ⟨hq,hr,he⟩ := h
    rw [show p^2-1 = 24*(3*t+1)*(2*t+1) by rw [he]; apply Nat.sub_eq_of_eq_add; ring]
    exact card24 hq hr (by omega) (by omega) (by omega)
  · obtain ⟨hq,hr,he⟩ := h
    rw [show p^2-1 = 24*(2*t+1)*(3*t+2) by rw [he]; apply Nat.sub_eq_of_eq_add; ring]
    exact card24 hq hr (by omega) (by omega) (by omega)
  · obtain ⟨hq,hr,he⟩ := h
    rw [show p^2-1 = 24*t*(6*t+1) by rw [he]; apply Nat.sub_eq_of_eq_add; ring]
    exact card24 hq hr (by omega) (by omega) (by omega)

theorem exact_pattern {p : ℕ} (hp : p.Prime) (hb : 193 < p) :
    (p^2-1).divisors.card = 32 ↔ Pattern p :=
  ⟨pattern_of_count hp hb, count_of_pattern (by omega)⟩

end PrimePatterns

theorem OMA.solution : OMA.R_oeis_a341658_R3.H1 := by
  intro p hp hlarge
  exact PrimePatterns.exact_pattern hp hlarge
