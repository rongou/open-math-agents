import OMAStatements.S_mo_42084

namespace MO42084Aux

open Nat

theorem fact_pow_mul_fact_dvd (k : ℕ) (hk : 1 ≤ k) : ∀ c : ℕ, (k !) ^ c * c ! ∣ (k * c)!
  | 0 => by simp
  | c + 1 => by
    have ih := fact_pow_mul_fact_dvd k hk c
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hch : (c + 1) * ((j + 1) * (c + 1) - 1).choose j =
        ((j + 1) * (c + 1)).choose (j + 1) := by
      have h1 := Nat.add_one_mul_choose_eq ((j + 1) * (c + 1) - 1) j
      have h2 : (j + 1) * (c + 1) - 1 + 1 = (j + 1) * (c + 1) := by
        have : 1 ≤ (j + 1) * (c + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
        omega
      rw [h2] at h1
      have h3 : (j + 1) * (c + 1) * ((j + 1) * (c + 1) - 1).choose j =
          (j + 1) * ((c + 1) * ((j + 1) * (c + 1) - 1).choose j) := by ring
      rw [h3, mul_comm (((j + 1) * (c + 1)).choose (j + 1))] at h1
      exact Nat.eq_of_mul_eq_mul_left (by omega) h1
    have hsplit : ((j + 1) * (c + 1))! =
        ((j + 1) * (c + 1)).choose (j + 1) * ((j + 1) * c)! * (j + 1)! := by
      have := Nat.add_choose_mul_factorial_mul_factorial ((j + 1) * c) (j + 1)
      have e : (j + 1) * c + (j + 1) = (j + 1) * (c + 1) := by ring
      rw [e] at this
      exact this.symm
    rw [hsplit, ← hch, Nat.factorial_succ c, pow_succ]
    obtain ⟨r, hr⟩ := ih
    rw [hr]
    exact ⟨((j + 1) * (c + 1) - 1).choose j * r, by ring⟩

theorem pow_mul_fact_dvd (k c : ℕ) (hk : 1 ≤ k) : k ^ c * c ! ∣ (k * c)! :=
  (Nat.mul_dvd_mul_right (pow_dvd_pow_of_dvd (Nat.dvd_factorial hk le_rfl) c) _).trans
    (fact_pow_mul_fact_dvd k hk c)

theorem pow_mul_fact_mul_dvd (k c : ℕ) (hk : 1 ≤ k) :
    k ^ c * c ! * ((k - 1)!) ^ c ∣ (k * c)! := by
  have h := fact_pow_mul_fact_dvd k hk c
  have e : k ! = k * (k - 1)! := (Nat.mul_factorial_pred (by omega)).symm
  rw [e, mul_pow] at h
  have : k ^ c * c ! * (k - 1)! ^ c = k ^ c * (k - 1)! ^ c * c ! := by ring
  rw [this]
  exact h

theorem mul_fact_dvd (k c : ℕ) (hk : 2 ≤ k) (hc : 1 ≤ c) : c * c ! ∣ (k * c)! := by
  have h1 : c * c ! ∣ c ! * c ! := Nat.mul_dvd_mul_right (Nat.dvd_factorial hc le_rfl) _
  have h2 : c ! * c ! ∣ (c + c)! := Nat.factorial_mul_factorial_dvd_factorial_add c c
  have h3 : (c + c)! ∣ (k * c)! := Nat.factorial_dvd_factorial (by nlinarith)
  exact h1.trans (h2.trans h3)

theorem fz_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    (a * b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply]

theorem fz_pow (a c p : ℕ) : (a ^ c).factorization p = c * a.factorization p := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]

theorem fz_le {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) (p : ℕ) :
    a.factorization p ≤ b.factorization p := by
  have ha : a ≠ 0 := by rintro rfl; exact hb (Nat.eq_zero_of_zero_dvd h)
  exact (Nat.factorization_le_iff_dvd ha hb).mpr h p

theorem two_pow_ge (w : ℕ) (hw : 2 ≤ w) : w + 2 ≤ 2 ^ w := by
  have h := Nat.lt_two_pow_self (n := w - 2)
  have e : 2 ^ w = 4 * 2 ^ (w - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  omega

theorem val_le_sub_one (p c : ℕ) (hp : p.Prime) (hc : 1 ≤ c) : c.factorization p ≤ c - 1 := by
  have h1 : p ^ c.factorization p ≤ c := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd c p)
  have h2 : c.factorization p < p ^ c.factorization p := Nat.lt_pow_self hp.one_lt
  omega

theorem val_q (p q : ℕ) (hp : p.Prime) (hq : 2 ≤ q) (hne : ¬ (p = 2 ∧ q = 2)) :
    q.factorization p + 2 ≤ q := by
  set w := q.factorization p with hw
  have h1 : p ^ w ≤ q := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd q p)
  rcases Nat.lt_or_ge w 2 with h | h
  · interval_cases w
    · omega
    · have hpd : p ∣ q := by
        have := Nat.ordProj_dvd q p
        rw [← hw, pow_one] at this
        exact this
      by_contra hcon
      have hq2 : q = 2 := by omega
      rw [hq2] at hpd
      have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpd
      exact hne ⟨this, hq2⟩
  · have h2 : 2 ^ w ≤ p ^ w := Nat.pow_le_pow_left hp.two_le w
    have h3 := two_pow_ge w h
    omega

theorem nt3 (p k c : ℕ) (hp : p.Prime) (hpk : p ∣ k) (hk0 : k ≠ 0) (hkp : k ≠ p)
    (h24 : ¬ (p = 2 ∧ k = 4)) (hc : 1 ≤ c) :
    k.factorization p + c.factorization p ≤ c * ((k - 1)!).factorization p := by
  obtain ⟨q, rfl⟩ := hpk
  have hq0 : q ≠ 0 := by rintro rfl; simp at hk0
  have hq1 : q ≠ 1 := by rintro rfl; simp at hkp
  have hq2 : 2 ≤ q := by omega
  have hvk : (p * q).factorization p = 1 + q.factorization p := by
    rw [fz_mul hp.ne_zero hq0, hp.factorization_self]
  have hvq := val_q p q hp hq2 (by rintro ⟨rfl, rfl⟩; exact h24 ⟨rfl, by norm_num⟩)
  have hV : q - 1 ≤ ((p * q - 1)!).factorization p := by
    have hd : p ^ (q - 1) ∣ ((p * q - 1)!) := by
      have := pow_mul_fact_dvd p (q - 1) hp.one_le
      have h2 : (p * (q - 1))! ∣ (p * q - 1)! := Nat.factorial_dvd_factorial (by
        have : p * (q - 1) = p * q - p := by rw [Nat.mul_sub_one]
        have : 1 ≤ p := hp.one_le
        omega)
      exact (Dvd.dvd.mul_right (dvd_refl _) _ |>.trans this).trans h2
    exact (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp hd
  have hvc := val_le_sub_one p c hp hc
  rw [hvk]
  set V := ((p * q - 1)!).factorization p
  have hV1 : 1 ≤ V := by omega
  have hV2 : 1 + q.factorization p ≤ V := by omega
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  have hdV : d ≤ d * V := Nat.le_mul_of_pos_right d hV1
  have e : (d + 1) * V = d * V + V := by ring
  rw [e]
  omega

theorem peel (S : Finset ℕ) (m : ℕ → ℕ) (hS : ∀ j ∈ S, 1 ≤ j) (k : ℕ) (hk : k ∈ S) :
    ∃ R, ∏ j ∈ S, (j ^ m j * (m j)!) = (k ^ m k * (m k)!) * R ∧
      R ∣ (∑ j ∈ S, j * m j - k * m k)! := by
  refine ⟨∏ j ∈ S.erase k, (j ^ m j * (m j)!), (Finset.mul_prod_erase S _ hk).symm, ?_⟩
  have hsum : ∑ j ∈ S, j * m j - k * m k = ∑ j ∈ S.erase k, j * m j := by
    rw [← Finset.add_sum_erase S _ hk]; omega
  rw [hsum]
  exact (Finset.prod_dvd_prod_of_dvd _ _ (fun j hj =>
    pow_mul_fact_dvd j (m j) (hS j (Finset.mem_of_mem_erase hj)))).trans
    (Nat.prod_factorial_dvd_factorial_sum _ _)


theorem val_bound (S : Finset ℕ) (m : ℕ → ℕ) (hS : ∀ j ∈ S, 1 ≤ j) (k : ℕ) (hk : k ∈ S)
    (p : ℕ) (hn : 0 < ∑ j ∈ S, j * m j)
    (h : (0 < m k ∧ (k ^ m k * (m k)!).factorization p + (k * m k).factorization p ≤
          ((k * m k)!).factorization p) ∨
         (k ^ m k * (m k)!).factorization p + (∑ j ∈ S, j * m j).factorization p ≤
          ((k * m k)!).factorization p) :
    (∏ j ∈ S, (j ^ m j * (m j)!)).factorization p ≤
      ((∑ j ∈ S, j * m j - 1)!).factorization p := by
  obtain ⟨R, hC, hR⟩ := peel S m hS k hk
  have hb : k * m k ≤ ∑ j ∈ S, j * m j := by
    rw [← Finset.add_sum_erase S _ hk]; omega
  have hk1 := hS k hk
  have hA0 : k ^ m k * (m k)! ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by omega)) (Nat.factorial_ne_zero _)
  have hR0 : R ≠ 0 := by
    rintro rfl; exact Nat.factorial_ne_zero _ (Nat.eq_zero_of_zero_dvd hR)
  rw [hC, fz_mul hA0 hR0]
  have hvR := fz_le (Nat.factorial_ne_zero _) hR p
  have hb1 : 0 < m k → 1 ≤ k * m k := fun hm => by
    have := Nat.mul_le_mul hk1 hm; simpa using this
  generalize ∑ j ∈ S, j * m j = n at hn h hR hb hvR ⊢
  generalize k ^ m k * (m k)! = A at h hA0 ⊢
  generalize k * m k = b at h hR hb hvR hb1
  rcases h with ⟨hm, h⟩ | h
  · have hb1 := hb1 hm
    have e1 : b ! = b * (b - 1)! := (Nat.mul_factorial_pred (by omega)).symm
    have hv1 : (b !).factorization p = b.factorization p + ((b - 1)!).factorization p := by
      rw [e1, fz_mul (by omega) (Nat.factorial_ne_zero _)]
    have hd : (b - 1)! * (n - b)! ∣ (n - 1)! := by
      have := Nat.factorial_mul_factorial_dvd_factorial_add (b - 1) (n - b)
      have e : b - 1 + (n - b) = n - 1 := by omega
      rwa [e] at this
    have hv2 := fz_le (Nat.factorial_ne_zero _) hd p
    rw [fz_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at hv2
    omega
  · have e1 : n ! = n * (n - 1)! := (Nat.mul_factorial_pred (by omega)).symm
    have hv1 : (n !).factorization p = n.factorization p + ((n - 1)!).factorization p := by
      rw [e1, fz_mul (by omega) (Nat.factorial_ne_zero _)]
    have hd : b ! * (n - b)! ∣ n ! := Nat.factorial_mul_factorial_dvd_factorial hb
    have hv2 := fz_le (Nat.factorial_ne_zero _) hd p
    rw [fz_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at hv2
    omega

theorem core (μ : Multiset ℕ) (n : ℕ) (hn : 0 < n) (h2 : ∀ k ∈ μ, 2 ≤ k) (hs : μ.sum ≤ n)
    (hnot : ¬ ((∃ p, p.Prime ∧ p ∣ n ∧ ∀ k ∈ μ, k = p) ∨ (4 ∣ n ∧ ∀ k ∈ μ, k = 2 ∨ k = 4))) :
    (n - μ.sum)! * μ.prod * ∏ k ∈ μ.toFinset, (μ.count k)! ∣ (n - 1)! := by
  classical
  set f := n - μ.sum with hf
  set S : Finset ℕ := insert 1 μ.toFinset with hSdef
  set m : ℕ → ℕ := fun j => if j = 1 then f else μ.count j with hmdef
  have h1S : (1 : ℕ) ∉ μ.toFinset := by
    intro h; have := h2 1 (Multiset.mem_toFinset.mp h); omega
  have hmS : ∀ j ∈ μ.toFinset, m j = μ.count j := by
    intro j hj
    have := h2 j (Multiset.mem_toFinset.mp hj)
    simp only [hmdef]
    rw [if_neg (by omega)]
  have hm1 : m 1 = f := by simp [hmdef]
  have hS1 : ∀ j ∈ S, 1 ≤ j := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact le_rfl
    · have := h2 j (Multiset.mem_toFinset.mp hj); omega
  have hP : ∏ j ∈ μ.toFinset, (j ^ m j * (m j)!) =
      ∏ j ∈ μ.toFinset, (j ^ μ.count j * (μ.count j)!) :=
    Finset.prod_congr rfl (fun j hj => by rw [hmS j hj])
  have hC : f ! * μ.prod * ∏ k ∈ μ.toFinset, (μ.count k)! =
      ∏ j ∈ S, (j ^ m j * (m j)!) := by
    rw [Finset.prod_insert h1S, hm1, one_pow, one_mul, hP, Finset.prod_mul_distrib,
      Finset.prod_multiset_count μ]
    ring
  have hQ : ∑ j ∈ μ.toFinset, j * m j = ∑ j ∈ μ.toFinset, μ.count j * j :=
    Finset.sum_congr rfl (fun j hj => by rw [hmS j hj, mul_comm])
  have hN : ∑ j ∈ S, j * m j = n := by
    rw [Finset.sum_insert h1S, hm1, hQ]
    have := Finset.sum_multiset_count μ
    simp only [smul_eq_mul] at this
    rw [← this]
    omega
  rw [hC]
  have hC0 : ∏ j ∈ S, (j ^ m j * (m j)!) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j hj =>
    mul_ne_zero (pow_ne_zero _ (by have := hS1 j hj; omega)) (Nat.factorial_ne_zero _))
  refine (Nat.factorization_prime_le_iff_dvd hC0 (Nat.factorial_ne_zero _)).mp ?_
  intro p hp
  have hb : ∀ k ∈ S, ((0 < m k ∧ (k ^ m k * (m k)!).factorization p +
          (k * m k).factorization p ≤ ((k * m k)!).factorization p) ∨
         (k ^ m k * (m k)!).factorization p + n.factorization p ≤
          ((k * m k)!).factorization p) →
      (∏ j ∈ S, (j ^ m j * (m j)!)).factorization p ≤ ((n - 1)!).factorization p := by
    intro k hk h
    have := val_bound S m hS1 k hk p (by rw [hN]; exact hn) (by rw [hN]; exact h)
    rwa [hN] at this
  have h1mem : (1 : ℕ) ∈ S := Finset.mem_insert_self _ _
  have hmemS : ∀ k ∈ μ, k ∈ S := fun k hk =>
    Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr hk)
  by_cases hpn : p ∣ n
  swap
  · apply hb 1 h1mem
    right
    rw [Nat.factorization_eq_zero_of_not_dvd hpn, hm1, one_pow, one_mul, one_mul]
    omega
  by_cases hfp : 0 < f ∧ ¬ p ∣ f
  · apply hb 1 h1mem
    left
    rw [hm1, one_pow, one_mul, one_mul, Nat.factorization_eq_zero_of_not_dvd hfp.2]
    exact ⟨hfp.1, by omega⟩
  by_cases hex : ∃ k ∈ μ, ¬ p ∣ k
  · obtain ⟨k, hkμ, hpk⟩ := hex
    have hmk : m k = μ.count k := hmS k (Multiset.mem_toFinset.mpr hkμ)
    have hc : 1 ≤ μ.count k := Multiset.count_pos.mpr hkμ
    have hk2 := h2 k hkμ
    apply hb k (hmemS k hkμ)
    left
    rw [hmk]
    refine ⟨hc, ?_⟩
    generalize μ.count k = c at hc ⊢
    rw [fz_mul (pow_ne_zero _ (by omega)) (Nat.factorial_ne_zero _), fz_pow,
      fz_mul (a := k) (b := c) (by omega) (by omega), Nat.factorization_eq_zero_of_not_dvd hpk]
    have := fz_le (Nat.factorial_ne_zero _) (mul_fact_dvd k c hk2 hc) p
    rw [fz_mul (by omega) (Nat.factorial_ne_zero _)] at this
    omega
  push Not at hex
  by_cases hex2 : ∃ k ∈ μ, k ≠ p ∧ ¬ (p = 2 ∧ k = 4)
  · obtain ⟨k, hkμ, hkp, h24⟩ := hex2
    have hmk : m k = μ.count k := hmS k (Multiset.mem_toFinset.mpr hkμ)
    have hc : 1 ≤ μ.count k := Multiset.count_pos.mpr hkμ
    have hk2 := h2 k hkμ
    apply hb k (hmemS k hkμ)
    left
    rw [hmk]
    refine ⟨hc, ?_⟩
    generalize μ.count k = c at hc ⊢
    have hV := fz_le (Nat.factorial_ne_zero _) (pow_mul_fact_mul_dvd k c (by omega)) p
    rw [fz_mul (mul_ne_zero (pow_ne_zero _ (by omega)) (Nat.factorial_ne_zero _))
      (pow_ne_zero _ (Nat.factorial_ne_zero _)), fz_pow] at hV
    have h3 := nt3 p k c hp (hex k hkμ) (by omega) hkp h24 hc
    rw [fz_mul (a := k) (b := c) (by omega) (by omega)]
    omega
  push Not at hex2
  by_cases h4 : 4 ∈ μ
  · have hp2 : p = 2 := by
      by_cases h4p : (4 : ℕ) = p
      · rw [← h4p] at hp; norm_num at hp
      · exact (hex2 4 h4 h4p).1
    subst hp2
    by_cases h4n : 4 ∣ n
    · exfalso; apply hnot; right
      refine ⟨h4n, fun k hk => ?_⟩
      by_cases hk2 : k = 2
      · left; exact hk2
      · right; exact (hex2 k hk hk2).2
    · have hmk : m 4 = μ.count 4 := hmS 4 (Multiset.mem_toFinset.mpr h4)
      have hc : 1 ≤ μ.count 4 := Multiset.count_pos.mpr h4
      apply hb 4 (hmemS 4 h4)
      right
      rw [hmk]
      generalize μ.count 4 = c at hc ⊢
      have hvn : n.factorization 2 ≤ 1 := by
        by_contra hcon
        apply h4n
        have : 2 ^ 2 ∣ n :=
          (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
        simpa using this
      have hV := fz_le (Nat.factorial_ne_zero _) (pow_mul_fact_mul_dvd 4 c (by norm_num)) 2
      rw [fz_mul (mul_ne_zero (pow_ne_zero _ (by omega)) (Nat.factorial_ne_zero _))
        (pow_ne_zero _ (Nat.factorial_ne_zero _)), fz_pow] at hV
      have h3 : 1 ≤ ((4 - 1)!).factorization 2 := by
        have : 2 ∣ (4 - 1)! := Nat.dvd_factorial (by norm_num) (by norm_num)
        exact (Nat.prime_two.dvd_iff_one_le_factorization (Nat.factorial_ne_zero _)).mp this
      have : 1 ≤ c * ((4 - 1)!).factorization 2 := by nlinarith
      omega
  · exfalso; apply hnot; left
    refine ⟨p, hp, hpn, fun k hk => ?_⟩
    by_contra hkp
    have := (hex2 k hk hkp).2
    rw [this] at hk; exact h4 hk

theorem centralizerCard_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    OMA.S_mo_42084.centralizerCard σ = Nat.card (Subgroup.centralizer {σ}) := by
  unfold OMA.S_mo_42084.centralizerCard
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight
    (fun τ => (Subgroup.mem_centralizer_singleton_iff).symm))

theorem part2 : ∀ n : ℕ, 0 < n → ∀ σ : Equiv.Perm (Fin n),
      ¬ OMA.S_mo_42084.centralizerCard σ ∣ (n - 1).factorial →
        (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∀ k ∈ σ.cycleType, k = p) ∨
        (4 ∣ n ∧ ∀ k ∈ σ.cycleType, k = 2 ∨ k = 4) := by
  intro n hn σ hnd
  by_contra hnot
  apply hnd
  rw [centralizerCard_eq, Equiv.Perm.nat_card_centralizer, Fintype.card_fin]
  refine core σ.cycleType n hn (fun k hk => Equiv.Perm.two_le_of_mem_cycleType hk) ?_ hnot
  rw [Equiv.Perm.sum_cycleType]
  exact (Finset.card_le_univ _).trans (Fintype.card_fin n).le


def cj {n : ℕ} [NeZero n] (t : Fin n) (f : Fin n → Fin n) : Fin n → Fin n :=
  fun x => f (x - t) + t

theorem cj_zero {n : ℕ} [NeZero n] (f : Fin n → Fin n) : cj 0 f = f := by
  funext x; simp [cj]

theorem cj_add {n : ℕ} [NeZero n] (s t : Fin n) (f : Fin n → Fin n) :
    cj (s + t) f = cj s (cj t f) := by
  funext x; simp only [cj]; rw [sub_sub]; abel

theorem cj_comp {n : ℕ} [NeZero n] (t : Fin n) (f g : Fin n → Fin n) :
    cj t (f ∘ g) = cj t f ∘ cj t g := by
  funext x; simp [cj]

theorem cj_comm {n : ℕ} [NeZero n] (t : Fin n) (f g : Fin n → Fin n) (h : f ∘ g = g ∘ f) :
    cj t f ∘ cj t g = cj t g ∘ cj t f := by
  rw [← cj_comp, ← cj_comp, h]

def Fn (n : ℕ) : Type := Fin n → Fin n

instance instFintypeFn (n : ℕ) : Fintype (Fn n) := inferInstanceAs (Fintype (Fin n → Fin n))

instance instDecEqFn (n : ℕ) : DecidableEq (Fn n) :=
  inferInstanceAs (DecidableEq (Fin n → Fin n))

def ofFn {n : ℕ} (f : Fn n) : Fin n → Fin n := f

instance instConj (n : ℕ) [NeZero n] : AddAction (Fin n) (Fn n) where
  vadd t f := cj t f
  zero_vadd f := cj_zero f
  add_vadd s t f := cj_add s t f

theorem vadd_eq {n : ℕ} [NeZero n] (t : Fin n) (f : Fn n) : ofFn (t +ᵥ f) = cj t (ofFn f) := rfl

theorem card_comm_cj {n : ℕ} [NeZero n] (t : Fin n) (f : Fin n → Fin n) :
    Nat.card {g : Fin n → Fin n // cj t f ∘ g = g ∘ cj t f} =
    Nat.card {g : Fin n → Fin n // f ∘ g = g ∘ f} := by
  symm
  apply Nat.card_congr
  exact {
    toFun := fun g => ⟨cj t g.1, cj_comm t f g.1 g.2⟩
    invFun := fun g => ⟨cj (-t) g.1, by
      have := cj_comm (-t) _ _ g.2
      rwa [← cj_add, neg_add_cancel, cj_zero] at this⟩
    left_inv := fun g => by
      apply Subtype.ext
      show cj (-t) (cj t g.1) = g.1
      rw [← cj_add, neg_add_cancel, cj_zero]
    right_inv := fun g => by
      apply Subtype.ext
      show cj t (cj (-t) g.1) = g.1
      rw [← cj_add, add_neg_cancel, cj_zero] }

theorem cp_eq (n : ℕ) : OMA.S_mo_42084.cp n =
    ∑ f : Fn n, Nat.card {g : Fin n → Fin n // ofFn f ∘ g = g ∘ ofFn f} := by
  unfold OMA.S_mo_42084.cp
  rw [← Nat.card_eq_fintype_card,
    Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun f g : Fin n → Fin n => f ∘ g = g ∘ f)), Nat.card_sigma]
  rfl

theorem orbit_sum_dvd {n : ℕ} [NeZero n] (h : Fn n → ℕ)
    (hinv : ∀ (t : Fin n) (f : Fn n), h (t +ᵥ f) = h f)
    (hdvd : ∀ f : Fn n, Nat.card (AddAction.stabilizer (Fin n) f) ∣ h f) :
    n ∣ ∑ f : Fn n, h f := by
  classical
  rw [Fintype.sum_equiv (AddAction.selfEquivSigmaOrbits (Fin n) (Fn n)) h (fun x => h x.2)
    (fun f => rfl)]
  rw [Fintype.sum_sigma]
  apply Finset.dvd_sum
  intro ω _
  have hc : ∀ x : AddAction.orbit (Fin n) ω.out, h x = h ω.out := by
    rintro ⟨x, t, rfl⟩; exact hinv t _
  rw [Finset.sum_congr rfl (fun x _ => hc x), Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card]
  have key : Nat.card (AddAction.stabilizer (Fin n) ω.out) *
      Nat.card (AddAction.orbit (Fin n) ω.out) = n := by
    rw [Nat.card_coe_set_eq, ← AddAction.index_stabilizer, AddSubgroup.card_mul_index,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨c, hc'⟩ := hdvd ω.out
  rw [hc']
  refine ⟨c, ?_⟩
  rw [show Nat.card (AddAction.orbit (Fin n) ω.out) *
      (Nat.card (AddAction.stabilizer (Fin n) ω.out) * c) =
      (Nat.card (AddAction.stabilizer (Fin n) ω.out) *
      Nat.card (AddAction.orbit (Fin n) ω.out)) * c by ring, key]

theorem stab_dvd {n : ℕ} [NeZero n] (f : Fn n) :
    Nat.card (AddAction.stabilizer (Fin n) f) ∣
      Nat.card {g : Fin n → Fin n // ofFn f ∘ g = g ∘ ofFn f} := by
  have hS : ∀ s : AddAction.stabilizer (Fin n) f, ∀ y : Fin n,
      ofFn f (y + s) = ofFn f y + s := by
    intro s y
    have h1 : (s : Fin n) +ᵥ f = f := s.2
    have h2 := congrFun (congrArg ofFn h1) (y + s)
    rw [vadd_eq] at h2
    simp only [cj, add_sub_cancel_right] at h2
    exact h2.symm
  let _ : AddAction (AddAction.stabilizer (Fin n) f)
      {g : Fin n → Fin n // ofFn f ∘ g = g ∘ ofFn f} :=
    { vadd := fun s g => ⟨fun x => g.1 x + s, by
        funext x
        have := congrFun g.2 x
        simp only [Function.comp_apply] at this ⊢
        rw [hS s (g.1 x), this]⟩
      zero_vadd := fun g => by
        apply Subtype.ext; funext x
        show g.1 x + ((0 : AddAction.stabilizer (Fin n) f) : Fin n) = g.1 x
        simp
      add_vadd := fun s t g => by
        apply Subtype.ext; funext x
        show g.1 x + ((s + t : AddAction.stabilizer (Fin n) f) : Fin n) = g.1 x + (t : Fin n) + s
        simp only [AddSubgroup.coe_add]
        abel }
  have hfree : ∀ g : {g : Fin n → Fin n // ofFn f ∘ g = g ∘ ofFn f},
      AddAction.stabilizer (AddAction.stabilizer (Fin n) f) g = ⊥ := by
    intro g
    rw [eq_bot_iff]
    intro s hs
    rw [AddAction.mem_stabilizer_iff] at hs
    have h3 : g.1 0 + (s : Fin n) = g.1 0 := congrArg (fun g' => g'.1 0) hs
    have h4 : (s : Fin n) = 0 := by
      have := congrArg (fun z => z - g.1 0) h3
      simpa using this
    rw [AddSubgroup.mem_bot]
    exact Subtype.ext h4
  rw [Nat.card_congr (AddAction.selfEquivOrbitsQuotientProd hfree), Nat.card_prod]
  exact dvd_mul_left _ _

theorem part1 : ∀ n : ℕ, 0 < n → n ∣ OMA.S_mo_42084.cp n := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  rw [cp_eq]
  refine orbit_sum_dvd _ (fun t f => ?_) stab_dvd
  show Nat.card {g : Fin n → Fin n // ofFn (t +ᵥ f) ∘ g = g ∘ ofFn (t +ᵥ f)} = _
  rw [vadd_eq]
  exact card_comm_cj t (ofFn f)

end MO42084Aux

theorem OMA.solution : type_of% @OMA.S_mo_42084.main :=
  ⟨MO42084Aux.part1, MO42084Aux.part2⟩
