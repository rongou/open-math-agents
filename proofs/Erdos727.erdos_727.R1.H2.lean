import OMAReductions.R_Erdos727_erdos_727_R1

-- Step Erdos727.erdos_727.R1.H2: hypothesis H2 of reduction Erdos727.erdos_727.R1
-- Credit: @ehsanmok
-- Write P = 3705664 and n = f(93 + P! u) = 1852832 + P! c. Every m with 0 < m ≤ P divides P!, so
-- n ≡ 1852832 modulo every such m. A prime p ≤ P dividing W(n) therefore divides
-- W(1852832) = 2·3·5·23·47·263·563·857·1097·1409, and its square does not divide W(n) (p² ≤ P).
-- Two carry levels j with p^j ≤ P that hold for 1852832 still hold for n, and Nat.log only grows.

namespace OMA.Erdos727H2

open Finset

lemma modeq_base (F c m : ℕ) (hF : ∀ m, 0 < m → m ≤ 3705664 → m ∣ F) (h1 : 0 < m)
    (h2 : m ≤ 3705664) : 1852832 + F * c ≡ 1852832 [MOD m] := by
  obtain ⟨k, hk⟩ := hF m h1 h2
  show (1852832 + F * c) % m = 1852832 % m
  rw [hk, mul_assoc, Nat.add_mul_mod_self_left]

lemma modeq_W (F c m : ℕ) (hF : ∀ m, 0 < m → m ≤ 3705664 → m ∣ F) (h1 : 0 < m)
    (h2 : m ≤ 3705664) :
    (1852832 + F * c + 1) * (1852832 + F * c + 2) * (1852832 + F * c + 3) ≡
      (1852832 + 1) * (1852832 + 2) * (1852832 + 3) [MOD m] := by
  have h := modeq_base F c m hF h1 h2
  exact ((h.add_right 1).mul (h.add_right 2)).mul (h.add_right 3)

lemma prod_three (n : ℕ) : (∏ i ∈ Icc 1 3, (n + i)) = (n + 1) * (n + 2) * (n + 3) := by
  rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega), Finset.Icc_self,
    Finset.prod_singleton]

lemma mem_carries (F c q j : ℕ) (hF : ∀ m, 0 < m → m ≤ 3705664 → m ∣ F) (hq : q.Prime)
    (hj : 1 ≤ j) (hle : q ^ j ≤ 3705664) (hc : q ^ j ≤ 2 * (1852832 % q ^ j)) :
    j ∈ (Ico 1 (Nat.log q (2 * (1852832 + F * c)) + 1)).filter
      (fun i ↦ q ^ i ≤ 2 * ((1852832 + F * c) % q ^ i)) := by
  have hmod : (1852832 + F * c) % q ^ j = 1852832 % q ^ j :=
    modeq_base F c (q ^ j) hF (pow_pos hq.pos j) hle
  have hpow : q ^ j ≤ 2 * (1852832 + F * c) := by omega
  have hlog := Nat.le_log_of_pow_le hq.one_lt hpow
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hj, by omega⟩, ?_⟩
  rw [hmod]
  exact hc

lemma finish (F c q j1 j2 : ℕ) (hF : ∀ m, 0 < m → m ≤ 3705664 → m ∣ F)
    (hn : q.Prime ∧ q ^ 2 ≤ 3705664 ∧
      ¬ q ^ 2 ∣ (1852832 + 1) * (1852832 + 2) * (1852832 + 3) ∧
      1 ≤ j1 ∧ j1 < j2 ∧ q ^ j1 ≤ 3705664 ∧ q ^ j2 ≤ 3705664 ∧
      q ^ j1 ≤ 2 * (1852832 % q ^ j1) ∧ q ^ j2 ≤ 2 * (1852832 % q ^ j2)) :
    2 * (∏ i ∈ Icc 1 3, (1852832 + F * c + i)).factorization q ≤
      ((Ico 1 (Nat.log q (2 * (1852832 + F * c)) + 1)).filter
        (fun j ↦ q ^ j ≤ 2 * ((1852832 + F * c) % q ^ j))).card := by
  obtain ⟨hq, hq2, hnd, h1, h12, hle1, hle2, hc1, hc2⟩ := hn
  rw [prod_three]
  have hW0 : (1852832 + F * c + 1) * (1852832 + F * c + 2) * (1852832 + F * c + 3) ≠ 0 := by
    positivity
  have hfac : ((1852832 + F * c + 1) * (1852832 + F * c + 2) *
      (1852832 + F * c + 3)).factorization q ≤ 1 := by
    by_contra hcon
    have hdvd := (hq.pow_dvd_iff_le_factorization hW0).2 (show 2 ≤ _ by omega)
    exact hnd ((modeq_W F c (q ^ 2) hF (pow_pos hq.pos 2) hq2).dvd_iff dvd_rfl |>.1 hdvd)
  have hsub : ({j1, j2} : Finset ℕ) ⊆ (Ico 1 (Nat.log q (2 * (1852832 + F * c)) + 1)).filter
      (fun j ↦ q ^ j ≤ 2 * ((1852832 + F * c) % q ^ j)) := by
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact mem_carries F c q _ hF hq h1 hle1 hc1
    · rw [mem_singleton.mp hj]
      exact mem_carries F c q _ hF hq (by omega) hle2 hc2
  have hcard := card_le_card hsub
  rw [card_pair (by omega)] at hcard
  omega

lemma key (F c p : ℕ) (hF : ∀ m, 0 < m → m ≤ 3705664 → m ∣ F) (hp : p.Prime)
    (hpP : p ≤ 3705664) (hpW : p ∈ (∏ i ∈ Icc 1 3, (1852832 + F * c + i)).primeFactors) :
    2 * (∏ i ∈ Icc 1 3, (1852832 + F * c + i)).factorization p ≤
      ((Ico 1 (Nat.log p (2 * (1852832 + F * c)) + 1)).filter
        (fun j ↦ p ^ j ≤ 2 * ((1852832 + F * c) % p ^ j))).card := by
  have hdvd := Nat.dvd_of_mem_primeFactors hpW
  rw [prod_three] at hdvd
  have h0 := (modeq_W F c p hF hp.pos hpP).dvd_iff dvd_rfl |>.1 hdvd
  rw [show (1852832 + 1) * (1852832 + 2) * (1852832 + 3) =
    2 * 3 * 5 * 23 * 47 * 263 * 563 * 857 * 1097 * 1409 by norm_num] at h0
  simp only [hp.dvd_mul] at h0
  rcases h0 with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h]
    exact finish F c 2 6 8 hF (by norm_num)
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h]
    exact finish F c 3 1 5 hF (by norm_num)
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h]
    exact finish F c 5 3 4 hF (by norm_num)
  all_goals
    rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h]
    exact finish F c _ 1 2 hF (by norm_num)

end OMA.Erdos727H2

theorem OMA.solution : OMA.R_Erdos727_erdos_727_R1.H2 := by
  intro u p hp hpP hpW
  have hF : ∀ m, 0 < m → m ≤ 3705664 → m ∣ Nat.factorial 3705664 :=
    fun m h1 h2 => Nat.dvd_factorial h1 h2
  generalize Nat.factorial 3705664 = F at hF hpW ⊢
  have hn : 210 * (93 + F * u) ^ 2 + 391 * (93 + F * u) + 179 =
      1852832 + F * (u * (210 * (186 + F * u) + 391)) := by ring
  rw [hn] at hpW ⊢
  exact OMA.Erdos727H2.key F _ p hF hp hpP hpW
