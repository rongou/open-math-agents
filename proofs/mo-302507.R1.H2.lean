import OMAReductions.R_mo_302507_R1
import Mathlib

namespace OMAmo302507R1H2

lemma exists_sq_neg_three (p : ℕ) [hp : Fact p.Prime] (h3 : p % 3 = 1) :
    ∃ a : ZMod p, a ^ 2 = -3 := by
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hdvd : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [hcard]; omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3 hdvd
  set w : ZMod p := (g : ZMod p)
  have hw3 : w ^ 3 = 1 := by
    have := pow_orderOf_eq_one g
    rw [hg] at this
    simpa [w] using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) this
  have hw1 : w ≠ 1 := by
    intro h
    have : g = 1 := Units.ext (by simpa [w] using h)
    rw [this, orderOf_one] at hg
    norm_num at hg
  have hsum : w ^ 2 + w + 1 = 0 := by
    have : (w - 1) * (w ^ 2 + w + 1) = 0 := by ring_nf; rw [hw3]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hw1
    · exact h
  exact ⟨2 * w + 1, by linear_combination 4 * hsum⟩

lemma thue (p : ℕ) [hp : Fact p.Prime] (a : ZMod p) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ x ^ 2 < p ∧ y ^ 2 < p ∧ ((x : ZMod p) = a * y) := by
  set s := Nat.sqrt p with hs
  have hs1 : p < (s + 1) * (s + 1) := Nat.lt_succ_sqrt p
  have hs2 : s * s ≤ p := Nat.sqrt_le p
  have hsq : s * s ≠ p := by
    intro h
    have := hp.out
    rw [← h] at this
    have hs1' : s ≠ 1 := by intro h1; rw [h1] at this; norm_num at this
    exact Nat.not_prime_mul hs1' hs1' this
  let f : Fin (s + 1) × Fin (s + 1) → ZMod p := fun uv => (uv.1 : ZMod p) - a * (uv.2 : ZMod p)
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (s + 1) × Fin (s + 1)) := by
    simp only [ZMod.card, Fintype.card_prod, Fintype.card_fin]; exact hs1
  obtain ⟨⟨u, v⟩, ⟨u', v'⟩, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have key : ∀ m n : Fin (s + 1), ((m : ℤ) - n) ^ 2 < p := fun m n => by
    have hm := m.isLt; have hn := n.isLt
    have : |(m : ℤ) - n| ≤ s := by rw [abs_le]; constructor <;> omega
    have : ((m : ℤ) - n) ^ 2 ≤ (s : ℤ) * s := by
      rw [← sq_abs, sq]; exact mul_le_mul this this (abs_nonneg _) (by positivity)
    have : (s : ℤ) * s < p := by exact_mod_cast lt_of_le_of_ne hs2 hsq
    linarith
  refine ⟨(u : ℤ) - u', (v : ℤ) - v', ?_, key _ _, key _ _, ?_⟩
  · by_contra hc
    push Not at hc
    apply hne
    have h1 : (u : ℕ) = u' := by omega
    have h2 : (v : ℕ) = v' := by omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · have : (u : ZMod p) - a * v = u' - a * v' := heq
    push_cast
    linear_combination this

theorem prime_rep (p : ℕ) (hp : p.Prime) (h3 : p % 3 = 1) : ∃ x y : ℕ, x ^ 2 + 3 * y ^ 2 = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := exists_sq_neg_three p h3
  obtain ⟨x, y, hnz, hx, hy, hxy⟩ := thue p a
  have hdvd : (p : ℤ) ∣ x ^ 2 + 3 * y ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hxy]
    linear_combination (y : ZMod p) ^ 2 * ha
  obtain ⟨k, hk⟩ := hdvd
  have hpos : 0 < x ^ 2 + 3 * y ^ 2 := by
    rcases hnz with h | h
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg y]
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg x]
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hk0 : 0 < k := by
    by_contra hk0; push Not at hk0
    have : (p : ℤ) * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0.le hk0
    linarith
  have hk4 : k < 4 := by
    by_contra hk4; push Not at hk4
    have : (p : ℤ) * 4 ≤ p * k := mul_le_mul_of_nonneg_left hk4 hp0.le
    linarith
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h3
  have hpodd : (p : ℤ) % 2 = 1 := by
    have := hp.eq_two_or_odd; rcases this with h | h
    · exact absurd h hp2
    · exact_mod_cast h
  interval_cases k
  · exact ⟨x.natAbs, y.natAbs, by zify; rw [sq_abs, sq_abs]; linarith⟩
  · exfalso
    have h4 : (x ^ 2 + 3 * y ^ 2) % 4 = 2 := by omega
    have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
    rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
      simp [pow_two, Int.add_emod, Int.mul_emod, hx, hy] at h4
  · have h3x : (3 : ℤ) ∣ x := by
      have : (3 : ℤ) ∣ x ^ 2 := by
        have : x ^ 2 = 3 * (p - y ^ 2) := by linarith
        rw [this]; exact dvd_mul_right _ _
      exact Int.Prime.dvd_pow' (by norm_num) this
    obtain ⟨x', rfl⟩ := h3x
    refine ⟨y.natAbs, x'.natAbs, ?_⟩
    zify; rw [sq_abs, sq_abs]; linarith

lemma mul_rep {m n : ℕ} (hm : ∃ t w : ℕ, m = 3 * t ^ 2 + w ^ 2)
    (hn : ∃ t w : ℕ, n = 3 * t ^ 2 + w ^ 2) : ∃ t w : ℕ, m * n = 3 * t ^ 2 + w ^ 2 := by
  obtain ⟨a, b, rfl⟩ := hm
  obtain ⟨c, d, rfl⟩ := hn
  refine ⟨((b : ℤ) * c - a * d).natAbs, b * d + 3 * a * c, ?_⟩
  zify
  rw [sq_abs]
  ring

theorem rep_of_primeFactors : ∀ m : ℕ, (∀ p ∈ m.primeFactors, p % 3 ≠ 2) →
    ∃ t w : ℕ, m = 3 * t ^ 2 + w ^ 2 := by
  intro m
  induction m using Nat.recOnMul with
  | zero => exact fun _ => ⟨0, 0, by norm_num⟩
  | one => exact fun _ => ⟨0, 1, by norm_num⟩
  | prime p hp =>
    intro h
    have hp3 : p % 3 ≠ 2 := h p (Nat.mem_primeFactors.mpr ⟨hp, dvd_refl p, hp.ne_zero⟩)
    rcases (by omega : p % 3 = 0 ∨ p % 3 = 1) with h0 | h1
    · have hp' : p = 3 :=
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      exact ⟨1, 0, by rw [hp']; norm_num⟩
    · obtain ⟨x, y, hxy⟩ := prime_rep p hp h1
      exact ⟨y, x, by rw [← hxy]; ring⟩
  | mul a b iha ihb =>
    intro h
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact ⟨0, 0, by simp⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact ⟨0, 0, by simp⟩
    have hab := Nat.primeFactors_mul ha.ne' hb.ne'
    apply mul_rep
    · exact iha fun p hp => h p (by rw [hab]; exact Finset.mem_union_left _ hp)
    · exact ihb fun p hp => h p (by rw [hab]; exact Finset.mem_union_right _ hp)

end OMAmo302507R1H2

theorem OMA.solution : OMA.R_mo_302507_R1.H2 :=
  OMAmo302507R1H2.rep_of_primeFactors
