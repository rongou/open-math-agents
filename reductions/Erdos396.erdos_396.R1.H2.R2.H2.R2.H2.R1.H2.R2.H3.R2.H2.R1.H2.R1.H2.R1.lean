import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R2_H3_R2_H2_R1_H2_R1
import Mathlib

/-!
The large-prime condition splits at `p ^ 2 = n - i`. Above that
threshold, a bound on the prime factor suffices. Below it, the carries
can be counted directly on `n - i` after shifting the radix positions.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R2_H3_R2_H2_R1_H2_R1_H2_R1

open Finset

private theorem centralBinom_factorization_carries {p q : ℕ} (hp : p.Prime) :
    (Nat.centralBinom q).factorization p =
      ((Ico 1 (Nat.log p (q + q) + 1)).filter
        fun j => p ^ j ≤ q % p ^ j + q % p ^ j).card := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp]
  simp only [Nat.centralBinom, two_mul]
  first
  | exact multiplicity_choose' (p := p) (n := q) (k := q)
      (b := Nat.log p (q + q) + 1) (Nat.lt_succ_self _)
  | exact padicValNat_choose' (p := p) (n := q) (k := q)
      (b := Nat.log p (q + q) + 1) (Nat.lt_succ_self _)

private theorem residue_count_eq {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    ((Ico 1 (Nat.log p (2 * m) + 1)).filter fun j =>
      p ^ (m.factorization p + j) ≤
        2 * (m % p ^ (m.factorization p + j))).card =
      (Nat.centralBinom (m / p ^ m.factorization p)).factorization p := by
  let h := m.factorization p
  change ((Ico 1 (Nat.log p (2 * m) + 1)).filter fun j =>
    p ^ (h + j) ≤ 2 * (m % p ^ (h + j))).card =
      (Nat.centralBinom (m / p ^ h)).factorization p
  have hd : p ^ h ∣ m :=
    (hp.pow_dvd_iff_le_factorization hm).mpr le_rfl
  obtain ⟨q, hq⟩ := hd
  have hdiv : m / p ^ h = q := by
    calc
      m / p ^ h = (p ^ h * q) / p ^ h :=
        congrArg (fun a : ℕ => a / p ^ h) hq
      _ = q := Nat.mul_div_cancel_left q (pow_pos hp.pos h)
  have hqm : q ≤ m := by
    rw [← hdiv]
    exact Nat.div_le_self _ _
  have hcarry (j : ℕ) :
      p ^ (h + j) ≤ 2 * (m % p ^ (h + j)) ↔
        p ^ j ≤ q % p ^ j + q % p ^ j := by
    have hmod : m % (p ^ h * p ^ j) = p ^ h * (q % p ^ j) := by
      calc
        m % (p ^ h * p ^ j) = (p ^ h * q) % (p ^ h * p ^ j) :=
          congrArg (fun a : ℕ => a % (p ^ h * p ^ j)) hq
        _ = p ^ h * (q % p ^ j) := by rw [Nat.mul_mod_mul_left]
    rw [pow_add p h j, hmod]
    rw [show 2 * (p ^ h * (q % p ^ j)) =
      p ^ h * (q % p ^ j + q % p ^ j) by ring]
    exact ⟨fun hc => Nat.le_of_mul_le_mul_left hc (pow_pos hp.pos h),
      Nat.mul_le_mul_left (p ^ h)⟩
  rw [hdiv, centralBinom_factorization_carries hp]
  apply congrArg (fun s : Finset ℕ => s.card)
  ext j
  constructor
  · intro hj
    obtain ⟨hI, hC⟩ := Finset.mem_filter.mp hj
    have hc := (hcarry j).mp hC
    have hr := Nat.mod_le q (p ^ j)
    have hl : j ≤ Nat.log p (q + q) :=
      Nat.le_log_of_pow_le hp.one_lt (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hI).1, Nat.lt_succ_of_le hl⟩, hc⟩
  · intro hj
    obtain ⟨hI, hc⟩ := Finset.mem_filter.mp hj
    have hr := Nat.mod_le q (p ^ j)
    have hl : j ≤ Nat.log p (2 * m) :=
      Nat.le_log_of_pow_le hp.one_lt (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hI).1, Nat.lt_succ_of_le hl⟩, (hcarry j).mpr hc⟩

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧
    Nat.factorial (2 * k) ^ (k + 1) ∣ n + 1 ∧
    ∀ i p : ℕ, i ≤ k → p.Prime → 2 * k < p → p ∣ n - i →
      p ^ 2 ≤ 2 * (n - i)

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    let S : ℕ → Set ℕ := fun a => {n |
      X ≤ n ∧ n ≤ 2 * X ∧ Nat.factorial (2 * k) ^ (k + 1) ∣ n + 1 ∧
      ∀ i p : ℕ, i ≤ k → p.Prime → 2 * k < p → p ∣ n - i →
        p ^ 2 ≤ 2 * (n - i) ∧
        (i < a → p ^ 2 ≤ n - i →
          let m := n - i
          let h := m.factorization p
          h ≤ ((Ico 1 (Nat.log p (2 * m) + 1)).filter fun j =>
            p ^ (h + j) ≤ 2 * (m % p ^ (h + j))).card)}
    ∀ a : ℕ, a ≤ k → (S a).encard ≤ (C : ENat) * (S (a + 1)).encard

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R2_H3_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨C, X₀, hC⟩ := h2 k hk
  obtain ⟨X, hX, hXD, hXbase⟩ := h1 k hk (max X₀ (k + 1))
  have hX₀ : X₀ ≤ X := (le_max_left _ _).trans hX
  have hkX : k + 1 ≤ X := (le_max_right _ _).trans hX
  let S : ℕ → Set ℕ := fun a => {n |
    X ≤ n ∧ n ≤ 2 * X ∧ Nat.factorial (2 * k) ^ (k + 1) ∣ n + 1 ∧
    ∀ i p : ℕ, i ≤ k → p.Prime → 2 * k < p → p ∣ n - i →
      p ^ 2 ≤ 2 * (n - i) ∧
      (i < a → p ^ 2 ≤ n - i →
        let m := n - i
        let h := m.factorization p
        h ≤ ((Ico 1 (Nat.log p (2 * m) + 1)).filter fun j =>
          p ^ (h + j) ≤ 2 * (m % p ^ (h + j))).card)}
  have hstep : ∀ a : ℕ, a ≤ k →
      (S a).encard ≤ (C : ENat) * (S (a + 1)).encard := hC X hX₀
  have hstart : (S 0).Nonempty := by
    refine ⟨X, ?_⟩
    simp only [S, Set.mem_setOf_eq]
    refine ⟨le_rfl, by omega, hXD, ?_⟩
    intro i p hi hp hpk hd
    exact ⟨hXbase i p hi hp hpk hd, by intro hi₀; omega⟩
  have hnonempty : ∀ a : ℕ, a ≤ k + 1 → (S a).Nonempty := by
    intro a
    induction a with
    | zero => exact fun _ => hstart
    | succ a ih =>
      intro ha
      apply Set.encard_ne_zero.mp
      intro hzero
      have hle : (S a).encard ≤ 0 := by
        simpa only [hzero, mul_zero] using hstep a (by omega)
      have hpos : 0 < (S a).encard := Set.encard_pos.mpr (ih (by omega))
      exact (not_le_of_gt hpos) hle
  obtain ⟨n, hn⟩ := hnonempty (k + 1) le_rfl
  simp only [S, Set.mem_setOf_eq] at hn
  obtain ⟨hXn, _, hnD, htests⟩ := hn
  have hkn : k + 1 ≤ n := hkX.trans hXn
  have hfac : Nat.factorial (k + 1) ∣ Nat.factorial (2 * k) :=
    Nat.factorial_dvd_factorial (by omega)
  obtain ⟨t, ht⟩ := dvd_trans (pow_dvd_pow_of_dvd hfac (k + 1)) hnD
  refine ⟨t, n, ht.trans (Nat.mul_comm _ _), hkn, ?_, ?_⟩
  · intro p hp hkp hpk i hi
    have hpM : p ∣ Nat.factorial (2 * k) ^ (k + 1) :=
      dvd_trans (Nat.dvd_factorial hp.pos hpk)
        (dvd_pow_self _ (Nat.succ_ne_zero k))
    have hpN : p ∣ n + 1 := dvd_trans hpM hnD
    have hnot : ¬ p ∣ n - i := by
      intro hd
      have hsum : n - i + (i + 1) = n + 1 := by omega
      have hadd : p ∣ n - i + (i + 1) := hsum.symm ▸ hpN
      have hpi : p ∣ i + 1 := (Nat.dvd_add_iff_right hd).mpr hadd
      have hle := Nat.le_of_dvd (Nat.succ_pos i) hpi
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd hnot]
    exact Nat.zero_le _
  · intro p hp hpk i hi hd
    let m := n - i
    have hm : 0 < m := by
      dsimp [m]
      omega
    change m.factorization p ≤
      (Nat.centralBinom (m / p ^ m.factorization p)).factorization p
    obtain ⟨hsmooth, htested⟩ := htests i p hi hp hpk hd
    change p ^ 2 ≤ 2 * m at hsmooth
    rw [← residue_count_eq hp hm.ne']
    by_cases hb : p ^ 2 ≤ m
    · exact htested (by omega) hb
    · have hv₁ : 1 ≤ m.factorization p :=
        (hp.dvd_iff_one_le_factorization hm.ne').mp hd
      have hv₂ : ¬ 2 ≤ m.factorization p := by
        intro hv
        exact hb (Nat.le_of_dvd hm ((hp.pow_dvd_iff_le_factorization hm.ne').mpr hv))
      have hv : m.factorization p = 1 := by omega
      rw [hv]
      apply Finset.card_pos.mpr
      have hlog : 1 ≤ Nat.log p (2 * m) := by
        apply Nat.le_log_of_pow_le hp.one_lt
        rw [pow_one]
        have hpm := Nat.le_of_dvd hm hd
        omega
      refine ⟨1, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le hlog⟩, ?_⟩⟩
      change p ^ 2 ≤ 2 * (m % p ^ 2)
      rwa [Nat.mod_eq_of_lt (lt_of_not_ge hb)]

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R2_H3_R2_H2_R1_H2_R1_H2_R1
