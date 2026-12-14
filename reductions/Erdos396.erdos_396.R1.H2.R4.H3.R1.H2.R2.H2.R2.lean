import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2_H2_R2

lemma nearby_binary_window (b A : ℕ) (hA : 0 < A) :
    ∃ q : ℕ, b ≤ (A * q + (A - 1)) * A ∧
      (A * q + (A - 1)) * A < b + 2 * (A * A) := by
  let D := A * A
  have hD : 0 < D := Nat.mul_pos hA hA
  have hshift : (A - 1) * A < D :=
    Nat.mul_lt_mul_of_pos_right (by omega) hA
  refine ⟨b / D + 1, ?_⟩
  have hmul : (A * (b / D + 1) + (A - 1)) * A =
      D * (b / D) + D + (A - 1) * A := by
    dsimp only [D]
    ring
  rw [hmul]
  change b ≤ D * (b / D) + D + (A - 1) * A ∧
    D * (b / D) + D + (A - 1) * A < b + 2 * D
  have hb := Nat.div_add_mod b D
  have hr := Nat.mod_lt b hD
  exact ⟨by omega, by omega⟩

lemma binary_exponent_lt (s x i : ℕ) (hi : 0 < i) (hlt : i < 2 ^ s) :
    (x * 2 ^ s + i).factorization 2 < s := by
  have hn : x * 2 ^ s + i ≠ 0 := by omega
  by_contra h
  have hd : 2 ^ s ∣ x * 2 ^ s + i :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hn).2 (by omega)
  have hm := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt] at hm
  omega

lemma binary_carry_bound (m d e : ℕ)
    (hc : ∀ r ∈ Finset.Ico (d + 1) (d + 1 + e), 2 ^ r ≤ 2 * (m % 2 ^ r)) :
    e ≤ m.centralBinom.factorization 2 := by
  let B := Nat.log 2 (2 * m) + (d + 1 + e) + 1
  have hb : Nat.log 2 (2 * m) < B := by
    dsimp only [B]
    omega
  have hm : m ≤ 2 * m := by omega
  have hs : 2 * m - m = m := by omega
  rw [Nat.centralBinom, Nat.factorization_choose Nat.prime_two hm hb, hs]
  have hsubset : Finset.Ico (d + 1) (d + 1 + e) ⊆
      (Finset.Ico 1 B).filter (fun r => 2 ^ r ≤ m % 2 ^ r + m % 2 ^ r) := by
    intro r hr
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
    · omega
    · dsimp only [B]
      omega
    · have h := hc r hr
      omega
  have hcard := Finset.card_le_card hsubset
  rw [Nat.card_Ico] at hcard
  omega

def H1 : Prop :=
  ∀ L : ℕ, ∃ b : ℕ, ∀ n ∈ Finset.Ioc b (b + L), ∀ p : ℕ, p.Prime → 2 < p →
    let v := n.factorization p
    p ^ v ∣ (n / p ^ v).centralBinom

def H2 : Prop :=
  ∀ s q i e : ℕ, i < 2 ^ s → e ≤ s →
    let n := (2 ^ s * q + (2 ^ s - 1)) * 2 ^ s + i
    ∀ r ∈ Finset.Ico (s - e + 1) (s - e + 1 + e),
      2 ^ r ≤ 2 * ((n / 2 ^ e) % 2 ^ r)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2.H2 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  intro K
  let L := 2 * (2 ^ K * 2 ^ K) + K
  obtain ⟨b, hb⟩ := h1 L
  obtain ⟨q, hba, hab⟩ := nearby_binary_window b (2 ^ K) (Nat.two_pow_pos K)
  let a := (2 ^ K * q + (2 ^ K - 1)) * 2 ^ K
  change b ≤ a at hba
  change a < b + 2 * (2 ^ K * 2 ^ K) at hab
  refine ⟨a, ?_⟩
  intro j hj p hp
  let n := a + 1 + j
  change n.factorization p ≤ (n / p ^ n.factorization p).centralBinom.factorization p
  by_cases hp2 : p = 2
  · subst p
    have hn : n = a + (j + 1) := by dsimp only [n]; omega
    rw [hn]
    let e := (a + (j + 1)).factorization 2
    have hi : j + 1 < 2 ^ K := lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
    have he : e ≤ K :=
      (binary_exponent_lt K (2 ^ K * q + (2 ^ K - 1)) (j + 1) (by omega) hi).le
    exact binary_carry_bound ((a + (j + 1)) / 2 ^ e) (K - e) e (h2 K q (j + 1) e hi he)
  · have hpgt : 2 < p := by
      have h := hp.two_le
      omega
    have hm : n ∈ Finset.Ioc b (b + L) := by
      apply Finset.mem_Ioc.mpr
      dsimp only [n, L]
      exact ⟨by omega, by omega⟩
    exact (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).1 (hb n hm p hp hpgt)

end OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2_H2_R2
