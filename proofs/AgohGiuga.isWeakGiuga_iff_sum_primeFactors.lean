import FormalConjectures.Wikipedia.AgohGiuga

namespace N0

open AgohGiuga Finset
open scoped Nat

lemma L0 {n m : ℕ} (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ m) : n ∣ m := by
  by_cases hm : m = 0
  · simp [hm]
  rw [← Nat.prod_primeFactors_of_squarefree hsq, Nat.prod_primeFactors_dvd_iff hm]
  exact fun p hp => Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h p hp, hm⟩

lemma L1 {n : ℕ} (hn0 : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, p ∣ n / p - 1) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpn : p ∣ n := dvd_trans (dvd_mul_right p p) hpp
  have h2 := h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩)
  rcases hpp with ⟨k, hk⟩
  have hge1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn) hp.pos
  exact hp.not_dvd_one ((Nat.dvd_add_right h2).mp (by
    rw [Nat.sub_add_cancel hge1]
    exact ⟨k, by rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]⟩))

lemma L2 {n m : ℕ} (hn0 : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, p ∣ m ↔ p ∣ n / p - 1) :
    n ∣ m ↔ Squarefree n ∧ ∀ p ∈ n.primeFactors, p ∣ n / p - 1 := by
  refine ⟨fun hd => ?_, fun ⟨hsq, h4⟩ =>
    L0 hsq fun p hp => (h p hp).mpr (h4 p hp)⟩
  have h4 : ∀ p ∈ n.primeFactors, p ∣ n / p - 1 := fun p hp =>
    (h p hp).mp (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd)
  exact ⟨L1 hn0 h4, h4⟩

lemma L3 (q d k : ℕ) :
    ((∑ i ∈ range (q * d), i ^ k : ℕ) : ZMod d) =
      (q : ZMod d) * ∑ r ∈ range d, (r : ZMod d) ^ k := by
  induction q with
  | zero =>
    simp
  | succ q ih =>
    rw [add_mul, one_mul, sum_range_add, Nat.cast_add, ih]
    have h5 : ((∑ r ∈ range d, (q * d + r) ^ k : ℕ) : ZMod d) =
        ∑ r ∈ range d, (r : ZMod d) ^ k := by
      push_cast
      refine sum_congr rfl fun r _ => ?_
      simp
    rw [h5]
    push_cast
    ring

lemma L4 {n p : ℕ} (hn : 1 < n) (hp_mem : p ∈ n.primeFactors) :
    ∑ r ∈ range p, (r : ZMod p) ^ φ n = -1 := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc⟩ : p - 1 ∣ φ n := by
    rw [← Nat.totient_prime hp]
    exact Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp_mem)
  rw [← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot hp.pos]
  rw [Nat.cast_zero, zero_pow (Nat.totient_pos.mpr (by omega)).ne', zero_add]
  have h6 : ∑ r ∈ Ico 1 p, (r : ZMod p) ^ φ n = ∑ _r ∈ Ico 1 p, (1 : ZMod p) := by
    refine sum_congr rfl fun r hr => ?_
    rcases mem_Ico.mp hr with ⟨hr1, hrp⟩
    have h7 : (r : ZMod p) ≠ 0 := fun h0 =>
      absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff r p).mp h0)) (by omega)
    rw [hc, pow_mul, ZMod.pow_card_sub_one_eq_one h7, one_pow]
  rw [h6, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
    Nat.cast_sub hp.pos, ZMod.natCast_self, Nat.cast_one, zero_sub]

lemma L5 {n k : ℕ} (hk : 0 < k) :
    ∑ i ∈ Ioo 0 n, i ^ k = ∑ i ∈ range n, i ^ k := by
  by_cases hn : n = 0
  · simp [hn]
  have h8 : range n = insert 0 (Ioo 0 n) := by
    ext x
    simp only [mem_range, mem_insert, mem_Ioo]
    omega
  rw [h8, sum_insert (by simp), zero_pow hk.ne', zero_add]

lemma L6 {n : ℕ} (hn : n.Composite) :
    IsWeakGiuga n ↔ Squarefree n ∧ ∀ p ∈ n.primeFactors, p ∣ n / p - 1 := by
  have hn1 : 1 < n := hn.1
  have hn0 : n ≠ 0 := by omega
  have hφ_pos : 0 < φ n := Nat.totient_pos.mpr (by omega)
  have h9 : ∀ p ∈ n.primeFactors,
      p ∣ 1 + ∑ i ∈ Ioo 0 n, i ^ φ n ↔ p ∣ n / p - 1 := by
    intro p hp_mem
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have hge1 : 1 ≤ n / p :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hpn) (Nat.prime_of_mem_primeFactors hp_mem).pos
    rw [L5 hφ_pos, ← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
    have h10 : ((∑ i ∈ range n, i ^ φ n : ℕ) : ZMod p) = -((n / p : ℕ) : ZMod p) := by
      have h := L3 (n / p) p (φ n)
      rwa [Nat.div_mul_cancel hpn, L4 hn1 hp_mem, mul_neg_one] at h
    rw [Nat.cast_add, Nat.cast_one, h10, Nat.cast_sub hge1, Nat.cast_one]
    constructor <;> intro h <;> linear_combination -h
  constructor
  · rintro ⟨_, hdvd⟩
    exact (L2 hn0 h9).mp hdvd
  · exact fun h => ⟨hn, (L2 hn0 h9).mpr h⟩

lemma L7 {n : ℕ} (hn : n.Composite) :
    (∃ m : ℕ, ∑ p ∈ n.primeFactors, (1 / p : ℚ) - 1 / n = m) ↔
      Squarefree n ∧ ∀ p ∈ n.primeFactors, p ∣ n / p - 1 := by
  have hn1 : 1 < n := hn.1
  have hn0 : n ≠ 0 := by omega
  have h11 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  set S : ℕ := ∑ p ∈ n.primeFactors, n / p
  have h12 : 1 ≤ S := by
    rcases Nat.nonempty_primeFactors.mpr hn1 with ⟨p0, hp0⟩
    have h1 : 1 ≤ n / p0 := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp0))
      (Nat.prime_of_mem_primeFactors hp0).pos
    exact le_trans h1 (single_le_sum (f := fun p => n / p) (fun _ _ => Nat.zero_le _) hp0)
  have h13 : (n : ℚ) * (∑ p ∈ n.primeFactors, (1 / p : ℚ) - 1 / n) = ((S - 1 : ℕ) : ℚ) := by
    rw [mul_sub, mul_sum, mul_one_div_cancel h11, Nat.cast_sub h12, Nat.cast_one]
    congr 1
    push_cast [S]
    refine sum_congr rfl fun p hp => ?_
    have h14 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hmul : ((n / p : ℕ) : ℚ) * (p : ℚ) = (n : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)
    rw [mul_one_div, div_eq_iff h14]
    exact hmul.symm
  have h15 : (∃ m : ℕ, ∑ p ∈ n.primeFactors, (1 / p : ℚ) - 1 / n = m) ↔ n ∣ S - 1 := by
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, Nat.cast_injective (R := ℚ) ?_⟩
      rw [← h13, hm, Nat.cast_mul]
    · rintro ⟨m, hm⟩
      refine ⟨m, mul_left_cancel₀ h11 ?_⟩
      rw [h13, hm, Nat.cast_mul]
  have h16 : ∀ p ∈ n.primeFactors, p ∣ S - 1 ↔ p ∣ n / p - 1 := by
    intro p hp
    have h17 : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hge1 : 1 ≤ n / p :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)) h17.pos
    have hsplit : S = n / p + ∑ q ∈ n.primeFactors.erase p, n / q :=
      (add_sum_erase n.primeFactors (fun q => n / q) hp).symm
    have h18 : S - 1 = (n / p - 1) + ∑ q ∈ n.primeFactors.erase p, n / q := by
      omega
    have h19 : p ∣ ∑ q ∈ n.primeFactors.erase p, n / q := by
      refine dvd_sum fun q hq => ?_
      rcases mem_erase.mp hq with ⟨hqp, hq_mem⟩
      have h20 : Nat.Coprime p q :=
        (Nat.coprime_primes h17 (Nat.prime_of_mem_primeFactors hq_mem)).mpr (Ne.symm hqp)
      have hmul : p ∣ (n / q) * q := by
        rw [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hq_mem)]
        exact Nat.dvd_of_mem_primeFactors hp
      exact h20.dvd_of_dvd_mul_right hmul
    rw [h18, Nat.dvd_add_left h19]
  rw [h15]
  exact L2 hn0 h16

end N0

theorem OMA.solution : type_of% @AgohGiuga.isWeakGiuga_iff_sum_primeFactors := by
  intro n hn
  exact (N0.L6 hn).trans
    (N0.L7 hn).symm

