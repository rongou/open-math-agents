import OMAStatements.S_oeis_a368609

namespace OMA.S_oeis_a368609

open Finset

lemma oma_cutoff (n j : ℕ) : j ≤ (Nat.sqrt (8*n+1) - 1)/2 ↔ j*(j+1) ≤ 2*n := by
  have hs : 1 ≤ Nat.sqrt (8*n+1) := Nat.le_sqrt.mpr (by omega)
  have h : j ≤ (Nat.sqrt (8*n+1) - 1)/2 ↔ 2*j+1 ≤ Nat.sqrt (8*n+1) := by omega
  rw [h, Nat.le_sqrt]
  constructor <;> intro hh <;> nlinarith only [hh]

lemma oma_divisor (r p d : ℕ) (hp : Nat.Prime p) (hb : 2*r+3 ≤ p)
    (hd : d ∣ p*(2*p+2*r+1)) : d ≤ p ∨ 2*p+2*r+1 ≤ d := by
  let e := 2*p+2*r+1
  change d ∣ p*e at hd
  change d ≤ p ∨ e ≤ d
  by_contra! hh
  have he3 : e < 3*p := by dsimp [e]; omega
  obtain ⟨k, hk⟩ := hd
  have hdv : p ∣ d*k := hk ▸ dvd_mul_right p e
  rcases hp.dvd_mul.mp hdv with ⟨a, ha⟩ | ⟨b, hkb⟩
  · have ha1 : 1 < a := by
      by_contra! h
      have hm := Nat.mul_le_mul_left p h
      simp only [mul_one, ← ha] at hm
      omega
    have ha3 : a < 3 := by
      by_contra! h
      have hm := Nat.mul_le_mul_left p h
      rw [← ha, mul_comm p 3] at hm
      omega
    have ha2 : a = 2 := by omega
    have hcancel : p*e = p*(2*k) := by simpa [ha, ha2, mul_assoc] using hk
    have heq := Nat.eq_of_mul_eq_mul_left hp.pos hcancel
    dsimp [e] at heq
    omega
  · have hc : p*e = p*(d*b) := by rw [hk, hkb]; ac_rfl
    have heq := Nat.eq_of_mul_eq_mul_left hp.pos hc
    have hb1 : 1 < b := by
      by_contra! h
      have hm := Nat.mul_le_mul_left d h
      simp only [mul_one, ← heq] at hm
      omega
    have hb3 : b < 3 := by
      by_contra! h
      have hm := Nat.mul_le_mul_left d h
      rw [← heq, mul_comm d 3] at hm
      omega
    have hb2 : b = 2 := by omega
    rw [hb2, mul_comm d 2] at heq
    dsimp [e] at heq
    omega

lemma oma_ceil (r p : ℕ) (hp : 2 ≤ p) :
    Int.ceil ((((p*(2*p+2*r+1) : ℕ) : ℝ) + 1) / (2*(p : ℝ)) - (2*(p : ℝ))/2) = (r : ℤ)+1 := by
  have hpq : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hden : 0 < 2*(p : ℝ) := by linarith
  apply le_antisymm
  · apply Int.ceil_le.mpr
    push_cast
    rw [sub_le_iff_le_add, div_le_iff₀ hden]
    nlinarith only [hpq]
  · apply Int.le_ceil_iff.mpr
    push_cast
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hden]
    nlinarith only [hpq]

lemma oma_witness (r : ℕ) : ∃ n, NoMiddle n ∧ HasGap n (2 * (r : ℤ)) := by
  obtain ⟨p, hb, hp⟩ := Nat.exists_infinite_primes (2*r+3)
  let e := 2*p+2*r+1
  let n := p*e
  have hp0 := hp.pos
  have he : 2*p < e := by dsimp [e]; omega
  have he0 : 0 < e := by omega
  have hdiv (d : ℕ) (hd : d ∣ n) : d ≤ p ∨ e ≤ d := oma_divisor r p d hp hb hd
  refine ⟨n, ⟨Nat.mul_pos hp0 he0, ?_⟩, ?_⟩
  · intro d hd hmid
    rcases hdiv d hd with h | h
    · have hs : d^2 ≤ p^2 := Nat.pow_le_pow_left h 2
      have hlt := Nat.mul_lt_mul_of_pos_left he hp0
      have hmid' : p*e ≤ 2*d^2 := hmid.1
      nlinarith only [hs, hlt, hmid']
    · have hs : e^2 ≤ d^2 := Nat.pow_le_pow_left h 2
      have hlt := Nat.mul_lt_mul_of_pos_right he he0
      have hmid' : d^2 < 2*(p*e) := hmid.2
      nlinarith only [hs, hlt, hmid']
  · let t := (Nat.sqrt (8*n+1) - 1)/2
    let s := 2*p-1
    have hrow (j : ℕ) : j ≤ t ↔ j*(j+1) ≤ 2*n := oma_cutoff n j
    have hlo : 2*p ≤ t := by
      apply (hrow _).2
      simpa [n, mul_assoc] using Nat.mul_le_mul_left (2*p) (show 2*p+1 ≤ e by omega)
    have hhi : t < e := by
      by_contra! h
      have hle := (hrow e).1 h
      have hlt := Nat.mul_lt_mul_of_pos_right (show 2*p < e+1 by omega) he0
      nlinarith only [hle, hlt, show n = p*e from rfl]
    have hzero (j : ℕ) (hj : 2*p ≤ j) (hj' : j < e) : width n j = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨hdj, hjd, hdv⟩ := Finset.mem_filter.mp hd
      have hdle := (Finset.mem_Icc.mp hdj).2
      rcases hdiv d hdv with h | h <;> omega
    have hone : width n s = 1 := by
      unfold width
      have hset : ((Icc 1 s).filter (fun d => s < 2*d ∧ d ∣ n)) = {p} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, hds⟩, hsd, hd⟩
          dsimp [s] at *
          rcases hdiv d hd with h | h <;> omega
        · intro hd
          subst d
          refine ⟨⟨by omega, ?_⟩, ?_, dvd_mul_right p e⟩ <;> dsimp [s] <;> omega
      rw [hset, Finset.card_singleton]
    have hsr : InRow n s := by
      refine ⟨?_, (hrow _).1 ?_⟩ <;> dsimp [s] <;> omega
    refine ⟨t, s, ⟨⟨by omega, (hrow _).1 le_rfl⟩, ?_⟩, hzero t hlo hhi,
      ⟨⟨hsr, hone⟩, ?_⟩, ?_⟩
    · intro j hj
      exact (hrow j).2 hj.2
    · intro j hj
      change InRow n j ∧ width n j = 1 at hj
      have hjt := (hrow j).2 hj.1.2
      show j ≤ s
      by_contra! hn
      have h0 := hzero j (by dsimp [s] at hn; omega) (by omega)
      omega
    · have hcast : (s : ℝ) + 1 = 2*(p : ℝ) := by
        exact_mod_cast (show s+1 = 2*p by dsimp [s]; omega)
      rw [hcast, show n = p*(2*p+2*r+1) from rfl, oma_ceil r p hp.two_le]
      ring

end OMA.S_oeis_a368609

open OMA.S_oeis_a368609

theorem OMA.solution : type_of% @OMA.S_oeis_a368609.main := by
  exact oma_witness
