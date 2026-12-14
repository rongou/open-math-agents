import OMAStatements.S_oeis_a062647
import Mathlib

namespace OMA_Helpers

open OMA.S_oeis_a062647

lemma gap_strictMono : StrictMono gap := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h1 : 80^n ≤ 81^n := Nat.pow_le_pow_left (by norm_num) n
  have h2 : 0 < 80^n := by positivity
  unfold gap
  rw [pow_succ, pow_succ]
  generalize 81^n = a at *
  generalize 80^n = b at *
  omega

lemma gap_zero : gap 0 = 0 := by simp [gap]
lemma gap_one : gap 1 = 1 := by simp [gap]

lemma even_case (m : ℕ) (hq : (gap (2*m)).Prime) : False := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [gap] at hq
    exact Nat.not_prime_zero hq
  have hab : 80^m ≤ 81^m := Nat.pow_le_pow_left (by norm_num) m
  have h1 : 0 < 80^m := by positivity
  have h2 : 0 < 81^m := by positivity
  have hfac : gap (2*m) = (81^m + 80^m) * (81^m - 80^m) := by
    unfold gap
    rw [pow_mul', pow_mul', sq, sq]
    exact Nat.mul_self_sub_mul_self_eq _ _
  have hdvd : (81^m + 80^m) ∣ gap (2*m) := ⟨_, hfac⟩
  rcases (Nat.dvd_prime hq).mp hdvd with h | h
  · omega
  · rw [hfac] at h
    have h3 : 81^m - 80^m = 1 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 81^m + 80^m by omega)
      rw [mul_one]
      exact h.symm
    have h4 : gap m = gap 1 := by rw [gap_one]; exact h3
    have h5 : m = 1 := gap_strictMono.injective h4
    subst h5
    norm_num [gap] at hq

lemma odd_case (k q : ℕ) (hq : q.Prime) (hqd : q = gap k) (hk : Odd k) :
    2 * k ∣ q - 1 := by
  have hk0 : 0 < k := hk.pos
  have hqd' : q = 81^k - 80^k := hqd
  have : Fact q.Prime := ⟨hq⟩
  have hle : ∀ n, 80^n ≤ 81^n := fun n => Nat.pow_le_pow_left (by norm_num) n
  have hcast : (81 : ZMod q)^k = 80^k := by
    have h1 : ((81^k - 80^k : ℕ) : ZMod q) = 0 := by
      rw [← hqd']; exact ZMod.natCast_self q
    rw [Nat.cast_sub (hle k)] at h1
    push_cast at h1
    exact sub_eq_zero.mp h1
  have h80 : (80 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hk0.ne'] at hcast
    have h81 : (81 : ZMod q) = 0 := (pow_eq_zero_iff hk0.ne').mp hcast
    have h' : (81 : ZMod q) - 80 = 1 := by norm_num
    rw [h81, h] at h'
    simp at h'
  have hu : ((81 : ZMod q) / 80)^k = 1 := by
    rw [div_pow, hcast]; exact div_self (pow_ne_zero _ h80)
  have hd : orderOf ((81 : ZMod q) / 80) ∣ k := orderOf_dvd_of_pow_eq_one hu
  have hu0 : ((81 : ZMod q) / 80) ≠ 0 := by
    intro h; rw [h, zero_pow hk0.ne'] at hu; exact zero_ne_one hu
  have hdpos : 0 < orderOf ((81 : ZMod q) / 80) :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk0, hu⟩).orderOf_pos
  have hdk : orderOf ((81 : ZMod q) / 80) = k := by
    by_contra hne
    have hlt : orderOf ((81 : ZMod q) / 80) < k := lt_of_le_of_ne (Nat.le_of_dvd hk0 hd) hne
    generalize hdd : orderOf ((81 : ZMod q) / 80) = d at *
    have hud : ((81 : ZMod q) / 80)^d = 1 := by rw [← hdd]; exact pow_orderOf_eq_one _
    rw [div_pow] at hud
    have hud2 : (81 : ZMod q)^d = 80^d := (div_eq_one_iff_eq (pow_ne_zero _ h80)).mp hud
    have h1 : ((81^d - 80^d : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_sub (hle d)]
      push_cast
      exact sub_eq_zero.mpr hud2
    have h2 : q ∣ gap d := (ZMod.natCast_eq_zero_iff _ _).mp h1
    have h3 : 0 < gap d := by
      have := gap_strictMono hdpos
      rw [gap_zero] at this
      exact this
    have h4 := Nat.le_of_dvd h3 h2
    have h5 := gap_strictMono hlt
    omega
  have hdvd : k ∣ q - 1 := by
    rw [← hdk]; exact ZMod.orderOf_dvd_card_sub_one hu0
  have hqodd : ¬ Even q := by
    rw [hqd']
    intro he
    rw [Nat.even_sub (hle k), Nat.even_pow, Nat.even_pow] at he
    have h80e : Even 80 := by decide
    have h81 : ¬ Even 81 := by decide
    have := he.mpr ⟨h80e, hk0.ne'⟩
    exact h81 this.1
  have hq2 : Odd q := by
    rcases hq.eq_two_or_odd' with h | h
    · exact absurd (by rw [h]; decide) hqodd
    · exact h
  have h2d : 2 ∣ q - 1 := by
    obtain ⟨t, ht⟩ := hq2
    exact ⟨t, by omega⟩
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_comm.mp hk.coprime_two_right) h2d hdvd

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a062647.main := by
  intro k p hq hp hd
  have hpq : p = OMA.S_oeis_a062647.gap k := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | hk
  · exfalso
    have : k = 2 * m := by omega
    subst this
    exact OMA_Helpers.even_case m hq
  · have h := OMA_Helpers.odd_case k p hp hpq hk
    obtain ⟨n, hn⟩ := h
    have hp2 := hp.two_le
    refine ⟨n, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; omega
      · exact h0
    · have : p - 1 = 2 * k * n := hn
      have : p = 2 * k * n + 1 := by omega
      rw [this]; ring
