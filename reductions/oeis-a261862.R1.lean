import OMAStatements.S_oeis_a261862

/-!
The existence direction suffices for A261862. The exclusions follow from a
characteristic-two calculation for roots of both trinomials in an adjoined
field. It forces any common-factor index dividing a number of the form
`2^p+1` to be divisible by 3.
-/

namespace OMA.R_oeis_a261862_R1
open OMA.S_oeis_a261862 Polynomial
private abbrev P := Polynomial (ZMod 2)

private theorem plus_self_zero {F : Type*} [Ring F] [CharP F 2] (x : F) : x + x = 0 := by
  rw [← two_mul]
  simpa using congrArg (fun z : F => z * x) (CharP.cast_eq_zero F 2)

private theorem one_add_pow_degree (n : ℕ) : (1 + X ^ n : P).natDegree = n := by
  simpa only [add_comm, map_one] using
    (Polynomial.natDegree_X_pow_add_C (R := ZMod 2) (n := n) (r := 1))

private theorem mersenne_hit (p : ℕ) (hp : 2 ≤ p) : HasCommonFactor (2 ^ p - 1) := by
  let n := 2 ^ p - 1
  have hq : 4 ≤ 2 ^ p := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hp
  have hn : n + 1 = 2 ^ p := by dsimp [n]; omega
  have ho : Odd n := by
    have he : Even (2 ^ p : ℕ) := even_two.pow_of_ne_zero (by omega)
    rw [← hn] at he
    obtain ⟨k, hk⟩ := he
    exact ⟨k - 1, by omega⟩
  let X₀ : P := X
  let u : P := 1 + X₀ ^ n
  let v : P := 1 + (1 + X₀) ^ n
  have hprod : X₀ * u = (1 + X₀) * v := by
    dsimp [u, v]
    rw [mul_add, mul_add, mul_one, mul_one, ← pow_succ', ← pow_succ', hn, add_pow_char_pow]
    simp only [one_pow]
    linear_combination -(plus_self_zero (1 : P))
  have hv : X₀ * (u + v) = v := by
    rw [mul_add, hprod]
    linear_combination (plus_self_zero (X₀ * v))
  have hu : (1 + X₀) * (u + v) = u := by
    calc
      (1 + X₀) * (u + v) = u + v + X₀ * (u + v) := by ring
      _ = u := by rw [hv]; linear_combination plus_self_zero v
  have hdeg : 0 < (u + v).natDegree := by
    by_contra! he
    have h0 : (u + v).natDegree = 0 := by omega
    have hle := Polynomial.natDegree_mul_le (p := 1 + X₀) (q := u + v)
    rw [hu, h0, add_zero] at hle
    have ha : (1 + X₀).natDegree = 1 := by
      simpa [X₀] using one_add_pow_degree 1
    have hb : u.natDegree = n := one_add_pow_degree n
    rw [ha, hb] at hle
    omega
  exact ⟨ho, u + v, hdeg, ⟨1 + X₀, by rw [mul_comm, hu]⟩,
    ⟨X₀, by rw [mul_comm, hv]⟩⟩

private theorem three_dvd_of_unit_circle {n p : ℕ} (hit : HasCommonFactor n)
    (hdvd : n ∣ 2 ^ p + 1) : 3 ∣ n := by
  obtain ⟨_, f, hf, hfu, hfv⟩ := hit
  obtain ⟨g, hg, hgf⟩ := Polynomial.exists_irreducible_of_natDegree_pos hf
  have : Fact (Irreducible g) := ⟨hg⟩
  have : CharP (AdjoinRoot g) 2 := charP_of_injective_ringHom
    (AdjoinRoot.of g).injective 2
  let x := AdjoinRoot.root g
  have hn : x ^ n = 1 := by
    have h := AdjoinRoot.mk_eq_zero.mpr (hgf.trans hfu)
    simp only [map_add, map_one, map_pow, AdjoinRoot.mk_X] at h
    change 1 + x ^ n = 0 at h
    linear_combination h - plus_self_zero (1 : AdjoinRoot g)
  have hm : (1 + x) ^ n = 1 := by
    have h := AdjoinRoot.mk_eq_zero.mpr (hgf.trans hfv)
    simp only [map_add, map_one, map_pow, AdjoinRoot.mk_X] at h
    change 1 + (1 + x) ^ n = 0 at h
    linear_combination h - plus_self_zero (1 : AdjoinRoot g)
  have raise {a : AdjoinRoot g} (ha : a ^ n = 1) : a ^ (2 ^ p + 1) = 1 := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, pow_mul, ha, one_pow]
  have hx := raise hn
  have hy := raise hm
  rw [pow_succ] at hx hy
  rw [add_pow_char_pow _ _ 2, one_pow] at hy
  have hs : 1 + x + x ^ (2 ^ p) + x ^ (2 ^ p) * x = 1 := by
    linear_combination hy
  have he : x ^ (2 ^ p) = 1 + x := by
    linear_combination hs - hx - plus_self_zero x - plus_self_zero (1 : AdjoinRoot g)
  have hr : x ^ 2 + x + 1 = 0 := by
    rw [he] at hx
    linear_combination hx + plus_self_zero (1 : AdjoinRoot g)
  have hx3 : x ^ 3 = 1 := by
    linear_combination (x - 1) * hr
  have hxo : orderOf x ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hx3
  have hxne : x ≠ 1 := by
    intro hx1
    rw [hx1, plus_self_zero] at hy
    simp at hy
  have hox : orderOf x = 3 := (Nat.dvd_prime (by decide)).mp hxo |>.resolve_left
    (fun h => hxne (orderOf_eq_one_iff.mp h))
  simpa only [hox] using (orderOf_dvd_iff_pow_eq_one.mpr hn : orderOf x ∣ n)

private theorem dvd_mersenne {n d : ℕ} (h : HasOrder n d) : n ∣ 2 ^ d - 1 := by
  have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  exact (Nat.modEq_iff_dvd' hpow).1 h.1.2.symm

private theorem proper_divisor_forbidden {n d m e : ℕ} (ht : IsTerm n) (ho : HasOrder n d)
    (hm : HasCommonFactor m) (hpos : 0 < e) (he : e < d) (hcong : Nat.ModEq m (2 ^ e) 1) :
    ¬ m ∣ n := by
  intro hdiv
  have hn : 0 < n := ht.1.1.pos
  have hle := Nat.le_of_dvd hn hdiv
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exact ht.2 m hlt hdiv hm
  · exact (not_le_of_gt he) (ho.2 ⟨hpos, hcong⟩)

private theorem no_order_twelve {n : ℕ} (ht : IsTerm n) (ho : HasOrder n 12) : False := by
  have h3 : ¬ 3 ∣ n := proper_divisor_forbidden ht ho
    (by simpa using mersenne_hit 2 (by decide)) (e := 2) (by decide) (by decide) (by decide)
  have h7 : ¬ 7 ∣ n := proper_divisor_forbidden ht ho
    (by simpa using mersenne_hit 3 (by decide)) (e := 3) (by decide) (by decide) (by decide)
  have hc3 : Nat.Coprime 3 n := ((Nat.coprime_or_dvd_of_prime (by decide : Nat.Prime 3)) n).resolve_right h3
  have hc7 : Nat.Coprime 7 n := ((Nat.coprime_or_dvd_of_prime (by decide : Nat.Prime 7)) n).resolve_right h7
  have hc : Nat.Coprime n 63 := by
    rw [show (63 : ℕ) = 3 ^ 2 * 7 by decide, Nat.coprime_mul_iff_right,
      Nat.coprime_pow_right_iff (by decide : 0 < 2)]
    exact ⟨hc3.symm, hc7.symm⟩
  have hd : n ∣ 63 * 65 := by simpa using dvd_mersenne ho
  exact h3 (three_dvd_of_unit_circle (p := 6) ht.1 (by simpa using hc.dvd_of_dvd_mul_left hd))

private theorem no_order_double_mersenne {n p : ℕ} (hp : Nat.Prime (2 ^ p - 1))
    (ht : IsTerm n) (ho : HasOrder n (2 * p)) : False := by
  have hp2 : 2 ≤ p := by
    by_contra! hh
    interval_cases p <;> norm_num at hp
  have hp0 : 0 < p := by omega
  have hpp : 1 ≤ (2 : ℕ) ^ p := Nat.one_le_two_pow
  have hdiv : n ∣ (2 ^ p - 1) * (2 ^ p + 1) := by
    convert dvd_mersenne ho using 1
    rw [mul_comm 2 p, pow_mul, pow_two]
    rw [Nat.sub_mul, Nat.mul_succ, one_mul]
    omega
  have hforbid : ¬ (2 ^ p - 1) ∣ n := proper_divisor_forbidden ht ho
    (mersenne_hit p hp2) (e := p) hp0 (by omega)
      ((Nat.modEq_iff_dvd' hpp).2 dvd_rfl).symm
  have hcop : Nat.Coprime n (2 ^ p - 1) := ((Nat.coprime_or_dvd_of_prime hp n).resolve_right hforbid).symm
  have h3 : 3 ∣ n := three_dvd_of_unit_circle ht.1 (hcop.dvd_of_dvd_mul_left hdiv)
  exact (proper_divisor_forbidden ht ho (by simpa using mersenne_hit 2 (by decide))
    (e := 2) (by decide) (by omega) (by decide)) h3

/-- Existence for the remaining orders divisible by four. -/
def H1 : Prop := ∀ d : ℕ, 0 < d → d % 4 = 0 →
    d ≠ 12 → (∀ p : ℕ, Nat.Prime (2 ^ p - 1) → d ≠ 2 * p) →
    ∃ n : ℕ, IsTerm n ∧ HasOrder n d

/-- Existence for the remaining orders congruent to two modulo four. -/
def H2 : Prop := ∀ d : ℕ, 0 < d → d % 4 = 2 →
    (∀ p : ℕ, Nat.Prime (2 ^ p - 1) → d ≠ 2 * p) →
    ∃ n : ℕ, IsTerm n ∧ HasOrder n d

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261862.main := by
  intro hFour hTwo d hd hde
  constructor
  · rintro ⟨n, ht, ho⟩
    refine ⟨fun hd12 => no_order_twelve ht (hd12 ▸ ho), ?_⟩
    intro p hp hep
    exact no_order_double_mersenne hp ht (hep ▸ ho)
  · rintro ⟨h12, hM⟩
    obtain ⟨k, hk⟩ := hde
    by_cases hh : d % 4 = 0
    · exact hFour d hd hh h12 hM
    · exact hTwo d hd (by omega) hM

end OMA.R_oeis_a261862_R1
