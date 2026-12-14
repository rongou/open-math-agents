import OMAReductions.R_oeis_a282161_R1_H2_R1

namespace A282161PrimitiveMultiplicity

open OMA.S_oeis_a282161
open OMA.R_oeis_a282161_R1_H2_R1 (finite_witnesses ternary)

private abbrev Rep := ℕ × ℕ × ℕ × ℕ

private lemma two_reps {n : ℕ} {u v : Rep}
    (hu : P n u.1 u.2.1 u.2.2.1 u.2.2.2)
    (hv : P n v.1 v.2.1 v.2.2.1 v.2.2.2) (hne : u ≠ v) :
    1 < a n :=
  (Set.one_lt_ncard (finite_witnesses n)).mpr ⟨u, hu, v, hv, hne⟩

private lemma small_three : 1 < a 3 := by
  refine two_reps (u := (0, 1, 1, 1)) (v := (1, 1, 0, 1)) ?_ ?_ (by decide)
  · exact ternary (by decide) (by decide)
  · exact ⟨by decide, ⟨1, by decide⟩, ⟨13, by decide⟩, by decide⟩

private lemma small_four : 1 < a 4 := by
  refine two_reps (u := (0, 0, 0, 2)) (v := (1, 1, 1, 1)) ?_ ?_ (by decide)
  · exact ternary (by decide) (by decide)
  · exact ⟨by decide, ⟨1, by decide⟩, ⟨13, by decide⟩, by decide⟩

private lemma small_twelve : 1 < a 12 := by
  refine two_reps (u := (0, 2, 2, 2)) (v := (1, 1, 1, 3)) ?_ ?_ (by decide)
  · exact ternary (by decide) (by decide)
  · exact ⟨by decide, ⟨1, by decide⟩, ⟨13, by decide⟩, by decide⟩

private lemma odd_prime_divisor (t : ℕ) (ht : 2 < t) (h4 : ¬ 4 ∣ t) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ t := by
  by_cases h2 : 2 ∣ t
  · obtain ⟨m, hm⟩ := h2
    obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd (n := m) (by omega)
    refine ⟨p, hp, ?_, ⟨2 * k, by rw [hm, hk]; ring⟩⟩
    intro he
    subst p
    exact h4 ⟨k, by rw [hm, hk]; ring⟩
  · obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd (n := t) (by omega)
    refine ⟨p, hp, ?_, hpt⟩
    intro he
    exact h2 (he ▸ hpt)

private lemma prime_data {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ b c d e : ℤ, 0 < b^2 + c^2 ∧ 0 < d^2 + e^2 ∧
      (b^2 + c^2) + (d^2 + e^2) = (p : ℤ) ∧
      (b^2 + c^2) - (d^2 + e^2) ≠ 0 := by
  have hns (k : ℕ) : k^2 ≠ p := by
    intro he
    have hdiv : k ∣ p := ⟨k, by simpa [pow_two] using he.symm⟩
    rcases (Nat.dvd_prime hp).mp hdiv with hk | hk
    · have hle := hp.two_le
      rw [hk] at he
      norm_num at he
      omega
    · have hle : p * 2 ≤ p * p := Nat.mul_le_mul_left p hp.two_le
      rw [hk, pow_two] at he
      have hpos := hp.two_le
      omega
  have regroup (b c d e : ℕ) (hs : (b^2 + c^2) + (d^2 + e^2) = p)
      (hz : ¬ 0 < d^2 + e^2) :
      ∃ B C D E : ℕ, 0 < B^2 + C^2 ∧ 0 < D^2 + E^2 ∧
        (B^2 + C^2) + (D^2 + E^2) = p := by
    have hb : b ≠ 0 := by
      intro he
      simp [he] at hs
      exact hns c (by omega)
    have hc : c ≠ 0 := by
      intro he
      simp [he] at hs
      exact hns b (by omega)
    have hb' : 0 < b^2 := pow_pos (Nat.pos_of_ne_zero hb) _
    have hc' : 0 < c^2 := pow_pos (Nat.pos_of_ne_zero hc) _
    exact ⟨b, d, c, e, by omega, by omega, by omega⟩
  obtain ⟨b, c, d, e, he⟩ := Nat.sum_four_squares p
  have hs : (b^2 + c^2) + (d^2 + e^2) = p := by
    omega
  have hgroup : ∃ B C D E : ℕ, 0 < B^2 + C^2 ∧ 0 < D^2 + E^2 ∧
      (B^2 + C^2) + (D^2 + E^2) = p := by
    by_cases hbc : 0 < b^2 + c^2
    · by_cases hde : 0 < d^2 + e^2
      · exact ⟨b, c, d, e, hbc, hde, hs⟩
      · exact regroup b c d e hs hde
    · exact regroup d e b c (by omega) hbc
  obtain ⟨B, C, D, E, hBC, hDE, hsum⟩ := hgroup
  refine ⟨(B : ℤ), (C : ℤ), (D : ℤ), (E : ℤ), ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hBC
  · exact_mod_cast hDE
  · exact_mod_cast hsum
  · intro hzero
    have heq : B^2 + C^2 = D^2 + E^2 := by
      exact_mod_cast (sub_eq_zero.mp hzero)
    have hdvd : 2 ∣ p := ⟨B^2 + C^2, by omega⟩
    rcases (Nat.dvd_prime hp).mp hdvd with h | h
    · omega
    · exact hp2 h.symm

private lemma abs_sq (z : ℤ) : (z.natAbs : ℤ)^2 = z^2 := by
  calc
    (z.natAbs : ℤ)^2 = ((z.natAbs * z.natAbs : ℕ) : ℤ) := by
      push_cast
      ring
    _ = ((z * z).natAbs : ℤ) := by rw [Int.natAbs_mul]
    _ = z * z := Int.natAbs_of_nonneg (mul_self_nonneg z)
    _ = z^2 := by ring

private lemma abs_pos {z : ℤ} (hz : z ≠ 0) : 0 < z.natAbs := by
  apply Nat.pos_of_ne_zero
  intro he
  have he' : z * z = 0 := by
    simpa [he, pow_two] using (abs_sq z).symm
  exact hz ((mul_eq_zero.mp he').elim id id)

private lemma scaled_sum {p m k : ℕ} {x y z : ℤ}
    (hs : x^2 + y^2 + z^2 = (k : ℤ) * (p : ℤ)^2) :
    (m * x.natAbs)^2 + (m * y.natAbs)^2 + (m * z.natAbs)^2 =
      k * (p * m)^2 := by
  have hn : x.natAbs^2 + y.natAbs^2 + z.natAbs^2 = k * p^2 := by
    have hi : (x.natAbs : ℤ)^2 + (y.natAbs : ℤ)^2 + (z.natAbs : ℤ)^2 =
        (k : ℤ) * (p : ℤ)^2 := by
      simpa only [abs_sq] using hs
    exact_mod_cast hi
  calc
    (m * x.natAbs)^2 + (m * y.natAbs)^2 + (m * z.natAbs)^2 =
        m^2 * (x.natAbs^2 + y.natAbs^2 + z.natAbs^2) := by ring
    _ = k * (p * m)^2 := by rw [hn]; ring

private lemma prime_square {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : 0 < m) : 1 < a ((p * m)^2) := by
  obtain ⟨b, c, d, e, hBC, hDE, hs, hne⟩ := prime_data hp hp2
  let x : ℤ := 2 * (c * d + b * e)
  let y : ℤ := 2 * (c * e - b * d)
  let z : ℤ := (b^2 + c^2) - (d^2 + e^2)
  have hsum : x^2 + y^2 + z^2 = (p : ℤ)^2 := by
    rw [← hs]
    dsimp [x, y, z]
    ring
  have hxy : 0 < x^2 + y^2 := by
    have he : x^2 + y^2 = 4 * (b^2 + c^2) * (d^2 + e^2) := by
      dsimp [x, y]
      ring
    rw [he]
    exact mul_pos (mul_pos (by norm_num) hBC) hDE
  have hn : (m * x.natAbs)^2 + (m * y.natAbs)^2 + (m * z.natAbs)^2 =
      (p * m)^2 := by
    have h := scaled_sum (p := p) (m := m) (k := 1) (x := x) (y := y) (z := z)
      (by simpa only [Nat.cast_one, one_mul] using hsum)
    rwa [one_mul] at h
  refine two_reps
    (u := (0, m * x.natAbs, m * y.natAbs, m * z.natAbs))
    (v := (0, 0, 0, p * m)) ?_ ?_ ?_
  · exact ternary (Nat.mul_pos hm (abs_pos hne)) hn
  · exact ternary (Nat.mul_pos hp.pos hm) (by simp)
  · intro he
    have hx := congrArg (fun v : Rep => v.2.1) he
    have hy := congrArg (fun v : Rep => v.2.2.1) he
    change m * x.natAbs = 0 at hx
    change m * y.natAbs = 0 at hy
    have hx' := (mul_eq_zero.mp hx).resolve_left (Nat.ne_of_gt hm)
    have hy' := (mul_eq_zero.mp hy).resolve_left (Nat.ne_of_gt hm)
    rw [← abs_sq x, ← abs_sq y, hx', hy'] at hxy
    norm_num at hxy

private def q₁ (b c d e x y z : ℤ) : ℤ :=
  ((b^2 + c^2) - (d^2 + e^2)) * x +
    2 * (c*d - b*e) * y + 2 * (c*e + b*d) * z

private def q₂ (b c d e x y z : ℤ) : ℤ :=
  2 * (c*d + b*e) * x + (b^2 - c^2 + d^2 - e^2) * y +
    2 * (d*e - b*c) * z

private def q₃ (b c d e x y z : ℤ) : ℤ :=
  2 * (c*e - b*d) * x + 2 * (d*e + b*c) * y +
    (b^2 - c^2 - d^2 + e^2) * z

private lemma q_norm (b c d e x y z : ℤ) :
    q₁ b c d e x y z ^ 2 + q₂ b c d e x y z ^ 2 + q₃ b c d e x y z ^ 2 =
      ((b^2 + c^2) + (d^2 + e^2))^2 * (x^2 + y^2 + z^2) := by
  unfold q₁ q₂ q₃
  ring

private lemma eq_or_neg {x y : ℤ} (h : x^2 = y^2) : x = y ∨ x = -y := by
  have hz : (x - y) * (x + y) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hz with hz | hz
  · left
    omega
  · right
    omega

private lemma off_diagonal {t x y z : ℕ} (ht : 0 < t)
    (hx : x ≠ t) (hs : x^2 + y^2 + z^2 = 3 * t^2) :
    1 < a (3 * t^2) := by
  have hbase : P (3 * t^2) 0 t t t := ternary ht (by ring)
  by_cases hz : 0 < z
  · exact two_reps (u := (0, x, y, z)) (v := (0, t, t, t))
      (ternary hz hs) hbase (fun he => hx (congrArg (fun v : Rep => v.2.1) he))
  · by_cases hy : 0 < y
    · have hs' : x^2 + z^2 + y^2 = 3 * t^2 := by omega
      exact two_reps (u := (0, x, z, y)) (v := (0, t, t, t))
        (ternary hy hs') hbase (fun he => hx (congrArg (fun v : Rep => v.2.1) he))
    · have hxp : 0 < x := by
        by_contra! h
        have hx0 : x = 0 := by omega
        have hy0 : y = 0 := by omega
        have hz0 : z = 0 := by omega
        have hp : 0 < 3 * t^2 := mul_pos (by decide) (pow_pos ht _)
        simp [hx0, hy0, hz0] at hs
        omega
      have hs' : y^2 + z^2 + x^2 = 3 * t^2 := by omega
      exact two_reps (u := (0, y, z, x)) (v := (0, t, t, t))
        (ternary hxp hs') hbase
        (fun he => hx (congrArg (fun v : Rep => v.2.2.2) he))

private lemma prime_diagonal {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : 0 < m) : 1 < a (3 * (p * m)^2) := by
  obtain ⟨b, c, d, e, hBC, hDE, hs, hne⟩ := prime_data hp hp2
  have hdiff : q₁ b c d e 1 1 1 - q₁ b c d e (-1) 1 1 =
      2 * ((b^2 + c^2) - (d^2 + e^2)) := by
    unfold q₁
    ring
  have hchoose : ∃ v : ℤ, v^2 = 1 ∧ q₁ b c d e v 1 1 ^ 2 ≠ (p : ℤ)^2 := by
    by_cases hplus : q₁ b c d e 1 1 1 ^ 2 = (p : ℤ)^2
    · refine ⟨-1, by norm_num, ?_⟩
      intro hminus
      rcases eq_or_neg hplus with h₁ | h₁ <;>
        rcases eq_or_neg hminus with h₂ | h₂ <;>
        rw [h₁, h₂] at hdiff <;> omega
    · exact ⟨1, by norm_num, hplus⟩
  obtain ⟨v, hv, hvne⟩ := hchoose
  let x := q₁ b c d e v 1 1
  let y := q₂ b c d e v 1 1
  let z := q₃ b c d e v 1 1
  have hsum : x^2 + y^2 + z^2 = (3 : ℤ) * (p : ℤ)^2 := by
    dsimp [x, y, z]
    rw [q_norm, hs, hv]
    ring
  have hx : x.natAbs ≠ p := by
    intro h
    apply hvne
    change x^2 = (p : ℤ)^2
    rw [← abs_sq x, h]
  have hx' : m * x.natAbs ≠ p * m := by
    intro h
    apply hx
    apply Nat.eq_of_mul_eq_mul_left hm
    simpa [Nat.mul_comm] using h
  exact off_diagonal (Nat.mul_pos hp.pos hm) hx'
    (scaled_sum (p := p) (m := m) (k := 3) hsum)

theorem result : OMA.R_oeis_a282161_R1_H2_R1.H2 := by
  intro n t hn hd hshape hseed
  have ht : 0 < t := by
    by_contra! h
    have hz : t = 0 := by omega
    rcases hshape with he | he <;> simp [he, hz] at hn
  have h4 : ¬ 4 ∣ t := by
    rintro ⟨m, hm⟩
    apply hd
    rcases hshape with he | he
    · exact ⟨m^2, by rw [he, hm]; ring⟩
    · exact ⟨3 * m^2, by rw [he, hm]; ring⟩
  by_cases hsmall : t ≤ 2
  · have hcases : t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl
    · rcases hshape with rfl | rfl
      · exfalso
        exact hseed (by simp)
      · exact small_three
    · rcases hshape with rfl | rfl
      · exact small_four
      · exact small_twelve
  · obtain ⟨p, hp, hp2, m, hm⟩ := odd_prime_divisor t (by omega) h4
    have hmpos : 0 < m := by
      by_contra! h
      have hz : m = 0 := by omega
      simp [hm, hz] at ht
    rcases hshape with he | he
    · rw [he, hm]
      exact prime_square hp hp2 hmpos
    · rw [he, hm]
      exact prime_diagonal hp hp2 hmpos

end A282161PrimitiveMultiplicity

theorem OMA.solution : OMA.R_oeis_a282161_R1_H2_R1.H2 := by
  exact A282161PrimitiveMultiplicity.result
