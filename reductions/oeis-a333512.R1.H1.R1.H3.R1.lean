-- Credit: @MBimrose
import OMAReductions.R_oeis_a333512_R1_H1_R1

-- Reduction oeis-a333512.R1.H1.R1.H3.R1 of step oeis-a333512.R1.H1.R1.H3
-- H3 (the "long odd length" case, 9 <= d) is split into the single fixed length d = 9, where the
-- palindromicity hypothesis is an explicit polynomial system (the exact analogue of the
-- five_digit_form / seven_digit_form cases of R1.H1.R1), and the remaining lengths d >= 11.
-- The two sub-steps are strictly smaller than H3: the first fixes d = 9 (finitely many digit
-- patterns, the shape that made d = 5 and d = 7 provable), the second removes d = 9 from the range.

namespace OMA.R_oeis_a333512_R1_H1_R1_H3_R1

private lemma nine_digit_form {n b : ℕ} (hb : 1 < b)
    (hl : (Nat.digits b n).length = 9) (hp : (Nat.digits b n).reverse = Nat.digits b n) :
    ∃ a c e g m : ℕ, 0 < a ∧ a < b ∧ c < b ∧ e < b ∧ g < b ∧ m < b ∧
      n = a * (b^8 + 1) + c * (b^7 + b) + e * (b^6 + b^2) + g * (b^5 + b^3) + m * b^4 := by
  obtain ⟨a, t1, e1, l1⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨c, t2, e2, l2⟩ := List.length_eq_succ_iff.mp l1
  obtain ⟨e, t3, e3, l3⟩ := List.length_eq_succ_iff.mp l2
  obtain ⟨g, t4, e4, l4⟩ := List.length_eq_succ_iff.mp l3
  obtain ⟨m, t5, e5, l5⟩ := List.length_eq_succ_iff.mp l4
  obtain ⟨z, y, x, w, rfl⟩ := List.length_eq_four.mp l5
  rw [← e2, ← e3, ← e4, ← e5] at e1
  have hd : Nat.digits b n = [a, c, e, g, m, z, y, x, w] := e1.symm
  have hflat : ([a, c, e, g, m, z, y, x, w] : List ℕ).reverse
      = [a, c, e, g, m, z, y, x, w] := by rw [← hd]; exact hp
  obtain ⟨hwa, hxc, hye, hzg, -, -, -, -⟩ :
      w = a ∧ x = c ∧ y = e ∧ z = g ∧ g = z ∧ e = y ∧ c = x ∧ a = w := by
    simpa using hflat
  have hdsym : Nat.digits b n = [a, c, e, g, m, g, e, c, a] := by
    rw [hd, hwa, hxc, hye, hzg]
  have hmem : ∀ t ∈ ([a, c, e, g, m, g, e, c, a] : List ℕ), t < b := by
    intro t ht
    rw [← hdsym] at ht
    exact Nat.digits_lt_base hb ht
  have hn8 : b^8 ≤ n := (Nat.lt_digits_length_iff hb n).mp (by rw [hl]; norm_num)
  have ha : a ≠ 0 := by
    intro h0
    have hsmall : Nat.ofDigits b [c, e, g, m, g, e, c] < b^7 := by
      have h := Nat.ofDigits_lt_base_pow_length (b := b) (l := [c, e, g, m, g, e, c]) hb
        (by intro t ht; exact hmem t (by simp only [List.mem_cons] at ht ⊢; tauto))
      simpa using h
    have heq : n = b * Nat.ofDigits b [c, e, g, m, g, e, c] := by
      rw [← Nat.ofDigits_digits b n, hdsym, h0]
      simp [Nat.ofDigits_cons]
    have hlt : n < b^8 := by
      rw [heq]
      calc b * Nat.ofDigits b [c, e, g, m, g, e, c] < b * b^7 :=
            (Nat.mul_lt_mul_left (by omega : 0 < b)).mpr hsmall
        _ = b^8 := by ring
    omega
  refine ⟨a, c, e, g, m, Nat.pos_of_ne_zero ha, hmem a (by simp), hmem c (by simp),
    hmem e (by simp), hmem g (by simp), hmem m (by simp), ?_⟩
  rw [← Nat.ofDigits_digits b n, hdsym]
  simp only [Nat.ofDigits_cons, Nat.ofDigits_nil]
  ring_nf

/-- The nine-digit case: the four palindrome conditions become four explicit digit systems. -/
def H1 : Prop :=
  ∀ n b : ℕ, n.Prime → 10 ≤ b → (b + 3)^8 ≤ n → n < b^9 →
    ¬ ∀ i < 4, ∃ a c e g m : ℕ,
      0 < a ∧ a < b + i ∧ c < b + i ∧ e < b + i ∧ g < b + i ∧ m < b + i ∧
        n = a * ((b + i)^8 + 1) + c * ((b + i)^7 + (b + i)) +
          e * ((b + i)^6 + (b + i)^2) + g * ((b + i)^5 + (b + i)^3) + m * (b + i)^4

/-- The long case with the nine-digit case removed. -/
def H2 : Prop :=
  ∀ n b d : ℕ, n.Prime → 10 ≤ b → 11 ≤ d → Odd d → (b + 3)^(d - 1) ≤ n → n < b^d →
    ¬ ∀ i < 4, (Nat.digits (b + i) n).reverse = Nat.digits (b + i) n

theorem main : H1 → H2 → OMA.R_oeis_a333512_R1_H1_R1.H3 := by
  intro hnine hlong n b d hn hb hd hodd hlow hhigh hpal
  rcases eq_or_ne d 9 with hd9 | hd9
  · subst hd9
    norm_num at hlow hhigh
    refine hnine n b hn hb hlow hhigh fun i hi => ?_
    have hbi : 1 < b + i := by omega
    have hlen : (Nat.digits (b + i) n).length = 9 := by
      refine le_antisymm ?_ ?_
      · rw [Nat.digits_length_le_iff hbi n]
        calc n < b^9 := hhigh
          _ ≤ (b + i)^9 := Nat.pow_le_pow_left (by omega) 9
      · show 8 < (Nat.digits (b + i) n).length
        rw [Nat.lt_digits_length_iff hbi n]
        calc (b + i)^8 ≤ (b + 3)^8 := Nat.pow_le_pow_left (by omega) 8
          _ ≤ n := hlow
    exact nine_digit_form hbi hlen (hpal i hi)
  · have h11 : 11 ≤ d := by
      obtain ⟨k, hk⟩ := hodd
      omega
    exact hlong n b d hn hb h11 hodd hlow hhigh hpal

end OMA.R_oeis_a333512_R1_H1_R1_H3_R1
