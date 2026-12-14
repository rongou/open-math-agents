import OMAStatements.S_mo_481127
import Mathlib

/-!
Credit: @bigdegenenergy

The congruences modulo 2, 3, 5 and 25 force `15 ∣ z - x` and
`10 ∣ z - y`. If the endpoints differ then `z` lies strictly between them,
so their separation is at least `15 + 10`. This proves the small-gap case
without needing primitivity. Only the large-gap primitive case is left open.
-/

namespace OMA.R_mo_481127_R2

private lemma fifth_mod_prime (p : ℕ) (hp : p.Prime) (hd : p - 1 ∣ 4) (a : ℤ) :
    a ^ 5 ≡ a [ZMOD (p : ℤ)] := by
  simpa using Int.ModEq.pow_eq_pow (x := 5) (y := 1) hp hd (by decide) (by decide) a

private lemma fifth_mod_twentyFive {x y : ℤ} (h : x ≡ y [ZMOD 5]) :
    x ^ 5 ≡ y ^ 5 [ZMOD 25] := by
  obtain ⟨k, hk⟩ := h.dvd
  have hy : y = x + 5 * k := by omega
  apply Int.modEq_iff_dvd.mpr
  refine ⟨k * (x ^ 4 + 10 * x ^ 3 * k + 50 * x ^ 2 * k ^ 2 +
    125 * x * k ^ 3 + 125 * k ^ 4), ?_⟩
  rw [hy]
  ring

private lemma solution_congruences {x y z : ℤ} (he : 2 * x ^ 5 + 3 * y ^ 5 = 5 * z ^ 5) :
    (x ≡ z [ZMOD 15]) ∧ (y ≡ z [ZMOD 10]) := by
  have f5 (a : ℤ) : a ^ 5 ≡ a [ZMOD 5] := fifth_mod_prime 5 (by decide) (by decide) a
  have hxz3 : x ≡ z [ZMOD 3] := by
    have hx := fifth_mod_prime 3 (by decide) (by decide) x
    have hz := fifth_mod_prime 3 (by decide) (by decide) z
    simp only [Int.ModEq] at hx hz ⊢
    omega
  have hyz2 : y ≡ z [ZMOD 2] := by
    have hy := fifth_mod_prime 2 (by decide) (by decide) y
    have hz := fifth_mod_prime 2 (by decide) (by decide) z
    simp only [Int.ModEq] at hy hz ⊢
    omega
  have hxy5 : x ≡ y [ZMOD 5] := by
    have hx := f5 x
    have hy := f5 y
    simp only [Int.ModEq] at hx hy ⊢
    omega
  have hxy25 := fifth_mod_twentyFive hxy5
  have hm : 5 * x ^ 5 ≡ 5 * z ^ 5 [ZMOD 25] := by
    rw [show (5 : ℤ) * x ^ 5 = 2 * x ^ 5 + 3 * x ^ 5 by ring, ← he]
    exact (Int.ModEq.refl _).add (hxy25.mul_left 3)
  have hp : x ^ 5 ≡ z ^ 5 [ZMOD 5] :=
    (Int.ModEq.mul_left_cancel_iff' (by decide : (5 : ℤ) ≠ 0)).mp hm
  have hxz5 := (f5 x).symm.trans (hp.trans (f5 z))
  have hyz5 := hxy5.symm.trans hxz5
  exact ⟨(Int.modEq_and_modEq_iff_modEq_mul (m := 3) (n := 5) (by decide)).mp ⟨hxz3, hxz5⟩,
    (Int.modEq_and_modEq_iff_modEq_mul (m := 2) (n := 5) (by decide)).mp ⟨hyz2, hyz5⟩⟩

private lemma fifth_mono : StrictMono (fun a : ℤ => a ^ 5) :=
  Odd.strictMono_pow (by decide : Odd (5 : ℕ))

/-- The bounded-gap case, including nonprimitive triples. -/
def H1 : Prop :=
  ∀ x y z : ℤ, |x - y| < 25 →
    2 * x ^ 5 + 3 * y ^ 5 = 5 * z ^ 5 → x = y ∧ x = z

/-- The open remainder: no primitive nonzero solution in the large-gap range. -/
def H2 : Prop :=
  ∀ x y z : ℤ, Int.gcd (Int.gcd x y) z = 1 → x * y * z ≠ 0 →
    25 ≤ |x - y| → 2 * x ^ 5 + 3 * y ^ 5 ≠ 5 * z ^ 5

/-- Proof of the bounded-gap hypothesis, by congruences and strict monotonicity. -/
theorem bounded_gap : H1 := by
  intro x y z hgap he
  obtain ⟨hxz, hyz⟩ := solution_congruences he
  obtain ⟨a, ha⟩ := hxz.dvd
  obtain ⟨b, hb⟩ := hyz.dvd
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hgap
  have hxy : x = y := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : x ^ 5 < y ^ 5 := fifth_mono hlt
      have h₁ : x < z := fifth_mono.lt_iff_lt.mp (by linarith only [he, hpow])
      have h₂ : z < y := fifth_mono.lt_iff_lt.mp (by linarith only [he, hpow])
      omega
    · have hpow : y ^ 5 < x ^ 5 := fifth_mono hgt
      have h₁ : y < z := fifth_mono.lt_iff_lt.mp (by linarith only [he, hpow])
      have h₂ : z < x := fifth_mono.lt_iff_lt.mp (by linarith only [he, hpow])
      omega
  subst y
  have hpow : x ^ 5 = z ^ 5 := by linarith only [he]
  exact ⟨rfl, fifth_mono.injective hpow⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_481127.main := by
  intro h₁ h₂ x y z hg hn he
  by_cases hgap : |x - y| < 25
  · obtain ⟨hxy, hxz⟩ := h₁ x y z hgap he
    subst y
    subst z
    have hx : x.natAbs = 1 := by
      simpa only [Int.gcd_def, Nat.gcd_self, Int.natAbs_natCast] using hg
    have hsign : x = 1 ∨ x = -1 := by omega
    rcases hsign with h | h
    · exact Or.inl ⟨h, h, h⟩
    · exact Or.inr ⟨h, h, h⟩
  · exact False.elim (h₂ x y z hg hn (le_of_not_gt hgap) he)

end OMA.R_mo_481127_R2
