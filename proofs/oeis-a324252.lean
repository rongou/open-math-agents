import OMAStatements.S_oeis_a324252

namespace OMA

private theorem square_of_primitive_norm {k : ℕ} {x y : ℤ}
    (hg : Int.gcd x y = 1) (hn : x ^ 2 - 2 * y ^ 2 = (k : ℤ)) :
    IsSquare (2 : ZMod k) := by
  let X : ZMod k := x
  let Y : ZMod k := y
  let A : ZMod k := Int.gcdA x y
  let B : ZMod k := Int.gcdB x y
  have hb : (1 : ℤ) = x * Int.gcdA x y + y * Int.gcdB x y := by
    simpa [hg] using Int.gcd_eq_gcd_ab x y
  have hbezout : X * A + Y * B = 1 := by
    simpa [X, Y, A, B] using congrArg (fun z : ℤ => (z : ZMod k)) hb.symm
  have hnorm : X ^ 2 - 2 * Y ^ 2 = 0 := by
    simpa [X, Y] using congrArg (fun z : ℤ => (z : ZMod k)) hn
  let U := 2 * Y * A ^ 2 + 2 * X * A * B + Y * B ^ 2
  have hinv : Y * U = 1 := calc
    Y * U = (X * A + Y * B) ^ 2 - (X ^ 2 - 2 * Y ^ 2) * A ^ 2 := by dsimp [U]; ring
    _ = 1 := by simp [hbezout, hnorm]
  refine ⟨X * U, ?_⟩
  calc
    2 = 2 * (Y * U) ^ 2 := by rw [hinv]; simp
    _ = (X * U) * (X * U) := by linear_combination -(U ^ 2) * hnorm

/-- Two points in a sufficiently large rectangle have the same residue of x - r*y. -/
private theorem short_residue_pair {k : ℕ} (hk : 5 ≤ k) (r : ℤ) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ (k : ℤ) ∣ x - r * y ∧
      -(2 * (k : ℤ)) < x ^ 2 - 2 * y ^ 2 ∧ x ^ 2 - 2 * y ^ 2 < 2 * (k : ℤ) := by
  let _ : NeZero k := ⟨by omega⟩
  let m := (k - 1).sqrt
  have hm : 2 ≤ m := Nat.le_sqrt'.2 (by omega)
  have hlo : m ^ 2 ≤ k - 1 := Nat.sqrt_le' _
  have hhi : k ≤ (m + 1) ^ 2 := by
    have := Nat.succ_le_succ_sqrt' (k - 1)
    simpa [m, Nat.sub_add_cancel (by omega : 1 ≤ k)] using this
  have hcard : k < (m + 2) * (m + 1) := by nlinarith
  let f (p : Fin (m + 2) × Fin (m + 1)) : ZMod k :=
    (((p.1.val : ℤ) - r * (p.2.val : ℤ)) : ZMod k)
  have hcollision : ¬ Function.Injective f :=
    Fintype.not_injective_of_card_lt f (by simpa using hcard)
  rw [Function.Injective] at hcollision
  push Not at hcollision
  obtain ⟨p, q, heq, hne⟩ := hcollision
  let x : ℤ := (p.1.val : ℤ) - q.1.val
  let y : ℤ := (p.2.val : ℤ) - q.2.val
  have hnonzero : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    apply hne
    exact Prod.ext (Fin.ext (by dsimp [x] at h; omega))
      (Fin.ext (by dsimp [y] at h; omega))
  have hdvd : (k : ℤ) ∣ x - r * y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change f p = f q at heq
    push_cast [f, x, y] at heq ⊢
    linear_combination heq
  have hx : |x| ≤ (m : ℤ) + 1 := by
    have hp := p.1.isLt
    have hq := q.1.isLt
    rw [abs_le]
    dsimp [x]
    omega
  have hy : |y| ≤ (m : ℤ) := by
    have hp := p.2.isLt
    have hq := q.2.isLt
    rw [abs_le]
    dsimp [y]
    omega
  have hx2 : x ^ 2 ≤ ((m : ℤ) + 1) ^ 2 := sq_le_sq.mpr (hx.trans (le_abs_self _))
  have hy2 : y ^ 2 ≤ (m : ℤ) ^ 2 := sq_le_sq.mpr (hy.trans (le_abs_self _))
  have hmZ : (2 : ℤ) ≤ m := by exact_mod_cast hm
  have hloZ : (m : ℤ) ^ 2 + 1 ≤ (k : ℤ) := by
    exact_mod_cast (show m ^ 2 + 1 ≤ k by omega)
  have hbound : ((m : ℤ) + 1) ^ 2 < 2 * (k : ℤ) := by
    nlinarith [mul_nonneg (show 0 ≤ (m : ℤ) - 2 by omega) (show 0 ≤ (m : ℤ) by omega)]
  exact ⟨x, y, hnonzero, hdvd, by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg y]⟩

private theorem norm_nonzero {x y : ℤ} (h : x ≠ 0 ∨ y ≠ 0) :
    x ^ 2 - 2 * y ^ 2 ≠ 0 := by
  intro hn
  have hns (n : ℤ) : 2 ≠ n * n := by
    intro he
    exact Int.sq_ne_two_mod_four n (by rw [← he]; decide)
  have hz : (⟨x, y⟩ : Zsqrtd 2) = 0 :=
    (Zsqrtd.norm_eq_zero hns _).mp (by simpa [Zsqrtd.norm_def, pow_two, mul_assoc] using hn)
  have hx := congrArg Zsqrtd.re hz
  have hy := congrArg Zsqrtd.im hz
  exact h.elim (fun h => h hx) (fun h => h hy)

private theorem primitive_norm_of_square {k : ℕ} (hk : 0 < k)
    (hs : IsSquare (2 : ZMod k)) :
    ∃ x y : ℤ, Int.gcd x y = 1 ∧ x ^ 2 - 2 * y ^ 2 = (k : ℤ) := by
  by_cases hsmall : k < 5
  · interval_cases k
    · exact ⟨1, 0, by decide, by decide⟩
    · exact ⟨2, 1, by decide, by decide⟩
    · change ∃ r : ZMod 3, 2 = r * r at hs
      exact False.elim ((by decide : ¬ ∃ r : ZMod 3, 2 = r * r) hs)
    · obtain ⟨r, hr⟩ := hs
      exact (sq_ne_two_fin_zmod_four r hr.symm).elim
  obtain ⟨a, ha⟩ := hs
  obtain ⟨r, rfl⟩ := ZMod.intCast_surjective a
  have hr : (k : ℤ) ∣ r ^ 2 - 2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [sq, ← ha, sub_self]
  obtain ⟨s, hs⟩ := hr
  obtain ⟨x, y, hxy, hdvd, hlo, hhi⟩ := short_residue_pair (by omega : 5 ≤ k) r
  obtain ⟨t, ht⟩ := hdvd
  -- The norm divided by k is an integer linear combination of x and y.
  let q := t * x + (t * r + s * y) * y
  have hn : x ^ 2 - 2 * y ^ 2 = (k : ℤ) * q := by
    dsimp [q]
    linear_combination (x + r * y) * ht + y ^ 2 * hs
  have hkZ : (0 : ℤ) < k := by exact_mod_cast hk
  have hqlo : -2 < q := by
    apply (mul_lt_mul_iff_right₀ hkZ).mp
    rw [← hn]
    linarith
  have hqhi : q < 2 := by
    apply (mul_lt_mul_iff_right₀ hkZ).mp
    rw [← hn]
    linarith
  have hqne : q ≠ 0 := by
    intro h
    exact norm_nonzero hxy (by simp [hn, h])
  have hq : q = 1 ∨ q = -1 := by omega
  rcases hq with h | h
  · refine ⟨x, y, Nat.dvd_one.mp (Int.gcd_dvd_iff.mpr ⟨t, t * r + s * y, ?_⟩), ?_⟩
    · simpa [q, mul_comm] using h.symm
    · simpa [h] using hn
  · -- Multiplication by 1 + √2 reverses the sign of the norm and preserves primitivity.
    let b := t * r + s * y
    have hbezout : t * x + b * y = -1 := h
    refine ⟨x + 2 * y, x + y,
      Nat.dvd_one.mp (Int.gcd_dvd_iff.mpr ⟨t - b, b - 2 * t, ?_⟩), ?_⟩
    · push_cast
      linear_combination hbezout
    · rw [h] at hn
      linear_combination -hn

end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a324252.main := by
  intro k hk
  exact ⟨fun ⟨x, y, hg, hn⟩ => square_of_primitive_norm hg hn, primitive_norm_of_square hk⟩
