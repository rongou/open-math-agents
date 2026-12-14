-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_mse_5038841_R1_H2_R1

/-! Verify descent by following uniform moves on each affine family `640 * q + r`. -/

namespace OMA.P_mse_5038841_R1_H2_R1_H1

open OMA.S_mse_5038841 Relation

private def step (a b : ℕ) : Option (ℕ × ℕ) :=
  if a % 2 ≠ 0 then none
  else if b % 2 = 0 then some (a / 2, b / 2)
  else if a % 5 = 0 ∧ b % 5 = 0 then some (a / 5, b / 5)
  else some (3 * a, 3 * b + 1)

private lemma affine_div {a b d : ℕ} (ha : a % d = 0) (hb : b % d = 0)
    (hd : 0 < d) (q : ℕ) : (a*q+b)/d = (a/d)*q + b/d := by
  obtain ⟨u, rfl⟩ := Nat.dvd_of_mod_eq_zero ha
  obtain ⟨v, rfl⟩ := Nat.dvd_of_mod_eq_zero hb
  rw [show d*u*q+d*v = d*(u*q+v) by ring]
  simp [hd]

private lemma step_sound {a b c e : ℕ} (q : ℕ) (h : step a b = some (c, e)) :
    Move (a*q+b) (c*q+e) := by
  unfold step at h
  split_ifs at h with ha hb hf
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact Or.inl ⟨Nat.even_iff.mpr (by rw [Nat.add_mod, Nat.mul_mod]; simp [show a % 2 = 0 by omega, hb]),
      (affine_div (a := a) (by omega) hb (by decide) q).symm⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have odd : Odd (a*q+b) := Nat.odd_iff.mpr (by
      rw [Nat.add_mod, Nat.mul_mod]; simp [show a % 2 = 0 by omega, show b % 2 = 1 by omega])
    exact Or.inr (Or.inl ⟨odd, Nat.dvd_of_mod_eq_zero (by
      rw [Nat.add_mod, Nat.mul_mod]; simp [hf.1, hf.2]), (affine_div hf.1 hf.2 (by decide) q).symm⟩)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact Or.inr (Or.inr ⟨Nat.odd_iff.mpr (by
      rw [Nat.add_mod, Nat.mul_mod]; simp [show a % 2 = 0 by omega, show b % 2 = 1 by omega]), by ring⟩)

private def canDescendMSE (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k+1, a, b =>
    if a ≤ 640 ∧ 0 < b ∧ b < r then true
    else match step a b with
      | some (c, e) => canDescendMSE r k c e
      | none => false

private lemma descend_sound (r k a b q : ℕ) (h : canDescendMSE r k a b = true) :
    ∃ m, 0 < m ∧ m < 640*q+r ∧ ReflTransGen Move (a*q+b) m := by
  induction k generalizing a b with
  | zero => simp [canDescendMSE] at h
  | succ k ih =>
    simp only [canDescendMSE] at h
    split at h
    · rename_i stop
      exact ⟨a*q+b, by omega, Nat.add_lt_add_of_le_of_lt
        (Nat.mul_le_mul_right q stop.1) stop.2.2, .refl⟩
    · cases hs : step a b with
      | none => simp [hs] at h
      | some p =>
        obtain ⟨c, e⟩ := p
        obtain ⟨m, hm, hlt, path⟩ := ih c e (by simpa [hs] using h)
        exact ⟨m, hm, hlt, (ReflTransGen.single (step_sound q hs)).trans path⟩

end OMA.P_mse_5038841_R1_H2_R1_H1

open OMA.P_mse_5038841_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_5038841_R1_H2_R1.H1 := by
  intro n _hn hr
  let residues : List ℕ := [7, 11, 19, 51, 59, 67, 87, 91, 99, 107, 111, 119, 131, 139, 147, 151, 167, 171, 179, 187, 211, 227, 247, 251, 259, 267, 271, 279, 291, 299, 307, 311, 327, 331, 339, 371, 387, 391, 399, 407, 411, 419, 427, 439, 451, 459, 467, 471, 487, 491, 499, 519, 527, 531, 547, 567, 571, 579, 587, 599, 611, 619, 627, 631]
  have table : residues.all (fun r => canDescendMSE r 13 640 r) = true := by decide +kernel
  have cert := List.all_eq_true.mp table (n % 640) hr
  simpa only [Nat.div_add_mod] using descend_sound _ _ _ _ (n / 640) cert
