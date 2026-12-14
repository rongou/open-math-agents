import OMAStatements.S_mo_450685

/-!
Credit: @bigdegenenergy

A pair in ratio four cannot have even one positive common square-product
neighbor. Thus a putative configuration must lie in the ratio-four-free
remainder on both sides.
-/

namespace OMA.R_mo_450685_R3

/-- The square-gap obstruction for a positive product. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → IsSquare (n + 1) → ¬ IsSquare (4 * n + 1)

/-- Open remainder: rule out the configuration when neither triple has a pair
in ratio four. There is no square condition on products within a triple. -/
def H2 : Prop :=
  ∀ a b : Fin 3 → ℕ,
    Function.Injective a → Function.Injective b → (∀ i j, a i ≠ b j) →
    (∀ i, 0 < a i) → (∀ j, 0 < b j) →
    (∀ i k, a k ≠ 4 * a i) → (∀ j k, b k ≠ 4 * b j) →
    ¬ (∀ i j, IsSquare (a i * b j + 1))

/-- If `x² = n + 1`, then `4 * n + 1` falls strictly between the squares
of `2 * x - 1` and `2 * x`. -/
lemma square_gap : H1 := by
  intro n hn hx hy
  obtain ⟨x, hx⟩ := (isSquare_iff_exists_sq _).mp hx
  obtain ⟨y, hy⟩ := (isSquare_iff_exists_sq _).mp hy
  have hx2 : 2 ≤ x := by
    by_contra! h
    interval_cases x <;> simp_all
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, x = k + 2 := ⟨x - 2, by omega⟩
  have hlow : (2 * k + 3) ^ 2 < y ^ 2 := by nlinarith
  have hhigh : y ^ 2 < (2 * k + 4) ^ 2 := by nlinarith
  have hs : StrictMono (fun z : ℕ => z ^ 2) :=
    Nat.pow_left_strictMono (by decide)
  have hlo : 2 * k + 3 < y := by
    by_contra! h
    exact (not_le_of_gt hlow) (hs.monotone h)
  have hhi : y < 2 * k + 4 := by
    by_contra! h
    exact (not_le_of_gt hhigh) (hs.monotone h)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_450685.main := by
  intro h1 h2
  rintro ⟨a, b, ha, hb, hab, hapos, hbpos, hsq⟩
  have ha4 (i k : Fin 3) : a k ≠ 4 * a i := by
    intro heq
    apply h1 (a i * b 0) (Nat.mul_pos (hapos i) (hbpos 0)) (hsq i 0)
    simpa only [heq, Nat.mul_assoc] using hsq k 0
  have hb4 (j k : Fin 3) : b k ≠ 4 * b j := by
    intro heq
    apply h1 (a 0 * b j) (Nat.mul_pos (hapos 0) (hbpos j)) (hsq 0 j)
    have hprod : a 0 * b k = 4 * (a 0 * b j) := by rw [heq]; ring
    simpa only [hprod] using hsq 0 k
  exact h2 a b ha hb hab hapos hbpos ha4 hb4 hsq

end OMA.R_mo_450685_R3
