import OMAReductions.R_mo_379789_R1

/-! Three lengths in the finite gap follow by appending a segment with square
product. The prime 101 gives the segment after length 25, the pair 101,103
gives another with exponents 2,1, and the pair 113,127 works with exponents
1,2 after length 29. -/

namespace OMA.R_mo_379789_R1_H1_R1

/-- Appending an arbitrary positive-exponent segment with square product
preserves the square-product condition. -/
private theorem append_segment {m t : ℕ}
    (initial : ∃ (x : Fin m → ℕ) (y : ℕ), (∀ k, 0 < x k) ∧
      (∏ k : Fin m, (Nat.nth Nat.Prime k ^ x k - 1)) = y^2)
    (e : Fin t → ℕ) (z : ℕ) (he : ∀ j, 0 < e j)
    (hz : (∏ j : Fin t, (Nat.nth Nat.Prime (m+j.val) ^ e j - 1)) = z^2) :
    ∃ (w : Fin (m+t) → ℕ) (v : ℕ), (∀ k, 0 < w k) ∧
      (∏ k : Fin (m+t), (Nat.nth Nat.Prime k ^ w k - 1)) = v^2 := by
  obtain ⟨x,y,hx,hy⟩ := initial
  refine ⟨Fin.append x e,y*z,?_,?_⟩
  · intro k
    refine Fin.addCases ?_ ?_ k
    · intro i; simpa using hx i
    · intro i; simpa using he i
  · rw [Fin.prod_univ_add]
    simpa [Fin.append_left, Fin.append_right, mul_pow] using congrArg₂ (·*·) hy hz

/-- The first eleven lengths of the finite gap. -/
def H1 : Prop := ∀ n : ℕ, 15 ≤ n → n ≤ 25 →
    ∃ (x : Fin n → ℕ) (y : ℕ), (∀ k, 0 < x k) ∧
      (∏ k : Fin n, (Nat.nth Nat.Prime k ^ x k - 1)) = y ^ 2

/-- Four lengths remain beyond the first two square segments. -/
def H2 : Prop := ∀ n : ℕ, n ∈ ([28, 29, 30, 32] : List ℕ) →
    ∃ (x : Fin n → ℕ) (y : ℕ), (∀ k, 0 < x k) ∧
      (∏ k : Fin n, (Nat.nth Nat.Prime k ^ x k - 1)) = y ^ 2

theorem main : H1 → H2 → OMA.R_mo_379789_R1.H1 := by
  intro h1 h2 n lo hi
  have get : ∃ (x : Fin n → ℕ) (y : ℕ), (∀ k, 0 < x k) ∧
      (∏ k : Fin n, (Nat.nth Nat.Prime k ^ x k - 1)) = y^2 := by
    by_cases early : n ≤ 25
    · exact h1 n lo early
    by_cases listed : n ∈ ([28,29,30,32] : List ℕ)
    · exact h2 n listed
    simp at listed
    have remaining : n = 26 ∨ n = 27 ∨ n = 31 := by omega
    rcases remaining with rfl | rfl | rfl
    · apply append_segment (m := 25) (t := 1) (h1 25 (by decide) (by decide))
          (fun _ => 1) 10 (by decide)
      simp only [fun (j : Fin 1) => OMA.R_mo_379789_R1.prime_at (25+j.val) (by omega)]
      decide
    · apply append_segment (m := 25) (t := 2) (h1 25 (by decide) (by decide))
          (fun j => ([2,1] : List ℕ)[j.val]!) 1020 (by decide)
      simp only [fun (j : Fin 2) => OMA.R_mo_379789_R1.prime_at (25+j.val) (by omega)]
      decide
    · apply append_segment (m := 29) (t := 2) (h2 29 (by decide))
          (fun j => ([1,2] : List ℕ)[j.val]!) 1344 (by decide)
      simp only [fun (j : Fin 2) => OMA.R_mo_379789_R1.prime_at (29+j.val) (by omega)]
      decide
  obtain ⟨x,y,hx,hy⟩ := get
  exact ⟨x,y,hx,OMA.R_mo_379789_R1.forced_exponent lo hi x y hx hy,hy⟩

end OMA.R_mo_379789_R1_H1_R1
