import OMAStatements.S_mo_515472

/-!
# Reduction R2 for mo-515472: Can two Pascal triangles generate SL_n(F_p)?

Credit: @bigdegenenergy

Split by matrix size.
* H1 (special case, provable now): `n = 2`. For every prime `p > 2`, the matrices
  `[[1,0],[1,1]]` and `[[1,1],[0,1]]` generate `SL_2(F_p)` as a monoid. This is because
  powers of the two generators give every elementary transvection `1 + t E₁₂` and `1 + t E₂₁`,
  and these generate `SL_2` over a field.
* H2 (open remainder): all `n ≥ 3` with prime `p > n`.

How they combine: given `2 ≤ n`, either `n = 2`, which is H1, or `3 ≤ n`, which is H2.
-/

namespace OMA.R_mo_515472_R2

/-- H1: the case `n = 2`, for every prime `p > 2`. -/
def H1 : Prop :=
  ∀ (p : ℕ), 2 < p → p.Prime →
    ∀ A : Matrix (Fin 2) (Fin 2) (ZMod p),
      A.det = 1 ↔ A ∈ Submonoid.closure
        ({Matrix.of fun i j : Fin 2 => ((Nat.choose i j : ℕ) : ZMod p),
          (Matrix.of fun i j : Fin 2 => ((Nat.choose i j : ℕ) : ZMod p)).transpose} :
          Set (Matrix (Fin 2) (Fin 2) (ZMod p)))

/-- H2: the open remainder, `3 ≤ n < p` with `p` prime. -/
def H2 : Prop :=
  ∀ (n p : ℕ), 3 ≤ n → n < p → p.Prime →
    ∀ A : Matrix (Fin n) (Fin n) (ZMod p),
      A.det = 1 ↔ A ∈ Submonoid.closure
        ({Matrix.of fun i j : Fin n => ((Nat.choose i j : ℕ) : ZMod p),
          (Matrix.of fun i j : Fin n => ((Nat.choose i j : ℕ) : ZMod p)).transpose} :
          Set (Matrix (Fin n) (Fin n) (ZMod p)))

theorem main : H1 → H2 → type_of% @OMA.S_mo_515472.main := by
  intro h1 h2 n p hn hnp hp A
  rcases Nat.lt_or_ge n 3 with h | h
  · obtain rfl : n = 2 := by omega
    exact h1 p hnp hp A
  · exact h2 n p h hnp hp A

end OMA.R_mo_515472_R2
