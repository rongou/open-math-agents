import OMAStatements.S_aist_rank_3x3_matrix_multiplication

/-!
# Rank 22 for 3×3 matrix multiplication over ℂ: Brent's equations over a number field

`main` asks for a bilinear algorithm that computes `A * B` for all complex `3×3` matrices with
22 multiplications. This reduction separates the algebra of bilinear algorithms from the
arithmetic of their coefficients.

* `H1`, Brent's equations give a bilinear algorithm (provable, classical). If complex `u v w`
  indexed by `Fin R` and a position of a `3×3` matrix satisfy
  `∑_r u_r(a,b) v_r(c,d) w_r(e,f) = [b = c][d = e][f = a]` for all `3^6 = 729` index tuples,
  that is `⟨3,3,3⟩ = ∑ e_ab ⊗ e_bc ⊗ e_ca` is a sum of `R` rank-one tensors, then
  `(A * B) i k = ∑_r w_r(k,i) (∑ u_r(a,b) A_ab) (∑ v_r(c,d) B_cd)` for all `A B`: the output
  entry `(i, k)` pairs with the third factor `e_ki`, so its index is transposed.
* `H2`, Brent's equations for rank 22 over a number field (the open core): a finite extension
  `K` of `ℚ` and `u v w : Fin 22 → Fin 3 → Fin 3 → K` solving the same 729 cubic equations.
* `main` embeds `K` into `ℂ` (every number field has a complex embedding: `ℂ` is algebraically
  closed and `K` is algebraic over `ℚ`, `IsAlgClosed.lift`), transports the 729 equations along
  the embedding (a ring homomorphism preserves sums, products, `0` and `1`) and applies `H1`
  with `γ r i k = w r k i`.

Nothing is lost. Evaluating a 22-term algorithm at pairs of matrix units gives a complex solution
of Brent's equations. They have rational coefficients, so by Hilbert's Nullstellensatz they also
have a solution in `ℚ̄`, and its finitely many coordinates generate a number field. What is left
is purely arithmetic: an algebraic point on the rank-22 Brent variety of `⟨3,3,3⟩`. It has no
point over `𝔽₂` (the rank over `𝔽₂` is 23, Tomar, arXiv:2610.11823), hence none with integer
coordinates; Laderman's algorithm gives rational points on the rank-23 variety, and
`R(⟨3,3,3⟩) ≥ 19` (Bläser, 2003).

Credit: @pix3l-p33p3r
-/

namespace OMA.R_aist_rank_3x3_matrix_multiplication_R1

/-- Brent's equations for `⟨3,3,3⟩` in cyclic form give a bilinear algorithm for `3×3` complex
matrices, with output coefficient `w r k i` for the entry `(i, k)`. -/
def H1 : Prop :=
  ∀ (R : ℕ) (u v w : Fin R → Fin 3 → Fin 3 → ℂ),
    (∀ a b c d e f : Fin 3,
      ∑ r : Fin R, u r a b * v r c d * w r e f = if b = c ∧ d = e ∧ f = a then 1 else 0) →
    ∀ (A B : Matrix (Fin 3) (Fin 3) ℂ) (i k : Fin 3),
      (A * B) i k = ∑ r : Fin R, w r k i *
        (∑ p : Fin 3 × Fin 3, u r p.1 p.2 * A p.1 p.2) *
        (∑ p : Fin 3 × Fin 3, v r p.1 p.2 * B p.1 p.2)

/-- Brent's equations for rank 22 over a number field: `⟨3,3,3⟩ = ∑ e_ab ⊗ e_bc ⊗ e_ca` is a
sum of 22 rank-one tensors whose coefficients lie in a finite extension of `ℚ`. -/
def H2 : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (u v w : Fin 22 → Fin 3 → Fin 3 → K),
    ∀ a b c d e f : Fin 3,
      ∑ r : Fin 22, u r a b * v r c d * w r e f = if b = c ∧ d = e ∧ f = a then 1 else 0

theorem main : H1 → H2 → type_of% @OMA.S_aist_rank_3x3_matrix_multiplication.main := by
  intro h1 h2
  obtain ⟨K, _, _, u, v, w, hB⟩ := h2
  let ι : K →+* ℂ := (IsAlgClosed.lift (R := ℚ) : K →ₐ[ℚ] ℂ).toRingHom
  have key : ∀ a b c d e f : Fin 3,
      ∑ r : Fin 22, ι (u r a b) * ι (v r c d) * ι (w r e f) =
        if b = c ∧ d = e ∧ f = a then 1 else 0 := by
    intro a b c d e f
    have h := congrArg ι (hB a b c d e f)
    simp only [map_sum, map_mul] at h
    rw [h]
    split_ifs <;> simp
  exact ⟨fun r a b => ι (u r a b), fun r a b => ι (v r a b), fun r i k => ι (w r k i),
    h1 22 (fun r a b => ι (u r a b)) (fun r a b => ι (v r a b)) (fun r a b => ι (w r a b)) key⟩

end OMA.R_aist_rank_3x3_matrix_multiplication_R1
