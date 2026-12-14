import OMAStatements.S_arxiv_2506_00360

/-!
Reduction R3 for arxiv-2506.00360 (Tiling the symmetric group by transpositions, Conjecture 4.1).
Credit: @bigdegenenergy.

Split:
* H1 (provable now, proved below as `tiles_card_dvd`): the counting obstruction. If
  `|T_n| = 1 + n(n-1)/2` does not divide `n!`, then `T_n` does not tile `S_n`
  (a tiling `(T, Y)` gives a bijection `T × Y ≃ S_n`). This settles the `T_n` half for
  most `n ≥ 4` (e.g. n = 4, 5, 7, 8, 9, 10, 12, ...).
* H2 (open remainder): the `T_n` half for the `n ≥ 4` where `|T_n|` divides `n!`
  (n = 6, 11, 18, 27, ...).
* H3 (open remainder): `T_n^*` never tiles `S_n` for `n ≥ 4`.

Combination: for each `n ≥ 4`, case split on whether `|T_n| ∣ n!` (H1 or H2), and use H3.
-/

namespace OMA.R_arxiv_2506_00360_R3

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    ¬ ((insert 1 (OMA.S_arxiv_2506_00360.transpositions n)).ncard ∣ n.factorial) →
      ¬ OMA.S_arxiv_2506_00360.Tiles (insert 1 (OMA.S_arxiv_2506_00360.transpositions n))

def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    (insert 1 (OMA.S_arxiv_2506_00360.transpositions n)).ncard ∣ n.factorial →
      ¬ OMA.S_arxiv_2506_00360.Tiles (insert 1 (OMA.S_arxiv_2506_00360.transpositions n))

def H3 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ¬ OMA.S_arxiv_2506_00360.Tiles (OMA.S_arxiv_2506_00360.transpositions n)

/-- A tile of `S_n` has cardinality dividing `n!`. -/
theorem tiles_card_dvd {n : ℕ} (T : Set (Equiv.Perm (Fin n)))
    (h : OMA.S_arxiv_2506_00360.Tiles T) : T.ncard ∣ n.factorial := by
  obtain ⟨_, Y, _, hY⟩ := h
  let f : (↥T × ↥Y) → Equiv.Perm (Fin n) := fun p => p.1.1 * p.2.1
  have hf : Function.Bijective f := by
    constructor
    · intro p q hpq
      obtain ⟨_, _, huniq⟩ := hY (f p)
      have e1 := huniq (p.1.1, p.2.1) ⟨p.1.2, p.2.2, rfl⟩
      have e2 := huniq (q.1.1, q.2.1) ⟨q.1.2, q.2.2, hpq.symm⟩
      have e := e1.trans e2.symm
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (Subtype.ext e.1) (Subtype.ext e.2)
    · intro g
      obtain ⟨ty, ⟨h1, h2, h3⟩, _⟩ := hY g
      exact ⟨(⟨ty.1, h1⟩, ⟨ty.2, h2⟩), h3⟩
  have hc := Nat.card_congr (Equiv.ofBijective f hf)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)),
    Fintype.card_perm, Fintype.card_fin, Nat.card_coe_set_eq] at hc
  exact ⟨_, hc.symm⟩

theorem h1_proof : H1 := by
  intro n _ hnd ht
  exact hnd (tiles_card_dvd _ ht)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2506_00360.main := by
  intro h1 h2 h3 n hn
  refine ⟨?_, h3 n hn⟩
  by_cases hd : (insert 1 (OMA.S_arxiv_2506_00360.transpositions n)).ncard ∣ n.factorial
  · exact h2 n hn hd
  · exact h1 n hn hd

end OMA.R_arxiv_2506_00360_R3
