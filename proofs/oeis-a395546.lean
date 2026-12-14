import OMAStatements.S_oeis_a395546

open OMA.S_oeis_a395546

namespace O

/-- Fix one variable and insert its two opposite constant clauses.
The remaining three clauses are arbitrary, even if they repeat the fixed clauses. -/
def a {n : ℕ} (i : Fin n) (tail : Sym (Clause3 n) 3) :
    {F : Formula3SAT5 n // ¬ Satisfiable F} := by
  let clause (b : Bool) : Clause3 n := Sym.replicate 3 (i, b)
  refine ⟨clause true ::ₛ (clause false ::ₛ tail), ?_⟩
  rintro ⟨assign, hall⟩
  have forces (b : Bool) (hb : clause b ∈ clause true ::ₛ (clause false ::ₛ tail)) :
      assign i = b := by
    obtain ⟨l, hl, hs⟩ := hall _ hb
    obtain rfl := (Sym.mem_replicate.mp hl).2
    exact hs
  have ht := forces true (Sym.mem_cons_self _ _)
  have hf := forces false (Sym.mem_cons_of_mem (Sym.mem_cons_self _ _))
  simp [ht] at hf

lemma c (n : ℕ) (k : ℕ) :
    Fintype.card (Sym (Clause3 n) (k + 1)) = ((2 * n + 2).choose 3 + k).choose (k + 1) := by
  classical
  simp only [Clause3, Sym.card_sym_eq_multichoose, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Nat.multichoose_eq]
  rw [show n * 2 + 3 - 1 = 2 * n + 2 by omega]
  simp [← Nat.add_assoc]

/-- Every completion of the fixed pair gives a distinct unsatisfiable formula. -/
lemma s {n : ℕ} (i : Fin n) :
    a395546 n + ((2 * n + 2).choose 3 + 2).choose 3 ≤ ((2 * n + 2).choose 3 + 4).choose 5 := by
  classical
  have inj : Function.Injective (a i) := by
    intro s t h
    have he := congrArg Subtype.val h
    simpa only [a, Sym.cons_inj_right] using he
  have lower := Fintype.card_le_of_injective _ inj
  have upper := Fintype.card_subtype_le (α := Formula3SAT5 n) Satisfiable
  rw [Fintype.card_subtype_compl] at lower
  simp only [Formula3SAT5, c] at lower upper
  rw [a395546, Nat.card_eq_fintype_card, Nat.add_comm]
  exact (Nat.le_sub_iff_add_le upper).mp lower

end O

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a395546.main) := by
  intro h
  have bound := O.s (0 : Fin 40)
  have formula := h 40 (by decide)
  -- At 40 variables the fixed pair already has more completions than the
  -- degree-six correction allows for all unsatisfiable formulas.
  have completions : (((2 * 40 + 2).choose 3 + 2).choose 3 : ℕ) = 115764735802320 := by
    simp only [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  rw [completions] at bound
  norm_num1 at formula bound
  omega

