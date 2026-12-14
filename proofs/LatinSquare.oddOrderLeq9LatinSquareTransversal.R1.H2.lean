import OMAReductions.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1

/-!
First OMA proof by @ivillar. The cell-enumeration replacement was by @AgentsAlex.
This proof by @vincentkoc searches for a permutation from columns to symbols.
It suffices to meet all but one row exactly once (Wanless, *Transversals in Latin
Squares: A Survey*, Table 5 records the small-order transversal bounds).
-/
namespace LatinPermutationSearch

open LatinSquare

variable {n : ℕ}

private abbrev P (n : ℕ) := Equiv.Perm (Fin n)

private def meets (p r : P n) : Bool :=
  decide (∃ j : Fin n, p j = r j ∧ ∀ k, p k = r k → k = j)

private def checkRows [NeZero n] : List (Fin n) → List (P n) → List (P n) → Bool
  | [], _, witnesses => !witnesses.isEmpty
  | i :: is, rows, witnesses =>
    (rows.filter fun r => r 0 == i && (i != 0 || decide (∀ j, r j = j))).all fun r =>
      checkRows is (rows.filter fun s => decide (∀ j, s j ≠ r j))
        (witnesses.filter fun p => meets p r)

private noncomputable def row (L : LatinSquare n) (i : Fin n) : P n :=
  Equiv.ofBijective (L.mat i) (Finite.injective_iff_bijective.mp (L.row_injective i))

private theorem extract [NeZero n] (L : LatinSquare n)
    (hr : ∀ j, L.mat 0 j = j) (hc : ∀ i, L.mat i 0 = i)
    (is : List (Fin n)) (hd : is.Nodup) (rows witnesses : List (P n))
    (hrows : ∀ i ∈ is, row L i ∈ rows) (h : checkRows is rows witnesses = true) :
    ∃ p ∈ witnesses, ∀ i ∈ is, ∃! j, p j = L.mat i j := by
  induction is generalizing rows witnesses with
  | nil =>
    cases witnesses with
    | nil => simp [checkRows] at h
    | cons p ps => exact ⟨p, by simp, by simp⟩
  | cons i is ih =>
    rw [checkRows, List.all_eq_true] at h
    have hi := h (row L i) (List.mem_filter.mpr ⟨hrows i (by simp), by
      by_cases hz : i = 0
      · subst i; simp [row, hr]
      · simp [row, hc, hz]⟩)
    obtain ⟨p, hp, htail⟩ := ih (List.nodup_cons.mp hd).2 _ _ (fun k hk =>
      List.mem_filter.mpr ⟨hrows k (by simp [hk]), by
        apply decide_eq_true; intro j e
        exact (List.nodup_cons.mp hd).1 ((show k = i from L.col_injective j e) ▸ hk)⟩) hi
    obtain ⟨hp, hhit⟩ := List.mem_filter.mp hp
    simp only [meets, decide_eq_true_eq] at hhit
    exact ⟨p, hp, fun k hk => (List.mem_cons.mp hk).elim
      (fun e => e ▸ hhit) (htail k)⟩

/-- Map each column to the row containing its prescribed symbol. If every row
except one has a unique preimage, the finite map must be a bijection. -/
private theorem transversal (L : LatinSquare n) (p : P n) (last : Fin n)
    (h : ∀ i ≠ last, ∃! j, p j = L.mat i j) : ∃ σ, IsTransversal L σ := by
  classical
  let col (j : Fin n) : P n := Equiv.ofBijective (L.mat.transpose j)
    (Finite.injective_iff_bijective.mp (L.col_injective j))
  let f (j : Fin n) := (col j).symm (p j)
  have hf (j i : Fin n) : f j = i ↔ p j = L.mat i j := (col j).symm_apply_eq
  have surj : Function.Surjective f := by
    by_contra hmiss
    simp only [Function.Surjective, not_forall, not_exists] at hmiss
    obtain ⟨a, ha⟩ := hmiss
    have hal : a = last := by
      by_contra hn
      obtain ⟨j, hj, _⟩ := h a hn
      exact ha j ((hf j a).mpr hj)
    have inj : Function.Injective f := by
      intro j k e
      obtain ⟨b, _, hu⟩ := h (f k) (fun ek => ha k (ek.trans hal.symm))
      exact (hu j ((hf j _).mp e)).trans (hu k ((hf k _).mp rfl)).symm
    exact ha _ (Classical.choose_spec (Finite.injective_iff_surjective.mp inj a))
  let e := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp surj)
  refine ⟨e.symm, e.symm.injective, ?_⟩
  have symb (i : Fin n) : p (e.symm i) = L.mat i (e.symm i) :=
    (hf _ _).mp (e.apply_symm_apply i)
  simpa only [Function.comp_def, ← symb] using p.injective.comp e.symm.injective

private def perms (n : ℕ) := permsOfList (List.finRange n)

private theorem solve [NeZero n] (L : LatinSquare n)
    (hr : ∀ j, L.mat 0 j = j) (hc : ∀ i, L.mat i 0 = i)
    (last : Fin n) (is : List (Fin n)) (hd : is.Nodup)
    (hall : ∀ i ≠ last, i ∈ is)
    (h : checkRows is (perms n) (perms n) = true) :
    ∃ σ, IsTransversal L σ := by
  obtain ⟨p, _, hp⟩ := extract L hr hc is hd _ _ (fun i _ =>
    mem_permsOfList_of_mem (by simp)) h
  exact transversal L p last fun i hi => hp i (hall i hi)

set_option maxRecDepth 16000 in
theorem small : OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1.H2 := by
  have three := fun (L : LatinSquare 3) hr hc => solve L hr hc 2 [0, 1]
    (by decide) (by decide) (by decide +kernel)
  have five := fun (L : LatinSquare 5) hr hc => solve L hr hc 4 [0, 1, 2, 3]
    (by decide) (by decide) (by decide +kernel)
  intro n _ hn L hr hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · exact ⟨id, Function.injective_id, fun _ _ _ => Subsingleton.elim _ _⟩
  · exact three L hr hc
  · exact five L hr hc

end LatinPermutationSearch

theorem OMA.solution : OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1.H2 :=
  LatinPermutationSearch.small
