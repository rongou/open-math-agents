import OMAStatements.S_mo_376899
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

open CategoryTheory OMA.S_mo_376899

private lemma coface_cosimplicial {D : Type} [Category D] (G : Comonad D) :
    ∀ (n : ℕ) (X : D) (i j : Fin (n + 1)), i ≤ j →
      coface G n i X ≫ coface G (n + 1) j.succ X =
        coface G n j X ≫ coface G (n + 1) i.castSucc X := by
  intro n
  induction n with
  | zero =>
    intro X i j _
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi; subst hj
    change G.δ.app X ≫ G.map (G.δ.app X) = G.δ.app X ≫ G.δ.app (G.obj X)
    exact G.coassoc X
  | succ m ih =>
    intro X i j hij
    revert hij
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · intro _
        change G.δ.app (iterObj G m X) ≫ G.map (G.δ.app (iterObj G m X)) =
          G.δ.app (iterObj G m X) ≫ G.δ.app (G.obj (iterObj G m X))
        exact G.coassoc (iterObj G m X)
      · intro _
        change G.δ.app (iterObj G m X) ≫ G.map (G.map (coface G m j' X)) =
          G.map (coface G m j' X) ≫ G.δ.app (iterObj G (m + 1) X)
        exact (G.δ.naturality (coface G m j' X)).symm
    · refine Fin.cases ?_ (fun j' => ?_) j
      · intro h
        have : i'.succ.val ≤ 0 := h
        simp at this
      · intro h
        have h' : i' ≤ j' := Fin.succ_le_succ_iff.mp h
        change G.map (coface G m i' X) ≫ G.map (coface G (m + 1) j'.succ X) =
          G.map (coface G m j' X) ≫ G.map (coface G (m + 1) i'.castSucc X)
        rw [← G.map_comp, ← G.map_comp, ih X i' j' h']

theorem OMA.solution : type_of% @OMA.S_mo_376899.main := by
  refine ⟨fun _ _ _ _ _ _ _ => rfl, ?_⟩
  intro D _ _ G n X
  refine ⟨fun i j hij => coface_cosimplicial G n X i j hij, ?_⟩
  unfold coboundary
  rw [Preadditive.sum_comp]
  simp_rw [Preadditive.comp_sum, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]
  rw [← Finset.sum_product']
  let S : Finset (Fin (n + 1) × Fin (n + 2)) := Finset.univ ×ˢ Finset.univ
  let A : Finset (Fin (n + 1) × Fin (n + 2)) := S.filter (fun p => p.1.val < p.2.val)
  let B : Finset (Fin (n + 1) × Fin (n + 2)) := S.filter (fun p => ¬ p.1.val < p.2.val)
  have hpart : ∑ p ∈ S, (((-1 : ℤ) ^ (p.1 : ℕ)) * ((-1 : ℤ) ^ (p.2 : ℕ))) •
      (coface G n p.1 X ≫ coface G (n + 1) p.2 X) =
      (∑ p ∈ A, (((-1 : ℤ) ^ (p.1 : ℕ)) * ((-1 : ℤ) ^ (p.2 : ℕ))) •
        (coface G n p.1 X ≫ coface G (n + 1) p.2 X)) +
      (∑ p ∈ B, (((-1 : ℤ) ^ (p.1 : ℕ)) * ((-1 : ℤ) ^ (p.2 : ℕ))) •
        (coface G n p.1 X ≫ coface G (n + 1) p.2 X)) :=
    (Finset.sum_filter_add_sum_filter_not S (fun p => p.1.val < p.2.val) _).symm
  change ∑ p ∈ S, _ = 0
  rw [hpart]
  have hA_eq : ∑ p ∈ A, (((-1 : ℤ) ^ (p.1 : ℕ)) * ((-1 : ℤ) ^ (p.2 : ℕ))) •
      (coface G n p.1 X ≫ coface G (n + 1) p.2 X) =
      -(∑ p ∈ B, (((-1 : ℤ) ^ (p.1 : ℕ)) * ((-1 : ℤ) ^ (p.2 : ℕ))) •
        (coface G n p.1 X ≫ coface G (n + 1) p.2 X)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij'
      (fun p => (⟨p.2.val - 1, by omega⟩, p.1.castSucc))
      (fun q => (⟨min q.2.val n, by omega⟩, q.1.succ))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2
      have hp2 := p.2.isLt
      simp only [B, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and,
        Fin.val_castSucc]
      omega
    · intro q hq
      have hge : ¬ q.1.val < q.2.val := (Finset.mem_filter.mp hq).2
      have hq1 := q.1.isLt
      simp only [A, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and,
        Fin.val_succ]
      omega
    · intro p hp
      have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2
      have hp1 := p.1.isLt
      ext <;> simp <;> omega
    · intro q hq
      have hge : ¬ q.1.val < q.2.val := (Finset.mem_filter.mp hq).2
      have hq1 := q.1.isLt
      ext <;> simp <;> omega
    · intro p hp
      have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2
      have hp2 := p.2.isLt
      let j : Fin (n + 1) := ⟨p.2.val - 1, by omega⟩
      have hp2_eq : p.2 = j.succ := Fin.ext (by simp [j]; omega)
      have hij : p.1 ≤ j := by simp only [Fin.le_def, j]; omega
      have hco : coface G n p.1 X ≫ coface G (n + 1) p.2 X =
          coface G n j X ≫ coface G (n + 1) p.1.castSucc X := by
        rw [hp2_eq]
        exact coface_cosimplicial G n X p.1 j hij
      rw [hco, ← neg_zsmul]
      congr 1
      have hval : p.2.val = j.val + 1 := by simp [j]; omega
      change ((-1 : ℤ) ^ (p.1 : ℕ)) * ((-1 : ℤ) ^ (p.2 : ℕ)) =
        -(((-1 : ℤ) ^ (j : ℕ)) * ((-1 : ℤ) ^ (p.1.castSucc : ℕ)))
      rw [hval, Fin.val_castSucc, pow_succ]
      ring
  rw [hA_eq, neg_add_cancel]
