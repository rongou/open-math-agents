import OMAStatements.S_mo_348158

-- Credit: @Oceanswave

/-!
# Edge-coloring characterization of induced subgraphs of rook graphs

We prove MathOverflow 348158 (`OMA.S_mo_348158.main`): a finite connected simple graph `G`
embeds as an induced subgraph of the `n`-dimensional rook graph on `Fin n → ℕ` if and only if
`G` admits a symmetric `n`-edge-coloring whose single-color deletion components separate all
distinct vertices and separate two vertices in exactly one color precisely when they are adjacent.
-/

namespace OMA.P_mo_348158

open OMA.S_mo_348158

lemma exists_coord {V : Type} [Finite V] (s : Setoid V) :
    ∃ g : V → ℕ, ∀ u v, g u = g v ↔ s.r u v := by
  have _ : Finite (Quotient s) := Finite.of_surjective (Quotient.mk s) Quotient.exists_rep
  rcases Countable.exists_injective_nat (Quotient s) with ⟨e, he⟩
  refine ⟨fun v => e (Quotient.mk s v), fun u v => ?_⟩
  rw [he.eq_iff]
  exact Quotient.eq

lemma forward {n : ℕ} {V : Type} {G : SimpleGraph V}
    (f : V ↪ (Fin n → ℕ)) (hf : ∀ u v, G.Adj u v ↔ ∃! i, f u i ≠ f v i) :
    ∃ color : EdgeColoring G n,
      (∀ u v (h : G.Adj u v), color h.symm = color h) ∧
      (∀ u v, (∀ i, (deleteColor color i).r u v) → u = v) ∧
      (∀ u v, G.Adj u v ↔ ∃! i, ¬ (deleteColor color i).r u v) := by
  let color : EdgeColoring G n := fun ⦃u v⦄ h => ((hf u v).mp h).exists.choose
  have hspec : ∀ ⦃u v⦄ (h : G.Adj u v), f u (color h) ≠ f v (color h) :=
    fun ⦃u v⦄ h => ((hf u v).mp h).exists.choose_spec
  have huniq : ∀ ⦃u v⦄ (h : G.Adj u v) {j : Fin n}, f u j ≠ f v j → j = color h := by
    intro u v h j hj
    rcases (hf u v).mp h with ⟨i, -, hi⟩
    exact (hi j hj).trans (hi (color h) (hspec h)).symm
  have hcoord : ∀ {i u v}, (deleteColor color i).r u v → f u i = f v i := by
    intro i u v hr
    change Relation.EqvGen (fun a b => ∃ h : G.Adj a b, color h ≠ i) u v at hr
    induction hr with
    | rel a b hab =>
      rcases hab with ⟨h, hne⟩
      by_contra hfab
      exact hne (huniq h hfab).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  refine ⟨color, ?_, ?_, ?_⟩
  · intro u v h
    exact huniq h (hspec h.symm).symm
  · intro u v hall
    exact f.injective (funext fun i => hcoord (hall i))
  · intro u v
    constructor
    · intro h
      refine ⟨color h, ?_, ?_⟩
      · intro hr
        exact hspec h (hcoord hr)
      · intro j hj
        by_contra hne
        exact hj (Relation.EqvGen.rel u v ⟨h, Ne.symm hne⟩)
    · rintro ⟨i, hi, hiuniq⟩
      apply (hf u v).mpr
      refine ⟨i, ?_, ?_⟩
      · intro hfi
        have hall : ∀ j, f u j = f v j := by
          intro j
          by_cases hji : j = i
          · exact hji ▸ hfi
          · apply hcoord
            by_contra hnot
            exact hji (hiuniq j hnot)
        have huv : u = v := f.injective (funext hall)
        subst huv
        exact hi ((deleteColor color i).iseqv.refl u)
      · intro j hj
        exact hiuniq j (fun hr => hj (hcoord hr))

lemma backward {n : ℕ} {V : Type} [Finite V] {G : SimpleGraph V}
    (color : EdgeColoring G n)
    (hsep : ∀ u v, (∀ i, (deleteColor color i).r u v) → u = v)
    (hadj : ∀ u v, G.Adj u v ↔ ∃! i, ¬ (deleteColor color i).r u v) :
    ∃ f : V ↪ (Fin n → ℕ), ∀ u v, G.Adj u v ↔ ∃! i, f u i ≠ f v i := by
  choose g hg using fun i : Fin n => exists_coord (deleteColor color i)
  refine ⟨⟨fun v i => g i v, ?_⟩, ?_⟩
  · intro u v huv
    apply hsep
    intro i
    exact (hg i u v).mp (congrFun huv i)
  · intro u v
    rw [hadj u v]
    exact existsUnique_congr fun i => not_congr (hg i u v).symm

end OMA.P_mo_348158

open OMA.S_mo_348158 OMA.P_mo_348158 in
theorem OMA.solution : type_of% @OMA.S_mo_348158.main := by
  intro n V _ G _
  constructor
  · rintro ⟨f, hf⟩
    exact forward f hf
  · rintro ⟨color, -, hsep, hadj⟩
    exact backward color hsep hadj
