import OMAStatements.S_mo_450276
import Mathlib
open FirstOrder FirstOrder.Language Filter

theorem OMA.solution : type_of% @OMA.S_mo_450276.main := by
  classical
  intro I D L M N sM ne sN q
  dsimp only
  let fam := fun _ : I => M
  letI : ∀ i, L.Structure (fam i) := fun _ => sM
  letI : ∀ i, Nonempty (fam i) := fun _ => ne
  let P := (D : Filter I).Product fam
  have los := fun {n : ℕ} (φ : L.Formula (Fin n)) (x : Fin n → I → M) => Ultraproduct.realize_formula_cast (M := fam) (u := D) φ x
  constructor
  · intro h
    have compat (f g : I → M) (hfg : ∀ᶠ i in (D : Filter I), f i = g i) : q f = q g := by
      let φ : L.Formula (Fin 2) := (Term.var 0).equal (Term.var 1)
      have hh := (h 2 φ ![f,g]).2
      simpa [φ, Formula.realize_equal, Function.comp_def] using hh (by simpa [φ, Formula.realize_equal] using hfg)
    let k : P → N := Quotient.lift q (fun f g w => compat f g w)
    have hk (f : I → M) : k (Quotient.mk _ f) = q f := rfl
    let e : P ↪ₑ[L] N := ⟨k, by
      intro n φ y
      let x : Fin n → I → M := fun j => Quotient.out (y j)
      have hy : y = fun j => Quotient.mk _ (x j) := funext fun j => (Quotient.out_eq _).symm
      rw [hy]
      exact (h n φ x).trans (los φ x).symm⟩
    refine ⟨e, hk, ?_⟩
    intro e' he
    apply DFunLike.ext
    intro z
    refine Quotient.inductionOn z ?_
    intro f
    exact (he f).trans (hk f).symm
  · rintro ⟨e, he, _⟩ n φ x
    have hmap := e.map_formula' φ (fun j => Quotient.mk _ (x j))
    have heq : q ∘ x = (fun j => e (Quotient.mk _ (x j))) := funext fun j => (he (x j)).symm
    rw [heq]
    exact hmap.trans (los φ x)
