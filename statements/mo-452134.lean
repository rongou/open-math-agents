import Mathlib
/-! # Equalizer-product formula for infinity-categorical limits
https://mathoverflow.net/questions/452134

Counterexample to the proposed construction *using the slice of sets*. Use the nerves of [1] and Set and the diagram PUnit → Bool. An n-simplex of [1] is a monotone string of n+1 vertices. A map between the indexing families over the object set reindexes products without changing the labelled factor. Even allowing arbitrary such reindexings in the direction needed for a cosimplicial product, its limit cannot be the limit PUnit of the original arrow.
-/
namespace OMA.S_mo_452134
open CategoryTheory CategoryTheory.Limits
abbrev Str (n : SimplexCategory) := Fin (n.len+1) →o Fin 2
def last {n : SimplexCategory} (s : Str n) := s (Fin.last n.len)
def D (i : Fin 2) : Type := if i = 0 then PUnit else Bool
abbrev ProdAt (n : SimplexCategory) := (s : Str n) → D (last s)
theorem main : ∀ (X : SimplexCategory ⥤ Type) (e : ∀ n, X.obj n ≃ ProdAt n)
    (r : ∀ {m n : SimplexCategory}, (m ⟶ n) → Str n → Str m)
    (h : ∀ {m n} (f : m ⟶ n) (s : Str n), last (r f s) = last s),
    (∀ {m n} (f : m ⟶ n) (x : X.obj m) (s : Str n),
      e n (X.map f x) s = (h f s) ▸ (e m x (r f s))) →
    ∀ (c : Cone X), IsLimit c → ¬ Nonempty (c.pt ≃ PUnit) := by sorry
end OMA.S_mo_452134
