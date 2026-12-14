import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Fintype.Sum

/-!
# Bipartite Representation of a Directed Graph

Source: https://mathoverflow.net/questions/483788

Formalizes the standard bipartite double representation of a directed graph `E` on a
finite vertex set `V`: the simple graph `bipartiteDouble E` on `V ⊕ V` with edges
between `inl u` and `inr v` whenever `E u v` holds is 2-colorable, has adjacency matrix
equal to the block matrix `fromBlocks 0 A Aᵀ 0`, preserves out-degrees on the left and
in-degrees on the right, and has left-to-right perfect matchings in bijection with
permutation cycle covers of the directed graph.

Credit: @yhay81
-/

namespace OMA.S_mo_483788

/-- The bipartite double graph of a directed relation `E` on `V`, with vertex set `V ⊕ V`
and edges connecting `Sum.inl u` to `Sum.inr v` whenever `E u v`. -/
def bipartiteDouble {V : Type*} (E : V → V → Prop) : SimpleGraph (V ⊕ V) where
  Adj x y :=
    match x, y with
    | .inl u, .inr v => E u v
    | .inr v, .inl u => E u v
    | _, _ => False
  symm := ⟨by
    rintro (u | u) (v | v) h <;> exact h⟩
  loopless := ⟨by
    rintro (u | u) h <;> exact h⟩

instance {V : Type*} (E : V → V → Prop) [DecidableRel E] :
    DecidableRel (bipartiteDouble E).Adj := fun x y =>
  match x, y with
  | .inl u, .inr v => inferInstanceAs (Decidable (E u v))
  | .inr v, .inl u => inferInstanceAs (Decidable (E u v))
  | .inl _, .inl _ => isFalse id
  | .inr _, .inr _ => isFalse id

/-- The 0-1 adjacency matrix of a directed relation `E` on `V`. -/
def digraphAdj {V : Type*} (E : V → V → Prop) [DecidableRel E] : Matrix V V ℕ :=
  Matrix.of fun u v => if E u v then 1 else 0

/-- The 0-1 adjacency matrix of `bipartiteDouble E` on `V ⊕ V`. -/
def bipartiteAdj {V : Type*} (E : V → V → Prop) [DecidableRel E] :
    Matrix (V ⊕ V) (V ⊕ V) ℕ :=
  Matrix.of fun x y =>
    match x, y with
    | .inl u, .inr v => if E u v then 1 else 0
    | .inr v, .inl u => if E u v then 1 else 0
    | _, _ => 0

/-- For any directed graph `E` on a finite vertex set `V`, its bipartite double
representation `bipartiteDouble E`:
1. admits a proper 2-coloring;
2. has block adjacency matrix `Matrix.fromBlocks 0 (digraphAdj E) (digraphAdj E)ᵀ 0`;
3. has left-to-right degrees matching the out-degrees and in-degrees of `E`;
4. has left-to-right perfect matchings in bijection with permutation cycle covers of `E`. -/
theorem main :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (E : V → V → Prop) [DecidableRel E],
      (∃ c : V ⊕ V → Bool, ∀ x y, (bipartiteDouble E).Adj x y → c x ≠ c y) ∧
      bipartiteAdj E = Matrix.fromBlocks 0 (digraphAdj E) (digraphAdj E).transpose 0 ∧
      (∀ u : V,
        (Finset.univ.filter fun y : V ⊕ V => (bipartiteDouble E).Adj (.inl u) y).card =
          (Finset.univ.filter fun v : V => E u v).card) ∧
      (∀ v : V,
        (Finset.univ.filter fun x : V ⊕ V => (bipartiteDouble E).Adj (.inr v) x).card =
          (Finset.univ.filter fun u : V => E u v).card) ∧
      Nonempty ({f : V ≃ V // ∀ v, (bipartiteDouble E).Adj (.inl v) (.inr (f v))} ≃
        {σ : Equiv.Perm V // ∀ v, E v (σ v)}) := by
  sorry

end OMA.S_mo_483788
