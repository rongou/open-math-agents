import Mathlib
/-! # On the correspondence between proof nets and sequents
https://mathoverflow.net/questions/422045

Translation of derivations in the displayed tensor fragment to typed circuits over any signature of components. Record link occurrences in circuit composition order. Block exchange swaps ordered bundles, not unspecified occurrences of a given type.
-/
namespace OMA.S_mo_422045
inductive F where
 | atom : Nat → F
 | tensor : F → F → F
abbrev Ctx := List F
inductive Der (S : Ctx → Ctx → Type) : Ctx → Ctx → Type where
 | ax {i o} : S i o → Der S i o
 | right {g d} (l r m n : Ctx) (a b : F) : Der S g (l ++ [a] ++ r) → Der S d (m ++ [b] ++ n) → Der S (g ++ d) (l ++ m ++ [a.tensor b] ++ r ++ n)
 | left (g l : Ctx) {r} (a b : F) : Der S (g ++ [a,b] ++ l) r → Der S (g ++ [a.tensor b] ++ l) r
inductive Event (S : Ctx → Ctx → Type) where
 | base {i o} : S i o → Event S
 | join : F → F → Event S
 | split : F → F → Event S
inductive Net (S : Ctx → Ctx → Type) : Ctx → Ctx → List (Event S) → Type where
 | base {i o} (f : S i o) : Net S i o [.base f]
 | join (a b : F) : Net S [a,b] [a.tensor b] [.join a b]
 | split (a b : F) : Net S [a.tensor b] [a,b] [.split a b]
 | wires (i : Ctx) : Net S i i []
 | swap (i j : Ctx) : Net S (i ++ j) (j ++ i) []
 | seq {i j k s t} : Net S i j s → Net S j k t → Net S i k (s ++ t)
 | par {i j k h s t} : Net S i j s → Net S k h t → Net S (i ++ k) (j ++ h) (s ++ t)
def events {S i o} : Der S i o → List (Event S)
 | .ax f => [.base f]
 | .right _ _ _ _ a b p q => events p ++ events q ++ [.join a b]
 | .left _ _ a b p => .split a b :: events p

theorem main : ∀ (S : Ctx → Ctx → Type) {i o} (p : Der S i o), Nonempty (Net S i o (events p)) := by sorry
end OMA.S_mo_422045
