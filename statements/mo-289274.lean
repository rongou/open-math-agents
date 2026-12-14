import Mathlib

/-!
# Decidability of the equational theory of ternary self-distributive algebras

Source: https://mathoverflow.net/questions/289274 (posed by Joseph Van Name; listed on the desk as
https://lefttosolve.com/p/mo-289274)

Source text: "A ternary self-distributive algebra is an algebra `(X,t)` that satisfies the identity
`t(u,v,t(x,y,z))=t(t(u,v,x),t(u,v,y),t(u,v,z))`. Is the equational theory of the variety of
ternary self-distributive algebras decidable? If so, then when are two terms equivalent in the
variety of ternary self-distributive algebras. It may be easier to prove the decidability of this
variety if one assumes strong large cardinal hypotheses."

Which part is stated. The first question, whether the equational theory is decidable, is a yes/no
question, so `main` states its affirmative answer: there is an algorithm which, given two terms
in one ternary operation symbol and countably many variables, decides whether they are equal in
every ternary self-distributive algebra. The second sentence (a description of the equivalence of
terms, "if so") is conditional on a positive answer and asks for an explicit description; it has no
single value to state, so it is not part of `main`. The large-cardinal remark is a comment on a
possible proof method, not part of the question.

Conventions.
- The language has exactly one function symbol, a ternary one (`TernLang`); terms are Mathlib's
  `FirstOrder.Language.Term` over the variables `ℕ`.
- An algebra is a type `A` (in universe `0`, which gives the same equational consequences for
  countably many variables) with a ternary operation `t : A → A → A → A`. It is a ternary
  self-distributive algebra when `t u v (t x y z) = t (t u v x) (t u v y) (t u v z)` for all
  `u v x y z : A`. The empty type is allowed.
- `HoldsInVariety s r` says that `s = r` holds in the variety: for every ternary self-distributive
  algebra and every assignment `ν : ℕ → A`, `s` and `r` take the same value.
- Decidability is Mathlib's `Computable`: there is a computable `f : ℕ → Bool` which, on the
  Gödel number of a pair of terms (Mathlib's `Encodable` on terms, with the symbol encoding below),
  returns `true` exactly when the pair holds in the variety. The Gödel numbering is effective, and
  for a language with one symbol all effective numberings give the same notion.
-/

namespace OMA.S_mo_289274

open FirstOrder

/-- The language with a single ternary function symbol and no relation symbols. -/
def TernLang : FirstOrder.Language.{0, 0} :=
  ⟨fun n => PLift (n = 3), fun _ => Empty⟩

/-- Gödel numbering of the function symbols of `TernLang`: there is only one, of arity `3`. -/
instance : Encodable (Σ n, TernLang.Functions n) :=
  Encodable.ofLeftInjection (fun _ => ()) (fun _ => some ⟨3, ⟨rfl⟩⟩) (by
    rintro ⟨n, ⟨rfl⟩⟩
    rfl)

/-- The `TernLang`-structure on `A` interpreting the ternary symbol as the operation `t`. -/
abbrev ternStructure {A : Type} (t : A → A → A → A) : TernLang.Structure A where
  funMap := fun {n} f xs => by
    obtain ⟨rfl⟩ := f
    exact t (xs 0) (xs 1) (xs 2)
  RelMap := fun {_} r _ => Empty.elim r

/-- `(X, t)` is a ternary self-distributive algebra: `t(u,v,t(x,y,z)) = t(t(u,v,x),t(u,v,y),t(u,v,z))`
for all `u, v, x, y, z`. -/
def IsTernarySD {A : Type} (t : A → A → A → A) : Prop :=
  ∀ u v x y z : A, t u v (t x y z) = t (t u v x) (t u v y) (t u v z)

/-- The identity `s = r` holds in the variety of ternary self-distributive algebras: in every
ternary self-distributive algebra `(A, t)` and under every assignment `ν : ℕ → A` of the
variables, `s` and `r` evaluate to the same element. -/
def HoldsInVariety (s r : TernLang.Term ℕ) : Prop :=
  ∀ (A : Type) (t : A → A → A → A), IsTernarySD t → ∀ ν : ℕ → A,
    letI : TernLang.Structure A := ternStructure t
    s.realize ν = r.realize ν

/-- The equational theory of the variety of ternary self-distributive algebras is decidable: there
is a computable function which, on the Gödel number of a pair of terms, decides whether the pair
holds in the variety. -/
theorem main :
    ∃ f : ℕ → Bool, Computable f ∧
      ∀ p : TernLang.Term ℕ × TernLang.Term ℕ,
        f (Encodable.encode p) = true ↔ HoldsInVariety p.1 p.2 := by
  sorry

end OMA.S_mo_289274
