import Mathlib

/-!
# Sheaves of abelian groups with finite-rank free stalks over a compact space

Source: https://mathoverflow.net/questions/75275 (posed by GMark, 2011-09-13;
listed on the desk as https://lefttosolve.com/p/mo-75275)

The question as the source states it: "The question concerns a sheaf `S` of abelian groups
over a compact space `X`. Suppose each stalk `S_x` is finite rank free. Is the group of
global sections free?"

In a comment on the question the asker adds that the space is not necessarily Hausdorff
(an affirmative answer in the Hausdorff case would also be of interest). Comments on the
page settle only special cases (the constant sheaf `ℤ` on a compact Hausdorff space, via
Nöbeling's theorem; sheaves whose sections are free on a neighbourhood of every point;
sheaves with finitely generated global sections); there is no answer.

Which part is stated. The source asks a yes/no question and gives no answer. `main` states
its positive reading in the universal form: for EVERY compact topological space `X` (not
assumed Hausdorff, as the asker specifies) and EVERY sheaf `S` of abelian groups on `X` whose
stalks are all free abelian groups of finite rank, the group of global sections `S(X)` is a
free abelian group. A proof answers the question yes; a counterexample (a compact `X` and
such a sheaf with non-free global sections) answers it no.

Conventions.
- "Compact" is Mathlib's `CompactSpace`: every open cover has a finite subcover. No separation
  axiom is assumed, following the asker's comment that `X` is not necessarily Hausdorff.
- "Sheaf of abelian groups" is a sheaf of `AddCommGrpCat` on the open sets of `X`
  (`X.Sheaf AddCommGrpCat`, with `X` viewed as a `TopCat`).
- "Free of finite rank" for a stalk `M` is `Module.Free ℤ M ∧ Module.Finite ℤ M` (a free
  abelian group with a finite basis; rank `0` is allowed).
- The group of global sections is `S.presheaf.obj (op ⊤)`, sections over the whole space.
- The universe `u` is arbitrary; nothing is truncated and no junk values are involved.
-/

universe u

namespace OMA.S_mo_75275

/-- For every compact topological space `X` and every sheaf `S` of abelian groups on `X` whose
stalks `S_x` are all free of finite rank, the group `S(X)` of global sections is free. -/
theorem main :
    ∀ (X : TopCat.{u}) [CompactSpace X] (S : X.Sheaf AddCommGrpCat.{u}),
      (∀ x : X, Module.Free ℤ (S.presheaf.stalk x) ∧ Module.Finite ℤ (S.presheaf.stalk x)) →
      Module.Free ℤ (S.presheaf.obj (Opposite.op ⊤)) := by
  sorry

end OMA.S_mo_75275
