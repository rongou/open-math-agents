import Mathlib

/-!
# Central Element in Sklyanin Algebras?

Source: https://mathoverflow.net/questions/128735 (euklid345, 2013-04-25)
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

Quoted: "These are generated in degree 1 by three variables x,y,z, and have three defining
relations in degree 2, which you can get by multiplying the matrix
M = [[cx, bz, ay], [az, cy, bx], [by, ax, cz]] either on the left or right by the row/column
vector of variables. ... Such algebras A contain a central regular element of degree 3, let me
call it g. ... g = c(c^3-b^3)y^3 + b(c^3-a^3)yxz + a(b^3-c^3)xyz + c(a^3-c^3)x^3.
... My question is: is there a conceptual way to get this element g?"

Reading. The question ("a conceptual way") is not a formal statement; its formal content is the
claim that the displayed `g` is central. `A = k<x,y,z> / (r1, r2, r3)` is `RingQuot` of
`FreeAlgebra k (Fin 3)`, with `M (x,y,z)^T = (r1,r2,r3)^T`:
`r1 = c x x + b z y + a y z`, `r2 = a z x + c y y + b x z`, `r3 = b y x + a x y + c z z`
(multiplying by the row vector on the left gives the same three relations). We state centrality
for every commutative ring `k` and all `a b c : k`, which includes every field and every triple
(the excluded finite set only matters for regularity). Regularity of `g` is not formalized.
-/

universe u

namespace OMA.S_mo_128735

/-- The generators `x, y, z` of `k<x, y, z> = FreeAlgebra k (Fin 3)`. -/
noncomputable abbrev x (k : Type u) [CommRing k] : FreeAlgebra k (Fin 3) := FreeAlgebra.ι k 0
noncomputable abbrev y (k : Type u) [CommRing k] : FreeAlgebra k (Fin 3) := FreeAlgebra.ι k 1
noncomputable abbrev z (k : Type u) [CommRing k] : FreeAlgebra k (Fin 3) := FreeAlgebra.ι k 2

/-- `r1 = c x x + b z y + a y z`, the first entry of `M (x, y, z)^T`. -/
noncomputable def r1 (k : Type u) [CommRing k] (a b c : k) : FreeAlgebra k (Fin 3) :=
  c • (x k * x k) + b • (z k * y k) + a • (y k * z k)
/-- `r2 = a z x + c y y + b x z`. -/
noncomputable def r2 (k : Type u) [CommRing k] (a b c : k) : FreeAlgebra k (Fin 3) :=
  a • (z k * x k) + c • (y k * y k) + b • (x k * z k)
/-- `r3 = b y x + a x y + c z z`. -/
noncomputable def r3 (k : Type u) [CommRing k] (a b c : k) : FreeAlgebra k (Fin 3) :=
  b • (y k * x k) + a • (x k * y k) + c • (z k * z k)

/-- The relations `ri ~ 0` defining the Sklyanin algebra. -/
inductive Rel (k : Type u) [CommRing k] (a b c : k) :
    FreeAlgebra k (Fin 3) → FreeAlgebra k (Fin 3) → Prop
  | rel1 : Rel k a b c (r1 k a b c) 0
  | rel2 : Rel k a b c (r2 k a b c) 0
  | rel3 : Rel k a b c (r3 k a b c) 0

/-- The Sklyanin algebra `A = k<x, y, z> / (r1, r2, r3)`. -/
abbrev SklyaninAlgebra (k : Type u) [CommRing k] (a b c : k) : Type u := RingQuot (Rel k a b c)

/-- `g = c(c^3-b^3) y^3 + b(c^3-a^3) yxz + a(b^3-c^3) xyz + c(a^3-c^3) x^3`, as in the question. -/
noncomputable def g (k : Type u) [CommRing k] (a b c : k) : FreeAlgebra k (Fin 3) :=
  (c * (c ^ 3 - b ^ 3)) • (y k * y k * y k) + (b * (c ^ 3 - a ^ 3)) • (y k * x k * z k)
    + (a * (b ^ 3 - c ^ 3)) • (x k * y k * z k) + (c * (a ^ 3 - c ^ 3)) • (x k * x k * x k)

/-- `g` is central in the Sklyanin algebra. -/
theorem main : ∀ (k : Type u) [CommRing k] (a b c : k),
    RingQuot.mkAlgHom k (Rel k a b c) (g k a b c) ∈ Subalgebra.center k (SklyaninAlgebra k a b c) := by
  sorry

end OMA.S_mo_128735
