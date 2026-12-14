import OMAStatements.S_mo_397214
open OMA.S_mo_397214

-- f g = g.2 0 read in K = ZMod 2 = Fin 2; both cocycle facts by decide. A coboundary would give
-- z 1 1 = u 1 + u 1 + u 1 and z t t = u t + u 1 + u t, which no values a = u 1, b = u t satisfy (decide).
def t : G := (1, .swap 0 1)
def f (g : G) : K := g.2 0

theorem OMA.solution : type_of% @OMA.S_mo_397214.main :=
  ⟨⟨f, by decide⟩, fun g h => f g * f h, by decide, fun ⟨u, h⟩ => (by decide : ∀ a b : K, 0 = a + a + a → 1 = b + a + b → False) (u 1) (u t) (h 1 1) ((by decide : t * t = 1) ▸ h t t)⟩
