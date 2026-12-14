import Mathlib

/-!
# The particle {4* | -4} - {4 | -4} of Winning Ways, in canonical form
Source: https://mathoverflow.net/questions/269408

The asker cools `{{6 | 4} | -5}` and finds a particle `G = {4* | -4} - {4 | -4}`.  He computes by hand
that its canonical form is `{{8* | *}, {8* | 0} | {0 | -8}, {* | -8}}`, and observes that `G` is
confused with `0` and `*` and less than `^^` (double up).

Combinatorial games are modelled as in the standard theory (Conway; Winning Ways): a game is a pair
of families of Left options and Right options (`PG`), with negation, disjunctive sum, and the
order defined by `x <= y` iff there is no Left option `x_L` with `y <= x_L` and no Right option
`y_R` with `y_R <= x` (defined by well-founded recursion).  `nat n` is the integer `n`
(Left has `n` free moves), `star = {0 | 0}`, `up = {0 | *}`.

The claim (`main`) proves: the sum game `G = {4* | -4} + (-{4 | -4})` is equal (`<=` both ways)
to the canonical form displayed by the asker, `G` is confused with `0` and with `*`, and
`G < ^^ = up + up`.
-/

namespace OMA.S_mo_269408

noncomputable section

/-- Short-style combinatorial games with options indexed by arbitrary small types. -/
inductive PG : Type 1
  | mk (α β : Type) (L : α → PG) (R : β → PG) : PG

namespace PG

/-- Index type of Left options. -/
def lT : PG → Type
  | mk α _ _ _ => α

/-- Index type of Right options. -/
def rT : PG → Type
  | mk _ β _ _ => β

/-- The Left options. -/
def mL : (x : PG) → x.lT → PG
  | mk _ _ L _ => L

/-- The Right options. -/
def mR : (x : PG) → x.rT → PG
  | mk _ _ _ R => R

/-- `y` is an option of `x`. -/
inductive IsOpt : PG → PG → Prop
  | left (x : PG) (i : x.lT) : IsOpt (x.mL i) x
  | right (x : PG) (j : x.rT) : IsOpt (x.mR j) x

/-- The option relation is well founded. -/
def optWF : { r : PG → PG → Prop // WellFounded r } :=
  ⟨IsOpt, ⟨fun x => by
    induction x with
    | mk α β L R ihL ihR =>
      exact Acc.intro _ (fun y h => by
        cases h with
        | left _ i => exact ihL i
        | right _ j => exact ihR j)⟩⟩

/-- The order on games: `x ≤ y` iff no Left option of `x` is `≥ y` and no Right option of `y`
is `≤ x`. -/
def le (x y : PG) : Prop :=
  Sym2.GameAdd.recursion (C := fun _ _ => Prop) optWF.2
    (fun x y ih =>
      (∀ i, ¬ ih y (x.mL i) (by
          rw [Sym2.eq_swap]; exact Sym2.GameAdd.fst (IsOpt.left x i))) ∧
      (∀ j, ¬ ih (y.mR j) x (by
          rw [Sym2.eq_swap]; exact Sym2.GameAdd.snd (IsOpt.right y j)))) x y

/-- Negation: swap the roles of Left and Right. -/
def neg : PG → PG
  | mk α β L R => mk β α (fun j => neg (R j)) (fun i => neg (L i))

/-- Disjunctive sum. -/
def add : PG → PG → PG := fun x =>
  PG.rec (motive := fun _ => PG → PG)
    (fun xl xr _ _ IHxl IHxr y =>
      PG.rec (motive := fun _ => PG)
        (fun yl yr yL yR IHyl IHyr =>
          mk (xl ⊕ yl) (xr ⊕ yr)
            (Sum.elim (fun i => IHxl i (mk yl yr yL yR)) IHyl)
            (Sum.elim (fun i => IHxr i (mk yl yr yL yR)) IHyr)) y) x

/-- Equality of games: `x ≤ y` and `y ≤ x`. -/
def Equiv (x y : PG) : Prop := le x y ∧ le y x

/-- The game `0 = { | }`. -/
def zero : PG := mk Empty Empty nofun nofun

/-- The integer `n`: Left has `n` spare moves. -/
def nat : ℕ → PG
  | 0 => zero
  | n + 1 => mk Unit Empty (fun _ => nat n) nofun

/-- `* = {0 | 0}`. -/
def star : PG := mk Unit Unit (fun _ => zero) (fun _ => zero)

/-- `↑ = {0 | *}`. -/
def up : PG := mk Unit Unit (fun _ => zero) (fun _ => star)

/-- `4*`, i.e. `4 + *`. -/
def four_star : PG := add (nat 4) star

/-- The hot game `{4* | -4}`. -/
def A : PG := mk Unit Unit (fun _ => four_star) (fun _ => neg (nat 4))

/-- The hot game `{4 | -4}`. -/
def B : PG := mk Unit Unit (fun _ => nat 4) (fun _ => neg (nat 4))

/-- The particle `{4* | -4} - {4 | -4}`. -/
def G : PG := add A (neg B)

/-- `8*`. -/
def eight_star : PG := add (nat 8) star

/-- The asker's canonical form `{{8* | *}, {8* | 0} | {0 | -8}, {* | -8}}`. -/
def C : PG :=
  mk (Fin 2) (Fin 2)
    ![mk Unit Unit (fun _ => eight_star) (fun _ => star),
      mk Unit Unit (fun _ => eight_star) (fun _ => zero)]
    ![mk Unit Unit (fun _ => zero) (fun _ => neg (nat 8)),
      mk Unit Unit (fun _ => star) (fun _ => neg (nat 8))]

end PG

open PG in
theorem main :
    Equiv G C ∧ ¬ le G zero ∧ ¬ le zero G ∧ ¬ le G star ∧ ¬ le star G ∧
      le G (add up up) ∧ ¬ le (add up up) G := by
  sorry

end

end OMA.S_mo_269408
