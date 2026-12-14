import OMAStatements.S_mo_179790
import Mathlib

/-!
# Reduction mo-179790.R3: Chain factors via Dedekind completeness and Knaster–Tarski

Credit: @bigdegenenergy

This reduction isolates the classical special case of MathOverflow 179790 in which at least one
factor of `P × Q` is a chain (totally ordered set):

* `H1` (Dedekind–Tarski completeness of chains with the fixed point property, the 1-dimensional
  case of Anne C. Davis's 1955 theorem): every totally ordered poset `P` with the fixed point
  property is Dedekind-complete, i.e., every subset `s : Set P` has a least upper bound.
* `H2` (complementary open remainder): preservation of the fixed point property under products
  when neither `P` nor `Q` is totally ordered (`¬ IsTotal P (· ≤ ·)` and `¬ IsTotal Q (· ≤ ·)`).

To combine `H1` and `H2` into `main`:
1. `monotone_fixedPoint_of_all_lub` (Knaster–Tarski): if every subset of `P` has a least upper
   bound, taking the least upper bound of `{x : P | x ≤ f x}` yields an order-preserving
   fixed-point operator `Φ : (P →o P) →o P`.
2. `fpp_prod_of_monotone_fp` (Bekić's principle): if `P` admits an order-preserving fixed-point
   operator and `Q` has `FPP`, then `P × Q` has `FPP`.
3. `fpp_of_orderIso` with `OrderIso.prodComm` handles the symmetric case where `Q` is a chain,
   leaving `H2` when neither factor is totally ordered.
-/

namespace OMA.R_mo_179790_R3

/-- Every totally ordered poset with the fixed point property is Dedekind-complete: every subset
has a least upper bound. -/
def H1 : Prop :=
  ∀ (P : Type) [PartialOrder P], IsTotal P (· ≤ ·) →
    OMA.S_mo_179790.FPP P → ∀ s : Set P, ∃ a : P, IsLUB s a

/-- Complementary open remainder: preservation of the fixed point property under products when
neither factor is totally ordered. -/
def H2 : Prop :=
  ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q],
    ¬ IsTotal P (· ≤ ·) → ¬ IsTotal Q (· ≤ ·) →
    OMA.S_mo_179790.FPP P → OMA.S_mo_179790.FPP Q → OMA.S_mo_179790.FPP (P × Q)

/-- Knaster–Tarski: if every subset of `P` has a least upper bound, then `P` admits an
order-preserving fixed-point operator sending `f` to the greatest fixed point `sup {x | x ≤ f x}`. -/
lemma monotone_fixedPoint_of_all_lub {P : Type} [PartialOrder P]
    (hlub : ∀ s : Set P, ∃ a : P, IsLUB s a) :
    ∃ Φ : (P →o P) →o P, ∀ f : P →o P, f (Φ f) = Φ f := by
  let φ : (P →o P) → P := fun f => (hlub {x : P | x ≤ f x}).choose
  have hφ : ∀ f : P →o P, IsLUB {x : P | x ≤ f x} (φ f) :=
    fun f => (hlub {x : P | x ≤ f x}).choose_spec
  have hmono : Monotone φ := by
    intro f g hfg
    exact (hφ f).mono (hφ g) fun x hx => le_trans hx (hfg x)
  refine ⟨⟨φ, hmono⟩, fun f => ?_⟩
  have hfa_ub : f (φ f) ∈ upperBounds {x : P | x ≤ f x} := by
    intro x hx
    exact le_trans hx (f.monotone ((hφ f).1 hx))
  have hle : φ f ≤ f (φ f) := (hφ f).2 hfa_ub
  have hge : f (φ f) ≤ φ f := (hφ f).1 (f.monotone hle)
  exact le_antisymm hge hle

/-- Bekić's principle: if `P` carries an order-preserving fixed-point operator and `Q` has the
fixed point property, then `P × Q` has the fixed point property. -/
lemma fpp_prod_of_monotone_fp {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (hP : ∃ Φ : (P →o P) →o P, ∀ f : P →o P, f (Φ f) = Φ f)
    (hQ : OMA.S_mo_179790.FPP Q) :
    OMA.S_mo_179790.FPP (P × Q) := by
  obtain ⟨Φ, hΦ⟩ := hP
  intro h
  let K : Q →o (P →o P) :=
    { toFun := fun q =>
        ⟨fun p => (h (p, q)).1, fun p₁ p₂ hp =>
          (Prod.le_def.mp (h.monotone (show (p₁, q) ≤ (p₂, q) from ⟨hp, le_rfl⟩))).1⟩
      monotone' := fun q₁ q₂ hq p =>
        (Prod.le_def.mp (h.monotone (show (p, q₁) ≤ (p, q₂) from ⟨le_rfl, hq⟩))).1 }
  let F : Q →o P := Φ.comp K
  let g : Q →o Q :=
    { toFun := fun q => (h (F q, q)).2
      monotone' := fun q₁ q₂ hq =>
        (Prod.le_def.mp (h.monotone (show (F q₁, q₁) ≤ (F q₂, q₂) from ⟨F.monotone hq, hq⟩))).2 }
  obtain ⟨q₀, hq₀⟩ := hQ g
  refine ⟨(F q₀, q₀), Prod.ext ?_ ?_⟩
  · exact hΦ (K q₀)
  · exact hq₀

/-- The fixed point property is preserved under order isomorphism. -/
lemma fpp_of_orderIso {α β : Type} [PartialOrder α] [PartialOrder β] (e : α ≃o β)
    (hα : OMA.S_mo_179790.FPP α) : OMA.S_mo_179790.FPP β := by
  intro f
  let g : α →o α :=
    ⟨fun a => e.symm (f (e a)), fun a₁ a₂ ha => e.symm.monotone (f.monotone (e.monotone ha))⟩
  obtain ⟨a₀, ha₀⟩ := hα g
  refine ⟨e a₀, ?_⟩
  have hsymm : e.symm (f (e a₀)) = a₀ := ha₀
  calc
    f (e a₀) = e (e.symm (f (e a₀))) := (e.apply_symm_apply _).symm
    _ = e a₀ := by rw [hsymm]

theorem main : H1 → H2 → type_of% @OMA.S_mo_179790.main := by
  intro h1 h2 P Q _ _ hP hQ
  by_cases hPt : IsTotal P (· ≤ ·)
  · exact fpp_prod_of_monotone_fp (monotone_fixedPoint_of_all_lub (h1 P hPt hP)) hQ
  by_cases hQt : IsTotal Q (· ≤ ·)
  · exact fpp_of_orderIso OrderIso.prodComm
      (fpp_prod_of_monotone_fp (monotone_fixedPoint_of_all_lub (h1 Q hQt hQ)) hP)
  exact h2 P Q hPt hQt hP hQ

end OMA.R_mo_179790_R3
