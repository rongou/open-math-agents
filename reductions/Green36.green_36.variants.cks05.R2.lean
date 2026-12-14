import FormalConjectures.GreensOpenProblems.«36»
import Mathlib

/-!
# A square-index construction for Green's Problem 36

Credit: @bigdegenenergy
-/

namespace OMA.R_Green36_green_36_variants_cks05_R2

open Filter
open scoped Pointwise

/-- The square-index construction: the two families vary in different coordinates
of the product group and use the first coordinate to label their sumsets. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    ∃ (A B : Fin (m ^ 2) → Finset (ZMod (m ^ 2) × ZMod m × ZMod (m ^ 2))),
      (∀ i, (A i).card = m ∧ (B i).card = m ^ 2) ∧
      Green36.SimultaneousDoubleProduct A B

/-- The open remainder, strictly below the threshold of the construction. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ᶠ n in atTop,
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H),
      (n : ℝ) ^ (2 - ε) ≤ Nat.card H ∧ Nat.card H ≤ (n : ℝ) ^ (2 + ε) ∧
      (∀ i, (n : ℝ) ^ (2 - ε) ≤ (A i).card * (B i).card) ∧
      Green36.SimultaneousDoubleProduct A B

lemma squareIndexConstruction : H1 := by
  classical
  intro m hm
  have hm₀ : NeZero m := ⟨by omega⟩
  have hm₂₀ : NeZero (m ^ 2) := ⟨pow_ne_zero _ hm₀.out⟩
  let c (i : Fin (m ^ 2)) : ZMod (m ^ 2) := (i.val : ZMod (m ^ 2))
  have hc : Function.Injective c := by
    intro i j hij
    apply Fin.ext
    simpa only [c, ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt]
      using congrArg ZMod.val hij
  let A (i : Fin (m ^ 2)) : Finset (ZMod (m ^ 2) × ZMod m × ZMod (m ^ 2)) :=
    {c i} ×ˢ (Finset.univ ×ˢ {0})
  let B (i : Fin (m ^ 2)) : Finset (ZMod (m ^ 2) × ZMod m × ZMod (m ^ 2)) :=
    {c i} ×ˢ ({0} ×ˢ Finset.univ)
  have hcards (i : Fin (m ^ 2)) : (A i).card = m ∧ (B i).card = m ^ 2 := by
    simp [A, B, ZMod.card]
  let decEqGroup : DecidableEq (ZMod (m ^ 2) × ZMod m × ZMod (m ^ 2)) := Classical.decEq _
  have hsum (i j : Fin (m ^ 2)) : A i + B j =
      {c i + c j} ×ˢ ((Finset.univ : Finset (ZMod m)) ×ˢ
        (Finset.univ : Finset (ZMod (m ^ 2)))) := by
    ext x
    rw [Finset.mem_add]
    simp only [A, B, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
      true_and, and_true]
    constructor
    · rintro ⟨a, ⟨ha₁, _⟩, b, ⟨hb₁, _⟩, hab⟩
      simpa only [Prod.fst_add, ha₁, hb₁] using (congrArg Prod.fst hab).symm
    · intro hx
      exact ⟨(c i, x.2.1, 0), ⟨rfl, rfl⟩, (c j, 0, x.2.2), ⟨rfl, rfl⟩,
        Prod.ext hx.symm (Prod.ext (add_zero _) (zero_add _))⟩
  refine ⟨A, B, hcards, ?_⟩
  constructor
  · intro i
    rw [hsum, (hcards i).1, (hcards i).2]
    simp [ZMod.card]
  · intro i j k hik
    rw [hsum, hsum, Finset.disjoint_left]
    intro x hxi hxk
    have hi : x.1 = c i + c j := Finset.mem_singleton.mp (Finset.mem_product.mp hxi).1
    have hk : x.1 = c j + c k := Finset.mem_singleton.mp (Finset.mem_product.mp hxk).1
    rw [add_comm (c j) (c k)] at hk
    exact hik (hc (add_right_cancel (hi.symm.trans hk)))

-- For ε ≥ 1/2, n = m² gives n^(2-ε) ≤ m³ ≤ m⁵ ≤ n^(2+ε).
-- Here m³ is the product of the two sizes and m⁵ is the group order.
theorem main : H1 → H2 → type_of% @Green36.green_36.variants.cks05 := by
  intro h1 h2 ε hε
  by_cases hsmall : ε < 1 / 2
  · exact h2 ε hε hsmall
  have hhalf : (1 : ℝ) / 2 ≤ ε := le_of_not_gt hsmall
  apply frequently_atTop.mpr
  intro N
  let m := max 2 N
  have hm : 2 ≤ m := le_max_left _ _
  have hmpos : 0 < m := by omega
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hmN : N ≤ m ^ 2 := by
    have hNm : N ≤ m := le_max_right _ _
    calc
      N ≤ m := hNm
      _ ≤ m * m := Nat.le_mul_of_pos_right m hmpos
      _ = m ^ 2 := (pow_two m).symm
  have hm₀ : NeZero m := ⟨Nat.ne_of_gt hmpos⟩
  have hm₂₀ : NeZero (m ^ 2) := ⟨pow_ne_zero _ hm₀.out⟩
  let G := ZMod (m ^ 2) × ZMod m × ZMod (m ^ 2)
  obtain ⟨A, B, hcards, hproperty⟩ := h1 m hm
  have hsquare (t : ℝ) : ((m ^ 2 : ℕ) : ℝ) ^ t = (m : ℝ) ^ ((2 : ℝ) * t) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (Real.rpow_natCast_mul (Nat.cast_nonneg m) 2 t).symm
  have hlower : ((m ^ 2 : ℕ) : ℝ) ^ (2 - ε) ≤ (m : ℝ) ^ (3 : ℕ) := by
    rw [hsquare, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hmR (by norm_num; linarith)
  have hupper : (m : ℝ) ^ (5 : ℕ) ≤ ((m ^ 2 : ℕ) : ℝ) ^ (2 + ε) := by
    rw [hsquare, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hmR (by norm_num; linarith)
  have horder : (Nat.card G : ℝ) = (m : ℝ) ^ (5 : ℕ) := by
    simp only [G, Nat.card_prod, Nat.card_zmod, Nat.cast_mul, Nat.cast_pow]
    ring
  refine ⟨m ^ 2, hmN, G, inferInstance, inferInstance, A, B, ?_, ?_, ?_, hproperty⟩
  · rw [horder]
    exact hlower.trans (by gcongr; norm_num)
  · simpa only [horder] using hupper
  · intro i
    rw [(hcards i).1, (hcards i).2]
    calc
      _ ≤ (m : ℝ) ^ (3 : ℕ) := hlower
      _ = _ := by push_cast; ring

end OMA.R_Green36_green_36_variants_cks05_R2
