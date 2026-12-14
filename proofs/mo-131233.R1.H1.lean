import OMAReductions.R_mo_131233_R1
import Mathlib

/-!
# Proof of H1 for MathOverflow 131233 (Commutative Special Case)

Credit: @bigdegenenergy

We prove `OMA.R_mo_131233_R1.H1`: if `p` is a prime and
`g : (ZMod p)ˣ → Equiv.Perm ((ZMod p)ˣ)` is a family of pairwise commuting
permutations normalized by `g x 1 = x` whose pairwise differences in `ZMod p`
are permutations of `(ZMod p)ˣ`, then `g x y = x * y` for all `x, y : (ZMod p)ˣ`.

## Proof outline
1. Handle `p = 2` directly since `(ZMod 2)ˣ` is a singleton.
2. For an odd prime `p ≥ 3`, endow a wrapper type `HGroup p` over `(ZMod p)ˣ`
   with the abelian group operation `x ⋆ y = g x y`.
3. Since `ZMod p` has enough `(p - 1)`-th roots of unity, duality for finite
   abelian groups (`CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity` and
   `CommGroup.forall_monoidHom_apply_eq_one_iff`) gives character orthogonality
   for `G →* (ZMod p)ˣ`.
4. By character orthogonality and `∑ a : (ZMod p)ˣ, (a : ZMod p) = 0`, there is a
   nontrivial character `ψ` with `c₁ := ∑ h, ψ h * ι h ≠ 0`.
5. Define `P χ = ∑ h, C (χ h) * (1 + X) ^ (ι h).val` and
   `Q χ = ∑ h, C (χ h)⁻¹ * (1 + X) ^ (-ι h).val` in `(ZMod p)[X]`.
   Working modulo `X ^ p`, condition (A) yields `P ψ * Q ψ ≡ -X ^ (p - 1) (mod X ^ p)`.
6. Since `(P ψ).coeff 0 = 0` and `(P ψ).coeff 1 = c₁ ≠ 0`, strong induction shows
   `X ^ (p - 2) ∣ Q ψ`. Pulling back via `S = (1 + X) ^ (p - 1) - 1` gives
   `(Q ψ).comp S ≡ P (ψ⁻¹) (mod X ^ p)`, hence `X ^ (p - 2) ∣ P (ψ⁻¹)`.
7. Degree and evaluation at `-1` force `P (ψ⁻¹) = C A * (X ^ (p - 2) * (1 + X))`.
   Composing with `X - 1` and comparing coefficients with
   `(X - 1) ^ (p - 2) * X = - ∑ m, m * X ^ m` shows `(ψ⁻¹ h : ZMod p) = -A * ι h`.
   Evaluating at `h = 1` gives `-A = 1`, so `ψ⁻¹ h = ι h`, and hence `g x y = x * y`.
-/

namespace OMA_mo_131233_R1_H1

open Polynomial

/-- Wrapper around `(ZMod p)ˣ` to carry the alternative abelian group structure
induced by the commuting family `g`. -/
structure HGroup (p : ℕ) where
  val : (ZMod p)ˣ

lemma HGroup.ext {p : ℕ} {x y : HGroup p} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

def hGroupEquiv (p : ℕ) : HGroup p ≃ (ZMod p)ˣ where
  toFun := HGroup.val
  invFun := HGroup.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instDecidableEqHGroup (p : ℕ) : DecidableEq (HGroup p) :=
  (hGroupEquiv p).decidableEq

instance instFintypeHGroup (p : ℕ) [NeZero p] : Fintype (HGroup p) :=
  Fintype.ofEquiv (ZMod p)ˣ (hGroupEquiv p).symm

/-- The abelian group structure on `HGroup p` given by `x * y = ⟨g x.val y.val⟩`. -/
def mkCommGroup {p : ℕ}
    (g : (ZMod p)ˣ → Equiv.Perm ((ZMod p)ˣ))
    (hg_one : ∀ x : (ZMod p)ˣ, g x 1 = x)
    (hg_comm : ∀ x y : (ZMod p)ˣ, g x * g y = g y * g x) :
    CommGroup (HGroup p) where
  mul x y := ⟨g x.val y.val⟩
  one := ⟨1⟩
  inv x := ⟨(g x.val)⁻¹ 1⟩
  mul_comm x y := by
    apply HGroup.ext
    change g x.val y.val = g y.val x.val
    calc g x.val y.val
        = g x.val (g y.val 1) := by rw [hg_one]
      _ = (g x.val * g y.val) 1 := rfl
      _ = (g y.val * g x.val) 1 := by rw [hg_comm]
      _ = g y.val (g x.val 1) := rfl
      _ = g y.val x.val := by rw [hg_one]
  mul_one x := HGroup.ext (hg_one x.val)
  one_mul x := by
    apply HGroup.ext
    change g 1 x.val = x.val
    calc g 1 x.val
        = g 1 (g x.val 1) := by rw [hg_one]
      _ = (g 1 * g x.val) 1 := rfl
      _ = (g x.val * g 1) 1 := by rw [hg_comm]
      _ = g x.val (g 1 1) := rfl
      _ = x.val := by rw [hg_one, hg_one]
  mul_assoc x y z := by
    apply HGroup.ext
    change g (g x.val y.val) z.val = g x.val (g y.val z.val)
    have hcomm : ∀ u v w : (ZMod p)ˣ, g u (g v w) = g v (g u w) := fun u v w => by
      change (g u * g v) w = (g v * g u) w
      rw [hg_comm]
    calc g (g x.val y.val) z.val
        = g (g x.val y.val) (g z.val 1) := by rw [hg_one]
      _ = g z.val (g (g x.val y.val) 1) := hcomm _ _ _
      _ = g z.val (g x.val y.val) := by rw [hg_one]
      _ = g z.val (g x.val (g y.val 1)) := by rw [hg_one]
      _ = g x.val (g z.val (g y.val 1)) := hcomm _ _ _
      _ = g x.val (g y.val (g z.val 1)) := by rw [hcomm z.val y.val 1]
      _ = g x.val (g y.val z.val) := by rw [hg_one]
  inv_mul_cancel x := by
    apply HGroup.ext
    change g ((g x.val)⁻¹ 1) x.val = 1
    have hcomm : g ((g x.val)⁻¹ 1) x.val = g x.val ((g x.val)⁻¹ 1) := by
      calc g ((g x.val)⁻¹ 1) x.val
          = g ((g x.val)⁻¹ 1) (g x.val 1) := by rw [hg_one]
        _ = (g ((g x.val)⁻¹ 1) * g x.val) 1 := rfl
        _ = (g x.val * g ((g x.val)⁻¹ 1)) 1 := by rw [hg_comm]
        _ = g x.val (g ((g x.val)⁻¹ 1) 1) := rfl
        _ = g x.val ((g x.val)⁻¹ 1) := by rw [hg_one]
    rw [hcomm, Equiv.Perm.inv_def, (g x.val).apply_symm_apply]

lemma natCast_sub_one_eq_neg_one (p : ℕ) [Fact p.Prime] :
    ((p - 1 : ℕ) : ZMod p) = -1 := by
  have hp : p.Prime := Fact.out
  have hsub : ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = (p : ZMod p) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hp.pos]
  rw [Nat.cast_one, ZMod.natCast_self] at hsub
  exact eq_neg_of_add_eq_zero_left hsub

lemma hasEnoughRootsOfUnity_zmod (p : ℕ) [Fact p.Prime] :
    HasEnoughRootsOfUnity (ZMod p) (p - 1) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt hp.one_lt⟩
  apply HasEnoughRootsOfUnity.of_card_le
  have hmem : ∀ u : (ZMod p)ˣ, u ∈ rootsOfUnity (p - 1) (ZMod p) := fun u => by
    rw [mem_rootsOfUnity]
    exact ZMod.units_pow_card_sub_one_eq_one p u
  let e : (ZMod p)ˣ ↪ rootsOfUnity (p - 1) (ZMod p) :=
    ⟨fun u => ⟨u, hmem u⟩, fun _ _ h => Subtype.ext_iff.mp h⟩
  let : Fintype (rootsOfUnity (p - 1) (ZMod p)) := Fintype.ofFinite _
  have hle : Fintype.card (ZMod p)ˣ ≤ Fintype.card (rootsOfUnity (p - 1) (ZMod p)) :=
    Fintype.card_le_of_injective e e.injective
  rw [Nat.card_eq_fintype_card]
  rwa [ZMod.card_units] at hle

lemma sum_char_eq_zero {G : Type*} [CommGroup G] [Fintype G]
    (p : ℕ) [Fact p.Prime] (χ : G →* (ZMod p)ˣ) (hχ : χ ≠ 1) :
    ∑ g : G, ((χ g : (ZMod p)ˣ) : ZMod p) = 0 := by
  have hex : ∃ g₀ : G, χ g₀ ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hχ (MonoidHom.ext hall)
  rcases hex with ⟨g₀, hg₀⟩
  have hmul : ((χ g₀ : (ZMod p)ˣ) : ZMod p) * ∑ g : G, ((χ g : (ZMod p)ˣ) : ZMod p) =
      ∑ g : G, ((χ g : (ZMod p)ˣ) : ZMod p) := by
    rw [Finset.mul_sum]
    calc ∑ g : G, ((χ g₀ : (ZMod p)ˣ) : ZMod p) * ((χ g : (ZMod p)ˣ) : ZMod p)
        = ∑ g : G, ((χ (g₀ * g) : (ZMod p)ˣ) : ZMod p) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [map_mul, Units.val_mul]
      _ = ∑ g : G, ((χ g : (ZMod p)ˣ) : ZMod p) :=
            Fintype.sum_equiv (Equiv.mulLeft g₀) _ _ (fun _ => rfl)
  have hne : ((χ g₀ : (ZMod p)ˣ) : ZMod p) - 1 ≠ 0 := fun h =>
    hg₀ (Units.ext (sub_eq_zero.mp h))
  have hzero : (((χ g₀ : (ZMod p)ˣ) : ZMod p) - 1) *
      ∑ g : G, ((χ g : (ZMod p)ˣ) : ZMod p) = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left hne

lemma sum_eval_char_eq_zero {G : Type*} [CommGroup G] [Fintype G]
    (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity (ZMod p) (Monoid.exponent G)]
    [Fintype (G →* (ZMod p)ˣ)]
    (g : G) (hg : g ≠ 1) :
    ∑ χ : G →* (ZMod p)ˣ, ((χ g : (ZMod p)ˣ) : ZMod p) = 0 := by
  have hex : ∃ χ₀ : G →* (ZMod p)ˣ, χ₀ g ≠ 1 := by
    by_contra hall
    push Not at hall
    have hmem : g ∈ (⊥ : Subgroup G) :=
      (CommGroup.forall_monoidHom_apply_eq_one_iff (M := ZMod p) ⊥ g).mp
        (fun χ _ => hall χ)
    exact hg (Subgroup.mem_bot.mp hmem)
  rcases hex with ⟨χ₀, hχ₀⟩
  have hmul : ((χ₀ g : (ZMod p)ˣ) : ZMod p) *
      ∑ χ : G →* (ZMod p)ˣ, ((χ g : (ZMod p)ˣ) : ZMod p) =
      ∑ χ : G →* (ZMod p)ˣ, ((χ g : (ZMod p)ˣ) : ZMod p) := by
    rw [Finset.mul_sum]
    calc ∑ χ : G →* (ZMod p)ˣ,
            ((χ₀ g : (ZMod p)ˣ) : ZMod p) * ((χ g : (ZMod p)ˣ) : ZMod p)
        = ∑ χ : G →* (ZMod p)ˣ, (((χ₀ * χ) g : (ZMod p)ˣ) : ZMod p) := by
            refine Finset.sum_congr rfl fun χ _ => ?_
            rw [MonoidHom.mul_apply, Units.val_mul]
      _ = ∑ χ : G →* (ZMod p)ˣ, ((χ g : (ZMod p)ˣ) : ZMod p) :=
            Fintype.sum_equiv (Equiv.mulLeft χ₀) _ _ (fun _ => rfl)
  have hne : ((χ₀ g : (ZMod p)ˣ) : ZMod p) - 1 ≠ 0 := fun h =>
    hχ₀ (Units.ext (sub_eq_zero.mp h))
  have hzero : (((χ₀ g : (ZMod p)ˣ) : ZMod p) - 1) *
      ∑ χ : G →* (ZMod p)ˣ, ((χ g : (ZMod p)ˣ) : ZMod p) = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left hne

lemma sum_units_eq_zero_of_ne_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ a : (ZMod p)ˣ, (a : ZMod p) = 0 := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    exact hp2 (le_antisymm hle hp.two_le)
  have hneg : ∑ a : (ZMod p)ˣ, (a : ZMod p) = ∑ a : (ZMod p)ˣ, -(a : ZMod p) := by
    refine Fintype.sum_equiv (Equiv.mulLeft (-1 : (ZMod p)ˣ)) _ _ fun a => ?_
    simp
  have htwice : (2 : ZMod p) * ∑ a : (ZMod p)ˣ, (a : ZMod p) = 0 := by
    calc (2 : ZMod p) * ∑ a : (ZMod p)ˣ, (a : ZMod p)
        = (∑ a : (ZMod p)ˣ, (a : ZMod p)) + (∑ a : (ZMod p)ˣ, (a : ZMod p)) := by ring
      _ = (∑ a : (ZMod p)ˣ, (a : ZMod p)) + (∑ a : (ZMod p)ˣ, -(a : ZMod p)) := by
            conv_rhs => rw [← hneg]
      _ = ∑ a : (ZMod p)ˣ, ((a : ZMod p) + -(a : ZMod p)) := by rw [← Finset.sum_add_distrib]
      _ = 0 := by simp
  exact (mul_eq_zero.mp htwice).resolve_left h2

lemma coeff_one_add_X_pow_zero {R : Type*} [CommRing R] (m : ℕ) :
    ((1 + X : R[X]) ^ m).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_pow, eval_add, eval_one, eval_X, add_zero, one_pow]

lemma coeff_one_add_X_pow_one {R : Type*} [CommRing R] (m : ℕ) :
    ((1 + X : R[X]) ^ m).coeff 1 = (m : R) := by
  induction m with
  | zero => simp [coeff_one]
  | succ m ih =>
      rw [pow_succ, mul_add, mul_one, coeff_add, coeff_mul_X, ih,
        coeff_one_add_X_pow_zero, Nat.cast_succ]

lemma sum_one_add_X_pow_range (p : ℕ) [Fact p.Prime] :
    ∑ m ∈ Finset.range p, (1 + X : (ZMod p)[X]) ^ m = X ^ (p - 1) := by
  have hp : p.Prime := Fact.out
  have hmul : (∑ m ∈ Finset.range p, (1 + X : (ZMod p)[X]) ^ m) * X =
      X ^ (p - 1) * X := by
    have h1 : ((1 + X : (ZMod p)[X]) - 1) = X := by ring
    calc (∑ m ∈ Finset.range p, (1 + X : (ZMod p)[X]) ^ m) * X
        = (∑ m ∈ Finset.range p, (1 + X : (ZMod p)[X]) ^ m) * ((1 + X) - 1) := by rw [h1]
      _ = (1 + X : (ZMod p)[X]) ^ p - 1 := geom_sum_mul (1 + X) p
      _ = (1 ^ p + X ^ p) - 1 := by rw [add_pow_char]
      _ = X ^ p := by rw [one_pow]; ring
      _ = X ^ (p - 1) * X := by rw [← pow_succ, Nat.sub_add_cancel hp.pos]
  exact mul_right_cancel₀ X_ne_zero hmul

lemma sum_units_one_add_X_pow (p : ℕ) [Fact p.Prime] :
    ∑ a : (ZMod p)ˣ, (1 + X : (ZMod p)[X]) ^ (a : ZMod p).val = X ^ (p - 1) - 1 := by
  have hp : p.Prime := Fact.out
  have hbij : ∑ a : (ZMod p)ˣ, (1 + X : (ZMod p)[X]) ^ (a : ZMod p).val =
      ∑ m ∈ Finset.Ico 1 p, (1 + X : (ZMod p)[X]) ^ m := by
    refine Finset.sum_nbij (fun a : (ZMod p)ˣ => (a : ZMod p).val) ?_ ?_ ?_ ?_
    · intro a _
      rw [Finset.mem_Ico]
      refine ⟨Nat.pos_of_ne_zero ?_, ZMod.val_lt _⟩
      intro hz
      apply Units.ne_zero a
      rw [← ZMod.natCast_zmod_val (a : ZMod p), hz, Nat.cast_zero]
    · intro a₁ _ a₂ _ h
      dsimp only at h
      apply Units.ext
      rw [← ZMod.natCast_zmod_val (a₁ : ZMod p), ← ZMod.natCast_zmod_val (a₂ : ZMod p), h]
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_Ico] at hm
      have hne : (m : ZMod p) ≠ 0 := by
        intro hz
        have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp hz
        have hle : p ≤ m := Nat.le_of_dvd (by omega) hdvd
        omega
      refine ⟨Units.mk0 (m : ZMod p) hne, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt hm.2]
    · intro _ _; rfl
  rw [hbij]
  have hsplit : ∑ m ∈ Finset.range p, (1 + X : (ZMod p)[X]) ^ m =
      (1 + X) ^ 0 + ∑ m ∈ Finset.Ico 1 p, (1 + X) ^ m := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
  have hge := sum_one_add_X_pow_range p
  rw [hsplit, pow_zero] at hge
  exact eq_sub_of_add_eq' hge

lemma X_sub_one_pow_sub_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (X - 1 : (ZMod p)[X]) ^ (p - 2) =
      - ∑ k ∈ Finset.range (p - 1), C (((k + 1 : ℕ) : ZMod p)) * X ^ k := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hX1_ne : (X - 1 : (ZMod p)[X]) ≠ 0 := by
    intro h
    have := congr_arg (fun f : (ZMod p)[X] => f.coeff 1) h
    simp [coeff_one] at this
  have hsum_geom : (X - 1 : (ZMod p)[X]) ^ (p - 1) = ∑ j ∈ Finset.range p, X ^ j := by
    apply mul_right_cancel₀ hX1_ne
    calc (X - 1 : (ZMod p)[X]) ^ (p - 1) * (X - 1)
        = (X - 1 : (ZMod p)[X]) ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.pos]
      _ = X ^ p - 1 ^ p := sub_pow_char X 1
      _ = X ^ p - 1 := by rw [one_pow]
      _ = (∑ j ∈ Finset.range p, (X : (ZMod p)[X]) ^ j) * (X - 1) := (geom_sum_mul X p).symm
  let f : (ZMod p)[X] :=
    ∑ k ∈ Finset.range (p - 1), C (((k + 1 : ℕ) : ZMod p)) * X ^ k
  have hf_coeff : ∀ j : ℕ, f.coeff j = if j < p - 1 then ((j + 1 : ℕ) : ZMod p) else 0 := by
    intro j
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp
  have hprod : f * (X - 1) = - ∑ j ∈ Finset.range p, X ^ j := by
    ext j
    rw [mul_sub, mul_one, coeff_sub, coeff_neg]
    have hrhs : (∑ x ∈ Finset.range p, (X : (ZMod p)[X]) ^ x).coeff j =
        if j < p then (1 : ZMod p) else 0 := by
      rw [finsetSum_coeff]
      simp [coeff_X_pow]
    rw [hrhs]
    cases j with
    | zero =>
        rw [coeff_mul_X_zero, hf_coeff 0]
        have h01 : 0 < p - 1 := by omega
        have h02 : 0 < p := hp.pos
        simp [h01, h02]
    | succ n =>
        rw [coeff_mul_X, hf_coeff n, hf_coeff (n + 1)]
        by_cases h1 : n + 1 < p - 1
        · have h0 : n < p - 1 := by omega
          have h2 : n + 1 < p := by omega
          simp [h0, h1, h2]
        · by_cases h2 : n + 1 = p - 1
          · have h0 : n < p - 1 := by omega
            have h3 : n + 1 < p := by omega
            simp only [h0, ↓reduceIte, h1, h3, sub_zero]
            rw [h2]
            exact natCast_sub_one_eq_neg_one p
          · have h0 : ¬ (n < p - 1) := by omega
            have h3 : ¬ (n + 1 < p) := by omega
            simp [h0, h1, h3]
  apply mul_right_cancel₀ hX1_ne
  calc (X - 1 : (ZMod p)[X]) ^ (p - 2) * (X - 1)
      = (X - 1 : (ZMod p)[X]) ^ (p - 1) := by
          rw [← pow_succ]; congr 1; omega
    _ = ∑ j ∈ Finset.range p, X ^ j := hsum_geom
    _ = - (- ∑ j ∈ Finset.range p, X ^ j) := (neg_neg _).symm
    _ = - (f * (X - 1)) := by rw [hprod]
    _ = (- f) * (X - 1) := by rw [neg_mul]

/-- Auxiliary polynomial `P_χ(X) = ∑ h, χ(h) * (1 + X)^(ι h).val`. -/
noncomputable def polyP {p : ℕ} {G : Type*} [CommGroup G] [Fintype G]
    (ι : G ≃ (ZMod p)ˣ) (χ : G →* (ZMod p)ˣ) : (ZMod p)[X] :=
  ∑ h : G, C ((χ h : (ZMod p)ˣ) : ZMod p) * (1 + X) ^ ((ι h : ZMod p).val)

/-- Auxiliary polynomial `Q_χ(X) = ∑ h, χ(h)⁻¹ * (1 + X)^(-ι h).val`. -/
noncomputable def polyQ {p : ℕ} {G : Type*} [CommGroup G] [Fintype G]
    (ι : G ≃ (ZMod p)ˣ) (χ : G →* (ZMod p)ˣ) : (ZMod p)[X] :=
  ∑ h : G, C (((χ h)⁻¹ : (ZMod p)ˣ) : ZMod p) * (1 + X) ^ ((-(ι h : ZMod p)).val)

lemma exists_nontrivial_char_c1_ne_zero
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (ι : G ≃ (ZMod p)ˣ) (hι1 : ι 1 = 1)
    [HasEnoughRootsOfUnity (ZMod p) (Monoid.exponent G)]
    [Fintype (G →* (ZMod p)ˣ)] :
    ∃ ψ : G →* (ZMod p)ˣ, ψ ≠ 1 ∧
      ∑ h : G, ((ψ h : (ZMod p)ˣ) : ZMod p) * (ι h : ZMod p) ≠ 0 := by
  have hcardG : Fintype.card G = p - 1 := by
    rw [Fintype.card_congr ι, ZMod.card_units]
  have hcard_dual : Fintype.card (G →* (ZMod p)ˣ) = p - 1 := by
    rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity,
      Nat.card_eq_fintype_card, hcardG]
  by_contra hno
  push Not at hno
  have hall : ∀ ψ : G →* (ZMod p)ˣ,
      ∑ h : G, ((ψ h : (ZMod p)ˣ) : ZMod p) * (ι h : ZMod p) = 0 := by
    intro ψ
    by_cases hψ : ψ = 1
    · subst hψ
      simp only [MonoidHom.one_apply, Units.val_one, one_mul]
      calc ∑ h : G, (ι h : ZMod p)
          = ∑ a : (ZMod p)ˣ, (a : ZMod p) := Fintype.sum_equiv ι _ _ (fun _ => rfl)
        _ = 0 := sum_units_eq_zero_of_ne_two p hp2
    · exact hno ψ hψ
  have hsum0 : ∑ ψ : G →* (ZMod p)ˣ,
      ∑ h : G, ((ψ h : (ZMod p)ˣ) : ZMod p) * (ι h : ZMod p) = 0 := by
    simp [hall]
  rw [Finset.sum_comm] at hsum0
  have hsum1 : ∑ h : G,
      ∑ ψ : G →* (ZMod p)ˣ, ((ψ h : (ZMod p)ˣ) : ZMod p) * (ι h : ZMod p) = (-1 : ZMod p) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G))]
    have hrest : ∑ h ∈ Finset.univ.erase (1 : G),
        ∑ ψ : G →* (ZMod p)ˣ, ((ψ h : (ZMod p)ˣ) : ZMod p) * (ι h : ZMod p) = 0 := by
      refine Finset.sum_eq_zero fun h hh => ?_
      have hne : h ≠ 1 := (Finset.mem_erase.mp hh).1
      rw [← Finset.sum_mul, sum_eval_char_eq_zero p h hne, zero_mul]
    rw [hrest, add_zero]
    simp only [map_one, hι1, Units.val_one, mul_one, Finset.sum_const, Finset.card_univ,
      hcard_dual, nsmul_eq_mul]
    exact natCast_sub_one_eq_neg_one p
  rw [hsum1] at hsum0
  exact neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0) hsum0

lemma poly_PQ_mod_Xp
    {p : ℕ} [Fact p.Prime]
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (ι : G ≃ (ZMod p)ˣ)
    (hdiff : ∀ u : G, u ≠ 1 →
      ∃ d : Equiv.Perm ((ZMod p)ˣ), ∀ k : G,
        (d (ι k) : ZMod p) = (ι (u * k) : ZMod p) - (ι k : ZMod p))
    (ψ : G →* (ZMod p)ˣ) (hψ : ψ ≠ 1) :
    X ^ p ∣ polyP ι ψ * polyQ ι ψ - (- X ^ (p - 1)) := by
  have hcardG : Fintype.card G = p - 1 := by
    rw [Fintype.card_congr ι, ZMod.card_units]
  let I : Ideal (ZMod p)[X] := Ideal.span {(X : (ZMod p)[X]) ^ p}
  let π : (ZMod p)[X] →+* (ZMod p)[X] ⧸ I := Ideal.Quotient.mk I
  have hπ_eq_iff : ∀ f g : (ZMod p)[X], π f = π g ↔ X ^ p ∣ f - g := fun f g => by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  rw [← hπ_eq_iff]
  have hπ_one_add_pow_p : π ((1 + X : (ZMod p)[X]) ^ p) = 1 := by
    have hsub : (1 + X : (ZMod p)[X]) ^ p - 1 = X ^ p := by
      rw [add_pow_char, one_pow]; ring
    rw [← map_one π, hπ_eq_iff, hsub]
  have hπ_mod : ∀ m : ℕ, π ((1 + X : (ZMod p)[X]) ^ m) = π ((1 + X : (ZMod p)[X]) ^ (m % p)) := by
    intro m
    conv_lhs => rw [← Nat.div_add_mod m p]
    rw [pow_add, pow_mul, map_mul, map_pow, hπ_one_add_pow_p, one_pow, one_mul]
  let e : ZMod p → (ZMod p)[X] := fun a => (1 + X) ^ a.val
  have hπ_e_add : ∀ a b : ZMod p, π (e a) * π (e b) = π (e (a + b)) := fun a b => by
    rw [← map_mul]
    change π ((1 + X) ^ a.val * (1 + X) ^ b.val) = π ((1 + X) ^ (a + b).val)
    rw [← pow_add, hπ_mod, ZMod.val_add]
  have hmul_expand : π (polyP ι ψ * polyQ ι ψ) =
      ∑ u : G, π (C ((ψ u : (ZMod p)ˣ) : ZMod p)) *
        ∑ h₂ : G, π (e ((ι (u * h₂) : ZMod p) - (ι h₂ : ZMod p))) := by
    have hP : π (polyP ι ψ) =
        ∑ h₁ : G, π (C ((ψ h₁ : (ZMod p)ˣ) : ZMod p)) * π (e (ι h₁ : ZMod p)) := by
      unfold polyP
      rw [map_sum]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [map_mul]
    have hQ : π (polyQ ι ψ) =
        ∑ h₂ : G, π (C (((ψ h₂)⁻¹ : (ZMod p)ˣ) : ZMod p)) * π (e (-(ι h₂ : ZMod p))) := by
      unfold polyQ
      rw [map_sum]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      rw [map_mul]
    rw [map_mul, hP, hQ, Finset.sum_mul]
    have hstep1 : (∑ h₁ : G,
          π (C ((ψ h₁ : (ZMod p)ˣ) : ZMod p)) * π (e (ι h₁ : ZMod p)) *
          ∑ h₂ : G, π (C (((ψ h₂)⁻¹ : (ZMod p)ˣ) : ZMod p)) * π (e (-(ι h₂ : ZMod p)))) =
        ∑ h₁ : G, ∑ h₂ : G,
          π (C ((ψ h₁ : (ZMod p)ˣ) : ZMod p)) * π (e (ι h₁ : ZMod p)) *
          (π (C (((ψ h₂)⁻¹ : (ZMod p)ˣ) : ZMod p)) * π (e (-(ι h₂ : ZMod p)))) :=
      Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    rw [hstep1]
    calc ∑ h₁ : G, ∑ h₂ : G,
            π (C ((ψ h₁ : (ZMod p)ˣ) : ZMod p)) * π (e (ι h₁ : ZMod p)) *
            (π (C (((ψ h₂)⁻¹ : (ZMod p)ˣ) : ZMod p)) * π (e (-(ι h₂ : ZMod p))))
        = ∑ h₂ : G, ∑ h₁ : G,
            π (C ((ψ (h₁ * h₂⁻¹) : (ZMod p)ˣ) : ZMod p)) *
            π (e ((ι h₁ : ZMod p) - (ι h₂ : ZMod p))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun h₁ _ => ?_
          have hc : π (C ((ψ h₁ : (ZMod p)ˣ) : ZMod p)) *
              π (C (((ψ h₂)⁻¹ : (ZMod p)ˣ) : ZMod p)) =
              π (C ((ψ (h₁ * h₂⁻¹) : (ZMod p)ˣ) : ZMod p)) := by
            rw [← map_mul, ← map_mul, ← Units.val_mul, ← map_inv, ← map_mul]
          have he : π (e (ι h₁ : ZMod p)) * π (e (-(ι h₂ : ZMod p))) =
              π (e ((ι h₁ : ZMod p) - (ι h₂ : ZMod p))) := by
            rw [hπ_e_add, sub_eq_add_neg]
          rw [mul_mul_mul_comm, hc, he]
      _ = ∑ h₂ : G, ∑ u : G,
            π (C ((ψ u : (ZMod p)ˣ) : ZMod p)) *
            π (e ((ι (u * h₂) : ZMod p) - (ι h₂ : ZMod p))) := by
          refine Finset.sum_congr rfl fun h₂ _ => ?_
          refine (Fintype.sum_equiv (Equiv.mulRight h₂) _ _ fun u => ?_).symm
          simp
      _ = ∑ u : G, π (C ((ψ u : (ZMod p)ˣ) : ZMod p)) *
            ∑ h₂ : G, π (e ((ι (u * h₂) : ZMod p) - (ι h₂ : ZMod p))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
  rw [hmul_expand, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G))]
  have hu1 : π (C ((ψ 1 : (ZMod p)ˣ) : ZMod p)) *
      ∑ h₂ : G, π (e ((ι (1 * h₂) : ZMod p) - (ι h₂ : ZMod p))) = π (-1) := by
    have he0 : e 0 = 1 := by simp [e]
    simp only [map_one, Units.val_one, one_mul, sub_self, he0, Finset.sum_const,
      Finset.card_univ, hcardG, nsmul_eq_mul, mul_one]
    have hcast : ((p - 1 : ℕ) : (ZMod p)[X] ⧸ I) = π (C ((p - 1 : ℕ) : ZMod p)) := by
      rw [map_natCast, map_natCast]
    rw [hcast, natCast_sub_one_eq_neg_one p, map_neg, map_one]
  have hu_ne : ∀ u ∈ Finset.univ.erase (1 : G),
      ∑ h₂ : G, π (e ((ι (u * h₂) : ZMod p) - (ι h₂ : ZMod p))) = π (X ^ (p - 1) - 1) := by
    intro u hu
    rcases hdiff u (Finset.mem_erase.mp hu).1 with ⟨d, hd⟩
    calc ∑ h₂ : G, π (e ((ι (u * h₂) : ZMod p) - (ι h₂ : ZMod p)))
        = ∑ h₂ : G, π (e (d (ι h₂) : ZMod p)) := by
            refine Finset.sum_congr rfl fun h₂ _ => by rw [← hd h₂]
      _ = ∑ a : (ZMod p)ˣ, π (e (d a : ZMod p)) := Fintype.sum_equiv ι _ _ (fun _ => rfl)
      _ = ∑ a : (ZMod p)ˣ, π (e (a : ZMod p)) := Fintype.sum_equiv d _ _ (fun _ => rfl)
      _ = π (∑ a : (ZMod p)ˣ, e (a : ZMod p)) := (map_sum π _ _).symm
      _ = π (X ^ (p - 1) - 1) := by rw [sum_units_one_add_X_pow p]
  rw [hu1, Finset.sum_congr rfl (fun u hu => by rw [hu_ne u hu]), ← Finset.sum_mul]
  have hsum_psi_erase : ∑ u ∈ Finset.univ.erase (1 : G),
      π (C ((ψ u : (ZMod p)ˣ) : ZMod p)) = π (-1) := by
    rw [← map_sum, ← map_sum]
    have h0 := sum_char_eq_zero p ψ hψ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G)), map_one, Units.val_one] at h0
    rw [eq_neg_of_add_eq_zero_right h0, map_neg, map_one]
  rw [hsum_psi_erase, ← map_mul, ← map_add]
  congr 1
  ring

lemma dvd_polyP_inv_of_c1_ne_zero
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (ι : G ≃ (ZMod p)ˣ)
    (hdiff : ∀ u : G, u ≠ 1 →
      ∃ d : Equiv.Perm ((ZMod p)ˣ), ∀ k : G,
        (d (ι k) : ZMod p) = (ι (u * k) : ZMod p) - (ι k : ZMod p))
    (ψ : G →* (ZMod p)ˣ) (hψ : ψ ≠ 1)
    (hc1 : ∑ h : G, ((ψ h : (ZMod p)ˣ) : ZMod p) * (ι h : ZMod p) ≠ 0) :
    X ^ (p - 2) ∣ polyP ι ψ⁻¹ := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hP0 : (polyP ι ψ).coeff 0 = 0 := by
    simp only [polyP, finsetSum_coeff, coeff_C_mul, coeff_one_add_X_pow_zero, mul_one]
    exact sum_char_eq_zero p ψ hψ
  have hP1 : (polyP ι ψ).coeff 1 ≠ 0 := by
    have hcoeff1 : (polyP ι ψ).coeff 1 =
        ∑ h : G, ((ψ h : (ZMod p)ˣ) : ZMod p) * (ι h : ZMod p) := by
      simp only [polyP, finsetSum_coeff, coeff_C_mul, coeff_one_add_X_pow_one,
        ZMod.natCast_zmod_val]
    rw [hcoeff1]
    exact hc1
  have hPQ_dvd := poly_PQ_mod_Xp ι hdiff ψ hψ
  have hPQ_coeff : ∀ k < p - 1, (polyP ι ψ * polyQ ι ψ).coeff k = 0 := by
    intro k hk
    have hzero := (Polynomial.X_pow_dvd_iff.mp hPQ_dvd) k (by omega)
    rw [coeff_sub, coeff_neg, coeff_X_pow, if_neg (by omega), neg_zero, sub_zero] at hzero
    exact hzero
  have hQ_coeff : ∀ j < p - 2, (polyQ ι ψ).coeff j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have hzero := hPQ_coeff (j + 1) (by omega)
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun r s => (polyP ι ψ).coeff r * (polyQ ι ψ).coeff s) (j + 1)] at hzero
      rw [Finset.sum_eq_single 1] at hzero
      · simp only [Nat.add_sub_cancel] at hzero
        exact (mul_eq_zero.mp hzero).resolve_left hP1
      · intro k hk hk1
        rw [Finset.mem_range] at hk
        by_cases hk0 : k = 0
        · rw [hk0, hP0, zero_mul]
        · have hs_lt : j + 1 - k < j := by omega
          rw [ih (j + 1 - k) hs_lt (by omega), mul_zero]
      · intro habs
        exact (habs (Finset.mem_range.mpr (by omega))).elim
  have hQ_dvd : X ^ (p - 2) ∣ polyQ ι ψ := Polynomial.X_pow_dvd_iff.mpr hQ_coeff
  -- Pull back via S = (1 + X) ^ (p - 1) - 1
  let S : (ZMod p)[X] := (1 + X) ^ (p - 1) - 1
  have hX_dvd_S : X ∣ S := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    simp [S]
  have hQS_dvd : X ^ (p - 2) ∣ (polyQ ι ψ).comp S := by
    rcases hQ_dvd with ⟨R, hR⟩
    rw [hR, mul_comp, pow_comp, X_comp]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hX_dvd_S (p - 2)) _
  let I : Ideal (ZMod p)[X] := Ideal.span {(X : (ZMod p)[X]) ^ p}
  let π : (ZMod p)[X] →+* (ZMod p)[X] ⧸ I := Ideal.Quotient.mk I
  have hπ_eq_iff : ∀ f g : (ZMod p)[X], π f = π g ↔ X ^ p ∣ f - g := fun f g => by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hπ_one_add_pow_p : π ((1 + X : (ZMod p)[X]) ^ p) = 1 := by
    have hsub : (1 + X : (ZMod p)[X]) ^ p - 1 = X ^ p := by
      rw [add_pow_char, one_pow]; ring
    rw [← map_one π, hπ_eq_iff, hsub]
  have hπ_mod : ∀ m : ℕ, π ((1 + X : (ZMod p)[X]) ^ m) = π ((1 + X : (ZMod p)[X]) ^ (m % p)) := by
    intro m
    conv_lhs => rw [← Nat.div_add_mod m p]
    rw [pow_add, pow_mul, map_mul, map_pow, hπ_one_add_pow_p, one_pow, one_mul]
  have hQS_eq : π ((polyQ ι ψ).comp S) = π (polyP ι ψ⁻¹) := by
    have hcomp_Q : (polyQ ι ψ).comp S =
        ∑ h : G, C (((ψ h)⁻¹ : (ZMod p)ˣ) : ZMod p) *
          (1 + X) ^ ((p - 1) * (-(ι h : ZMod p)).val) := by
      simp only [polyQ, sum_comp, mul_comp, C_comp, pow_comp, add_comp, one_comp, X_comp]
      refine Finset.sum_congr rfl fun h _ => ?_
      have h1S : (1 : (ZMod p)[X]) + S = (1 + X) ^ (p - 1) := by simp [S]
      rw [h1S, ← pow_mul]
    rw [hcomp_Q, map_sum]
    simp only [polyP, map_sum, map_mul, MonoidHom.inv_apply]
    refine Finset.sum_congr rfl fun h _ => ?_
    congr 1
    rw [hπ_mod]
    have hmod : ((p - 1) * (-(ι h : ZMod p)).val) % p = (ι h : ZMod p).val := by
      have hcast : (((p - 1) * (-(ι h : ZMod p)).val : ℕ) : ZMod p) = (ι h : ZMod p) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, natCast_sub_one_eq_neg_one p, neg_one_mul, neg_neg]
      have := congr_arg ZMod.val hcast
      rwa [ZMod.val_natCast] at this
    rw [hmod]
  have hdiff_dvd : X ^ p ∣ (polyQ ι ψ).comp S - polyP ι ψ⁻¹ := (hπ_eq_iff _ _).mp hQS_eq
  have hdiff2 : X ^ (p - 2) ∣ (polyQ ι ψ).comp S - polyP ι ψ⁻¹ :=
    dvd_trans (pow_dvd_pow X (by omega : p - 2 ≤ p)) hdiff_dvd
  simpa using dvd_sub hQS_dvd hdiff2

lemma char_eq_of_dvd_polyP
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {G : Type*} [CommGroup G] [Fintype G]
    (ι : G ≃ (ZMod p)ˣ) (hι1 : ι 1 = 1)
    (χ₀ : G →* (ZMod p)ˣ) (hdvd : X ^ (p - 2) ∣ polyP ι χ₀) :
    ∀ h : G, χ₀ h = ι h := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hP0_deg : (polyP ι χ₀).natDegree ≤ p - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun h _ => ?_
    refine le_trans (natDegree_C_mul_le _ _) ?_
    have hlt : (ι h : ZMod p).val < p := ZMod.val_lt _
    have hdeg1 : ((1 + X : (ZMod p)[X]) ^ (ι h : ZMod p).val).natDegree ≤
        (ι h : ZMod p).val := by
      refine le_trans natDegree_pow_le ?_
      have h1X : (1 + X : (ZMod p)[X]).natDegree ≤ 1 := by
        rw [add_comm]
        exact le_trans (natDegree_add_le _ _) (by simp)
      calc (ι h : ZMod p).val * (1 + X : (ZMod p)[X]).natDegree
          ≤ (ι h : ZMod p).val * 1 := Nat.mul_le_mul_left _ h1X
        _ = (ι h : ZMod p).val := mul_one _
    omega
  let A : ZMod p := (polyP ι χ₀).coeff (p - 2)
  let B : ZMod p := (polyP ι χ₀).coeff (p - 1)
  have hP0_form : polyP ι χ₀ = C A * X ^ (p - 2) + C B * X ^ (p - 1) := by
    ext k
    rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
    by_cases hk1 : k < p - 2
    · have h0 := (Polynomial.X_pow_dvd_iff.mp hdvd) k hk1
      rw [h0, if_neg (by omega), if_neg (by omega)]
      ring
    · by_cases hk2 : k = p - 2
      · subst hk2; rw [if_pos rfl, if_neg (by omega)]; simp [A]
      · by_cases hk3 : k = p - 1
        · subst hk3; rw [if_neg (by omega), if_pos rfl]; simp [B]
        · have hgt : (polyP ι χ₀).natDegree < k := by omega
          rw [coeff_eq_zero_of_natDegree_lt hgt, if_neg (by omega), if_neg (by omega)]
          ring
  have heval_neg1 : (polyP ι χ₀).eval (-1) = 0 := by
    simp only [polyP, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X]
    refine Finset.sum_eq_zero fun h _ => ?_
    have hpos : (ι h : ZMod p).val ≠ 0 := by
      intro hz
      apply Units.ne_zero (ι h)
      rw [← ZMod.natCast_zmod_val (ι h : ZMod p), hz, Nat.cast_zero]
    rw [add_neg_cancel, zero_pow hpos, mul_zero]
  have hAB : B = A := by
    have hev := heval_neg1
    rw [hP0_form, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_mul, eval_C, eval_pow,
      eval_X] at hev
    have hodd2 : Odd (p - 2) := by rcases hp_odd with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    have heven1 : Even (p - 1) := by rcases hp_odd with ⟨k, hk⟩; exact ⟨k, by omega⟩
    rw [hodd2.neg_one_pow, heven1.neg_one_pow] at hev
    linear_combination hev
  have hP0_fac : polyP ι χ₀ = C A * (X ^ (p - 2) * (1 + X)) := by
    rw [hP0_form, hAB]
    have hpow : (X : (ZMod p)[X]) ^ (p - 1) = X ^ (p - 2) * X := by
      rw [← pow_succ]; congr 1; omega
    rw [hpow]
    ring
  have hcomp_eq : ∑ h : G, C ((χ₀ h : (ZMod p)ˣ) : ZMod p) * X ^ (ι h : ZMod p).val =
      C A * ((X - 1) ^ (p - 2) * X) := by
    have h := congr_arg (fun f : (ZMod p)[X] => f.comp (X - 1)) hP0_fac
    simp only [polyP, sum_comp, mul_comp, C_comp, pow_comp, add_comp, one_comp, X_comp] at h
    have h1X : (1 : (ZMod p)[X]) + (X - 1) = X := by ring
    simpa only [h1X] using h
  have hchi_eq_mul : ∀ h : G, ((χ₀ h : (ZMod p)ˣ) : ZMod p) = (-A) * (ι h : ZMod p) := by
    intro h
    have hval_lt : (ι h : ZMod p).val < p := ZMod.val_lt _
    have hval_pos : 1 ≤ (ι h : ZMod p).val := by
      refine Nat.pos_of_ne_zero fun hz => Units.ne_zero (ι h) ?_
      rw [← ZMod.natCast_zmod_val (ι h : ZMod p), hz, Nat.cast_zero]
    have hcoeff := congr_arg (fun f : (ZMod p)[X] => f.coeff (ι h : ZMod p).val) hcomp_eq
    have hlhs : (∑ h' : G,
        C ((χ₀ h' : (ZMod p)ˣ) : ZMod p) * (X : (ZMod p)[X]) ^ (ι h' : ZMod p).val).coeff
        (ι h : ZMod p).val = ((χ₀ h : (ZMod p)ˣ) : ZMod p) := by
      rw [finsetSum_coeff, Finset.sum_eq_single h]
      · simp [coeff_C_mul, coeff_X_pow]
      · intro h' _ hh'
        rw [coeff_C_mul, coeff_X_pow, if_neg]
        · rw [mul_zero]
        · intro heq
          apply hh'
          apply ι.injective
          apply Units.ext
          rw [← ZMod.natCast_zmod_val (ι h' : ZMod p), ← ZMod.natCast_zmod_val (ι h : ZMod p),
            heq]
      · intro habs; exact (habs (Finset.mem_univ h)).elim
    have hrhs : (C A * ((X - 1 : (ZMod p)[X]) ^ (p - 2) * X)).coeff (ι h : ZMod p).val =
        (-A) * (ι h : ZMod p) := by
      rw [coeff_C_mul]
      have hsucc : (ι h : ZMod p).val = ((ι h : ZMod p).val - 1) + 1 := by omega
      conv_lhs => rw [hsucc]
      rw [coeff_mul_X, X_sub_one_pow_sub_two p hp2, coeff_neg, finsetSum_coeff]
      have hlt_sub : (ι h : ZMod p).val - 1 < p - 1 := by omega
      have hsum_val : (∑ k ∈ Finset.range (p - 1),
          (C (((k + 1 : ℕ) : ZMod p)) * (X : (ZMod p)[X]) ^ k).coeff
            ((ι h : ZMod p).val - 1)) = (ι h : ZMod p) := by
        rw [Finset.sum_eq_single ((ι h : ZMod p).val - 1)]
        · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one, ← hsucc, ZMod.natCast_zmod_val]
        · intro k _ hk
          rw [coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hk), mul_zero]
        · intro habs
          exact (habs (Finset.mem_range.mpr hlt_sub)).elim
      rw [hsum_val]
      ring
    rw [hlhs, hrhs] at hcoeff
    exact hcoeff
  have hnegA : -A = 1 := by
    have h1 := hchi_eq_mul 1
    rw [map_one, hι1, Units.val_one, mul_one] at h1
    exact h1.symm
  intro h
  apply Units.ext
  rw [hchi_eq_mul h, hnegA, one_mul]

/-- Abstract group characterization: for an odd prime `p`, if an abelian group `G`
is equipped with a bijection `ι : G ≃ (ZMod p)ˣ` sending `1` to `1` such that
`k ↦ ι (u * k) - ι k` is a permutation of `(ZMod p)ˣ` for every `u ≠ 1`, then `ι`
is a group homomorphism. -/
lemma exists_hom_eq_equiv
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (ι : G ≃ (ZMod p)ˣ) (hι1 : ι 1 = 1)
    (hdiff : ∀ u : G, u ≠ 1 →
      ∃ d : Equiv.Perm ((ZMod p)ˣ), ∀ k : G,
        (d (ι k) : ZMod p) = (ι (u * k) : ZMod p) - (ι k : ZMod p)) :
    ∃ χ₀ : G →* (ZMod p)ˣ, ∀ h : G, χ₀ h = ι h := by
  have hp : p.Prime := Fact.out
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt hp.one_lt⟩
  have : HasEnoughRootsOfUnity (ZMod p) (p - 1) := hasEnoughRootsOfUnity_zmod p
  have hexp_dvd : Monoid.exponent G ∣ p - 1 := by
    have hcard : Fintype.card G = p - 1 := by rw [Fintype.card_congr ι, ZMod.card_units]
    rw [← hcard]
    exact Group.exponent_dvd_card
  have : HasEnoughRootsOfUnity (ZMod p) (Monoid.exponent G) :=
    HasEnoughRootsOfUnity.of_dvd (ZMod p) hexp_dvd
  have : Finite (G →* (ZMod p)ˣ) := inferInstance
  let : Fintype (G →* (ZMod p)ˣ) := Fintype.ofFinite _
  rcases exists_nontrivial_char_c1_ne_zero hp2 ι hι1 with ⟨ψ, hψ, hc1⟩
  have hdvd : X ^ (p - 2) ∣ polyP ι ψ⁻¹ := dvd_polyP_inv_of_c1_ne_zero hp2 ι hdiff ψ hψ hc1
  exact ⟨ψ⁻¹, char_eq_of_dvd_polyP hp2 ι hι1 ψ⁻¹ hdvd⟩

/-- Main proof of the commutative special case `H1`. -/
lemma prove_H1 : OMA.R_mo_131233_R1.H1 := by
  intro p hp g hg_one hg_comm hg_condA
  by_cases hp2 : p = 2
  · subst hp2
    intro x y
    have hsub : ∀ u : (ZMod 2)ˣ, u = 1 := fun u => by
      apply Units.ext
      have hne : (u : ZMod 2) ≠ 0 := Units.ne_zero u
      have hlt : (u : ZMod 2).val < 2 := ZMod.val_lt _
      have hpos : (u : ZMod 2).val ≠ 0 := by
        intro hz
        apply hne
        rw [← ZMod.natCast_zmod_val (u : ZMod 2), hz, Nat.cast_zero]
      have hval : (u : ZMod 2).val = 1 := by omega
      rw [← ZMod.natCast_zmod_val (u : ZMod 2), hval, Nat.cast_one, Units.val_one]
    rw [hsub (g x y), hsub (x * y)]
  · let : CommGroup (HGroup p) := mkCommGroup g hg_one hg_comm
    have hι1 : hGroupEquiv p 1 = 1 := rfl
    have hdiff : ∀ u : HGroup p, u ≠ 1 →
        ∃ d : Equiv.Perm ((ZMod p)ˣ), ∀ k : HGroup p,
          (d (hGroupEquiv p k) : ZMod p) =
            (hGroupEquiv p (u * k) : ZMod p) - (hGroupEquiv p k : ZMod p) := by
      intro u hu
      have hune : u.val ≠ 1 := fun h => hu (HGroup.ext h)
      rcases hg_condA u.val 1 hune with ⟨d, hd⟩
      refine ⟨d, fun k => ?_⟩
      have hg1 : g 1 k.val = k.val := congr_arg HGroup.val (one_mul k)
      change (d k.val : ZMod p) = (g u.val k.val : ZMod p) - (k.val : ZMod p)
      rw [hd k.val, hg1]
    rcases exists_hom_eq_equiv hp2 (hGroupEquiv p) hι1 hdiff with ⟨χ₀, hχ₀⟩
    intro x y
    calc g x y
        = hGroupEquiv p ({ val := x } * { val := y }) := rfl
      _ = χ₀ ({ val := x } * { val := y }) := (hχ₀ _).symm
      _ = χ₀ { val := x } * χ₀ { val := y } := map_mul χ₀ _ _
      _ = x * y := by rw [hχ₀, hχ₀]; rfl

end OMA_mo_131233_R1_H1

theorem OMA.solution : OMA.R_mo_131233_R1.H1 :=
  OMA_mo_131233_R1_H1.prove_H1
