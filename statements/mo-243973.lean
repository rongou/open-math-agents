import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Field.ZMod

namespace OMA.S_mo_243973

/-- A subring `V` of a field `K` is a valuation subring if every element `x ∈ K`
    satisfies `x ∈ V` or `x⁻¹ ∈ V`. -/
def IsValSubring {K : Type*} [Field K] (V : Subring K) : Prop :=
  ∀ x : K, x ∈ V ∨ x⁻¹ ∈ V

/-- A ring homomorphism `π : V →+* k` onto a field `k` is a residue field map for `V`
    if it is surjective and its kernel consists precisely of the non-units of `V`. -/
def IsResidueMap {K k : Type*} [Field K] [Field k] (V : Subring K) (π : V →+* k) : Prop :=
  Function.Surjective π ∧ ∀ x : V, π x = 0 ↔ ¬ IsUnit x

/-- The pullback subring `π⁻¹(W) ⊆ V ⊆ K` of a subring `W` of the residue field `k`
    along a ring homomorphism `π : V →+* k`. -/
def pullbackSubring {K k : Type*} [Field K] [Field k]
    (V : Subring K) (π : V →+* k) (W : Subring k) : Subring K where
  carrier := {x : K | ∃ hx : x ∈ V, π ⟨x, hx⟩ ∈ W}
  mul_mem' := by
    rintro a b ⟨ha, hWa⟩ ⟨hb, hWb⟩
    refine ⟨V.mul_mem ha hb, ?_⟩
    have hmul : (⟨a * b, V.mul_mem ha hb⟩ : V) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [hmul, map_mul]
    exact W.mul_mem hWa hWb
  one_mem' := ⟨V.one_mem, by
    have h1 : (⟨1, V.one_mem⟩ : V) = 1 := rfl
    rw [h1, map_one]
    exact W.one_mem⟩
  add_mem' := by
    rintro a b ⟨ha, hWa⟩ ⟨hb, hWb⟩
    refine ⟨V.add_mem ha hb, ?_⟩
    have hadd : (⟨a + b, V.add_mem ha hb⟩ : V) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [hadd, map_add]
    exact W.add_mem hWa hWb
  zero_mem' := ⟨V.zero_mem, by
    have h0 : (⟨0, V.zero_mem⟩ : V) = 0 := rfl
    rw [h0, map_zero]
    exact W.zero_mem⟩
  neg_mem' := by
    rintro a ⟨ha, hWa⟩
    refine ⟨V.neg_mem ha, ?_⟩
    have hneg : (⟨-a, V.neg_mem ha⟩ : V) = -⟨a, ha⟩ := rfl
    rw [hneg, map_neg]
    exact W.neg_mem hWa

/-- Exact Krull dimension `1`: `Spec R = {⊥ < P₁}`. -/
def HasDim1 (R : Type*) [CommRing R] : Prop :=
  ∃ P₁ : Ideal R, P₁.IsPrime ∧ (⊥ : Ideal R) < P₁ ∧
    ∀ P : Ideal R, P.IsPrime → P = ⊥ ∨ P = P₁

/-- Exact Krull dimension `2`: `Spec R = {⊥ < P₁ < P₂}`. -/
def HasDim2 (R : Type*) [CommRing R] : Prop :=
  ∃ P₁ P₂ : Ideal R, P₁.IsPrime ∧ P₂.IsPrime ∧
    (⊥ : Ideal R) < P₁ ∧ P₁ < P₂ ∧
    ∀ P : Ideal R, P.IsPrime → P = ⊥ ∨ P = P₁ ∨ P = P₂

/-- Exact Krull dimension `3`: `Spec R = {⊥ < P₁ < P₂ < P₃}`. -/
def HasDim3 (R : Type*) [CommRing R] : Prop :=
  ∃ P₁ P₂ P₃ : Ideal R, P₁.IsPrime ∧ P₂.IsPrime ∧ P₃.IsPrime ∧
    (⊥ : Ideal R) < P₁ ∧ P₁ < P₂ ∧ P₂ < P₃ ∧
    ∀ P : Ideal R, P.IsPrime → P = ⊥ ∨ P = P₁ ∨ P = P₂ ∨ P = P₃

/-- The `X`-adic discrete valuation subring `F[X]_{(X)} ⊆ RatFunc F` of rational functions
    regular at `0` (representable as `p / q` with `q(0) ≠ 0`). -/
def valSubringAtZero (F : Type*) [Field F] : Subring (RatFunc F) where
  carrier := {f : RatFunc F | ∃ (p q : Polynomial F), q.coeff 0 ≠ 0 ∧
    f = algebraMap (Polynomial F) (RatFunc F) p / algebraMap (Polynomial F) (RatFunc F) q}
  mul_mem' := by
    rintro a b ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
    refine ⟨p₁ * p₂, q₁ * q₂, ?_, ?_⟩
    · rw [Polynomial.mul_coeff_zero]
      exact mul_ne_zero hq₁ hq₂
    · rw [map_mul, map_mul, div_mul_div_comm]
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
    refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, ?_, ?_⟩
    · rw [Polynomial.mul_coeff_zero]
      exact mul_ne_zero hq₁ hq₂
    · have hq₁0 : q₁ ≠ 0 := fun h => hq₁ (by simp [h])
      have hq₂0 : q₂ ≠ 0 := fun h => hq₂ (by simp [h])
      have ha₁ : algebraMap (Polynomial F) (RatFunc F) q₁ ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))).mpr hq₁0
      have ha₂ : algebraMap (Polynomial F) (RatFunc F) q₂ ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))).mpr hq₂0
      rw [div_add_div _ _ ha₁ ha₂, map_add, map_mul, map_mul, map_mul, mul_comm (algebraMap (Polynomial F) (RatFunc F) q₁)]
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro a ⟨p, q, hq, rfl⟩
    refine ⟨-p, q, hq, ?_⟩
    rw [map_neg, neg_div]

/-- The `p`-adic valuation subring `ℤ_{(p)} ⊆ ℚ` consisting of rationals whose reduced
    denominator is not divisible by `p`. -/
def padicSubring (p : Nat) [Fact p.Prime] : Subring ℚ where
  carrier := {q : ℚ | ¬ p ∣ q.den}
  mul_mem' := by
    intro a b ha hb hdiv
    have hle : (a * b).den ∣ a.den * b.den := Rat.mul_den_dvd a b
    have hprime : p.Prime := Fact.out
    rcases hprime.dvd_mul.mp (dvd_trans hdiv hle) with h | h
    · exact ha h
    · exact hb h
  one_mem' := by
    intro h
    have hprime : p.Prime := Fact.out
    exact hprime.not_dvd_one h
  add_mem' := by
    intro a b ha hb hdiv
    have hle : (a + b).den ∣ a.den * b.den := Rat.add_den_dvd a b
    have hprime : p.Prime := Fact.out
    rcases hprime.dvd_mul.mp (dvd_trans hdiv hle) with h | h
    · exact ha h
    · exact hb h
  zero_mem' := by
    intro h
    have hprime : p.Prime := Fact.out
    exact hprime.not_dvd_one h
  neg_mem' := by
    intro a ha
    exact ha

/-- Canonical constant embedding `ℚ ↪ ℚ(X)(Y) = RatFunc (RatFunc ℚ)`. -/
noncomputable def constEmbedQ : ℚ →+* RatFunc (RatFunc ℚ) :=
  (algebraMap (RatFunc ℚ) (RatFunc (RatFunc ℚ))).comp (algebraMap ℚ (RatFunc ℚ))

/-- MathOverflow 243973 (*Structure of valuations on `𝔽_q(X, Y)`?*):
    1. General pullback (composition) theorem for valuation rings:
       Given any valuation subring `V ⊆ K` with residue map `π : V →+* k` and any
       valuation subring `W ⊆ k`, the pullback `R = pullbackSubring V π W` is a valuation
       subring of `K`, and Krull dimension adds:
       - `HasDim1 V ∧ HasDim1 W → HasDim2 R`;
       - `HasDim1 V ∧ HasDim2 W → HasDim3 R`.
    2. Explicit `1`-dimensional and `2`-dimensional valuation rings on `𝔽_p(X, Y)`
       (and on `F(X, Y)` for any field `F`):
       - `valSubringAtZero F ⊆ RatFunc F` is a `1`-dimensional valuation subring with
         residue field `F`;
       - For every prime `p`, `𝔽_p(X, Y) = RatFunc (RatFunc (ZMod p))` admits both a
         `1`-dimensional valuation subring (with residue field `𝔽_p(X)`) and a
         `2`-dimensional valuation subring (obtained by pullback, with residue field `𝔽_p`).
    3. Explicit `3`-dimensional valuation rings on `ℚ(X, Y)` extending `ℤ_{(p)} ⊆ ℚ`:
       - For every prime `p`, `ℤ_{(p)}` is a `1`-dimensional valuation subring of `ℚ` with
         residue field `𝔽_p`;
       - There exists a `1`-dimensional `p`-adic Gaussian valuation subring `V_p ⊆ ℚ(X, Y)`
         extending `ℤ_{(p)}` with residue field `𝔽_p(X, Y)`;
       - Pulling back the `2`-dimensional valuation subring of `𝔽_p(X, Y)` yields a
         `3`-dimensional valuation subring `V_3 ⊆ ℚ(X, Y)` extending `ℤ_{(p)}`. -/
theorem main :
    -- Part 1: Pullback / composition of valuation rings and Krull dimension additivity
    ((∀ {K k : Type*} [Field K] [Field k] (V : Subring K) (π : V →+* k) (W : Subring k),
        IsValSubring V → IsResidueMap V π → IsValSubring W →
        IsValSubring (pullbackSubring V π W)) ∧
     (∀ {K k : Type*} [Field K] [Field k] (V : Subring K) (π : V →+* k) (W : Subring k),
        IsResidueMap V π → IsValSubring W →
        HasDim1 V → HasDim1 W → HasDim2 (pullbackSubring V π W)) ∧
     (∀ {K k : Type*} [Field K] [Field k] (V : Subring K) (π : V →+* k) (W : Subring k),
        IsResidueMap V π → IsValSubring W →
        HasDim1 V → HasDim2 W → HasDim3 (pullbackSubring V π W))) ∧
    -- Part 2: 1-D and 2-D valuation rings on F(X) and 𝔽_p(X, Y)
    ((∀ (F : Type*) [Field F],
        IsValSubring (valSubringAtZero F) ∧
        HasDim1 (valSubringAtZero F) ∧
        ∃ π : valSubringAtZero F →+* F, IsResidueMap (valSubringAtZero F) π) ∧
     (∀ (p : Nat) [Fact p.Prime],
        (∃ V₁ : Subring (RatFunc (RatFunc (ZMod p))),
          IsValSubring V₁ ∧ HasDim1 V₁ ∧
          ∃ π₁ : V₁ →+* RatFunc (ZMod p), IsResidueMap V₁ π₁) ∧
        (∃ V₂ : Subring (RatFunc (RatFunc (ZMod p))),
          IsValSubring V₂ ∧ HasDim2 V₂ ∧
          ∃ π₂ : V₂ →+* ZMod p, IsResidueMap V₂ π₂))) ∧
    -- Part 3: 3-D valuation ring on ℚ(X, Y) extending ℤ_{(p)} via residue field 𝔽_p(X, Y)
    (∀ (p : Nat) [Fact p.Prime],
      (IsValSubring (padicSubring p) ∧ HasDim1 (padicSubring p) ∧
        ∃ π₀ : padicSubring p →+* ZMod p, IsResidueMap (padicSubring p) π₀) ∧
      (∃ Vp : Subring (RatFunc (RatFunc ℚ)),
        IsValSubring Vp ∧ HasDim1 Vp ∧
        Vp.comap constEmbedQ = padicSubring p ∧
        ∃ πp : Vp →+* RatFunc (RatFunc (ZMod p)), IsResidueMap Vp πp) ∧
      (∃ V₃ : Subring (RatFunc (RatFunc ℚ)),
        IsValSubring V₃ ∧ HasDim3 V₃ ∧
        V₃.comap constEmbedQ = padicSubring p)) := by
  sorry

end OMA.S_mo_243973
