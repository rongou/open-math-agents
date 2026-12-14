import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# MO-368351: Chevalley restriction theorem: group vs Lie algebra version

MathOverflow 368351 asks how the group and Lie algebra forms of the Chevalley
restriction theorem, `k[G]^G ≃ k[T]^W` and `k[𝔤]^G ≃ k[𝔱]^W`, relate via the
filtrations by powers of the maximal ideals at the origin:
1. A strict filtered isomorphism `f : A →+* B` induces isomorphisms on all
   associated graded pieces `gr_n(f) : F^n A / F^{n+1} A → F^n B / F^{n+1} B`
   (deducing the Lie algebra version from the group version).
2. If `F^• A` is separated and `gr_n(f)` is injective for every `n`, then `f`
   is injective and strict (deducing injectivity of the group version from the
   Lie algebra version).
3. What adjective on the filtration guarantees surjectivity of `f` from
   surjectivity of `gr(f)`? Answer (Bourbaki, Commutative Algebra III.2.8):
   `A` is **complete** and `B` is **separated** with respect to the filtrations.
4. Completeness is strictly necessary: the concrete `(X)`-adic filtered
   inclusion `ℤ[X] →+* ℤ⟦X⟧` has separated filtrations and bijective
   `gr_n` for every `n`, yet is not surjective.
-/

namespace OMA.S_mo_368351

/-- A descending ideal filtration `A = F 0 ⊇ F 1 ⊇ F 2 ⊇ ⋯` on a commutative ring `A`. -/
structure DescFiltration (A : Type) [CommRing A] where
  F : ℕ → Ideal A
  top_zero : F 0 = ⊤
  antitone : ∀ n : ℕ, F (n + 1) ≤ F n

/-- Separatedness of a descending filtration: `⋂ n, F n = {0}`. -/
def DescFiltration.IsSeparated {A : Type} [CommRing A] (FA : DescFiltration A) : Prop :=
  ∀ a : A, (∀ n : ℕ, a ∈ FA.F n) → a = 0

/-- Completeness of a descending filtration: every Cauchy sequence
(`u (n + 1) - u n ∈ F n`) converges to an element `a ∈ A`. -/
def DescFiltration.IsComplete {A : Type} [CommRing A] (FA : DescFiltration A) : Prop :=
  ∀ u : ℕ → A, (∀ n : ℕ, u (n + 1) - u n ∈ FA.F n) →
    ∃ a : A, ∀ n : ℕ, a - u n ∈ FA.F n

/-- A ring homomorphism preserves the descending filtrations. -/
def IsFilteredHom {A B : Type} [CommRing A] [CommRing B]
    (FA : DescFiltration A) (FB : DescFiltration B) (f : A →+* B) : Prop :=
  ∀ (n : ℕ) (a : A), a ∈ FA.F n → f a ∈ FB.F n

/-- Strictness of a filtered homomorphism: `f(A) ∩ F^n B = f(F^n A)` for all `n`. -/
def IsStrictFiltered {A B : Type} [CommRing A] [CommRing B]
    (FA : DescFiltration A) (FB : DescFiltration B) (f : A →+* B) : Prop :=
  ∀ (n : ℕ) (a : A), f a ∈ FB.F n → ∃ a' ∈ FA.F n, f a' = f a

/-- Degree-`n` associated graded piece `F^n A / F^{n+1} A`. -/
abbrev grPiece {A : Type} [CommRing A] (FA : DescFiltration A) (n : ℕ) : Type :=
  (FA.F n).toAddSubgroup ⧸ ((FA.F (n + 1)).toAddSubgroup.comap (FA.F n).toAddSubgroup.subtype)

/-- Canonical induced map `gr_n(f) : F^n A / F^{n+1} A →+ F^n B / F^{n+1} B`. -/
def grMap {A B : Type} [CommRing A] [CommRing B]
    (FA : DescFiltration A) (FB : DescFiltration B) (f : A →+* B)
    (hf : IsFilteredHom FA FB f) (n : ℕ) : grPiece FA n →+ grPiece FB n :=
  QuotientAddGroup.lift
    ((FA.F (n + 1)).toAddSubgroup.comap (FA.F n).toAddSubgroup.subtype)
    ((QuotientAddGroup.mk'
        ((FB.F (n + 1)).toAddSubgroup.comap (FB.F n).toAddSubgroup.subtype)).comp
      { toFun := fun x => ⟨f x.1, hf n x.1 x.2⟩
        map_zero' := Subtype.ext f.map_zero
        map_add' := fun x y => Subtype.ext (f.map_add x.1 y.1) })
    (fun x hx => (QuotientAddGroup.eq_zero_iff _).mpr (hf (n + 1) x.1 hx))

/-- The `(X)`-adic filtration on `ℤ[X]`: `F^n = { p | ∀ k < n, p.coeff k = 0 }`. -/
def polyXAdicFiltration : DescFiltration (Polynomial ℤ) where
  F n :=
    { carrier := { p : Polynomial ℤ | ∀ k < n, p.coeff k = 0 }
      add_mem' := fun ha hb k hk =>
        (Polynomial.coeff_add _ _ k).trans ((congrArg₂ (· + ·) (ha k hk) (hb k hk)).trans (add_zero 0))
      zero_mem' := fun k _ => Polynomial.coeff_zero k
      smul_mem' := fun c p hp k hk =>
        (Polynomial.coeff_mul c p k).trans
          (Finset.sum_eq_zero fun x hx =>
            (congrArg (fun t => c.coeff x.1 * t)
              (hp x.2 (lt_of_le_of_lt ((Finset.mem_antidiagonal.mp hx).symm ▸ Nat.le_add_left x.2 x.1) hk))).trans
              (mul_zero _)) }
  top_zero := Ideal.ext fun _ => ⟨fun _ => trivial, fun _ _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
  antitone _ _ hp k hk := hp k (Nat.lt_succ_of_lt hk)

/-- The `(X)`-adic filtration on `ℤ⟦X⟧`: `F^n = { p | ∀ k < n, coeff k p = 0 }`. -/
def powerSeriesXAdicFiltration : DescFiltration (PowerSeries ℤ) where
  F n :=
    { carrier := { p : PowerSeries ℤ | ∀ k < n, PowerSeries.coeff k p = 0 }
      add_mem' := fun ha hb k hk =>
        (map_add (PowerSeries.coeff k) _ _).trans ((congrArg₂ (· + ·) (ha k hk) (hb k hk)).trans (add_zero 0))
      zero_mem' := fun k _ => map_zero (PowerSeries.coeff k)
      smul_mem' := fun c p hp k hk =>
        (PowerSeries.coeff_mul k c p).trans
          (Finset.sum_eq_zero fun x hx =>
            (congrArg (fun t => PowerSeries.coeff x.1 c * t)
              (hp x.2 (lt_of_le_of_lt ((Finset.mem_antidiagonal.mp hx).symm ▸ Nat.le_add_left x.2 x.1) hk))).trans
              (mul_zero _)) }
  top_zero := Ideal.ext fun _ => ⟨fun _ => trivial, fun _ _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
  antitone _ _ hp k hk := hp k (Nat.lt_succ_of_lt hk)

/-! ## Main Theorem Statement -/

/-- Part 1: A strict filtered bijection induces a bijection on every associated
graded piece `gr_n(f)`. -/
def part1_strict_iso_implies_gr_iso : Prop :=
  ∀ (A B : Type) [CommRing A] [CommRing B]
    (FA : DescFiltration A) (FB : DescFiltration B)
    (f : A →+* B) (hf : IsFilteredHom FA FB f),
    IsStrictFiltered FA FB f → Function.Bijective f →
    ∀ n : ℕ, Function.Bijective (grMap FA FB f hf n)

/-- Part 2: If `FA` is separated and `gr_n(f)` is injective for every `n`, then
`f` is injective and strict. -/
def part2_gr_inj_implies_inj_and_strict : Prop :=
  ∀ (A B : Type) [CommRing A] [CommRing B]
    (FA : DescFiltration A) (FB : DescFiltration B)
    (f : A →+* B) (hf : IsFilteredHom FA FB f),
    FA.IsSeparated → (∀ n : ℕ, Function.Injective (grMap FA FB f hf n)) →
    Function.Injective f ∧ IsStrictFiltered FA FB f

/-- Part 3 (Bourbaki III.2.8): If `FA` is complete, `FB` is separated, and
`gr_n(f)` is surjective for every `n`, then `f` is surjective. -/
def part3_complete_gr_surj_implies_surj : Prop :=
  ∀ (A B : Type) [CommRing A] [CommRing B]
    (FA : DescFiltration A) (FB : DescFiltration B)
    (f : A →+* B) (hf : IsFilteredHom FA FB f),
    FA.IsComplete → FB.IsSeparated →
    (∀ n : ℕ, Function.Surjective (grMap FA FB f hf n)) →
    Function.Surjective f

/-- Part 4: Completeness is strictly necessary: the `(X)`-adic filtered
inclusion `ℤ[X] →+* ℤ⟦X⟧` has separated filtrations and bijective `gr_n` for
every `n`, yet is not surjective. -/
def part4_polynomial_power_series_obstruction : Prop :=
  ∃ hf : IsFilteredHom polyXAdicFiltration powerSeriesXAdicFiltration
      (Polynomial.coeToPowerSeries.ringHom (R := ℤ)),
    polyXAdicFiltration.IsSeparated ∧
    powerSeriesXAdicFiltration.IsSeparated ∧
    (∀ n : ℕ, Function.Bijective
      (grMap polyXAdicFiltration powerSeriesXAdicFiltration
        (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) hf n)) ∧
    ¬ Function.Surjective (Polynomial.coeToPowerSeries.ringHom (R := ℤ))

theorem main :
    part1_strict_iso_implies_gr_iso ∧
    part2_gr_inj_implies_inj_and_strict ∧
    part3_complete_gr_surj_implies_surj ∧
    part4_polynomial_power_series_obstruction := by
  sorry

end OMA.S_mo_368351
