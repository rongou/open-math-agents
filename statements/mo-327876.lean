import Mathlib

/-!
# The spectrum of integer-valued polynomials over an arbitrary domain
https://mathoverflow.net/questions/327876

Use finite lists of fixed-divisor tests over D. For each successful test
d | f(a) for all a in D, adjoin f/d. Each finite stage is an affine
D-algebra inside K[X]. The answer identifies the entire Zariski space
with the compatible families of primes of these finite stages, carrying
the subspace topology from their product. No localization hypothesis
on the formation of integer-valued polynomials is required.
-/
noncomputable section
namespace OMA.S_mo_327876
open Polynomial PrimeSpectrum
variable (D K : Type*) [CommRing D] [IsDomain D] [Field K] [Algebra D K]

/-- Polynomials taking D into D, with the induced ring operations. -/
def iv : Subalgebra D K[X] where
  carrier := {p | ∀ a : D, ∃ b : D, p.eval (algebraMap D K a) = algebraMap D K b}
  add_mem' := by
    intro p q hp hq a
    obtain ⟨b,hb⟩ := hp a
    obtain ⟨c,hc⟩ := hq a
    exact ⟨b+c, by rw [eval_add, hb, hc, map_add]⟩
  mul_mem' := by
    intro p q hp hq a
    obtain ⟨b,hb⟩ := hp a
    obtain ⟨c,hc⟩ := hq a
    exact ⟨b*c, by rw [eval_mul, hb, hc, map_mul]⟩
  algebraMap_mem' := by
    intro b a
    exact ⟨b, eval_C⟩

structure Test where
  f : D[X]
  d : D
  nz : d ≠ 0
  divides : ∀ a : D, d ∣ f.eval a

variable [IsFractionRing D K]
def gen (t : Test D) : iv D K :=
  ⟨C (algebraMap D K t.d)⁻¹ * t.f.map (algebraMap D K), by
    intro a
    obtain ⟨b,hb⟩ := t.divides a
    refine ⟨b, ?_⟩
    rw [eval_mul, eval_C, eval_map_apply, hb, map_mul,
      inv_mul_cancel_left₀ ((map_ne_zero_iff _ (IsFractionRing.injective D K)).mpr t.nz)]⟩

def stage (s : Finset (Test D)) : Subalgebra D (iv D K) :=
  Algebra.adjoin D (gen D K '' (s : Set (Test D)))

abbrev Families {R A I : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (B : Finset I → Subalgebra R A) (mono : Monotone B) :=
  {P : (s : Finset I) → PrimeSpectrum (B s) //
    ∀ s t (h : s ⊆ t), comap (Subalgebra.inclusion (mono h)).toRingHom (P t) = P s}

theorem main :
    ∃ e : PrimeSpectrum (iv D K) ≃ₜ Families (stage D K)
      (fun _ _ h => Algebra.adjoin_mono (Set.image_mono h)),
      ∀ P s, (e P).val s = comap (stage D K s).val.toRingHom P := by sorry

end OMA.S_mo_327876
