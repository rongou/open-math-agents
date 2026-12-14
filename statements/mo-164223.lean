import Mathlib

namespace OMA.S_mo_164223

open CongruenceSubgroup MeasureTheory UpperHalfPlane
open scoped MatrixGroups ModularForm

/-- A cusp form of weight `k` on `Gamma0 N` with nebentypus `χ`. -/
abbrev CuspFormWithCharacter (k : ℤ) (N : ℕ) (χ : DirichletCharacter ℂ N) :=
  {f : CuspForm (↑(Gamma1 N) : Subgroup (GL (Fin 2) ℝ)) k //
    ∀ γ : Gamma0 N,
      ((f : ℍ → ℂ) ∣[k] (γ : SL(2, ℤ))) = χ (Gamma0Map N γ) • (f : ℍ → ℂ)}

/-- The level-raising map `V_d`, viewed as a function on the upper half-plane. -/
def degeneracy (d : ℕ+) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  f ⟨(d : ℕ) * (z : ℂ), by
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr d.pos : 0 < ((d : ℕ) : ℝ)) z.im_pos⟩

/-- An integration domain for `Γ₀(N) ∖ ℍ`, up to sets of hyperbolic measure zero. -/
noncomputable def peterssonDomain (N : ℕ) : Set ℍ :=
  ⋃ q : SL(2, ℤ) ⧸ Gamma0 N, (fun z : ℍ => q.out⁻¹ • z) '' ModularGroup.fdo

/-- Petersson pairing with the first argument linear and with index normalization. -/
noncomputable def peterssonPairing (k : ℤ) (N : ℕ) (f g : ℍ → ℂ) : ℂ :=
  ((Gamma0 N).index : ℂ)⁻¹ *
    (∫ z in peterssonDomain N, UpperHalfPlane.petersson k g f z)

/-- The r-th Fourier coefficient at infinity, with q = exp(2πiz). -/
noncomputable def fourierCoeff (f : ℍ → ℂ) (r : ℕ) : ℂ :=
  (qExpansion 1 f).coeff r

/-- The r-th Fourier coefficient of the classical Hecke operator T_t at level N. -/
noncomputable def heckeCoeff {N : ℕ} (k : ℤ) (χ : DirichletCharacter ℂ N)
    (t r : ℕ) (f : ℍ → ℂ) : ℂ :=
  ∑ d ∈ (Nat.gcd t r).divisors,
    χ (d : ZMod N) * (d : ℂ) ^ (k - 1) * fourierCoeff f (t * r / d ^ 2)

/-- Normalized Hecke eigenforms in the Petersson orthogonal complement of the old space. -/
def IsNewform {k : ℤ} {N : ℕ} {χ : DirichletCharacter ℂ N}
    (f : CuspFormWithCharacter k N χ) : Prop :=
  fourierCoeff f.val 1 = 1 ∧
  (∀ t : ℕ+, ∃ eigenvalue : ℂ, ∀ r : ℕ+,
    heckeCoeff k χ t r f.val = eigenvalue * fourierCoeff f.val r) ∧
  (∀ (L : ℕ+) (hLN : (L : ℕ) ∣ N), (L : ℕ) ≠ N →
    ∀ (ψ : DirichletCharacter ℂ L), ψ.changeLevel hLN = χ →
    ∀ (h : CuspFormWithCharacter k L ψ) (d : ℕ+), (L : ℕ) * (d : ℕ) ∣ N →
      peterssonPairing k N f.val (degeneracy d h.val) = 0)

/--
MathOverflow 164223, asked by Abdullah.Y.
https://mathoverflow.net/questions/164223

For distinct normalized cuspidal newforms of the same integral weight and
nebentypus, do arbitrary positive degeneracy translates have Petersson product
zero? The asker says the case `M = N` and `f = g` is clear and places no
conditions on `n` and `m`. Distinctness is thus expressed as different levels
or different underlying functions.

The spaces in the question have positive integral levels and integral weight.
The same `χ` at the two levels is represented by a Dirichlet character of a
common divisor modulus, induced to each level. The `Γ₀` transformation law
with this character is imposed on cusp forms on `Γ₁` of the same level.
Belonging to the new space means orthogonality to all degeneracy images from
proper divisor levels with compatible character. The asker's requirements `T_t f = λ_t f`
for all positive `t` and `a(1) = 1` use the width-one Fourier expansion at
infinity. The coefficient formula uses the character induced to the form's
level, so a prime dividing that level gives the usual `U_p` action.

The question specifies `V_d f(z) = f(dz)`. Its target is the full cusp space
of the raised level, where a degeneracy image for `d > 1` is old. The asker
uses `MN` as a common level for forms at levels `M` and `N` in the comments.
For the translates this gives `(nN)(mM)`. The pairing uses the hyperbolic
measure and the index normalization in Peter Humphries's comment. The
integration domain is assembled from translates of the standard open domain
using representatives for the right cosets of `Γ₀`, with null boundaries omitted.

PARI/GP numerical controls with trivial character gave absolute mixed products
below 10⁻⁴⁰ for the weight-2 newforms of levels 11 and 14 with `(n,m) = (1,1)`
at level 154, and for the weight-16 newforms of levels 1 and 2 with
`(n,m) = (2,1)` at level 4. Both self-pairings in each computation were
positive. The first two positive Fourier coefficients of the divisor-sum
Hecke formula agreed with PARI/GP at primes 2 and 11 for the level-11 form,
and at primes 2 and 7 for the level-14 form.
-/
theorem main : ∀ (k : ℤ) (N M C n m : ℕ+) (χ : DirichletCharacter ℂ C)
    (hCN : (C : ℕ) ∣ (N : ℕ)) (hCM : (C : ℕ) ∣ (M : ℕ))
    (f : CuspFormWithCharacter k N (χ.changeLevel hCN))
    (g : CuspFormWithCharacter k M (χ.changeLevel hCM))
    (_hf : IsNewform f) (_hg : IsNewform g)
    (_hdistinct : N ≠ M ∨ (f.val : ℍ → ℂ) ≠ (g.val : ℍ → ℂ)),
    peterssonPairing k ((n : ℕ) * (N : ℕ) * ((m : ℕ) * (M : ℕ)))
      (degeneracy n f.val) (degeneracy m g.val) = 0 := by
  sorry

end OMA.S_mo_164223
