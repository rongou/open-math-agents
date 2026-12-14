import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2
import Mathlib

/-!
# Analytic rank zero via a single global Tate module class

This uses the explicit reciprocity route to rational torsion. For the
nonvanishing input see Bertolini, Darmon and Venerucci, Heegner points
and Beilinson–Kato elements, Introduction, equation (1).

At a prime q other than p, the local group has a subgroup parametrized
by the q-adic integers with bounded-exponent quotient. Hence compatible
p-power characters vanish there. The sum of local invariants now kills
rational points at p. A nonzero compatible tower at p has torsion kernel,
as proved below by approximation in the p-adic integers. This requires
neither finite generation of the global group nor a bound on Sha.
-/
-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1
-- Credit: @Eloitor

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R3

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

/-- Analytic continuation over the rationals, independently of central order. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ U, HasseWeil.HasAnalyticContinuation E U

/-- The nonvanishing input from Kato's explicit reciprocity law.
After clearing denominators the global class can be represented by a cocycle
in the Tate module. At some finite level its localization must remain
nontrivial even after enlarging coefficients from torsion to all points. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (U : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E U → U 1 ≠ 0 →
    ∃ (p : ℕ) (_ : Fact p.Prime) (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p])
      (z : ℕ → Field.absoluteGaloisGroup ℚ → Affine.Point (E⁄(AlgebraicClosure ℚ))),
      Odd p ∧
      (∀ n P, IsOpen {σ | z n σ = P}) ∧
      (∀ n σ τ, z n (σ * τ) = z n σ + Point.map (W' := E) σ.toAlgHom (z n τ)) ∧
      (∀ n, (p ^ n : ℕ) • z n = 0) ∧ (∀ n, p • z (n + 1) = z n) ∧
      ∃ n, ¬ ∃ P : Affine.Point (E⁄(AlgebraicClosure ℚ_[p])),
        ∀ (τ : Field.absoluteGaloisGroup ℚ_[p]) (σ : Field.absoluteGaloisGroup ℚ),
          (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
          Point.map (W' := E) j (z n σ) =
            Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom P - P

/-- Local Tate characters on global cocycles and the sum of local invariants.
The real place contributes zero for a cocycle killed by an odd integer.
The characters only need to respect scalars on continuous cocycles. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ T : ∀ (q : ℕ) [Fact q.Prime],
        (Field.absoluteGaloisGroup ℚ → Affine.Point (E⁄(AlgebraicClosure ℚ))) →
          (Affine.Point (E⁄ℚ_[q]) →+ AddCircle (1 : ℝ)),
      (∀ (q : ℕ) [Fact q.Prime], T q 0 = 0) ∧
      ∀ c : Field.absoluteGaloisGroup ℚ → Affine.Point (E⁄(AlgebraicClosure ℚ)),
        (∀ P, IsOpen {σ | c σ = P}) →
        (∀ σ τ, c (σ * τ) = c σ + Point.map (W' := E) σ.toAlgHom (c τ)) →
        (∀ (q : ℕ) [Fact q.Prime] (m : ℕ), T q (m • c) = m • T q c) ∧
        (∀ (q : ℕ) [Fact q.Prime] (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[q]),
          T q c = 0 → ∃ P : Affine.Point (E⁄(AlgebraicClosure ℚ_[q])),
          ∀ (τ : Field.absoluteGaloisGroup ℚ_[q]) (σ : Field.absoluteGaloisGroup ℚ),
            (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
            Point.map (W' := E) j (c σ) =
              Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom P - P) ∧
        (∀ (m : ℕ), Odd m → m • c = 0 → ∀ P : E.Point,
          (∑ᶠ q : Nat.Primes, letI : Fact q.val.Prime := ⟨q.property⟩
            T q.val c (Point.baseChange (W' := E) ℚ ℚ_[q.val] P)) = 0)

/-- The local formal group gives a copy of the additive q-adic integers
of finite index. We only need a homomorphism with cokernel of finite exponent. -/
def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (q : ℕ) [Fact q.Prime],
    ∃ (i : ℤ_[q] →+ Affine.Point (E⁄ℚ_[q])) (m : ℕ), 0 < m ∧
      ∀ Q, ∃ y, i y = m • Q

variable {A D : Type*} [AddCommGroup A] [AddCommGroup D]

/-- Approximate a p-adic multiple of x by a natural multiple modulo p^n. -/
lemma character_bound {p : ℕ} [hp : Fact p.Prime] (x : ℤ_[p]) (hx : x ≠ 0)
    (n : ℕ) (f : ℤ_[p] →+ D) (hf : ∀ z, p ^ n • f z = 0) (h : f x = 0)
    (y : ℤ_[p]) : p ^ x.valuation • f y = 0 := by
  let u := PadicInt.unitCoeff hx
  let z := (↑u⁻¹ : ℤ_[p]) * y
  have he : x * z = p ^ x.valuation • y := by
    rw [nsmul_eq_mul, Nat.cast_pow]
    conv => lhs; lhs; rw [PadicInt.unitCoeff_spec hx]
    change (↑u : ℤ_[p]) * _ * (↑u⁻¹ * y) = _
    rw [mul_assoc, mul_left_comm ((p : ℤ_[p]) ^ x.valuation), ← mul_assoc, u.mul_inv, one_mul]
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n z)
  have he' : x * z = z.appr n • x + p ^ n • (x * a) := by
    rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow]
    linear_combination x * ha
  rw [← map_nsmul, ← he, he', map_add, map_nsmul, map_nsmul, h, smul_zero, hf, add_zero]

/-- A compatible tower of p-power torsion elements of bounded exponent is zero. -/
lemma tower_zero {p : ℕ} (hp : p.Prime) (a : ℕ → D)
    (hstep : ∀ n, p • a (n + 1) = a n) (hpow : ∀ n, p ^ n • a n = 0)
    (m : ℕ) (hm : 0 < m) (hkill : ∀ n, m • a n = 0) (n : ℕ) : a n = 0 := by
  obtain ⟨e, b, hb, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have iter (k : ℕ) : p ^ k • a (n + k) = a n := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, ← Nat.add_assoc, hstep, ih]
  have h : b • a n = 0 := by
    rw [← iter e, ← mul_smul, mul_comm, hkill]
  have hd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hpow n))
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h)
  rw [((hp.coprime_iff_not_dvd.mpr hb).pow_left n).gcd_eq_one] at hd
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)

lemma away_unit {p q : ℕ} [hq : Fact q.Prime] (hp : p.Prime) (hne : q ≠ p) :
    IsUnit (p : ℤ_[q]) := by
  by_contra h
  have hlt := PadicInt.not_isUnit_iff.mp h
  have hd : (q : ℤ) ∣ (p : ℤ) :=
    (PadicInt.norm_int_lt_one_iff_dvd _).mp (by simpa using hlt)
  exact hne ((Nat.prime_dvd_prime_iff_eq hq.out hp).mp (by exact_mod_cast hd))

/-- Away from p, multiplication by p is invertible on the parametrizing group. -/
lemma away_zero {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hne : q ≠ p)
    (i : ℤ_[q] →+ A) (m : ℕ) (hm : 0 < m) (hi : ∀ Q, ∃ y, i y = m • Q)
    (f : ℕ → A →+ D) (hs : ∀ n, p • f (n + 1) = f n)
    (hf : ∀ n, p ^ n • f n = 0) (n : ℕ) : f n = 0 := by
  refine tower_zero hp f hs hf m hm ?_ n
  intro k
  ext Q
  obtain ⟨y, hy⟩ := hi Q
  obtain ⟨a, ha⟩ := ((away_unit hp hne).pow k).dvd (a := y)
  have he : y = p ^ k • a := by rw [nsmul_eq_mul, Nat.cast_pow, ha]
  rw [AddMonoidHom.smul_apply, ← map_nsmul, ← hy, he, map_nsmul, map_nsmul,
    ← AddMonoidHom.smul_apply, hf]
  rfl

/-- A nonzero tower at p has common kernel killed by the quotient exponent. -/
lemma central_torsion {p : ℕ} [hp : Fact p.Prime]
    (i : ℤ_[p] →+ A) (m : ℕ) (hm : 0 < m) (hi : ∀ Q, ∃ y, i y = m • Q)
    (f : ℕ → A →+ D) (hs : ∀ n, p • f (n + 1) = f n)
    (hf : ∀ n, p ^ n • f n = 0) (k : ℕ) (hk : f k ≠ 0)
    (P : A) (hP : ∀ n, f n P = 0) : m • P = 0 := by
  obtain ⟨x, hx⟩ := hi P
  by_contra hn
  have hx0 : x ≠ 0 := fun h => hn (by rw [← hx, h, map_zero])
  apply hk
  apply tower_zero hp.out f hs hf (p ^ x.valuation * m)
    (Nat.mul_pos (pow_pos hp.out.pos _) hm) _ k
  intro n
  ext Q
  obtain ⟨y, hy⟩ := hi Q
  rw [AddMonoidHom.smul_apply, mul_smul, ← map_nsmul, ← hy]
  refine character_bound x hx0 n ((f n).comp i) ?_ ?_ y
  · intro z
    rw [AddMonoidHom.comp_apply, ← AddMonoidHom.smul_apply, hf]
    rfl
  · rw [AddMonoidHom.comp_apply, hx, map_nsmul, hP, smul_zero]

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2.H1 := by
  intro analytic kato dual localGroup E _ L _ hL hord P
  obtain ⟨U, hU⟩ := analytic E
  have hne : U 1 ≠ 0 := by
    apply (hU.1 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp
    exact (meromorphicOrderAt_congr (hU.hasMeromorphicContinuation.unique hL 1)).trans hord
  obtain ⟨p, hp, j, z, hodd, hopen, hcoc, hz, hcompat, k, hk⟩ := kato E U hU hne
  obtain ⟨T, T0, laws⟩ := dual E
  have step (q : ℕ) [Fact q.Prime] (n : ℕ) : p • T q (z (n + 1)) = T q (z n) := by
    rw [← (laws _ (hopen (n + 1)) (hcoc (n + 1))).1 q p, hcompat]
  have killed (q : ℕ) [Fact q.Prime] (n : ℕ) : p ^ n • T q (z n) = 0 := by
    rw [← (laws _ (hopen n) (hcoc n)).1 q (p ^ n), hz, T0]
  have outside (q : ℕ) [Fact q.Prime] (hqp : q ≠ p) (n : ℕ) : T q (z n) = 0 := by
    obtain ⟨i, m, hm, hi⟩ := localGroup E q
    exact away_zero hp.out hqp i m hm hi (fun r => T q (z r)) (step q) (killed q) n
  let loc : E.Point →+ Affine.Point (E⁄ℚ_[p]) := Point.baseChange (W' := E) ℚ ℚ_[p]
  have orth (n : ℕ) : T p (z n) (loc P) = 0 := by
    have hsum := (laws _ (hopen n) (hcoc n)).2.2 (p ^ n) hodd.pow (hz n) P
    rw [finsum_eq_single (α := Nat.Primes) _ (⟨p, hp.out⟩ : Nat.Primes)] at hsum
    · exact hsum
    · intro q hq
      let _ : Fact q.val.Prime := ⟨q.property⟩
      have hd : q.val ≠ p := fun h => hq (Subtype.ext h)
      simp only [outside q.val hd n, AddMonoidHom.zero_apply]
  have hnonzero : T p (z k) ≠ 0 :=
    fun h => hk ((laws _ (hopen k) (hcoc k)).2.1 p j h)
  obtain ⟨i, m, hm, hi⟩ := localGroup E p
  have hlocal := central_torsion i m hm hi (fun n => T p (z n))
    (step p) (killed p) k hnonzero (loc P) orth
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, ?_⟩
  have inj : Function.Injective loc := Point.map_injective (W' := E) (Algebra.ofId ℚ ℚ_[p])
  apply inj
  rwa [map_nsmul, map_zero]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R3
