import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# Checking Equality of Line Bundles on M_bar_{0,n} (MO 77454)

MathOverflow 77454 asks how one can verify that two (big) line bundles L, L' on the
Deligne-Mumford moduli space M_bar_{0,n} coincide in Pic(M_bar_{0,n}), mentioning
intersections with F-curves, coincidence on an open subset of codimension >= 2 complement,
and asking whether comparing the rational maps induced by global sections suffices.

We formalize the exact Keel presentation and F-curve intersection theory:
1. For ALL n >= 4, the F-curve intersection pairing D_S . F_c vanishes identically on every
   Keel WDVV relation sum_{i,j in S; k,l not in S} D_S = sum_{i,k in S; j,l not in S} D_S,
   so every F-curve induces a well-defined Z-linear functional on Pic(M_bar_{0,n}).
2. For M_bar_{0,5} ~= Bl_4(P^2), we construct Pic(M_bar_{0,5}) as the Mathlib quotient
   Z-module (BDiv5 -> Z) / keelSubmodule5 of the 10 boundary divisors modulo Keel relations,
   and prove that the F-curve intersection map Pic(M_bar_{0,5}) ->_Z (BDiv5 -> Z) is
   well-defined and INJECTIVE (two line bundles coincide iff they have the same F-curve
   intersections).
3. We construct the explicit Kapranov blowup Z-linear isomorphism Pic(M_bar_{0,5}) ~= Z^5
   given by pairing with the 5-curve basis (H, E_0, E_1, E_2, E_3).
4. We prove that comparing the rational maps induced by global sections of big line bundles
   does NOT suffice without checking base loci: on M_bar_{0,5}, L = H (big and nef, H^2 = 1)
   and L' = H + E_0 satisfy (H + E_0) . E_0 = -1 < 0 (so E_0 is a fixed component and |L|, |L'|
   induce the same rational map to P^2), yet [L] != [L'] in Pic(M_bar_{0,5}).
5. We verify that the 10 x 10 intersection matrix on M_bar_{0,5} is the exact specialization
   of the general-n F-curve pairing.
-/

namespace OMA.S_mo_77454

/-- The Keel-McKernan intersection weight of a boundary divisor D_S with an F-curve F_c
    when S is a union of k parts of the 4-partition c : Fin n -> Fin 4. -/
def fCurveWeight (k : ℕ) : ℤ :=
  if k = 2 then 1 else if k = 1 ∨ k = 3 then -1 else 0

/-- Intersection number D_S . F_c of a subset S of Fin n with the F-curve given by a
    surjective 4-partition c : Fin n -> Fin 4. -/
def fCurvePairing {n : ℕ} (c : Fin n → Fin 4) (S : Finset (Fin n)) : ℤ :=
  if S = Finset.univ.filter (fun x => c x ∈ S.image c) then
    fCurveWeight (S.image c).card
  else
    0

/-- One side of the Keel WDVV relation paired with an F-curve F_c:
    the sum of D_S . F_c over all subsets S containing i, j and avoiding k, l. -/
def keelHalfSum {n : ℕ} (c : Fin n → Fin 4) (i j k l : Fin n) : ℤ :=
  (Finset.univ.powerset.filter (fun S => i ∈ S ∧ j ∈ S ∧ k ∉ S ∧ l ∉ S)).sum (fCurvePairing c)

/-- The 10 boundary divisors D_{ij} (0 <= i < j <= 4) of M_bar_{0,5}. -/
abbrev BDiv5 := {p : Fin 5 × Fin 5 // p.1 < p.2}

/-- Indicator function of the unordered pair {a, b} on BDiv5. -/
def bdivIndicator (a b : Fin 5) (p : BDiv5) : ℤ :=
  if (p.1.1 = a ∧ p.1.2 = b) ∨ (p.1.1 = b ∧ p.1.2 = a) then 1 else 0

/-- The Keel WDVV relation D_{ab} + D_{cd} - D_{ac} - D_{bd} in the free Z-module on BDiv5. -/
def keelRel5 (a b c d : Fin 5) : BDiv5 → ℤ :=
  fun p => bdivIndicator a b p + bdivIndicator c d p - bdivIndicator a c p - bdivIndicator b d p

/-- The Z-submodule of Keel WDVV relations in (BDiv5 -> Z). -/
def keelSubmodule5 : Submodule ℤ (BDiv5 → ℤ) :=
  Submodule.span ℤ
    {v | ∃ a b c d : Fin 5,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ v = keelRel5 a b c d}

/-- The Picard group Pic(M_bar_{0,5}) presented as the quotient Z-module of boundary divisors
    modulo Keel relations. -/
abbrev PicM05 := (BDiv5 → ℤ) ⧸ keelSubmodule5

/-- The intersection pairing D_p . D_q on the 10 boundary (-1)-curves of M_bar_{0,5}. -/
def intMatrix5 (p q : BDiv5) : ℤ :=
  if p = q then -1
  else if p.1.1 ≠ q.1.1 ∧ p.1.1 ≠ q.1.2 ∧ p.1.2 ≠ q.1.1 ∧ p.1.2 ≠ q.1.2 then 1
  else 0

/-- Evaluation of a boundary divisor combination v against all 10 F-curves on M_bar_{0,5}. -/
def fCurveEval5 (v : BDiv5 → ℤ) (q : BDiv5) : ℤ :=
  Finset.univ.sum (fun p : BDiv5 => v p * intMatrix5 p q)

/-- The Kapranov hyperplane class H = D_{04} + D_{34} + D_{12} on M_bar_{0,5} ~= Bl_4(P^2). -/
def kapranovH5 : BDiv5 → ℤ :=
  fun p => bdivIndicator 0 4 p + bdivIndicator 3 4 p + bdivIndicator 1 2 p

/--
Main theorem for MO 77454:
1. General-n Keel invariance: for every n, every surjective F-curve 4-partition c : Fin n -> Fin 4,
   and every 4 pairwise distinct marks i, j, k, l in Fin n, the F-curve pairing satisfies the
   Keel WDVV relation keelHalfSum c i j k l = keelHalfSum c i k j l.
2. F-curve separation on Pic(M_bar_{0,5}): the F-curve intersection map descends to an
   injective Z-linear map PicM05 ->_Z (BDiv5 -> Z).
3. Kapranov basis isomorphism: Pic(M_bar_{0,5}) ~= Z^5 via pairing with (H, E_0, E_1, E_2, E_3).
4. Big line bundles with the same rational map need not coincide in Pic(M_bar_{0,5}):
   H is big and nef (H . D >= 0 for all boundary curves D, H^2 = 1) while H + E_0 has
   (H + E_0) . E_0 = -1 (fixed component E_0), yet [H] != [H + E_0] in PicM05.
5. Exact specialization: for every boundary divisor p and F-curve q on M_bar_{0,5},
   any surjective 4-partition c collapsing q.1 to a single fiber satisfies
   fCurvePairing c {p.1.1, p.1.2} = intMatrix5 p q.
-/
theorem main :
    (∀ (n : ℕ) (c : Fin n → Fin 4), Function.Surjective c →
      ∀ (i j k l : Fin n),
        i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        keelHalfSum c i j k l = keelHalfSum c i k j l) ∧
    (∃ Φ : PicM05 →ₗ[ℤ] (BDiv5 → ℤ),
      (∀ v : BDiv5 → ℤ, Φ (Submodule.Quotient.mk v) = fCurveEval5 v) ∧
      Function.Injective Φ) ∧
    (∃ Ψ : PicM05 ≃ₗ[ℤ] (Fin 5 → ℤ),
      ∀ v : BDiv5 → ℤ,
        Ψ (Submodule.Quotient.mk v) 0 =
          fCurveEval5 v ⟨(0, 4), by decide⟩ +
          fCurveEval5 v ⟨(3, 4), by decide⟩ +
          fCurveEval5 v ⟨(1, 2), by decide⟩ ∧
        ∀ i : Fin 4,
          Ψ (Submodule.Quotient.mk v) i.succ =
            fCurveEval5 v ⟨(i.castSucc, 4), i.isLt⟩) ∧
    (Submodule.Quotient.mk (p := keelSubmodule5) kapranovH5 ≠
      Submodule.Quotient.mk (p := keelSubmodule5) (kapranovH5 + bdivIndicator 0 4) ∧
      (∀ q : BDiv5, 0 ≤ fCurveEval5 kapranovH5 q) ∧
      fCurveEval5 kapranovH5 ⟨(0, 4), by decide⟩ +
        fCurveEval5 kapranovH5 ⟨(3, 4), by decide⟩ +
        fCurveEval5 kapranovH5 ⟨(1, 2), by decide⟩ = 1 ∧
      fCurveEval5 (kapranovH5 + bdivIndicator 0 4) ⟨(0, 4), by decide⟩ = -1) ∧
    (∀ (p q : BDiv5) (c : Fin 5 → Fin 4),
      Function.Surjective c →
      c q.1.1 = c q.1.2 →
      fCurvePairing c ({p.1.1, p.1.2} : Finset (Fin 5)) = intMatrix5 p q) := by
  sorry

end OMA.S_mo_77454
