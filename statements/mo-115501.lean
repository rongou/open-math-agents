import Mathlib

/-!
# σ-conjugate iff p-adically close

Source: https://mathoverflow.net/questions/115501
Credit: @bufoproover

This is the classical nearby-conjugacy question from the footnote to
Proposition 2.2 of Pappas and Rapoport, in the openness form of Scholze’s
Lemma 4.4 cited in the post. The residue field is algebraically closed,
as Scholze clarifies in the discussion. ([mathoverflow.net](https://mathoverflow.net/questions/115501/sigma-conjugate-iff-p-adically-close))

Let p be prime and k an algebraically closed field of characteristic p,
hence perfect. Let W be the ring of p-typical Witt vectors of k, K its
fraction field, and σ the Witt-vector Frobenius extended to K and applied
entrywise to matrices. The rank d is a positive integer, with rows and
columns indexed by Fin d. For each positive integer r, let Uᵣ consist of
the matrices in GL_d(W) congruent entrywise to the identity modulo p^r W.

For every A in GL_d(K) and every prescribed positive conjugator depth n,
is there a positive perturbation depth N such that for every H in Uₙ at
depth N, meaning H ∈ U_N, there exists g ∈ Uₙ with
g⁻¹ A σ(g) = H⁻¹ A in GL_d(K)? Equivalently, the image of Uₙ under
g ↦ g⁻¹ A σ(g) contains a p-adic neighborhood of A, written here as
the set of H⁻¹ A for H ∈ U_N. The depth N may depend on A and n and is
chosen before H. No explicit bound on N, equality of depths, or uniqueness
of the conjugator is asserted.
-/

namespace OMA.S_mo_115501

def CongruenceMatrices (p : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    (d r : ℕ) : Type _ :=
  {g : Matrix.GeneralLinearGroup (Fin d) (WittVector p k) //
    ∀ i j : Fin d, (p : WittVector p k) ^ r ∣
      g.val i j - (1 : Matrix (Fin d) (Fin d) (WittVector p k)) i j}

def TwistedEquation {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [PerfectRing k p] {d : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin d) (FractionRing (WittVector p k)))
    (g H : Matrix.GeneralLinearGroup (Fin d) (WittVector p k)) : Prop :=
  let ι := algebraMap (WittVector p k) (FractionRing (WittVector p k))
  let σ := WittVector.FractionRing.frobeniusRingHom p k
  (g⁻¹).val.map ι * A.val * g.val.map (σ.comp ι) =
    (H⁻¹).val.map ι * A.val

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
      [IsAlgClosed k] [PerfectRing k p]
      (d : ℕ), 0 < d →
      ∀ (A : Matrix.GeneralLinearGroup (Fin d) (FractionRing (WittVector p k)))
        (n : ℕ), 0 < n →
        ∃ N : ℕ, 0 < N ∧
          ∀ H : CongruenceMatrices p k d N,
            ∃ g : CongruenceMatrices p k d n, TwistedEquation A g.val H.val := by
  sorry

end OMA.S_mo_115501
