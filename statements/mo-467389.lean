import Mathlib

namespace OMA.S_mo_467389

/-- The diagonal part `[B]` of a square matrix `B`. -/
def diagPart {n : ℕ} {K : Type*} [Zero K] (B : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal (fun i => B i i)

/-- The formal power series ODE `t^2 g'(t) = [A, g(t)] + t (B g(t) - g(t) [B])`
obtained by substituting `f(t) = g(t) exp(-A/t) t^{[B]}` into `df/dt = (A/t^2 + B/t) f`,
expressed on the coefficients `G : ℕ → M_n(K)` of `g(t) = ∑_k G_k t^k`. -/
def IsFormalGaugeSeries {n : ℕ} {K : Type*} [CommRing K]
    (A B : Matrix (Fin n) (Fin n) K) (G : ℕ → Matrix (Fin n) (Fin n) K) : Prop :=
  G 0 = 1 ∧
  ∀ k : ℕ,
    (k : K) • G k =
      (A * G (k + 1) - G (k + 1) * A) + (B * G k - G k * diagPart B)

/-- For any diagonal matrix `A = diag(a)` with distinct eigenvalues and any matrix `B` over a
field `K` of characteristic zero, there exists a unique formal power series `g(t) = ∑_k G_k t^k`
with `G_0 = I` solving the formal gauge equation `t^2 g'(t) = [A, g(t)] + t (B g(t) - g(t) [B])`. -/
theorem main :
    ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (a : Fin n → K),
      Function.Injective a →
      ∀ B : Matrix (Fin n) (Fin n) K,
        ∃! G : ℕ → Matrix (Fin n) (Fin n) K,
          IsFormalGaugeSeries (Matrix.diagonal a) B G := by
  sorry

end OMA.S_mo_467389
