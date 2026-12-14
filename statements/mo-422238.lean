import Mathlib
/-! # Superspace derivation of the supersymmetric non-linear sigma model
https://mathoverflow.net/questions/422238

Local components: G is the pulled back Christoffel symbol; S a b k is
(dΦ(∇_{D_a} D_b))^k. The torsion-free source identity for S has a plus
sign because both arguments are odd. In the flat-target example below the
four real components are the coefficients of 1, θ¹, θ², θ¹θ² on fields
independent of the even coordinates.
-/
namespace OMA.S_mo_422238

def cov {A : Type*} [Ring A] {n : ℕ} (D : Fin 2 → A → A)
    (v : Fin 2 → Fin n → A) (G : Fin n → Fin n → Fin n → A)
    (a b : Fin 2) (k : Fin n) : A :=
  D a (v b k) + ∑ i, ∑ j, G k i j * (v a i * v b j)

def hess {A : Type*} [Ring A] {n : ℕ} (D : Fin 2 → A → A)
    (v : Fin 2 → Fin n → A) (G : Fin n → Fin n → Fin n → A)
    (S : Fin 2 → Fin 2 → Fin n → A) (a b : Fin 2) (k : Fin n) :=
  cov D v G a b k - S a b k

noncomputable def oddD (a : Fin 2) (f : Fin 4 → ℝ) : Fin 4 → ℝ :=
  if a = 0 then ![f 1, 0, f 3, 0] else ![f 2, -f 3, 0, 0]

theorem main : (∀ {A : Type*} [Ring A] {n : ℕ}, 0 < n →
    ∀ (D : Fin 2 → A → A) (p : Fin 2 → Fin 2 → A → A) (φ : Fin n → A)
      (G : Fin n → Fin n → Fin n → A) (S : Fin 2 → Fin 2 → Fin n → A),
    (∀ a b f, D a (D b f) + D b (D a f) = -(2 * p a b f)) →
    (∀ k i j, G k i j = G k j i) →
    (∀ a b i j, D a (φ i) * D b (φ j) = -(D b (φ j) * D a (φ i))) →
    (∀ a b k, S a b k + S b a k = -(2 * p a b (φ k))) →
    let v := fun a i => D a (φ i)
    (∀ a b k, cov D v G a b k + cov D v G b a k = -(2 * p a b (φ k))) ∧
    (∀ a b k, hess D v G S a b k = -hess D v G S b a k) ∧
    (∀ a b k, cov D v (fun _ _ _ => 0) a b k = D a (D b (φ k))) ∧
    (∀ k, cov D v G 0 1 k - cov D v G 1 0 k =
      D 0 (D 1 (φ k)) - D 1 (D 0 (φ k)) + 2 * (∑ i, ∑ j, G k i j * (v 0 i * v 1 j)))) ∧
    (∃ φ : Fin 4 → ℝ, φ 1 = 0 ∧ φ 2 = 0 ∧ oddD 0 (oddD 1 φ) - oddD 1 (oddD 0 φ) ≠ 0) := by sorry
end OMA.S_mo_422238
