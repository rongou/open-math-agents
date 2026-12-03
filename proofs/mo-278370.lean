import OMAStatements.S_mo_278370
import Mathlib

namespace OMA.P_mo_278370

open OMA.S_mo_278370

abbrev V := Fin 3 → ℝ

instance instLieRingV : LieRing V := LieRing.ofAssociativeRing

instance instLieAlgebraV : LieAlgebra ℝ V := LieAlgebra.ofAssociativeAlgebra

/-- The bracket family whose only nonzero structure constant is on the `c`-th coordinate. -/
def bkt (c : Fin 3) : V →ₗ[ℝ] V →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ (fun a b i => if i = c then a 0 * b 1 - a 1 * b 0 else 0)
    (by intros; funext i; simp only [Pi.add_apply]; split_ifs <;> ring)
    (by intros; funext i; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (by intros; funext i; simp only [Pi.add_apply]; split_ifs <;> ring)
    (by intros; funext i; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)

/-- The Heisenberg bracket `[x, y] = z` (x, y, z the standard basis vectors 0, 1, 2). -/
def mu : V →ₗ[ℝ] V →ₗ[ℝ] V := bkt 2

/-- The bracket `[x, y] = x`. -/
def nu : V →ₗ[ℝ] V →ₗ[ℝ] V := bkt 0

lemma mu_apply (a b : V) (i : Fin 3) :
    mu a b i = if i = 2 then a 0 * b 1 - a 1 * b 0 else 0 := rfl

lemma nu_apply (a b : V) (i : Fin 3) :
    nu a b i = if i = 0 then a 0 * b 1 - a 1 * b 0 else 0 := rfl

/-- First deformation: `[u, v] = t mu`. -/
def phi1 : ℕ → V →ₗ[ℝ] V →ₗ[ℝ] V
  | 1 => mu
  | _ => 0

/-- Second deformation: `[u, v] = t mu + t^2 nu`. -/
def phi2 : ℕ → V →ₗ[ℝ] V →ₗ[ℝ] V
  | 1 => mu
  | 2 => nu
  | _ => 0

lemma lie_zero (a b : V) : ⁅a, b⁆ = 0 := by
  rw [Ring.lie_def, mul_comm, sub_self]

lemma fin3_ext (a b : V) (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b := by
  funext i; fin_cases i <;> assumption

lemma jac_pair (φ : ℕ → V →ₗ[ℝ] V →ₗ[ℝ] V)
    (hφ : ∀ k, φ k = 0 ∨ φ k = mu ∨ φ k = nu) (i j : ℕ) (a b c : V) :
    φ i (φ j a b) c + φ i (φ j b c) a + φ i (φ j c a) b = 0 := by
  rcases hφ i with h | h | h <;> rcases hφ j with h' | h' | h' <;> rw [h, h'] <;>
    apply fin3_ext <;> simp [mu_apply, nu_apply] <;> ring

lemma phi1_cases (k : ℕ) : phi1 k = 0 ∨ phi1 k = mu ∨ phi1 k = nu := by
  rcases k with _ | _ | k
  · left; rfl
  · right; left; rfl
  · left; rfl

lemma phi2_cases (k : ℕ) : phi2 k = 0 ∨ phi2 k = mu ∨ phi2 k = nu := by
  rcases k with _ | _ | _ | k
  · left; rfl
  · right; left; rfl
  · right; right; rfl
  · left; rfl

lemma alt (φ : ℕ → V →ₗ[ℝ] V →ₗ[ℝ] V)
    (hφ : ∀ k, φ k = 0 ∨ φ k = mu ∨ φ k = nu) (k : ℕ) (a : V) : φ k a a = 0 := by
  rcases hφ k with h | h | h <;> rw [h] <;> apply fin3_ext <;>
    simp [mu_apply, nu_apply] <;> ring

lemma isDef1 : IsDeformation phi1 := by
  refine ⟨fun a b => ?_, alt phi1 phi1_cases, fun n a b c => ?_, ⟨1, fun k hk => ?_⟩⟩
  · rw [lie_zero]; rfl
  · exact Finset.sum_eq_zero (fun p _ => jac_pair phi1 phi1_cases _ _ a b c)
  · rcases k with _ | _ | k
    · omega
    · omega
    · rfl

lemma isDef2 : IsDeformation phi2 := by
  refine ⟨fun a b => ?_, alt phi2 phi2_cases, fun n a b c => ?_, ⟨2, fun k hk => ?_⟩⟩
  · rw [lie_zero]; rfl
  · exact Finset.sum_eq_zero (fun p _ => jac_pair phi2 phi2_cases _ _ a b c)
  · rcases k with _ | _ | _ | k
    · omega
    · omega
    · omega
    · rfl

lemma infEq : InfEquivalent phi1 phi2 := by
  refine ⟨0, fun a b => ?_⟩
  rw [show phi1 1 = mu from rfl, show phi2 1 = mu from rfl, sub_self]
  simp [lie_zero]

lemma phi1_cases' (k : ℕ) : phi1 k = 0 ∨ phi1 k = mu := by
  rcases k with _ | _ | k
  · left; rfl
  · right; rfl
  · left; rfl

lemma phi1_nil (k k' : ℕ) (a b c : V) : phi1 k a (phi1 k' b c) = 0 := by
  rcases phi1_cases' k with h | h <;> rcases phi1_cases' k' with h' | h' <;>
    rw [h, h'] <;> apply fin3_ext <;> simp [mu_apply]

lemma bracket_nil (u v w : ℕ → V) : bracket phi1 u (bracket phi1 v w) = 0 := by
  funext n
  simp only [bracket, map_sum, phi1_nil, Finset.sum_const_zero, Pi.zero_apply]

lemma bracket_zero_left (φ : ℕ → V →ₗ[ℝ] V →ₗ[ℝ] V) (v : ℕ → V) : bracket φ 0 v = 0 := by
  funext n
  simp [bracket]

/-- The constant series `x`. -/
def X : ℕ → V := fun n => if n = 0 then Pi.single 0 1 else 0

/-- The constant series `y`. -/
def Y : ℕ → V := fun n => if n = 0 then Pi.single 1 1 else 0

lemma triple_ne : bracket phi2 Y (bracket phi2 X Y) 3 2 = -1 := by
  simp [bracket, Finset.Nat.sum_antidiagonal_succ, X, Y, phi2, mu_apply, nu_apply]

end OMA.P_mo_278370

open OMA.S_mo_278370 OMA.P_mo_278370 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278370.main) := by
  intro h
  obtain ⟨Φ, hbij, hΦ⟩ := h V phi1 phi2 isDef1 isDef2 infEq
  have key : ∀ u v w : ℕ → V, bracket phi2 u (bracket phi2 v w) = Φ 0 := by
    intro u v w
    obtain ⟨u', rfl⟩ := hbij.2 u
    obtain ⟨v', rfl⟩ := hbij.2 v
    obtain ⟨w', rfl⟩ := hbij.2 w
    rw [← hΦ, ← hΦ, bracket_nil]
  have h0 : Φ 0 = 0 := by
    rw [← key 0 0 0, bracket_zero_left]
  have h1 := triple_ne
  rw [key, h0] at h1
  norm_num at h1
