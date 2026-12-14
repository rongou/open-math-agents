import OMAStatements.S_mo_210693
import Mathlib.Analysis.Convex.Mul

open OMA.S_mo_210693

namespace OMA.P_mo_210693

abbrev D : Fin 1 → ℕ := fun _ => 1

def U : Fin 1 → Profile D → ℝ := fun _ p => -((p 0 0) ^ 4)

def G : Profile D → Profile D := fun p i j => -(4 * (p i j) ^ 3)

lemma upd (x : Profile D) (i : Fin 1) (t : Strategy D i) :
    U i (Function.update x i t) = -((t 0) ^ 4) := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp [U]

lemma step (δ a A : ℝ) (hδ : 0 < δ) (hA : A = 1 + 1 / δ) (ha : A ≤ |a|) :
    2 * |a| ≤ |a + δ * -(4 * a ^ 3)| := by
  have h1 : 1 ≤ A := by rw [hA]; have := one_div_pos.mpr hδ; linarith
  have h2 : δ * A = δ + 1 := by rw [hA]; field_simp
  have h3 : A ≤ a ^ 2 := by
    rw [← sq_abs]; nlinarith
  have h4 : 1 ≤ δ * a ^ 2 := by nlinarith
  rw [show a + δ * -(4 * a ^ 3) = a * (1 - 4 * δ * a ^ 2) by ring, abs_mul]
  have h5 : 2 ≤ |1 - 4 * δ * a ^ 2| := by
    rw [abs_sub_comm]; have := le_abs_self (4 * δ * a ^ 2 - 1); linarith
  nlinarith [abs_nonneg a]

end OMA.P_mo_210693

open OMA.P_mo_210693 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_210693.main) := by
  intro H
  have hconc : ∀ (x : Profile D) i,
      ConcaveOn ℝ ((fun _ => Set.univ) i) (fun t => U i (Function.update x i t)) := by
    intro x i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp only [upd]
    have hc : ConvexOn ℝ Set.univ (fun t : Fin 1 → ℝ => (t 0) ^ 4) := by
      have := (Even.convexOn_pow (𝕜 := ℝ) (n := 4) (by decide)).comp_linearMap
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)
      exact this
    have e : (-fun t : Fin 1 → ℝ => -(t 0) ^ 4) = fun t => (t 0) ^ 4 := by
      funext t; simp
    apply neg_convexOn_iff.mp
    rw [e]
    exact hc
  have hderiv : ∀ (x : Profile D) i j, HasDerivAt (fun t : ℝ => U i (Function.update x i
        (Function.update (x i) j t))) (G x i j) (x i j) := by
    intro x i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp only [upd, G]
    simp only [Function.update_self]
    have h := (hasDerivAt_pow 4 (x 0 0)).neg
    have e1 : (fun t : ℝ => -t ^ 4) = -fun t => t ^ 4 := by funext t; simp
    rw [e1]
    exact h.congr_deriv (by norm_num)
  have hmono : ∀ x y : Profile D, (∀ i, x i ∈ (fun _ => Set.univ) i) →
      (∀ i, y i ∈ (fun _ => Set.univ) i) → x ≠ y →
        ∑ i, (fun _ => (1 : ℝ)) i * (∑ j, (x i j - y i j) * (G x i j - G y i j)) < 0 := by
    intro x y _ _ hxy
    have hne : x 0 0 ≠ y 0 0 := by
      intro h; apply hxy; funext i j
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact h
    simp only [G, Fin.sum_univ_one, one_mul]
    set a := x 0 0
    set b := y 0 0
    have h1 : 0 < (a - b) ^ 2 := by
      have : a - b ≠ 0 := sub_ne_zero.mpr hne
      positivity
    have h2 : 0 < a ^ 2 + a * b + b ^ 2 := by nlinarith [sq_nonneg (a + b)]
    nlinarith [mul_pos h1 h2]
  have hnash : Nash (fun _ => Set.univ) U (0 : Profile D) := by
    refine ⟨fun _ => trivial, ?_⟩
    intro i t _
    rw [upd]
    simp only [U, Pi.zero_apply]
    nlinarith [pow_two_nonneg ((t 0) ^ 2)]
  have huniq : ∀ x, Nash (fun _ => Set.univ) U x → x = (0 : Profile D) := by
    intro x hx
    have h := hx.2 0 0 trivial
    rw [upd] at h
    simp only [U, Pi.zero_apply] at h
    have h4 : (x 0 0) ^ 4 = 0 := by nlinarith [pow_two_nonneg ((x 0 0) ^ 2)]
    have h0 : x 0 0 = 0 := pow_eq_zero_iff (by norm_num) |>.mp h4
    funext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact h0
  obtain ⟨δ, hδ, hmain⟩ := H 1 D (fun _ => Set.univ) U G (fun _ => 1) 0
    (fun _ => one_pos) hconc hderiv hmono hnash huniq
  set A : ℝ := 1 + 1 / δ with hA
  let f : ℕ → ℝ := fun k => Nat.rec A (fun _ a => a + δ * -(4 * a ^ 3)) k
  have hf : ∀ k, A ≤ |f k| ∧ (k : ℝ) ≤ |f k| := by
    have h1 : 1 ≤ A := by rw [hA]; have := one_div_pos.mpr hδ; linarith
    intro k
    induction k with
    | zero =>
      refine ⟨le_abs_self _, ?_⟩
      have : (0 : ℝ) ≤ |f 0| := abs_nonneg _
      simpa using this
    | succ k ih =>
      have hs := step δ (f k) A hδ hA ih.1
      have : f (k + 1) = f k + δ * -(4 * (f k) ^ 3) := rfl
      rw [this]
      push_cast
      constructor <;> linarith [ih.1, ih.2]
  obtain ⟨C, N, hC⟩ := hmain δ hδ le_rfl (fun k => fun _ _ => f k) (fun _ _ => trivial)
    (fun k i j => rfl)
  set k := N + ⌈C⌉₊ + 1
  let z : Profile D := fun _ _ => f k
  have hk : ‖z - 0‖ ≤ C := hC k (by omega)
  have hn1 : ‖z 0 0‖ ≤ ‖z 0‖ := norm_le_pi_norm (z 0) 0
  have hn2 : ‖z 0‖ ≤ ‖z‖ := norm_le_pi_norm z 0
  rw [sub_zero] at hk
  have hfk : |f k| ≤ C := by
    have : ‖z 0 0‖ = |f k| := Real.norm_eq_abs _
    linarith
  have hc1 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  have hk2 : (k : ℝ) = N + ⌈C⌉₊ + 1 := by simp [k]
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith [(hf k).2]
