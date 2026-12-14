import FormalConjectures.ErdosProblems.«661»

noncomputable section
namespace OMA.E661

def u (t : ℕ) : ℝ := (1 - (t : ℝ) ^ 2) / (1 + (t : ℝ) ^ 2)
def v (t : ℕ) : ℝ := 2 * (t : ℝ) / (1 + (t : ℝ) ^ 2)

lemma c (t : ℕ) : u t ^ 2 + v t ^ 2 = 1 := by
  unfold u v
  field_simp
  ring

lemma ui : Function.Injective u := fun s t h => by
  rw [u, u, div_eq_div_iff (by positivity) (by positivity)] at h
  exact Nat.pow_left_injective two_ne_zero (by exact_mod_cast (by linear_combination -h / 2 : (s : ℝ) ^ 2 = t ^ 2))

def a (t : ℕ) : EuclideanSpace ℝ (Fin 4) := !₂[3 / 5 * u t, 3 / 5 * v t, 0, 0]
def b (t : ℕ) : EuclideanSpace ℝ (Fin 4) := !₂[0, 0, 4 / 5 * u t, 4 / 5 * v t]

lemma d (s t : ℕ) : dist (a s) (b t) = 1 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  simp only [a, b, Real.dist_eq, sq_abs]
  simp
  linear_combination 9 / 25 * c s + 16 / 25 * c t

end OMA.E661

open OMA.E661 Finset in
theorem OMA.solution : type_of% @Erdos661.erdos_661.variants.lenz := fun n =>
  ⟨(range n).image a, (range n).image b,
    by rw [card_image_of_injective _ fun s t h => ui (by simpa [a] using congrArg (· 0) h), card_range],
    by rw [card_image_of_injective _ fun s t h => ui (by simpa [b] using congrArg (· 2) h), card_range],
    by simp [disjoint_iff_ne]; exact fun x _ y _ h => by simpa [h] using d x y, by simp [d]⟩
