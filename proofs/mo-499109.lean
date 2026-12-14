import OMAStatements.S_mo_499109
import Mathlib
open scoped BigOperators
theorem OMA.solution : type_of% @OMA.S_mo_499109.main := by
  intro M _ _ _ N o τ p α E h n b k l m q x z
  have a (p q : Fin n → M) (R : ∀ y, ∑ i, p i * E (q i*y) = y) (L : ∀ y, ∑ i, E (y*p i)*q i = y) (z : M) (w : ∀ a ∈ N, a*z=z*a) : ∃ c : ℂ, (∑ i, p i*z*q i) = algebraMap ℂ M c := by
    apply o
    intro y
    calc
      _ = ∑ j, (y*p j)*z*q j := by simp [Finset.mul_sum, mul_assoc]
      _ = ∑ j, ∑ i, p i*z*(E (q i*(y*p j))*q j) := by
        apply Finset.sum_congr rfl
        intro j _
        conv_lhs => rw [← R (y*p j)]
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_assoc (p i) (E _) z, w _ (h _)]
        simp only [mul_assoc]
      _ = ∑ i, p i*z*(∑ j, E ((q i*y)*p j)*q j) := by rw [Finset.sum_comm]; simp [Finset.mul_sum, mul_assoc]
      _ = ∑ i, p i*z*(q i*y) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [L]
      _ = (∑ i, p i*z*q i)*y := by simp [Finset.sum_mul, mul_assoc]
  have g (c : ℂ) : τ (algebraMap ℂ M c) = c := by simp [Algebra.algebraMap_eq_smul_one, p]
  have i (p q : Fin n → M) : τ (∑ i, p i*x*q i) = τ ((∑ i, q i*p i)*x) := by
    simp only [Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [α (p i*x), mul_assoc]
  have j : τ (∑ i, star (b i)*b i) = τ (∑ i, b i*star (b i)) := by simp [map_sum, α]
  obtain ⟨c,r⟩ := a b (fun i => star (b i)) k l 1 (by simp)
  obtain ⟨d,s⟩ := a (fun i => star (b i)) b m q 1 (by simp)
  simp only [mul_one] at r s
  obtain ⟨e,u⟩ := a b (fun i => star (b i)) k l x z
  obtain ⟨f,v⟩ := a (fun i => star (b i)) b m q x z
  have w := i b (fun i => star (b i))
  have x := i (fun i => star (b i)) b
  simp only [u, g, s, v, r, ← Algebra.smul_def, map_smul] at w x
  rw [s, r, g, g] at j
  rw [u, v, r, g, w, x, j]; exact ⟨rfl, rfl⟩
