import OMAReductions.R_Erdos101_erdos_101_R16_H2_R3_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R16.H2.R3.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R16.H2.R3.H2.R2.H2.R1
-- Credit: @MatEE404
-- H1 := a set F of d n^3 triples in S^3 has at least d^8 n^6 octahedra: 6-tuples
-- (a1,a2,b1,b2,c1,c2) with all eight triples (a_i,b_j,c_k) in F.
-- Proof: three Cauchy-Schwarz steps, doubling one coordinate at a time:
-- |F|^2 <= n^2 X1, X1^2 <= n^3 X2, X2^2 <= n^4 X3, where X1, X2, X3 count the configurations
-- with the first, first two, and all three coordinates doubled; so X3 >= d^8 n^6.

open EuclideanGeometry
open scoped Classical

namespace OMA.E2BX

lemma cs {ι κ : Type} (s : Finset ι) (t : Finset κ) (h : ι → κ → ℝ) :
    (∑ j ∈ t, ∑ i ∈ s, h i j) ^ 2 ≤
      (s.card : ℝ) * ∑ i ∈ s, ∑ j1 ∈ t, ∑ j2 ∈ t, h i j1 * h i j2 := by
  rw [Finset.sum_comm]
  have := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => ∑ j ∈ t, h i j)
  refine this.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sq, Finset.sum_mul_sum]

lemma arith (n F X1 X2 X3 C d : ℝ) (hn : 0 ≤ n) (hd : 0 < d) (hC : 0 ≤ C) (hF : d * n ^ 3 ≤ F)
    (h1 : F ^ 2 ≤ (n * n) * X1) (h2 : X1 ^ 2 ≤ (n * (n * n)) * X2)
    (h3 : X2 ^ 2 ≤ ((n * n) * (n * n)) * X3) (h4 : X3 ≤ C) : d ^ 8 * n ^ 6 ≤ C := by
  rcases hn.eq_or_lt with h0 | hpos
  · rw [← h0]; simpa using hC
  · have e1 : d ^ 2 * n ^ 4 ≤ X1 := by
      have : (d * n ^ 3) ^ 2 ≤ F ^ 2 := pow_le_pow_left₀ (by positivity) hF 2
      have h' : n ^ 2 * (d ^ 2 * n ^ 4) ≤ n ^ 2 * X1 := by nlinarith
      exact le_of_mul_le_mul_left h' (by positivity)
    have e2 : d ^ 4 * n ^ 5 ≤ X2 := by
      have : (d ^ 2 * n ^ 4) ^ 2 ≤ X1 ^ 2 := pow_le_pow_left₀ (by positivity) e1 2
      have h' : n ^ 3 * (d ^ 4 * n ^ 5) ≤ n ^ 3 * X2 := by nlinarith
      exact le_of_mul_le_mul_left h' (by positivity)
    have e3 : d ^ 8 * n ^ 6 ≤ X3 := by
      have : (d ^ 4 * n ^ 5) ^ 2 ≤ X2 ^ 2 := pow_le_pow_left₀ (by positivity) e2 2
      have h' : n ^ 4 * (d ^ 8 * n ^ 6) ≤ n ^ 4 * X3 := by nlinarith
      exact le_of_mul_le_mul_left h' (by positivity)
    linarith

end OMA.E2BX

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R16_H2_R3_H2_R2_H2_R1.H1 := by
  intro S F d hd hF hcard P
  let f : ℝ² → ℝ² → ℝ² → ℝ := fun a b c => if (a, b, c) ∈ F then 1 else 0
  have hf0 : ∀ a b c, 0 ≤ f a b c := by
    intro a b c; simp only [f]; split_ifs <;> norm_num
  have h0 : (F.card : ℝ) = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, f a b c := by
    have hFe : (S ×ˢ S ×ˢ S).filter (fun x => x ∈ F) = F :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hF)
    have := Finset.sum_boole (R := ℝ) (fun x => x ∈ F) (S ×ˢ S ×ˢ S)
    rw [hFe] at this
    rw [← this]
    simp only [Finset.sum_product, f]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
  have c1 := OMA.E2BX.cs (S ×ˢ S) S (fun x a => f a x.1 x.2)
  have c2 := OMA.E2BX.cs (S ×ˢ (S ×ˢ S)) S (fun x b => f x.2.1 b x.1 * f x.2.2 b x.1)
  have c3 := OMA.E2BX.cs ((S ×ˢ S) ×ˢ (S ×ˢ S)) S (fun x c =>
    (f x.1.1 x.2.1 c * f x.1.2 x.2.1 c) * (f x.1.1 x.2.2 c * f x.1.2 x.2.2 c))
  simp only [Finset.sum_product, Finset.card_product, Nat.cast_mul] at c1 c2 c3
  rw [← h0] at c1
  have h4 : (∑ a1 ∈ S, ∑ a2 ∈ S, ∑ b1 ∈ S, ∑ b2 ∈ S, ∑ c1 ∈ S, ∑ c2 ∈ S,
      (f a1 b1 c1 * f a2 b1 c1 * (f a1 b2 c1 * f a2 b2 c1)) *
        (f a1 b1 c2 * f a2 b1 c2 * (f a1 b2 c2 * f a2 b2 c2))) ≤
      (((P ×ˢ P ×ˢ P).filter (fun q =>
        ∀ a ∈ ({q.1.1, q.1.2} : Finset ℝ²),
        ∀ b ∈ ({q.2.1.1, q.2.1.2} : Finset ℝ²),
        ∀ c ∈ ({q.2.2.1, q.2.2.2} : Finset ℝ²), (a, b, c) ∈ F)).card : ℝ) := by
    rw [← Finset.sum_boole]
    simp only [P, Finset.sum_product]
    gcongr with a1 _ a2 _ b1 _ b2 _ c1 _ c2 _
    split_ifs with hc
    · have hall : ∀ a b c, (a = a1 ∨ a = a2) → (b = b1 ∨ b = b2) → (c = c1 ∨ c = c2) → f a b c = 1 := by
        intro a b c ha hb hcc
        have : (a, b, c) ∈ F := hc a (by rcases ha with rfl | rfl <;> simp) b
          (by rcases hb with rfl | rfl <;> simp) c (by rcases hcc with rfl | rfl <;> simp)
        simp [f, this]
      rw [hall a1 b1 c1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl),
        hall a2 b1 c1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl),
        hall a1 b2 c1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl),
        hall a2 b2 c1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl),
        hall a1 b1 c2 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl),
        hall a2 b1 c2 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl),
        hall a1 b2 c2 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl),
        hall a2 b2 c2 (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)]
      norm_num
    · push Not at hc
      obtain ⟨a, ha, b, hb, c, hcc, hnot⟩ := hc
      have hz : f a b c = 0 := by simp [f, hnot]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hcc
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hcc with rfl | rfl <;>
        simp [hz]
  exact OMA.E2BX.arith (S.card : ℝ) _ _ _ _ _ d (by positivity) hd (by positivity)
    hcard c1 c2 c3 h4
