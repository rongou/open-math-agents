import OMAReductions.R_oeis_a228041_R1
import Mathlib

/-!
# Irrationality of the reciprocal sum of the Fibonacci numbers (André-Jeannin, 1989)

We prove `Irrational (∑' k, 1 / fib (k + 4))`, i.e. `∑_{n ≥ 4} 1 / F_n ∉ ℚ`, closing
`OMA.R_oeis_a228041_R1.H1`.

Write `b = 1/φ = -ψ`, `q = -b²`, so `√5 / F_k = √5 * b^k / (1 - q^k)` and
`∑_{k ≥ 1} 1 / F_k = √5 * T(b)` with `T(z) = ∑_{k ≥ 1} z^k / (1 - q^k)`.

* Padé step.  Lagrange interpolation at the nodes `q^j` (`0 ≤ j ≤ n`) for
  `∏_{i < n} (x - q^{n+i+1})` gives the polynomial identity `poly_eq` and partial fraction
  decomposition `∑_{j ≤ n} α_j q^j / (q^j - x) = (q;q)_n ∏ q^l ∏ (x - q^{n+i+1}) / ∏ (q^j - x)`,
  as well as the regularized evaluation at the nodes `x = q^N` (`0 ≤ N ≤ n`) by differentiating
  `poly_eq`.
* Functional equation.  For every `n`, `T(b q^n) = T(b) - ∑_{l < n} b q^l / (1 - b q^l)`.
* Arithmetic.  Choosing `n = 4 * h` and clearing denominators by
  `∏_{k < n} (1 - q^{k+1}) ∏_{h ≤ k < n} (1 - b q^k)` (using `(1 - b q^l) ∣ (1 - q^{4l+2})` for
  `l < h`), the linear form `A T(b) - B` has `A, B ∈ ℤ[φ]`, real size `≈ φ^{-112 h^2}`, and
  Galois conjugate size `≈ φ^{111 h^2}`. Since `√5 = 2φ - 1 ∈ ℤ[φ]`, `√5 * T(b) ∈ ℚ` gives
  a nonzero element of `ℤ[φ]` of norm `< 1`, a contradiction.
-/

namespace OMA.FibIrr
open Finset Real
open scoped goldenRatio

/-- `(x, y)` are the two real embeddings of an element `a + c φ` of `ℤ[φ]`. -/
def IsPair (x y : ℝ) : Prop := ∃ a c : ℤ, x = a + c * φ ∧ y = a + c * ψ

lemma IsPair.int (a : ℤ) : IsPair a a := ⟨a, 0, by simp, by simp⟩
lemma IsPair.zero : IsPair 0 0 := by simpa using IsPair.int 0
lemma IsPair.one : IsPair 1 1 := by simpa using IsPair.int 1
lemma IsPair.add {x y x' y' : ℝ} (h₁ : IsPair x y) (h₂ : IsPair x' y') :
    IsPair (x + x') (y + y') := by
  obtain ⟨a, c, rfl, rfl⟩ := h₁; obtain ⟨a', c', rfl, rfl⟩ := h₂
  exact ⟨a + a', c + c', by push_cast; ring, by push_cast; ring⟩
lemma IsPair.neg {x y : ℝ} (h₁ : IsPair x y) : IsPair (-x) (-y) := by
  obtain ⟨a, c, rfl, rfl⟩ := h₁
  exact ⟨-a, -c, by push_cast; ring, by push_cast; ring⟩
lemma IsPair.sub {x y x' y' : ℝ} (h₁ : IsPair x y) (h₂ : IsPair x' y') :
    IsPair (x - x') (y - y') := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg
lemma IsPair.mul {x y x' y' : ℝ} (h₁ : IsPair x y) (h₂ : IsPair x' y') :
    IsPair (x * x') (y * y') := by
  obtain ⟨a, c, rfl, rfl⟩ := h₁; obtain ⟨a', c', rfl, rfl⟩ := h₂
  refine ⟨a * a' + c * c', a * c' + a' * c + c * c', ?_, ?_⟩
  · push_cast; linear_combination (c * c' : ℝ) * Real.goldenRatio_sq
  · push_cast; linear_combination (c * c' : ℝ) * Real.goldenConj_sq
lemma IsPair.pow {x y : ℝ} (h : IsPair x y) (k : ℕ) : IsPair (x ^ k) (y ^ k) := by
  induction k with
  | zero => simpa using IsPair.one
  | succ k ih => simpa [pow_succ] using ih.mul h
lemma IsPair.prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h : ∀ i ∈ s, IsPair (f i) (g i)) : IsPair (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsPair.one
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))
lemma IsPair.sum {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h : ∀ i ∈ s, IsPair (f i) (g i)) : IsPair (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsPair.zero
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma IsPair.norm {x y : ℝ} (h : IsPair x y) (hx : x ≠ 0) : 1 ≤ |x * y| := by
  obtain ⟨a, c, rfl, rfl⟩ := h
  have hN : ((a : ℝ) + c * φ) * (a + c * ψ) = ((a ^ 2 + a * c - c ^ 2 : ℤ) : ℝ) := by
    push_cast
    linear_combination (a * c : ℝ) * Real.goldenRatio_add_goldenConj
      + (c ^ 2 : ℝ) * Real.goldenRatio_mul_goldenConj
  rw [hN]
  have hne : (a ^ 2 + a * c - c ^ 2 : ℤ) ≠ 0 := by
    intro h0
    have h0R : ((a : ℝ) + c * φ) * (a + c * ψ) = 0 := by rw [hN, h0]; simp
    have hy : (a : ℝ) + c * ψ = 0 := by
      rcases mul_eq_zero.mp h0R with h | h
      · exact absurd h hx
      · exact h
    by_cases hc : c = 0
    · subst hc
      apply hx
      have : (a : ℝ) = 0 := by simpa using hy
      simp [this]
    · have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
      have : ψ = ((-(a : ℚ) / c : ℚ) : ℝ) := by
        push_cast
        rw [eq_div_iff hcR]
        linarith
      exact Real.goldenConj_irrational.ne_rat _ this
  have := Int.one_le_abs hne
  rw [← Int.cast_abs]
  exact_mod_cast this

lemma pair_sqrt5 : IsPair (Real.sqrt 5) (-Real.sqrt 5) := by
  refine ⟨-1, 2, ?_, ?_⟩
  · rw [Real.goldenRatio]; push_cast; ring
  · rw [Real.goldenConj]; push_cast; ring

/-- `(q; q)_k`. -/
noncomputable def poch (q : ℝ) (k : ℕ) : ℝ := ∏ i ∈ range k, (1 - q ^ (i + 1))

lemma poch_succ (q : ℝ) (k : ℕ) : poch q (k + 1) = poch q k * (1 - q ^ (k + 1)) := by
  rw [poch, prod_range_succ]; rfl

/-- Gaussian binomial coefficient. -/
noncomputable def gauss (q : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, j + 1 => gauss q n j + q ^ (j + 1) * gauss q n (j + 1)

lemma gauss_eq_zero (q : ℝ) : ∀ n j : ℕ, n < j → gauss q n j = 0
  | 0, j + 1, _ => by simp [gauss]
  | n + 1, j + 1, h => by
    rw [gauss, gauss_eq_zero q n j (by omega), gauss_eq_zero q n (j + 1) (by omega)]; simp
  | _, 0, h => by omega

lemma gauss_mul (q : ℝ) : ∀ n j : ℕ, j ≤ n → gauss q n j * (poch q j * poch q (n - j)) = poch q n
  | n, 0, _ => by simp [gauss, poch]
  | 0, j + 1, h => by omega
  | n + 1, j + 1, h => by
    have hj : j ≤ n := by omega
    rw [gauss, show n + 1 - (j + 1) = n - j by omega]
    have h1 := gauss_mul q n j hj
    rcases Nat.lt_or_ge n (j + 1) with hlt | hge
    · have hjn : j = n := by omega
      subst hjn
      rw [gauss_eq_zero q j (j + 1) (by omega), poch_succ]
      simp only [Nat.sub_self] at h1 ⊢
      linear_combination (1 - q ^ (j + 1)) * h1
    · have h2 := gauss_mul q n (j + 1) hge
      have h3 : poch q (n - j) = poch q (n - (j + 1)) * (1 - q ^ (n - j)) := by
        have : n - j = (n - (j + 1)) + 1 := by omega
        conv_lhs => rw [this, poch_succ]
        rw [← this]
      have h4 : q ^ (j + 1) * q ^ (n - j) = q ^ (n + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [poch_succ q n, poch_succ q j, h3]
      rw [h3] at h1
      rw [poch_succ q j] at h2
      linear_combination (1 - q ^ (j + 1)) * h1 + q ^ (j + 1) * (1 - q ^ (n - j)) * h2
        - poch q n * h4

lemma prod_erase_split {α : Type*} [CommMonoid α] (F : ℕ → α) {n j : ℕ} (hj : j ≤ n) :
    ∏ l ∈ (range (n + 1)).erase j, F l
      = (∏ l ∈ range j, F l) * ∏ d ∈ range (n - j), F (j + 1 + d) := by
  have h1 : ∏ l ∈ (range (n + 1)).erase j, F l
      = ∏ l ∈ (range (n + 1)).erase j, Function.update F j 1 l := by
    refine prod_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hl)]
  rw [h1, prod_erase _ (by simp)]
  have hn : n + 1 = (j + 1) + (n - j) := by omega
  rw [hn, prod_range_add, prod_range_succ]
  simp only [Function.update_self, mul_one]
  congr 1
  · exact prod_congr rfl fun l hl =>
      Function.update_of_ne (by have := mem_range.mp hl; omega) _ _
  · exact prod_congr rfl fun d _ => Function.update_of_ne (by omega) _ _

lemma weight_eq (q : ℝ) {n j : ℕ} (hj : j ≤ n) :
    (∏ l ∈ (range (n + 1)).erase j, (q ^ l - q ^ j))
        * (q ^ j * ∏ d ∈ range (n - j), (-(q ^ (d + 1))))
      = poch q j * poch q (n - j) * ∏ l ∈ range (n + 1), q ^ l := by
  rw [prod_erase_split _ hj]
  have h1 : ∏ l ∈ range j, (q ^ l - q ^ j) = (∏ l ∈ range j, q ^ l) * poch q j := by
    rw [poch, ← prod_range_reflect (fun i => 1 - q ^ (i + 1)) j, ← prod_mul_distrib]
    refine prod_congr rfl fun l hl => ?_
    have hl' := mem_range.mp hl
    have e1 : j - 1 - l + 1 = j - l := by omega
    have e2 : q ^ j = q ^ l * q ^ (j - l) := by rw [← pow_add]; congr 1; omega
    rw [e1, e2]; ring
  have h2 : ∏ d ∈ range (n - j), (q ^ (j + 1 + d) - q ^ j)
      = (∏ d ∈ range (n - j), (-(q ^ j))) * poch q (n - j) := by
    rw [poch, ← prod_mul_distrib]
    refine prod_congr rfl fun d _ => ?_
    rw [show j + 1 + d = j + (d + 1) by ring, pow_add]; ring
  have h3 : ∏ l ∈ range (n + 1), q ^ l
      = (∏ l ∈ range j, q ^ l) * q ^ j * ∏ d ∈ range (n - j), q ^ (j + 1 + d) := by
    have hn : n + 1 = (j + 1) + (n - j) := by omega
    conv_lhs => rw [hn]
    rw [prod_range_add, prod_range_succ]
  have h4 : (∏ d ∈ range (n - j), (-(q ^ j))) * ∏ d ∈ range (n - j), (-(q ^ (d + 1)))
      = ∏ d ∈ range (n - j), q ^ (j + 1 + d) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun d _ => ?_
    rw [show j + 1 + d = j + (d + 1) by ring, pow_add]; ring
  rw [h1, h2, h3, ← h4]; ring

/-- Numerators of the partial fraction decomposition (Padé denominators' coefficients). -/
noncomputable def alphaF (q : ℝ) (n j : ℕ) : ℝ :=
  gauss q n j * (∏ d ∈ range (n - j), (-(q ^ (d + 1))))
    * ∏ i ∈ range n, (q ^ j - q ^ (n + i + 1))

/-- The explicit rational function `R(q^N)` in its `x`-form. -/
noncomputable def rhoXF (q : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  poch q n * (∏ l ∈ range (n + 1), q ^ l) * (∏ i ∈ range n, (x - q ^ (n + i + 1)))
    / ∏ j ∈ range (n + 1), (q ^ j - x)

section Poly
open Polynomial

lemma finset_prod_derivative {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ[X]) :
    derivative (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * derivative (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      have her : (insert a s).erase i = insert a (s.erase i) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert]
        by_cases hxa : x = a <;> simp [hxa, hia.symm]
      rw [her, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h)), mul_assoc]

lemma poly_eq (q : ℝ) (n : ℕ) (hq0 : q ≠ 0) (hq1 : ∀ d, 0 < d → q ^ d ≠ 1) :
    C (poch q n * ∏ l ∈ range (n + 1), q ^ l) * ∏ i ∈ range n, (X - C (q ^ (n + i + 1)))
      = ∑ j ∈ range (n + 1), C (alphaF q n j * q ^ j)
          * ∏ l ∈ (range (n + 1)).erase j, (C (q ^ l) - X) := by
  classical
  set v : ℕ → ℝ := fun j => q ^ j with hv
  set w : ℕ → ℝ := fun i => q ^ (n + i + 1) with hw
  set f : ℝ[X] := Lagrange.nodal (range n) w with hf
  have hinj : Set.InjOn v (range (n + 1) : Finset ℕ) := by
    have key : ∀ a b : ℕ, a < b → q ^ a ≠ q ^ b := by
      intro a b hab h
      have e : q ^ b = q ^ a * q ^ (b - a) := by rw [← pow_add]; congr 1; omega
      rw [e] at h
      have h' : q ^ (b - a) = 1 := by
        have ha : q ^ a ≠ 0 := pow_ne_zero _ hq0
        field_simp at h
        linarith
      exact hq1 (b - a) (by omega) h'
    intro a _ b _ hab
    simp only [hv] at hab
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (key a b h)
    · exact h
    · exact absurd hab.symm (key b a h)
  have hdeg : f.degree < (range (n + 1)).card := by
    rw [hf, Lagrange.degree_nodal, card_range, card_range]
    exact_mod_cast Nat.lt_succ_self n
  have hint := Lagrange.eq_interpolate hinj hdeg
  change C (poch q n * ∏ l ∈ range (n + 1), q ^ l) * f = _
  rw [hint, Lagrange.interpolate_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := by have := mem_range.mp hj; omega
  have hW : ∏ l ∈ (range (n + 1)).erase j, (v j - v l)
      = (-1) ^ n * ∏ l ∈ (range (n + 1)).erase j, (q ^ l - q ^ j) := by
    have hneg : (-1 : ℝ) ^ n = ∏ _l ∈ (range (n + 1)).erase j, (-1 : ℝ) := by
      rw [prod_const, card_erase_of_mem hj, card_range, Nat.add_sub_cancel]
    conv_rhs => rw [hneg, ← prod_mul_distrib]
    exact prod_congr rfl fun l _ => by rw [hv]; ring
  have hWne : ∏ l ∈ (range (n + 1)).erase j, (q ^ l - q ^ j) ≠ 0 :=
    prod_ne_zero_iff.mpr fun l hl => sub_ne_zero.mpr fun heq =>
      (ne_of_mem_erase hl) (hinj (mem_of_mem_erase hl) hj heq)
  have hfe : eval (v j) f = ∏ i ∈ range n, (q ^ j - q ^ (n + i + 1)) := by
    rw [hf, Lagrange.eval_nodal]
  have hnd : ∏ l ∈ (range (n + 1)).erase j, (X - C (v l))
      = C ((-1 : ℝ) ^ n) * ∏ l ∈ (range (n + 1)).erase j, (C (q ^ l) - X) := by
    have hneg : C ((-1 : ℝ) ^ n) = ∏ _l ∈ (range (n + 1)).erase j, C (-1 : ℝ) := by
      rw [prod_const, card_erase_of_mem hj, card_range, Nat.add_sub_cancel, ← map_pow]
    conv_rhs => rw [hneg, ← prod_mul_distrib]
    refine prod_congr rfl fun l _ => ?_
    rw [hv, map_neg, map_one]; ring
  rw [hW, hfe, hnd]
  have hwt := weight_eq q hjn
  have hg := gauss_mul q n j hjn
  have hc : (poch q n * ∏ l ∈ range (n + 1), q ^ l)
      * ((∏ i ∈ range n, (q ^ j - q ^ (n + i + 1)))
        / ((-1 : ℝ) ^ n * ∏ l ∈ (range (n + 1)).erase j, (q ^ l - q ^ j))) * (-1 : ℝ) ^ n
      = alphaF q n j * q ^ j := by
    rw [alphaF]
    have hne_neg : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
    linear_combination -((∏ i ∈ range n, (q ^ j - q ^ (n + i + 1))) * gauss q n j) * hwt
      - ((∏ i ∈ range n, (q ^ j - q ^ (n + i + 1))) * ∏ l ∈ range (n + 1), q ^ l) * hg
  calc C (poch q n * ∏ l ∈ range (n + 1), q ^ l)
        * (C ((∏ i ∈ range n, (q ^ j - q ^ (n + i + 1)))
            / ((-1 : ℝ) ^ n * ∏ l ∈ (range (n + 1)).erase j, (q ^ l - q ^ j)))
          * (C ((-1 : ℝ) ^ n) * ∏ l ∈ (range (n + 1)).erase j, (C (q ^ l) - X)))
      = C ((poch q n * ∏ l ∈ range (n + 1), q ^ l)
          * ((∏ i ∈ range n, (q ^ j - q ^ (n + i + 1)))
            / ((-1 : ℝ) ^ n * ∏ l ∈ (range (n + 1)).erase j, (q ^ l - q ^ j))) * (-1 : ℝ) ^ n)
        * ∏ l ∈ (range (n + 1)).erase j, (C (q ^ l) - X) := by simp only [map_mul]; ring
    _ = C (alphaF q n j * q ^ j) * ∏ l ∈ (range (n + 1)).erase j, (C (q ^ l) - X) := by rw [hc]

lemma pfF (q : ℝ) (n : ℕ) (hq0 : q ≠ 0) (hq1 : ∀ d, 0 < d → q ^ d ≠ 1) (x : ℝ)
    (hx : ∀ j ∈ range (n + 1), q ^ j - x ≠ 0) :
    ∑ j ∈ range (n + 1), alphaF q n j * q ^ j / (q ^ j - x) = rhoXF q n x := by
  have hev := congrArg (eval x) (poly_eq q n hq0 hq1)
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, eval_finsetSum] at hev
  have hden : ∏ j ∈ range (n + 1), (q ^ j - x) ≠ 0 := prod_ne_zero_iff.mpr hx
  rw [rhoXF, hev, sum_div]
  refine sum_congr rfl fun j hj => ?_
  have hxj := hx j hj
  have hsplit : ∏ l ∈ range (n + 1), (q ^ l - x)
      = (q ^ j - x) * ∏ l ∈ (range (n + 1)).erase j, (q ^ l - x) :=
    (mul_prod_erase (range (n + 1)) (fun l => q ^ l - x) hj).symm
  rw [hsplit]
  have hpe : ∏ l ∈ (range (n + 1)).erase j, (q ^ l - x) ≠ 0 :=
    prod_ne_zero_iff.mpr fun l hl => hx l (mem_of_mem_erase hl)
  field_simp

end Poly

/-! ### The real (small `q`) side -/

noncomputable def ccF (q : ℝ) (k : ℕ) : ℝ := (1 - q ^ k)⁻¹
noncomputable def QzF (q z : ℝ) (n : ℕ) : ℝ := ∑ j ∈ range (n + 1), alphaF q n j * z ^ j
noncomputable def PjF (q z : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), alphaF q n j * z ^ j * ∑ k ∈ range (n - j), ccF q (k + 1) * z ^ (k + 1)
noncomputable def TzF (q z : ℝ) : ℝ := ∑' k : ℕ, ccF q (k + 1) * z ^ (k + 1)
noncomputable def rhoF (q : ℝ) (n N : ℕ) : ℝ := rhoXF q n (q ^ N)
noncomputable def EtailF (q z : ℝ) (n : ℕ) : ℝ := ∑' t : ℕ, z ^ (t + n + 1) * rhoF q n (t + n + 1)
noncomputable def kappaF (q : ℝ) (n : ℕ) : ℝ := poch q n * ∏ i ∈ range n, (-(q ^ (n + i + 1)))
noncomputable def piNF (q : ℝ) (n N : ℕ) : ℝ :=
  (∏ i ∈ range n, (1 - q ^ (N - (n + i + 1)))) / ∏ j ∈ range (n + 1), (1 - q ^ (N - j))

section real
variable {q z : ℝ}

lemma abs_pow_le_half (hq : |q| ≤ 1 / 2) {k : ℕ} (hk : 0 < k) : |q ^ k| ≤ 1 / 2 := by
  rw [abs_pow]
  calc |q| ^ k ≤ |q| ^ 1 := pow_le_pow_of_le_one (abs_nonneg _) (by linarith) hk
    _ ≤ 1 / 2 := by simpa using hq

lemma one_add_pow_bounds (hq : |q| ≤ 1 / 2) {k : ℕ} (hk : 0 < k) :
    1 / 2 ≤ 1 + q ^ k ∧ 1 + q ^ k ≤ 2 := by
  have := abs_le.mp (abs_pow_le_half hq hk); constructor <;> linarith

lemma one_sub_pow_bounds (hq : |q| ≤ 1 / 2) {k : ℕ} (hk : 0 < k) :
    1 / 2 ≤ 1 - q ^ k ∧ 1 - q ^ k ≤ 2 := by
  have := abs_le.mp (abs_pow_le_half hq hk); constructor <;> linarith

lemma ccF_abs_le (hq : |q| ≤ 1 / 2) {k : ℕ} (hk : 0 < k) : |ccF q k| ≤ 2 := by
  have h := (one_sub_pow_bounds hq hk).1
  rw [ccF, abs_inv, abs_of_pos (by linarith)]
  exact inv_le_of_inv_le₀ (by norm_num) (by linarith)

lemma prod_bounds {ι : Type*} (s : Finset ι) (f : ι → ℝ) (lo hi : ℝ) (hlo : 0 < lo)
    (h : ∀ i ∈ s, lo ≤ f i ∧ f i ≤ hi) :
    lo ^ s.card ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ hi ^ s.card := by
  constructor
  · rw [← prod_const]
    exact prod_le_prod (fun _ _ => hlo.le) fun i hi => (h i hi).1
  · rw [← prod_const]
    exact prod_le_prod (fun i hi => hlo.le.trans (h i hi).1) fun i hi => (h i hi).2

lemma sum_alpha_ccF (hq : |q| ≤ 1 / 2) (hq0 : q ≠ 0) (n N : ℕ) (hN : n < N) :
    ∑ j ∈ range (n + 1), alphaF q n j * ccF q (N - j) = rhoF q n N := by
  have hq1 : ∀ d, 0 < d → q ^ d ≠ 1 := fun d hd h => by
    have := abs_pow_le_half hq hd; rw [h] at this; norm_num at this
  have hx : ∀ j ∈ range (n + 1), q ^ j - q ^ N ≠ 0 := by
    intro j hj
    have hj' := mem_range.mp hj
    have e : q ^ N = q ^ j * q ^ (N - j) := by rw [← pow_add]; congr 1; omega
    rw [e]
    have h1 := (one_sub_pow_bounds hq (show 0 < N - j by omega)).1
    have h2 : q ^ j * (1 - q ^ (N - j)) ≠ 0 := mul_ne_zero (pow_ne_zero _ hq0) (by linarith)
    intro h; apply h2; linarith
  rw [rhoF, ← pfF q n hq0 hq1 _ hx]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have e : q ^ N = q ^ j * q ^ (N - j) := by rw [← pow_add]; congr 1; omega
  have h1 := (one_sub_pow_bounds hq (show 0 < N - j by omega)).1
  have h1' : 1 - q ^ (N - j) ≠ 0 := by linarith
  have hqj : q ^ j ≠ 0 := pow_ne_zero _ hq0
  rw [ccF, e]
  field_simp

lemma summable_ccF (hq : |q| ≤ 1 / 2) (hz : |z| < 1) :
    Summable (fun k : ℕ => ccF q (k + 1) * z ^ (k + 1)) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => 2 * |z| ^ (k + 1)) ?_ ?_
  · exact ((summable_geometric_of_lt_one (abs_nonneg z) hz).mul_left (2 * |z|)).congr
      fun k => by ring
  · intro k
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right (ccF_abs_le hq (by omega)) (by positivity)

lemma summable_termF (hq : |q| ≤ 1 / 2) (hz : |z| < 1) (n j : ℕ) (hj : j ≤ n) :
    Summable (fun t : ℕ => alphaF q n j * ccF q (t + n + 1 - j) * z ^ (t + n + 1)) := by
  have := ((summable_nat_add_iff (n - j)).mpr (summable_ccF hq hz)).mul_left (alphaF q n j * z ^ j)
  refine this.congr fun t => ?_
  have e1 : t + (n - j) + 1 = t + n + 1 - j := by omega
  have e2 : z ^ (t + n + 1) = z ^ j * z ^ (t + n + 1 - j) := by rw [← pow_add]; congr 1; omega
  rw [e1, e2]; ring

lemma QTF_eq (hq : |q| ≤ 1 / 2) (hq0 : q ≠ 0) (hz : |z| < 1) (n : ℕ) :
    QzF q z n * TzF q z = PjF q z n + EtailF q z n := by
  have hs := summable_ccF hq hz
  have hsplit : ∀ j ∈ range (n + 1), alphaF q n j * z ^ j * TzF q z
      = alphaF q n j * z ^ j * ∑ k ∈ range (n - j), ccF q (k + 1) * z ^ (k + 1)
        + ∑' t : ℕ, alphaF q n j * ccF q (t + n + 1 - j) * z ^ (t + n + 1) := by
    intro j hj
    have hj' := mem_range.mp hj
    rw [TzF, ← hs.sum_add_tsum_nat_add (n - j), mul_add, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun t => ?_
    have e1 : t + (n - j) + 1 = t + n + 1 - j := by omega
    have e2 : z ^ (t + n + 1) = z ^ j * z ^ (t + n + 1 - j) := by rw [← pow_add]; congr 1; omega
    rw [e1, e2]; ring
  have hsm : ∀ j ∈ range (n + 1),
      Summable (fun t : ℕ => alphaF q n j * ccF q (t + n + 1 - j) * z ^ (t + n + 1)) :=
    fun j hj => summable_termF hq hz n j (by have := mem_range.mp hj; omega)
  rw [QzF, sum_mul, sum_congr rfl hsplit, sum_add_distrib, PjF, EtailF, ← Summable.tsum_finsetSum hsm]
  congr 1
  refine tsum_congr fun t => ?_
  rw [← sum_alpha_ccF hq hq0 n (t + n + 1) (by omega), mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma rhoF_eq_zero (q : ℝ) (n N : ℕ) (h1 : n < N) (h2 : N ≤ 2 * n) : rhoF q n N = 0 := by
  rw [rhoF, rhoXF]
  have : ∏ i ∈ range n, (q ^ N - q ^ (n + i + 1)) = 0 :=
    prod_eq_zero (i := N - n - 1) (mem_range.mpr (by omega))
      (by rw [show n + (N - n - 1) + 1 = N by omega]; ring)
  rw [this]; simp

lemma rhoF_eq_kappa (hq0 : q ≠ 0) (n N : ℕ) (hN : 2 * n < N)
    (hden : ∀ j ∈ range (n + 1), 1 - q ^ (N - j) ≠ 0) :
    rhoF q n N = kappaF q n * piNF q n N := by
  rw [rhoF, rhoXF, kappaF, piNF]
  have h1 : ∏ i ∈ range n, (q ^ N - q ^ (n + i + 1))
      = (∏ i ∈ range n, (-(q ^ (n + i + 1)))) * ∏ i ∈ range n, (1 - q ^ (N - (n + i + 1))) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have e : q ^ N = q ^ (n + i + 1) * q ^ (N - (n + i + 1)) := by
      rw [← pow_add]; congr 1; omega
    rw [e]; ring
  have h2 : ∏ j ∈ range (n + 1), (q ^ j - q ^ N)
      = (∏ j ∈ range (n + 1), q ^ j) * ∏ j ∈ range (n + 1), (1 - q ^ (N - j)) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    have e : q ^ N = q ^ j * q ^ (N - j) := by rw [← pow_add]; congr 1; omega
    rw [e]; ring
  have h3 : ∏ j ∈ range (n + 1), q ^ j ≠ 0 := prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ hq0
  have h4 : ∏ j ∈ range (n + 1), (1 - q ^ (N - j)) ≠ 0 := prod_ne_zero_iff.mpr hden
  rw [h1, h2]
  field_simp

lemma piNF_bounds (hq : |q| ≤ 1 / 2) (n N : ℕ) (hN : 2 * n < N) :
    0 < piNF q n N ∧ piNF q n N ≤ 2 ^ (2 * n + 1) := by
  have hnum := prod_bounds (range n) (fun i => 1 - q ^ (N - (n + i + 1))) (1 / 2) 2 (by norm_num)
    (fun i hi => one_sub_pow_bounds hq (by have := mem_range.mp hi; omega))
  have hden := prod_bounds (range (n + 1)) (fun j => 1 - q ^ (N - j)) (1 / 2) 2 (by norm_num)
    (fun j hj => one_sub_pow_bounds hq (by have := mem_range.mp hj; omega))
  rw [card_range] at hnum hden
  have hnpos : 0 < ∏ i ∈ range n, (1 - q ^ (N - (n + i + 1))) :=
    lt_of_lt_of_le (by positivity) hnum.1
  have hdpos : 0 < ∏ j ∈ range (n + 1), (1 - q ^ (N - j)) :=
    lt_of_lt_of_le (by positivity) hden.1
  refine ⟨div_pos hnpos hdpos, ?_⟩
  rw [piNF, div_le_iff₀ hdpos]
  calc ∏ i ∈ range n, (1 - q ^ (N - (n + i + 1))) ≤ 2 ^ n := hnum.2
    _ = 2 ^ (2 * n + 1) * (1 / 2) ^ (n + 1) := by
        rw [show 2 * n + 1 = n + (n + 1) by ring, pow_add, mul_assoc, ← mul_pow]; norm_num
    _ ≤ 2 ^ (2 * n + 1) * ∏ j ∈ range (n + 1), (1 - q ^ (N - j)) :=
        mul_le_mul_of_nonneg_left hden.1 (by positivity)

/-- Core of the real side: the linear form is `kappaF` times a small positive number. -/
lemma real_core (hq : |q| ≤ 1 / 2) (hq0 : q ≠ 0) (hz0 : 0 < z) (hz : z ≤ 1 / 2) (n : ℕ) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 2 ^ (2 * n + 2) * z ^ (2 * n + 1) ∧
      QzF q z n * TzF q z - PjF q z n = kappaF q n * e := by
  have hz1 : |z| < 1 := by rw [abs_of_pos hz0]; linarith
  have hE : Summable (fun t : ℕ => z ^ (t + n + 1) * rhoF q n (t + n + 1)) := by
    have := summable_sum (s := range (n + 1))
      (f := fun j (t : ℕ) => alphaF q n j * ccF q (t + n + 1 - j) * z ^ (t + n + 1))
      (fun j hj => summable_termF hq hz1 n j (by have := mem_range.mp hj; omega))
    refine this.congr fun t => ?_
    rw [← sum_alpha_ccF hq hq0 n (t + n + 1) (by omega), mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hshift : EtailF q z n = ∑' t : ℕ, z ^ (t + n + n + 1) * rhoF q n (t + n + n + 1) := by
    rw [EtailF, ← hE.sum_add_tsum_nat_add n]
    rw [sum_eq_zero, zero_add]
    intro t ht
    have ht' := mem_range.mp ht
    rw [rhoF_eq_zero q n (t + n + 1) (by omega) (by omega), mul_zero]
  have hterm : ∀ t : ℕ, z ^ (t + n + n + 1) * rhoF q n (t + n + n + 1)
      = kappaF q n * (z ^ (t + n + n + 1) * piNF q n (t + n + n + 1)) := by
    intro t
    rw [rhoF_eq_kappa hq0 n _ (by omega)]
    · ring
    · intro j hj
      have := (one_sub_pow_bounds hq (show 0 < t + n + n + 1 - j by
        have := mem_range.mp hj; omega)).1
      linarith
  have hE2 : Summable (fun t : ℕ => z ^ (t + n + n + 1) * rhoF q n (t + n + n + 1)) :=
    (summable_nat_add_iff n).mpr hE
  have hg : Summable (fun t : ℕ => 2 ^ (2 * n + 1) * z ^ (2 * n + 1) * z ^ t) :=
    (summable_geometric_of_lt_one hz0.le (by linarith)).mul_left _
  have hpi_le : ∀ t : ℕ, z ^ (t + n + n + 1) * piNF q n (t + n + n + 1)
      ≤ 2 ^ (2 * n + 1) * z ^ (2 * n + 1) * z ^ t := by
    intro t
    have hb := (piNF_bounds hq n (t + n + n + 1) (by omega)).2
    have e : z ^ (t + n + n + 1) = z ^ (2 * n + 1) * z ^ t := by rw [← pow_add]; congr 1; omega
    rw [e]
    have : 0 ≤ z ^ (2 * n + 1) * z ^ t := by positivity
    nlinarith
  have hpi_nn : ∀ t : ℕ, 0 ≤ z ^ (t + n + n + 1) * piNF q n (t + n + n + 1) := fun t =>
    mul_nonneg (by positivity) (piNF_bounds hq n (t + n + n + 1) (by omega)).1.le
  have hpi : Summable (fun t : ℕ => z ^ (t + n + n + 1) * piNF q n (t + n + n + 1)) :=
    Summable.of_nonneg_of_le hpi_nn hpi_le hg
  refine ⟨∑' t : ℕ, z ^ (t + n + n + 1) * piNF q n (t + n + n + 1), ?_, ?_, ?_⟩
  · exact hpi.tsum_pos hpi_nn 0
      (mul_pos (by positivity) (piNF_bounds hq n (0 + n + n + 1) (by omega)).1)
  · calc ∑' t : ℕ, z ^ (t + n + n + 1) * piNF q n (t + n + n + 1)
        ≤ ∑' t : ℕ, 2 ^ (2 * n + 1) * z ^ (2 * n + 1) * z ^ t :=
          hpi.tsum_le_tsum hpi_le hg
      _ = 2 ^ (2 * n + 1) * z ^ (2 * n + 1) * (1 - z)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hz0.le (by linarith)]
      _ ≤ 2 ^ (2 * n + 1) * z ^ (2 * n + 1) * 2 := by
          have : (1 - z)⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
          exact mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 ^ (2 * n + 2) * z ^ (2 * n + 1) := by ring
  · rw [QTF_eq hq hq0 hz1, add_sub_cancel_left, hshift, ← tsum_mul_left]
    exact tsum_congr hterm

end real

/-! ### Functional equation, integrality -/

noncomputable def SmF (b q : ℝ) (n : ℕ) : ℝ :=
  ∑ l ∈ range n, (b * q ^ l) / (1 - b * q ^ l)

lemma geom_shift {x : ℝ} (hx : |x| < 1) : ∑' k : ℕ, x ^ (k + 1) = x / (1 - x) := by
  have : ∀ k : ℕ, x ^ (k + 1) = x * x ^ k := fun k => pow_succ' x k
  simp_rw [this]
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hx, div_eq_mul_inv]

lemma TzF_shift {b q : ℝ} (hq : |q| ≤ 1 / 2) (hb : |b| < 1) (n : ℕ) :
    TzF q (b * q ^ n) = TzF q b - SmF b q n := by
  have hq1 : |q| ≤ 1 := by linarith
  have hx : ∀ l : ℕ, |b * q ^ l| < 1 := by
    intro l; rw [abs_mul, abs_pow]
    calc |b| * |q| ^ l ≤ |b| * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hq1) (abs_nonneg _)
      _ < 1 := by simpa using hb
  have hterm : ∀ k : ℕ, ccF q (k + 1) * (b * q ^ n) ^ (k + 1)
      = ccF q (k + 1) * b ^ (k + 1) - ∑ l ∈ range n, (b * q ^ l) ^ (k + 1) := by
    intro k
    have hy1 := (one_sub_pow_bounds hq (show 0 < k + 1 by omega)).1
    have hyne : q ^ (k + 1) ≠ 1 := by intro h; linarith
    have hgeom := geom_sum_eq hyne n
    have hs : ∑ l ∈ range n, (b * q ^ l) ^ (k + 1)
        = b ^ (k + 1) * ∑ l ∈ range n, (q ^ (k + 1)) ^ l := by
      rw [mul_sum]; refine sum_congr rfl fun l _ => ?_
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm l (k + 1)]
    have e1 : (b * q ^ n) ^ (k + 1) = b ^ (k + 1) * (q ^ (k + 1)) ^ n := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n (k + 1)]
    rw [hs, hgeom, ccF, e1]
    have h1 : 1 - q ^ (k + 1) ≠ 0 := by linarith
    have h2 : q ^ (k + 1) - 1 ≠ 0 := by intro h; apply h1; linarith
    field_simp
    ring
  have hs1 := summable_ccF hq hb
  have hgs : ∀ l ∈ range n, Summable (fun k : ℕ => (b * q ^ l) ^ (k + 1)) :=
    fun l _ => ((summable_geometric_of_abs_lt_one (hx l)).mul_left (b * q ^ l)).congr
      (fun k => (pow_succ' _ _).symm)
  rw [TzF, tsum_congr hterm, Summable.tsum_sub hs1 (summable_sum hgs),
    Summable.tsum_finsetSum hgs, TzF, SmF]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [geom_shift (hx l)]

noncomputable def D2F (q : ℝ) (n : ℕ) : ℝ := ∏ k ∈ range n, (1 - q ^ (k + 1))
noncomputable def D3F (b q : ℝ) (h n : ℕ) : ℝ := ∏ k ∈ Ico h n, (1 - b * q ^ k)
noncomputable def UlF (b q : ℝ) (h n l : ℕ) : ℝ :=
  if l < h then
    D3F b q h n * ((1 + b * q ^ l) * (1 - q ^ (2 * l + 1))
      * ∏ k ∈ (range n).erase (4 * l + 1), (1 - q ^ (k + 1)))
  else D2F q n * ∏ k ∈ (Ico h n).erase l, (1 - b * q ^ k)
noncomputable def VkF (q : ℝ) (n k : ℕ) : ℝ := ∏ k' ∈ (range n).erase k, (1 - q ^ (k' + 1))
noncomputable def AintF (b q z : ℝ) (h n : ℕ) : ℝ := D2F q n * D3F b q h n * QzF q z n
noncomputable def BintF (b q z : ℝ) (h n : ℕ) : ℝ :=
  QzF q z n * (∑ l ∈ range n, (b * q ^ l) * UlF b q h n l)
    + D3F b q h n * ∑ j ∈ range (n + 1), alphaF q n j * z ^ j
        * ∑ k ∈ range (n - j), VkF q n k * z ^ (k + 1)

lemma VkF_mul (q : ℝ) {n k : ℕ} (hk : k < n) : VkF q n k * (1 - q ^ (k + 1)) = D2F q n := by
  rw [VkF, D2F, mul_comm]
  exact mul_prod_erase (range n) (fun k => 1 - q ^ (k + 1)) (mem_range.mpr hk)

lemma UlF_mul {b q : ℝ} (hqb : q = -b ^ 2) {h n l : ℕ} (hn : n = 4 * h) (hl : l < n) :
    UlF b q h n l * (1 - b * q ^ l) = D2F q n * D3F b q h n := by
  rw [UlF]
  split_ifs with hlh
  · have h1 : (1 + b * q ^ l) * (1 - b * q ^ l) = 1 + q ^ (2 * l + 1) := by
      have e : q ^ (2 * l + 1) = (q ^ l) ^ 2 * q := by rw [pow_succ, pow_mul']
      rw [e]
      linear_combination (-(q ^ l) ^ 2) * hqb
    have h2 : (1 + q ^ (2 * l + 1)) * (1 - q ^ (2 * l + 1)) = 1 - q ^ ((4 * l + 1) + 1) := by
      have e : q ^ ((4 * l + 1) + 1) = (q ^ (2 * l + 1)) ^ 2 := by
        rw [← pow_mul]; congr 1; omega
      rw [e]; ring
    have h3 := mul_prod_erase (range n) (fun k => 1 - q ^ (k + 1))
      (mem_range.mpr (show 4 * l + 1 < n by omega))
    rw [D2F, ← h3]
    calc D3F b q h n * ((1 + b * q ^ l) * (1 - q ^ (2 * l + 1))
            * ∏ k ∈ (range n).erase (4 * l + 1), (1 - q ^ (k + 1))) * (1 - b * q ^ l)
        = D3F b q h n * ((1 - q ^ (2 * l + 1))
            * ∏ k ∈ (range n).erase (4 * l + 1), (1 - q ^ (k + 1)))
          * ((1 + b * q ^ l) * (1 - b * q ^ l)) := by ring
      _ = D3F b q h n * (∏ k ∈ (range n).erase (4 * l + 1), (1 - q ^ (k + 1)))
          * ((1 + q ^ (2 * l + 1)) * (1 - q ^ (2 * l + 1))) := by rw [h1]; ring
      _ = D3F b q h n * ((1 - q ^ ((4 * l + 1) + 1))
            * ∏ k ∈ (range n).erase (4 * l + 1), (1 - q ^ (k + 1))) := by rw [h2]; ring
      _ = ((1 - q ^ ((4 * l + 1) + 1))
            * ∏ k ∈ (range n).erase (4 * l + 1), (1 - q ^ (k + 1))) * D3F b q h n := by ring
  · have h2 := mul_prod_erase (Ico h n) (fun k => 1 - b * q ^ k)
      (mem_Ico.mpr ⟨by omega, hl⟩)
    rw [D3F, ← h2]; ring

lemma BintF_eq {b q : ℝ} (z : ℝ) (hqb : q = -b ^ 2) {h n : ℕ} (hn : n = 4 * h)
    (hS : ∀ l, l < n → 1 - b * q ^ l ≠ 0) (hC : ∀ k, k < n → 1 - q ^ (k + 1) ≠ 0) :
    BintF b q z h n = D2F q n * D3F b q h n * (QzF q z n * SmF b q n + PjF q z n) := by
  rw [BintF, mul_add]
  congr 1
  · have : ∀ l ∈ range n, (b * q ^ l) * UlF b q h n l
        = D2F q n * D3F b q h n * ((b * q ^ l) / (1 - b * q ^ l)) := by
      intro l hl
      have hl' := mem_range.mp hl
      rw [← UlF_mul hqb hn hl']
      have := hS l hl'
      field_simp
    rw [sum_congr rfl this, ← mul_sum, SmF]; ring
  · rw [PjF, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have : ∑ k ∈ range (n - j), VkF q n k * z ^ (k + 1)
        = D2F q n * ∑ k ∈ range (n - j), ccF q (k + 1) * z ^ (k + 1) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hk' : k < n := by have := mem_range.mp hk; omega
      rw [← VkF_mul q hk', ccF]
      have := hC k hk'
      field_simp
    rw [this]; ring

section pairs
variable {b₁ b₂ q₁ q₂ z₁ z₂ : ℝ}

lemma pair_gauss (hq : IsPair q₁ q₂) : ∀ n j : ℕ, IsPair (gauss q₁ n j) (gauss q₂ n j)
  | n, 0 => by simp only [gauss]; exact IsPair.one
  | 0, j + 1 => by simp only [gauss]; exact IsPair.zero
  | n + 1, j + 1 => by
    simp only [gauss]
    exact (pair_gauss hq n j).add ((hq.pow _).mul (pair_gauss hq n (j + 1)))

lemma pair_alphaF (hq : IsPair q₁ q₂) (n j : ℕ) : IsPair (alphaF q₁ n j) (alphaF q₂ n j) := by
  unfold alphaF
  exact ((pair_gauss hq n j).mul
    (IsPair.prod _ _ _ fun d _ => (hq.pow _).neg)).mul
    (IsPair.prod _ _ _ fun i _ => (hq.pow _).sub (hq.pow _))

lemma pair_QzF (hq : IsPair q₁ q₂) (hz : IsPair z₁ z₂) (n : ℕ) :
    IsPair (QzF q₁ z₁ n) (QzF q₂ z₂ n) := by
  unfold QzF
  exact IsPair.sum _ _ _ fun j _ => (pair_alphaF hq n j).mul (hz.pow j)

lemma pair_D2F (hq : IsPair q₁ q₂) (n : ℕ) : IsPair (D2F q₁ n) (D2F q₂ n) := by
  unfold D2F
  exact IsPair.prod _ _ _ fun k _ => IsPair.one.sub (hq.pow _)

lemma pair_D3F (hb : IsPair b₁ b₂) (hq : IsPair q₁ q₂) (h n : ℕ) :
    IsPair (D3F b₁ q₁ h n) (D3F b₂ q₂ h n) := by
  unfold D3F
  exact IsPair.prod _ _ _ fun k _ => IsPair.one.sub (hb.mul (hq.pow _))

lemma pair_VkF (hq : IsPair q₁ q₂) (n k : ℕ) : IsPair (VkF q₁ n k) (VkF q₂ n k) := by
  unfold VkF
  exact IsPair.prod _ _ _ fun k _ => IsPair.one.sub (hq.pow _)

lemma pair_UlF (hb : IsPair b₁ b₂) (hq : IsPair q₁ q₂) (h n l : ℕ) :
    IsPair (UlF b₁ q₁ h n l) (UlF b₂ q₂ h n l) := by
  unfold UlF
  split_ifs
  · exact (pair_D3F hb hq h n).mul
      (((IsPair.one.add (hb.mul (hq.pow _))).mul (IsPair.one.sub (hq.pow _))).mul
        (IsPair.prod _ _ _ fun k _ => IsPair.one.sub (hq.pow _)))
  · exact (pair_D2F hq n).mul (IsPair.prod _ _ _ fun k _ => IsPair.one.sub (hb.mul (hq.pow _)))

lemma pair_AintF (hb : IsPair b₁ b₂) (hq : IsPair q₁ q₂) (hz : IsPair z₁ z₂) (h n : ℕ) :
    IsPair (AintF b₁ q₁ z₁ h n) (AintF b₂ q₂ z₂ h n) := by
  unfold AintF
  exact ((pair_D2F hq n).mul (pair_D3F hb hq h n)).mul (pair_QzF hq hz n)

lemma pair_BintF (hb : IsPair b₁ b₂) (hq : IsPair q₁ q₂) (hz : IsPair z₁ z₂) (h n : ℕ) :
    IsPair (BintF b₁ q₁ z₁ h n) (BintF b₂ q₂ z₂ h n) := by
  unfold BintF
  refine ((pair_QzF hq hz n).mul (IsPair.sum _ _ _ fun l _ =>
    (hb.mul (hq.pow _)).mul (pair_UlF hb hq h n l))).add
    ((pair_D3F hb hq h n).mul (IsPair.sum _ _ _ fun j _ =>
      ((pair_alphaF hq n j).mul (hz.pow j)).mul (IsPair.sum _ _ _ fun k _ =>
        (pair_VkF hq n k).mul (hz.pow _))))

end pairs

/-! ### Specialisation to the golden ratio: the real side -/

noncomputable def b1 : ℝ := -ψ
noncomputable def b2 : ℝ := -φ
noncomputable def qb (b : ℝ) : ℝ := -b ^ 2

lemma gr_lo : (8 : ℝ) / 5 ≤ φ := OMA.R_oeis_a228041_R1.gr_lo
lemma gr_hi : φ < 13 / 8 := OMA.R_oeis_a228041_R1.gr_hi
lemma b1_eq : b1 = φ - 1 := by unfold b1; linarith [Real.goldenRatio_add_goldenConj]
lemma b1_lo : 3 / 5 ≤ b1 := by rw [b1_eq]; linarith [gr_lo]
lemma b1_hi : b1 < 5 / 8 := by rw [b1_eq]; linarith [gr_hi]
lemma b1_sq : b1 ^ 2 = 1 - b1 := by rw [b1_eq]; linear_combination Real.goldenRatio_sq
lemma b1_mul_phi : b1 * φ = 1 := by rw [b1_eq]; linear_combination Real.goldenRatio_sq
lemma qb1_eq : qb b1 = -(1 - b1) := by rw [qb, b1_sq]
lemma qb1_abs : |qb b1| ≤ 1 / 2 := by
  rw [qb1_eq, abs_neg, abs_of_pos (by linarith [b1_hi])]; linarith [b1_lo]
lemma qb1_abs_eq : |qb b1| = b1 ^ 2 := by
  rw [qb, abs_neg, abs_of_nonneg (sq_nonneg _)]
lemma qb1_ne : qb b1 ≠ 0 := by rw [qb1_eq]; linarith [b1_hi]

lemma pair_b : IsPair b1 b2 := by
  refine ⟨-1, 1, ?_, ?_⟩
  · rw [b1_eq]; push_cast; ring
  · rw [b2]; push_cast; linarith [Real.goldenRatio_add_goldenConj]
lemma pair_q : IsPair (qb b1) (qb b2) := by
  unfold qb; exact (pair_b.pow 2).neg

lemma sum_lin (a m : ℕ) : ∑ i ∈ range m, 2 * (a + i + 1) = 2 * a * m + m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; ring

lemma real_form (h : ℕ) (hh : 1 ≤ h) :
    AintF b1 (qb b1) (b1 * qb b1 ^ (4 * h)) h (4 * h) * TzF (qb b1) b1
        - BintF b1 (qb b1) (b1 * qb b1 ^ (4 * h)) h (4 * h) ≠ 0 ∧
    |AintF b1 (qb b1) (b1 * qb b1 ^ (4 * h)) h (4 * h) * TzF (qb b1) b1
        - BintF b1 (qb b1) (b1 * qb b1 ^ (4 * h)) h (4 * h)|
      ≤ 2 ^ (5 * (4 * h) + 2) * b1 ^ (7 * (4 * h) ^ 2 + 5 * (4 * h) + 1) := by
  obtain ⟨n, hn⟩ : ∃ n, n = 4 * h := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q, q = qb b1 := ⟨_, rfl⟩
  rw [← hn, ← hqdef]
  have hb0 : 0 < b1 := by linarith [b1_lo]
  have hb1 : b1 < 1 := by linarith [b1_hi]
  have hq : |q| ≤ 1 / 2 := by rw [hqdef]; exact qb1_abs
  have hq0 : q ≠ 0 := by rw [hqdef]; exact qb1_ne
  have hqabs : |q| = b1 ^ 2 := by rw [hqdef]; exact qb1_abs_eq
  have hqb : q = -b1 ^ 2 := by rw [hqdef, qb]
  have hev : Even n := ⟨2 * h, by omega⟩
  have hqn : q ^ n = b1 ^ (2 * n) := by rw [hqb, hev.neg_pow, ← pow_mul]
  obtain ⟨z, hzdef⟩ : ∃ z, z = b1 * q ^ n := ⟨_, rfl⟩
  rw [← hzdef]
  have hzb : z = b1 ^ (2 * n + 1) := by rw [hzdef, hqn]; ring
  have hz0 : 0 < z := by rw [hzb]; positivity
  have hz : z ≤ 1 / 2 := by
    rw [hzb]
    have h3 : b1 ^ (2 * n + 1) ≤ b1 ^ 3 := pow_le_pow_of_le_one hb0.le hb1.le (by omega)
    have h4 : b1 ^ 3 ≤ (5 / 8) ^ 3 := pow_le_pow_left₀ hb0.le b1_hi.le 3
    norm_num at h4
    linarith
  obtain ⟨e, he0, he, hcore⟩ := real_core hq hq0 hz0 hz n
  have hT : TzF q z = TzF q b1 - SmF b1 q n := by
    rw [hzdef]; exact TzF_shift hq (by rw [abs_of_pos hb0]; exact hb1) n
  have hpow1 : ∀ l : ℕ, |q ^ l| ≤ 1 := fun l => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (by linarith)
  have hbq : ∀ l : ℕ, |b1 * q ^ l| ≤ 5 / 8 := fun l => by
    rw [abs_mul, abs_of_pos hb0]
    nlinarith [hpow1 l, abs_nonneg (q ^ l), b1_hi]
  have hSne : ∀ l, l < n → 1 - b1 * q ^ l ≠ 0 := fun l _ => by
    have := abs_le.mp (hbq l); linarith
  have hCne : ∀ k, k < n → 1 - q ^ (k + 1) ≠ 0 := fun k _ => by
    have := (one_sub_pow_bounds hq (show 0 < k + 1 by omega)).1; linarith
  have hB := BintF_eq z hqb hn hSne hCne
  have hΛ : AintF b1 q z h n * TzF q b1 - BintF b1 q z h n
      = D2F q n * D3F b1 q h n * (kappaF q n * e) := by
    rw [hB, AintF, ← hcore, hT]; ring
  have hD2 := prod_bounds (range n) (fun k => 1 - q ^ (k + 1)) (1 / 2) 2 (by norm_num)
    (fun k _ => one_sub_pow_bounds hq (by omega))
  have hD3 := prod_bounds (Ico h n) (fun k => 1 - b1 * q ^ k) (3 / 8) 2 (by norm_num)
    (fun k _ => by have := abs_le.mp (hbq k); constructor <;> linarith)
  have hpoch := prod_bounds (range n) (fun i => 1 - q ^ (i + 1)) (1 / 2) 2 (by norm_num)
    (fun k _ => one_sub_pow_bounds hq (by omega))
  rw [card_range] at hD2 hpoch
  have hD2pos : 0 < D2F q n := lt_of_lt_of_le (by positivity) hD2.1
  have hD3pos : 0 < D3F b1 q h n := lt_of_lt_of_le (by positivity) hD3.1
  have hD3le : D3F b1 q h n ≤ 2 ^ n := hD3.2.trans
    (pow_le_pow_right₀ (by norm_num) (by rw [Nat.card_Ico]; omega))
  have hpochpos : 0 < poch q n := lt_of_lt_of_le (by positivity) hpoch.1
  have hprodabs : |∏ i ∈ range n, (-(q ^ (n + i + 1)))| = b1 ^ (3 * n ^ 2 + n) := by
    rw [abs_prod]
    have : ∀ i ∈ range n, |(-(q ^ (n + i + 1)))| = b1 ^ (2 * (n + i + 1)) := by
      intro i _
      rw [abs_neg, abs_pow, hqabs, ← pow_mul]
    rw [prod_congr rfl this, prod_pow_eq_pow_sum, sum_lin]
    congr 1; ring
  have hkabs : |kappaF q n| ≤ 2 ^ n * b1 ^ (3 * n ^ 2 + n) := by
    rw [kappaF, abs_mul, hprodabs, abs_of_pos hpochpos]
    exact mul_le_mul_of_nonneg_right hpoch.2 (by positivity)
  have hkne : kappaF q n ≠ 0 := by
    rw [kappaF]
    refine mul_ne_zero hpochpos.ne' ?_
    intro h0
    rw [h0, abs_zero] at hprodabs
    exact (pow_pos hb0 _).ne hprodabs
  rw [hΛ]
  refine ⟨mul_ne_zero (mul_ne_zero hD2pos.ne' hD3pos.ne') (mul_ne_zero hkne he0.ne'), ?_⟩
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hD2pos, abs_of_pos hD3pos, abs_of_pos he0]
  have hze : z ^ (2 * n + 1) = b1 ^ ((2 * n + 1) * (2 * n + 1)) := by rw [hzb, ← pow_mul]
  rw [hze] at he
  calc D2F q n * D3F b1 q h n * (|kappaF q n| * e)
      ≤ 2 ^ n * 2 ^ n * ((2 ^ n * b1 ^ (3 * n ^ 2 + n))
          * (2 ^ (2 * n + 2) * b1 ^ ((2 * n + 1) * (2 * n + 1)))) := by
        gcongr
        exact hD2.2
    _ = 2 ^ (5 * n + 2) * b1 ^ (7 * n ^ 2 + 5 * n + 1) := by
        rw [show 5 * n + 2 = n + n + n + (2 * n + 2) by ring,
          show 7 * n ^ 2 + 5 * n + 1 = (3 * n ^ 2 + n) + (2 * n + 1) * (2 * n + 1) by ring]
        simp only [pow_add]; ring

lemma fib_binet (k : ℕ) : (Nat.fib k : ℝ) * Real.sqrt 5 = φ ^ k - ψ ^ k := by
  cases k with
  | zero => simp
  | succ m =>
    have h1 : φ * (Nat.fib (m + 1) : ℝ) + Nat.fib m = φ ^ (m + 1) :=
      Real.goldenRatio_mul_fib_succ_add_fib m
    have h2 : ψ * (Nat.fib (m + 1) : ℝ) + Nat.fib m = ψ ^ (m + 1) :=
      Real.goldenConj_mul_fib_succ_add_fib m
    rw [← Real.goldenRatio_sub_goldenConj]
    linear_combination h1 - h2

lemma ccF_b1 {k : ℕ} (hk : 0 < k) :
    Real.sqrt 5 * (ccF (qb b1) k * b1 ^ k) = 1 / (Nat.fib k : ℝ) := by
  have h1 : φ ^ k * b1 ^ k = 1 := by rw [← mul_pow, mul_comm, b1_mul_phi, one_pow]
  have h2 : φ ^ k * (qb b1) ^ k = ψ ^ k := by
    rw [← mul_pow]; congr 1; rw [qb, b1]
    linear_combination (-ψ) * Real.goldenRatio_mul_goldenConj
  have hφ : φ ^ k ≠ 0 := pow_ne_zero _ Real.goldenRatio_ne_zero
  have h3 : φ ^ k - ψ ^ k = φ ^ k * (1 - (qb b1) ^ k) := by rw [mul_sub, h2, mul_one]
  have hne : 1 - qb b1 ^ k ≠ 0 := by
    have := (one_sub_pow_bounds qb1_abs hk).1; linarith
  have hbin := fib_binet k
  have hfib_pos : (0 : ℝ) < (Nat.fib k : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr hk
  have hs5 : Real.sqrt 5 ≠ 0 := by positivity
  rw [ccF]
  have hinv : (Nat.fib k : ℝ) * Real.sqrt 5 = φ ^ k * (1 - qb b1 ^ k) := by
    rw [hbin, h3]
  have hdiff_ne : φ ^ k * (1 - qb b1 ^ k) ≠ 0 := mul_ne_zero hφ hne
  field_simp
  calc Real.sqrt 5 * b1 ^ k * (Nat.fib k : ℝ)
      = ((Nat.fib k : ℝ) * Real.sqrt 5) * b1 ^ k := by ring
    _ = φ ^ k * (1 - qb b1 ^ k) * b1 ^ k := by rw [hinv]
    _ = (φ ^ k * b1 ^ k) * (1 - qb b1 ^ k) := by ring
    _ = 1 - qb b1 ^ k := by rw [h1, one_mul]

lemma TzF_b1 : Real.sqrt 5 * TzF (qb b1) b1
    = 5 / 2 + ∑' k : ℕ, (1 : ℝ) / (Nat.fib (k + 4) : ℝ) := by
  have hb0 : 0 < b1 := by linarith [b1_lo]
  have hs := summable_ccF (q := qb b1) (z := b1) qb1_abs
    (by rw [abs_of_pos hb0]; linarith [b1_hi])
  rw [TzF, ← hs.sum_add_tsum_nat_add 3, mul_add, mul_sum, ← tsum_mul_left]
  congr 1
  · rw [sum_range_succ, sum_range_succ, sum_range_one,
      ccF_b1 (by omega), ccF_b1 (by omega), ccF_b1 (by omega)]
    norm_num [Nat.fib]
  · refine tsum_congr fun k => ?_
    rw [show k + 3 + 1 = k + 4 by omega, ccF_b1 (by omega)]

/-! ### The conjugate side -/

lemma phi_ge_one : (1 : ℝ) ≤ φ := by linarith [gr_lo]
lemma phi_pos : (0 : ℝ) < φ := Real.goldenRatio_pos

lemma abs_qpow (k : ℕ) : |qb b2 ^ k| = φ ^ (2 * k) := by
  rw [qb, b2, abs_pow, abs_neg, neg_sq, abs_of_nonneg (sq_nonneg _), ← pow_mul]

lemma two_le_phi_pow {k : ℕ} (hk : 0 < k) : (2 : ℝ) ≤ φ ^ (2 * k) := by
  have h2 : (2 : ℝ) ≤ φ ^ 2 := by rw [Real.goldenRatio_sq]; linarith [gr_lo]
  calc (2 : ℝ) ≤ φ ^ 2 := h2
    _ ≤ φ ^ (2 * k) := pow_le_pow_right₀ phi_ge_one (by omega)

lemma abs_one_add_le {y : ℝ} (hy : 1 ≤ |y|) : |1 + y| ≤ 2 * |y| := by
  calc |1 + y| ≤ |(1 : ℝ)| + |y| := abs_add_le _ _
    _ ≤ 2 * |y| := by rw [abs_one]; linarith

lemma abs_one_add_ge {y : ℝ} (hy : 2 ≤ |y|) : 1 / 2 * |y| ≤ |1 + y| := by
  have : |y| ≤ |1 + y| + 1 := by
    calc |y| = |(1 + y) - 1| := by ring_nf
      _ ≤ |1 + y| + |(1 : ℝ)| := abs_sub _ _
      _ = |1 + y| + 1 := by rw [abs_one]
  linarith

lemma fac_sub {k : ℕ} (hk : 0 < k) :
    1 / 2 * φ ^ (2 * k) ≤ |1 - qb b2 ^ k| ∧ |1 - qb b2 ^ k| ≤ 2 * φ ^ (2 * k) := by
  have h := two_le_phi_pow hk
  rw [← abs_qpow, ← abs_neg (qb b2 ^ k)] at h ⊢
  rw [sub_eq_add_neg]
  exact ⟨abs_one_add_ge h, abs_one_add_le (by linarith)⟩

lemma abs_prod_le_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (x c : ℝ) (e : ι → ℕ)
    (h : ∀ i ∈ s, |f i| ≤ c * x ^ (e i)) :
    |∏ i ∈ s, f i| ≤ c ^ s.card * x ^ (∑ i ∈ s, e i) := by
  rw [abs_prod, ← prod_pow_eq_pow_sum, ← prod_const, ← prod_mul_distrib]
  exact prod_le_prod (fun i _ => abs_nonneg _) h

lemma abs_prod_ge_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (x c : ℝ) (e : ι → ℕ)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (h : ∀ i ∈ s, c * x ^ (e i) ≤ |f i|) :
    c ^ s.card * x ^ (∑ i ∈ s, e i) ≤ |∏ i ∈ s, f i| := by
  rw [abs_prod, ← prod_pow_eq_pow_sum, ← prod_const, ← prod_mul_distrib]
  exact prod_le_prod (fun i _ => by positivity) h

lemma sum_lin0 (m : ℕ) : ∑ i ∈ range m, 2 * (i + 1) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; ring

lemma poch_conj (k : ℕ) :
    (1 / 2) ^ k * φ ^ (k * (k + 1)) ≤ |poch (qb b2) k|
      ∧ |poch (qb b2) k| ≤ 2 ^ k * φ ^ (k * (k + 1)) := by
  constructor
  · have := abs_prod_ge_pow (range k) (fun i => 1 - qb b2 ^ (i + 1)) φ (1 / 2)
      (fun i => 2 * (i + 1)) (by norm_num) phi_pos.le (fun i _ => (fac_sub (by omega)).1)
    rwa [card_range, sum_lin0] at this
  · have := abs_prod_le_pow (range k) (fun i => 1 - qb b2 ^ (i + 1)) φ 2
      (fun i => 2 * (i + 1)) (fun i _ => (fac_sub (by omega)).2)
    rwa [card_range, sum_lin0] at this

lemma gauss_conj {n j : ℕ} (hj : j ≤ n) :
    |gauss (qb b2) n j| * φ ^ (j * (j + 1) + (n - j) * (n - j + 1)) ≤ 4 ^ n * φ ^ (n * (n + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = j + m := ⟨n - j, by omega⟩
  simp only [Nat.add_sub_cancel_left]
  have h := gauss_mul (qb b2) (j + m) j (by omega)
  simp only [Nat.add_sub_cancel_left] at h
  have h1 := (poch_conj j).1
  have h2 := (poch_conj m).1
  have h3 := (poch_conj (j + m)).2
  have habs : |gauss (qb b2) (j + m) j| * (|poch (qb b2) j| * |poch (qb b2) m|)
      = |poch (qb b2) (j + m)| := by rw [← abs_mul, ← abs_mul, h]
  have h4 : (1 / 2 : ℝ) ^ (j + m) * φ ^ (j * (j + 1) + m * (m + 1))
      ≤ |poch (qb b2) j| * |poch (qb b2) m| := by
    calc (1 / 2 : ℝ) ^ (j + m) * φ ^ (j * (j + 1) + m * (m + 1))
        = ((1 / 2) ^ j * φ ^ (j * (j + 1))) * ((1 / 2) ^ m * φ ^ (m * (m + 1))) := by
          rw [pow_add, pow_add]; ring
      _ ≤ |poch (qb b2) j| * |poch (qb b2) m| :=
          mul_le_mul h1 h2 (by have := phi_pos; positivity) (abs_nonneg _)
  have h5 : |gauss (qb b2) (j + m) j| * ((1 / 2 : ℝ) ^ (j + m) * φ ^ (j * (j + 1) + m * (m + 1)))
      ≤ 2 ^ (j + m) * φ ^ ((j + m) * (j + m + 1)) :=
    (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)).trans (habs.le.trans h3)
  have e : (2 : ℝ) ^ (j + m) * (1 / 2) ^ (j + m) = 1 := by rw [← mul_pow]; norm_num
  have e4 : (4 : ℝ) ^ (j + m) = 2 ^ (j + m) * 2 ^ (j + m) := by rw [← mul_pow]; norm_num
  calc |gauss (qb b2) (j + m) j| * φ ^ (j * (j + 1) + m * (m + 1))
      = 2 ^ (j + m) * (|gauss (qb b2) (j + m) j|
          * ((1 / 2 : ℝ) ^ (j + m) * φ ^ (j * (j + 1) + m * (m + 1)))) := by
        linear_combination
          (-(|gauss (qb b2) (j + m) j| * φ ^ (j * (j + 1) + m * (m + 1)))) * e
    _ ≤ 2 ^ (j + m) * (2 ^ (j + m) * φ ^ ((j + m) * (j + m + 1))) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = 4 ^ (j + m) * φ ^ ((j + m) * (j + m + 1)) := by rw [e4]; ring

lemma prod_pair_le (n j : ℕ) (hj : j ≤ n) (s : ℝ) (hs : |s| = 1) :
    |∏ i ∈ range n, (qb b2 ^ j + s * qb b2 ^ (n + i + 1))| ≤ 2 ^ n * φ ^ (3 * n ^ 2 + n) := by
  have := abs_prod_le_pow (range n) (fun i => qb b2 ^ j + s * qb b2 ^ (n + i + 1)) φ 2
    (fun i => 2 * (n + i + 1)) (fun i _ => ?_)
  · rwa [card_range, sum_lin, show 2 * n * n + n * (n + 1) = 3 * n ^ 2 + n by ring] at this
  · calc |qb b2 ^ j + s * qb b2 ^ (n + i + 1)|
        ≤ |qb b2 ^ j| + |s * qb b2 ^ (n + i + 1)| := abs_add_le _ _
      _ = φ ^ (2 * j) + φ ^ (2 * (n + i + 1)) := by rw [abs_mul, hs, one_mul, abs_qpow, abs_qpow]
      _ ≤ φ ^ (2 * (n + i + 1)) + φ ^ (2 * (n + i + 1)) := by
          gcongr
          · exact phi_ge_one
          · omega
      _ = 2 * φ ^ (2 * (n + i + 1)) := by ring

lemma alphaF_conj {n j : ℕ} (hj : j ≤ n) :
    |alphaF (qb b2) n j| * φ ^ (j * (j + 1)) ≤ 8 ^ n * φ ^ (4 * n ^ 2 + 2 * n) := by
  rw [alphaF, abs_mul, abs_mul]
  have hG := gauss_conj hj
  have hd : |∏ d ∈ range (n - j), (-(qb b2 ^ (d + 1)))| = φ ^ ((n - j) * (n - j + 1)) := by
    rw [abs_prod, prod_congr rfl (fun d _ => by rw [abs_neg, abs_qpow]), prod_pow_eq_pow_sum,
      sum_lin0]
  have hi0 := prod_pair_le n j hj (-1) (by simp)
  have hi : |∏ i ∈ range n, (qb b2 ^ j - qb b2 ^ (n + i + 1))|
      ≤ 2 ^ n * φ ^ (3 * n ^ 2 + n) := by
    refine le_of_eq_of_le ?_ hi0
    congr 1
    exact prod_congr rfl fun i _ => by ring
  rw [hd]
  calc |gauss (qb b2) n j| * φ ^ ((n - j) * (n - j + 1))
          * |∏ i ∈ range n, (qb b2 ^ j - qb b2 ^ (n + i + 1))| * φ ^ (j * (j + 1))
      = (|gauss (qb b2) n j| * φ ^ (j * (j + 1) + (n - j) * (n - j + 1)))
          * |∏ i ∈ range n, (qb b2 ^ j - qb b2 ^ (n + i + 1))| := by rw [pow_add]; ring
    _ ≤ (4 ^ n * φ ^ (n * (n + 1))) * (2 ^ n * φ ^ (3 * n ^ 2 + n)) :=
        mul_le_mul hG hi (abs_nonneg _) (by have := phi_pos; positivity)
    _ = 8 ^ n * φ ^ (4 * n ^ 2 + 2 * n) := by
        rw [show (8 : ℝ) = 4 * 2 by norm_num, mul_pow,
          show 4 * n ^ 2 + 2 * n = n * (n + 1) + (3 * n ^ 2 + n) by ring, pow_add]
        ring

lemma cancel_pow {X c : ℝ} {n j : ℕ} (hj : j ≤ n) (hc : 0 ≤ c)
    (h : X * φ ^ (j * (j + 1)) ≤ c * φ ^ (4 * n ^ 2 + 2 * n)) :
    X * φ ^ ((2 * n + 1) * j) ≤ c * φ ^ (5 * n ^ 2 + 2 * n) := by
  have hφ := phi_ge_one
  have hp := phi_pos
  have hexp : 4 * n ^ 2 + 2 * n + (2 * n + 1) * j ≤ 5 * n ^ 2 + 2 * n + j * (j + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = j + m := ⟨n - j, by omega⟩
    nlinarith [sq_nonneg m]
  have key : X * φ ^ ((2 * n + 1) * j) * φ ^ (j * (j + 1))
      ≤ c * φ ^ (5 * n ^ 2 + 2 * n) * φ ^ (j * (j + 1)) := by
    calc X * φ ^ ((2 * n + 1) * j) * φ ^ (j * (j + 1))
        = (X * φ ^ (j * (j + 1))) * φ ^ ((2 * n + 1) * j) := by ring
      _ ≤ c * φ ^ (4 * n ^ 2 + 2 * n) * φ ^ ((2 * n + 1) * j) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = c * φ ^ (4 * n ^ 2 + 2 * n + (2 * n + 1) * j) := by rw [pow_add]; ring
      _ ≤ c * φ ^ (5 * n ^ 2 + 2 * n + j * (j + 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hφ hexp) hc
      _ = c * φ ^ (5 * n ^ 2 + 2 * n) * φ ^ (j * (j + 1)) := by rw [pow_add]; ring
  exact le_of_mul_le_mul_right key (by positivity)

lemma double_sum (F : ℕ → ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range (m + 1), ∑ k ∈ range (m - j), F j (j + k + 1)
      = ∑ N ∈ range (m + 1), ∑ j ∈ range N, F j N := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ (fun N => ∑ j ∈ range N, F j N) (m + 1), ← ih, sum_range_succ _ (m + 1)]
    simp only [Nat.sub_self, range_zero, sum_empty, add_zero]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [show m + 1 - j = (m - j) + 1 by omega, sum_range_succ,
      show j + (m - j) + 1 = m + 1 by omega]

lemma PjF_eq (q z : ℝ) (n : ℕ) :
    PjF q z n = ∑ N ∈ range (n + 1), z ^ N * ∑ j ∈ range N, alphaF q n j * ccF q (N - j) := by
  have := double_sum (fun j N => alphaF q n j * ccF q (N - j) * z ^ N) n
  rw [PjF]
  calc ∑ j ∈ range (n + 1), alphaF q n j * z ^ j * ∑ k ∈ range (n - j), ccF q (k + 1) * z ^ (k + 1)
      = ∑ j ∈ range (n + 1), ∑ k ∈ range (n - j),
          alphaF q n j * ccF q (j + k + 1 - j) * z ^ (j + k + 1) := by
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [show j + k + 1 - j = k + 1 by omega, show j + k + 1 = j + (k + 1) by ring, pow_add]
        ring
    _ = ∑ N ∈ range (n + 1), z ^ N * ∑ j ∈ range N, alphaF q n j * ccF q (N - j) := by
        rw [this]
        refine sum_congr rfl fun N _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring

section HeadSum
open Polynomial

lemma head_sumF {q : ℝ} (hq0 : q ≠ 0) (hq1 : ∀ d, 0 < d → q ^ d ≠ 1)
    {n N : ℕ} (hN : N ≤ n) :
    ∑ j ∈ range N, alphaF q n j * ccF q (N - j)
      = -alphaF q n N * (∑ i ∈ range n, q ^ N / (q ^ N - q ^ (n + i + 1))
            + ∑ l ∈ (range (n + 1)).erase N, q ^ N / (q ^ l - q ^ N))
        - ∑ j ∈ Ico (N + 1) (n + 1), alphaF q n j * (q ^ (j - N) / (q ^ (j - N) - 1)) := by
  classical
  have hNeq : ∀ a b : ℕ, a ≠ b → q ^ a - q ^ b ≠ 0 := by
    intro a b hab h
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have e : q ^ b = q ^ a * q ^ (b - a) := by rw [← pow_add]; congr 1; omega
      rw [e] at h
      have h1 : q ^ a * (q ^ (b - a) - 1) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp h1 with hqa | hqba
      · exact pow_ne_zero _ hq0 hqa
      · exact hq1 (b - a) (by omega) (by linarith)
    · have e : q ^ a = q ^ b * q ^ (a - b) := by rw [← pow_add]; congr 1; omega
      rw [e] at h
      have h1 : q ^ b * (q ^ (a - b) - 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h1 with hqb | hqab
      · exact pow_ne_zero _ hq0 hqb
      · exact hq1 (a - b) (by omega) (by linarith)
  have hNmem : N ∈ range (n + 1) := mem_range.mpr (by omega)
  set K : ℝ := poch q n * ∏ l ∈ range (n + 1), q ^ l
  set PN : ℝ := ∏ l ∈ (range (n + 1)).erase N, (q ^ l - q ^ N)
  have hPNne : PN ≠ 0 := prod_ne_zero_iff.mpr fun l hl => hNeq l N (ne_of_mem_erase hl)
  set f : ℝ[X] := ∏ i ∈ range n, (X - C (q ^ (n + i + 1)))
  have hf_val : eval (q ^ N) (C K * f) = (alphaF q n N * q ^ N) * PN := by
    have he := congrArg (eval (q ^ N)) (poly_eq q n hq0 hq1)
    change eval (q ^ N) (C K * f) = _ at he
    rw [he]
    simp only [eval_finsetSum, eval_mul, eval_C]
    rw [← add_sum_erase _ _ hNmem]
    have hrest : ∑ j ∈ (range (n + 1)).erase N,
        (alphaF q n j * q ^ j) * eval (q ^ N) (∏ l ∈ (range (n + 1)).erase j, (C (q ^ l) - X)) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hNmemj : N ∈ (range (n + 1)).erase j := mem_erase.mpr ⟨(ne_of_mem_erase hj).symm, hNmem⟩
      rw [eval_prod, prod_eq_zero hNmemj (by simp)]
      ring
    rw [hrest, add_zero]
    simp only [eval_prod, eval_sub, eval_C, eval_X]
    dsimp only [PN]
  have hfne : eval (q ^ N) f ≠ 0 := by
    dsimp only [f]
    rw [eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    exact prod_ne_zero_iff.mpr fun i _ => hNeq N (n + i + 1) (by omega)
  have hfderiv : eval (q ^ N) (derivative f)
      = eval (q ^ N) f * ∑ i ∈ range n, (q ^ N - q ^ (n + i + 1))⁻¹ := by
    change eval (q ^ N) (derivative (∏ i ∈ range n, (X - C (q ^ (n + i + 1))))) = _
    rw [finset_prod_derivative, eval_finsetSum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one,
      eval_prod, eval_sub, eval_X, eval_C]
    have hsp : ∏ i' ∈ range n, (q ^ N - q ^ (n + i' + 1))
        = (q ^ N - q ^ (n + i + 1)) * ∏ i' ∈ (range n).erase i, (q ^ N - q ^ (n + i' + 1)) :=
      (mul_prod_erase (range n) (fun i' => q ^ N - q ^ (n + i' + 1)) hi).symm
    have hne : q ^ N - q ^ (n + i + 1) ≠ 0 := hNeq N (n + i + 1) (by omega)
    dsimp only [f]
    rw [eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    rw [hsp]
    field_simp
  have hL : eval (q ^ N) (derivative (C K * f))
      = (alphaF q n N * q ^ N) * PN * ∑ i ∈ range n, (q ^ N - q ^ (n + i + 1))⁻¹ := by
    rw [derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C, hfderiv,
      ← mul_assoc]
    have : K * eval (q ^ N) f = eval (q ^ N) (C K * f) := by rw [eval_mul, eval_C]
    rw [this, hf_val]
  have hR_deriv : eval (q ^ N) (derivative (∑ j ∈ range (n + 1), C (alphaF q n j * q ^ j)
        * ∏ l ∈ (range (n + 1)).erase j, (C (q ^ l) - X)))
      = -(alphaF q n N * q ^ N) * PN * ∑ l ∈ (range (n + 1)).erase N, (q ^ l - q ^ N)⁻¹
        - ∑ j ∈ (range (n + 1)).erase N, (alphaF q n j * q ^ j) * PN / (q ^ j - q ^ N) := by
    rw [derivative_sum, eval_finsetSum, ← add_sum_erase _ _ hNmem]
    have htermN : eval (q ^ N) (derivative (C (alphaF q n N * q ^ N)
          * ∏ l ∈ (range (n + 1)).erase N, (C (q ^ l) - X)))
        = -(alphaF q n N * q ^ N) * PN * ∑ l ∈ (range (n + 1)).erase N, (q ^ l - q ^ N)⁻¹ := by
      rw [derivative_mul, derivative_C, zero_mul, zero_add, finset_prod_derivative,
        eval_mul, eval_C, eval_finsetSum]
      have : ∀ l ∈ (range (n + 1)).erase N,
          eval (q ^ N) ((∏ m ∈ ((range (n + 1)).erase N).erase l, (C (q ^ m) - X))
            * derivative (C (q ^ l) - X))
          = - (PN / (q ^ l - q ^ N)) := by
        intro l hl
        simp only [derivative_sub, derivative_C, derivative_X, zero_sub, eval_mul, eval_neg,
          eval_one, eval_prod, eval_sub, eval_C, eval_X]
        have hsp : PN = (q ^ l - q ^ N)
            * ∏ m ∈ ((range (n + 1)).erase N).erase l, (q ^ m - q ^ N) :=
          (mul_prod_erase _ (fun m => q ^ m - q ^ N) hl).symm
        have hlne : q ^ l - q ^ N ≠ 0 := hNeq l N (ne_of_mem_erase hl)
        rw [hsp]
        field_simp
      rw [sum_congr rfl this]
      simp only [sum_neg_distrib, div_eq_mul_inv, ← mul_sum]
      ring
    have hterm_other : ∀ j ∈ (range (n + 1)).erase N,
        eval (q ^ N) (derivative (C (alphaF q n j * q ^ j)
          * ∏ l ∈ (range (n + 1)).erase j, (C (q ^ l) - X)))
        = -((alphaF q n j * q ^ j) * PN / (q ^ j - q ^ N)) := by
      intro j hj
      have hjN : j ≠ N := ne_of_mem_erase hj
      have hNj : N ∈ (range (n + 1)).erase j := mem_erase.mpr ⟨hjN.symm, hNmem⟩
      rw [derivative_mul, derivative_C, zero_mul, zero_add, finset_prod_derivative,
        eval_mul, eval_C, eval_finsetSum, ← add_sum_erase _ _ hNj]
      have hzero : ∑ l ∈ ((range (n + 1)).erase j).erase N,
          eval (q ^ N) ((∏ m ∈ ((range (n + 1)).erase j).erase l, (C (q ^ m) - X))
            * derivative (C (q ^ l) - X)) = 0 := by
        refine sum_eq_zero fun l hl => ?_
        have hlN : l ≠ N := ne_of_mem_erase hl
        have hNmeml : N ∈ ((range (n + 1)).erase j).erase l :=
          mem_erase.mpr ⟨hlN.symm, hNj⟩
        rw [eval_mul, eval_prod, prod_eq_zero hNmeml (by simp), zero_mul]
      rw [hzero, add_zero]
      simp only [derivative_sub, derivative_C, derivative_X, zero_sub, eval_mul, eval_neg,
        eval_one, eval_prod, eval_sub, eval_C, eval_X]
      have hcomm : ((range (n + 1)).erase j).erase N = ((range (n + 1)).erase N).erase j := by
        ext x; simp only [mem_erase]; tauto
      have hsp : PN = (q ^ j - q ^ N)
          * ∏ m ∈ ((range (n + 1)).erase N).erase j, (q ^ m - q ^ N) :=
        (mul_prod_erase _ (fun m => q ^ m - q ^ N) hj).symm
      have hjne : q ^ j - q ^ N ≠ 0 := hNeq j N hjN
      rw [hcomm, hsp]
      field_simp
    rw [htermN, sum_congr rfl hterm_other, sum_neg_distrib, sub_eq_add_neg]
  have hderiv_eq := congrArg (fun P => eval (q ^ N) (derivative P)) (poly_eq q n hq0 hq1)
  change eval (q ^ N) (derivative (C K * f)) = _ at hderiv_eq
  rw [hL, hR_deriv] at hderiv_eq
  have hsum_eq : ∑ j ∈ (range (n + 1)).erase N, (alphaF q n j * q ^ j) / (q ^ j - q ^ N)
      = -alphaF q n N * (∑ i ∈ range n, q ^ N / (q ^ N - q ^ (n + i + 1))
          + ∑ l ∈ (range (n + 1)).erase N, q ^ N / (q ^ l - q ^ N)) := by
    have hdiv : ∑ j ∈ (range (n + 1)).erase N, (alphaF q n j * q ^ j) * PN / (q ^ j - q ^ N)
        = PN * ∑ j ∈ (range (n + 1)).erase N, (alphaF q n j * q ^ j) / (q ^ j - q ^ N) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have hm1 : -(alphaF q n N * q ^ N) * PN * ∑ l ∈ (range (n + 1)).erase N, (q ^ l - q ^ N)⁻¹
        = PN * (-alphaF q n N * ∑ l ∈ (range (n + 1)).erase N, q ^ N / (q ^ l - q ^ N)) := by
      rw [mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun l _ => by ring
    have hm2 : (alphaF q n N * q ^ N) * PN * ∑ i ∈ range n, (q ^ N - q ^ (n + i + 1))⁻¹
        = PN * (alphaF q n N * ∑ i ∈ range n, q ^ N / (q ^ N - q ^ (n + i + 1))) := by
      rw [mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => by ring
    rw [hm2, hm1, hdiv] at hderiv_eq
    have h1 : PN * ∑ j ∈ (range (n + 1)).erase N, (alphaF q n j * q ^ j) / (q ^ j - q ^ N)
        = PN * (-alphaF q n N * (∑ i ∈ range n, q ^ N / (q ^ N - q ^ (n + i + 1))
            + ∑ l ∈ (range (n + 1)).erase N, q ^ N / (q ^ l - q ^ N))) := by
      linear_combination hderiv_eq
    exact mul_left_cancel₀ hPNne h1
  have hsplit_set : (range (n + 1)).erase N = range N ∪ Ico (N + 1) (n + 1) := by
    ext j
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hdisj : Disjoint (range N) (Ico (N + 1) (n + 1)) := by
    rw [disjoint_left]
    intro j hj1 hj2
    rw [mem_range] at hj1
    rw [mem_Ico] at hj2
    omega
  have hsplit_lhs : ∑ j ∈ (range (n + 1)).erase N, (alphaF q n j * q ^ j) / (q ^ j - q ^ N)
      = ∑ j ∈ range N, alphaF q n j * ccF q (N - j)
        + ∑ j ∈ Ico (N + 1) (n + 1), alphaF q n j * (q ^ (j - N) / (q ^ (j - N) - 1)) := by
    rw [hsplit_set, sum_union hdisj]
    have hleft : ∑ j ∈ range N, (alphaF q n j * q ^ j) / (q ^ j - q ^ N)
        = ∑ j ∈ range N, alphaF q n j * ccF q (N - j) := by
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      have e : q ^ N = q ^ j * q ^ (N - j) := by rw [← pow_add]; congr 1; omega
      have hne1 : 1 - q ^ (N - j) ≠ 0 := fun h => hq1 (N - j) (by omega) (by linarith)
      have hqj : q ^ j ≠ 0 := pow_ne_zero _ hq0
      rw [ccF, e]
      field_simp
    have hright : ∑ j ∈ Ico (N + 1) (n + 1), (alphaF q n j * q ^ j) / (q ^ j - q ^ N)
        = ∑ j ∈ Ico (N + 1) (n + 1), alphaF q n j * (q ^ (j - N) / (q ^ (j - N) - 1)) := by
      refine sum_congr rfl fun j hj => ?_
      have hj' := (mem_Ico.mp hj).1
      have e : q ^ j = q ^ N * q ^ (j - N) := by rw [← pow_add]; congr 1; omega
      have hne1 : q ^ (j - N) - 1 ≠ 0 := fun h => hq1 (j - N) (by omega) (by linarith)
      have hqN : q ^ N ≠ 0 := pow_ne_zero _ hq0
      rw [e]
      field_simp
    rw [hleft, hright]
  rw [hsplit_lhs] at hsum_eq
  linarith

end HeadSum

lemma hp0 : qb b2 ≠ 0 := by
  intro h
  have := abs_qpow 1
  rw [h] at this
  have h2 := two_le_phi_pow (show 0 < 1 by norm_num)
  rw [← this] at h2
  norm_num at h2

lemma hp1 : ∀ d, 0 < d → qb b2 ^ d ≠ 1 := by
  intro d hd h
  have h2 := two_le_phi_pow hd
  rw [← abs_qpow, h] at h2
  norm_num at h2

lemma abs_zc (n : ℕ) : |b2 * qb b2 ^ n| = φ ^ (2 * n + 1) := by
  rw [abs_mul, abs_qpow, b2, abs_neg, abs_of_pos phi_pos, pow_succ]; ring

lemma frac_q_sub_one_le {d : ℕ} (hd : 0 < d) : |qb b2 ^ d / (qb b2 ^ d - 1)| ≤ 2 := by
  have h := (fac_sub hd).1
  have h2 := two_le_phi_pow hd
  have hpos : 0 < φ ^ (2 * d) := by have := phi_pos; positivity
  have hsub : 1 / 2 * |qb b2 ^ d| ≤ |qb b2 ^ d - 1| := by
    have := abs_sub_abs_le_abs_sub (qb b2 ^ d) 1
    simp only [abs_one, abs_qpow] at this ⊢
    linarith
  rw [abs_div, div_le_iff₀ (by rw [abs_qpow] at hsub; linarith)]
  linarith

lemma inv_one_sub_q_le {d : ℕ} (hd : 0 < d) : |1 / (1 - qb b2 ^ d)| ≤ 2 := by
  have h := (fac_sub hd).1
  have h2 := two_le_phi_pow hd
  rw [abs_div, abs_one, div_le_iff₀ (by linarith)]
  linarith

lemma inv_q_sub_one_le {d : ℕ} (hd : 0 < d) : |1 / (qb b2 ^ d - 1)| ≤ 2 := by
  have h := (fac_sub hd).1
  have h2 := two_le_phi_pow hd
  have hneg : |qb b2 ^ d - 1| = |1 - qb b2 ^ d| := abs_sub_comm _ _
  rw [abs_div, abs_one, hneg, div_le_iff₀ (by linarith)]
  linarith

lemma term_diff_le (a b : ℕ) (hab : a ≠ b) :
    |qb b2 ^ a / (qb b2 ^ b - qb b2 ^ a)| ≤ 2 := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have e : qb b2 ^ b = qb b2 ^ a * qb b2 ^ (b - a) := by rw [← pow_add]; congr 1; omega
    have hqa : qb b2 ^ a ≠ 0 := pow_ne_zero _ hp0
    have hne : qb b2 ^ (b - a) - 1 ≠ 0 := fun h0 => hp1 (b - a) (by omega) (by linarith)
    have heq : qb b2 ^ a / (qb b2 ^ b - qb b2 ^ a) = 1 / (qb b2 ^ (b - a) - 1) := by
      rw [e]; field_simp
    rw [heq]
    exact inv_q_sub_one_le (by omega)
  · have e : qb b2 ^ a = qb b2 ^ b * qb b2 ^ (a - b) := by rw [← pow_add]; congr 1; omega
    have hqb : qb b2 ^ b ≠ 0 := pow_ne_zero _ hp0
    have hne : qb b2 ^ (a - b) - 1 ≠ 0 := fun h0 => hp1 (a - b) (by omega) (by linarith)
    have hne2 : 1 - qb b2 ^ (a - b) ≠ 0 := fun h0 => hp1 (a - b) (by omega) (by linarith)
    have heq : qb b2 ^ a / (qb b2 ^ b - qb b2 ^ a) = -(qb b2 ^ (a - b) / (qb b2 ^ (a - b) - 1)) := by
      rw [e]; field_simp; ring
    rw [heq, abs_neg]
    exact frac_q_sub_one_le (by omega)

lemma PjF_conj (n : ℕ) :
    |PjF (qb b2) (b2 * qb b2 ^ n) n|
      ≤ 6 * (n + 1) ^ 2 * 8 ^ n * φ ^ (5 * n ^ 2 + 2 * n) := by
  have hp := phi_pos
  have hφ := phi_ge_one
  obtain ⟨z, hz⟩ : ∃ z, z = b2 * qb b2 ^ n := ⟨_, rfl⟩
  rw [← hz]
  have hzabs : |z| = φ ^ (2 * n + 1) := by rw [hz]; exact abs_zc n
  have hzpow : ∀ k : ℕ, |z| ^ k = φ ^ ((2 * n + 1) * k) := fun k => by rw [hzabs, ← pow_mul]
  rw [PjF_eq]
  have hterm : ∀ N ∈ range (n + 1),
      |z ^ N * ∑ j ∈ range N, alphaF (qb b2) n j * ccF (qb b2) (N - j)|
        ≤ 6 * (n + 1) * 8 ^ n * φ ^ (5 * n ^ 2 + 2 * n) := by
    intro N hN
    have hN' : N ≤ n := by have := mem_range.mp hN; omega
    rw [head_sumF hp0 hp1 hN', abs_mul, abs_pow, hzpow]
    have haN := cancel_pow hN' (by positivity) (alphaF_conj hN')
    have hsum1 : |∑ i ∈ range n, qb b2 ^ N / (qb b2 ^ N - qb b2 ^ (n + i + 1))| ≤ 2 * n := by
      refine (abs_sum_le_sum_abs _ _).trans
        ((sum_le_sum (g := fun _ => (2 : ℝ)) fun i hi => ?_).trans_eq
          (by rw [sum_const, card_range, nsmul_eq_mul]; ring))
      have he : qb b2 ^ N / (qb b2 ^ N - qb b2 ^ (n + i + 1))
          = 1 / (1 - qb b2 ^ (n + i + 1 - N)) := by
        have e : qb b2 ^ (n + i + 1) = qb b2 ^ N * qb b2 ^ (n + i + 1 - N) := by
          rw [← pow_add]; congr 1; omega
        have hqN : qb b2 ^ N ≠ 0 := pow_ne_zero _ hp0
        rw [e]; field_simp
      rw [he]
      exact inv_one_sub_q_le (by omega)
    have hsum2 : |∑ l ∈ (range (n + 1)).erase N, qb b2 ^ N / (qb b2 ^ l - qb b2 ^ N)|
        ≤ 2 * n := by
      refine (abs_sum_le_sum_abs _ _).trans
        ((sum_le_sum (g := fun _ => (2 : ℝ)) fun l hl =>
          term_diff_le N l (ne_of_mem_erase hl).symm).trans_eq ?_)
      have hcard : ((range (n + 1)).erase N).card = n := by
        rw [card_erase_of_mem hN, card_range]; omega
      rw [sum_const, hcard, nsmul_eq_mul]; ring
    have hpart1 : |(-alphaF (qb b2) n N * (∑ i ∈ range n, qb b2 ^ N / (qb b2 ^ N - qb b2 ^ (n + i + 1))
            + ∑ l ∈ (range (n + 1)).erase N, qb b2 ^ N / (qb b2 ^ l - qb b2 ^ N)))|
          * φ ^ ((2 * n + 1) * N)
        ≤ 4 * n * 8 ^ n * φ ^ (5 * n ^ 2 + 2 * n) := by
      rw [abs_mul, abs_neg]
      have hsum : |∑ i ∈ range n, qb b2 ^ N / (qb b2 ^ N - qb b2 ^ (n + i + 1))
            + ∑ l ∈ (range (n + 1)).erase N, qb b2 ^ N / (qb b2 ^ l - qb b2 ^ N)|
          ≤ 4 * n :=
        (abs_add_le _ _).trans (by linarith [hsum1, hsum2])
      calc |alphaF (qb b2) n N| * |∑ i ∈ range n, _ + ∑ l ∈ _, _| * φ ^ ((2 * n + 1) * N)
          ≤ (|alphaF (qb b2) n N| * φ ^ ((2 * n + 1) * N)) * (4 * n) := by
            have := mul_le_mul_of_nonneg_left hsum (abs_nonneg (alphaF (qb b2) n N))
            have h1 := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ φ ^ ((2 * n + 1) * N))
            linarith
        _ ≤ (8 ^ n * φ ^ (5 * n ^ 2 + 2 * n)) * (4 * n) := by gcongr
        _ = 4 * n * 8 ^ n * φ ^ (5 * n ^ 2 + 2 * n) := by ring
    have hpart2 : |∑ j ∈ Ico (N + 1) (n + 1), alphaF (qb b2) n j * (qb b2 ^ (j - N) / (qb b2 ^ (j - N) - 1))|
          * φ ^ ((2 * n + 1) * N)
        ≤ 2 * n * 8 ^ n * φ ^ (5 * n ^ 2 + 2 * n) := by
      have hterm2 : ∀ j ∈ Ico (N + 1) (n + 1),
          |alphaF (qb b2) n j * (qb b2 ^ (j - N) / (qb b2 ^ (j - N) - 1))| * φ ^ ((2 * n + 1) * N)
            ≤ 2 * 8 ^ n * φ ^ (5 * n ^ 2 + 2 * n) := by
        intro j hj
        obtain ⟨hj1, hj2⟩ := mem_Ico.mp hj
        have haj := cancel_pow (show j ≤ n by omega) (by positivity)
          (alphaF_conj (show j ≤ n by omega))
        have hmono : φ ^ ((2 * n + 1) * N) ≤ φ ^ ((2 * n + 1) * j) :=
          pow_le_pow_right₀ hφ (Nat.mul_le_mul_left _ (by omega))
        rw [abs_mul]
        calc |alphaF (qb b2) n j| * |qb b2 ^ (j - N) / (qb b2 ^ (j - N) - 1)| * φ ^ ((2 * n + 1) * N)
            ≤ |alphaF (qb b2) n j| * 2 * φ ^ ((2 * n + 1) * j) := by
              gcongr
              exact frac_q_sub_one_le (by omega)
          _ = 2 * (|alphaF (qb b2) n j| * φ ^ ((2 * n + 1) * j)) := by ring
          _ ≤ 2 * (8 ^ n * φ ^ (5 * n ^ 2 + 2 * n)) := by gcongr
          _ = 2 * 8 ^ n * φ ^ (5 * n ^ 2 + 2 * n) := by ring
      have hcard : ((Ico (N + 1) (n + 1)).card : ℝ) ≤ n := by
        rw [Nat.card_Ico]; exact_mod_cast (show n + 1 - (N + 1) ≤ n by omega)
      calc |∑ j ∈ Ico (N + 1) (n + 1), _| * φ ^ ((2 * n + 1) * N)
          ≤ (∑ j ∈ Ico (N + 1) (n + 1), |alphaF (qb b2) n j * (qb b2 ^ (j - N) / (qb b2 ^ (j - N) - 1))|)
              * φ ^ ((2 * n + 1) * N) := by
            gcongr; exact abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Ico (N + 1) (n + 1),
              |alphaF (qb b2) n j * (qb b2 ^ (j - N) / (qb b2 ^ (j - N) - 1))| * φ ^ ((2 * n + 1) * N) := by
            rw [sum_mul]
        _ ≤ ∑ _j ∈ Ico (N + 1) (n + 1), 2 * 8 ^ n * φ ^ (5 * n ^ 2 + 2 * n) :=
            sum_le_sum hterm2
        _ = (Ico (N + 1) (n + 1)).card * (2 * 8 ^ n * φ ^ (5 * n ^ 2 + 2 * n)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ n * (2 * 8 ^ n * φ ^ (5 * n ^ 2 + 2 * n)) := by gcongr
        _ = 2 * n * 8 ^ n * φ ^ (5 * n ^ 2 + 2 * n) := by ring
    calc φ ^ ((2 * n + 1) * N) * |-alphaF (qb b2) n N * _ - ∑ j ∈ Ico (N + 1) (n + 1), _|
        ≤ φ ^ ((2 * n + 1) * N) * (|-alphaF (qb b2) n N * _| + |∑ j ∈ Ico (N + 1) (n + 1), _|) := by
          gcongr; exact abs_sub _ _
      _ = |-alphaF (qb b2) n N * _| * φ ^ ((2 * n + 1) * N)
            + |∑ j ∈ Ico (N + 1) (n + 1), _| * φ ^ ((2 * n + 1) * N) := by ring
      _ ≤ 4 * n * 8 ^ n * φ ^ (5 * n ^ 2 + 2 * n) + 2 * n * 8 ^ n * φ ^ (5 * n ^ 2 + 2 * n) :=
          add_le_add hpart1 hpart2
      _ = 6 * n * 8 ^ n * φ ^ (5 * n ^ 2 + 2 * n) := by ring
      _ ≤ 6 * (n + 1) * 8 ^ n * φ ^ (5 * n ^ 2 + 2 * n) := by gcongr; linarith
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

lemma QzF_conj (n : ℕ) :
    |QzF (qb b2) (b2 * qb b2 ^ n) n| ≤ (n + 1) * (8 ^ n * φ ^ (5 * n ^ 2 + 2 * n)) := by
  have hp := phi_pos
  rw [QzF]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (g := fun _ => 8 ^ n * φ ^ (5 * n ^ 2 + 2 * n)) fun j hj => ?_).trans_eq ?_)
  · rw [abs_mul, abs_pow, abs_zc, ← pow_mul]
    have hj' : j ≤ n := by have := mem_range.mp hj; omega
    exact cancel_pow hj' (by positivity) (alphaF_conj hj')
  · rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

lemma SmF_conj (n : ℕ) : |SmF b2 (qb b2) n| ≤ 3 * n := by
  rw [SmF]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (g := fun _ => (3 : ℝ)) fun l _ => ?_).trans_eq
      (by rw [sum_const, card_range, nsmul_eq_mul]; ring))
  have hx : |b2 * qb b2 ^ l| = φ ^ (2 * l + 1) := abs_zc l
  have hx1 : (8 : ℝ) / 5 ≤ |b2 * qb b2 ^ l| := by
    rw [hx]
    calc (8 : ℝ) / 5 ≤ φ := gr_lo
      _ = φ ^ 1 := (pow_one _).symm
      _ ≤ φ ^ (2 * l + 1) := pow_le_pow_right₀ phi_ge_one (by omega)
  have hden : |b2 * qb b2 ^ l| - 1 ≤ |1 - b2 * qb b2 ^ l| := by
    have := abs_sub_abs_le_abs_sub (b2 * qb b2 ^ l) 1
    rw [abs_one, abs_sub_comm] at this; exact this
  rw [abs_div, div_le_iff₀ (by linarith)]
  linarith

lemma D2F_conj (n : ℕ) : |D2F (qb b2) n| ≤ 2 ^ n * φ ^ (n * (n + 1)) := by
  have := abs_prod_le_pow (range n) (fun k => 1 - qb b2 ^ (k + 1)) φ 2 (fun k => 2 * (k + 1))
    (fun k _ => (fac_sub (by omega)).2)
  rwa [card_range, sum_lin0] at this

lemma sum_odd (a m : ℕ) : ∑ k ∈ range m, (2 * (a + k) + 1) = 2 * a * m + m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; ring

lemma D3F_conj (h : ℕ) : |D3F b2 (qb b2) h (4 * h)| ≤ 2 ^ (4 * h) * φ ^ (15 * h ^ 2) := by
  rw [D3F, prod_Ico_eq_prod_range]
  have := abs_prod_le_pow (range (4 * h - h)) (fun k => 1 - b2 * qb b2 ^ (h + k)) φ 2
    (fun k => 2 * (h + k) + 1) (fun k _ => ?_)
  · rw [card_range, sum_odd] at this
    refine this.trans ?_
    rw [show 4 * h - h = 3 * h by omega, show 2 * h * (3 * h) + (3 * h) ^ 2 = 15 * h ^ 2 by ring]
    have hp := phi_pos
    gcongr
    · norm_num
    · omega
  · have hx : |b2 * qb b2 ^ (h + k)| = φ ^ (2 * (h + k) + 1) := abs_zc _
    rw [← hx, sub_eq_add_neg, ← abs_neg (b2 * qb b2 ^ (h + k))]
    refine abs_one_add_le ?_
    rw [abs_neg, hx]; exact one_le_pow₀ phi_ge_one

lemma conj_bounds (h : ℕ) :
    |AintF b2 (qb b2) (b2 * qb b2 ^ (4 * h)) h (4 * h)|
        ≤ 9 * (4 * h + 1) ^ 2 * 32 ^ (4 * h) * φ ^ (111 * h ^ 2 + 12 * h) ∧
    |BintF b2 (qb b2) (b2 * qb b2 ^ (4 * h)) h (4 * h)|
        ≤ 9 * (4 * h + 1) ^ 2 * 32 ^ (4 * h) * φ ^ (111 * h ^ 2 + 12 * h) := by
  have hp := phi_pos
  have hD2 := D2F_conj (4 * h)
  have hD3 := D3F_conj h
  have hQ := QzF_conj (4 * h)
  have hP := PjF_conj (4 * h)
  have hS := SmF_conj (4 * h)
  have hSne : ∀ l, l < 4 * h → 1 - b2 * qb b2 ^ l ≠ 0 := by
    intro l _ h0
    have hx : |b2 * qb b2 ^ l| = φ ^ (2 * l + 1) := abs_zc l
    have h1 : b2 * qb b2 ^ l = 1 := by linarith
    rw [h1, abs_one] at hx
    have : φ ^ 1 ≤ φ ^ (2 * l + 1) := pow_le_pow_right₀ phi_ge_one (by omega)
    rw [pow_one] at this
    linarith [gr_lo]
  have hCne : ∀ k, k < 4 * h → 1 - qb b2 ^ (k + 1) ≠ 0 := fun k _ h0 => by
    have := (fac_sub (show 0 < k + 1 by omega)).1
    have h2 := two_le_phi_pow (show 0 < k + 1 by omega)
    rw [h0, abs_zero] at this
    linarith
  have hB := BintF_eq (b := b2) (q := qb b2) (b2 * qb b2 ^ (4 * h)) rfl (h := h) rfl hSne hCne
  obtain ⟨n, hn⟩ : ∃ n, n = 4 * h := ⟨_, rfl⟩
  rw [← hn] at hD2 hD3 hQ hP hS hB ⊢
  obtain ⟨z, hz⟩ : ∃ z, z = b2 * qb b2 ^ n := ⟨_, rfl⟩
  rw [← hz] at hQ hP hB ⊢
  have hE : φ ^ (111 * h ^ 2 + 12 * h)
      = φ ^ (n * (n + 1)) * φ ^ (15 * h ^ 2) * φ ^ (5 * n ^ 2 + 2 * n) := by
    rw [← pow_add, ← pow_add]; congr 1; rw [hn]; ring
  have h32 : (32 : ℝ) ^ n = 2 ^ n * 2 ^ n * 8 ^ n := by rw [← mul_pow, ← mul_pow]; norm_num
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hDD : |D2F (qb b2) n| * |D3F b2 (qb b2) h n|
      ≤ (2 ^ n * φ ^ (n * (n + 1))) * (2 ^ n * φ ^ (15 * h ^ 2)) :=
    mul_le_mul hD2 hD3 (abs_nonneg _) (by positivity)
  have hcast : ((4 : ℝ) * h + 1) = (n : ℝ) + 1 := by rw [hn]; push_cast; ring
  rw [hcast, hE, h32]
  constructor
  · rw [AintF, abs_mul, abs_mul]
    calc |D2F (qb b2) n| * |D3F b2 (qb b2) h n| * |QzF (qb b2) z n|
        ≤ (2 ^ n * φ ^ (n * (n + 1))) * (2 ^ n * φ ^ (15 * h ^ 2))
            * ((n + 1) * (8 ^ n * φ ^ (5 * n ^ 2 + 2 * n))) :=
          mul_le_mul hDD hQ (abs_nonneg _) (by positivity)
      _ = 1 * (n + 1) * (2 ^ n * 2 ^ n * 8 ^ n)
            * (φ ^ (n * (n + 1)) * φ ^ (15 * h ^ 2) * φ ^ (5 * n ^ 2 + 2 * n)) := by ring
      _ ≤ 9 * (n + 1) ^ 2 * (2 ^ n * 2 ^ n * 8 ^ n)
            * (φ ^ (n * (n + 1)) * φ ^ (15 * h ^ 2) * φ ^ (5 * n ^ 2 + 2 * n)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (by positivity)
          nlinarith
  · rw [hB, abs_mul, abs_mul]
    have hQS : |QzF (qb b2) z n * SmF b2 (qb b2) n + PjF (qb b2) z n|
        ≤ (n + 1) * (8 ^ n * φ ^ (5 * n ^ 2 + 2 * n)) * (3 * n)
          + 6 * (n + 1) ^ 2 * 8 ^ n * φ ^ (5 * n ^ 2 + 2 * n) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ hP)
      rw [abs_mul]
      exact mul_le_mul hQ hS (abs_nonneg _) (by positivity)
    calc |D2F (qb b2) n| * |D3F b2 (qb b2) h n|
            * |QzF (qb b2) z n * SmF b2 (qb b2) n + PjF (qb b2) z n|
        ≤ (2 ^ n * φ ^ (n * (n + 1))) * (2 ^ n * φ ^ (15 * h ^ 2))
            * ((n + 1) * (8 ^ n * φ ^ (5 * n ^ 2 + 2 * n)) * (3 * n)
              + 6 * (n + 1) ^ 2 * 8 ^ n * φ ^ (5 * n ^ 2 + 2 * n)) :=
          mul_le_mul hDD hQS (abs_nonneg _) (by positivity)
      _ = ((n + 1) * (9 * n + 6)) * (2 ^ n * 2 ^ n * 8 ^ n)
            * (φ ^ (n * (n + 1)) * φ ^ (15 * h ^ 2) * φ ^ (5 * n ^ 2 + 2 * n)) := by ring
      _ ≤ 9 * (n + 1) ^ 2 * (2 ^ n * 2 ^ n * 8 ^ n)
            * (φ ^ (n * (n + 1)) * φ ^ (15 * h ^ 2) * φ ^ (5 * n ^ 2 + 2 * n)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (by positivity)
          nlinarith

/-! ### The final contradiction -/

lemma pair_z (n : ℕ) : IsPair (b1 * qb b1 ^ n) (b2 * qb b2 ^ n) := pair_b.mul (pair_q.pow n)

lemma final_small (W : ℝ) (hW : 0 ≤ W) : ∃ h : ℕ, 1 ≤ h ∧
    W * (2 ^ (5 * (4 * h) + 2) * b1 ^ (7 * (4 * h) ^ 2 + 5 * (4 * h) + 1))
      * (9 * (4 * (h : ℝ) + 1) ^ 2 * 32 ^ (4 * h) * φ ^ (111 * h ^ 2 + 12 * h)) < 1 := by
  obtain ⟨h0, hh0⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 ^ 61 by positivity)
    (show (5 / 8 : ℝ) < 1 by norm_num)
  obtain ⟨h1, hh1⟩ := pow_unbounded_of_one_lt (36 * W) (one_lt_two (α := ℝ))
  refine ⟨max (max h0 h1) 1, le_max_right _ _, ?_⟩
  obtain ⟨h, hdef⟩ : ∃ h, h = max (max h0 h1) 1 := ⟨_, rfl⟩
  rw [← hdef]
  have hh0' : h0 ≤ h := by rw [hdef]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hh1' : h1 ≤ h := by rw [hdef]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hb0 : 0 < b1 := by linarith [b1_lo]
  have hp := phi_pos
  have hX : (5 / 8 : ℝ) ^ h < 1 / 2 ^ 61 :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hh0') hh0
  have hWh : 36 * W < 2 ^ h := lt_of_lt_of_le hh1 (pow_le_pow_right₀ (by norm_num) hh1')
  have hA : b1 ^ (7 * (4 * h) ^ 2 + 5 * (4 * h) + 1) * φ ^ (111 * h ^ 2 + 12 * h)
      ≤ 2 ^ (12 * h) * ((5 / 8 : ℝ) ^ h) ^ h := by
    have h1 : b1 ^ (7 * (4 * h) ^ 2 + 5 * (4 * h) + 1) ≤ b1 ^ (111 * h ^ 2 + h * h) :=
      pow_le_pow_of_le_one hb0.le (by linarith [b1_hi]) (by nlinarith)
    have h2 : b1 ^ (111 * h ^ 2) * φ ^ (111 * h ^ 2) = 1 := by
      rw [← mul_pow, b1_mul_phi, one_pow]
    have h3 : φ ^ (12 * h) ≤ 2 ^ (12 * h) :=
      pow_le_pow_left₀ hp.le Real.goldenRatio_lt_two.le _
    have h4 : b1 ^ (h * h) ≤ ((5 / 8 : ℝ) ^ h) ^ h := by
      rw [← pow_mul]; exact pow_le_pow_left₀ hb0.le b1_hi.le _
    calc b1 ^ (7 * (4 * h) ^ 2 + 5 * (4 * h) + 1) * φ ^ (111 * h ^ 2 + 12 * h)
        ≤ b1 ^ (111 * h ^ 2 + h * h) * φ ^ (111 * h ^ 2 + 12 * h) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (b1 ^ (111 * h ^ 2) * φ ^ (111 * h ^ 2)) * (φ ^ (12 * h) * b1 ^ (h * h)) := by
          rw [pow_add, pow_add]; ring
      _ = φ ^ (12 * h) * b1 ^ (h * h) := by rw [h2, one_mul]
      _ ≤ 2 ^ (12 * h) * ((5 / 8 : ℝ) ^ h) ^ h :=
          mul_le_mul h3 h4 (by positivity) (by positivity)
  have hBn : (4 * (h : ℝ) + 1) ^ 2 ≤ 2 ^ (8 * h) := by
    have h1 : 4 * h + 1 ≤ 2 ^ (4 * h) := Nat.lt_two_pow_self
    have h2 : (4 * (h : ℝ) + 1) ≤ 2 ^ (4 * h) := by exact_mod_cast h1
    calc (4 * (h : ℝ) + 1) ^ 2 ≤ (2 ^ (4 * h)) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = 2 ^ (8 * h) := by rw [← pow_mul]; congr 1; ring
  have hX2 : (2 : ℝ) ^ 60 * (5 / 8) ^ h ≤ 1 / 2 := by
    calc (2 : ℝ) ^ 60 * (5 / 8) ^ h ≤ 2 ^ 60 * (1 / 2 ^ 61) :=
          mul_le_mul_of_nonneg_left hX.le (by positivity)
      _ = 1 / 2 := by norm_num
  have e1 : (2 : ℝ) ^ (5 * (4 * h) + 2) = 4 * (2 ^ h) ^ 20 := by
    rw [show 5 * (4 * h) + 2 = h * 20 + 2 by ring, pow_add, pow_mul]; norm_num; ring
  have e2 : (2 : ℝ) ^ (8 * h) = (2 ^ h) ^ 8 := by rw [← pow_mul, mul_comm]
  have e3 : (32 : ℝ) ^ (4 * h) = (2 ^ h) ^ 20 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, ← pow_mul, ← pow_mul]; congr 1; ring
  have e4 : (2 : ℝ) ^ (12 * h) = (2 ^ h) ^ 12 := by rw [← pow_mul, mul_comm]
  have e5 : ((2 : ℝ) ^ 60 * (5 / 8) ^ h) ^ h = (2 ^ h) ^ 60 * ((5 / 8 : ℝ) ^ h) ^ h := by
    rw [mul_pow, ← pow_mul, ← pow_mul 2 h 60, mul_comm 60 h]
  have hXnn : (0 : ℝ) ≤ (5 / 8) ^ h := by positivity
  calc W * (2 ^ (5 * (4 * h) + 2) * b1 ^ (7 * (4 * h) ^ 2 + 5 * (4 * h) + 1))
        * (9 * (4 * (h : ℝ) + 1) ^ 2 * 32 ^ (4 * h) * φ ^ (111 * h ^ 2 + 12 * h))
      = W * 2 ^ (5 * (4 * h) + 2) * 9 * 32 ^ (4 * h) * ((4 * (h : ℝ) + 1) ^ 2
          * (b1 ^ (7 * (4 * h) ^ 2 + 5 * (4 * h) + 1) * φ ^ (111 * h ^ 2 + 12 * h))) := by ring
    _ ≤ W * 2 ^ (5 * (4 * h) + 2) * 9 * 32 ^ (4 * h) * (2 ^ (8 * h)
          * (2 ^ (12 * h) * ((5 / 8 : ℝ) ^ h) ^ h)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hBn hA (by positivity) (by positivity))
          (by positivity)
    _ = 36 * W * ((2 : ℝ) ^ 60 * (5 / 8) ^ h) ^ h := by rw [e1, e2, e3, e4, e5]; ring
    _ ≤ 36 * W * (1 / 2) ^ h :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hX2 h) (by positivity)
    _ < 2 ^ h * (1 / 2) ^ h := mul_lt_mul_of_pos_right hWh (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

lemma main_irr :
    Irrational (∑' k : ℕ, (1 : ℝ) / (Nat.fib (k + 4) : ℝ)) := by
  rintro ⟨r, hr⟩
  obtain ⟨u, v, hv, huv⟩ : ∃ u v : ℤ, (0 : ℝ) < v ∧ (v : ℝ) * Real.sqrt 5 * TzF (qb b1) b1 = u := by
    refine ⟨(5 / 2 + r : ℚ).num, (5 / 2 + r : ℚ).den, ?_, ?_⟩
    · exact_mod_cast (5 / 2 + r : ℚ).den_pos
    · have h1 : Real.sqrt 5 * TzF (qb b1) b1 = ((5 / 2 + r : ℚ) : ℝ) := by
        rw [TzF_b1, ← hr]; push_cast; ring
      have hd : ((5 / 2 + r : ℚ).den : ℝ) ≠ 0 := by
        exact_mod_cast (5 / 2 + r : ℚ).den_pos.ne'
      rw [mul_assoc, h1, Rat.cast_def]
      push_cast
      field_simp
  obtain ⟨h, hh, hsmall⟩ :=
    final_small ((v : ℝ) * Real.sqrt 5 * (|(u : ℝ)| + v * Real.sqrt 5)) (by positivity)
  obtain ⟨hne, hle⟩ := real_form h hh
  obtain ⟨hA', hB'⟩ := conj_bounds h
  have hpA := pair_AintF pair_b pair_q (pair_z (4 * h)) h (4 * h)
  have hpB := pair_BintF pair_b pair_q (pair_z (4 * h)) h (4 * h)
  obtain ⟨A, hAd⟩ : ∃ A, A = AintF b1 (qb b1) (b1 * qb b1 ^ (4 * h)) h (4 * h) := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B, B = BintF b1 (qb b1) (b1 * qb b1 ^ (4 * h)) h (4 * h) := ⟨_, rfl⟩
  obtain ⟨A', hAd'⟩ : ∃ A', A' = AintF b2 (qb b2) (b2 * qb b2 ^ (4 * h)) h (4 * h) := ⟨_, rfl⟩
  obtain ⟨B', hBd'⟩ : ∃ B', B' = BintF b2 (qb b2) (b2 * qb b2 ^ (4 * h)) h (4 * h) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = TzF (qb b1) b1 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 9 * (4 * (h : ℝ) + 1) ^ 2 * 32 ^ (4 * h) * φ ^ (111 * h ^ 2 + 12 * h) :=
    ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (2 : ℝ) ^ (5 * (4 * h) + 2) * b1 ^ (7 * (4 * h) ^ 2 + 5 * (4 * h) + 1) :=
    ⟨_, rfl⟩
  rw [← hAd, ← hBd, ← hθ] at hne hle
  rw [← hR] at hle
  rw [← hAd', ← hM] at hA'
  rw [← hBd', ← hM] at hB'
  rw [← hAd, ← hAd'] at hpA
  rw [← hBd, ← hBd'] at hpB
  rw [← hθ] at huv
  rw [← hR, ← hM] at hsmall
  have hs5 : (0 : ℝ) < Real.sqrt 5 := by positivity
  have hv5 : (0 : ℝ) < (v : ℝ) * Real.sqrt 5 := mul_pos hv hs5
  have hMnn : 0 ≤ M := (abs_nonneg _).trans hA'
  have hRnn : 0 ≤ R := (abs_nonneg _).trans hle
  have hx : A * u - B * ((v : ℝ) * Real.sqrt 5) = (v : ℝ) * Real.sqrt 5 * (A * θ - B) := by
    rw [← huv]; ring
  have hpair_v5 : IsPair ((v : ℝ) * Real.sqrt 5) ((v : ℝ) * (-Real.sqrt 5)) :=
    (IsPair.int v).mul pair_sqrt5
  have hpair : IsPair (A * u - B * ((v : ℝ) * Real.sqrt 5))
      (A' * u - B' * ((v : ℝ) * (-Real.sqrt 5))) :=
    (hpA.mul (IsPair.int u)).sub (hpB.mul hpair_v5)
  have hnorm := hpair.norm (by rw [hx]; exact mul_ne_zero hv5.ne' hne)
  have hy : |A' * u - B' * ((v : ℝ) * (-Real.sqrt 5))| ≤ M * (|(u : ℝ)| + v * Real.sqrt 5) := by
    calc |A' * u - B' * ((v : ℝ) * (-Real.sqrt 5))|
        ≤ |A' * u| + |B' * ((v : ℝ) * (-Real.sqrt 5))| := abs_sub _ _
      _ = |A'| * |(u : ℝ)| + |B'| * ((v : ℝ) * Real.sqrt 5) := by
          rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hs5, abs_of_pos hv]
      _ ≤ M * |(u : ℝ)| + M * ((v : ℝ) * Real.sqrt 5) :=
          add_le_add (mul_le_mul_of_nonneg_right hA' (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hB' hv5.le)
      _ = M * (|(u : ℝ)| + v * Real.sqrt 5) := by ring
  have hfin : |(A * u - B * ((v : ℝ) * Real.sqrt 5))
        * (A' * u - B' * ((v : ℝ) * (-Real.sqrt 5)))|
      ≤ (v : ℝ) * Real.sqrt 5 * (|(u : ℝ)| + v * Real.sqrt 5) * R * M := by
    rw [abs_mul, hx, abs_mul, abs_of_pos hv5]
    calc (v : ℝ) * Real.sqrt 5 * |A * θ - B| * |A' * u - B' * ((v : ℝ) * (-Real.sqrt 5))|
        ≤ (v : ℝ) * Real.sqrt 5 * R * (M * (|(u : ℝ)| + v * Real.sqrt 5)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hle hv5.le) hy (abs_nonneg _)
            (mul_nonneg hv5.le hRnn)
      _ = (v : ℝ) * Real.sqrt 5 * (|(u : ℝ)| + v * Real.sqrt 5) * R * M := by ring
  linarith

end OMA.FibIrr

theorem OMA.solution : OMA.R_oeis_a228041_R1.H1 := OMA.FibIrr.main_irr
