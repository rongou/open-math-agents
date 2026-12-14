import OMAStatements.S_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree
import Mathlib

-- Reduction opg-bounding-the-chromatic-number-of-triangle-free-graphs-with-fixed-maximum-degree.R2
-- Credit: @Ethant35

/-!
# Triangle-free coloring by conditional occupancy

The target holds for maximum degree at most 5, at least 93, or equal
to 91. Only the even regular cases from 6 through 92 are needed.
The stronger rounding of Reed holds from 144. The high-degree bound also
allows arbitrary lists and a separate matching of colors along each edge.

The starting point is the counting approach of Kang and Rosenfeld,
arXiv:2309.10876. The induction here propagates a weighted bound on
inverse list size. The exceptional price for a singleton list is paid
using negative dependence of missing colors in an independent
neighborhood. All numerical estimates are proved in real arithmetic.

For small degrees we give a vacancy-rotation proof of the triangle-free
case of Brooks. Doubling with a partial matching gives regularity.
-/

namespace OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R2

open Finset Function SimpleGraph
noncomputable section

variable {V C : Type} [DecidableEq V]

/-- Interchange the color at one coordinate with a spare color from
its list. This involution is the only change of variables needed. -/
lemma swap_sum (A : Finset (V → C)) (u : V) (L : (V → C) → Finset C)
    (hmem : ∀ f ∈ A, f u ∈ L f)
    (hupd : ∀ f ∈ A, ∀ c ∈ L f, update f u c ∈ A)
    (hL : ∀ (f : V → C) (c : C), L (update f u c) = L f)
    (F : (V → C) → C → ℝ) :
    (∑ f ∈ A, ∑ c ∈ L f, F f c) =
      ∑ f ∈ A, ∑ c ∈ L f, F (update f u c) (f u) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  let swap (p : Σ _ : V → C, C) : Σ _ : V → C, C :=
    ⟨update p.1 u p.2, p.1 u⟩
  have hm (p : Σ _ : V → C, C) (hp : p ∈ A.sigma L) : swap p ∈ A.sigma L := by
    obtain ⟨hf, hc⟩ := mem_sigma.mp hp
    exact mem_sigma.mpr ⟨hupd _ hf _ hc, by dsimp [swap]; rw [hL]; exact hmem _ hf⟩
  have hi (p : Σ _ : V → C, C) : swap (swap p) = p := by
    simp [swap]
  refine Finset.sum_bij' (fun p _ => swap p) (fun p _ => swap p) hm hm
    (fun p _ => hi p) (fun p _ => hi p) ?_
  intro p _
  simp [swap]

variable [DecidableEq C]

/-- The marginal probability of a color at u is its reciprocal list
size averaged over colorings where it is available. The weight W may
depend on all coordinates other than u. -/
lemma weighted_one (A : Finset (V → C)) (u : V) (L : (V → C) → Finset C)
    (hmem : ∀ f ∈ A, f u ∈ L f)
    (hupd : ∀ f ∈ A, ∀ c ∈ L f, update f u c ∈ A)
    (hL : ∀ (f : V → C) (c : C), L (update f u c) = L f)
    (W : (V → C) → ℝ) (hW : ∀ f c, W (update f u c) = W f) (a : C) :
    (∑ f ∈ A, (if f u = a then W f else 0)) =
      ∑ f ∈ A, (if a ∈ L f then ((L f).card : ℝ)⁻¹ * W f else 0) := by
  let F (f : V → C) (_ : C) := if f u = a then ((L f).card : ℝ)⁻¹ * W f else 0
  calc
    _ = ∑ f ∈ A, ∑ c ∈ L f, F f c := by
      refine sum_congr rfl fun f hf => ?_
      have hp : 0 < ((L f).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨f u, hmem _ hf⟩
      simp only [F, sum_const, nsmul_eq_mul]
      split
      · field_simp
      · rw [mul_zero]
    _ = _ := by
      rw [swap_sum A u L hmem hupd hL F]
      refine sum_congr rfl fun f _ => ?_
      simp only [F, update_self, hL, hW, Finset.sum_ite_eq']


/-- Average over an independent set one coordinate at a time.
Each vertex in N can choose any color on its list without changing
the lists at the other vertices of N. -/
lemma resample (A : Finset (V → C)) (N : Finset V) (L : (V → C) → V → Finset C)
    (hmem : ∀ f ∈ A, ∀ u ∈ N, f u ∈ L f u)
    (hupd : ∀ f ∈ A, ∀ u ∈ N, ∀ c ∈ L f u, update f u c ∈ A)
    (hL : ∀ u ∈ N, ∀ w ∈ N, ∀ f c, L (update f u c) w = L f w)
    (a : V → C) :
    (∑ f ∈ A, ∏ u ∈ N, (if f u ≠ a u then (1 : ℝ) else 0)) =
    ∑ f ∈ A, ∏ u ∈ N, (1 - if a u ∈ L f u then ((L f u).card : ℝ)⁻¹ else 0) := by
  let p (f : V → C) (u : V) := if a u ∈ L f u then ((L f u).card : ℝ)⁻¹ else 0
  have aux (M : Finset V) (hs : M ⊆ N) (W : (V → C) → ℝ)
      (hW : ∀ u ∈ M, ∀ f c, W (update f u c) = W f) :
      (∑ f ∈ A, W f * ∏ u ∈ M, (if f u ≠ a u then (1 : ℝ) else 0)) =
      ∑ f ∈ A, W f * ∏ u ∈ M, (1 - p f u) := by
    induction M using Finset.induction_on generalizing W with
    | empty => simp
    | @insert u M hu ih =>
      have huN := hs (mem_insert_self u M)
      have hMN : M ⊆ N := fun _ h => hs (mem_insert_of_mem h)
      let Z (f : V → C) := W f * ∏ w ∈ M, (if f w ≠ a w then (1 : ℝ) else 0)
      have hZ (f : V → C) (c : C) : Z (update f u c) = Z f := by
        dsimp only [Z]
        rw [hW u (mem_insert_self _ _)]
        congr 1
        apply prod_congr rfl
        intro w hw
        rw [update_of_ne (show w ≠ u from fun e => hu (e ▸ hw))]
      have hone := weighted_one A u (fun f => L f u) (fun f hf => hmem f hf u huN)
        (fun f hf => hupd f hf u huN) (hL u huN u huN) Z hZ (a u)
      let W' (f : V → C) := W f * (1 - p f u)
      have hw' (w : V) (hw : w ∈ M) (f : V → C) (c : C) : W' (update f w c) = W' f := by
        dsimp only [W', p]
        rw [hW w (mem_insert_of_mem hw), hL w (hMN hw) u huN]
      calc
        _ = (∑ f ∈ A, Z f) - ∑ f ∈ A, (if f u = a u then Z f else 0) := by
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun f _ => ?_
          rw [prod_insert hu]
          by_cases e : f u = a u <;> simp [Z, e]
        _ = ∑ f ∈ A, W' f * ∏ w ∈ M, (if f w ≠ a w then (1 : ℝ) else 0) := by
          rw [hone, ← sum_sub_distrib]
          refine sum_congr rfl fun f _ => ?_
          dsimp [Z, W', p]
          split <;> ring
        _ = _ := by
          rw [ih hMN W' hw']
          refine sum_congr rfl fun f _ => ?_
          rw [prod_insert hu, ← mul_assoc]
  simpa only [one_mul] using aux N (Subset.refl N) (fun _ => 1) (fun _ _ _ _ => rfl)


/-- If changing a coordinate to its distinguished color can only
decrease the weight, avoiding all the distinguished colors has at
least the product expectation. -/
lemma avoid_weight (A : Finset (V → C)) (N : Finset V) (L : (V → C) → V → Finset C)
    (hmem : ∀ f ∈ A, ∀ u ∈ N, f u ∈ L f u)
    (hupd : ∀ f ∈ A, ∀ u ∈ N, ∀ c ∈ L f u, update f u c ∈ A)
    (hL : ∀ u ∈ N, ∀ w ∈ N, ∀ f c, L (update f u c) w = L f w)
    (a : V → C) (W : (V → C) → ℝ)
    (hW : ∀ u ∈ N, ∀ f, W (update f u (a u)) ≤ W f) :
    (∑ f ∈ A, W f * ∏ u ∈ N, (1 - if a u ∈ L f u then ((L f u).card : ℝ)⁻¹ else 0)) ≤
    ∑ f ∈ A, W f * ∏ u ∈ N, (if f u ≠ a u then (1 : ℝ) else 0) := by
  let p (f : V → C) (u : V) := if a u ∈ L f u then ((L f u).card : ℝ)⁻¹ else 0
  have hle (f : V → C) (u : V) : p f u ≤ 1 := by
    dsimp only [p]
    split
    next h =>
      have h1 : (1 : ℝ) ≤ (L f u).card := by exact_mod_cast card_pos.mpr ⟨_, h⟩
      exact inv_le_one_of_one_le₀ h1
    · norm_num
  have aux (M : Finset V) (hs : M ⊆ N) (Z : (V → C) → ℝ)
      (hZ : ∀ u ∈ M, ∀ f, Z (update f u (a u)) ≤ Z f) :
      (∑ f ∈ A, Z f * ∏ u ∈ M, (1 - p f u)) ≤
      ∑ f ∈ A, Z f * ∏ u ∈ M, (if f u ≠ a u then (1 : ℝ) else 0) := by
    induction M using Finset.induction_on generalizing Z with
    | empty => simp
    | @insert u M hu ih =>
      have huN := hs (mem_insert_self u M)
      have hMN : M ⊆ N := fun _ h => hs (mem_insert_of_mem h)
      let Y (f : V → C) := Z f * ∏ w ∈ M, (if f w ≠ a w then (1 : ℝ) else 0)
      have hY (f : V → C) : Y (update f u (a u)) ≤ Y f := by
        have he : (∏ w ∈ M, (if update f u (a u) w ≠ a w then (1 : ℝ) else 0)) =
            ∏ w ∈ M, (if f w ≠ a w then (1 : ℝ) else 0) := by
          refine prod_congr rfl fun w hw => ?_
          rw [update_of_ne (show w ≠ u from fun e => hu (e ▸ hw))]
        dsimp only [Y]
        rw [he]
        exact mul_le_mul_of_nonneg_right (hZ u (mem_insert_self _ _) f)
          (prod_nonneg (fun _ _ => by split <;> norm_num))
      have hone := weighted_one A u (fun f => L f u) (fun f hf => hmem f hf u huN)
        (fun f hf => hupd f hf u huN) (hL u huN u huN)
        (fun f => Y (update f u (a u))) (fun f c => by rw [update_idem]) (a u)
      have hhit : (∑ f ∈ A, (if f u = a u then Y f else 0)) ≤ ∑ f ∈ A, p f u * Y f := by
        calc
          _ = ∑ f ∈ A, (if f u = a u then Y (update f u (a u)) else 0) := by
            refine sum_congr rfl fun f _ => ?_
            split
            next h => rw [← h, update_eq_self]
            · rfl
          _ ≤ _ := by
            rw [hone]
            refine sum_le_sum fun f _ => ?_
            dsimp only [p]
            split
            · exact mul_le_mul_of_nonneg_left (hY f) (by positivity)
            · rw [zero_mul]
      let Z' (f : V → C) := Z f * (1 - p f u)
      have hz' (w : V) (hw : w ∈ M) (f : V → C) : Z' (update f w (a w)) ≤ Z' f := by
        have he : p (update f w (a w)) u = p f u := by
          dsimp only [p]; rw [hL w (hMN hw) u huN]
        dsimp only [Z']
        rw [he]
        exact mul_le_mul_of_nonneg_right (hZ w (mem_insert_of_mem hw) f)
          (sub_nonneg.mpr (hle f u))
      calc
        _ = ∑ f ∈ A, Z' f * ∏ w ∈ M, (1 - p f w) := by
          refine sum_congr rfl fun f _ => ?_
          rw [prod_insert hu, ← mul_assoc]
        _ ≤ _ := (ih hMN Z' hz').trans (by
          calc
            _ = (∑ f ∈ A, Y f) - ∑ f ∈ A, p f u * Y f := by
              rw [← sum_sub_distrib]
              refine sum_congr rfl fun f _ => ?_
              dsimp only [Y, Z']
              ring
            _ ≤ _ := (sub_le_sub_left hhit _).trans_eq (by
              rw [← sum_sub_distrib]
              refine sum_congr rfl fun f _ => ?_
              rw [prod_insert hu]
              by_cases h : f u = a u <;> simp [Y, h]))
  exact aux N (Subset.refl N) W hW


/-- Negative dependence for the empty colors of an independent
neighborhood. The weight X can depend on the configuration outside N.
Conditional on the lists, the generating function at 0 ≤ z ≤ 1 is
bounded above by that of independent empty-color indicators. -/
lemma occupancy (A : Finset (V → C)) (N : Finset V) (B : Finset C)
    (L : (V → C) → V → Finset C) (a : V → C → C) (ha : ∀ u, Injective (a u))
    (hmem : ∀ f ∈ A, ∀ u ∈ N, f u ∈ L f u)
    (hupd : ∀ f ∈ A, ∀ u ∈ N, ∀ c ∈ L f u, update f u c ∈ A)
    (hL : ∀ u ∈ N, ∀ w ∈ N, ∀ f c, L (update f u c) w = L f w)
    (P : (V → C) → C → ℝ)
    (hP : ∀ f c, P f c = ∏ u ∈ N,
      (1 - if a u c ∈ L f u then ((L f u).card : ℝ)⁻¹ else 0))
    (X : (V → C) → ℝ) (hX : ∀ f, 0 ≤ X f)
    (hXi : ∀ u ∈ N, ∀ f c, X (update f u c) = X f)
    (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑ f ∈ A, X f * z ^ (B.filter fun c => ∀ u ∈ N, f u ≠ a u c).card) ≤
      ∑ f ∈ A, X f * Real.exp ((z-1) * ∑ c ∈ B, P f c) := by
  let D (f : V → C) (c : C) : ℝ := if ∀ u ∈ N, f u ≠ a u c then z else 1
  let R (f : V → C) (c : C) : ℝ := 1 - (1-z) * P f c
  have hD (f : V → C) (c : C) : 0 ≤ D f c := by
    dsimp only [D]; split <;> linarith
  have hR (f : V → C) (c : C) : 0 ≤ R f c := by
    have hh : P f c ≤ 1 := by
      rw [hP]
      apply Finset.prod_le_one
      · intro u _
        split
        next hu =>
          have h1 : (1 : ℝ) ≤ (L f u).card := by exact_mod_cast card_pos.mpr ⟨_, hu⟩
          exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)
        · norm_num
      · intro _ _
        split <;> simp
    dsimp only [R]
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 1-z by linarith)]
  have hPi (u : V) (hu : u ∈ N) (f : V → C) (d c : C) : P (update f u d) c = P f c := by
    rw [hP, hP]
    refine prod_congr rfl fun w hw => ?_
    rw [hL u hu w hw]
  have aux (M : Finset C) (Y : (V → C) → ℝ) (hY : ∀ f, 0 ≤ Y f)
      (hYi : ∀ u ∈ N, ∀ f c, Y (update f u c) = Y f) :
      (∑ f ∈ A, Y f * ∏ c ∈ M, D f c) ≤ ∑ f ∈ A, Y f * ∏ c ∈ M, R f c := by
    induction M using Finset.induction_on generalizing Y with
    | empty => simp
    | @insert c M hc ih =>
      let W (f : V → C) := Y f * ∏ d ∈ M, D f d
      have hw (u : V) (hu : u ∈ N) (f : V → C) : W (update f u (a u c)) ≤ W f := by
        dsimp only [W]
        rw [hYi u hu]
        apply mul_le_mul_of_nonneg_left _ (hY f)
        apply Finset.prod_le_prod (fun _ _ => hD _ _)
        intro d hd
        have himp : (∀ v ∈ N, f v ≠ a v d) → ∀ v ∈ N, update f u (a u c) v ≠ a v d := by
          intro h v hv
          by_cases he : v = u
          · subst v
            rw [update_self]
            exact fun h' => hc ((ha u h').symm ▸ hd)
          · rw [update_of_ne he]
            exact h v hv
        dsimp only [D]
        split_ifs <;> first | exact le_rfl | exact hz1 | contradiction | grind
      have hlo := avoid_weight A N L hmem hupd hL (fun u => a u c) W hw
      have hlo' : (∑ f ∈ A, W f * P f c) ≤
          ∑ f ∈ A, W f * (if ∀ u ∈ N, f u ≠ a u c then 1 else 0) := by
        simp_rw [hP]
        simpa only [Finset.prod_boole] using hlo
      let Z (f : V → C) := Y f * R f c
      have hi (u : V) (hu : u ∈ N) (f : V → C) (d : C) :
          Z (update f u d) = Z f := by
        dsimp only [Z, R]; rw [hYi u hu, hPi u hu]
      calc
        _ = (∑ f ∈ A, W f) - (1-z) *
              (∑ f ∈ A, W f * (if ∀ u ∈ N, f u ≠ a u c then 1 else 0)) := by
          rw [mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun f _ => ?_
          rw [prod_insert hc]
          dsimp only [W, D]
          split <;> ring
        _ ≤ (∑ f ∈ A, W f) - (1-z) * (∑ f ∈ A, W f * P f c) :=
          sub_le_sub_left (mul_le_mul_of_nonneg_left hlo' (sub_nonneg.mpr hz1)) _
        _ = ∑ f ∈ A, Z f * ∏ d ∈ M, D f d := by
          rw [mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun f _ => ?_
          dsimp only [W, Z, R]
          ring
        _ ≤ _ := (ih Z (fun f => mul_nonneg (hY f) (hR f c)) hi).trans_eq (by
          refine sum_congr rfl fun f _ => ?_
          rw [prod_insert hc, ← mul_assoc])
  calc
    _ = ∑ f ∈ A, X f * ∏ c ∈ B, D f c := by
      refine sum_congr rfl fun f _ => ?_
      dsimp only [D]
      rw [← Finset.prod_filter, prod_const]
    _ ≤ _ := (aux B X hX hXi).trans (by
      refine sum_le_sum fun f _ => ?_
      apply mul_le_mul_of_nonneg_left _ (hX f)
      rw [mul_sum, Real.exp_sum]
      apply Finset.prod_le_prod (fun c _ => hR f c)
      intro c _
      dsimp only [R]
      linarith [Real.add_one_le_exp ((z-1) * P f c)])


section Scores
variable (R : ℕ → ℝ) (hR : ∀ n, R n =
  min 3 (min (0.6 + 4.8 * (0.5 : ℝ)^n) (0.6 + 9.6 * (0.25 : ℝ)^n)))

include hR in
lemma score_floor (n : ℕ) : 0.6 ≤ R n := by
  rw [hR]
  exact le_min (by norm_num) (le_min (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity)))

include hR in
lemma score_factor (n : ℕ) (hn : 2 ≤ n) :
    let p := (n : ℝ)⁻¹
    Real.exp (-(p + R n * p^2)) ≤ 1 - p := by
  intro p
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  by_cases hn6 : n < 6
  · have hn0 : 0 ≤ p := by dsimp [p]; positivity
    have hn1 : p ≤ 1 := by
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ n by omega))
    have hs : 0 ≤ R n := by linarith [score_floor R hR n]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Real.sum_le_exp_of_nonneg (show 0 ≤ p + R n * p^2 by positivity) 6)
      (sub_nonneg.mpr hn1))
    rw [hR]
    dsimp only [p]
    interval_cases n <;> norm_num [Finset.sum_range_succ, Nat.factorial, min_def]
  have hn' : 6 ≤ (n : ℝ) := by exact_mod_cast (show 6 ≤ n by omega)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hs : p ≤ 1/6 := by
    dsimp only [p]
    rw [inv_eq_one_div, one_div_le_one_div (by linarith : (0 : ℝ) < n) (by norm_num)]
    exact hn'
  have hsq : p^2 ≤ 1/36 := by nlinarith
  have hcube : p^3 ≤ 1/216 := by
    nlinarith [mul_le_mul_of_nonneg_left hsq hp]
  have hw : 0 ≤ 1 - 5*p - 3*p^2 - 3*p^3 := by linarith
  have he : (1+p+p^2/2) * (1 + 0.6*p^2) ≤ Real.exp (p + R n*p^2) := by
    rw [Real.exp_add]
    apply mul_le_mul (Real.quadratic_le_exp_of_nonneg hp) _ (by positivity) (Real.exp_pos _).le
    apply le_trans _ (Real.add_one_le_exp _)
    linarith [mul_le_mul_of_nonneg_right (score_floor R hR n) (sq_nonneg p)]
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1-p))
  nlinarith [mul_nonneg (sq_nonneg p) hw]

include hR in
lemma score_tangent {I : Type} (N : Finset I) (p : I → ℝ) (l : I → ℕ) (t : ℝ)
    (ht : t ≤ 3) (hp : ∀ i ∈ N, 0 < l i ∧ (p i = 0 ∨ p i = (l i : ℝ)⁻¹)) :
    1 + t - (∑ i ∈ N, (p i + R (l i) * (p i)^2)) ≤
      Real.exp t * ∏ i ∈ N, (1 - p i) := by
  have hn (j : I) (hj : j ∈ N) : 0 ≤ p j + R (l j)*(p j)^2 := by
    have hp' : 0 ≤ p j := by
      rcases (hp j hj).2 with h|h
      · exact h.ge
      · rw [h]; positivity
    have hR' : 0 ≤ R (l j) := by linarith [score_floor R hR (l j)]
    positivity
  by_cases h : ∃ i ∈ N, l i = 1 ∧ p i = 1
  · obtain ⟨i, hi, hi1, hi2⟩ := h
    rw [prod_eq_zero hi (by rw [hi2, sub_self]), mul_zero]
    have hsum := single_le_sum hn hi
    rw [hi1, hi2, hR] at hsum
    norm_num [min_def] at hsum
    linarith
  have hs (i : I) (hi : i ∈ N) :
      Real.exp (-(p i + R (l i)*(p i)^2)) ≤ 1 - p i := by
    obtain ⟨hl, h0|h0⟩ := hp i hi
    · simp [h0]
    have hni : l i ≠ 1 := by
      intro e
      exact h ⟨i,hi,e,by rw [h0,e]; norm_num⟩
    rw [h0]
    exact score_factor R hR _ (by omega)
  calc
    _ ≤ Real.exp (t + ∑ i ∈ N, -(p i + R (l i)*(p i)^2)) := by
      apply le_trans _ (Real.add_one_le_exp _)
      rw [Finset.sum_neg_distrib]
      linarith
    _ = Real.exp t * ∏ i ∈ N, Real.exp (-(p i + R (l i)*(p i)^2)) := by
      rw [Real.exp_add, Real.exp_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) hs) (Real.exp_pos _).le


include hR in
lemma one_price (B L : Finset C) (a : C → C) (ha : Injective a) (hL : L.Nonempty) :
    let p (c : C) := if a c ∈ L then (L.card : ℝ)⁻¹ else 0
    (∑ c ∈ B, (p c + R L.card * (p c)^2)) ≤
      1 + R L.card * (L.card : ℝ)⁻¹ := by
  intro p
  let r := (L.card : ℝ)⁻¹
  let z := r + R L.card * r^2
  have hp : (0 : ℝ) < L.card := by exact_mod_cast card_pos.mpr hL
  have hz : 0 ≤ z := by
    have : 0 ≤ R L.card := by linarith [score_floor R hR L.card]
    dsimp only [z, r]
    positivity
  calc
    _ = ∑ c ∈ B.image a, (if c ∈ L then z else 0) := by
      rw [Finset.sum_image ha.injOn]
      refine sum_congr rfl fun c _ => ?_
      by_cases h : a c ∈ L <;> simp [p, h, z, r]
    _ = ∑ _c ∈ B.image a ∩ L, z := Finset.sum_ite_mem _ _ _
    _ ≤ ∑ _c ∈ L, z :=
      Finset.sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => hz)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul]
      dsimp only [z, r]
      field_simp

omit [DecidableEq V] in
include hR in
lemma local_price (N : Finset V) (B : Finset C) (L : V → Finset C)
    (a : V → C → C) (ha : ∀ u, Injective (a u)) (hne : ∀ u ∈ N, (L u).Nonempty)
    (t : ℝ) (ht : t ≤ 3) :
    let p (c : C) (u : V) := if a u c ∈ L u then ((L u).card : ℝ)⁻¹ else 0
    (1+t) * B.card - Real.exp t * (∑ c ∈ B, ∏ u ∈ N, (1 - p c u)) ≤
    ∑ u ∈ N, (1 + R (L u).card * ((L u).card : ℝ)⁻¹) := by
  intro p
  let cost (c : C) (u : V) := p c u + R (L u).card * (p c u)^2
  have hcost : (∑ c ∈ B, ∑ u ∈ N, cost c u) ≤
      ∑ u ∈ N, (1 + R (L u).card * ((L u).card : ℝ)⁻¹) := by
    rw [sum_comm]
    exact sum_le_sum fun u hu => one_price R hR B (L u) (a u) (ha u) (hne u hu)
  apply le_trans _ hcost
  rw [mul_comm (1+t), ← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun c _ => ?_
  apply sub_le_comm.mp
  refine score_tangent R hR N (p c) (fun u => (L u).card) t ht ?_
  intro u hu
  exact ⟨card_pos.mpr (hne u hu), by dsimp only [p]; split <;> simp⟩


omit [DecidableEq C] in
/-- One can select the better of two valid conditional upper bounds,
since the selection itself is independent of the resampled colors. -/
lemma transfer_min (A : Finset (V → C)) (N : Finset V)
    (F H P Q : (V → C) → ℝ)
    (hP : ∀ u ∈ N, ∀ f c, P (update f u c) = P f)
    (hQ : ∀ u ∈ N, ∀ f c, Q (update f u c) = Q f)
    (hf : ∀ X : (V → C) → ℝ, (∀ f, 0 ≤ X f) →
      (∀ u ∈ N, ∀ f c, X (update f u c) = X f) →
      (∑ f ∈ A, X f * F f) ≤ ∑ f ∈ A, X f * P f)
    (hh : ∀ X : (V → C) → ℝ, (∀ f, 0 ≤ X f) →
      (∀ u ∈ N, ∀ f c, X (update f u c) = X f) →
      (∑ f ∈ A, X f * H f) ≤ ∑ f ∈ A, X f * Q f)
    (X : (V → C) → ℝ) (hX : ∀ f, 0 ≤ X f)
    (hXi : ∀ u ∈ N, ∀ f c, X (update f u c) = X f) :
    (∑ f ∈ A, X f * min (F f) (H f)) ≤ ∑ f ∈ A, X f * min (P f) (Q f) := by
  let Y (f : V → C) := if P f ≤ Q f then X f else 0
  let Z (f : V → C) := if P f ≤ Q f then 0 else X f
  have h1 := hf Y (fun f => by dsimp [Y]; split <;> simp [hX]) (fun u hu f c => by
    dsimp only [Y]; rw [hP u hu, hQ u hu, hXi u hu])
  have h2 := hh Z (fun f => by dsimp [Z]; split <;> simp [hX]) (fun u hu f c => by
    dsimp only [Z]; rw [hP u hu, hQ u hu, hXi u hu])
  apply le_trans _ ((add_le_add h1 h2).trans_eq ?_)
  · rw [← sum_add_distrib]
    refine sum_le_sum fun f _ => ?_
    by_cases h : P f ≤ Q f
    · simpa only [Y, Z, if_pos h, zero_mul, add_zero] using
        mul_le_mul_of_nonneg_left (min_le_left (F f) (H f)) (hX f)
    · simpa only [Y, Z, if_neg h, zero_mul, zero_add] using
        mul_le_mul_of_nonneg_left (min_le_right (F f) (H f)) (hX f)
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun f _ => ?_
    by_cases h : P f ≤ Q f
    · simp [Y, Z, h]
    · simp [Y, Z, h, min_eq_right (le_of_not_ge h)]

include hR in
lemma score_sum (A : Finset (V → C)) (N : Finset V) (B : Finset C)
    (L : (V → C) → V → Finset C) (a : V → C → C) (ha : ∀ u, Injective (a u))
    (hmem : ∀ f ∈ A, ∀ u ∈ N, f u ∈ L f u)
    (hupd : ∀ f ∈ A, ∀ u ∈ N, ∀ c ∈ L f u, update f u c ∈ A)
    (hL : ∀ u ∈ N, ∀ w ∈ N, ∀ f c, L (update f u c) w = L f w)
    (P : (V → C) → C → ℝ)
    (hP : ∀ f c, P f c = ∏ u ∈ N,
      (1 - if a u c ∈ L f u then ((L f u).card : ℝ)⁻¹ else 0)) :
    let l (f : V → C) := (B.filter fun c => ∀ u ∈ N, f u ≠ a u c).card
    let m (f : V → C) := ∑ c ∈ B, P f c
    (∑ f ∈ A, R (l f)) ≤ ∑ f ∈ A, min 3 (min
      (0.6 + 4.8 * Real.exp ((0.5-1) * m f)) (0.6 + 9.6 * Real.exp ((0.25-1) * m f))) := by
  intro l m
  have hm (u : V) (hu : u ∈ N) (f : V → C) (c : C) : m (update f u c) = m f := by
    refine sum_congr rfl fun d _ => ?_
    rw [hP, hP]
    refine prod_congr rfl fun w hw => ?_
    rw [hL u hu w hw]
  have hpow (z w : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hw : 0 ≤ w)
      (X : (V → C) → ℝ) (hx : ∀ f, 0 ≤ X f)
      (hxi : ∀ u ∈ N, ∀ f c, X (update f u c) = X f) :
      (∑ f ∈ A, X f * (0.6 + w * z^(l f))) ≤
        ∑ f ∈ A, X f * (0.6 + w * Real.exp ((z-1)*m f)) := by
    have he := occupancy A N B L a ha hmem hupd hL P hP X hx hxi z hz hz1
    simp_rw [mul_add, Finset.sum_add_distrib]
    apply add_le_add le_rfl
    simp_rw [mul_left_comm (X _) w, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left he hw
  have hboth := transfer_min A N _ _ _ _
    (fun u hu f c => by rw [hm u hu]) (fun u hu f c => by rw [hm u hu])
    (hpow 0.5 4.8 (by norm_num) (by norm_num) (by norm_num))
    (hpow 0.25 9.6 (by norm_num) (by norm_num) (by norm_num))
  have hall := transfer_min A N (fun _ => 3) _ (fun _ => 3) _
    (fun _ _ _ _ => rfl) (fun u hu f c => by rw [hm u hu])
    (fun _ _ _ => le_rfl) hboth (fun _ => 1) (by simp) (fun _ _ _ _ => rfl)
  simp_rw [hR]
  simpa only [one_mul] using hall

end Scores


/-- Convex interpolation of an exponential by a straight line. -/
lemma exp_segment (x a b t w u v : ℝ) (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b)
    (hw : 0 ≤ w)
    (hl : 0.6 + w * Real.exp (t*a) ≤ u + v*a)
    (hr : 0.6 + w * Real.exp (t*b) ≤ u + v*b) :
    0.6 + w * Real.exp (t*x) ≤ u + v*x := by
  let l := (b-x)/(b-a)
  let r := (x-a)/(b-a)
  have hd : 0 < b-a := by linarith
  have hlo : 0 ≤ l := div_nonneg (by linarith) hd.le
  have hro : 0 ≤ r := div_nonneg (by linarith) hd.le
  have hsum : l+r = 1 := by dsimp [l,r]; field_simp; ring
  have hx : l*a+r*b = x := by dsimp [l,r]; field_simp; ring
  have h := convexOn_exp.2 (Set.mem_univ (t*a)) (Set.mem_univ (t*b)) hlo hro hsum
  simp only [smul_eq_mul] at h
  rw [show l*(t*a)+r*(t*b) = t*x by rw [← hx]; ring] at h
  have h1 := mul_le_mul_of_nonneg_left h hw
  have h2 := mul_le_mul_of_nonneg_left hl hlo
  have h3 := mul_le_mul_of_nonneg_left hr hro
  linarith only [h1,h2,h3,hsum,congrArg (fun z : ℝ => u*z) hsum,
    congrArg (fun z : ℝ => v*z) hx]

/-- A short positive Taylor sum certifies each negative exponent
at a rational endpoint. -/
lemma score_endpoint (x w y : ℝ) (hx : 0 ≤ -x) (hy : 0.6 ≤ y)
    (hc : w ≤ (y-0.6) * ∑ i ∈ Finset.range 9, (-x)^i / (i.factorial : ℝ)) :
    0.6 + w * Real.exp x ≤ y := by
  rw [← le_sub_iff_add_le', show Real.exp x = (Real.exp (-x))⁻¹ by rw [Real.exp_neg, inv_inv],
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact hc.trans (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx _)
    (sub_nonneg.mpr hy))

lemma exp_upper (x y : ℝ) (n m : ℕ) (hn : 0 < n) (hy : 0 ≤ y)
    (he : n*x = (m : ℝ)) (hc : (2.7182818286 : ℝ)^m ≤ y^n) :
    Real.exp x ≤ y := by
  by_contra! h
  have h1 := pow_lt_pow_left₀ h hy hn.ne'
  rw [← Real.exp_nat_mul, he, show (m : ℝ) = m * (1 : ℝ) by ring, Real.exp_nat_mul] at h1
  exact h1.not_ge ((pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le m).trans hc)


lemma exp_cap0 : Real.exp 3 ≤ 20.086 :=
  exp_upper _ _ 1 3 (by decide) (by norm_num) (by norm_num) (by norm_num)

lemma exp_cap1 : Real.exp 2.5 ≤ 12.183 :=
  exp_upper _ _ 2 5 (by decide) (by norm_num) (by norm_num) (by norm_num)

lemma exp_cap2 : Real.exp 2 ≤ 7.39 :=
  exp_upper _ _ 1 2 (by decide) (by norm_num) (by norm_num) (by norm_num)

lemma exp_cap3 : Real.exp 1.8 ≤ 6.05 :=
  exp_upper _ _ 5 9 (by decide) (by norm_num) (by norm_num) (by norm_num)

lemma exp_cap4 : Real.exp 1.7 ≤ 5.474 :=
  exp_upper _ _ 10 17 (by decide) (by norm_num) (by norm_num) (by norm_num)

lemma chord0 (x : ℝ) (hl : 1.39 ≤ x) (hu : x ≤ 2.75) :
    0.6 + 4.8 * Real.exp ((0.5-1)*x) ≤
      0.057 * 72.7 + (0.325 - 0.057 * 20.086) * x := by
  refine exp_segment x 1.39 2.75 _ _ _ _ (by norm_num) hl hu (by norm_num) ?_ ?_
  · apply score_endpoint <;> norm_num [Finset.sum_range_succ, Nat.factorial]
  · apply score_endpoint <;> norm_num [Finset.sum_range_succ, Nat.factorial]

lemma chord1 (x : ℝ) (hl : 2.75 ≤ x) (hu : x ≤ 3.1) :
    0.6 + 9.6 * Real.exp ((0.25-1)*x) ≤
      0.057 * 72.7 + (0.325 - 0.057 * 20.086) * x := by
  refine exp_segment x 2.75 3.1 _ _ _ _ (by norm_num) hl hu (by norm_num) ?_ ?_
  · apply score_endpoint <;> norm_num [Finset.sum_range_succ, Nat.factorial]
  · apply score_endpoint <;> norm_num [Finset.sum_range_succ, Nat.factorial]

lemma chord2 (x : ℝ) (hl : 3.1 ≤ x) (hu : x ≤ 5.1) :
    0.6 + 9.6 * Real.exp ((0.25-1)*x) ≤
      0.057 * 48.2 + (0.325 - 0.057 * 12.183) * x := by
  refine exp_segment x 3.1 5.1 _ _ _ _ (by norm_num) hl hu (by norm_num) ?_ ?_
  · apply score_endpoint <;> norm_num [Finset.sum_range_succ, Nat.factorial]
  · apply score_endpoint <;> norm_num [Finset.sum_range_succ, Nat.factorial]

lemma chord3 (x : ℝ) (hl : 5.1 ≤ x) (hu : x ≤ 7.3) :
    0.6 + 9.6 * Real.exp ((0.25-1)*x) ≤
      0.057 * 23.7 + (0.325 - 0.057 * 7.39) * x := by
  refine exp_segment x 5.1 7.3 _ _ _ _ (by norm_num) hl hu (by norm_num) ?_ ?_
  · apply score_endpoint <;> norm_num [Finset.sum_range_succ, Nat.factorial]
  · apply score_endpoint <;> norm_num [Finset.sum_range_succ, Nat.factorial]

lemma chord4 (x : ℝ) (hl : 7.3 ≤ x) (hu : x ≤ 8.5) :
    0.6 + 9.6 * Real.exp ((0.25-1)*x) ≤
      0.057 * 13.9 + (0.325 - 0.057 * 6.05) * x := by
  refine exp_segment x 7.3 8.5 _ _ _ _ (by norm_num) hl hu (by norm_num) ?_ ?_
  · apply score_endpoint <;> norm_num [Finset.sum_range_succ, Nat.factorial]
  · apply score_endpoint <;> norm_num [Finset.sum_range_succ, Nat.factorial]

lemma tail_exp : 0.6 + 9.6 * Real.exp ((0.25-1)*8.5) ≤ 0.621 := by
  apply score_endpoint <;> norm_num [Finset.sum_range_succ, Nat.factorial]


/-- Affine envelope for the charging argument. The five exponential
tangents are used on different intervals of the conditional mean x.
All endpoint checks use rational arithmetic and verified exp bounds. -/
lemma close_price (q m x y : ℝ) (hx : 0 ≤ x)
    (h0 : (1+3)*q - 1.325*m ≥ 72.7)
    (h1 : (1+2.5)*q - 1.325*m ≥ 48.2)
    (h2 : (1+2)*q - 1.325*m ≥ 23.7)
    (h3 : (1+1.8)*q - 1.325*m ≥ 13.9)
    (h4 : (1+1.7)*q - 1.325*m ≥ 9)
    (hp : ∀ t : ℝ, t ≤ 3 → (1+t)*q - Real.exp t*x ≤ y) :
    min 3 (min (0.6 + 4.8 * Real.exp ((0.5-1)*x))
      (0.6 + 9.6 * Real.exp ((0.25-1)*x))) ≤ 0.325*x + 0.057*(y-1.325*m) := by
  have p0 : 72.7 - 20.086*x ≤ y - 1.325*m := by
    linarith only [h0, hp 3 (by norm_num), mul_le_mul_of_nonneg_right exp_cap0 hx]
  have p1 : 48.2 - 12.183*x ≤ y - 1.325*m := by
    linarith only [h1, hp 2.5 (by norm_num), mul_le_mul_of_nonneg_right exp_cap1 hx]
  have p2 : 23.7 - 7.39*x ≤ y - 1.325*m := by
    linarith only [h2, hp 2 (by norm_num), mul_le_mul_of_nonneg_right exp_cap2 hx]
  have p3 : 13.9 - 6.05*x ≤ y - 1.325*m := by
    linarith only [h3, hp 1.8 (by norm_num), mul_le_mul_of_nonneg_right exp_cap3 hx]
  have p4 : 9 - 5.474*x ≤ y - 1.325*m := by
    linarith only [h4, hp 1.7 (by norm_num), mul_le_mul_of_nonneg_right exp_cap4 hx]
  by_cases hx0 : x ≤ 1.39
  · apply (min_le_left _ _).trans
    linarith only [p0, hx0]
  by_cases hx1 : x ≤ 2.75
  · apply (min_le_right _ _).trans
    apply (min_le_left _ _).trans
    linarith only [p0, chord0 x (le_of_not_ge hx0) hx1]
  apply (min_le_right _ _).trans
  apply (min_le_right _ _).trans
  by_cases hx2 : x ≤ 3.1
  · linarith only [p0, chord1 x (le_of_not_ge hx1) hx2]
  by_cases hx3 : x ≤ 5.1
  · linarith only [p1, chord2 x (le_of_not_ge hx2) hx3]
  by_cases hx4 : x ≤ 7.3
  · linarith only [p2, chord3 x (le_of_not_ge hx3) hx4]
  by_cases hx5 : x ≤ 8.5
  · linarith only [p3, chord4 x (le_of_not_ge hx4) hx5]
  have he : Real.exp ((0.25-1)*x) ≤ Real.exp ((0.25-1)*8.5) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith only [p4, he, tail_exp, hx5]


section Prices
variable (R : ℕ → ℝ) (hR : ∀ n, R n =
  min 3 (min (0.6 + 4.8 * (0.5 : ℝ)^n) (0.6 + 9.6 * (0.25 : ℝ)^n)))

include hR in
/-- The inductive estimate compares expected price with the number
of colors. It is required only when the center has a free neighbor. -/
lemma star_prices (A : Finset (V → C)) (N : Finset V) (B : Finset C)
    (L : (V → C) → V → Finset C) (a : V → C → C) (ha : ∀ u, Injective (a u))
    (hmem : ∀ f ∈ A, ∀ u ∈ N, f u ∈ L f u)
    (hupd : ∀ f ∈ A, ∀ u ∈ N, ∀ c ∈ L f u, update f u c ∈ A)
    (hL : ∀ u ∈ N, ∀ w ∈ N, ∀ f c, L (update f u c) w = L f w)
    (hpay : ∀ u ∈ N, (∑ f ∈ A, R (L f u).card * ((L f u).card : ℝ)⁻¹) ≤
      0.325 * A.card) :
    let l (f : V → C) := (B.filter fun c => ∀ u ∈ N, f u ≠ a u c).card
    ((4 * (B.card : ℝ) - 1.325 * N.card) * A.card ≤
      Real.exp 3 * ∑ f ∈ A, (l f : ℝ)) ∧
    ((1+3) * (B.card : ℝ) - 1.325 * N.card ≥ 72.7 →
      (1+2.5) * (B.card : ℝ) - 1.325 * N.card ≥ 48.2 →
      (1+2) * (B.card : ℝ) - 1.325 * N.card ≥ 23.7 →
      (1+1.8) * (B.card : ℝ) - 1.325 * N.card ≥ 13.9 →
      (1+1.7) * (B.card : ℝ) - 1.325 * N.card ≥ 9 →
      (∑ f ∈ A, R (l f)) ≤ 0.325 * (∑ f ∈ A, (l f : ℝ))) := by
  intro l
  let P (f : V → C) (c : C) := ∏ u ∈ N,
    (1 - if a u c ∈ L f u then ((L f u).card : ℝ)⁻¹ else 0)
  let m (f : V → C) := ∑ c ∈ B, P f c
  let y (f : V → C) := ∑ u ∈ N, (1 + R (L f u).card * ((L f u).card : ℝ)⁻¹)
  have hsum : (∑ f ∈ A, y f) ≤ 1.325 * N.card * A.card := by
    dsimp only [y]
    rw [sum_comm]
    calc
      _ ≤ ∑ _u ∈ N, 1.325 * (A.card : ℝ) := by
        refine sum_le_sum fun u hu => ?_
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        linarith only [hpay u hu]
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hmean : (∑ f ∈ A, m f) = ∑ f ∈ A, (l f : ℝ) := by
    dsimp only [m,l]
    simp_rw [← Finset.sum_boole]
    rw [sum_comm, sum_comm (s := A) (t := B)]
    refine sum_congr rfl fun c _ => ?_
    have h := resample A N L hmem hupd hL (fun u => a u c)
    simpa only [P, Finset.prod_boole] using h.symm
  have hnon (f : V → C) : 0 ≤ m f := by
    apply sum_nonneg
    intro c _
    apply prod_nonneg
    intro u _
    split
    next h =>
      have h1 : (1 : ℝ) ≤ (L f u).card := by exact_mod_cast card_pos.mpr ⟨_, h⟩
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)
    · norm_num
  have hlocal (f : V → C) (hf : f ∈ A) (t : ℝ) (ht : t ≤ 3) :
      (1+t)*B.card - Real.exp t * m f ≤ y f :=
    local_price R hR N B (L f) a ha (fun u hu => ⟨_, hmem f hf u hu⟩) t ht
  constructor
  · have h := (sum_le_sum (fun f hf => hlocal f hf 3 le_rfl)).trans hsum
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hmean] at h
    linarith only [h]
  · intro h0 h1 h2 h3 h4
    have he := score_sum R hR A N B L a ha hmem hupd hL P (fun _ _ => rfl)
    apply he.trans
    calc
      _ ≤ ∑ f ∈ A, (0.325 * m f + 0.057 * (y f - 1.325*N.card)) := by
        exact sum_le_sum fun f hf =>
          close_price _ _ _ _ (hnon f) h0 h1 h2 h3 h4 (hlocal f hf)
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_const,
          nsmul_eq_mul, hmean]
        linarith only [hsum]

end Prices


variable [Fintype C]

/-- All functions have the same ambient domain. Coordinates outside
the colored set are free. Swapping such a coordinate with a spare
color accounts for its multiplicity in weighted extension counts. -/
lemma extension_weight (A A' : Finset (V → C)) (v : V) (L : (V → C) → Finset C)
    (hsub : A' ⊆ A) (hfree : ∀ f ∈ A, ∀ c, update f v c ∈ A)
    (hext : ∀ f ∈ A, ∀ c, update f v c ∈ A' ↔ c ∈ L f)
    (W : (V → C) → ℝ) (hW : ∀ f c, W (update f v c) = W f) :
    (Fintype.card C : ℝ) * (∑ f ∈ A', W f) =
    ∑ f ∈ A, (L f).card * W f := by
  classical
  let F (f : V → C) (_ : C) := if f ∈ A' then W f else 0
  calc
    _ = ∑ f ∈ A, ∑ c : C, F f c := by
      simp only [F, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
        Finset.sum_ite_mem, inter_eq_right.mpr hsub]
    _ = _ := by
      rw [swap_sum A v (fun _ => univ) (fun f _ => mem_univ _)
        (fun f hf c _ => hfree f hf c) (fun _ _ => rfl) F]
      refine sum_congr rfl fun f hf => ?_
      simp only [F, hext f hf, hW, Finset.sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]

/-- Count extensions, then reweight by inverse list size. A list may
be empty before extension, which explains the inequality. -/
lemma extension_counts (A A' : Finset (V → C)) (v : V) (L : (V → C) → Finset C)
    (hsub : A' ⊆ A) (hfree : ∀ f ∈ A, ∀ c, update f v c ∈ A)
    (hext : ∀ f ∈ A, ∀ c, update f v c ∈ A' ↔ c ∈ L f)
    (hL : ∀ f c, L (update f v c) = L f) :
    (Fintype.card C : ℝ) * A'.card = (∑ f ∈ A, ((L f).card : ℝ)) ∧
    (Fintype.card C : ℝ) * (∑ f ∈ A', ((L f).card : ℝ)⁻¹) ≤ A.card := by
  constructor
  · simpa using extension_weight A A' v L hsub hfree hext (fun _ => 1) (fun _ _ => rfl)
  · rw [extension_weight A A' v L hsub hfree hext (fun f => ((L f).card : ℝ)⁻¹)
        (fun f c => by rw [hL])]
    calc
      _ ≤ ∑ _f ∈ A, (1 : ℝ) := by
        apply sum_le_sum
        intro f _
        by_cases h : ((L f).card : ℝ) = 0
        · simp [h]
        · rw [mul_inv_cancel₀ h]
      _ = _ := by simp



section Counts
variable [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : V → Finset C) (a : V → V → C → C)
    (hsym : ∀ v w, G.Adj v w → ∀ c d, d = a v w c ↔ c = a w v d)
    (A : Finset V → Finset (V → C))
    (hA : ∀ S f, f ∈ A S ↔ (∀ u ∈ S, f u ∈ B u) ∧
      ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → f w ≠ a v w (f v))
    (L : Finset V → (V → C) → V → Finset C)
    (hL : ∀ S f v, L S f v =
      (B v).filter (fun c => ∀ u ∈ S ∩ G.neighborFinset v, f u ≠ a v u c))

omit [DecidableEq V] [DecidableEq C] [Fintype C] [Fintype V] [DecidableRel G.Adj] in
include hA in
lemma restrict_good {S T : Finset V} (hst : S ⊆ T) : A T ⊆ A S := by
  intro f hf
  obtain ⟨hp, he⟩ := (hA T f).mp hf
  exact (hA S f).mpr ⟨fun u hu => hp u (hst hu),
    fun v hv w hw => he v (hst hv) w (hst hw)⟩

omit [Fintype C] in
include hL in
lemma list_update (S : Finset V) (u v : V) (h : ¬ G.Adj v u) (f : V → C) (c : C) :
    L S (update f u c) v = L S f v := by
  rw [hL, hL]
  apply filter_congr
  intro d _
  have he (w : V) (hw : w ∈ S ∩ G.neighborFinset v) : update f u c w = f w := by
    have hadj := (G.mem_neighborFinset v w).mp (mem_inter.mp hw).2
    exact update_of_ne (show w ≠ u from fun e => h (e ▸ hadj)) _ _
  exact ⟨fun h' w hw => (he w hw) ▸ h' w hw, fun h' w hw => by rw [he w hw]; exact h' w hw⟩

omit [Fintype C] in
include hL in
lemma list_erase (S : Finset V) (f : V → C) (v : V) :
    L (S.erase v) f v = L S f v := by
  have he : S.erase v ∩ G.neighborFinset v = S ∩ G.neighborFinset v := by
    ext w
    simp only [mem_inter, mem_erase, mem_neighborFinset]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩
  rw [hL, hL, he]

omit [DecidableEq C] [Fintype C] [Fintype V] [DecidableRel G.Adj] in
include hA in
lemma free_update (S : Finset V) (u : V) (hu : u ∉ S) (f : V → C) (hf : f ∈ A S)
    (c : C) : update f u c ∈ A S := by
  obtain ⟨hp, he⟩ := (hA S f).mp hf
  have h (w : V) (hw : w ∈ S) : update f u c w = f w :=
    update_of_ne (show w ≠ u from fun e => hu (e ▸ hw)) _ _
  refine (hA _ _).mpr ⟨fun w hw => ?_, fun v hv w hw hadj => ?_⟩
  · rw [h w hw]
    exact hp w hw
  · rw [h w hw, h v hv]
    exact he v hv w hw hadj

omit [Fintype C] in
include hA hL hsym in
lemma insert_iff (S : Finset V) (v : V) (hv : v ∉ S) (f : V → C) (hf : f ∈ A S)
    (c : C) : update f v c ∈ A (insert v S) ↔ c ∈ L S f v := by
  have h (w : V) (hw : w ∈ S) : update f v c w = f w :=
    update_of_ne (show w ≠ v from fun e => hv (e ▸ hw)) _ _
  obtain ⟨hp, he⟩ := (hA S f).mp hf
  rw [hL, mem_filter, hA]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1 v (mem_insert_self _ _), ?_⟩
    intro u hu
    obtain ⟨hu, hadj⟩ := mem_inter.mp hu
    have hz := h2 v (mem_insert_self _ _) u (mem_insert_of_mem hu)
      ((G.mem_neighborFinset v u).mp hadj)
    rwa [h u hu, update_self] at hz
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · simpa using h1
      · rw [h u hu]
        exact hp u hu
    · intro x hx y hy hadj
      rcases mem_insert.mp hx with rfl | hxS <;> rcases mem_insert.mp hy with rfl | hyS
      · exact (hadj.ne rfl).elim
      · rw [update_self, h y hyS]
        exact h2 y (mem_inter.mpr ⟨hyS, (G.mem_neighborFinset _ _).mpr hadj⟩)
      · rw [h x hxS, update_self]
        exact mt (hsym _ _ hadj _ _).mp
          (h2 x (mem_inter.mpr ⟨hxS, (G.mem_neighborFinset _ _).mpr hadj.symm⟩))
      · rw [h x hxS, h y hyS]
        exact he x hxS y hyS hadj

omit [Fintype C] in
include hA hL hsym in
lemma recolor (S : Finset V) (f : V → C) (hf : f ∈ A S) (u : V) (hu : u ∈ S) (c : C) :
    update f u c ∈ A S ↔ c ∈ L S f u := by
  have hf' := restrict_good G B a A hA (erase_subset u S) hf
  have hi := insert_iff G B a hsym A hA L hL (S.erase u) u (notMem_erase _ _) f hf' c
  rwa [insert_erase hu, list_erase G B a L hL] at hi

include hA hL hsym in
lemma insert_counts (S : Finset V) (v : V) (hv : v ∉ S) :
    (Fintype.card C : ℝ) * (A (insert v S)).card = (∑ f ∈ A S, ((L S f v).card : ℝ)) ∧
    (Fintype.card C : ℝ) * (∑ f ∈ A (insert v S), ((L S f v).card : ℝ)⁻¹) ≤ (A S).card :=
  extension_counts _ _ v (fun f => L S f v)
    (restrict_good G B a A hA (subset_insert v S))
    (free_update G B a A hA S v hv) (insert_iff G B a hsym A hA L hL S v hv)
    (list_update G B a L hL S v v (G.loopless.irrefl v))


variable [Nonempty C] (R : ℕ → ℝ) (hR : ∀ n, R n =
  min 3 (min (0.6 + 4.8 * (0.5 : ℝ)^n) (0.6 + 9.6 * (0.25 : ℝ)^n)))

include hA hL hsym hR in
lemma price_step (hG : G.CliqueFree 3) (ha : ∀ v u, Injective (a v u))
    (S : Finset V) (v : V) (hv : v ∉ S)
    (hi : ∀ u ∈ S, G.Adj v u →
      (∑ f ∈ A S, R (L S f u).card * ((L S f u).card : ℝ)⁻¹) ≤ 0.325 * (A S).card) :
    let n : ℝ := (S ∩ G.neighborFinset v).card
    ((4 * ((B v).card : ℝ) - 1.325 * n) * (A S).card ≤
      Real.exp 3 * ((Fintype.card C : ℝ) * (A (insert v S)).card)) ∧
    ((1+3) * ((B v).card : ℝ) - 1.325 * n ≥ 72.7 →
      (1+2.5) * ((B v).card : ℝ) - 1.325 * n ≥ 48.2 →
      (1+2) * ((B v).card : ℝ) - 1.325 * n ≥ 23.7 →
      (1+1.8) * ((B v).card : ℝ) - 1.325 * n ≥ 13.9 →
      (1+1.7) * ((B v).card : ℝ) - 1.325 * n ≥ 9 →
      (∑ f ∈ A (insert v S), R (L S f v).card * ((L S f v).card : ℝ)⁻¹) ≤
        0.325 * (A (insert v S)).card) := by
  intro n
  let N := S ∩ G.neighborFinset v
  have sub (u : V) (hu : u ∈ N) := (mem_inter.mp hu).1
  have adj (u : V) (hu : u ∈ N) : G.Adj v u :=
    (G.mem_neighborFinset v u).mp (mem_inter.mp hu).2
  have ind (u : V) (hu : u ∈ N) (w : V) (hw : w ∈ N) : ¬ G.Adj w u := by
    intro h
    exact hG {v,w,u} (is3Clique_iff.mpr ⟨v,w,u,adj _ hw,adj _ hu,h,rfl⟩)
  have mem (f : V → C) (hf : f ∈ A S) (u : V) (hu : u ∈ N) : f u ∈ L S f u := by
    apply (recolor G B a hsym A hA L hL S f hf u (sub u hu) _).mp
    rwa [update_eq_self]
  have upd (f : V → C) (hf : f ∈ A S) (u : V) (hu : u ∈ N) :
      ∀ c ∈ L S f u, update f u c ∈ A S :=
    fun c hc => (recolor G B a hsym A hA L hL S f hf u (sub u hu) c).mpr hc
  have hs := star_prices R hR (A S) N (B v) (L S) (a v) (ha v) mem upd
    (fun u hu w hw => list_update G B a L hL S u w (ind u hu w hw))
    (fun u hu => hi u (sub u hu) (adj u hu))
  have hl (f : V → C) : @Finset.filter C (fun c => ∀ u ∈ N, f u ≠ a v u c)
      (fun _ => Finset.decidableDforallFinset) (B v) = L S f v := by
    rw [hL]
    ext c
    simp only [mem_filter]
    exact Iff.rfl
  dsimp only at hs
  simp_rw [hl] at hs
  have hext := (insert_counts G B a hsym A hA L hL S v hv).1
  constructor
  · rw [hext]
    exact hs.1
  · intro h0 h1 h2 h3 h4
    have hw := extension_weight (A S) (A (insert v S)) v (fun f => L S f v)
      (restrict_good G B a A hA (subset_insert v S))
      (free_update G B a A hA S v hv) (insert_iff G B a hsym A hA L hL S v hv)
      (fun f => R (L S f v).card * ((L S f v).card : ℝ)⁻¹)
      (fun f c => by rw [list_update G B a L hL S v v (G.loopless.irrefl v)])
    have hc : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
    apply (mul_le_mul_iff_right₀ hc).mp
    rw [hw, mul_left_comm _ (0.325 : ℝ), hext]
    apply le_trans _ (hs.2 h0 h1 h2 h3 h4)
    apply sum_le_sum
    intro f _
    by_cases hz : ((L S f v).card : ℝ) = 0
    · rw [hz, zero_mul]
      linarith [score_floor R hR (L S f v).card]
    · rw [mul_left_comm, mul_inv_cancel₀ hz, mul_one]

include hA hL hsym hR in
/-- The weighted estimate propagates at vertices with a free neighbor.
We use just the positivity estimate for the final vertex. -/
lemma grow (hG : G.CliqueFree 3) (ha : ∀ v u, Injective (a v u))
    (hfinal : ∀ v, 0 < 4 * ((B v).card : ℝ) - 1.325 * G.degree v)
    (hfront : ∀ v,
      (1+3) * ((B v).card : ℝ) - 1.325 * ((G.degree v : ℝ) - 1) ≥ 72.7 ∧
      (1+2.5) * ((B v).card : ℝ) - 1.325 * ((G.degree v : ℝ) - 1) ≥ 48.2 ∧
      (1+2) * ((B v).card : ℝ) - 1.325 * ((G.degree v : ℝ) - 1) ≥ 23.7 ∧
      (1+1.8) * ((B v).card : ℝ) - 1.325 * ((G.degree v : ℝ) - 1) ≥ 13.9 ∧
      (1+1.7) * ((B v).card : ℝ) - 1.325 * ((G.degree v : ℝ) - 1) ≥ 9) :
    ∀ S : Finset V, (A S).Nonempty := by
  have step := price_step G B a hsym A hA L hL R hR hG ha
  have ratio (S : Finset V) : ∀ v ∉ S, ∀ w ∉ S, G.Adj v w →
      (∑ f ∈ A (insert v S), R (L S f v).card * ((L S f v).card : ℝ)⁻¹) ≤
        0.325 * (A (insert v S)).card := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro v hv w hw hadj
      have smaller (u : V) (hu : u ∈ S) (he : G.Adj v u) :
          (∑ f ∈ A S, R (L S f u).card * ((L S f u).card : ℝ)⁻¹) ≤ 0.325 * (A S).card := by
        have h := ih _ (erase_ssubset hu) u (notMem_erase _ _) v
          (fun hm => hv (mem_of_mem_erase hm)) he.symm
        simp_rw [insert_erase hu, list_erase G B a L hL] at h
        exact h
      have hlt : (S ∩ G.neighborFinset v).card < G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]
        apply card_lt_card
        refine ⟨inter_subset_right, fun h => hw ?_⟩
        exact (mem_inter.mp (h ((G.mem_neighborFinset v _).mpr hadj))).1
      have hdeg : ((S ∩ G.neighborFinset v).card : ℝ) ≤ (G.degree v : ℝ) - 1 := by
        rw [le_sub_iff_add_le]
        exact_mod_cast hlt
      obtain ⟨e0,e1,e2,e3,e4⟩ := hfront v
      apply (step S v hv smaller).2 <;> linarith only [hdeg,e0,e1,e2,e3,e4]
  intro S
  induction S using Finset.induction_on with
  | empty =>
    classical
    obtain ⟨c⟩ := (inferInstance : Nonempty C)
    exact ⟨fun _ => c, (hA _ _).mpr (by simp)⟩
  | @insert v S hv ih =>
    have smaller (u : V) (hu : u ∈ S) (he : G.Adj v u) :
        (∑ f ∈ A S, R (L S f u).card * ((L S f u).card : ℝ)⁻¹) ≤ 0.325 * (A S).card := by
      have h := ratio (S.erase u) u (notMem_erase _ _) v
        (fun hm => hv (mem_of_mem_erase hm)) he.symm
      simp_rw [insert_erase hu, list_erase G B a L hL] at h
      exact h
    have hdeg : ((S ∩ G.neighborFinset v).card : ℝ) ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]
      exact_mod_cast Finset.card_le_card (inter_subset_right (s₁ := S))
    have hcoef : 0 < 4 * ((B v).card : ℝ) - 1.325 * (S ∩ G.neighborFinset v).card :=
      (hfinal v).trans_le (by gcongr)
    have hp : (0 : ℝ) < (A S).card := by exact_mod_cast card_pos.mpr ih
    have h := (mul_pos hcoef hp).trans_le (step S v hv smaller).1
    by_contra h0
    have he : A (insert v S) = ∅ := not_nonempty_iff_eq_empty.mp h0
    simp [he] at h

end Counts

variable [Fintype V] [Nonempty C]

/-- A sufficient condition for coloring with arbitrary finite lists and
edge matchings. At each oriented edge vw, color c at v forbids a v w c
at w. Reverse edges encode the same forbidden pairs. -/
theorem correspondence_bound (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (B : V → Finset C) (a : V → V → C → C) (ha : ∀ v u, Injective (a v u))
    (hsym : ∀ v w, G.Adj v w → ∀ c d, d = a v w c ↔ c = a w v d)
    (hfinal : ∀ v, 0 < 4 * ((B v).card : ℝ) - 1.325 * G.degree v)
    (hfront : ∀ v,
      (1+3) * ((B v).card : ℝ) - 1.325 * ((G.degree v : ℝ) - 1) ≥ 72.7 ∧
      (1+2.5) * ((B v).card : ℝ) - 1.325 * ((G.degree v : ℝ) - 1) ≥ 48.2 ∧
      (1+2) * ((B v).card : ℝ) - 1.325 * ((G.degree v : ℝ) - 1) ≥ 23.7 ∧
      (1+1.8) * ((B v).card : ℝ) - 1.325 * ((G.degree v : ℝ) - 1) ≥ 13.9 ∧
      (1+1.7) * ((B v).card : ℝ) - 1.325 * ((G.degree v : ℝ) - 1) ≥ 9) :
    ∃ f : V → C, (∀ v, f v ∈ B v) ∧ ∀ v w, G.Adj v w → f w ≠ a v w (f v) := by
  classical
  let A (S : Finset V) := Finset.univ.filter fun f : V → C =>
    (∀ u ∈ S, f u ∈ B u) ∧ ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → f w ≠ a v w (f v)
  let L (S : Finset V) (f : V → C) (v : V) :=
    (B v).filter (fun c => ∀ u ∈ S ∩ G.neighborFinset v, f u ≠ a v u c)
  have hA (S : Finset V) (f : V → C) : f ∈ A S ↔ (∀ u ∈ S, f u ∈ B u) ∧
      ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → f w ≠ a v w (f v) := by
    simp only [A, mem_filter, mem_univ, true_and]
  let R (n : ℕ) := min 3 (min (0.6 + 4.8 * (0.5 : ℝ)^n) (0.6 + 9.6 * (0.25 : ℝ)^n))
  obtain ⟨f, hf⟩ := grow G B a hsym A hA L (fun _ _ _ => rfl) R (fun _ => rfl)
    hG ha hfinal hfront Finset.univ
  refine ⟨f, ?_⟩
  simpa using (hA _ f).mp hf

/-- Explicit bound with a finite palette of q colors at each vertex.
The edge matchings can vary arbitrarily from edge to edge. -/
theorem matching_explicit (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (q : ℕ) (hq : 48 ≤ q)
    (hr : G.maxDegree + 5 ≤ 2*q ∨ (49 ≤ q ∧ G.maxDegree + 4 ≤ 2*q) ∨
      (74 ≤ q ∧ G.maxDegree + 3 ≤ 2*q))
    (B : V → Finset C) (hc : ∀ v, (B v).card = q)
    (a : V → V → C → C) (ha : ∀ v u, Injective (a v u))
    (hsym : ∀ v w, G.Adj v w → ∀ c d, d = a v w c ↔ c = a w v d) :
    ∃ f : V → C, (∀ v, f v ∈ B v) ∧ ∀ v w, G.Adj v w → f w ≠ a v w (f v) := by
  have hq' : (48 : ℝ) ≤ q := by exact_mod_cast hq
  have arg (v : V) :
      (G.degree v : ℝ) ≤ 2*(q : ℝ)-5 ∨ (49 ≤ (q : ℝ) ∧ (G.degree v : ℝ) ≤ 2*q-4) ∨
      (74 ≤ (q : ℝ) ∧ (G.degree v : ℝ) ≤ 2*q-3) := by
    have h := G.degree_le_maxDegree v
    rcases hr with e | ⟨e,e'⟩ | ⟨e,e'⟩
    · left
      rw [le_sub_iff_add_le]
      exact_mod_cast (show G.degree v + 5 ≤ 2*q by omega)
    · right; left
      rw [le_sub_iff_add_le]
      exact ⟨by exact_mod_cast e, by exact_mod_cast (show G.degree v + 4 ≤ 2*q by omega)⟩
    · right; right
      rw [le_sub_iff_add_le]
      exact ⟨by exact_mod_cast e, by exact_mod_cast (show G.degree v + 3 ≤ 2*q by omega)⟩
  apply correspondence_bound G hG B a ha hsym
  · intro v
    rw [hc]
    rcases arg v with e | ⟨e,e'⟩ | ⟨e,e'⟩ <;> linarith
  · intro v
    rw [hc]
    rcases arg v with e | ⟨e,e'⟩ | ⟨e,e'⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

omit [DecidableEq V] in
theorem ordinary_explicit (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (q : ℕ) (hq : 48 ≤ q)
    (hr : G.maxDegree + 5 ≤ 2*q ∨ (49 ≤ q ∧ G.maxDegree + 4 ≤ 2*q) ∨
      (74 ≤ q ∧ G.maxDegree + 3 ≤ 2*q)) : G.Colorable q := by
  classical
  let _ : NeZero q := ⟨by omega⟩
  obtain ⟨f, -, hf⟩ := matching_explicit G hG q hq hr (fun _ => (Finset.univ : Finset (Fin q)))
    (fun _ => by simp) (fun _ _ => id) (fun _ _ => Function.injective_id)
    (fun _ _ _ _ _ => eq_comm)
  exact ⟨SimpleGraph.Coloring.mk f fun {v w} h => (hf v w h).symm⟩

omit [DecidableEq V] in
/-- The target holds in all degrees from 93, and for odd degrees
from 91. -/
theorem large_degree (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (hd : 93 ≤ G.maxDegree ∨ (91 ≤ G.maxDegree ∧ G.maxDegree % 2 = 1)) :
    G.Colorable ((G.maxDegree+1)/2 + 2) :=
  ordinary_explicit G hG _ (by omega) (by omega)

omit [DecidableEq V] in
/-- The sharper ceiling in Reed's original formulation also follows
in all degrees from 144. -/
theorem reed_large (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (hd : 144 ≤ G.maxDegree) : G.Colorable ((G.maxDegree+2)/2 + 1) :=
  ordinary_explicit G hG _ (by omega) (by omega)


section Holes
variable {U D : Type} [DecidableEq U] [DecidableEq D] [Fintype D]
    (G : SimpleGraph U) (S : Finset U) (N : U → Finset U)
    (hN : ∀ u z, z ∈ N u ↔ z ∈ S ∧ G.Adj u z)
    (P : (U → D) → U → Prop)
    (hP : ∀ f u, P f u ↔ ∀ x ∈ S, x ≠ u → ∀ y ∈ S, y ≠ u → G.Adj x y → f x ≠ f y)
    (noc : ¬ ∃ f : U → D, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y)
    (cap : ∀ u, (N u).card ≤ Fintype.card D)

omit [DecidableEq U] in
include hN hP noc cap in
/-- An uncolored vertex sees every color exactly once. -/
lemma hole_full (u : U) (f : U → D) (hf : P f u) :
    (∀ i, ∃ z ∈ N u, f z = i) ∧ Set.InjOn f (N u : Set U) := by
  classical
  have him : (N u).image f = univ := by
    apply eq_univ_of_forall
    intro i
    by_contra h
    have miss (z : U) (hz : z ∈ S) (e : G.Adj u z) : f z ≠ i :=
      fun he => h (mem_image.mpr ⟨z,(hN u z).mpr ⟨hz,e⟩,he⟩)
    apply noc
    refine ⟨update f u i, ?_⟩
    intro x hx y hy he
    by_cases ex : x = u
    · subst x
      rw [update_self, update_of_ne he.ne.symm]
      exact (miss y hy he).symm
    by_cases ey : y = u
    · subst y
      rw [update_self, update_of_ne he.ne]
      exact miss x hx he.symm
    rw [update_of_ne ex, update_of_ne ey]
    exact (hP f u).mp hf x hx ex y hy ey he
  exact ⟨fun i => mem_image.mp (him ▸ mem_univ i),
    injOn_of_card_image_eq (le_antisymm card_image_le (by rw [him,card_univ]; exact cap u))⟩

include hN hP noc cap in
/-- Slide the vacancy across an edge. -/
lemma slide (u : U) (f : U → D) (hf : P f u) (w : U) (hw : w ∈ N u) :
    P (update f u (f w)) w := by
  have hi := (hole_full G S N hN P hP noc cap u f hf).2
  refine (hP _ _).mpr ?_
  intro x hx hx' y hy hy' e
  by_cases ex : x = u
  · subst x
    rw [update_self, update_of_ne e.ne.symm]
    exact fun h => hy' (hi ((hN u y).mpr ⟨hy,e⟩) hw h.symm)
  by_cases ey : y = u
  · subst y
    rw [update_self, update_of_ne e.ne]
    exact fun h => hx' (hi ((hN u x).mpr ⟨hx,e.symm⟩) hw h)
  rw [update_of_ne ex, update_of_ne ey]
  exact (hP f u).mp hf x hx ex y hy ey e

open Relation
variable (v : U) (I : U → Prop) (hI : ∀ x, I x ↔ x ∈ S ∧ x ≠ v ∧ x ∉ N v)
    (R : U → U → Prop) (hR : ∀ x y, R x y ↔ I x ∧ I y ∧ G.Adj x y)
    (full : ∀ (f : U → D), P f v →
      (∀ i, ∃ z ∈ N v, f z = i) ∧ Set.InjOn f (N v : Set U))
    (mov : ∀ u (f : U → D), P f u → ∀ w ∈ N u, P (update f u (f w)) w)

omit [DecidableEq U] [Fintype D] in
include hN hP hI hR full in
/-- A component away from the closed neighborhood must link any two
neighbors of the vacancy. Otherwise exchange their colors on one side. -/
lemma bridge (hg : G.CliqueFree 3) (f : U → D) (hf : P f v)
    (a b : U) (ha : a ∈ N v) (hb : b ∈ N v) (hab : a ≠ b) :
    ∃ x y, I x ∧ G.Adj a x ∧ ReflTransGen R x y ∧ G.Adj y b := by
  classical
  by_contra h
  let X (z : U) := z = a ∨ ∃ x, I x ∧ G.Adj a x ∧ ReflTransGen R x z
  have internal (x y : U) (hx : I x) (p : ReflTransGen R x y) : I y := by
    rcases p.cases_tail with rfl | ⟨z,_,hz⟩
    · exact hx
    · exact ((hR _ _).mp hz).2.1
  have extN (z : U) (hz : z ∈ N v) : X z → z = a := by
    rintro (e | ⟨x,hx,_,p⟩)
    · exact e
    · exact ((hI _ |>.mp (internal x z hx p)).2.2 hz).elim
  have hi := (full f hf).2
  have cut (x y : U) (hy : y ∈ S) (ev : y ≠ v) (e : G.Adj x y)
      (hx : X x) (ho : ¬ X y) : Equiv.swap (f a) (f b) (f y) = f y := by
    have hyn : y ∈ N v := by
      by_contra hy'
      have iy := (hI y).mpr ⟨hy,ev,hy'⟩
      apply ho
      right
      rcases hx with rfl | ⟨z,iz,az,p⟩
      · exact ⟨y,iy,e,.refl⟩
      · exact ⟨z,iz,az,p.tail ((hR _ _).mpr ⟨internal _ _ iz p,iy,e⟩)⟩
    apply Equiv.swap_apply_of_ne_of_ne
    · exact fun he => ho (.inl (hi hyn ha he))
    · intro he
      have hyb := hi hyn hb he
      subst y
      rcases hx with rfl | ⟨z,iz,az,p⟩
      · exact hg {v,x,b} (is3Clique_iff.mpr
          ⟨v,x,b,((hN _ _).mp ha).2,((hN _ _).mp hb).2,e,rfl⟩)
      · exact h ⟨z,x,iz,az,p,e⟩
  let τ := Equiv.swap (f a) (f b)
  let g := fun z => if X z then τ (f z) else f z
  have hp : P g v := by
    refine (hP _ _).mpr ?_
    intro x hx vx y hy vy e
    have ne := (hP _ _).mp hf x hx vx y hy vy e
    by_cases h1 : X x <;> by_cases h2 : X y <;> simp only [g,h1,h2,if_pos]
    · exact τ.injective.ne ne
    · exact (τ.injective.ne ne).trans_eq (cut x y hy vy e h1 h2)
    · exact ((τ.injective.ne ne.symm).trans_eq (cut y x hx vx e.symm h2 h1)).symm
    · exact ne
  have h1 : X a := .inl rfl
  have h2 : ¬ X b := fun hx => hab (extN b hb hx).symm
  apply hab
  apply (full g hp).2 ha hb
  simp [g,h1,h2,τ]

omit [DecidableEq D] [Fintype D] in
include hN hI hR mov in
lemma slide_walk (x y : U) (p : ReflTransGen R x y) (f : U → D) (hf : P f x) :
    ∃ g, P g y ∧ ∀ z, ¬ ReflTransGen R x z → g z = f z := by
  induction p with
  | refl => exact ⟨f,hf,fun _ _ => rfl⟩
  | @tail a b p e ih =>
    obtain ⟨g,hg,hfix⟩ := ih
    obtain ⟨_,ib,ab⟩ := (hR _ _).mp e
    refine ⟨_,mov a g hg b ((hN _ _).mpr ⟨((hI _).mp ib).1,ab⟩),?_⟩
    intro z hz
    rw [update_of_ne (show z ≠ a from fun he => hz (he ▸ p)),hfix z hz]

omit [DecidableEq D] [Fintype D] in
include hN hI hR full mov in
/-- Traverse the cycle through a component. Only two neighbors of v
change colors. Thus the first interior color is forced by the exit,
even if the walk visits an interior vertex more than once. -/
lemma rotate_hole (hv : v ∈ S) (f : U → D) (hf : P f v)
    (a b : U) (ha : a ∈ N v) (hb : b ∈ N v) (hab : a ≠ b)
    (x y : U) (ix : I x) (ax : G.Adj a x) (p : ReflTransGen R x y) (yb : G.Adj y b) :
    f x = f b ∧ ∃ g, P g v ∧ g b = f a ∧
      ∀ z, I z → ¬ ReflTransGen R x z → g z = f z := by
  have av := ((hN _ _).mp ha).2.ne.symm
  have h0 := mov v f hf a ha
  have h1 := mov a _ h0 x ((hN _ _).mpr ⟨((hI _).mp ix).1,ax⟩)
  rw [update_of_ne ((hI _).mp ix).2.1] at h1
  obtain ⟨g,hg,hfix⟩ := slide_walk G S N hN P v I hI R hR mov x y p _ h1
  have inv (z : U) (hz : ¬ I z) : g z = update (update f v (f a)) a (f x) z := by
    apply hfix
    intro hz'
    rcases hz'.cases_tail with rfl | ⟨w,_,wz⟩
    · exact hz ix
    · exact hz ((hR _ _).mp wz).2.1
  have gv : g v = f a := by
    rw [inv _ (fun h => ((hI v).mp h).2.1 rfl), update_of_ne av.symm, update_self]
  have h2 := mov y g hg b ((hN _ _).mpr ⟨((hN _ _).mp hb).1,yb⟩)
  have h3 := mov b _ h2 v ((hN _ _).mpr ⟨hv,((hN _ _).mp hb).2.symm⟩)
  have iy : I y := by
    rcases p.cases_tail with rfl | ⟨w,_,wy⟩
    · exact ix
    · exact ((hR _ _).mp wy).2.1
  rw [update_of_ne ((hI _).mp iy).2.1.symm, gv] at h3
  have fix (z : U) (hz : z ∈ N v) (ez : z ≠ b) :
      update (update g y (g b)) b (f a) z = update f a (f x) z := by
    have zy : z ≠ y := fun e => ((hI _).mp iy).2.2 (e ▸ hz)
    rw [update_of_ne ez, update_of_ne zy, inv z (fun h => ((hI _).mp h).2.2 hz)]
    by_cases e : z = a
    · rw [e,update_self,update_self]
    · rw [update_of_ne e,update_of_ne e,update_of_ne ((hN _ _).mp hz).2.ne.symm]
  constructor
  · obtain ⟨z,hz,he⟩ := (full _ h3).1 (f b)
    by_cases ez : z = b
    · rw [ez,update_self] at he
      exact (hab ((full f hf).2 ha hb he)).elim
    rw [fix z hz ez] at he
    by_cases za : z = a
    · rwa [za,update_self] at he
    rw [update_of_ne za] at he
    exact (ez ((full f hf).2 hz hb he)).elim
  · refine ⟨_,h3,update_self _ _ _,?_⟩
    intro z iz nz
    have zy : z ≠ y := fun e => nz (e ▸ p)
    have za : z ≠ a := fun e => ((hI _).mp iz).2.2 (e.symm ▸ ha)
    have zb : z ≠ b := fun e => ((hI _).mp iz).2.2 (e.symm ▸ hb)
    rw [update_of_ne zb, update_of_ne zy, hfix _ nz, update_of_ne za,
      update_of_ne ((hI _).mp iz).2.1]

omit [Fintype D] in
include hN hP full mov in
/-- Two rotations. A component shared by the two bridges would force
two different colors at the same interior vertex. Rotating through
the other component changes the required color but leaves that vertex
untouched. This rules out a third neighbor. -/
lemma no_three (hg : G.CliqueFree 3) (hv : v ∈ S) (f : U → D) (hf : P f v)
    (a b c : U) (ha : a ∈ N v) (hb : b ∈ N v) (hc : c ∈ N v)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  let I (x : U) := x ∈ S ∧ x ≠ v ∧ x ∉ N v
  let R (x y : U) := I x ∧ I y ∧ G.Adj x y
  have hsym : Std.Symm R := ⟨fun _ _ e => ⟨e.2.1,e.1,e.2.2.symm⟩⟩
  have link := bridge G S N hN P hP v I (fun _ => Iff.rfl) R
    (fun _ _ => Iff.rfl) full hg f hf
  have rot := rotate_hole G S N hN P v I (fun _ => Iff.rfl) R
    (fun _ _ => Iff.rfl) full mov hv
  obtain ⟨x,y,ix,ax,p,yb⟩ := link a b ha hb hab
  obtain ⟨z,w,iz,cz,r,wb⟩ := link c b hc hb hbc.symm
  have e := (rot f hf a b ha hb hab x y ix ax p yb).1
  have ne : f b ≠ f c := fun h => hbc ((full f hf).2 hb hc h)
  have sep : ¬ ReflTransGen R z x := by
    intro q
    have eq := (rot f hf a c ha hc hac x z ix ax
      (ReflTransGen.stdSymm.symm _ _ q) cz.symm).1
    exact ne (e.symm.trans eq)
  obtain ⟨g,hg',gb,fix⟩ := (rot f hf c b hc hb hbc.symm z w iz cz r wb).2
  have eq := (rot g hg' a b ha hb hab x y ix ax p yb).1
  rw [fix x ix sep,gb,e] at eq
  exact ne eq

end Holes

/-- Brooks for triangle-free graphs by moving a single vacancy.
The strict degree case also gives the elementary greedy bound. -/
theorem brooks_triangle_free {U : Type} [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
    (hg : G.CliqueFree 3) (q : ℕ) (hq : 0 < q) (hd : G.maxDegree ≤ q)
    (hs : G.maxDegree < q ∨ 3 ≤ q) : G.Colorable q := by
  classical
  have paint (S : Finset U) : ∃ f : U → Fin q, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0,hq⟩,by simp⟩
    | @insert v T hv ih =>
      obtain ⟨f,hf⟩ := ih
      let S := insert v T
      let N (x : U) := S ∩ G.neighborFinset x
      let P (g : U → Fin q) (u : U) :=
        ∀ x ∈ S, x ≠ u → ∀ y ∈ S, y ≠ u → G.Adj x y → g x ≠ g y
      have hN (x z : U) : z ∈ N x ↔ z ∈ S ∧ G.Adj x z := by simp [N]
      have hcard (x : U) : (N x).card ≤ G.maxDegree :=
        (card_le_card inter_subset_right).trans
          ((G.card_neighborFinset_eq_degree x).le.trans (G.degree_le_maxDegree x))
      have hcap (x : U) : (N x).card ≤ Fintype.card (Fin q) := by
        rw [Fintype.card_fin]
        exact (hcard x).trans hd
      have hp : P f v := by
        intro x hx ex y hy ey h
        exact hf x ((mem_insert.mp hx).resolve_left ex) y ((mem_insert.mp hy).resolve_left ey) h
      by_contra hn
      have full := hole_full G S N hN P (fun _ _ => Iff.rfl) hn hcap v
      have move := slide G S N hN P (fun _ _ => Iff.rfl) hn hcap
      have cov := (full f hp).1
      rcases hs with h | h
      · have he : (N v).image f = univ :=
          eq_univ_of_forall fun i => mem_image.mpr (cov i)
        have he' := (card_image_le (s := N v) (f := f)).trans (hcard v)
        rw [he,card_univ,Fintype.card_fin] at he'
        exact h.not_ge he'
      obtain ⟨a,ha,ea⟩ := cov ⟨0,by omega⟩
      obtain ⟨b,hb,eb⟩ := cov ⟨1,by omega⟩
      obtain ⟨c,hc,ec⟩ := cov ⟨2,by omega⟩
      apply no_three G S N hN P (fun _ _ => Iff.rfl) v full move hg (mem_insert_self _ _)
        f hp a b c ha hb hc
      · intro e
        rw [e,eb] at ea
        exact absurd (congrArg Fin.val ea) (by norm_num)
      · intro e
        rw [e,ec] at ea
        exact absurd (congrArg Fin.val ea) (by norm_num)
      · intro e
        rw [e,ec] at eb
        exact absurd (congrArg Fin.val eb) (by norm_num)
  obtain ⟨f,hf⟩ := paint univ
  exact ⟨SimpleGraph.Coloring.mk f fun {_ _} h => hf _ (mem_univ _) _ (mem_univ _) h⟩

/-- Each doubling adds a matching between the two copies of vertices
still below degree d. In particular, we can restrict bounded-degree
coloring questions to regular graphs without creating triangles. -/
theorem reduce_to_regular (d q : ℕ)
    (hr : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.CliqueFree 3 → H.IsRegularOfDegree d → H.Colorable q) (k : ℕ) :
    ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj],
      G.CliqueFree 3 → (∀ v, G.degree v ≤ d) → (∀ v, d ≤ G.degree v + k) → G.Colorable q := by
  classical
  induction k with
  | zero =>
    intro U _ G _ hg hu hl
    exact hr U G hg (fun v => le_antisymm (hu v) (by simpa using hl v))
  | succ k ih =>
    intro U _ G _ hg hu hl
    let H : SimpleGraph (U × Bool) :=
      { Adj := fun x y => (x.2 = y.2 ∧ G.Adj x.1 y.1) ∨
            (x.2 ≠ y.2 ∧ x.1 = y.1 ∧ G.degree x.1 < d)
        symm := ⟨by
          rintro ⟨x,b⟩ ⟨y,c⟩ (⟨h,h'⟩ | ⟨h,e,t⟩)
          · exact .inl ⟨h.symm,h'.symm⟩
          · change x = y at e
            subst y
            exact .inr ⟨h.symm,rfl,t⟩⟩
        loopless := ⟨by
          rintro x (⟨_,h⟩ | ⟨h,_⟩)
          · exact h.ne rfl
          · exact h rfl⟩ }
    have hfree : H.CliqueFree 3 := by
      intro s hs
      obtain ⟨⟨x,b⟩,⟨y,c⟩,⟨z,e⟩,h1,h2,h3,-⟩ := is3Clique_iff.mp hs
      have hf : G.Adj x y → G.Adj x z → G.Adj y z → False := fun h h' h'' =>
        hg {x,y,z} (is3Clique_iff.mpr ⟨_,_,_,h,h',h'',rfl⟩)
      cases b <;> cases c <;> cases e <;> simp [H] at h1 h2 h3 <;>
        first | exact hf h1 h2 h3 | grind [SimpleGraph.irrefl]
    have hdeg (p : U × Bool) : H.degree p =
        G.degree p.1 + if G.degree p.1 < d then 1 else 0 := by
      obtain ⟨v,b⟩ := p
      let S := (G.neighborFinset v).image fun w => (w,b)
      have hcard : S.card = G.degree v := by
        rw [card_image_of_injective _ (by intro x y h; exact congrArg Prod.fst h),
          card_neighborFinset_eq_degree]
      have he : H.neighborFinset (v,b) = if G.degree v < d then insert (v,!b) S else S := by
        ext ⟨w,c⟩
        by_cases h : G.degree v < d <;> cases b <;> cases c <;>
          simp [H, S, h, eq_comm]
      have hn : (v,!b) ∉ S := by cases b <;> simp [S]
      rw [← card_neighborFinset_eq_degree, he]
      by_cases hv : G.degree v < d <;> simp [hv, card_insert_of_notMem hn, hcard]
    have hb (p : U × Bool) : H.degree p ≤ d ∧ d ≤ H.degree p + k := by
      rw [hdeg]
      have := hu p.1
      have := hl p.1
      split <;> omega
    obtain ⟨f⟩ := ih _ H hfree (fun p => (hb p).1) (fun p => (hb p).2)
    exact ⟨SimpleGraph.Coloring.mk (fun v => f (v,false))
      fun {_ _} h => f.valid (.inl ⟨rfl,h⟩)⟩

end

/-- The first remaining degree. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
    H.CliqueFree 3 → H.IsRegularOfDegree 6 → H.Colorable 5

/-- Only the bounded set of even regular degrees 8 through 92. -/
def H2 : Prop :=
  ∀ p : ℕ, 4 ≤ p → p ≤ 46 →
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.CliqueFree 3 → H.IsRegularOfDegree (2*p) → H.Colorable (p+2)

theorem main : H1 → H2 → type_of% @OMA.S_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree.main := by
  intro h1 h2 U _ G _ hg
  apply SimpleGraph.chromaticNumber_le_iff_colorable.mpr
  by_cases hsmall : G.maxDegree ≤ 5
  · exact brooks_triangle_free G hg _ (by omega) (by omega) (by omega)
  by_cases hlarge : 93 ≤ G.maxDegree
  · exact large_degree G hg (.inl hlarge)
  let p := (G.maxDegree + 1) / 2
  have hr : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.CliqueFree 3 → H.IsRegularOfDegree (2*p) → H.Colorable (p+2) := by
    by_cases hp : p = 3
    · rw [hp]
      exact h1
    exact h2 p (by dsimp [p] at *; omega) (by dsimp [p]; omega)
  exact reduce_to_regular (2*p) (p+2) hr (2*p) U G hg
    (fun v => (G.degree_le_maxDegree v).trans (by dsimp [p]; omega))
    (fun v => Nat.le_add_left _ _)

end OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R2
