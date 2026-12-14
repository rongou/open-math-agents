import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H1_R1

-- Reduction of Erdos23.erdos_23.variants.n5.R2.H1.R1.H2.
-- Credit: @rickykalia

/-!
The neighbor-degree cap alone rules out the range of 121 to 124 edges.
The remaining ranges are 100 to 112 and 113 to 120 edges. All other
hypotheses are inherited from steveDOTdigital's parent reduction (#4937).

YOHSUKE-TAKAHASHI's merged sibling (#20722) already gives a coloring
for 122 and above and handles cases at 120 and 121 with an adjacent-pair
deletion that maps to the five-cycle. The refinement here is the
exclusion at 121 using the cap alone.

The dense exclusion below adapts the existing Erdős 23 degree-excess
and degree-deficit proof. It compares the degree-square moment with
the total low-degree supply available to vertices of degree at least ten.

As a mathematical corollary, a triangle-free graph with 121 edges has
some vertex with neighbor-degree sum at least 96. Otherwise the cap
would hold everywhere and the exclusion would apply. The neighborhood
is independent, so its cut leaves at most 25 monochromatic edges.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H2_R1

open Finset
open scoped Classical

private lemma pointwise (x : ℤ) :
    let low (x : ℤ) := max (10 - x) 0
    let belowNine (x : ℤ) := max (9 - x) 0
    let excess (x : ℤ) := max (x - 10) 0
    let high (x : ℤ) : ℤ := if 10 ≤ x then 1 else 0
    low x - excess x = 10 - x ∧
    low x + excess x + 2 * belowNine x ≤ (x-10)^2 ∧
    high x = 1 - low x + belowNine x ∧
    high x * (10*x-95) = 5 * high x + 10 * excess x ∧
    x * low x ≤ 9 * low x - 2 * belowNine x := by
  intro low belowNine excess high
  rcases le_or_gt x 8 with h | h
  · have prod := mul_nonneg (show 0 ≤ 9-x by omega) (show 0 ≤ 8-x by omega)
    simp [low, excess, belowNine, high, show ¬10 ≤ x by omega,
      max_eq_left (by omega : 0 ≤ 10-x), max_eq_left (by omega : 0 ≤ 9-x),
      max_eq_right (by omega : x-10 ≤ 0)]
    repeat' constructor
    all_goals nlinarith
  · rcases le_or_gt x 10 with h' | h'
    · interval_cases x <;> dsimp only [low, belowNine, excess, high] <;> decide
    · have prod := mul_nonneg (show 0 ≤ x-10 by omega) (show 0 ≤ x-11 by omega)
      simp [low, excess, belowNine, high, show 10 ≤ x by omega,
        max_eq_right (by omega : 9-x ≤ 0)]
      repeat' constructor
      all_goals nlinarith

private lemma weighted_swap (w : Fin 25 → Fin 25 → ℤ) (sym : ∀ i j, w i j = w j i)
    (a b : Fin 25 → ℤ) :
    (∑ i, a i * ∑ j, w i j * b j) = ∑ j, b j * ∑ i, w j i * a i := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [sym i j]
  ring

/-- The high-density exclusion uses only symmetry and 0/1 entries. -/
private theorem no_dense (m : ℤ) (hm : 121 ≤ m) (hm' : m ≤ 124)
    (w : Fin 25 → Fin 25 → ℤ) (sym : ∀ i j, w i j = w j i)
    (bits : ∀ i j, w i j = 0 ∨ w i j = 1)
    (mass : (∑ i, ∑ j, w i j) = 2*m)
    (cap : ∀ i, (∑ j, w i j * ∑ k, w j k) ≤ m-26) : False := by
  let low (x : ℤ) := max (10 - x) 0
  let belowNine (x : ℤ) := max (9 - x) 0
  let excess (x : ℤ) := max (x - 10) 0
  let high (x : ℤ) : ℤ := if 10 ≤ x then 1 else 0
  have rowInequalities (x : ℤ) : low x - excess x = 10 - x ∧
      low x + excess x + 2 * belowNine x ≤ (x-10)^2 ∧
      high x = 1 - low x + belowNine x ∧
      high x * (10*x-95) = 5 * high x + 10 * excess x ∧
      x * low x ≤ 9 * low x - 2 * belowNine x := pointwise x
  let d := fun i => ∑ j, w i j
  change (∑ i, d i) = 2*m at mass
  change ∀ i, (∑ j, w i j * d j) ≤ m-26 at cap
  have nonneg (i j) : 0 ≤ w i j := by rcases bits i j with h | h <;> omega
  have single (f : Fin 25 → ℤ) :
      (∑ i, ∑ j, w i j * f j) = ∑ j, f j * d j := by
    simpa [d] using weighted_swap w sym (fun _ => 1) f
  have sq : (∑ i, d i * d i) ≤ 25*(m-26) := by
    rw [← single]
    simpa [mul_sub] using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => cap i)
  have sum_rule (f g : Fin 25 → ℤ) (h : ∀ i, f i ≤ g i) :
      (∑ i, f i) ≤ ∑ i, g i := Finset.sum_le_sum fun i _ => h i
  have e := sum_rule _ _ fun i => (rowInequalities (d i)).2.1
  have s := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 25))) rfl
    (fun i _ => (rowInequalities (d i)).1)
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 25))) rfl
    (fun i _ => (rowInequalities (d i)).2.2.1)
  have p := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 25))) rfl
    (fun i _ => (show high (d i)*(10*d i-(m-26)) =
        (126-m)*high (d i)+10*excess (d i) by
      linarith [(rowInequalities (d i)).2.2.2.1]))
  have sup := sum_rule _ _ fun i => (rowInequalities (d i)).2.2.2.2
  have demand (i : Fin 25) :
      high (d i) * (10*d i-(m-26)) ≤ ∑ j, w i j * low (d j) := by
    by_cases hi : 10 ≤ d i
    · simp only [high, if_pos hi, one_mul]
      have a := sum_rule _ _ fun j => mul_le_mul_of_nonneg_left
        (le_max_left (10-d j) 0) (nonneg i j)
      change 10*d i-(m-26) ≤ ∑ j, w i j * max (10-d j) 0
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at a
      change d i * 10 - _ ≤ _ at a
      linarith [cap i]
    · simp only [high, if_neg hi, zero_mul]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (nonneg i j) (le_max_right _ _)
  have t := sum_rule _ _ demand
  rw [single] at t
  simp_rw [mul_comm (low _) (d _)] at t
  have expand (i : Fin 25) : (d i-10)^2 = d i*d i-20*d i+100 := by ring
  simp_rw [expand] at e
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e s h p sup
  norm_num at e s h
  have b0 : 0 ≤ ∑ i, belowNine (d i) :=
    Finset.sum_nonneg fun i _ => le_max_right _ _
  have small : m = 121 := by
    by_contra hm0
    interval_cases m <;> omega
  subst m
  have supply : 45 + 7 * (∑ i, belowNine (d i)) ≤ 4 * ∑ i, low (d i) := by
    linarith only [s,h,p,sup,t,mass]
  have moment : 2 * (∑ i, low (d i)) + 2 * (∑ i, belowNine (d i)) ≤ 43 := by
    linarith only [sq,e,s,mass]
  by_cases large : ∃ i, 11 ≤ d i
  · obtain ⟨i, hi⟩ := large
    have a := sum_rule _ _ fun j => mul_le_mul_of_nonneg_left
      (le_max_left (9-d j) 0) (nonneg i j)
    have b := sum_rule _ _ fun j =>
      (show w i j * max (9-d j) 0 ≤ belowNine (d j) by
        rcases bits i j with hj | hj <;> simp [hj, belowNine])
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at a
    change d i * 9 - _ ≤ _ at a
    have deficit : 4 ≤ ∑ j, belowNine (d j) := by linarith only [a,b,hi,cap i]
    omega
  · have z : (∑ i, excess (d i)) = 0 := Finset.sum_eq_zero fun i _ => by
      have := not_exists.mp large i
      simp [excess, max_eq_right (by omega : d i-10 ≤ 0)]
    omega

/-- The neighbor-degree cap excludes graphs on 25 vertices with
121 through 124 edges, counted as in the Left to Solve reduction. -/
theorem excludes_dense (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (m : ℕ) (hm : 121 ≤ m) (hm' : m ≤ 124) :
    let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
    let d (i : Fin 25) := ∑ j, w i j
    let S := ∑ i, d i
    S = 2*m → (∀ v, 2*(∑ j, w v j*d j)+51 ≤ S) → False := by
  intro w d S mass cap
  apply no_dense (m : ℤ) (by exact_mod_cast hm) (by exact_mod_cast hm')
    (fun i j => (w i j : ℤ))
  · intro i j
    by_cases h : G.Adj i j
    · simp [w, h, h.symm]
    · have hr : ¬ G.Adj j i := fun hr => h hr.symm
      simp [w, h, hr]
  · intro i j
    by_cases h : G.Adj i j <;> simp [w, h]
  · exact_mod_cast mass
  · intro i
    have a := cap i
    rw [mass] at a
    have b : (∑ j, w i j * d j) + 26 ≤ m := by omega
    apply le_sub_iff_add_le.mpr
    exact_mod_cast b

/-- The original hypotheses for graphs with 100 to 112 edges. -/
def H1 : Prop := ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
  let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
  let d (i : Fin 25) := ∑ j, w i j
  let S := ∑ i, d i
  200 ≤ S → S ≤ 224 →
  (¬ ∃ g : Fin 25 → Fin 5, ∀ i j, G.Adj i j → g j=g i+1 ∨ g i=g j+1) →
  (∀ v, 2*(∑ j, w v j*d j)+51 ≤ S) →
  (∀ W : Finset (Fin 25), ∀ b : Fin 25 → Bool,
    (∀ i ∈ W, ∀ j ∈ W, G.Adj i j → b i ≠ b j) →
    (∑ i ∈ W, ∑ j ∈ W, w i j)+102 ≤ S) →
  ∀ a b c d e : Fin 25, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a →
    (∃ u, ¬G.Adj u a ∧ ¬G.Adj u b ∧ ¬G.Adj u c ∧ ¬G.Adj u d ∧ ¬G.Adj u e) →
    ∃ f : Fin 25 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then 1 else 0) ≤ (50:ℕ)

/-- The original hypotheses for graphs with 113 to 120 edges. -/
def H2 : Prop := ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
  let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
  let d (i : Fin 25) := ∑ j, w i j
  let S := ∑ i, d i
  226 ≤ S → S ≤ 240 →
  (¬ ∃ g : Fin 25 → Fin 5, ∀ i j, G.Adj i j → g j=g i+1 ∨ g i=g j+1) →
  (∀ v, 2*(∑ j, w v j*d j)+51 ≤ S) →
  (∀ W : Finset (Fin 25), ∀ b : Fin 25 → Bool,
    (∀ i ∈ W, ∀ j ∈ W, G.Adj i j → b i ≠ b j) →
    (∑ i ∈ W, ∑ j ∈ W, w i j)+102 ≤ S) →
  ∀ a b c d e : Fin 25, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a →
    (∃ u, ¬G.Adj u a ∧ ¬G.Adj u b ∧ ¬G.Adj u c ∧ ¬G.Adj u d ∧ ¬G.Adj u e) →
    ∃ f : Fin 25 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then 1 else 0) ≤ (50:ℕ)

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1.H2 := by
  classical
  intro lowerRange upperRange G tri w d S lower upper noMap cap induced
  intro a b c x e hab hbc hcx hxe hea undominated
  have rowDegree (i : Fin 25) : d i = G.degree i := by
    simp only [d, w, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter,
      Finset.card_filter]
  have mass : S = 2 * G.edgeFinset.card := by
    change (∑ i, d i) = _
    simp only [rowDegree]
    exact G.sum_degrees_eq_twice_card_edges
  have retained : S ≤ 240 := by
    by_contra! dense
    exact excludes_dense G G.edgeFinset.card (by omega) (by omega) mass cap
  by_cases inLower : S ≤ 224
  · exact lowerRange G tri lower inLower noMap cap induced a b c x e hab hbc hcx hxe hea undominated
  · have inUpper : 226 ≤ S := by
      rw [mass] at inLower ⊢
      omega
    exact upperRange G tri inUpper retained noMap cap induced a b c x e hab hbc hcx hxe hea undominated

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H2_R1
