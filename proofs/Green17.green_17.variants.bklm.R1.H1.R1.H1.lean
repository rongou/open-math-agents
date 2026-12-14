import OMAReductions.R_Green17_green_17_variants_bklm_R1_H1_R1

/-!
The target is the merged reduction reductions/Green17.green_17.variants.bklm.R2.lean,
credited to @survexman. SPDX-License-Identifier: Apache-2.0

Fix independently in each coordinate either the second or the third point of the progression.
Conditional on the fixed symbols, the two other functions depend on disjoint sets of random
bits. Box Cauchy-Schwarz eliminates both. The resulting four corners have exactly the swap
distribution with free-coordinate probability three quarters, as checked on one coordinate.
The product law then gives the result in every dimension.
-/

namespace RestrictedBox
open scoped BigOperators

private abbrev V (n : ℕ) (A : Type) := Fin n → A

private noncomputable def mass {n : ℕ} {A : Type} [Fintype A]
    (p : A → ℚ) (F : V n A → ℝ) : ℝ :=
  ∑ x, (∏ i, (p (x i) : ℝ)) * F x

private def uniform (A : Type) [Fintype A] (_ : A) : ℚ := (Fintype.card A : ℚ)⁻¹

private lemma mass_uniform {n : ℕ} {A : Type} [Fintype A] (F : V n A → ℝ) :
    mass (uniform A) F = 𝔼 x, F x := by
  simp [mass, uniform, Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul, ← Finset.mul_sum]

private lemma mass_pair {n : ℕ} {A B : Type} [Fintype A] [Fintype B]
    (p : A → ℚ) (q : B → ℚ) (F : V n A → V n B → ℝ) :
    (mass p fun x ↦ mass q (F x)) =
    mass (fun t : A × B ↦ p t.1 * q t.2) (fun t ↦ F (fun i ↦ (t i).1) (fun i ↦ (t i).2)) := by
  classical
  unfold mass
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ A) (fun _ ↦ B)
  symm
  calc
    _ = ∑ t : V n A × V n B, (∏ i, (p (t.1 i) : ℝ)) *
          ((∏ i, (q (t.2 i) : ℝ)) * F t.1 t.2) := by
      apply Fintype.sum_equiv e
      intro t
      simp [e, Finset.prod_mul_distrib, mul_assoc]
    _ = _ := by simp [Fintype.sum_prod_type, Finset.mul_sum]

private def pushed {A B : Type} [Fintype A] [DecidableEq B]
    (p : A → ℚ) (u : A → B) (b : B) := ∑ a, if u a = b then p a else 0

private lemma mass_map {n : ℕ} {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (p : A → ℚ) (u : A → B) (F : V n B → ℝ) :
    mass p (fun a ↦ F (fun i ↦ u (a i))) = mass (pushed p u) F := by
  classical
  unfold mass pushed
  push_cast
  simp_rw [Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [apply_ite (fun r : ℚ ↦ (r : ℝ)), Rat.cast_zero]
  let y : V n B := fun i ↦ u (x i)
  change _ = ∑ b : V n B, (∏ i, if y i = b i then (p (x i) : ℝ) else 0) * F b
  simp_rw [Fintype.prod_ite_zero, ← funext_iff, ite_mul, zero_mul]
  simp [y]

private lemma mass_compare {n : ℕ} {A B T : Type} [Fintype A] [Fintype B]
    [Fintype T] [DecidableEq T] (p : A → ℚ) (q : B → ℚ) (u : A → T) (v : B → T)
    (hu : pushed p u = pushed q v) (F : V n T → ℝ) :
    mass p (fun a ↦ F (fun i ↦ u (a i))) = mass q (fun b ↦ F (fun i ↦ v (b i))) := by
  rw [mass_map, mass_map, hu]

private noncomputable abbrev avg {A : Type} [Fintype A] (F : A → ℝ) := 𝔼 x, F x

private lemma avg_sq {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) :
    avg f ^ 2 ≤ avg (fun x ↦ f x ^ 2) := by
  have hc : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : (∑ x, f x) ^ 2 ≤ (Fintype.card A : ℝ) * ∑ x, f x ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f))
  simp only [avg, Fintype.expect_eq_sum_div_card, div_pow]
  apply (div_le_div_iff₀ (sq_pos_of_pos hc) hc).2
  nlinarith [mul_le_mul_of_nonneg_right hs hc.le]

private lemma avg_four {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) :
    avg f ^ 4 ≤ avg (fun x ↦ f x ^ 4) := by
  calc
    avg f ^ 4 = (avg f ^ 2) ^ 2 := by ring
    _ ≤ (avg fun x ↦ f x ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (avg_sq _) _
    _ ≤ _ := by
      have hh (x : ℝ) : (x ^ 2) ^ 2 = x ^ 4 := by ring
      exact (avg_sq (fun x ↦ f x ^ 2)).trans_eq (congrArg avg (funext (fun x ↦ hh (f x))))

private lemma bounded_sq {A : Type} [Fintype A] [Nonempty A]
    (g f : A → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    (avg fun x ↦ g x * f x) ^ 2 ≤ avg (fun x ↦ f x ^ 2) := by
  apply (avg_sq _).trans
  apply Finset.expect_le_expect
  intro x _
  rw [mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  simpa using (pow_le_pow_left₀ (abs_nonneg (g x)) (hg x) 2)

private lemma avg_prod {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    avg f = avg (fun a ↦ avg fun b ↦ f (a,b)) := by
  simp [avg, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type,
    ← Finset.sum_div, div_div, mul_comm]

private lemma avg_square_expand {A : Type} [Fintype A] (f : A → ℝ) :
    avg f ^ 2 = avg (fun t : A × A ↦ f t.1 * f t.2) := by
  rw [avg_prod (fun t : A × A ↦ f t.1 * f t.2), sq]
  exact Fintype.expect_mul_expect _ _

private lemma box {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (F : A → B → ℝ) (G : A → ℝ) (H : B → ℝ)
    (hG : ∀ a, |G a| ≤ 1) (hH : ∀ b, |H b| ≤ 1) :
    (avg fun a ↦ avg fun b ↦ G a * (H b * F a b)) ^ 4 ≤
      avg (fun v : B × B ↦ avg fun u : A × A ↦
        (F u.1 v.1 * F u.1 v.2) * (F u.2 v.1 * F u.2 v.2)) := by
  let K (v : B × B) := H v.1 * H v.2
  let L (v : B × B) := avg (fun a ↦ F a v.1 * F a v.2)
  have hc : (avg fun a ↦ avg fun b ↦ G a * (H b * F a b)) ^ 2 ≤
      avg (fun v ↦ K v * L v) := by
    simp_rw [avg, ← Finset.mul_expect]
    apply (bounded_sq G _ hG).trans_eq
    change (avg fun a ↦ (avg fun b ↦ H b * F a b) ^ 2) = _
    simp_rw [avg_square_expand]
    unfold avg
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro v _
    simp only [K, L, avg, Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro a _
    ring
  have hK (v : B × B) : |K v| ≤ 1 := by
    simpa [K, abs_mul] using mul_le_mul (hH v.1) (hH v.2) (abs_nonneg _) zero_le_one
  calc
    _ = ((avg fun a ↦ avg fun b ↦ G a * (H b * F a b)) ^ 2) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) hc 2
    _ ≤ avg (fun v ↦ L v ^ 2) := bounded_sq K L hK
    _ = _ := by simp only [L, avg_square_expand]

private abbrev Z := ZMod 3
private def bit (b : Bool) : Z := if b then 1 else 0
private def xx (s : Bool) (t : Z) (u v : Bool) : Z :=
  if s then t + bit u else t - bit v
private def yy (s : Bool) (t : Z) (u : Bool) : Z := if s then t - bit u else t
private def zz (s : Bool) (t : Z) (v : Bool) : Z := if s then t else t + bit v

private def free (j : Bool) : ℚ := if j then 3/4 else 1/4
private def patch (j : Bool) (x z : Z) : Z := if j then x else z

private abbrev Triple := Z × Z × Z
private abbrev Quad := Z × Z × Z × Z

private def apOut : Z × Bool → Triple
  | (x,b) => (x, x + bit b, x + 2 • bit b)

private def anchoredOut : Bool × Z × Bool × Bool → Triple
  | (s,t,u,v) => (xx s t u v, yy s t u, zz s t v)

private def corners : Bool × Z × Bool × Bool × Bool × Bool → Quad
  | (s,t,v,w,u,r) => (xx s t u v, xx s t u w, xx s t r v, xx s t r w)

private def restricted : Bool × Z × Z × Z × Bool → Quad
  | (j,z,x,y,s) =>
    (patch j x z, patch j (if s then x else y) z, patch j (if s then y else x) z, patch j y z)

private def weights {A B : Type} (p : A → ℚ) (q : B → ℚ) (t : A × B) := p t.1 * q t.2

private lemma apLaw : pushed (weights (uniform Z) (uniform Bool)) apOut =
    pushed (weights (uniform Bool) (weights (uniform Z)
      (weights (uniform Bool) (uniform Bool)))) anchoredOut := by
  funext v
  exact (by decide +kernel : ∀ t, pushed (weights (uniform Z) (uniform Bool)) apOut t =
    pushed (weights (uniform Bool) (weights (uniform Z)
      (weights (uniform Bool) (uniform Bool)))) anchoredOut t) v

private def cornerPair : Bool × Z × Bool × Bool × Bool × Bool → Bool × Z × Z
  | (s,t,v,w,u,r) => (s,xx s t u v,xx s t r w)

private def restrictPair : Bool × Z × Z × Z × Bool → Bool × Z × Z
  | (j,z,x,y,s) => (s,patch j x z,patch j y z)

private def completeQuad : Bool × Z × Z → Quad
  | (s,x,y) => (x,if s then x else y,if s then y else x,y)

private lemma corners_comp (a) : corners a = completeQuad (cornerPair a) := by
  obtain ⟨s,t,v,w,u,r⟩ := a
  cases s <;> rfl

private lemma restricted_comp (a) : restricted a = completeQuad (restrictPair a) := by
  obtain ⟨j,z,x,y,s⟩ := a
  cases j <;> cases s <;> rfl

private lemma pairLaw : pushed (weights (uniform Bool) (weights (uniform Z)
    (weights (uniform Bool) (weights (uniform Bool) (weights (uniform Bool) (uniform Bool)))))) cornerPair =
    pushed (weights free (weights (uniform Z) (weights (uniform Z)
      (weights (uniform Z) (uniform Bool))))) restrictPair := by
  funext v
  exact (by decide +kernel : ∀ t, pushed (weights (uniform Bool) (weights (uniform Z)
    (weights (uniform Bool) (weights (uniform Bool) (weights (uniform Bool) (uniform Bool)))))) cornerPair t =
    pushed (weights free (weights (uniform Z) (weights (uniform Z)
      (weights (uniform Z) (uniform Bool))))) restrictPair t) v

private noncomputable def tripleEval {n : ℕ} (f g h : 𝔽₃ n → ℝ) (x : V n Triple) :=
  g (fun i ↦ (x i).2.1) * (h (fun i ↦ (x i).2.2) * f (fun i ↦ (x i).1))

private noncomputable def quadEval {n : ℕ} (f : 𝔽₃ n → ℝ) (x : V n Quad) :=
  (f (fun i ↦ (x i).1) * f (fun i ↦ (x i).2.1)) *
    (f (fun i ↦ (x i).2.2.1) * f (fun i ↦ (x i).2.2.2))

private noncomputable def input {n : ℕ} (f g h : 𝔽₃ n → ℝ) :=
  avg fun x : V n Z ↦ avg fun b : V n Bool ↦ tripleEval f g h (fun i ↦ apOut (x i,b i))

private noncomputable def anchored {n : ℕ} (f g h : 𝔽₃ n → ℝ) (s : V n Bool) (t : V n Z) :=
  avg fun u : V n Bool ↦ avg fun v : V n Bool ↦
    tripleEval f g h (fun i ↦ anchoredOut (s i,t i,u i,v i))

private noncomputable def rectangle {n : ℕ} (f : 𝔽₃ n → ℝ) (s : V n Bool) (t : V n Z) :=
  avg fun v : V n Bool ↦ avg fun w : V n Bool ↦ avg fun u : V n Bool ↦ avg fun r : V n Bool ↦
    quadEval f (fun i ↦ corners (s i,t i,v i,w i,u i,r i))

private noncomputable def output {n : ℕ} (f : 𝔽₃ n → ℝ) :=
  mass free fun j : V n Bool ↦ avg fun z : V n Z ↦ avg fun x : V n Z ↦ avg fun y : V n Z ↦
    avg fun s : V n Bool ↦ quadEval f (fun i ↦ restricted (j i,z i,x i,y i,s i))

private lemma avg_mass {n : ℕ} {A : Type} [Fintype A] (F : V n A → ℝ) :
    avg F = mass (uniform A) F := (mass_uniform F).symm

private lemma input_eq {n : ℕ} (f g h : 𝔽₃ n → ℝ) :
    input f g h = avg (fun s ↦ avg (anchored f g h s)) := by
  unfold input anchored
  simp_rw [avg_mass]
  simp only [mass_pair]
  exact mass_compare _ _ _ _ apLaw (tripleEval f g h)

private lemma output_eq {n : ℕ} (f : 𝔽₃ n → ℝ) :
    avg (fun s ↦ avg (rectangle f s)) = output f := by
  unfold output rectangle
  simp_rw [avg_mass]
  simp only [mass_pair]
  simp only [corners_comp, restricted_comp]
  exact mass_compare _ _ _ _ pairLaw (fun x ↦ quadEval f (fun i ↦ completeQuad (x i)))

private lemma box_ap {n : ℕ} (f g h : 𝔽₃ n → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (hh : ∀ x, |h x| ≤ 1) (s : V n Bool) (t : 𝔽₃ n) :
    anchored f g h s t ^ 4 ≤ rectangle f s t := by
  let F (u v : V n Bool) := f (fun i ↦ xx (s i) (t i) (u i) (v i))
  let G (u : V n Bool) := g (fun i ↦ yy (s i) (t i) (u i))
  let H (v : V n Bool) := h (fun i ↦ zz (s i) (t i) (v i))
  have hb := box F G H (fun _ ↦ hg _) (fun _ ↦ hh _)
  simp only [avg_prod] at hb
  exact hb

private lemma tensor_bound {n : ℕ} (f g h : 𝔽₃ n → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (hh : ∀ x, |h x| ≤ 1) : input f g h ^ 4 ≤ output f := by
  rw [input_eq, ← output_eq]
  apply (avg_four _).trans
  apply Finset.expect_le_expect
  intro s _
  apply (avg_four _).trans
  apply Finset.expect_le_expect
  intro t _
  exact box_ap f g h hg hh s t

private def encode {n : ℕ} : Finset (Fin n) ≃ V n Bool where
  toFun J i := decide (i ∈ J)
  invFun j := Finset.univ.filter (fun i ↦ j i = true)
  left_inv J := by ext i; simp
  right_inv j := by funext i; simp

private lemma subset_mass {n : ℕ} (F : V n Bool → ℝ) :
    mass free F = ∑ J : Finset (Fin n),
      (3/4 : ℝ)^J.card * (1 - 3/4 : ℝ)^(n-J.card) * F (encode J) := by
  classical
  symm
  apply Fintype.sum_equiv encode
  intro J
  congr 1
  have hfilter : Finset.univ.filter (fun i : Fin n ↦ i ∉ J) = Jᶜ := by ext; simp
  change _ = ∏ i : Fin n, ((if decide (i ∈ J) then 3/4 else 1/4 : ℚ) : ℝ)
  simp only [decide_eq_true_eq, apply_ite (fun r : ℚ ↦ (r : ℝ)), Finset.prod_ite]
  simp [hfilter, Finset.card_compl]
  norm_num [div_pow]

private lemma normalize2 {n : ℕ} (F : V n Z → V n Bool → ℝ) :
    (avg fun x ↦ avg (F x)) = (∑ x, ∑ b, F x b) / (6 : ℝ)^n := by
  simp [avg, Fintype.expect_eq_sum_div_card, ← Finset.sum_div, div_div, ← mul_pow, ZMod.card, Z]
  norm_num

private lemma normalize4 {n : ℕ} (F : V n Z → V n Z → V n Z → V n Bool → ℝ) :
    (avg fun z ↦ avg fun x ↦ avg fun y ↦ avg (F z x y)) =
      (∑ z, ∑ x, ∑ y, ∑ s, F z x y s) / (54 : ℝ)^n := by
  simp [avg, Fintype.expect_eq_sum_div_card, ← Finset.sum_div, div_div, ← mul_pow, ZMod.card, Z]
  norm_num

end RestrictedBox

open RestrictedBox in
theorem OMA.solution : OMA.R_Green17_green_17_variants_bklm_R1_H1_R1.H1 := by
  refine ⟨3/4, by norm_num, by norm_num, 1, by norm_num, 4, by decide, ?_⟩
  intro n f g h hf hg hh
  have hb := tensor_bound f g h hg hh
  unfold input output at hb
  rw [normalize2, subset_mass] at hb
  simp_rw [normalize4] at hb
  simp only [one_mul, Even.pow_abs (by decide : Even 4)]
  convert hb using 1
  · congr 2
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro b _
    change _ = g (x + fun i ↦ bit (b i)) * (h (x + 2 • fun i ↦ bit (b i)) * f x)
    unfold bit
    ring
  · apply Finset.sum_congr rfl
    intro J _
    congr 2
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro s _
    simp only [quadEval, restricted, patch, encode, Equiv.coe_fn_mk, decide_eq_true_eq]
    ring
