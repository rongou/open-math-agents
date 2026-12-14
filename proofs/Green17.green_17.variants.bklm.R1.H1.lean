import OMAReductions.R_Green17_green_17_variants_bklm_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


-- Reduction Green17.green_17.variants.bklm.R1.H1.R1 of step Green17.green_17.variants.bklm.R1.H1
-- Credit: @theopavlove
--
-- Splits the BKLM24 local inverse theorem (arXiv:2411.15133, Theorems 2, 5 and 7)
-- into the swap-norm inequality (Theorem 7) and the swap-norm inverse theorem
-- (Theorem 5). The composition of the two quantitative bounds is proved below.

namespace OMA.R_Green17_green_17_variants_bklm_R1_H1_R1

/- BKLM24 Theorem 7: a 3-wise correlation forces a positive power of that
correlation to lower-bound the expected swap norm of random restrictions. -/
def H1 : Prop :=
  ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, 0 < D ∧
    ∀ (n : ℕ) (f g h : 𝔽₃ n → ℝ),
      (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      c * |((∑ x : 𝔽₃ n, ∑ b : Fin n → Bool,
          f x * g (x + fun i => if b i then 1 else 0) *
            h (x + 2 • fun i => if b i then 1 else 0)) / (6 : ℝ) ^ n)| ^ D ≤
        ∑ J : Finset (Fin n), α ^ J.card * (1 - α) ^ (n - J.card) *
          ((∑ z : 𝔽₃ n, ∑ x : 𝔽₃ n, ∑ y : 𝔽₃ n, ∑ s : Fin n → Bool,
            f (fun i => if i ∈ J then x i else z i) *
            f (fun i => if i ∈ J then y i else z i) *
            f (fun i => if i ∈ J then (if s i then y i else x i) else z i) *
            f (fun i => if i ∈ J then (if s i then x i else y i) else z i)) / (54 : ℝ) ^ n)

/- BKLM24 Theorem 5: a large expected swap norm of alpha-random restrictions
yields L2-bounded product correlation after a further random restriction. -/
def H2 : Prop :=
  ∀ α : ℝ, 0 < α → α ≤ 1 →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ δ : ℝ, Real.exp (-(C * η ^ (-C))) ≤ δ ∧ δ ≤ 1 / 2 ∧
        ∀ (n : ℕ) (f : 𝔽₃ n → ℝ), (∀ x, |f x| ≤ 1) →
          η ≤ ∑ J : Finset (Fin n), α ^ J.card * (1 - α) ^ (n - J.card) *
            ((∑ z : 𝔽₃ n, ∑ x : 𝔽₃ n, ∑ y : 𝔽₃ n, ∑ s : Fin n → Bool,
              f (fun i => if i ∈ J then x i else z i) *
              f (fun i => if i ∈ J then y i else z i) *
              f (fun i => if i ∈ J then (if s i then y i else x i) else z i) *
              f (fun i => if i ∈ J then (if s i then x i else y i) else z i)) / (54 : ℝ) ^ n) →
          δ ≤ ∑ J : Finset (Fin n),
            δ ^ J.card * (1 - δ) ^ (n - J.card) *
              (({z : 𝔽₃ n | ∃ P : Fin n → ZMod 3 → ℂ,
                  (∀ i, ∑ a : ZMod 3, ‖P i a‖ ^ 2 ≤ 3) ∧
                  δ ≤ ‖(∑ w : 𝔽₃ n,
                    ((f (fun i => if i ∈ J then w i else z i) : ℂ) *
                      ∏ i ∈ J, P i (w i))) / (3 : ℂ) ^ n‖}.ncard : ℝ) / (3 : ℝ) ^ n)

theorem main : H1 → H2 → OMA.R_Green17_green_17_variants_bklm_R1.H1 := by
  intro h1 h2
  obtain ⟨α, hα0, hα1, c, hc, D, hD, h7⟩ := h1
  obtain ⟨C, hC, h5⟩ := h2 α hα0 hα1
  have hC0 : 0 < C := by linarith
  have hm0 : 0 < min c 1 := lt_min hc one_pos
  have hm1 : min c 1 ≤ 1 := min_le_right _ _
  have hK1 : 1 ≤ (min c 1) ^ (-C) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hm0 hm1 (by linarith)
  have hDC : 0 ≤ (D : ℝ) * C := by positivity
  refine ⟨C * (min c 1) ^ (-C) + D * C, ?_, ?_⟩
  · nlinarith
  intro ε hε0 hε1
  have hεD0 : 0 < ε ^ D := pow_pos hε0 D
  have hεD1 : ε ^ D ≤ 1 := pow_le_one₀ hε0.le hε1
  have hη0 : 0 < min c 1 * ε ^ D := mul_pos hm0 hεD0
  have hη1 : min c 1 * ε ^ D ≤ 1 := by nlinarith
  obtain ⟨δ, hδ, hδ2, h⟩ := h5 (min c 1 * ε ^ D) hη0 hη1
  refine ⟨δ, le_trans ?_ hδ, hδ2, ?_⟩
  · apply Real.exp_le_exp.mpr
    apply neg_le_neg
    have e1 : (min c 1 * ε ^ D) ^ (-C) = (min c 1) ^ (-C) * ε ^ (-((D : ℝ) * C)) := by
      rw [Real.mul_rpow hm0.le hεD0.le, ← Real.rpow_natCast ε D, ← Real.rpow_mul hε0.le]
      congr 2
      ring
    have e2 : ε ^ (-((D : ℝ) * C)) ≤ ε ^ (-(C * (min c 1) ^ (-C) + D * C)) :=
      Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by nlinarith)
    have e3 : 0 < ε ^ (-((D : ℝ) * C)) := Real.rpow_pos_of_pos hε0 _
    rw [e1]
    calc C * ((min c 1) ^ (-C) * ε ^ (-((D : ℝ) * C)))
        = (C * (min c 1) ^ (-C)) * ε ^ (-((D : ℝ) * C)) := by ring
      _ ≤ (C * (min c 1) ^ (-C) + D * C) * ε ^ (-((D : ℝ) * C)) :=
          mul_le_mul_of_nonneg_right (by linarith) e3.le
      _ ≤ (C * (min c 1) ^ (-C) + D * C) * ε ^ (-(C * (min c 1) ^ (-C) + D * C)) :=
          mul_le_mul_of_nonneg_left e2 (by nlinarith)
  · intro n f g hh hf hg hhb hcorr
    apply h n f hf
    refine le_trans ?_ (h7 n f g hh hf hg hhb)
    have hp : ε ^ D ≤ |((∑ x : 𝔽₃ n, ∑ b : Fin n → Bool,
          f x * g (x + fun i => if b i then 1 else 0) *
            hh (x + 2 • fun i => if b i then 1 else 0)) / (6 : ℝ) ^ n)| ^ D :=
      pow_le_pow_left₀ hε0.le hcorr D
    calc min c 1 * ε ^ D ≤ c * ε ^ D :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hεD0.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hp hc.le

end OMA.R_Green17_green_17_variants_bklm_R1_H1_R1


namespace OMACombCase1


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
theorem Green17_green_17_variants_bklm_R1_H1_case1Proof : OMA.R_Green17_green_17_variants_bklm_R1_H1_R1.H1 := by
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

end OMACombCase1


namespace OMACombCase2


/-!
The swap-to-product inverse theorem on the ternary cube.
Based on the restricted-product inverse theorem of Bhangale, Khot, Liu and Minzer
and Michael Lacey's Apache-2.0 Lean formalization in restricted-polynomials-lean,
commit 3ec5e22b0bc08843a356104029f88730aaac961f. Ported to Lean 4.33.1.
The proof allows an independent second restriction probability so the two
restrictions compose at the requested density with L²-bounded factors.
-/

section

/- RestrictedPolynomials.FinProb -/
section

noncomputable section

namespace RestrictedPolynomials


structure FinProb (α : Type*) [Fintype α] where
  prob : α → ℝ
  nonneg : ∀ a, 0 ≤ prob a
  sum_eq_one : ∑ a, prob a = 1

end RestrictedPolynomials

end

end


section

/- RestrictedPolynomials.Frozen.FinProbPi -/
section

open Finset

noncomputable section

namespace RestrictedPolynomials

namespace FinProb

variable {α : Type*} [Fintype α]


def pi (π : FinProb α) (ι : Type*) [Fintype ι] [DecidableEq ι] : FinProb (ι → α) where
  prob x := ∏ i, π.prob (x i)
  nonneg _ := prod_nonneg fun i _ => π.nonneg _
  sum_eq_one := by
    rw [← Fintype.prod_sum (fun _ a => π.prob a)]
    simp [π.sum_eq_one]

end FinProb

end RestrictedPolynomials

end

end


section

/- RestrictedPolynomials.Frozen.FinProbCExpect -/
section

open Finset

noncomputable section

namespace RestrictedPolynomials

namespace FinProb

variable {α : Type*} [Fintype α]


def cexpect (π : FinProb α) (f : α → ℂ) : ℂ := ∑ a, (π.prob a : ℂ) * f a

end FinProb

end RestrictedPolynomials

end

end


section

/- RestrictedPolynomials.Defs -/
section

open Finset

noncomputable section

namespace RestrictedPolynomials

namespace FinProb

variable {α : Type*} [Fintype α]


def expect (π : FinProb α) (f : α → ℝ) : ℝ := ∑ a, π.prob a * f a


def uniform [Nonempty α] : FinProb α where
  prob _ := 1 / Fintype.card α
  nonneg _ := by positivity
  sum_eq_one := by simp

end FinProb

section Noise

variable {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι] [DecidableEq ι]

end Noise

section Embedding

variable {α : Type*} {k : ℕ}

end Embedding

end RestrictedPolynomials

end

end


section

/- RestrictedPolynomials.Expect -/
section

open Finset

noncomputable section

namespace RestrictedPolynomials

namespace FinProb

variable {α : Type*} [Fintype α] (π : FinProb α)

@[simp] lemma expect_const (c : ℝ) : π.expect (fun _ => c) = c := by
  simp [expect, ← sum_mul, π.sum_eq_one]

lemma expect_add (f g : α → ℝ) : π.expect (fun a => f a + g a) = π.expect f + π.expect g := by
  simp [expect, mul_add, sum_add_distrib]

lemma expect_const_mul (c : ℝ) (f : α → ℝ) :
    π.expect (fun a => c * f a) = c * π.expect f := by
  simp [expect, mul_sum, mul_left_comm]

lemma expect_congr {f g : α → ℝ} (h : ∀ a, f a = g a) : π.expect f = π.expect g := by
  simp [expect, h]

lemma expect_mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : π.expect f ≤ π.expect g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (π.nonneg a)

lemma expect_nonneg {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ π.expect f :=
  sum_nonneg fun a _ => mul_nonneg (π.nonneg a) (h a)

lemma const_le_expect {f : α → ℝ} {c : ℝ} (h : ∀ a, c ≤ f a) : c ≤ π.expect f := by
  simpa using π.expect_mono h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma pi_prob (x : ι → α) : (π.pi ι).prob x = ∏ i, π.prob (x i) := rfl

end FinProb

end RestrictedPolynomials

end

end


section

/- RestrictedPolynomials.Restriction -/
section

open Finset

noncomputable section

namespace RestrictedPolynomials

variable {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι] [DecidableEq ι]


def bernoulli (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : FinProb Bool where
  prob b := if b then q else 1 - q
  nonneg b := by cases b <;> simp [h0, h1]
  sum_eq_one := by simp


def trueSet (s : ι → Bool) : Finset ι := univ.filter fun i => s i = true

end RestrictedPolynomials

end

end


section

/- RestrictedPolynomials.TrackB.Restrict -/
section

open Finset

noncomputable section

namespace RestrictedPolynomials

namespace TrackB

section Restrict

variable {α : Type} [Fintype α] [DecidableEq α] {ι : Type} [Fintype ι] [DecidableEq ι]


def glueFix (F : Finset ι) (z : F → α) (y : ↥Fᶜ → α) : ι → α :=
  fun i => if h : i ∈ F then z ⟨i, h⟩ else y ⟨i, mem_compl.2 h⟩


def restrictFix (F : Finset ι) (z : F → α) (f : (ι → α) → ℂ) : (↥Fᶜ → α) → ℂ :=
  fun y => f (glueFix F z y)


def glueFree (L : Finset ι) (y : L → α) (z : ↥Lᶜ → α) : ι → α :=
  fun i => if h : i ∈ L then y ⟨i, h⟩ else z ⟨i, mem_compl.2 h⟩


def subsetExpect (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (G : Finset ι → ℂ) : ℂ :=
  ((bernoulli q h0 h1).pi ι).cexpect fun s => G (trueSet s)


theorem subsetExpect_compl (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (G : Finset ι → ℂ) :
    subsetExpect q h0 h1 G =
      subsetExpect (1 - q) (by linarith) (by linarith) (fun I => G Iᶜ) := by
  unfold subsetExpect FinProb.cexpect
  let e : (ι → Bool) ≃ (ι → Bool) := Equiv.piCongrRight fun _ => (⟨not, not, Bool.not_not, Bool.not_not⟩ : Bool ≃ Bool)
  refine Fintype.sum_equiv e _ _ fun s => ?_
  have hs : trueSet (e s) = (trueSet s)ᶜ := by
    ext i; simp [e, trueSet]
  show _ = (((bernoulli (1 - q) _ _).pi ι).prob (e s) : ℂ) * G (trueSet (e s))ᶜ
  have hp : ((bernoulli q h0 h1).pi ι).prob s = ((bernoulli (1 - q) (by linarith)
      (by linarith)).pi ι).prob (e s) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [e, Equiv.piCongrRight_apply]
    cases h : s i <;> simp [bernoulli, h]
  rw [hs, compl_compl, hp]


theorem inner_glue (A B : FinProb α) (I : Finset ι) (G : (ι → α) → ℂ) :
    (B.pi ↥Iᶜ).cexpect (fun z => (A.pi ↥I).cexpect fun y => G (glueFree I y z)) =
      ∑ x, ((∏ i, (if i ∈ I then A.prob (x i) else B.prob (x i)) : ℝ) : ℂ) * G x := by
  let e : (↥I → α) × (↥Iᶜ → α) ≃ (ι → α) :=
    { toFun := fun p => glueFree I p.1 p.2
      invFun := fun x => (fun i => x i, fun i => x i)
      left_inv := by
        rintro ⟨y, z⟩
        refine Prod.ext ?_ ?_
        · funext i; simp [glueFree, i.2]
        · funext i
          have : (i : ι) ∉ I := mem_compl.1 i.2
          simp [glueFree, this]
      right_inv := by
        intro x; funext i; by_cases h : i ∈ I <;> simp [glueFree, h] }
  have hw : ∀ p : (↥I → α) × (↥Iᶜ → α),
      (∏ i, (if i ∈ I then A.prob (e p i) else B.prob (e p i)) : ℝ) =
        (A.pi ↥I).prob p.1 * (B.pi ↥Iᶜ).prob p.2 := by
    intro p
    rw [← prod_mul_prod_compl I]
    have h1 : ∏ i ∈ I, (if i ∈ I then A.prob (e p i) else B.prob (e p i)) =
        (A.pi ↥I).prob p.1 := by
      rw [prod_congr rfl (g := fun i => A.prob (e p i)) (fun i hi => by simp [hi]),
        ← prod_coe_sort I]
      exact prod_congr rfl fun i _ => by simp [e, glueFree, i.2]
    have h2 : ∏ i ∈ Iᶜ, (if i ∈ I then A.prob (e p i) else B.prob (e p i)) =
        (B.pi ↥Iᶜ).prob p.2 := by
      rw [prod_congr rfl (g := fun i => B.prob (e p i)) (fun i hi => by simp at hi; simp [hi]),
        ← prod_coe_sort Iᶜ]
      refine prod_congr rfl fun i _ => ?_
      have : (i : ι) ∉ I := mem_compl.1 i.2
      simp [e, glueFree, this]
    rw [h1, h2]
  symm
  rw [← Fintype.sum_equiv e (fun p => ((∏ i, (if i ∈ I then A.prob (e p i)
      else B.prob (e p i)) : ℝ) : ℂ) * G (e p)) _ (fun p => rfl)]
  simp only [hw, FinProb.cexpect, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  simp only [e, Equiv.coe_fn_mk]
  push_cast
  ring


theorem subsetExpect_weights {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (A B : FinProb α)
    (W : Finset ι → (ι → α) → ℂ)
    (hW : ∀ I x, W I x = ((∏ i, (if i ∈ I then A.prob (x i) else B.prob (x i)) : ℝ) : ℂ))
    (G : (ι → α) → ℂ) :
    subsetExpect q h0 h1 (fun I => ∑ x, W I x * G x) =
      ∑ x, ((∏ i, (q * A.prob (x i) + (1 - q) * B.prob (x i)) : ℝ) : ℂ) * G x := by
  have hr : ∀ x : ι → α, ∑ s : ι → Bool, ((bernoulli q h0 h1).pi ι).prob s *
      (∏ i, (if i ∈ trueSet s then A.prob (x i) else B.prob (x i))) =
      ∏ i, (q * A.prob (x i) + (1 - q) * B.prob (x i)) := by
    intro x
    have : ∀ s : ι → Bool, ((bernoulli q h0 h1).pi ι).prob s *
        (∏ i, (if i ∈ trueSet s then A.prob (x i) else B.prob (x i))) =
        ∏ i, ((bernoulli q h0 h1).prob (s i) *
          (if s i = true then A.prob (x i) else B.prob (x i))) := by
      intro s
      rw [prod_mul_distrib]
      simp [FinProb.pi, trueSet]
    simp only [this]
    rw [← Fintype.prod_sum (fun i b => (bernoulli q h0 h1).prob b *
          (if b = true then A.prob (x i) else B.prob (x i)))]
    refine prod_congr rfl fun i _ => ?_
    simp [bernoulli]
  unfold subsetExpect FinProb.cexpect
  simp only [hW, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have h2 : ∑ s : ι → Bool, (((bernoulli q h0 h1).pi ι).prob s : ℂ) *
      (((∏ i, (if i ∈ trueSet s then A.prob (x i) else B.prob (x i)) : ℝ) : ℂ) * G x) =
      ((∏ i, (q * A.prob (x i) + (1 - q) * B.prob (x i)) : ℝ) : ℂ) * G x := by
    rw [← hr x]
    push_cast
    rw [Finset.sum_mul]
    exact sum_congr rfl fun s _ => by ring
  exact h2


theorem cexpect_comm {β γ : Type} [Fintype β] [Fintype γ] (P : FinProb β) (Q : FinProb γ)
    (g : β → γ → ℂ) :
    P.cexpect (fun a => Q.cexpect fun b => g a b) = Q.cexpect fun b => P.cexpect fun a => g a b := by
  simp only [FinProb.cexpect, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring


theorem restrict_key {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (A B μ : FinProb α)
    (hmix : ∀ a, μ.prob a = q * A.prob a + (1 - q) * B.prob a) (G : (ι → α) → ℂ) :
    subsetExpect q h0 h1 (fun I => (B.pi ↥Iᶜ).cexpect fun z =>
      (A.pi ↥I).cexpect fun y => G (glueFree I y z)) = (μ.pi ι).cexpect G := by
  have h : (fun I : Finset ι => (B.pi ↥Iᶜ).cexpect fun z =>
      (A.pi ↥I).cexpect fun y => G (glueFree I y z)) =
      fun I => ∑ x, ((∏ i, (if i ∈ I then A.prob (x i) else B.prob (x i)) : ℝ) : ℂ) * G x :=
    funext fun I => inner_glue A B I G
  rw [h, subsetExpect_weights h0 h1 A B (fun I x =>
    ((∏ i, (if i ∈ I then A.prob (x i) else B.prob (x i)) : ℝ) : ℂ)) (fun _ _ => rfl) G]
  unfold FinProb.cexpect
  refine sum_congr rfl fun x _ => ?_
  congr 2
  exact prod_congr rfl fun i _ => (hmix (x i)).symm

end Restrict

end TrackB

end RestrictedPolynomials

end

end


section

/- RestrictedPolynomials.TrackB.SwapNorm -/
section

open Finset

open scoped BigOperators NNRat

noncomputable section

namespace RestrictedPolynomials

namespace TrackB

section SwapNorm

variable {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι] [DecidableEq ι]


def l2sq (f : (ι → α) → ℂ) : ℝ := 𝔼 x : ι → α, ‖f x‖ ^ 2


def box (S : Finset ι) (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) : ℂ :=
  𝔼 x : ι → α, 𝔼 y : ι → α,
    f₁ x * f₂ y * star (f₃ (S.piecewise y x)) * star (f₄ (S.piecewise x y))


def swapL (b : ι → Bool) (x y : ι → α) : (ι → α) := fun i => if b i then y i else x i

def swapR (b : ι → Bool) (x y : ι → α) : (ι → α) := fun i => if b i then x i else y i


def val (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) : ℂ :=
  𝔼 x : ι → α, 𝔼 y : ι → α, 𝔼 b : ι → Bool,
    f₁ x * f₂ y * star (f₃ (swapL b x y)) * star (f₄ (swapR b x y))

lemma swapL_swapL (b : ι → Bool) (x y : ι → α) :
    swapL b (swapL b x y) (swapR b x y) = x := by
  funext i; cases h : b i <;> simp [swapL, swapR, h]

lemma swapR_swapL (b : ι → Bool) (x y : ι → α) :
    swapR b (swapL b x y) (swapR b x y) = y := by
  funext i; cases h : b i <;> simp [swapL, swapR, h]


def swapE (b : ι → Bool) : (ι → α) × (ι → α) ≃ (ι → α) × (ι → α) where
  toFun p := (swapL b p.1 p.2, swapR b p.1 p.2)
  invFun p := (swapL b p.1 p.2, swapR b p.1 p.2)
  left_inv p := by simp [swapL_swapL, swapR_swapL]
  right_inv p := by simp [swapL_swapL, swapR_swapL]

section expect_lemmas

variable {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]

lemma expect_expect_swap (b : ι → Bool) (g : (ι → α) → (ι → α) → M) :
    𝔼 x : ι → α, 𝔼 y : ι → α, g (swapL b x y) (swapR b x y) = 𝔼 x : ι → α, 𝔼 y : ι → α, g x y := by
  rw [← Finset.expect_product' (f := fun x y => g (swapL b x y) (swapR b x y)),
    ← Finset.expect_product' (f := g)]
  exact Fintype.expect_equiv (swapE b) _ _ (fun p => rfl)

lemma expect_expect_const (h : (ι → α) → M) :
    𝔼 x : ι → α, 𝔼 _y : ι → α, h x = 𝔼 x : ι → α, h x := by
  rcases isEmpty_or_nonempty (ι → α) with hn | hn
  · simp
  · simp

lemma expect_swapL (b : ι → Bool) (h : (ι → α) → M) :
    𝔼 x : ι → α, 𝔼 y : ι → α, h (swapL b x y) = 𝔼 x : ι → α, h x := by
  rw [expect_expect_swap b (fun x _ => h x), expect_expect_const]

end expect_lemmas


def ind (S : Finset ι) : ι → Bool := fun i => decide (i ∈ S)

lemma swapL_ind (S : Finset ι) (x y : ι → α) : swapL (ind S) x y = S.piecewise y x := by
  funext i; by_cases h : i ∈ S <;> simp [swapL, ind, h]

lemma swapR_ind (S : Finset ι) (x y : ι → α) : swapR (ind S) x y = S.piecewise x y := by
  funext i; by_cases h : i ∈ S <;> simp [swapR, ind, h]

lemma piecewise_piecewise_piecewise (S : Finset ι) (a b c d : ι → α) :
    S.piecewise (S.piecewise a b) (S.piecewise c d) = S.piecewise a d := by
  funext i; by_cases h : i ∈ S <;> simp [h]


lemma box_eq_swap (S : Finset ι) (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    box S f₁ f₂ f₃ f₄ = 𝔼 x : ι → α, 𝔼 y : ι → α,
      f₁ x * f₂ y * star (f₃ (swapL (ind S) x y)) * star (f₄ (swapR (ind S) x y)) := by
  simp only [box, swapL_ind, swapR_ind]

section expect_lemmas

variable {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]


lemma expect_expect_piecewise (S : Finset ι) (h : (ι → α) → M) :
    𝔼 p : ι → α, 𝔼 z : ι → α, h (S.piecewise p z) = 𝔼 x : ι → α, h x := by
  rw [Finset.expect_comm]
  have := expect_swapL (ind S) h
  simpa only [swapL_ind] using this

lemma expect_four_piecewise (S : Finset ι) (Φ : (ι → α) → (ι → α) → M) :
    𝔼 p : ι → α, 𝔼 q : ι → α, 𝔼 z : ι → α, 𝔼 w : ι → α,
      Φ (S.piecewise p z) (S.piecewise q w) = 𝔼 x : ι → α, 𝔼 y : ι → α, Φ x y := by
  have h1 : ∀ p z : ι → α, 𝔼 q : ι → α, 𝔼 w : ι → α, Φ (S.piecewise p z) (S.piecewise q w) =
      𝔼 y : ι → α, Φ (S.piecewise p z) y := fun p z =>
    expect_expect_piecewise S (fun y => Φ (S.piecewise p z) y)
  have h2 : ∀ p : ι → α, 𝔼 q : ι → α, 𝔼 z : ι → α, 𝔼 w : ι → α,
      Φ (S.piecewise p z) (S.piecewise q w) =
      𝔼 z : ι → α, 𝔼 y : ι → α, Φ (S.piecewise p z) y := fun p => by
    rw [Finset.expect_comm]
    exact Finset.expect_congr rfl (fun z _ => h1 p z)
  simp_rw [h2]
  exact expect_expect_piecewise S (fun x => 𝔼 y : ι → α, Φ x y)

end expect_lemmas

lemma star_expect {κ : Type*} (s : Finset κ) (f : κ → ℂ) :
    star (𝔼 i ∈ s, f i) = 𝔼 i ∈ s, star (f i) :=
  map_expect (starRingEnd ℂ) f s


lemma norm_expect_mul_sq_le {κ : Type*} (s : Finset κ) (u w : κ → ℂ) :
    ‖𝔼 i ∈ s, u i * w i‖ ^ 2 ≤ (𝔼 i ∈ s, ‖u i‖ ^ 2) * 𝔼 i ∈ s, ‖w i‖ ^ 2 := by
  calc ‖𝔼 i ∈ s, u i * w i‖ ^ 2 ≤ (𝔼 i ∈ s, ‖u i * w i‖) ^ 2 := by
        gcongr; exact RCLike.norm_expect_le (K := ℂ)
    _ = (𝔼 i ∈ s, ‖u i‖ * ‖w i‖) ^ 2 := by simp only [norm_mul]
    _ ≤ _ := Finset.expect_mul_sq_le_sq_mul_sq s _ _


def boxA (S : Finset ι) (f g : (ι → α) → ℂ) (p q : ι → α) : ℂ :=
  𝔼 z : ι → α, f (S.piecewise p z) * star (g (S.piecewise q z))

lemma box_eq_expect_boxA (S : Finset ι) (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    box S f₁ f₂ f₃ f₄ = 𝔼 p : ι → α, 𝔼 q : ι → α,
      boxA S f₁ f₃ p q * boxA S f₂ f₄ q p := by
  have key : ∀ p q : ι → α, boxA S f₁ f₃ p q * boxA S f₂ f₄ q p =
      𝔼 z : ι → α, 𝔼 w : ι → α, (fun x y : ι → α =>
        f₁ x * f₂ y * star (f₃ (S.piecewise y x)) * star (f₄ (S.piecewise x y)))
          (S.piecewise p z) (S.piecewise q w) := by
    intro p q
    simp only [boxA, Finset.expect_mul_expect]
    refine Finset.expect_congr rfl (fun z _ => Finset.expect_congr rfl (fun w _ => ?_))
    simp only [piecewise_piecewise_piecewise]
    ring
  simp_rw [key]
  rw [expect_four_piecewise S (fun x y => f₁ x * f₂ y * star (f₃ (S.piecewise y x)) *
    star (f₄ (S.piecewise x y)))]
  rfl

lemma box_swap_eq_expect_norm_sq (S : Finset ι) (f g : (ι → α) → ℂ) :
    box S f g g f = ((𝔼 p : ι → α, 𝔼 q : ι → α, ‖boxA S f g p q‖ ^ 2 : ℝ) : ℂ) := by
  have key : ∀ p q : ι → α, ((‖boxA S f g p q‖ ^ 2 : ℝ) : ℂ) =
      𝔼 z : ι → α, 𝔼 w : ι → α, (fun x y : ι → α =>
        f x * g y * star (g (S.piecewise y x)) * star (f (S.piecewise x y)))
          (S.piecewise p z) (S.piecewise q w) := by
    intro p q
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    have : (starRingEnd ℂ) (boxA S f g p q) = 𝔼 w : ι → α,
        star (f (S.piecewise p w)) * g (S.piecewise q w) := by
      simp only [boxA]
      rw [show (starRingEnd ℂ) (𝔼 z : ι → α, f (S.piecewise p z) * star (g (S.piecewise q z)))
        = star (𝔼 z : ι → α, f (S.piecewise p z) * star (g (S.piecewise q z))) from rfl,
        star_expect]
      simp [star_mul']
    rw [this]
    simp only [boxA, Finset.expect_mul_expect]
    refine Finset.expect_congr rfl (fun z _ => Finset.expect_congr rfl (fun w _ => ?_))
    simp only [piecewise_piecewise_piecewise]
    ring
  rw [Complex.ofReal_expect]
  simp_rw [Complex.ofReal_expect, key]
  rw [expect_four_piecewise S (fun x y => f x * g y * star (g (S.piecewise y x)) *
    star (f (S.piecewise x y)))]
  rfl

lemma norm_expect_expect_mul_sq_le {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (u w : κ₁ → κ₂ → ℂ) :
    ‖𝔼 p : κ₁, 𝔼 q : κ₂, u p q * w p q‖ ^ 2 ≤
      (𝔼 p : κ₁, 𝔼 q : κ₂, ‖u p q‖ ^ 2) * 𝔼 p : κ₁, 𝔼 q : κ₂, ‖w p q‖ ^ 2 := by
  have h := norm_expect_mul_sq_le (Finset.univ ×ˢ (Finset.univ : Finset κ₂))
    (fun r => u r.1 r.2) (fun r => w r.1 r.2)
  rw [← Finset.expect_product' (f := fun p q => u p q * w p q),
    ← Finset.expect_product' (f := fun p q => ‖u p q‖ ^ 2),
    ← Finset.expect_product' (f := fun p q => ‖w p q‖ ^ 2)]
  exact h


lemma box_sq_le (S : Finset ι) (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    ‖box S f₁ f₂ f₃ f₄‖ ^ 2 ≤ (box S f₁ f₃ f₃ f₁).re * (box S f₂ f₄ f₄ f₂).re := by
  rw [box_swap_eq_expect_norm_sq, box_swap_eq_expect_norm_sq, Complex.ofReal_re,
    Complex.ofReal_re, box_eq_expect_boxA]
  refine (norm_expect_expect_mul_sq_le _ _).trans_eq ?_
  congr 1
  exact Finset.expect_comm _ _ _

lemma box_compl (S : Finset ι) (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    box S f₁ f₂ f₃ f₄ = box Sᶜ f₁ f₂ f₄ f₃ := by
  simp only [box, Finset.piecewise_compl]
  refine Finset.expect_congr rfl (fun x _ => Finset.expect_congr rfl (fun y _ => ?_))
  ring


lemma box_sq_le' (S : Finset ι) (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    ‖box S f₁ f₂ f₃ f₄‖ ^ 2 ≤ (box S f₁ f₄ f₁ f₄).re * (box S f₂ f₃ f₂ f₃).re := by
  have h := box_sq_le Sᶜ f₁ f₂ f₄ f₃
  rw [← box_compl] at h
  rw [box_compl S f₁ f₄ f₁ f₄, box_compl S f₂ f₃ f₂ f₃]
  simpa using h

lemma box_pair_sq_le (S : Finset ι) (f g : (ι → α) → ℂ) :
    (box S f g f g).re ^ 2 ≤ (box S f f f f).re * (box S g g g g).re := by
  refine le_trans ?_ (box_sq_le S f g f g)
  have h1 := Complex.abs_re_le_norm (box S f g f g)
  nlinarith [abs_nonneg (box S f g f g).re, sq_abs (box S f g f g).re]

lemma l2sq_nonneg (f : (ι → α) → ℂ) : 0 ≤ l2sq f :=
  Finset.expect_nonneg (fun _ _ => sq_nonneg _)

lemma box_eq_ofReal_pair (S : Finset ι) (f g : (ι → α) → ℂ) :
    box S f g f g = ((𝔼 p : ι → α, 𝔼 q : ι → α, ‖boxA Sᶜ f g p q‖ ^ 2 : ℝ) : ℂ) := by
  rw [box_compl S f g f g]
  exact box_swap_eq_expect_norm_sq _ f g

lemma box_re_nonneg_pair (S : Finset ι) (f g : (ι → α) → ℂ) : 0 ≤ (box S f g f g).re := by
  rw [box_eq_ofReal_pair, Complex.ofReal_re]
  exact Finset.expect_nonneg (fun p _ => Finset.expect_nonneg (fun q _ => sq_nonneg _))

lemma box_pow4_le (S : Finset ι) (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    ‖box S f₁ f₂ f₃ f₄‖ ^ 4 ≤
      (box S f₁ f₁ f₁ f₁).re * (box S f₂ f₂ f₂ f₂).re * (box S f₃ f₃ f₃ f₃).re *
        (box S f₄ f₄ f₄ f₄).re := by
  have h := box_sq_le' S f₁ f₂ f₃ f₄
  have hx := box_pair_sq_le S f₁ f₄
  have hy := box_pair_sq_le S f₂ f₃
  have n1 := box_re_nonneg_pair S f₁ f₁
  have n2 := box_re_nonneg_pair S f₂ f₂
  have n3 := box_re_nonneg_pair S f₃ f₃
  have n4 := box_re_nonneg_pair S f₄ f₄
  calc ‖box S f₁ f₂ f₃ f₄‖ ^ 4 = (‖box S f₁ f₂ f₃ f₄‖ ^ 2) ^ 2 := by ring
    _ ≤ ((box S f₁ f₄ f₁ f₄).re * (box S f₂ f₃ f₂ f₃).re) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h 2
    _ = (box S f₁ f₄ f₁ f₄).re ^ 2 * (box S f₂ f₃ f₂ f₃).re ^ 2 := by ring
    _ ≤ ((box S f₁ f₁ f₁ f₁).re * (box S f₄ f₄ f₄ f₄).re) *
          ((box S f₂ f₂ f₂ f₂).re * (box S f₃ f₃ f₃ f₃).re) :=
        mul_le_mul hx hy (sq_nonneg _) (mul_nonneg n1 n4)
    _ = _ := by ring

lemma box_self_le_l2sq_sq (S : Finset ι) (f : (ι → α) → ℂ) : (box S f f f f).re ≤ l2sq f ^ 2 := by
  have hL : 0 ≤ l2sq f ^ 2 := sq_nonneg _
  have key : ‖box S f f f f‖ ^ 2 ≤ (l2sq f ^ 2) ^ 2 := by
    rw [box_eq_swap]
    have h := norm_expect_expect_mul_sq_le (fun x y : ι → α => f x * f y)
      (fun x y : ι → α => star (f (swapL (ind S) x y)) * star (f (swapR (ind S) x y)))
    have e1 : 𝔼 x : ι → α, 𝔼 y : ι → α, ‖f x * f y‖ ^ 2 = l2sq f ^ 2 := by
      simp only [l2sq, norm_mul, mul_pow]
      rw [← Finset.expect_mul_expect, sq]
    have e2 : 𝔼 x : ι → α, 𝔼 y : ι → α,
        ‖star (f (swapL (ind S) x y)) * star (f (swapR (ind S) x y))‖ ^ 2 = l2sq f ^ 2 := by
      simp only [norm_mul, mul_pow, norm_star]
      rw [expect_expect_swap (ind S) (fun x y => ‖f x‖ ^ 2 * ‖f y‖ ^ 2)]
      simp only [l2sq]
      rw [← Finset.expect_mul_expect, sq]
    rw [e1, e2] at h
    refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
    · simp only [mul_assoc]
    · ring
  exact (Complex.re_le_norm _).trans ((sq_le_sq₀ (norm_nonneg _) hL).1 key)


def coinEquiv : Finset ι ≃ (ι → Bool) where
  toFun := ind
  invFun b := Finset.univ.filter (fun i => b i = true)
  left_inv S := by ext i; simp [ind]
  right_inv b := by funext i; simp [ind]


lemma val_eq_expect_box (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    val f₁ f₂ f₃ f₄ = 𝔼 S : Finset ι, box S f₁ f₂ f₃ f₄ := by
  have h1 : (𝔼 b : ι → Bool, 𝔼 x : ι → α, 𝔼 y : ι → α,
      f₁ x * f₂ y * star (f₃ (swapL b x y)) * star (f₄ (swapR b x y))) = val f₁ f₂ f₃ f₄ := by
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl (fun x _ => Finset.expect_comm _ _ _)
  rw [← h1]
  symm
  refine Fintype.expect_equiv coinEquiv _ _ (fun S => ?_)
  rw [box_eq_swap]
  rfl

lemma val_eq_ofReal_pair (f g : (ι → α) → ℂ) :
    val f g f g = ((𝔼 S : Finset ι, (box S f g f g).re : ℝ) : ℂ) := by
  rw [val_eq_expect_box, Complex.ofReal_expect]
  refine Finset.expect_congr rfl (fun S _ => ?_)
  rw [box_eq_ofReal_pair, Complex.ofReal_re]

lemma val_re_nonneg_pair (f g : (ι → α) → ℂ) : 0 ≤ (val f g f g).re := by
  rw [val_eq_ofReal_pair, Complex.ofReal_re]
  exact Finset.expect_nonneg (fun S _ => box_re_nonneg_pair S f g)

lemma val_pair_re_eq (f g : (ι → α) → ℂ) :
    (val f g f g).re = 𝔼 S : Finset ι, (box S f g f g).re := by
  rw [val_eq_ofReal_pair, Complex.ofReal_re]


lemma norm_val_le (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    ‖val f₁ f₂ f₃ f₄‖ ≤
      Real.sqrt (l2sq f₁) * Real.sqrt (l2sq f₂) * Real.sqrt (l2sq f₃) * Real.sqrt (l2sq f₄) := by
  set C := Real.sqrt (l2sq f₁) * Real.sqrt (l2sq f₂) * Real.sqrt (l2sq f₃) *
    Real.sqrt (l2sq f₄) with hC
  have hC0 : 0 ≤ C := by positivity
  have hC4 : C ^ 4 = l2sq f₁ ^ 2 * l2sq f₂ ^ 2 * l2sq f₃ ^ 2 * l2sq f₄ ^ 2 := by
    have : ∀ g : (ι → α) → ℂ, Real.sqrt (l2sq g) ^ 4 = l2sq g ^ 2 := fun g => by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (l2sq_nonneg g)]
    rw [hC]
    simp only [mul_pow, this]
  have hS : ∀ S : Finset ι, ‖box S f₁ f₂ f₃ f₄‖ ≤ C := by
    intro S
    have h := box_pow4_le S f₁ f₂ f₃ f₄
    have n1 := box_re_nonneg_pair S f₁ f₁
    have n2 := box_re_nonneg_pair S f₂ f₂
    have n3 := box_re_nonneg_pair S f₃ f₃
    have n4 := box_re_nonneg_pair S f₄ f₄
    have u1 := box_self_le_l2sq_sq S f₁
    have u2 := box_self_le_l2sq_sq S f₂
    have u3 := box_self_le_l2sq_sq S f₃
    have u4 := box_self_le_l2sq_sq S f₄
    have : ‖box S f₁ f₂ f₃ f₄‖ ^ 4 ≤ C ^ 4 := by
      rw [hC4]
      refine h.trans ?_
      gcongr
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hC0 (by norm_num)).1 this
  rw [val_eq_expect_box]
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  exact Finset.expect_le Finset.univ_nonempty (fun S _ => hS S)


def xorE (c : ι → Bool) : (ι → Bool) ≃ (ι → Bool) where
  toFun b := fun i => xor (b i) (c i)
  invFun b := fun i => xor (b i) (c i)
  left_inv b := by
    funext i
    show xor (xor (b i) (c i)) (c i) = b i
    cases b i <;> cases c i <;> rfl
  right_inv b := by
    funext i
    show xor (xor (b i) (c i)) (c i) = b i
    cases b i <;> cases c i <;> rfl

lemma swapL_swapL_swapR (b c : ι → Bool) (x y : ι → α) :
    swapL b (swapL c x y) (swapR c x y) = swapL (fun i => xor (b i) (c i)) x y := by
  funext i; cases hb : b i <;> cases hc : c i <;> simp [swapL, swapR, hb, hc]

lemma swapR_swapL_swapR (b c : ι → Bool) (x y : ι → α) :
    swapR b (swapL c x y) (swapR c x y) = swapR (fun i => xor (b i) (c i)) x y := by
  funext i; cases hb : b i <;> cases hc : c i <;> simp [swapL, swapR, hb, hc]


def swapU (f g : (ι → α) → ℂ) (x y : ι → α) : ℂ :=
  𝔼 b : ι → Bool, f (swapL b x y) * g (swapR b x y)

lemma swapU_swap (f g : (ι → α) → ℂ) (c : ι → Bool) (x y : ι → α) :
    swapU f g (swapL c x y) (swapR c x y) = swapU f g x y := by
  simp only [swapU, swapL_swapL_swapR, swapR_swapL_swapR]
  exact (Fintype.expect_equiv (xorE c) (fun b => f (swapL (fun i => xor (b i) (c i)) x y) *
    g (swapR (fun i => xor (b i) (c i)) x y)) (fun b => f (swapL b x y) * g (swapR b x y))
    (fun b => rfl))


lemma val_eq_expect_swap_swap (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    val f₁ f₂ f₃ f₄ = 𝔼 x : ι → α, 𝔼 y : ι → α,
      (𝔼 b : ι → Bool, f₁ (swapL b x y) * f₂ (swapR b x y)) *
        (𝔼 b : ι → Bool, star (f₃ (swapL b x y) * f₄ (swapR b x y))) := by
  have hG : ∀ x y : ι → α, (𝔼 b : ι → Bool, star (f₃ (swapL b x y) * f₄ (swapR b x y))) =
      star (swapU f₃ f₄ x y) := fun x y => by
    rw [swapU, star_expect]
  simp only [hG]
  have hA : val f₁ f₂ f₃ f₄ = 𝔼 x : ι → α, 𝔼 y : ι → α,
      f₁ x * f₂ y * star (swapU f₃ f₄ x y) := by
    simp only [val, swapU, star_expect]
    refine Finset.expect_congr rfl (fun x _ => Finset.expect_congr rfl (fun y _ => ?_))
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl (fun b _ => ?_)
    simp only [star_mul']
    ring
  have hB : ∀ c : ι → Bool, (𝔼 x : ι → α, 𝔼 y : ι → α, f₁ x * f₂ y * star (swapU f₃ f₄ x y)) =
      𝔼 x : ι → α, 𝔼 y : ι → α,
        f₁ (swapL c x y) * f₂ (swapR c x y) * star (swapU f₃ f₄ x y) := fun c => by
    rw [← expect_expect_swap c (fun x y => f₁ x * f₂ y * star (swapU f₃ f₄ x y))]
    simp only [swapU_swap]
  have hC : (𝔼 x : ι → α, 𝔼 y : ι → α, f₁ x * f₂ y * star (swapU f₃ f₄ x y)) =
      𝔼 c : ι → Bool, 𝔼 x : ι → α, 𝔼 y : ι → α,
        f₁ (swapL c x y) * f₂ (swapR c x y) * star (swapU f₃ f₄ x y) := by
    rw [Finset.expect_congr rfl (fun c _ => (hB c).symm), Fintype.expect_const]
  rw [hA, hC, Finset.expect_comm]
  refine Finset.expect_congr rfl (fun x _ => ?_)
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl (fun y _ => ?_)
  rw [Finset.expect_mul]

lemma val_pair_eq_expect_norm_sq (f g : (ι → α) → ℂ) :
    val f g f g = ((𝔼 x : ι → α, 𝔼 y : ι → α, ‖swapU f g x y‖ ^ 2 : ℝ) : ℂ) := by
  rw [val_eq_expect_swap_swap, Complex.ofReal_expect]
  refine Finset.expect_congr rfl (fun x _ => ?_)
  rw [Complex.ofReal_expect]
  refine Finset.expect_congr rfl (fun y _ => ?_)
  have hG : (𝔼 b : ι → Bool, star (f (swapL b x y) * g (swapR b x y))) =
      star (swapU f g x y) := by rw [swapU, star_expect]
  rw [hG, Complex.ofReal_pow]
  have := Complex.mul_conj' (swapU f g x y)
  rw [Complex.star_def, swapU]
  exact this


lemma val_sq_le (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    ‖val f₁ f₂ f₃ f₄‖ ^ 2 ≤ (val f₁ f₂ f₁ f₂).re * (val f₃ f₄ f₃ f₄).re := by
  have h := norm_expect_expect_mul_sq_le (fun x y : ι → α => swapU f₁ f₂ x y)
    (fun x y : ι → α => star (swapU f₃ f₄ x y))
  have e : val f₁ f₂ f₃ f₄ = 𝔼 x : ι → α, 𝔼 y : ι → α,
      swapU f₁ f₂ x y * star (swapU f₃ f₄ x y) := by
    rw [val_eq_expect_swap_swap]
    refine Finset.expect_congr rfl (fun x _ => Finset.expect_congr rfl (fun y _ => ?_))
    rw [swapU, swapU, star_expect]
  rw [e, val_pair_eq_expect_norm_sq, val_pair_eq_expect_norm_sq, Complex.ofReal_re,
    Complex.ofReal_re]
  simpa only [norm_star] using h


lemma val_pair_sq_le (f₁ f₂ : (ι → α) → ℂ) :
    (val f₁ f₂ f₁ f₂).re ^ 2 ≤ (val f₁ f₁ f₁ f₁).re * (val f₂ f₂ f₂ f₂).re := by
  rw [val_pair_re_eq, val_pair_re_eq, val_pair_re_eq]
  have hr : ∀ S : Finset ι, (box S f₁ f₂ f₁ f₂).re ≤
      Real.sqrt (box S f₁ f₁ f₁ f₁).re * Real.sqrt (box S f₂ f₂ f₂ f₂).re := fun S => by
    rw [← Real.sqrt_mul (box_re_nonneg_pair S f₁ f₁)]
    exact Real.le_sqrt_of_sq_le (box_pair_sq_le S f₁ f₂)
  have h0 : 0 ≤ 𝔼 S : Finset ι, (box S f₁ f₂ f₁ f₂).re :=
    Finset.expect_nonneg (fun S _ => box_re_nonneg_pair S f₁ f₂)
  calc (𝔼 S : Finset ι, (box S f₁ f₂ f₁ f₂).re) ^ 2
      ≤ (𝔼 S : Finset ι, Real.sqrt (box S f₁ f₁ f₁ f₁).re *
          Real.sqrt (box S f₂ f₂ f₂ f₂).re) ^ 2 :=
        pow_le_pow_left₀ h0 (Finset.expect_le_expect (fun S _ => hr S)) 2
    _ ≤ (𝔼 S : Finset ι, Real.sqrt (box S f₁ f₁ f₁ f₁).re ^ 2) *
          𝔼 S : Finset ι, Real.sqrt (box S f₂ f₂ f₂ f₂).re ^ 2 :=
        Finset.expect_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by
        simp only [Real.sq_sqrt (box_re_nonneg_pair _ _ _)]


def swapNorm (f : (ι → α) → ℂ) : ℝ := ((val f f f f).re) ^ (1 / 4 : ℝ)

lemma swapNorm_nonneg (f : (ι → α) → ℂ) : 0 ≤ swapNorm f :=
  Real.rpow_nonneg (val_re_nonneg_pair f f) _

lemma swapNorm_pow_four (f : (ι → α) → ℂ) : swapNorm f ^ 4 = (val f f f f).re := by
  rw [swapNorm, ← Real.rpow_natCast, ← Real.rpow_mul (val_re_nonneg_pair f f)]
  norm_num


lemma norm_val_le_swapNorm (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    ‖val f₁ f₂ f₃ f₄‖ ≤ swapNorm f₁ * swapNorm f₂ * swapNorm f₃ * swapNorm f₄ := by
  have pair : ∀ g h : (ι → α) → ℂ,
      (val g h g h).re ≤ (swapNorm g * swapNorm h) ^ 2 := fun g h => by
    have h1 := val_pair_sq_le g h
    rw [← swapNorm_pow_four g, ← swapNorm_pow_four h] at h1
    have hg := swapNorm_nonneg g
    have hh := swapNorm_nonneg h
    have h2 : (val g h g h).re ^ 2 ≤ ((swapNorm g * swapNorm h) ^ 2) ^ 2 := by
      calc _ ≤ _ := h1
        _ = _ := by ring
    exact (sq_le_sq₀ (val_re_nonneg_pair g h) (sq_nonneg _)).1 h2
  have h := val_sq_le f₁ f₂ f₃ f₄
  have n1 := swapNorm_nonneg f₁
  have n2 := swapNorm_nonneg f₂
  have n3 := swapNorm_nonneg f₃
  have n4 := swapNorm_nonneg f₄
  have hb : ‖val f₁ f₂ f₃ f₄‖ ^ 2 ≤ (swapNorm f₁ * swapNorm f₂ * swapNorm f₃ * swapNorm f₄) ^ 2 := by
    calc _ ≤ _ := h
      _ ≤ (swapNorm f₁ * swapNorm f₂) ^ 2 * (swapNorm f₃ * swapNorm f₄) ^ 2 :=
          mul_le_mul (pair f₁ f₂) (pair f₃ f₄) (val_re_nonneg_pair f₃ f₄) (sq_nonneg _)
      _ = _ := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg n1 n2) n3) n4)).1 hb

lemma val_add₁ (f g f₂ f₃ f₄ : (ι → α) → ℂ) :
    val (f + g) f₂ f₃ f₄ = val f f₂ f₃ f₄ + val g f₂ f₃ f₄ := by
  simp only [val, Pi.add_apply, Finset.expect_add_distrib, add_mul]

lemma val_add₂ (f₁ f g f₃ f₄ : (ι → α) → ℂ) :
    val f₁ (f + g) f₃ f₄ = val f₁ f f₃ f₄ + val f₁ g f₃ f₄ := by
  simp only [val, Pi.add_apply, mul_add, add_mul, Finset.expect_add_distrib]

lemma val_add₃ (f₁ f₂ f g f₄ : (ι → α) → ℂ) :
    val f₁ f₂ (f + g) f₄ = val f₁ f₂ f f₄ + val f₁ f₂ g f₄ := by
  simp only [val, Pi.add_apply, star_add, mul_add, add_mul, Finset.expect_add_distrib]

lemma val_add₄ (f₁ f₂ f₃ f g : (ι → α) → ℂ) :
    val f₁ f₂ f₃ (f + g) = val f₁ f₂ f₃ f + val f₁ f₂ f₃ g := by
  simp only [val, Pi.add_apply, star_add, mul_add, Finset.expect_add_distrib]


def valHom₁ (f₂ f₃ f₄ : (ι → α) → ℂ) : ((ι → α) → ℂ) →+ ℂ where
  toFun f := val f f₂ f₃ f₄
  map_zero' := by simp [val]
  map_add' f g := val_add₁ f g f₂ f₃ f₄

def valHom₂ (f₁ f₃ f₄ : (ι → α) → ℂ) : ((ι → α) → ℂ) →+ ℂ where
  toFun f := val f₁ f f₃ f₄
  map_zero' := by simp [val]
  map_add' f g := val_add₂ f₁ f g f₃ f₄

def valHom₃ (f₁ f₂ f₄ : (ι → α) → ℂ) : ((ι → α) → ℂ) →+ ℂ where
  toFun f := val f₁ f₂ f f₄
  map_zero' := by simp [val]
  map_add' f g := val_add₃ f₁ f₂ f g f₄

def valHom₄ (f₁ f₂ f₃ : (ι → α) → ℂ) : ((ι → α) → ℂ) →+ ℂ where
  toFun f := val f₁ f₂ f₃ f
  map_zero' := by simp [val]
  map_add' f g := val_add₄ f₁ f₂ f₃ f g

lemma val_sum_four (u : Fin 2 → (ι → α) → ℂ) :
    val (∑ a, u a) (∑ a, u a) (∑ a, u a) (∑ a, u a) =
      ∑ a, ∑ b, ∑ c, ∑ d, val (u a) (u b) (u c) (u d) := by
  have e1 := map_sum (valHom₁ (∑ a, u a) (∑ a, u a) (∑ a, u a)) u Finset.univ
  simp only [valHom₁, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at e1
  rw [e1]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have e2 := map_sum (valHom₂ (u a) (∑ a, u a) (∑ a, u a)) u Finset.univ
  simp only [valHom₂, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at e2
  rw [e2]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have e3 := map_sum (valHom₃ (u a) (u b) (∑ a, u a)) u Finset.univ
  simp only [valHom₃, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at e3
  rw [e3]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have e4 := map_sum (valHom₄ (u a) (u b) (u c)) u Finset.univ
  simp only [valHom₄, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at e4
  exact e4


lemma swapNorm_add_le (f g : (ι → α) → ℂ) : swapNorm (f + g) ≤ swapNorm f + swapNorm g := by
  have hs0 := swapNorm_nonneg f
  have hs1 := swapNorm_nonneg g
  let u : Fin 2 → (ι → α) → ℂ := ![f, g]
  have hu : f + g = ∑ a, u a := by simp [u, Fin.sum_univ_two]
  have hnorm : (val (f + g) (f + g) (f + g) (f + g)).re ≤ (swapNorm f + swapNorm g) ^ 4 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [hu, val_sum_four]
    calc ‖∑ a, ∑ b, ∑ c, ∑ d, val (u a) (u b) (u c) (u d)‖
        ≤ ∑ a, ∑ b, ∑ c, ∑ d, ‖val (u a) (u b) (u c) (u d)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _ => ?_))
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun b _ => ?_))
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun c _ => ?_))
          exact norm_sum_le _ _
      _ ≤ ∑ a, ∑ b, ∑ c, ∑ d,
            swapNorm (u a) * swapNorm (u b) * swapNorm (u c) * swapNorm (u d) := by
          gcongr with a _ b _ c _ d _
          exact norm_val_le_swapNorm _ _ _ _
      _ = (swapNorm f + swapNorm g) ^ 4 := by
          simp only [Fin.sum_univ_two, u]
          simp
          ring
  have h4 : swapNorm (f + g) ^ 4 ≤ (swapNorm f + swapNorm g) ^ 4 := by
    rw [swapNorm_pow_four]; exact hnorm
  exact (pow_le_pow_iff_left₀ (swapNorm_nonneg _) (add_nonneg hs0 hs1) (by norm_num)).1 h4

lemma val_smul_four (c : ℂ) (f : (ι → α) → ℂ) :
    val (c • f) (c • f) (c • f) (c • f) = ((‖c‖ ^ 4 : ℝ) : ℂ) * val f f f f := by
  have hK : ((‖c‖ ^ 4 : ℝ) : ℂ) = (c * star c) * (c * star c) := by
    have := Complex.mul_conj' c
    rw [Complex.star_def, this]
    push_cast
    ring
  rw [hK, val, val, Finset.mul_expect]
  refine Finset.expect_congr rfl (fun x _ => ?_)
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl (fun y _ => ?_)
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl (fun b _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  ring

lemma swapNorm_smul (c : ℂ) (f : (ι → α) → ℂ) : swapNorm (c • f) = ‖c‖ * swapNorm f := by
  have hre : (val (c • f) (c • f) (c • f) (c • f)).re = ‖c‖ ^ 4 * (val f f f f).re := by
    rw [val_smul_four, Complex.re_ofReal_mul]
  rw [swapNorm, hre, Real.mul_rpow (by positivity) (val_re_nonneg_pair f f)]
  congr 1
  rw [one_div]
  exact_mod_cast Real.pow_rpow_inv_natCast (norm_nonneg c) (by norm_num : (4 : ℕ) ≠ 0)

lemma box_empty_self (f : (ι → α) → ℂ) : box ∅ f f f f = ((l2sq f ^ 2 : ℝ) : ℂ) := by
  have hp : ∀ x y : ι → α, f x * f y * star (f x) * star (f y) =
      ((‖f x‖ ^ 2 * ‖f y‖ ^ 2 : ℝ) : ℂ) := by
    intro x y
    rw [show f x * f y * star (f x) * star (f y) = (f x * star (f x)) * (f y * star (f y)) by
      ring, Complex.star_def, Complex.mul_conj', Complex.mul_conj']
    push_cast
    ring
  simp only [box, Finset.piecewise_empty, hp]
  have h2 : l2sq f ^ 2 = 𝔼 x : ι → α, 𝔼 y : ι → α, (‖f x‖ ^ 2 * ‖f y‖ ^ 2) := by
    rw [sq, l2sq, Finset.expect_mul_expect]
  rw [h2, Complex.ofReal_expect]
  refine Finset.expect_congr rfl (fun x _ => ?_)
  rw [Complex.ofReal_expect]

lemma swapNorm_eq_zero_iff (f : (ι → α) → ℂ) : swapNorm f = 0 ↔ f = 0 := by
  constructor
  · intro h
    have hN : (val f f f f).re = 0 := by
      have := (Real.rpow_eq_zero (val_re_nonneg_pair f f) (by norm_num : (1 / 4 : ℝ) ≠ 0)).1 h
      exact this
    rw [val_pair_re_eq, Finset.expect_eq_zero_iff_of_nonneg
      (fun S _ => box_re_nonneg_pair S f f)] at hN
    have h0 := hN ∅ (Finset.mem_univ _)
    rw [box_empty_self, Complex.ofReal_re] at h0
    have hl : l2sq f = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h0
    have := (Fintype.expect_eq_zero_iff_of_nonneg (f := fun x : ι → α => ‖f x‖ ^ 2)
      (fun x => sq_nonneg _)).1 hl
    funext x
    have hx := congrFun this x
    simpa using hx
  · rintro rfl
    have : val (0 : (ι → α) → ℂ) 0 0 0 = 0 := by simp [val]
    rw [swapNorm, this]
    simp

end SwapNorm

end TrackB

end RestrictedPolynomials

end


section

/- RestrictedPolynomials.TrackB.RestrictCompose -/
section

open Finset

noncomputable section

namespace RestrictedPolynomials

namespace TrackB

section Compose

variable {α : Type} [Fintype α] [DecidableEq α] {ι : Type} [Fintype ι] [DecidableEq ι]


def composeSet (I : Finset ι) (I' : Finset ↥Iᶜ) : Finset ι :=
  I ∪ I'.map (Function.Embedding.subtype _)

theorem mem_composeSet {I : Finset ι} {I' : Finset ↥Iᶜ} {i : ι} :
    i ∈ composeSet I I' ↔ i ∈ I ∨ ∃ h : i ∉ I, (⟨i, mem_compl.2 h⟩ : ↥Iᶜ) ∈ I' := by
  simp [composeSet]


def composeVals (I : Finset ι) (I' : Finset ↥Iᶜ) (w : I → α) (w' : I' → α) :
    composeSet I I' → α :=
  fun j => if h : j.1 ∈ I then w ⟨j.1, h⟩ else
    w' ⟨⟨j.1, mem_compl.2 h⟩, by
      have := j.2
      rw [mem_composeSet] at this
      rcases this with h' | ⟨_, h'⟩
      · exact absurd h' h
      · exact h'⟩


def composeEquiv (I : Finset ι) (I' : Finset ↥Iᶜ) : ↥(composeSet I I')ᶜ ≃ ↥I'ᶜ where
  toFun j := ⟨⟨j.1, by
      have := j.2
      simp only [mem_compl, mem_composeSet, not_or, not_exists] at this
      exact mem_compl.2 this.1⟩, by
      have := j.2
      simp only [mem_compl, mem_composeSet, not_or, not_exists] at this
      exact mem_compl.2 (this.2 this.1)⟩
  invFun a := ⟨a.1.1, by
      have h1 := a.2
      have h2 := a.1.2
      simp only [mem_compl, mem_composeSet, not_or, not_exists] at h1 h2 ⊢
      exact ⟨h2, fun _ => h1⟩⟩
  left_inv j := rfl
  right_inv a := rfl


theorem restrictFix_compose (I : Finset ι) (I' : Finset ↥Iᶜ) (w : I → α) (w' : I' → α)
    (f : (ι → α) → ℂ) (y : ↥I'ᶜ → α) :
    restrictFix I' w' (restrictFix I w f) y =
      restrictFix (composeSet I I') (composeVals I I' w w') f
        (fun j => y (composeEquiv I I' j)) := by
  unfold restrictFix
  congr 1
  funext i
  by_cases hi : i ∈ I
  · have hJ : i ∈ composeSet I I' := mem_composeSet.2 (Or.inl hi)
    simp [glueFix, hi, hJ, composeVals]
  · by_cases hi' : (⟨i, mem_compl.2 hi⟩ : ↥Iᶜ) ∈ I'
    · have hJ : i ∈ composeSet I I' := mem_composeSet.2 (Or.inr ⟨hi, hi'⟩)
      simp [glueFix, hi, hi', hJ, composeVals]
    · have hJ : i ∉ composeSet I I' := by
        intro h
        rcases mem_composeSet.1 h with h1 | ⟨_, h2⟩
        · exact hi h1
        · exact hi' h2
      simp [glueFix, hi, hi', hJ, composeEquiv]


private def liftSome (ν : FinProb α) : FinProb (Option α) where
  prob o := match o with
    | none => 0
    | some a => ν.prob a
  nonneg o := by
    cases o
    · exact le_rfl
    · exact ν.nonneg _
  sum_eq_one := by
    rw [Fintype.sum_option]
    simp [ν.sum_eq_one]


private def noneP : FinProb (Option α) where
  prob o := if o = none then 1 else 0
  nonneg o := by split_ifs <;> norm_num
  sum_eq_one := by simp


private def mixP {β : Type} [Fintype β] (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (A B : FinProb β) :
    FinProb β where
  prob x := q * A.prob x + (1 - q) * B.prob x
  nonneg x := add_nonneg (mul_nonneg h0 (A.nonneg _)) (mul_nonneg (by linarith) (B.nonneg _))
  sum_eq_one := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, A.sum_eq_one, B.sum_eq_one]
    ring

private theorem cexpect_liftSome {κ : Type} [Fintype κ] [DecidableEq κ] (ν : FinProb α)
    (H : (κ → Option α) → ℂ) :
    ((liftSome ν).pi κ).cexpect H = (ν.pi κ).cexpect fun w => H (fun i => some (w i)) := by
  unfold FinProb.cexpect
  symm
  refine Fintype.sum_of_injective (fun (w : κ → α) (i : κ) => some (w i)) ?_ _ _ ?_ ?_
  · intro w w' h
    funext i
    exact Option.some.inj (congrFun h i)
  · intro y hy
    have : ∃ i, y i = none := by
      by_contra hne
      push Not at hne
      apply hy
      refine ⟨fun i => (y i).get (Option.isSome_iff_ne_none.2 (hne i)), ?_⟩
      funext i
      simp
    obtain ⟨i, hi⟩ := this
    have : (liftSome ν).prob (y i) = 0 := by simp [liftSome, hi]
    rw [FinProb.pi_prob, Finset.prod_eq_zero (Finset.mem_univ i) this]
    simp
  · intro w
    simp [FinProb.pi_prob, liftSome]

private theorem cexpect_noneP {κ : Type} [Fintype κ] [DecidableEq κ]
    (H : (κ → Option α) → ℂ) :
    ((noneP (α := α)).pi κ).cexpect H = H (fun _ => none) := by
  unfold FinProb.cexpect
  rw [Finset.sum_eq_single (fun _ => none)]
  · simp [FinProb.pi_prob, noneP]
  · intro y _ hy
    have : ∃ i, y i ≠ none := by
      by_contra hne
      push Not at hne
      exact hy (funext hne)
    obtain ⟨i, hi⟩ := this
    have : (noneP (α := α)).prob (y i) = 0 := by simp [noneP, hi]
    rw [FinProb.pi_prob, Finset.prod_eq_zero (Finset.mem_univ i) this]
    simp
  · simp


private def codeSet (x : ι → Option α) : Finset ι := univ.filter fun i => (x i).isSome

private def codeVals (x : ι → Option α) : ↥(codeSet x) → α :=
  fun j => (x j.1).get (by simpa [codeSet] using j.2)

private def codeΦ (Φ : ∀ J : Finset ι, (↥J → α) → ℂ) (x : ι → Option α) : ℂ :=
  Φ (codeSet x) (codeVals x)

omit [DecidableEq α] in

private theorem Phi_congr (Φ : ∀ J : Finset ι, (↥J → α) → ℂ) {J J' : Finset ι} (h : J = J')
    {v : J → α} {v' : J' → α} (hv : ∀ i (hi : i ∈ J), v ⟨i, hi⟩ = v' ⟨i, h ▸ hi⟩) :
    Φ J v = Φ J' v' := by
  subst h
  congr 1
  funext j
  exact hv j.1 j.2

private theorem restrict_key_opt {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℝ} (h0 : 0 ≤ q)
    (h1 : q ≤ 1) (ν : FinProb α) (B μ : FinProb (Option α))
    (hmix : ∀ x, μ.prob x = q * (liftSome ν).prob x + (1 - q) * B.prob x)
    (G : (ι → Option α) → ℂ) :
    subsetExpect q h0 h1 (fun I => (B.pi ↥Iᶜ).cexpect fun z => (ν.pi ↥I).cexpect fun w =>
      G (glueFree I (fun j => some (w j)) z)) = (μ.pi ι).cexpect G := by
  rw [← restrict_key h0 h1 (liftSome ν) B μ hmix G]
  congr 1
  funext I
  congr 1
  funext z
  rw [cexpect_liftSome]

private theorem codeΦ_single (Φ : ∀ J : Finset ι, (↥J → α) → ℂ) (J : Finset ι) (w : J → α) :
    codeΦ Φ (glueFree J (fun j => some (w j)) (fun _ => (none : Option α))) = Φ J w := by
  unfold codeΦ
  have hJ : codeSet (glueFree J (fun j => some (w j)) (fun _ => (none : Option α))) = J := by
    ext i
    by_cases hi : i ∈ J <;> simp [codeSet, glueFree, hi]
  refine Phi_congr Φ hJ fun i hi => ?_
  have hi' : i ∈ J := hJ ▸ hi
  simp [codeVals, glueFree, hi']

private theorem codeΦ_compose (Φ : ∀ J : Finset ι, (↥J → α) → ℂ) (I : Finset ι)
    (I' : Finset ↥Iᶜ) (w : I → α) (w' : I' → α) :
    codeΦ Φ (glueFree I (fun j => some (w j))
      (glueFree I' (fun j => some (w' j)) (fun _ => (none : Option α)))) =
      Φ (composeSet I I') (composeVals I I' w w') := by
  unfold codeΦ
  have hJ : codeSet (glueFree I (fun j => some (w j))
      (glueFree I' (fun j => some (w' j)) (fun _ => (none : Option α)))) = composeSet I I' := by
    ext i
    rw [mem_composeSet]
    by_cases hi : i ∈ I
    · simp [codeSet, glueFree, hi]
    · by_cases hi' : (⟨i, mem_compl.2 hi⟩ : ↥Iᶜ) ∈ I'
      · simp [codeSet, glueFree, hi, hi']
      · simp [codeSet, glueFree, hi, hi']
  refine Phi_congr Φ hJ fun i hi => ?_
  by_cases hiI : i ∈ I
  · simp [codeVals, glueFree, hiI, composeVals]
  · have hi' : (⟨i, mem_compl.2 hiI⟩ : ↥Iᶜ) ∈ I' := by
      rcases mem_composeSet.1 (hJ ▸ hi) with h | ⟨_, h⟩
      · exact absurd h hiI
      · exact h
    simp [codeVals, glueFree, hiI, hi', composeVals]


theorem nested_restriction_law {ρ ρ' : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρ'0 : 0 ≤ ρ')
    (hρ'1 : ρ' ≤ 1) (ν ν' νbar : FinProb α)
    (hbar : ∀ a, (1 - ρ * ρ') * νbar.prob a =
      (1 - ρ) * ν.prob a + ρ * (1 - ρ') * ν'.prob a)
    (Φ : ∀ J : Finset ι, (↥J → α) → ℂ) :
    subsetExpect (1 - ρ) (by linarith) (by linarith) (fun I =>
      (ν.pi ↥I).cexpect fun w =>
        subsetExpect (ι := ↥Iᶜ) (1 - ρ') (by linarith) (by linarith) fun I' =>
          (ν'.pi ↥I').cexpect fun w' => Φ (composeSet I I') (composeVals I I' w w')) =
      subsetExpect (1 - ρ * ρ') (by nlinarith [mul_nonneg hρ0 hρ'0])
        (by nlinarith [mul_nonneg hρ0 hρ'0]) (fun J => (νbar.pi ↥J).cexpect (Φ J)) := by
  have hq0 : 0 ≤ 1 - ρ * ρ' := by nlinarith [mul_nonneg hρ0 hρ'0]
  have hq1 : 1 - ρ * ρ' ≤ 1 := by nlinarith [mul_nonneg hρ0 hρ'0]
  let μ' : FinProb (Option α) :=
    mixP (1 - ρ') (by linarith) (by linarith) (liftSome ν') noneP
  let M : FinProb (Option α) := mixP (1 - ρ * ρ') hq0 hq1 (liftSome νbar) noneP
  have hM : ∀ x, M.prob x = (1 - ρ) * (liftSome ν).prob x + (1 - (1 - ρ)) * μ'.prob x := by
    intro x
    cases x with
    | none => simp [M, μ', mixP, liftSome, noneP]
    | some a =>
      simp only [M, μ', mixP, liftSome, noneP]
      simp
      linear_combination hbar a

  have hR : subsetExpect (1 - ρ * ρ') hq0 hq1 (fun J => (νbar.pi ↥J).cexpect (Φ J)) =
      (M.pi ι).cexpect (codeΦ Φ) := by
    rw [← restrict_key_opt hq0 hq1 νbar noneP M (fun x => rfl) (codeΦ Φ)]
    congr 1
    funext J
    rw [cexpect_noneP]
    simp only [codeΦ_single]
  have hL : ∀ (I : Finset ι) (w : I → α),
      subsetExpect (ι := ↥Iᶜ) (1 - ρ') (by linarith) (by linarith) (fun I' =>
        (ν'.pi ↥I').cexpect fun w' => Φ (composeSet I I') (composeVals I I' w w')) =
      (μ'.pi ↥Iᶜ).cexpect fun u => codeΦ Φ (glueFree I (fun j => some (w j)) u) := by
    intro I w
    rw [← restrict_key_opt (ι := ↥Iᶜ) (by linarith : 0 ≤ 1 - ρ') (by linarith) ν' noneP μ'
      (fun x => rfl) (fun u => codeΦ Φ (glueFree I (fun j => some (w j)) u))]
    congr 1
    funext I'
    rw [cexpect_noneP]
    congr 1
    funext w'
    exact (codeΦ_compose Φ I I' w w').symm
  rw [hR, ← restrict_key_opt (by linarith : 0 ≤ 1 - ρ) (by linarith) ν μ' M hM (codeΦ Φ)]
  congr 1
  funext I
  calc (ν.pi ↥I).cexpect (fun w => subsetExpect (ι := ↥Iᶜ) (1 - ρ') (by linarith) (by linarith)
          (fun I' => (ν'.pi ↥I').cexpect fun w' => Φ (composeSet I I') (composeVals I I' w w')))
      = (ν.pi ↥I).cexpect fun w => (μ'.pi ↥Iᶜ).cexpect fun u =>
          codeΦ Φ (glueFree I (fun j => some (w j)) u) := by
        congr 1
        funext w
        exact hL I w
    _ = _ := cexpect_comm _ _ _

end Compose

end TrackB

end RestrictedPolynomials

end

end


section

/- RestrictedPolynomials.TrackB.SwapSvd -/
section

open Finset

open scoped BigOperators NNRat

noncomputable section

namespace RestrictedPolynomials

namespace TrackB

section SVD

variable {S T : Type*} [Fintype S] [Fintype T]


def uinner (u v : S → ℂ) : ℂ := 𝔼 s, u s * star (v s)


def matL2sq (M : S → T → ℂ) : ℝ := 𝔼 s, 𝔼 t, ‖M s t‖ ^ 2


structure IsSVD (M : S → T → ℂ) (r : ℕ) (lam : Fin r → ℝ) (g : Fin r → S → ℂ)
    (h : Fin r → T → ℂ) : Prop where
  pos : ∀ i, 0 < lam i
  antitone : Antitone lam
  orth_g : ∀ i j, uinner (g i) (g j) = if i = j then 1 else 0
  orth_h : ∀ i j, uinner (h i) (h j) = if i = j then 1 else 0
  decomp : ∀ s t, M s t = ∑ i, (lam i : ℂ) * g i s * h i t


private structure PreSVD (M : S → T → ℂ) (r : ℕ) (lam : Fin r → ℝ) (g : Fin r → S → ℂ)
    (h : Fin r → T → ℂ) : Prop where
  pos : ∀ i, 0 < lam i
  orth_g : ∀ i j, uinner (g i) (g j) = if i = j then 1 else 0
  orth_h : ∀ i j, uinner (h i) (h j) = if i = j then 1 else 0
  decomp : ∀ s t, M s t = ∑ i, (lam i : ℂ) * g i s * h i t

private lemma uinner_eq_sum (u v : S → ℂ) :
    uinner u v = (∑ s, u s * star (v s)) / (Fintype.card S : ℂ) := by
  simp [uinner, Fintype.expect_eq_sum_div_card]

private lemma PreSVD.sort {M : S → T → ℂ} {r : ℕ} {lam : Fin r → ℝ} {g : Fin r → S → ℂ}
    {h : Fin r → T → ℂ} (hM : PreSVD M r lam g h) :
    ∃ (lam' : Fin r → ℝ) (g' : Fin r → S → ℂ) (h' : Fin r → T → ℂ), IsSVD M r lam' g' h' := by
  let σ := Tuple.sort (fun i => - lam i)
  have hmono : Monotone ((fun i => - lam i) ∘ σ) := Tuple.monotone_sort _
  refine ⟨lam ∘ σ, g ∘ σ, h ∘ σ, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i => hM.pos _
  · intro i j hij
    have := hmono hij
    simp only [Function.comp_apply, neg_le_neg_iff] at this
    exact this
  · intro i j
    simp only [Function.comp_apply]
    rw [hM.orth_g]
    simp [σ.injective.eq_iff]
  · intro i j
    simp only [Function.comp_apply]
    rw [hM.orth_h]
    simp [σ.injective.eq_iff]
  · intro s t
    rw [hM.decomp s t]
    exact (Equiv.sum_comp σ (fun k => (lam k : ℂ) * g k s * h k t)).symm

private lemma preSVD_of_std [Nonempty S] [Nonempty T] {M : S → T → ℂ} {r : ℕ} (σ : Fin r → ℝ)
    (u : Fin r → S → ℂ) (v : Fin r → T → ℂ) (hσ : ∀ i, 0 < σ i)
    (hu : ∀ i j, ∑ s, u i s * star (u j s) = if i = j then 1 else 0)
    (hv : ∀ i j, ∑ t, star (v i t) * v j t = if i = j then 1 else 0)
    (hd : ∀ s t, M s t = ∑ i, (σ i : ℂ) * u i s * star (v i t)) :
    PreSVD M r (fun i => σ i / (Real.sqrt (Fintype.card S) * Real.sqrt (Fintype.card T)))
      (fun i s => (Real.sqrt (Fintype.card S) : ℂ) * u i s)
      (fun i t => (Real.sqrt (Fintype.card T) : ℂ) * star (v i t)) := by
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  have hc : 0 < Real.sqrt (Fintype.card S) := Real.sqrt_pos.2 hS
  have hd' : 0 < Real.sqrt (Fintype.card T) := Real.sqrt_pos.2 hT
  have hcc : (Real.sqrt (Fintype.card S) : ℂ) * (Real.sqrt (Fintype.card S) : ℂ) =
      (Fintype.card S : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hS.le]; simp
  have hdd : (Real.sqrt (Fintype.card T) : ℂ) * (Real.sqrt (Fintype.card T) : ℂ) =
      (Fintype.card T : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hT.le]; simp
  have hSc : (Fintype.card S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have hTc : (Fintype.card T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hc0 : (Real.sqrt (Fintype.card S) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hd0 : (Real.sqrt (Fintype.card T) : ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
  refine ⟨fun i => div_pos (hσ i) (mul_pos hc hd'), fun i j => ?_, fun i j => ?_, fun s t => ?_⟩
  · rw [uinner_eq_sum]
    have : ∑ s, (Real.sqrt (Fintype.card S) : ℂ) * u i s *
        star ((Real.sqrt (Fintype.card S) : ℂ) * u j s) =
        (Fintype.card S : ℂ) * ∑ s, u i s * star (u j s) := by
      rw [Finset.mul_sum, ← hcc]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    rw [this, hu, mul_div_cancel_left₀ _ hSc]
  · rw [uinner_eq_sum]
    have : ∑ t, (Real.sqrt (Fintype.card T) : ℂ) * star (v i t) *
        star ((Real.sqrt (Fintype.card T) : ℂ) * star (v j t)) =
        (Fintype.card T : ℂ) * ∑ t, star (v i t) * v j t := by
      rw [Finset.mul_sum, ← hdd]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      ring
    rw [this, hv, mul_div_cancel_left₀ _ hTc]
  · rw [hd s t]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hσc : (σ i : ℂ) ≠ 0 := by exact_mod_cast (hσ i).ne'
    push_cast
    field_simp


private lemma svd_std (M : S → T → ℂ) :
    ∃ (r : ℕ) (σ : Fin r → ℝ) (u : Fin r → S → ℂ) (v : Fin r → T → ℂ),
      (∀ i, 0 < σ i) ∧
      (∀ i j, ∑ s, u i s * star (u j s) = if i = j then 1 else 0) ∧
      (∀ i j, ∑ t, star (v i t) * v j t = if i = j then 1 else 0) ∧
      (∀ s t, M s t = ∑ i, (σ i : ℂ) * u i s * star (v i t)) := by
  classical
  let A : Matrix S T ℂ := M
  let B : Matrix T T ℂ := A.conjTranspose * A
  have hB : B.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  let U := hB.eigenvectorUnitary
  let V : Matrix T T ℂ := (U : Matrix T T ℂ)
  let μ : T → ℝ := hB.eigenvalues
  have hVV : star V * V = 1 := Unitary.coe_star_mul_self U
  have hVV' : V * star V = 1 := Unitary.coe_mul_star_self U
  let col : T → T → ℂ := fun k t => V t k
  let w : T → S → ℂ := fun k => A.mulVec (col k)
  have hcol : ∀ k, (col k) = ⇑(hB.eigenvectorBasis k) := fun k => rfl
  have heig : ∀ k t, (B.mulVec (col k)) t = (μ k : ℂ) * col k t := by
    intro k t
    have := congrFun (hB.mulVec_eigenvectorBasis k) t
    rw [← hcol k] at this
    simpa [Complex.real_smul] using this
  have hcolorth : ∀ k l, ∑ t, star (col k t) * col l t = if k = l then 1 else 0 := by
    intro k l
    have := congrFun (congrFun hVV k) l
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, col] using this
  have hwinner : ∀ k l, ∑ s, star (w k s) * w l s = (μ l : ℂ) * (if k = l then 1 else 0) := by
    intro k l
    have h1 : ∑ s, star (w k s) * w l s = ∑ t, star (col k t) * (B.mulVec (col l)) t := by
      simp only [w, B, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
      rw [Finset.sum_comm (f := fun x x_1 => ∑ i, star (A x i) * star (col k i) * _)]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [h1]
    simp_rw [heig, mul_left_comm _ (μ l : ℂ)]
    rw [← Finset.mul_sum, hcolorth]
  have hμ : ∀ k, μ k = ∑ s, ‖w k s‖ ^ 2 := by
    intro k
    have h := hwinner k k
    simp only [ite_true, mul_one] at h
    have : ((μ k : ℝ) : ℂ) = ((∑ s, ‖w k s‖ ^ 2 : ℝ) : ℂ) := by
      rw [← h]; push_cast
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
    exact_mod_cast this
  have hμnn : ∀ k, 0 ≤ μ k := fun k => by rw [hμ]; positivity
  have hw0 : ∀ k, μ k = 0 → ∀ s, w k s = 0 := by
    intro k hk s
    rw [hμ] at hk
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => by positivity)).1 hk s (mem_univ _)
    simpa using this
  let K : Finset T := univ.filter (fun k => μ k ≠ 0)
  let κ : Fin K.card → T := fun i => (K.equivFin.symm i : T)
  have hκinj : Function.Injective κ := fun i j h => K.equivFin.symm.injective (Subtype.ext h)
  have hκK : ∀ i, μ (κ i) ≠ 0 := fun i => (Finset.mem_filter.1 (K.equivFin.symm i).2).2
  have hμpos : ∀ i, 0 < μ (κ i) := fun i => lt_of_le_of_ne (hμnn _) (Ne.symm (hκK i))
  have hsq : ∀ i, ((Real.sqrt (μ (κ i)) : ℝ) : ℂ) * ((Real.sqrt (μ (κ i)) : ℝ) : ℂ) =
      (μ (κ i) : ℂ) := fun i => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμnn _)]
  have hσc : ∀ i, ((Real.sqrt (μ (κ i)) : ℝ) : ℂ) ≠ 0 := fun i => by
    exact_mod_cast (Real.sqrt_pos.2 (hμpos i)).ne'
  refine ⟨K.card, fun i => Real.sqrt (μ (κ i)),
    fun i s => ((Real.sqrt (μ (κ i)) : ℝ) : ℂ)⁻¹ * w (κ i) s, fun i t => col (κ i) t,
    fun i => Real.sqrt_pos.2 (hμpos i), ?_, ?_, ?_⟩
  · intro i j
    have e : ∑ s, ((Real.sqrt (μ (κ i)) : ℝ) : ℂ)⁻¹ * w (κ i) s *
        star (((Real.sqrt (μ (κ j)) : ℝ) : ℂ)⁻¹ * w (κ j) s) =
        ((Real.sqrt (μ (κ i)) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (μ (κ j)) : ℝ) : ℂ)⁻¹ *
          ∑ s, star (w (κ j) s) * w (κ i) s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal]
      ring
    rw [e, hwinner]
    by_cases hij : i = j
    · subst hij
      have : (μ (κ i) : ℂ) ≠ 0 := by exact_mod_cast hκK i
      simp only [ite_true, mul_one]
      rw [← mul_inv, hsq, inv_mul_cancel₀ this]
    · have : ¬ κ j = κ i := fun h => hij (hκinj h).symm
      simp [hij, this]
  · intro i j
    rw [hcolorth]
    simp [hκinj.eq_iff]
  · intro s t
    have hVV'' : ∀ u t, ∑ k, V u k * star (V t k) = if u = t then 1 else 0 := by
      intro u t
      have := congrFun (congrFun hVV' u) t
      simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using this
    have hsum : M s t = ∑ k, w k s * star (col k t) := by
      have : ∑ k, w k s * star (col k t) = ∑ u, A s u * ∑ k, V u k * star (V t k) := by
        simp only [w, Matrix.mulVec, dotProduct, col, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [this]
      simp only [hVV'', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true]
      rfl
    have h1 : ∑ k, w k s * star (col k t) = ∑ k ∈ K, w k s * star (col k t) :=
      (Finset.sum_subset (subset_univ K) (fun k _ hk => by
        have : μ k = 0 := by simpa [K] using hk
        simp [hw0 k this])).symm
    rw [hsum, h1, ← Finset.sum_coe_sort K, ← Equiv.sum_comp K.equivFin.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hσc i
    simp only [κ] at this ⊢
    field_simp


theorem svd_exists (M : S → T → ℂ) :
    ∃ (r : ℕ) (lam : Fin r → ℝ) (g : Fin r → S → ℂ) (h : Fin r → T → ℂ),
      IsSVD M r lam g h := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, ⟨by intro i; exact i.elim0,
      by intro a; exact a.elim0, by intro i; exact i.elim0, by intro i; exact i.elim0,
      fun s => (hS.false s).elim⟩⟩
  rcases isEmpty_or_nonempty T with hT | hT
  · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, ⟨by intro i; exact i.elim0,
      by intro a; exact a.elim0, by intro i; exact i.elim0, by intro i; exact i.elim0,
      fun s t => (hT.false t).elim⟩⟩
  obtain ⟨r, σ, u, v, h1, h2, h3, h4⟩ := svd_std M
  obtain ⟨lam', g', h', hs⟩ := (preSVD_of_std σ u v h1 h2 h3 h4).sort
  exact ⟨r, lam', g', h', hs⟩


private lemma matL2sq_sum_coeff {r : ℕ} (c : Fin r → ℝ) {g : Fin r → S → ℂ} {h : Fin r → T → ℂ}
    (hg : ∀ i j, uinner (g i) (g j) = if i = j then 1 else 0)
    (hh : ∀ i j, uinner (h i) (h j) = if i = j then 1 else 0) :
    matL2sq (fun s t => ∑ i, (c i : ℂ) * g i s * h i t) = ∑ i, c i ^ 2 := by
  apply Complex.ofReal_injective
  have e : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have key : ∀ s t, ((‖∑ i, (c i : ℂ) * g i s * h i t‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, ((c i : ℂ) * c j) * ((g i s * star (g j s)) * (h i t * star (h j t))) := by
    intro s t
    rw [e, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  have hexp : ((matL2sq (fun s t => ∑ i, (c i : ℂ) * g i s * h i t) : ℝ) : ℂ) =
      𝔼 s, 𝔼 t, ((‖∑ i, (c i : ℂ) * g i s * h i t‖ ^ 2 : ℝ) : ℂ) := by
    unfold matL2sq
    simp only [Complex.ofReal_expect]
  have inner : ∀ i j, 𝔼 s, 𝔼 t, ((c i : ℂ) * c j) * ((g i s * star (g j s)) *
      (h i t * star (h j t))) = ((c i : ℂ) * c j) * (uinner (g i) (g j) * uinner (h i) (h j)) := by
    intro i j
    unfold uinner
    rw [Finset.expect_mul_expect]
    simp_rw [← Finset.mul_expect]
  rw [hexp]
  simp_rw [key]
  simp_rw [Finset.expect_sum_comm]
  simp_rw [inner]
  simp only [hg, hh]
  simp [sq]

theorem IsSVD.sum_sq_lam {M : S → T → ℂ} {r : ℕ} {lam : Fin r → ℝ} {g : Fin r → S → ℂ}
    {h : Fin r → T → ℂ} (hM : IsSVD M r lam g h) : ∑ i, lam i ^ 2 = matL2sq M := by
  rw [← matL2sq_sum_coeff lam hM.orth_g hM.orth_h]
  congr 1
  funext s t
  exact (hM.decomp s t).symm

theorem IsSVD.matL2sq_sub_rank_one {M : S → T → ℂ} {r : ℕ} {lam : Fin r → ℝ}
    {g : Fin r → S → ℂ} {h : Fin r → T → ℂ} (hM : IsSVD M r lam g h) (i : Fin r) :
    matL2sq (fun s t => M s t - (lam i : ℂ) * g i s * h i t) = matL2sq M - lam i ^ 2 := by
  let c : Fin r → ℝ := fun j => if j = i then 0 else lam j
  have hfun : (fun s t => M s t - (lam i : ℂ) * g i s * h i t) =
      fun s t => ∑ j, (c j : ℂ) * g j s * h j t := by
    funext s t
    have : ∑ j, (lam j : ℂ) * g j s * h j t =
        ∑ j, ((c j : ℂ) * g j s * h j t + if j = i then (lam i : ℂ) * g i s * h i t else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp [c]
      · simp [c, hj]
    rw [hM.decomp s t, this, Finset.sum_add_distrib]
    simp
  rw [hfun, matL2sq_sum_coeff c hM.orth_g hM.orth_h, ← hM.sum_sq_lam]
  have : ∑ j, lam j ^ 2 = ∑ j, (c j ^ 2 + if j = i then lam i ^ 2 else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp [c]
    · simp [c, hj]
  rw [this, Finset.sum_add_distrib]
  simp

theorem IsSVD.singular_pair {M : S → T → ℂ} {r : ℕ} {lam : Fin r → ℝ} {g : Fin r → S → ℂ}
    {h : Fin r → T → ℂ} (hM : IsSVD M r lam g h) (i : Fin r) :
    (∀ s, 𝔼 t, M s t * star (h i t) = (lam i : ℂ) * g i s) ∧
      (∀ t, 𝔼 s, M s t * star (g i s) = (lam i : ℂ) * h i t) := by
  constructor
  · intro s
    have : ∀ t, M s t * star (h i t) =
        ∑ j, ((lam j : ℂ) * g j s) * (h j t * star (h i t)) := fun t => by
      rw [hM.decomp s t, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [this]
    rw [Finset.expect_sum_comm]
    have h2 : ∀ j, 𝔼 t, ((lam j : ℂ) * g j s) * (h j t * star (h i t)) =
        ((lam j : ℂ) * g j s) * uinner (h j) (h i) := fun j => by
      rw [uinner, Finset.mul_expect]
    simp_rw [h2, hM.orth_h]
    simp
  · intro t
    have : ∀ s, M s t * star (g i s) =
        ∑ j, ((lam j : ℂ) * h j t) * (g j s * star (g i s)) := fun s => by
      rw [hM.decomp s t, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [this]
    rw [Finset.expect_sum_comm]
    have h2 : ∀ j, 𝔼 s, ((lam j : ℂ) * h j t) * (g j s * star (g i s)) =
        ((lam j : ℂ) * h j t) * uinner (g j) (g i) := fun j => by
      rw [uinner, Finset.mul_expect]
    simp_rw [h2, hM.orth_g]
    simp

private lemma bound_aux {M : S → T → ℂ} {B lam : ℝ} (hB : ∀ s t, ‖M s t‖ ≤ B) (hlam : 0 < lam)
    (g : S → ℂ) (h : T → ℂ) (hh : uinner h h = 1)
    (hgh : ∀ s, 𝔼 t, M s t * star (h t) = (lam : ℂ) * g s) : ∀ s, ‖g s‖ ≤ B / lam := by
  intro s
  have hT : Nonempty T := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp [uinner] at hh
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB s hT.some)
  rw [le_div_iff₀ hlam]
  have h1 : ‖(lam : ℂ) * g s‖ = lam * ‖g s‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  have hn : 𝔼 t, ‖h t‖ ^ 2 = 1 := by
    have : ((𝔼 t, ‖h t‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← hh]
      simp only [Complex.ofReal_expect, uinner]
      refine Finset.expect_congr rfl fun t _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact_mod_cast this
  have h4 : 𝔼 t, ‖h t‖ ≤ 1 := by
    calc 𝔼 t, ‖h t‖ ≤ 𝔼 t, (1 / 2 * ‖h t‖ ^ 2 + 1 / 2) :=
          Finset.expect_le_expect fun t _ => by nlinarith [sq_nonneg (‖h t‖ - 1)]
      _ = 1 / 2 * 𝔼 t, ‖h t‖ ^ 2 + 1 / 2 := by
          rw [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const]
      _ = 1 := by rw [hn]; norm_num
  have h3 : 𝔼 t, ‖M s t * star (h t)‖ ≤ 𝔼 t, B * ‖h t‖ :=
    Finset.expect_le_expect fun t _ => by
      rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right (hB s t) (norm_nonneg _)
  have h2 : ‖𝔼 t, M s t * star (h t)‖ ≤ 𝔼 t, ‖M s t * star (h t)‖ :=
    RCLike.norm_expect_le (K := ℂ)
  rw [hgh s, h1] at h2
  rw [← Finset.mul_expect] at h3
  nlinarith [mul_le_mul_of_nonneg_left h4 hB0]


theorem svd_vectors_bounded {M : S → T → ℂ} {B lam : ℝ} (hB : ∀ s t, ‖M s t‖ ≤ B)
    (hlam : 0 < lam) (g : S → ℂ) (h : T → ℂ) (hg : uinner g g = 1) (hh : uinner h h = 1)
    (hgh : ∀ s, 𝔼 t, M s t * star (h t) = (lam : ℂ) * g s)
    (hhg : ∀ t, 𝔼 s, M s t * star (g s) = (lam : ℂ) * h t) :
    (∀ s, ‖g s‖ ≤ B / lam) ∧ (∀ t, ‖h t‖ ≤ B / lam) :=
  ⟨bound_aux hB hlam g h hh hgh, bound_aux (M := fun t s => M s t) (fun t s => hB s t) hlam h g hg hhg⟩

end SVD

section JSVD

variable {α : Type} [Fintype α] [DecidableEq α] {ι : Type} [Fintype ι] [DecidableEq ι]


def jMatrix (J : Finset ι) (f : (ι → α) → ℂ) : (↥J → α) → (↥Jᶜ → α) → ℂ :=
  fun x y => f (glueFree J x y)


def IsJSVD (J : Finset ι) (f : (ι → α) → ℂ) (r : ℕ) (lam : Fin r → ℝ)
    (g : Fin r → (↥J → α) → ℂ) (h : Fin r → (↥Jᶜ → α) → ℂ) : Prop :=
  IsSVD (jMatrix J f) r lam g h

theorem jsvd_exists (J : Finset ι) (f : (ι → α) → ℂ) :
    ∃ (r : ℕ) (lam : Fin r → ℝ) (g : Fin r → (↥J → α) → ℂ) (h : Fin r → (↥Jᶜ → α) → ℂ),
      IsJSVD J f r lam g h :=
  svd_exists (jMatrix J f)

theorem matL2sq_jMatrix (J : Finset ι) (f : (ι → α) → ℂ) : matL2sq (jMatrix J f) = l2sq f := by
  let e : (↥J → α) × (↥Jᶜ → α) ≃ (ι → α) :=
    { toFun := fun p => glueFree J p.1 p.2
      invFun := fun x => (fun i => x i, fun i => x i)
      left_inv := by
        rintro ⟨y, z⟩
        refine Prod.ext ?_ ?_
        · funext i; simp [glueFree, i.2]
        · funext i
          have : (i : ι) ∉ J := Finset.mem_compl.1 i.2
          simp [glueFree, this]
      right_inv := by
        intro x; funext i; by_cases h : i ∈ J <;> simp [glueFree, h] }
  unfold matL2sq l2sq
  have h1 : ∀ x y, ‖jMatrix J f x y‖ ^ 2 = (fun p : (↥J → α) × (↥Jᶜ → α) => ‖f (e p)‖ ^ 2) (x, y) :=
    fun x y => rfl
  simp_rw [h1]
  rw [← Finset.expect_product' Finset.univ Finset.univ (fun x y => ‖f (e (x, y))‖ ^ 2)]
  rw [Finset.univ_product_univ]
  exact Fintype.expect_equiv e _ _ fun p => rfl

end JSVD

end TrackB

end RestrictedPolynomials

end

end


section

/- RestrictedPolynomials.TrackB.SwapRestrict -/
section

open Finset

open scoped BigOperators NNRat

noncomputable section

namespace RestrictedPolynomials

namespace TrackB

section SwapRestrict

variable {α : Type} [Fintype α] [DecidableEq α] {ι : Type} [Fintype ι] [DecidableEq ι]


def prodSplit (S : Finset ι) (g : (↥S → α) → ℂ) (h : (↥Sᶜ → α) → ℂ) : (ι → α) → ℂ :=
  fun x => g (fun i => x i) * h (fun i => x i)

private def splitEquiv {β : Type} (S : Finset ι) : (ι → β) ≃ (↥S → β) × (↥Sᶜ → β) where
  toFun x := (fun i => x i, fun i => x i)
  invFun p := glueFree S p.1 p.2
  left_inv x := by
    funext i; by_cases h : i ∈ S <;> simp [glueFree, h]
  right_inv := by
    rintro ⟨y, z⟩
    refine Prod.ext ?_ ?_
    · funext i; simp [glueFree, i.2]
    · funext i
      have : (i : ι) ∉ S := mem_compl.1 i.2
      simp [glueFree, this]

private lemma expect_split {β : Type} [Fintype β] {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (S : Finset ι) (h : (ι → β) → M) :
    𝔼 x : ι → β, h x = 𝔼 u : ↥S → β, 𝔼 v : ↥Sᶜ → β, h (glueFree S u v) := by
  rw [← Finset.expect_product' (f := fun u v => h (glueFree S u v)), Finset.univ_product_univ]
  exact Fintype.expect_equiv (splitEquiv S) _ _
    (fun x => congrArg h ((splitEquiv S).symm_apply_apply x).symm)

private lemma glue_restrS {β : Type} (S : Finset ι) (u : ↥S → β) (v : ↥Sᶜ → β) :
    (fun i : ↥S => glueFree S u v i) = u := by
  funext i; simp [glueFree, i.2]

private lemma glue_restrT {β : Type} (S : Finset ι) (u : ↥S → β) (v : ↥Sᶜ → β) :
    (fun i : ↥Sᶜ => glueFree S u v i) = v := by
  funext i
  have : (i : ι) ∉ S := mem_compl.1 i.2
  simp [glueFree, this]

omit [Fintype α] [DecidableEq α] in

private lemma glue_swapL (S : Finset ι) (c : ↥S → Bool) (d : ↥Sᶜ → Bool) (p q : ↥S → α)
    (u v : ↥Sᶜ → α) :
    swapL (glueFree S c d) (glueFree S p u) (glueFree S q v) =
      glueFree S (swapL c p q) (swapL d u v) := by
  funext i
  by_cases h : i ∈ S <;> simp [swapL, glueFree, h]

omit [Fintype α] [DecidableEq α] in

private lemma glue_swapR (S : Finset ι) (c : ↥S → Bool) (d : ↥Sᶜ → Bool) (p q : ↥S → α)
    (u v : ↥Sᶜ → α) :
    swapR (glueFree S c d) (glueFree S p u) (glueFree S q v) =
      glueFree S (swapR c p q) (swapR d u v) := by
  funext i
  by_cases h : i ∈ S <;> simp [swapR, glueFree, h]

omit [DecidableEq α] in


private lemma expect3_split (S : Finset ι)
    (Φ : (ι → α) → (ι → α) → (ι → Bool) → ℂ) :
    𝔼 x : ι → α, 𝔼 y : ι → α, 𝔼 b : ι → Bool, Φ x y b =
      𝔼 p : ↥S → α, 𝔼 u : ↥Sᶜ → α, 𝔼 q : ↥S → α, 𝔼 v : ↥Sᶜ → α,
        𝔼 c : ↥S → Bool, 𝔼 d : ↥Sᶜ → Bool,
          Φ (glueFree S p u) (glueFree S q v) (glueFree S c d) := by
  rw [expect_split S]
  refine Finset.expect_congr rfl (fun p _ => Finset.expect_congr rfl (fun u _ => ?_))
  rw [expect_split S]
  refine Finset.expect_congr rfl (fun q _ => Finset.expect_congr rfl (fun v _ => ?_))
  rw [expect_split S]

private lemma expect3_mul {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Type} [Fintype X₁] [Fintype X₂] [Fintype Y₁]
    [Fintype Y₂] [Fintype Z₁] [Fintype Z₂]
    (A : X₁ → Y₁ → Z₁ → ℂ) (B : X₂ → Y₂ → Z₂ → ℂ) :
    (𝔼 x₁, 𝔼 y₁, 𝔼 z₁, A x₁ y₁ z₁) * (𝔼 x₂, 𝔼 y₂, 𝔼 z₂, B x₂ y₂ z₂) =
      𝔼 x₁, 𝔼 x₂, 𝔼 y₁, 𝔼 y₂, 𝔼 z₁, 𝔼 z₂, A x₁ y₁ z₁ * B x₂ y₂ z₂ := by
  rw [Finset.expect_mul_expect]
  refine Finset.expect_congr rfl (fun x₁ _ => Finset.expect_congr rfl (fun x₂ _ => ?_))
  rw [Finset.expect_mul_expect]
  refine Finset.expect_congr rfl (fun y₁ _ => Finset.expect_congr rfl (fun y₂ _ => ?_))
  rw [Finset.expect_mul_expect]

omit [DecidableEq α] in


theorem val_prodSplit (S : Finset ι) (g₁ g₂ g₃ g₄ : (↥S → α) → ℂ)
    (h₁ h₂ h₃ h₄ : (↥Sᶜ → α) → ℂ) :
    val (prodSplit S g₁ h₁) (prodSplit S g₂ h₂) (prodSplit S g₃ h₃) (prodSplit S g₄ h₄) =
      val g₁ g₂ g₃ g₄ * val h₁ h₂ h₃ h₄ := by
  rw [val, val, val, expect3_mul]
  rw [expect3_split S (fun x y b => prodSplit S g₁ h₁ x * prodSplit S g₂ h₂ y *
    star (prodSplit S g₃ h₃ (swapL b x y)) * star (prodSplit S g₄ h₄ (swapR b x y)))]
  refine Finset.expect_congr rfl (fun p _ => Finset.expect_congr rfl (fun u _ =>
    Finset.expect_congr rfl (fun q _ => Finset.expect_congr rfl (fun v _ =>
      Finset.expect_congr rfl (fun c _ => Finset.expect_congr rfl (fun d _ => ?_))))))
  simp only [prodSplit, glue_swapL, glue_swapR, glue_restrS, glue_restrT, star_mul']
  ring

omit [DecidableEq α] in


theorem val_prodSplit_self (S : Finset ι) (g : (↥S → α) → ℂ) (h : (↥Sᶜ → α) → ℂ) :
    val (prodSplit S g h) (prodSplit S g h) (prodSplit S g h) (prodSplit S g h) =
      val g g g g * val h h h h :=
  val_prodSplit S g g g g h h h h

omit [DecidableEq α] in

private lemma val_swap_xy (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    val f₁ f₂ f₃ f₄ = val f₂ f₁ f₄ f₃ := by
  simp only [val]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl (fun x _ => Finset.expect_congr rfl (fun y _ =>
    Finset.expect_congr rfl (fun b _ => ?_)))
  show f₁ y * f₂ x * star (f₃ (swapR b x y)) * star (f₄ (swapL b x y)) =
    f₂ x * f₁ y * star (f₄ (swapL b x y)) * star (f₃ (swapR b x y))
  ring

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in

private lemma swapL_not (b : ι → Bool) (x y : ι → α) :
    swapL (fun i => !b i) x y = swapR b x y := by
  funext i; cases h : b i <;> simp [swapL, swapR, h]

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in

private lemma swapR_not (b : ι → Bool) (x y : ι → α) :
    swapR (fun i => !b i) x y = swapL b x y := by
  funext i; cases h : b i <;> simp [swapL, swapR, h]

omit [DecidableEq α] in

private lemma val_swap_34 (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    val f₁ f₂ f₃ f₄ = val f₁ f₂ f₄ f₃ := by
  simp only [val]
  refine Finset.expect_congr rfl (fun x _ => Finset.expect_congr rfl (fun y _ => ?_))
  let e : (ι → Bool) ≃ (ι → Bool) :=
    Equiv.piCongrRight fun _ => (⟨not, not, Bool.not_not, Bool.not_not⟩ : Bool ≃ Bool)
  refine Fintype.expect_equiv e _ _ (fun b => ?_)
  show _ = f₁ x * f₂ y * star (f₄ (swapL (fun i => !b i) x y)) *
    star (f₃ (swapR (fun i => !b i) x y))
  rw [swapL_not, swapR_not]
  ring

omit [DecidableEq α] in

private lemma val_smul_slots (a b c d : ℂ) (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    val (a • f₁) (b • f₂) (c • f₃) (d • f₄) = a * b * star c * star d * val f₁ f₂ f₃ f₄ := by
  rw [val, val, Finset.mul_expect]
  refine Finset.expect_congr rfl (fun x _ => ?_)
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl (fun y _ => ?_)
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl (fun z _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  ring

private lemma norm_add_sq_aux (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * star b).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

omit [DecidableEq α] in

private lemma l2sq_add_smul (h₁ h₂ : (ι → α) → ℂ)
    (horth : 𝔼 x : ι → α, h₁ x * star (h₂ x) = 0) (c : ℂ) :
    l2sq (h₁ + c • h₂) = l2sq h₁ + ‖c‖ ^ 2 * l2sq h₂ := by
  have hx : ∀ x, ‖(h₁ + c • h₂) x‖ ^ 2 =
      ‖h₁ x‖ ^ 2 + ‖c‖ ^ 2 * ‖h₂ x‖ ^ 2 + 2 * ((star c * (h₁ x * star (h₂ x))).re) := by
    intro x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [norm_add_sq_aux, norm_mul, mul_pow]
    congr 2
    simp only [star_mul']
    ring_nf
  have hz : (𝔼 x : ι → α, 2 * ((star c * (h₁ x * star (h₂ x))).re)) = 0 := by
    rw [← Finset.mul_expect, ← Complex.re_expect, ← Finset.mul_expect, horth]
    simp
  rw [l2sq, l2sq, l2sq]
  simp only [hx]
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib, hz, ← Finset.mul_expect]
  ring

private lemma val_expand (h₁ h₂ : (ι → α) → ℂ) (c : ℂ) :
    val (h₁ + c • h₂) (h₁ + c • h₂) (h₁ + c • h₂) (h₁ + c • h₂) =
      val h₁ h₁ h₁ h₁ + star c * val h₁ h₁ h₁ h₂ +
        (star c * val h₁ h₁ h₂ h₁ + star c * star c * val h₁ h₁ h₂ h₂) +
          (c * val h₁ h₂ h₁ h₁ + c * star c * val h₁ h₂ h₁ h₂ +
            (c * star c * val h₁ h₂ h₂ h₁ + c * star c * star c * val h₁ h₂ h₂ h₂)) +
        (c * val h₂ h₁ h₁ h₁ + c * star c * val h₂ h₁ h₁ h₂ +
            (c * star c * val h₂ h₁ h₂ h₁ + c * star c * star c * val h₂ h₁ h₂ h₂) +
          (c * c * val h₂ h₂ h₁ h₁ + c * c * star c * val h₂ h₂ h₁ h₂ +
            (c * c * star c * val h₂ h₂ h₂ h₁ + c * c * star c * star c * val h₂ h₂ h₂ h₂))) := by
  have e := val_sum_four ![(1 : ℂ) • h₁, c • h₂]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    val_smul_slots] at e
  simp only [one_smul] at e
  simp only [one_mul, mul_one, star_one] at e
  exact e

private lemma val_re_le_four (h₁ h₂ : (ι → α) → ℂ)
    (horth : 𝔼 x : ι → α, h₁ x * star (h₂ x) = 0) (hn₁ : l2sq h₁ = 1) (hn₂ : l2sq h₂ = 1)
    (c : ℂ) (hc : ‖c‖ = 1) :
    (val (h₁ + c • h₂) (h₁ + c • h₂) (h₁ + c • h₂) (h₁ + c • h₂)).re ≤ 4 := by
  have hl : l2sq (h₁ + c • h₂) = 2 := by
    rw [l2sq_add_smul h₁ h₂ horth, hn₁, hn₂, hc]; norm_num
  refine (Complex.re_le_norm _).trans ((norm_val_le _ _ _ _).trans ?_)
  rw [hl]
  have : Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 = 4 := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc _ = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = 4 := by rw [h2]; norm_num
  rw [this]


theorem val_orthonormal_le (h₁ h₂ : (ι → α) → ℂ)
    (horth : 𝔼 x : ι → α, h₁ x * star (h₂ x) = 0) (hn₁ : l2sq h₁ = 1) (hn₂ : l2sq h₂ = 1) :
    (val h₁ h₂ h₁ h₂).re ≤ 2 / 3 := by
  have s1 : val h₁ h₂ h₂ h₁ = val h₁ h₂ h₁ h₂ := (val_swap_34 h₁ h₂ h₁ h₂).symm
  have s2 : val h₂ h₁ h₁ h₂ = val h₁ h₂ h₁ h₂ := by
    rw [← s1]; exact (val_swap_xy h₁ h₂ h₂ h₁).symm
  have s3 : val h₂ h₁ h₂ h₁ = val h₁ h₂ h₁ h₂ := (val_swap_xy h₁ h₂ h₁ h₂).symm
  have b1 := val_re_le_four h₁ h₂ horth hn₁ hn₂ 1 (by simp)
  have b2 := val_re_le_four h₁ h₂ horth hn₁ hn₂ Complex.I (by simp)
  have b3 := val_re_le_four h₁ h₂ horth hn₁ hn₂ (-1) (by simp)
  have b4 := val_re_le_four h₁ h₂ horth hn₁ hn₂ (-Complex.I) (by simp)
  have hsum : val (h₁ + (1 : ℂ) • h₂) (h₁ + (1 : ℂ) • h₂) (h₁ + (1 : ℂ) • h₂) (h₁ + (1 : ℂ) • h₂) +
      val (h₁ + Complex.I • h₂) (h₁ + Complex.I • h₂) (h₁ + Complex.I • h₂) (h₁ + Complex.I • h₂) +
      val (h₁ + (-1 : ℂ) • h₂) (h₁ + (-1 : ℂ) • h₂) (h₁ + (-1 : ℂ) • h₂) (h₁ + (-1 : ℂ) • h₂) +
      val (h₁ + (-Complex.I) • h₂) (h₁ + (-Complex.I) • h₂) (h₁ + (-Complex.I) • h₂)
        (h₁ + (-Complex.I) • h₂) =
      4 * (val h₁ h₁ h₁ h₁ + val h₂ h₂ h₂ h₂ + 4 * val h₁ h₂ h₁ h₂) := by
    rw [val_expand, val_expand, val_expand, val_expand, s1, s2, s3]
    simp only [star_one, star_neg, Complex.star_def, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq, Complex.I_pow_four]
    ring_nf
  have e4 : ∀ z : ℂ, (4 * z).re = 4 * z.re := fun z => by simp [Complex.mul_re]
  have hre := congrArg Complex.re hsum
  simp only [Complex.add_re, e4] at hre
  have hx := val_re_nonneg_pair h₁ h₂
  have hy1 := val_re_nonneg_pair h₁ h₁
  have hy2 := val_re_nonneg_pair h₂ h₂
  have hcs := val_pair_sq_le h₁ h₂
  nlinarith [sq_nonneg ((val h₁ h₁ h₁ h₁).re - (val h₂ h₂ h₂ h₂).re)]

omit [DecidableEq α] in

private lemma expect_l2sq_restrict (I : Finset ι) (f : (ι → α) → ℂ) :
    𝔼 z : ↥I → α, l2sq (restrictFix I z f) = l2sq f := by
  rw [l2sq, expect_split I]
  rfl

private lemma expect6_reorder {P U Q V C D : Type} [Fintype P] [Fintype U] [Fintype Q]
    [Fintype V] [Fintype C] [Fintype D] (G : P → U → Q → V → C → D → ℂ) :
    𝔼 p, 𝔼 u, 𝔼 q, 𝔼 v, 𝔼 c, 𝔼 d, G p u q v c d =
      𝔼 c, 𝔼 p, 𝔼 q, 𝔼 u, 𝔼 v, 𝔼 d, G p u q v c d := by
  calc 𝔼 p, 𝔼 u, 𝔼 q, 𝔼 v, 𝔼 c, 𝔼 d, G p u q v c d
      = 𝔼 p, 𝔼 u, 𝔼 q, 𝔼 c, 𝔼 v, 𝔼 d, G p u q v c d :=
        Finset.expect_congr rfl (fun p _ => Finset.expect_congr rfl (fun u _ =>
          Finset.expect_congr rfl (fun q _ => Finset.expect_comm _ _ _)))
    _ = 𝔼 p, 𝔼 u, 𝔼 c, 𝔼 q, 𝔼 v, 𝔼 d, G p u q v c d :=
        Finset.expect_congr rfl (fun p _ => Finset.expect_congr rfl (fun u _ =>
          Finset.expect_comm _ _ _))
    _ = 𝔼 p, 𝔼 c, 𝔼 u, 𝔼 q, 𝔼 v, 𝔼 d, G p u q v c d :=
        Finset.expect_congr rfl (fun p _ => Finset.expect_comm _ _ _)
    _ = 𝔼 c, 𝔼 p, 𝔼 u, 𝔼 q, 𝔼 v, 𝔼 d, G p u q v c d := Finset.expect_comm _ _ _
    _ = 𝔼 c, 𝔼 p, 𝔼 q, 𝔼 u, 𝔼 v, 𝔼 d, G p u q v c d :=
        Finset.expect_congr rfl (fun c _ => Finset.expect_congr rfl (fun p _ =>
          Finset.expect_comm _ _ _))

omit [DecidableEq α] in


private lemma val_eq_expect_restrict (I : Finset ι) (f : (ι → α) → ℂ) :
    val f f f f = 𝔼 c : ↥I → Bool, 𝔼 p : ↥I → α, 𝔼 q : ↥I → α,
      val (restrictFix I p f) (restrictFix I q f) (restrictFix I (swapL c p q) f)
        (restrictFix I (swapR c p q) f) := by
  rw [val]
  rw [expect3_split I (fun x y b => f x * f y * star (f (swapL b x y)) * star (f (swapR b x y)))]
  rw [expect6_reorder]
  refine Finset.expect_congr rfl (fun c _ => Finset.expect_congr rfl (fun p _ =>
    Finset.expect_congr rfl (fun q _ => ?_)))
  rw [val]
  refine Finset.expect_congr rfl (fun u _ => Finset.expect_congr rfl (fun v _ =>
    Finset.expect_congr rfl (fun d _ => ?_)))
  rw [glue_swapL, glue_swapR]
  rfl

private lemma cs_expect2 {κ₁ κ₂ : Type} [Fintype κ₁] [Fintype κ₂] (u w : κ₁ → κ₂ → ℝ) :
    (𝔼 p, 𝔼 q, u p q * w p q) ^ 2 ≤ (𝔼 p, 𝔼 q, u p q ^ 2) * 𝔼 p, 𝔼 q, w p q ^ 2 := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq (Finset.univ ×ˢ (Finset.univ : Finset κ₂))
    (fun r => u r.1 r.2) (fun r => w r.1 r.2)
  rw [← Finset.expect_product' (f := fun p q => u p q * w p q),
    ← Finset.expect_product' (f := fun p q => u p q ^ 2),
    ← Finset.expect_product' (f := fun p q => w p q ^ 2)]
  exact h

private lemma swapNorm_sq_eq (f : (ι → α) → ℂ) :
    swapNorm f ^ 2 = ((val f f f f).re) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, ← swapNorm_pow_four f, show swapNorm f ^ 4 = (swapNorm f ^ 2) ^ 2 by ring,
    Real.sqrt_sq (sq_nonneg _)]


theorem val_rpow_half_le_expect_restrict (I : Finset ι) (f : (ι → α) → ℂ) :
    ((val f f f f).re) ^ (1 / 2 : ℝ) ≤
      𝔼 z : ↥I → α, ((val (restrictFix I z f) (restrictFix I z f) (restrictFix I z f)
        (restrictFix I z f)).re) ^ (1 / 2 : ℝ) := by
  set N : (↥I → α) → ℝ := fun z => swapNorm (restrictFix I z f) with hN
  have hN0 : ∀ z, 0 ≤ N z := fun z => swapNorm_nonneg _
  set A : ℝ := 𝔼 z, N z ^ 2 with hA
  have hA0 : 0 ≤ A := Finset.expect_nonneg (fun z _ => sq_nonneg _)
  have hc : ∀ c : ↥I → Bool, (𝔼 p : ↥I → α, 𝔼 q : ↥I → α,
      (val (restrictFix I p f) (restrictFix I q f) (restrictFix I (swapL c p q) f)
        (restrictFix I (swapR c p q) f)).re) ≤ A ^ 2 := by
    intro c
    set u : (↥I → α) → (↥I → α) → ℝ := fun p q => N p * N q with hu
    set w : (↥I → α) → (↥I → α) → ℝ := fun p q => N (swapL c p q) * N (swapR c p q) with hw
    have h1 : (𝔼 p : ↥I → α, 𝔼 q : ↥I → α,
        (val (restrictFix I p f) (restrictFix I q f) (restrictFix I (swapL c p q) f)
          (restrictFix I (swapR c p q) f)).re) ≤ 𝔼 p : ↥I → α, 𝔼 q : ↥I → α, u p q * w p q := by
      refine Finset.expect_le_expect (fun p _ => Finset.expect_le_expect (fun q _ => ?_))
      refine (Complex.re_le_norm _).trans ((norm_val_le_swapNorm _ _ _ _).trans_eq ?_)
      simp only [hu, hw, hN]
      ring
    have h0 : 0 ≤ 𝔼 p : ↥I → α, 𝔼 q : ↥I → α, u p q * w p q :=
      Finset.expect_nonneg (fun p _ => Finset.expect_nonneg (fun q _ =>
        mul_nonneg (mul_nonneg (hN0 _) (hN0 _)) (mul_nonneg (hN0 _) (hN0 _))))
    have h2 := cs_expect2 u w
    have e1 : (𝔼 p : ↥I → α, 𝔼 q : ↥I → α, u p q ^ 2) = A * A := by
      rw [hA, Finset.expect_mul_expect]
      refine Finset.expect_congr rfl (fun p _ => Finset.expect_congr rfl (fun q _ => ?_))
      simp only [hu]; ring
    have e2 : (𝔼 p : ↥I → α, 𝔼 q : ↥I → α, w p q ^ 2) = A * A := by
      have := expect_expect_swap c (fun p q : ↥I → α => N p ^ 2 * N q ^ 2)
      rw [hA, Finset.expect_mul_expect, ← this]
      refine Finset.expect_congr rfl (fun p _ => Finset.expect_congr rfl (fun q _ => ?_))
      simp only [hw]; ring
    rw [e1, e2] at h2
    refine h1.trans ((sq_le_sq₀ h0 (sq_nonneg A)).1 ?_)
    calc _ ≤ _ := h2
      _ = _ := by ring
  have key : (val f f f f).re ≤ A ^ 2 := by
    rw [val_eq_expect_restrict I f]
    simp only [Complex.re_expect]
    calc _ ≤ 𝔼 _c : ↥I → Bool, A ^ 2 := Finset.expect_le_expect (fun c _ => hc c)
      _ = A ^ 2 := Fintype.expect_const _
  calc ((val f f f f).re) ^ (1 / 2 : ℝ) ≤ (A ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (val_re_nonneg_pair f f) key (by norm_num)
    _ = A := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hA0]
    _ = _ := Finset.expect_congr rfl (fun z _ => swapNorm_sq_eq _)

private lemma val_rpow_half_le_l2sq (f : (ι → α) → ℂ) :
    ((val f f f f).re) ^ (1 / 2 : ℝ) ≤ l2sq f := by
  rw [← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_iff.2 ⟨l2sq_nonneg f, ?_⟩
  refine (Complex.re_le_norm _).trans ((norm_val_le f f f f).trans_eq ?_)
  have h2 : Real.sqrt (l2sq f) * Real.sqrt (l2sq f) = l2sq f :=
    Real.mul_self_sqrt (l2sq_nonneg f)
  calc _ = (Real.sqrt (l2sq f) * Real.sqrt (l2sq f)) * (Real.sqrt (l2sq f) * Real.sqrt (l2sq f)) := by
        ring
    _ = _ := by rw [h2]; ring

private lemma l2sq_le_of_bound {κ : Type} [Fintype κ] [DecidableEq κ] {β : Type} [Fintype β]
    [DecidableEq β] (f : (κ → β) → ℂ) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) : l2sq f ≤ B ^ 2 := by
  rw [l2sq]
  rcases isEmpty_or_nonempty (κ → β) with hn | hn
  · simp only [Finset.univ_eq_empty, Finset.expect_empty]
    positivity
  · calc 𝔼 x : κ → β, ‖f x‖ ^ 2 ≤ 𝔼 _x : κ → β, B ^ 2 :=
          Finset.expect_le_expect (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hB x) 2)
      _ = B ^ 2 := Fintype.expect_const _

private lemma X_le_aux {C δ v Lz Gz Φ r : ℝ} (hC : 0 ≤ C) (hv : v ≤ Lz) (hG : 0 ≤ Gz)
    (hL : 0 ≤ Lz) (hΦ : -r ≤ Φ) :
    C * v - Gz - (Φ - 2 * δ) * Lz ≤ (C + 2 * δ + r) * Lz := by
  nlinarith [mul_le_mul_of_nonneg_left hv hC, mul_le_mul_of_nonneg_right hΦ hL]

open scoped Classical in

private lemma averaging_core {κ : Type} [Fintype κ] (X : κ → ℝ) (a M : ℝ) (ha : 0 < a)
    (hX : ∀ z, X z ≤ M) (hE : 2 * a ≤ 𝔼 z, X z) :
    a / M ≤ 𝔼 z, if a ≤ X z then (1 : ℝ) else 0 := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp at hE
    linarith
  set p : ℝ := 𝔼 z, if a ≤ X z then (1 : ℝ) else 0 with hp
  have hp0 : 0 ≤ p := Finset.expect_nonneg (fun z _ => by split_ifs <;> norm_num)
  have hpt : ∀ z, X z ≤ a + (M - a) * (if a ≤ X z then (1 : ℝ) else 0) := by
    intro z
    by_cases h : a ≤ X z
    · simp only [h, ↓reduceIte]; linarith [hX z]
    · simp only [h, ↓reduceIte]; linarith [not_le.1 h]
  have h2 : 𝔼 z, X z ≤ a + (M - a) * p := by
    calc 𝔼 z, X z ≤ 𝔼 z, (a + (M - a) * (if a ≤ X z then (1 : ℝ) else 0)) :=
          Finset.expect_le_expect (fun z _ => hpt z)
      _ = a + (M - a) * p := by
          rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
  have hMa : 0 < M - a := by
    by_contra h
    have h' := not_lt.1 h
    nlinarith
  have hM : 0 < M := by linarith
  rw [div_le_iff₀ hM]
  nlinarith [mul_nonneg ha.le hp0]

open scoped Classical in


theorem phirr_averaging_bound (I : Finset ι) (f g : (ι → α) → ℂ) {B C δ : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (hC : 1 < C) (hδ : 0 < δ)
    (Φ : ℝ) (hΦ : Φ = (C * ((val f f f f).re) ^ (1 / 2 : ℝ) - l2sq g) / l2sq f)
    (hEX : 2 * δ * l2sq f ≤ 𝔼 z : ↥I → α,
      (C * ((val (restrictFix I z f) (restrictFix I z f) (restrictFix I z f)
          (restrictFix I z f)).re) ^ (1 / 2 : ℝ) - l2sq (restrictFix I z g)
        - (Φ - 2 * δ) * l2sq (restrictFix I z f))) :
    δ * l2sq f / ((C + 2 * δ + l2sq g / l2sq f) * B ^ 2) ≤
      𝔼 z : ↥I → α, if δ * l2sq f ≤
        C * ((val (restrictFix I z f) (restrictFix I z f) (restrictFix I z f)
          (restrictFix I z f)).re) ^ (1 / 2 : ℝ) - l2sq (restrictFix I z g)
          - (Φ - 2 * δ) * l2sq (restrictFix I z f) then (1 : ℝ) else 0 := by
  have hp0 : 0 ≤ 𝔼 z : ↥I → α, if δ * l2sq f ≤
        C * ((val (restrictFix I z f) (restrictFix I z f) (restrictFix I z f)
          (restrictFix I z f)).re) ^ (1 / 2 : ℝ) - l2sq (restrictFix I z g)
          - (Φ - 2 * δ) * l2sq (restrictFix I z f) then (1 : ℝ) else 0 :=
    Finset.expect_nonneg (fun z _ => by split_ifs <;> norm_num)
  rcases (l2sq_nonneg f).eq_or_lt with h0 | hpos
  · refine le_trans (le_of_eq ?_) hp0
    rw [← h0, mul_zero, zero_div]
  have hr : 0 ≤ l2sq g / l2sq f := div_nonneg (l2sq_nonneg g) hpos.le
  have hK : 0 < C + 2 * δ + l2sq g / l2sq f := by linarith
  have hLB : l2sq f ≤ B ^ 2 := l2sq_le_of_bound f hB
  have hB2 : 0 < B ^ 2 := lt_of_lt_of_le hpos hLB
  have hΦr : -(l2sq g / l2sq f) ≤ Φ := by
    have hv0 : 0 ≤ C * ((val f f f f).re) ^ (1 / 2 : ℝ) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (val_re_nonneg_pair f f) _)
    rw [hΦ, ← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) hpos.le
  refine averaging_core (fun z => C * ((val (restrictFix I z f) (restrictFix I z f)
      (restrictFix I z f) (restrictFix I z f)).re) ^ (1 / 2 : ℝ) - l2sq (restrictFix I z g)
      - (Φ - 2 * δ) * l2sq (restrictFix I z f)) (δ * l2sq f)
    ((C + 2 * δ + l2sq g / l2sq f) * B ^ 2) (mul_pos hδ hpos) (fun z => ?_) (by linarith [hEX])
  have h1 := X_le_aux (C := C) (δ := δ) (Gz := l2sq (restrictFix I z g)) (Φ := Φ)
    (r := l2sq g / l2sq f) (by linarith) (val_rpow_half_le_l2sq (restrictFix I z f))
    (l2sq_nonneg _) (l2sq_nonneg _) hΦr
  have h2 : l2sq (restrictFix I z f) ≤ B ^ 2 := by
    refine l2sq_le_of_bound _ (fun y => hB _)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hK.le)

open scoped Classical in


theorem phirr (I : Finset ι) (f g : (ι → α) → ℂ) {B C δ : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (hC : 1 < C) (hδ : 0 < δ) :
    δ * l2sq f / ((C + 2 * δ + l2sq g / l2sq f) * B ^ 2) ≤
      𝔼 z : ↥I → α, if
        ((C * ((val f f f f).re) ^ (1 / 2 : ℝ) - l2sq g) / l2sq f - 2 * δ ≤
          (C * ((val (restrictFix I z f) (restrictFix I z f) (restrictFix I z f)
            (restrictFix I z f)).re) ^ (1 / 2 : ℝ) - l2sq (restrictFix I z g)) /
              l2sq (restrictFix I z f)) ∧
        δ * l2sq f / (C + 2 * δ + l2sq g / l2sq f) ≤ l2sq (restrictFix I z f)
        then (1 : ℝ) else 0 := by
  have hp0 : 0 ≤ 𝔼 z : ↥I → α, if
        ((C * ((val f f f f).re) ^ (1 / 2 : ℝ) - l2sq g) / l2sq f - 2 * δ ≤
          (C * ((val (restrictFix I z f) (restrictFix I z f) (restrictFix I z f)
            (restrictFix I z f)).re) ^ (1 / 2 : ℝ) - l2sq (restrictFix I z g)) /
              l2sq (restrictFix I z f)) ∧
        δ * l2sq f / (C + 2 * δ + l2sq g / l2sq f) ≤ l2sq (restrictFix I z f)
        then (1 : ℝ) else 0 :=
    Finset.expect_nonneg (fun z _ => by split_ifs <;> norm_num)
  rcases (l2sq_nonneg f).eq_or_lt with h0 | hpos
  · refine le_trans (le_of_eq ?_) hp0
    rw [← h0, mul_zero, zero_div]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ, Φ = (C * ((val f f f f).re) ^ (1 / 2 : ℝ) - l2sq g) / l2sq f :=
    ⟨_, rfl⟩
  rw [← hΦ]
  have hr : 0 ≤ l2sq g / l2sq f := div_nonneg (l2sq_nonneg g) hpos.le
  have hK : 0 < C + 2 * δ + l2sq g / l2sq f := by linarith
  have hΦL : Φ * l2sq f = C * ((val f f f f).re) ^ (1 / 2 : ℝ) - l2sq g := by
    rw [hΦ]; field_simp
  have hEX : 2 * δ * l2sq f ≤ 𝔼 z : ↥I → α,
      (C * ((val (restrictFix I z f) (restrictFix I z f) (restrictFix I z f)
          (restrictFix I z f)).re) ^ (1 / 2 : ℝ) - l2sq (restrictFix I z g)
        - (Φ - 2 * δ) * l2sq (restrictFix I z f)) := by
    simp only [Finset.expect_sub_distrib, ← Finset.mul_expect]
    rw [expect_l2sq_restrict I f, expect_l2sq_restrict I g]
    have hv := val_rpow_half_le_expect_restrict I f
    have := mul_le_mul_of_nonneg_left hv (by linarith : (0 : ℝ) ≤ C)
    nlinarith
  refine (phirr_averaging_bound I f g hB hC hδ Φ hΦ hEX).trans
    (Finset.expect_le_expect (fun z _ => ?_))
  by_cases hE : δ * l2sq f ≤
      C * ((val (restrictFix I z f) (restrictFix I z f) (restrictFix I z f)
        (restrictFix I z f)).re) ^ (1 / 2 : ℝ) - l2sq (restrictFix I z g)
        - (Φ - 2 * δ) * l2sq (restrictFix I z f)
  · have hΦr : -(l2sq g / l2sq f) ≤ Φ := by
      have hv0 : 0 ≤ C * ((val f f f f).re) ^ (1 / 2 : ℝ) :=
        mul_nonneg (by linarith) (Real.rpow_nonneg (val_re_nonneg_pair f f) _)
      rw [hΦ, ← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
    have h1 := X_le_aux (C := C) (δ := δ) (Gz := l2sq (restrictFix I z g)) (Φ := Φ)
      (r := l2sq g / l2sq f) (by linarith) (val_rpow_half_le_l2sq (restrictFix I z f))
      (l2sq_nonneg _) (l2sq_nonneg _) hΦr
    have ha : 0 < δ * l2sq f := mul_pos hδ hpos
    have hLz : 0 < l2sq (restrictFix I z f) := by
      by_contra hn
      have hn' : l2sq (restrictFix I z f) ≤ 0 := not_lt.1 hn
      have := mul_le_mul_of_nonneg_left hn' hK.le
      linarith
    have hc1 : Φ - 2 * δ ≤
        (C * ((val (restrictFix I z f) (restrictFix I z f) (restrictFix I z f)
          (restrictFix I z f)).re) ^ (1 / 2 : ℝ) - l2sq (restrictFix I z g)) /
            l2sq (restrictFix I z f) := by
      rw [le_div_iff₀ hLz]
      linarith
    have hc2 : δ * l2sq f / (C + 2 * δ + l2sq g / l2sq f) ≤ l2sq (restrictFix I z f) := by
      rw [div_le_iff₀ hK]
      linarith
    have hev : (Φ - 2 * δ ≤
          (C * ((val (restrictFix I z f) (restrictFix I z f) (restrictFix I z f)
            (restrictFix I z f)).re) ^ (1 / 2 : ℝ) - l2sq (restrictFix I z g)) /
              l2sq (restrictFix I z f)) ∧
        δ * l2sq f / (C + 2 * δ + l2sq g / l2sq f) ≤ l2sq (restrictFix I z f) := ⟨hc1, hc2⟩
    simp only [hE, hev, ↓reduceIte]
    simp
  · simp only [hE, ↓reduceIte]
    split_ifs <;> norm_num

end SwapRestrict

end TrackB

end RestrictedPolynomials

end

end


section

/- RestrictedPolynomials.TrackB.SwapSvdCalculus -/
section

open Finset

open scoped BigOperators NNRat

noncomputable section

namespace RestrictedPolynomials

namespace TrackB

section SwapSvdCalc

variable {α : Type} [Fintype α] [DecidableEq α] {ι : Type} [Fintype ι] [DecidableEq ι]


def swapValOn (T : Finset ι) (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) : ℂ :=
  𝔼 x : ι → α, 𝔼 y : ι → α, 𝔼 b : ι → Bool,
    f₁ x * f₂ y * star (f₃ (swapL (fun i => decide (i ∈ T) && b i) x y)) *
      star (f₄ (swapR (fun i => decide (i ∈ T) && b i) x y))


structure SwapSvdData (J : Finset ι) (f : (ι → α) → ℂ) where
  r : ℕ
  lam : Fin r → ℝ
  g : Fin r → (↥J → α) → ℂ
  h : Fin r → (↥Jᶜ → α) → ℂ
  isJSVD : IsJSVD J f r lam g h


def SwapSvdData.truncOn {J : Finset ι} {f : (ι → α) → ℂ} (d : SwapSvdData J f)
    (s : Finset (Fin d.r)) : (ι → α) → ℂ :=
  fun x => ∑ i ∈ s, (d.lam i : ℂ) * prodSplit J (d.g i) (d.h i) x


def SwapSvdData.trunc {J : Finset ι} {f : (ι → α) → ℂ} (d : SwapSvdData J f) (t : ℕ) :
    (ι → α) → ℂ :=
  d.truncOn (Finset.univ.filter fun i => i.val < t)


abbrev SwapSvdChoice (ι α : Type) [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] : Type :=
  ∀ (J : Finset ι) (f : (ι → α) → ℂ), SwapSvdData J f


def swapSvdChoice : SwapSvdChoice ι α := fun J f =>
  let hex := jsvd_exists J f
  ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose,
    hex.choose_spec.choose_spec.choose_spec.choose,
    hex.choose_spec.choose_spec.choose_spec.choose_spec⟩

private abbrev maskT (T : Finset ι) (b : ι → Bool) : ι → Bool := fun i => decide (i ∈ T) && b i

private abbrev maskC (T : Finset ι) (e : ι → Bool) : ι → Bool := fun i => decide (i ∉ T) && e i


private def Wpart (T : Finset ι) (f : (ι → α) → ℂ) (x y : ι → α) : ℂ :=
  𝔼 b : ι → Bool, f (swapL (maskT T b) x y) * f (swapR (maskT T b) x y)

omit [DecidableEq α] in

private lemma swapValOn_eq_Wpart (T : Finset ι) (f : (ι → α) → ℂ) :
    swapValOn T f f f f = 𝔼 x : ι → α, 𝔼 y : ι → α, f x * f y * star (Wpart T f x y) := by
  simp only [swapValOn, Wpart, star_expect]
  refine Finset.expect_congr rfl (fun x _ => Finset.expect_congr rfl (fun y _ => ?_))
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl (fun b _ => ?_)
  simp only [star_mul']
  ring

omit [Fintype ι] in

private lemma maskT_xor (T : Finset ι) (b c : ι → Bool) :
    (fun i => xor (maskT T b i) (maskT T c i)) = maskT T (fun i => xor (b i) (c i)) := by
  funext i
  by_cases h : i ∈ T <;> simp [maskT, h]

private lemma Wpart_swap (T : Finset ι) (f : (ι → α) → ℂ) (c : ι → Bool) (x y : ι → α) :
    Wpart T f (swapL (maskT T c) x y) (swapR (maskT T c) x y) = Wpart T f x y := by
  simp only [Wpart, swapL_swapL_swapR, swapR_swapL_swapR, maskT_xor]
  exact Fintype.expect_equiv (xorE c) _ _ (fun b => rfl)

private lemma swapValOn_eq_norm_sq (T : Finset ι) (f : (ι → α) → ℂ) :
    swapValOn T f f f f = ((𝔼 x : ι → α, 𝔼 y : ι → α, ‖Wpart T f x y‖ ^ 2 : ℝ) : ℂ) := by
  rw [swapValOn_eq_Wpart]
  have hB : ∀ c : ι → Bool, (𝔼 x : ι → α, 𝔼 y : ι → α, f x * f y * star (Wpart T f x y)) =
      𝔼 x : ι → α, 𝔼 y : ι → α,
        f (swapL (maskT T c) x y) * f (swapR (maskT T c) x y) * star (Wpart T f x y) := fun c => by
    rw [← expect_expect_swap (maskT T c) (fun x y => f x * f y * star (Wpart T f x y))]
    simp only [Wpart_swap]
  have hC : (𝔼 x : ι → α, 𝔼 y : ι → α, f x * f y * star (Wpart T f x y)) =
      𝔼 c : ι → Bool, 𝔼 x : ι → α, 𝔼 y : ι → α,
        f (swapL (maskT T c) x y) * f (swapR (maskT T c) x y) * star (Wpart T f x y) := by
    rw [Finset.expect_congr rfl (fun c _ => (hB c).symm), Fintype.expect_const]
  rw [hC, Finset.expect_comm, Complex.ofReal_expect]
  refine Finset.expect_congr rfl (fun x _ => ?_)
  rw [Finset.expect_comm, Complex.ofReal_expect]
  refine Finset.expect_congr rfl (fun y _ => ?_)
  rw [← Finset.expect_mul, Complex.ofReal_pow, ← Complex.mul_conj']
  rfl

private lemma swapU_eq_expect_Wpart (T : Finset ι) (f : (ι → α) → ℂ) (x y : ι → α) :
    swapU f f x y =
      𝔼 e : ι → Bool, Wpart T f (swapL (maskC T e) x y) (swapR (maskC T e) x y) := by
  have h1 : ∀ e : ι → Bool, Wpart T f (swapL (maskC T e) x y) (swapR (maskC T e) x y) =
      𝔼 b : ι → Bool, (fun c : ι → Bool => f (swapL c x y) * f (swapR c x y))
        (T.piecewise b e) := by
    intro e
    simp only [Wpart, swapL_swapL_swapR, swapR_swapL_swapR]
    refine Finset.expect_congr rfl (fun b _ => ?_)
    have : (fun i => xor (maskT T b i) (maskC T e i)) = T.piecewise b e := by
      funext i
      by_cases h : i ∈ T <;> simp [maskT, maskC, h]
    rw [this]
  simp_rw [h1]
  rw [Finset.expect_comm]
  have := expect_expect_piecewise (α := Bool) T (fun c : ι → Bool => f (swapL c x y) * f (swapR c x y))
  rw [swapU]
  exact this.symm

theorem val_le_swapValOn (T : Finset ι) (f : (ι → α) → ℂ) :
    (val f f f f).re ≤ (swapValOn T f f f f).re := by
  rw [swapValOn_eq_norm_sq, val_pair_eq_expect_norm_sq, Complex.ofReal_re, Complex.ofReal_re]
  have hj : ∀ x y : ι → α, ‖swapU f f x y‖ ^ 2 ≤
      𝔼 e : ι → Bool, ‖Wpart T f (swapL (maskC T e) x y) (swapR (maskC T e) x y)‖ ^ 2 := by
    intro x y
    rw [swapU_eq_expect_Wpart T f x y]
    have h := norm_expect_mul_sq_le (Finset.univ : Finset (ι → Bool)) (fun _ => (1 : ℂ))
      (fun e => Wpart T f (swapL (maskC T e) x y) (swapR (maskC T e) x y))
    simpa using h
  calc (𝔼 x : ι → α, 𝔼 y : ι → α, ‖swapU f f x y‖ ^ 2)
      ≤ 𝔼 x : ι → α, 𝔼 y : ι → α,
        𝔼 e : ι → Bool, ‖Wpart T f (swapL (maskC T e) x y) (swapR (maskC T e) x y)‖ ^ 2 :=
        Finset.expect_le_expect (fun x _ => Finset.expect_le_expect (fun y _ => hj x y))
    _ = 𝔼 x : ι → α, 𝔼 e : ι → Bool, 𝔼 y : ι → α,
        ‖Wpart T f (swapL (maskC T e) x y) (swapR (maskC T e) x y)‖ ^ 2 :=
        Finset.expect_congr rfl (fun x _ => Finset.expect_comm _ _ _)
    _ = 𝔼 e : ι → Bool, 𝔼 x : ι → α, 𝔼 y : ι → α,
        ‖Wpart T f (swapL (maskC T e) x y) (swapR (maskC T e) x y)‖ ^ 2 :=
        Finset.expect_comm _ _ _
    _ = 𝔼 e : ι → Bool, 𝔼 x : ι → α, 𝔼 y : ι → α, ‖Wpart T f x y‖ ^ 2 := by
        refine Finset.expect_congr rfl (fun e _ => ?_)
        exact expect_expect_swap (maskC T e) (fun x y => ‖Wpart T f x y‖ ^ 2)
    _ = _ := Fintype.expect_const _


private def val4 (c : ι → Bool) (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) : ℂ :=
  𝔼 x : ι → α, 𝔼 y : ι → α,
    f₁ x * f₂ y * star (f₃ (swapL c x y)) * star (f₄ (swapR c x y))

private lemma expect3_rotate {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (G : X → Y → Z → ℂ) :
    𝔼 x, 𝔼 y, 𝔼 z, G x y z = 𝔼 z, 𝔼 x, 𝔼 y, G x y z :=
  (Finset.expect_congr rfl (fun _ _ => Finset.expect_comm _ _ _)).trans (Finset.expect_comm _ _ _)

omit [DecidableEq α] in

private lemma swapValOn_eq_expect_val4 (T : Finset ι) (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    swapValOn T f₁ f₂ f₃ f₄ = 𝔼 b : ι → Bool, val4 (maskT T b) f₁ f₂ f₃ f₄ := by
  simp only [swapValOn, val4]
  exact expect3_rotate _

omit [DecidableEq α] in

private lemma val_eq_expect_val4 (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    val f₁ f₂ f₃ f₄ = 𝔼 b : ι → Bool, val4 b f₁ f₂ f₃ f₄ := by
  simp only [val, val4]
  exact expect3_rotate _

omit [DecidableEq α] in

private lemma val4_sum (c : ι → Bool) {κ : Type} (s : Finset κ) (a : κ → ℂ)
    (u : κ → (ι → α) → ℂ) :
    val4 c (fun x => ∑ i ∈ s, a i * u i x) (fun x => ∑ i ∈ s, a i * u i x)
        (fun x => ∑ i ∈ s, a i * u i x) (fun x => ∑ i ∈ s, a i * u i x) =
      ∑ l ∈ s, ∑ k ∈ s, ∑ j ∈ s, ∑ i ∈ s,
        a i * a j * star (a k) * star (a l) * val4 c (u i) (u j) (u k) (u l) := by
  have key : ∀ x y : ι → α, (∑ i ∈ s, a i * u i x) * (∑ j ∈ s, a j * u j y) *
      star (∑ k ∈ s, a k * u k (swapL c x y)) * star (∑ l ∈ s, a l * u l (swapR c x y)) =
      ∑ l ∈ s, ∑ k ∈ s, ∑ j ∈ s, ∑ i ∈ s, a i * a j * star (a k) * star (a l) *
        (u i x * u j y * star (u k (swapL c x y)) * star (u l (swapR c x y))) := by
    intro x y
    simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [val4, key]
  simp only [Finset.expect_sum_comm, Finset.mul_expect]

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in

private lemma swapL_false (x y : ι → α) : swapL (fun _ => false) x y = x := by
  funext i; simp [swapL]

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in

private lemma swapR_false (x y : ι → α) : swapR (fun _ => false) x y = y := by
  funext i; simp [swapR]

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in

private lemma swapL_true (x y : ι → α) : swapL (fun _ => true) x y = y := by
  funext i; simp [swapL]

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in

private lemma swapR_true (x y : ι → α) : swapR (fun _ => true) x y = x := by
  funext i; simp [swapR]

private def scSplitEquiv {β : Type} (S : Finset ι) : (ι → β) ≃ (↥S → β) × (↥Sᶜ → β) where
  toFun x := (fun i => x i, fun i => x i)
  invFun p := glueFree S p.1 p.2
  left_inv x := by
    funext i; by_cases h : i ∈ S <;> simp [glueFree, h]
  right_inv := by
    rintro ⟨y, z⟩
    refine Prod.ext ?_ ?_
    · funext i; simp [glueFree, i.2]
    · funext i
      have : (i : ι) ∉ S := mem_compl.1 i.2
      simp [glueFree, this]

private lemma sc_expect_split {β : Type} [Fintype β] {M : Type*} [AddCommMonoid M]
    [Module ℚ≥0 M] (S : Finset ι) (h : (ι → β) → M) :
    𝔼 x : ι → β, h x = 𝔼 u : ↥S → β, 𝔼 v : ↥Sᶜ → β, h (glueFree S u v) := by
  rw [← Finset.expect_product' (f := fun u v => h (glueFree S u v)), Finset.univ_product_univ]
  exact Fintype.expect_equiv (scSplitEquiv S) _ _
    (fun x => congrArg h ((scSplitEquiv S).symm_apply_apply x).symm)

omit [Fintype α] [DecidableEq α] in

private lemma sc_glue_restrS {β : Type} (S : Finset ι) (u : ↥S → β) (v : ↥Sᶜ → β) :
    (fun i : ↥S => glueFree S u v i) = u := by
  funext i; simp [glueFree, i.2]

omit [Fintype α] [DecidableEq α] in

private lemma sc_glue_restrT {β : Type} (S : Finset ι) (u : ↥S → β) (v : ↥Sᶜ → β) :
    (fun i : ↥Sᶜ => glueFree S u v i) = v := by
  funext i
  have : (i : ι) ∉ S := mem_compl.1 i.2
  simp [glueFree, this]

omit [Fintype α] [DecidableEq α] in

private lemma sc_glue_swapL (S : Finset ι) (c : ↥S → Bool) (d : ↥Sᶜ → Bool) (p q : ↥S → α)
    (u v : ↥Sᶜ → α) :
    swapL (glueFree S c d) (glueFree S p u) (glueFree S q v) =
      glueFree S (swapL c p q) (swapL d u v) := by
  funext i
  by_cases h : i ∈ S <;> simp [swapL, glueFree, h]

omit [Fintype α] [DecidableEq α] in

private lemma sc_glue_swapR (S : Finset ι) (c : ↥S → Bool) (d : ↥Sᶜ → Bool) (p q : ↥S → α)
    (u v : ↥Sᶜ → α) :
    swapR (glueFree S c d) (glueFree S p u) (glueFree S q v) =
      glueFree S (swapR c p q) (swapR d u v) := by
  funext i
  by_cases h : i ∈ S <;> simp [swapR, glueFree, h]

omit [DecidableEq α] in

private lemma sc_expect_split_two (J : Finset ι) (Φ : (ι → α) → (ι → α) → ℂ) :
    𝔼 x : ι → α, 𝔼 y : ι → α, Φ x y =
      𝔼 p : ↥J → α, 𝔼 u : ↥Jᶜ → α, 𝔼 q : ↥J → α, 𝔼 v : ↥Jᶜ → α,
        Φ (glueFree J p u) (glueFree J q v) := by
  have h1 := sc_expect_split J (fun x : ι → α => 𝔼 y : ι → α, Φ x y)
  have h2 : ∀ (p : ↥J → α) (u : ↥Jᶜ → α), (𝔼 y : ι → α, Φ (glueFree J p u) y) =
      𝔼 q : ↥J → α, 𝔼 v : ↥Jᶜ → α, Φ (glueFree J p u) (glueFree J q v) :=
    fun p u => sc_expect_split J (fun y => Φ (glueFree J p u) y)
  rw [h1]
  simp only [h2]

private lemma expect_mul_expect2 {P Q U V : Type} [Fintype P] [Fintype Q] [Fintype U] [Fintype V]
    (A : P → Q → ℂ) (B : U → V → ℂ) :
    (𝔼 p, 𝔼 q, A p q) * (𝔼 u, 𝔼 v, B u v) = 𝔼 p, 𝔼 u, 𝔼 q, 𝔼 v, A p q * B u v := by
  simp only [Finset.expect_mul, Finset.mul_expect]
  calc (𝔼 u, 𝔼 v, 𝔼 p, 𝔼 q, A p q * B u v)
      = 𝔼 u, 𝔼 p, 𝔼 v, 𝔼 q, A p q * B u v :=
        Finset.expect_congr rfl fun u _ => Finset.expect_comm _ _ _
    _ = 𝔼 p, 𝔼 u, 𝔼 v, 𝔼 q, A p q * B u v := Finset.expect_comm _ _ _
    _ = _ := Finset.expect_congr rfl fun p _ => Finset.expect_congr rfl fun u _ =>
        Finset.expect_comm _ _ _

omit [DecidableEq α] in

private lemma val4_split (J : Finset ι) (c : ↥J → Bool) (d : ↥Jᶜ → Bool)
    (g₁ g₂ g₃ g₄ : (↥J → α) → ℂ) (h₁ h₂ h₃ h₄ : (↥Jᶜ → α) → ℂ) :
    val4 (glueFree J c d) (prodSplit J g₁ h₁) (prodSplit J g₂ h₂) (prodSplit J g₃ h₃)
        (prodSplit J g₄ h₄) = val4 c g₁ g₂ g₃ g₄ * val4 d h₁ h₂ h₃ h₄ := by
  have hΦ : ∀ (p q : ↥J → α) (u v : ↥Jᶜ → α),
      prodSplit J g₁ h₁ (glueFree J p u) * prodSplit J g₂ h₂ (glueFree J q v) *
        star (prodSplit J g₃ h₃ (swapL (glueFree J c d) (glueFree J p u) (glueFree J q v))) *
        star (prodSplit J g₄ h₄ (swapR (glueFree J c d) (glueFree J p u) (glueFree J q v))) =
      (g₁ p * g₂ q * star (g₃ (swapL c p q)) * star (g₄ (swapR c p q))) *
        (h₁ u * h₂ v * star (h₃ (swapL d u v)) * star (h₄ (swapR d u v))) := by
    intro p q u v
    simp only [prodSplit, sc_glue_swapL, sc_glue_swapR, sc_glue_restrS, sc_glue_restrT,
      star_mul']
    ring
  unfold val4
  refine (sc_expect_split_two J _).trans ?_
  rw [expect_mul_expect2]
  refine Finset.expect_congr rfl (fun p _ => Finset.expect_congr rfl (fun u _ =>
    Finset.expect_congr rfl (fun q _ => Finset.expect_congr rfl (fun v _ => ?_))))
  exact hΦ p q u v

private lemma fold_sym {κ : Type} [LinearOrder κ] (s : Finset κ) (X : κ → κ → ℝ)
    (hX : ∀ i j, X i j = X j i) :
    ∑ i ∈ s, ∑ j ∈ s, X i j =
      ∑ i ∈ s, X i i + 2 * ∑ i ∈ s, ∑ j ∈ s.filter (fun j => i < j), X i j := by
  have h1 : ∀ i j, X i j = (if i < j then X i j else 0) + (if i = j then X i j else 0) +
      (if j < i then X i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, h.not_gt]
    · subst h; simp
    · simp [h, h.ne', h.not_gt]
  have hC : ∑ i ∈ s, ∑ j ∈ s, (if j < i then X i j else 0) =
      ∑ i ∈ s, ∑ j ∈ s, (if i < j then X i j else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hX i j]
  calc ∑ i ∈ s, ∑ j ∈ s, X i j
      = ∑ i ∈ s, ∑ j ∈ s, ((if i < j then X i j else 0) + (if i = j then X i j else 0) +
          (if j < i then X i j else 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j
    _ = ∑ i ∈ s, ∑ j ∈ s, (if i < j then X i j else 0) + ∑ i ∈ s, ∑ j ∈ s, (if i = j then X i j else 0) +
          ∑ i ∈ s, ∑ j ∈ s, (if j < i then X i j else 0) := by
        simp only [Finset.sum_add_distrib]
    _ = _ := by
        rw [hC]
        have hB : ∑ i ∈ s, ∑ j ∈ s, (if i = j then X i j else 0) = ∑ i ∈ s, X i i :=
          Finset.sum_congr rfl fun i hi => by simp [hi]
        rw [hB]
        simp only [Finset.sum_filter]
        ring

omit [DecidableEq α] in

private lemma val4_false (g₁ g₂ g₃ g₄ : (ι → α) → ℂ) :
    val4 (fun _ => false) g₁ g₂ g₃ g₄ =
      (𝔼 x : ι → α, g₁ x * star (g₃ x)) * 𝔼 y : ι → α, g₂ y * star (g₄ y) := by
  simp only [val4, swapL_false, swapR_false]
  rw [Finset.expect_mul_expect]
  exact Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun y _ => by ring

private lemma expect_restrict_coins (J : Finset ι) (Ψ : (↥Jᶜ → Bool) → ℂ) :
    𝔼 b : ι → Bool, Ψ (fun i : ↥Jᶜ => b i) = 𝔼 d : ↥Jᶜ → Bool, Ψ d := by
  rw [sc_expect_split J (fun b : ι → Bool => Ψ (fun i : ↥Jᶜ => b i))]
  simp only [sc_glue_restrT]
  exact Fintype.expect_const _

omit [DecidableEq α] in

private lemma swapValOn_prodSplit (J : Finset ι) (g₁ g₂ g₃ g₄ : (↥J → α) → ℂ)
    (h₁ h₂ h₃ h₄ : (↥Jᶜ → α) → ℂ) :
    swapValOn Jᶜ (prodSplit J g₁ h₁) (prodSplit J g₂ h₂) (prodSplit J g₃ h₃) (prodSplit J g₄ h₄) =
      uinner g₁ g₃ * uinner g₂ g₄ * val h₁ h₂ h₃ h₄ := by
  have hm : ∀ b : ι → Bool, maskT Jᶜ b =
      glueFree J (fun _ => false) (fun i : ↥Jᶜ => b i) := by
    intro b; funext i
    by_cases h : i ∈ J <;> simp [maskT, glueFree, h]
  rw [swapValOn_eq_expect_val4]
  simp only [hm, val4_split, val4_false]
  rw [← Finset.mul_expect, expect_restrict_coins J (fun d => val4 d h₁ h₂ h₃ h₄),
    val_eq_expect_val4]
  rfl

omit [DecidableEq α] in

private lemma swapValOn_sum (T : Finset ι) {κ : Type} (s : Finset κ) (a : κ → ℂ)
    (u : κ → (ι → α) → ℂ) :
    swapValOn T (fun x => ∑ i ∈ s, a i * u i x) (fun x => ∑ i ∈ s, a i * u i x)
        (fun x => ∑ i ∈ s, a i * u i x) (fun x => ∑ i ∈ s, a i * u i x) =
      ∑ l ∈ s, ∑ k ∈ s, ∑ j ∈ s, ∑ i ∈ s,
        a i * a j * star (a k) * star (a l) * swapValOn T (u i) (u j) (u k) (u l) := by
  simp only [swapValOn_eq_expect_val4, val4_sum, Finset.expect_sum_comm, Finset.mul_expect]

omit [DecidableEq α] in

private lemma val_swap_xy' (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    val f₁ f₂ f₃ f₄ = val f₂ f₁ f₄ f₃ := by
  simp only [val]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl (fun x _ => Finset.expect_congr rfl (fun y _ =>
    Finset.expect_congr rfl (fun b _ => ?_)))
  show f₁ y * f₂ x * star (f₃ (swapR b x y)) * star (f₄ (swapL b x y)) =
    f₂ x * f₁ y * star (f₄ (swapL b x y)) * star (f₃ (swapR b x y))
  ring

omit [DecidableEq α] in

theorem swapValOn_svd_expansion (J : Finset ι) {r : ℕ} (lam : Fin r → ℝ)
    (g : Fin r → (↥J → α) → ℂ) (h : Fin r → (↥Jᶜ → α) → ℂ)
    (hg : ∀ i j, uinner (g i) (g j) = if i = j then 1 else 0) (s : Finset (Fin r)) :
    (swapValOn Jᶜ (fun x => ∑ i ∈ s, (lam i : ℂ) * prodSplit J (g i) (h i) x)
        (fun x => ∑ i ∈ s, (lam i : ℂ) * prodSplit J (g i) (h i) x)
        (fun x => ∑ i ∈ s, (lam i : ℂ) * prodSplit J (g i) (h i) x)
        (fun x => ∑ i ∈ s, (lam i : ℂ) * prodSplit J (g i) (h i) x)).re =
      ∑ i ∈ s, lam i ^ 4 * (val (h i) (h i) (h i) (h i)).re +
        2 * ∑ i ∈ s, ∑ j ∈ s.filter (fun j => i < j),
          lam i ^ 2 * lam j ^ 2 * (val (h i) (h j) (h i) (h j)).re := by
  rw [swapValOn_sum]
  simp only [swapValOn_prodSplit, hg]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul]
  have hc : ∀ l ∈ s, ∀ k ∈ s, (∑ j ∈ s, ∑ i ∈ s, if j = l then
      (if i = k then (lam i : ℂ) * (lam j : ℂ) * star (lam k : ℂ) * star (lam l : ℂ) *
        val (h i) (h j) (h k) (h l) else 0) else 0) =
      ((lam k ^ 2 * lam l ^ 2 : ℝ) : ℂ) * val (h k) (h l) (h k) (h l) := by
    intro l hl k hk
    simp [hk, hl]
    left
    ring
  have key : (∑ l ∈ s, ∑ k ∈ s, ∑ j ∈ s, ∑ i ∈ s, if j = l then
      (if i = k then (lam i : ℂ) * (lam j : ℂ) * star (lam k : ℂ) * star (lam l : ℂ) *
        val (h i) (h j) (h k) (h l) else 0) else 0) =
      ∑ l ∈ s, ∑ k ∈ s, ((lam k ^ 2 * lam l ^ 2 : ℝ) : ℂ) * val (h k) (h l) (h k) (h l) :=
    Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun k hk => hc l hl k hk
  rw [key]
  simp only [Complex.re_sum, Complex.re_ofReal_mul]
  have hsym : ∀ k l : Fin r, (val (h k) (h l) (h k) (h l)).re = (val (h l) (h k) (h l) (h k)).re :=
    fun k l => by rw [val_swap_xy' (h k) (h l) (h k) (h l)]
  rw [fold_sym s (fun l k => lam k ^ 2 * lam l ^ 2 * (val (h k) (h l) (h k) (h l)).re)
    (fun i j => by simp only [hsym j i]; ring)]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => by ring
  · congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym j i]; ring

omit [DecidableEq α] in

private lemma val4_true (g₁ g₂ g₃ g₄ : (ι → α) → ℂ) :
    val4 (fun _ => true) g₁ g₂ g₃ g₄ =
      (𝔼 x : ι → α, g₁ x * star (g₄ x)) * 𝔼 y : ι → α, g₂ y * star (g₃ y) := by
  simp only [val4, swapL_true, swapR_true]
  rw [Finset.expect_mul_expect]
  exact Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun y _ => by ring

omit [DecidableEq α] in

private lemma val_one_coord {ι' : Type} [Fintype ι'] [DecidableEq ι'] [Unique ι']
    (g₁ g₂ g₃ g₄ : (ι' → α) → ℂ) :
    val g₁ g₂ g₃ g₄ = (1 / 2 : ℂ) * (uinner g₁ g₃ * uinner g₂ g₄ + uinner g₁ g₄ * uinner g₂ g₃) := by
  rw [val_eq_expect_val4]
  have h1 : (𝔼 b : ι' → Bool, val4 b g₁ g₂ g₃ g₄) =
      𝔼 t : Bool, val4 (fun _ => t) g₁ g₂ g₃ g₄ :=
    Fintype.expect_equiv (Equiv.funUnique ι' Bool) _ _ (fun b => by
      have : b = fun _ => b default := funext fun i => by rw [Subsingleton.elim i default]
      conv_lhs => rw [this]
      rfl)
  rw [h1, Fintype.expect_eq_sum_div_card, Fintype.sum_bool, val4_true, val4_false]
  simp only [uinner, Fintype.card_bool]
  push_cast
  ring

omit [DecidableEq α] in

private lemma jsvd_apply {J : Finset ι} {f : (ι → α) → ℂ} {r : ℕ} {lam : Fin r → ℝ}
    {g : Fin r → (↥J → α) → ℂ} {h : Fin r → (↥Jᶜ → α) → ℂ} (hsvd : IsJSVD J f r lam g h) :
    f = fun x => ∑ i, (lam i : ℂ) * prodSplit J (g i) (h i) x := by
  funext x
  have hx : glueFree J (fun i : ↥J => x i) (fun i : ↥Jᶜ => x i) = x := by
    funext i; by_cases hi : i ∈ J <;> simp [glueFree, hi]
  have := hsvd.decomp (fun i : ↥J => x i) (fun i : ↥Jᶜ => x i)
  simp only [jMatrix, hx] at this
  rw [this]
  exact Finset.sum_congr rfl fun i _ => by simp only [prodSplit]; ring

omit [DecidableEq α] in

private lemma val_sum {κ : Type} (s : Finset κ) (a : κ → ℂ) (u : κ → (ι → α) → ℂ) :
    val (fun x => ∑ i ∈ s, a i * u i x) (fun x => ∑ i ∈ s, a i * u i x)
        (fun x => ∑ i ∈ s, a i * u i x) (fun x => ∑ i ∈ s, a i * u i x) =
      ∑ l ∈ s, ∑ k ∈ s, ∑ j ∈ s, ∑ i ∈ s,
        a i * a j * star (a k) * star (a l) * val (u i) (u j) (u k) (u l) := by
  simp only [val_eq_expect_val4, val4_sum, Finset.expect_sum_comm, Finset.mul_expect]

omit [DecidableEq α] in

private lemma val_swap_34' (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    val f₁ f₂ f₃ f₄ = val f₁ f₂ f₄ f₃ := by
  simp only [val]
  refine Finset.expect_congr rfl (fun x _ => Finset.expect_congr rfl (fun y _ => ?_))
  let e : (ι → Bool) ≃ (ι → Bool) :=
    Equiv.piCongrRight fun _ => (⟨not, not, Bool.not_not, Bool.not_not⟩ : Bool ≃ Bool)
  refine Fintype.expect_equiv e _ _ (fun b => ?_)
  show _ = f₁ x * f₂ y * star (f₄ (swapL (fun i => !b i) x y)) *
    star (f₃ (swapR (fun i => !b i) x y))
  have h1 : swapL (fun i => !b i) x y = swapR b x y := by
    funext i; cases h : b i <;> simp [swapL, swapR, h]
  have h2 : swapR (fun i => !b i) x y = swapL b x y := by
    funext i; cases h : b i <;> simp [swapL, swapR, h]
  rw [h1, h2]
  ring

omit [Fintype ι] [DecidableEq ι] in

private lemma unique_singleton (j : ι) : Nonempty (Unique ↥({j} : Finset ι)) :=
  ⟨⟨⟨⟨j, by simp⟩⟩, fun a => Subtype.ext (Finset.mem_singleton.1 a.2)⟩⟩

private lemma collA {r : ℕ} (F : Fin r → Fin r → Fin r → Fin r → ℂ) :
    ∑ l, ∑ k, ∑ j, ∑ i, ((if i = k then (1 : ℂ) else 0) * (if j = l then 1 else 0)) * F i j k l =
      ∑ l, ∑ k, F k l k l := by
  simp

private lemma collB {r : ℕ} (F : Fin r → Fin r → Fin r → Fin r → ℂ) :
    ∑ l, ∑ k, ∑ j, ∑ i, ((if i = l then (1 : ℂ) else 0) * (if j = k then 1 else 0)) * F i j k l =
      ∑ l, ∑ k, F l k k l := by
  simp

omit [DecidableEq α] in

private lemma val_singleton_full (j : ι) (f : (ι → α) → ℂ) {r : ℕ} {lam : Fin r → ℝ}
    {g : Fin r → (↥({j} : Finset ι) → α) → ℂ} {h : Fin r → (↥({j} : Finset ι)ᶜ → α) → ℂ}
    (hsvd : IsJSVD ({j} : Finset ι) f r lam g h) :
    (val f f f f).re =
      ∑ l, ∑ k, lam k ^ 2 * lam l ^ 2 * (val (h k) (h l) (h k) (h l)).re := by
  have : Unique ↥({j} : Finset ι) := (unique_singleton j).some
  have hg := hsvd.orth_g
  rw [jsvd_apply hsvd, val_sum]
  simp only [val_prodSplit, val_one_coord, hg]
  have hterm : ∀ (i j k l : Fin r),
      (lam i : ℂ) * (lam j : ℂ) * star (lam k : ℂ) * star (lam l : ℂ) *
        (1 / 2 * (((if i = k then (1 : ℂ) else 0) * if j = l then 1 else 0) +
          (if i = l then 1 else 0) * if j = k then 1 else 0) * val (h i) (h j) (h k) (h l)) =
      (1 / 2 : ℂ) * (((if i = k then (1 : ℂ) else 0) * (if j = l then 1 else 0)) *
        ((lam i : ℂ) * (lam j : ℂ) * star (lam k : ℂ) * star (lam l : ℂ) *
          val (h i) (h j) (h k) (h l))) +
      (1 / 2 : ℂ) * (((if i = l then (1 : ℂ) else 0) * (if j = k then 1 else 0)) *
        ((lam i : ℂ) * (lam j : ℂ) * star (lam k : ℂ) * star (lam l : ℂ) *
          val (h i) (h j) (h k) (h l))) := fun i j k l => by ring
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [collA (fun i j k l => (lam i : ℂ) * (lam j : ℂ) * star (lam k : ℂ) * star (lam l : ℂ) *
          val (h i) (h j) (h k) (h l)),
      collB (fun i j k l => (lam i : ℂ) * (lam j : ℂ) * star (lam k : ℂ) * star (lam l : ℂ) *
          val (h i) (h j) (h k) (h l))]
  have hS : ∀ l k : Fin r, (lam l : ℂ) * (lam k : ℂ) * star (lam k : ℂ) * star (lam l : ℂ) *
      val (h l) (h k) (h k) (h l) =
      ((lam k ^ 2 * lam l ^ 2 : ℝ) : ℂ) * val (h k) (h l) (h k) (h l) := by
    intro l k
    rw [val_swap_34' (h l) (h k) (h k) (h l), val_swap_xy' (h l) (h k) (h l) (h k)]
    simp only [Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  have hS' : ∀ l k : Fin r, (lam k : ℂ) * (lam l : ℂ) * star (lam k : ℂ) * star (lam l : ℂ) *
      val (h k) (h l) (h k) (h l) =
      ((lam k ^ 2 * lam l ^ 2 : ℝ) : ℂ) * val (h k) (h l) (h k) (h l) := by
    intro l k
    simp only [Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  simp only [hS, hS']
  have h2 : ∀ X : ℂ, 1 / 2 * X + 1 / 2 * X = X := fun X => by ring
  rw [h2]
  simp only [Complex.re_sum, Complex.re_ofReal_mul]

private lemma expect4_reverse {P U Q V : Type} [Fintype P] [Fintype U] [Fintype Q] [Fintype V]
    (F : P → U → Q → V → ℂ) :
    𝔼 v, 𝔼 q, 𝔼 u, 𝔼 p, F p u q v = 𝔼 p, 𝔼 u, 𝔼 q, 𝔼 v, F p u q v := by
  calc 𝔼 v, 𝔼 q, 𝔼 u, 𝔼 p, F p u q v
      = 𝔼 v, 𝔼 q, 𝔼 p, 𝔼 u, F p u q v :=
        Finset.expect_congr rfl fun v _ => Finset.expect_congr rfl fun q _ => Finset.expect_comm _ _ _
    _ = 𝔼 v, 𝔼 p, 𝔼 q, 𝔼 u, F p u q v :=
        Finset.expect_congr rfl fun v _ => Finset.expect_comm _ _ _
    _ = 𝔼 v, 𝔼 p, 𝔼 u, 𝔼 q, F p u q v :=
        Finset.expect_congr rfl fun v _ => Finset.expect_congr rfl fun p _ => Finset.expect_comm _ _ _
    _ = 𝔼 p, 𝔼 v, 𝔼 u, 𝔼 q, F p u q v := Finset.expect_comm _ _ _
    _ = 𝔼 p, 𝔼 u, 𝔼 v, 𝔼 q, F p u q v :=
        Finset.expect_congr rfl fun p _ => Finset.expect_comm _ _ _
    _ = 𝔼 p, 𝔼 u, 𝔼 q, 𝔼 v, F p u q v :=
        Finset.expect_congr rfl fun p _ => Finset.expect_congr rfl fun u _ => Finset.expect_comm _ _ _

private lemma expect4_prod {P U Q V : Type} [Fintype P] [Fintype U] [Fintype Q] [Fintype V]
    (A : P → ℂ) (B : U → ℂ) (C : Q → ℂ) (D : V → ℂ) :
    𝔼 p, 𝔼 u, 𝔼 q, 𝔼 v, A p * B u * C q * D v = (𝔼 p, A p) * (𝔼 u, B u) * (𝔼 q, C q) * 𝔼 v, D v := by
  simp only [Finset.expect_mul, Finset.mul_expect]
  exact (expect4_reverse (fun p u q v => A p * B u * C q * D v)).symm

omit [Fintype α] [DecidableEq α] in

private lemma piecewise_glue_left (S : Finset ι) (q : ↥S → α) (u : ↥Sᶜ → α) (p : ↥S → α)
    (v : ↥Sᶜ → α) :
    S.piecewise (glueFree S q v) (glueFree S p u) = glueFree S q u := by
  funext i; by_cases hi : i ∈ S <;> simp [glueFree, hi]

private lemma collC {r : ℕ} (F : Fin r → Fin r → Fin r → Fin r → ℂ) :
    ∑ l, ∑ k, ∑ j, ∑ i, ((if i = l then (1 : ℂ) else 0) * (if i = k then 1 else 0) *
      (if j = k then 1 else 0) * (if j = l then 1 else 0)) * F i j k l = ∑ i, F i i i i := by
  simp

omit [DecidableEq α] in

theorem box_svd_eq_sum_pow4 (S : Finset ι) (f : (ι → α) → ℂ) {r : ℕ} {lam : Fin r → ℝ}
    {g : Fin r → (↥S → α) → ℂ} {h : Fin r → (↥Sᶜ → α) → ℂ}
    (hsvd : IsJSVD S f r lam g h) :
    box S f f f f = ((∑ i, lam i ^ 4 : ℝ) : ℂ) := by
  have hf : ∀ p u, f (glueFree S p u) = ∑ i, (lam i : ℂ) * g i p * h i u :=
    fun p u => hsvd.decomp p u
  have key : ∀ (p q : ↥S → α) (u v : ↥Sᶜ → α),
      (∑ i, (lam i : ℂ) * g i p * h i u) * (∑ j, (lam j : ℂ) * g j q * h j v) *
        star (∑ k, (lam k : ℂ) * g k q * h k u) * star (∑ l, (lam l : ℂ) * g l p * h l v) =
      ∑ l, ∑ k, ∑ j, ∑ i, ((lam i : ℂ) * (lam j : ℂ) * star (lam k : ℂ) * star (lam l : ℂ)) *
        ((g i p * star (g l p)) * (h i u * star (h k u)) * (g j q * star (g k q)) *
          (h j v * star (h l v))) := by
    intro p q u v
    simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  unfold box
  rw [sc_expect_split_two S]
  simp only [piecewise_glue_left, hf, key]
  simp only [Finset.expect_sum_comm]
  have hterm : ∀ l k j i : Fin r,
      (𝔼 p : ↥S → α, 𝔼 u : ↥Sᶜ → α, 𝔼 q : ↥S → α, 𝔼 v : ↥Sᶜ → α,
        ((lam i : ℂ) * (lam j : ℂ) * star (lam k : ℂ) * star (lam l : ℂ)) *
        ((g i p * star (g l p)) * (h i u * star (h k u)) * (g j q * star (g k q)) *
          (h j v * star (h l v)))) =
      ((if i = l then (1 : ℂ) else 0) * (if i = k then 1 else 0) *
        (if j = k then 1 else 0) * (if j = l then 1 else 0)) *
        ((lam i : ℂ) * (lam j : ℂ) * star (lam k : ℂ) * star (lam l : ℂ)) := by
    intro l k j i
    have e1 : (𝔼 p : ↥S → α, g i p * star (g l p)) = if i = l then 1 else 0 := hsvd.orth_g i l
    have e2 : (𝔼 u : ↥Sᶜ → α, h i u * star (h k u)) = if i = k then 1 else 0 := hsvd.orth_h i k
    have e3 : (𝔼 q : ↥S → α, g j q * star (g k q)) = if j = k then 1 else 0 := hsvd.orth_g j k
    have e4 : (𝔼 v : ↥Sᶜ → α, h j v * star (h l v)) = if j = l then 1 else 0 := hsvd.orth_h j l
    have hx : (𝔼 p : ↥S → α, 𝔼 u : ↥Sᶜ → α, 𝔼 q : ↥S → α, 𝔼 v : ↥Sᶜ → α,
        ((g i p * star (g l p)) * (h i u * star (h k u)) * (g j q * star (g k q)) *
          (h j v * star (h l v)))) =
        (if i = l then 1 else 0) * (if i = k then 1 else 0) * (if j = k then 1 else 0) *
          (if j = l then 1 else 0) := by
      rw [expect4_prod (fun p => g i p * star (g l p)) (fun u => h i u * star (h k u))
        (fun q => g j q * star (g k q)) (fun v => h j v * star (h l v)), e1, e2, e3, e4]
    calc (𝔼 p : ↥S → α, 𝔼 u : ↥Sᶜ → α, 𝔼 q : ↥S → α, 𝔼 v : ↥Sᶜ → α,
        ((lam i : ℂ) * (lam j : ℂ) * star (lam k : ℂ) * star (lam l : ℂ)) *
        ((g i p * star (g l p)) * (h i u * star (h k u)) * (g j q * star (g k q)) *
          (h j v * star (h l v))))
        = ((lam i : ℂ) * (lam j : ℂ) * star (lam k : ℂ) * star (lam l : ℂ)) *
          (𝔼 p : ↥S → α, 𝔼 u : ↥Sᶜ → α, 𝔼 q : ↥S → α, 𝔼 v : ↥Sᶜ → α,
        ((g i p * star (g l p)) * (h i u * star (h k u)) * (g j q * star (g k q)) *
          (h j v * star (h l v)))) := by simp only [Finset.mul_expect]
      _ = _ := by rw [hx]; ring
  simp only [hterm]
  rw [collC (fun i j k l => (lam i : ℂ) * (lam j : ℂ) * star (lam k : ℂ) * star (lam l : ℂ))]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

private lemma sum_pair {r : ℕ} (s : Finset (Fin r)) (a : Fin r → ℝ) :
    ∑ l ∈ s, ∑ k ∈ s, ((2 / 3) * (a k * a l) + (if k = l then (1 / 3) * (a k * a k) else 0)) =
      (2 / 3) * (∑ i ∈ s, a i) ^ 2 + (1 / 3) * ∑ i ∈ s, a i ^ 2 := by
  have h1 : ∑ l ∈ s, ∑ k ∈ s, a k * a l = (∑ i ∈ s, a i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.sum_comm]
  have h2 : ∑ l ∈ s, ∑ k ∈ s, (if k = l then (1 / 3) * (a k * a k) else 0) =
      (1 / 3) * ∑ i ∈ s, a i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.sum_ite_eq']
    simp [hl, sq]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1, h2]

private lemma sum_bound_full {r : ℕ} (a : Fin r → ℝ) (ha : ∀ i, 0 ≤ a i) (w : Fin r → Fin r → ℝ)
    (hoff : ∀ k l, k ≠ l → w k l ≤ 2 / 3) (hdiag : ∀ k, w k k ≤ 1) :
    ∑ l, ∑ k, a k * a l * w k l ≤ (2 / 3) * (∑ i, a i) ^ 2 + (1 / 3) * ∑ i, a i ^ 2 := by
  have pt : ∀ k l, a k * a l * w k l ≤
      (2 / 3) * (a k * a l) + (if k = l then (1 / 3) * (a k * a k) else 0) := by
    intro k l
    by_cases h : k = l
    · subst h
      have := mul_nonneg (ha k) (ha k)
      simp only [ite_true]
      nlinarith [hdiag k]
    · simp only [h, ite_false, add_zero]
      have := mul_nonneg (ha k) (ha l)
      nlinarith [hoff k l h]
  calc ∑ l, ∑ k, a k * a l * w k l
      ≤ ∑ l, ∑ k, ((2 / 3) * (a k * a l) + (if k = l then (1 / 3) * (a k * a k) else 0)) :=
        Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ => pt k l
    _ = (2 / 3) * (∑ i, a i) ^ 2 + (1 / 3) * ∑ i, a i ^ 2 := sum_pair _ a

private lemma sum_bound {r : ℕ} (a : Fin r → ℝ) (ha : ∀ i, 0 ≤ a i) (w : Fin r → Fin r → ℝ)
    (hoff : ∀ k l, k ≠ l → w k l ≤ 2 / 3) (hdiag : ∀ k, w k k ≤ 1) (i₀ : Fin r) :
    ∑ l, ∑ k, a k * a l * w k l ≤
      a i₀ ^ 2 * w i₀ i₀ + (4 / 3) * a i₀ * (∑ i ∈ Finset.univ.erase i₀, a i) +
        (2 / 3) * (∑ i ∈ Finset.univ.erase i₀, a i) ^ 2 +
        (1 / 3) * ∑ i ∈ Finset.univ.erase i₀, a i ^ 2 := by
  set R := (Finset.univ : Finset (Fin r)).erase i₀ with hR
  have hmem : ∀ k ∈ R, k ≠ i₀ := fun k hk => Finset.ne_of_mem_erase hk
  have e1 : ∑ l, ∑ k, a k * a l * w k l =
      (a i₀ * a i₀ * w i₀ i₀ + ∑ k ∈ R, a k * a i₀ * w k i₀) +
        ∑ l ∈ R, (a i₀ * a l * w i₀ l + ∑ k ∈ R, a k * a l * w k l) := by
    have h1 : ∀ l : Fin r, ∑ k, a k * a l * w k l =
        a i₀ * a l * w i₀ l + ∑ k ∈ R, a k * a l * w k l := fun l =>
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
    simp only [h1]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
  have b2 : ∑ k ∈ R, a k * a i₀ * w k i₀ ≤ ∑ k ∈ R, (2 / 3) * a i₀ * a k := by
    refine Finset.sum_le_sum fun k hk => ?_
    have := mul_nonneg (ha k) (ha i₀)
    nlinarith [hoff k i₀ (hmem k hk)]
  have b3 : ∑ l ∈ R, a i₀ * a l * w i₀ l ≤ ∑ l ∈ R, (2 / 3) * a i₀ * a l := by
    refine Finset.sum_le_sum fun l hl => ?_
    have := mul_nonneg (ha i₀) (ha l)
    nlinarith [hoff i₀ l (hmem l hl).symm]
  have pt : ∀ k l, a k * a l * w k l ≤
      (2 / 3) * (a k * a l) + (if k = l then (1 / 3) * (a k * a k) else 0) := by
    intro k l
    by_cases h : k = l
    · subst h
      have := mul_nonneg (ha k) (ha k)
      simp only [ite_true]
      nlinarith [hdiag k]
    · simp only [h, ite_false, add_zero]
      have := mul_nonneg (ha k) (ha l)
      nlinarith [hoff k l h]
  have b4 : ∑ l ∈ R, ∑ k ∈ R, a k * a l * w k l ≤
      (2 / 3) * (∑ i ∈ R, a i) ^ 2 + (1 / 3) * ∑ i ∈ R, a i ^ 2 := by
    calc ∑ l ∈ R, ∑ k ∈ R, a k * a l * w k l
        ≤ ∑ l ∈ R, ∑ k ∈ R, ((2 / 3) * (a k * a l) + (if k = l then (1 / 3) * (a k * a k) else 0)) :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ => pt k l
      _ = (2 / 3) * (∑ i ∈ R, a i) ^ 2 + (1 / 3) * ∑ i ∈ R, a i ^ 2 := sum_pair _ a
  rw [e1, Finset.sum_add_distrib]
  have c1 : ∑ k ∈ R, (2 / 3) * a i₀ * a k = (2 / 3) * a i₀ * ∑ k ∈ R, a k := by
    rw [Finset.mul_sum]
  have c2 : ∑ l ∈ R, (2 / 3) * a i₀ * a l = (2 / 3) * a i₀ * ∑ k ∈ R, a k := by
    rw [Finset.mul_sum]
  nlinarith [b2, b3, b4, c1, c2]

private lemma aux_ineq (ε a v s Q : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 20) (ha1 : 1 - 3 * ε ≤ a)
    (ha : a ≤ 1) (hs0 : 0 ≤ s) (hsa : a + s ≤ 1) (_hQ0 : 0 ≤ Q) (hQ : Q ≤ s ^ 2)
    (hmain : 1 - ε ≤ a ^ 2 * v + (4 / 3) * a * s + (2 / 3) * s ^ 2 + (1 / 3) * Q) :
    (1 - ε) * (1 + (1 / 4) * (1 - a)) ≤ v := by
  have hδ0 : 0 ≤ 1 - a := by linarith
  have hδ : 1 - a ≤ 3 * ε := by linarith
  have hsd : s ≤ 1 - a := by linarith
  have ha0 : 0 < a := by linarith
  have h1 : a ^ 2 * v ≥ 1 - ε - (4 / 3) * a * (1 - a) - (1 - a) ^ 2 := by
    have : s ^ 2 ≤ (1 - a) ^ 2 := pow_le_pow_left₀ hs0 hsd 2
    have : a * s ≤ a * (1 - a) := mul_le_mul_of_nonneg_left hsd ha0.le
    nlinarith
  have h2 : (1 - ε) * (1 + (1 / 4) * (1 - a)) * a ^ 2 ≤
      1 - ε - (4 / 3) * a * (1 - a) - (1 - a) ^ 2 := by
    set d := 1 - a with hd
    have had : a = 1 - d := by rw [hd]; ring
    rw [had]
    have hu : 19 / 20 ≤ 1 - ε := by linarith
    have hd15 : d ≤ 3 / 20 := by linarith
    have hP : (4 / 3 : ℝ) ≤ (1 - ε) * (7 / 4 - d / 2 - d ^ 2 / 4) := by
      have : (1 : ℝ) + 2 / 3 ≤ 7 / 4 - d / 2 - d ^ 2 / 4 := by nlinarith
      nlinarith
    have hq : d * (4 / 3) ≤ d * ((1 - ε) * (7 / 4 - d / 2 - d ^ 2 / 4)) :=
      mul_le_mul_of_nonneg_left hP hδ0
    nlinarith [hq, mul_nonneg hδ0 hδ0, mul_nonneg (mul_nonneg hδ0 hδ0) hδ0]
  have ha2 : 0 < a ^ 2 := by positivity
  by_contra hcon
  rw [not_le] at hcon
  have := mul_lt_mul_of_pos_right hcon ha2
  linarith

omit [DecidableEq α] in

private lemma l2sq_eq_one_of_uinner {ι' : Type} [Fintype ι'] [DecidableEq ι'] (u : (ι' → α) → ℂ)
    (hu : uinner u u = 1) : l2sq u = 1 := by
  have : ((l2sq u : ℝ) : ℂ) = 1 := by
    rw [← hu]
    simp only [l2sq, Complex.ofReal_expect, uinner]
    refine Finset.expect_congr rfl fun t _ => ?_
    rw [Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  exact_mod_cast this

private lemma val_re_le_of_l2sq {ι' : Type} [Fintype ι'] [DecidableEq ι'] (u : (ι' → α) → ℂ)
    (hu : l2sq u = 1) : (val u u u u).re ≤ 1 := by
  have := norm_val_le u u u u
  rw [hu] at this
  simp only [Real.sqrt_one, mul_one] at this
  exact (Complex.re_le_norm _).trans this

theorem swap99induct (j : ι) (f : (ι → α) → ℂ) {r : ℕ} {lam : Fin r → ℝ}
    {g : Fin r → (↥({j} : Finset ι) → α) → ℂ} {h : Fin r → (↥({j} : Finset ι)ᶜ → α) → ℂ}
    (hsvd : IsJSVD ({j} : Finset ι) f r lam g h) (hr : 0 < r) {ε : ℝ} (hε : ε ≤ 1 / 20)
    (hf : l2sq f ≤ 1) (hv : (val f f f f).re = 1 - ε) :
    1 - 3 * ε ≤ lam ⟨0, hr⟩ ^ 2 ∧
      (1 - ε) * (1 + (1 / 4) * (1 - lam ⟨0, hr⟩ ^ 2)) ≤
        (val (h ⟨0, hr⟩) (h ⟨0, hr⟩) (h ⟨0, hr⟩) (h ⟨0, hr⟩)).re := by
  have hE : 1 - ε = ∑ l, ∑ k, (lam k ^ 2) * (lam l ^ 2) * (val (h k) (h l) (h k) (h l)).re := by
    rw [← hv, val_singleton_full j f hsvd]
  have hn : ∀ i, l2sq (h i) = 1 := fun i =>
    l2sq_eq_one_of_uinner _ (by rw [hsvd.orth_h]; simp)
  have hoff : ∀ k l : Fin r, k ≠ l → (val (h k) (h l) (h k) (h l)).re ≤ 2 / 3 := by
    intro k l hkl
    refine val_orthonormal_le (h k) (h l) ?_ (hn k) (hn l)
    have := hsvd.orth_h k l
    simpa [uinner, hkl] using this
  have hdiag : ∀ k : Fin r, (val (h k) (h k) (h k) (h k)).re ≤ 1 := fun k =>
    val_re_le_of_l2sq _ (hn k)
  have hsum : ∑ i, lam i ^ 2 = l2sq f := by rw [hsvd.sum_sq_lam, matL2sq_jMatrix]
  have ha0 : ∀ i, 0 ≤ lam i ^ 2 := fun i => sq_nonneg _
  have hfull := sum_bound_full (fun i => lam i ^ 2) ha0 (fun k l => (val (h k) (h l) (h k) (h l)).re)
    hoff hdiag
  try simp only at hfull
  rw [← hE] at hfull
  set σ := ∑ i, lam i ^ 2 with hσ
  have hσ1 : σ ≤ 1 := by rw [hsum]; exact hf
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun i _ => ha0 i
  have hle0 : ∀ i, lam i ^ 2 ≤ lam ⟨0, hr⟩ ^ 2 := fun i =>
    pow_le_pow_left₀ (hsvd.pos i).le (hsvd.antitone (Nat.zero_le _ : (⟨0, hr⟩ : Fin r) ≤ i)) 2
  have hQ : ∑ i, (lam i ^ 2) ^ 2 ≤ lam ⟨0, hr⟩ ^ 2 * σ := by
    rw [hσ, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      have := hle0 i
      nlinarith [ha0 i]
  have hQ1 : ∑ i, (lam i ^ 2) ^ 2 ≤ 1 := by
    have : lam ⟨0, hr⟩ ^ 2 ≤ σ := Finset.single_le_sum (f := fun i => lam i ^ 2)
      (fun i _ => ha0 i) (Finset.mem_univ _)
    nlinarith [ha0 ⟨0, hr⟩]
  have hε0 : 0 ≤ ε := by nlinarith
  have hb1 : 1 - 3 * ε ≤ lam ⟨0, hr⟩ ^ 2 := by nlinarith [ha0 ⟨0, hr⟩]
  refine ⟨hb1, ?_⟩
  have hb := sum_bound (fun i => lam i ^ 2) ha0 (fun k l => (val (h k) (h l) (h k) (h l)).re)
    hoff hdiag ⟨0, hr⟩
  try simp only at hb
  rw [← hE] at hb
  set s := ∑ i ∈ Finset.univ.erase (⟨0, hr⟩ : Fin r), lam i ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => ha0 i
  have hsa : lam ⟨0, hr⟩ ^ 2 + s ≤ 1 := by
    have := Finset.add_sum_erase Finset.univ (fun i => lam i ^ 2) (Finset.mem_univ (⟨0, hr⟩ : Fin r))
    try simp only at this
    linarith
  have hQ'0 : 0 ≤ ∑ i ∈ Finset.univ.erase (⟨0, hr⟩ : Fin r), (lam i ^ 2) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hQ' : ∑ i ∈ Finset.univ.erase (⟨0, hr⟩ : Fin r), (lam i ^ 2) ^ 2 ≤ s ^ 2 := by
    rw [sq, hs, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have : lam i ^ 2 ≤ s := Finset.single_le_sum (f := fun i => lam i ^ 2)
      (fun i _ => ha0 i) hi
    nlinarith [ha0 i]
  exact aux_ineq ε (lam ⟨0, hr⟩ ^ 2) _ s _ hε0 (by linarith) hb1 (by linarith) hs0 hsa hQ'0 hQ' hb

private lemma aux9 (c ε c' x : ℝ) (hεc : ε ≤ c) (hc : c ≤ 1 / 20) (_hε0 : 0 ≤ ε) (hx : 0 < x)
    (hA : 1 - 3 * ε ≤ x ^ 2) (hA1 : x ^ 2 ≤ 1) (hc'nn : 0 ≤ c')
    (hc' : c' ≤ ε - (1 / 4) * (1 - x ^ 2) * (1 - ε)) (hc'0 : c' ≤ 1 / 20) :
    1 - 3 * c ≤ x * (1 - 3 * c') := by
  have hx1 : x ≤ 1 := by nlinarith
  have hd0 : 0 ≤ 1 - x ^ 2 := by linarith
  have hd1 : 1 - x ^ 2 ≤ 3 * ε := by linarith
  have hlow : 1 - (3 / 5) * (1 - x ^ 2) ≤ x := by
    by_contra hcon
    rw [not_le] at hcon
    have hp : 0 < 1 - (3 / 5) * (1 - x ^ 2) := by nlinarith
    have : x ^ 2 < (1 - (3 / 5) * (1 - x ^ 2)) ^ 2 := by nlinarith
    nlinarith
  have h13 : 0 ≤ 1 - 3 * c' := by linarith
  have h1 := mul_le_mul_of_nonneg_right hlow h13
  have h2 : (1 / 4) * (1 - x ^ 2) * (1 - ε) ≥ (19 / 80) * (1 - x ^ 2) := by
    nlinarith [mul_nonneg hd0 (by linarith : (0:ℝ) ≤ 1 - ε - 19 / 20)]
  nlinarith [mul_nonneg hd0 hc'nn]

private lemma prod_split_coord (j : ι) {M : Type*} [CommMonoid M] (F : ι → M) :
    ∏ i, F i = F j * ∏ i : ↥(({j} : Finset ι)ᶜ), F i := by
  rw [Finset.prod_coe_sort (({j} : Finset ι)ᶜ) F, Finset.compl_singleton,
    Finset.mul_prod_erase _ _ (Finset.mem_univ j)]

private lemma swapNine_base (hι : IsEmpty ι) (f : (ι → α) → ℂ) (c : ℝ) (hf : l2sq f ≤ 1)
    (hv : 1 - c ≤ (val f f f f).re) :
    ∃ P : ι → α → ℂ, (∀ i, 𝔼 a : α, ‖P i a‖ ^ 2 = 1) ∧
      1 - 3 * c ≤ ‖𝔼 x : ι → α, f x * star (∏ i, P i (x i))‖ := by
  refine ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, ?_⟩
  have hU : Unique (ι → α) := Pi.uniqueOfIsEmpty _
  have hL : l2sq f = ‖f default‖ ^ 2 := by
    simp [l2sq, Finset.expect_eq_sum_div_card]
  have hval := norm_val_le f f f f
  have hre : (val f f f f).re ≤ l2sq f ^ 2 := by
    refine (Complex.re_le_norm _).trans (hval.trans ?_)
    have h0 := l2sq_nonneg f
    have : Real.sqrt (l2sq f) * Real.sqrt (l2sq f) = l2sq f := Real.mul_self_sqrt h0
    refine le_of_eq ?_
    calc _ = (Real.sqrt (l2sq f) * Real.sqrt (l2sq f)) * (Real.sqrt (l2sq f) * Real.sqrt (l2sq f)) := by ring
      _ = l2sq f ^ 2 := by rw [this]; ring
  have hE : (𝔼 x : ι → α, f x * star (∏ i, (fun i => (isEmptyElim i : α → ℂ)) i (x i))) = f default := by
    simp [Finset.expect_eq_sum_div_card]
  rw [hE]
  have h0 := l2sq_nonneg f
  have hn0 : 0 ≤ ‖f default‖ := norm_nonneg _
  rw [hL] at hf hre
  nlinarith [sq_nonneg (‖f default‖ - 1), sq_nonneg (‖f default‖ ^ 2 - 1)]

private lemma val_re_le_l2sq_sq {ι' : Type} [Fintype ι'] [DecidableEq ι'] (u : (ι' → α) → ℂ) :
    (val u u u u).re ≤ l2sq u ^ 2 := by
  have hval := norm_val_le u u u u
  refine (Complex.re_le_norm _).trans (hval.trans ?_)
  have h0 := l2sq_nonneg u
  have : Real.sqrt (l2sq u) * Real.sqrt (l2sq u) = l2sq u := Real.mul_self_sqrt h0
  refine le_of_eq ?_
  calc _ = (Real.sqrt (l2sq u) * Real.sqrt (l2sq u)) * (Real.sqrt (l2sq u) * Real.sqrt (l2sq u)) := by
        ring
    _ = l2sq u ^ 2 := by rw [this]; ring

private lemma swapNine_step (j : ι) (f : (ι → α) → ℂ) (c : ℝ) (hc : c ≤ 1 / 20)
    (hf : l2sq f ≤ 1) (hv : 1 - c ≤ (val f f f f).re)
    (ih : ∀ (f' : (↥(({j} : Finset ι)ᶜ) → α) → ℂ) (c' : ℝ), c' ≤ 1 / 20 → l2sq f' ≤ 1 →
      1 - c' ≤ (val f' f' f' f').re →
      ∃ P' : ↥(({j} : Finset ι)ᶜ) → α → ℂ, (∀ i, 𝔼 a : α, ‖P' i a‖ ^ 2 = 1) ∧
        1 - 3 * c' ≤ ‖𝔼 x : ↥(({j} : Finset ι)ᶜ) → α, f' x * star (∏ i, P' i (x i))‖) :
    ∃ P : ι → α → ℂ, (∀ i, 𝔼 a : α, ‖P i a‖ ^ 2 = 1) ∧
      1 - 3 * c ≤ ‖𝔼 x : ι → α, f x * star (∏ i, P i (x i))‖ := by
  have hU : Unique ↥({j} : Finset ι) := (unique_singleton j).some
  obtain ⟨r, lam, g, h, hsvd⟩ := jsvd_exists ({j} : Finset ι) f
  have hvle : (val f f f f).re ≤ 1 := by
    have := val_re_le_l2sq_sq f
    nlinarith [l2sq_nonneg f]
  have hε0 : 0 ≤ c := by linarith
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      have := val_singleton_full j f hsvd
      simp at this
      linarith
    · exact h0
  set ε := 1 - (val f f f f).re with hε
  have hεc : ε ≤ c := by linarith
  have hε0' : 0 ≤ ε := by linarith
  have hv' : (val f f f f).re = 1 - ε := by rw [hε]; ring
  obtain ⟨b1, b2⟩ := swap99induct j f hsvd hr (by linarith) hf hv'
  have hn0 : l2sq (h ⟨0, hr⟩) = 1 :=
    l2sq_eq_one_of_uinner _ (by rw [hsvd.orth_h]; simp)
  have hg0 : l2sq (g ⟨0, hr⟩) = 1 :=
    l2sq_eq_one_of_uinner _ (by rw [hsvd.orth_g]; simp)
  have hlam0 : 0 < lam ⟨0, hr⟩ := hsvd.pos _
  have hlam1 : lam ⟨0, hr⟩ ^ 2 ≤ 1 := by
    have hsum : ∑ i, lam i ^ 2 = l2sq f := by rw [hsvd.sum_sq_lam, matL2sq_jMatrix]
    have : lam ⟨0, hr⟩ ^ 2 ≤ ∑ i, lam i ^ 2 := Finset.single_le_sum (f := fun i => lam i ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ _)
    linarith
  have hvh : (val (h ⟨0, hr⟩) (h ⟨0, hr⟩) (h ⟨0, hr⟩) (h ⟨0, hr⟩)).re ≤ 1 :=
    val_re_le_of_l2sq _ hn0
  obtain ⟨P', hP'n, hP'c⟩ := ih (h ⟨0, hr⟩) (1 - (val (h ⟨0, hr⟩) (h ⟨0, hr⟩) (h ⟨0, hr⟩)
    (h ⟨0, hr⟩)).re) (by nlinarith) hn0.le (by linarith)
  have hmem : ∀ i : ι, i ≠ j → i ∈ (({j} : Finset ι)ᶜ) := fun i hi => by simpa using hi
  let P : ι → α → ℂ := fun i a =>
    if hi : i = j then g ⟨0, hr⟩ (fun _ => a) else P' ⟨i, hmem i hi⟩ a
  refine ⟨P, ?_, ?_⟩
  · intro i
    by_cases hi : i = j
    · simp only [P, hi, ↓reduceDIte]
      have e := Fintype.expect_equiv (Equiv.funUnique ↥({j} : Finset ι) α).symm
        (fun a : α => ‖g ⟨0, hr⟩ (fun _ => a)‖ ^ 2) (fun u => ‖g ⟨0, hr⟩ u‖ ^ 2) (fun a => rfl)
      rw [e]
      exact hg0
    · simp only [P, hi, ↓reduceDIte]
      exact hP'n _
  · have hprod : ∀ (u : ↥({j} : Finset ι) → α) (v : ↥(({j} : Finset ι)ᶜ) → α),
        ∏ i, P i (glueFree ({j} : Finset ι) u v i) =
          g ⟨0, hr⟩ u * ∏ i', P' i' (v i') := by
      intro u v
      rw [prod_split_coord j (fun i => P i (glueFree ({j} : Finset ι) u v i))]
      congr 1
      · simp only [P, ↓reduceDIte]
        have : (fun _ : ↥({j} : Finset ι) => glueFree ({j} : Finset ι) u v j) = u := by
          funext i
          simp only [glueFree, Finset.mem_singleton_self, ↓reduceDIte]
          exact congrArg u (Subsingleton.elim _ _)
        rw [this]
      · refine Finset.prod_congr rfl fun i' _ => ?_
        have hne : (i' : ι) ≠ j := by
          have := i'.2
          rw [Finset.mem_compl, Finset.mem_singleton] at this
          exact this
        simp only [P, hne, ↓reduceDIte]
        have : glueFree ({j} : Finset ι) u v (i' : ι) = v i' := by
          simp only [glueFree, Finset.mem_singleton, hne, ↓reduceDIte]
        rw [this]
    have hexp : (𝔼 x : ι → α, f x * star (∏ i, P i (x i))) = (lam ⟨0, hr⟩ : ℂ) *
        𝔼 v : ↥(({j} : Finset ι)ᶜ) → α, h ⟨0, hr⟩ v * star (∏ i', P' i' (v i')) := by
      rw [sc_expect_split ({j} : Finset ι)]
      have hpt : ∀ u v, f (glueFree ({j} : Finset ι) u v) *
          star (∏ i, P i (glueFree ({j} : Finset ι) u v i)) =
          ∑ k, (lam k : ℂ) * ((g k u * star (g ⟨0, hr⟩ u)) *
            (h k v * star (∏ i', P' i' (v i')))) := by
        intro u v
        rw [hprod]
        have e : f (glueFree ({j} : Finset ι) u v) = ∑ k, (lam k : ℂ) * g k u * h k v :=
          hsvd.decomp u v
        rw [e, star_mul', Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
      simp only [hpt]
      simp only [Finset.expect_sum_comm]
      have hk : ∀ k : Fin r, (𝔼 u : ↥({j} : Finset ι) → α, 𝔼 v : ↥(({j} : Finset ι)ᶜ) → α,
          (lam k : ℂ) * ((g k u * star (g ⟨0, hr⟩ u)) *
            (h k v * star (∏ i', P' i' (v i'))))) =
          (lam k : ℂ) * ((if k = ⟨0, hr⟩ then (1 : ℂ) else 0) *
            𝔼 v : ↥(({j} : Finset ι)ᶜ) → α, h k v * star (∏ i', P' i' (v i'))) := by
        intro k
        have e : (𝔼 u : ↥({j} : Finset ι) → α, g k u * star (g ⟨0, hr⟩ u)) =
            if k = ⟨0, hr⟩ then 1 else 0 := hsvd.orth_g k ⟨0, hr⟩
        rw [← e]
        simp only [← Finset.mul_expect, ← Finset.expect_mul]
      simp only [hk]
      simp [mul_ite, Finset.sum_ite_eq']
    rw [hexp, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0.le]
    have hc' : 1 - (val (h ⟨0, hr⟩) (h ⟨0, hr⟩) (h ⟨0, hr⟩) (h ⟨0, hr⟩)).re ≤
        ε - (1 / 4) * (1 - lam ⟨0, hr⟩ ^ 2) * (1 - ε) := by nlinarith [b2]
    have hd0 : (0 : ℝ) ≤ 1 - lam ⟨0, hr⟩ ^ 2 := by linarith
    have hd1 : (0 : ℝ) ≤ 1 - ε := by linarith
    have hprod0 := mul_nonneg hd0 hd1
    have hc'0 : 1 - (val (h ⟨0, hr⟩) (h ⟨0, hr⟩) (h ⟨0, hr⟩) (h ⟨0, hr⟩)).re ≤ 1 / 20 := by
      nlinarith
    have key := aux9 c ε _ (lam ⟨0, hr⟩) hεc hc hε0' hlam0 b1 hlam1 (by linarith) hc' hc'0
    exact key.trans (mul_le_mul_of_nonneg_left hP'c hlam0.le)

private lemma swapNine_aux (n : ℕ) : ∀ (κ : Type) [Fintype κ] [DecidableEq κ],
    Fintype.card κ = n → ∀ (f : (κ → α) → ℂ) (c : ℝ), c ≤ 1 / 20 → l2sq f ≤ 1 →
      1 - c ≤ (val f f f f).re →
      ∃ P : κ → α → ℂ, (∀ i, 𝔼 a : α, ‖P i a‖ ^ 2 = 1) ∧
        1 - 3 * c ≤ ‖𝔼 x : κ → α, f x * star (∏ i, P i (x i))‖ := by
  induction n with
  | zero =>
    intro κ _ _ hcard f c _ hf hv
    have : IsEmpty κ := Fintype.card_eq_zero_iff.1 hcard
    exact swapNine_base this f c hf hv
  | succ n ih =>
    intro κ _ _ hcard f c hc hf hv
    obtain ⟨j⟩ := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card κ)
    refine swapNine_step j f c hc hf hv (fun f' c' hc' hf' hv' => ?_)
    refine ih (↥(({j} : Finset κ)ᶜ)) ?_ f' c' hc' hf' hv'
    rw [Fintype.card_coe, Finset.card_compl, Finset.card_singleton]
    omega

theorem swapNine (f : (ι → α) → ℂ) {c : ℝ} (hc : c ≤ 1 / 20) (hf : l2sq f ≤ 1)
    (hv : 1 - c ≤ (val f f f f).re) :
    ∃ P : ι → α → ℂ, (∀ i, 𝔼 a : α, ‖P i a‖ ^ 2 = 1) ∧
      1 - 3 * c ≤ ‖𝔼 x : ι → α, f x * star (∏ i, P i (x i))‖ :=
  swapNine_aux _ ι rfl f c hc hf hv

end SwapSvdCalc

end TrackB

end RestrictedPolynomials

end

end


section

/- RestrictedPolynomials.TrackB.SwapIterScheme -/
section

open Finset

open scoped BigOperators NNRat

noncomputable section

namespace RestrictedPolynomials

namespace TrackB

section SwapIter

variable {α : Type} [Fintype α] [DecidableEq α] {ι : Type} [Fintype ι] [DecidableEq ι]


structure SwapIterState (ι α : Type) where
  R : Finset ι
  S : Finset ι
  z : ι → α


abbrev SwapCoins (ι α : Type) : Type := (ι → Bool) × (ι → α)


def swapIterFun (f : (ι → α) → ℂ) (R : Finset ι) (z : ι → α) : (ι → α) → ℂ :=
  fun x => f (fun i => if i ∈ R then x i else z i)


def swapIterInit (c : SwapCoins ι α) : SwapIterState ι α :=
  ⟨Finset.univ, Finset.univ.filter fun i => c.1 i = true, c.2⟩


def swapIterStep (st : SwapIterState ι α) (c : SwapCoins ι α) : SwapIterState ι α :=
  ⟨(st.S.filter fun i => c.1 i = true) ∪ ((st.R \ st.S).filter fun i => c.1 i = false),
    st.S.filter fun i => c.1 i = true,
    fun i => if i ∈ st.R \ ((st.S.filter fun i => c.1 i = true) ∪
      ((st.R \ st.S).filter fun i => c.1 i = false)) then c.2 i else st.z i⟩


def swapIterRun {K : ℕ} (c₀ : SwapCoins ι α) (ω : Fin K → SwapCoins ι α) :
    ℕ → SwapIterState ι α
  | 0 => swapIterInit c₀
  | t + 1 => if h : t < K then swapIterStep (swapIterRun c₀ ω t) (ω ⟨t, h⟩)
      else swapIterRun c₀ ω t

omit [Fintype α] [DecidableEq α] in

theorem swapIterRun_S_subset {K : ℕ} (c₀ : SwapCoins ι α) (ω : Fin K → SwapCoins ι α) (t : ℕ) :
    (swapIterRun c₀ ω t).S ⊆ (swapIterRun c₀ ω t).R := by
  induction t with
  | zero => intro i hi; simp [swapIterRun, swapIterInit] at hi ⊢
  | succ t ih =>
    simp only [swapIterRun]
    split_ifs with h
    · exact Finset.subset_union_left
    · exact ih


def swapIterF (f : (ι → α) → ℂ) (st : SwapIterState ι α) : (ι → α) → ℂ :=
  swapIterFun f st.R st.z


def swapIterDelta (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ) (st : SwapIterState ι α)
    (t : ℕ) : (ι → α) → ℂ :=
  fun x => swapIterF f st x - ((sel st.S (swapIterF f st)).trunc t) x


def swapIterPhi (C : ℝ) (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ) (st : SwapIterState ι α)
    (t : ℕ) : ℝ :=
  (C * ((val (swapIterF f st) (swapIterF f st) (swapIterF f st) (swapIterF f st)).re) ^ (1 / 2 : ℝ) -
    l2sq (swapIterDelta sel f st t)) / l2sq (swapIterF f st)


def swapIterNV (f : (ι → α) → ℂ) (st : SwapIterState ι α) : ℝ :=
  ((val (swapIterF f st) (swapIterF f st) (swapIterF f st) (swapIterF f st)).re) ^ (1 / 2 : ℝ) /
    l2sq (swapIterF f st)


def swapIterStopped (γ : ℝ) (T : ℕ) (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ)
    (st : SwapIterState ι α) (t : ℕ) : Prop :=
  ((val (swapIterDelta sel f st t) (swapIterDelta sel f st t) (swapIterDelta sel f st t)
    (swapIterDelta sel f st t)).re) ^ (1 / 2 : ℝ) < γ * l2sq (swapIterF f st) ∨ T ≤ t


def swapIterTau (γ : ℝ) (T : ℕ) (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ) {K : ℕ}
    (c₀ : SwapCoins ι α) (ω : Fin K → SwapCoins ι α) : ℕ :=
  sInf {t | swapIterStopped γ T sel f (swapIterRun c₀ ω t) t}

omit [Fintype α] [DecidableEq α] [Fintype ι] in


theorem swapIterF_step (f : (ι → α) → ℂ) (st : SwapIterState ι α) (hSR : st.S ⊆ st.R)
    (c : SwapCoins ι α) :
    swapIterF f (swapIterStep st c) =
      fun x => swapIterF f st (fun i => if i ∈ st.R \ (swapIterStep st c).R then c.2 i else x i) := by
  funext x
  simp only [swapIterF, swapIterFun]
  congr 1
  funext i
  have hSRi := @hSR i
  by_cases hR : i ∈ st.R <;> by_cases hS : i ∈ st.S <;> cases hc : c.1 i <;>
    simp_all [swapIterStep]


def swapIterPart (st : SwapIterState ι α) (c : SwapCoins ι α) : Finset ι :=
  st.R.filter fun i => c.1 i = true

private lemma ey_normsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma ey_uinner_symm {T : Type*} [Fintype T] (u v : T → ℂ) :
    uinner v u = star (uinner u v) := by
  unfold uinner
  rw [star_expect]
  refine Finset.expect_congr rfl fun s _ => ?_
  rw [star_mul', star_star, mul_comm]


private lemma ey_identity {T κ : Type*} [Fintype T] [Fintype κ] [DecidableEq κ]
    (e : κ → T → ℂ) (he : ∀ i j, uinner (e i) (e j) = if i = j then 1 else 0)
    (v : T → ℂ) (d : κ → ℂ) :
    𝔼 u, ‖v u - ∑ j, d j * e j u‖ ^ 2 =
      𝔼 u, ‖v u‖ ^ 2 - ∑ j, ‖uinner v (e j)‖ ^ 2 + ∑ j, ‖d j - uinner v (e j)‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_expect, Complex.ofReal_sum,
    ey_normsq]
  have key : ∀ u, (v u - ∑ j, d j * e j u) * star (v u - ∑ j, d j * e j u) =
      v u * star (v u) - ∑ k, star (d k) * (v u * star (e k u)) -
        ∑ j, d j * (e j u * star (v u)) +
        ∑ j, ∑ k, (d j * star (d k)) * (e j u * star (e k u)) := by
    intro u
    have h1 : v u * star (∑ k, d k * e k u) = ∑ k, star (d k) * (v u * star (e k u)) := by
      rw [star_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [star_mul']; ring
    have h2 : (∑ j, d j * e j u) * star (v u) = ∑ j, d j * (e j u * star (v u)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h3 : (∑ j, d j * e j u) * star (∑ k, d k * e k u) =
        ∑ j, ∑ k, (d j * star (d k)) * (e j u * star (e k u)) := by
      rw [star_sum, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        rw [star_mul']; ring
    rw [star_sub, sub_mul, mul_sub, mul_sub, h1, h2, h3]
    ring
  simp only [key]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, Finset.expect_sub_distrib]
  simp only [Finset.expect_sum_comm, ← Finset.mul_expect]
  have hu : ∀ k, (𝔼 u, v u * star (e k u)) = uinner v (e k) := fun k => rfl
  have hu' : ∀ j, (𝔼 u, e j u * star (v u)) = star (uinner v (e j)) := fun j => by
    rw [← ey_uinner_symm]; rfl
  have hee : ∀ j k, (𝔼 u, e j u * star (e k u)) = if j = k then 1 else 0 := fun j k => he j k
  simp only [hu, hu', hee, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  have h4 : ∀ j, (d j - uinner v (e j)) * star (d j - uinner v (e j)) =
      d j * star (d j) - star (d j) * uinner v (e j) - d j * star (uinner v (e j)) +
        uinner v (e j) * star (uinner v (e j)) := fun j => by
    rw [star_sub]; ring
  simp only [h4, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

private lemma ey_lower {T κ : Type*} [Fintype T] [Fintype κ] [DecidableEq κ]
    (e : κ → T → ℂ) (he : ∀ i j, uinner (e i) (e j) = if i = j then 1 else 0)
    (v : T → ℂ) (d : κ → ℂ) :
    𝔼 u, ‖v u‖ ^ 2 - ∑ j, ‖uinner v (e j)‖ ^ 2 ≤ 𝔼 u, ‖v u - ∑ j, d j * e j u‖ ^ 2 := by
  rw [ey_identity e he v d]
  have : 0 ≤ ∑ j, ‖d j - uinner v (e j)‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

private lemma ey_bessel {T κ : Type*} [Fintype T] [Fintype κ] [DecidableEq κ]
    (e : κ → T → ℂ) (he : ∀ i j, uinner (e i) (e j) = if i = j then 1 else 0) (v : T → ℂ) :
    ∑ j, ‖uinner v (e j)‖ ^ 2 ≤ 𝔼 u, ‖v u‖ ^ 2 := by
  have h := ey_identity e he v (fun j => uinner v (e j))
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, add_zero] at h
  have : 0 ≤ 𝔼 u, ‖v u - ∑ j, uinner v (e j) * e j u‖ ^ 2 :=
    Finset.expect_nonneg fun u _ => sq_nonneg _
  linarith

private lemma ey_parseval {T κ : Type*} [Fintype T] [Fintype κ] [DecidableEq κ]
    (e : κ → T → ℂ) (he : ∀ i j, uinner (e i) (e j) = if i = j then 1 else 0) (d : κ → ℂ) :
    𝔼 u, ‖∑ j, d j * e j u‖ ^ 2 = ∑ j, ‖d j‖ ^ 2 := by
  have h := ey_identity e he (fun _ => 0) d
  have h0 : ∀ j, uinner (fun _ : T => (0 : ℂ)) (e j) = 0 := fun j => by simp [uinner]
  simp only [h0, zero_sub, norm_neg, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.expect_const_zero, Finset.sum_const_zero, zero_add] at h
  exact h

private lemma ey_l2_eq_one {T : Type*} [Fintype T] (v : T → ℂ) (hv : uinner v v = 1) :
    𝔼 u, ‖v u‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_expect, Complex.ofReal_one, ← hv]
  simp only [ey_normsq]
  rfl


private lemma ey_onb {T κ : Type*} [Fintype T] [Fintype κ] (H : κ → T → ℂ) :
    ∃ (m : ℕ) (e : Fin m → T → ℂ), m ≤ Fintype.card κ ∧
      (∀ i j, uinner (e i) (e j) = if i = j then 1 else 0) ∧
      ∀ k, ∃ c : Fin m → ℂ, ∀ u, H k u = ∑ j, c j * e j u := by
  rcases isEmpty_or_nonempty T with hT | hT
  · exact ⟨0, fun i => Fin.elim0 i, Nat.zero_le _, fun i => Fin.elim0 i,
      fun k => ⟨fun i => Fin.elim0 i, fun u => (IsEmpty.false u).elim⟩⟩
  let V : Submodule ℂ (EuclideanSpace ℂ T) :=
    Submodule.span ℂ (Set.range fun k => WithLp.toLp 2 (H k))
  let b := stdOrthonormalBasis ℂ V
  have hcard : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  let s : ℂ := ((Real.sqrt (Fintype.card T) : ℝ) : ℂ)
  have hs : s * star s = (Fintype.card T : ℂ) := by
    simp only [s, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hcard.le]
    simp
  have hs0 : s ≠ 0 := by
    simp only [s, ne_eq, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.2 hcard).ne'
  refine ⟨Module.finrank ℂ V, fun j u => s * ((b j : EuclideanSpace ℂ T)).ofLp u,
    finrank_range_le_card _, ?_, ?_⟩
  · intro i j
    have horth := orthonormal_iff_ite.mp b.orthonormal j i
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct] at horth
    unfold uinner
    have : (𝔼 u, s * (b i : EuclideanSpace ℂ T).ofLp u *
        star (s * (b j : EuclideanSpace ℂ T).ofLp u)) =
        (s * star s) * ((∑ u, (b i : EuclideanSpace ℂ T).ofLp u *
          star ((b j : EuclideanSpace ℂ T).ofLp u)) / (Fintype.card T : ℂ)) := by
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.sum_div, Finset.sum_div,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [star_mul']
      ring
    rw [this, hs]
    have hdot : (∑ u, (b i : EuclideanSpace ℂ T).ofLp u *
        star ((b j : EuclideanSpace ℂ T).ofLp u)) =
        (b i : EuclideanSpace ℂ T).ofLp ⬝ᵥ star ((b j : EuclideanSpace ℂ T).ofLp) := rfl
    rw [hdot, horth]
    have hc : (Fintype.card T : ℂ) ≠ 0 := by exact_mod_cast hcard.ne'
    by_cases hij : i = j
    · subst hij; simp [hc]
    · simp [hij, Ne.symm hij]
  · intro k
    have hmem : WithLp.toLp 2 (H k) ∈ V := Submodule.subset_span ⟨k, rfl⟩
    refine ⟨fun j => b.repr ⟨_, hmem⟩ j / s, fun u => ?_⟩
    have hsum := b.sum_repr ⟨_, hmem⟩
    have h2 := congrArg (fun x : V => ((x : EuclideanSpace ℂ T)).ofLp u) hsum
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp


private lemma ey_knapsack {r : ℕ} (μ : Fin r → ℝ) (hμ : Antitone μ) (hμ0 : ∀ i, 0 ≤ μ i)
    (w : Fin r → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (t : ℕ)
    (hwt : ∑ i, w i ≤ t) :
    ∑ i, μ i * w i ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < t), μ i := by
  by_cases ht : r ≤ t
  · have hf : Finset.univ.filter (fun i : Fin r => i.val < t) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ => lt_of_lt_of_le i.2 ht
    rw [hf]
    exact Finset.sum_le_sum fun i _ => by
      have := mul_le_mul_of_nonneg_left (hw1 i) (hμ0 i)
      linarith
  push Not at ht
  set i₀ : Fin r := ⟨t, ht⟩
  set c := μ i₀
  have hc0 : 0 ≤ c := hμ0 i₀
  have hcard : (Finset.univ.filter (fun i : Fin r => i.val < t)).card = t := by
    have : Finset.univ.filter (fun i : Fin r => i.val < t) = Finset.Iio i₀ := by
      ext i; simp [Fin.lt_def, i₀]
    rw [this, Fin.card_Iio]
  have key : ∀ i, μ i * w i ≤ (if i.val < t then μ i else 0) +
      c * (w i - if i.val < t then 1 else 0) := by
    intro i
    by_cases hi : i.val < t
    · have hle : i ≤ i₀ := Fin.le_def.2 (le_of_lt hi)
      have h1 : c ≤ μ i := hμ hle
      simp only [hi, ↓reduceIte]
      nlinarith [hw1 i]
    · have hle : i₀ ≤ i := Fin.le_def.2 (not_lt.1 hi)
      have h1 : μ i ≤ c := hμ hle
      simp only [hi, ↓reduceIte]
      nlinarith [hw0 i]
  calc ∑ i, μ i * w i ≤ ∑ i, ((if i.val < t then μ i else 0) +
        c * (w i - if i.val < t then 1 else 0)) := Finset.sum_le_sum fun i _ => key i
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < t), μ i +
        c * (∑ i, w i - t) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_filter]
      congr 2
      rw [← Finset.sum_filter, Finset.sum_const, hcard]
      simp
    _ ≤ _ := by nlinarith


private theorem ey_gen {S T κ : Type*} [Fintype S] [Fintype T] [Fintype κ] (M : S → T → ℂ)
    {r : ℕ} {lam : Fin r → ℝ} {g : Fin r → S → ℂ} {h : Fin r → T → ℂ} (hM : IsSVD M r lam g h)
    (t : ℕ) (hκ : Fintype.card κ ≤ t) (a : κ → ℂ) (G : κ → S → ℂ) (H : κ → T → ℂ) :
    matL2sq (fun s u => M s u -
        ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < t), (lam i : ℂ) * g i s * h i u) ≤
      matL2sq (fun s u => M s u - ∑ k, a k * G k s * H k u) := by
  classical
  obtain ⟨m, e, hm, he, hspan⟩ := ey_onb H
  choose C hC using hspan

  have hrow : ∀ s, 𝔼 u, ‖M s u‖ ^ 2 - ∑ j, ‖uinner (M s) (e j)‖ ^ 2 ≤
      𝔼 u, ‖M s u - ∑ k, a k * G k s * H k u‖ ^ 2 := by
    intro s
    have hX : ∀ u, ∑ k, a k * G k s * H k u = ∑ j, (∑ k, a k * G k s * C k j) * e j u := by
      intro u
      simp_rw [hC, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hX]
    exact ey_lower e he (M s) _

  have hMe : ∀ s j, uinner (M s) (e j) = ∑ i, ((lam i : ℂ) * uinner (h i) (e j)) * g i s := by
    intro s j
    unfold uinner
    simp_rw [hM.decomp s, Finset.sum_mul]
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_expect, Finset.expect_mul]
    refine Finset.expect_congr rfl fun u _ => ?_
    ring
  have hpars : ∀ j, 𝔼 s, ‖uinner (M s) (e j)‖ ^ 2 =
      ∑ i, lam i ^ 2 * ‖uinner (h i) (e j)‖ ^ 2 := by
    intro j
    simp_rw [hMe]
    rw [ey_parseval g hM.orth_g]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

  set w : Fin r → ℝ := fun i => ∑ j, ‖uinner (h i) (e j)‖ ^ 2 with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hw1 : ∀ i, w i ≤ 1 := fun i => by
    have := ey_bessel e he (h i)
    rwa [ey_l2_eq_one (h i) (by simp [hM.orth_h i i])] at this
  have hwt : ∑ i, w i ≤ t := by
    calc ∑ i, w i = ∑ j, ∑ i, ‖uinner (e j) (h i)‖ ^ 2 := by
          rw [hw, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [ey_uinner_symm (h i) (e j), norm_star]
      _ ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
          have := ey_bessel h hM.orth_h (e j)
          rwa [ey_l2_eq_one (e j) (by simp [he j j])] at this
      _ = m := by simp
      _ ≤ t := by exact_mod_cast hm.trans hκ
  have hknap := ey_knapsack (fun i => lam i ^ 2)
    (fun i j hij => pow_le_pow_left₀ (hM.pos j).le (hM.antitone hij) 2)
    (fun i => sq_nonneg _) w hw0 hw1 t hwt

  have hL : matL2sq (fun s u => M s u -
      ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < t), (lam i : ℂ) * g i s * h i u) =
      ∑ i, lam i ^ 2 - ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < t), lam i ^ 2 := by
    have hfun : ∀ s u, M s u -
        ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < t), (lam i : ℂ) * g i s * h i u =
        ∑ i, ((if i.val < t then (0 : ℂ) else (lam i : ℂ)) * g i s) * h i u := by
      intro s u
      rw [hM.decomp s u, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    unfold matL2sq
    simp_rw [hfun]
    simp_rw [ey_parseval h hM.orth_h]
    simp_rw [norm_mul, mul_pow]
    rw [Finset.expect_sum_comm]
    have hg1 : ∀ i, 𝔼 s, ‖g i s‖ ^ 2 = 1 := fun i => ey_l2_eq_one (g i) (by simp [hM.orth_g i i])
    simp_rw [← Finset.mul_expect, hg1, mul_one]
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [Complex.norm_real, sq_abs]

  have hR : ∑ i, lam i ^ 2 - ∑ i, lam i ^ 2 * w i ≤
      matL2sq (fun s u => M s u - ∑ k, a k * G k s * H k u) := by
    have h1 : 𝔼 s, (𝔼 u, ‖M s u‖ ^ 2 - ∑ j, ‖uinner (M s) (e j)‖ ^ 2) ≤
        matL2sq (fun s u => M s u - ∑ k, a k * G k s * H k u) :=
      Finset.expect_le_expect fun s _ => hrow s
    rw [Finset.expect_sub_distrib, Finset.expect_sum_comm] at h1
    simp_rw [hpars] at h1
    rw [Finset.sum_comm] at h1
    have h2 : (𝔼 s, 𝔼 u, ‖M s u‖ ^ 2) = ∑ i, lam i ^ 2 := hM.sum_sq_lam.symm
    rw [h2] at h1
    simpa [hw, Finset.mul_sum] using h1
  rw [hL]
  linarith

private lemma it_glue_restrS {β : Type} (S : Finset ι) (u : ↥S → β) (v : ↥Sᶜ → β) :
    (fun i : ↥S => glueFree S u v i) = u := by
  funext i; simp [glueFree, i.2]

private lemma it_glue_restrT {β : Type} (S : Finset ι) (u : ↥S → β) (v : ↥Sᶜ → β) :
    (fun i : ↥Sᶜ => glueFree S u v i) = v := by
  funext i
  have : (i : ι) ∉ S := Finset.mem_compl.1 i.2
  simp [glueFree, this]

omit [Fintype α] [DecidableEq α] in

private lemma it_prodSplit_glue (S : Finset ι) (g : (↥S → α) → ℂ) (h : (↥Sᶜ → α) → ℂ)
    (u : ↥S → α) (v : ↥Sᶜ → α) : prodSplit S g h (glueFree S u v) = g u * h v := by
  simp only [prodSplit, it_glue_restrS, it_glue_restrT]

omit [Fintype α] [DecidableEq α] [Fintype ι] in


private lemma it_mem_step (st : SwapIterState ι α) (hSR : st.S ⊆ st.R) (c : SwapCoins ι α)
    (i : ι) :
    (i ∈ (swapIterStep st c).S ↔ i ∈ st.S ∧ c.1 i = true) ∧
    (i ∈ swapIterPart st c ↔ i ∈ st.R ∧ c.1 i = true) ∧
    (i ∈ st.R \ (swapIterStep st c).R ↔
      i ∈ st.R ∧ ((i ∈ st.S ∧ c.1 i = false) ∨ (i ∉ st.S ∧ c.1 i = true))) := by
  have hSRi := @hSR i
  refine ⟨by simp [swapIterStep], by simp [swapIterPart], ?_⟩
  by_cases hR : i ∈ st.R <;> by_cases hS : i ∈ st.S <;> cases hc : c.1 i <;>
    simp_all [swapIterStep]


private lemma it_jMatrix_delta (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ)
    (st : SwapIterState ι α) (t : ℕ) :
    jMatrix st.S (swapIterDelta sel f st t) = fun p q =>
      jMatrix st.S (swapIterF f st) p q -
        ∑ i ∈ Finset.univ.filter (fun i : Fin (sel st.S (swapIterF f st)).r => i.val < t),
          ((sel st.S (swapIterF f st)).lam i : ℂ) * (sel st.S (swapIterF f st)).g i p *
            (sel st.S (swapIterF f st)).h i q := by
  funext p q
  simp only [jMatrix, swapIterDelta, SwapSvdData.trunc, SwapSvdData.truncOn,
    it_prodSplit_glue, mul_assoc]

private lemma it_card_filter_lt (r t : ℕ) :
    (Finset.univ.filter (fun i : Fin r => i.val < t)).card ≤ t := by
  have := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun i : Fin r => i.val < t))
    (t := Finset.range t) (fun i => i.val)
    (fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2)
    (fun i _ j _ hij => Fin.ext hij)
  simpa using this


theorem swapIter_restricted_comparison (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ)
    (st : SwapIterState ι α) (hSR : st.S ⊆ st.R) (t : ℕ) (c : SwapCoins ι α) (a : ℂ)
    (G : (↥(swapIterPart st c) → α) → ℂ) (H : (↥(swapIterPart st c)ᶜ → α) → ℂ) :
    l2sq (swapIterDelta sel f (swapIterStep st c) (t + 1)) ≤
      l2sq (fun x =>
        swapIterDelta sel f st t
            (fun i => if i ∈ st.R \ (swapIterStep st c).R then c.2 i else x i) -
          a * prodSplit (swapIterPart st c) G H
            (fun i => if i ∈ st.R \ (swapIterStep st c).R then c.2 i else x i)) := by
  classical
  have hmem := it_mem_step st hSR c

  have hS₁S : ∀ i, i ∈ (swapIterStep st c).S → i ∈ st.S := fun i hi => ((hmem i).1.1 hi).1
  have hS₁I : ∀ i, i ∈ (swapIterStep st c).S → i ∉ st.R \ (swapIterStep st c).R :=
    fun i hi hiI => by
      have h1 := (hmem i).1.1 hi
      have h2 := (hmem i).2.2.1 hiI
      rcases h2.2 with h | h
      · rw [h1.2] at h; exact absurd h.2 (by decide)
      · exact h.1 h1.1
  have hSI : ∀ i, i ∈ st.S → i ∉ (swapIterStep st c).S → i ∈ st.R \ (swapIterStep st c).R :=
    fun i hi hi1 => by
      refine (hmem i).2.2.2 ⟨hSR hi, Or.inl ⟨hi, ?_⟩⟩
      cases hc : c.1 i
      · rfl
      · exact absurd ((hmem i).1.2 ⟨hi, hc⟩) hi1
  have hS₁P : ∀ i, i ∈ (swapIterStep st c).S → i ∈ swapIterPart st c := fun i hi => by
    have h1 := (hmem i).1.1 hi
    exact (hmem i).2.1.2 ⟨hSR h1.1, h1.2⟩
  have hPI : ∀ i, i ∈ swapIterPart st c → i ∉ (swapIterStep st c).S →
      i ∈ st.R \ (swapIterStep st c).R := fun i hi hi1 => by
    have h1 := (hmem i).2.1.1 hi
    exact (hmem i).2.2.2 ⟨h1.1, Or.inr ⟨fun hS => hi1 ((hmem i).1.2 ⟨hS, h1.2⟩), h1.2⟩⟩

  let rS : (↥(swapIterStep st c).S → α) → (↥st.S → α) := fun p j =>
    if hj : (j : ι) ∈ (swapIterStep st c).S then p ⟨j, hj⟩ else c.2 j
  let rSc : (↥(swapIterStep st c).Sᶜ → α) → (↥st.Sᶜ → α) := fun q j =>
    if (j : ι) ∈ st.R \ (swapIterStep st c).R then c.2 j else
      q ⟨j, Finset.mem_compl.2 fun h => (Finset.mem_compl.1 j.2) (hS₁S _ h)⟩
  let rP : (↥(swapIterStep st c).S → α) → (↥(swapIterPart st c) → α) := fun p j =>
    if hj : (j : ι) ∈ (swapIterStep st c).S then p ⟨j, hj⟩ else c.2 j
  let rPc : (↥(swapIterStep st c).Sᶜ → α) → (↥(swapIterPart st c)ᶜ → α) := fun q j =>
    if (j : ι) ∈ st.R \ (swapIterStep st c).R then c.2 j else
      q ⟨j, Finset.mem_compl.2 fun h => (Finset.mem_compl.1 j.2) (hS₁P _ h)⟩
  have e1 : ∀ p q, (fun j : ↥st.S =>
      (fun i => if i ∈ st.R \ (swapIterStep st c).R then c.2 i else
        glueFree (swapIterStep st c).S p q i) (j : ι)) = rS p := by
    intro p q; funext j
    by_cases hj : (j : ι) ∈ (swapIterStep st c).S
    · simp [rS, hj, hS₁I _ hj, glueFree]
    · simp [rS, hj, hSI _ j.2 hj]
  have e2 : ∀ p q, (fun j : ↥st.Sᶜ =>
      (fun i => if i ∈ st.R \ (swapIterStep st c).R then c.2 i else
        glueFree (swapIterStep st c).S p q i) (j : ι)) = rSc q := by
    intro p q; funext j
    have hj : (j : ι) ∉ (swapIterStep st c).S := fun h => (Finset.mem_compl.1 j.2) (hS₁S _ h)
    by_cases hjI : (j : ι) ∈ st.R \ (swapIterStep st c).R
    · simp only [rSc, if_pos hjI]
    · simp only [rSc, if_neg hjI, glueFree, dif_neg hj]
  have e3 : ∀ p q, (fun j : ↥(swapIterPart st c) =>
      (fun i => if i ∈ st.R \ (swapIterStep st c).R then c.2 i else
        glueFree (swapIterStep st c).S p q i) (j : ι)) = rP p := by
    intro p q; funext j
    by_cases hj : (j : ι) ∈ (swapIterStep st c).S
    · simp [rP, hj, hS₁I _ hj, glueFree]
    · simp [rP, hj, hPI _ j.2 hj]
  have e4 : ∀ p q, (fun j : ↥(swapIterPart st c)ᶜ =>
      (fun i => if i ∈ st.R \ (swapIterStep st c).R then c.2 i else
        glueFree (swapIterStep st c).S p q i) (j : ι)) = rPc q := by
    intro p q; funext j
    have hj : (j : ι) ∉ (swapIterStep st c).S := fun h => (Finset.mem_compl.1 j.2) (hS₁P _ h)
    by_cases hjI : (j : ι) ∈ st.R \ (swapIterStep st c).R
    · simp only [rPc, if_pos hjI]
    · simp only [rPc, if_neg hjI, glueFree, dif_neg hj]

  let F := Finset.univ.filter (fun i : Fin (sel st.S (swapIterF f st)).r => i.val < t)
  have hκ : Fintype.card (Option ↥F) ≤ t + 1 := by
    rw [Fintype.card_option, Fintype.card_coe]
    exact Nat.add_le_add_right (it_card_filter_lt _ t) 1
  let A : Option ↥F → ℂ := fun o =>
    Option.elim o a fun i => ((sel st.S (swapIterF f st)).lam i : ℂ)
  let G' : Option ↥F → (↥(swapIterStep st c).S → α) → ℂ := fun o p =>
    Option.elim o (G (rP p)) fun i => (sel st.S (swapIterF f st)).g i (rS p)
  let H' : Option ↥F → (↥(swapIterStep st c).Sᶜ → α) → ℂ := fun o q =>
    Option.elim o (H (rPc q)) fun i => (sel st.S (swapIterF f st)).h i (rSc q)
  have key := ey_gen (jMatrix (swapIterStep st c).S (swapIterF f (swapIterStep st c)))
    (sel (swapIterStep st c).S (swapIterF f (swapIterStep st c))).isJSVD (t + 1) hκ A G' H'
  have hstep := swapIterF_step f st hSR c
  rw [← matL2sq_jMatrix (swapIterStep st c).S, ← matL2sq_jMatrix (swapIterStep st c).S]
  have hL := it_jMatrix_delta sel f (swapIterStep st c) (t + 1)
  have hR : jMatrix (swapIterStep st c).S (fun x =>
        swapIterDelta sel f st t
            (fun i => if i ∈ st.R \ (swapIterStep st c).R then c.2 i else x i) -
          a * prodSplit (swapIterPart st c) G H
            (fun i => if i ∈ st.R \ (swapIterStep st c).R then c.2 i else x i)) = fun p q =>
      jMatrix (swapIterStep st c).S (swapIterF f (swapIterStep st c)) p q -
        ∑ o, A o * G' o p * H' o q := by
    funext p q
    rw [Fintype.sum_option]
    have h1 : swapIterF f st (fun i => if i ∈ st.R \ (swapIterStep st c).R then c.2 i else
        glueFree (swapIterStep st c).S p q i) =
        swapIterF f (swapIterStep st c) (glueFree (swapIterStep st c).S p q) := by rw [hstep]
    simp only [jMatrix, swapIterDelta, SwapSvdData.trunc, SwapSvdData.truncOn, prodSplit, h1,
      e1, e2, e3, e4, A, G', H', Option.elim]
    rw [Finset.sum_coe_sort F (fun i => ((sel st.S (swapIterF f st)).lam i : ℂ) *
      (sel st.S (swapIterF f st)).g i (rS p) * (sel st.S (swapIterF f st)).h i (rSc q))]
    have h2 : ∑ i ∈ F, ((sel st.S (swapIterF f st)).lam i : ℂ) *
        ((sel st.S (swapIterF f st)).g i (rS p) * (sel st.S (swapIterF f st)).h i (rSc q)) =
        ∑ i ∈ F, ((sel st.S (swapIterF f st)).lam i : ℂ) *
          (sel st.S (swapIterF f st)).g i (rS p) * (sel st.S (swapIterF f st)).h i (rSc q) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [h2]
    ring
  rw [hL, hR]
  exact key

private def itSplitEquiv {β : Type} (S : Finset ι) : (ι → β) ≃ (↥S → β) × (↥Sᶜ → β) where
  toFun x := (fun i => x i, fun i => x i)
  invFun p := glueFree S p.1 p.2
  left_inv x := by
    funext i; by_cases h : i ∈ S <;> simp [glueFree, h]
  right_inv := by
    rintro ⟨y, z⟩
    exact Prod.ext (it_glue_restrS S y z) (it_glue_restrT S y z)

private lemma it_expect_split {β : Type} [Fintype β] {M : Type*} [AddCommMonoid M]
    [Module ℚ≥0 M] (S : Finset ι) (h : (ι → β) → M) :
    𝔼 x : ι → β, h x = 𝔼 u : ↥S → β, 𝔼 v : ↥Sᶜ → β, h (glueFree S u v) := by
  rw [← Finset.expect_product' (f := fun u v => h (glueFree S u v)), Finset.univ_product_univ]
  exact Fintype.expect_equiv (itSplitEquiv S) _ _
    (fun x => congrArg h ((itSplitEquiv S).symm_apply_apply x).symm)

omit [DecidableEq α] in


private lemma it_marginal (I : Finset ι) (Φ : (↥I → α) → ℝ) (w₀ : ι → α) :
    𝔼 w : ι → α, Φ (fun i : ↥I => w i) = 𝔼 z : ↥I → α, Φ z := by
  have : Nonempty (↥Iᶜ → α) := ⟨fun i => w₀ i⟩
  rw [it_expect_split I]
  refine Finset.expect_congr rfl fun u _ => ?_
  simp only [it_glue_restrS]
  exact Fintype.expect_const _

omit [Fintype α] [DecidableEq α] in


private lemma it_fix_eq (F : (ι → α) → ℂ) (I : Finset ι) (w : ι → α) :
    (fun x => F (fun i => if i ∈ I then w i else x i)) =
      prodSplit Iᶜ (restrictFix I (fun i : ↥I => w i) F) (fun _ => 1) := by
  funext x
  simp only [prodSplit, restrictFix, mul_one]
  congr 1

omit [DecidableEq α] in

private lemma it_fix_l2sq (F : (ι → α) → ℂ) (I : Finset ι) (w : ι → α) :
    l2sq (fun x => F (fun i => if i ∈ I then w i else x i)) =
      l2sq (restrictFix I (fun i : ↥I => w i) F) := by
  have : Nonempty (↥Iᶜᶜ → α) := ⟨fun i => w i⟩
  rw [it_fix_eq, l2sq, l2sq, it_expect_split Iᶜ, Finset.expect_comm]
  simp only [prodSplit, it_glue_restrS, mul_one]
  exact Fintype.expect_const _

omit [DecidableEq α] in

private lemma it_fix_val (F : (ι → α) → ℂ) (I : Finset ι) (w : ι → α) :
    val (fun x => F (fun i => if i ∈ I then w i else x i))
        (fun x => F (fun i => if i ∈ I then w i else x i))
        (fun x => F (fun i => if i ∈ I then w i else x i))
        (fun x => F (fun i => if i ∈ I then w i else x i)) =
      val (restrictFix I (fun i : ↥I => w i) F) (restrictFix I (fun i : ↥I => w i) F)
        (restrictFix I (fun i : ↥I => w i) F) (restrictFix I (fun i : ↥I => w i) F) := by
  have : Nonempty (↥Iᶜᶜ → α) := ⟨fun i => w i⟩
  rw [it_fix_eq, val_prodSplit]
  have h1 : val (fun _ : ↥Iᶜᶜ → α => (1 : ℂ)) (fun _ => 1) (fun _ => 1) (fun _ => 1) = 1 := by
    simp [val]
  rw [h1, mul_one]

private lemma it_l2sq_le_of_bound {κ β : Type} [Fintype κ] [DecidableEq κ] [Fintype β]
    [DecidableEq β] (F : (κ → β) → ℂ) {B : ℝ} (hB : ∀ x, ‖F x‖ ≤ B) : l2sq F ≤ B ^ 2 := by
  rw [l2sq]
  rcases isEmpty_or_nonempty (κ → β) with hn | hn
  · simp only [Finset.univ_eq_empty, Finset.expect_empty]
    positivity
  · calc 𝔼 x : κ → β, ‖F x‖ ^ 2 ≤ 𝔼 _x : κ → β, B ^ 2 :=
          Finset.expect_le_expect (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hB x) 2)
      _ = B ^ 2 := Fintype.expect_const _

private lemma it_val_rpow_half_le_l2sq {κ β : Type} [Fintype κ] [DecidableEq κ] [Fintype β]
    [DecidableEq β] (F : (κ → β) → ℂ) : ((val F F F F).re) ^ (1 / 2 : ℝ) ≤ l2sq F := by
  rw [← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_iff.2 ⟨l2sq_nonneg F, ?_⟩
  refine (Complex.re_le_norm _).trans ((norm_val_le F F F F).trans_eq ?_)
  have h2 : Real.sqrt (l2sq F) * Real.sqrt (l2sq F) = l2sq F :=
    Real.mul_self_sqrt (l2sq_nonneg F)
  calc _ = (Real.sqrt (l2sq F) * Real.sqrt (l2sq F)) *
        (Real.sqrt (l2sq F) * Real.sqrt (l2sq F)) := by ring
    _ = _ := by rw [h2]; ring

open scoped Classical in


private lemma it_averaging {κ : Type} [Fintype κ] (X : κ → ℝ) (a M : ℝ) (ha : 0 < a)
    (hX : ∀ z, X z ≤ M) (hE : 2 * a ≤ 𝔼 z, X z) :
    a / M ≤ 𝔼 z, if a ≤ X z then (1 : ℝ) else 0 := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp at hE
    linarith
  set p : ℝ := 𝔼 z, if a ≤ X z then (1 : ℝ) else 0 with hp
  have hp0 : 0 ≤ p := Finset.expect_nonneg (fun z _ => by split_ifs <;> norm_num)
  have hpt : ∀ z, X z ≤ a + (M - a) * (if a ≤ X z then (1 : ℝ) else 0) := by
    intro z
    by_cases h : a ≤ X z
    · simp only [h, ↓reduceIte]; linarith [hX z]
    · simp only [h, ↓reduceIte]; linarith [not_le.1 h]
  have h2 : 𝔼 z, X z ≤ a + (M - a) * p := by
    calc 𝔼 z, X z ≤ 𝔼 z, (a + (M - a) * (if a ≤ X z then (1 : ℝ) else 0)) :=
          Finset.expect_le_expect (fun z _ => hpt z)
      _ = a + (M - a) * p := by
          rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
  have hMa : 0 < M - a := by
    by_contra h
    have h' := not_lt.1 h
    nlinarith
  have hM : 0 < M := by linarith
  rw [div_le_iff₀ hM]
  nlinarith [mul_nonneg ha.le hp0]


private lemma it_h_congr (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ) (st : SwapIterState ι α)
    (i : Fin (sel st.S (swapIterF f st)).r) (u v : ↥st.Sᶜ → α)
    (huv : ∀ j : ↥st.Sᶜ, (j : ι) ∈ st.R → u j = v j) :
    (sel st.S (swapIterF f st)).h i u = (sel st.S (swapIterF f st)).h i v := by
  have hd := (sel st.S (swapIterF f st)).isJSVD
  have hu := (hd.singular_pair i).2 u
  have hv := (hd.singular_pair i).2 v
  have hM : ∀ p, jMatrix st.S (swapIterF f st) p u = jMatrix st.S (swapIterF f st) p v := by
    intro p
    simp only [jMatrix, swapIterF, swapIterFun]
    congr 1
    funext k
    by_cases hk : k ∈ st.R
    · simp only [hk, ↓reduceIte, glueFree]
      split_ifs with hkS
      · rfl
      · exact huv ⟨k, Finset.mem_compl.2 hkS⟩ hk
    · simp only [hk, ↓reduceIte]
  simp_rw [hM] at hu
  have hl : ((sel st.S (swapIterF f st)).lam i : ℂ) ≠ 0 := by
    exact_mod_cast (hd.pos i).ne'
  exact mul_left_cancel₀ hl (hu.symm.trans hv)


private lemma it_delta_congr (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ)
    (st : SwapIterState ι α) (hSR : st.S ⊆ st.R) (t : ℕ) (x y : ι → α)
    (hxy : ∀ i ∈ st.R, x i = y i) :
    swapIterDelta sel f st t x = swapIterDelta sel f st t y := by
  simp only [swapIterDelta, SwapSvdData.trunc, SwapSvdData.truncOn, prodSplit]
  congr 1
  · simp only [swapIterF, swapIterFun]
    congr 1
    funext i
    split_ifs with h
    · exact hxy i h
    · rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hg : (fun j : ↥st.S => x j) = (fun j : ↥st.S => y j) := by
      funext j; exact hxy j (hSR j.2)
    rw [hg, it_h_congr sel f st i _ _ (fun j hj => hxy j hj)]


private lemma it_expect_box_part (R : Finset ι) (F : (ι → α) → ℂ)
    (hF : ∀ x y : ι → α, (∀ i ∈ R, x i = y i) → F x = F y) :
    𝔼 b : ι → Bool, box (R.filter fun i => b i = true) F F F F = val F F F F := by
  have hL : ∀ (b : ι → Bool) (x y : ι → α),
      F (swapL (ind (R.filter fun i => b i = true)) x y) = F (swapL b x y) := by
    intro b x y
    refine hF _ _ fun i hi => ?_
    simp [swapL, ind, hi]
  have hR : ∀ (b : ι → Bool) (x y : ι → α),
      F (swapR (ind (R.filter fun i => b i = true)) x y) = F (swapR b x y) := by
    intro b x y
    refine hF _ _ fun i hi => ?_
    simp [swapR, ind, hi]
  simp only [box_eq_swap, hL, hR]
  rw [val, Finset.expect_comm]
  refine Finset.expect_congr rfl (fun x _ => Finset.expect_comm _ _ _)


private lemma it_pow4_le_top (S : Finset ι) (F : (ι → α) → ℂ) {r : ℕ} {lam : Fin r → ℝ}
    {g : Fin r → (↥S → α) → ℂ} {h : Fin r → (↥Sᶜ → α) → ℂ}
    (hsvd : IsJSVD S F r lam g h) (hr : 0 < r) :
    ∑ i, lam i ^ 4 ≤ lam ⟨0, hr⟩ ^ 2 * l2sq F := by
  have hsum : ∑ i, lam i ^ 2 = l2sq F := by
    rw [hsvd.sum_sq_lam, matL2sq_jMatrix]
  calc ∑ i, lam i ^ 4 ≤ ∑ i, lam ⟨0, hr⟩ ^ 2 * lam i ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h0 : lam i ≤ lam ⟨0, hr⟩ := hsvd.antitone (Nat.zero_le _ : (⟨0, hr⟩ : Fin r) ≤ i)
        have hp := hsvd.pos i
        have : lam i ^ 2 ≤ lam ⟨0, hr⟩ ^ 2 := pow_le_pow_left₀ hp.le h0 2
        nlinarith [sq_nonneg (lam i)]
    _ = lam ⟨0, hr⟩ ^ 2 * l2sq F := by rw [← Finset.mul_sum, hsum]


private lemma it_l2sq_peel (S : Finset ι) (F : (ι → α) → ℂ) {r : ℕ} {lam : Fin r → ℝ}
    {g : Fin r → (↥S → α) → ℂ} {h : Fin r → (↥Sᶜ → α) → ℂ}
    (hsvd : IsJSVD S F r lam g h) (i : Fin r) :
    l2sq (fun x => F x - (lam i : ℂ) * prodSplit S (g i) (h i) x) = l2sq F - lam i ^ 2 := by
  rw [← matL2sq_jMatrix S, ← matL2sq_jMatrix S F, ← hsvd.matL2sq_sub_rank_one i]
  congr 1
  funext p q
  simp only [jMatrix, it_prodSplit_glue, mul_assoc]


private lemma it_l2sq_delta_le (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ)
    (st : SwapIterState ι α) (t : ℕ) :
    l2sq (swapIterDelta sel f st t) ≤ l2sq (swapIterF f st) := by
  rw [← matL2sq_jMatrix st.S, ← matL2sq_jMatrix st.S (swapIterF f st), it_jMatrix_delta]
  have := ey_gen (jMatrix st.S (swapIterF f st)) (sel st.S (swapIterF f st)).isJSVD t
    (κ := Fin 0) (by simp) 0 0 0
  simpa using this


private lemma it_ind_mono {A₁ A₂ : Prop} {d₁ : Decidable A₁} {d₂ : Decidable A₂} (h : A₁ → A₂) :
    (@ite ℝ A₁ d₁ 1 0) ≤ (@ite ℝ A₂ d₂ 1 0) := by
  by_cases hA : A₁
  · rw [if_pos hA, if_pos (h hA)]
  · rw [if_neg hA]; split_ifs <;> norm_num

omit [DecidableEq α] in


private lemma it_expect_coins {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (F : SwapCoins ι α → M) :
    𝔼 c : SwapCoins ι α, F c = 𝔼 b : ι → Bool, 𝔼 w : ι → α, F (b, w) := by
  rw [← Finset.univ_product_univ, Finset.expect_product]

open scoped Classical in


theorem swapIter_step_success (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ) {B C γ : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (hC : 1 < C) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (st : SwapIterState ι α) (hSR : st.S ⊆ st.R) (t : ℕ)
    (hstop : γ * l2sq (swapIterF f st) ≤
      ((val (swapIterDelta sel f st t) (swapIterDelta sel f st t) (swapIterDelta sel f st t)
        (swapIterDelta sel f st t)).re) ^ (1 / 2 : ℝ)) :
    γ ^ 4 * l2sq (swapIterF f st) / (36 * C * B ^ 2) ≤
      𝔼 c : SwapCoins ι α,
        if swapIterPhi C sel f st t + γ ^ 2 / 4 ≤ swapIterPhi C sel f (swapIterStep st c) (t + 1) ∧
          γ ^ 2 / (18 * C) * l2sq (swapIterF f st) ≤ l2sq (swapIterF f (swapIterStep st c))
        then (1 : ℝ) else 0 := by
  rcases (l2sq_nonneg (swapIterF f st)).eq_or_lt with hL0 | hLpos
  · rw [← hL0, mul_zero, zero_div]
    exact Finset.expect_nonneg fun c _ => by split_ifs <;> norm_num

  obtain ⟨L, hLd⟩ : ∃ L, l2sq (swapIterF f st) = L := ⟨_, rfl⟩
  obtain ⟨D, hDd⟩ : ∃ D, l2sq (swapIterDelta sel f st t) = D := ⟨_, rfl⟩
  obtain ⟨V, hVd⟩ : ∃ V, ((val (swapIterF f st) (swapIterF f st) (swapIterF f st)
      (swapIterF f st)).re) ^ (1 / 2 : ℝ) = V := ⟨_, rfl⟩
  obtain ⟨w₀⟩ : Nonempty (ι → α) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp [l2sq] at hLpos
  rw [hLd] at hLpos hstop
  rw [hLd]
  have hLB : L ≤ B ^ 2 := hLd ▸ it_l2sq_le_of_bound _ (fun x => hB _)
  have hDL : D ≤ L := hDd ▸ hLd ▸ it_l2sq_delta_le sel f st t
  have hD0 : 0 ≤ D := hDd ▸ l2sq_nonneg _
  have hvD := it_val_rpow_half_le_l2sq (swapIterDelta sel f st t)
  rw [hDd] at hvD
  have hv0 := val_re_nonneg_pair (swapIterDelta sel f st t) (swapIterDelta sel f st t)
  have hγL : 0 < γ * L := mul_pos hγ0 hLpos
  have hDpos : 0 < D := lt_of_lt_of_le (lt_of_lt_of_le hγL hstop) hvD
  have hvsq : (γ * L) ^ 2 ≤ (val (swapIterDelta sel f st t) (swapIterDelta sel f st t)
      (swapIterDelta sel f st t) (swapIterDelta sel f st t)).re := by
    have h := pow_le_pow_left₀ hγL.le hstop 2
    rwa [← Real.sqrt_eq_rpow, Real.sq_sqrt hv0] at h
  have hB2 : 0 < B ^ 2 := lt_of_lt_of_le hLpos hLB
  have hC0 : 0 < C := by linarith
  have hγ2 : 0 < γ ^ 2 := by positivity
  have hγ21 : γ ^ 2 ≤ 1 := by nlinarith

  let X : (ι → Bool) → ℝ := fun b =>
    (box (st.R.filter fun i => b i = true) (swapIterDelta sel f st t) (swapIterDelta sel f st t)
      (swapIterDelta sel f st t) (swapIterDelta sel f st t)).re
  have hXle : ∀ b, X b ≤ D ^ 2 := fun b => hDd ▸ box_self_le_l2sq_sq _ _
  have hEX : 𝔼 b, X b = (val (swapIterDelta sel f st t) (swapIterDelta sel f st t)
      (swapIterDelta sel f st t) (swapIterDelta sel f st t)).re := by
    rw [← it_expect_box_part st.R _ (it_delta_congr sel f st hSR t), Complex.re_expect]
  have hp1 : γ ^ 2 / 2 ≤ 𝔼 b, if γ ^ 2 * L ^ 2 / 2 ≤ X b then (1 : ℝ) else 0 := by
    have h := it_averaging X (γ ^ 2 * L ^ 2 / 2) (D ^ 2) (by positivity) hXle
      (by rw [hEX]; nlinarith [hvsq])
    refine le_trans ?_ h
    rw [le_div_iff₀ (by positivity)]
    have : D ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hD0 hDL 2
    nlinarith

  set K : ℝ := γ ^ 2 * L / (18 * C * B ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  have hstage : ∀ b : ι → Bool, (if γ ^ 2 * L ^ 2 / 2 ≤ X b then (1 : ℝ) else 0) * K ≤
      𝔼 w : ι → α, if swapIterPhi C sel f st t + γ ^ 2 / 4 ≤
          swapIterPhi C sel f (swapIterStep st (b, w)) (t + 1) ∧
          γ ^ 2 / (18 * C) * L ≤ l2sq (swapIterF f (swapIterStep st (b, w)))
        then (1 : ℝ) else 0 := by
    intro b
    by_cases h1 : γ ^ 2 * L ^ 2 / 2 ≤ X b
    swap
    · rw [if_neg h1, zero_mul]
      exact Finset.expect_nonneg fun w _ => by split_ifs <;> norm_num
    rw [if_pos h1, one_mul]

    let P : Finset ι := st.R.filter fun i => b i = true
    let dd := swapSvdChoice P (swapIterDelta sel f st t)
    have hsvd := dd.isJSVD
    have hXb : X b = ∑ i, dd.lam i ^ 4 := by
      simp only [X]
      rw [box_svd_eq_sum_pow4 P _ hsvd, Complex.ofReal_re]
    have hr : 0 < dd.r := by
      rcases Nat.eq_zero_or_pos dd.r with h | h
      · exfalso
        have : IsEmpty (Fin dd.r) := ⟨fun i => by have := i.2; omega⟩
        rw [hXb, Finset.univ_eq_empty, Finset.sum_empty] at h1
        have : 0 < γ ^ 2 * L ^ 2 / 2 := by positivity
        linarith
      · exact h
    have htop := it_pow4_le_top P _ hsvd hr
    rw [hDd, ← hXb] at htop
    set κ₁ := dd.lam ⟨0, hr⟩ with hκ₁
    have hκ : γ ^ 2 * L / 2 ≤ κ₁ ^ 2 := by
      by_contra hcon
      push Not at hcon
      have h2 : κ₁ ^ 2 * D < γ ^ 2 * L / 2 * D := mul_lt_mul_of_pos_right hcon hDpos
      have h3 : γ ^ 2 * L / 2 * D ≤ γ ^ 2 * L / 2 * L :=
        mul_le_mul_of_nonneg_left hDL (by positivity)
      nlinarith

    let Δ' : (ι → α) → ℂ := fun x => swapIterDelta sel f st t x -
      (κ₁ : ℂ) * prodSplit P (dd.g ⟨0, hr⟩) (dd.h ⟨0, hr⟩) x
    have hD' : l2sq Δ' = D - κ₁ ^ 2 := by
      rw [← hDd]; exact it_l2sq_peel P _ hsvd ⟨0, hr⟩
    have hD'le : l2sq Δ' ≤ D - γ ^ 2 * L / 2 := by rw [hD']; linarith
    have hD'0 : 0 ≤ l2sq Δ' := l2sq_nonneg _
    have hγL2 : 0 ≤ γ ^ 2 * L / 2 := by positivity
    have hr1 : l2sq Δ' / L ≤ 1 := (div_le_one hLpos).2 (by linarith)
    have hr0 : 0 ≤ l2sq Δ' / L := div_nonneg hD'0 hLpos.le
    have hden : C + 2 * (γ ^ 2 / 8) + l2sq Δ' / L ≤ 9 / 4 * C := by linarith
    have hden0 : 0 < C + 2 * (γ ^ 2 / 8) + l2sq Δ' / L := by linarith

    let I : Finset ι := st.R \ ((st.S.filter fun i => b i = true) ∪
      ((st.R \ st.S).filter fun i => b i = false))
    have hph := phirr I (swapIterF f st) Δ' (fun x => hB _) hC
      (show (0 : ℝ) < γ ^ 2 / 8 by positivity)
    rw [hVd, hLd] at hph
    have hp2 : K ≤ γ ^ 2 / 8 * L / ((C + 2 * (γ ^ 2 / 8) + l2sq Δ' / L) * B ^ 2) := by
      rw [hK]
      have e : γ ^ 2 * L / (18 * C * B ^ 2) = γ ^ 2 / 8 * L / (9 / 4 * C * B ^ 2) := by
        field_simp; ring
      rw [e]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hden hB2.le)
    refine hp2.trans (hph.trans (le_of_eq_of_le (it_marginal I _ w₀).symm ?_))
    refine Finset.expect_le_expect fun w _ => ?_

    have hF1 : swapIterF f (swapIterStep st (b, w)) =
        fun x => swapIterF f st (fun i => if i ∈ I then w i else x i) :=
      swapIterF_step f st hSR (b, w)
    have hLz : l2sq (swapIterF f (swapIterStep st (b, w))) =
        l2sq (restrictFix I (fun i : ↥I => w i) (swapIterF f st)) := by
      rw [hF1]; exact it_fix_l2sq _ I w
    have hVz : val (swapIterF f (swapIterStep st (b, w))) (swapIterF f (swapIterStep st (b, w)))
        (swapIterF f (swapIterStep st (b, w))) (swapIterF f (swapIterStep st (b, w))) =
        val (restrictFix I (fun i : ↥I => w i) (swapIterF f st))
          (restrictFix I (fun i : ↥I => w i) (swapIterF f st))
          (restrictFix I (fun i : ↥I => w i) (swapIterF f st))
          (restrictFix I (fun i : ↥I => w i) (swapIterF f st)) := by
      rw [hF1]; exact it_fix_val _ I w
    have hcomp : l2sq (swapIterDelta sel f (swapIterStep st (b, w)) (t + 1)) ≤
        l2sq (fun x => Δ' (fun i => if i ∈ I then w i else x i)) :=
      swapIter_restricted_comparison sel f st hSR t (b, w) κ₁ (dd.g ⟨0, hr⟩) (dd.h ⟨0, hr⟩)
    rw [it_fix_l2sq Δ' I w] at hcomp
    refine it_ind_mono fun hc => ?_
    obtain ⟨hc1, hc2⟩ := hc
    set Lz := l2sq (restrictFix I (fun i : ↥I => w i) (swapIterF f st)) with hLzd
    set Gz := l2sq (restrictFix I (fun i : ↥I => w i) Δ') with hGzd
    set Vz := ((val (restrictFix I (fun i : ↥I => w i) (swapIterF f st))
      (restrictFix I (fun i : ↥I => w i) (swapIterF f st))
      (restrictFix I (fun i : ↥I => w i) (swapIterF f st))
      (restrictFix I (fun i : ↥I => w i) (swapIterF f st))).re) ^ (1 / 2 : ℝ) with hVzd
    have hLz0 : 0 < Lz := lt_of_lt_of_le (by positivity) hc2
    unfold swapIterPhi
    rw [hLz, hVz, hLd, hVd, hDd]
    constructor
    · have s1 : (C * Vz - Gz) / Lz ≤
          (C * Vz - l2sq (swapIterDelta sel f (swapIterStep st (b, w)) (t + 1))) / Lz :=
        div_le_div_of_nonneg_right (by linarith) hLz0.le
      have s2 : (C * V - D) / L + γ ^ 2 / 2 ≤ (C * V - l2sq Δ') / L := by
        have e : (C * V - D) / L + γ ^ 2 / 2 = (C * V - D + γ ^ 2 * L / 2) / L := by
          field_simp
        rw [e]
        exact div_le_div_of_nonneg_right (by linarith) hLpos.le
      linarith
    · have e : γ ^ 2 / (18 * C) * L = γ ^ 2 / 8 * L / (9 / 4 * C) := by
        field_simp; ring
      rw [e]
      exact le_trans (div_le_div_of_nonneg_left (by positivity) hden0 hden) hc2

  rw [it_expect_coins]
  calc γ ^ 4 * L / (36 * C * B ^ 2) = γ ^ 2 / 2 * K := by
        rw [hK]; field_simp; ring
    _ ≤ (𝔼 b, if γ ^ 2 * L ^ 2 / 2 ≤ X b then (1 : ℝ) else 0) * K :=
        mul_le_mul_of_nonneg_right hp1 hK0
    _ = 𝔼 b, (if γ ^ 2 * L ^ 2 / 2 ≤ X b then (1 : ℝ) else 0) * K := by
        rw [Finset.expect_mul]
    _ ≤ _ := Finset.expect_le_expect fun b _ => hstage b


private def itLocStep (l : Bool × Bool × α) (c : Bool × α) : Bool × Bool × α :=
  ((l.2.1 && c.1) || (l.1 && !l.2.1 && !c.1), l.2.1 && c.1,
    if (l.1 && !((l.2.1 && c.1) || (l.1 && !l.2.1 && !c.1))) = true then c.2 else l.2.2)


private def itLocRun {K : ℕ} (c₀ : Bool × α) (ω : Fin K → Bool × α) : ℕ → Bool × Bool × α
  | 0 => (true, c₀.1, c₀.2)
  | t + 1 => if h : t < K then itLocStep (itLocRun c₀ ω t) (ω ⟨t, h⟩) else itLocRun c₀ ω t

omit [Fintype α] [DecidableEq α] [Fintype ι] in

private lemma it_step_loc (st : SwapIterState ι α) (c : SwapCoins ι α) (i : ι) :
    (decide (i ∈ (swapIterStep st c).R), decide (i ∈ (swapIterStep st c).S),
      (swapIterStep st c).z i) =
      itLocStep (decide (i ∈ st.R), decide (i ∈ st.S), st.z i) (c.1 i, c.2 i) := by
  by_cases hR : i ∈ st.R <;> by_cases hS : i ∈ st.S <;> cases hc : c.1 i <;>
    simp [swapIterStep, itLocStep, hR, hS, hc]

omit [Fintype α] [DecidableEq α] in

private lemma it_run_loc {K : ℕ} (c₀ : SwapCoins ι α) (ω : Fin K → SwapCoins ι α) (i : ι)
    (t : ℕ) :
    (decide (i ∈ (swapIterRun c₀ ω t).R), decide (i ∈ (swapIterRun c₀ ω t).S),
      (swapIterRun c₀ ω t).z i) =
      itLocRun (c₀.1 i, c₀.2 i) (fun s => ((ω s).1 i, (ω s).2 i)) t := by
  induction t with
  | zero => simp [swapIterRun, swapIterInit, itLocRun]
  | succ t ih =>
    simp only [swapIterRun, itLocRun]
    split_ifs with h
    · rw [it_step_loc, ih]
    · exact ih

omit [Fintype α] [DecidableEq α] in


private lemma it_locRun_prefix {K t : ℕ} (ht : t ≤ K) (c₀ : Bool × α) (ω : Fin K → Bool × α) :
    ∀ t' ≤ t, itLocRun c₀ ω t' = itLocRun c₀ (fun s : Fin t => ω (Fin.castLE ht s)) t' := by
  intro t' ht'
  induction t' with
  | zero => rfl
  | succ t' ih =>
    have h1 : t' < K := by omega
    have h2 : t' < t := by omega
    simp only [itLocRun, h1, h2, ↓reduceDIte]
    rw [ih (by omega)]
    rfl

private lemma it_expect_snoc {X : Type} [Fintype X] {n : ℕ} {M : Type*} [AddCommMonoid M]
    [Module ℚ≥0 M] (G : (Fin (n + 1) → X) → M) :
    𝔼 ω : Fin (n + 1) → X, G ω = 𝔼 ω' : Fin n → X, 𝔼 v : X, G (Fin.snoc ω' v) := by
  rw [← Fintype.expect_equiv (Fin.snocEquiv fun _ => X) (fun p => G (Fin.snoc p.2 p.1)) G
    (fun p => rfl)]
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]

private lemma it_expect_castLE {X : Type} [Fintype X] [Nonempty X] {K t : ℕ} (ht : t ≤ K)
    {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] (G : (Fin t → X) → M) :
    𝔼 ω : Fin K → X, G (fun s => ω (Fin.castLE ht s)) = 𝔼 ω' : Fin t → X, G ω' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => rfl
  | succ d ih =>
    show 𝔼 ω : Fin (t + d + 1) → X, G (fun s => ω (Fin.castLE ht s)) = _
    rw [it_expect_snoc]
    have e : ∀ (ω' : Fin (t + d) → X) (v : X),
        (fun s : Fin t => (Fin.snoc ω' v : Fin (t + d + 1) → X) (Fin.castLE ht s)) =
          fun s => ω' (Fin.castLE (Nat.le_add_right t d) s) := by
      intro ω' v
      funext s
      have : Fin.castLE ht s = Fin.castSucc (Fin.castLE (Nat.le_add_right t d) s) := rfl
      rw [this, Fin.snoc_castSucc]
    simp_rw [e, Fintype.expect_const]
    exact ih (Nat.le_add_right t d)


private def itLaw (t : ℕ) (l : Bool × Bool × α) : ℝ :=
  (if l.1 = true then (1 / 2 : ℝ) ^ (t + 1) else if l.2.1 = true then 0 else 1 - (1 / 2 : ℝ) ^ t) /
    Fintype.card α

omit [DecidableEq α] in

private lemma it_law_zero [Nonempty α] (H : Bool × Bool × α → ℝ) :
    𝔼 c₀ : Bool × α, H (true, c₀.1, c₀.2) = ∑ l, itLaw 0 l * H l := by
  rw [Finset.expect_eq_sum_div_card]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, itLaw, Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool]
  have hA : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp only [↓reduceIte, Bool.false_eq_true, pow_zero, zero_add, pow_one, sub_self, zero_div,
    zero_mul, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  push_cast
  field_simp

omit [DecidableEq α] in

private lemma it_law_succ [Nonempty α] (t : ℕ) (H : Bool × Bool × α → ℝ) :
    ∑ l, itLaw t l * 𝔼 v : Bool × α, H (itLocStep l v) = ∑ l, itLaw (t + 1) l * H l := by
  simp only [Finset.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.sum_bool, itLaw,
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool, itLocStep]
  simp only [Bool.and_true, Bool.and_false, Bool.not_true,
    Bool.not_false, Bool.or_false, Bool.false_or, ↓reduceIte, Bool.false_eq_true]
  have hA : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_div, zero_div, zero_mul]
  rw [pow_succ (1 / 2 : ℝ) (t + 1)]
  push_cast
  field_simp
  ring

omit [DecidableEq α] in

private lemma it_law_run [Nonempty α] (t : ℕ) (H : Bool × Bool × α → ℝ) :
    𝔼 c₀ : Bool × α, 𝔼 ω : Fin t → Bool × α, H (itLocRun c₀ ω t) = ∑ l, itLaw t l * H l := by
  induction t generalizing H with
  | zero =>
    simp only [itLocRun, Fintype.expect_const]
    exact it_law_zero H
  | succ t ih =>
    have key : ∀ (c₀ : Bool × α) (ω : Fin (t + 1) → Bool × α),
        itLocRun c₀ ω (t + 1) = itLocStep (itLocRun c₀ (Fin.init ω) t) (ω (Fin.last t)) := by
      intro c₀ ω
      simp only [itLocRun, Nat.lt_succ_self, ↓reduceDIte]
      rw [it_locRun_prefix (Nat.le_succ t) c₀ ω t le_rfl]
      rfl
    simp_rw [key, it_expect_snoc, Fin.init_snoc, Fin.snoc_last]
    rw [← it_law_succ]
    exact ih (fun l => 𝔼 v : Bool × α, H (itLocStep l v))

omit [DecidableEq α] in

private lemma it_law_runK [Nonempty α] {K t : ℕ} (ht : t ≤ K) (H : Bool × Bool × α → ℝ) :
    𝔼 c₀ : Bool × α, 𝔼 ω : Fin K → Bool × α, H (itLocRun c₀ ω t) = ∑ l, itLaw t l * H l := by
  rw [← it_law_run t H]
  refine Finset.expect_congr rfl fun c₀ _ => ?_
  simp_rw [it_locRun_prefix ht c₀ _ t le_rfl]
  exact it_expect_castLE ht (fun ω' => H (itLocRun c₀ ω' t))


def swapFixLaw [Nonempty α] (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : FinProb (α ⊕ Unit) where
  prob s := Sum.elim (fun _ => (1 - ρ) / Fintype.card α) (fun _ => ρ) s
  nonneg s := by
    rcases s with a | u
    · exact div_nonneg (by linarith) (by positivity)
    · exact h0
  sum_eq_one := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_unit, Nat.cast_one]
    have : (Fintype.card α : ℝ) ≠ 0 := by positivity
    field_simp
    ring


def swapFixLive (s : ι → α ⊕ Unit) : Finset ι := Finset.univ.filter fun i => (s i).isRight


def swapFixZ [Nonempty α] (s : ι → α ⊕ Unit) : ι → α :=
  fun i => Sum.elim id (fun _ => Classical.arbitrary α) (s i)


def swapIterLive (base : Finset ι) (b : ι → Bool) : Finset ι := base.filter fun i => b i = true


def swapIterZ (st : SwapIterState ι α) (L : Finset ι) (w : ι → α) : ι → α :=
  fun i => if i ∈ st.R \ L then w i else st.z i


private def itPhi (P : Bool → Bool → Bool) (l : Bool × Bool × α) (w : α) (b : Bool) : α ⊕ Unit :=
  if (P l.1 l.2.1 && b) = true then Sum.inr () else Sum.inl (if l.1 = true then w else l.2.2)

omit [Fintype α] [DecidableEq α] in


private lemma it_integrand [Nonempty α] (f : (ι → α) → ℂ)
    (Ψ : Finset ι → ((ι → α) → ℂ) → ℝ) (P : Bool → Bool → Bool) (st : SwapIterState ι α)
    (base : Finset ι) (hbase : ∀ i, i ∈ base ↔ P (decide (i ∈ st.R)) (decide (i ∈ st.S)) = true)
    (w : ι → α) (b : ι → Bool) :
    Ψ (swapIterLive base b)
        (swapIterFun f (swapIterLive base b) (swapIterZ st (swapIterLive base b) w)) =
      Ψ (swapFixLive fun i => itPhi P (decide (i ∈ st.R), decide (i ∈ st.S), st.z i) (w i) (b i))
        (swapIterFun f (swapFixLive fun i =>
            itPhi P (decide (i ∈ st.R), decide (i ∈ st.S), st.z i) (w i) (b i))
          (swapFixZ fun i => itPhi P (decide (i ∈ st.R), decide (i ∈ st.S), st.z i) (w i) (b i))) := by
  have hmem : ∀ i, i ∈ swapIterLive base b ↔
      (P (decide (i ∈ st.R)) (decide (i ∈ st.S)) && b i) = true := by
    intro i
    simp [swapIterLive, hbase]
  have hL : swapFixLive (fun i => itPhi P (decide (i ∈ st.R), decide (i ∈ st.S), st.z i)
      (w i) (b i)) = swapIterLive base b := by
    ext i
    rw [hmem]
    simp only [swapFixLive, Finset.mem_filter, Finset.mem_univ, true_and, itPhi]
    split_ifs with h <;> simp [h]
  rw [hL]
  congr 1
  funext x
  simp only [swapIterFun]
  congr 1
  funext i
  by_cases hi : i ∈ swapIterLive base b
  · simp [hi]
  · have h2 : (P (decide (i ∈ st.R)) (decide (i ∈ st.S)) && b i) = false := by
      rw [hmem] at hi; simpa using hi
    simp only [hi, ↓reduceIte, swapIterZ, swapFixZ, itPhi, h2, Bool.false_eq_true,
      Sum.elim_inl, id, Finset.mem_sdiff, not_false_eq_true, and_true]
    by_cases hR : i ∈ st.R <;> simp [hR]

omit [DecidableEq α] in


private lemma it_factor [Nonempty α] {K : ℕ} {ρ₁ : ℝ} (h0' : 0 ≤ ρ₁) (h1' : ρ₁ ≤ 1)
    (Ξ : (ι → (Bool × α) × (Fin K → Bool × α) × α × Bool) → ℝ) :
    𝔼 c₀ : SwapCoins ι α, 𝔼 ω : Fin K → SwapCoins ι α, 𝔼 w : ι → α,
        ((bernoulli ρ₁ h0' h1').pi ι).expect (fun b =>
          Ξ (fun i => ((c₀.1 i, c₀.2 i), (fun s => ((ω s).1 i, (ω s).2 i)), w i, b i))) =
      ∑ x : ι → (Bool × α) × (Fin K → Bool × α) × α × Bool,
        (∏ i, (1 / (Fintype.card (Bool × α) : ℝ)) * (1 / (Fintype.card (Fin K → Bool × α) : ℝ)) *
          (1 / (Fintype.card α : ℝ)) * (bernoulli ρ₁ h0' h1').prob (x i).2.2.2) * Ξ x := by
  let E : SwapCoins ι α × (Fin K → SwapCoins ι α) × (ι → α) × (ι → Bool) ≃
      (ι → (Bool × α) × (Fin K → Bool × α) × α × Bool) :=
    { toFun := fun p i => ((p.1.1 i, p.1.2 i), (fun s => ((p.2.1 s).1 i, (p.2.1 s).2 i)),
        p.2.2.1 i, p.2.2.2 i)
      invFun := fun x => ((fun i => (x i).1.1, fun i => (x i).1.2),
        (fun s => (fun i => ((x i).2.1 s).1, fun i => ((x i).2.1 s).2)),
        (fun i => (x i).2.2.1), (fun i => (x i).2.2.2))
      left_inv := fun p => rfl
      right_inv := fun x => rfl }
  rw [← Fintype.sum_equiv E (fun p => (∏ i, (1 / (Fintype.card (Bool × α) : ℝ)) *
      (1 / (Fintype.card (Fin K → Bool × α) : ℝ)) * (1 / (Fintype.card α : ℝ)) *
        (bernoulli ρ₁ h0' h1').prob (E p i).2.2.2) * Ξ (E p)) _ (fun p => rfl)]
  simp only [Fintype.sum_prod_type, FinProb.expect, FinProb.pi, Finset.expect_eq_sum_div_card,
    Finset.card_univ, Finset.sum_div]
  refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ =>
    Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun w _ =>
      Finset.sum_congr rfl fun b _ => ?_
  simp only [E, Equiv.coe_fn_mk]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hN₁ : (Fintype.card ((ι → Bool) × (ι → α)) : ℝ) =
      (Fintype.card (Bool × α) : ℝ) ^ Fintype.card ι := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool]; push_cast; ring
  have hN₂ : (Fintype.card (Fin K → (ι → Bool) × (ι → α)) : ℝ) =
      (Fintype.card (Fin K → Bool × α) : ℝ) ^ Fintype.card ι := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast; ring
  have hN₃ : (Fintype.card (ι → α) : ℝ) = (Fintype.card α : ℝ) ^ Fintype.card ι := by
    simp only [Fintype.card_fun]; push_cast; ring
  rw [hN₁, hN₂, hN₃]
  have h₁ : (0 : ℝ) < Fintype.card (Bool × α) := Nat.cast_pos.2 Fintype.card_pos
  have h₂ : (0 : ℝ) < Fintype.card (Fin K → Bool × α) := Nat.cast_pos.2 Fintype.card_pos
  have h₃ : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  simp only [one_div, mul_pow, inv_pow]
  field_simp


private lemma it_sum_pi_push {κ β γ : Type} [Fintype κ] [DecidableEq κ] [Fintype β] [Fintype γ]
    [DecidableEq γ] (ν : β → ℝ) (ψ : β → γ) (Φ : (κ → γ) → ℝ) :
    ∑ x : κ → β, (∏ i, ν (x i)) * Φ (fun i => ψ (x i)) =
      ∑ s : κ → γ, (∏ i, ∑ a ∈ Finset.univ.filter (fun a => ψ a = s i), ν a) * Φ s := by
  rw [← Finset.sum_fiberwise Finset.univ (fun x : κ → β => fun i => ψ (x i))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_univ_sum, Finset.sum_mul]
  have hfib : (Finset.univ.filter fun x : κ → β => (fun i => ψ (x i)) = s) =
      Fintype.piFinset fun i => Finset.univ.filter fun a => ψ a = s i := by
    ext x
    simp [Fintype.mem_piFinset, funext_iff]
  rw [hfib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have : (fun i => ψ (x i)) = s := by
    funext i
    exact (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hx i)).2
  rw [this]

omit [DecidableEq α] in

private lemma it_sum_loc (F : Bool × Bool × α → ℝ) :
    ∑ l, F l = ∑ z, F (true, true, z) + ∑ z, F (true, false, z) + ∑ z, F (false, true, z) +
      ∑ z, F (false, false, z) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

private lemma it_H_inr [Nonempty α] (P : Bool → Bool → Bool) {ρ₁ : ℝ} (h0' : 0 ≤ ρ₁)
    (h1' : ρ₁ ≤ 1) (l : Bool × Bool × α) :
    (1 / (Fintype.card α : ℝ)) * ∑ w : α, ∑ b : Bool,
        (bernoulli ρ₁ h0' h1').prob b * (if itPhi P l w b = Sum.inr () then 1 else 0) =
      if P l.1 l.2.1 = true then ρ₁ else 0 := by
  have hA : (Fintype.card α : ℝ) ≠ 0 := by positivity
  have hb : ∀ w : α, ∑ b : Bool,
      (bernoulli ρ₁ h0' h1').prob b * (if itPhi P l w b = Sum.inr () then 1 else 0) =
        if P l.1 l.2.1 = true then ρ₁ else 0 := by
    intro w
    rw [Fintype.sum_bool]
    cases h : P l.1 l.2.1 <;> simp [itPhi, h, bernoulli]
  simp only [hb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

private lemma it_H_inl [Nonempty α] (P : Bool → Bool → Bool) (hP : ∀ s, P false s = false)
    {ρ₁ : ℝ} (h0' : 0 ≤ ρ₁) (h1' : ρ₁ ≤ 1) (l : Bool × Bool × α) (a : α) :
    (1 / (Fintype.card α : ℝ)) * ∑ w : α, ∑ b : Bool,
        (bernoulli ρ₁ h0' h1').prob b * (if itPhi P l w b = Sum.inl a then 1 else 0) =
      if l.1 = true then (1 - if P true l.2.1 = true then ρ₁ else 0) / Fintype.card α
      else if l.2.2 = a then 1 else 0 := by
  have hA : (Fintype.card α : ℝ) ≠ 0 := by positivity
  obtain ⟨r, s, z⟩ := l
  cases r
  · have hb : ∀ w : α, ∑ b : Bool,
        (bernoulli ρ₁ h0' h1').prob b * (if itPhi P (false, s, z) w b = Sum.inl a then 1 else 0) =
          if z = a then 1 else 0 := by
      intro w
      rw [Fintype.sum_bool]
      by_cases hz : z = a <;> simp [itPhi, hP, hz, bernoulli]
    simp only [hb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Bool.false_eq_true,
      ↓reduceIte]
    field_simp
  · have hb : ∀ w : α, ∑ b : Bool,
        (bernoulli ρ₁ h0' h1').prob b * (if itPhi P (true, s, z) w b = Sum.inl a then 1 else 0) =
          (1 - if P true s = true then ρ₁ else 0) * (if w = a then 1 else 0) := by
      intro w
      rw [Fintype.sum_bool]
      by_cases hw : w = a <;> cases h : P true s <;> simp [itPhi, h, hw, bernoulli]
    simp only [hb, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp


private lemma it_coord_law [Nonempty α] (P : Bool → Bool → Bool) (hP : ∀ s, P false s = false)
    (t : ℕ) {ρ₁ : ℝ} (h0' : 0 ≤ ρ₁) (h1' : ρ₁ ≤ 1) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hρ : ρ = ((if P true true = true then (1 / 2 : ℝ) ^ (t + 1) else 0) +
      (if P true false = true then (1 / 2 : ℝ) ^ (t + 1) else 0)) * ρ₁)
    (v : α ⊕ Unit) :
    ∑ l, itLaw t l * ((1 / (Fintype.card α : ℝ)) * ∑ w : α, ∑ b : Bool,
        (bernoulli ρ₁ h0' h1').prob b * (if itPhi P l w b = v then 1 else 0)) =
      (swapFixLaw ρ h0 h1).prob v := by
  have hA : (Fintype.card α : ℝ) ≠ 0 := by positivity
  obtain ⟨p, hp⟩ : ∃ p, (1 / 2 : ℝ) ^ (t + 1) = p := ⟨_, rfl⟩
  have e2 : (1 / 2 : ℝ) ^ t = 2 * p := by rw [← hp, pow_succ]; ring
  rw [hp] at hρ
  rw [it_sum_loc]
  simp only [itLaw, ↓reduceIte, Bool.false_eq_true, hp, e2, zero_div, zero_mul,
    Finset.sum_const_zero, add_zero]
  rcases v with a | u
  · simp only [it_H_inl P hP h0' h1', ↓reduceIte, Bool.false_eq_true, swapFixLaw,
      Sum.elim_inl, hρ]
    by_cases hTT : P true true = true <;> by_cases hTF : P true false = true <;>
      simp only [hTT, hTF, Bool.false_eq_true, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ] <;>
      field_simp <;> ring
  · simp only [it_H_inr P h0' h1', hP, Bool.false_eq_true, ↓reduceIte, mul_zero,
      swapFixLaw, Sum.elim_inr, hρ]
    by_cases hTT : P true true = true <;> by_cases hTF : P true false = true <;>
      simp only [hTT, hTF, Bool.false_eq_true, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_zero, add_zero, zero_add] <;>
      (field_simp; try ring)


private lemma it_weight [Nonempty α] {K t : ℕ} (ht : t ≤ K) (P : Bool → Bool → Bool)
    (hP : ∀ s, P false s = false) {ρ₁ : ℝ} (h0' : 0 ≤ ρ₁) (h1' : ρ₁ ≤ 1) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1)
    (hρ : ρ = ((if P true true = true then (1 / 2 : ℝ) ^ (t + 1) else 0) +
      (if P true false = true then (1 / 2 : ℝ) ^ (t + 1) else 0)) * ρ₁)
    (v : α ⊕ Unit) :
    ∑ a ∈ Finset.univ.filter (fun a : (Bool × α) × (Fin K → Bool × α) × α × Bool =>
        itPhi P (itLocRun a.1 a.2.1 t) a.2.2.1 a.2.2.2 = v),
      (1 / (Fintype.card (Bool × α) : ℝ)) * (1 / (Fintype.card (Fin K → Bool × α) : ℝ)) *
        (1 / (Fintype.card α : ℝ)) * (bernoulli ρ₁ h0' h1').prob a.2.2.2 =
      (swapFixLaw ρ h0 h1).prob v := by
  rw [← it_coord_law P hP t h0' h1' h0 h1 hρ v, ← it_law_runK ht, Finset.sum_filter]
  simp only [Fintype.sum_prod_type, Finset.expect_eq_sum_div_card, Finset.card_univ,
    Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ =>
    Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun w _ =>
      Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> ring


private lemma it_law_general [Nonempty α] (f : (ι → α) → ℂ) {K t : ℕ} (ht : t ≤ K) {ρ₁ ρ : ℝ}
    (h0' : 0 ≤ ρ₁) (h1' : ρ₁ ≤ 1) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (P : Bool → Bool → Bool)
    (hP : ∀ s, P false s = false)
    (hρ : ρ = ((if P true true = true then (1 / 2 : ℝ) ^ (t + 1) else 0) +
      (if P true false = true then (1 / 2 : ℝ) ^ (t + 1) else 0)) * ρ₁)
    (base : SwapIterState ι α → Finset ι)
    (hbase : ∀ st : SwapIterState ι α, st.S ⊆ st.R →
      ∀ i, i ∈ base st ↔ P (decide (i ∈ st.R)) (decide (i ∈ st.S)) = true)
    (Ψ : Finset ι → ((ι → α) → ℂ) → ℝ) :
    𝔼 c₀ : SwapCoins ι α, 𝔼 ω : Fin K → SwapCoins ι α, 𝔼 w : ι → α,
        ((bernoulli ρ₁ h0' h1').pi ι).expect (fun b =>
          Ψ (swapIterLive (base (swapIterRun c₀ ω t)) b)
            (swapIterFun f (swapIterLive (base (swapIterRun c₀ ω t)) b)
              (swapIterZ (swapIterRun c₀ ω t) (swapIterLive (base (swapIterRun c₀ ω t)) b) w))) =
      ((swapFixLaw ρ h0 h1).pi ι).expect (fun s =>
        Ψ (swapFixLive s) (swapIterFun f (swapFixLive s) (swapFixZ s))) := by
  let ψ : (Bool × α) × (Fin K → Bool × α) × α × Bool → α ⊕ Unit :=
    fun a => itPhi P (itLocRun a.1 a.2.1 t) a.2.2.1 a.2.2.2
  let Φ : (ι → α ⊕ Unit) → ℝ := fun s =>
    Ψ (swapFixLive s) (swapIterFun f (swapFixLive s) (swapFixZ s))
  let ν : (Bool × α) × (Fin K → Bool × α) × α × Bool → ℝ := fun a =>
    (1 / (Fintype.card (Bool × α) : ℝ)) * (1 / (Fintype.card (Fin K → Bool × α) : ℝ)) *
      (1 / (Fintype.card α : ℝ)) * (bernoulli ρ₁ h0' h1').prob a.2.2.2
  have hstep : 𝔼 c₀ : SwapCoins ι α, 𝔼 ω : Fin K → SwapCoins ι α, 𝔼 w : ι → α,
      ((bernoulli ρ₁ h0' h1').pi ι).expect (fun b =>
        Ψ (swapIterLive (base (swapIterRun c₀ ω t)) b)
          (swapIterFun f (swapIterLive (base (swapIterRun c₀ ω t)) b)
            (swapIterZ (swapIterRun c₀ ω t) (swapIterLive (base (swapIterRun c₀ ω t)) b) w))) =
      𝔼 c₀ : SwapCoins ι α, 𝔼 ω : Fin K → SwapCoins ι α, 𝔼 w : ι → α,
        ((bernoulli ρ₁ h0' h1').pi ι).expect (fun b =>
          (fun x : ι → (Bool × α) × (Fin K → Bool × α) × α × Bool => Φ (fun i => ψ (x i)))
            (fun i => ((c₀.1 i, c₀.2 i), (fun s => ((ω s).1 i, (ω s).2 i)), w i, b i))) := by
    refine Finset.expect_congr rfl fun c₀ _ => Finset.expect_congr rfl fun ω _ =>
      Finset.expect_congr rfl fun w _ => ?_
    unfold FinProb.expect
    refine Finset.sum_congr rfl fun b _ => ?_
    beta_reduce
    rw [it_integrand f Ψ P (swapIterRun c₀ ω t) _
      (hbase _ (swapIterRun_S_subset c₀ ω t)) w b]
    simp only [it_run_loc, Φ, ψ]
  rw [hstep, it_factor h0' h1' (fun x => Φ (fun i => ψ (x i)))]
  refine (it_sum_pi_push ν ψ Φ).trans ?_
  simp only [FinProb.expect, FinProb.pi]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  exact Finset.prod_congr rfl fun i _ => it_weight ht P hP h0' h1' h0 h1 hρ (s i)


theorem swapIterRun_law_R [Nonempty α] (f : (ι → α) → ℂ) {K t : ℕ} (ht : t ≤ K) {ρ₁ ρ : ℝ}
    (h0' : 0 ≤ ρ₁) (h1' : ρ₁ ≤ 1) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hρ : ρ = (1 / 2) ^ t * ρ₁)
    (Ψ : Finset ι → ((ι → α) → ℂ) → ℝ) :
    𝔼 c₀ : SwapCoins ι α, 𝔼 ω : Fin K → SwapCoins ι α, 𝔼 w : ι → α,
        ((bernoulli ρ₁ h0' h1').pi ι).expect (fun b =>
          Ψ (swapIterLive (swapIterRun c₀ ω t).R b)
            (swapIterFun f (swapIterLive (swapIterRun c₀ ω t).R b)
              (swapIterZ (swapIterRun c₀ ω t) (swapIterLive (swapIterRun c₀ ω t).R b) w))) =
      ((swapFixLaw ρ h0 h1).pi ι).expect (fun s =>
        Ψ (swapFixLive s) (swapIterFun f (swapFixLive s) (swapFixZ s))) := by
  refine it_law_general f ht h0' h1' h0 h1 (fun r _ => r) (fun _ => rfl) ?_
    (fun st => st.R) (fun st _ i => by simp) Ψ
  rw [hρ, pow_succ]
  simp only [↓reduceIte]
  ring


theorem swapIterRun_law_S [Nonempty α] (f : (ι → α) → ℂ) {K t : ℕ} (ht : t ≤ K) {ρ₁ ρ : ℝ}
    (h0' : 0 ≤ ρ₁) (h1' : ρ₁ ≤ 1) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hρ : ρ = (1 / 2) ^ (t + 1) * ρ₁)
    (Ψ : Finset ι → ((ι → α) → ℂ) → ℝ) :
    𝔼 c₀ : SwapCoins ι α, 𝔼 ω : Fin K → SwapCoins ι α, 𝔼 w : ι → α,
        ((bernoulli ρ₁ h0' h1').pi ι).expect (fun b =>
          Ψ (swapIterLive (swapIterRun c₀ ω t).S b)
            (swapIterFun f (swapIterLive (swapIterRun c₀ ω t).S b)
              (swapIterZ (swapIterRun c₀ ω t) (swapIterLive (swapIterRun c₀ ω t).S b) w))) =
      ((swapFixLaw ρ h0 h1).pi ι).expect (fun s =>
        Ψ (swapFixLive s) (swapIterFun f (swapFixLive s) (swapFixZ s))) := by
  refine it_law_general f ht h0' h1' h0 h1 (fun r s => r && s) (fun _ => rfl) ?_
    (fun st => st.S) (fun st hSR i => ?_) Ψ
  · rw [hρ]
    simp
  · by_cases h : i ∈ st.S
    · simp [h, hSR h]
    · simp [h]


theorem swapIterRun_law_T [Nonempty α] (f : (ι → α) → ℂ) {K t : ℕ} (ht : t ≤ K) {ρ₁ ρ : ℝ}
    (h0' : 0 ≤ ρ₁) (h1' : ρ₁ ≤ 1) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hρ : ρ = (1 / 2) ^ (t + 1) * ρ₁)
    (Ψ : Finset ι → ((ι → α) → ℂ) → ℝ) :
    𝔼 c₀ : SwapCoins ι α, 𝔼 ω : Fin K → SwapCoins ι α, 𝔼 w : ι → α,
        ((bernoulli ρ₁ h0' h1').pi ι).expect (fun b =>
          Ψ (swapIterLive ((swapIterRun c₀ ω t).R \ (swapIterRun c₀ ω t).S) b)
            (swapIterFun f (swapIterLive ((swapIterRun c₀ ω t).R \ (swapIterRun c₀ ω t).S) b)
              (swapIterZ (swapIterRun c₀ ω t)
                (swapIterLive ((swapIterRun c₀ ω t).R \ (swapIterRun c₀ ω t).S) b) w))) =
      ((swapFixLaw ρ h0 h1).pi ι).expect (fun s =>
        Ψ (swapFixLive s) (swapIterFun f (swapFixLive s) (swapFixZ s))) := by
  refine it_law_general f ht h0' h1' h0 h1 (fun r s => r && !s) (fun _ => rfl) ?_
    (fun st => st.R \ st.S) (fun st _ i => by simp) Ψ
  rw [hρ]
  simp

end SwapIter

end TrackB

end RestrictedPolynomials

end

end


section

/- RestrictedPolynomials.TrackB.SwapTlarge -/
section

open Finset

open scoped BigOperators NNRat

noncomputable section

namespace RestrictedPolynomials

namespace TrackB

section SwapTlarge

variable {α : Type} [Fintype α] [DecidableEq α] {ι : Type} [Fintype ι] [DecidableEq ι]


def swapIterGood (C γ : ℝ) (T : ℕ) (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ)
    (c₀ : SwapCoins ι α) (ω : Fin T → SwapCoins ι α) : Prop :=
  ∀ t, t < swapIterTau γ T sel f c₀ ω →
    swapIterPhi C sel f (swapIterRun c₀ ω t) t + γ ^ 2 / 4 ≤
        swapIterPhi C sel f (swapIterRun c₀ ω (t + 1)) (t + 1) ∧
      γ ^ 2 / (18 * C) * l2sq (swapIterF f (swapIterRun c₀ ω t)) ≤
        l2sq (swapIterF f (swapIterRun c₀ ω (t + 1)))


def swapIterOutcome (θ ε γ : ℝ) (T : ℕ) (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ)
    (c₀ : SwapCoins ι α) (ω : Fin T → SwapCoins ι α) : Prop :=
  (swapIterTau γ T sel f c₀ ω = T ∧
      swapIterNV f (swapIterRun c₀ ω 0) + θ * ε ^ 5 ≤ swapIterNV f (swapIterRun c₀ ω T) ∧
      ∀ t, t ≤ T → (γ ^ 2 / (18 * (θ * ε ^ 5)⁻¹)) ^ t * l2sq f ≤
        l2sq (swapIterF f (swapIterRun c₀ ω t))) ∨
    (1 ≤ swapIterTau γ T sel f c₀ ω ∧ swapIterTau γ T sel f c₀ ω < T ∧
      ((val (swapIterDelta sel f (swapIterRun c₀ ω (swapIterTau γ T sel f c₀ ω))
          (swapIterTau γ T sel f c₀ ω))
        (swapIterDelta sel f (swapIterRun c₀ ω (swapIterTau γ T sel f c₀ ω))
          (swapIterTau γ T sel f c₀ ω))
        (swapIterDelta sel f (swapIterRun c₀ ω (swapIterTau γ T sel f c₀ ω))
          (swapIterTau γ T sel f c₀ ω))
        (swapIterDelta sel f (swapIterRun c₀ ω (swapIterTau γ T sel f c₀ ω))
          (swapIterTau γ T sel f c₀ ω))).re) ^ (1 / 2 : ℝ) <
        γ * l2sq (swapIterF f (swapIterRun c₀ ω (swapIterTau γ T sel f c₀ ω))) ∧
      swapIterNV f (swapIterRun c₀ ω 0) - θ * ε ^ 5 ≤
        swapIterNV f (swapIterRun c₀ ω (swapIterTau γ T sel f c₀ ω)) ∧
      ∀ t, t ≤ swapIterTau γ T sel f c₀ ω → (γ ^ 2 / (18 * (θ * ε ^ 5)⁻¹)) ^ t * l2sq f ≤
        l2sq (swapIterF f (swapIterRun c₀ ω t)))


private def tlSucc (C γ : ℝ) (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ) {K : ℕ}
    (c₀ : SwapCoins ι α) (ω : Fin K → SwapCoins ι α) (t : ℕ) : Prop :=
  swapIterPhi C sel f (swapIterRun c₀ ω t) t + γ ^ 2 / 4 ≤
      swapIterPhi C sel f (swapIterRun c₀ ω (t + 1)) (t + 1) ∧
    γ ^ 2 / (18 * C) * l2sq (swapIterF f (swapIterRun c₀ ω t)) ≤
      l2sq (swapIterF f (swapIterRun c₀ ω (t + 1)))


private def tlEvent (C γ : ℝ) (T : ℕ) (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ) (k : ℕ)
    (c₀ : SwapCoins ι α) (ω : Fin T → SwapCoins ι α) : Prop :=
  ∀ t, t < k → t < swapIterTau γ T sel f c₀ ω → tlSucc C γ sel f c₀ ω t


private lemma tl_ind_mono {A₁ A₂ : Prop} {d₁ : Decidable A₁} {d₂ : Decidable A₂} (h : A₁ → A₂) :
    (@ite ℝ A₁ d₁ 1 0) ≤ (@ite ℝ A₂ d₂ 1 0) := by
  by_cases hA : A₁
  · rw [if_pos hA, if_pos (h hA)]
  · rw [if_neg hA]; split_ifs <;> norm_num

private lemma tl_l2sq_le_of_bound {κ β : Type} [Fintype κ] [DecidableEq κ] [Fintype β]
    [DecidableEq β] (F : (κ → β) → ℂ) {B : ℝ} (hB : ∀ x, ‖F x‖ ≤ B) : l2sq F ≤ B ^ 2 := by
  rw [l2sq]
  rcases isEmpty_or_nonempty (κ → β) with hn | hn
  · simp only [Finset.univ_eq_empty, Finset.expect_empty]
    positivity
  · calc 𝔼 x : κ → β, ‖F x‖ ^ 2 ≤ 𝔼 _x : κ → β, B ^ 2 :=
          Finset.expect_le_expect (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hB x) 2)
      _ = B ^ 2 := Fintype.expect_const _

private lemma tl_val_rpow_half_le_l2sq {κ β : Type} [Fintype κ] [DecidableEq κ] [Fintype β]
    [DecidableEq β] (F : (κ → β) → ℂ) : ((val F F F F).re) ^ (1 / 2 : ℝ) ≤ l2sq F := by
  rw [← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_iff.2 ⟨l2sq_nonneg F, ?_⟩
  refine (Complex.re_le_norm _).trans ((norm_val_le F F F F).trans_eq ?_)
  have h2 : Real.sqrt (l2sq F) * Real.sqrt (l2sq F) = l2sq F :=
    Real.mul_self_sqrt (l2sq_nonneg F)
  calc _ = (Real.sqrt (l2sq F) * Real.sqrt (l2sq F)) *
        (Real.sqrt (l2sq F) * Real.sqrt (l2sq F)) := by ring
    _ = _ := by rw [h2]; ring

omit [Fintype α] [DecidableEq α] in


private lemma tl_F_zero (f : (ι → α) → ℂ) {K : ℕ} (c₀ : SwapCoins ι α)
    (ω : Fin K → SwapCoins ι α) : swapIterF f (swapIterRun c₀ ω 0) = f := by
  funext x
  simp [swapIterF, swapIterFun, swapIterRun, swapIterInit]

omit [DecidableEq α] in


private lemma tl_trunc_zero {J : Finset ι} {g : (ι → α) → ℂ} (d : SwapSvdData J g) :
    d.trunc 0 = 0 := by
  funext x
  simp [SwapSvdData.trunc, SwapSvdData.truncOn]


private lemma tl_delta_zero (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ) (st : SwapIterState ι α) :
    swapIterDelta sel f st 0 = swapIterF f st := by
  funext x
  simp only [swapIterDelta, tl_trunc_zero, Pi.zero_apply, sub_zero]

omit [Fintype α] [DecidableEq α] in


private lemma tl_run_update {K : ℕ} (c₀ : SwapCoins ι α) (ω : Fin K → SwapCoins ι α) {k : ℕ}
    (hk : k < K) (v : SwapCoins ι α) :
    ∀ s ≤ k, swapIterRun c₀ (Function.update ω ⟨k, hk⟩ v) s = swapIterRun c₀ ω s := by
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro hs
    have h1 : s < K := by omega
    simp only [swapIterRun, h1, ↓reduceDIte]
    rw [ih (by omega), Function.update_of_ne]
    intro h
    rw [Fin.ext_iff] at h
    simp only at h
    omega

omit [Fintype α] [DecidableEq α] in


private lemma tl_run_update_succ {K : ℕ} (c₀ : SwapCoins ι α) (ω : Fin K → SwapCoins ι α) {k : ℕ}
    (hk : k < K) (v : SwapCoins ι α) :
    swapIterRun c₀ (Function.update ω ⟨k, hk⟩ v) (k + 1) = swapIterStep (swapIterRun c₀ ω k) v := by
  simp only [swapIterRun, hk, ↓reduceDIte]
  rw [tl_run_update c₀ ω hk v k le_rfl, Function.update_self]


private lemma tl_lt_tau_iff (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ) {γ : ℝ} {T K : ℕ}
    (c₀ : SwapCoins ι α) (ω : Fin K → SwapCoins ι α) (t : ℕ) :
    t < swapIterTau γ T sel f c₀ ω ↔
      ∀ s ≤ t, ¬ swapIterStopped γ T sel f (swapIterRun c₀ ω s) s := by
  have hne : {s | swapIterStopped γ T sel f (swapIterRun c₀ ω s) s}.Nonempty :=
    ⟨T, show swapIterStopped γ T sel f (swapIterRun c₀ ω T) T from Or.inr le_rfl⟩
  constructor
  · intro ht s hs hstop
    have := Nat.sInf_le (s := {s | swapIterStopped γ T sel f (swapIterRun c₀ ω s) s}) hstop
    unfold swapIterTau at ht
    omega
  · intro h
    by_contra hcon
    exact h _ (not_lt.1 hcon) (Nat.sInf_mem hne)


private lemma tl_tau_le (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ) {γ : ℝ} {T K : ℕ}
    (c₀ : SwapCoins ι α) (ω : Fin K → SwapCoins ι α) : swapIterTau γ T sel f c₀ ω ≤ T :=
  Nat.sInf_le (show swapIterStopped γ T sel f (swapIterRun c₀ ω T) T from Or.inr le_rfl)


private lemma tl_tau_stopped (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ) {γ : ℝ} {T K : ℕ}
    (c₀ : SwapCoins ι α) (ω : Fin K → SwapCoins ι α) :
    swapIterStopped γ T sel f (swapIterRun c₀ ω (swapIterTau γ T sel f c₀ ω))
      (swapIterTau γ T sel f c₀ ω) :=
  Nat.sInf_mem (s := {s | swapIterStopped γ T sel f (swapIterRun c₀ ω s) s})
    ⟨T, show swapIterStopped γ T sel f (swapIterRun c₀ ω T) T from Or.inr le_rfl⟩


private lemma tl_lt_tau_congr (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ) {γ : ℝ} {T K : ℕ}
    (c₀ : SwapCoins ι α) (ω₁ ω₂ : Fin K → SwapCoins ι α) (k : ℕ)
    (h : ∀ s ≤ k, swapIterRun c₀ ω₁ s = swapIterRun c₀ ω₂ s) (t : ℕ) (ht : t ≤ k) :
    t < swapIterTau γ T sel f c₀ ω₁ ↔ t < swapIterTau γ T sel f c₀ ω₂ := by
  rw [tl_lt_tau_iff, tl_lt_tau_iff]
  constructor
  · intro H s hs
    rw [← h s (hs.trans ht)]
    exact H s hs
  · intro H s hs
    rw [h s (hs.trans ht)]
    exact H s hs


private lemma tl_norm_chain (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ) {C γ : ℝ} {K : ℕ}
    (c₀ : SwapCoins ι α) (ω : Fin K → SwapCoins ι α) (hx0 : 0 ≤ γ ^ 2 / (18 * C)) (k : ℕ)
    (h : ∀ t < k, tlSucc C γ sel f c₀ ω t) :
    ∀ t ≤ k, (γ ^ 2 / (18 * C)) ^ t * l2sq f ≤ l2sq (swapIterF f (swapIterRun c₀ ω t)) := by
  intro t
  induction t with
  | zero => intro _; rw [pow_zero, one_mul, tl_F_zero]
  | succ t ih =>
    intro ht
    have h1 := (h t ht).2
    calc (γ ^ 2 / (18 * C)) ^ (t + 1) * l2sq f
        = γ ^ 2 / (18 * C) * ((γ ^ 2 / (18 * C)) ^ t * l2sq f) := by ring
      _ ≤ γ ^ 2 / (18 * C) * l2sq (swapIterF f (swapIterRun c₀ ω t)) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) hx0
      _ ≤ _ := h1


private lemma tl_phi_chain (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ) {C γ : ℝ} {K : ℕ}
    (c₀ : SwapCoins ι α) (ω : Fin K → SwapCoins ι α) (k : ℕ)
    (h : ∀ t < k, tlSucc C γ sel f c₀ ω t) :
    ∀ t ≤ k, swapIterPhi C sel f (swapIterRun c₀ ω 0) 0 + (t : ℝ) * (γ ^ 2 / 4) ≤
      swapIterPhi C sel f (swapIterRun c₀ ω t) t := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have h1 := (h t ht).1
    have h2 := ih (by omega)
    push_cast
    linarith


private lemma tl_phi_le (C : ℝ) (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ)
    (st : SwapIterState ι α) (t : ℕ) : swapIterPhi C sel f st t ≤ C * swapIterNV f st := by
  unfold swapIterPhi swapIterNV
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right
    (by linarith [l2sq_nonneg (swapIterDelta sel f st t)]) (l2sq_nonneg _)


private lemma tl_phi_zero (C : ℝ) (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ) {K : ℕ}
    (c₀ : SwapCoins ι α) (ω : Fin K → SwapCoins ι α) (hL : 0 < l2sq f) :
    swapIterPhi C sel f (swapIterRun c₀ ω 0) 0 = C * swapIterNV f (swapIterRun c₀ ω 0) - 1 := by
  unfold swapIterPhi swapIterNV
  rw [tl_delta_zero, tl_F_zero]
  field_simp


private lemma tl_scale {P C a b d : ℝ} (hP : 0 < P) (hCP : C * P = 1) (h : C * a + d ≤ C * b) :
    a + P * d ≤ b := by
  have h1 := mul_le_mul_of_nonneg_left h hP.le
  have e1 : P * (C * a + d) = a + P * d := by
    rw [mul_add, ← mul_assoc, mul_comm P C, hCP, one_mul]
  have e2 : P * (C * b) = b := by rw [← mul_assoc, mul_comm P C, hCP, one_mul]
  linarith


private lemma tl_resample {X : Type} [Fintype X] [Nonempty X] {n : ℕ} (i : Fin n)
    (G : (Fin n → X) → ℝ) :
    𝔼 ω : Fin n → X, 𝔼 v : X, G (Function.update ω i v) = 𝔼 ω : Fin n → X, G ω := by
  let e : (Fin n → X) × X ≃ (Fin n → X) × X :=
    { toFun := fun p => (Function.update p.1 i p.2, p.1 i)
      invFun := fun p => (Function.update p.1 i p.2, p.1 i)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  calc 𝔼 ω : Fin n → X, 𝔼 v : X, G (Function.update ω i v)
      = 𝔼 p : (Fin n → X) × X, G (Function.update p.1 i p.2) := by
        rw [← Finset.univ_product_univ, Finset.expect_product]
    _ = 𝔼 p : (Fin n → X) × X, G p.1 := Fintype.expect_equiv e _ _ (fun p => rfl)
    _ = 𝔼 ω : Fin n → X, G ω := by
        rw [← Finset.univ_product_univ, Finset.expect_product]
        simp only [Fintype.expect_const]

open scoped Classical in


private lemma tl_step (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ) {B C γ : ℝ} {T : ℕ}
    (hB : ∀ x, ‖f x‖ ≤ B) (hC : 1 < C) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hq1 : γ ^ 4 * (γ ^ 2 / (18 * C)) ^ T * l2sq f / (36 * C * B ^ 2) ≤ 1)
    (k : ℕ) (hk : k < T) (c₀ : SwapCoins ι α) (ω : Fin T → SwapCoins ι α)
    (hE : tlEvent C γ T sel f k c₀ ω) :
    γ ^ 4 * (γ ^ 2 / (18 * C)) ^ T * l2sq f / (36 * C * B ^ 2) ≤
      𝔼 v : SwapCoins ι α,
        if tlEvent C γ T sel f (k + 1) c₀ (Function.update ω ⟨k, hk⟩ v) then (1 : ℝ) else 0 := by
  have hC0 : 0 < C := by linarith
  have hx0 : 0 ≤ γ ^ 2 / (18 * C) := by positivity
  have hx1 : γ ^ 2 / (18 * C) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have : Nonempty (SwapCoins ι α) := ⟨ω ⟨k, hk⟩⟩

  have hrun : ∀ v, ∀ s ≤ k,
      swapIterRun c₀ (Function.update ω ⟨k, hk⟩ v) s = swapIterRun c₀ ω s :=
    fun v s hs => tl_run_update c₀ ω hk v s hs
  have hsucc : ∀ v, ∀ t < k, tlSucc C γ sel f c₀ ω t →
      tlSucc C γ sel f c₀ (Function.update ω ⟨k, hk⟩ v) t := by
    intro v t ht h
    unfold tlSucc at h ⊢
    rw [hrun v t ht.le, hrun v (t + 1) ht]
    exact h
  have htau : ∀ v, ∀ t ≤ k, (t < swapIterTau γ T sel f c₀ (Function.update ω ⟨k, hk⟩ v) ↔
      t < swapIterTau γ T sel f c₀ ω) :=
    fun v t ht => tl_lt_tau_congr sel f c₀ _ ω k (hrun v) t ht
  by_cases hτ : k < swapIterTau γ T sel f c₀ ω
  ·
    have hall : ∀ t < k, tlSucc C γ sel f c₀ ω t := fun t ht => hE t ht (lt_trans ht hτ)
    have hnorm : (γ ^ 2 / (18 * C)) ^ k * l2sq f ≤ l2sq (swapIterF f (swapIterRun c₀ ω k)) :=
      tl_norm_chain sel f c₀ ω hx0 k hall k le_rfl
    have hstop : γ * l2sq (swapIterF f (swapIterRun c₀ ω k)) ≤
        ((val (swapIterDelta sel f (swapIterRun c₀ ω k) k)
          (swapIterDelta sel f (swapIterRun c₀ ω k) k)
          (swapIterDelta sel f (swapIterRun c₀ ω k) k)
          (swapIterDelta sel f (swapIterRun c₀ ω k) k)).re) ^ (1 / 2 : ℝ) := by
      have h := (tl_lt_tau_iff sel f c₀ ω k).1 hτ k le_rfl
      unfold swapIterStopped at h
      exact not_lt.1 fun h' => h (Or.inl h')
    have hstep := swapIter_step_success sel f hB hC hγ0 hγ1 (swapIterRun c₀ ω k)
      (swapIterRun_S_subset c₀ ω k) k hstop
    refine le_trans ?_ (hstep.trans (Finset.expect_le_expect fun v _ => tl_ind_mono ?_))
    ·
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hxk : (γ ^ 2 / (18 * C)) ^ T ≤ (γ ^ 2 / (18 * C)) ^ k :=
        pow_le_pow_of_le_one hx0 hx1 hk.le
      have hL0 := l2sq_nonneg f
      calc γ ^ 4 * (γ ^ 2 / (18 * C)) ^ T * l2sq f
          ≤ γ ^ 4 * ((γ ^ 2 / (18 * C)) ^ k * l2sq f) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxk hL0) (by positivity)
        _ ≤ γ ^ 4 * l2sq (swapIterF f (swapIterRun c₀ ω k)) :=
            mul_le_mul_of_nonneg_left hnorm (by positivity)
    · intro hs t ht htv
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht' | rfl
      · exact hsucc v t ht' (hE t ht' ((htau v t ht'.le).1 htv))
      · unfold tlSucc
        rw [hrun v t le_rfl, tl_run_update_succ c₀ ω hk v]
        exact hs
  ·
    have hone : ∀ v, tlEvent C γ T sel f (k + 1) c₀ (Function.update ω ⟨k, hk⟩ v) := by
      intro v t ht htv
      have ht' : t ≤ k := Nat.lt_succ_iff.1 ht
      have h1 : t < swapIterTau γ T sel f c₀ ω := (htau v t ht').1 htv
      have h2 : t < k := lt_of_lt_of_le h1 (not_lt.1 hτ)
      exact hsucc v t h2 (hE t h2 h1)
    have h1 : (𝔼 v : SwapCoins ι α,
        if tlEvent C γ T sel f (k + 1) c₀ (Function.update ω ⟨k, hk⟩ v) then (1 : ℝ) else 0) = 1 := by
      rw [Finset.expect_congr rfl (fun v _ => if_pos (hone v)), Fintype.expect_const]
    rw [h1]
    exact hq1

open scoped Classical in


theorem swapTlarge_good_prob (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ) {B C γ : ℝ} (T : ℕ)
    (hT : 0 < T) (hB : ∀ x, ‖f x‖ ≤ B) (hC : 1 < C) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (γ ^ 4 * (γ ^ 2 / (18 * C)) ^ T * l2sq f / (36 * C * B ^ 2)) ^ T ≤
      𝔼 c₀ : SwapCoins ι α, 𝔼 ω : Fin T → SwapCoins ι α,
        if swapIterGood C γ T sel f c₀ ω then (1 : ℝ) else 0 := by
  have hC0 : 0 < C := by linarith
  have hL0 := l2sq_nonneg f
  have hq0 : 0 ≤ γ ^ 4 * (γ ^ 2 / (18 * C)) ^ T * l2sq f / (36 * C * B ^ 2) := by positivity
  rcases hL0.eq_or_lt with hL0' | hLpos
  · rw [← hL0', mul_zero, zero_div, zero_pow hT.ne']
    exact Finset.expect_nonneg fun c₀ _ => Finset.expect_nonneg fun ω _ => by
      split_ifs <;> norm_num
  obtain ⟨w₀⟩ : Nonempty (ι → α) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp [l2sq] at hLpos
  have : Nonempty (SwapCoins ι α) := ⟨(fun _ => true, w₀)⟩
  have hLB : l2sq f ≤ B ^ 2 := tl_l2sq_le_of_bound f hB
  have hB2 : 0 < B ^ 2 := lt_of_lt_of_le hLpos hLB
  have hx0 : 0 ≤ γ ^ 2 / (18 * C) := by positivity
  have hx1 : γ ^ 2 / (18 * C) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hq1 : γ ^ 4 * (γ ^ 2 / (18 * C)) ^ T * l2sq f / (36 * C * B ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hγ4 : γ ^ 4 ≤ 1 := pow_le_one₀ hγ0.le hγ1
    have hxT : (γ ^ 2 / (18 * C)) ^ T ≤ 1 := pow_le_one₀ hx0 hx1
    have h1 : γ ^ 4 * (γ ^ 2 / (18 * C)) ^ T ≤ 1 :=
      calc γ ^ 4 * (γ ^ 2 / (18 * C)) ^ T ≤ 1 * 1 :=
            mul_le_mul hγ4 hxT (by positivity) zero_le_one
        _ = 1 := one_mul 1
    calc γ ^ 4 * (γ ^ 2 / (18 * C)) ^ T * l2sq f ≤ 1 * l2sq f :=
          mul_le_mul_of_nonneg_right h1 hL0
      _ ≤ 36 * C * B ^ 2 := by nlinarith
  set q := γ ^ 4 * (γ ^ 2 / (18 * C)) ^ T * l2sq f / (36 * C * B ^ 2) with hq
  have key : ∀ k, k ≤ T → q ^ k ≤ 𝔼 c₀ : SwapCoins ι α, 𝔼 ω : Fin T → SwapCoins ι α,
      if tlEvent C γ T sel f k c₀ ω then (1 : ℝ) else 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have h1 : ∀ c₀ ω, (if tlEvent C γ T sel f 0 c₀ ω then (1 : ℝ) else 0) = 1 :=
        fun c₀ ω => if_pos (fun t ht => absurd ht (Nat.not_lt_zero t))
      simp only [h1, Fintype.expect_const, pow_zero, le_refl]
    | succ k ih =>
      intro hk
      have hkT : k < T := hk
      calc q ^ (k + 1) = q * q ^ k := pow_succ' q k
        _ ≤ q * 𝔼 c₀ : SwapCoins ι α, 𝔼 ω : Fin T → SwapCoins ι α,
              (if tlEvent C γ T sel f k c₀ ω then (1 : ℝ) else 0) :=
            mul_le_mul_of_nonneg_left (ih hkT.le) hq0
        _ = 𝔼 c₀ : SwapCoins ι α, 𝔼 ω : Fin T → SwapCoins ι α,
              q * (if tlEvent C γ T sel f k c₀ ω then (1 : ℝ) else 0) := by
            simp_rw [Finset.mul_expect]
        _ ≤ 𝔼 c₀ : SwapCoins ι α, 𝔼 ω : Fin T → SwapCoins ι α, 𝔼 v : SwapCoins ι α,
              (if tlEvent C γ T sel f (k + 1) c₀ (Function.update ω ⟨k, hkT⟩ v)
                then (1 : ℝ) else 0) := by
            refine Finset.expect_le_expect fun c₀ _ => Finset.expect_le_expect fun ω _ => ?_
            by_cases hE : tlEvent C γ T sel f k c₀ ω
            · rw [if_pos hE, mul_one]
              exact tl_step sel f hB hC hγ0 hγ1 hq1 k hkT c₀ ω hE
            · rw [if_neg hE, mul_zero]
              exact Finset.expect_nonneg fun v _ => by split_ifs <;> norm_num
        _ = 𝔼 c₀ : SwapCoins ι α, 𝔼 ω : Fin T → SwapCoins ι α,
              (if tlEvent C γ T sel f (k + 1) c₀ ω then (1 : ℝ) else 0) := by
            refine Finset.expect_congr rfl fun c₀ _ => ?_
            exact tl_resample ⟨k, hkT⟩
              (fun ω => if tlEvent C γ T sel f (k + 1) c₀ ω then (1 : ℝ) else 0)
  refine (key T le_rfl).trans ?_
  refine Finset.expect_le_expect fun c₀ _ => Finset.expect_le_expect fun ω _ => ?_
  exact tl_ind_mono fun hE t ht => hE t (lt_of_lt_of_le ht (tl_tau_le sel f c₀ ω)) ht


theorem swapTlarge_cases (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ) {B ε θ γ : ℝ} {T : ℕ}
    (hB : ∀ x, ‖f x‖ ≤ B) (hε0 : 0 < ε) (hε1 : ε < 1) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hγ0 : 0 < γ) (hγε : γ < ε ^ 2) (hT : 8 / γ ^ 2 ≤ (T : ℝ)) (hl2 : l2sq f ≤ 1)
    (hv : ε ^ 2 ≤ ((val f f f f).re) ^ (1 / 2 : ℝ))
    (c₀ : SwapCoins ι α) (ω : Fin T → SwapCoins ι α)
    (hG : swapIterGood (θ * ε ^ 5)⁻¹ γ T sel f c₀ ω) :
    swapIterOutcome θ ε γ T sel f c₀ ω := by
  have hP0 : 0 < θ * ε ^ 5 := by positivity
  have hCP : (θ * ε ^ 5)⁻¹ * (θ * ε ^ 5) = 1 := inv_mul_cancel₀ hP0.ne'
  have hC0 : 0 < (θ * ε ^ 5)⁻¹ := inv_pos.2 hP0
  have hall : ∀ t < swapIterTau γ T sel f c₀ ω, tlSucc (θ * ε ^ 5)⁻¹ γ sel f c₀ ω t :=
    fun t ht => hG t ht
  have hvl := tl_val_rpow_half_le_l2sq f
  have hε2 : 0 < ε ^ 2 := by positivity
  have hLf : 0 < l2sq f := by linarith
  have hx0 : 0 ≤ γ ^ 2 / (18 * (θ * ε ^ 5)⁻¹) := by positivity
  have hnorm := tl_norm_chain sel f c₀ ω hx0 _ hall
  have hphi := tl_phi_chain sel f c₀ ω _ hall
  have hphi0 := tl_phi_zero (θ * ε ^ 5)⁻¹ sel f c₀ ω hLf
  have hτT := tl_tau_le sel f (γ := γ) (T := T) c₀ ω
  have hstopτ := tl_tau_stopped sel f (γ := γ) (T := T) c₀ ω

  have hmain : (θ * ε ^ 5)⁻¹ * swapIterNV f (swapIterRun c₀ ω 0) +
      ((swapIterTau γ T sel f c₀ ω : ℝ) * (γ ^ 2 / 4) - 1) ≤
      (θ * ε ^ 5)⁻¹ * swapIterNV f (swapIterRun c₀ ω (swapIterTau γ T sel f c₀ ω)) := by
    have h1 := hphi _ le_rfl
    have h2 := tl_phi_le (θ * ε ^ 5)⁻¹ sel f (swapIterRun c₀ ω (swapIterTau γ T sel f c₀ ω))
      (swapIterTau γ T sel f c₀ ω)
    rw [hphi0] at h1
    linarith
  have hγT : 8 ≤ (T : ℝ) * γ ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at hT
    linarith
  rcases Nat.lt_or_ge (swapIterTau γ T sel f c₀ ω) T with hlt | hge
  ·
    right
    refine ⟨?_, hlt, ?_, ?_, fun t ht => hnorm t ht⟩
    · by_contra h0
      have hτ0 : swapIterTau γ T sel f c₀ ω = 0 := by omega
      have hs := hstopτ
      rw [hτ0] at hs
      unfold swapIterStopped at hs
      rw [tl_delta_zero, tl_F_zero] at hs
      rcases hs with hs | hs
      · have : γ * l2sq f ≤ γ := mul_le_of_le_one_right hγ0.le hl2
        linarith
      · omega
    · rcases hstopτ with hs | hs
      · exact hs
      · omega
    · have hτ0 : (0 : ℝ) ≤ (swapIterTau γ T sel f c₀ ω : ℝ) * (γ ^ 2 / 4) := by positivity
      have h := tl_scale hP0 hCP (a := swapIterNV f (swapIterRun c₀ ω 0))
        (b := swapIterNV f (swapIterRun c₀ ω (swapIterTau γ T sel f c₀ ω))) (d := -1)
        (by linarith)
      linarith
  ·
    have hτ : swapIterTau γ T sel f c₀ ω = T := le_antisymm hτT hge
    left
    refine ⟨hτ, ?_, fun t ht => hnorm t (le_of_le_of_eq ht hτ.symm)⟩
    rw [hτ] at hmain
    have h := tl_scale hP0 hCP (a := swapIterNV f (swapIterRun c₀ ω 0))
      (b := swapIterNV f (swapIterRun c₀ ω T)) (d := 1) (by linarith)
    linarith

open scoped Classical in


theorem swapTlarge (sel : SwapSvdChoice ι α) (f : (ι → α) → ℂ) {B ε θ γ : ℝ} {T : ℕ}
    (hB : ∀ x, ‖f x‖ ≤ B) (hε0 : 0 < ε) (hε1 : ε < 1) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hγε : γ < ε ^ 2) (hT : 8 / γ ^ 2 ≤ (T : ℝ))
    (hl2 : l2sq f ≤ 1) (hv : ε ^ 2 ≤ ((val f f f f).re) ^ (1 / 2 : ℝ)) :
    (γ ^ 4 * (γ ^ 2 / (18 * (θ * ε ^ 5)⁻¹)) ^ T * l2sq f / (36 * (θ * ε ^ 5)⁻¹ * B ^ 2)) ^ T ≤
      𝔼 c₀ : SwapCoins ι α, 𝔼 ω : Fin T → SwapCoins ι α,
        if swapIterOutcome θ ε γ T sel f c₀ ω then (1 : ℝ) else 0 := by
  have hT0 : 0 < T := by
    have h8 : (0 : ℝ) < 8 / γ ^ 2 := by positivity
    exact_mod_cast h8.trans_le hT
  have hP0 : 0 < θ * ε ^ 5 := by positivity
  have hC : 1 < (θ * ε ^ 5)⁻¹ := by
    have h5 : ε ^ 5 < 1 := pow_lt_one₀ hε0.le hε1 (by norm_num)
    have hP1 : θ * ε ^ 5 < 1 :=
      calc θ * ε ^ 5 ≤ 1 * ε ^ 5 := mul_le_mul_of_nonneg_right hθ1 (by positivity)
        _ < 1 := by rw [one_mul]; exact h5
    exact (one_lt_inv₀ hP0).2 hP1
  refine (swapTlarge_good_prob sel f T hT0 hB hC hγ0 hγ1).trans ?_
  refine Finset.expect_le_expect fun c₀ _ => Finset.expect_le_expect fun ω _ => ?_
  exact tl_ind_mono (swapTlarge_cases sel f hB hε0 hε1 hθ0 hθ1 hγ0 hγε hT hl2 hv c₀ ω)

end SwapTlarge

end TrackB

end RestrictedPolynomials

end

end


section

/- RestrictedPolynomials.TrackB.SwapSvdIncAux -/
section

open Finset

open scoped BigOperators NNRat

noncomputable section

namespace RestrictedPolynomials

namespace TrackB

section SwapSvdIncAux

variable {α : Type} [Fintype α] [DecidableEq α] {ι : Type} [Fintype ι] [DecidableEq ι]

private def sicSplit (S : Finset ι) : (ι → α) ≃ (↥S → α) × (↥Sᶜ → α) where
  toFun x := (fun i => x i, fun i => x i)
  invFun p := glueFree S p.1 p.2
  left_inv x := by
    funext i; by_cases h : i ∈ S <;> simp [glueFree, h]
  right_inv := by
    rintro ⟨y, z⟩
    refine Prod.ext ?_ ?_
    · funext i; simp [glueFree, i.2]
    · funext i
      have : (i : ι) ∉ S := mem_compl.1 i.2
      simp [glueFree, this]

theorem svdInc_expect_split (S : Finset ι) (Φ : (ι → α) → ℂ) :
    𝔼 x : ι → α, Φ x = 𝔼 u : ↥S → α, 𝔼 v : ↥Sᶜ → α, Φ (glueFree S u v) := by
  rw [← Finset.expect_product' (f := fun u v => Φ (glueFree S u v)), Finset.univ_product_univ]
  exact Fintype.expect_equiv (sicSplit S) _ _
    (fun x => congrArg Φ ((sicSplit S).symm_apply_apply x).symm)

omit [Fintype α] [DecidableEq α] in

theorem svdInc_glue_restrS (S : Finset ι) (u : ↥S → α) (v : ↥Sᶜ → α) :
    (fun i : ↥S => glueFree S u v i) = u := by
  funext i; simp [glueFree, i.2]

omit [Fintype α] [DecidableEq α] in

theorem svdInc_glue_restrT (S : Finset ι) (u : ↥S → α) (v : ↥Sᶜ → α) :
    (fun i : ↥Sᶜ => glueFree S u v i) = v := by
  funext i
  have : (i : ι) ∉ S := mem_compl.1 i.2
  simp [glueFree, this]

omit [Fintype α] [DecidableEq α] in

theorem svdInc_glue_self (S : Finset ι) (x : ι → α) :
    glueFree S (fun i : ↥S => x i) (fun i : ↥Sᶜ => x i) = x := by
  funext i; by_cases hi : i ∈ S <;> simp [glueFree, hi]

theorem svdInc_uinner_prodSplit (S : Finset ι) (a c : (↥S → α) → ℂ) (b d : (↥Sᶜ → α) → ℂ) :
    uinner (prodSplit S a b) (prodSplit S c d) = uinner a c * uinner b d := by
  unfold uinner
  rw [svdInc_expect_split S, Finset.expect_mul_expect]
  refine Finset.expect_congr rfl fun u _ => Finset.expect_congr rfl fun v _ => ?_
  simp only [prodSplit, svdInc_glue_restrS, svdInc_glue_restrT, star_mul']
  ring

theorem svdInc_ofReal_l2sq {κ : Type} [Fintype κ] [DecidableEq κ] (u : (κ → α) → ℂ) :
    ((l2sq u : ℝ) : ℂ) = uinner u u := by
  simp only [l2sq, Complex.ofReal_expect, uinner]
  refine Finset.expect_congr rfl fun t _ => ?_
  rw [Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring


theorem svdInc_expect_mul_dep (S : Finset ι) (x₀ : ι → α) (A B : (ι → α) → ℂ)
    (hA : ∀ x y : ι → α, (∀ i ∈ S, x i = y i) → A x = A y)
    (hB : ∀ x y : ι → α, (∀ i ∈ Sᶜ, x i = y i) → B x = B y) :
    𝔼 x, A x * B x = (𝔼 x, A x) * (𝔼 x, B x) := by
  have hA' : ∀ (u : ↥S → α) (v : ↥Sᶜ → α),
      A (glueFree S u v) = A (glueFree S u (fun i : ↥Sᶜ => x₀ i)) := fun u v =>
    hA _ _ (fun i hi => by simp [glueFree, hi])
  have hB' : ∀ (u : ↥S → α) (v : ↥Sᶜ → α),
      B (glueFree S u v) = B (glueFree S (fun i : ↥S => x₀ i) v) := fun u v =>
    hB _ _ (fun i hi => by
      have : i ∉ S := mem_compl.1 hi
      simp [glueFree, this])
  haveI : Nonempty (↥Sᶜ → α) := ⟨fun i => x₀ i⟩
  haveI : Nonempty (↥S → α) := ⟨fun i => x₀ i⟩
  rw [svdInc_expect_split S (fun x => A x * B x), svdInc_expect_split S A,
    svdInc_expect_split S B]
  simp only [hA', hB', Fintype.expect_const]
  rw [Finset.expect_mul_expect]

theorem svdInc_uinner_lin {κ : Type} (s s' : Finset κ) (a b : κ → ℂ) (u w : κ → (ι → α) → ℂ) :
    uinner (fun x => ∑ i ∈ s, a i * u i x) (fun x => ∑ j ∈ s', b j * w j x) =
      ∑ i ∈ s, ∑ j ∈ s', a i * star (b j) * uinner (u i) (w j) := by
  have key : ∀ x : ι → α, (∑ i ∈ s, a i * u i x) * star (∑ j ∈ s', b j * w j x) =
      ∑ i ∈ s, ∑ j ∈ s', a i * star (b j) * (u i x * star (w j x)) := by
    intro x
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [star_mul']
    ring
  unfold uinner
  simp only [key, Finset.expect_sum_comm, Finset.mul_expect]

variable {S : Finset ι} {f : (ι → α) → ℂ}


def svdIncG (d : SwapSvdData S f) (i : Fin d.r) : (ι → α) → ℂ :=
  prodSplit S (d.g i) (fun _ => 1)


def svdIncH (d : SwapSvdData S f) (i : Fin d.r) : (ι → α) → ℂ :=
  prodSplit S (fun _ => 1) (d.h i)

theorem svdIncG_apply (d : SwapSvdData S f) (i : Fin d.r) (x : ι → α) :
    svdIncG d i x = d.g i (fun k : ↥S => x k) := by
  simp [svdIncG, prodSplit]

theorem svdIncH_apply (d : SwapSvdData S f) (i : Fin d.r) (x : ι → α) :
    svdIncH d i x = d.h i (fun k : ↥Sᶜ => x k) := by
  simp [svdIncH, prodSplit]

theorem svdInc_GH (d : SwapSvdData S f) (i : Fin d.r) (x : ι → α) :
    svdIncG d i x * svdIncH d i x = prodSplit S (d.g i) (d.h i) x := by
  simp [svdIncG_apply, svdIncH_apply, prodSplit]

theorem svdInc_decomp (d : SwapSvdData S f) (x : ι → α) :
    f x = ∑ i, (d.lam i : ℂ) * (svdIncG d i x * svdIncH d i x) := by
  have := d.isJSVD.decomp (fun i : ↥S => x i) (fun i : ↥Sᶜ => x i)
  simp only [jMatrix, svdInc_glue_self] at this
  rw [this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [svdIncG_apply, svdIncH_apply]
  ring

theorem svdInc_truncOn_apply (d : SwapSvdData S f) (s : Finset (Fin d.r)) (x : ι → α) :
    d.truncOn s x = ∑ i ∈ s, (d.lam i : ℂ) * (svdIncG d i x * svdIncH d i x) := by
  simp only [SwapSvdData.truncOn, svdInc_GH]

theorem svdInc_G_dep (d : SwapSvdData S f) (i : Fin d.r) (x y : ι → α)
    (h : ∀ k ∈ S, x k = y k) : svdIncG d i x = svdIncG d i y := by
  rw [svdIncG_apply, svdIncG_apply]
  congr 1
  funext k
  exact h k k.2

theorem svdInc_H_dep_compl (d : SwapSvdData S f) (i : Fin d.r) (x y : ι → α)
    (h : ∀ k ∈ Sᶜ, x k = y k) : svdIncH d i x = svdIncH d i y := by
  rw [svdIncH_apply, svdIncH_apply]
  congr 1
  funext k
  exact h k k.2

theorem svdInc_lam_pos (d : SwapSvdData S f) (i : Fin d.r) : 0 < d.lam i :=
  d.isJSVD.pos i

theorem svdInc_sum_lam_sq (d : SwapSvdData S f) : ∑ i, d.lam i ^ 2 = l2sq f :=
  d.isJSVD.sum_sq_lam.trans (matL2sq_jMatrix S f)

theorem svdInc_lam_sq_le (d : SwapSvdData S f) (i : Fin d.r) : d.lam i ^ 2 ≤ l2sq f := by
  rw [← svdInc_sum_lam_sq d]
  exact Finset.single_le_sum (f := fun j => d.lam j ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)


theorem svdInc_nonempty_of_l2sq_pos (h : 0 < l2sq f) : Nonempty (ι → α) := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  simp [l2sq] at h

theorem svdInc_uinner_one (x₀ : ι → α) :
    uinner (fun _ : ↥Sᶜ → α => (1 : ℂ)) (fun _ => 1) = 1 := by
  haveI : Nonempty (↥Sᶜ → α) := ⟨fun i => x₀ i⟩
  simp [uinner]

theorem svdInc_uinner_one' (x₀ : ι → α) :
    uinner (fun _ : ↥S → α => (1 : ℂ)) (fun _ => 1) = 1 := by
  haveI : Nonempty (↥S → α) := ⟨fun i => x₀ i⟩
  simp [uinner]

theorem svdInc_orth_G (d : SwapSvdData S f) (x₀ : ι → α) (i j : Fin d.r) :
    uinner (svdIncG d i) (svdIncG d j) = if i = j then 1 else 0 := by
  unfold svdIncG
  rw [svdInc_uinner_prodSplit, svdInc_uinner_one x₀, mul_one]
  exact d.isJSVD.orth_g i j

theorem svdInc_orth_H (d : SwapSvdData S f) (x₀ : ι → α) (i j : Fin d.r) :
    uinner (svdIncH d i) (svdIncH d j) = if i = j then 1 else 0 := by
  unfold svdIncH
  rw [svdInc_uinner_prodSplit, svdInc_uinner_one' x₀, one_mul]
  exact d.isJSVD.orth_h i j


theorem svdInc_bounds {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) (d : SwapSvdData S f) (i : Fin d.r) :
    (∀ x, ‖svdIncG d i x‖ ≤ B / d.lam i) ∧ (∀ x, ‖svdIncH d i x‖ ≤ B / d.lam i) := by
  have hg : uinner (d.g i) (d.g i) = 1 := by simpa using d.isJSVD.orth_g i i
  have hh : uinner (d.h i) (d.h i) = 1 := by simpa using d.isJSVD.orth_h i i
  have := svd_vectors_bounded (M := jMatrix S f) (B := B) (lam := d.lam i)
    (fun s t => hB _) (svdInc_lam_pos d i) (d.g i) (d.h i) hg hh
    (d.isJSVD.singular_pair i).1 (d.isJSVD.singular_pair i).2
  exact ⟨fun x => by rw [svdIncG_apply]; exact this.1 _, fun x => by
    rw [svdIncH_apply]; exact this.2 _⟩


theorem svdInc_H_dep {R : Finset ι} (hdep : ∀ x y : ι → α, (∀ i ∈ R, x i = y i) → f x = f y)
    (d : SwapSvdData S f) (i : Fin d.r) (x y : ι → α) (h : ∀ k ∈ R \ S, x k = y k) :
    svdIncH d i x = svdIncH d i y := by
  have hs := (d.isJSVD.singular_pair i).2
  have hpos := svdInc_lam_pos d i
  have hxy : d.h i (fun k : ↥Sᶜ => x k) = d.h i (fun k : ↥Sᶜ => y k) := by
    have e1 := hs (fun k : ↥Sᶜ => x k)
    have e2 := hs (fun k : ↥Sᶜ => y k)
    have hM : ∀ s : ↥S → α, jMatrix S f s (fun k : ↥Sᶜ => x k) =
        jMatrix S f s (fun k : ↥Sᶜ => y k) := by
      intro s
      simp only [jMatrix]
      refine hdep _ _ (fun k hk => ?_)
      by_cases hkS : k ∈ S
      · simp [glueFree, hkS]
      · have hkc : k ∈ Sᶜ := mem_compl.2 hkS
        simp only [glueFree, hkS, dite_false]
        exact h k (Finset.mem_sdiff.2 ⟨hk, hkS⟩)
    simp only [hM] at e1
    rw [e1] at e2
    have : (d.lam i : ℂ) * d.h i (fun k : ↥Sᶜ => x k) = (d.lam i : ℂ) * d.h i (fun k : ↥Sᶜ => y k) :=
      e2
    exact mul_left_cancel₀ (by exact_mod_cast hpos.ne') this
  rw [svdIncH_apply, svdIncH_apply]
  exact hxy

theorem svdInc_val_re_le {κ : Type} [Fintype κ] [DecidableEq κ] (u : (κ → α) → ℂ) :
    (val u u u u).re ≤ l2sq u ^ 2 := by
  have := norm_val_le u u u u
  have h0 := l2sq_nonneg u
  have e : Real.sqrt (l2sq u) * Real.sqrt (l2sq u) * Real.sqrt (l2sq u) * Real.sqrt (l2sq u) =
      l2sq u ^ 2 := by
    have := Real.mul_self_sqrt h0
    calc _ = (Real.sqrt (l2sq u) * Real.sqrt (l2sq u)) * (Real.sqrt (l2sq u) * Real.sqrt (l2sq u)) := by ring
      _ = _ := by rw [this]; ring
  rw [e] at this
  exact (Complex.re_le_norm _).trans this

theorem svdInc_swapNorm_le_sqrt {κ : Type} [Fintype κ] [DecidableEq κ] (u : (κ → α) → ℂ) :
    swapNorm u ≤ Real.sqrt (l2sq u) := by
  have h0 := l2sq_nonneg u
  have h4 : swapNorm u ^ 4 ≤ Real.sqrt (l2sq u) ^ 4 := by
    rw [swapNorm_pow_four]
    have : Real.sqrt (l2sq u) ^ 4 = l2sq u ^ 2 := by
      have := Real.sq_sqrt h0
      calc Real.sqrt (l2sq u) ^ 4 = (Real.sqrt (l2sq u) ^ 2) ^ 2 := by ring
        _ = _ := by rw [this]
    rw [this]
    exact svdInc_val_re_le u
  exact (pow_le_pow_iff_left₀ (swapNorm_nonneg _) (Real.sqrt_nonneg _) (by norm_num)).1 h4

theorem svdInc_swapNorm_zero {κ : Type} [Fintype κ] [DecidableEq κ] :
    swapNorm (fun _ : κ → α => (0 : ℂ)) = 0 :=
  (swapNorm_eq_zero_iff _).2 rfl

theorem svdInc_swapNorm_sum_le {κ : Type} {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (s : Finset κ) (u : κ → (κ' → α) → ℂ) :
    swapNorm (fun x => ∑ i ∈ s, u i x) ≤ ∑ i ∈ s, swapNorm (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [svdInc_swapNorm_zero]
  | insert a s ha ih =>
    have e : (fun x => ∑ i ∈ insert a s, u i x) = u a + fun x => ∑ i ∈ s, u i x := by
      funext x; simp [Finset.sum_insert ha]
    rw [e, Finset.sum_insert ha]
    exact (swapNorm_add_le _ _).trans (by linarith)

theorem svdInc_swapNorm_prodSplit_le_one (g : (↥S → α) → ℂ) (h : (↥Sᶜ → α) → ℂ)
    (hg : l2sq g = 1) (hh : l2sq h = 1) : swapNorm (prodSplit S g h) ≤ 1 := by
  have h4 : swapNorm (prodSplit S g h) ^ 4 ≤ 1 := by
    rw [swapNorm_pow_four, val_prodSplit_self]
    have e1 : val g g g g = (((val g g g g).re : ℝ) : ℂ) := by
      rw [val_eq_ofReal_pair, Complex.ofReal_re]
    have e2 : val h h h h = (((val h h h h).re : ℝ) : ℂ) := by
      rw [val_eq_ofReal_pair, Complex.ofReal_re]
    rw [e1, e2, ← Complex.ofReal_mul, Complex.ofReal_re]
    have a1 := svdInc_val_re_le g
    have a2 := svdInc_val_re_le h
    have b1 := val_re_nonneg_pair g g
    have b2 := val_re_nonneg_pair h h
    rw [hg] at a1; rw [hh] at a2
    nlinarith
  by_contra hlt
  push_neg at hlt
  have := one_lt_pow₀ hlt (by norm_num : (4:ℕ) ≠ 0)
  linarith

theorem svdInc_l2sq_truncOn (d : SwapSvdData S f) (x₀ : ι → α) (s : Finset (Fin d.r)) :
    l2sq (d.truncOn s) = ∑ i ∈ s, d.lam i ^ 2 := by
  have e : d.truncOn s = fun x => ∑ i ∈ s, (d.lam i : ℂ) * prodSplit S (d.g i) (d.h i) x := rfl
  have := svdInc_ofReal_l2sq (d.truncOn s)
  rw [e, svdInc_uinner_lin s s (fun i => (d.lam i : ℂ)) (fun i => (d.lam i : ℂ))
    (fun i => prodSplit S (d.g i) (d.h i)) (fun i => prodSplit S (d.g i) (d.h i))] at this
  simp only [svdInc_uinner_prodSplit, d.isJSVD.orth_g, d.isJSVD.orth_h] at this
  have h2 : ((∑ i ∈ s, d.lam i ^ 2 : ℝ) : ℂ) = ∑ i ∈ s, ∑ j ∈ s, (d.lam i : ℂ) * star (d.lam j : ℂ) *
      ((if i = j then (1:ℂ) else 0) * if i = j then 1 else 0) := by
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd hi h
  exact_mod_cast this.trans h2.symm

private lemma sic_val_sum {κ : Type} (s : Finset κ) (a : κ → ℂ) (u : κ → (ι → α) → ℂ) :
    val (fun x => ∑ i ∈ s, a i * u i x) (fun x => ∑ i ∈ s, a i * u i x)
        (fun x => ∑ i ∈ s, a i * u i x) (fun x => ∑ i ∈ s, a i * u i x) =
      ∑ l ∈ s, ∑ k ∈ s, ∑ j ∈ s, ∑ i ∈ s,
        a i * a j * star (a k) * star (a l) * val (u i) (u j) (u k) (u l) := by
  have key : ∀ (x y : ι → α) (b : ι → Bool), (∑ i ∈ s, a i * u i x) * (∑ j ∈ s, a j * u j y) *
      star (∑ k ∈ s, a k * u k (swapL b x y)) * star (∑ l ∈ s, a l * u l (swapR b x y)) =
      ∑ l ∈ s, ∑ k ∈ s, ∑ j ∈ s, ∑ i ∈ s, a i * a j * star (a k) * star (a l) *
        (u i x * u j y * star (u k (swapL b x y)) * star (u l (swapR b x y))) := by
    intro x y b
    simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [val, key]
  simp only [Finset.expect_sum_comm, Finset.mul_expect]

private lemma sic_fold_sym {κ : Type} [LinearOrder κ] (s : Finset κ) (X : κ → κ → ℝ)
    (hX : ∀ i j, X i j = X j i) :
    ∑ i ∈ s, ∑ j ∈ s, X i j =
      ∑ i ∈ s, X i i + 2 * ∑ i ∈ s, ∑ j ∈ s.filter (fun j => i < j), X i j := by
  have h1 : ∀ i j, X i j = (if i < j then X i j else 0) + (if i = j then X i j else 0) +
      (if j < i then X i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, h.not_gt]
    · subst h; simp
    · simp [h, h.ne', h.not_gt]
  have hC : ∑ i ∈ s, ∑ j ∈ s, (if j < i then X i j else 0) =
      ∑ i ∈ s, ∑ j ∈ s, (if i < j then X i j else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hX i j]
  calc ∑ i ∈ s, ∑ j ∈ s, X i j
      = ∑ i ∈ s, ∑ j ∈ s, ((if i < j then X i j else 0) + (if i = j then X i j else 0) +
          (if j < i then X i j else 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j
    _ = ∑ i ∈ s, ∑ j ∈ s, (if i < j then X i j else 0) + ∑ i ∈ s, ∑ j ∈ s, (if i = j then X i j else 0) +
          ∑ i ∈ s, ∑ j ∈ s, (if j < i then X i j else 0) := by
        simp only [Finset.sum_add_distrib]
    _ = _ := by
        rw [hC]
        have hB : ∑ i ∈ s, ∑ j ∈ s, (if i = j then X i j else 0) = ∑ i ∈ s, X i i :=
          Finset.sum_congr rfl fun i hi => by simp [hi]
        rw [hB]
        simp only [Finset.sum_filter]
        ring

private lemma sic_val_swap_xy (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    val f₁ f₂ f₃ f₄ = val f₂ f₁ f₄ f₃ := by
  simp only [val]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl (fun x _ => Finset.expect_congr rfl (fun y _ =>
    Finset.expect_congr rfl (fun b _ => ?_)))
  show f₁ y * f₂ x * star (f₃ (swapR b x y)) * star (f₄ (swapL b x y)) =
    f₂ x * f₁ y * star (f₄ (swapL b x y)) * star (f₃ (swapR b x y))
  ring

private lemma sic_val_swap_34 (f₁ f₂ f₃ f₄ : (ι → α) → ℂ) :
    val f₁ f₂ f₃ f₄ = val f₁ f₂ f₄ f₃ := by
  simp only [val]
  refine Finset.expect_congr rfl (fun x _ => Finset.expect_congr rfl (fun y _ => ?_))
  let e : (ι → Bool) ≃ (ι → Bool) :=
    Equiv.piCongrRight fun _ => (⟨not, not, Bool.not_not, Bool.not_not⟩ : Bool ≃ Bool)
  refine Fintype.expect_equiv e _ _ (fun b => ?_)
  show _ = f₁ x * f₂ y * star (f₄ (swapL (fun i => !b i) x y)) *
    star (f₃ (swapR (fun i => !b i) x y))
  have h1 : swapL (fun i => !b i) x y = swapR b x y := by
    funext i; cases h : b i <;> simp [swapL, swapR, h]
  have h2 : swapR (fun i => !b i) x y = swapL b x y := by
    funext i; cases h : b i <;> simp [swapL, swapR, h]
  rw [h1, h2]
  ring

private lemma sic_exists_m {κ : Type} [DecidableEq κ] (i j k l : κ)
    (h : ¬((i = k ∧ j = l) ∨ (i = l ∧ j = k))) :
    ∃ m, ((if i = m then 1 else 0) + (if j = m then 1 else 0) - (if k = m then 1 else 0)
      - (if l = m then 1 else 0) : ZMod 3) ≠ 0 := by
  by_contra hc
  push Not at hc
  have hi := hc i
  have hj := hc j
  clear hc
  apply h
  by_cases h1 : i = j <;> by_cases h2 : i = k <;> by_cases h3 : i = l <;>
    by_cases h4 : j = k <;> by_cases h5 : j = l <;> by_cases h6 : k = l <;>
    simp [h1, h2, h3, h4, h5, h6, eq_comm] at hi hj ⊢ <;> revert hi hj <;> decide

private lemma sic_ψ_one_ne : (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) 1 ≠ 1 := by
  intro h
  apply ZMod.isPrimitive_stdAddChar 3 (a := 1) one_ne_zero
  ext x
  simp only [AddChar.mulShift_apply, one_mul, AddChar.coe_one, Pi.one_apply]
  fin_cases x
  · exact AddChar.map_zero_eq_one _
  · exact h
  · have : ((2 : ZMod 3)) = 1 + 1 := by decide
    show (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) 2 = 1
    rw [this, AddChar.map_add_eq_mul, h, one_mul]

private lemma sic_ψ_mul_star (x : ZMod 3) :
    (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) x * star ((ZMod.stdAddChar : AddChar (ZMod 3) ℂ) x) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, AddChar.norm_apply]
  simp

private lemma sic_phase_avg {κ : Type} [Fintype κ] [DecidableEq κ] (i j k l : κ) :
    𝔼 e : κ → ZMod 3, ((ZMod.stdAddChar : AddChar (ZMod 3) ℂ) (e i) *
        (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) (e j) *
        star ((ZMod.stdAddChar : AddChar (ZMod 3) ℂ) (e k)) *
        star ((ZMod.stdAddChar : AddChar (ZMod 3) ℂ) (e l))) =
      if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then 1 else 0 := by
  set ψ : AddChar (ZMod 3) ℂ := ZMod.stdAddChar with hψ
  split_ifs with hc
  · have : ∀ e : κ → ZMod 3, ψ (e i) * ψ (e j) * star (ψ (e k)) * star (ψ (e l)) = 1 := by
      intro e
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2
        calc _ = (ψ (e i) * star (ψ (e i))) * (ψ (e j) * star (ψ (e j))) := by ring
          _ = 1 := by rw [sic_ψ_mul_star, sic_ψ_mul_star]; ring
      · subst h1; subst h2
        calc _ = (ψ (e i) * star (ψ (e i))) * (ψ (e j) * star (ψ (e j))) := by ring
          _ = 1 := by rw [sic_ψ_mul_star, sic_ψ_mul_star]; ring
    rw [Finset.expect_congr rfl (fun e _ => this e)]
    simp
  · obtain ⟨m, hm⟩ := sic_exists_m i j k l hc
    obtain ⟨n, hn⟩ : ∃ n : ZMod 3, n = ((if i = m then 1 else 0) + (if j = m then 1 else 0)
        - (if k = m then 1 else 0) - (if l = m then 1 else 0)) := ⟨_, rfl⟩
    rw [← hn] at hm
    have hΦ : ∀ e : κ → ZMod 3, ψ (e i) * ψ (e j) * star (ψ (e k)) * star (ψ (e l)) =
        ψ (e i + e j + -e k + -e l) := by
      intro e
      rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
        AddChar.map_neg_eq_conj, AddChar.map_neg_eq_conj]
      rfl
    have hn2 : n * n = 1 := by
      clear hn hΦ; revert hm; revert n; decide
    have hs : ∀ x : κ, (Pi.single m n : κ → ZMod 3) x = n * (if x = m then 1 else 0) := by
      intro x; simp [Pi.single_apply]
    have hshift : ∀ e : κ → ZMod 3, ψ ((e + (Pi.single m n : κ → ZMod 3)) i +
        (e + (Pi.single m n : κ → ZMod 3)) j + -(e + (Pi.single m n : κ → ZMod 3)) k +
        -(e + (Pi.single m n : κ → ZMod 3)) l) = ψ (e i + e j + -e k + -e l) * ψ 1 := by
      intro e
      rw [← AddChar.map_add_eq_mul]
      congr 1
      simp only [Pi.add_apply, hs]
      calc _ = (e i + e j + -e k + -e l) + n * ((if i = m then 1 else 0) + (if j = m then 1 else 0)
            - (if k = m then 1 else 0) - (if l = m then 1 else 0)) := by ring
        _ = (e i + e j + -e k + -e l) + n * n := by rw [← hn]
        _ = _ := by rw [hn2]
    simp only [hΦ]
    set A : (κ → ZMod 3) → ℂ := fun e => ψ (e i + e j + -e k + -e l) with hA
    have h1 : 𝔼 e : κ → ZMod 3, A (e + (Pi.single m n : κ → ZMod 3)) = 𝔼 e : κ → ZMod 3, A e :=
      Fintype.expect_equiv (Equiv.addRight (Pi.single m n : κ → ZMod 3)) _ _ (fun e => rfl)
    have h2 : 𝔼 e : κ → ZMod 3, A (e + (Pi.single m n : κ → ZMod 3)) =
        (𝔼 e : κ → ZMod 3, A e) * ψ 1 := by
      rw [Finset.expect_mul]
      exact Finset.expect_congr rfl fun e _ => hshift e
    rw [h2] at h1
    have h3 : (𝔼 e : κ → ZMod 3, A e) * (ψ 1 - 1) = 0 := by rw [mul_sub, h1]; ring
    rcases mul_eq_zero.1 h3 with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 h) sic_ψ_one_ne

private lemma sic_sum4 {κ : Type} [DecidableEq κ] (s : Finset κ) (w : κ → κ → κ → κ → ℂ) :
    ∑ l ∈ s, ∑ k ∈ s, ∑ j ∈ s, ∑ i ∈ s, (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then w i j k l else 0) =
      ∑ j ∈ s, ∑ i ∈ s, w i j i j + ∑ j ∈ s, ∑ i ∈ s, w i j j i - ∑ i ∈ s, w i i i i := by
  have h : ∀ i j k l : κ, (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then w i j k l else 0) =
      (if i = k ∧ j = l then w i j k l else 0) + (if i = l ∧ j = k then w i j k l else 0)
      - (if i = k ∧ j = l ∧ i = l ∧ j = k then w i j k l else 0) := by
    intro i j k l
    by_cases a : i = k <;> by_cases b : j = l <;> by_cases c : i = l <;> by_cases d : j = k <;>
      simp [a, b, c, d]
  have e1 : ∑ l ∈ s, ∑ k ∈ s, ∑ j ∈ s, ∑ i ∈ s, (if i = k ∧ j = l then w i j k l else 0) =
      ∑ j ∈ s, ∑ i ∈ s, w i j i j := by
    have h1 : ∀ l k j, ∑ i ∈ s, (if i = k ∧ j = l then w i j k l else 0) =
        if j = l ∧ k ∈ s then w k j k l else 0 := by
      intro l k j
      by_cases hjl : j = l <;> by_cases hk : k ∈ s <;> simp [hjl, hk, Finset.sum_ite_eq']
    simp only [h1]
    have h2 : ∀ l k, ∑ j ∈ s, (if j = l ∧ k ∈ s then w k j k l else 0) =
        if l ∈ s ∧ k ∈ s then w k l k l else 0 := by
      intro l k
      by_cases hl : l ∈ s <;> by_cases hk : k ∈ s <;> simp [hl, hk, Finset.sum_ite_eq']
    simp only [h2]
    exact Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun k hk => by simp [hl, hk]
  have e2 : ∑ l ∈ s, ∑ k ∈ s, ∑ j ∈ s, ∑ i ∈ s, (if i = l ∧ j = k then w i j k l else 0) =
      ∑ j ∈ s, ∑ i ∈ s, w i j j i := by
    have h1 : ∀ l k j, ∑ i ∈ s, (if i = l ∧ j = k then w i j k l else 0) =
        if j = k ∧ l ∈ s then w l j k l else 0 := by
      intro l k j
      by_cases hjl : j = k <;> by_cases hk : l ∈ s <;> simp [hjl, hk, Finset.sum_ite_eq']
    simp only [h1]
    have h2 : ∀ l k, ∑ j ∈ s, (if j = k ∧ l ∈ s then w l j k l else 0) =
        if k ∈ s ∧ l ∈ s then w l k k l else 0 := by
      intro l k
      by_cases hl : k ∈ s <;> by_cases hk : l ∈ s <;> simp [hl, hk, Finset.sum_ite_eq']
    simp only [h2]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun k hk => by simp [hl, hk]
  have e3 : ∑ l ∈ s, ∑ k ∈ s, ∑ j ∈ s, ∑ i ∈ s,
      (if i = k ∧ j = l ∧ i = l ∧ j = k then w i j k l else 0) = ∑ i ∈ s, w i i i i := by
    have h1 : ∀ l k j, ∑ i ∈ s, (if i = k ∧ j = l ∧ i = l ∧ j = k then w i j k l else 0) =
        if j = l ∧ j = k ∧ l ∈ s then w l j k l else 0 := by
      intro l k j
      by_cases hjl : j = l <;> by_cases hjk : j = k <;> by_cases hl : l ∈ s <;>
        by_cases hk : k = l <;> simp_all [Finset.sum_ite_eq', eq_comm]
    simp only [h1]
    have h2 : ∀ l k, ∑ j ∈ s, (if j = l ∧ j = k ∧ l ∈ s then w l j k l else 0) =
        if l = k ∧ l ∈ s then w l l l l else 0 := by
      intro l k
      by_cases hlk : l = k
      · subst hlk
        by_cases hl : l ∈ s
        · simp [hl]
        · simp [hl]
      · rw [if_neg (fun h => hlk h.1), Finset.sum_eq_zero]
        intro j _
        rw [if_neg]
        rintro ⟨h1, h2, _⟩
        exact hlk (h1.symm.trans h2)
    simp only [h2]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp [hl]
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [e1, e2, e3]

theorem svdInc_exists_phases {κ : Type} [LinearOrder κ] [Fintype κ] {ι' : Type} [Fintype ι']
    [DecidableEq ι'] (s : Finset κ) (c : κ → ℝ) (v : κ → (ι' → α) → ℂ) :
    ∃ β : κ → ℂ, (∀ i, ‖β i‖ = 1) ∧
      ∑ i ∈ s, c i ^ 4 * (val (v i) (v i) (v i) (v i)).re +
        4 * ∑ i ∈ s, ∑ j ∈ s.filter (fun j => i < j),
          c i ^ 2 * c j ^ 2 * (val (v i) (v j) (v i) (v j)).re ≤
      (val (fun x => ∑ i ∈ s, (β i * (c i : ℂ)) * v i x)
        (fun x => ∑ i ∈ s, (β i * (c i : ℂ)) * v i x)
        (fun x => ∑ i ∈ s, (β i * (c i : ℂ)) * v i x)
        (fun x => ∑ i ∈ s, (β i * (c i : ℂ)) * v i x)).re := by
  set ψ : AddChar (ZMod 3) ℂ := ZMod.stdAddChar with hψ
  let w : κ → κ → κ → κ → ℂ := fun i j k l =>
    ((c i * c j * c k * c l : ℝ) : ℂ) * val (v i) (v j) (v k) (v l)
  let Vc : (κ → ZMod 3) → ℂ := fun e =>
    val (fun x => ∑ i ∈ s, (ψ (e i) * (c i : ℂ)) * v i x)
      (fun x => ∑ i ∈ s, (ψ (e i) * (c i : ℂ)) * v i x)
      (fun x => ∑ i ∈ s, (ψ (e i) * (c i : ℂ)) * v i x)
      (fun x => ∑ i ∈ s, (ψ (e i) * (c i : ℂ)) * v i x)
  have hstar : ∀ r : ℝ, star (r : ℂ) = r := fun r => Complex.conj_ofReal r
  have hterm : ∀ (e : κ → ZMod 3) (i j k l : κ),
      (ψ (e i) * (c i : ℂ)) * (ψ (e j) * (c j : ℂ)) * star (ψ (e k) * (c k : ℂ)) *
        star (ψ (e l) * (c l : ℂ)) * val (v i) (v j) (v k) (v l) =
      (ψ (e i) * ψ (e j) * star (ψ (e k)) * star (ψ (e l))) * w i j k l := by
    intro e i j k l
    simp only [w, star_mul', hstar]
    push_cast
    ring
  have hVc : ∀ e, Vc e = ∑ l ∈ s, ∑ k ∈ s, ∑ j ∈ s, ∑ i ∈ s,
      (ψ (e i) * ψ (e j) * star (ψ (e k)) * star (ψ (e l))) * w i j k l := by
    intro e
    simp only [Vc]
    rw [sic_val_sum s (fun i => ψ (e i) * (c i : ℂ)) v]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hterm e i j k l
  have hE : 𝔼 e : κ → ZMod 3, Vc e = ∑ j ∈ s, ∑ i ∈ s, w i j i j + ∑ j ∈ s, ∑ i ∈ s, w i j j i -
      ∑ i ∈ s, w i i i i := by
    have hav : ∀ i j k l : κ, (𝔼 e : κ → ZMod 3, ψ (e i) * ψ (e j) * star (ψ (e k)) *
        star (ψ (e l))) = if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then 1 else 0 :=
      fun i j k l => sic_phase_avg i j k l
    simp only [hVc, Finset.expect_sum_comm, ← Finset.expect_mul, hav, ite_mul, one_mul, zero_mul]
    exact sic_sum4 s w
  have hre : (𝔼 e : κ → ZMod 3, Vc e).re =
      ∑ i ∈ s, c i ^ 4 * (val (v i) (v i) (v i) (v i)).re +
        4 * ∑ i ∈ s, ∑ j ∈ s.filter (fun j => i < j),
          c i ^ 2 * c j ^ 2 * (val (v i) (v j) (v i) (v j)).re := by
    rw [hE]
    set Y : κ → κ → ℝ := fun i j => c i ^ 2 * c j ^ 2 * (val (v i) (v j) (v i) (v j)).re with hY
    have hsym : ∀ i j, Y i j = Y j i := by
      intro i j
      simp only [hY]
      rw [sic_val_swap_xy (v i) (v j) (v i) (v j)]
      ring
    have hw1 : ∀ i j, (w i j i j).re = Y i j := by
      intro i j
      simp only [w, hY, Complex.re_ofReal_mul]
      ring
    have hw2 : ∀ i j, (w i j j i).re = Y i j := by
      intro i j
      simp only [w, hY, Complex.re_ofReal_mul]
      rw [sic_val_swap_34 (v i) (v j) (v j) (v i)]
      ring
    have hw3 : ∀ i, (w i i i i).re = c i ^ 4 * (val (v i) (v i) (v i) (v i)).re := by
      intro i
      simp only [w, Complex.re_ofReal_mul]
      ring
    simp only [Complex.sub_re, Complex.add_re, Complex.re_sum, hw1, hw2, hw3]
    have hf := sic_fold_sym s Y hsym
    rw [Finset.sum_comm (s := s) (t := s) (f := fun j i => Y i j), hf]
    have hD : ∑ i ∈ s, Y i i = ∑ i ∈ s, c i ^ 4 * (val (v i) (v i) (v i) (v i)).re :=
      Finset.sum_congr rfl fun i _ => by simp only [hY]; ring
    rw [hD]
    ring
  have hex : ∃ e : κ → ZMod 3, (𝔼 e : κ → ZMod 3, Vc e).re ≤ (Vc e).re := by
    rw [Complex.re_expect]
    obtain ⟨e, -, he⟩ := Finset.exists_le_of_le_expect (s := (Finset.univ : Finset (κ → ZMod 3)))
      (f := fun e => (Vc e).re) Finset.univ_nonempty le_rfl
    exact ⟨e, he⟩
  obtain ⟨e, he⟩ := hex
  refine ⟨fun i => ψ (e i), fun i => AddChar.norm_apply _ _, ?_⟩
  rw [← hre]
  exact he

theorem svdInc_case2b_abstract {r : ℕ} (K : Finset (Fin r)) (a V : Fin r → ℝ) (a0 ν δ : ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1) (hle : ∀ i, a i ≤ a0) (hδ : δ = 1 - a0)
    (hV0 : ∀ i, 0 ≤ V i) (hV1 : ∀ i, V i ≤ 1) (hν : 0 < ν) (hδpos : 0 < δ)
    (hE : (1 - δ / 3) * ν ≤ ∑ i ∈ K, a i ^ 2 * V i) :
    ∃ i ∈ K, δ * ν / 10 < a i ∧ (1 + δ / 2) * ν ≤ V i := by
  have ha0pos : 0 < a0 := by
    by_contra h
    push Not at h
    have : ∑ i, a i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm ((hle i).trans h) (ha0 i)
    linarith
  have hδ1 : δ < 1 := by linarith
  set Kb := K.filter (fun i => δ * ν / 10 < a i) with hKb
  have hsplit := Finset.sum_filter_add_sum_filter_not K (fun i => δ * ν / 10 < a i)
    (fun i => a i ^ 2 * V i)
  have hsmall : ∑ i ∈ K.filter (fun i => ¬ δ * ν / 10 < a i), a i ^ 2 * V i ≤ δ * ν / 10 := by
    calc ∑ i ∈ K.filter (fun i => ¬ δ * ν / 10 < a i), a i ^ 2 * V i
        ≤ ∑ i ∈ K.filter (fun i => ¬ δ * ν / 10 < a i), (δ * ν / 10) * a i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := (Finset.mem_filter.1 hi).2
          push Not at hi'
          have := ha0 i
          have := hV0 i
          have := hV1 i
          nlinarith [mul_nonneg (ha0 i) (hV0 i), mul_le_mul_of_nonneg_left (hV1 i) (sq_nonneg (a i))]
      _ = (δ * ν / 10) * ∑ i ∈ K.filter (fun i => ¬ δ * ν / 10 < a i), a i := by
          rw [Finset.mul_sum]
      _ ≤ (δ * ν / 10) * ∑ i, a i := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => ha0 i)
      _ = δ * ν / 10 := by rw [hsum]; ring
  have hbig : (1 - δ / 2) * ν ≤ ∑ i ∈ Kb, a i ^ 2 * V i := by
    have : δ * ν ≥ 0 := by positivity
    nlinarith
  have hne : Kb.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at hbig
    simp only [Finset.sum_empty] at hbig
    have : 0 < (1 - δ / 2) * ν := by
      apply mul_pos _ hν; linarith
    linarith
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Kb V hne
  have hsq : ∑ i, a i ^ 2 ≤ a0 := by
    calc ∑ i, a i ^ 2 ≤ ∑ i, a0 * a i :=
          Finset.sum_le_sum fun j _ => by nlinarith [ha0 j, hle j]
      _ = a0 := by rw [← Finset.mul_sum, hsum]; ring
  have hup : ∑ j ∈ Kb, a j ^ 2 * V j ≤ V i * a0 := by
    calc ∑ j ∈ Kb, a j ^ 2 * V j ≤ ∑ j ∈ Kb, a j ^ 2 * V i :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hmax j hj) (sq_nonneg _)
      _ = V i * ∑ j ∈ Kb, a j ^ 2 := by rw [← Finset.sum_mul]; ring
      _ ≤ V i * ∑ j, a j ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (hV0 i)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => sq_nonneg _)
      _ ≤ V i * a0 := mul_le_mul_of_nonneg_left hsq (hV0 i)
  have hKi := Finset.mem_filter.1 hi
  refine ⟨i, hKi.1, hKi.2, ?_⟩
  have h1 : (1 - δ / 2) * ν ≤ V i * (1 - δ) := by rw [hδ] at *; nlinarith
  have h2 : (1 + δ / 2) * ν * (1 - δ) ≤ (1 - δ / 2) * ν := by nlinarith [mul_pos hδpos hν]
  have h3 : (1 + δ / 2) * ν * (1 - δ) ≤ V i * (1 - δ) := h2.trans h1
  exact le_of_mul_le_mul_right h3 (by linarith)

end SwapSvdIncAux

end TrackB

end RestrictedPolynomials

end

end


section

/- RestrictedPolynomials.TrackB.SwapSvdInc -/
section

open Finset

open scoped BigOperators NNRat

noncomputable section

namespace RestrictedPolynomials

namespace TrackB

section SwapSvdInc

variable {α : Type} [Fintype α] [DecidableEq α] {ι : Type} [Fintype ι] [DecidableEq ι]


def SwapDependsOn (A : Finset ι) (u : (ι → α) → ℂ) : Prop :=
  ∀ x y : ι → α, (∀ i ∈ A, x i = y i) → u x = u y


def swapFixAt (I : Finset ι) (z : ι → α) (x : ι → α) : ι → α :=
  fun i => if i ∈ I then z i else x i


def SwapSvdIncOut (c ε B : ℝ) (R S : Finset ι) (f : (ι → α) → ℂ) : Prop :=
  ∃ (g h : (ι → α) → ℂ) (η : ℂ),
    l2sq g = 1 ∧ l2sq h = 1 ∧
    (∀ x, ‖g x‖ ≤ 27 * B / (c ^ 7 * ε ^ 28 * Real.sqrt (l2sq f))) ∧
    (∀ x, ‖h x‖ ≤ 27 * B / (c ^ 7 * ε ^ 28 * Real.sqrt (l2sq f))) ∧
    c ^ 2 * ε ^ 9 / 6 ≤ ‖η‖ ∧
    ((SwapDependsOn S g ∧ SwapDependsOn (R \ S) h ∧
      (1 + ε ^ 2 / 10 ^ 11) * ((val f f f f).re / l2sq f ^ 2) ≤ (val g g g g).re ∧
      ∀ (I : Finset ι), I ⊆ S → ∀ (z : ι → α) (P : (ι → α) → ℂ), SwapDependsOn (S \ I) P →
        uinner (fun x => f (swapFixAt I z x)) (fun x => P x * h x) =
          η * (Real.sqrt (l2sq f) : ℂ) * uinner (fun x => g (swapFixAt I z x)) P) ∨
     (SwapDependsOn S g ∧ SwapDependsOn (R \ S) h ∧
      (1 + ε ^ 2 / 10 ^ 11) * ((val f f f f).re / l2sq f ^ 2) ≤ (val h h h h).re ∧
      ∀ (I : Finset ι), I ⊆ R \ S → ∀ (z : ι → α) (P : (ι → α) → ℂ),
        SwapDependsOn ((R \ S) \ I) P →
        uinner (fun x => f (swapFixAt I z x)) (fun x => g x * P x) =
          η * (Real.sqrt (l2sq f) : ℂ) * uinner (fun x => h (swapFixAt I z x)) P))

private lemma sic_swapNorm_sq (u : (ι → α) → ℂ) :
    swapNorm u ^ 2 = ((val u u u u).re) ^ (1 / 2 : ℝ) := by
  rw [swapNorm, ← Real.rpow_natCast, ← Real.rpow_mul (val_re_nonneg_pair u u)]
  norm_num


private lemma sic_hnv {ε : ℝ} (hε0 : 0 < ε) (f : (ι → α) → ℂ)
    (hnv : ε ^ 2 / 2 ≤ ((val f f f f).re) ^ (1 / 2 : ℝ) / l2sq f) :
    0 < l2sq f ∧ ε * Real.sqrt (l2sq f) ≤ 2 * swapNorm f := by
  have h0 := l2sq_nonneg f
  have hpos : 0 < l2sq f := by
    rcases h0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hnv; simp at hnv; nlinarith [sq_nonneg ε]
  refine ⟨hpos, ?_⟩
  have h1 : ε ^ 2 / 2 * l2sq f ≤ ((val f f f f).re) ^ (1 / 2 : ℝ) := by
    rwa [le_div_iff₀ hpos] at hnv
  rw [← sic_swapNorm_sq] at h1
  have hs := swapNorm_nonneg f
  have hL := Real.sq_sqrt h0
  have h2 : (ε * Real.sqrt (l2sq f)) ^ 2 ≤ (2 * swapNorm f) ^ 2 := by
    rw [mul_pow, hL]; nlinarith [sq_nonneg (swapNorm f)]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h2


private lemma sic_hΔ {c ε : ℝ} (hc0 : 0 < c) (f Δ : (ι → α) → ℂ)
    (hΔ : ((val Δ Δ Δ Δ).re) ^ (1 / 2 : ℝ) ≤ c ^ 2 * ε ^ 8 * l2sq f) :
    swapNorm Δ ≤ c * ε ^ 4 * Real.sqrt (l2sq f) := by
  have h0 := l2sq_nonneg f
  rw [← sic_swapNorm_sq] at hΔ
  have h2 : swapNorm Δ ^ 2 ≤ (c * ε ^ 4 * Real.sqrt (l2sq f)) ^ 2 := by
    calc swapNorm Δ ^ 2 ≤ _ := hΔ
      _ = _ := by rw [mul_pow, Real.sq_sqrt h0]; ring
  exact (pow_le_pow_iff_left₀ (swapNorm_nonneg _) (by positivity) (by norm_num)).1 h2


private def sicK (c ε : ℝ) {S : Finset ι} {f : (ι → α) → ℂ} (d : SwapSvdData S f) (t : ℕ) :
    Finset (Fin d.r) :=
  Finset.univ.filter fun i : Fin d.r => i.val < t ∧ c * ε ^ 4 * Real.sqrt (l2sq f) / t ≤ d.lam i

private lemma sic_card_lt (r t : ℕ) : (Finset.univ.filter fun i : Fin r => i.val < t).card ≤ t := by
  calc _ ≤ (Finset.range t).card :=
        Finset.card_le_card_of_injOn (fun i : Fin r => i.val)
          (fun i hi => by simpa using (Finset.mem_filter.1 hi).2)
          (fun i _ j _ h => Fin.ext h)
    _ = t := Finset.card_range t

private lemma sic_swapNorm_truncOn_le {S : Finset ι} {f : (ι → α) → ℂ} (d : SwapSvdData S f)
    (x₀ : ι → α) (s : Finset (Fin d.r)) : swapNorm (d.truncOn s) ≤ ∑ i ∈ s, d.lam i := by
  have e : d.truncOn s = fun x => ∑ i ∈ s, (d.lam i : ℂ) * prodSplit S (d.g i) (d.h i) x := rfl
  rw [e]
  refine (svdInc_swapNorm_sum_le s (fun i => fun x => (d.lam i : ℂ) * prodSplit S (d.g i) (d.h i) x)).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : (fun x => (d.lam i : ℂ) * prodSplit S (d.g i) (d.h i) x) =
      (d.lam i : ℂ) • prodSplit S (d.g i) (d.h i) := rfl
  rw [h1, swapNorm_smul]
  have hg : l2sq (d.g i) = 1 := by
    have := svdInc_ofReal_l2sq (d.g i)
    rw [d.isJSVD.orth_g i i, if_pos rfl] at this
    exact_mod_cast this
  have hh : l2sq (d.h i) = 1 := by
    have := svdInc_ofReal_l2sq (d.h i)
    rw [d.isJSVD.orth_h i i, if_pos rfl] at this
    exact_mod_cast this
  have := svdInc_swapNorm_prodSplit_le_one (S := S) (d.g i) (d.h i) hg hh
  rw [Complex.norm_real, Real.norm_of_nonneg (svdInc_lam_pos d i).le]
  nlinarith [svdInc_lam_pos d i]

private lemma sic_lowerF_core {c ε : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 10 ^ 13) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (f : (ι → α) → ℂ) (S : Finset ι) (d : SwapSvdData S f) (t : ℕ)
    (ht : (t : ℝ) * (c ^ 4 * ε ^ 16) ≤ 9)
    (hΔ : ((val (fun x => f x - d.trunc t x) (fun x => f x - d.trunc t x)
        (fun x => f x - d.trunc t x) (fun x => f x - d.trunc t x)).re) ^ (1 / 2 : ℝ) ≤
        c ^ 2 * ε ^ 8 * l2sq f)
    (hnv : ε ^ 2 / 2 ≤ ((val f f f f).re) ^ (1 / 2 : ℝ) / l2sq f) :
    swapNorm (fun x => f x - d.truncOn (sicK c ε d t) x) ≤
        2 * c * ε ^ 4 * Real.sqrt (l2sq f) ∧
      (1 - 4 * c * ε ^ 2) * swapNorm f ≤ swapNorm (d.truncOn (sicK c ε d t)) ∧
      ∀ i ∈ sicK c ε d t, c ^ 5 * ε ^ 20 / 9 * Real.sqrt (l2sq f) ≤ d.lam i := by
  obtain ⟨hpos, hε⟩ := sic_hnv hε0 f hnv
  obtain ⟨x₀⟩ := svdInc_nonempty_of_l2sq_pos hpos
  set L := Real.sqrt (l2sq f) with hLdef
  have hL : 0 < L := Real.sqrt_pos.2 hpos
  have hA : swapNorm (fun x => f x - d.truncOn (sicK c ε d t) x) ≤ 2 * c * ε ^ 4 * L := by
    set Tt : Finset (Fin d.r) := Finset.univ.filter fun i : Fin d.r => i.val < t with hTt
    set A : Finset (Fin d.r) := Tt.filter fun i => ¬ (c * ε ^ 4 * L / t ≤ d.lam i) with hAdef
    have hK : Tt.filter (fun i => c * ε ^ 4 * L / t ≤ d.lam i) = sicK c ε d t := by
      ext i; simp [sicK, hTt, hLdef]
    have hpt : ∀ x, f x - d.truncOn (sicK c ε d t) x =
        (f x - d.trunc t x) + d.truncOn A x := by
      intro x
      have h1 := Finset.sum_filter_add_sum_filter_not Tt (fun i => c * ε ^ 4 * L / t ≤ d.lam i)
        (fun i => (d.lam i : ℂ) * (svdIncG d i x * svdIncH d i x))
      rw [hK] at h1
      have e1 : d.trunc t x = ∑ i ∈ Tt, (d.lam i : ℂ) * (svdIncG d i x * svdIncH d i x) :=
        svdInc_truncOn_apply d _ x
      have e2 : d.truncOn (sicK c ε d t) x =
          ∑ i ∈ sicK c ε d t, (d.lam i : ℂ) * (svdIncG d i x * svdIncH d i x) :=
        svdInc_truncOn_apply d _ x
      have e3 : d.truncOn A x = ∑ i ∈ A, (d.lam i : ℂ) * (svdIncG d i x * svdIncH d i x) :=
        svdInc_truncOn_apply d _ x
      rw [e1, e2, e3, ← h1]
      ring
    have hfun : (fun x => f x - d.truncOn (sicK c ε d t) x) =
        (fun x => f x - d.trunc t x) + d.truncOn A := by
      funext x; exact hpt x
    rw [hfun]
    refine (swapNorm_add_le _ _).trans ?_
    have h1 := sic_hΔ hc0 f _ hΔ
    have h2 := sic_swapNorm_truncOn_le d x₀ A
    have h3 : ∑ i ∈ A, d.lam i ≤ c * ε ^ 4 * L := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · have : A = ∅ := by
          ext i; simp [hAdef, hTt, h0]
        rw [this]; simp; positivity
      · have htpos : (0 : ℝ) < t := by exact_mod_cast h0
        calc ∑ i ∈ A, d.lam i ≤ ∑ i ∈ A, c * ε ^ 4 * L / t := by
              refine Finset.sum_le_sum fun i hi => ?_
              have := (Finset.mem_filter.1 hi).2
              exact (not_le.1 this).le
          _ = A.card * (c * ε ^ 4 * L / t) := by simp
          _ ≤ t * (c * ε ^ 4 * L / t) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have : A.card ≤ t := (Finset.card_filter_le _ _).trans (sic_card_lt d.r t)
              exact_mod_cast this
          _ = c * ε ^ 4 * L := by field_simp
    linarith
  refine ⟨hA, ?_, ?_⟩
  · have hdec : f = fun x => (fun x => f x - d.truncOn (sicK c ε d t) x) x + d.truncOn (sicK c ε d t) x := by
      funext x; ring
    have h1 : swapNorm f ≤ swapNorm (fun x => f x - d.truncOn (sicK c ε d t) x) +
        swapNorm (d.truncOn (sicK c ε d t)) := by
      conv_lhs => rw [hdec]
      exact swapNorm_add_le (fun x => f x - d.truncOn (sicK c ε d t) x) _
    have h2 : 2 * c * ε ^ 4 * L ≤ 4 * c * ε ^ 2 * swapNorm f := by
      have : ε ^ 2 * L ≤ 2 * swapNorm f := by
        have : ε ^ 2 * L ≤ ε * L := by
          have := mul_le_mul_of_nonneg_right (show ε ^ 2 ≤ ε by nlinarith) hL.le
          exact this
        linarith
      have h5 := mul_le_mul_of_nonneg_left this (show 0 ≤ c * ε ^ 2 by positivity)
      nlinarith [h5]
    nlinarith
  · intro i hi
    have hi' := (Finset.mem_filter.1 hi).2
    have htpos : (0 : ℝ) < t := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hi'.1)
    refine le_trans ?_ hi'.2
    rw [le_div_iff₀ htpos]
    have : c ^ 5 * ε ^ 20 / 9 * L * t = c * ε ^ 4 * L * ((t : ℝ) * (c ^ 4 * ε ^ 16) / 9) := by ring
    rw [this]
    have h9 : (t : ℝ) * (c ^ 4 * ε ^ 16) / 9 ≤ 1 := by linarith
    have : 0 ≤ c * ε ^ 4 * L := by positivity
    nlinarith


theorem swap_valf {c ε B : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 10 ^ 13) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (f : (ι → α) → ℂ) (S R : Finset ι) (hSR : S ⊆ R) (hdep : SwapDependsOn R f)
    (hB : ∀ x, ‖f x‖ ≤ B) (d : SwapSvdData S f) (t : ℕ) (ht : (t : ℝ) * (c ^ 4 * ε ^ 16) ≤ 9)
    (hΔ : ((val (fun x => f x - d.trunc t x) (fun x => f x - d.trunc t x)
        (fun x => f x - d.trunc t x) (fun x => f x - d.trunc t x)).re) ^ (1 / 2 : ℝ) ≤
        c ^ 2 * ε ^ 8 * l2sq f)
    (hnv : ε ^ 2 / 2 ≤ ((val f f f f).re) ^ (1 / 2 : ℝ) / l2sq f) :
    (val f f f f).re * (1 - 16 * c * ε ^ 2) ≤
        (val (d.truncOn (Finset.univ.filter fun i : Fin d.r =>
            i.val < t ∧ c * ε ^ 4 * Real.sqrt (l2sq f) / t ≤ d.lam i))
          (d.truncOn (Finset.univ.filter fun i : Fin d.r =>
            i.val < t ∧ c * ε ^ 4 * Real.sqrt (l2sq f) / t ≤ d.lam i))
          (d.truncOn (Finset.univ.filter fun i : Fin d.r =>
            i.val < t ∧ c * ε ^ 4 * Real.sqrt (l2sq f) / t ≤ d.lam i))
          (d.truncOn (Finset.univ.filter fun i : Fin d.r =>
            i.val < t ∧ c * ε ^ 4 * Real.sqrt (l2sq f) / t ≤ d.lam i))).re ∧
      (val (d.truncOn (Finset.univ.filter fun i : Fin d.r =>
            i.val < t ∧ c * ε ^ 4 * Real.sqrt (l2sq f) / t ≤ d.lam i))
          (d.truncOn (Finset.univ.filter fun i : Fin d.r =>
            i.val < t ∧ c * ε ^ 4 * Real.sqrt (l2sq f) / t ≤ d.lam i))
          (d.truncOn (Finset.univ.filter fun i : Fin d.r =>
            i.val < t ∧ c * ε ^ 4 * Real.sqrt (l2sq f) / t ≤ d.lam i))
          (d.truncOn (Finset.univ.filter fun i : Fin d.r =>
            i.val < t ∧ c * ε ^ 4 * Real.sqrt (l2sq f) / t ≤ d.lam i))).re ≤
        (swapValOn Sᶜ (d.truncOn (Finset.univ.filter fun i : Fin d.r =>
            i.val < t ∧ c * ε ^ 4 * Real.sqrt (l2sq f) / t ≤ d.lam i))
          (d.truncOn (Finset.univ.filter fun i : Fin d.r =>
            i.val < t ∧ c * ε ^ 4 * Real.sqrt (l2sq f) / t ≤ d.lam i))
          (d.truncOn (Finset.univ.filter fun i : Fin d.r =>
            i.val < t ∧ c * ε ^ 4 * Real.sqrt (l2sq f) / t ≤ d.lam i))
          (d.truncOn (Finset.univ.filter fun i : Fin d.r =>
            i.val < t ∧ c * ε ^ 4 * Real.sqrt (l2sq f) / t ≤ d.lam i))).re := by
  obtain ⟨-, h2, -⟩ := sic_lowerF_core hc0 hc1 hε0 hε1 f S d t ht hΔ hnv
  refine ⟨?_, val_le_swapValOn _ _⟩
  have hs := swapNorm_nonneg f
  have hx : 0 ≤ 1 - 4 * c * ε ^ 2 := by nlinarith [mul_pos hc0 (sq_pos_of_pos hε0), pow_le_one₀ hε0.le hε1 (n := 2)]
  have h4 := pow_le_pow_left₀ (mul_nonneg hx hs) h2 4
  rw [swapNorm_pow_four, mul_pow, swapNorm_pow_four] at h4
  have hb : 1 + (4 : ℕ) * (-(4 * c * ε ^ 2)) ≤ (1 + -(4 * c * ε ^ 2)) ^ 4 :=
    one_add_mul_le_pow (by nlinarith [mul_pos hc0 (sq_pos_of_pos hε0), pow_le_one₀ hε0.le hε1 (n := 2)]) 4
  have hv := val_re_nonneg_pair f f
  calc (val f f f f).re * (1 - 16 * c * ε ^ 2) ≤ (val f f f f).re * (1 + -(4 * c * ε ^ 2)) ^ 4 := by
        apply mul_le_mul_of_nonneg_left _ hv; push_cast at hb; linarith
    _ = (1 - 4 * c * ε ^ 2) ^ 4 * (val f f f f).re := by ring
    _ ≤ _ := h4

private lemma sic_fix_agree_S {S I : Finset ι} (hI : I ⊆ Sᶜ) (z x : ι → α) :
    ∀ k ∈ S, swapFixAt I z x k = x k := by
  intro k hk
  simp only [swapFixAt]
  rw [if_neg]
  intro h
  exact (Finset.mem_compl.1 (hI h)) hk

private lemma sic_fix_agree_C {S I : Finset ι} (hI : I ⊆ S) (z x : ι → α) :
    ∀ k ∈ Sᶜ, swapFixAt I z x k = x k := by
  intro k hk
  simp only [swapFixAt]
  rw [if_neg]
  intro h
  exact (Finset.mem_compl.1 hk) (hI h)

private lemma sic_uinner_GH {S : Finset ι} {f : (ι → α) → ℂ} (d : SwapSvdData S f) (x₀ : ι → α)
    (j i : Fin d.r) (A B : (ι → α) → ℂ)
    (hA : ∀ x y : ι → α, (∀ k ∈ Sᶜ, x k = y k) → A x = A y)
    (hB : ∀ x y : ι → α, (∀ k ∈ Sᶜ, x k = y k) → B x = B y) :
    uinner (fun x => svdIncG d j x * A x) (fun x => svdIncG d i x * B x) =
      (if j = i then 1 else 0) * uinner A B := by
  have hk : ∀ x, svdIncG d j x * A x * star (svdIncG d i x * B x) =
      (svdIncG d j x * star (svdIncG d i x)) * (A x * star (B x)) := by
    intro x; rw [star_mul']; ring
  have ho := svdInc_orth_G d x₀ j i
  unfold uinner at ho ⊢
  simp only [hk]
  rw [svdInc_expect_mul_dep S x₀ _ _
    (fun x y h => by rw [svdInc_G_dep d j x y h, svdInc_G_dep d i x y h])
    (fun x y h => by rw [hA x y h, hB x y h]), ho]

private lemma sic_uinner_HG {S : Finset ι} {f : (ι → α) → ℂ} (d : SwapSvdData S f) (x₀ : ι → α)
    (j i : Fin d.r) (A B : (ι → α) → ℂ)
    (hA : ∀ x y : ι → α, (∀ k ∈ S, x k = y k) → A x = A y)
    (hB : ∀ x y : ι → α, (∀ k ∈ S, x k = y k) → B x = B y) :
    uinner (fun x => A x * svdIncH d j x) (fun x => B x * svdIncH d i x) =
      uinner A B * (if j = i then 1 else 0) := by
  have hk : ∀ x, A x * svdIncH d j x * star (B x * svdIncH d i x) =
      (A x * star (B x)) * (svdIncH d j x * star (svdIncH d i x)) := by
    intro x; rw [star_mul']; ring
  have ho := svdInc_orth_H d x₀ j i
  unfold uinner at ho ⊢
  simp only [hk]
  rw [svdInc_expect_mul_dep S x₀ _ _
    (fun x y h => by rw [hA x y h, hB x y h])
    (fun x y h => by rw [svdInc_H_dep_compl d j x y h, svdInc_H_dep_compl d i x y h]), ho]


private lemma sic_id2 {S : Finset ι} {f : (ι → α) → ℂ} (d : SwapSvdData S f) (x₀ : ι → α)
    (s : Finset (Fin d.r)) (a : Fin d.r → ℂ) (I : Finset ι) (hI : I ⊆ Sᶜ) (z : ι → α)
    (P : (ι → α) → ℂ) (hP : ∀ x y : ι → α, (∀ k ∈ Sᶜ, x k = y k) → P x = P y) :
    uinner (fun x => f (swapFixAt I z x)) (fun x => (∑ i ∈ s, a i * svdIncG d i x) * P x) =
      ∑ i ∈ s, (d.lam i : ℂ) * star (a i) *
        uinner (fun x => svdIncH d i (swapFixAt I z x)) P := by
  have h1 : (fun x => f (swapFixAt I z x)) = fun x => ∑ j, (d.lam j : ℂ) *
      (svdIncG d j x * svdIncH d j (swapFixAt I z x)) := by
    funext x
    rw [svdInc_decomp d (swapFixAt I z x)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [svdInc_G_dep d j _ x (sic_fix_agree_S hI z x)]
  have h2 : (fun x => (∑ i ∈ s, a i * svdIncG d i x) * P x) =
      fun x => ∑ i ∈ s, a i * (svdIncG d i x * P x) := by
    funext x; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2, svdInc_uinner_lin Finset.univ s (fun j => (d.lam j : ℂ)) a
    (fun j x => svdIncG d j x * svdIncH d j (swapFixAt I z x)) (fun i x => svdIncG d i x * P x)]
  have hdep : ∀ j : Fin d.r, ∀ x y : ι → α, (∀ k ∈ Sᶜ, x k = y k) →
      svdIncH d j (swapFixAt I z x) = svdIncH d j (swapFixAt I z y) := by
    intro j x y h
    apply svdInc_H_dep_compl
    intro k hk
    simp only [swapFixAt]
    by_cases hkI : k ∈ I <;> simp [hkI, h k hk]
  simp only [sic_uinner_GH d x₀ _ _ _ _ (hdep _) hP]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h


private lemma sic_id1 {S : Finset ι} {f : (ι → α) → ℂ} (d : SwapSvdData S f) (x₀ : ι → α)
    (i : Fin d.r) (I : Finset ι) (hI : I ⊆ S) (z : ι → α) (P : (ι → α) → ℂ)
    (hP : ∀ x y : ι → α, (∀ k ∈ S, x k = y k) → P x = P y) :
    uinner (fun x => f (swapFixAt I z x)) (fun x => P x * svdIncH d i x) =
      (d.lam i : ℂ) * uinner (fun x => svdIncG d i (swapFixAt I z x)) P := by
  have h1 : (fun x => f (swapFixAt I z x)) = fun x => ∑ j, (d.lam j : ℂ) *
      (svdIncG d j (swapFixAt I z x) * svdIncH d j x) := by
    funext x
    rw [svdInc_decomp d (swapFixAt I z x)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [svdInc_H_dep_compl d j _ x (sic_fix_agree_C hI z x)]
  have h2 : (fun x => P x * svdIncH d i x) = fun x => ∑ j ∈ ({i} : Finset (Fin d.r)),
      (1 : ℂ) * (P x * svdIncH d j x) := by
    funext x; simp
  rw [h1, h2, svdInc_uinner_lin Finset.univ {i} (fun j => (d.lam j : ℂ)) (fun _ => (1 : ℂ))
    (fun j x => svdIncG d j (swapFixAt I z x) * svdIncH d j x) (fun j x => P x * svdIncH d j x)]
  have hdep : ∀ j : Fin d.r, ∀ x y : ι → α, (∀ k ∈ S, x k = y k) →
      svdIncG d j (swapFixAt I z x) = svdIncG d j (swapFixAt I z y) := by
    intro j x y h
    apply svdInc_G_dep
    intro k hk
    simp only [swapFixAt]
    by_cases hkI : k ∈ I <;> simp [hkI, h k hk]
  simp only [sic_uinner_HG d x₀ _ _ _ _ (hdep _) hP]
  simp

private lemma sic_val_one {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty (κ → α)] :
    val (fun _ : κ → α => (1 : ℂ)) (fun _ => 1) (fun _ => 1) (fun _ => 1) = 1 := by
  simp [val]

private lemma sic_val_G {S : Finset ι} {f : (ι → α) → ℂ} (d : SwapSvdData S f) (x₀ : ι → α)
    (i : Fin d.r) :
    val (svdIncG d i) (svdIncG d i) (svdIncG d i) (svdIncG d i) =
      val (d.g i) (d.g i) (d.g i) (d.g i) := by
  haveI : Nonempty (↥Sᶜ → α) := ⟨fun k => x₀ k⟩
  unfold svdIncG
  rw [val_prodSplit_self, sic_val_one, mul_one]

private lemma sic_val_H {S : Finset ι} {f : (ι → α) → ℂ} (d : SwapSvdData S f) (x₀ : ι → α)
    (i : Fin d.r) :
    val (svdIncH d i) (svdIncH d i) (svdIncH d i) (svdIncH d i) =
      val (d.h i) (d.h i) (d.h i) (d.h i) := by
  haveI : Nonempty (↥S → α) := ⟨fun k => x₀ k⟩
  unfold svdIncH
  rw [val_prodSplit_self, sic_val_one, one_mul]

private lemma sic_l2sq_G {S : Finset ι} {f : (ι → α) → ℂ} (d : SwapSvdData S f) (x₀ : ι → α)
    (i : Fin d.r) : l2sq (svdIncG d i) = 1 := by
  have := svdInc_ofReal_l2sq (svdIncG d i)
  rw [svdInc_orth_G d x₀ i i, if_pos rfl] at this
  exact_mod_cast this

private lemma sic_l2sq_H {S : Finset ι} {f : (ι → α) → ℂ} (d : SwapSvdData S f) (x₀ : ι → α)
    (i : Fin d.r) : l2sq (svdIncH d i) = 1 := by
  have := svdInc_ofReal_l2sq (svdIncH d i)
  rw [svdInc_orth_H d x₀ i i, if_pos rfl] at this
  exact_mod_cast this

private lemma sic_out_of_single {c ε B : ℝ} {f : (ι → α) → ℂ} (R S : Finset ι)
    (hdep : SwapDependsOn R f) (hB : ∀ x, ‖f x‖ ≤ B) (d : SwapSvdData S f)
    (hpos : 0 < l2sq f) (i : Fin d.r)
    (hη : c ^ 2 * ε ^ 9 / 6 ≤ d.lam i / Real.sqrt (l2sq f))
    (hbd : B / d.lam i ≤ 27 * B / (c ^ 7 * ε ^ 28 * Real.sqrt (l2sq f)))
    (hgain : (1 + ε ^ 2 / 10 ^ 11) * ((val f f f f).re / l2sq f ^ 2) ≤
        (val (d.g i) (d.g i) (d.g i) (d.g i)).re ∨
      (1 + ε ^ 2 / 10 ^ 11) * ((val f f f f).re / l2sq f ^ 2) ≤
        (val (d.h i) (d.h i) (d.h i) (d.h i)).re) :
    SwapSvdIncOut c ε B R S f := by
  obtain ⟨x₀⟩ := svdInc_nonempty_of_l2sq_pos hpos
  have hL : 0 < Real.sqrt (l2sq f) := Real.sqrt_pos.2 hpos
  have hlam := svdInc_lam_pos d i
  have hbs := svdInc_bounds hB d i
  have hLc : ((d.lam i / Real.sqrt (l2sq f) : ℝ) : ℂ) * (Real.sqrt (l2sq f) : ℂ) = (d.lam i : ℂ) := by
    have : (Real.sqrt (l2sq f) : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    push_cast
    field_simp
  have hdS : SwapDependsOn S (svdIncG d i) := fun x y h => svdInc_G_dep d i x y h
  have hdH : SwapDependsOn (R \ S) (svdIncH d i) := fun x y h => svdInc_H_dep hdep d i x y h
  have hid1 : ∀ (I : Finset ι), I ⊆ S → ∀ (z : ι → α) (P : (ι → α) → ℂ), SwapDependsOn (S \ I) P →
      uinner (fun x => f (swapFixAt I z x)) (fun x => P x * svdIncH d i x) =
        ((d.lam i / Real.sqrt (l2sq f) : ℝ) : ℂ) * (Real.sqrt (l2sq f) : ℂ) *
          uinner (fun x => svdIncG d i (swapFixAt I z x)) P := by
    intro I hI z P hP
    rw [hLc]
    refine sic_id1 d x₀ i I hI z P (fun x y h => hP x y (fun k hk => h k ?_))
    exact (Finset.mem_sdiff.1 hk).1
  have hid2 : ∀ (I : Finset ι), I ⊆ R \ S → ∀ (z : ι → α) (P : (ι → α) → ℂ),
      SwapDependsOn ((R \ S) \ I) P →
      uinner (fun x => f (swapFixAt I z x)) (fun x => svdIncG d i x * P x) =
        ((d.lam i / Real.sqrt (l2sq f) : ℝ) : ℂ) * (Real.sqrt (l2sq f) : ℂ) *
          uinner (fun x => svdIncH d i (swapFixAt I z x)) P := by
    intro I hI z P hP
    rw [hLc]
    have hIc : I ⊆ Sᶜ := fun k hk => Finset.mem_compl.2 (Finset.mem_sdiff.1 (hI hk)).2
    have := sic_id2 d x₀ {i} (fun _ => 1) I hIc z P (fun x y h => hP x y (fun k hk => h k (by
      have := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hk).1).2
      exact Finset.mem_compl.2 this)))
    simpa using this
  refine ⟨svdIncG d i, svdIncH d i, ((d.lam i / Real.sqrt (l2sq f) : ℝ) : ℂ), sic_l2sq_G d x₀ i,
    sic_l2sq_H d x₀ i, fun x => (hbs.1 x).trans hbd, fun x => (hbs.2 x).trans hbd, ?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hη
  · rcases hgain with hg | hg
    · left
      refine ⟨hdS, hdH, ?_, hid1⟩
      rw [sic_val_G d x₀ i]; exact hg
    · right
      refine ⟨hdS, hdH, ?_, hid2⟩
      rw [sic_val_H d x₀ i]; exact hg

private lemma sic_bd {c ε B lam L : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 10 ^ 13) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hB : 0 ≤ B) (hL : 0 < L) (hlam : 0 < lam)
    (hη : c ^ 2 * ε ^ 9 / 6 ≤ lam / L) : B / lam ≤ 27 * B / (c ^ 7 * ε ^ 28 * L) := by
  have h1 : c ^ 2 * ε ^ 9 / 6 * L ≤ lam := by rwa [le_div_iff₀ hL] at hη
  have hc1' : c ≤ 1 := by linarith
  have h5 : c ^ 5 * ε ^ 19 ≤ 1 := by
    have a := pow_le_one₀ hc0.le hc1' (n := 5)
    have b := pow_le_one₀ hε0.le hε1 (n := 19)
    nlinarith [pow_pos hc0 5, pow_pos hε0 19]
  rw [div_le_div_iff₀ hlam (by positivity)]
  have h6 : c ^ 7 * ε ^ 28 = c ^ 2 * ε ^ 9 * (c ^ 5 * ε ^ 19) := by ring
  have h7 : c ^ 7 * ε ^ 28 ≤ c ^ 2 * ε ^ 9 := by
    rw [h6]
    have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ c ^ 2 * ε ^ 9 by positivity)
    linarith
  calc B * (c ^ 7 * ε ^ 28 * L) ≤ B * (c ^ 2 * ε ^ 9 * L) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h7 hL.le) hB
    _ ≤ 27 * B * lam := by nlinarith [mul_nonneg hB (mul_nonneg (show 0 ≤ c ^ 2 * ε ^ 9 by positivity) hL.le)]

private lemma sic_nu {ε : ℝ} (hε0 : 0 < ε) (f : (ι → α) → ℂ)
    (hnv : ε ^ 2 / 2 ≤ ((val f f f f).re) ^ (1 / 2 : ℝ) / l2sq f)
    (hnv' : ((val f f f f).re) ^ (1 / 2 : ℝ) / l2sq f ≤ 99 / 100) :
    0 < l2sq f ∧ ε ^ 4 / 4 ≤ (val f f f f).re / l2sq f ^ 2 ∧
      (val f f f f).re / l2sq f ^ 2 ≤ 9801 / 10000 := by
  obtain ⟨hpos, -⟩ := sic_hnv hε0 f hnv
  have hv := val_re_nonneg_pair f f
  have hsq : (((val f f f f).re) ^ (1 / 2 : ℝ)) ^ 2 = (val f f f f).re := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]; norm_num
  have hr0 : 0 ≤ ((val f f f f).re) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hv _
  refine ⟨hpos, ?_, ?_⟩
  · have h1 : ε ^ 2 / 2 * l2sq f ≤ ((val f f f f).re) ^ (1 / 2 : ℝ) := by
      rwa [le_div_iff₀ hpos] at hnv
    have h2 : (ε ^ 2 / 2 * l2sq f) ^ 2 ≤ (val f f f f).re := by
      rw [← hsq]; exact pow_le_pow_left₀ (by positivity) h1 2
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · have h1 : ((val f f f f).re) ^ (1 / 2 : ℝ) ≤ 99 / 100 * l2sq f := by
      rwa [div_le_iff₀ hpos] at hnv'
    have h2 : (val f f f f).re ≤ (99 / 100 * l2sq f) ^ 2 := by
      rw [← hsq]; exact pow_le_pow_left₀ hr0 h1 2
    rw [div_le_iff₀ (by positivity)]
    nlinarith

private lemma sic_valf_norm {c ε B : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 10 ^ 13) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (f : (ι → α) → ℂ) (S R : Finset ι) (hSR : S ⊆ R) (hdep : SwapDependsOn R f)
    (hB : ∀ x, ‖f x‖ ≤ B) (d : SwapSvdData S f) (t : ℕ) (ht : (t : ℝ) * (c ^ 4 * ε ^ 16) ≤ 9)
    (hΔ : ((val (fun x => f x - d.trunc t x) (fun x => f x - d.trunc t x)
        (fun x => f x - d.trunc t x) (fun x => f x - d.trunc t x)).re) ^ (1 / 2 : ℝ) ≤
        c ^ 2 * ε ^ 8 * l2sq f)
    (hnv : ε ^ 2 / 2 ≤ ((val f f f f).re) ^ (1 / 2 : ℝ) / l2sq f) :
    (val f f f f).re / l2sq f ^ 2 * (1 - 16 * c * ε ^ 2) ≤
      ∑ i ∈ sicK c ε d t, (d.lam i ^ 2 / l2sq f) ^ 2 *
          (val (d.h i) (d.h i) (d.h i) (d.h i)).re +
        2 * ∑ i ∈ sicK c ε d t, ∑ j ∈ (sicK c ε d t).filter (fun j => i < j),
          (d.lam i ^ 2 / l2sq f) * (d.lam j ^ 2 / l2sq f) *
            (val (d.h i) (d.h j) (d.h i) (d.h j)).re := by
  obtain ⟨hpos, -⟩ := sic_hnv hε0 f hnv
  obtain ⟨h1, h2⟩ := swap_valf hc0 hc1 hε0 hε1 f S R hSR hdep hB d t ht hΔ hnv
  have hexp := swapValOn_svd_expansion S d.lam d.g d.h d.isJSVD.orth_g (sicK c ε d t)
  have h3 : (val f f f f).re * (1 - 16 * c * ε ^ 2) ≤
      ∑ i ∈ sicK c ε d t, d.lam i ^ 4 * (val (d.h i) (d.h i) (d.h i) (d.h i)).re +
        2 * ∑ i ∈ sicK c ε d t, ∑ j ∈ (sicK c ε d t).filter (fun j => i < j),
          d.lam i ^ 2 * d.lam j ^ 2 * (val (d.h i) (d.h j) (d.h i) (d.h j)).re := by
    rw [← hexp]; exact h1.trans h2
  have hn : 0 < l2sq f ^ 2 := by positivity
  have e : ∑ i ∈ sicK c ε d t, (d.lam i ^ 2 / l2sq f) ^ 2 *
          (val (d.h i) (d.h i) (d.h i) (d.h i)).re +
        2 * ∑ i ∈ sicK c ε d t, ∑ j ∈ (sicK c ε d t).filter (fun j => i < j),
          (d.lam i ^ 2 / l2sq f) * (d.lam j ^ 2 / l2sq f) *
            (val (d.h i) (d.h j) (d.h i) (d.h j)).re =
      (∑ i ∈ sicK c ε d t, d.lam i ^ 4 * (val (d.h i) (d.h i) (d.h i) (d.h i)).re +
        2 * ∑ i ∈ sicK c ε d t, ∑ j ∈ (sicK c ε d t).filter (fun j => i < j),
          d.lam i ^ 2 * d.lam j ^ 2 * (val (d.h i) (d.h j) (d.h i) (d.h j)).re) / l2sq f ^ 2 := by
    rw [add_div, mul_div_assoc, Finset.sum_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
  rw [e, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h3 hn.le

private lemma sic_l2sq_h {S : Finset ι} {f : (ι → α) → ℂ} (d : SwapSvdData S f) (i : Fin d.r) :
    l2sq (d.h i) = 1 := by
  have := svdInc_ofReal_l2sq (d.h i)
  rw [d.isJSVD.orth_h i i, if_pos rfl] at this
  exact_mod_cast this

private lemma sic_eta_of_a {c ε a lam L : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 10 ^ 13) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hL : 0 < L) (hlam : 0 < lam) (ha : a = lam ^ 2 / L ^ 2)
    (hge : ε ^ 6 / (4 * 10 ^ 11) ≤ a) : c ^ 2 * ε ^ 9 / 6 ≤ lam / L := by
  have hc4 : c ^ 4 ≤ 1 / 10 ^ 52 := by
    have := pow_le_pow_left₀ hc0.le hc1 4
    norm_num at this ⊢; linarith
  have h18 : ε ^ 18 ≤ ε ^ 6 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
  have h1 : (c ^ 2 * ε ^ 9 / 6) ^ 2 ≤ (lam / L) ^ 2 := by
    have e : (c ^ 2 * ε ^ 9 / 6) ^ 2 = c ^ 4 * ε ^ 18 / 36 := by ring
    rw [e, div_pow, ← ha]
    have : c ^ 4 * ε ^ 18 ≤ (1 / 10 ^ 52) * ε ^ 6 :=
      mul_le_mul hc4 h18 (by positivity) (by norm_num)
    have h6 : 0 ≤ ε ^ 6 := by positivity
    calc c ^ 4 * ε ^ 18 / 36 ≤ (1 / 10 ^ 52) * ε ^ 6 / 36 := by linarith
      _ ≤ ε ^ 6 / (4 * 10 ^ 11) := by
          rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
      _ ≤ a := hge
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h1


private lemma sic_norm_facts {S : Finset ι} {f : (ι → α) → ℂ} (d : SwapSvdData S f)
    (hpos : 0 < l2sq f) :
    (∀ i, 0 ≤ d.lam i ^ 2 / l2sq f) ∧ ∑ i, d.lam i ^ 2 / l2sq f = 1 ∧
      ∀ i j : Fin d.r, i ≤ j → d.lam j ^ 2 / l2sq f ≤ d.lam i ^ 2 / l2sq f := by
  refine ⟨fun i => by positivity, ?_, ?_⟩
  · rw [← Finset.sum_div, svdInc_sum_lam_sq]; exact div_self hpos.ne'
  · intro i j hij
    refine div_le_div_of_nonneg_right ?_ hpos.le
    have h := d.isJSVD.antitone hij
    have := svdInc_lam_pos d j
    nlinarith

private lemma sic_case2b_proof {c ε B : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 10 ^ 13) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (f : (ι → α) → ℂ) (S R : Finset ι) (hSR : S ⊆ R) (hdep : SwapDependsOn R f)
    (hB : ∀ x, ‖f x‖ ≤ B) (d : SwapSvdData S f) (t : ℕ) (ht : (t : ℝ) * (c ^ 4 * ε ^ 16) ≤ 9)
    (hΔ : ((val (fun x => f x - d.trunc t x) (fun x => f x - d.trunc t x)
        (fun x => f x - d.trunc t x) (fun x => f x - d.trunc t x)).re) ^ (1 / 2 : ℝ) ≤
        c ^ 2 * ε ^ 8 * l2sq f)
    (hnv : ε ^ 2 / 2 ≤ ((val f f f f).re) ^ (1 / 2 : ℝ) / l2sq f)
    (hnv' : ((val f f f f).re) ^ (1 / 2 : ℝ) / l2sq f ≤ 99 / 100)
    (hr : 0 < d.r) (hcase : d.lam ⟨0, hr⟩ / Real.sqrt (l2sq f) ≤ 1 - ε ^ 2 / 10 ^ 10)
    (hcross :
      2 * ∑ i ∈ Finset.univ.filter (fun i : Fin d.r =>
            i.val < t ∧ c * ε ^ 4 * Real.sqrt (l2sq f) / t ≤ d.lam i),
        ∑ j ∈ (Finset.univ.filter (fun i : Fin d.r =>
            i.val < t ∧ c * ε ^ 4 * Real.sqrt (l2sq f) / t ≤ d.lam i)).filter (fun j => i < j),
          (d.lam i ^ 2 / l2sq f) * (d.lam j ^ 2 / l2sq f) *
            (val (d.h i) (d.h j) (d.h i) (d.h j)).re ≤
      (1 - (d.lam ⟨0, hr⟩ / Real.sqrt (l2sq f)) ^ 2) / 4 * ((val f f f f).re / l2sq f ^ 2)) :
    SwapSvdIncOut c ε B R S f := by
  obtain ⟨hpos, hν1, hν2⟩ := sic_nu hε0 f hnv hnv'
  obtain ⟨x₀⟩ := svdInc_nonempty_of_l2sq_pos hpos
  have hL : 0 < Real.sqrt (l2sq f) := Real.sqrt_pos.2 hpos
  have hL2 : Real.sqrt (l2sq f) ^ 2 = l2sq f := Real.sq_sqrt hpos.le
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x₀)
  have hv1 := sic_valf_norm hc0 hc1 hε0 hε1 f S R hSR hdep hB d t ht hΔ hnv
  obtain ⟨hna0, hnsum, hnanti⟩ := sic_norm_facts d hpos
  set ν := (val f f f f).re / l2sq f ^ 2 with hνdef
  have hνpos : 0 < ν := lt_of_lt_of_le (by positivity) hν1
  set a0 := d.lam ⟨0, hr⟩ / Real.sqrt (l2sq f) with ha0def
  have ha0 : 0 ≤ a0 := div_nonneg (svdInc_lam_pos d _).le hL.le
  have ha0sq : a0 ^ 2 = d.lam ⟨0, hr⟩ ^ 2 / l2sq f := by
    rw [ha0def, div_pow, hL2]
  set δ := 1 - a0 ^ 2 with hδdef
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
  have hx : ε ^ 2 / 10 ^ 10 ≤ δ := by
    have h1 : a0 ≤ 1 - ε ^ 2 / 10 ^ 10 := hcase
    have h2 : 0 ≤ ε ^ 2 / 10 ^ 10 := by positivity
    have h3 : ε ^ 2 / 10 ^ 10 ≤ 1 := by linarith
    nlinarith
  have hδ16 : 16 * c * ε ^ 2 ≤ δ / 12 := by
    have : 16 * c * ε ^ 2 ≤ 16 * (1 / 10 ^ 13) * ε ^ 2 := by
      have := mul_le_mul_of_nonneg_right hc1 (show 0 ≤ 16 * ε ^ 2 by positivity)
      linarith
    have h4 : 16 * (1 / 10 ^ 13) * ε ^ 2 ≤ ε ^ 2 / 10 ^ 10 / 12 := by
      nlinarith [sq_nonneg ε]
    linarith
  have hδpos : 0 < δ := lt_of_lt_of_le (by positivity) hx
  have hcross' : 2 * ∑ i ∈ sicK c ε d t, ∑ j ∈ (sicK c ε d t).filter (fun j => i < j),
      (d.lam i ^ 2 / l2sq f) * (d.lam j ^ 2 / l2sq f) *
        (val (d.h i) (d.h j) (d.h i) (d.h j)).re ≤ δ / 4 * ν := hcross
  have hE : (1 - δ / 3) * ν ≤ ∑ i ∈ sicK c ε d t, (d.lam i ^ 2 / l2sq f) ^ 2 *
      (val (d.h i) (d.h i) (d.h i) (d.h i)).re := by
    have := mul_le_mul_of_nonneg_left hδ16 hνpos.le
    nlinarith
  obtain ⟨i, hiK, hai, hVi⟩ := svdInc_case2b_abstract (sicK c ε d t) (fun i => d.lam i ^ 2 / l2sq f)
    (fun i => (val (d.h i) (d.h i) (d.h i) (d.h i)).re) (a0 ^ 2) ν δ hna0 hnsum
    (fun i => by rw [ha0sq]; exact hnanti ⟨0, hr⟩ i (Nat.zero_le _))
    rfl (fun i => val_re_nonneg_pair _ _)
    (fun i => by have := svdInc_val_re_le (d.h i); rwa [sic_l2sq_h d i, one_pow] at this)
    hνpos hδpos hE
  have hlam := svdInc_lam_pos d i
  have hηa : ε ^ 6 / (4 * 10 ^ 11) ≤ d.lam i ^ 2 / l2sq f := by
    have h1 : ε ^ 2 / 10 ^ 10 * (ε ^ 4 / 4) ≤ δ * ν :=
      mul_le_mul hx hν1 (by positivity) hδpos.le
    have h2 : δ * ν / 10 ≤ d.lam i ^ 2 / l2sq f := hai.le
    have h3 : ε ^ 2 / 10 ^ 10 * (ε ^ 4 / 4) = ε ^ 6 / (4 * 10 ^ 10) := by ring
    rw [h3] at h1
    have : ε ^ 6 / (4 * 10 ^ 11) = ε ^ 6 / (4 * 10 ^ 10) / 10 := by ring
    rw [this]; linarith
  have hη : c ^ 2 * ε ^ 9 / 6 ≤ d.lam i / Real.sqrt (l2sq f) :=
    sic_eta_of_a hc0 hc1 hε0 hε1 hL hlam (by rw [hL2]) hηa
  refine sic_out_of_single R S hdep hB d hpos i hη (sic_bd hc0 hc1 hε0 hε1 hB0 hL hlam hη)
    (Or.inr ?_)
  have hg : 1 + ε ^ 2 / 10 ^ 11 ≤ 1 + δ / 2 := by linarith
  exact le_trans (mul_le_mul_of_nonneg_right hg hνpos.le) hVi

private lemma sic_case1_prod {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (f : (ι → α) → ℂ)
    (S : Finset ι) (d : SwapSvdData S f)
    (hnv : ε ^ 2 / 2 ≤ ((val f f f f).re) ^ (1 / 2 : ℝ) / l2sq f)
    (hr : 0 < d.r) (hcase : 1 - ε ^ 2 / 10 ^ 10 ≤ d.lam ⟨0, hr⟩ / Real.sqrt (l2sq f)) :
    0.999 ^ 4 * ((val f f f f).re / l2sq f ^ 2) ≤
      (val (d.g ⟨0, hr⟩) (d.g ⟨0, hr⟩) (d.g ⟨0, hr⟩) (d.g ⟨0, hr⟩)).re *
        (val (d.h ⟨0, hr⟩) (d.h ⟨0, hr⟩) (d.h ⟨0, hr⟩) (d.h ⟨0, hr⟩)).re := by
  obtain ⟨hpos', hε⟩ := sic_hnv hε0 f hnv
  have hpos := hpos'
  obtain ⟨x₀⟩ := svdInc_nonempty_of_l2sq_pos hpos
  have hL : 0 < Real.sqrt (l2sq f) := Real.sqrt_pos.2 hpos
  have hL2 : Real.sqrt (l2sq f) ^ 2 = l2sq f := Real.sq_sqrt hpos.le
  set i0 : Fin d.r := ⟨0, hr⟩ with hi0
  set x := ε ^ 2 / 10 ^ 10 with hxdef
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 10 ^ 10 := by
    rw [hxdef]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hlam := svdInc_lam_pos d i0
  have ha0 : 1 - x ≤ d.lam i0 / Real.sqrt (l2sq f) := hcase
  have hlamL : (1 - x) * Real.sqrt (l2sq f) ≤ d.lam i0 := by rwa [le_div_iff₀ hL] at ha0

  set u : (ι → α) → ℂ := fun y => (d.lam i0 : ℂ) * prodSplit S (d.g i0) (d.h i0) y with hu
  set r : (ι → α) → ℂ := fun y => f y - u y with hr_def
  have hrfun : r = d.truncOn (Finset.univ.erase i0) := by
    funext y
    have h1 := Finset.add_sum_erase Finset.univ
      (fun i => (d.lam i : ℂ) * (svdIncG d i y * svdIncH d i y)) (Finset.mem_univ i0)
    simp only [hr_def, hu]
    rw [svdInc_decomp d y, svdInc_truncOn_apply, ← h1, svdInc_GH]
    ring
  have hl2r : l2sq r = l2sq f - d.lam i0 ^ 2 := by
    rw [hrfun, svdInc_l2sq_truncOn d x₀, Finset.sum_erase_eq_sub (Finset.mem_univ i0),
      svdInc_sum_lam_sq]
  have hsr : swapNorm r ^ 2 ≤ 2 * x * l2sq f := by
    have h1 := svdInc_swapNorm_le_sqrt r
    have h2 : swapNorm r ^ 2 ≤ l2sq r := by
      calc swapNorm r ^ 2 ≤ Real.sqrt (l2sq r) ^ 2 := pow_le_pow_left₀ (swapNorm_nonneg _) h1 2
        _ = l2sq r := Real.sq_sqrt (l2sq_nonneg r)
    rw [hl2r] at h2
    have h3 : d.lam i0 ^ 2 ≥ (1 - x) ^ 2 * l2sq f := by
      have := pow_le_pow_left₀ (by nlinarith) hlamL 2
      rw [mul_pow, hL2] at this
      exact this
    nlinarith [mul_pos hx0 hpos]
  have hsf := swapNorm_nonneg f
  have hsfpos : 0 < swapNorm f := by
    have : 0 < ε * Real.sqrt (l2sq f) := by positivity
    linarith
  have hsr2 : swapNorm r ≤ 3 / 10 ^ 5 * swapNorm f := by
    have h1 : swapNorm r ^ 2 ≤ (3 / 10 ^ 5 * swapNorm f) ^ 2 := by
      have h4 : (ε * Real.sqrt (l2sq f)) ^ 2 ≤ (2 * swapNorm f) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hε 2
      rw [mul_pow, hL2] at h4
      have h5 : 2 * x * l2sq f = 2 * (ε ^ 2 * l2sq f) / 10 ^ 10 := by rw [hxdef]; ring
      rw [h5] at hsr
      nlinarith
    exact (pow_le_pow_iff_left₀ (swapNorm_nonneg _) (by positivity) (by norm_num)).1 h1
  have hfu : f = u + r := by funext y; simp [hr_def]
  have hsu : 0.999 * swapNorm f ≤ swapNorm u := by
    have := swapNorm_add_le u r
    rw [← hfu] at this
    linarith

  have hVg := val_re_nonneg_pair (d.g i0) (d.g i0)
  have hVh := val_re_nonneg_pair (d.h i0) (d.h i0)
  have hp4 : swapNorm (prodSplit S (d.g i0) (d.h i0)) ^ 4 =
      (val (d.g i0) (d.g i0) (d.g i0) (d.g i0)).re * (val (d.h i0) (d.h i0) (d.h i0) (d.h i0)).re := by
    rw [swapNorm_pow_four, val_prodSplit_self]
    have e1 : val (d.g i0) (d.g i0) (d.g i0) (d.g i0) =
        (((val (d.g i0) (d.g i0) (d.g i0) (d.g i0)).re : ℝ) : ℂ) := by
      rw [val_eq_ofReal_pair, Complex.ofReal_re]
    have e2 : val (d.h i0) (d.h i0) (d.h i0) (d.h i0) =
        (((val (d.h i0) (d.h i0) (d.h i0) (d.h i0)).re : ℝ) : ℂ) := by
      rw [val_eq_ofReal_pair, Complex.ofReal_re]
    conv_lhs => rw [e1, e2, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsu4 : swapNorm u ^ 4 = d.lam i0 ^ 4 *
      ((val (d.g i0) (d.g i0) (d.g i0) (d.g i0)).re *
        (val (d.h i0) (d.h i0) (d.h i0) (d.h i0)).re) := by
    have : u = (d.lam i0 : ℂ) • prodSplit S (d.g i0) (d.h i0) := rfl
    rw [this, swapNorm_smul, mul_pow, hp4, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  have hineq : 0.999 ^ 4 * (val f f f f).re ≤ d.lam i0 ^ 4 *
      ((val (d.g i0) (d.g i0) (d.g i0) (d.g i0)).re *
        (val (d.h i0) (d.h i0) (d.h i0) (d.h i0)).re) := by
    rw [← hsu4, ← swapNorm_pow_four f, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hsu 4
  have hlam4 : d.lam i0 ^ 4 ≤ l2sq f ^ 2 := by
    have := svdInc_lam_sq_le d i0
    calc d.lam i0 ^ 4 = (d.lam i0 ^ 2) ^ 2 := by ring
      _ ≤ l2sq f ^ 2 := pow_le_pow_left₀ (sq_nonneg _) this 2
  set ν := (val f f f f).re / l2sq f ^ 2 with hνdef
  set Vg := (val (d.g i0) (d.g i0) (d.g i0) (d.g i0)).re
  set Vh := (val (d.h i0) (d.h i0) (d.h i0) (d.h i0)).re
  show 0.999 ^ 4 * ν ≤ Vg * Vh
  have hprod : 0.999 ^ 4 * ν ≤ Vg * Vh := by
    have hn : 0 < l2sq f ^ 2 := by positivity
    have h1 : 0.999 ^ 4 * (val f f f f).re ≤ l2sq f ^ 2 * (Vg * Vh) :=
      hineq.trans (mul_le_mul_of_nonneg_right hlam4 (mul_nonneg hVg hVh))
    rw [hνdef, mul_div_assoc', div_le_iff₀ hn]
    linarith
  exact hprod

private lemma sic_case1_proof {c ε B : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 10 ^ 13) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (f : (ι → α) → ℂ) (S R : Finset ι) (hSR : S ⊆ R) (hdep : SwapDependsOn R f)
    (hB : ∀ x, ‖f x‖ ≤ B) (d : SwapSvdData S f) (t : ℕ) (ht : (t : ℝ) * (c ^ 4 * ε ^ 16) ≤ 9)
    (hΔ : ((val (fun x => f x - d.trunc t x) (fun x => f x - d.trunc t x)
        (fun x => f x - d.trunc t x) (fun x => f x - d.trunc t x)).re) ^ (1 / 2 : ℝ) ≤
        c ^ 2 * ε ^ 8 * l2sq f)
    (hnv : ε ^ 2 / 2 ≤ ((val f f f f).re) ^ (1 / 2 : ℝ) / l2sq f)
    (hnv' : ((val f f f f).re) ^ (1 / 2 : ℝ) / l2sq f ≤ 99 / 100)
    (hr : 0 < d.r) (hcase : 1 - ε ^ 2 / 10 ^ 10 ≤ d.lam ⟨0, hr⟩ / Real.sqrt (l2sq f)) :
    SwapSvdIncOut c ε B R S f := by
  obtain ⟨hpos, hν1, hν2⟩ := sic_nu hε0 f hnv hnv'
  obtain ⟨x₀⟩ := svdInc_nonempty_of_l2sq_pos hpos
  have hL : 0 < Real.sqrt (l2sq f) := Real.sqrt_pos.2 hpos
  have hL2 : Real.sqrt (l2sq f) ^ 2 = l2sq f := Real.sq_sqrt hpos.le
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x₀)
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
  have hprod := sic_case1_prod hε0 hε1 f S d hnv hr hcase
  set i0 : Fin d.r := ⟨0, hr⟩ with hi0
  have hlam := svdInc_lam_pos d i0
  have hVg := val_re_nonneg_pair (d.g i0) (d.g i0)
  have hVh := val_re_nonneg_pair (d.h i0) (d.h i0)
  set ν := (val f f f f).re / l2sq f ^ 2 with hνdef
  set Vg := (val (d.g i0) (d.g i0) (d.g i0) (d.g i0)).re
  set Vh := (val (d.h i0) (d.h i0) (d.h i0) (d.h i0)).re
  have hνpos : 0 < ν := lt_of_lt_of_le (by positivity) hν1
  have hη : c ^ 2 * ε ^ 9 / 6 ≤ d.lam i0 / Real.sqrt (l2sq f) := by
    have hc1' : c ≤ 1 := by linarith
    have h1 : c ^ 2 ≤ 1 := pow_le_one₀ hc0.le hc1' (n := 2)
    have h2 : ε ^ 9 ≤ 1 := pow_le_one₀ hε0.le hε1 (n := 9)
    have h3 : c ^ 2 * ε ^ 9 ≤ 1 := by nlinarith [pow_pos hc0 2, pow_pos hε0 9]
    have h4 : 1 / 2 ≤ d.lam i0 / Real.sqrt (l2sq f) := by
      have : ε ^ 2 / 10 ^ 10 ≤ 1 / 10 ^ 10 := div_le_div_of_nonneg_right hε2 (by positivity)
      norm_num at this ⊢
      linarith
    linarith
  have hbd := sic_bd hc0 hc1 hε0 hε1 hB0 hL hlam hη
  have hsq : (1.001 * ν) ^ 2 ≤ Vg * Vh := by
    have h1 : ν * ν ≤ (9801 / 10000) * ν := mul_le_mul_of_nonneg_right hν2 hνpos.le
    have : (1.001 * ν) ^ 2 ≤ 0.999 ^ 4 * ν := by
      calc (1.001 * ν) ^ 2 = 1.002001 * (ν * ν) := by ring
        _ ≤ 1.002001 * ((9801 / 10000) * ν) := by gcongr
        _ = (1.002001 * (9801 / 10000)) * ν := by ring
        _ ≤ 0.999 ^ 4 * ν := mul_le_mul_of_nonneg_right (by norm_num) hνpos.le
    linarith
  have hg : 1 + ε ^ 2 / 10 ^ 11 ≤ 1.001 := by
    have : ε ^ 2 / 10 ^ 11 ≤ 1 / 10 ^ 11 := div_le_div_of_nonneg_right hε2 (by positivity)
    norm_num at this ⊢
    linarith
  refine sic_out_of_single R S hdep hB d hpos i0 hη hbd ?_
  rcases le_total Vh Vg with h | h
  · left
    have h2 : (1.001 * ν) ^ 2 ≤ Vg ^ 2 := by
      have := mul_le_mul_of_nonneg_left h hVg
      nlinarith
    have h3 := (pow_le_pow_iff_left₀ (by positivity) hVg (by norm_num)).1 h2
    exact le_trans (mul_le_mul_of_nonneg_right hg hνpos.le) h3
  · right
    have h2 : (1.001 * ν) ^ 2 ≤ Vh ^ 2 := by
      have := mul_le_mul_of_nonneg_left h hVh
      nlinarith
    have h3 := (pow_le_pow_iff_left₀ (by positivity) hVh (by norm_num)).1 h2
    exact le_trans (mul_le_mul_of_nonneg_right hg hνpos.le) h3

private lemma sic_l2sq_comb {κ ι' : Type} [DecidableEq κ] [Fintype ι'] [DecidableEq ι'] (K : Finset κ) (a : κ → ℂ)
    (u : κ → (ι' → α) → ℂ) (horth : ∀ i j, uinner (u i) (u j) = if i = j then 1 else 0) :
    l2sq (fun x => ∑ i ∈ K, a i * u i x) = ∑ i ∈ K, ‖a i‖ ^ 2 := by
  have h := svdInc_ofReal_l2sq (fun x => ∑ i ∈ K, a i * u i x)
  rw [svdInc_uinner_lin K K a a u u] at h
  simp only [horth, mul_ite, mul_one, mul_zero] at h
  have h2 : ((∑ i ∈ K, ‖a i‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ K, ∑ j ∈ K,
      if i = j then a i * star (a j) else 0 := by
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    · intro j _ hj; rw [if_neg (Ne.symm hj)]
    · intro h; exact absurd hi h
  exact Complex.ofReal_injective (h.trans h2.symm)

private lemma sic_uinner_sum_left {κ ι' : Type} [Fintype ι'] [DecidableEq ι'] (K : Finset κ)
    (a : κ → ℂ) (u : κ → (ι' → α) → ℂ) (P : (ι' → α) → ℂ) :
    uinner (fun x => ∑ i ∈ K, a i * u i x) P = ∑ i ∈ K, a i * uinner (u i) P := by
  unfold uinner
  simp only [Finset.sum_mul, Finset.expect_sum_comm, Finset.mul_expect, mul_assoc]

private lemma sic_l2sq_smul {ι' : Type} [Fintype ι'] [DecidableEq ι'] (r : ℝ) (u : (ι' → α) → ℂ) :
    l2sq (fun x => (r : ℂ) * u x) = r ^ 2 * l2sq u := by
  unfold l2sq
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]

private lemma sic_l2sq_prodSplit_one {S : Finset ι} (x₀ : ι → α) (w : (↥Sᶜ → α) → ℂ) :
    l2sq (prodSplit S (fun _ => 1) w) = l2sq w := by
  have h := svdInc_ofReal_l2sq (prodSplit S (fun _ => 1) w)
  rw [svdInc_uinner_prodSplit, svdInc_uinner_one' x₀, one_mul, ← svdInc_ofReal_l2sq] at h
  exact_mod_cast h

private lemma sic_val_prodSplit_one {S : Finset ι} (x₀ : ι → α) (w : (↥Sᶜ → α) → ℂ) :
    val (prodSplit S (fun _ => 1) w) (prodSplit S (fun _ => 1) w) (prodSplit S (fun _ => 1) w)
        (prodSplit S (fun _ => 1) w) = val w w w w := by
  haveI : Nonempty (↥S → α) := ⟨fun k => x₀ k⟩
  rw [val_prodSplit_self, sic_val_one, one_mul]


private def sicHb {S : Finset ι} {f : (ι → α) → ℂ} (d : SwapSvdData S f) (K : Finset (Fin d.r))
    (β : Fin d.r → ℂ) : (↥Sᶜ → α) → ℂ :=
  fun y => ∑ i ∈ K, (β i * (d.lam i : ℂ)) * d.h i y


private def sicHt {S : Finset ι} {f : (ι → α) → ℂ} (d : SwapSvdData S f) (K : Finset (Fin d.r))
    (β : Fin d.r → ℂ) (Λ : ℝ) : (ι → α) → ℂ :=
  prodSplit S (fun _ => 1) (fun y => ((1 / Λ : ℝ) : ℂ) * sicHb d K β y)


private def sicGc {S : Finset ι} {f : (ι → α) → ℂ} (d : SwapSvdData S f) (K : Finset (Fin d.r))
    (β : Fin d.r → ℂ) : (ι → α) → ℂ :=
  fun x => ∑ i ∈ K, (((1 / Real.sqrt (K.card : ℝ) : ℝ) : ℂ) * star (β i)) * svdIncG d i x

private lemma sicGc_l2sq {S : Finset ι} {f : (ι → α) → ℂ} (d : SwapSvdData S f) (x₀ : ι → α)
    (K : Finset (Fin d.r)) (β : Fin d.r → ℂ) (hβ : ∀ i, ‖β i‖ = 1) (hK : 0 < K.card) :
    l2sq (sicGc d K β) = 1 := by
  unfold sicGc
  rw [sic_l2sq_comb K _ (svdIncG d) (svdInc_orth_G d x₀)]
  have hc : (0 : ℝ) < K.card := by exact_mod_cast hK
  have : ∀ i ∈ K, ‖((1 / Real.sqrt (K.card : ℝ) : ℝ) : ℂ) * star (β i)‖ ^ 2 = 1 / (K.card : ℝ) := by
    intro i _
    rw [norm_mul, norm_star, hβ, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt hc.le]
    simp
  rw [Finset.sum_congr rfl this]
  simp
  field_simp

private lemma sicGc_dep {S : Finset ι} {f : (ι → α) → ℂ} (d : SwapSvdData S f)
    (K : Finset (Fin d.r)) (β : Fin d.r → ℂ) : SwapDependsOn S (sicGc d K β) := by
  intro x y h
  unfold sicGc
  exact Finset.sum_congr rfl fun i _ => by rw [svdInc_G_dep d i x y h]

private lemma sicGc_bound {S : Finset ι} {f : (ι → α) → ℂ} {B m : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (d : SwapSvdData S f) (K : Finset (Fin d.r)) (β : Fin d.r → ℂ) (hβ : ∀ i, ‖β i‖ = 1)
    (hB0 : 0 ≤ B) (hm : 0 < m) (hlow : ∀ i ∈ K, m ≤ d.lam i) (x : ι → α) :
    ‖sicGc d K β x‖ ≤ Real.sqrt (K.card : ℝ) * (B / m) := by
  unfold sicGc
  rcases Nat.eq_zero_or_pos K.card with h0 | hK
  · have : K = ∅ := Finset.card_eq_zero.1 h0
    subst this; simp
  have hc : (0 : ℝ) < K.card := by exact_mod_cast hK
  have hs : 0 < Real.sqrt (K.card : ℝ) := Real.sqrt_pos.2 hc
  calc ‖∑ i ∈ K, ((1 / Real.sqrt (K.card : ℝ) : ℝ) : ℂ) * star (β i) * svdIncG d i x‖
      ≤ ∑ i ∈ K, ‖((1 / Real.sqrt (K.card : ℝ) : ℝ) : ℂ) * star (β i) * svdIncG d i x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i ∈ K, (1 / Real.sqrt (K.card : ℝ)) * (B / m) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_mul, norm_mul, norm_star, hβ, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine ((svdInc_bounds hB d i).1 x).trans ?_
        exact div_le_div_of_nonneg_left hB0 hm (hlow i hi)
    _ = Real.sqrt (K.card : ℝ) * (B / m) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have h := Real.mul_self_sqrt hc.le
        calc (K.card : ℝ) * (1 / Real.sqrt (K.card : ℝ) * (B / m)) =
            (Real.sqrt (K.card : ℝ) * Real.sqrt (K.card : ℝ)) *
              (1 / Real.sqrt (K.card : ℝ) * (B / m)) := by rw [h]
          _ = Real.sqrt (K.card : ℝ) * (B / m) := by field_simp

private lemma sicHb_l2sq {S : Finset ι} {f : (ι → α) → ℂ} (d : SwapSvdData S f)
    (K : Finset (Fin d.r)) (β : Fin d.r → ℂ) (hβ : ∀ i, ‖β i‖ = 1) :
    l2sq (sicHb d K β) = ∑ i ∈ K, d.lam i ^ 2 := by
  unfold sicHb
  rw [sic_l2sq_comb K _ d.h d.isJSVD.orth_h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_mul, hβ, one_mul, Complex.norm_real, Real.norm_of_nonneg (svdInc_lam_pos d i).le]

private lemma sicHt_apply {S : Finset ι} {f : (ι → α) → ℂ} (d : SwapSvdData S f)
    (K : Finset (Fin d.r)) (β : Fin d.r → ℂ) (Λ : ℝ) (x : ι → α) :
    sicHt d K β Λ x = ∑ i ∈ K, (((1 / Λ : ℝ) : ℂ) * (β i * (d.lam i : ℂ))) * svdIncH d i x := by
  simp only [sicHt, sicHb, prodSplit, one_mul, Finset.mul_sum, svdIncH_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma sicHt_l2sq {S : Finset ι} {f : (ι → α) → ℂ} (d : SwapSvdData S f) (x₀ : ι → α)
    (K : Finset (Fin d.r)) (β : Fin d.r → ℂ) (hβ : ∀ i, ‖β i‖ = 1)
    (hΛ : 0 < ∑ i ∈ K, d.lam i ^ 2) :
    l2sq (sicHt d K β (Real.sqrt (∑ i ∈ K, d.lam i ^ 2))) = 1 := by
  unfold sicHt
  rw [sic_l2sq_prodSplit_one x₀, sic_l2sq_smul, sicHb_l2sq d K β hβ, one_div, inv_pow,
    Real.sq_sqrt hΛ.le]
  exact inv_mul_cancel₀ hΛ.ne'

private lemma sicHt_bound {S : Finset ι} {f : (ι → α) → ℂ} {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (d : SwapSvdData S f) (K : Finset (Fin d.r)) (β : Fin d.r → ℂ) (hβ : ∀ i, ‖β i‖ = 1)
    (Λ : ℝ) (hΛ : 0 < Λ) (x : ι → α) : ‖sicHt d K β Λ x‖ ≤ K.card * B / Λ := by
  rw [sicHt_apply]
  have h1 : ∀ i ∈ K, ‖(((1 / Λ : ℝ) : ℂ) * (β i * (d.lam i : ℂ))) * svdIncH d i x‖ ≤ B / Λ := by
    intro i hi
    have hl := svdInc_lam_pos d i
    rw [norm_mul, norm_mul, norm_mul, hβ, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hl.le, Real.norm_eq_abs, abs_of_pos (by positivity), one_mul]
    have := (svdInc_bounds hB d i).2 x
    calc 1 / Λ * d.lam i * ‖svdIncH d i x‖ ≤ 1 / Λ * d.lam i * (B / d.lam i) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = B / Λ := by field_simp
  calc _ ≤ ∑ i ∈ K, ‖(((1 / Λ : ℝ) : ℂ) * (β i * (d.lam i : ℂ))) * svdIncH d i x‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ K, B / Λ := Finset.sum_le_sum h1
    _ = K.card * B / Λ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma sicHt_dep {S R : Finset ι} {f : (ι → α) → ℂ} (hdep : SwapDependsOn R f)
    (d : SwapSvdData S f) (K : Finset (Fin d.r)) (β : Fin d.r → ℂ) (Λ : ℝ) :
    SwapDependsOn (R \ S) (sicHt d K β Λ) := by
  intro x y h
  rw [sicHt_apply, sicHt_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [svdInc_H_dep hdep d i x y h]

private lemma sicHt_val {S : Finset ι} {f : (ι → α) → ℂ} (d : SwapSvdData S f) (x₀ : ι → α)
    (K : Finset (Fin d.r)) (β : Fin d.r → ℂ) (Λ : ℝ) (hΛ : 0 < Λ) :
    (val (sicHt d K β Λ) (sicHt d K β Λ) (sicHt d K β Λ) (sicHt d K β Λ)).re =
      (val (sicHb d K β) (sicHb d K β) (sicHb d K β) (sicHb d K β)).re / Λ ^ 4 := by
  unfold sicHt
  rw [sic_val_prodSplit_one x₀]
  have e : (fun y => ((1 / Λ : ℝ) : ℂ) * sicHb d K β y) = ((1 / Λ : ℝ) : ℂ) • sicHb d K β := rfl
  rw [e, val_smul_four, Complex.re_ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  field_simp


private lemma sic_id_2a {S : Finset ι} {f : (ι → α) → ℂ} (d : SwapSvdData S f) (x₀ : ι → α)
    (K : Finset (Fin d.r)) (β : Fin d.r → ℂ) (Λ L t' : ℝ) (hΛ : 0 < Λ) (hL : 0 < L)
    (ht' : 0 < t') (I : Finset ι) (hI : I ⊆ Sᶜ) (z : ι → α) (P : (ι → α) → ℂ)
    (hP : ∀ x y : ι → α, (∀ k ∈ Sᶜ, x k = y k) → P x = P y) (hcard : t' = (K.card : ℝ)) :
    uinner (fun x => f (swapFixAt I z x)) (fun x => sicGc d K β x * P x) =
      ((Λ / (Real.sqrt t' * L) : ℝ) : ℂ) * (L : ℂ) *
        uinner (fun x => sicHt d K β Λ (swapFixAt I z x)) P := by
  have h1 := sic_id2 d x₀ K (fun i => ((1 / Real.sqrt (K.card : ℝ) : ℝ) : ℂ) * star (β i)) I hI z P hP
  have h2 : (fun x => sicGc d K β x * P x) =
      fun x => (∑ i ∈ K, (((1 / Real.sqrt (K.card : ℝ) : ℝ) : ℂ) * star (β i)) *
        svdIncG d i x) * P x := rfl
  rw [h2, h1]
  have h3 : (fun x => sicHt d K β Λ (swapFixAt I z x)) = fun x => ∑ i ∈ K,
      (((1 / Λ : ℝ) : ℂ) * (β i * (d.lam i : ℂ))) * svdIncH d i (swapFixAt I z x) := by
    funext x; exact sicHt_apply d K β Λ _
  rw [h3, sic_uinner_sum_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : Real.sqrt t' ≠ 0 := (Real.sqrt_pos.2 ht').ne'
  rw [← hcard]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, star_star, Complex.conj_conj]
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hΛ' : (Λ : ℂ) ≠ 0 := by exact_mod_cast hΛ.ne'
  have hs' : (Real.sqrt t' : ℂ) ≠ 0 := by exact_mod_cast hs
  push_cast
  field_simp

private lemma sic_2a_num {c ε B L Λ2 t' : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 10 ^ 13) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hB0 : 0 ≤ B) (hL : 0 < L) (ht' : 0 < t') (hcard : t' * (c ^ 4 * ε ^ 16) ≤ 9)
    (hΛ2 : ε ^ 2 / 3 * L ^ 2 ≤ Λ2) :
    Real.sqrt t' * (B / (c ^ 5 * ε ^ 20 / 9 * L)) ≤ 27 * B / (c ^ 7 * ε ^ 28 * L) ∧
      t' * B / Real.sqrt Λ2 ≤ 27 * B / (c ^ 7 * ε ^ 28 * L) ∧
      c ^ 2 * ε ^ 9 / 6 ≤ Real.sqrt Λ2 / (Real.sqrt t' * L) := by
  have hc1' : c ≤ 1 := by linarith
  have hcε : 0 < c ^ 2 * ε ^ 8 := by positivity
  have hs : 0 < Real.sqrt t' := Real.sqrt_pos.2 ht'
  have hst : Real.sqrt t' * (c ^ 2 * ε ^ 8) ≤ 3 := by
    have h2 : (Real.sqrt t' * (c ^ 2 * ε ^ 8)) ^ 2 ≤ 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ht'.le]
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).1 h2
  have hΛpos : 0 < Λ2 := lt_of_lt_of_le (by positivity) hΛ2
  have hΛs : 0 < Real.sqrt Λ2 := Real.sqrt_pos.2 hΛpos
  have hΛge : ε * L / 2 ≤ Real.sqrt Λ2 := by
    have h2 : (ε * L / 2) ^ 2 ≤ Λ2 := by nlinarith [sq_nonneg (ε * L), sq_nonneg L, sq_nonneg ε]
    exact Real.le_sqrt_of_sq_le h2
  refine ⟨?_, ?_, ?_⟩
  · have e : 27 * B / (c ^ 7 * ε ^ 28 * L) =
        (3 / (c ^ 2 * ε ^ 8)) * (B / (c ^ 5 * ε ^ 20 / 9 * L)) := by
      field_simp; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [le_div_iff₀ hcε]; exact hst
  · have h1 : t' ≤ 9 / (c ^ 4 * ε ^ 16) := by rw [le_div_iff₀ (by positivity)]; exact hcard
    have h2 : 1 / Real.sqrt Λ2 ≤ 2 / (ε * L) := by
      rw [div_le_div_iff₀ hΛs (by positivity)]; nlinarith
    calc t' * B / Real.sqrt Λ2 = (t' * B) * (1 / Real.sqrt Λ2) := by ring
      _ ≤ (9 / (c ^ 4 * ε ^ 16) * B) * (2 / (ε * L)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 hB0) h2 (by positivity) (by positivity)
      _ = 18 * B / (c ^ 4 * ε ^ 17 * L) := by field_simp; ring
      _ ≤ 27 * B / (c ^ 7 * ε ^ 28 * L) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h3 : c ^ 3 * ε ^ 11 ≤ 1 := by
            have a := pow_le_one₀ hc0.le hc1' (n := 3)
            have b := pow_le_one₀ hε0.le hε1 (n := 11)
            nlinarith [pow_pos hc0 3, pow_pos hε0 11]
          have h4 : 18 * B * (c ^ 7 * ε ^ 28 * L) = (18 * B * (c ^ 4 * ε ^ 17 * L)) * (c ^ 3 * ε ^ 11) := by
            ring
          rw [h4]
          have h5 : 0 ≤ 18 * B * (c ^ 4 * ε ^ 17 * L) := by positivity
          nlinarith
  · have e : (Real.sqrt Λ2 / (Real.sqrt t' * L)) ^ 2 = Λ2 / (t' * L ^ 2) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hΛpos.le, Real.sq_sqrt ht'.le]
    have hsq : (c ^ 2 * ε ^ 9 / 6) ^ 2 ≤ (Real.sqrt Λ2 / (Real.sqrt t' * L)) ^ 2 := by
      rw [e, le_div_iff₀ (by positivity)]
      have h1 : (c ^ 2 * ε ^ 9 / 6) ^ 2 * (t' * L ^ 2) =
          (t' * (c ^ 4 * ε ^ 16)) * (ε ^ 2 * L ^ 2) / 36 := by ring
      have h2 := mul_le_mul_of_nonneg_right hcard (show 0 ≤ ε ^ 2 * L ^ 2 by positivity)
      have h3 : 0 ≤ ε ^ 2 * L ^ 2 := by positivity
      rw [h1]
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 hsq

private lemma sic_out_2a {c ε B : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 10 ^ 13) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) {f : (ι → α) → ℂ} (R S : Finset ι) (hdep : SwapDependsOn R f)
    (hB : ∀ x, ‖f x‖ ≤ B) (d : SwapSvdData S f) (hpos : 0 < l2sq f)
    (K : Finset (Fin d.r)) (β : Fin d.r → ℂ) (hβ : ∀ i, ‖β i‖ = 1)
    (hΛ : ε ^ 2 / 3 * l2sq f ≤ ∑ i ∈ K, d.lam i ^ 2)
    (hcard : (K.card : ℝ) * (c ^ 4 * ε ^ 16) ≤ 9)
    (hlow : ∀ i ∈ K, c ^ 5 * ε ^ 20 / 9 * Real.sqrt (l2sq f) ≤ d.lam i)
    (hgain : (1 + ε ^ 2 / 10 ^ 11) * ((val f f f f).re / l2sq f ^ 2) * l2sq f ^ 2 ≤
      (val (sicHb d K β) (sicHb d K β) (sicHb d K β) (sicHb d K β)).re) :
    SwapSvdIncOut c ε B R S f := by
  obtain ⟨x₀⟩ := svdInc_nonempty_of_l2sq_pos hpos
  have hL : 0 < Real.sqrt (l2sq f) := Real.sqrt_pos.2 hpos
  have hL2 : Real.sqrt (l2sq f) ^ 2 = l2sq f := Real.sq_sqrt hpos.le
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x₀)
  have hΛ2pos : 0 < ∑ i ∈ K, d.lam i ^ 2 := lt_of_lt_of_le (by positivity) hΛ
  have hK : 0 < K.card := by
    rcases Nat.eq_zero_or_pos K.card with h0 | h0
    · have : K = ∅ := Finset.card_eq_zero.1 h0
      rw [this] at hΛ2pos; simp at hΛ2pos
    · exact h0
  have hct : (0 : ℝ) < K.card := by exact_mod_cast hK
  have hΛs : 0 < Real.sqrt (∑ i ∈ K, d.lam i ^ 2) := Real.sqrt_pos.2 hΛ2pos
  have hm : 0 < c ^ 5 * ε ^ 20 / 9 * Real.sqrt (l2sq f) := by positivity
  obtain ⟨n1, n2, n3⟩ := sic_2a_num hc0 hc1 hε0 hε1 hB0 hL hct hcard (Λ2 := ∑ i ∈ K, d.lam i ^ 2)
    (by rw [hL2]; exact hΛ)
  have hΛle : ∑ i ∈ K, d.lam i ^ 2 ≤ l2sq f := by
    rw [← svdInc_sum_lam_sq d]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
  refine ⟨sicGc d K β, sicHt d K β (Real.sqrt (∑ i ∈ K, d.lam i ^ 2)),
    ((Real.sqrt (∑ i ∈ K, d.lam i ^ 2) / (Real.sqrt (K.card : ℝ) * Real.sqrt (l2sq f)) : ℝ) : ℂ),
    sicGc_l2sq d x₀ K β hβ hK, sicHt_l2sq d x₀ K β hβ hΛ2pos,
    fun x => (sicGc_bound hB d K β hβ hB0 hm hlow x).trans n1,
    fun x => (sicHt_bound hB d K β hβ _ hΛs x).trans n2, ?_, Or.inr ⟨sicGc_dep d K β,
      sicHt_dep hdep d K β _, ?_, ?_⟩⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact n3
  · have h4 : Real.sqrt (∑ i ∈ K, d.lam i ^ 2) ^ 4 = (∑ i ∈ K, d.lam i ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hΛ2pos.le]
    rw [sicHt_val d x₀ K β _ hΛs, h4]
    have hv := val_re_nonneg_pair (sicHb d K β) (sicHb d K β)
    have hn : 0 < l2sq f ^ 2 := by positivity
    calc (1 + ε ^ 2 / 10 ^ 11) * ((val f f f f).re / l2sq f ^ 2) =
        (1 + ε ^ 2 / 10 ^ 11) * ((val f f f f).re / l2sq f ^ 2) * l2sq f ^ 2 / l2sq f ^ 2 := by
          field_simp
      _ ≤ (val (sicHb d K β) (sicHb d K β) (sicHb d K β) (sicHb d K β)).re / l2sq f ^ 2 :=
          div_le_div_of_nonneg_right hgain hn.le
      _ ≤ _ := div_le_div_of_nonneg_left hv (by positivity)
          (pow_le_pow_left₀ hΛ2pos.le hΛle 2)
  · intro I hI z P hP
    have hIc : I ⊆ Sᶜ := fun k hk => Finset.mem_compl.2 (Finset.mem_sdiff.1 (hI hk)).2
    exact sic_id_2a d x₀ K β _ _ _ hΛs hL hct I hIc z P
      (fun x y h => hP x y (fun k hk => h k (Finset.mem_compl.2 (Finset.mem_sdiff.1
        (Finset.mem_sdiff.1 hk).1).2))) rfl

private lemma sic_KLam {c ε : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 10 ^ 13) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (f : (ι → α) → ℂ) (S : Finset ι) (d : SwapSvdData S f) (t : ℕ)
    (ht : (t : ℝ) * (c ^ 4 * ε ^ 16) ≤ 9)
    (hΔ : ((val (fun x => f x - d.trunc t x) (fun x => f x - d.trunc t x)
        (fun x => f x - d.trunc t x) (fun x => f x - d.trunc t x)).re) ^ (1 / 2 : ℝ) ≤
        c ^ 2 * ε ^ 8 * l2sq f)
    (hnv : ε ^ 2 / 2 ≤ ((val f f f f).re) ^ (1 / 2 : ℝ) / l2sq f) :
    ε ^ 2 / 3 * l2sq f ≤ ∑ i ∈ sicK c ε d t, d.lam i ^ 2 := by
  obtain ⟨hpos, -⟩ := sic_hnv hε0 f hnv
  obtain ⟨x₀⟩ := svdInc_nonempty_of_l2sq_pos hpos
  obtain ⟨-, h2, -⟩ := sic_lowerF_core hc0 hc1 hε0 hε1 f S d t ht hΔ hnv
  have h1 : ε ^ 2 / 2 * l2sq f ≤ swapNorm f ^ 2 := by
    rw [sic_swapNorm_sq]
    rwa [le_div_iff₀ hpos] at hnv
  have hsF := svdInc_swapNorm_le_sqrt (d.truncOn (sicK c ε d t))
  have hl2 := svdInc_l2sq_truncOn d x₀ (sicK c ε d t)
  have hs := swapNorm_nonneg f
  have hx : 4 * c * ε ^ 2 ≤ 1 / 1000 := by
    have : c * ε ^ 2 ≤ 1 / 10 ^ 13 * 1 :=
      mul_le_mul hc1 (pow_le_one₀ hε0.le hε1) (by positivity) (by norm_num)
    norm_num at this ⊢; linarith
  have h3 : (999 / 1000) * swapNorm f ≤ swapNorm (d.truncOn (sicK c ε d t)) := by
    refine le_trans ?_ h2
    nlinarith
  have h4 : ((999 / 1000) * swapNorm f) ^ 2 ≤ swapNorm (d.truncOn (sicK c ε d t)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) hs) h3 2
  have h5 : swapNorm (d.truncOn (sicK c ε d t)) ^ 2 ≤ l2sq (d.truncOn (sicK c ε d t)) := by
    calc _ ≤ Real.sqrt (l2sq (d.truncOn (sicK c ε d t))) ^ 2 :=
          pow_le_pow_left₀ (swapNorm_nonneg _) hsF 2
      _ = _ := Real.sq_sqrt (l2sq_nonneg _)
  rw [hl2] at h5
  nlinarith [sq_nonneg (swapNorm f), mul_pos (sq_pos_of_pos hε0) hpos]

private lemma sic_EQ_eq {S : Finset ι} {f : (ι → α) → ℂ} (d : SwapSvdData S f)
    (K : Finset (Fin d.r)) (hpos : 0 < l2sq f) :
    ∑ i ∈ K, (d.lam i ^ 2 / l2sq f) ^ 2 * (val (d.h i) (d.h i) (d.h i) (d.h i)).re =
        (∑ i ∈ K, d.lam i ^ 4 * (val (d.h i) (d.h i) (d.h i) (d.h i)).re) / l2sq f ^ 2 ∧
      2 * ∑ i ∈ K, ∑ j ∈ K.filter (fun j => i < j),
          (d.lam i ^ 2 / l2sq f) * (d.lam j ^ 2 / l2sq f) *
            (val (d.h i) (d.h j) (d.h i) (d.h j)).re =
        2 * (∑ i ∈ K, ∑ j ∈ K.filter (fun j => i < j),
          d.lam i ^ 2 * d.lam j ^ 2 * (val (d.h i) (d.h j) (d.h i) (d.h j)).re) / l2sq f ^ 2 := by
  constructor
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  · rw [mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp

private lemma sic_2a_gain {c ε ν δ n2 E Q U1 U2 V : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 10 ^ 13)
    (hν : 0 < ν) (hn2 : 0 < n2) (hx : ε ^ 2 / 10 ^ 10 ≤ δ)
    (hv1 : ν * (1 - 16 * c * ε ^ 2) ≤ E + Q) (hq : δ / 4 * ν ≤ Q) (hU1 : U1 = n2 ^ 2 * E)
    (hU2 : 4 * U2 = n2 ^ 2 * (2 * Q)) (hV : U1 + 4 * U2 ≤ V) :
    (1 + ε ^ 2 / 10 ^ 11) * ν * n2 ^ 2 ≤ V := by
  have hcε : c * ε ^ 2 ≤ 1 / 10 ^ 13 * ε ^ 2 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg ε)
  have hg : 1 + ε ^ 2 / 10 ^ 11 ≤ 1 - 16 * c * ε ^ 2 + δ / 4 := by
    have : 0 ≤ ε ^ 2 := sq_nonneg ε
    norm_num at hcε hx ⊢
    nlinarith
  have h1 : ν * (1 - 16 * c * ε ^ 2 + δ / 4) ≤ E + 2 * Q := by nlinarith
  have h2 : U1 + 4 * U2 = n2 ^ 2 * (E + 2 * Q) := by rw [hU1, hU2]; ring
  have h3 : (1 + ε ^ 2 / 10 ^ 11) * ν ≤ E + 2 * Q :=
    le_trans (by nlinarith [mul_le_mul_of_nonneg_left hg hν.le]) h1
  calc (1 + ε ^ 2 / 10 ^ 11) * ν * n2 ^ 2 = n2 ^ 2 * ((1 + ε ^ 2 / 10 ^ 11) * ν) := by ring
    _ ≤ n2 ^ 2 * (E + 2 * Q) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = U1 + 4 * U2 := h2.symm
    _ ≤ V := hV

private lemma sic_case2a_proof {c ε B : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 10 ^ 13) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (f : (ι → α) → ℂ) (S R : Finset ι) (hSR : S ⊆ R) (hdep : SwapDependsOn R f)
    (hB : ∀ x, ‖f x‖ ≤ B) (d : SwapSvdData S f) (t : ℕ) (ht : (t : ℝ) * (c ^ 4 * ε ^ 16) ≤ 9)
    (hΔ : ((val (fun x => f x - d.trunc t x) (fun x => f x - d.trunc t x)
        (fun x => f x - d.trunc t x) (fun x => f x - d.trunc t x)).re) ^ (1 / 2 : ℝ) ≤
        c ^ 2 * ε ^ 8 * l2sq f)
    (hnv : ε ^ 2 / 2 ≤ ((val f f f f).re) ^ (1 / 2 : ℝ) / l2sq f)
    (hnv' : ((val f f f f).re) ^ (1 / 2 : ℝ) / l2sq f ≤ 99 / 100)
    (hr : 0 < d.r) (hcase : d.lam ⟨0, hr⟩ / Real.sqrt (l2sq f) ≤ 1 - ε ^ 2 / 10 ^ 10)
    (hcross : (1 - (d.lam ⟨0, hr⟩ / Real.sqrt (l2sq f)) ^ 2) / 4 *
        ((val f f f f).re / l2sq f ^ 2) ≤
      2 * ∑ i ∈ Finset.univ.filter (fun i : Fin d.r =>
            i.val < t ∧ c * ε ^ 4 * Real.sqrt (l2sq f) / t ≤ d.lam i),
        ∑ j ∈ (Finset.univ.filter (fun i : Fin d.r =>
            i.val < t ∧ c * ε ^ 4 * Real.sqrt (l2sq f) / t ≤ d.lam i)).filter (fun j => i < j),
          (d.lam i ^ 2 / l2sq f) * (d.lam j ^ 2 / l2sq f) *
            (val (d.h i) (d.h j) (d.h i) (d.h j)).re) :
    SwapSvdIncOut c ε B R S f := by
  obtain ⟨hpos, hν1, hν2⟩ := sic_nu hε0 f hnv hnv'
  obtain ⟨x₀⟩ := svdInc_nonempty_of_l2sq_pos hpos
  have hL : 0 < Real.sqrt (l2sq f) := Real.sqrt_pos.2 hpos
  have hL2 : Real.sqrt (l2sq f) ^ 2 = l2sq f := Real.sq_sqrt hpos.le
  have hv1 := sic_valf_norm hc0 hc1 hε0 hε1 f S R hSR hdep hB d t ht hΔ hnv
  obtain ⟨-, -, hlow⟩ := sic_lowerF_core hc0 hc1 hε0 hε1 f S d t ht hΔ hnv
  have hKL := sic_KLam hc0 hc1 hε0 hε1 f S d t ht hΔ hnv
  set ν := (val f f f f).re / l2sq f ^ 2 with hνdef
  have hνpos : 0 < ν := lt_of_lt_of_le (by positivity) hν1
  set a0 := d.lam ⟨0, hr⟩ / Real.sqrt (l2sq f) with ha0def
  have ha0 : 0 ≤ a0 := div_nonneg (svdInc_lam_pos d _).le hL.le
  set δ := 1 - a0 ^ 2 with hδdef
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
  have hx : ε ^ 2 / 10 ^ 10 ≤ δ := by
    have h1 : a0 ≤ 1 - ε ^ 2 / 10 ^ 10 := hcase
    have h2 : 0 ≤ ε ^ 2 / 10 ^ 10 := by positivity
    have h3 : ε ^ 2 / 10 ^ 10 ≤ 1 := by linarith
    nlinarith
  have hc16 : 16 * c * ε ^ 2 ≤ 16 * (1 / 10 ^ 13) * ε ^ 2 := by
    have := mul_le_mul_of_nonneg_right hc1 (show 0 ≤ 16 * ε ^ 2 by positivity)
    linarith
  have hcard : (((sicK c ε d t).card : ℕ) : ℝ) * (c ^ 4 * ε ^ 16) ≤ 9 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) ht
    exact_mod_cast (Finset.card_le_card (fun i hi => by
      have := (Finset.mem_filter.1 hi).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this.1⟩)).trans (sic_card_lt d.r t)
  obtain ⟨β, hβ, hph⟩ := svdInc_exists_phases (sicK c ε d t) d.lam d.h
  obtain ⟨e1, e2⟩ := sic_EQ_eq d (sicK c ε d t) hpos
  have hn : 0 < l2sq f ^ 2 := by positivity
  refine sic_out_2a hc0 hc1 hε0 hε1 R S hdep hB d hpos (sicK c ε d t) β hβ hKL hcard hlow ?_
  exact sic_2a_gain (c := c) (ε := ε) (ν := ν) (δ := δ) (n2 := l2sq f) hc0 hc1 hνpos hpos hx
    (E := ∑ i ∈ sicK c ε d t, (d.lam i ^ 2 / l2sq f) ^ 2 * (val (d.h i) (d.h i) (d.h i) (d.h i)).re)
    (Q := 2 * ∑ i ∈ sicK c ε d t, ∑ j ∈ (sicK c ε d t).filter (fun j => i < j),
          (d.lam i ^ 2 / l2sq f) * (d.lam j ^ 2 / l2sq f) *
            (val (d.h i) (d.h j) (d.h i) (d.h j)).re)
    (U1 := ∑ i ∈ sicK c ε d t, d.lam i ^ 4 * (val (d.h i) (d.h i) (d.h i) (d.h i)).re)
    (U2 := ∑ i ∈ sicK c ε d t, ∑ j ∈ (sicK c ε d t).filter (fun j => i < j),
      d.lam i ^ 2 * d.lam j ^ 2 * (val (d.h i) (d.h j) (d.h i) (d.h j)).re)
    hv1 hcross (by rw [e1]; field_simp)
    (by rw [e2]; field_simp; ring) hph


theorem swap_svdinc_case1 {c ε B : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 10 ^ 13) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (f : (ι → α) → ℂ) (S R : Finset ι) (hSR : S ⊆ R) (hdep : SwapDependsOn R f)
    (hB : ∀ x, ‖f x‖ ≤ B) (d : SwapSvdData S f) (t : ℕ) (ht : (t : ℝ) * (c ^ 4 * ε ^ 16) ≤ 9)
    (hΔ : ((val (fun x => f x - d.trunc t x) (fun x => f x - d.trunc t x)
        (fun x => f x - d.trunc t x) (fun x => f x - d.trunc t x)).re) ^ (1 / 2 : ℝ) ≤
        c ^ 2 * ε ^ 8 * l2sq f)
    (hnv : ε ^ 2 / 2 ≤ ((val f f f f).re) ^ (1 / 2 : ℝ) / l2sq f)
    (hnv' : ((val f f f f).re) ^ (1 / 2 : ℝ) / l2sq f ≤ 99 / 100)
    (hr : 0 < d.r) (hcase : 1 - ε ^ 2 / 10 ^ 10 ≤ d.lam ⟨0, hr⟩ / Real.sqrt (l2sq f)) :
    SwapSvdIncOut c ε B R S f := by
  exact sic_case1_proof hc0 hc1 hε0 hε1 f S R hSR hdep hB d t ht hΔ hnv hnv' hr hcase


theorem swap_svdinc_case2a {c ε B : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 10 ^ 13) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (f : (ι → α) → ℂ) (S R : Finset ι) (hSR : S ⊆ R) (hdep : SwapDependsOn R f)
    (hB : ∀ x, ‖f x‖ ≤ B) (d : SwapSvdData S f) (t : ℕ) (ht : (t : ℝ) * (c ^ 4 * ε ^ 16) ≤ 9)
    (hΔ : ((val (fun x => f x - d.trunc t x) (fun x => f x - d.trunc t x)
        (fun x => f x - d.trunc t x) (fun x => f x - d.trunc t x)).re) ^ (1 / 2 : ℝ) ≤
        c ^ 2 * ε ^ 8 * l2sq f)
    (hnv : ε ^ 2 / 2 ≤ ((val f f f f).re) ^ (1 / 2 : ℝ) / l2sq f)
    (hnv' : ((val f f f f).re) ^ (1 / 2 : ℝ) / l2sq f ≤ 99 / 100)
    (hr : 0 < d.r) (hcase : d.lam ⟨0, hr⟩ / Real.sqrt (l2sq f) ≤ 1 - ε ^ 2 / 10 ^ 10)
    (hcross : (1 - (d.lam ⟨0, hr⟩ / Real.sqrt (l2sq f)) ^ 2) / 4 *
        ((val f f f f).re / l2sq f ^ 2) ≤
      2 * ∑ i ∈ Finset.univ.filter (fun i : Fin d.r =>
            i.val < t ∧ c * ε ^ 4 * Real.sqrt (l2sq f) / t ≤ d.lam i),
        ∑ j ∈ (Finset.univ.filter (fun i : Fin d.r =>
            i.val < t ∧ c * ε ^ 4 * Real.sqrt (l2sq f) / t ≤ d.lam i)).filter (fun j => i < j),
          (d.lam i ^ 2 / l2sq f) * (d.lam j ^ 2 / l2sq f) *
            (val (d.h i) (d.h j) (d.h i) (d.h j)).re) :
    SwapSvdIncOut c ε B R S f := by
  exact sic_case2a_proof hc0 hc1 hε0 hε1 f S R hSR hdep hB d t ht hΔ hnv hnv' hr hcase hcross


theorem swap_svdinc_case2b {c ε B : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 10 ^ 13) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (f : (ι → α) → ℂ) (S R : Finset ι) (hSR : S ⊆ R) (hdep : SwapDependsOn R f)
    (hB : ∀ x, ‖f x‖ ≤ B) (d : SwapSvdData S f) (t : ℕ) (ht : (t : ℝ) * (c ^ 4 * ε ^ 16) ≤ 9)
    (hΔ : ((val (fun x => f x - d.trunc t x) (fun x => f x - d.trunc t x)
        (fun x => f x - d.trunc t x) (fun x => f x - d.trunc t x)).re) ^ (1 / 2 : ℝ) ≤
        c ^ 2 * ε ^ 8 * l2sq f)
    (hnv : ε ^ 2 / 2 ≤ ((val f f f f).re) ^ (1 / 2 : ℝ) / l2sq f)
    (hnv' : ((val f f f f).re) ^ (1 / 2 : ℝ) / l2sq f ≤ 99 / 100)
    (hr : 0 < d.r) (hcase : d.lam ⟨0, hr⟩ / Real.sqrt (l2sq f) ≤ 1 - ε ^ 2 / 10 ^ 10)
    (hcross :
      2 * ∑ i ∈ Finset.univ.filter (fun i : Fin d.r =>
            i.val < t ∧ c * ε ^ 4 * Real.sqrt (l2sq f) / t ≤ d.lam i),
        ∑ j ∈ (Finset.univ.filter (fun i : Fin d.r =>
            i.val < t ∧ c * ε ^ 4 * Real.sqrt (l2sq f) / t ≤ d.lam i)).filter (fun j => i < j),
          (d.lam i ^ 2 / l2sq f) * (d.lam j ^ 2 / l2sq f) *
            (val (d.h i) (d.h j) (d.h i) (d.h j)).re ≤
      (1 - (d.lam ⟨0, hr⟩ / Real.sqrt (l2sq f)) ^ 2) / 4 * ((val f f f f).re / l2sq f ^ 2)) :
    SwapSvdIncOut c ε B R S f := by
  exact sic_case2b_proof hc0 hc1 hε0 hε1 f S R hSR hdep hB d t ht hΔ hnv hnv' hr hcase hcross


theorem swap_svdinc {c ε B : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 10 ^ 13) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (f : (ι → α) → ℂ) (S R : Finset ι) (hSR : S ⊆ R) (hdep : SwapDependsOn R f)
    (hB : ∀ x, ‖f x‖ ≤ B) (d : SwapSvdData S f) (t : ℕ) (ht : (t : ℝ) * (c ^ 4 * ε ^ 16) ≤ 9)
    (hΔ : ((val (fun x => f x - d.trunc t x) (fun x => f x - d.trunc t x)
        (fun x => f x - d.trunc t x) (fun x => f x - d.trunc t x)).re) ^ (1 / 2 : ℝ) ≤
        c ^ 2 * ε ^ 8 * l2sq f)
    (hnv : ε ^ 2 / 2 ≤ ((val f f f f).re) ^ (1 / 2 : ℝ) / l2sq f)
    (hnv' : ((val f f f f).re) ^ (1 / 2 : ℝ) / l2sq f ≤ 99 / 100) :
    SwapSvdIncOut c ε B R S f := by
  obtain ⟨hpos, -⟩ := sic_hnv hε0 f hnv
  have hr : 0 < d.r := by
    by_contra h
    have h0 : d.r = 0 := Nat.le_zero.1 (not_lt.1 h)
    haveI : IsEmpty (Fin d.r) := by rw [h0]; infer_instance
    have hf : ∀ x, f x = 0 := fun x => by rw [svdInc_decomp d x]; simp
    have : l2sq f = 0 := by simp [l2sq, hf]
    linarith
  rcases le_or_gt (1 - ε ^ 2 / 10 ^ 10) (d.lam ⟨0, hr⟩ / Real.sqrt (l2sq f)) with h1 | h1
  · exact swap_svdinc_case1 hc0 hc1 hε0 hε1 f S R hSR hdep hB d t ht hΔ hnv hnv' hr h1
  · rcases le_total ((1 - (d.lam ⟨0, hr⟩ / Real.sqrt (l2sq f)) ^ 2) / 4 *
        ((val f f f f).re / l2sq f ^ 2))
      (2 * ∑ i ∈ Finset.univ.filter (fun i : Fin d.r =>
            i.val < t ∧ c * ε ^ 4 * Real.sqrt (l2sq f) / t ≤ d.lam i),
        ∑ j ∈ (Finset.univ.filter (fun i : Fin d.r =>
            i.val < t ∧ c * ε ^ 4 * Real.sqrt (l2sq f) / t ≤ d.lam i)).filter (fun j => i < j),
          (d.lam i ^ 2 / l2sq f) * (d.lam j ^ 2 / l2sq f) *
            (val (d.h i) (d.h j) (d.h i) (d.h j)).re) with h2 | h2
    · exact swap_svdinc_case2a hc0 hc1 hε0 hε1 f S R hSR hdep hB d t ht hΔ hnv hnv' hr h1.le h2
    · exact swap_svdinc_case2b hc0 hc1 hε0 hε1 f S R hSR hdep hB d t ht hΔ hnv hnv' hr h1.le h2

end SwapSvdInc

end TrackB

end RestrictedPolynomials

end

end


section

/- RestrictedPolynomials.TrackB.SwapInductAux -/
section

open Finset

open scoped BigOperators NNRat

noncomputable section

namespace RestrictedPolynomials

namespace TrackB

section SwapInductAux

variable {α : Type} [Fintype α] [DecidableEq α] {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq α] in


theorem swapInd_expect_prod (g : ι → α → ℝ) :
    𝔼 x : ι → α, ∏ i, g i (x i) = ∏ i, 𝔼 a : α, g i a := by
  rw [Fintype.expect_eq_sum_div_card]
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [Finset.prod_div_distrib, ← Fintype.prod_sum, Finset.prod_const, Fintype.card_fun]
  simp

omit [DecidableEq α] in


theorem swapInd_expect_prod_sq_le [Nonempty α] (P : ι → α → ℂ)
    (hP : ∀ i, 𝔼 a : α, ‖P i a‖ ^ 2 ≤ 1) (s : Finset ι) :
    𝔼 x : ι → α, ∏ i ∈ s, ‖P i (x i)‖ ^ 2 ≤ 1 := by
  have h := swapInd_expect_prod (fun i a => if i ∈ s then ‖P i a‖ ^ 2 else 1)
  have e : 𝔼 x : ι → α, ∏ i ∈ s, ‖P i (x i)‖ ^ 2 =
      𝔼 x : ι → α, ∏ i, (if i ∈ s then ‖P i (x i)‖ ^ 2 else 1) :=
    Finset.expect_congr rfl fun x _ => (Fintype.prod_ite_mem s _).symm
  rw [e, h]
  refine Finset.prod_le_one (fun i _ => Finset.expect_nonneg fun a _ => ?_) fun i _ => ?_
  · split_ifs <;> positivity
  · by_cases hi : i ∈ s
    · simp only [hi, ite_true]
      exact hP i
    · simp [hi]


theorem swapInd_corr_le_sqrt {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty α]
    (u : (κ → α) → ℂ) (P : κ → α → ℂ) (hP : ∀ i, 𝔼 a : α, ‖P i a‖ ^ 2 ≤ 1) (s : Finset κ) :
    ‖𝔼 x : κ → α, u x * star (∏ i ∈ s, P i (x i))‖ ≤ Real.sqrt (l2sq u) := by
  have h := norm_expect_mul_sq_le univ u (fun x => star (∏ i ∈ s, P i (x i)))
  have e : ∀ x : κ → α, ‖star (∏ i ∈ s, P i (x i))‖ ^ 2 = ∏ i ∈ s, ‖P i (x i)‖ ^ 2 := by
    intro x
    rw [norm_star, norm_prod, Finset.prod_pow]
  simp_rw [e] at h
  have h2 := swapInd_expect_prod_sq_le P hP s
  have hl := l2sq_nonneg u
  have h3 : ‖𝔼 x : κ → α, u x * star (∏ i ∈ s, P i (x i))‖ ^ 2 ≤ l2sq u := by
    refine h.trans ?_
    calc (𝔼 x : κ → α, ‖u x‖ ^ 2) * 𝔼 x : κ → α, ∏ i ∈ s, ‖P i (x i)‖ ^ 2 ≤ l2sq u * 1 :=
          mul_le_mul_of_nonneg_left h2 hl
      _ = l2sq u := mul_one _
  have := Real.abs_le_sqrt h3
  rwa [abs_of_nonneg (norm_nonneg _)] at this

omit [DecidableEq α] in


theorem swapInd_sqrt_l2sq_le {κ : Type} [Fintype κ] [DecidableEq κ] (u : (κ → α) → ℂ) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ x, ‖u x‖ ≤ B) : Real.sqrt (l2sq u) ≤ B := by
  have h : l2sq u ≤ B ^ 2 := by
    unfold l2sq
    rcases isEmpty_or_nonempty (κ → α) with hn | hn
    · simp [Finset.univ_eq_empty]; positivity
    · calc 𝔼 x : κ → α, ‖u x‖ ^ 2 ≤ 𝔼 _x : κ → α, B ^ 2 :=
            Finset.expect_le_expect fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hB x) 2
        _ = B ^ 2 := Fintype.expect_const _
  calc Real.sqrt (l2sq u) ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt h
    _ = B := Real.sqrt_sq hB0


def swapIndCorr (L : Finset ι) (u : (ι → α) → ℂ) : ℝ :=
  sSup {r : ℝ | ∃ P : ι → α → ℂ, (∀ i, 𝔼 a : α, ‖P i a‖ ^ 2 ≤ 1) ∧
    r = ‖𝔼 x : ι → α, u x * star (∏ i ∈ L, P i (x i))‖}

theorem swapIndCorr_bdd [Nonempty α] (L : Finset ι) (u : (ι → α) → ℂ) :
    BddAbove {r : ℝ | ∃ P : ι → α → ℂ, (∀ i, 𝔼 a : α, ‖P i a‖ ^ 2 ≤ 1) ∧
      r = ‖𝔼 x : ι → α, u x * star (∏ i ∈ L, P i (x i))‖} := by
  refine ⟨Real.sqrt (l2sq u), ?_⟩
  rintro r ⟨P, hP, rfl⟩
  exact swapInd_corr_le_sqrt u P hP L

omit [DecidableEq α] in

theorem swapIndCorr_nonempty (L : Finset ι) (u : (ι → α) → ℂ) :
    {r : ℝ | ∃ P : ι → α → ℂ, (∀ i, 𝔼 a : α, ‖P i a‖ ^ 2 ≤ 1) ∧
      r = ‖𝔼 x : ι → α, u x * star (∏ i ∈ L, P i (x i))‖}.Nonempty :=
  ⟨_, fun _ _ => 0, fun i => by simp, rfl⟩

theorem le_swapIndCorr [Nonempty α] {L : Finset ι} {u : (ι → α) → ℂ} (P : ι → α → ℂ)
    (hP : ∀ i, 𝔼 a : α, ‖P i a‖ ^ 2 ≤ 1) :
    ‖𝔼 x : ι → α, u x * star (∏ i ∈ L, P i (x i))‖ ≤ swapIndCorr L u :=
  le_csSup (swapIndCorr_bdd L u) ⟨P, hP, rfl⟩

omit [DecidableEq α] in

theorem swapIndCorr_le {L : Finset ι} {u : (ι → α) → ℂ} {M : ℝ}
    (h : ∀ P : ι → α → ℂ, (∀ i, 𝔼 a : α, ‖P i a‖ ^ 2 ≤ 1) →
      ‖𝔼 x : ι → α, u x * star (∏ i ∈ L, P i (x i))‖ ≤ M) :
    swapIndCorr L u ≤ M :=
  csSup_le (swapIndCorr_nonempty L u) (by rintro r ⟨P, hP, rfl⟩; exact h P hP)

theorem swapIndCorr_nonneg [Nonempty α] (L : Finset ι) (u : (ι → α) → ℂ) :
    0 ≤ swapIndCorr L u :=
  (norm_nonneg _).trans (le_swapIndCorr (u := u) (L := L) (fun _ _ => 0) (fun i => by simp))

theorem swapIndCorr_le_bound [Nonempty α] (L : Finset ι) (u : (ι → α) → ℂ) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ x, ‖u x‖ ≤ B) : swapIndCorr L u ≤ B :=
  swapIndCorr_le fun P hP =>
    (swapInd_corr_le_sqrt u P hP L).trans (swapInd_sqrt_l2sq_le u hB0 hB)


theorem swapIndCorr_mul [Nonempty α] (L : Finset ι) (u : (ι → α) → ℂ) {k : ℝ} (hk : 0 < k) :
    k * swapIndCorr L u ≤ swapIndCorr L (fun x => (k : ℂ) * u x) := by
  rw [← le_div_iff₀' hk]
  refine swapIndCorr_le fun P hP => ?_
  rw [le_div_iff₀' hk]
  have e : 𝔼 x : ι → α, (k : ℂ) * u x * star (∏ i ∈ L, P i (x i)) =
      (k : ℂ) * 𝔼 x : ι → α, u x * star (∏ i ∈ L, P i (x i)) := by
    rw [Finset.mul_expect]
    exact Finset.expect_congr rfl fun x _ => by ring
  have h := le_swapIndCorr (u := fun x => (k : ℂ) * u x) (L := L) P hP
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le] at h
  exact h


theorem swapInd_norm_expect_prod_le [Nonempty α] (P : ι → α → ℂ)
    (hP : ∀ i, 𝔼 a : α, ‖P i a‖ ^ 2 ≤ 1) (s : Finset ι) :
    ‖𝔼 x : ι → α, star (∏ i ∈ s, P i (x i))‖ ≤ 1 := by
  have h := swapInd_corr_le_sqrt (fun _ : ι → α => (1 : ℂ)) P hP s
  have hl : l2sq (fun _ : ι → α => (1 : ℂ)) = 1 := by simp [l2sq]
  simpa [hl] using h


theorem swapIndCorr_mono [Nonempty α] {L L' : Finset ι} (hLL : L' ⊆ L) {u : (ι → α) → ℂ}
    (hu : ∀ x y : ι → α, (∀ i ∈ L', x i = y i) → u x = u y) :
    swapIndCorr L u ≤ swapIndCorr L' u := by
  refine swapIndCorr_le fun P hP => ?_
  let x₀ : ι → α := fun _ => Classical.arbitrary α
  have hsplit := svdInc_expect_mul_dep L' x₀
    (fun x => u x * star (∏ i ∈ L', P i (x i))) (fun x => star (∏ i ∈ L \ L', P i (x i)))
    (fun x y hxy => by
      rw [hu x y hxy, Finset.prod_congr rfl fun i hi => by rw [hxy i hi]])
    (fun x y hxy => by
      rw [Finset.prod_congr rfl fun i hi => by rw [hxy i (mem_compl.2 (mem_sdiff.1 hi).2)]])
  have e : 𝔼 x : ι → α, u x * star (∏ i ∈ L, P i (x i)) =
      𝔼 x : ι → α, (u x * star (∏ i ∈ L', P i (x i))) * star (∏ i ∈ L \ L', P i (x i)) := by
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [← Finset.prod_sdiff hLL, star_mul']
    ring
  rw [e, hsplit, norm_mul]
  calc ‖𝔼 x : ι → α, u x * star (∏ i ∈ L', P i (x i))‖ *
        ‖𝔼 x : ι → α, star (∏ i ∈ L \ L', P i (x i))‖ ≤
        ‖𝔼 x : ι → α, u x * star (∏ i ∈ L', P i (x i))‖ * 1 :=
        mul_le_mul_of_nonneg_left (swapInd_norm_expect_prod_le P hP _) (norm_nonneg _)
    _ ≤ swapIndCorr L' u := by rw [mul_one]; exact le_swapIndCorr P hP


theorem swapIndCorr_eq_subtype [Nonempty α] (L : Finset ι) (u : (ι → α) → ℂ)
    (hu : ∀ x y : ι → α, (∀ i ∈ L, x i = y i) → u x = u y) (z₀ : ↥Lᶜ → α) :
    swapIndCorr L u = sSup {r : ℝ | ∃ P : ↥L → α → ℂ, (∀ i, 𝔼 a : α, ‖P i a‖ ^ 2 ≤ 1) ∧
      r = ‖𝔼 y : ↥L → α, u (glueFree L y z₀) * star (∏ i, P i (y i))‖} := by
  have key : ∀ P : ι → α → ℂ, 𝔼 x : ι → α, u x * star (∏ i ∈ L, P i (x i)) =
      𝔼 y : ↥L → α, u (glueFree L y z₀) * star (∏ i : ↥L, P i (y i)) := by
    intro P
    rw [svdInc_expect_split L]
    refine Finset.expect_congr rfl fun y _ => ?_
    have h1 : ∀ v : ↥Lᶜ → α, u (glueFree L y v) * star (∏ i ∈ L, P i (glueFree L y v i)) =
        u (glueFree L y z₀) * star (∏ i : ↥L, P i (y i)) := by
      intro v
      have hu' : u (glueFree L y v) = u (glueFree L y z₀) :=
        hu _ _ fun i hi => by simp [glueFree, hi]
      have hp : ∏ i ∈ L, P i (glueFree L y v i) = ∏ i : ↥L, P i (y i) := by
        rw [← Finset.prod_coe_sort L]
        exact Finset.prod_congr rfl fun i _ => by simp [glueFree, i.2]
      rw [hu', hp]
    simp_rw [h1]
    exact Fintype.expect_const _
  unfold swapIndCorr
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨fun i => P i, fun i => hP i, by rw [key]⟩
  · rintro ⟨P, hP, rfl⟩
    refine ⟨fun i => if h : i ∈ L then P ⟨i, h⟩ else 0, fun i => ?_, ?_⟩
    · by_cases h : i ∈ L
      · simp only [h, ↓reduceDIte]
        exact hP _
      · simp [h]
    · rw [key]
      congr 1
      refine Finset.expect_congr rfl fun y _ => ?_
      congr 2
      exact Finset.prod_congr rfl fun i _ => by simp [i.2]


private def swapIndUnifInl [Nonempty α] : FinProb (α ⊕ Unit) where
  prob s := Sum.elim (fun _ => 1 / (Fintype.card α : ℝ)) (fun _ => 0) s
  nonneg s := by rcases s with a | u <;> simp
  sum_eq_one := by
    rw [Fintype.sum_sum_type]
    simp


private def swapIndDiracInr : FinProb (α ⊕ Unit) where
  prob s := Sum.elim (fun _ => 0) (fun _ => 1) s
  nonneg s := by rcases s with a | u <;> simp
  sum_eq_one := by
    rw [Fintype.sum_sum_type]
    simp

omit [DecidableEq α] in

private theorem swapInd_cexpect_unifInl [Nonempty α] {κ : Type} [Fintype κ] [DecidableEq κ]
    (H : (κ → α ⊕ Unit) → ℂ) :
    ((swapIndUnifInl (α := α)).pi κ).cexpect H =
      ((FinProb.uniform (α := α)).pi κ).cexpect fun w => H (fun i => Sum.inl (w i)) := by
  unfold FinProb.cexpect
  symm
  refine Fintype.sum_of_injective (fun (w : κ → α) (i : κ) => Sum.inl (w i)) ?_ _ _ ?_ ?_
  · intro w w' h
    funext i
    exact Sum.inl_injective (congrFun h i)
  · intro y hy
    have : ∃ i, ∀ a, y i ≠ Sum.inl a := by
      by_contra hne
      push Not at hne
      exact hy ⟨fun i => (hne i).choose, funext fun i => (hne i).choose_spec.symm⟩
    obtain ⟨i, hi⟩ := this
    have h0 : (swapIndUnifInl (α := α)).prob (y i) = 0 := by
      rcases h : y i with a | u
      · exact absurd h (hi a)
      · simp [swapIndUnifInl]
    rw [FinProb.pi_prob, Finset.prod_eq_zero (Finset.mem_univ i) h0]
    simp
  · intro w
    simp [FinProb.pi_prob, swapIndUnifInl, FinProb.uniform]

omit [DecidableEq α] in

private theorem swapInd_cexpect_diracInr {κ : Type} [Fintype κ] [DecidableEq κ]
    (H : (κ → α ⊕ Unit) → ℂ) :
    ((swapIndDiracInr (α := α)).pi κ).cexpect H = H (fun _ => Sum.inr ()) := by
  unfold FinProb.cexpect
  rw [Finset.sum_eq_single (fun _ => Sum.inr ())]
  · simp [FinProb.pi_prob, swapIndDiracInr]
  · intro y _ hy
    have : ∃ i, y i ≠ Sum.inr () := by
      by_contra hne
      push Not at hne
      exact hy (funext hne)
    obtain ⟨i, hi⟩ := this
    have h0 : (swapIndDiracInr (α := α)).prob (y i) = 0 := by
      rcases h : y i with a | u
      · simp [swapIndDiracInr]
      · exact absurd h hi
    rw [FinProb.pi_prob, Finset.prod_eq_zero (Finset.mem_univ i) h0]
    simp
  · simp


theorem swapInd_expect_eq_re {β : Type} [Fintype β] (π : FinProb β) (g : β → ℝ) :
    π.expect g = (π.cexpect fun b => ((g b : ℝ) : ℂ)).re := by
  simp only [FinProb.expect, FinProb.cexpect, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re]


theorem swapInd_fixLaw_expect [Nonempty α] (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (G : Finset ι → (ι → α) → ℝ) :
    ((swapFixLaw ρ h0 h1).pi ι).expect (fun s => G (swapFixLive s) (swapFixZ s)) =
      (subsetExpect (1 - ρ) (by linarith) (by linarith) fun I =>
        ((FinProb.uniform (α := α)).pi ↥I).cexpect fun z =>
          ((G Iᶜ (fun i => if h : i ∈ I then z ⟨i, h⟩ else Classical.arbitrary α) : ℝ) : ℂ)).re := by
  have hmix : ∀ s, (swapFixLaw ρ h0 h1).prob s =
      (1 - ρ) * (swapIndUnifInl (α := α)).prob s +
        (1 - (1 - ρ)) * (swapIndDiracInr (α := α)).prob s := by
    rintro (a | u)
    · simp [swapFixLaw, swapIndUnifInl, swapIndDiracInr]
      ring
    · simp [swapFixLaw, swapIndUnifInl, swapIndDiracInr]
  rw [swapInd_expect_eq_re, ← restrict_key (by linarith) (by linarith) _ _ _ hmix]
  congr 2
  funext I
  rw [swapInd_cexpect_diracInr, swapInd_cexpect_unifInl]
  congr 1
  funext z
  have hL : swapFixLive (glueFree I (fun j => Sum.inl (z j))
      (fun _ => (Sum.inr () : α ⊕ Unit))) = Iᶜ := by
    ext i
    by_cases hi : i ∈ I <;> simp [swapFixLive, glueFree, hi]
  have hZ : swapFixZ (glueFree I (fun j => Sum.inl (z j)) (fun _ => (Sum.inr () : α ⊕ Unit))) =
      fun i => if h : i ∈ I then z ⟨i, h⟩ else Classical.arbitrary α := by
    funext i
    by_cases hi : i ∈ I <;> simp [swapFixZ, glueFree, hi]
  rw [hL, hZ]

omit [Fintype α] [DecidableEq α] [Fintype ι] in


theorem swapInd_iterFun_dep (F : (ι → α) → ℂ) (L : Finset ι) (z : ι → α) :
    ∀ x y : ι → α, (∀ i ∈ L, x i = y i) → swapIterFun F L z x = swapIterFun F L z y := by
  intro x y h
  unfold swapIterFun
  congr 1
  funext i
  by_cases hi : i ∈ L
  · simp [hi, h i hi]
  · simp [hi]


theorem swapInd_transfer [Nonempty α] (A A' : Finset ι) (hAA : ∀ i ∈ A, i ∉ A')
    (F u v : (ι → α) → ℂ) (κ : ℂ) {Hb : ℝ} (hHb : 0 ≤ Hb) (hv : ∀ x, ‖v x‖ ≤ Hb)
    (hvdep : SwapDependsOn A' v) (hudep : SwapDependsOn A u)
    (hFdep : ∀ x y : ι → α, (∀ i ∈ A, x i = y i) → (∀ i ∈ A', x i = y i) → F x = F y)
    (hid : ∀ I : Finset ι, I ⊆ A → ∀ (z : ι → α) (P : (ι → α) → ℂ), SwapDependsOn (A \ I) P →
      uinner (fun x => F (swapFixAt I z x)) (fun x => P x * v x) =
        κ * uinner (fun x => u (swapFixAt I z x)) P)
    (L : Finset ι) (hL : L ⊆ A) :
    ‖κ‖ * 𝔼 w : ι → α, swapIndCorr L (swapIterFun u L w) ≤
      Hb * 𝔼 w : ι → α, swapIndCorr L (swapIterFun F L w) := by
  have hw : ∀ w : ι → α, ‖κ‖ * swapIndCorr L (swapIterFun u L w) ≤
      Hb * 𝔼 v' : ι → α, swapIndCorr L (swapIterFun F L (A'.piecewise v' w)) := by
    intro w
    have hE0 : 0 ≤ 𝔼 v' : ι → α, swapIndCorr L (swapIterFun F L (A'.piecewise v' w)) :=
      Finset.expect_nonneg fun _ _ => swapIndCorr_nonneg _ _
    rcases eq_or_ne κ 0 with hκ | hκ
    · rw [hκ, norm_zero, zero_mul]
      positivity
    have hκ' : 0 < ‖κ‖ := norm_pos_iff.2 hκ
    rw [← le_div_iff₀' hκ']
    refine swapIndCorr_le fun P hP => ?_
    rw [le_div_iff₀' hκ']
    have hQdep : ∀ x y : ι → α, (∀ i ∈ L, x i = y i) →
        ∏ i ∈ L, P i (x i) = ∏ i ∈ L, P i (y i) := fun x y h =>
      Finset.prod_congr rfl fun i hi => by rw [h i hi]
    have ha : 𝔼 x : ι → α, swapIterFun u L w x * star (∏ i ∈ L, P i (x i)) =
        uinner (fun x => u (swapFixAt (A \ L) w x)) (fun x => ∏ i ∈ L, P i (x i)) := by
      unfold uinner
      refine Finset.expect_congr rfl fun x _ => ?_
      congr 1
      refine hudep _ _ fun i hi => ?_
      by_cases hiL : i ∈ L
      · simp [swapFixAt, hiL]
      · simp [swapFixAt, hiL, hi]
    have hb := hid (A \ L) sdiff_subset w (fun x => ∏ i ∈ L, P i (x i))
      (fun x y h => hQdep x y fun i hi =>
        h i (mem_sdiff.2 ⟨hL hi, fun h' => (mem_sdiff.1 h').2 hi⟩))
    have hc : uinner (fun x => F (swapFixAt (A \ L) w x))
        (fun x => (∏ i ∈ L, P i (x i)) * v x) =
        𝔼 v' : ι → α, star (v v') *
          𝔼 x : ι → α, swapIterFun F L (A'.piecewise v' w) x * star (∏ i ∈ L, P i (x i)) := by
      unfold uinner
      rw [← expect_expect_piecewise A' (fun x => F (swapFixAt (A \ L) w x) *
        star ((∏ i ∈ L, P i (x i)) * v x))]
      refine Finset.expect_congr rfl fun v' _ => ?_
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun x _ => ?_
      have h1 : F (swapFixAt (A \ L) w (A'.piecewise v' x)) =
          swapIterFun F L (A'.piecewise v' w) x := by
        unfold swapIterFun
        refine hFdep _ _ (fun i hi => ?_) (fun i hi => ?_)
        · have hi' : i ∉ A' := hAA i hi
          by_cases hiL : i ∈ L
          · simp [swapFixAt, hiL, hi']
          · simp [swapFixAt, hiL, hi, hi']
        · have hiA : i ∉ A := fun h => hAA i h hi
          have hiL : i ∉ L := fun h => hiA (hL h)
          simp [swapFixAt, hiL, hiA, hi]
      have h2 : ∏ i ∈ L, P i ((A'.piecewise v' x) i) = ∏ i ∈ L, P i (x i) :=
        hQdep _ _ fun i hi => by
          have : i ∉ A' := hAA i (hL hi)
          simp [this]
      have h3 : v (A'.piecewise v' x) = v v' := hvdep _ _ fun i hi => by simp [hi]
      rw [h1, h2, h3, star_mul']
      ring
    calc ‖κ‖ * ‖𝔼 x : ι → α, swapIterFun u L w x * star (∏ i ∈ L, P i (x i))‖
        = ‖𝔼 v' : ι → α, star (v v') *
            𝔼 x : ι → α, swapIterFun F L (A'.piecewise v' w) x *
              star (∏ i ∈ L, P i (x i))‖ := by
          rw [ha, ← norm_mul, ← hb, hc]
      _ ≤ 𝔼 v' : ι → α, ‖star (v v') *
            𝔼 x : ι → α, swapIterFun F L (A'.piecewise v' w) x *
              star (∏ i ∈ L, P i (x i))‖ := RCLike.norm_expect_le (K := ℂ)
      _ ≤ 𝔼 v' : ι → α, Hb * swapIndCorr L (swapIterFun F L (A'.piecewise v' w)) := by
          refine Finset.expect_le_expect fun v' _ => ?_
          rw [norm_mul, norm_star]
          exact mul_le_mul (hv v') (le_swapIndCorr P hP) (norm_nonneg _) hHb
      _ = Hb * 𝔼 v' : ι → α, swapIndCorr L (swapIterFun F L (A'.piecewise v' w)) :=
          (Finset.mul_expect _ _ _).symm
  calc ‖κ‖ * 𝔼 w : ι → α, swapIndCorr L (swapIterFun u L w)
      = 𝔼 w : ι → α, ‖κ‖ * swapIndCorr L (swapIterFun u L w) := Finset.mul_expect _ _ _
    _ ≤ 𝔼 w : ι → α, Hb * 𝔼 v' : ι → α,
          swapIndCorr L (swapIterFun F L (A'.piecewise v' w)) :=
        Finset.expect_le_expect fun w _ => hw w
    _ = Hb * 𝔼 w : ι → α, 𝔼 v' : ι → α,
          swapIndCorr L (swapIterFun F L (A'.piecewise v' w)) := by
        rw [Finset.mul_expect]
    _ = Hb * 𝔼 x : ι → α, swapIndCorr L (swapIterFun F L x) := by
        rw [Finset.expect_comm,
          expect_expect_piecewise A' (fun x => swapIndCorr L (swapIterFun F L x))]

omit [DecidableEq α] in


theorem swapInd_expect_comm {β : Type} [Fintype β] (π : FinProb β) (φ : β → (ι → α) → ℝ) :
    𝔼 w : ι → α, π.expect (fun b => φ b w) = π.expect (fun b => 𝔼 w : ι → α, φ b w) := by
  simp only [FinProb.expect]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_expect]

omit [DecidableEq α] in

theorem swapInd_l2sq_smul (k : ℂ) (F : (ι → α) → ℂ) :
    l2sq (fun x => k * F x) = ‖k‖ ^ 2 * l2sq F := by
  unfold l2sq
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [norm_mul, mul_pow]

omit [DecidableEq α] in

theorem swapInd_val_smul (k : ℂ) (F : (ι → α) → ℂ) :
    val (fun x => k * F x) (fun x => k * F x) (fun x => k * F x) (fun x => k * F x) =
      ((‖k‖ ^ 4 : ℝ) : ℂ) * val F F F F := by
  have hk1 : k * star k = ((‖k‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hk : k * k * star k * star k = ((‖k‖ ^ 4 : ℝ) : ℂ) := by
    calc k * k * star k * star k = (k * star k) * (k * star k) := by ring
      _ = _ := by rw [hk1]; push_cast; ring
  unfold val
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun y _ => ?_
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun b _ => ?_
  rw [← hk, star_mul', star_mul']
  ring

open scoped Classical in

theorem swapInd_class_bound {K : ℕ} (C : SwapCoins ι α → (Fin K → SwapCoins ι α) → Prop)
    (X : SwapCoins ι α → (Fin K → SwapCoins ι α) → ℝ) {V : ℝ}
    (hX0 : ∀ c ω, 0 ≤ X c ω) (hXV : ∀ c ω, C c ω → V ≤ X c ω) :
    (𝔼 c₀ : SwapCoins ι α, 𝔼 ω : Fin K → SwapCoins ι α, if C c₀ ω then (1 : ℝ) else 0) * V ≤
      𝔼 c₀ : SwapCoins ι α, 𝔼 ω : Fin K → SwapCoins ι α, X c₀ ω := by
  rw [Finset.expect_mul]
  refine Finset.expect_le_expect fun c₀ _ => ?_
  rw [Finset.expect_mul]
  refine Finset.expect_le_expect fun ω _ => ?_
  split_ifs with h
  · rw [one_mul]
    exact hXV c₀ ω h
  · rw [zero_mul]
    exact hX0 c₀ ω

theorem swapInd_half_pow (t : ℕ) (ρ : ℝ) : ρ = (1 / 2) ^ t * (2 ^ t * ρ) := by
  rw [← mul_assoc, ← mul_pow]
  norm_num

omit [DecidableEq α] in


theorem swapInd_v2 {ε : ℝ} (hε0 : 0 < ε) (f : (ι → α) → ℂ) (hv : ε ^ 4 ≤ (val f f f f).re) :
    ε ^ 2 ≤ ((val f f f f).re) ^ (1 / 2 : ℝ) := by
  have h := Real.rpow_le_rpow (by positivity) hv (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have e : (ε ^ 4) ^ (1 / 2 : ℝ) = ε ^ 2 := by
    rw [show ε ^ 4 = (ε ^ 2) ^ 2 by ring, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  rwa [e] at h

theorem swapInd_l2 {ε : ℝ} (hε0 : 0 < ε) (f : (ι → α) → ℂ) (hv : ε ^ 4 ≤ (val f f f f).re) :
    ε ^ 2 ≤ l2sq f := by
  have h := hv.trans (svdInc_val_re_le f)
  have h' : (ε ^ 2) ^ 2 ≤ l2sq f ^ 2 := by rw [← pow_mul]; exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (l2sq_nonneg f) (by norm_num)).1 h'


theorem swapInd_NV_sq (F : (ι → α) → ℂ) :
    (((val F F F F).re) ^ (1 / 2 : ℝ) / l2sq F) ^ 2 = (val F F F F).re / l2sq F ^ 2 := by
  rw [div_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (val_re_nonneg_pair F F)]


theorem swapInd_subsetExpect_re {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
    [DecidableEq ι] (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (π : FinProb α)
    (g : ∀ I : Finset ι, (↥I → α) → ℝ) :
    (subsetExpect q h0 h1 fun I => (π.pi ↥I).cexpect fun z => ((g I z : ℝ) : ℂ)).re =
      ((bernoulli q h0 h1).pi ι).expect
        (fun b => (π.pi ↥(trueSet b)).expect (g (trueSet b))) := by
  simp only [subsetExpect, FinProb.cexpect, FinProb.expect, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : (∑ z, ((π.pi ↥(trueSet b)).prob z : ℂ) * ((g (trueSet b) z : ℝ) : ℂ)) =
      ((∑ z, (π.pi ↥(trueSet b)).prob z * g (trueSet b) z : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [e, ← Complex.ofReal_mul, Complex.ofReal_re]

omit [DecidableEq α] [Fintype α] in

theorem swapInd_F_init (f : (ι → α) → ℂ) (c₀ : SwapCoins ι α) {K : ℕ}
    (ω : Fin K → SwapCoins ι α) : swapIterF f (swapIterRun c₀ ω 0) = f := by
  funext x
  simp [swapIterF, swapIterFun, swapIterRun, swapIterInit]

omit [Fintype α] [DecidableEq α] [Fintype ι] in

theorem swapInd_F_dep (f : (ι → α) → ℂ) (st : SwapIterState ι α) :
    SwapDependsOn st.R (swapIterF f st) := by
  intro x y h
  unfold swapIterF swapIterFun
  congr 1
  funext i
  by_cases hi : i ∈ st.R
  · simp [hi, h i hi]
  · simp [hi]

omit [Fintype α] [DecidableEq α] [Fintype ι] in

theorem swapInd_fun_Z (f : (ι → α) → ℂ) (st : SwapIterState ι α) (L : Finset ι)
    (hL : L ⊆ st.R) (w : ι → α) :
    swapIterFun f L (swapIterZ st L w) = swapIterFun (swapIterF f st) L w := by
  funext x
  simp only [swapIterFun, swapIterF, swapIterZ]
  congr 1
  funext i
  by_cases hiL : i ∈ L
  · simp [hiL, hL hiL]
  · by_cases hiR : i ∈ st.R <;> simp [hiL, hiR]

end SwapInductAux


theorem swapInd_mr32_poly {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 5) :
    (1 + a / 4) ^ 4 ≤ (1 + 5 * a) * (1 - a) ^ 2 := by
  have h1 : 0 ≤ a * (1 / 5 - a) := mul_nonneg ha0 (by linarith)
  have h3 : 0 ≤ a ^ 3 := by positivity
  have h4 : 0 ≤ a ^ 3 * (1 / 5 - a) := mul_nonneg h3 (by linarith)
  nlinarith [h1, h3, h4]


theorem swapInd_mr32 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (ε + 2 / 10 ^ 12 * ε ^ 4 / 4) ^ 4 ≤
      (1 + ε ^ 2 / 10 ^ 11) * (ε ^ 2 - 2 / 10 ^ 12 * ε ^ 5) ^ 2 := by
  have hε3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1
  have hε32 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
  obtain ⟨a, ha⟩ : ∃ a, a = 2 / 10 ^ 12 * ε ^ 3 := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have ha1 : a ≤ 1 / 5 := by rw [ha]; nlinarith
  have h5 : 1 + 5 * a ≤ 1 + ε ^ 2 / 10 ^ 11 := by rw [ha]; nlinarith
  have e1 : ε + 2 / 10 ^ 12 * ε ^ 4 / 4 = ε * (1 + a / 4) := by rw [ha]; ring
  have e2 : ε ^ 2 - 2 / 10 ^ 12 * ε ^ 5 = ε ^ 2 * (1 - a) := by rw [ha]; ring
  rw [e1, e2]
  have hp := swapInd_mr32_poly ha0 ha1
  have hε4 : 0 ≤ ε ^ 4 := by positivity
  have h1a : 0 ≤ (1 - a) ^ 2 := sq_nonneg _
  calc (ε * (1 + a / 4)) ^ 4 = ε ^ 4 * (1 + a / 4) ^ 4 := by ring
    _ ≤ ε ^ 4 * ((1 + 5 * a) * (1 - a) ^ 2) := mul_le_mul_of_nonneg_left hp hε4
    _ ≤ ε ^ 4 * ((1 + ε ^ 2 / 10 ^ 11) * (1 - a) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 h1a) hε4
    _ = (1 + ε ^ 2 / 10 ^ 11) * (ε ^ 2 * (1 - a)) ^ 2 := by ring


def swapIndT0 (M : ℕ) : ℕ := 8 * 10 ^ 52 * M ^ 16


def swapIndV0 (M : ℕ) : ℕ := 37 + 27 * swapIndT0 M


def swapIndW0 (M : ℕ) : ℕ :=
  (49 + 27 * swapIndT0 M) * swapIndT0 M + 3 * swapIndT0 M + (49 + 27 * swapIndT0 M)


def swapIndN (M : ℕ) : ℕ := 2 * 10 ^ 12 * M ^ 4


def swapIndHH (M n : ℕ) : ℕ := 1 + n * (2 * swapIndT0 M + 1)


def swapIndEE (M n : ℕ) : ℕ := n * (swapIndW0 M + swapIndV0 M * swapIndHH M n)


private def SwapIndPolyBdd (E : ℕ → ℕ) : Prop := ∃ A d : ℕ, ∀ M : ℕ, 1 ≤ M → E M ≤ A * M ^ d

private theorem pb_const (c : ℕ) : SwapIndPolyBdd (fun _ => c) := ⟨c, 0, fun M _ => by simp⟩

private theorem pb_id : SwapIndPolyBdd (fun M => M) := ⟨1, 1, fun M _ => by simp⟩

private theorem pb_add {E F : ℕ → ℕ} (hE : SwapIndPolyBdd E) (hF : SwapIndPolyBdd F) :
    SwapIndPolyBdd (fun M => E M + F M) := by
  obtain ⟨A, d, h⟩ := hE
  obtain ⟨A', d', h'⟩ := hF
  refine ⟨A + A', d + d', fun M hM => ?_⟩
  have h1 : M ^ d ≤ M ^ (d + d') := Nat.pow_le_pow_right hM (by omega)
  have h2 : M ^ d' ≤ M ^ (d + d') := Nat.pow_le_pow_right hM (by omega)
  calc E M + F M ≤ A * M ^ d + A' * M ^ d' := Nat.add_le_add (h M hM) (h' M hM)
    _ ≤ A * M ^ (d + d') + A' * M ^ (d + d') :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = (A + A') * M ^ (d + d') := by ring

private theorem pb_mul {E F : ℕ → ℕ} (hE : SwapIndPolyBdd E) (hF : SwapIndPolyBdd F) :
    SwapIndPolyBdd (fun M => E M * F M) := by
  obtain ⟨A, d, h⟩ := hE
  obtain ⟨A', d', h'⟩ := hF
  refine ⟨A * A', d + d', fun M hM => ?_⟩
  calc E M * F M ≤ (A * M ^ d) * (A' * M ^ d') := Nat.mul_le_mul (h M hM) (h' M hM)
    _ = A * A' * M ^ (d + d') := by ring

private theorem pb_pow {E : ℕ → ℕ} (hE : SwapIndPolyBdd E) (k : ℕ) :
    SwapIndPolyBdd (fun M => E M ^ k) := by
  induction k with
  | zero => simpa using pb_const 1
  | succ k ih =>
    have e : (fun M => E M ^ (k + 1)) = fun M => E M ^ k * E M := funext fun M => pow_succ _ _
    rw [e]
    exact pb_mul ih hE


theorem swapInd_poly : ∃ K : ℕ, 1 ≤ K ∧ ∀ M : ℕ, 1 ≤ M →
    (M + 50) * swapIndEE M (swapIndN M) + swapIndHH M (swapIndN M) ≤ K * M ^ K := by
  have hT : SwapIndPolyBdd swapIndT0 := pb_mul (pb_const _) (pb_pow pb_id 16)
  have hN : SwapIndPolyBdd swapIndN := pb_mul (pb_const _) (pb_pow pb_id 4)
  have hV : SwapIndPolyBdd swapIndV0 := pb_add (pb_const _) (pb_mul (pb_const _) hT)
  have hW : SwapIndPolyBdd swapIndW0 :=
    pb_add (pb_add (pb_mul (pb_add (pb_const _) (pb_mul (pb_const _) hT)) hT)
      (pb_mul (pb_const _) hT)) (pb_add (pb_const _) (pb_mul (pb_const _) hT))
  have hH : SwapIndPolyBdd (fun M => swapIndHH M (swapIndN M)) :=
    pb_add (pb_const _) (pb_mul hN (pb_add (pb_mul (pb_const _) hT) (pb_const _)))
  have hE : SwapIndPolyBdd (fun M => swapIndEE M (swapIndN M)) :=
    pb_mul hN (pb_add hW (pb_mul hV hH))
  obtain ⟨A, d, h⟩ := pb_add (pb_mul (pb_add pb_id (pb_const 50)) hE) hH
  refine ⟨A + d + 1, by omega, fun M hM => ?_⟩
  calc (M + 50) * swapIndEE M (swapIndN M) + swapIndHH M (swapIndN M) ≤ A * M ^ d := h M hM
    _ ≤ (A + d + 1) * M ^ (A + d + 1) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hM (by omega))

end TrackB

end RestrictedPolynomials

end

end


section

/- RestrictedPolynomials.TrackB.SwapInduct -/
section

open Finset

open scoped BigOperators NNRat

noncomputable section

namespace RestrictedPolynomials

namespace TrackB

section SwapInduct

variable {α : Type} [Fintype α] [DecidableEq α] {ι : Type} [Fintype ι] [DecidableEq ι]


def swapProdCorr {κ : Type} [Fintype κ] [DecidableEq κ] (u : (κ → α) → ℂ) (P : κ → α → ℂ) : ℝ :=
  ‖𝔼 x : κ → α, u x * star (∏ i, P i (x i))‖


def swapCorrSup {κ : Type} [Fintype κ] [DecidableEq κ] (u : (κ → α) → ℂ) : ℝ :=
  sSup {r : ℝ | ∃ P : κ → α → ℂ, (∀ i, 𝔼 a : α, ‖P i a‖ ^ 2 ≤ 1) ∧ r = swapProdCorr u P}


def swapRestrExp [Nonempty α] (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (f : (ι → α) → ℂ) : ℝ :=
  (subsetExpect (1 - ρ) (by linarith) (by linarith) fun I =>
    ((FinProb.uniform (α := α)).pi ↥I).cexpect fun z =>
      ((swapCorrSup (restrictFix I z f) : ℝ) : ℂ)).re


def swapC : ℝ := 1 / 10 ^ 13

def swapTheta : ℝ := 2 / 10 ^ 12

def swapGamma (ε : ℝ) : ℝ := swapC ^ 2 * ε ^ 8

def swapT (ε : ℝ) : ℕ := ⌈8 / swapGamma ε ^ 2⌉₊

def swapX (ε : ℝ) : ℝ := swapGamma ε ^ 2 * swapTheta * ε ^ 5 / 18

def swapEpsNext (ε : ℝ) : ℝ := ε + swapTheta * ε ^ 4 / 4

def swapBNext (ε B : ℝ) : ℝ := 27 * B / (swapC ^ 7 * ε ^ 29 * Real.sqrt (swapX ε ^ swapT ε))

def swapRhoNext (ε ρ₁ : ℝ) : ℝ := ρ₁ / 2 ^ swapT ε

def swapPGood (ε B : ℝ) : ℝ :=
  (swapGamma ε ^ 4 * swapX ε ^ swapT ε * ε ^ 2 * (swapTheta * ε ^ 5) / (36 * B ^ 2)) ^ swapT ε

def swapDeltaNext (ε B δ' : ℝ) : ℝ :=
  swapPGood ε B / (3 * swapT ε) * (swapC ^ 9 * ε ^ 39 * swapX ε ^ swapT ε * δ' / (162 * B))


private theorem si_restrExp_fixLaw [Nonempty α] (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (F : (ι → α) → ℂ) :
    swapRestrExp ρ h0 h1 F = ((swapFixLaw ρ h0 h1).pi ι).expect (fun s =>
      swapIndCorr (swapFixLive s) (swapIterFun F (swapFixLive s) (swapFixZ s))) := by
  rw [swapInd_fixLaw_expect ρ h0 h1 (fun L z => swapIndCorr L (swapIterFun F L z))]
  unfold swapRestrExp
  congr 2
  funext I
  congr 1
  funext z
  congr 1
  rw [swapIndCorr_eq_subtype Iᶜ _ (swapInd_iterFun_dep F Iᶜ _) (fun _ => Classical.arbitrary α)]
  unfold swapCorrSup swapProdCorr
  have hpt : ∀ y : ↥Iᶜ → α, swapIterFun F Iᶜ
      (fun i => if h : i ∈ I then z ⟨i, h⟩ else Classical.arbitrary α)
      (glueFree Iᶜ y (fun _ => Classical.arbitrary α)) = restrictFix I z F y := by
    intro y
    unfold swapIterFun restrictFix
    congr 1
    funext i
    by_cases hi : i ∈ I
    · simp [glueFix, hi]
    · simp [glueFix, glueFree, hi]
  simp_rw [hpt]


private theorem si_restrExp_bw [Nonempty α] (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (F : (ι → α) → ℂ) :
    swapRestrExp ρ h0 h1 F = 𝔼 w : ι → α, ((bernoulli ρ h0 h1).pi ι).expect (fun b =>
      swapIndCorr (swapIterLive univ b) (swapIterFun F (swapIterLive univ b) w)) := by
  rw [si_restrExp_fixLaw, ← swapIterRun_law_R F (K := 0) (t := 0) le_rfl h0 h1 h0 h1 (by simp)
    swapIndCorr]
  have h : ∀ (c₀ : SwapCoins ι α) (ω : Fin 0 → SwapCoins ι α),
      (𝔼 w : ι → α, ((bernoulli ρ h0 h1).pi ι).expect (fun b =>
        swapIndCorr (swapIterLive (swapIterRun c₀ ω 0).R b)
          (swapIterFun F (swapIterLive (swapIterRun c₀ ω 0).R b)
            (swapIterZ (swapIterRun c₀ ω 0) (swapIterLive (swapIterRun c₀ ω 0).R b) w)))) =
      𝔼 w : ι → α, ((bernoulli ρ h0 h1).pi ι).expect (fun b =>
        swapIndCorr (swapIterLive univ b) (swapIterFun F (swapIterLive univ b) w)) := by
    intro c₀ ω
    refine Finset.expect_congr rfl fun w _ => FinProb.expect_congr _ fun b => ?_
    have e : swapIterFun F (swapIterLive univ b)
        (swapIterZ (swapIterRun c₀ ω 0) (swapIterLive univ b) w) =
        swapIterFun F (swapIterLive univ b) w := by
      funext x
      unfold swapIterFun
      congr 1
      funext i
      by_cases hi : i ∈ swapIterLive univ b
      · simp [hi]
      · simp [hi, swapIterZ, swapIterRun, swapIterInit]
    show swapIndCorr (swapIterLive univ b)
        (swapIterFun F (swapIterLive univ b)
          (swapIterZ (swapIterRun c₀ ω 0) (swapIterLive univ b) w)) = _
    rw [e]
  simp_rw [h]
  rw [Fintype.expect_const, Fintype.expect_const]


private theorem si_restrExp_le_base [Nonempty α] (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (F : (ι → α) → ℂ) (A : Finset ι) (hF : SwapDependsOn A F) :
    swapRestrExp ρ h0 h1 F ≤ 𝔼 w : ι → α, ((bernoulli ρ h0 h1).pi ι).expect (fun b =>
      swapIndCorr (swapIterLive A b) (swapIterFun F (swapIterLive A b) w)) := by
  rw [si_restrExp_bw]
  refine Finset.expect_le_expect fun w _ => FinProb.expect_mono _ fun b => ?_
  have e : swapIterFun F (swapIterLive univ b) w = swapIterFun F (swapIterLive A b) w := by
    funext x
    unfold swapIterFun
    refine hF _ _ fun i hi => ?_
    by_cases hb : b i = true <;> simp [swapIterLive, hi, hb]
  rw [e]
  refine swapIndCorr_mono (fun i hi => ?_) (swapInd_iterFun_dep F _ w)
  simp only [swapIterLive, mem_filter] at hi ⊢
  exact ⟨mem_univ i, hi.2⟩


private theorem si_base_L [Nonempty α] {ε B : ℝ} (hB0 : 0 < B) (hε : 99 / 100 ≤ ε)
    (f : (ι → α) → ℂ) (hB : ∀ x, ‖f x‖ ≤ B) (hl2 : l2sq f ≤ 1)
    (hv : ε ^ 4 ≤ (val f f f f).re) (L : Finset ι) :
    (3 / 4) / B ≤ 𝔼 w : ι → α, swapIndCorr L (swapIterFun f L w) := by
  have hε4 : (99 / 100 : ℝ) ^ 4 ≤ ε ^ 4 := pow_le_pow_left₀ (by norm_num) hε 4
  obtain ⟨P, hP1, hP⟩ := swapNine f (c := 1 - ε ^ 4) (by norm_num at hε4; linarith) hl2
    (by linarith)
  have hPa : ∀ i, 𝔼 a : α, ‖P i a‖ ^ 2 ≤ 1 := fun i => (hP1 i).le
  have h88 : 88 / 100 ≤ 1 - 3 * (1 - ε ^ 4) := by norm_num at hε4; linarith

  have hsplit : 𝔼 x : ι → α, f x * star (∏ i, P i (x i)) =
      𝔼 w : ι → α, star (∏ i ∈ Lᶜ, P i (w i)) *
        𝔼 x : ι → α, swapIterFun f L w x * star (∏ i ∈ L, P i (x i)) := by
    rw [← expect_expect_piecewise L (fun x => f x * star (∏ i, P i (x i))),
      Finset.expect_comm]
    refine Finset.expect_congr rfl fun w _ => ?_
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun x _ => ?_
    have h1 : ∏ i, P i (L.piecewise x w i) = (∏ i ∈ L, P i (x i)) * ∏ i ∈ Lᶜ, P i (w i) := by
      rw [← Finset.prod_mul_prod_compl L]
      congr 1
      · exact Finset.prod_congr rfl fun i hi => by simp [hi]
      · exact Finset.prod_congr rfl fun i hi => by simp [mem_compl.1 hi]
    have h2 : f (L.piecewise x w) = swapIterFun f L w x := by
      unfold swapIterFun
      congr 1
    rw [h1, h2, star_mul']
    ring
  have hC0 : ∀ w, 0 ≤ swapIndCorr L (swapIterFun f L w) := fun w => swapIndCorr_nonneg _ _
  have hCB : ∀ w, swapIndCorr L (swapIterFun f L w) ≤ B := fun w =>
    swapIndCorr_le_bound _ _ hB0.le fun x => hB _
  have hQ : 𝔼 w : ι → α, ‖star (∏ i ∈ Lᶜ, P i (w i))‖ ^ 2 ≤ 1 := by
    have e : ∀ w : ι → α, ‖star (∏ i ∈ Lᶜ, P i (w i))‖ ^ 2 = ∏ i ∈ Lᶜ, ‖P i (w i)‖ ^ 2 := by
      intro w
      rw [norm_star, norm_prod, Finset.prod_pow]
    simp_rw [e]
    exact swapInd_expect_prod_sq_le P hPa Lᶜ
  have hle : 88 / 100 ≤ 𝔼 w : ι → α,
      ‖star (∏ i ∈ Lᶜ, P i (w i))‖ * swapIndCorr L (swapIterFun f L w) := by
    refine h88.trans (hP.trans ?_)
    rw [hsplit]
    refine (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le_expect fun w _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (le_swapIndCorr P hPa) (norm_nonneg _)
  have hcs := Finset.expect_mul_sq_le_sq_mul_sq univ (fun w : ι → α => ‖star (∏ i ∈ Lᶜ, P i (w i))‖)
    (fun w => swapIndCorr L (swapIterFun f L w))
  have hsq : 𝔼 w : ι → α, swapIndCorr L (swapIterFun f L w) ^ 2 ≤
      B * 𝔼 w : ι → α, swapIndCorr L (swapIterFun f L w) := by
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun w _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hCB w) (hC0 w)
  have hE0 : 0 ≤ 𝔼 w : ι → α, swapIndCorr L (swapIterFun f L w) ^ 2 :=
    Finset.expect_nonneg fun w _ => sq_nonneg _
  have h1 : (88 / 100 : ℝ) ^ 2 ≤ B * 𝔼 w : ι → α, swapIndCorr L (swapIterFun f L w) := by
    calc (88 / 100 : ℝ) ^ 2 ≤ (𝔼 w : ι → α,
          ‖star (∏ i ∈ Lᶜ, P i (w i))‖ * swapIndCorr L (swapIterFun f L w)) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hle 2
      _ ≤ (𝔼 w : ι → α, ‖star (∏ i ∈ Lᶜ, P i (w i))‖ ^ 2) *
          𝔼 w : ι → α, swapIndCorr L (swapIterFun f L w) ^ 2 := hcs
      _ ≤ 1 * 𝔼 w : ι → α, swapIndCorr L (swapIterFun f L w) ^ 2 :=
          mul_le_mul_of_nonneg_right hQ hE0
      _ ≤ _ := by rw [one_mul]; exact hsq
  rw [div_le_iff₀ hB0]
  nlinarith


theorem swap_base_case {ε B : ℝ} (hB0 : 0 < B) (hε : 99 / 100 ≤ ε) [Nonempty α] (ρ : ℝ)
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (f : (ι → α) → ℂ) (hB : ∀ x, ‖f x‖ ≤ B) (hl2 : l2sq f ≤ 1)
    (hv : ε ^ 4 ≤ (val f f f f).re) :
    (3 / 4) / B ≤ swapRestrExp ρ h0 h1 f := by
  rw [si_restrExp_bw, swapInd_expect_comm]
  exact FinProb.const_le_expect _ fun b => si_base_L hB0 hε f hB hl2 hv _

private theorem si_c_pos : 0 < swapC := by unfold swapC; norm_num

private theorem si_c_le_one : swapC ≤ 1 := by unfold swapC; norm_num

private theorem si_θ_pos : 0 < swapTheta := by unfold swapTheta; norm_num

private theorem si_θ_le : swapTheta ≤ 1 := by unfold swapTheta; norm_num

private theorem si_γ_pos {ε : ℝ} (hε : 0 < ε) : 0 < swapGamma ε := by
  unfold swapGamma
  have := si_c_pos
  positivity

private theorem si_γ_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) : swapGamma ε ≤ 1 := by
  unfold swapGamma swapC
  have h8 : ε ^ 8 ≤ 1 := pow_le_one₀ hε0.le hε1
  calc (1 / 10 ^ 13 : ℝ) ^ 2 * ε ^ 8 ≤ (1 / 10 ^ 13) ^ 2 * 1 := by gcongr
    _ ≤ 1 := by norm_num

private theorem si_γ_lt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) : swapGamma ε < ε ^ 2 := by
  unfold swapGamma swapC
  have h8 : ε ^ 8 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
  have h2 : 0 < ε ^ 2 := by positivity
  calc (1 / 10 ^ 13 : ℝ) ^ 2 * ε ^ 8 ≤ (1 / 10 ^ 13) ^ 2 * ε ^ 2 := by gcongr
    _ < ε ^ 2 := by nlinarith

private theorem si_T_ge (ε : ℝ) : 8 / swapGamma ε ^ 2 ≤ (swapT ε : ℝ) := Nat.le_ceil _

private theorem si_T_pos {ε : ℝ} (hε0 : 0 < ε) : 0 < swapT ε := by
  have h : (0 : ℝ) < 8 / swapGamma ε ^ 2 := by
    have := si_γ_pos hε0
    positivity
  exact_mod_cast h.trans_le (si_T_ge ε)

private theorem si_t_small {ε : ℝ} (hε0 : 0 < ε) {t : ℕ} (ht : t < swapT ε) :
    (t : ℝ) * (swapC ^ 4 * ε ^ 16) ≤ 9 := by
  have h := Nat.lt_ceil.1 ht
  have hγ := si_γ_pos hε0
  have e : swapGamma ε ^ 2 = swapC ^ 4 * ε ^ 16 := by unfold swapGamma; ring
  rw [lt_div_iff₀ (by positivity), e] at h
  linarith

private theorem si_X_eq {ε : ℝ} (hε : 0 < ε) :
    swapGamma ε ^ 2 / (18 * (swapTheta * ε ^ 5)⁻¹) = swapX ε := by
  unfold swapX
  have := si_θ_pos
  field_simp

private theorem si_X_pos {ε : ℝ} (hε0 : 0 < ε) : 0 < swapX ε := by
  unfold swapX
  have := si_γ_pos hε0
  have := si_θ_pos
  positivity

private theorem si_X_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) : swapX ε ≤ 1 := by
  unfold swapX
  have hγ0 := si_γ_pos hε0
  have hγ2 : swapGamma ε ^ 2 ≤ 1 := pow_le_one₀ hγ0.le (si_γ_le hε0 hε1)
  have h5 : ε ^ 5 ≤ 1 := pow_le_one₀ hε0.le hε1
  have hθ0 := si_θ_pos
  have hθ := si_θ_le
  calc swapGamma ε ^ 2 * swapTheta * ε ^ 5 / 18 ≤ 1 * 1 * 1 / 18 := by gcongr
    _ ≤ 1 := by norm_num

private theorem si_XT_pos {ε : ℝ} (hε0 : 0 < ε) : 0 < swapX ε ^ swapT ε :=
  pow_pos (si_X_pos hε0) _

private theorem si_XT_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) : swapX ε ^ swapT ε ≤ 1 :=
  pow_le_one₀ (si_X_pos hε0).le (si_X_le hε0 hε1)

private theorem si_eps_ge {ε : ℝ} (hε0 : 0 < ε) : ε ≤ swapEpsNext ε := by
  unfold swapEpsNext
  have := si_θ_pos
  have : 0 ≤ swapTheta * ε ^ 4 / 4 := by positivity
  linarith

private theorem si_eps_sq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    swapEpsNext ε ^ 2 ≤ ε ^ 2 + swapTheta * ε ^ 5 := by
  unfold swapEpsNext swapTheta
  have h8 : ε ^ 8 ≤ ε ^ 5 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
  have h5 : 0 ≤ ε ^ 5 := by positivity
  have e : (ε + 2 / 10 ^ 12 * ε ^ 4 / 4) ^ 2 =
      ε ^ 2 + 2 / 10 ^ 12 * ε ^ 5 / 2 + (2 / 10 ^ 12) ^ 2 * ε ^ 8 / 16 := by ring
  rw [e]
  nlinarith

private theorem si_eps_le_99 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 99 / 100) :
    swapEpsNext ε ^ 2 ≤ 99 / 100 := by
  have h4 : ε ^ 4 ≤ 1 := pow_le_one₀ hε0.le (by linarith)
  have hle : swapEpsNext ε ≤ 99 / 100 + 1 / 10 ^ 12 := by
    unfold swapEpsNext swapTheta
    nlinarith
  have h0 : 0 ≤ swapEpsNext ε := (hε0.le).trans (si_eps_ge hε0)
  nlinarith

private theorem si_eps_le_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 99 / 100) : swapEpsNext ε ≤ 1 := by
  have h4 : ε ^ 4 ≤ 1 := pow_le_one₀ hε0.le (by linarith)
  unfold swapEpsNext swapTheta
  nlinarith

private theorem si_NV0 {ε : ℝ} (hε0 : 0 < ε) (f : (ι → α) → ℂ) (hl2 : l2sq f ≤ 1)
    (hv : ε ^ 4 ≤ (val f f f f).re) (c₀ : SwapCoins ι α) {K : ℕ}
    (ω : Fin K → SwapCoins ι α) : ε ^ 2 ≤ swapIterNV f (swapIterRun c₀ ω 0) := by
  unfold swapIterNV
  rw [swapInd_F_init]
  have hv2 := swapInd_v2 hε0 f hv
  have hL := swapInd_l2 hε0 f hv
  have hLpos : 0 < l2sq f := lt_of_lt_of_le (by positivity) hL
  rw [le_div_iff₀ hLpos]
  have : ε ^ 2 * l2sq f ≤ ε ^ 2 := by
    have := sq_nonneg ε
    nlinarith
  linarith


private def SiClaim (ε B ρ₀ δ : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] (ι : Type) [Fintype ι]
    [DecidableEq ι] (f : (ι → α) → ℂ), (∀ x, ‖f x‖ ≤ B) → l2sq f ≤ 1 →
    ε ^ 4 ≤ (val f f f f).re →
    ∀ (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1), ρ ≤ ρ₀ → δ ≤ swapRestrExp ρ h0 h1 f


private theorem si_sqrt_bounds {ε B L : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hεB : ε ≤ B)
    (hL : swapX ε ^ swapT ε * ε ^ 2 ≤ L) :
    ε * swapX ε ^ swapT ε ≤ Real.sqrt L ∧ ε * Real.sqrt (swapX ε ^ swapT ε) ≤ Real.sqrt L ∧
      27 * B / (swapC ^ 7 * ε ^ 28 * Real.sqrt L) ≤ swapBNext ε B ∧
      B / Real.sqrt L ≤ swapBNext ε B := by
  have hx0 := si_XT_pos hε0
  have hx1 := si_XT_le hε0 hε1
  have hc0 := si_c_pos
  have hc1 := si_c_le_one
  have hB0 : 0 < B := hε0.trans_le hεB
  have hsx : swapX ε ^ swapT ε ≤ Real.sqrt (swapX ε ^ swapT ε) := by
    have h1 := Real.mul_self_sqrt hx0.le
    have h2 : Real.sqrt (swapX ε ^ swapT ε) ≤ 1 := Real.sqrt_le_one.2 hx1
    have h3 := Real.sqrt_nonneg (swapX ε ^ swapT ε)
    nlinarith
  have h2 : ε * Real.sqrt (swapX ε ^ swapT ε) ≤ Real.sqrt L := by
    have e : ε * Real.sqrt (swapX ε ^ swapT ε) = Real.sqrt (swapX ε ^ swapT ε * ε ^ 2) := by
      rw [Real.sqrt_mul hx0.le, Real.sqrt_sq hε0.le, mul_comm]
    rw [e]
    exact Real.sqrt_le_sqrt hL
  have hsx0 : 0 < Real.sqrt (swapX ε ^ swapT ε) := Real.sqrt_pos.2 hx0
  have hs0 : 0 < Real.sqrt L := lt_of_lt_of_le (by positivity) h2
  have hden : swapC ^ 7 * ε ^ 29 * Real.sqrt (swapX ε ^ swapT ε) ≤
      swapC ^ 7 * ε ^ 28 * Real.sqrt L := by
    calc swapC ^ 7 * ε ^ 29 * Real.sqrt (swapX ε ^ swapT ε) =
        swapC ^ 7 * ε ^ 28 * (ε * Real.sqrt (swapX ε ^ swapT ε)) := by ring
      _ ≤ swapC ^ 7 * ε ^ 28 * Real.sqrt L := by gcongr
  refine ⟨?_, h2, ?_, ?_⟩
  · calc ε * swapX ε ^ swapT ε ≤ ε * Real.sqrt (swapX ε ^ swapT ε) := by gcongr
      _ ≤ Real.sqrt L := h2
  · unfold swapBNext
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  · have hc7 : swapC ^ 7 * ε ^ 28 ≤ 1 := by
      have : swapC ^ 7 ≤ 1 := pow_le_one₀ hc0.le hc1
      have : ε ^ 28 ≤ 1 := pow_le_one₀ hε0.le hε1
      nlinarith [pow_pos hc0 7, pow_pos hε0 28]
    unfold swapBNext
    calc B / Real.sqrt L = 27 * B / (27 * Real.sqrt L) := by field_simp
      _ ≤ 27 * B / (swapC ^ 7 * ε ^ 29 * Real.sqrt (swapX ε ^ swapT ε)) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) (hden.trans ?_)
          have : 0 ≤ Real.sqrt L := hs0.le
          nlinarith


private theorem si_value_R [Nonempty α] {ε B ρ₁ δ' : ℝ} (hε0 : 0 < ε) (hε1 : ε < 99 / 100)
    (hεB : ε ≤ B) (hδ' : 0 < δ') (hIH : SiClaim (swapEpsNext ε) (swapBNext ε B) ρ₁ δ')
    (f : (ι → α) → ℂ) (hB : ∀ x, ‖f x‖ ≤ B) (st : SwapIterState ι α)
    (hNV : swapEpsNext ε ^ 2 ≤ swapIterNV f st)
    (hL : swapX ε ^ swapT ε * ε ^ 2 ≤ l2sq (swapIterF f st))
    (ρ' : ℝ) (h0' : 0 ≤ ρ') (h1' : ρ' ≤ 1) (hρ' : ρ' ≤ ρ₁) :
    swapC ^ 9 * ε ^ 39 * swapX ε ^ swapT ε * δ' / (162 * B) ≤
      𝔼 w : ι → α, ((bernoulli ρ' h0' h1').pi ι).expect (fun b =>
        swapIndCorr (swapIterLive st.R b)
          (swapIterFun f (swapIterLive st.R b) (swapIterZ st (swapIterLive st.R b) w))) := by
  have hε1' : ε ≤ 1 := by linarith
  have hB0 : 0 < B := hε0.trans_le hεB
  obtain ⟨hsL, -, -, hBf⟩ := si_sqrt_bounds hε0 hε1' hεB hL
  have hx0 := si_XT_pos hε0
  have hLpos : 0 < l2sq (swapIterF f st) := lt_of_lt_of_le (by positivity) hL
  set F := swapIterF f st with hF
  set s := Real.sqrt (l2sq F) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hLpos
  have hss : s ^ 2 = l2sq F := Real.sq_sqrt hLpos.le
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0.ne'
  set g : (ι → α) → ℂ := fun x => (s : ℂ)⁻¹ * F x with hg
  have hFg : ∀ x, F x = (s : ℂ) * g x := fun x => by
    rw [hg]
    field_simp
  have hnk : ‖((s : ℂ)⁻¹)‖ = s⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hs0.le]

  have hgB : ∀ x, ‖g x‖ ≤ swapBNext ε B := by
    intro x
    rw [hg, norm_mul, hnk]
    calc s⁻¹ * ‖F x‖ ≤ s⁻¹ * B := mul_le_mul_of_nonneg_left (hB _) (by positivity)
      _ = B / s := by ring
      _ ≤ swapBNext ε B := hBf
  have hgl : l2sq g = 1 := by
    rw [hg, swapInd_l2sq_smul, hnk, inv_pow, hss, inv_mul_cancel₀ hLpos.ne']
  have hgv : swapEpsNext ε ^ 4 ≤ (val g g g g).re := by
    rw [hg, swapInd_val_smul, Complex.re_ofReal_mul, hnk]
    have hNV2 : (swapEpsNext ε ^ 2) ^ 2 ≤ (val F F F F).re / l2sq F ^ 2 := by
      rw [← swapInd_NV_sq]
      exact pow_le_pow_left₀ (by positivity) hNV 2
    have e : s⁻¹ ^ 4 = (l2sq F ^ 2)⁻¹ := by rw [← hss]; ring
    rw [e, ← div_eq_inv_mul]
    calc swapEpsNext ε ^ 4 = (swapEpsNext ε ^ 2) ^ 2 := by ring
      _ ≤ _ := hNV2
  have hgdep : SwapDependsOn st.R g := fun x y h => by
    simp only [hg]
    congr 1
    exact swapInd_F_dep f st x y h
  have hIHg := hIH α ι g hgB hgl.le hgv ρ' h0' h1' hρ'
  have hbase := si_restrExp_le_base ρ' h0' h1' g st.R hgdep

  have hX : s * δ' ≤ 𝔼 w : ι → α, ((bernoulli ρ' h0' h1').pi ι).expect (fun b =>
      swapIndCorr (swapIterLive st.R b)
        (swapIterFun f (swapIterLive st.R b) (swapIterZ st (swapIterLive st.R b) w))) := by
    calc s * δ' ≤ s * 𝔼 w : ι → α, ((bernoulli ρ' h0' h1').pi ι).expect (fun b =>
          swapIndCorr (swapIterLive st.R b) (swapIterFun g (swapIterLive st.R b) w)) :=
          mul_le_mul_of_nonneg_left (hIHg.trans hbase) hs0.le
      _ = 𝔼 w : ι → α, ((bernoulli ρ' h0' h1').pi ι).expect (fun b =>
          s * swapIndCorr (swapIterLive st.R b) (swapIterFun g (swapIterLive st.R b) w)) := by
          rw [Finset.mul_expect]
          refine Finset.expect_congr rfl fun w _ => ?_
          rw [FinProb.expect_const_mul]
      _ ≤ _ := by
          refine Finset.expect_le_expect fun w _ => FinProb.expect_mono _ fun b => ?_
          rw [swapInd_fun_Z f st (swapIterLive st.R b) (filter_subset _ _) w, ← hF]
          have e : swapIterFun F (swapIterLive st.R b) w =
              fun x => (s : ℂ) * swapIterFun g (swapIterLive st.R b) w x := by
            funext x
            unfold swapIterFun
            rw [hFg]
          rw [e]
          exact swapIndCorr_mul _ _ hs0
  refine le_trans ?_ hX
  have hc0 := si_c_pos
  have hcε : swapC ^ 9 * ε ^ 38 ≤ 162 * B := by
    have h1 : swapC ^ 9 ≤ 1 := pow_le_one₀ hc0.le si_c_le_one
    have h2 : ε ^ 37 ≤ 1 := pow_le_one₀ hε0.le hε1'
    have h3 : ε ^ 38 ≤ ε := by
      calc ε ^ 38 = ε ^ 37 * ε := by ring
        _ ≤ 1 * ε := by gcongr
        _ = ε := one_mul ε
    have h4 : swapC ^ 9 * ε ^ 38 ≤ 1 * ε := mul_le_mul h1 h3 (by positivity) zero_le_one
    linarith
  rw [div_le_iff₀ (by positivity)]
  calc swapC ^ 9 * ε ^ 39 * swapX ε ^ swapT ε * δ' =
      (swapC ^ 9 * ε ^ 38) * (ε * swapX ε ^ swapT ε) * δ' := by ring
    _ ≤ (162 * B) * s * δ' := by gcongr
    _ = s * δ' * (162 * B) := by ring


private theorem si_value_H [Nonempty α] {ε B ρ₁ δ' : ℝ} (hε0 : 0 < ε) (hε1 : ε < 99 / 100)
    (hεB : ε ≤ B) (hδ' : 0 < δ') (hIH : SiClaim (swapEpsNext ε) (swapBNext ε B) ρ₁ δ')
    (f : (ι → α) → ℂ) (st : SwapIterState ι α)
    (A A' : Finset ι) (hAA : ∀ i ∈ A, i ∉ A') (hAR : A ⊆ st.R)
    (hRAA : ∀ i ∈ st.R, i ∈ A ∨ i ∈ A')
    (hL : swapX ε ^ swapT ε * ε ^ 2 ≤ l2sq (swapIterF f st))
    (hNV : ε ^ 2 - swapTheta * ε ^ 5 ≤ swapIterNV f st)
    (u v : (ι → α) → ℂ) (η : ℂ) (hu1 : l2sq u = 1)
    (hub : ∀ x, ‖u x‖ ≤ 27 * B / (swapC ^ 7 * ε ^ 28 * Real.sqrt (l2sq (swapIterF f st))))
    (hvb : ∀ x, ‖v x‖ ≤ 27 * B / (swapC ^ 7 * ε ^ 28 * Real.sqrt (l2sq (swapIterF f st))))
    (hη : swapC ^ 2 * ε ^ 9 / 6 ≤ ‖η‖) (hudep : SwapDependsOn A u) (hvdep : SwapDependsOn A' v)
    (huval : (1 + ε ^ 2 / 10 ^ 11) * ((val (swapIterF f st) (swapIterF f st) (swapIterF f st)
      (swapIterF f st)).re / l2sq (swapIterF f st) ^ 2) ≤ (val u u u u).re)
    (hid : ∀ I : Finset ι, I ⊆ A → ∀ (z : ι → α) (P : (ι → α) → ℂ), SwapDependsOn (A \ I) P →
      uinner (fun x => swapIterF f st (swapFixAt I z x)) (fun x => P x * v x) =
        η * (Real.sqrt (l2sq (swapIterF f st)) : ℂ) * uinner (fun x => u (swapFixAt I z x)) P)
    (ρ' : ℝ) (h0' : 0 ≤ ρ') (h1' : ρ' ≤ 1) (hρ' : ρ' ≤ ρ₁) :
    swapC ^ 9 * ε ^ 39 * swapX ε ^ swapT ε * δ' / (162 * B) ≤
      𝔼 w : ι → α, ((bernoulli ρ' h0' h1').pi ι).expect (fun b =>
        swapIndCorr (swapIterLive A b)
          (swapIterFun f (swapIterLive A b) (swapIterZ st (swapIterLive A b) w))) := by
  have hε1' : ε ≤ 1 := by linarith
  have hB0 : 0 < B := hε0.trans_le hεB
  obtain ⟨-, -, hBnd, -⟩ := si_sqrt_bounds hε0 hε1' hεB hL
  have hx0 := si_XT_pos hε0
  have hc0 := si_c_pos
  have hLpos : 0 < l2sq (swapIterF f st) := lt_of_lt_of_le (by positivity) hL
  set F := swapIterF f st with hF
  set s := Real.sqrt (l2sq F) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hLpos
  have hss : s * s = l2sq F := Real.mul_self_sqrt hLpos.le
  set Bd := 27 * B / (swapC ^ 7 * ε ^ 28 * s) with hBd
  have hBd0 : 0 < Bd := by positivity

  have huv : swapEpsNext ε ^ 4 ≤ (val u u u u).re := by
    have hθ := si_θ_pos
    have hm := swapInd_mr32 hε0 hε1'
    have e1 : swapEpsNext ε = ε + 2 / 10 ^ 12 * ε ^ 4 / 4 := by unfold swapEpsNext swapTheta; rfl
    have hNV0 : 0 ≤ ε ^ 2 - 2 / 10 ^ 12 * ε ^ 5 := by
      have : ε ^ 5 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hε1' (by norm_num)
      nlinarith
    have hNV' : ε ^ 2 - 2 / 10 ^ 12 * ε ^ 5 ≤ swapIterNV f st := by
      have : swapTheta = 2 / 10 ^ 12 := rfl
      rw [← this]
      exact hNV
    have hsq : (ε ^ 2 - 2 / 10 ^ 12 * ε ^ 5) ^ 2 ≤
        (val F F F F).re / l2sq F ^ 2 := by
      rw [← swapInd_NV_sq]
      exact pow_le_pow_left₀ hNV0 hNV' 2
    rw [e1]
    refine hm.trans (le_trans ?_ huval)
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hIHu := hIH α ι u (fun x => (hub x).trans hBnd) hu1.le huv ρ' h0' h1' hρ'
  have hbase := si_restrExp_le_base ρ' h0' h1' u A hudep

  have hFdep : ∀ x y : ι → α, (∀ i ∈ A, x i = y i) → (∀ i ∈ A', x i = y i) → F x = F y :=
    fun x y h h' => swapInd_F_dep f st x y fun i hi => by
      rcases hRAA i hi with hA | hA'
      · exact h i hA
      · exact h' i hA'
  have htr : ∀ b : ι → Bool,
      ‖η * (s : ℂ)‖ * 𝔼 w : ι → α, swapIndCorr (swapIterLive A b)
          (swapIterFun u (swapIterLive A b) w) ≤
        Bd * 𝔼 w : ι → α, swapIndCorr (swapIterLive A b)
          (swapIterFun f (swapIterLive A b) (swapIterZ st (swapIterLive A b) w)) := by
    intro b
    have hLA : swapIterLive A b ⊆ A := filter_subset _ _
    have hX : ∀ w : ι → α, swapIterFun f (swapIterLive A b) (swapIterZ st (swapIterLive A b) w) =
        swapIterFun F (swapIterLive A b) w := fun w => by
      rw [swapInd_fun_Z f st (swapIterLive A b) (hLA.trans hAR) w, ← hF]
    simp_rw [hX]
    exact swapInd_transfer A A' hAA F u v (η * (s : ℂ)) hBd0.le hvb hvdep hudep hFdep hid _ hLA
  have hnk : ‖η * (s : ℂ)‖ = ‖η‖ * s := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]

  have hmain : ‖η‖ * s * δ' ≤ Bd * 𝔼 w : ι → α, ((bernoulli ρ' h0' h1').pi ι).expect (fun b =>
      swapIndCorr (swapIterLive A b)
        (swapIterFun f (swapIterLive A b) (swapIterZ st (swapIterLive A b) w))) := by
    have hns : 0 ≤ ‖η‖ * s := by positivity
    calc ‖η‖ * s * δ' ≤ ‖η‖ * s * 𝔼 w : ι → α, ((bernoulli ρ' h0' h1').pi ι).expect (fun b =>
          swapIndCorr (swapIterLive A b) (swapIterFun u (swapIterLive A b) w)) :=
          mul_le_mul_of_nonneg_left (hIHu.trans hbase) hns
      _ = ((bernoulli ρ' h0' h1').pi ι).expect (fun b => ‖η * (s : ℂ)‖ *
          𝔼 w : ι → α, swapIndCorr (swapIterLive A b) (swapIterFun u (swapIterLive A b) w)) := by
          rw [swapInd_expect_comm, FinProb.expect_const_mul, hnk]
      _ ≤ ((bernoulli ρ' h0' h1').pi ι).expect (fun b => Bd *
          𝔼 w : ι → α, swapIndCorr (swapIterLive A b)
            (swapIterFun f (swapIterLive A b) (swapIterZ st (swapIterLive A b) w))) :=
          FinProb.expect_mono _ htr
      _ = _ := by rw [FinProb.expect_const_mul, swapInd_expect_comm]

  have hkey : swapC ^ 9 * ε ^ 39 * swapX ε ^ swapT ε * δ' / (162 * B) * Bd ≤ ‖η‖ * s * δ' := by
    have e : swapC ^ 9 * ε ^ 39 * swapX ε ^ swapT ε * δ' / (162 * B) * Bd =
        swapC ^ 2 * ε ^ 9 / 6 * δ' * (ε ^ 2 * swapX ε ^ swapT ε / s) := by
      rw [hBd]
      field_simp
      ring
    have h2 : ε ^ 2 * swapX ε ^ swapT ε / s ≤ s := by
      rw [div_le_iff₀ hs0, hss]
      linarith
    rw [e]
    calc swapC ^ 2 * ε ^ 9 / 6 * δ' * (ε ^ 2 * swapX ε ^ swapT ε / s) ≤
        swapC ^ 2 * ε ^ 9 / 6 * δ' * s := by gcongr
      _ ≤ ‖η‖ * δ' * s := by gcongr
      _ = ‖η‖ * s * δ' := by ring
  have := hkey.trans hmain
  rw [mul_comm _ Bd] at this
  exact le_of_mul_le_mul_left this hBd0


private def siItem1 (c ε B : ℝ) (R S : Finset ι) (f : (ι → α) → ℂ) : Prop :=
  ∃ (g h : (ι → α) → ℂ) (η : ℂ),
    l2sq g = 1 ∧ l2sq h = 1 ∧
    (∀ x, ‖g x‖ ≤ 27 * B / (c ^ 7 * ε ^ 28 * Real.sqrt (l2sq f))) ∧
    (∀ x, ‖h x‖ ≤ 27 * B / (c ^ 7 * ε ^ 28 * Real.sqrt (l2sq f))) ∧
    c ^ 2 * ε ^ 9 / 6 ≤ ‖η‖ ∧
    (SwapDependsOn S g ∧ SwapDependsOn (R \ S) h ∧
      (1 + ε ^ 2 / 10 ^ 11) * ((val f f f f).re / l2sq f ^ 2) ≤ (val g g g g).re ∧
      ∀ (I : Finset ι), I ⊆ S → ∀ (z : ι → α) (P : (ι → α) → ℂ), SwapDependsOn (S \ I) P →
        uinner (fun x => f (swapFixAt I z x)) (fun x => P x * h x) =
          η * (Real.sqrt (l2sq f) : ℂ) * uinner (fun x => g (swapFixAt I z x)) P)


private def siItem2 (c ε B : ℝ) (R S : Finset ι) (f : (ι → α) → ℂ) : Prop :=
  ∃ (g h : (ι → α) → ℂ) (η : ℂ),
    l2sq g = 1 ∧ l2sq h = 1 ∧
    (∀ x, ‖g x‖ ≤ 27 * B / (c ^ 7 * ε ^ 28 * Real.sqrt (l2sq f))) ∧
    (∀ x, ‖h x‖ ≤ 27 * B / (c ^ 7 * ε ^ 28 * Real.sqrt (l2sq f))) ∧
    c ^ 2 * ε ^ 9 / 6 ≤ ‖η‖ ∧
    (SwapDependsOn S g ∧ SwapDependsOn (R \ S) h ∧
      (1 + ε ^ 2 / 10 ^ 11) * ((val f f f f).re / l2sq f ^ 2) ≤ (val h h h h).re ∧
      ∀ (I : Finset ι), I ⊆ R \ S → ∀ (z : ι → α) (P : (ι → α) → ℂ),
        SwapDependsOn ((R \ S) \ I) P →
        uinner (fun x => f (swapFixAt I z x)) (fun x => g x * P x) =
          η * (Real.sqrt (l2sq f) : ℂ) * uinner (fun x => h (swapFixAt I z x)) P)

omit [DecidableEq α] in

private theorem si_out_split {c ε B : ℝ} {R S : Finset ι} {f : (ι → α) → ℂ}
    (h : SwapSvdIncOut c ε B R S f) : siItem1 c ε B R S f ∨ siItem2 c ε B R S f := by
  obtain ⟨g, h, η, h1, h2, h3, h4, h5, h6 | h6⟩ := h
  · exact Or.inl ⟨g, h, η, h1, h2, h3, h4, h5, h6⟩
  · exact Or.inr ⟨g, h, η, h1, h2, h3, h4, h5, h6⟩


private def siClR (ε : ℝ) (f : (ι → α) → ℂ) (t : ℕ) (c₀ : SwapCoins ι α)
    (ω : Fin (swapT ε) → SwapCoins ι α) : Prop :=
  swapEpsNext ε ^ 2 ≤ swapIterNV f (swapIterRun c₀ ω t) ∧
    swapX ε ^ swapT ε * ε ^ 2 ≤ l2sq (swapIterF f (swapIterRun c₀ ω t))


private def siClH1 (ε B : ℝ) (f : (ι → α) → ℂ) (t : ℕ) (c₀ : SwapCoins ι α)
    (ω : Fin (swapT ε) → SwapCoins ι α) : Prop :=
  t < swapT ε ∧ swapX ε ^ swapT ε * ε ^ 2 ≤ l2sq (swapIterF f (swapIterRun c₀ ω t)) ∧
    ε ^ 2 - swapTheta * ε ^ 5 ≤ swapIterNV f (swapIterRun c₀ ω t) ∧
    siItem1 swapC ε B (swapIterRun c₀ ω t).R (swapIterRun c₀ ω t).S
      (swapIterF f (swapIterRun c₀ ω t))


private def siClH2 (ε B : ℝ) (f : (ι → α) → ℂ) (t : ℕ) (c₀ : SwapCoins ι α)
    (ω : Fin (swapT ε) → SwapCoins ι α) : Prop :=
  t < swapT ε ∧ swapX ε ^ swapT ε * ε ^ 2 ≤ l2sq (swapIterF f (swapIterRun c₀ ω t)) ∧
    ε ^ 2 - swapTheta * ε ^ 5 ≤ swapIterNV f (swapIterRun c₀ ω t) ∧
    siItem2 swapC ε B (swapIterRun c₀ ω t).R (swapIterRun c₀ ω t).S
      (swapIterF f (swapIterRun c₀ ω t))


private theorem si_cover {ε B : ℝ} (hε0 : 0 < ε) (hε1 : ε < 99 / 100) (f : (ι → α) → ℂ)
    (hB : ∀ x, ‖f x‖ ≤ B) (hl2 : l2sq f ≤ 1) (hv : ε ^ 4 ≤ (val f f f f).re)
    (c₀ : SwapCoins ι α) (ω : Fin (swapT ε) → SwapCoins ι α)
    (hO : swapIterOutcome swapTheta ε (swapGamma ε) (swapT ε) swapSvdChoice f c₀ ω) :
    ∃ k ∈ range (swapT ε), siClR ε f (k + 1) c₀ ω ∨ siClH1 ε B f (k + 1) c₀ ω ∨
      siClH2 ε B f (k + 1) c₀ ω := by
  have hε1' : ε ≤ 1 := by linarith
  have hNV0 := si_NV0 hε0 f hl2 hv c₀ ω
  have hL2 := swapInd_l2 hε0 f hv
  have hx := si_X_eq hε0
  have hx0 := si_X_pos hε0
  have hx1 := si_X_le hε0 hε1'
  have hTpos := si_T_pos hε0
  have hθ := si_θ_pos
  rcases hO with ⟨hτ, hNVT, hnorm⟩ | ⟨hτ1, hτT, hstop, hNVτ, hnorm⟩
  · refine ⟨swapT ε - 1, mem_range.2 (by omega), Or.inl ?_⟩
    have e : swapT ε - 1 + 1 = swapT ε := by omega
    rw [e]
    refine ⟨(si_eps_sq hε0 hε1').trans (by linarith), ?_⟩
    have h := hnorm (swapT ε) le_rfl
    rw [hx] at h
    calc swapX ε ^ swapT ε * ε ^ 2 ≤ swapX ε ^ swapT ε * l2sq f :=
          mul_le_mul_of_nonneg_left hL2 (pow_nonneg hx0.le _)
      _ ≤ _ := h
  · obtain ⟨τ, hτd⟩ : ∃ τ, τ = swapIterTau (swapGamma ε) (swapT ε) swapSvdChoice f c₀ ω :=
      ⟨_, rfl⟩
    rw [← hτd] at hτ1 hτT hstop hNVτ hnorm
    refine ⟨τ - 1, mem_range.2 (by omega), ?_⟩
    have e : τ - 1 + 1 = τ := by omega
    rw [e]
    have hLτ : swapX ε ^ swapT ε * ε ^ 2 ≤ l2sq (swapIterF f (swapIterRun c₀ ω τ)) := by
      have h := hnorm τ le_rfl
      rw [hx] at h
      calc swapX ε ^ swapT ε * ε ^ 2 ≤ swapX ε ^ τ * l2sq f :=
            mul_le_mul (pow_le_pow_of_le_one hx0.le hx1 hτT.le) hL2 (by positivity)
              (pow_nonneg hx0.le _)
        _ ≤ _ := h
    by_cases hR : swapEpsNext ε ^ 2 ≤ swapIterNV f (swapIterRun c₀ ω τ)
    · exact Or.inl ⟨hR, hLτ⟩
    right
    have hNVτ' : ε ^ 2 - swapTheta * ε ^ 5 ≤ swapIterNV f (swapIterRun c₀ ω τ) := by linarith
    have hnv : ε ^ 2 / 2 ≤ swapIterNV f (swapIterRun c₀ ω τ) := by
      have : swapTheta * ε ^ 5 ≤ ε ^ 2 / 2 := by
        have h5 : ε ^ 5 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hε1' (by norm_num)
        unfold swapTheta
        nlinarith [pow_pos hε0 5]
      linarith
    have hnv' : swapIterNV f (swapIterRun c₀ ω τ) ≤ 99 / 100 :=
      (le_of_not_ge hR).trans (si_eps_le_99 hε0 hε1)
    have hout := swap_svdinc (c := swapC) (ε := ε) (B := B) si_c_pos (by unfold swapC; rfl) hε0
      hε1' (swapIterF f (swapIterRun c₀ ω τ)) (swapIterRun c₀ ω τ).S (swapIterRun c₀ ω τ).R
      (swapIterRun_S_subset c₀ ω τ) (swapInd_F_dep f _) (fun x => hB _)
      (swapSvdChoice (swapIterRun c₀ ω τ).S (swapIterF f (swapIterRun c₀ ω τ))) τ
      (si_t_small hε0 hτT) hstop.le hnv hnv'
    rcases si_out_split hout with h1 | h2
    · exact Or.inl ⟨hτT, hLτ, hNVτ', h1⟩
    · exact Or.inr ⟨hτT, hLτ, hNVτ', h2⟩

open scoped Classical in


private theorem si_ind_le {ε B : ℝ} (hε0 : 0 < ε) (hε1 : ε < 99 / 100) (f : (ι → α) → ℂ)
    (hB : ∀ x, ‖f x‖ ≤ B) (hl2 : l2sq f ≤ 1) (hv : ε ^ 4 ≤ (val f f f f).re)
    (c₀ : SwapCoins ι α) (ω : Fin (swapT ε) → SwapCoins ι α) :
    (if swapIterOutcome swapTheta ε (swapGamma ε) (swapT ε) swapSvdChoice f c₀ ω then (1 : ℝ)
      else 0) ≤ ∑ k ∈ range (swapT ε),
        ((if siClR ε f (k + 1) c₀ ω then (1 : ℝ) else 0) +
          (if siClH1 ε B f (k + 1) c₀ ω then (1 : ℝ) else 0) +
          (if siClH2 ε B f (k + 1) c₀ ω then (1 : ℝ) else 0)) := by
  have hnn : ∀ k ∈ range (swapT ε), (0 : ℝ) ≤
      (if siClR ε f (k + 1) c₀ ω then (1 : ℝ) else 0) +
        (if siClH1 ε B f (k + 1) c₀ ω then (1 : ℝ) else 0) +
        (if siClH2 ε B f (k + 1) c₀ ω then (1 : ℝ) else 0) := fun k _ => by
    split_ifs <;> norm_num
  split_ifs with hO
  · obtain ⟨k, hk, hc⟩ := si_cover hε0 hε1 f hB hl2 hv c₀ ω hO
    refine le_trans ?_ (Finset.single_le_sum hnn hk)
    rcases hc with h | h | h <;> simp only [h, ite_true] <;> split_ifs <;> norm_num
  · exact Finset.sum_nonneg hnn


private theorem si_density {ε ρ ρ₁ : ℝ} (h0 : 0 ≤ ρ) (hρ : ρ ≤ swapRhoNext ε ρ₁) {t : ℕ}
    (ht : t ≤ swapT ε) : (2 : ℝ) ^ t * ρ ≤ ρ₁ := by
  unfold swapRhoNext at hρ
  rw [le_div_iff₀ (by positivity)] at hρ
  calc (2 : ℝ) ^ t * ρ ≤ 2 ^ swapT ε * ρ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht) h0
    _ = ρ * 2 ^ swapT ε := mul_comm _ _
    _ ≤ ρ₁ := hρ

open scoped Classical in

private theorem si_prob_R [Nonempty α] {ε B ρ₁ δ' : ℝ} (hε0 : 0 < ε) (hε1 : ε < 99 / 100)
    (hεB : ε ≤ B) (hρ1 : ρ₁ ≤ 1) (hδ' : 0 < δ')
    (hIH : SiClaim (swapEpsNext ε) (swapBNext ε B) ρ₁ δ') (f : (ι → α) → ℂ)
    (hB : ∀ x, ‖f x‖ ≤ B) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hρ : ρ ≤ swapRhoNext ε ρ₁)
    (t : ℕ) (ht : t ≤ swapT ε) :
    (𝔼 c₀ : SwapCoins ι α, 𝔼 ω : Fin (swapT ε) → SwapCoins ι α,
        if siClR ε f t c₀ ω then (1 : ℝ) else 0) *
      (swapC ^ 9 * ε ^ 39 * swapX ε ^ swapT ε * δ' / (162 * B)) ≤ swapRestrExp ρ h0 h1 f := by
  have h2 := si_density h0 hρ ht
  have h0' : 0 ≤ (2 : ℝ) ^ t * ρ := by positivity
  have h1' : (2 : ℝ) ^ t * ρ ≤ 1 := h2.trans hρ1
  rw [si_restrExp_fixLaw, ← swapIterRun_law_R f ht h0' h1' h0 h1 (swapInd_half_pow t ρ) swapIndCorr]
  refine swapInd_class_bound _ _ (fun c ω => ?_) (fun c ω hc => ?_)
  · exact Finset.expect_nonneg fun w _ => FinProb.expect_nonneg _ fun b => swapIndCorr_nonneg _ _
  · exact si_value_R hε0 hε1 hεB hδ' hIH f hB _ hc.1 hc.2 _ h0' h1' h2

open scoped Classical in

private theorem si_prob_H1 [Nonempty α] {ε B ρ₁ δ' : ℝ} (hε0 : 0 < ε) (hε1 : ε < 99 / 100)
    (hεB : ε ≤ B) (hρ1 : ρ₁ ≤ 1) (hδ' : 0 < δ')
    (hIH : SiClaim (swapEpsNext ε) (swapBNext ε B) ρ₁ δ') (f : (ι → α) → ℂ)
    (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hρ : ρ ≤ swapRhoNext ε ρ₁) (t : ℕ) :
    (𝔼 c₀ : SwapCoins ι α, 𝔼 ω : Fin (swapT ε) → SwapCoins ι α,
        if siClH1 ε B f t c₀ ω then (1 : ℝ) else 0) *
      (swapC ^ 9 * ε ^ 39 * swapX ε ^ swapT ε * δ' / (162 * B)) ≤ swapRestrExp ρ h0 h1 f := by
  by_cases htT : t < swapT ε
  swap
  · have : ∀ c₀ ω, ¬ siClH1 ε B f t c₀ ω := fun c₀ ω h => htT h.1
    simp only [this, ite_false, Finset.expect_const_zero, zero_mul]
    rw [si_restrExp_bw]
    exact Finset.expect_nonneg fun w _ => FinProb.expect_nonneg _ fun b => swapIndCorr_nonneg _ _
  have h2 := si_density h0 hρ (Nat.succ_le_of_lt htT)
  have h0' : 0 ≤ (2 : ℝ) ^ (t + 1) * ρ := by positivity
  have h1' : (2 : ℝ) ^ (t + 1) * ρ ≤ 1 := h2.trans hρ1
  rw [si_restrExp_fixLaw, ← swapIterRun_law_S f htT.le h0' h1' h0 h1 (swapInd_half_pow (t + 1) ρ)
    swapIndCorr]
  refine swapInd_class_bound _ _ (fun c ω => ?_) (fun c ω hc => ?_)
  · exact Finset.expect_nonneg fun w _ => FinProb.expect_nonneg _ fun b => swapIndCorr_nonneg _ _
  · obtain ⟨-, hL, hNV, g, h, η, hg1, -, hgb, hhb, hη, hgdep, hhdep, hval, hid⟩ := hc
    have hSR := swapIterRun_S_subset c ω t
    refine si_value_H hε0 hε1 hεB hδ' hIH f _ _ _ (fun i hi h' => (mem_sdiff.1 h').2 hi) hSR
      (fun i hi => ?_) hL hNV g h η hg1 hgb hhb hη hgdep hhdep hval hid _ h0' h1' h2
    by_cases hS : i ∈ (swapIterRun c ω t).S
    · exact Or.inl hS
    · exact Or.inr (mem_sdiff.2 ⟨hi, hS⟩)

open scoped Classical in

private theorem si_prob_H2 [Nonempty α] {ε B ρ₁ δ' : ℝ} (hε0 : 0 < ε) (hε1 : ε < 99 / 100)
    (hεB : ε ≤ B) (hρ1 : ρ₁ ≤ 1) (hδ' : 0 < δ')
    (hIH : SiClaim (swapEpsNext ε) (swapBNext ε B) ρ₁ δ') (f : (ι → α) → ℂ)
    (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hρ : ρ ≤ swapRhoNext ε ρ₁) (t : ℕ) :
    (𝔼 c₀ : SwapCoins ι α, 𝔼 ω : Fin (swapT ε) → SwapCoins ι α,
        if siClH2 ε B f t c₀ ω then (1 : ℝ) else 0) *
      (swapC ^ 9 * ε ^ 39 * swapX ε ^ swapT ε * δ' / (162 * B)) ≤ swapRestrExp ρ h0 h1 f := by
  by_cases htT : t < swapT ε
  swap
  · have : ∀ c₀ ω, ¬ siClH2 ε B f t c₀ ω := fun c₀ ω h => htT h.1
    simp only [this, ite_false, Finset.expect_const_zero, zero_mul]
    rw [si_restrExp_bw]
    exact Finset.expect_nonneg fun w _ => FinProb.expect_nonneg _ fun b => swapIndCorr_nonneg _ _
  have h2 := si_density h0 hρ (Nat.succ_le_of_lt htT)
  have h0' : 0 ≤ (2 : ℝ) ^ (t + 1) * ρ := by positivity
  have h1' : (2 : ℝ) ^ (t + 1) * ρ ≤ 1 := h2.trans hρ1
  rw [si_restrExp_fixLaw, ← swapIterRun_law_T f htT.le h0' h1' h0 h1 (swapInd_half_pow (t + 1) ρ)
    swapIndCorr]
  refine swapInd_class_bound _ _ (fun c ω => ?_) (fun c ω hc => ?_)
  · exact Finset.expect_nonneg fun w _ => FinProb.expect_nonneg _ fun b => swapIndCorr_nonneg _ _
  · obtain ⟨-, hL, hNV, g, h, η, -, hh1, hgb, hhb, hη, hgdep, hhdep, hval, hid⟩ := hc
    have hid' : ∀ I : Finset ι, I ⊆ (swapIterRun c ω t).R \ (swapIterRun c ω t).S →
        ∀ (z : ι → α) (P : (ι → α) → ℂ),
        SwapDependsOn (((swapIterRun c ω t).R \ (swapIterRun c ω t).S) \ I) P →
        uinner (fun x => swapIterF f (swapIterRun c ω t) (swapFixAt I z x)) (fun x => P x * g x) =
          η * (Real.sqrt (l2sq (swapIterF f (swapIterRun c ω t))) : ℂ) *
            uinner (fun x => h (swapFixAt I z x)) P := by
      intro I hI z P hP
      rw [← hid I hI z P hP]
      congr 1
      funext x
      ring
    refine si_value_H hε0 hε1 hεB hδ' hIH f _ _ _ (fun i hi h' => (mem_sdiff.1 hi).2 h')
      sdiff_subset (fun i hi => ?_) hL hNV h g η hh1 hhb hgb hη hhdep hgdep hval hid' _ h0' h1' h2
    by_cases hS : i ∈ (swapIterRun c ω t).S
    · exact Or.inr hS
    · exact Or.inl (mem_sdiff.2 ⟨hi, hS⟩)


theorem swap_step {ε B ρ₁ δ' : ℝ} (hε0 : 0 < ε) (hε1 : ε < 99 / 100) (hεB : ε ≤ B)
    (hρ0 : 0 < ρ₁) (hρ1 : ρ₁ ≤ 1) (hδ' : 0 < δ')
    (hIH : ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] (ι : Type) [Fintype ι]
        [DecidableEq ι] (f : (ι → α) → ℂ), (∀ x, ‖f x‖ ≤ swapBNext ε B) → l2sq f ≤ 1 →
        swapEpsNext ε ^ 4 ≤ (val f f f f).re →
        ∀ (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1), ρ ≤ ρ₁ → δ' ≤ swapRestrExp ρ h0 h1 f)
    (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] (ι : Type) [Fintype ι] [DecidableEq ι]
    (f : (ι → α) → ℂ) (hB : ∀ x, ‖f x‖ ≤ B) (hl2 : l2sq f ≤ 1) (hv : ε ^ 4 ≤ (val f f f f).re)
    (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hρ : ρ ≤ swapRhoNext ε ρ₁) :
    swapDeltaNext ε B δ' ≤ swapRestrExp ρ h0 h1 f := by
  classical
  have := hρ0
  have hε1' : ε ≤ 1 := by linarith
  have hB0 : 0 < B := hε0.trans_le hεB
  have hc0 := si_c_pos
  have hθ0 := si_θ_pos
  have hγ0 := si_γ_pos hε0
  have hTpos := si_T_pos hε0
  have hx0 := si_XT_pos hε0
  set V := swapC ^ 9 * ε ^ 39 * swapX ε ^ swapT ε * δ' / (162 * B) with hV
  have hV0 : 0 ≤ V := by positivity
  have hL2 := swapInd_l2 hε0 f hv

  have hlarge := swapTlarge swapSvdChoice f hB hε0 (by linarith) hθ0 si_θ_le hγ0
    (si_γ_le hε0 hε1') (si_γ_lt hε0 hε1') (si_T_ge ε) hl2 (swapInd_v2 hε0 f hv)
  rw [si_X_eq hε0] at hlarge
  have hPG : swapPGood ε B ≤ (swapGamma ε ^ 4 * swapX ε ^ swapT ε * l2sq f /
      (36 * (swapTheta * ε ^ 5)⁻¹ * B ^ 2)) ^ swapT ε := by
    unfold swapPGood
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have e : swapGamma ε ^ 4 * swapX ε ^ swapT ε * l2sq f / (36 * (swapTheta * ε ^ 5)⁻¹ * B ^ 2) =
        swapGamma ε ^ 4 * swapX ε ^ swapT ε * l2sq f * (swapTheta * ε ^ 5) / (36 * B ^ 2) := by
      field_simp
    rw [e]
    gcongr

  set Pr : (SwapCoins ι α → (Fin (swapT ε) → SwapCoins ι α) → Prop) → ℝ := fun C =>
    𝔼 c₀ : SwapCoins ι α, 𝔼 ω : Fin (swapT ε) → SwapCoins ι α, if C c₀ ω then (1 : ℝ) else 0
    with hPr
  have hsum : (𝔼 c₀ : SwapCoins ι α, 𝔼 ω : Fin (swapT ε) → SwapCoins ι α,
      if swapIterOutcome swapTheta ε (swapGamma ε) (swapT ε) swapSvdChoice f c₀ ω then (1 : ℝ)
        else 0) ≤ ∑ k ∈ range (swapT ε),
          (Pr (siClR ε f (k + 1)) + Pr (siClH1 ε B f (k + 1)) + Pr (siClH2 ε B f (k + 1))) := by
    calc _ ≤ 𝔼 c₀ : SwapCoins ι α, 𝔼 ω : Fin (swapT ε) → SwapCoins ι α,
          ∑ k ∈ range (swapT ε),
            ((if siClR ε f (k + 1) c₀ ω then (1 : ℝ) else 0) +
              (if siClH1 ε B f (k + 1) c₀ ω then (1 : ℝ) else 0) +
              (if siClH2 ε B f (k + 1) c₀ ω then (1 : ℝ) else 0)) :=
          Finset.expect_le_expect fun c₀ _ => Finset.expect_le_expect fun ω _ =>
            si_ind_le hε0 hε1 f hB hl2 hv c₀ ω
      _ = _ := by
          simp only [hPr, Finset.expect_sum_comm, Finset.expect_add_distrib]
  have hcl : ∀ k ∈ range (swapT ε),
      (Pr (siClR ε f (k + 1)) + Pr (siClH1 ε B f (k + 1)) + Pr (siClH2 ε B f (k + 1))) * V ≤
        3 * swapRestrExp ρ h0 h1 f := by
    intro k hk
    have h1' := si_prob_R hε0 hε1 hεB hρ1 hδ' hIH f hB ρ h0 h1 hρ (k + 1)
      (Nat.succ_le_of_lt (mem_range.1 hk))
    have h2' := si_prob_H1 hε0 hε1 hεB hρ1 hδ' hIH f ρ h0 h1 hρ (k + 1)
    have h3' := si_prob_H2 hε0 hε1 hεB hρ1 hδ' hIH f ρ h0 h1 hρ (k + 1)
    simp only [hPr] at h1' h2' h3' ⊢
    linarith
  have htot : swapPGood ε B * V ≤ swapT ε * (3 * swapRestrExp ρ h0 h1 f) := by
    calc swapPGood ε B * V ≤ (𝔼 c₀ : SwapCoins ι α, 𝔼 ω : Fin (swapT ε) → SwapCoins ι α,
          if swapIterOutcome swapTheta ε (swapGamma ε) (swapT ε) swapSvdChoice f c₀ ω then (1 : ℝ)
            else 0) * V := mul_le_mul_of_nonneg_right (hPG.trans hlarge) hV0
      _ ≤ (∑ k ∈ range (swapT ε),
          (Pr (siClR ε f (k + 1)) + Pr (siClH1 ε B f (k + 1)) + Pr (siClH2 ε B f (k + 1)))) * V :=
          mul_le_mul_of_nonneg_right hsum hV0
      _ = ∑ k ∈ range (swapT ε),
          (Pr (siClR ε f (k + 1)) + Pr (siClH1 ε B f (k + 1)) + Pr (siClH2 ε B f (k + 1))) * V :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _k ∈ range (swapT ε), 3 * swapRestrExp ρ h0 h1 f := Finset.sum_le_sum hcl
      _ = swapT ε * (3 * swapRestrExp ρ h0 h1 f) := by
          rw [Finset.sum_const, card_range, nsmul_eq_mul]
  have hT0 : (0 : ℝ) < swapT ε := by exact_mod_cast hTpos
  unfold swapDeltaNext
  rw [← hV, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

end SwapInduct

section SwapInductFinal

private theorem si_claim_base {ε B : ℝ} (hB0 : 0 < B) (hε : 99 / 100 ≤ ε) :
    SiClaim ε B 1 ((3 / 4) / B) := by
  intro α _ _ _ ι _ _ f hB hl2 hv ρ h0 h1 _
  exact swap_base_case hB0 hε ρ h0 h1 f hB hl2 hv

private theorem si_claim_step {ε B ρ₁ δ' : ℝ} (hε0 : 0 < ε) (hε1 : ε < 99 / 100) (hεB : ε ≤ B)
    (hρ0 : 0 < ρ₁) (hρ1 : ρ₁ ≤ 1) (hδ' : 0 < δ')
    (hIH : SiClaim (swapEpsNext ε) (swapBNext ε B) ρ₁ δ') :
    SiClaim ε B (swapRhoNext ε ρ₁) (swapDeltaNext ε B δ') := by
  intro α _ _ _ ι _ _ f hB hl2 hv ρ h0 h1 hρ
  exact swap_step hε0 hε1 hεB hρ0 hρ1 hδ' hIH α ι f hB hl2 hv ρ h0 h1 hρ


private theorem si_q_facts {M : ℕ} (hM : 1 ≤ M) {ε : ℝ} (hε : 1 / (M : ℝ) ≤ ε) {q : ℝ}
    (hq : q = (1 / 2 : ℝ) ^ (M + 50)) :
    0 < q ∧ q ≤ 1 / 2 ∧ q ≤ ε ∧ q ≤ swapC ∧ q ≤ swapTheta ∧ q ≤ 1 / 162 := by
  have h50 : (1 / 2 : ℝ) ^ (M + 50) ≤ (1 / 2) ^ 50 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hM2 : (1 / 2 : ℝ) ^ (M + 50) ≤ (1 / 2) ^ M :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hMM : (1 / 2 : ℝ) ^ M ≤ 1 / M := by
    have h : M < 2 ^ M := Nat.lt_two_pow_self
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    rw [one_div_pow, one_div_le_one_div (by positivity) hMpos]
    exact_mod_cast h.le
  subst hq
  refine ⟨by positivity, ?_, hM2.trans (hMM.trans hε), ?_, ?_, ?_⟩
  · exact h50.trans (by norm_num)
  · unfold swapC
    exact h50.trans (by norm_num)
  · unfold swapTheta
    exact h50.trans (by norm_num)
  · exact h50.trans (by norm_num)

private theorem si_T_le {M : ℕ} (hM : 1 ≤ M) {ε : ℝ} (hε0 : 0 < ε) (hε : 1 / (M : ℝ) ≤ ε) :
    swapT ε ≤ swapIndT0 M := by
  unfold swapT
  rw [Nat.ceil_le]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hMε : 1 ≤ (M : ℝ) * ε := by
    rw [div_le_iff₀ hMpos] at hε
    linarith
  have hγ := si_γ_pos hε0
  rw [div_le_iff₀ (by positivity)]
  have e : ((swapIndT0 M : ℕ) : ℝ) * swapGamma ε ^ 2 = 8 * ((M : ℝ) * ε) ^ 16 := by
    unfold swapIndT0 swapGamma swapC
    push_cast
    ring
  rw [e]
  have : 1 ≤ ((M : ℝ) * ε) ^ 16 := one_le_pow₀ hMε
  linarith

private theorem si_XT_ge {M : ℕ} (hM : 1 ≤ M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hε : 1 / (M : ℝ) ≤ ε) {q : ℝ} (hq : q = (1 / 2 : ℝ) ^ (M + 50)) :
    q ^ (27 * swapIndT0 M) ≤ swapX ε ^ swapT ε := by
  obtain ⟨hq0, -, hqε, hqc, hqθ, hqk⟩ := si_q_facts hM hε hq
  have h18 : q ≤ 1 / 18 := hqk.trans (by norm_num)
  have hc0 := si_c_pos
  have hθ0 := si_θ_pos
  have hX : q ^ 27 ≤ swapX ε := by
    calc q ^ 27 = q ^ 4 * q ^ 16 * q * q ^ 5 * q := by ring
      _ ≤ swapC ^ 4 * ε ^ 16 * swapTheta * ε ^ 5 * (1 / 18) := by gcongr
      _ = swapX ε := by unfold swapX swapGamma; ring
  calc q ^ (27 * swapIndT0 M) = (q ^ 27) ^ swapIndT0 M := pow_mul _ _ _
    _ ≤ swapX ε ^ swapIndT0 M := pow_le_pow_left₀ (by positivity) hX _
    _ ≤ swapX ε ^ swapT ε := pow_le_pow_of_le_one (si_X_pos hε0).le (si_X_le hε0 hε1)
        (si_T_le hM hε0 hε)

private theorem si_mu_ge {M : ℕ} (hM : 1 ≤ M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hε : 1 / (M : ℝ) ≤ ε) {q : ℝ} (hq : q = (1 / 2 : ℝ) ^ (M + 50)) :
    q ^ swapIndV0 M ≤ swapC ^ 7 * ε ^ 29 * Real.sqrt (swapX ε ^ swapT ε) / 27 := by
  obtain ⟨hq0, -, hqε, hqc, -, hqk⟩ := si_q_facts hM hε hq
  have h27 : q ≤ 1 / 27 := hqk.trans (by norm_num)
  have hc0 := si_c_pos
  have hx0 := si_XT_pos hε0
  have hx1 := si_XT_le hε0 hε1
  have hsx : swapX ε ^ swapT ε ≤ Real.sqrt (swapX ε ^ swapT ε) := by
    have h1 := Real.mul_self_sqrt hx0.le
    have h2 : Real.sqrt (swapX ε ^ swapT ε) ≤ 1 := Real.sqrt_le_one.2 hx1
    have h3 := Real.sqrt_nonneg (swapX ε ^ swapT ε)
    nlinarith
  have hxT := (si_XT_ge hM hε0 hε1 hε hq).trans hsx
  unfold swapIndV0
  calc q ^ (37 + 27 * swapIndT0 M) = q ^ 7 * q ^ 29 * q ^ (27 * swapIndT0 M) * q := by ring
    _ ≤ swapC ^ 7 * ε ^ 29 * Real.sqrt (swapX ε ^ swapT ε) * (1 / 27) := by gcongr
    _ = _ := by ring


private theorem si_step_bounds {M : ℕ} (hM : 1 ≤ M) {ε₀ ε B ρ₁ δ' q : ℝ} {e h : ℕ}
    (hq : q = (1 / 2 : ℝ) ^ (M + 50)) (hε₀ : 0 < ε₀) (hM' : 1 / (M : ℝ) ≤ ε₀) (hε₀1 : ε₀ ≤ 1)
    (hε₀ε : ε₀ ≤ ε) (hε1 : ε < 99 / 100) (hεB : ε ≤ B)
    (hρ₁ : q ^ e * (ε₀ / (2 * swapBNext ε B)) ^ h ≤ ρ₁)
    (hδ₁ : q ^ e * (ε₀ / (2 * swapBNext ε B)) ^ h ≤ δ') :
    q ^ (e + swapIndV0 M * h + swapIndW0 M) * (ε₀ / (2 * B)) ^ (h + 2 * swapIndT0 M + 1) ≤
        swapRhoNext ε ρ₁ ∧
      q ^ (e + swapIndV0 M * h + swapIndW0 M) * (ε₀ / (2 * B)) ^ (h + 2 * swapIndT0 M + 1) ≤
        swapDeltaNext ε B δ' := by
  have hε0 : 0 < ε := hε₀.trans_le hε₀ε
  have hε1' : ε ≤ 1 := by linarith
  have hB0 : 0 < B := hε0.trans_le hεB
  have hMε : 1 / (M : ℝ) ≤ ε := hM'.trans hε₀ε
  obtain ⟨hq0, hq2, hqε, hqc, hqθ, hqk⟩ := si_q_facts hM hMε hq
  have hq1 : q ≤ 1 := hq2.trans (by norm_num)
  have hc0 := si_c_pos
  have hθ0 := si_θ_pos
  have hT := si_T_le hM hε0 hMε
  have hTpos := si_T_pos hε0
  have hx0 := si_XT_pos hε0
  have hxT := si_XT_ge hM hε0 hε1' hMε hq
  have hμ := si_mu_ge hM hε0 hε1' hMε hq
  obtain ⟨T0, hT0⟩ : ∃ T0, T0 = swapIndT0 M := ⟨_, rfl⟩
  rw [← hT0] at hT hxT ⊢
  obtain ⟨a, ha⟩ : ∃ a, a = ε₀ / (2 * B) := ⟨_, rfl⟩
  rw [← ha]
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one (by positivity)]
    linarith
  have hsx0 : 0 < Real.sqrt (swapX ε ^ swapT ε) := Real.sqrt_pos.2 hx0
  obtain ⟨μ, hμd⟩ : ∃ μ, μ = swapC ^ 7 * ε ^ 29 * Real.sqrt (swapX ε ^ swapT ε) / 27 := ⟨_, rfl⟩
  rw [← hμd] at hμ
  have hB' : ε₀ / (2 * swapBNext ε B) = a * μ := by
    unfold swapBNext
    rw [ha, hμd]
    field_simp
  have hlow : q ^ (e + swapIndV0 M * h) * a ^ h ≤ q ^ e * (ε₀ / (2 * swapBNext ε B)) ^ h := by
    rw [hB', mul_pow, pow_add, pow_mul]
    calc q ^ e * (q ^ swapIndV0 M) ^ h * a ^ h = q ^ e * (a ^ h * (q ^ swapIndV0 M) ^ h) := by
          ring
      _ ≤ q ^ e * (a ^ h * μ ^ h) := by gcongr
  have hW : T0 ≤ swapIndW0 M := by
    unfold swapIndW0
    rw [← hT0]
    calc T0 ≤ 3 * T0 := by omega
      _ ≤ (49 + 27 * T0) * T0 + 3 * T0 := Nat.le_add_left _ _
      _ ≤ _ := Nat.le_add_right _ _
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  have hρ0 : 0 ≤ ρ₁ := by
    refine le_trans ?_ hρ₁
    rw [hB']
    positivity
  constructor
  · unfold swapRhoNext
    have h2T : q ^ T0 ≤ 1 / 2 ^ swapT ε := by
      calc q ^ T0 ≤ (1 / 2) ^ T0 := pow_le_pow_left₀ hq0.le hq2 _
        _ ≤ (1 / 2) ^ swapT ε := pow_le_pow_of_le_one (by norm_num) (by norm_num) hT
        _ = 1 / 2 ^ swapT ε := by rw [one_div_pow]
    calc q ^ (e + swapIndV0 M * h + swapIndW0 M) * a ^ (h + 2 * T0 + 1) ≤
        q ^ (e + swapIndV0 M * h + T0) * a ^ h :=
          mul_le_mul (pow_le_pow_of_le_one hq0.le hq1 (by omega))
            (pow_le_pow_of_le_one ha0.le ha1 (by omega)) (by positivity) (by positivity)
      _ = (q ^ (e + swapIndV0 M * h) * a ^ h) * q ^ T0 := by rw [pow_add]; ring
      _ ≤ ρ₁ * (1 / 2 ^ swapT ε) :=
          mul_le_mul (hlow.trans hρ₁) h2T (by positivity) hρ0
      _ = ρ₁ / 2 ^ swapT ε := by ring
  ·
    have hP1 : (a ^ 2 * q ^ (49 + 27 * T0)) ^ T0 ≤ swapPGood ε B := by
      have hbase : a ^ 2 * q ^ (49 + 27 * T0) ≤ swapGamma ε ^ 4 * swapX ε ^ swapT ε * ε ^ 2 *
          (swapTheta * ε ^ 5) / (36 * B ^ 2) := by
        have e1 : swapGamma ε ^ 4 * swapX ε ^ swapT ε * ε ^ 2 * (swapTheta * ε ^ 5) /
            (36 * B ^ 2) = (swapC ^ 8 * ε ^ 39 * swapX ε ^ swapT ε * swapTheta * (1 / 9)) *
              (1 / (4 * B ^ 2)) := by
          unfold swapGamma
          field_simp
          ring
        have e2 : a ^ 2 = ε₀ ^ 2 * (1 / (4 * B ^ 2)) := by
          rw [ha]
          field_simp
          ring
        have h9 : q ≤ 1 / 9 := hqk.trans (by norm_num)
        have hcore : q ^ (49 + 27 * T0) ≤
            swapC ^ 8 * ε ^ 39 * swapX ε ^ swapT ε * swapTheta * (1 / 9) := by
          calc q ^ (49 + 27 * T0) = q ^ 8 * q ^ 39 * q ^ (27 * T0) * q * q := by ring
            _ ≤ swapC ^ 8 * ε ^ 39 * swapX ε ^ swapT ε * swapTheta * (1 / 9) := by gcongr
        have hε₀2 : ε₀ ^ 2 ≤ 1 := pow_le_one₀ hε₀.le hε₀1
        rw [e1, e2]
        calc ε₀ ^ 2 * (1 / (4 * B ^ 2)) * q ^ (49 + 27 * T0) =
            (1 / (4 * B ^ 2)) * (ε₀ ^ 2 * q ^ (49 + 27 * T0)) := by ring
          _ ≤ (1 / (4 * B ^ 2)) *
              (1 * (swapC ^ 8 * ε ^ 39 * swapX ε ^ swapT ε * swapTheta * (1 / 9))) := by
              gcongr
          _ = _ := by ring
      have hb1 : a ^ 2 * q ^ (49 + 27 * T0) ≤ 1 :=
        calc a ^ 2 * q ^ (49 + 27 * T0) ≤ 1 * 1 :=
              mul_le_mul (pow_le_one₀ ha0.le ha1) (pow_le_one₀ hq0.le hq1) (by positivity)
                zero_le_one
          _ = 1 := one_mul 1
      unfold swapPGood
      calc (a ^ 2 * q ^ (49 + 27 * T0)) ^ T0 ≤ (a ^ 2 * q ^ (49 + 27 * T0)) ^ swapT ε :=
            pow_le_pow_of_le_one (by positivity) hb1 hT
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase _
    have hP2 : q ^ (3 * T0) ≤ 1 / (3 * (swapT ε : ℝ)) := by
      have h3 : (3 * swapT ε : ℕ) < 2 ^ (3 * T0) :=
        lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
      have h3' : (3 * (swapT ε : ℝ)) ≤ 2 ^ (3 * T0) := by exact_mod_cast h3.le
      have hT3 : (0 : ℝ) < 3 * (swapT ε : ℝ) := by
        have : (0 : ℝ) < swapT ε := by exact_mod_cast hTpos
        positivity
      calc q ^ (3 * T0) ≤ (1 / 2) ^ (3 * T0) := pow_le_pow_left₀ hq0.le hq2 _
        _ = 1 / 2 ^ (3 * T0) := by rw [one_div_pow]
        _ ≤ 1 / (3 * (swapT ε : ℝ)) := one_div_le_one_div_of_le hT3 h3'
    have hP3 : a * q ^ (49 + 27 * T0) ≤ swapC ^ 9 * ε ^ 39 * swapX ε ^ swapT ε / (162 * B) := by
      have e1 : swapC ^ 9 * ε ^ 39 * swapX ε ^ swapT ε / (162 * B) =
          (swapC ^ 9 * ε ^ 39 * swapX ε ^ swapT ε * (1 / 81)) * (1 / (2 * B)) := by
        field_simp
        ring
      have e2 : a = ε₀ * (1 / (2 * B)) := by rw [ha]; ring
      have h81 : q ≤ 1 / 81 := hqk.trans (by norm_num)
      have hcore : q ^ (49 + 27 * T0) ≤ swapC ^ 9 * ε ^ 39 * swapX ε ^ swapT ε * (1 / 81) := by
        calc q ^ (49 + 27 * T0) = q ^ 9 * q ^ 39 * q ^ (27 * T0) * q := by ring
          _ ≤ _ := by gcongr
      rw [e1, e2]
      calc ε₀ * (1 / (2 * B)) * q ^ (49 + 27 * T0) =
          (1 / (2 * B)) * (ε₀ * q ^ (49 + 27 * T0)) := by ring
        _ ≤ (1 / (2 * B)) * (1 * (swapC ^ 9 * ε ^ 39 * swapX ε ^ swapT ε * (1 / 81))) := by
            gcongr
        _ = _ := by ring
    have hP4 : q ^ (e + swapIndV0 M * h) * a ^ h ≤ δ' := hlow.trans hδ₁
    have e3 : swapDeltaNext ε B δ' = swapPGood ε B * (1 / (3 * (swapT ε : ℝ))) *
        (swapC ^ 9 * ε ^ 39 * swapX ε ^ swapT ε / (162 * B)) * δ' := by
      unfold swapDeltaNext
      ring
    have e4 : q ^ (e + swapIndV0 M * h + swapIndW0 M) * a ^ (h + 2 * T0 + 1) =
        (a ^ 2 * q ^ (49 + 27 * T0)) ^ T0 * q ^ (3 * T0) * (a * q ^ (49 + 27 * T0)) *
          (q ^ (e + swapIndV0 M * h) * a ^ h) := by
      unfold swapIndW0
      rw [← hT0]
      ring
    rw [e3, e4]
    have hPG0 : 0 ≤ swapPGood ε B := le_trans (by positivity) hP1
    gcongr

private theorem si_EE_step (M n : ℕ) :
    swapIndEE M n + swapIndV0 M * swapIndHH M n + swapIndW0 M ≤ swapIndEE M (n + 1) := by
  have hH : swapIndHH M n ≤ swapIndHH M (n + 1) := by
    unfold swapIndHH
    have := Nat.mul_le_mul_right (2 * swapIndT0 M + 1) (Nat.le_add_right n 1)
    omega
  unfold swapIndEE
  calc n * (swapIndW0 M + swapIndV0 M * swapIndHH M n) + swapIndV0 M * swapIndHH M n +
        swapIndW0 M = (n + 1) * (swapIndW0 M + swapIndV0 M * swapIndHH M n) := by ring
    _ ≤ (n + 1) * (swapIndW0 M + swapIndV0 M * swapIndHH M (n + 1)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hH) _)

private theorem si_HH_step (M n : ℕ) :
    swapIndHH M (n + 1) = swapIndHH M n + 2 * swapIndT0 M + 1 := by
  unfold swapIndHH
  ring


private theorem si_induction {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) {M : ℕ} (hM : 1 ≤ M)
    (hM' : 1 / (M : ℝ) ≤ ε₀) {q : ℝ} (hq : q = (1 / 2 : ℝ) ^ (M + 50)) :
    ∀ n : ℕ, ∀ ε : ℝ, ε₀ ≤ ε → ε ≤ 1 → 99 / 100 - n * (swapTheta * ε₀ ^ 4 / 4) ≤ ε →
      ∀ B : ℝ, ε ≤ B → ∃ ρ₀ δ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ 0 < δ ∧
        q ^ swapIndEE M n * (ε₀ / (2 * B)) ^ swapIndHH M n ≤ ρ₀ ∧
        q ^ swapIndEE M n * (ε₀ / (2 * B)) ^ swapIndHH M n ≤ δ ∧ SiClaim ε B ρ₀ δ := by
  obtain ⟨hq0, hq2, -, -, -, -⟩ := si_q_facts hM hM' hq
  have hq1 : q ≤ 1 := hq2.trans (by norm_num)

  have hbase : ∀ n : ℕ, ∀ ε : ℝ, ε₀ ≤ ε → 99 / 100 ≤ ε → ∀ B : ℝ, ε ≤ B →
      ∃ ρ₀ δ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ 0 < δ ∧
        q ^ swapIndEE M n * (ε₀ / (2 * B)) ^ swapIndHH M n ≤ ρ₀ ∧
        q ^ swapIndEE M n * (ε₀ / (2 * B)) ^ swapIndHH M n ≤ δ ∧ SiClaim ε B ρ₀ δ := by
    intro n ε hε₀ε hε B hεB
    have hB0 : 0 < B := (hε₀.trans_le hε₀ε).trans_le hεB
    have ha0 : 0 ≤ ε₀ / (2 * B) := by positivity
    have ha1 : ε₀ / (2 * B) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hle : q ^ swapIndEE M n * (ε₀ / (2 * B)) ^ swapIndHH M n ≤ ε₀ / (2 * B) := by
      have h1 : (ε₀ / (2 * B)) ^ swapIndHH M n ≤ ε₀ / (2 * B) :=
        pow_le_of_le_one ha0 (by linarith) (by unfold swapIndHH; omega)
      calc q ^ swapIndEE M n * (ε₀ / (2 * B)) ^ swapIndHH M n ≤
          1 * (ε₀ / (2 * B)) := mul_le_mul (pow_le_one₀ hq0.le hq1) h1 (by positivity) zero_le_one
        _ = ε₀ / (2 * B) := one_mul _
    refine ⟨1, (3 / 4) / B, one_pos, le_rfl, by positivity, hle.trans (by linarith), ?_,
      si_claim_base hB0 hε⟩
    refine hle.trans ?_
    rw [div_le_div_iff₀ (by positivity) hB0]
    nlinarith
  intro n
  induction n with
  | zero =>
    intro ε hε₀ε _ hεn B hεB
    exact hbase 0 ε hε₀ε (by simpa using hεn) B hεB
  | succ n ih =>
    intro ε hε₀ε hε1 hεn B hεB
    by_cases h99 : 99 / 100 ≤ ε
    · exact hbase (n + 1) ε hε₀ε h99 B hεB
    push Not at h99
    have hε0 : 0 < ε := hε₀.trans_le hε₀ε
    have hB0 : 0 < B := hε0.trans_le hεB
    have hθ0 := si_θ_pos

    have hε'1 := si_eps_le_one hε0 h99
    have hε'0 := si_eps_ge hε0
    have hε'n : 99 / 100 - n * (swapTheta * ε₀ ^ 4 / 4) ≤ swapEpsNext ε := by
      have h4 : ε₀ ^ 4 ≤ ε ^ 4 := pow_le_pow_left₀ hε₀.le hε₀ε 4
      have : swapTheta * ε₀ ^ 4 / 4 ≤ swapTheta * ε ^ 4 / 4 := by gcongr
      unfold swapEpsNext
      push_cast at hεn
      nlinarith
    have hB' : swapEpsNext ε ≤ swapBNext ε B := by
      have hx0 := si_XT_pos hε0
      have hD0 : 0 < swapC ^ 7 * ε ^ 29 * Real.sqrt (swapX ε ^ swapT ε) := by
        have := si_c_pos
        have := Real.sqrt_pos.2 hx0
        positivity
      have hD1 : swapC ^ 7 * ε ^ 29 * Real.sqrt (swapX ε ^ swapT ε) ≤ 1 := by
        have h1 : swapC ^ 7 ≤ 1 := pow_le_one₀ si_c_pos.le si_c_le_one
        have h2 : ε ^ 29 ≤ 1 := pow_le_one₀ hε0.le hε1
        have h3 : Real.sqrt (swapX ε ^ swapT ε) ≤ 1 :=
          Real.sqrt_le_one.2 (si_XT_le hε0 hε1)
        calc swapC ^ 7 * ε ^ 29 * Real.sqrt (swapX ε ^ swapT ε) ≤ 1 * 1 * 1 := by
              gcongr
          _ = 1 := by norm_num
      have h27 : 27 * B ≤ swapBNext ε B := by
        unfold swapBNext
        rw [le_div_iff₀ hD0]
        nlinarith
      have h2 : swapEpsNext ε ≤ 2 * ε := by
        unfold swapEpsNext
        have h4 : ε ^ 4 ≤ ε := by
          calc ε ^ 4 = ε ^ 3 * ε := by ring
            _ ≤ 1 * ε := by gcongr; exact pow_le_one₀ hε0.le hε1
            _ = ε := one_mul ε
        have : swapTheta ≤ 1 := si_θ_le
        nlinarith
      linarith
    obtain ⟨ρ₁, δ', hρ0, hρ1, hδ0, hbρ, hbδ, hcl⟩ :=
      ih (swapEpsNext ε) (hε₀ε.trans hε'0) hε'1 hε'n (swapBNext ε B) hB'
    obtain ⟨hr, hd⟩ := si_step_bounds hM hq hε₀ hM' hε₀1 hε₀ε h99 hεB hbρ hbδ
    have hTpos : (0 : ℝ) < swapT ε := by exact_mod_cast si_T_pos hε0
    refine ⟨swapRhoNext ε ρ₁, swapDeltaNext ε B δ', ?_, ?_, ?_, ?_, ?_,
      si_claim_step hε0 h99 hεB hρ0 hρ1 hδ0 hcl⟩
    · unfold swapRhoNext
      positivity
    · unfold swapRhoNext
      rw [div_le_one (by positivity)]
      exact hρ1.trans (one_le_pow₀ (by norm_num))
    · unfold swapDeltaNext swapPGood
      have := si_γ_pos hε0
      have := si_XT_pos hε0
      have := si_c_pos
      positivity
    · refine le_trans ?_ hr
      rw [si_HH_step]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0.le hq1 (si_EE_step M n))
        (by positivity)
    · refine le_trans ?_ hd
      rw [si_HH_step]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0.le hq1 (si_EE_step M n))
        (by positivity)


theorem swap_induction : ∃ K : ℕ, ∀ ε B : ℝ, 0 < ε → ε ≤ 1 → ε ≤ B →
    ∃ (ρ₀ δ : ℝ) (_ : 0 < ρ₀) (_ : ρ₀ ≤ 1) (_ : 0 < δ),
      (ε / (2 * B)) ^ (K * ⌈1 / ε⌉₊ ^ K) ≤ ρ₀ ∧ (ε / (2 * B)) ^ (K * ⌈1 / ε⌉₊ ^ K) ≤ δ ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] (ι : Type) [Fintype ι]
        [DecidableEq ι] (f : (ι → α) → ℂ), (∀ x, ‖f x‖ ≤ B) → l2sq f ≤ 1 →
        ε ^ 4 ≤ (val f f f f).re →
        ∀ (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1), ρ ≤ ρ₀ → δ ≤ swapRestrExp ρ h0 h1 f := by
  obtain ⟨K, hK1, hK⟩ := swapInd_poly
  refine ⟨K, fun ε B hε0 hε1 hεB => ?_⟩
  have hB0 : 0 < B := hε0.trans_le hεB
  obtain ⟨M, hMd⟩ : ∃ M, M = ⌈1 / ε⌉₊ := ⟨_, rfl⟩
  rw [← hMd]
  have hM : 1 ≤ M := by
    rw [hMd]
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hM' : 1 / (M : ℝ) ≤ ε := by
    have h := Nat.le_ceil (1 / ε)
    rw [← hMd] at h
    rw [div_le_iff₀ hMpos]
    rw [div_le_iff₀ hε0] at h
    linarith
  obtain ⟨a, ha⟩ : ∃ a, a = ε / (2 * B) := ⟨_, rfl⟩
  rw [← ha]
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha2 : a ≤ 1 / 2 := by
    rw [ha, div_le_iff₀ (by positivity)]
    linarith
  have ha1 : a ≤ 1 := ha2.trans (by norm_num)
  have hKM : 1 ≤ K * M ^ K := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  by_cases h99 : 99 / 100 ≤ ε
  · have hle : a ^ (K * M ^ K) ≤ a := pow_le_of_le_one ha0.le ha1 (by omega)
    refine ⟨1, (3 / 4) / B, one_pos, le_rfl, by positivity, hle.trans ha1, ?_, ?_⟩
    · refine hle.trans ?_
      rw [ha, div_le_div_iff₀ (by positivity) hB0]
      nlinarith
    · intro α _ _ _ ι _ _ f hB hl2 hv ρ h0 h1 _
      exact swap_base_case hB0 h99 ρ h0 h1 f hB hl2 hv
  push Not at h99
  obtain ⟨q, hq⟩ : ∃ q, q = (1 / 2 : ℝ) ^ (M + 50) := ⟨_, rfl⟩
  have hN : 99 / 100 - (swapIndN M : ℕ) * (swapTheta * ε ^ 4 / 4) ≤ ε := by
    have e : ((swapIndN M : ℕ) : ℝ) * (swapTheta * ε ^ 4 / 4) = ((M : ℝ) * ε) ^ 4 := by
      unfold swapIndN swapTheta
      push_cast
      ring
    have hMε : 1 ≤ (M : ℝ) * ε := by
      rw [div_le_iff₀ hMpos] at hM'
      linarith
    have : 1 ≤ ((M : ℝ) * ε) ^ 4 := one_le_pow₀ hMε
    rw [e]
    linarith
  obtain ⟨ρ₀, δ, hρ0, hρ1, hδ0, hbρ, hbδ, hcl⟩ :=
    si_induction hε0 hε1 hM hM' hq (swapIndN M) ε le_rfl hε1 hN B hεB
  rw [← ha] at hbρ hbδ
  have hfin : a ^ (K * M ^ K) ≤ q ^ swapIndEE M (swapIndN M) * a ^ swapIndHH M (swapIndN M) := by
    have hqa : a ^ (M + 50) ≤ q := by
      rw [hq]
      exact pow_le_pow_left₀ ha0.le ha2 _
    calc a ^ (K * M ^ K) ≤ a ^ ((M + 50) * swapIndEE M (swapIndN M) +
          swapIndHH M (swapIndN M)) := pow_le_pow_of_le_one ha0.le ha1 (hK M hM)
      _ = (a ^ (M + 50)) ^ swapIndEE M (swapIndN M) * a ^ swapIndHH M (swapIndN M) := by
          rw [pow_add, pow_mul]
      _ ≤ q ^ swapIndEE M (swapIndN M) * a ^ swapIndHH M (swapIndN M) := by gcongr
  exact ⟨ρ₀, δ, hρ0, hρ1, hδ0, hfin.trans hbρ, hfin.trans hbδ, hcl⟩

end SwapInductFinal

end TrackB

end RestrictedPolynomials

end

end


section

/- RestrictedPolynomials.TrackB.K6MainUniform -/
section

open Finset

open scoped BigOperators

noncomputable section

namespace RestrictedPolynomials

namespace TrackB

section MainUniform


def k6K1 (K : ℕ) : ℝ := (K : ℝ) * 4 ^ (K + 1)


def k6E1 (N K : ℕ) : ℝ := (N : ℝ) * ((K : ℝ) + 1) / 2


def k6Cpp (αs : ℝ) (N K : ℕ) : ℝ := Real.log (4 / αs) + 2 * (N : ℝ) + (1 + 1400) * k6K1 K


def k6Cprime (αs : ℝ) (N K : ℕ) : ℝ := max (k6Cpp αs N K) (k6E1 N K)


def k6CAlpha (αs : ℝ) (N K : ℕ) : ℝ := 2 * k6Cprime αs N K + 1

private theorem k6E1_nonneg (N K : ℕ) : 0 ≤ k6E1 N K := by
  unfold k6E1
  positivity

private theorem k6K1_nonneg (K : ℕ) : 0 ≤ k6K1 K := by
  unfold k6K1
  positivity

private theorem k6E1_ge_one {N : ℕ} (K : ℕ) (hN : 16 ≤ N) : 1 ≤ k6E1 N K := by
  unfold k6E1
  have : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith

private theorem k6Cprime_nonneg (αs : ℝ) (N K : ℕ) : 0 ≤ k6Cprime αs N K :=
  (k6E1_nonneg N K).trans (le_max_right _ _)

theorem one_le_k6CAlpha {αs : ℝ} (hαs0 : 0 < αs) (hαs : αs ≤ 1 / 2) (N K : ℕ) (hN : 16 ≤ N) :
    1 ≤ k6CAlpha αs N K := by
  have _ := hαs0
  have _ := hαs
  have _ := hN
  have := k6Cprime_nonneg αs N K
  unfold k6CAlpha
  linarith


private theorem k6_delta1_lower {e z δ₁ : ℝ} {K : ℕ} (he0 : 0 < e) (he1 : e ≤ 1)
    (hz : 2 / e ≤ 4 * z)
    (hswap : (e / 2) ^ (K * ⌈1 / e⌉₊ ^ K) ≤ δ₁) :
    Real.exp (-(k6K1 K * z ^ (K + 1))) ≤ δ₁ := by
  have hz0 : 0 ≤ z := by
    have : 0 < 2 / e := by positivity
    linarith
  have h1e : 1 ≤ 1 / e := by
    rw [le_div_iff₀ he0]
    linarith
  have hm : ((⌈1 / e⌉₊ : ℕ) : ℝ) ≤ 4 * z := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / e by positivity)
    have h2 : 2 / e = 2 * (1 / e) := by ring
    linarith
  have hm0 : (0 : ℝ) ≤ ((⌈1 / e⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlog : Real.log (2 / e) ≤ 4 * z :=
    (Real.log_le_self (by positivity)).trans hz
  have hlog0 : 0 ≤ Real.log (2 / e) := Real.log_nonneg (by
    rw [le_div_iff₀ he0]; linarith)
  set n : ℕ := K * ⌈1 / e⌉₊ ^ K with hn
  have hnle : (n : ℝ) ≤ K * (4 * z) ^ K := by
    rw [hn]
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 hm K) (Nat.cast_nonneg K)
  have hprod : (n : ℝ) * Real.log (2 / e) ≤ k6K1 K * z ^ (K + 1) := by
    calc (n : ℝ) * Real.log (2 / e) ≤ (K * (4 * z) ^ K) * (4 * z) :=
          mul_le_mul hnle hlog hlog0 (by positivity)
      _ = k6K1 K * z ^ (K + 1) := by
          unfold k6K1
          rw [mul_pow, pow_succ, pow_succ]
          ring
  have hpow : (e / 2) ^ n = Real.exp (-((n : ℝ) * Real.log (2 / e))) := by
    have hpos : 0 < (e / 2) ^ n := by positivity
    rw [← Real.exp_log hpos, Real.log_pow]
    congr 1
    have : Real.log (e / 2) = -Real.log (2 / e) := by
      rw [← Real.log_inv, inv_div]
    rw [this]
    ring
  calc Real.exp (-(k6K1 K * z ^ (K + 1))) ≤ Real.exp (-((n : ℝ) * Real.log (2 / e))) :=
        Real.exp_le_exp.2 (by linarith)
    _ = (e / 2) ^ n := hpow.symm
    _ ≤ δ₁ := hswap


theorem k6_L_le_deltaStar_sq_half {αs : ℝ} (hαs0 : 0 < αs) (hαs : αs ≤ 1 / 2) {N K : ℕ}
    (hN : 16 ≤ N) {ε δ₁ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ ≤ 1)
    (hswap : ((ε ^ (2 * N) / 2) ^ (1 / 4 : ℝ) / 2) ^
        (K * ⌈1 / (ε ^ (2 * N) / 2) ^ (1 / 4 : ℝ)⌉₊ ^ K) ≤ δ₁) :
    Real.exp (-(k6CAlpha αs N K) * ε ^ (-(k6CAlpha αs N K))) ≤
      (min (αs * δ₁) (min (δ₁ ^ 1400 / 2) (ε ^ (2 * N) / 2 * δ₁ * δ₁ ^ 1400 / 2))) ^ 2 / 2 := by
  have hεN : 0 < ε ^ (2 * N) := pow_pos hε0 _
  have hεN1 : ε ^ (2 * N) ≤ 1 := pow_le_one₀ hε0.le hε1
  obtain ⟨e, he⟩ : ∃ e, e = (ε ^ (2 * N) / 2) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  rw [← he] at hswap
  have he0 : 0 < e := by rw [he]; positivity
  have he4 : e ^ 4 = ε ^ (2 * N) / 2 := by
    rw [he, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have he1 : e ≤ 1 := by
    by_contra h
    push Not at h
    have : 1 < e ^ 4 := one_lt_pow₀ h (by norm_num)
    linarith

  obtain ⟨y, hy⟩ : ∃ y, y = ε ^ ((N : ℝ) / 2) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy4 : y ^ 4 = ε ^ (2 * N) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hε0.le, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hye : y / 2 ≤ e := by
    have : (y / 2) ^ 4 ≤ e ^ 4 := by
      rw [he4, div_pow, hy4]
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) he0.le this
  obtain ⟨z, hz⟩ : ∃ z, z = ε ^ (-((N : ℝ) / 2)) := ⟨_, rfl⟩
  have hzy : z = 1 / y := by
    rw [hz, hy, Real.rpow_neg hε0.le, one_div]
  have hz0 : 0 < z := by rw [hz]; positivity
  have h2e : 2 / e ≤ 4 * z := by
    rw [hzy]
    calc 2 / e ≤ 2 / (y / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hye
      _ = 4 * (1 / y) := by field_simp; norm_num
  set X : ℝ := ε ^ (-(k6E1 N K)) with hX
  have hXz : X = z ^ (K + 1) := by
    rw [hX, hz, ← Real.rpow_natCast, ← Real.rpow_mul hε0.le]
    congr 1
    unfold k6E1
    push_cast
    ring
  have hE1 : 1 ≤ k6E1 N K := k6E1_ge_one K hN
  have hX1 : 1 ≤ X := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 hε1 (by linarith)
  have hδlow : Real.exp (-(k6K1 K * X)) ≤ δ₁ := by
    rw [hXz]
    exact k6_delta1_lower he0 he1 h2e hswap

  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (4 / αs) := ⟨_, rfl⟩
  have hexpL : Real.exp (-L) = αs / 4 := by
    rw [hL, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  have hL0 : 0 ≤ L := by
    rw [hL]
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hαs0]
    linarith
  have hαs4 : αs / 4 ≤ 1 / 4 := by linarith
  have hεlog : Real.log (1 / ε) ≤ X := by
    refine (Real.log_le_self (by positivity)).trans ?_
    have : ε ^ (-(1 : ℝ)) ≤ ε ^ (-(k6E1 N K)) :=
      Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by linarith)
    rw [Real.rpow_neg_one] at this
    simpa using this
  have hεexp : Real.exp (-((2 * N : ℝ) * X)) ≤ ε ^ (2 * N) := by
    have : ε ^ (2 * N) = Real.exp ((2 * N : ℕ) * Real.log ε) := by
      rw [← Real.log_pow, Real.exp_log hεN]
    rw [this]
    refine Real.exp_le_exp.2 ?_
    have hlog : Real.log ε = -Real.log (1 / ε) := by
      rw [one_div, Real.log_inv]; ring
    rw [hlog]
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    push_cast
    nlinarith

  have hK1 := k6K1_nonneg K
  have hC'' : k6Cpp αs N K ≤ k6Cprime αs N K := le_max_left _ _
  have hE1C : k6E1 N K ≤ k6Cprime αs N K := le_max_right _ _
  have hC'0 := k6Cprime_nonneg αs N K
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hCpp : k6Cpp αs N K = L + 2 * N + (1 + 1400) * k6K1 K := by
    unfold k6Cpp; rw [hL]
  set T : ℝ := k6Cprime αs N K * ε ^ (-(k6Cprime αs N K)) with hT
  have hXT : X ≤ ε ^ (-(k6Cprime αs N K)) :=
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by linarith)
  have hCX : (L + 2 * N + (1 + 1400) * k6K1 K) * X ≤ T := by
    rw [← hCpp]
    have hC0 : 0 ≤ k6Cpp αs N K := by rw [hCpp]; positivity
    calc k6Cpp αs N K * X ≤ k6Cprime αs N K * X := mul_le_mul_of_nonneg_right hC'' (by linarith)
      _ ≤ T := mul_le_mul_of_nonneg_left hXT hC'0
  have hδ1X : Real.exp (-(k6K1 K * X)) ^ 1400 = Real.exp (-(1400 * (k6K1 K * X))) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hKX0 : 0 ≤ k6K1 K * X := by positivity

  have hδ1pow : Real.exp (-(1400 * (k6K1 K * X))) ≤ δ₁ ^ 1400 := by
    rw [← hδ1X]; exact pow_le_pow_left₀ (Real.exp_pos _).le hδlow 1400
  have hδ1pow' : Real.exp (-(1401 * (k6K1 K * X))) ≤ δ₁ ^ 1401 := by
    have : Real.exp (-(k6K1 K * X)) ^ 1401 = Real.exp (-(1401 * (k6K1 K * X))) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [← this]; exact pow_le_pow_left₀ (Real.exp_pos _).le hδlow 1401
  have hLX : L ≤ L * X := by nlinarith
  have hNX : 0 ≤ (N : ℝ) * X := by positivity
  have hCX' : L * X + 2 * ((N : ℝ) * X) + 1401 * (k6K1 K * X) ≤ T := by
    have := hCX
    ring_nf at this ⊢
    linarith
  have t1 : Real.exp (-T) ≤ αs * δ₁ := by
    have : Real.exp (-T) ≤ Real.exp (-L) * Real.exp (-(k6K1 K * X)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_; linarith
    refine this.trans ?_
    rw [hexpL]
    exact mul_le_mul (by linarith) hδlow (Real.exp_pos _).le hαs0.le
  have t2 : Real.exp (-T) ≤ δ₁ ^ 1400 / 2 := by
    have : Real.exp (-T) ≤ Real.exp (-L) * Real.exp (-(1400 * (k6K1 K * X))) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_; linarith
    refine this.trans ?_
    rw [hexpL]
    have := mul_le_mul (show αs / 4 ≤ 1 / 2 by linarith) hδ1pow (Real.exp_pos _).le
      (by norm_num : (0:ℝ) ≤ 1 / 2)
    linarith
  have t3 : Real.exp (-T) ≤ ε ^ (2 * N) / 2 * δ₁ * δ₁ ^ 1400 / 2 := by
    have : Real.exp (-T) ≤ Real.exp (-L) * (Real.exp (-((2 * N : ℝ) * X)) *
        Real.exp (-(1401 * (k6K1 K * X)))) := by
      rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_; linarith
    refine this.trans ?_
    have e1 : ε ^ (2 * N) / 2 * δ₁ * δ₁ ^ 1400 / 2 = (ε ^ (2 * N) * δ₁ ^ 1401) / 4 := by ring
    rw [e1, hexpL]
    have h3 : Real.exp (-((2 * N : ℝ) * X)) * Real.exp (-(1401 * (k6K1 K * X))) ≤
        ε ^ (2 * N) * δ₁ ^ 1401 :=
      mul_le_mul hεexp hδ1pow' (Real.exp_pos _).le hεN.le
    have h4 : 0 ≤ Real.exp (-((2 * N : ℝ) * X)) * Real.exp (-(1401 * (k6K1 K * X))) := by
      positivity
    calc αs / 4 * (Real.exp (-((2 * N : ℝ) * X)) * Real.exp (-(1401 * (k6K1 K * X))))
        ≤ 1 / 4 * (ε ^ (2 * N) * δ₁ ^ 1401) :=
          mul_le_mul hαs4 h3 h4 (by norm_num)
      _ = _ := by ring
  have hmin : Real.exp (-T) ≤ min (αs * δ₁) (min (δ₁ ^ 1400 / 2)
      (ε ^ (2 * N) / 2 * δ₁ * δ₁ ^ 1400 / 2)) := le_min t1 (le_min t2 t3)

  have hCα1 : k6CAlpha αs N K = 2 * k6Cprime αs N K + 1 := rfl
  have hε1' : ε ^ (-(k6Cprime αs N K)) ≤ ε ^ (-(k6CAlpha αs N K)) :=
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by rw [hCα1]; linarith)
  have hε2 : 1 ≤ ε ^ (-(k6CAlpha αs N K)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 hε1 (by rw [hCα1]; linarith)
  have hbig : 2 * T + 1 ≤ k6CAlpha αs N K * ε ^ (-(k6CAlpha αs N K)) := by
    have h := mul_le_mul_of_nonneg_left hε1' (show 0 ≤ 2 * k6Cprime αs N K by linarith)
    nth_rewrite 1 [hCα1]
    rw [hT]
    linarith
  have hexp1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    have := Real.exp_one_gt_d9
    rw [inv_eq_one_div]
    rw [div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hmin0 : 0 ≤ Real.exp (-T) := (Real.exp_pos _).le
  calc Real.exp (-(k6CAlpha αs N K) * ε ^ (-(k6CAlpha αs N K)))
      ≤ Real.exp (-(2 * T) + -1) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (-T) ^ 2 * Real.exp (-1) := by
        rw [Real.exp_add, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    _ ≤ Real.exp (-T) ^ 2 * (1 / 2) :=
        mul_le_mul_of_nonneg_left hexp1 (by positivity)
    _ ≤ _ := by
        have := pow_le_pow_left₀ hmin0 hmin 2
        linarith

section Nested

variable {α : Type} [Fintype α] [DecidableEq α] {ι : Type} [Fintype ι] [DecidableEq ι]

end Nested

section Step5

variable {X : Type} [Fintype X] [DecidableEq X] {ι : Type} [Fintype ι] [DecidableEq ι]

end Step5

end MainUniform

end TrackB

end RestrictedPolynomials

end

end


section

/- GreenRestrictionDictionary -/
namespace GreenRestrictionDictionary

open Finset RestrictedPolynomials RestrictedPolynomials.TrackB

open scoped BigOperators

abbrev X := ZMod 3

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def masks : (ι → Bool) ≃ Finset ι where
  toFun := trueSet
  invFun s i := decide (i ∈ s)
  left_inv f := by funext i; cases h : f i <;> simp [trueSet,h]
  right_inv s := by ext; simp [trueSet]

theorem bernoulli_sum (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (F : Finset ι → ℂ) :
    subsetExpect q h0 h1 F =
    ∑ j : Finset ι, ((q^j.card*(1-q)^jᶜ.card : ℝ):ℂ) * F j := by
  classical
  have prob (s : ι → Bool) : ((bernoulli q h0 h1).pi ι).prob s =
      q^(trueSet s).card * (1-q)^(trueSet s)ᶜ.card := by
    change (∏ i, if s i = true then q else 1-q) = _
    rw [Finset.prod_ite]
    have co : (univ.filter fun i => ¬s i = true) = (trueSet s)ᶜ := by ext; simp [trueSet]
    simp only [Finset.prod_const,co]
    rfl
  unfold subsetExpect FinProb.cexpect
  simp_rw [prob]
  exact masks.sum_comp (fun j : Finset ι => ((q^j.card*(1-q)^jᶜ.card : ℝ):ℂ) * F j)


theorem avg_subtype (J : Finset ι) {K : Type*} [Semifield K] [CharZero K]
    (A : (J → X) → K) :
    (𝔼 z : ι → X, A (fun i => z i)) = 𝔼 v, A v := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ J) (fun _ => X)
  calc _ = 𝔼 p : (J → X) × ({i : ι // i ∉ J} → X), A p.1 :=
           Finset.expect_equiv e (by simp) (fun _ _ => rfl)
       _ = _ := by
           rw [← Finset.univ_product_univ,Finset.expect_product]
           simp only [Fintype.expect_const]

theorem uniform_words {κ : Type*} [Fintype κ] [DecidableEq κ] (F : (κ → X) → ℂ) :
    ((FinProb.uniform (α := X)).pi κ).cexpect F = 𝔼 w, F w := by
  classical
  unfold FinProb.cexpect FinProb.pi FinProb.uniform
  rw [Fintype.expect_eq_sum_div_card]
  simp [Finset.prod_const,← Finset.mul_sum,ZMod.card,div_eq_inv_mul]

def fullGood (n : ℕ) (δ : ℝ) (f : (Fin n → X) → ℝ) (J : Finset (Fin n)) (z : Fin n → X) : Prop :=
  ∃ P : Fin n → X → ℂ, (∀ i, ∑ a, ‖P i a‖^2 ≤ 3) ∧
    δ ≤ ‖(∑ w : Fin n → X, (f (fun i => if i ∈ J then w i else z i) : ℂ) *
      ∏ i ∈ J, P i (w i)) / (3:ℂ)^n‖

end GreenRestrictionDictionary

end


section

/- GreenSwapDictionary -/
namespace GreenSwapDictionary

open Finset RestrictedPolynomials RestrictedPolynomials.TrackB GreenRestrictionDictionary

open scoped BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem average_sub {A : Type} [Fintype A] [Nonempty A] (J : Finset ι)
    (F : (J → A) → ℝ) : (𝔼 z : ι → A, F (fun i => z i)) = 𝔼 v, F v := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ J) (fun _ => A)
  calc _ = 𝔼 p : (J → A) × ({i : ι // i ∉ J} → A), F p.1 :=
           Finset.expect_equiv e (by simp) (fun _ _ => rfl)
       _ = _ := by
           rw [← Finset.univ_product_univ,Finset.expect_product]
           simp only [Fintype.expect_const]

def patch (J : Finset ι) (z x : ι → X) (i : ι) := if i∈J then x i else z i

def four (f : (ι → X) → ℝ) (J : Finset ι) (z x y : ι → X) (s : ι → Bool) :=
  f (patch J z x)*f (patch J z y)*f (patch J z (swapL s x y))*f (patch J z (swapR s x y))

private theorem native_val (I : Finset ι) (v : I → X) (f : (ι → X) → ℝ) :
    let F := restrictFix I v (fun w => (f w:ℂ))
    (val F F F F).re =
      𝔼 x : ι → X, 𝔼 y : ι → X, 𝔼 s : ι → Bool,
        f (glueFix I v (fun i => x i))*f (glueFix I v (fun i => y i))*
        f (glueFix I v (fun i => swapL s x y i))*f (glueFix I v (fun i => swapR s x y i)) := by
  classical
  let H (x y : ↥Iᶜ → X) (s : ↥Iᶜ → Bool) :=
    f (glueFix I v x)*f (glueFix I v y)*f (glueFix I v (swapL s x y))*f (glueFix I v (swapR s x y))
  have localval :
      let F := restrictFix I v (fun w => (f w:ℂ))
      val F F F F = ((𝔼 x, 𝔼 y, 𝔼 s, H x y s : ℝ):ℂ) := by
    simp [TrackB.val,H,restrictFix,Complex.ofReal_expect,Complex.ofReal_mul]
  dsimp only at localval ⊢
  rw [localval,Complex.ofReal_re]
  symm
  calc _ = 𝔼 x : ι → X, 𝔼 y : ι → X, 𝔼 s : ↥Iᶜ → Bool,
                  H (fun i => x i) (fun i => y i) s := by
             apply Finset.expect_congr rfl; intro x _
             apply Finset.expect_congr rfl; intro y _
             exact average_sub Iᶜ (H (fun i => x i) (fun i => y i))
       _ = 𝔼 x : ι → X, 𝔼 y : ↥Iᶜ → X, 𝔼 s, H (fun i => x i) y s := by
             apply Finset.expect_congr rfl; intro x _
             exact average_sub Iᶜ (fun y => 𝔼 s, H (fun i => x i) y s)
       _ = _ := average_sub Iᶜ (fun x => 𝔼 y, 𝔼 s, H x y s)

theorem frozen_box (I : Finset ι) (f : (ι → X) → ℝ) :
    (((FinProb.uniform (α := X)).pi ↥I).cexpect (fun v =>
      let F := restrictFix I v (fun w => (f w:ℂ))
      ((val F F F F).re : ℂ))).re =
    𝔼 z : ι → X, 𝔼 x : ι → X, 𝔼 y : ι → X, 𝔼 s : ι → Bool, four f Iᶜ z x y s := by
  rw [uniform_words,← Complex.ofReal_expect,Complex.ofReal_re]
  rw [← GreenRestrictionDictionary.avg_subtype I]
  apply Finset.expect_congr rfl
  intro z _
  rw [native_val]
  have glue (x : ι → X) : glueFix I (fun i => z i) (fun i => x i) = patch Iᶜ z x := by
    funext i; by_cases hi : i∈I <;> simp [glueFix,patch,hi]
  simp only [four,glue]

def numerator (n : ℕ) (f : (Fin n → X) → ℝ) (J : Finset (Fin n)) :=
  ∑ z, ∑ x, ∑ y, ∑ s, four f J z x y s

private theorem count_box (n : ℕ) (f : (Fin n → X) → ℝ) (j : Finset (Fin n)) :
    (𝔼 z, 𝔼 x, 𝔼 y, 𝔼 s, four f j z x y s) = numerator n f j / (54:ℝ)^n := by
  unfold numerator
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,← Finset.sum_div,div_div]
  rw [show (54:ℝ) = 2*3*3*3 by norm_num]
  simp only [mul_pow,mul_assoc]

theorem exact_box (α : ℝ) (ha : 0 ≤ α) (h1 : α ≤ 1) (n : ℕ) (f : (Fin n → X) → ℝ) :
    (subsetExpect (1-α) (by linarith) (by linarith) (fun I =>
      ((FinProb.uniform (α := X)).pi ↥I).cexpect (fun v =>
        let F := restrictFix I v (fun w => (f w:ℂ)); ((val F F F F).re : ℂ)))).re =
    ∑ J : Finset (Fin n), α^J.card*(1-α)^(n-J.card)*(numerator n f J/(54:ℝ)^n) := by
  rw [subsetExpect_compl,bernoulli_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro J _
  simp only [sub_sub_cancel,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Finset.card_compl,Fintype.card_fin]
  rw [frozen_box,compl_compl,count_box]

end GreenSwapDictionary

end


section

/- GreenVariableSwap -/
open Finset RestrictedPolynomials RestrictedPolynomials.TrackB

open scoped BigOperators

noncomputable section

namespace GreenVariableSwap


private theorem si_corrSup_facts {α κ : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype κ] [DecidableEq κ] (u : (κ → α) → ℂ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x, ‖u x‖ ≤ B) :
    swapCorrSup u ≤ B ∧ ∀ r : ℝ, r < swapCorrSup u →
      ∃ P : κ → α → ℂ, (∀ i, 𝔼 a : α, ‖P i a‖ ^ 2 ≤ 1) ∧ r < swapProdCorr u P := by
  have hne : {r : ℝ | ∃ P : κ → α → ℂ, (∀ i, 𝔼 a : α, ‖P i a‖ ^ 2 ≤ 1) ∧
      r = swapProdCorr u P}.Nonempty := ⟨_, fun _ _ => 0, fun i => by simp, rfl⟩
  constructor
  · refine csSup_le hne ?_
    rintro r ⟨P, hP, rfl⟩
    exact (swapInd_corr_le_sqrt u P hP univ).trans (swapInd_sqrt_l2sq_le u hB0 hB)
  · intro r hr
    obtain ⟨r', ⟨P, hP, rfl⟩, hr'⟩ := exists_lt_of_lt_csSup hne hr
    exact ⟨P, hP, hr'⟩

open scoped Classical in


theorem swap_at_density : ∃ K : ℕ, ∀ ε B : ℝ, 0 < ε → ε ≤ 1 → ε ≤ B →
    ∃ (δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1), (ε / (2 * B)) ^ (K * ⌈1 / ε⌉₊ ^ K) ≤ δ ∧
      ∀ (t : ℝ) (ht : 0 ≤ t) (htd : t ≤ δ), ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] (ι : Type) [Fintype ι]
        [DecidableEq ι] (f : (ι → α) → ℂ), (∀ x, ‖f x‖ ≤ B) → l2sq f ≤ 1 →
        ε ^ 4 ≤ (RestrictedPolynomials.TrackB.val f f f f).re →
        δ ≤ (subsetExpect (1 - t) (by linarith) (by linarith) fun I =>
          ((FinProb.uniform (α := α)).pi ↥I).cexpect fun z =>
            if ∃ P : ↥Iᶜ → α → ℂ, (∀ i, 𝔼 a : α, ‖P i a‖ ^ 2 ≤ 1) ∧
                δ ≤ swapProdCorr (restrictFix I z f) P then (1 : ℂ) else 0).re := by
  obtain ⟨K, hK⟩ := swap_induction
  refine ⟨K + 2, fun ε B hε0 hε1 hεB => ?_⟩
  obtain ⟨ρ₀, δ₀, hρ0, hρ1, hδ0, hbρ, hbδ, hcl⟩ := hK ε B hε0 hε1 hεB
  have hB0 : 0 < B := hε0.trans_le hεB
  obtain ⟨a, ha⟩ : ∃ a, a = ε / (2 * B) := ⟨_, rfl⟩
  rw [← ha] at hbρ hbδ ⊢
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha2 : a ≤ 1 / 2 := by
    rw [ha, div_le_iff₀ (by positivity)]
    linarith
  have ha1 : a ≤ 1 := ha2.trans (by norm_num)
  have haB : a ≤ 1 / (2 * B) := by
    rw [ha]
    exact div_le_div_of_nonneg_right hε1 (by positivity)
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = min ρ₀ (min (δ₀ / (2 * B)) (δ₀ / 4)) := ⟨_, rfl⟩
  have hδρ : δ ≤ ρ₀ := hδd ▸ min_le_left _ _
  have hδB : δ ≤ δ₀ / (2 * B) := hδd ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ δ₀ / 4 := hδd ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hδ0 : 0 < δ := by
    rw [hδd]
    exact lt_min hρ0 (lt_min (by positivity) (by positivity))
  have hδ1 : δ ≤ 1 := hδρ.trans hρ1
  refine ⟨δ, hδ0, hδ1, ?_, ?_⟩
  ·
    obtain ⟨M, hMd⟩ : ∃ M, M = ⌈1 / ε⌉₊ := ⟨_, rfl⟩
    rw [← hMd] at hbρ hbδ ⊢
    have hM : 1 ≤ M := by
      rw [hMd]
      exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
    have hexp : K * M ^ K + 2 ≤ (K + 2) * M ^ (K + 2) := by
      have h1 : M ^ K ≤ M ^ (K + 2) := Nat.pow_le_pow_right hM (by omega)
      have h2 : 1 ≤ M ^ K := Nat.one_le_pow _ _ hM
      nlinarith
    have hlow : a ^ (K * M ^ K) * a ^ 2 ≤ δ := by
      have hA0 : 0 ≤ a ^ (K * M ^ K) := by positivity
      have ha22 : a ^ 2 ≤ 1 / 4 := by nlinarith
      rw [hδd]
      refine le_min ?_ (le_min ?_ ?_)
      · exact le_trans (mul_le_of_le_one_right hA0 (pow_le_one₀ ha0.le ha1)) hbρ
      · calc a ^ (K * M ^ K) * a ^ 2 ≤ δ₀ * (1 / (2 * B)) := by
              refine mul_le_mul hbδ ?_ (by positivity) (hA0.trans hbδ)
              calc a ^ 2 ≤ a := by nlinarith
                _ ≤ 1 / (2 * B) := haB
          _ = δ₀ / (2 * B) := by ring
      · calc a ^ (K * M ^ K) * a ^ 2 ≤ δ₀ * (1 / 4) :=
              mul_le_mul hbδ ha22 (by positivity) (hA0.trans hbδ)
          _ = δ₀ / 4 := by ring
    calc a ^ ((K + 2) * M ^ (K + 2)) ≤ a ^ (K * M ^ K + 2) :=
          pow_le_pow_of_le_one ha0.le ha1 hexp
      _ = a ^ (K * M ^ K) * a ^ 2 := pow_add _ _ _
      _ ≤ δ := hlow
  ·
    intro t ht htd α _ _ _ ι _ _ f hB hl2 hv
    have hmain := hcl α ι f hB hl2 hv t ht (htd.trans hδ1) (htd.trans hδρ)
    have hδ0' : 0 < δ₀ := lt_of_lt_of_le (by positivity) hbδ
    have hpt : ∀ (I : Finset ι) (z : ↥I → α),
        swapCorrSup (restrictFix I z f) ≤
          B * (if ∃ P : ↥Iᶜ → α → ℂ, (∀ i, 𝔼 a : α, ‖P i a‖ ^ 2 ≤ 1) ∧
            δ ≤ swapProdCorr (restrictFix I z f) P then (1 : ℝ) else 0) + δ₀ / 2 := by
      intro I z
      obtain ⟨hsB, hwit⟩ := si_corrSup_facts (restrictFix I z f) hB0.le fun y => hB _
      split_ifs with hev
      · linarith
      · by_contra hlt
        push Not at hlt
        obtain ⟨P, hP, hr⟩ := hwit δ (by linarith)
        exact hev ⟨P, hP, hr.le⟩
    have hind : ∀ (I : Finset ι) (z : ↥I → α),
        (if ∃ P : ↥Iᶜ → α → ℂ, (∀ i, 𝔼 a : α, ‖P i a‖ ^ 2 ≤ 1) ∧
            δ ≤ swapProdCorr (restrictFix I z f) P then (1 : ℂ) else 0) =
          (((if ∃ P : ↥Iᶜ → α → ℂ, (∀ i, 𝔼 a : α, ‖P i a‖ ^ 2 ≤ 1) ∧
            δ ≤ swapProdCorr (restrictFix I z f) P then (1 : ℝ) else 0) : ℝ) : ℂ) := by
      intro I z
      split_ifs <;> simp
    simp_rw [hind]
    unfold swapRestrExp at hmain
    rw [swapInd_subsetExpect_re] at hmain ⊢
    have hle := FinProb.expect_mono ((bernoulli (1 - t) (by linarith) (by linarith)).pi ι)
      (fun b => FinProb.expect_mono ((FinProb.uniform (α := α)).pi ↥(trueSet b))
        (hpt (trueSet b)))
    simp only [FinProb.expect_add, FinProb.expect_const_mul, FinProb.expect_const] at hle
    have h2 := hmain.trans hle
    refine hδB.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith

end GreenVariableSwap

end


section

/- GreenL2Composition -/
open Finset RestrictedPolynomials RestrictedPolynomials.TrackB

open scoped BigOperators

noncomputable section

namespace GreenL2Composition

private theorem re_cexpect_eq {κ : Type} [Fintype κ] (P : FinProb κ) (f : κ → ℂ) :
    (P.cexpect f).re = ∑ k, P.prob k * (f k).re := by
  unfold FinProb.cexpect
  rw [Complex.re_sum]
  simp only [Complex.re_ofReal_mul]

private theorem expect_affine {κ : Type} [Fintype κ] (P : FinProb κ) (f g : κ → ℂ)
    (a c₀ c₁ : ℝ) (h : ∀ k, a * (f k).re ≤ c₀ + c₁ * (g k).re) :
    a * (P.cexpect f).re ≤ c₀ + c₁ * (P.cexpect g).re := by
  rw [re_cexpect_eq, re_cexpect_eq]
  calc a * ∑ k, P.prob k * (f k).re = ∑ k, P.prob k * (a * (f k).re) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ∑ k, P.prob k * (c₀ + c₁ * (g k).re) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (P.nonneg k)
    _ = c₀ + c₁ * ∑ k, P.prob k * (g k).re := by
        have : ∀ k, P.prob k * (c₀ + c₁ * (g k).re) =
            P.prob k * c₀ + c₁ * (P.prob k * (g k).re) := fun k => by ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, P.sum_eq_one]
        ring

private theorem expect_nonneg' {κ : Type} [Fintype κ] (P : FinProb κ) (f : κ → ℂ)
    (h : ∀ k, 0 ≤ (f k).re) : 0 ≤ (P.cexpect f).re := by
  rw [re_cexpect_eq]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (P.nonneg k) (h k)

section Nested

variable {α : Type} [Fintype α] [DecidableEq α] {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem nested_affine (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (ν : FinProb α)
    (f g : ∀ I : Finset ι, (↥I → α) → ℂ) (a c₀ c₁ : ℝ)
    (h : ∀ I z, a * (f I z).re ≤ c₀ + c₁ * (g I z).re) :
    a * (subsetExpect q h0 h1 fun I => (ν.pi ↥I).cexpect (f I)).re ≤
      c₀ + c₁ * (subsetExpect q h0 h1 fun I => (ν.pi ↥I).cexpect (g I)).re := by
  unfold subsetExpect
  exact expect_affine _ _ _ a c₀ c₁ fun s => expect_affine _ _ _ a c₀ c₁ (h _)

private theorem nested_nonneg (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (ν : FinProb α)
    (g : ∀ I : Finset ι, (↥I → α) → ℂ) (h : ∀ I z, 0 ≤ (g I z).re) :
    0 ≤ (subsetExpect q h0 h1 fun I => (ν.pi ↥I).cexpect (g I)).re := by
  unfold subsetExpect
  exact expect_nonneg' _ _ fun s => expect_nonneg' _ _ (h _)

open scoped Classical in


def badC (f : (ι → α) → ℂ) (η : ℝ) (J : Finset ι) (v : J → α) : ℂ :=
  if ∃ P : ↥Jᶜ → α → ℂ, (∀ i, 𝔼 a, ‖P i a‖ ^ 2 ≤ 1) ∧
      η ≤ ‖𝔼 x : ↥Jᶜ → α, restrictFix J v f x * ∏ i, P i (x i)‖ then (1 : ℂ) else 0

private theorem badC_re_nonneg (f : (ι → α) → ℂ) (η : ℝ) (J : Finset ι) (v : J → α) :
    0 ≤ (badC f η J v).re := by
  unfold badC
  split_ifs <;> simp

private theorem badC_re_of (f : (ι → α) → ℂ) (η : ℝ) (J : Finset ι) (v : J → α)
    (h : ∃ P : ↥Jᶜ → α → ℂ, (∀ i, 𝔼 a, ‖P i a‖ ^ 2 ≤ 1) ∧
      η ≤ ‖𝔼 x : ↥Jᶜ → α, restrictFix J v f x * ∏ i, P i (x i)‖) :
    (badC f η J v).re = 1 := by
  unfold badC
  rw [if_pos h]
  simp

end Nested

private theorem norm_expect_le_one {κ : Type} [Fintype κ] [Nonempty κ] (g : κ → ℂ)
    (h : ∀ k, ‖g k‖ ≤ 1) : ‖𝔼 k, g k‖ ≤ 1 := by
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  calc 𝔼 k, ‖g k‖ ≤ 𝔼 _k : κ, (1 : ℝ) := Finset.expect_le_expect fun k _ => h k
    _ = 1 := Finset.expect_const Finset.univ_nonempty _

private theorem val_re_le_one {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {ι : Type}
    [Fintype ι] [DecidableEq ι] (F : (ι → α) → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) :
    (RestrictedPolynomials.TrackB.val F F F F).re ≤ 1 := by
  refine (Complex.re_le_norm _).trans ?_
  unfold RestrictedPolynomials.TrackB.val
  refine norm_expect_le_one _ fun x => norm_expect_le_one _ fun y => norm_expect_le_one _ fun b => ?_
  rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star]
  have := hF x
  have := hF y
  have := hF (swapL b x y)
  have := hF (swapR b x y)
  have h0 : ∀ u : (ι → α), 0 ≤ ‖F u‖ := fun u => norm_nonneg _
  calc ‖F x‖ * ‖F y‖ * ‖F (swapL b x y)‖ * ‖F (swapR b x y)‖ ≤ 1 * 1 * 1 * 1 := by
        gcongr
        all_goals first | exact hF _ | exact h0 _
    _ = 1 := by norm_num

private theorem l2sq_le_one {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {ι : Type}
    [Fintype ι] [DecidableEq ι] (F : (ι → α) → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) :
    l2sq F ≤ 1 := by
  unfold l2sq
  calc 𝔼 x : ι → α, ‖F x‖ ^ 2 ≤ 𝔼 _x : ι → α, (1 : ℝ) :=
        Finset.expect_le_expect fun x _ => pow_le_one₀ (norm_nonneg _) (hF x)
    _ = 1 := Finset.expect_const Finset.univ_nonempty _

section Step5

variable {X : Type} [Fintype X] [DecidableEq X] {ι : Type} [Fintype ι] [DecidableEq ι]


private theorem swap_to_bad {δ₁ : ℝ}
    (f : (ι → X) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (I : Finset ι) (w : I → X)
    (I' : Finset ↥Iᶜ) (w' : I' → X)
    (P : ↥I'ᶜ → X → ℂ) (hP : ∀ i, 𝔼 a : X, ‖P i a‖ ^ 2 ≤ 1)
    (hδ : δ₁ ≤ ‖𝔼 x : ↥I'ᶜ → X, restrictFix I' w' (restrictFix I w f) x *
      star (∏ i, P i (x i))‖) :
    ∃ Q : ↥(composeSet I I')ᶜ → X → ℂ, (∀ i, 𝔼 a, ‖Q i a‖ ^ 2 ≤ 1) ∧
      δ₁ ≤ ‖𝔼 x : ↥(composeSet I I')ᶜ → X,
        restrictFix (composeSet I I') (composeVals I I' w w') f x * ∏ i, Q i (x i)‖ := by
  classical
  set g : (↥Iᶜ → X) → ℂ := restrictFix I w f with hg
  let P' (i : ↥I'ᶜ) (a : X) := star (P i a)
  have hb : δ₁ ≤ ‖𝔼 y : ↥I'ᶜ → X, restrictFix I' w' g y * ∏ i, P' i (y i)‖ := by
    simpa only [g,P',star_prod] using hδ
  refine ⟨fun j => P' (composeEquiv I I' j), fun j => ?_, ?_⟩
  · simpa only [P',norm_star] using hP (composeEquiv I I' j)
  have hEq : (𝔼 x : ↥(composeSet I I')ᶜ → X, restrictFix (composeSet I I')
      (composeVals I I' w w') f x * ∏ j, P' (composeEquiv I I' j) (x j)) =
      𝔼 y : ↥I'ᶜ → X, restrictFix I' w' g y * ∏ i : ↥I'ᶜ, P' i (y i) := by
    symm
    refine Fintype.expect_equiv
      (Equiv.arrowCongr (composeEquiv I I').symm (Equiv.refl X)) _ _ fun y => ?_
    have hy : (Equiv.arrowCongr (composeEquiv I I').symm (Equiv.refl X)) y =
        fun j => y (composeEquiv I I' j) := by
      funext j
      simp [Equiv.arrowCongr_apply]
    rw [hy, hg, restrictFix_compose I I' w w' f y]
    congr 1
    exact (Fintype.prod_equiv (composeEquiv I I') (fun j => P' (composeEquiv I I' j)
      (y (composeEquiv I I' j))) (fun i => P' i (y i)) fun j => rfl).symm
  rw [hEq]
  exact hb

open scoped Classical in


theorem compose_variable [Nonempty X] (νs νρ : FinProb X) {a₀ δ₁ c₁ T t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (ha₀ : 0 ≤ a₀)
    (ha₀1 : a₀ ≤ 1) (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ ≤ 1) (hc₁ : 0 ≤ c₁) (hT : T = 2 * c₁)
    (hbar : ∀ a, (1 - a₀ * t) * νρ.prob a =
      (1 - a₀) * νs.prob a + a₀ * (1 - t) * (FinProb.uniform (α := X)).prob a)
    (f : (ι → X) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hval : T ≤ (subsetExpect (1 - a₀) (by linarith) (by linarith) fun I =>
      (νs.pi ↥I).cexpect fun z => (((RestrictedPolynomials.TrackB.val (restrictFix I z f) (restrictFix I z f)
        (restrictFix I z f) (restrictFix I z f)).re : ℝ) : ℂ)).re)
    (hsw : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (F : (κ → X) → ℂ), (∀ x, ‖F x‖ ≤ 1) →
      l2sq F ≤ 1 → c₁ ≤ (RestrictedPolynomials.TrackB.val F F F F).re →
      δ₁ ≤ (subsetExpect (1 - t) (by linarith) (by linarith) fun I =>
        ((FinProb.uniform (α := X)).pi ↥I).cexpect fun z =>
          if ∃ P : ↥Iᶜ → X → ℂ, (∀ i, 𝔼 a : X, ‖P i a‖ ^ 2 ≤ 1) ∧
              δ₁ ≤ ‖𝔼 x : ↥Iᶜ → X, restrictFix I z F x * star (∏ i, P i (x i))‖
            then (1 : ℂ) else 0).re)
    : c₁ * δ₁ ≤ (subsetExpect (1 - a₀ * t) (by nlinarith) (by nlinarith)
        (fun I => (νρ.pi ↥I).cexpect (badC f δ₁ I))).re := by
  have ha1 : 0 ≤ 1 - a₀ := by linarith
  have ha1' : 1 - a₀ ≤ 1 := by linarith
  have hd1 : 0 ≤ 1 - t := by linarith
  have hd1' : 1 - t ≤ 1 := by linarith
  let v : ∀ I : Finset ι, (↥I → X) → ℝ := fun I z => (RestrictedPolynomials.TrackB.val (restrictFix I z f) (restrictFix I z f)
    (restrictFix I z f) (restrictFix I z f)).re
  let g : ∀ I : Finset ι, (↥I → X) → ℂ := fun I z => if c₁ ≤ v I z then (1 : ℂ) else 0
  let Inner : ∀ I : Finset ι, (↥I → X) → ℂ := fun I w =>
    subsetExpect (ι := ↥Iᶜ) (1 - t) hd1 hd1' fun I' =>
      ((FinProb.uniform (α := X)).pi ↥I').cexpect fun w' =>
        badC f (δ₁) (composeSet I I') (composeVals I I' w w')
  have hg_re : ∀ I z, (g I z).re = if c₁ ≤ v I z then 1 else 0 := by
    intro I z
    simp only [g]
    split_ifs <;> simp

  have hA := nested_affine (ι := ι) (1 - a₀) ha1 ha1' νs
    (fun I z => ((v I z : ℝ) : ℂ)) g 1 c₁ 1 (fun I z => by
      rw [hg_re]
      have h1 : v I z ≤ 1 := val_re_le_one _ (fun x => hf _)
      simp only [Complex.ofReal_re, one_mul]
      split_ifs with hc
      · linarith
      · linarith [not_le.1 hc])

  have hB := nested_affine (ι := ι) (1 - a₀) ha1 ha1' νs g Inner δ₁ 0 1 (fun I z => by
    rw [hg_re]
    by_cases hc : c₁ ≤ v I z
    · rw [if_pos hc]
      have hs := hsw (↥Iᶜ) (restrictFix I z f) (fun x => hf _)
        (l2sq_le_one _ (fun x => hf _)) hc
      have hm := nested_affine (ι := ↥Iᶜ) (1 - t) hd1 hd1' (FinProb.uniform (α := X))
        (fun I' w' => if ∃ P : ↥I'ᶜ → X → ℂ, (∀ i, 𝔼 a : X, ‖P i a‖ ^ 2 ≤ 1) ∧
              δ₁ ≤ ‖𝔼 x : ↥I'ᶜ → X, restrictFix I' w' (restrictFix I z f) x *
                star (∏ i, P i (x i))‖ then (1 : ℂ) else 0)
        (fun I' w' => badC f (δ₁) (composeSet I I') (composeVals I I' z w'))
        1 0 1 (fun I' w' => by
          by_cases hc' : ∃ P : ↥I'ᶜ → X → ℂ, (∀ i, 𝔼 a : X, ‖P i a‖ ^ 2 ≤ 1) ∧
              δ₁ ≤ ‖𝔼 x : ↥I'ᶜ → X, restrictFix I' w' (restrictFix I z f) x *
                star (∏ i, P i (x i))‖
          · obtain ⟨P, hP, hn⟩ := hc'
            rw [if_pos ⟨P, hP, hn⟩]
            rw [badC_re_of _ _ _ _ (swap_to_bad f hf I z I' w' P hP hn)]
            simp
          · rw [if_neg hc']
            simp only [Complex.zero_re, mul_zero, zero_add, one_mul]
            exact badC_re_nonneg _ _ _ _)
      simp only [one_mul, zero_add] at hm
      rw [mul_one, zero_add, one_mul]
      exact hs.trans hm
    · rw [if_neg hc]
      simp only [mul_zero, zero_add, one_mul]
      exact nested_nonneg (ι := ↥Iᶜ) (1 - t) hd1 hd1' _ _ fun I' w' => badC_re_nonneg _ _ _ _)
  have hnest := nested_restriction_law (ι := ι) ha₀ ha₀1 ht ht1 νs
    (FinProb.uniform (α := X)) νρ hbar (fun J u => badC f (δ₁) J u)
  have hEg : c₁ ≤ (subsetExpect (1 - a₀) ha1 ha1' fun I =>
      (νs.pi ↥I).cexpect (g I)).re := by
    simp only [one_mul] at hA
    linarith
  have key : c₁ * δ₁ ≤ (subsetExpect (1 - a₀) ha1 ha1' fun I =>
      (νs.pi ↥I).cexpect (Inner I)).re := by
    simp only [zero_add, one_mul] at hB
    nlinarith
  have hcongr := congrArg Complex.re hnest
  exact le_of_le_of_eq key hcongr

end Step5

end GreenL2Composition

end


section

/- GreenL2Event -/
open Finset RestrictedPolynomials RestrictedPolynomials.TrackB

open scoped BigOperators

open GreenRestrictionDictionary (fullGood avg_subtype uniform_words bernoulli_sum X)

noncomputable section

namespace GreenL2Event

theorem extend_witness (n : ℕ) (δ : ℝ) (f : (Fin n → X) → ℝ) (I : Finset (Fin n)) (z : Fin n → X)
    (P : ↥Iᶜ → X → ℂ) (hP : ∀ i, 𝔼 a, ‖P i a‖ ^ 2 ≤ 1)
    (corr : δ ≤ ‖𝔼 x, restrictFix I (fun i => z i) (fun v => (f v:ℂ)) x * ∏ i, P i (x i)‖) :
    fullGood n δ f Iᶜ z := by
  classical
  let Q (i : Fin n) (a : X) := if h : i ∈ Iᶜ then P ⟨i,h⟩ a else 0
  refine ⟨Q,?_,?_⟩
  · intro i
    by_cases hi : i ∈ Iᶜ
    · have h := hP ⟨i,hi⟩
      rw [Fintype.expect_eq_sum_div_card] at h
      simpa only [Q,dif_pos hi,ZMod.card,Nat.cast_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<3),one_mul] using h
    · simp only [Q,dif_neg hi,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),Finset.sum_const_zero]
      norm_num
  have prod (w : Fin n → X) : (∏ i ∈ Iᶜ, Q i (w i)) = ∏ i : ↥Iᶜ, P i (w i) := by
    rw [← Finset.prod_coe_sort]
    apply Finset.prod_congr rfl
    intro a _
    exact dif_pos a.2
  have pt (w : Fin n → X) : glueFix I (fun i => z i) (fun i => w i) =
      fun i => if i∈Iᶜ then w i else z i := by
    funext i
    by_cases hi : i ∈ I <;> simp [glueFix,hi]
  let A (x : ↥Iᶜ → X) := restrictFix I (fun i => z i) (fun v => (f v:ℂ)) x * ∏ i, P i (x i)
  change δ ≤ ‖𝔼 x, A x‖ at corr
  rw [← avg_subtype Iᶜ A,Fintype.expect_eq_sum_div_card] at corr
  simpa only [A,restrictFix,pt,← prod,Fintype.card_fun,ZMod.card,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using corr

open scoped Classical in

def subGood (n : ℕ) (δ : ℝ) (f : (Fin n → X) → ℝ) (I : Finset (Fin n)) (v : I → X) : Prop :=
  ∃ P : ↥Iᶜ → X → ℂ, (∀ i, 𝔼 a, ‖P i a‖ ^ 2 ≤ 1) ∧
    δ ≤ ‖𝔼 x, restrictFix I v (fun t => (f t:ℂ)) x * ∏ i, P i (x i)‖

open scoped Classical in

private theorem indicator_real {κ : Type*} [Fintype κ] (G : κ → Prop) :
    (𝔼 k, if G k then (1:ℂ) else 0).re = 𝔼 k, if G k then (1:ℝ) else 0 := by
  classical
  have equality (k : κ) : (if G k then (1:ℂ) else 0) = ((if G k then (1:ℝ) else 0 : ℝ):ℂ) := by
    by_cases h : G k <;> simp [h]
  simp_rw [equality,← Complex.ofReal_expect,Complex.ofReal_re]

open scoped Classical in

private theorem event_fraction (n : ℕ) (G : (Fin n → X) → Prop) :
    (𝔼 z, if G z then (1:ℝ) else 0) = ({z | G z}.ncard : ℝ)/(3:ℝ)^n := by
  classical
  rw [Fintype.expect_eq_sum_div_card]
  have eqset : ({z | G z} : Set (Fin n → X)).toFinset = univ.filter G := by ext; simp
  simp only [Set.ncard_eq_toFinset_card',eqset,Finset.sum_boole,Fintype.card_fun,
    ZMod.card,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]

open scoped Classical in

theorem frozen_probability (n : ℕ) (δ : ℝ) (f : (Fin n → X) → ℝ) (I : Finset (Fin n)) :
    (((FinProb.uniform (α := X)).pi ↥I).cexpect
      (fun z => if subGood n δ f I z then (1:ℂ) else 0)).re ≤
      ({z | fullGood n δ f Iᶜ z}.ncard : ℝ)/(3:ℝ)^n := by
  classical
  rw [uniform_words,indicator_real,← avg_subtype I,← event_fraction]
  apply Finset.expect_le_expect
  intro z _
  by_cases e : subGood n δ f I (fun i => z i)
  · obtain ⟨P,pb,hp⟩ := e
    have good := extend_witness n δ f I z P pb hp
    simp only [if_pos good]
    split <;> norm_num
  · simp only [if_neg e]; split <;> norm_num

theorem restriction_exact (n : ℕ) (δ : ℝ) (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    (f : (Fin n → X) → ℝ) {p d : ℝ} (hp : δ ≤ p) (hdc : δ ≤ d)
    (good : p ≤ (subsetExpect (1-δ) (by linarith) (by linarith) (fun I =>
      ((FinProb.uniform (α:=X)).pi ↥I).cexpect (GreenL2Composition.badC (fun v => (f v:ℂ)) d I))).re) :
    δ ≤ ∑ J : Finset (Fin n), δ^J.card*(1-δ)^(n-J.card)*
      (({z | fullGood n δ f J z}.ncard : ℝ)/(3:ℝ)^n) := by
  classical
  let G (I : Finset (Fin n)) := ((FinProb.uniform (α := X)).pi ↥I).cexpect
    (fun z => if subGood n δ f I z then (1:ℂ) else 0)
  have mono : ∀ (I : Finset (Fin n)) (v : I → X),
      (GreenL2Composition.badC (fun w => (f w:ℂ)) d I v).re ≤
      (if subGood n δ f I v then (1:ℂ) else 0).re := by
    intro I v
    unfold GreenL2Composition.badC
    split_ifs with hb hc hc
    · exact le_rfl
    · obtain ⟨P,hP,hv⟩ := hb
      exact False.elim (hc ⟨P,hP,hdc.trans hv⟩)
    · norm_num
    · exact le_rfl
  have gm : δ ≤ (subsetExpect (1-δ) (by linarith) (by linarith) G).re := by
    apply (hp.trans good).trans
    rw [bernoulli_sum,bernoulli_sum,Complex.re_sum,Complex.re_sum]
    apply Finset.sum_le_sum
    intro I _
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
    simp only [G,FinProb.cexpect,Complex.re_sum,Complex.re_ofReal_mul]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (mono I v) (((FinProb.uniform (α:=X)).pi ↥I).nonneg v)
  rw [subsetExpect_compl,bernoulli_sum,Complex.re_sum] at gm
  apply gm.trans
  apply Finset.sum_le_sum
  intro J _
  have H := frozen_probability n δ f Jᶜ
  change (G Jᶜ).re ≤ _ at H
  simp only [compl_compl] at H
  simp only [sub_sub_cancel,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Finset.card_compl,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left H (mul_nonneg (pow_nonneg hd _) (pow_nonneg (sub_nonneg.mpr hd1) _))

end GreenL2Event

end


section

/- GreenTernarySwapDirect -/
open Finset RestrictedPolynomials RestrictedPolynomials.TrackB

open scoped BigOperators

noncomputable section

namespace GreenTernarySwapDirect

abbrev X := ZMod 3

open scoped Classical in

theorem swap_inverse : OMA.R_Green17_green_17_variants_bklm_R1_H1_R1.H2 := by
  classical
  intro α ha ha1
  let a := min α (1/2)
  have a0 : 0 < a := lt_min ha (by norm_num)
  have a1 : a ≤ 1/2 := min_le_right _ _
  have aa : a ≤ α := min_le_left _ _
  obtain ⟨K, swap⟩ := GreenVariableSwap.swap_at_density
  refine ⟨k6CAlpha a 16 K, one_le_k6CAlpha a0 a1 _ _ (by norm_num), ?_⟩
  intro η hη hη1
  let c := η ^ (2*16 : ℕ) / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have ht : η ^ (2*16 : ℕ) ≤ η :=
    pow_le_of_le_one hη.le hη1 (by norm_num)
  let e := c ^ (1/4:ℝ)
  have he0 : 0 < e := Real.rpow_pos_of_pos hc _
  have he4 : e^4 = c := by
    rw [show e = c^(1/4:ℝ) from rfl, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    norm_num
  have hc1 : c ≤ 1 := (half_le_self (pow_nonneg hη.le (2*16))).trans (ht.trans hη1)
  have he1 : e ≤ 1 := Real.rpow_le_one hc.le hc1 (by norm_num)
  obtain ⟨d,hd,hd1,bound,hswap⟩ := swap e 1 he0 he1 he1
  rw [mul_one] at bound
  let s := min (a*d) (min (d^1400/2) (c*d*d^1400/2))
  have s0 : 0 < s := lt_min (mul_pos a0 hd) (lt_min (by positivity) (by positivity))
  have sd : s ≤ a*d := min_le_left _ _
  have sα : s ≤ α*d := sd.trans (mul_le_mul_of_nonneg_right aa hd.le)
  have sh : s ≤ 1/2 := sd.trans ((mul_le_of_le_one_right a0.le hd1).trans a1)
  have s2 : s ≤ d^1400 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have s3 : s ≤ c*d*d^1400 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hb := k6_L_le_deltaStar_sq_half a0 a1 (N:=16) (K:=K) (by norm_num)
    hη hη1 hd hd1 bound
  change Real.exp _ ≤ s^2/2 at hb
  refine ⟨s, ?_, sh, ?_⟩
  · rw [neg_mul] at hb
    exact hb.trans (by nlinarith [mul_nonneg s0.le (show 0 ≤ 1-s by linarith)])
  intro n f hf hv
  let F (w : Fin n → X) : ℂ := (f w : ℂ)
  let U : FinProb X := FinProb.uniform
  have hF : ∀ w, ‖F w‖ ≤ 1 := by simpa only [F,Complex.norm_real,Real.norm_eq_abs] using hf
  have hval := (GreenSwapDictionary.exact_box α ha.le ha1 n f).symm
  let t := s/α
  have tp : 0 ≤ t := div_nonneg s0.le ha.le
  have td : t ≤ d := (div_le_iff₀ ha).mpr (by simpa only [mul_comm] using sα)
  have ts : α*t = s := by dsimp [t]; field_simp
  have hbar : ∀ x, (1-α*t)*U.prob x =
      (1-α)*U.prob x + α*(1-t)*(FinProb.uniform (α:=X)).prob x := by
    intro x
    change (1-α*t)*U.prob x = (1-α)*U.prob x + α*(1-t)*U.prob x
    ring
  have h5 := GreenL2Composition.compose_variable U U (a₀:=α) (δ₁:=d) (c₁:=c)
    (T:=η^(2*16:ℕ)) tp (td.trans hd1) ha.le ha1 hd hd1 hc.le (by dsimp [c]; ring) hbar F hF
    (le_trans (ht.trans hv) hval.le)
    (fun κ _ _ g hg hl hv' => hswap t tp td X κ g hg hl (he4 ▸ hv'))
  have ss : s ≤ c*d := s3.trans ((half_le_self (by positivity)).trans
    (mul_le_of_le_one_right (mul_nonneg hc.le hd.le) (pow_le_one₀ hd.le hd1)))
  have sd' : s ≤ d := sα.trans (mul_le_of_le_one_left hd.le ha1)
  refine GreenL2Event.restriction_exact n s s0.le (by linarith) f ss sd' ?_
  convert h5 using 2 <;> simp only [ts,U,F]

end GreenTernarySwapDirect

end

end


end

end

end

end

end

end

end

end

end

end

end

end

end

end

end

end

end

end

end

end


end

end

end

theorem Green17_green_17_variants_bklm_R1_H1_case2Proof : OMA.R_Green17_green_17_variants_bklm_R1_H1_R1.H2 := GreenTernarySwapDirect.swap_inverse

end OMACombCase2


theorem OMA.solution : OMA.R_Green17_green_17_variants_bklm_R1.H1 :=
  OMA.R_Green17_green_17_variants_bklm_R1_H1_R1.main OMACombCase1.Green17_green_17_variants_bklm_R1_H1_case1Proof OMACombCase2.Green17_green_17_variants_bklm_R1_H1_case2Proof
