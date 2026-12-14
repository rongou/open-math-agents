import OMAStatements.S_mo_158726
import Mathlib

-- Problem: mo-158726
-- Upstream: https://mathoverflow.net/questions/158726
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_158726

open OMA.S_mo_158726
open scoped BigOperators

lemma dot_eq_sum {n : Nat} (u v : Fin n → Int) :
    intDot u v = ∑ i, u i * v i := by
  induction n with
  | zero => simp [intDot]
  | succ n ih =>
    rw [intDot, Fin.sum_univ_succ, ih]

lemma finSum_eq_sum {K : Type} [Field K] {n : Nat} (f : Fin n → K) :
    finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum, Fin.sum_univ_succ, ih]

lemma simplex_mul_self (n : Nat) :
    intMatMul (simplexVertexMat n) (simplexVertexMat n) = intMatId n := by
  cases n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n =>
    funext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;>
      refine Fin.cases ?_ (fun j' => ?_) j <;>
      rw [intMatMul, dot_eq_sum, Fin.sum_univ_succ] <;>
      simp [simplexVertexMat, intMatId, Finset.sum_ite_eq']
    exact Ne.symm (Fin.succ_ne_zero _)

lemma ray_not_unimodular : ¬ IsUnimodular a1RayMat := by
  rintro ⟨B, h, _⟩
  have e := congrFun (congrFun h (1 : Fin 2)) (1 : Fin 2)
  change 0 * B 0 1 + (2 * B 1 1 + 0) = 1 at e
  omega

lemma monoid_height_nonneg (g : Int × Int) (hg : InA1DualMonoid g) :
    0 ≤ g.1 + g.2 := by
  unfold InA1DualMonoid at hg
  omega

lemma monoid_height_zero (g : Int × Int) (hg : InA1DualMonoid g)
    (h : g.1 + g.2 = 0) : g = (0, 0) := by
  unfold InA1DualMonoid at hg
  apply Prod.ext <;> dsimp <;> omega

lemma atom_eq_generator (g1 g2 u : Int × Int)
    (h1 : InA1DualMonoid g1) (h2 : InA1DualMonoid g2)
    (hu : u.1 + u.2 = 1) (a b : Nat)
    (ha : u.1 = (a : Int) * g1.1 + (b : Int) * g2.1)
    (hb : u.2 = (a : Int) * g1.2 + (b : Int) * g2.2) :
    u = g1 ∨ u = g2 := by
  have q1 := monoid_height_nonneg g1 h1
  have q2 := monoid_height_nonneg g2 h2
  have hsum : (a : Int) * (g1.1 + g1.2) + (b : Int) * (g2.1 + g2.2) = 1 := by
    calc
      _ = u.1 + u.2 := by rw [ha, hb]; ring
      _ = 1 := hu
  have p1 : 0 ≤ (a : Int) * (g1.1 + g1.2) := mul_nonneg (by exact_mod_cast Nat.zero_le a) q1
  have p2 : 0 ≤ (b : Int) * (g2.1 + g2.2) := mul_nonneg (by exact_mod_cast Nat.zero_le b) q2
  have disappear (g : Int × Int) (hg : InA1DualMonoid g) (c : Nat)
      (hc : (c : Int) * (g.1 + g.2) = 0) :
      (c : Int) * g.1 = 0 ∧ (c : Int) * g.2 = 0 := by
    rcases mul_eq_zero.mp hc with hc | hc
    · simp [hc]
    · rw [monoid_height_zero g hg hc]
      simp
  rcases (show ((a : Int) * (g1.1 + g1.2) = 1 ∧ (b : Int) * (g2.1 + g2.2) = 0) ∨
      ((a : Int) * (g1.1 + g1.2) = 0 ∧ (b : Int) * (g2.1 + g2.2) = 1) by omega) with hc | hc
  · have : (a : Int) = 1 := by
      have : (a : Int) ≠ 0 := by intro h; simp [h] at hc
      have : g1.1 + g1.2 ≠ 0 := by intro h; simp [h] at hc
      nlinarith [mul_nonneg (show 0 ≤ (a : Int) - 1 by omega)
        (show 0 ≤ g1.1 + g1.2 - 1 by omega)]
    obtain ⟨h3, h4⟩ := disappear g2 h2 b hc.2
    left
    apply Prod.ext <;> simp [ha, hb, this, h3, h4]
  · have : (b : Int) = 1 := by
      have : (b : Int) ≠ 0 := by intro h; simp [h] at hc
      have : g2.1 + g2.2 ≠ 0 := by intro h; simp [h] at hc
      nlinarith [mul_nonneg (show 0 ≤ (b : Int) - 1 by omega)
        (show 0 ≤ g2.1 + g2.2 - 1 by omega)]
    obtain ⟨h3, h4⟩ := disappear g1 h1 a hc.1
    right
    apply Prod.ext <;> simp [ha, hb, this, h3, h4]

lemma not_generated_two : ¬ ∃ g1 g2 : Int × Int, GeneratedByTwo g1 g2 := by
  rintro ⟨g1, g2, h1, h2, h⟩
  have atom (u : Int × Int) (hu : InA1DualMonoid u) (hu' : u.1 + u.2 = 1) :
      u = g1 ∨ u = g2 := by
    obtain ⟨a, b, ha, hb⟩ := h u hu
    exact atom_eq_generator g1 g2 u h1 h2 hu' a b ha hb
  have hA := atom (0, 1) (by norm_num [InA1DualMonoid]) (by norm_num)
  have hB := atom (1, 0) (by norm_num [InA1DualMonoid]) (by norm_num)
  have hC := atom (2, -1) (by norm_num [InA1DualMonoid]) (by norm_num)
  rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hC with hC | hC <;>
    subst_vars <;> norm_num at *

lemma face_euler (K : Type) [Field K] (n : Nat)
    (f : LaurentPoly K n) (ℓ : Fin n → Int) (d : Int) (z : Fin n → K) :
    finSum (fun i : Fin n => (ℓ i : K) * laurentEval (OMA.S_mo_158726.logDeriv i (faceRestrict ℓ d f)) z) =
      (d : K) * laurentEval (faceRestrict ℓ d f) z := by
  simp only [finSum_eq_sum]
  induction f with
  | nil => simp [faceRestrict, OMA.S_mo_158726.logDeriv, laurentEval]
  | cons p f ih =>
    obtain ⟨c, m⟩ := p
    by_cases hm : intDot ℓ m = d
    · simp only [faceRestrict, hm, if_true, OMA.S_mo_158726.logDeriv, laurentEval]
      have hdot : (∑ i : Fin n, (ℓ i : K) * (m i : K)) = (d : K) := by
        rw [← hm, dot_eq_sum]
        simp
      calc
        _ = (∑ i : Fin n, (ℓ i : K) * (m i : K) * (c * monomEval m z)) +
              ∑ i : Fin n, (ℓ i : K) * laurentEval (OMA.S_mo_158726.logDeriv i (faceRestrict ℓ d f)) z := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [← Finset.sum_mul, hdot, ih]; ring
    · simpa only [faceRestrict, hm, if_false] using ih

lemma transversal_iff (K : Type) [Field K] (n : Nat)
    (I : Fin n → Prop) (grad : Fin n → K) :
    TransversalToStratum I grad ↔ ∃ j : Fin n, ¬ I j ∧ grad j ≠ 0 := by
  classical
  constructor
  · intro h
    by_contra hn
    have hz : ∀ j, ¬ I j → grad j = 0 := by
      intro j hj
      by_contra hne
      exact hn ⟨j, hj, hne⟩
    have h1 := (h 1 (fun j => -grad j) (by intro j hj; simp [hz j hj]) (by simp)).1
    exact one_ne_zero h1
  · rintro ⟨j, hj, hj'⟩ a b hb hab
    have h0 := hab j
    rw [hb j hj, add_zero] at h0
    have ha := (mul_eq_zero.mp h0).resolve_right hj'
    exact ⟨ha, fun i => by simpa [ha] using hab i⟩

lemma subcone1_unimodular : IsUnimodular a1Subcone1 := by
  refine ⟨!![1, -1; 0, 1], ?_, ?_⟩ <;> funext i j <;> fin_cases i <;> fin_cases j <;> decide

lemma subcone2_unimodular : IsUnimodular a1Subcone2 := by
  refine ⟨!![2, -1; -1, 1], ?_, ?_⟩ <;> funext i j <;> fin_cases i <;> fin_cases j <;> decide

end OMA.Aux_mo_158726

open OMA.S_mo_158726 OMA.Aux_mo_158726 in
theorem OMA.solution : type_of% @OMA.S_mo_158726.main := by
  refine ⟨⟨fun n => ⟨simplexVertexMat n, simplex_mul_self n, simplex_mul_self n⟩,
    ray_not_unimodular, not_generated_two⟩, ?_, ?_, ?_⟩
  · intro K _ n
    exact ⟨face_euler K n, fun I _ grad => transversal_iff K n I grad⟩
  · intro K _ htwo
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z1 z2 _ hz2 _
      exact Or.inr (by simpa [tangentGrad] using hz2)
    · simp [tangentF, tangentGrad]
    · intro z1 z2 _ hz2 _
      exact Or.inr (by simpa [sncGrad] using hz2)
    · intro z1 hz1
      have hne : z1 ≠ 0 := by
        intro h
        simp [sncG, h] at hz1
      exact mul_ne_zero htwo hne
    · intro z2 _
      simp [sncGrad]
    · simp [sncG]
  · exact ⟨subcone1_unimodular, subcone2_unimodular,
      fun m => by unfold pullbackExceptionalIntersection; ring⟩
