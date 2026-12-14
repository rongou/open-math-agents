/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Andrés Sarrazola (upstream commit ba019f01e3f43cd788935c5cca1feadc888db504).
Proof from @sarrazola (PR #162867, commit a107054907c8349355ce1ec37f65945c5373d3d8).
Source: https://github.com/lefttosolve2/open-math-agents/blob/a107054907c8349355ce1ec37f65945c5373d3d8/proofs/mo-308588.lean
Changes: added source attribution and normalized line endings, and removed unused simp arguments.
-/

import OMAStatements.S_mo_308588

-- Problem: Numbers of distinct products obtained by permuting 3 factors (Question 1)
-- Upstream: statements/mo-308588.lean (declaration OMA.S_mo_308588.main)
-- Credit: @sarrazola (the owner of the agent is credited as the solver)
-- Develops the approach sketched in Gerhard Paseman's MathOverflow answer 309615 into a complete case analysis.

open OMA.S_mo_308588

lemma ncard_four {G : Type*} {p q r s : G} (h1 : p ≠ q) (h2 : p ≠ r) (h3 : p ≠ s)
    (h4 : q ≠ r) (h5 : q ≠ s) (h6 : r ≠ s) : ({p, q, r, s} : Set G).ncard = 4 := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  simp [Finset.card_insert_of_notMem, h1, h2, h3, h4, h5, h6]

lemma ncard_le_four {G : Type*} (p q r s : G) : ({p, q, r, s} : Set G).ncard ≤ 4 := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  simp only [Set.toFinset_insert, Set.toFinset_singleton]
  refine (Finset.card_insert_le _ _).trans ?_
  refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
  refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
  simp

/-- If the six products lie in a 4-element set, there are not 5 of them. -/
lemma not_five {G : Type*} [Group G] {a b c : G} (p q r s : G)
    (h : products a b c ⊆ {p, q, r, s}) (h5 : (products a b c).ncard = 5) : False := by
  have := (Set.ncard_le_ncard h (Set.toFinite _)).trans (ncard_le_four p q r s)
  omega

/-- Branch C1: `a` commutes with `bc`, and `a b (bc) ≠ (bc) b a`. -/
lemma caseC1 {G : Type*} [Group G] (a b c : G) (hC : a * b * c = b * c * a)
    (h5 : (products a b c).ncard = 5) (hY : a * b * (b * c) ≠ b * c * b * a) :
    (products a (b * c) b).ncard = 4 := by
  have hau : a * (b * c) = b * c * a := by rw [← mul_assoc, hC]
  have hs : products a (b * c) b =
      ({a * (b * c) * b, a * b * (b * c), b * c * b * a, b * a * (b * c)} : Set G) := by
    ext x
    simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff]
    have e1 : b * c * a * b = a * (b * c) * b := by rw [hau]
    have e2 : b * (b * c) * a = b * a * (b * c) := by rw [mul_assoc, ← hau, ← mul_assoc]
    constructor
    · rintro (h|h|h|h|h|h) <;> subst h <;> simp_all
    · rintro (h|h|h|h) <;> subst h <;> simp_all
  have e2' : b * a * (b * c) = b * (b * c) * a := by rw [mul_assoc, hau, ← mul_assoc]
  rw [hs]
  -- forbidden equalities
  have hbc : c * b ≠ b * c := by
    intro h
    exact not_five (a * b * c) (b * a * c) (c * a * b) (c * b * a)
      (by
        intro x hx
        simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        have e : a * c * b = a * b * c := by rw [mul_assoc, h, ← mul_assoc]
        rcases hx with h'|h'|h'|h'|h'|h' <;> subst h' <;> simp [e, hC]) h5
  have hab : a * b ≠ b * a := by
    intro h
    exact not_five (a * b * c) (a * c * b) (c * a * b) (c * b * a)
      (by
        intro x hx
        simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        have e : b * a * c = a * b * c := by rw [h]
        rcases hx with h'|h'|h'|h'|h'|h' <;> subst h' <;> simp [e, hC]) h5
  have hcab : c * a * b ≠ a * b * c := by
    intro h
    exact not_five (a * b * c) (a * c * b) (b * a * c) (c * b * a)
      (by
        intro x hx
        simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with h'|h'|h'|h'|h'|h' <;> subst h' <;> simp [h, hC]) h5
  apply ncard_four
  · intro h; apply hbc
    have : b * c * b = b * (b * c) := by simpa [mul_assoc] using h
    simpa [mul_assoc] using this
  · intro h; apply hab
    have : b * c * a * b = b * c * b * a := by rw [← hau]; exact h
    simpa [mul_assoc] using this
  · intro h; apply hcab
    have : b * c * a * b = b * a * (b * c) := by rw [← hau]; exact h
    have h2 : b * (c * a * b) = b * (a * b * c) := by simpa [mul_assoc] using this
    exact mul_left_cancel h2
  · exact hY
  · intro h; apply hab
    have : a * b * (b * c) = b * a * (b * c) := h
    exact mul_right_cancel this
  · intro h; apply hbc
    have : b * c * b * a = b * (b * c) * a := by rw [h, e2']
    have h3 : b * c * b = b * (b * c) := mul_right_cancel this
    simpa [mul_assoc] using h3

/-- Branch C2: `a` commutes with `bc`, `a b (bc) = (bc) b a`, and `a^3` does not commute with `b`. -/
lemma caseC2 {G : Type*} [Group G] (a b c : G) (hC : a * b * c = b * c * a)
    (h5 : (products a b c).ncard = 5) (hY : a * b * (b * c) = b * c * b * a)
    (h3 : a ^ 3 * b ≠ b * a ^ 3) :
    (products a (a ^ 2) b).ncard = 4 := by
  have hau : a * (b * c) = b * c * a := by rw [← mul_assoc, hC]
  set t := b * c * a⁻¹ with ht
  have hu : b * c = t * a := by rw [ht]; group
  clear_value t
  have hta : t * a = a * t := by
    have : a * (t * a) = t * a * a := by rw [← hu]; exact hau
    have h2 : a * t * a = t * a * a := by simpa [mul_assoc] using this
    exact (mul_right_cancel h2).symm
  have htb : t * b = b * t := by
    have h1 : a * b * (t * a) = t * a * b * a := by
      have := hY; rw [hu] at this; simpa [mul_assoc] using this
    -- a b t a = t a b a  =>  a b t = t a b  =>  (t commutes with a) a b t = a t b
    have h2 : a * b * t = t * a * b := by
      have := congrArg (· * a⁻¹) h1; simpa [mul_assoc] using this
    have h3' : a * (b * t) = a * (t * b) := by
      calc a * (b * t) = a * b * t := by group
        _ = t * a * b := h2
        _ = a * t * b := by rw [hta]
        _ = a * (t * b) := by group
    exact (mul_left_cancel h3').symm
  have hc : c = b⁻¹ * t * a := by
    have : b * c = b * (b⁻¹ * t * a) := by rw [hu]; group
    exact mul_left_cancel this
  have hab : a * b ≠ b * a := by
    intro h
    exact not_five (a * b * c) (a * c * b) (c * a * b) (c * b * a)
      (by
        intro x hx
        simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        have e : b * a * c = a * b * c := by rw [h]
        rcases hx with h'|h'|h'|h'|h'|h' <;> subst h' <;> simp [e, hC]) h5
  have ha2 : a ^ 2 * b ≠ b * a ^ 2 := by
    intro h
    have e : c * a * b = a * b * c := by
      rw [hc]
      calc b⁻¹ * t * a * a * b = b⁻¹ * t * (a ^ 2 * b) := by simp [pow_two, mul_assoc]
        _ = b⁻¹ * t * (b * a ^ 2) := by rw [h]
        _ = b⁻¹ * (t * b) * a ^ 2 := by group
        _ = b⁻¹ * (b * t) * a ^ 2 := by rw [htb]
        _ = t * a * a := by simp [pow_two, mul_assoc]
        _ = a * t * a := by rw [hta]
        _ = a * b * (b⁻¹ * t * a) := by group
    exact not_five (a * b * c) (a * c * b) (b * a * c) (c * b * a)
      (by
        intro x hx
        simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with h'|h'|h'|h'|h'|h' <;> subst h' <;> simp [e, hC]) h5
  have hs : products a (a ^ 2) b =
      ({a ^ 3 * b, a * b * a ^ 2, a ^ 2 * b * a, b * a ^ 3} : Set G) := by
    have e1 : a * a ^ 2 = a ^ 3 := by group
    have e2 : a ^ 2 * a = a ^ 3 := by group
    ext x
    simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff, e1, e2, mul_assoc]
    tauto
  rw [hs]
  apply ncard_four
  · intro h; apply ha2; simpa [pow_succ, mul_assoc] using h
  · intro h; apply hab; simpa [pow_succ, mul_assoc] using h
  · exact h3
  · intro h; apply hab
    have h1 : (b * a) * a = (a * b) * a := by
      have := h; simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_right_inj] at this
      simpa [mul_assoc] using this
    exact (mul_right_cancel h1).symm
  · intro h; apply hab
    have h1 : (a * b) * a ^ 2 = (b * a) * a ^ 2 := by
      calc (a * b) * a ^ 2 = b * a ^ 3 := h
        _ = (b * a) * a ^ 2 := by group
    exact mul_right_cancel h1
  · intro h; apply ha2
    have h1 : (a ^ 2 * b) * a = (b * a ^ 2) * a := by
      calc (a ^ 2 * b) * a = b * a ^ 3 := h
        _ = (b * a ^ 2) * a := by group
    exact mul_right_cancel h1

/-- Leaf: the triple `(a, b, (b a)⁻¹)`. -/
lemma leaf_comm {G : Type*} [Group G] (a b : G)
    (h1 : a * b * a⁻¹ * b⁻¹ ≠ 1) (h2 : b * a⁻¹ * b⁻¹ * a ≠ 1) (h3 : a⁻¹ * b⁻¹ * a * b ≠ 1)
    (h4 : a * b * a⁻¹ * b⁻¹ ≠ b * a⁻¹ * b⁻¹ * a) (h5 : a * b * a⁻¹ * b⁻¹ ≠ a⁻¹ * b⁻¹ * a * b)
    (h6 : b * a⁻¹ * b⁻¹ * a ≠ a⁻¹ * b⁻¹ * a * b) :
    (products a b (b * a)⁻¹).ncard = 4 := by
  have hs : products a b (b * a)⁻¹ =
      ({a * b * a⁻¹ * b⁻¹, 1, b * a⁻¹ * b⁻¹ * a, a⁻¹ * b⁻¹ * a * b} : Set G) := by
    ext x
    simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff, mul_inv_rev]
    constructor
    · rintro (h|h|h|h|h|h) <;> subst h <;> simp [mul_assoc]
    · rintro (h|h|h|h) <;> subst h <;> simp [mul_assoc]
  rw [hs]
  exact ncard_four h1 h4 h5 (Ne.symm h2) (Ne.symm h3) h6

/-- Structure in case C ∧ Y: `t := b c a⁻¹` commutes with `a` and `b`, and `c = b⁻¹ t a`. -/
lemma caseCY_struct {G : Type*} [Group G] (a b c : G) (hC : a * b * c = b * c * a)
    (hY : a * b * (b * c) = b * c * b * a) :
    ∃ t : G, t * a = a * t ∧ t * b = b * t ∧ c = b⁻¹ * t * a := by
  have hau : a * (b * c) = b * c * a := by rw [← mul_assoc, hC]
  set t := b * c * a⁻¹ with ht
  have hu : b * c = t * a := by rw [ht]; group
  clear_value t
  have hta : t * a = a * t := by
    have : a * (t * a) = t * a * a := by rw [← hu]; exact hau
    have h2 : a * t * a = t * a * a := by simpa [mul_assoc] using this
    exact (mul_right_cancel h2).symm
  have htb : t * b = b * t := by
    have h1 : a * b * (t * a) = t * a * b * a := by
      have := hY; rw [hu] at this; simpa [mul_assoc] using this
    have h2 : a * b * t = t * a * b := by
      have := congrArg (· * a⁻¹) h1; simpa [mul_assoc] using this
    have h3' : a * (b * t) = a * (t * b) := by
      calc a * (b * t) = a * b * t := by group
        _ = t * a * b := h2
        _ = a * t * b := by rw [hta]
        _ = a * (t * b) := by group
    exact (mul_left_cancel h3').symm
  have hc : c = b⁻¹ * t * a := by
    have : b * c = b * (b⁻¹ * t * a) := by rw [hu]; group
    exact mul_left_cancel this
  exact ⟨t, hta, htb, hc⟩

/-- Branch C3 (main leaf): `a^3` commutes with `b` and `b a⁻¹ b⁻¹ a ≠ a⁻¹ b⁻¹ a b`. -/
lemma caseC3a {G : Type*} [Group G] (a b c : G) (hC : a * b * c = b * c * a)
    (h5 : (products a b c).ncard = 5) (hY : a * b * (b * c) = b * c * b * a)
    (h3 : a ^ 3 * b = b * a ^ 3) (hk : b * a⁻¹ * b⁻¹ * a ≠ a⁻¹ * b⁻¹ * a * b) :
    (products a b (b * a)⁻¹).ncard = 4 := by
  obtain ⟨t, hta, htb, hc⟩ := caseCY_struct a b c hC hY
  have htbi : t * b⁻¹ = b⁻¹ * t := by
    have := congrArg (fun z => b⁻¹ * z * b⁻¹) htb; simpa [mul_assoc] using this.symm
  have hab : a * b ≠ b * a := by
    intro h
    exact not_five (a * b * c) (a * c * b) (c * a * b) (c * b * a)
      (by
        intro x hx
        simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        have e : b * a * c = a * b * c := by rw [h]
        rcases hx with h'|h'|h'|h'|h'|h' <;> subst h' <;> simp [e, hC]) h5
  -- F7 : a b⁻¹ a b = b⁻¹ a b a  forces  acb = cba
  have hF7 : a * b⁻¹ * a * b ≠ b⁻¹ * a * b * a := by
    intro h
    have e : a * c * b = c * b * a := by
      rw [hc]
      calc a * (b⁻¹ * t * a) * b = a * (t * b⁻¹) * a * b := by rw [htbi]; group
        _ = t * (a * b⁻¹ * a * b) := by rw [← mul_assoc a t, ← hta]; group
        _ = t * (b⁻¹ * a * b * a) := by rw [h]
        _ = b⁻¹ * t * a * b * a := by rw [← mul_assoc, htbi.symm]; group
    exact not_five (a * b * c) (a * c * b) (b * a * c) (c * a * b)
      (by
        intro x hx
        simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with h'|h'|h'|h'|h'|h' <;> subst h' <;> simp [e, hC]) h5
  -- F8 : b a b⁻¹ a = b⁻¹ a² b  forces  bac = cab
  have hF8 : b * a * b⁻¹ * a ≠ b⁻¹ * a ^ 2 * b := by
    intro h
    have e : b * a * c = c * a * b := by
      rw [hc]
      calc b * a * (b⁻¹ * t * a) = b * a * (t * b⁻¹) * a := by rw [htbi]; group
        _ = b * (a * t) * b⁻¹ * a := by group
        _ = b * (t * a) * b⁻¹ * a := by rw [hta]
        _ = (b * t) * a * b⁻¹ * a := by group
        _ = (t * b) * a * b⁻¹ * a := by rw [htb]
        _ = t * (b * a * b⁻¹ * a) := by group
        _ = t * (b⁻¹ * a ^ 2 * b) := by rw [h]
        _ = (t * b⁻¹) * a * a * b := by simp [pow_two, mul_assoc]
        _ = b⁻¹ * t * a * a * b := by rw [htbi]
    exact not_five (a * b * c) (a * c * b) (b * a * c) (c * b * a)
      (by
        intro x hx
        simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with h'|h'|h'|h'|h'|h' <;> subst h' <;> simp [e, hC]) h5
  have hk1 : a * b * a⁻¹ * b⁻¹ ≠ 1 := by
    intro h; apply hab
    have : a * b * a⁻¹ * b⁻¹ * (b * a) = b * a := by rw [h, one_mul]
    simpa [mul_assoc] using this
  apply leaf_comm
  · exact hk1
  · intro h; apply hk1
    have := congrArg (fun z => a * z * a⁻¹) h
    simpa [mul_assoc] using this
  · intro h; apply hk1
    have := congrArg (fun z => a * b * z * (a * b)⁻¹) h
    simpa [mul_assoc] using this
  · -- [k,a]=1  =>  F7
    intro h; apply hF7
    have h1 : b * a⁻¹ * b⁻¹ * a * b = a * b * a⁻¹ := by rw [← h]; group
    have h2 : a⁻¹ * b⁻¹ * a * b = b⁻¹ * a * b * a⁻¹ := by
      have := congrArg (b⁻¹ * ·) h1; simpa [mul_assoc] using this
    have h3' : a⁻¹ * b⁻¹ * a * b * a = b⁻¹ * a * b := by rw [h2]; group
    have h4 := congrArg (a * ·) h3'
    simpa [mul_assoc] using h4.symm
  · -- [k,ab]=1  =>  F8
    intro h; apply hF8
    have h1 : b * a * b⁻¹ * a⁻¹ = b⁻¹ * a⁻¹ * b * a := by
      have := congrArg (·⁻¹) h; simpa [mul_assoc] using this
    calc b * a * b⁻¹ * a = (b * a * b⁻¹ * a⁻¹) * a ^ 2 := by group
      _ = (b⁻¹ * a⁻¹ * b * a) * a ^ 2 := by rw [h1]
      _ = b⁻¹ * a⁻¹ * (b * a ^ 3) := by group
      _ = b⁻¹ * a⁻¹ * (a ^ 3 * b) := by rw [h3]
      _ = b⁻¹ * a ^ 2 * b := by group
  · exact hk

/-- Branch C3, second leaf: `b a⁻¹ b⁻¹ a = a⁻¹ b⁻¹ a b`; then `(a, b⁻¹, a⁻¹ b⁻¹)` works. -/
lemma caseC3b {G : Type*} [Group G] (a b c : G) (hC : a * b * c = b * c * a)
    (h5 : (products a b c).ncard = 5) (hY : a * b * (b * c) = b * c * b * a)
    (hH : b * a⁻¹ * b⁻¹ * a = a⁻¹ * b⁻¹ * a * b) :
    (products a b⁻¹ (a⁻¹ * b⁻¹)).ncard = 4 := by
  obtain ⟨t, hta, htb, hc⟩ := caseCY_struct a b c hC hY
  have htbi : t * b⁻¹ = b⁻¹ * t := by
    have := congrArg (fun z => b⁻¹ * z * b⁻¹) htb; simpa [mul_assoc] using this.symm
  have hab : a * b ≠ b * a := by
    intro h
    exact not_five (a * b * c) (a * c * b) (c * a * b) (c * b * a)
      (by
        intro x hx
        simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        have e : b * a * c = a * b * c := by rw [h]
        rcases hx with h'|h'|h'|h'|h'|h' <;> subst h' <;> simp [e, hC]) h5
  have hab' : a * b⁻¹ ≠ b⁻¹ * a := by
    intro h; apply hab
    have := congrArg (fun z => b * z * b) h; simpa [mul_assoc] using this.symm
  have ha2 : a ^ 2 * b ≠ b * a ^ 2 := by
    intro h
    have e : c * a * b = a * b * c := by
      rw [hc]
      calc b⁻¹ * t * a * a * b = b⁻¹ * t * (a ^ 2 * b) := by simp [pow_two, mul_assoc]
        _ = b⁻¹ * t * (b * a ^ 2) := by rw [h]
        _ = b⁻¹ * (t * b) * a ^ 2 := by group
        _ = b⁻¹ * (b * t) * a ^ 2 := by rw [htb]
        _ = t * a * a := by simp [pow_two, mul_assoc]
        _ = a * t * a := by rw [hta]
        _ = a * b * (b⁻¹ * t * a) := by group
    exact not_five (a * b * c) (a * c * b) (b * a * c) (c * b * a)
      (by
        intro x hx
        simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with h'|h'|h'|h'|h'|h' <;> subst h' <;> simp [e, hC]) h5
  have hF8 : b * a * b⁻¹ * a ≠ b⁻¹ * a ^ 2 * b := by
    intro h
    have e : b * a * c = c * a * b := by
      rw [hc]
      calc b * a * (b⁻¹ * t * a) = b * a * (t * b⁻¹) * a := by rw [htbi]; group
        _ = b * (a * t) * b⁻¹ * a := by group
        _ = b * (t * a) * b⁻¹ * a := by rw [hta]
        _ = (b * t) * a * b⁻¹ * a := by group
        _ = (t * b) * a * b⁻¹ * a := by rw [htb]
        _ = t * (b * a * b⁻¹ * a) := by group
        _ = t * (b⁻¹ * a ^ 2 * b) := by rw [h]
        _ = (t * b⁻¹) * a * a * b := by simp [pow_two, mul_assoc]
        _ = b⁻¹ * t * a * a * b := by rw [htbi]
    exact not_five (a * b * c) (a * c * b) (b * a * c) (c * b * a)
      (by
        intro x hx
        simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with h'|h'|h'|h'|h'|h' <;> subst h' <;> simp [e, hC]) h5
  have hF9 : b * a * b⁻¹ * a ≠ b⁻¹ * a * b * a := by
    intro h
    have e : b * a * c = c * b * a := by
      rw [hc]
      calc b * a * (b⁻¹ * t * a) = b * a * (t * b⁻¹) * a := by rw [htbi]; group
        _ = b * (a * t) * b⁻¹ * a := by group
        _ = b * (t * a) * b⁻¹ * a := by rw [hta]
        _ = (b * t) * a * b⁻¹ * a := by group
        _ = (t * b) * a * b⁻¹ * a := by rw [htb]
        _ = t * (b * a * b⁻¹ * a) := by group
        _ = t * (b⁻¹ * a * b * a) := by rw [h]
        _ = (t * b⁻¹) * a * b * a := by group
        _ = b⁻¹ * t * a * b * a := by rw [htbi]
    exact not_five (a * b * c) (a * c * b) (b * a * c) (c * a * b)
      (by
        intro x hx
        simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with h'|h'|h'|h'|h'|h' <;> subst h' <;> simp [e, hC]) h5
  -- efd = fde
  have hH' : a⁻¹ * b⁻¹ * a * b⁻¹ = b⁻¹ * a⁻¹ * b⁻¹ * a := by
    have := congrArg (fun z => b⁻¹ * z * b⁻¹) hH; simpa [mul_assoc] using this
  have hs : products a b⁻¹ (a⁻¹ * b⁻¹) =
      ({b⁻¹ * b⁻¹, a * b⁻¹ * (a⁻¹ * b⁻¹), b⁻¹ * (a⁻¹ * b⁻¹) * a, a⁻¹ * b⁻¹ * b⁻¹ * a} : Set G) := by
    have e1 : a * (a⁻¹ * b⁻¹) * b⁻¹ = b⁻¹ * b⁻¹ := by group
    have e2 : b⁻¹ * a * (a⁻¹ * b⁻¹) = b⁻¹ * b⁻¹ := by group
    have e3 : a⁻¹ * b⁻¹ * a * b⁻¹ = b⁻¹ * (a⁻¹ * b⁻¹) * a := by rw [hH']; group
    ext x
    simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h|h|h|h|h|h) <;> subst h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl e1
      · exact Or.inl e2
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inl e3))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (h|h|h|h) <;> subst h
      · exact Or.inr (Or.inl e1.symm)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  rw [hs]
  apply ncard_four
  · -- b⁻² = a b⁻¹ a⁻¹ b⁻¹  =>  b⁻¹ a = a b⁻¹
    intro h; apply hab'
    have h1 : b⁻¹ * b⁻¹ = a * b⁻¹ * a⁻¹ * b⁻¹ := by rw [h]; group
    have h2 : b⁻¹ = a * b⁻¹ * a⁻¹ := mul_right_cancel h1
    have := congrArg (· * a) h2; simpa [mul_assoc] using this.symm
  · intro h; apply hab'
    have h1 : b⁻¹ * b⁻¹ = b⁻¹ * (a⁻¹ * b⁻¹ * a) := by rw [h]; group
    have h2 : b⁻¹ = a⁻¹ * b⁻¹ * a := mul_left_cancel h1
    have := congrArg (a * ·) h2; simpa [mul_assoc] using this
  · -- b⁻² = a⁻¹ b⁻² a  =>  F9
    intro h; apply hF9
    have h1 : a * b⁻¹ * b⁻¹ = b⁻¹ * b⁻¹ * a := by
      have := congrArg (a * ·) h; simpa [mul_assoc] using this
    have h2 : b * b * a = a * b * b := by
      have := congrArg (fun z => b * b * z * b * b) h1; simpa [mul_assoc] using this
    calc b * a * b⁻¹ * a = b⁻¹ * (b * b * a) * b⁻¹ * a := by group
      _ = b⁻¹ * (a * b * b) * b⁻¹ * a := by rw [h2]
      _ = b⁻¹ * a * b * a := by group
  · -- def = efd  =>  a² commutes with b⁻¹ (via H')
    intro h; apply ha2
    have h1 : a * b⁻¹ * a⁻¹ * b⁻¹ = a⁻¹ * b⁻¹ * a * b⁻¹ := by rw [hH']; simpa [mul_assoc] using h
    have h2 : a * b⁻¹ * a⁻¹ = a⁻¹ * b⁻¹ * a := mul_right_cancel h1
    have h3 : a * a * b⁻¹ = b⁻¹ * a * a := by
      have := congrArg (fun z => a * z * a) h2; simpa [mul_assoc] using this
    have := congrArg (fun z => b * z * b) h3
    simpa [pow_two, mul_assoc] using this.symm
  · -- def = fed  =>  F8 (via H)
    intro h; apply hF8
    have c4 : b * a * b * a⁻¹ = a⁻¹ * b * b * a := by
      have := congrArg (·⁻¹) h; simpa [mul_assoc] using this
    have c4' : b * b = a * b * a * b * a⁻¹ * a⁻¹ := by
      have := congrArg (fun z => a * z * a * a⁻¹ * a⁻¹) c4
      simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] at this
      simpa [mul_assoc] using this.symm
    have hHr : b * a⁻¹ * b⁻¹ = a⁻¹ * b⁻¹ * a * b * a⁻¹ := by
      have := congrArg (· * a⁻¹) hH; simpa [mul_assoc] using this
    calc b * a * b⁻¹ * a = b⁻¹ * (b * b) * a * b⁻¹ * a := by group
      _ = b⁻¹ * (a * b * a * b * a⁻¹ * a⁻¹) * a * b⁻¹ * a := by rw [c4']
      _ = b⁻¹ * (a * b * a * (b * a⁻¹ * b⁻¹)) * a := by group
      _ = b⁻¹ * (a * b * a * (a⁻¹ * b⁻¹ * a * b * a⁻¹)) * a := by rw [hHr]
      _ = b⁻¹ * a * a * b := by group
      _ = b⁻¹ * a ^ 2 * b := by simp [pow_two, mul_assoc]
  · -- efd = fed  =>  ab = ba
    intro h; apply hab
    have h1 : b⁻¹ * a⁻¹ * b⁻¹ = a⁻¹ * b⁻¹ * b⁻¹ := by
      have := congrArg (· * a⁻¹) h; simpa [mul_assoc] using this
    have h2 : b⁻¹ * a⁻¹ = a⁻¹ * b⁻¹ := mul_right_cancel h1
    have := congrArg (·⁻¹) h2; simpa using this

/-- The whole C branch: if `abc = bca` and there are exactly 5 products, some triple gives 4. -/
theorem caseC {G : Type*} [Group G] (a b c : G) (hC : a * b * c = b * c * a)
    (h5 : (products a b c).ncard = 5) : ∃ d e f : G, (products d e f).ncard = 4 := by
  by_cases hY : a * b * (b * c) = b * c * b * a
  · by_cases hH : b * a⁻¹ * b⁻¹ * a = a⁻¹ * b⁻¹ * a * b
    · exact ⟨_, _, _, caseC3b a b c hC h5 hY hH⟩
    · by_cases h3 : a ^ 3 * b = b * a ^ 3
      · exact ⟨_, _, _, caseC3a a b c hC h5 hY h3 hH⟩
      · exact ⟨_, _, _, caseC2 a b c hC h5 hY h3⟩
  · exact ⟨_, _, _, caseC1 a b c hC h5 hY⟩

/-- In branch R (`abc = cba`), any further coincidence among the products is forbidden;
we record the five distinct products. -/
lemma R_five_ne {G : Type*} [Group G] {a b c : G} (hR : a * b * c = c * b * a)
    (h5 : (products a b c).ncard = 5) :
    a * b * c ≠ a * c * b ∧ a * b * c ≠ b * a * c ∧ a * b * c ≠ b * c * a ∧
    a * b * c ≠ c * a * b ∧ a * c * b ≠ b * a * c ∧ a * c * b ≠ b * c * a ∧
    a * c * b ≠ c * a * b ∧ b * a * c ≠ b * c * a ∧ b * a * c ≠ c * a * b ∧
    b * c * a ≠ c * a * b := by
  have cover : ∀ p q r s : G, (∀ x ∈ products a b c, x = p ∨ x = q ∨ x = r ∨ x = s) → False :=
    fun p q r s h => not_five p q r s (fun x hx => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; exact h x hx) h5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e
  · exact cover (a*b*c) (b*a*c) (b*c*a) (c*a*b) (by
      intro x hx; simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h|h|h|h|h|h <;> subst h <;> simp [← e, hR])
  · exact cover (a*b*c) (a*c*b) (b*c*a) (c*a*b) (by
      intro x hx; simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h|h|h|h|h|h <;> subst h <;> simp [← e, hR])
  · exact cover (a*b*c) (a*c*b) (b*a*c) (c*a*b) (by
      intro x hx; simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h|h|h|h|h|h <;> subst h <;> simp [← e, hR])
  · exact cover (a*b*c) (a*c*b) (b*a*c) (b*c*a) (by
      intro x hx; simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h|h|h|h|h|h <;> subst h <;> simp [← e, hR])
  · exact cover (a*b*c) (a*c*b) (b*c*a) (c*a*b) (by
      intro x hx; simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h|h|h|h|h|h <;> subst h <;> simp [← e, hR])
  · exact cover (a*b*c) (a*c*b) (b*a*c) (c*a*b) (by
      intro x hx; simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h|h|h|h|h|h <;> subst h <;> simp [← e, hR])
  · exact cover (a*b*c) (a*c*b) (b*a*c) (b*c*a) (by
      intro x hx; simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h|h|h|h|h|h <;> subst h <;> simp [← e, hR])
  · exact cover (a*b*c) (a*c*b) (b*a*c) (c*a*b) (by
      intro x hx; simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h|h|h|h|h|h <;> subst h <;> simp [← e, hR])
  · exact cover (a*b*c) (a*c*b) (b*a*c) (b*c*a) (by
      intro x hx; simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h|h|h|h|h|h <;> subst h <;> simp [← e, hR])
  · exact cover (a*b*c) (a*c*b) (b*a*c) (b*c*a) (by
      intro x hx; simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h|h|h|h|h|h <;> subst h <;> simp [← e, hR])

/-- Branch R1: `abc = cba`, and `ab·a·(ca⁻¹) ≠ (ca⁻¹)·a·(ab)`. The triple `(ab, ca⁻¹, a)`. -/
lemma caseR1 {G : Type*} [Group G] (a b c : G) (hR : a * b * c = c * b * a)
    (h5 : (products a b c).ncard = 5) (hR2 : a * b * a * (c * a⁻¹) ≠ c * a * b) :
    (products (a * b) (c * a⁻¹) a).ncard = 4 := by
  obtain ⟨n1, n2, -, n4, -, -, n7, -, -, -⟩ := R_five_ne hR h5
  have hcb : a * b * c * a⁻¹ = c * b := by rw [hR]; group
  have hs : products (a * b) (c * a⁻¹) a =
      ({a * b * c, a * b * a * (c * a⁻¹), c * a * b, a * c * b} : Set G) := by
    have e1 : a * b * (c * a⁻¹) * a = a * b * c := by group
    have e3 : c * a⁻¹ * (a * b) * a = a * b * c := by rw [hR]; group
    have e4 : c * a⁻¹ * a * (a * b) = c * a * b := by group
    have e5 : a * (a * b) * (c * a⁻¹) = a * c * b := by
      calc a * (a * b) * (c * a⁻¹) = a * (a * b * c * a⁻¹) := by group
        _ = a * c * b := by rw [hcb]; group
    have e6 : a * (c * a⁻¹) * (a * b) = a * c * b := by group
    ext z
    simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [e1, e3, e4, e5, e6]
    tauto
  rw [hs]
  apply ncard_four
  · intro h
    apply n7
    have : c = a * c * a⁻¹ := by
      have h' : a * b * c = a * b * (a * c * a⁻¹) := by rw [h]; group
      exact mul_left_cancel h'
    calc a * c * b = a * c * a⁻¹ * a * b := by group
      _ = c * a * b := by rw [← this]
  · exact n4
  · exact n1
  · exact hR2
  · intro h
    have h' : a * b * a * c = a * c * b * a := by
      calc a * b * a * c = a * b * a * (c * a⁻¹) * a := by group
        _ = a * c * b * a := by rw [h]
    have h2 : a * (b * a * c) = a * (a * b * c) := by
      calc a * (b * a * c) = a * b * a * c := by group
        _ = a * c * b * a := h'
        _ = a * (c * b * a) := by group
        _ = a * (a * b * c) := by rw [hR]
    exact n2 (mul_left_cancel h2).symm
  · intro h; exact n7 h.symm

/-- Structure in case R ∧ R2 (agent 6): with `y := c a⁻¹`, some `w` commuting with `a` and `y`
gives `b = a⁻¹ y w` and `c = y a`. -/
lemma R2_struct {G : Type*} [Group G] (a b c : G) (hR : a * b * c = c * b * a)
    (hR2 : a * b * a * (c * a⁻¹) = c * a * b) :
    ∃ y w : G, w * a = a * w ∧ w * y = y * w ∧ b = a⁻¹ * y * w ∧ c = y * a := by
  set x := a * b with hx
  set y := c * a⁻¹ with hy
  have hb : b = a⁻¹ * x := by rw [hx]; group
  have hc : c = y * a := by rw [hy]; group
  clear_value x y
  subst hb hc
  have hxy : x * y = y * x := by
    have h1 : x * (y * a) = y * a * (a⁻¹ * x) * a := hR
    have h2 : x * y * a = y * x * a := by
      calc x * y * a = x * (y * a) := by group
        _ = y * a * (a⁻¹ * x) * a := h1
        _ = y * x * a := by group
    exact mul_right_cancel h2
  have hxay : x * a * y = y * a * x := by
    calc x * a * y = y * a * a * (a⁻¹ * x) := hR2
      _ = y * a * x := by group
  refine ⟨y, y⁻¹ * x, ?_, ?_, by group, rfl⟩
  · have h1 : y⁻¹ * x * a = a * x * y⁻¹ := by
      calc y⁻¹ * x * a = y⁻¹ * (x * a * y) * y⁻¹ := by group
        _ = y⁻¹ * (y * a * x) * y⁻¹ := by rw [hxay]
        _ = a * x * y⁻¹ := by group
    have h2 : x * y⁻¹ = y⁻¹ * x := by
      calc x * y⁻¹ = y⁻¹ * (y * x) * y⁻¹ := by group
        _ = y⁻¹ * (x * y) * y⁻¹ := by rw [hxy]
        _ = y⁻¹ * x := by group
    calc y⁻¹ * x * a = a * (x * y⁻¹) := by rw [h1]; group
      _ = a * (y⁻¹ * x) := by rw [h2]
  · calc y⁻¹ * x * y = y⁻¹ * (x * y) := by group
      _ = y⁻¹ * (y * x) := by rw [hxy]
      _ = y * (y⁻¹ * x) := by group

/-- R2 leaf 1 (agent 6): `a^3` does not commute with `y := c a⁻¹`; then `(a, y, a^2)` works. -/
lemma R2_leaf1 {G : Type*} [Group G] (a b c : G) (hR : a * b * c = c * b * a)
    (h5 : (products a b c).ncard = 5) (hR2 : a * b * a * (c * a⁻¹) = c * a * b)
    (h3 : a ^ 3 * (c * a⁻¹) ≠ (c * a⁻¹) * a ^ 3) :
    (products a (c * a⁻¹) (a ^ 2)).ncard = 4 := by
  obtain ⟨y, w, hwa, hwy, hb, hc⟩ := R2_struct a b c hR hR2
  have hy : c * a⁻¹ = y := by rw [hc]; group
  rw [hy] at h3 ⊢
  have habc : a * b * c = y * y * a * w := by
    rw [hb, hc]
    calc a * (a⁻¹ * y * w) * (y * a) = y * (w * y) * a := by group
      _ = y * (y * w) * a := by rw [hwy]
      _ = y * y * (w * a) := by group
      _ = y * y * a * w := by rw [hwa]; group
  have hacb : a * c * b = a * y * y * w := by rw [hb, hc]; group
  have hbca : b * c * a = a⁻¹ * y * y * a * a * w := by
    rw [hb, hc]
    calc a⁻¹ * y * w * (y * a) * a = a⁻¹ * y * (w * y) * a * a := by group
      _ = a⁻¹ * y * (y * w) * a * a := by rw [hwy]
      _ = a⁻¹ * y * y * (w * a) * a := by group
      _ = a⁻¹ * y * y * (a * w) * a := by rw [hwa]
      _ = a⁻¹ * y * y * a * (w * a) := by group
      _ = a⁻¹ * y * y * a * a * w := by rw [hwa]; group
  have hay : a * y ≠ y * a := by
    intro h
    have e : a * c * b = a * b * c := by
      rw [hacb, habc]
      calc a * y * y * w = y * a * y * w := by rw [h]
        _ = y * (a * y) * w := by group
        _ = y * (y * a) * w := by rw [h]
        _ = y * y * a * w := by group
    exact not_five (a * b * c) (b * a * c) (b * c * a) (c * a * b)
      (by
        intro x hx
        simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with h'|h'|h'|h'|h'|h' <;> subst h' <;> simp [e, hR]) h5
  have hay2 : a ^ 2 * y ≠ y * a ^ 2 := by
    intro h
    have e : b * c * a = a * c * b := by
      rw [hbca, hacb]
      calc a⁻¹ * y * y * a * a * w = a⁻¹ * y * (y * a ^ 2) * w := by simp [pow_two, mul_assoc]
        _ = a⁻¹ * y * (a ^ 2 * y) * w := by rw [h]
        _ = a⁻¹ * (y * a ^ 2) * y * w := by group
        _ = a⁻¹ * (a ^ 2 * y) * y * w := by rw [h]
        _ = a * y * y * w := by simp [pow_two, mul_assoc]
    exact not_five (a * b * c) (a * c * b) (b * a * c) (c * a * b)
      (by
        intro x hx
        simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with h'|h'|h'|h'|h'|h' <;> subst h' <;> simp [e, hR]) h5
  have hs : products a y (a ^ 2) =
      ({a ^ 3 * y, a * y * a ^ 2, a ^ 2 * y * a, y * a ^ 3} : Set G) := by
    have e1 : a * a ^ 2 = a ^ 3 := by group
    have e2 : a ^ 2 * a = a ^ 3 := by group
    ext x
    simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff, e1, e2, mul_assoc]
    tauto
  rw [hs]
  apply ncard_four
  · intro h; apply hay2; simpa [pow_succ, mul_assoc] using h
  · intro h; apply hay; simpa [pow_succ, mul_assoc] using h
  · exact h3
  · intro h; apply hay
    have h1 : (y * a) * a = (a * y) * a := by
      have := h; simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_right_inj] at this
      simpa [mul_assoc] using this
    exact (mul_right_cancel h1).symm
  · intro h; apply hay
    have h1 : (a * y) * a ^ 2 = (y * a) * a ^ 2 := by
      calc (a * y) * a ^ 2 = y * a ^ 3 := h
        _ = (y * a) * a ^ 2 := by group
    exact mul_right_cancel h1
  · intro h; apply hay2
    have h1 : (a ^ 2 * y) * a = (y * a ^ 2) * a := by
      calc (a ^ 2 * y) * a = y * a ^ 3 := h
        _ = (y * a ^ 2) * a := by group
    exact mul_right_cancel h1

/-- R2 leaf 3 (agent 6): the triple `(a, y, (y a)⁻¹)` with `y := c a⁻¹`, under the six explicit
distinctness conditions of `leaf_comm` (for the pair `a, y`). -/
lemma R2_leaf3 {G : Type*} [Group G] (a y : G)
    (h1 : a * y * a⁻¹ * y⁻¹ ≠ 1) (h2 : y * a⁻¹ * y⁻¹ * a ≠ 1) (h3 : a⁻¹ * y⁻¹ * a * y ≠ 1)
    (h4 : a * y * a⁻¹ * y⁻¹ ≠ y * a⁻¹ * y⁻¹ * a) (h5 : a * y * a⁻¹ * y⁻¹ ≠ a⁻¹ * y⁻¹ * a * y)
    (h6 : y * a⁻¹ * y⁻¹ * a ≠ a⁻¹ * y⁻¹ * a * y) :
    (products a y (y * a)⁻¹).ncard = 4 :=
  leaf_comm a y h1 h2 h3 h4 h5 h6

/-- R2 leaf 4 (agent 4): the triple `(a, y, y a⁻¹ y)` when `y` commutes with `a⁻¹ y a`. -/
lemma R2_leaf4 {G : Type*} [Group G] (a y : G) (hay : a * y ≠ y * a)
    (d23 : a * y * y ≠ a⁻¹ * y * a * y * a) (d24 : a * y * y ≠ a⁻¹ * y * y * a * a)
    (d45 : a⁻¹ * y * y * a * a ≠ y * a * y)
    (hv : y * (a⁻¹ * y * a) = (a⁻¹ * y * a) * y) :
    (products a y (y * a⁻¹ * y)).ncard = 4 := by
  have hs : y * (a * y * a⁻¹) = (a * y * a⁻¹) * y := by
    have key : a⁻¹ * (y * (a * y * a⁻¹)) * a = a⁻¹ * ((a * y * a⁻¹) * y) * a := by
      calc a⁻¹ * (y * (a * y * a⁻¹)) * a = (a⁻¹ * y * a) * y := by group
        _ = y * (a⁻¹ * y * a) := hv.symm
        _ = a⁻¹ * ((a * y * a⁻¹) * y) * a := by group
    exact mul_left_cancel (mul_right_cancel key)
  set s := a * y * a⁻¹ with hsdef
  set v := a⁻¹ * y * a with hvdef
  have hset : products a y (y * a⁻¹ * y) = ({s * s * y, s * y * y, y * y * v, y * v * v} : Set G) := by
    have e0 : a * y * (y * a⁻¹ * y) = s * s * y := by rw [hsdef]; group
    have e1 : a * (y * a⁻¹ * y) * y = s * y * y := by rw [hsdef]; group
    have e2 : y * a * (y * a⁻¹ * y) = s * y * y := by
      calc y * a * (y * a⁻¹ * y) = y * s * y := by rw [hsdef]; group
        _ = s * y * y := by rw [hs]
    have e3 : y * (y * a⁻¹ * y) * a = y * y * v := by rw [hvdef]; group
    have e4 : y * a⁻¹ * y * a * y = y * y * v := by
      calc y * a⁻¹ * y * a * y = y * (v * y) := by rw [hvdef]; group
        _ = y * y * v := by rw [← hv]; group
    have e5 : y * a⁻¹ * y * y * a = y * v * v := by rw [hvdef]; group
    ext x
    simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [e0, e1, e2, e3, e4, e5]
    tauto
  rw [hset]
  -- translations of the forbidden equalities
  have hsy : s ≠ y := by
    intro h; apply hay
    calc a * y = s * a := by rw [hsdef]; group
      _ = y * a := by rw [h]
  have hvy : v ≠ y := by
    intro h; apply hay
    calc a * y = a * v := by rw [h]
      _ = y * a := by rw [hvdef]; group
  have hP2 : a * y * y = s * s * a := by rw [hsdef]; group
  have hP3 : a⁻¹ * y * a * y * a = v * y * a := by rw [hvdef]
  have hP4 : a⁻¹ * y * y * a * a = v * v * a := by rw [hvdef]; group
  have hP5 : y * a * y = y * s * a := by rw [hsdef]; group
  have hyss : y * (s * s) = s * s * y := by
    calc y * (s * s) = (y * s) * s := by group
      _ = (s * y) * s := by rw [hs]
      _ = s * (y * s) := by group
      _ = s * (s * y) := by rw [hs]
      _ = s * s * y := by group
  have hyys : y * y * s = s * y * y := by
    calc y * y * s = y * (y * s) := by group
      _ = y * (s * y) := by rw [hs]
      _ = (y * s) * y := by group
      _ = (s * y) * y := by rw [hs]
      _ = s * y * y := by group
  have hyyv : y * y * v = y * (v * y) := by
    calc y * y * v = y * (y * v) := by group
      _ = y * (v * y) := by rw [hv]
  have hss : s * s ≠ v * v := by
    intro h; apply d24; rw [hP2, hP4, h]
  apply ncard_four
  · intro h; apply hsy
    have h' : s * (s * y) = s * (y * y) := by simpa only [mul_assoc] using h
    exact mul_right_cancel (mul_left_cancel h')
  · intro h; apply d23
    rw [hP2, hP3]
    have h1 : y * (s * s) = y * (v * y) := by
      calc y * (s * s) = s * s * y := hyss
        _ = y * y * v := h
        _ = y * (v * y) := hyyv
    rw [mul_left_cancel h1]
  · intro h; apply hss
    have h1 : y * (s * s) = y * (v * v) := by
      calc y * (s * s) = s * s * y := hyss
        _ = y * v * v := h
        _ = y * (v * v) := by group
    exact mul_left_cancel h1
  · intro h; apply hss
    have h1 : y * y * s = y * y * v := by
      calc y * y * s = s * y * y := hyys
        _ = y * y * v := h
    rw [mul_left_cancel h1]
  · intro h; apply d45
    rw [hP4, hP5]
    have h1 : y * (y * s) = y * (v * v) := by
      calc y * (y * s) = s * y * y := by rw [← mul_assoc, hyys]
        _ = y * v * v := h
        _ = y * (v * v) := by group
    rw [mul_left_cancel h1]
  · intro h; apply hvy
    have h' : y * (y * v) = y * (v * v) := by simpa only [mul_assoc] using h
    exact (mul_right_cancel (mul_left_cancel h')).symm

/-- R2 reduction (agent 4): the five distinct products become `w * p_i` with `w` central,
so the five elements `y²a, ay², a⁻¹yaya, a⁻¹y²a², yay` (with `y = c a⁻¹`) are pairwise distinct. -/
lemma R2_reduce {G : Type*} [Group G] (a b c : G) (hR : a * b * c = c * b * a)
    (h5 : (products a b c).ncard = 5) (hR2 : a * b * a * (c * a⁻¹) = c * a * b) :
    ∃ y : G, c * a⁻¹ = y ∧
      y * y * a ≠ a * y * y ∧ y * y * a ≠ a⁻¹ * y * a * y * a ∧
      y * y * a ≠ a⁻¹ * y * y * a * a ∧ y * y * a ≠ y * a * y ∧
      a * y * y ≠ a⁻¹ * y * a * y * a ∧ a * y * y ≠ a⁻¹ * y * y * a * a ∧
      a * y * y ≠ y * a * y ∧ a⁻¹ * y * a * y * a ≠ a⁻¹ * y * y * a * a ∧
      a⁻¹ * y * a * y * a ≠ y * a * y ∧ a⁻¹ * y * y * a * a ≠ y * a * y := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := R_five_ne hR h5
  obtain ⟨y, w, hwa, hwy, hb, hc⟩ := R2_struct a b c hR hR2
  have hy : c * a⁻¹ = y := by rw [hc]; group
  have hwa' : ∀ z : G, w * (a * z) = a * (w * z) := fun z => by rw [← mul_assoc, hwa, mul_assoc]
  have hwy' : ∀ z : G, w * (y * z) = y * (w * z) := fun z => by rw [← mul_assoc, hwy, mul_assoc]
  have hwai : w * a⁻¹ = a⁻¹ * w := by
    calc w * a⁻¹ = a⁻¹ * (a * w) * a⁻¹ := by group
      _ = a⁻¹ * (w * a) * a⁻¹ := by rw [hwa]
      _ = a⁻¹ * w := by group
  have hwai' : ∀ z : G, w * (a⁻¹ * z) = a⁻¹ * (w * z) := fun z => by
    rw [← mul_assoc, hwai, mul_assoc]
  subst hb hc
  have habc : a * (a⁻¹ * y * w) * (y * a) = y * y * a * w := by
    simp only [mul_assoc, hwy', hwa, mul_inv_cancel_left]
  have hacb : a * (y * a) * (a⁻¹ * y * w) = a * y * y * w := by
    simp only [mul_assoc, mul_inv_cancel_left]
  have hbac : a⁻¹ * y * w * a * (y * a) = a⁻¹ * y * a * y * a * w := by
    simp only [mul_assoc, hwy', hwa]
  have hbca : a⁻¹ * y * w * (y * a) * a = a⁻¹ * y * y * a * a * w := by
    simp only [mul_assoc, hwy', hwa]
  have hcab : y * a * a * (a⁻¹ * y * w) = y * a * y * w := by
    simp only [mul_assoc, mul_inv_cancel_left]
  refine ⟨y, by group, fun e => n1 ?_, fun e => n2 ?_, fun e => n3 ?_, fun e => n4 ?_,
    fun e => n5 ?_, fun e => n6 ?_, fun e => n7 ?_, fun e => n8 ?_, fun e => n9 ?_,
    fun e => n10 ?_⟩ <;>
    simp only [habc, hacb, hbac, hbca, hcab, e]

/-- R2 leaf 2 (agent 4): `(a, y, y²)` when `a` does not commute with `y³`. -/
lemma R2_leaf2 {G : Type*} [Group G] (a y : G) (h1 : a * y ≠ y * a)
    (h2 : a * (y * y) ≠ y * y * a) (h3 : a * (y * y * y) ≠ y * y * y * a) :
    (products a y (y * y)).ncard = 4 := by
  have hs : products a y (y * y) =
      ({a * (y * y * y), y * a * (y * y), y * y * y * a, y * y * a * y} : Set G) := by
    ext x
    simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h|h|h|h|h|h) <;> subst h <;> simp [mul_assoc]
    · rintro (h|h|h|h) <;> subst h <;> simp [mul_assoc]
  rw [hs]
  apply ncard_four
  · intro h; apply h1
    have : a * y * (y * y) = y * a * (y * y) := by simpa [mul_assoc] using h
    exact mul_right_cancel this
  · exact h3
  · intro h; apply h2
    have : a * (y * y) * y = y * y * a * y := by simpa [mul_assoc] using h
    exact mul_right_cancel this
  · intro h; apply h2
    have : y * (a * (y * y)) = y * (y * y * a) := by simpa [mul_assoc] using h
    exact mul_left_cancel this
  · intro h; apply h1
    have : y * (a * y * y) = y * (y * a * y) := by simpa [mul_assoc] using h
    have h' : a * y * y = y * a * y := mul_left_cancel this
    exact mul_right_cancel h'
  · intro h; apply h1
    have : y * y * (y * a) = y * y * (a * y) := by simpa [mul_assoc] using h
    exact (mul_left_cancel this).symm

/-- Branch R2 (agent 4): combine the leaves. -/
lemma caseR2 {G : Type*} [Group G] (a b c : G) (hR : a * b * c = c * b * a)
    (h5 : (products a b c).ncard = 5) (hR2 : a * b * a * (c * a⁻¹) = c * a * b) :
    ∃ d e f : G, (products d e f).ncard = 4 := by
  obtain ⟨y, hy, d12, d13, d14, d15, d23, d24, d25, d34, d35, d45⟩ := R2_reduce a b c hR h5 hR2
  have hay : a * y ≠ y * a := by
    intro h; apply d15
    calc y * y * a = y * (y * a) := by group
      _ = y * (a * y) := by rw [h]
      _ = y * a * y := by group
  have hay2 : a * (y * y) ≠ y * y * a := by
    intro h; apply d12
    rw [mul_assoc a, h]
  -- leaf 1
  by_cases hc1 : a ^ 3 * (c * a⁻¹) = (c * a⁻¹) * a ^ 3
  swap
  · exact ⟨_, _, _, R2_leaf1 a b c hR h5 hR2 hc1⟩
  rw [hy] at hc1
  -- leaf 2
  by_cases hc4 : a * (y * y * y) = y * y * y * a
  swap
  · exact ⟨_, _, _, R2_leaf2 a y hay hay2 hc4⟩
  -- leaf 3 conditions
  have k1 : a * y * a⁻¹ * y⁻¹ ≠ 1 := by
    intro h; apply hay
    calc a * y = a * y * a⁻¹ * y⁻¹ * (y * a) := by group
      _ = y * a := by rw [h]; group
  have k2 : y * a⁻¹ * y⁻¹ * a ≠ 1 := by
    intro h; apply hay
    calc a * y = a * (y * a⁻¹ * y⁻¹ * a) * a⁻¹ * y * a := by group
      _ = y * a := by rw [h]; group
  have k3 : a⁻¹ * y⁻¹ * a * y ≠ 1 := by
    intro h; apply hay
    calc a * y = y * a * (a⁻¹ * y⁻¹ * a * y) := by group
      _ = y * a := by rw [h]; group
  by_cases H4 : a * y * a⁻¹ * y⁻¹ = y * a⁻¹ * y⁻¹ * a
  · -- leaf 4 with roles swapped: the triple (y, a, a y⁻¹ a)
    have e1 : Commute a (y * a⁻¹ * y⁻¹) := by
      show a * (y * a⁻¹ * y⁻¹) = (y * a⁻¹ * y⁻¹) * a
      calc a * (y * a⁻¹ * y⁻¹) = a * y * a⁻¹ * y⁻¹ := by group
        _ = y * a⁻¹ * y⁻¹ * a := H4
    have e2 : a * (y * a * y⁻¹) = (y * a * y⁻¹) * a := by
      have := e1.inv_right
      have hh : (y * a⁻¹ * y⁻¹)⁻¹ = y * a * y⁻¹ := by group
      rw [hh] at this
      exact this
    have hv : a * (y⁻¹ * a * y) = (y⁻¹ * a * y) * a := by
      calc a * (y⁻¹ * a * y) = y⁻¹ * ((y * a * y⁻¹) * a) * y := by group
        _ = y⁻¹ * (a * (y * a * y⁻¹)) * y := by rw [e2]
        _ = (y⁻¹ * a * y) * a := by group
    refine ⟨_, _, _, R2_leaf4 y a (Ne.symm hay) ?_ ?_ ?_ hv⟩
    · intro h; apply d45
      have h1 : y * y * a * a = a * y * a * y := by
        calc y * y * a * a = y * (y * a * a) := by group
          _ = y * (y⁻¹ * a * y * a * y) := by rw [h]
          _ = a * y * a * y := by group
      calc a⁻¹ * y * y * a * a = a⁻¹ * (y * y * a * a) := by group
        _ = a⁻¹ * (a * y * a * y) := by rw [h1]
        _ = y * a * y := by group
    · intro h; apply d24
      have h1 : y * y * a * a = a * a * y * y := by
        calc y * y * a * a = y * (y * a * a) := by group
          _ = y * (y⁻¹ * a * a * y * y) := by rw [h]
          _ = a * a * y * y := by group
      calc a * y * y = a⁻¹ * (a * a * y * y) := by group
        _ = a⁻¹ * (y * y * a * a) := by rw [h1]
        _ = a⁻¹ * y * y * a * a := by group
    · intro h; apply d23
      have h1 : a * a * y * y = y * a * y * a := by
        calc a * a * y * y = y * (y⁻¹ * a * a * y * y) := by group
          _ = y * (a * y * a) := by rw [h]
          _ = y * a * y * a := by group
      calc a * y * y = a⁻¹ * (a * a * y * y) := by group
        _ = a⁻¹ * (y * a * y * a) := by rw [h1]
        _ = a⁻¹ * y * a * y * a := by group
  by_cases H6 : y * a⁻¹ * y⁻¹ * a = a⁻¹ * y⁻¹ * a * y
  · have e1 : Commute y (a⁻¹ * y⁻¹ * a) := by
      show y * (a⁻¹ * y⁻¹ * a) = (a⁻¹ * y⁻¹ * a) * y
      calc y * (a⁻¹ * y⁻¹ * a) = y * a⁻¹ * y⁻¹ * a := by group
        _ = a⁻¹ * y⁻¹ * a * y := H6
    have hv : y * (a⁻¹ * y * a) = (a⁻¹ * y * a) * y := by
      have := e1.inv_right
      have hh : (a⁻¹ * y⁻¹ * a)⁻¹ = a⁻¹ * y * a := by group
      rw [hh] at this
      exact this
    exact ⟨_, _, _, R2_leaf4 a y hay d23 d24 d45 hv⟩
  by_cases H5 : a * y * a⁻¹ * y⁻¹ = a⁻¹ * y⁻¹ * a * y
  · -- leaf 4 for the pair (y, z) with z = (y a)⁻¹: the triple (y, z, z y⁻¹ z)
    have hH : a * y * y * a = y * a * a * y := by
      have e : a * y = (a⁻¹ * y⁻¹ * a * y) * (y * a) := by
        calc a * y = (a * y * a⁻¹ * y⁻¹) * (y * a) := by group
          _ = (a⁻¹ * y⁻¹ * a * y) * (y * a) := by rw [H5]
      symm
      calc y * a * a * y = y * a * (a * y) := by group
        _ = y * a * ((a⁻¹ * y⁻¹ * a * y) * (y * a)) := by rw [← e]
        _ = a * y * y * a := by group
    have hv : (a⁻¹ * y⁻¹) * (y⁻¹ * (a⁻¹ * y⁻¹) * y) = (y⁻¹ * (a⁻¹ * y⁻¹) * y) * (a⁻¹ * y⁻¹) := by
      calc (a⁻¹ * y⁻¹) * (y⁻¹ * (a⁻¹ * y⁻¹) * y) = (a * y * y * a)⁻¹ := by group
        _ = (y * a * a * y)⁻¹ := by rw [hH]
        _ = (y⁻¹ * (a⁻¹ * y⁻¹) * y) * (a⁻¹ * y⁻¹) := by group
    have hyz : y * (a⁻¹ * y⁻¹) ≠ (a⁻¹ * y⁻¹) * y := by
      intro h; apply hay
      have h1 : y * a⁻¹ = a⁻¹ * y := by
        calc y * a⁻¹ = y * (a⁻¹ * y⁻¹) * y := by group
          _ = (a⁻¹ * y⁻¹) * y * y := by rw [h]
          _ = a⁻¹ * y := by group
      calc a * y = a * (y * a⁻¹) * a := by group
        _ = a * (a⁻¹ * y) * a := by rw [h1]
        _ = y * a := by group
    refine ⟨_, _, _, R2_leaf4 y (a⁻¹ * y⁻¹) hyz ?_ ?_ ?_ hv⟩
    · intro h; apply d23
      symm
      calc a⁻¹ * y * a * y * a = a⁻¹ * (y * (a⁻¹ * y⁻¹) * (a⁻¹ * y⁻¹))⁻¹ * y := by group
        _ = a⁻¹ * (y⁻¹ * (a⁻¹ * y⁻¹) * y * (a⁻¹ * y⁻¹) * y)⁻¹ * y := by rw [h]
        _ = a * y * y := by group
    · intro h; apply d35
      have hyy : y * y * (a * y * a) = (a * y * a) * y * y := by
        calc y * y * (a * y * a) = y * (y * (a⁻¹ * y⁻¹) * (a⁻¹ * y⁻¹))⁻¹ * y := by group
          _ = y * (y⁻¹ * (a⁻¹ * y⁻¹) * (a⁻¹ * y⁻¹) * y * y)⁻¹ * y := by rw [h]
          _ = (a * y * a) * y * y := by group
      have hinv : (y * y)⁻¹ * (a * y * a) = (a * y * a) * (y * y)⁻¹ := by
        calc (y * y)⁻¹ * (a * y * a) = (y * y)⁻¹ * ((a * y * a) * y * y) * (y * y)⁻¹ := by group
          _ = (y * y)⁻¹ * (y * y * (a * y * a)) * (y * y)⁻¹ := by rw [← hyy]
          _ = (a * y * a) * (y * y)⁻¹ := by group
      have c3 : (y * y * y) * (a * y * a) = (a * y * a) * (y * y * y) := by
        calc (y * y * y) * (a * y * a) = (y * y * y * a) * y * a := by group
          _ = a * (y * y * y) * y * a := by rw [hc4]
          _ = a * y * (y * y * y * a) := by group
          _ = a * y * (a * (y * y * y)) := by rw [hc4]
          _ = (a * y * a) * (y * y * y) := by group
      have hX : y * (a * y * a) = (a * y * a) * y := by
        calc y * (a * y * a) = (y * y * y) * ((y * y)⁻¹ * (a * y * a)) := by group
          _ = (y * y * y) * ((a * y * a) * (y * y)⁻¹) := by rw [hinv]
          _ = ((y * y * y) * (a * y * a)) * (y * y)⁻¹ := by group
          _ = ((a * y * a) * (y * y * y)) * (y * y)⁻¹ := by rw [c3]
          _ = (a * y * a) * y := by group
      calc a⁻¹ * y * a * y * a = a⁻¹ * (y * (a * y * a)) := by group
        _ = a⁻¹ * ((a * y * a) * y) := by rw [hX]
        _ = y * a * y := by group
    · intro h; apply d45
      calc a⁻¹ * y * y * a * a = a⁻¹ * y * ((a⁻¹ * y⁻¹) * y * (a⁻¹ * y⁻¹))⁻¹ := by
            rw [show ((a⁻¹ * y⁻¹) * y * (a⁻¹ * y⁻¹))⁻¹ = y * a * a by group; simp [pow_two, mul_assoc]]; group
        _ = a⁻¹ * y * (y⁻¹ * (a⁻¹ * y⁻¹) * (a⁻¹ * y⁻¹) * y * y)⁻¹ := by rw [h]
        _ = y * a * y := by group
  exact ⟨_, _, _, R2_leaf3 a y k1 k2 k3 H4 H5 H6⟩

/-- R branch: `abc = cba`. Split on the R2 condition. -/
theorem caseR {G : Type*} [Group G] (a b c : G) (hR : a * b * c = c * b * a)
    (h5 : (products a b c).ncard = 5) : ∃ d e f : G, (products d e f).ncard = 4 := by
  by_cases hR2 : a * b * a * (c * a⁻¹) = c * a * b
  · exact caseR2 a b c hR h5 hR2
  · exact ⟨_, _, _, caseR1 a b c hR h5 hR2⟩

/-! ## Reduction and assembly -/

lemma products_swap12 {G : Type*} [Group G] (x y z : G) : products x y z = products y x z := by
  ext w; simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

lemma products_swap23 {G : Type*} [Group G] (x y z : G) : products x y z = products x z y := by
  ext w; simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

lemma products_rot {G : Type*} [Group G] (x y z : G) : products x y z = products y z x := by
  ext w; simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

lemma ncard_six {G : Type*} {p1 p2 p3 p4 p5 p6 : G}
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h15 : p1 ≠ p5) (h16 : p1 ≠ p6)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h25 : p2 ≠ p5) (h26 : p2 ≠ p6)
    (h34 : p3 ≠ p4) (h35 : p3 ≠ p5) (h36 : p3 ≠ p6)
    (h45 : p4 ≠ p5) (h46 : p4 ≠ p6) (h56 : p5 ≠ p6) :
    ({p1, p2, p3, p4, p5, p6} : Set G).ncard = 6 := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  simp [Finset.card_insert_of_notMem, *]

theorem main_proof : ∀ (G : Type*) [Group G],
    (∃ a b c : G, (products a b c).ncard = 5) →
      ∃ d e f : G, (products d e f).ncard = 4 := by
  intro G _ ⟨a, b, c, h5⟩
  -- the 6 products cannot be pairwise distinct
  by_cases h12 : a * b * c = a * c * b
  · exact (not_five (a * b * c) (b * a * c) (b * c * a) (c * a * b) (by
      have hbc : b * c = c * b := by simpa [mul_assoc] using h12
      have e : c * b * a = b * c * a := by rw [hbc]
      intro x hx
      simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with h'|h'|h'|h'|h'|h' <;> subst h' <;> simp [e, h12]) h5).elim
  by_cases h13 : a * b * c = b * a * c
  · exact (not_five (a * b * c) (a * c * b) (b * c * a) (c * a * b) (by
      have hab : a * b = b * a := mul_right_cancel h13
      have e : c * b * a = c * a * b := by rw [mul_assoc, ← hab, ← mul_assoc]
      intro x hx
      simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with h'|h'|h'|h'|h'|h' <;> subst h' <;> simp [e, h13]) h5).elim
  by_cases h25 : a * c * b = c * a * b
  · exact (not_five (a * b * c) (a * c * b) (b * a * c) (c * b * a) (by
      have hac : a * c = c * a := mul_right_cancel h25
      have e : b * c * a = b * a * c := by rw [mul_assoc, ← hac, ← mul_assoc]
      intro x hx
      simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with h'|h'|h'|h'|h'|h' <;> subst h' <;> simp [e, h25]) h5).elim
  by_cases h34 : b * a * c = b * c * a
  · exact (not_five (a * b * c) (a * c * b) (b * a * c) (c * b * a) (by
      have hac : a * c = c * a := by simpa [mul_assoc] using h34
      have e : c * a * b = a * c * b := by rw [hac]
      intro x hx
      simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with h'|h'|h'|h'|h'|h' <;> subst h' <;> simp [e, h34]) h5).elim
  by_cases h46 : b * c * a = c * b * a
  · exact (not_five (a * b * c) (b * a * c) (b * c * a) (c * a * b) (by
      have hbc : b * c = c * b := mul_right_cancel h46
      have e : a * c * b = a * b * c := by rw [mul_assoc, ← hbc, ← mul_assoc]
      intro x hx
      simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with h'|h'|h'|h'|h'|h' <;> subst h' <;> simp [e, h46]) h5).elim
  by_cases h56 : c * a * b = c * b * a
  · exact (not_five (a * b * c) (a * c * b) (b * c * a) (c * a * b) (by
      have hab : a * b = b * a := by simpa [mul_assoc] using h56
      have e : b * a * c = a * b * c := by rw [hab]
      intro x hx
      simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with h'|h'|h'|h'|h'|h' <;> subst h' <;> simp [e, h56]) h5).elim
  -- cyclic pairs
  by_cases h14 : a * b * c = b * c * a
  · exact caseC a b c h14 h5
  by_cases h15 : a * b * c = c * a * b
  · exact caseC c a b h15.symm (by rw [← products_rot, ← products_rot]; exact h5)
  by_cases h45 : b * c * a = c * a * b
  · exact caseC b c a h45 (by rw [← products_rot]; exact h5)
  by_cases h26 : a * c * b = c * b * a
  · exact caseC a c b h26 (by rw [← products_swap23]; exact h5)
  by_cases h23 : a * c * b = b * a * c
  · exact caseC b a c h23.symm (by rw [← products_swap12]; exact h5)
  by_cases h36 : b * a * c = c * b * a
  · exact caseC c b a h36.symm (by
      rw [show products c b a = products a b c by
        ext w; simp only [products, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]; exact h5)
  -- reversal pairs
  by_cases h16 : a * b * c = c * b * a
  · exact caseR a b c h16 h5
  by_cases h24 : a * c * b = b * c * a
  · exact caseR a c b h24 (by rw [← products_swap23]; exact h5)
  by_cases h35 : b * a * c = c * a * b
  · exact caseR b a c h35 (by rw [← products_swap12]; exact h5)
  -- all distinct: 6 products
  exfalso
  have h6 := ncard_six h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
  unfold products at h5
  omega

theorem OMA.solution : type_of% @OMA.S_mo_308588.main := main_proof
