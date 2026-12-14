import OMAStatements.S_mo_228385
import Mathlib

open OMA.S_mo_228385

namespace OMA.P_mo_228385

lemma sum_cons {m n : ℕ} (F : (Fin (n+1) → Fin m) → ℝ) :
    ∑ w, F w = ∑ x : Fin m, ∑ v : Fin n → Fin m, F (Fin.cons x v) := by
  calc ∑ w, F w = ∑ q : Fin m × (Fin n → Fin m), F (Fin.consEquiv (fun _ => Fin m) q) :=
        ((Fin.consEquiv (fun _ : Fin (n+1) => Fin m)).sum_comp F).symm
    _ = _ := Fintype.sum_prod_type _

lemma weight_cons {m n : ℕ} (P : Fin m → Fin m → ℝ) (p : Fin m → ℝ) (x : Fin m)
    (v : Fin n → Fin m) :
    weight P (n+1) p (Fin.cons x v) = p x * weight P n (P x) v := by
  simp [weight]

lemma visits_cons {m n : ℕ} (C : Fin m → Bool) (x : Fin m) (v : Fin n → Fin m) :
    visits C (Fin.cons x v) = (if C x then 1 else 0) + visits C v := by
  unfold visits
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma weight_nonneg {m : ℕ} (P : Fin m → Fin m → ℝ) (hP : ∀ x y, 0 ≤ P x y) :
    ∀ (n : ℕ) (p : Fin m → ℝ), (∀ x, 0 ≤ p x) → ∀ w : Fin n → Fin m, 0 ≤ weight P n p w := by
  intro n
  induction n with
  | zero => intro p _ w; simp [weight]
  | succ n ih =>
    intro p hp w
    simp only [weight]
    exact mul_nonneg (hp _) (ih _ (hP _) _)

lemma sum_weight {m : ℕ} (P : Fin m → Fin m → ℝ) (hP1 : ∀ x, ∑ y, P x y = 1) :
    ∀ (n : ℕ) (p : Fin m → ℝ), ∑ x, p x = 1 → ∑ w : Fin n → Fin m, weight P n p w = 1 := by
  intro n
  induction n with
  | zero => intro p _; simp [weight]
  | succ n ih =>
    intro p hp
    rw [sum_cons]
    have h : ∀ x, ∑ v : Fin n → Fin m, weight P n (P x) v = 1 := fun x => ih _ (hP1 x)
    simp only [weight_cons, ← Finset.mul_sum, h, mul_one]
    exact hp

lemma thr {m : ℕ} (P : Fin m → Fin m → ℝ) (C : Fin m → Bool) :
    ∀ (n : ℕ) (p : Fin m → ℝ) (B : Fin n → Fin m → Bool) (r : ℕ),
      threshold P C n p B r = ∑ w : Fin n → Fin m,
        if ((∀ s, B s (w s) = true) ∧ r ≤ visits C w) then weight P n p w else 0 := by
  intro n
  induction n with
  | zero => intro p B r; simp [threshold, weight, visits]
  | succ n ih =>
    intro p B r
    rw [sum_cons]
    simp only [threshold]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ih]
    by_cases hx : B 0 x = true
    · rw [if_pos hx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have e2 : ∀ c : ℕ, (r ≤ c + visits C v ↔ r - c ≤ visits C v) := fun c => by omega
      have e : ((∀ s, B s ((Fin.cons x v : Fin (n+1) → Fin m) s) = true) ∧ r ≤ visits C (Fin.cons x v)) ↔
          ((∀ s, Fin.tail B s (v s) = true) ∧ r - (if C x then 1 else 0) ≤ visits C v) := by
        rw [Fin.forall_fin_succ, visits_cons, e2]
        simp [hx, Fin.tail]
      rw [weight_cons]
      by_cases h : ((∀ s, Fin.tail B s (v s) = true) ∧ r - (if C x then 1 else 0) ≤ visits C v)
      · rw [if_pos h, if_pos (e.mpr h)]
      · rw [if_neg h, if_neg (fun h' => h (e.mp h')), mul_zero]
    · rw [if_neg hx]
      symm
      refine Finset.sum_eq_zero fun v _ => ?_
      exact if_neg (fun h => hx (by simpa using h.1 0))

lemma rank_iff {m n : ℕ} (C : Fin m → Bool) (hC : ∀ a b, a ≤ b → C b = true → C a = true)
    (w : Fin n → Fin m) (j : Fin n) : j.val + 1 ≤ visits C w ↔ C (kth w j) = true := by
  have hm := Tuple.monotone_sort w
  have hv : visits C w =
      (Finset.univ.filter (fun k => C (w (Tuple.sort w k)) = true)).card := by
    unfold visits
    rw [Finset.card_filter]
    exact (Equiv.sum_comp (Tuple.sort w) (fun i => if C (w i) = true then 1 else 0)).symm
  rw [hv]
  unfold kth
  constructor
  · intro h
    by_contra hc
    have hsub : (Finset.univ.filter (fun k => C (w (Tuple.sort w k)) = true)) ⊆ Finset.Iio j := by
      intro k hk
      rw [Finset.mem_filter] at hk
      rw [Finset.mem_Iio]
      by_contra hkj
      exact hc (hC _ _ (hm (not_lt.mp hkj)) hk.2)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega
  · intro h
    have hsub : Finset.Iic j ⊆ (Finset.univ.filter (fun k => C (w (Tuple.sort w k)) = true)) := by
      intro k hk
      rw [Finset.mem_Iic] at hk
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hC _ _ (hm hk) h⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega

lemma ite_sub {a b c : Prop} {_ : Decidable a} {_ : Decidable b} {_ : Decidable c} (W : ℝ)
    (h : a ↔ (b ∧ ¬ c)) (hcb : c → b) :
    (if b then W else 0) - (if c then W else 0) = (if a then W else 0) := by
  by_cases hb : b <;> by_cases hc : c <;> simp_all

lemma rankMass_eq {m n : ℕ} (p : Fin m → ℝ) (P : Fin m → Fin m → ℝ)
    (B : Fin n → Fin m → Bool) (j : Fin n) (i : Fin m) :
    rankMass p P B j i = ∑ w : Fin n → Fin m,
      if ((∀ s, B s (w s) = true) ∧ kth w j = i) then weight P n p w else 0 := by
  unfold rankMass
  rw [thr, thr, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hA := rank_iff (fun x => decide (x ≤ i))
    (by intro a b hab hb; simp only [decide_eq_true_eq] at hb ⊢; exact le_trans hab hb) w j
  have hB := rank_iff (fun x => decide (x < i))
    (by intro a b hab hb; simp only [decide_eq_true_eq] at hb ⊢; exact lt_of_le_of_lt hab hb) w j
  simp only [decide_eq_true_eq] at hA hB
  refine ite_sub _ ?_ ?_
  · constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, hA.mpr h2.le⟩, fun h => (hB.mp h.2).ne h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, le_antisymm (hA.mp h2) (not_lt.mp fun h => h3 ⟨h1, hB.mpr h⟩)⟩
  · exact fun h => ⟨h.1, hA.mpr (hB.mp h.2).le⟩

end OMA.P_mo_228385

open OMA.P_mo_228385

theorem OMA.solution : type_of% @OMA.S_mo_228385.main := by
  intro m n p P hp hp1 hP hP1 j t
  refine ⟨weight_nonneg P hP n p hp, sum_weight P hP1 n p hp1, ?_, ?_⟩
  · intro i
    unfold pathProb
    rw [rankMass_eq]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : kth w j = i <;> simp [h]
  · unfold pathProb
    simp only [rankMass_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hat : ∀ i : Fin m, (∀ s, atState t i s (w s) = true) ↔ w t = i := by
      intro i
      constructor
      · intro h
        simpa [atState] using h t
      · intro h s
        unfold atState
        rw [decide_eq_true_eq]
        by_cases hs : s = t
        · right; rw [hs]; exact h
        · left; exact hs
    simp only [hat]
    by_cases h : w t = kth w j
    · have h3 : ∀ i : Fin m, (w t = i ∧ kth w j = i) ↔ kth w j = i :=
        fun i => ⟨fun h' => h'.2, fun h' => ⟨h.trans h', h'⟩⟩
      simp [h3, h]
    · have h3 : ∀ i : Fin m, ¬ (w t = i ∧ kth w j = i) :=
        fun i h' => h (h'.1.trans h'.2.symm)
      simp [h3, h]
