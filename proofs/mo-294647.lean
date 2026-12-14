import OMAStatements.S_mo_294647
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith

open OMA.S_mo_294647

private lemma stepVal_not (b : Bool) : stepVal (!b) = -stepVal b := by
  cases b <;> rfl

private lemma walkPos_zero {n : ℕ} (s : Fin n → Bool) : walkPos s 0 = 0 := by
  simp [walkPos]

private lemma walkPos_succ {n : ℕ} (s : Fin n → Bool) (t : ℕ) (ht : t < n) :
    walkPos s (t + 1) = walkPos s t + stepVal (s ⟨t, ht⟩) := by
  unfold walkPos
  have hsplit : ∀ i : Fin n,
      (if i.val < t + 1 then stepVal (s i) else 0) =
      (if i.val < t then stepVal (s i) else 0) +
      (if i = ⟨t, ht⟩ then stepVal (s i) else 0) := by
    intro i
    by_cases hi : i.val < t
    · have hne : i ≠ ⟨t, ht⟩ := by
        intro h
        have hv : i.val = t := congrArg Fin.val h
        omega
      have hlt : i.val < t + 1 := by omega
      simp [hi, hne, hlt]
    · by_cases heq : i = ⟨t, ht⟩
      · subst heq
        simp
      · have hne : i.val ≠ t := fun h => heq (Fin.ext h)
        have hnot : ¬ i.val < t + 1 := by omega
        simp [hi, heq, hnot]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma hits_of_ge {n : ℕ} (s : Fin n → Bool) (k : ℤ) (hk : 0 < k) :
    ∀ t ≤ n, k ≤ walkPos s t → ∃ u ≤ t, walkPos s u = k := by
  intro t
  induction t with
  | zero =>
    intro _ hge
    rw [walkPos_zero] at hge
    omega
  | succ t ih =>
    intro htn hge
    by_cases hprev : k ≤ walkPos s t
    · obtain ⟨u, hu, heq⟩ := ih (by omega) hprev
      exact ⟨u, by omega, heq⟩
    · rw [walkPos_succ s t (by omega)] at hge
      have hstep : stepVal (s ⟨t, by omega⟩) = 1 ∨ stepVal (s ⟨t, by omega⟩) = -1 := by
        cases s ⟨t, by omega⟩ <;> simp [stepVal]
      refine ⟨t + 1, le_refl _, ?_⟩
      rw [walkPos_succ s t (by omega)]
      omega

private def flipAfter {n : ℕ} (t₀ : ℕ) (s : Fin n → Bool) : Fin n → Bool :=
  fun i => if i.val < t₀ then s i else !(s i)

private lemma flipAfter_invol {n : ℕ} (t₀ : ℕ) (s : Fin n → Bool) :
    flipAfter t₀ (flipAfter t₀ s) = s := by
  funext i
  unfold flipAfter
  by_cases h : i.val < t₀ <;> simp [h]

private lemma walkPos_flipAfter_le {n : ℕ} (t₀ : ℕ) (s : Fin n → Bool) (u : ℕ) (hu : u ≤ t₀) :
    walkPos (flipAfter t₀ s) u = walkPos s u := by
  unfold walkPos flipAfter
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val < u
  · have h' : i.val < t₀ := by omega
    simp [h, h']
  · simp [h]

private lemma walkPos_flipAfter_final {n : ℕ} (t₀ : ℕ) (s : Fin n → Bool) :
    walkPos (flipAfter t₀ s) n = 2 * walkPos s t₀ - walkPos s n := by
  have h1 : ∀ i : Fin n,
      (if i.val < n then stepVal (flipAfter t₀ s i) else 0) +
      (if i.val < n then stepVal (s i) else 0) =
      (if i.val < t₀ then stepVal (s i) else 0) +
      (if i.val < t₀ then stepVal (s i) else 0) := by
    intro i
    have hin : i.val < n := i.isLt
    unfold flipAfter
    by_cases h : i.val < t₀
    · simp only [hin, if_true, h]
    · simp only [hin, if_true, h, if_false, stepVal_not]
      omega
  have hsum : walkPos (flipAfter t₀ s) n + walkPos s n = walkPos s t₀ + walkPos s t₀ := by
    unfold walkPos
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => h1 i
  linarith

private noncomputable def hitTime {n : ℕ} (s : Fin n → Bool) (k : ℤ) (h : hits s k) : ℕ :=
  @Nat.find (fun t => t ≤ n ∧ walkPos s t = k) (Classical.decPred _) h

private lemma hitTime_spec {n : ℕ} (s : Fin n → Bool) (k : ℤ) (h : hits s k) :
    hitTime s k h ≤ n ∧ walkPos s (hitTime s k h) = k :=
  @Nat.find_spec (fun t => t ≤ n ∧ walkPos s t = k) (Classical.decPred _) h

private lemma hitTime_min {n : ℕ} (s : Fin n → Bool) (k : ℤ) (h : hits s k)
    (u : ℕ) (hu : u < hitTime s k h) : walkPos s u ≠ k := by
  have hmin := @Nat.find_min (fun t => t ≤ n ∧ walkPos s t = k) (Classical.decPred _) h u hu
  have hle : u ≤ n := le_trans (le_of_lt hu) (hitTime_spec s k h).1
  intro heq
  exact hmin ⟨hle, heq⟩

private lemma hits_flipAfter {n : ℕ} (s : Fin n → Bool) (k : ℤ) (h : hits s k) :
    hits (flipAfter (hitTime s k h) s) k := by
  refine ⟨hitTime s k h, (hitTime_spec s k h).1, ?_⟩
  rw [walkPos_flipAfter_le _ _ _ (le_refl _)]
  exact (hitTime_spec s k h).2

private lemma hitTime_flipAfter {n : ℕ} (s : Fin n → Bool) (k : ℤ) (h : hits s k) :
    hitTime (flipAfter (hitTime s k h) s) k (hits_flipAfter s k h) = hitTime s k h := by
  let t₀ := hitTime s k h
  let s' := flipAfter t₀ s
  let h' := hits_flipAfter s k h
  have hle1 : hitTime s' k h' ≤ t₀ := by
    have hspec : t₀ ≤ n ∧ walkPos s' t₀ = k :=
      ⟨(hitTime_spec s k h).1, by
        rw [walkPos_flipAfter_le _ _ _ (le_refl _)]
        exact (hitTime_spec s k h).2⟩
    exact @Nat.find_min' (fun t => t ≤ n ∧ walkPos s' t = k) (Classical.decPred _) h' t₀ hspec
  by_contra hne
  have hlt : hitTime s' k h' < t₀ := lt_of_le_of_ne hle1 hne
  have heq : walkPos s (hitTime s' k h') = k := by
    rw [← walkPos_flipAfter_le t₀ s (hitTime s' k h') (le_of_lt hlt)]
    exact (hitTime_spec s' k h').2
  exact hitTime_min s k h (hitTime s' k h') hlt heq

theorem OMA.solution : type_of% @OMA.S_mo_294647.main := by
  intro n k m hk hmk
  let e : {s : Fin n → Bool // hits s k ∧ walkPos s n = m} ≃
      {s : Fin n → Bool // walkPos s n = 2 * k - m} :=
    { toFun := fun ⟨s, hhit, hm⟩ =>
        ⟨flipAfter (hitTime s k hhit) s, by
          rw [walkPos_flipAfter_final, (hitTime_spec s k hhit).2, hm]⟩
      invFun := fun ⟨s, hm'⟩ =>
        have hhit : hits s k := hits_of_ge s k hk n (le_refl n) (by omega)
        ⟨flipAfter (hitTime s k hhit) s,
          hits_flipAfter s k hhit, by
          rw [walkPos_flipAfter_final, (hitTime_spec s k hhit).2, hm']
          omega⟩
      left_inv := fun ⟨s, hhit, hm⟩ => by
        apply Subtype.ext
        dsimp only
        have hhit' : hits (flipAfter (hitTime s k hhit) s) k := hits_flipAfter s k hhit
        have ht : hitTime (flipAfter (hitTime s k hhit) s) k
            (hits_of_ge (flipAfter (hitTime s k hhit) s) k hk n (le_refl n) (by
              rw [walkPos_flipAfter_final, (hitTime_spec s k hhit).2, hm]; omega)) =
            hitTime s k hhit := hitTime_flipAfter s k hhit
        rw [ht, flipAfter_invol]
      right_inv := fun ⟨s, hm'⟩ => by
        apply Subtype.ext
        dsimp only
        have hhit : hits s k := hits_of_ge s k hk n (le_refl n) (by omega)
        have ht := hitTime_flipAfter s k hhit
        rw [ht, flipAfter_invol] }
  exact Nat.card_congr e
