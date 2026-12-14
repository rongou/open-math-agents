/-
Constructive proof for MathOverflow #365843:
Boundary differences in two graphs

Source: https://mathoverflow.net/questions/365843/boundary-differences-in-two-graphs

We prove all four parts of the theorem:
1. Parametric local-degree sufficiency: if `Γ` is connected on `Fin n` (`n ≥ 1`),
   `Δ(Γ ∩ Ξ) ≤ b`, and `δ(Γ) + 1 ≥ (6 * c * (b + 1))^2` (`c ≥ 1`), then there exists
   a non-empty subset `S` connected in `Γ ∪ Ξ` (in fact in `Γ`) such that
   `c * |∂_Γ S \ ∂_{Γ ∩ Ξ} S| ≥ (c - 1) * n`.
2. Concrete `ε = 1/2` specialization (`c = 2`).
3. Non-vacuity via `(K_n, emptyGraph n)` for all `b` and `n ≥ 144 * (b + 1)^2`.
4. Necessity of bounding `Γ ∩ Ξ`: whenever `E(Γ) ⊆ E(Ξ)`, `∂_Γ S \ ∂_{Γ ∩ Ξ} S = ∅`.
-/

import OMAStatements.S_mo_365843

open OMA.S_mo_365843

namespace OMA.P_mo_365843

/-! ### Section 1: Finite Counting, Existential Checks, and Double Counting -/

private theorem fin_eq_last_of_not_lt {n : Nat} {i : Fin (n + 1)} (h : ¬ i.val < n) :
    i = ⟨n, Nat.lt_succ_self n⟩ := by
  apply Fin.ext
  have hi : i.val < n + 1 := i.isLt
  dsimp only
  omega

private def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f =>
      f ⟨n, Nat.lt_succ_self n⟩ +
        sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

private theorem sumFin_zero : ∀ n : Nat, sumFin n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by
      simp only [sumFin, Nat.zero_add]
      exact sumFin_zero n

private theorem anyFin_eq_true_iff :
    ∀ (n : Nat) (P : Fin n → Bool),
      anyFin n P = true ↔ ∃ i : Fin n, P i = true
  | 0, _ => by
      constructor
      · intro h; cases h
      · rintro ⟨i, _⟩; exact Fin.elim0 i
  | n + 1, P => by
      simp only [anyFin, Bool.or_eq_true]
      constructor
      · intro h
        rcases h with hlast | hrest
        · exact ⟨⟨n, Nat.lt_succ_self n⟩, hlast⟩
        · obtain ⟨i, hi⟩ := (anyFin_eq_true_iff n _).mp hrest
          exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
      · rintro ⟨i, hi⟩
        by_cases h : i.val < n
        · right
          exact (anyFin_eq_true_iff n _).mpr ⟨⟨i.val, h⟩, hi⟩
        · left
          rw [← fin_eq_last_of_not_lt h]
          exact hi

private theorem countFin_congr :
    ∀ (n : Nat) (P Q : Fin n → Bool),
      (∀ i, P i = Q i) → countFin n P = countFin n Q
  | 0, _, _, _ => rfl
  | n + 1, P, Q, h => by
      simp only [countFin]
      rw [h ⟨n, Nat.lt_succ_self n⟩]
      have ih := countFin_congr n
        (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => Q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      rw [ih]

private theorem countFin_mono :
    ∀ (n : Nat) (P Q : Fin n → Bool),
      (∀ i, P i = true → Q i = true) → countFin n P ≤ countFin n Q
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, P, Q, h => by
      simp only [countFin]
      have ih := countFin_mono n
        (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => Q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i hi => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)
      rcases Bool.eq_false_or_eq_true (P ⟨n, Nat.lt_succ_self n⟩) with hp | hp
      · have hq := h ⟨n, Nat.lt_succ_self n⟩ hp
        simp [hp, hq]
        omega
      · rcases Bool.eq_false_or_eq_true (Q ⟨n, Nat.lt_succ_self n⟩) with hq | hq <;>
          simp [hp, hq] <;> omega

private theorem countFin_all_true :
    ∀ n : Nat, countFin n (fun _ => true) = n
  | 0 => rfl
  | n + 1 => by
      simp only [countFin, ↓reduceIte]
      rw [countFin_all_true n]
      omega

private theorem countFin_eq_zero_of_false :
    ∀ (n : Nat) (P : Fin n → Bool),
      (∀ i, P i = false) → countFin n P = 0
  | 0, _, _ => rfl
  | n + 1, P, h => by
      simp only [countFin, h ⟨n, Nat.lt_succ_self n⟩, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact countFin_eq_zero_of_false n _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

private theorem countFin_pos_of_true :
    ∀ (n : Nat) (P : Fin n → Bool) (i : Fin n),
      P i = true → 0 < countFin n P
  | 0, _, i, _ => Fin.elim0 i
  | n + 1, P, i, hi => by
      simp only [countFin]
      by_cases h : i.val < n
      · have ih := countFin_pos_of_true n
          (fun j => P ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨i.val, h⟩ hi
        omega
      · rw [← fin_eq_last_of_not_lt h, hi]
        simp only [↓reduceIte]
        omega

private theorem exists_true_of_countFin_pos :
    ∀ (n : Nat) (P : Fin n → Bool),
      0 < countFin n P → ∃ i : Fin n, P i = true
  | 0, _, h => by simp [countFin] at h
  | n + 1, P, h => by
      simp only [countFin] at h
      cases hp : P ⟨n, Nat.lt_succ_self n⟩
      · rw [hp] at h
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
        obtain ⟨i, hi⟩ := exists_true_of_countFin_pos n _ h
        exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
      · exact ⟨⟨n, Nat.lt_succ_self n⟩, hp⟩

private theorem countFin_or_le :
    ∀ (n : Nat) (P Q : Fin n → Bool),
      countFin n (fun i => P i || Q i) ≤ countFin n P + countFin n Q
  | 0, _, _ => Nat.le_refl 0
  | n + 1, P, Q => by
      simp only [countFin]
      have ih := countFin_or_le n
        (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => Q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      rcases Bool.eq_false_or_eq_true (P ⟨n, Nat.lt_succ_self n⟩) with hp | hp <;>
        rcases Bool.eq_false_or_eq_true (Q ⟨n, Nat.lt_succ_self n⟩) with hq | hq <;>
        simp [hp, hq] <;> omega

private theorem countFin_split :
    ∀ (n : Nat) (P Q : Fin n → Bool),
      countFin n (fun i => P i && Q i) + countFin n (fun i => P i && !Q i) = countFin n P
  | 0, _, _ => rfl
  | n + 1, P, Q => by
      simp only [countFin]
      have ih := countFin_split n
        (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => Q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      rcases Bool.eq_false_or_eq_true (P ⟨n, Nat.lt_succ_self n⟩) with hp | hp <;>
        rcases Bool.eq_false_or_eq_true (Q ⟨n, Nat.lt_succ_self n⟩) with hq | hq <;>
        simp [hp, hq] <;> omega

private theorem countFin_compl :
    ∀ (n : Nat) (P : Fin n → Bool),
      countFin n P + countFin n (fun i => !P i) = n
  | 0, _ => rfl
  | n + 1, P => by
      simp only [countFin]
      have ih := countFin_compl n (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      rcases Bool.eq_false_or_eq_true (P ⟨n, Nat.lt_succ_self n⟩) with hp | hp <;>
        simp [hp] <;> omega

private theorem countFin_eq_indicator :
    ∀ (n : Nat) (v : Fin n),
      countFin n (fun i => i == v) = 1
  | 0, v => Fin.elim0 v
  | n + 1, v => by
      simp only [countFin]
      by_cases h : v.val < n
      · have hne : (⟨n, Nat.lt_succ_self n⟩ == v) = false := by
          simp [Fin.ext_iff]
          omega
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hcongr :
            countFin n (fun i : Fin n => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) == v) =
            countFin n (fun i : Fin n => i == ⟨v.val, h⟩) := by
          apply countFin_congr
          intro i
          by_cases heq : i.val = v.val
          · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = v := Fin.ext heq
            have h2 : i = ⟨v.val, h⟩ := Fin.ext heq
            rw [h1, h2]
            simp
          · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ v := by
              intro hc; exact heq (congrArg Fin.val hc)
            have h2 : i ≠ ⟨v.val, h⟩ := by
              intro hc; exact heq (congrArg Fin.val hc)
            rw [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
        rw [hcongr]
        exact countFin_eq_indicator n ⟨v.val, h⟩
      · rw [fin_eq_last_of_not_lt h]
        simp only [beq_self_eq_true, ↓reduceIte]
        have hzero :
            countFin n (fun i : Fin n => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) == ⟨n, Nat.lt_succ_self n⟩) = 0 := by
          apply countFin_eq_zero_of_false
          intro i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
            intro hc
            have hval : i.val = n := congrArg Fin.val hc
            have hilt : i.val < n := i.isLt
            omega
          exact beq_eq_false_iff_ne.mpr hne
        rw [hzero]

private theorem countFin_insert_le {n : Nat} (P : Fin n → Bool) (v : Fin n) :
    countFin n (fun i => P i || (i == v)) ≤ countFin n P + 1 := by
  have h1 := countFin_or_le n P (fun i => i == v)
  rw [countFin_eq_indicator n v] at h1
  exact h1

private theorem countFin_lt_of_sub_witness :
    ∀ (n : Nat) (P Q : Fin n → Bool) (w : Fin n),
      (∀ i, Q i = true → P i = true) →
      P w = true → Q w = false →
      countFin n Q + 1 ≤ countFin n P
  | 0, _, _, w, _, _, _ => Fin.elim0 w
  | n + 1, P, Q, w, hsub, hpw, hqw => by
      simp only [countFin]
      by_cases h : w.val < n
      · have ih := countFin_lt_of_sub_witness n
          (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => Q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          ⟨w.val, h⟩
          (fun i hi => hsub ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)
          hpw hqw
        rcases Bool.eq_false_or_eq_true (Q ⟨n, Nat.lt_succ_self n⟩) with hq | hq
        · have hp := hsub ⟨n, Nat.lt_succ_self n⟩ hq
          simp [hp, hq]
          omega
        · rcases Bool.eq_false_or_eq_true (P ⟨n, Nat.lt_succ_self n⟩) with hp | hp <;>
            simp [hp, hq] <;> omega
      · have hw : w = ⟨n, Nat.lt_succ_self n⟩ := fin_eq_last_of_not_lt h
        rw [hw] at hpw hqw
        rw [hpw, hqw]
        simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add]
        have hmono := countFin_mono n
          (fun i => Q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i hi => hsub ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)
        omega

private theorem countFin_add_one_of_false :
    ∀ (n : Nat) (P : Fin n → Bool) (v : Fin n),
      P v = false →
      countFin n (fun i => (i == v) || P i) = countFin n P + 1
  | 0, _, v, _ => Fin.elim0 v
  | n + 1, P, v, hfv => by
      simp only [countFin]
      by_cases h : v.val < n
      · have hne : (⟨n, Nat.lt_succ_self n⟩ == v) = false := by
          simp [Fin.ext_iff]
          omega
        simp only [hne, Bool.false_or]
        have hcongr :
            countFin n (fun i : Fin n =>
              ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) == v) ||
                P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
            countFin n (fun i : Fin n =>
              (i == ⟨v.val, h⟩) || P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
          apply countFin_congr
          intro i
          by_cases heq : i.val = v.val
          · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = v := Fin.ext heq
            have h2 : i = ⟨v.val, h⟩ := Fin.ext heq
            rw [h1, h2]
            simp
          · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ v := by
              intro hc; exact heq (congrArg Fin.val hc)
            have h2 : i ≠ ⟨v.val, h⟩ := by
              intro hc; exact heq (congrArg Fin.val hc)
            rw [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
        rw [hcongr]
        have ih := countFin_add_one_of_false n
          (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨v.val, h⟩ hfv
        rw [ih]
        omega
      · have hv : v = ⟨n, Nat.lt_succ_self n⟩ := fin_eq_last_of_not_lt h
        rw [hv] at hfv
        rw [hv]
        simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, hfv, Bool.false_eq_true, Nat.zero_add]
        have hcongr :
            countFin n (fun i : Fin n =>
              ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) == ⟨n, Nat.lt_succ_self n⟩) ||
                P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
            countFin n (fun i : Fin n => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
          apply countFin_congr
          intro i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
            intro hc
            have hval : i.val = n := congrArg Fin.val hc
            have hilt : i.val < n := i.isLt
            omega
          rw [beq_eq_false_iff_ne.mpr hne, Bool.false_or]
        rw [hcongr]
        omega

private theorem sumFin_congr :
    ∀ (n : Nat) (f g : Fin n → Nat),
      (∀ i, f i = g i) → sumFin n f = sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      simp only [sumFin]
      rw [h ⟨n, Nat.lt_succ_self n⟩]
      rw [sumFin_congr n _ _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

private theorem sumFin_mono :
    ∀ (n : Nat) (f g : Fin n → Nat),
      (∀ i, f i ≤ g i) → sumFin n f ≤ sumFin n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, f, g, h => by
      simp only [sumFin]
      have h1 := h ⟨n, Nat.lt_succ_self n⟩
      have h2 := sumFin_mono n _ _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      omega

private theorem sumFin_add :
    ∀ (n : Nat) (f g : Fin n → Nat),
      sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      simp only [sumFin]
      rw [sumFin_add n]
      omega

private theorem sumFin_ite_const :
    ∀ (n : Nat) (P : Fin n → Bool) (c : Nat),
      sumFin n (fun i => if P i then c else 0) = c * countFin n P
  | 0, _, _ => by simp [sumFin, countFin]
  | n + 1, P, c => by
      simp only [sumFin, countFin]
      rw [sumFin_ite_const n _ c]
      rcases Bool.eq_false_or_eq_true (P ⟨n, Nat.lt_succ_self n⟩) with hp | hp
      · simp [hp, Nat.mul_add]
      · simp [hp]

private theorem countFin_eq_sumFin :
    ∀ (n : Nat) (P : Fin n → Bool),
      countFin n P = sumFin n (fun i => if P i then 1 else 0)
  | 0, _ => rfl
  | n + 1, P => by
      simp only [countFin, sumFin]
      rw [countFin_eq_sumFin n]

private theorem sumFin_swap :
    ∀ (n m : Nat) (f : Fin n → Fin m → Nat),
      sumFin n (fun i => sumFin m (fun j => f i j)) =
      sumFin m (fun j => sumFin n (fun i => f i j))
  | 0, m, _ => by
      simp only [sumFin]
      exact (sumFin_zero m).symm
  | n + 1, m, f => by
      simp only [sumFin]
      rw [sumFin_swap n m (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)]
      rw [← sumFin_add m]

private theorem sumFin_pigeonhole :
    ∀ (n : Nat) (f : Fin n → Nat),
      0 < n → ∃ i : Fin n, sumFin n f ≤ n * f i
  | 0, _, hn => by omega
  | 1, f, _ => by
      refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
      simp [sumFin]
  | n + 2, f, _ => by
      let f' : Fin (n + 1) → Nat := fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      obtain ⟨i, hi⟩ := sumFin_pigeonhole (n + 1) f' (Nat.succ_pos n)
      have hunfold : sumFin (n + 2) f = f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ + sumFin (n + 1) f' := rfl
      by_cases hcmp : f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ ≤ f' i
      · refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ?_⟩
        rw [hunfold]
        have hmul : (n + 2) * f' i = f' i + (n + 1) * f' i := by
          rw [Nat.succ_mul]
          omega
        change f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ + sumFin (n + 1) f' ≤ (n + 2) * f' i
        omega
      · refine ⟨⟨n + 1, Nat.lt_succ_self (n + 1)⟩, ?_⟩
        rw [hunfold]
        have hle : f' i ≤ f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by omega
        have hmul1 : (n + 1) * f' i ≤ (n + 1) * f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ :=
          Nat.mul_le_mul_left (n + 1) hle
        have hmul2 : (n + 2) * f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ =
            f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ + (n + 1) * f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
          rw [Nat.succ_mul]
          omega
        omega

/-! ### Section 2: Greedy Dominating Set -/

private def closedNbhd {n : Nat} (Γ : SimpleGraph n) (v u : Fin n) : Bool :=
  (u == v) || Γ.adj v u

private theorem closedNbhd_symm {n : Nat} (Γ : SimpleGraph n) (v u : Fin n) :
    closedNbhd Γ v u = closedNbhd Γ u v := by
  unfold closedNbhd
  rw [Γ.symm v u]
  by_cases h : u = v
  · subst h; simp
  · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]

private theorem countFin_closedNbhd {n : Nat} (Γ : SimpleGraph n) (v : Fin n) :
    countFin n (closedNbhd Γ v) = deg Γ v + 1 := by
  unfold closedNbhd deg
  exact countFin_add_one_of_false n (fun u => Γ.adj v u) v (Γ.loopless v)

private theorem double_count_closedNbhd {n : Nat} (Γ : SimpleGraph n) (U : Fin n → Bool) :
    sumFin n (fun v => countFin n (fun u => U u && closedNbhd Γ v u)) =
    sumFin n (fun u => if U u then countFin n (closedNbhd Γ u) else 0) := by
  have h1 :
      sumFin n (fun v => countFin n (fun u => U u && closedNbhd Γ v u)) =
      sumFin n (fun v => sumFin n (fun u => if U u && closedNbhd Γ v u then 1 else 0)) := by
    apply sumFin_congr
    intro v
    exact countFin_eq_sumFin n (fun u => U u && closedNbhd Γ v u)
  rw [h1, sumFin_swap]
  apply sumFin_congr
  intro u
  cases hu : U u
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact sumFin_zero n
  · simp only [Bool.true_and, ↓reduceIte]
    rw [← countFin_eq_sumFin n (fun v => closedNbhd Γ v u)]
    apply countFin_congr
    intro v
    exact closedNbhd_symm Γ v u

private theorem greedy_step {n k : Nat} (hn : 0 < n) (hk : 0 < k)
    (Γ : SimpleGraph n) (hdeg : ∀ u : Fin n, k * k ≤ deg Γ u + 1)
    (U : Fin n → Bool) (hU : n < k * countFin n U) :
    ∃ v : Fin n, k ≤ countFin n (fun u => U u && closedNbhd Γ v u) := by
  have hsum_eq := double_count_closedNbhd Γ U
  have hsum_lb :
      k * k * countFin n U ≤
        sumFin n (fun v => countFin n (fun u => U u && closedNbhd Γ v u)) := by
    rw [hsum_eq]
    calc
      k * k * countFin n U
          = sumFin n (fun u => if U u then k * k else 0) :=
            (sumFin_ite_const n U (k * k)).symm
      _ ≤ sumFin n (fun u => if U u then countFin n (closedNbhd Γ u) else 0) := by
            apply sumFin_mono
            intro u
            cases U u
            · simp
            · simp only [↓reduceIte]
              rw [countFin_closedNbhd Γ u]
              exact hdeg u
  obtain ⟨v, hv⟩ := sumFin_pigeonhole n
    (fun v => countFin n (fun u => U u && closedNbhd Γ v u)) hn
  refine ⟨v, ?_⟩
  have hchain : k * n < n * countFin n (fun u => U u && closedNbhd Γ v u) := by
    have hmul : k * n < k * (k * countFin n U) := Nat.mul_lt_mul_of_pos_left hU hk
    have hassoc : k * (k * countFin n U) = k * k * countFin n U := (Nat.mul_assoc k k _).symm
    omega
  have hcomm : n * k < n * countFin n (fun u => U u && closedNbhd Γ v u) := by
    rw [Nat.mul_comm n k]
    exact hchain
  have hlt := Nat.lt_of_mul_lt_mul_left hcomm
  omega

private def IsDominating {n : Nat} (Γ : SimpleGraph n) (D : Fin n → Bool) : Prop :=
  ∀ u : Fin n, D u = true ∨ ∃ v : Fin n, D v = true ∧ Γ.adj u v = true

private theorem greedy_dom_aux {n k : Nat} (hn : 0 < n) (hk : 0 < k)
    (Γ : SimpleGraph n) (hdeg : ∀ u : Fin n, k * k ≤ deg Γ u + 1) :
    ∀ (m : Nat) (D U : Fin n → Bool),
      countFin n U = m →
      (∀ u : Fin n, U u = false → D u = true ∨ ∃ v : Fin n, D v = true ∧ Γ.adj u v = true) →
      ∃ D' : Fin n → Bool,
        IsDominating Γ D' ∧
        k * countFin n D' ≤ k * countFin n D + countFin n U + n := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro D U hm hcov
      by_cases hsmall : k * countFin n U ≤ n
      · refine ⟨fun u => D u || U u, ?_, ?_⟩
        · intro u
          cases hu : U u
          · rcases hcov u hu with hd | ⟨v, hdv, hadj⟩
            · left; simp [hd]
            · right; exact ⟨v, by simp [hdv], hadj⟩
          · left; simp [hu]
        · have hor := countFin_or_le n D U
          have hmul := Nat.mul_le_mul_left k hor
          rw [Nat.mul_add] at hmul
          omega
      · have hU : n < k * countFin n U := by omega
        obtain ⟨v, hv⟩ := greedy_step hn hk Γ hdeg U hU
        let D1 : Fin n → Bool := fun x => D x || (x == v)
        let U1 : Fin n → Bool := fun x => U x && !(closedNbhd Γ v x)
        have hsplit := countFin_split n U (closedNbhd Γ v)
        have hlt : countFin n U1 < m := by
          dsimp only [U1]
          omega
        have hcov1 : ∀ u : Fin n, U1 u = false →
            D1 u = true ∨ ∃ w : Fin n, D1 w = true ∧ Γ.adj u w = true := by
          intro u hu1
          dsimp only [U1] at hu1
          cases hu : U u
          · rcases hcov u hu with hd | ⟨w, hdw, hadj⟩
            · left; dsimp only [D1]; simp [hd]
            · right; exact ⟨w, by dsimp only [D1]; simp [hdw], hadj⟩
          · rw [hu] at hu1
            simp only [Bool.true_and, Bool.not_eq_false'] at hu1
            unfold closedNbhd at hu1
            rw [Bool.or_eq_true] at hu1
            rcases hu1 with heq | hadj
            · left
              dsimp only [D1]
              rw [heq]
              simp
            · right
              refine ⟨v, ?_, ?_⟩
              · dsimp only [D1]; simp
              · rw [Γ.symm u v]; exact hadj
        obtain ⟨D', hdom', hbound'⟩ := ih (countFin n U1) hlt D1 U1 rfl hcov1
        refine ⟨D', hdom', ?_⟩
        have hd1 : countFin n D1 ≤ countFin n D + 1 := countFin_insert_le D v
        have hmul1 : k * countFin n D1 ≤ k * (countFin n D + 1) := Nat.mul_le_mul_left k hd1
        rw [Nat.mul_add, Nat.mul_one] at hmul1
        have hu1_bound : countFin n U1 + k ≤ countFin n U := by
          dsimp only [U1]
          omega
        omega

private theorem exists_small_dominating_set {n k : Nat} (hn : 0 < n) (hk : 0 < k)
    (Γ : SimpleGraph n) (hdeg : ∀ u : Fin n, k * k ≤ deg Γ u + 1) :
    ∃ D : Fin n → Bool, IsDominating Γ D ∧ k * countFin n D ≤ 2 * n := by
  obtain ⟨D', hdom, hbound⟩ := greedy_dom_aux hn hk Γ hdeg n (fun _ => false) (fun _ => true)
    (countFin_all_true n) (fun _ h => by cases h)
  refine ⟨D', hdom, ?_⟩
  rw [countFin_eq_zero_of_false n _ (fun _ => rfl), countFin_all_true n] at hbound
  omega

/-! ### Section 3: Connecting a Dominating Set in `≤ 3 |D|` Vertices -/

private theorem indReach_mem_right {n : Nat} {G : SimpleGraph n} {S : Fin n → Bool}
    {u v : Fin n} (h : IndReach G S u v) : S v = true := by
  induction h with
  | refl hu => exact hu
  | step _ hw _ _ => exact hw

private theorem indReach_trans {n : Nat} {G : SimpleGraph n} {S : Fin n → Bool}
    {u v w : Fin n} (h1 : IndReach G S u v) (h2 : IndReach G S v w) :
    IndReach G S u w := by
  induction h2 with
  | refl _ => exact h1
  | step _ hz hadj ih => exact IndReach.step ih hz hadj

private theorem indReach_symm {n : Nat} {G : SimpleGraph n} {S : Fin n → Bool}
    {u v : Fin n} (h : IndReach G S u v) : IndReach G S v u := by
  induction h with
  | refl hu => exact IndReach.refl hu
  | step hprev hw hadj ih =>
      have hstep : IndReach G S _ _ :=
        IndReach.step (IndReach.refl hw) (indReach_mem_right hprev) (by rw [G.symm]; exact hadj)
      exact indReach_trans hstep ih

private theorem indReach_mono_subset {n : Nat} {G : SimpleGraph n} {S S' : Fin n → Bool}
    (hsub : ∀ x, S x = true → S' x = true) {u v : Fin n} (h : IndReach G S u v) :
    IndReach G S' u v := by
  induction h with
  | refl hu => exact IndReach.refl (hsub _ hu)
  | step _ hw hadj ih => exact IndReach.step ih (hsub _ hw) hadj

private theorem indReach_mono_union {n : Nat} {Γ Ξ : SimpleGraph n} {S : Fin n → Bool}
    {u v : Fin n} (h : IndReach Γ S u v) : IndReach (graphUnion Γ Ξ) S u v := by
  induction h with
  | refl hu => exact IndReach.refl hu
  | step _ hw hadj ih =>
      exact IndReach.step ih hw (by simp [graphUnion, hadj])

private theorem isConnectedSubset_union {n : Nat} {Γ Ξ : SimpleGraph n} {S : Fin n → Bool}
    (h : IsConnectedSubset Γ S) : IsConnectedSubset (graphUnion Γ Ξ) S := by
  refine ⟨h.1, ?_⟩
  intro u v hu hv
  exact indReach_mono_union (h.2 u v hu hv)

private inductive HasWalkLen {n : Nat} (G : SimpleGraph n) : Nat → Fin n → Fin n → Prop where
  | zero (u : Fin n) : HasWalkLen G 0 u u
  | succ {m : Nat} {u v w : Fin n} : G.adj u v = true → HasWalkLen G m v w → HasWalkLen G (m + 1) u w

private theorem hasWalkLen_append_step {n : Nat} {G : SimpleGraph n}
    {m : Nat} {u v w : Fin n} (h : HasWalkLen G m u v) (hadj : G.adj v w = true) :
    HasWalkLen G (m + 1) u w := by
  induction h with
  | zero _ => exact HasWalkLen.succ hadj (HasWalkLen.zero w)
  | succ hadj1 _ ih => exact HasWalkLen.succ hadj1 (ih hadj)

private theorem hasWalkLen_of_indReach_all {n : Nat} {G : SimpleGraph n}
    {u v : Fin n} (h : IndReach G (fun _ => true) u v) :
    ∃ ℓ : Nat, HasWalkLen G ℓ u v := by
  induction h with
  | refl _ => exact ⟨0, HasWalkLen.zero _⟩
  | step _ _ hadj ih =>
      obtain ⟨ℓ, hℓ⟩ := ih
      exact ⟨ℓ + 1, hasWalkLen_append_step hℓ hadj⟩

private noncomputable def reachBool {n : Nat} (Γ : SimpleGraph n) (S : Fin n → Bool) (r u : Fin n) : Bool :=
  @decide (IndReach Γ S r u) (Classical.propDecidable _)

private theorem reachBool_eq_true {n : Nat} (Γ : SimpleGraph n) (S : Fin n → Bool) (r u : Fin n) :
    reachBool Γ S r u = true ↔ IndReach Γ S r u := by
  unfold reachBool
  exact @decide_eq_true_iff (IndReach Γ S r u) (Classical.propDecidable _)

private noncomputable def unreachedMask {n : Nat} (Γ : SimpleGraph n) (S : Fin n → Bool) (r : Fin n) : Fin n → Bool :=
  fun u => S u && !(reachBool Γ S r u)

private theorem exists_min_nat (P : Nat → Prop) :
    (∃ k, P k) → ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  rintro ⟨k, hk⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
      by_cases h : ∃ j, j < k ∧ P j
      · obtain ⟨j, hjk, hj⟩ := h
        exact ih j hjk hj
      · refine ⟨k, hk, ?_⟩
        intro j hjk hj
        exact h ⟨j, hjk, hj⟩

private theorem min_bridge_le_three {n : Nat} (Γ : SimpleGraph n) (S : Fin n → Bool) (r : Fin n)
    (hdom : IsDominating Γ S) (ℓ : Nat)
    (hex : ∃ a b : Fin n, IndReach Γ S r a ∧ S b = true ∧ ¬ IndReach Γ S r b ∧ HasWalkLen Γ ℓ a b)
    (hmin : ∀ k < ℓ, ¬ ∃ a b : Fin n, IndReach Γ S r a ∧ S b = true ∧ ¬ IndReach Γ S r b ∧ HasWalkLen Γ k a b) :
    ℓ ≤ 3 := by
  by_cases hle : ℓ ≤ 3
  · exact hle
  · exfalso
    obtain ⟨v0, b, hr0, hsb, hnb, hwalk⟩ := hex
    cases hwalk with
    | zero => omega
    | @succ m1 _ v1 _ h01 hwalk1 =>
        cases hwalk1 with
        | zero => omega
        | @succ m2 _ v2 _ h12 hwalk2 =>
            cases hwalk2 with
            | zero => omega
            | @succ m3 _ v3 _ h23 hwalk3 =>
                rcases hdom v2 with hsv2 | ⟨w, hsw, hadjv2w⟩
                · by_cases hrv2 : IndReach Γ S r v2
                  · exact hmin (m3 + 1) (by omega)
                      ⟨v2, b, hrv2, hsb, hnb, HasWalkLen.succ h23 hwalk3⟩
                  · exact hmin 2 (by omega)
                      ⟨v0, v2, hr0, hsv2, hrv2, HasWalkLen.succ h01 (HasWalkLen.succ h12 (HasWalkLen.zero v2))⟩
                · by_cases hrw : IndReach Γ S r w
                  · have hadjw2 : Γ.adj w v2 = true := by rw [Γ.symm]; exact hadjv2w
                    exact hmin (m3 + 2) (by omega)
                      ⟨w, b, hrw, hsb, hnb, HasWalkLen.succ hadjw2 (HasWalkLen.succ h23 hwalk3)⟩
                  · exact hmin 3 (by omega)
                      ⟨v0, w, hr0, hsw, hrw,
                        HasWalkLen.succ h01 (HasWalkLen.succ h12 (HasWalkLen.succ hadjv2w (HasWalkLen.zero w)))⟩

private theorem connect_step {n : Nat} (Γ : SimpleGraph n) (hconn : IsConnected Γ)
    (S : Fin n → Bool) (r : Fin n) (hSr : S r = true) (hdom : IsDominating Γ S)
    (hpos : 0 < countFin n (unreachedMask Γ S r)) :
    ∃ S' : Fin n → Bool,
      (∀ x, S x = true → S' x = true) ∧
      countFin n S' ≤ countFin n S + 2 ∧
      countFin n (unreachedMask Γ S' r) + 1 ≤ countFin n (unreachedMask Γ S r) := by
  obtain ⟨u0, hu0⟩ := exists_true_of_countFin_pos n (unreachedMask Γ S r) hpos
  unfold unreachedMask at hu0
  rw [Bool.and_eq_true, Bool.not_eq_true'] at hu0
  have hSu0 : S u0 = true := hu0.1
  have hnu0 : ¬ IndReach Γ S r u0 := by
    intro hr
    have := (reachBool_eq_true Γ S r u0).mpr hr
    rw [this] at hu0
    cases hu0.2
  obtain ⟨ℓ0, hwalk0⟩ := hasWalkLen_of_indReach_all (hconn r u0)
  let P : Nat → Prop := fun ℓ =>
    ∃ a b : Fin n, IndReach Γ S r a ∧ S b = true ∧ ¬ IndReach Γ S r b ∧ HasWalkLen Γ ℓ a b
  obtain ⟨ℓ, hPℓ, hmin⟩ := exists_min_nat P ⟨ℓ0, r, u0, IndReach.refl hSr, hSu0, hnu0, hwalk0⟩
  have hℓle : ℓ ≤ 3 := min_bridge_le_three Γ S r hdom ℓ hPℓ hmin
  obtain ⟨a, b, hra, hsb, hnb, hwalk⟩ := hPℓ
  cases hwalk with
  | zero => exact False.elim (hnb hra)
  | @succ m1 _ v1 _ h01 hwalk1 =>
      cases hwalk1 with
      | zero =>
          exact False.elim (hnb (IndReach.step hra hsb h01))
      | @succ m2 _ v2 _ h12 hwalk2 =>
          cases hwalk2 with
          | zero =>
              -- ℓ = 2: a - v1 - b
              let S' : Fin n → Bool := fun x => S x || (x == v1)
              have hsub : ∀ x, S x = true → S' x = true := by
                intro x hx; dsimp only [S']; simp [hx]
              have hcard : countFin n S' ≤ countFin n S + 2 := by
                have h1 := countFin_insert_le S v1
                dsimp only [S']
                omega
              have hrv1 : IndReach Γ S' r v1 :=
                IndReach.step (indReach_mono_subset hsub hra) (by dsimp only [S']; simp) h01
              have hrb' : IndReach Γ S' r b :=
                IndReach.step hrv1 (hsub b hsb) h12
              have hunr_sub : ∀ x, unreachedMask Γ S' r x = true → unreachedMask Γ S r x = true := by
                intro x hx
                unfold unreachedMask at hx ⊢
                rw [Bool.and_eq_true, Bool.not_eq_true'] at hx ⊢
                have hnx' : ¬ IndReach Γ S' r x := by
                  intro hr
                  have := (reachBool_eq_true Γ S' r x).mpr hr
                  rw [this] at hx
                  cases hx.2
                have hSx : S x = true := by
                  dsimp only [S'] at hx
                  rw [Bool.or_eq_true] at hx
                  rcases hx.1 with hsx | heq
                  · exact hsx
                  · have hxv1 : x = v1 := beq_iff_eq.mp heq
                    subst hxv1
                    exact False.elim (hnx' hrv1)
                have hnx : reachBool Γ S r x = false := by
                  cases hrx : reachBool Γ S r x
                  · rfl
                  · have hr := (reachBool_eq_true Γ S r x).mp hrx
                    exact False.elim (hnx' (indReach_mono_subset hsub hr))
                exact ⟨hSx, hnx⟩
              have hb_old : unreachedMask Γ S r b = true := by
                unfold unreachedMask
                rw [Bool.and_eq_true, Bool.not_eq_true']
                refine ⟨hsb, ?_⟩
                cases hrb : reachBool Γ S r b
                · rfl
                · exact False.elim (hnb ((reachBool_eq_true Γ S r b).mp hrb))
              have hb_new : unreachedMask Γ S' r b = false := by
                unfold unreachedMask
                have hrb_t := (reachBool_eq_true Γ S' r b).mpr hrb'
                simp [hrb_t]
              exact ⟨S', hsub, hcard,
                countFin_lt_of_sub_witness n (unreachedMask Γ S r) (unreachedMask Γ S' r) b
                  hunr_sub hb_old hb_new⟩
          | @succ m3 _ v3 _ h23 hwalk3 =>
              cases hwalk3 with
              | zero =>
                  -- ℓ = 3: a - v1 - v2 - b
                  let S1 : Fin n → Bool := fun x => S x || (x == v1)
                  let S' : Fin n → Bool := fun x => S1 x || (x == v2)
                  have hsub : ∀ x, S x = true → S' x = true := by
                    intro x hx; dsimp only [S', S1]; simp [hx]
                  have hcard : countFin n S' ≤ countFin n S + 2 := by
                    have h1 := countFin_insert_le S v1
                    have h2 := countFin_insert_le S1 v2
                    dsimp only [S', S1] at h2 ⊢
                    omega
                  have hrv1 : IndReach Γ S' r v1 :=
                    IndReach.step (indReach_mono_subset hsub hra) (by dsimp only [S', S1]; simp) h01
                  have hrv2 : IndReach Γ S' r v2 :=
                    IndReach.step hrv1 (by dsimp only [S', S1]; simp) h12
                  have hrb' : IndReach Γ S' r b :=
                    IndReach.step hrv2 (hsub b hsb) h23
                  have hunr_sub : ∀ x, unreachedMask Γ S' r x = true → unreachedMask Γ S r x = true := by
                    intro x hx
                    unfold unreachedMask at hx ⊢
                    rw [Bool.and_eq_true, Bool.not_eq_true'] at hx ⊢
                    have hnx' : ¬ IndReach Γ S' r x := by
                      intro hr
                      have := (reachBool_eq_true Γ S' r x).mpr hr
                      rw [this] at hx
                      cases hx.2
                    have hSx : S x = true := by
                      dsimp only [S', S1] at hx
                      rw [Bool.or_eq_true, Bool.or_eq_true] at hx
                      rcases hx.1 with (hsx | heq1) | heq2
                      · exact hsx
                      · have hxv1 : x = v1 := beq_iff_eq.mp heq1
                        subst hxv1
                        exact False.elim (hnx' hrv1)
                      · have hxv2 : x = v2 := beq_iff_eq.mp heq2
                        subst hxv2
                        exact False.elim (hnx' hrv2)
                    have hnx : reachBool Γ S r x = false := by
                      cases hrx : reachBool Γ S r x
                      · rfl
                      · have hr := (reachBool_eq_true Γ S r x).mp hrx
                        exact False.elim (hnx' (indReach_mono_subset hsub hr))
                    exact ⟨hSx, hnx⟩
                  have hb_old : unreachedMask Γ S r b = true := by
                    unfold unreachedMask
                    rw [Bool.and_eq_true, Bool.not_eq_true']
                    refine ⟨hsb, ?_⟩
                    cases hrb : reachBool Γ S r b
                    · rfl
                    · exact False.elim (hnb ((reachBool_eq_true Γ S r b).mp hrb))
                  have hb_new : unreachedMask Γ S' r b = false := by
                    unfold unreachedMask
                    have hrb_t := (reachBool_eq_true Γ S' r b).mpr hrb'
                    simp [hrb_t]
                  exact ⟨S', hsub, hcard,
                    countFin_lt_of_sub_witness n (unreachedMask Γ S r) (unreachedMask Γ S' r) b
                      hunr_sub hb_old hb_new⟩
              | succ _ _ => omega

private theorem connect_dom_aux {n : Nat} (Γ : SimpleGraph n) (hconn : IsConnected Γ) (r : Fin n) :
    ∀ (u : Nat) (S : Fin n → Bool),
      countFin n (unreachedMask Γ S r) = u →
      S r = true →
      IsDominating Γ S →
      ∃ S' : Fin n → Bool,
        IsConnectedSubset Γ S' ∧
        IsDominating Γ S' ∧
        countFin n S' ≤ countFin n S + 2 * u := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      intro S hu hSr hdom
      by_cases h0 : u = 0
      · refine ⟨S, ?_, hdom, by omega⟩
        refine ⟨⟨r, hSr⟩, ?_⟩
        intro x y hx hy
        have hrx : IndReach Γ S r x := by
          by_cases h : IndReach Γ S r x
          · exact h
          · exfalso
            have hmask : unreachedMask Γ S r x = true := by
              unfold unreachedMask
              rw [Bool.and_eq_true, Bool.not_eq_true']
              refine ⟨hx, ?_⟩
              cases hb : reachBool Γ S r x
              · rfl
              · exact False.elim (h ((reachBool_eq_true Γ S r x).mp hb))
            have hpos := countFin_pos_of_true n (unreachedMask Γ S r) x hmask
            omega
        have hry : IndReach Γ S r y := by
          by_cases h : IndReach Γ S r y
          · exact h
          · exfalso
            have hmask : unreachedMask Γ S r y = true := by
              unfold unreachedMask
              rw [Bool.and_eq_true, Bool.not_eq_true']
              refine ⟨hy, ?_⟩
              cases hb : reachBool Γ S r y
              · rfl
              · exact False.elim (h ((reachBool_eq_true Γ S r y).mp hb))
            have hpos := countFin_pos_of_true n (unreachedMask Γ S r) y hmask
            omega
        exact indReach_trans (indReach_symm hrx) hry
      · have hpos : 0 < countFin n (unreachedMask Γ S r) := by omega
        obtain ⟨S1, hsub1, hcard1, hunr1⟩ := connect_step Γ hconn S r hSr hdom hpos
        have hSr1 : S1 r = true := hsub1 r hSr
        have hdom1 : IsDominating Γ S1 := by
          intro x
          rcases hdom x with hx | ⟨v, hv, hadj⟩
          · exact Or.inl (hsub1 x hx)
          · exact Or.inr ⟨v, hsub1 v hv, hadj⟩
        have hlt : countFin n (unreachedMask Γ S1 r) < u := by omega
        obtain ⟨S', hconn', hdom', hbound'⟩ := ih _ hlt S1 rfl hSr1 hdom1
        refine ⟨S', hconn', hdom', ?_⟩
        omega

private theorem connect_dominating_set {n : Nat} (hn : 0 < n) (Γ : SimpleGraph n)
    (hconn : IsConnected Γ) (D : Fin n → Bool) (hdom : IsDominating Γ D) :
    ∃ S : Fin n → Bool,
      IsConnectedSubset Γ S ∧
      IsDominating Γ S ∧
      countFin n S ≤ 3 * countFin n D := by
  have hex : ∃ r : Fin n, D r = true := by
    let v0 : Fin n := ⟨0, hn⟩
    rcases hdom v0 with h0 | ⟨v, hv, _⟩
    · exact ⟨v0, h0⟩
    · exact ⟨v, hv⟩
  obtain ⟨r, hDr⟩ := hex
  obtain ⟨S, hconnS, hdomS, hbound⟩ := connect_dom_aux Γ hconn r
    (countFin n (unreachedMask Γ D r)) D rfl hDr hdom
  have hunr_le : countFin n (unreachedMask Γ D r) ≤ countFin n D := by
    apply countFin_mono
    intro i hi
    unfold unreachedMask at hi
    rw [Bool.and_eq_true] at hi
    exact hi.1
  refine ⟨S, hconnS, hdomS, ?_⟩
  omega

/-! ### Section 4: Boundary Counting and Main Theorems -/

private theorem card_boundary_of_dominating {n : Nat} (Γ : SimpleGraph n) (S : Fin n → Bool)
    (hdom : IsDominating Γ S) :
    countFin n S + countFin n (boundary Γ S) = n := by
  have heq : countFin n (boundary Γ S) = countFin n (fun v => !S v) := by
    apply countFin_congr
    intro v
    unfold boundary
    cases hsv : S v
    · simp only [Bool.not_false, Bool.true_and]
      rw [anyFin_eq_true_iff]
      rcases hdom v with hv | ⟨w, hsw, hadj⟩
      · rw [hsv] at hv; cases hv
      · exact ⟨w, by simp [hsw, hadj]⟩
    · simp
  rw [heq]
  exact countFin_compl n S

private theorem card_boundary_le_mul_max_deg {n b : Nat} (H : SimpleGraph n)
    (hdeg : ∀ v : Fin n, deg H v ≤ b) (S : Fin n → Bool) :
    countFin n (boundary H S) ≤ b * countFin n S := by
  have h1 :
      countFin n (boundary H S) ≤
        sumFin n (fun v => countFin n (fun w => S w && H.adj v w)) := by
    rw [countFin_eq_sumFin]
    apply sumFin_mono
    intro v
    cases hbv : boundary H S v
    · simp
    · simp only [↓reduceIte]
      unfold boundary at hbv
      rw [Bool.and_eq_true, anyFin_eq_true_iff] at hbv
      obtain ⟨w, hw⟩ := hbv.2
      exact countFin_pos_of_true n (fun w => S w && H.adj v w) w hw
  have h2 :
      sumFin n (fun v => countFin n (fun w => S w && H.adj v w)) =
        sumFin n (fun w => if S w then deg H w else 0) := by
    have hstep :
        sumFin n (fun v => countFin n (fun w => S w && H.adj v w)) =
          sumFin n (fun v => sumFin n (fun w => if S w && H.adj v w then 1 else 0)) := by
      apply sumFin_congr
      intro v
      exact countFin_eq_sumFin n (fun w => S w && H.adj v w)
    rw [hstep, sumFin_swap]
    apply sumFin_congr
    intro w
    cases hsw : S w
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact sumFin_zero n
    · simp only [Bool.true_and, ↓reduceIte]
      rw [← countFin_eq_sumFin n (fun v => H.adj v w)]
      unfold deg
      apply countFin_congr
      intro v
      exact H.symm v w
  have h3 :
      sumFin n (fun w => if S w then deg H w else 0) ≤ b * countFin n S := by
    rw [← sumFin_ite_const n S b]
    apply sumFin_mono
    intro w
    cases S w
    · simp
    · simp only [↓reduceIte]
      exact hdeg w
  omega

private theorem card_boundary_le_inter_add_diff {n : Nat} (Γ Ξ : SimpleGraph n) (S : Fin n → Bool) :
    countFin n (boundary Γ S) ≤
      countFin n (boundary (graphInter Γ Ξ) S) + countFin n (boundaryDiff Γ Ξ S) := by
  have hsplit := countFin_split n (boundary Γ S) (boundary (graphInter Γ Ξ) S)
  have hle :
      countFin n (fun v => boundary Γ S v && boundary (graphInter Γ Ξ) S v) ≤
        countFin n (boundary (graphInter Γ Ξ) S) := by
    apply countFin_mono
    intro v hv
    rw [Bool.and_eq_true] at hv
    exact hv.2
  have hdiff :
      countFin n (fun v => boundary Γ S v && !boundary (graphInter Γ Ξ) S v) =
        countFin n (boundaryDiff Γ Ξ S) := by
    apply countFin_congr
    intro v
    rfl
  omega

theorem part1_parametric :
    ∀ (n b c : Nat), 0 < n → 1 ≤ c →
      ∀ (Γ Ξ : SimpleGraph n),
        IsConnected Γ →
        (∀ v : Fin n, (6 * c * (b + 1)) * (6 * c * (b + 1)) ≤ deg Γ v + 1) →
        (∀ v : Fin n, deg (graphInter Γ Ξ) v ≤ b) →
        ∃ S : Fin n → Bool,
          IsConnectedSubset (graphUnion Γ Ξ) S ∧
          (c - 1) * n ≤ c * countFin n (boundaryDiff Γ Ξ S) := by
  intro n b c hn hc Γ Ξ hconn hdegΓ hdegInter
  let k : Nat := 6 * c * (b + 1)
  have hk : 0 < k := by
    dsimp only [k]
    have h1 : 0 < 6 * c := by omega
    exact Nat.mul_pos h1 (Nat.succ_pos b)
  obtain ⟨D, hdomD, hD⟩ := exists_small_dominating_set hn hk Γ hdegΓ
  obtain ⟨S, hconnS, hdomS, hS⟩ := connect_dominating_set hn Γ hconn D hdomD
  refine ⟨S, isConnectedSubset_union hconnS, ?_⟩
  have hkS : k * countFin n S ≤ 6 * n := by
    have h1 := Nat.mul_le_mul_left k hS
    have h2 : k * (3 * countFin n D) = 3 * (k * countFin n D) := by
      rw [← Nat.mul_assoc, Nat.mul_comm k 3, Nat.mul_assoc]
    omega
  have hcS : c * (b + 1) * countFin n S ≤ n := by
    have h6 : 6 * (c * (b + 1) * countFin n S) ≤ 6 * n := by
      have heq : 6 * (c * (b + 1) * countFin n S) = k * countFin n S := by
        dsimp only [k]
        rw [Nat.mul_assoc 6 c (b + 1), Nat.mul_assoc 6 (c * (b + 1)) (countFin n S)]
      rw [heq]
      exact hkS
    omega
  have hbd_dom := card_boundary_of_dominating Γ S hdomS
  have hbd_inter := card_boundary_le_mul_max_deg (graphInter Γ Ξ) hdegInter S
  have hbd_split := card_boundary_le_inter_add_diff Γ Ξ S
  have hn_le : n ≤ (b + 1) * countFin n S + countFin n (boundaryDiff Γ Ξ S) := by
    have hmul : (b + 1) * countFin n S = b * countFin n S + countFin n S := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hcn_le : c * n ≤ c * ((b + 1) * countFin n S + countFin n (boundaryDiff Γ Ξ S)) :=
    Nat.mul_le_mul_left c hn_le
  rw [Nat.mul_add, ← Nat.mul_assoc] at hcn_le
  have hsub_mul : (c - 1) * n + n = c * n := by
    have hc1 : c - 1 + 1 = c := by omega
    calc
      (c - 1) * n + n = (c - 1) * n + 1 * n := by rw [Nat.one_mul]
      _ = (c - 1 + 1) * n := (Nat.add_mul (c - 1) 1 n).symm
      _ = c * n := by rw [hc1]
  omega

theorem part2_half :
    ∀ (n b : Nat), 0 < n →
      ∀ (Γ Ξ : SimpleGraph n),
        IsConnected Γ →
        (∀ v : Fin n, 144 * (b + 1) * (b + 1) ≤ deg Γ v + 1) →
        (∀ v : Fin n, deg (graphInter Γ Ξ) v ≤ b) →
        ∃ S : Fin n → Bool,
          IsConnectedSubset (graphUnion Γ Ξ) S ∧
          n ≤ 2 * countFin n (boundaryDiff Γ Ξ S) := by
  intro n b hn Γ Ξ hconn hdegΓ hdegInter
  have hdeg' : ∀ v : Fin n, (6 * 2 * (b + 1)) * (6 * 2 * (b + 1)) ≤ deg Γ v + 1 := by
    intro v
    have heq : (6 * 2 * (b + 1)) * (6 * 2 * (b + 1)) = 144 * (b + 1) * (b + 1) := by
      calc
        (6 * 2 * (b + 1)) * (6 * 2 * (b + 1))
            = (12 * (b + 1)) * (12 * (b + 1)) := rfl
        _ = 12 * ((b + 1) * (12 * (b + 1))) := Nat.mul_assoc 12 (b + 1) (12 * (b + 1))
        _ = 12 * (12 * ((b + 1) * (b + 1))) := by
              congr 1
              rw [← Nat.mul_assoc, Nat.mul_comm (b + 1) 12, Nat.mul_assoc]
        _ = (12 * 12) * ((b + 1) * (b + 1)) := (Nat.mul_assoc 12 12 ((b + 1) * (b + 1))).symm
        _ = 144 * (b + 1) * (b + 1) := (Nat.mul_assoc 144 (b + 1) (b + 1)).symm
    rw [heq]
    exact hdegΓ v
  obtain ⟨S, hconnS, hbound⟩ := part1_parametric n b 2 hn (by omega) Γ Ξ hconn hdeg' hdegInter
  refine ⟨S, hconnS, ?_⟩
  simpa using hbound

private def completeGraph (n : Nat) : SimpleGraph n where
  adj u v := !(u == v)
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]
  loopless v := by simp

private def emptyGraph (n : Nat) : SimpleGraph n where
  adj _ _ := false
  symm _ _ := rfl
  loopless _ := rfl

theorem part3_nonvacuous :
    ∀ (n b : Nat), 144 * (b + 1) * (b + 1) ≤ n →
      ∃ Γ Ξ : SimpleGraph n,
        IsConnected Γ ∧
        (∀ v : Fin n, 144 * (b + 1) * (b + 1) ≤ deg Γ v + 1) ∧
        (∀ v : Fin n, deg (graphInter Γ Ξ) v ≤ b) := by
  intro n b hn
  refine ⟨completeGraph n, emptyGraph n, ?_, ?_, ?_⟩
  · intro u v
    by_cases h : u = v
    · subst h; exact IndReach.refl rfl
    · refine IndReach.step (IndReach.refl rfl) rfl ?_
      simp [completeGraph, h]
  · intro v
    have hdeg : deg (completeGraph n) v + 1 = n := by
      unfold deg completeGraph
      have hc := countFin_compl n (fun u => u == v)
      rw [countFin_eq_indicator n v] at hc
      have hcongr :
          countFin n (fun u => !(v == u)) = countFin n (fun u => !(u == v)) := by
        apply countFin_congr
        intro u
        by_cases h : u = v
        · subst h; simp
        · rw [beq_eq_false_iff_ne.mpr (Ne.symm h), beq_eq_false_iff_ne.mpr h]
      rw [hcongr]
      omega
    omega
  · intro v
    unfold deg graphInter emptyGraph
    have hz : countFin n (fun u => (completeGraph n).adj v u && false) = 0 := by
      apply countFin_eq_zero_of_false
      intro u
      simp
    rw [hz]
    exact Nat.zero_le b

theorem part4_necessity :
    ∀ (n : Nat) (Γ Ξ : SimpleGraph n),
      (∀ u v : Fin n, Γ.adj u v = true → Ξ.adj u v = true) →
      ∀ S : Fin n → Bool, countFin n (boundaryDiff Γ Ξ S) = 0 := by
  intro n Γ Ξ hsub S
  apply countFin_eq_zero_of_false
  intro v
  unfold boundaryDiff
  cases hbg : boundary Γ S v
  · rfl
  · simp only [Bool.true_and, Bool.not_eq_false']
    unfold boundary at hbg ⊢
    rw [Bool.and_eq_true] at hbg ⊢
    refine ⟨hbg.1, ?_⟩
    rw [anyFin_eq_true_iff] at hbg ⊢
    obtain ⟨w, hw⟩ := hbg.2
    rw [Bool.and_eq_true] at hw
    refine ⟨w, ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨hw.1, ?_⟩
    unfold graphInter
    rw [Bool.and_eq_true]
    exact ⟨hw.2, hsub v w hw.2⟩

end OMA.P_mo_365843

theorem OMA.solution : type_of% @OMA.S_mo_365843.main :=
  ⟨OMA.P_mo_365843.part1_parametric,
   OMA.P_mo_365843.part2_half,
   OMA.P_mo_365843.part3_nonvacuous,
   OMA.P_mo_365843.part4_necessity⟩
