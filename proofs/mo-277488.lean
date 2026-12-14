import OMAStatements.S_mo_277488

open OMA.S_mo_277488

namespace OMA.P_mo_277488

open SimpleGraph

def H {n : ℕ} (w : Fin (n+1) → Fin (n+1) → ℤ) (p : Permutation n) : ℤ :=
  ∑ x : Fin (n+1) × Fin (n+1), if x.1 < x.2 ∧ p⁻¹ x.2 < p⁻¹ x.1 then w x.1 x.2 else 0

lemma swap_lt {N : ℕ} (c d a b : Fin N) (hcd : d.val = c.val + 1) (hab : a ≠ b)
    (h1 : ¬ (a = c ∧ b = d)) (h2 : ¬ (a = d ∧ b = c)) :
    (Equiv.swap c d b < Equiv.swap c d a ↔ b < a) := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  simp only [Fin.ext_iff, Fin.lt_def, ne_eq] at *
  split_ifs <;> (try simp only [Fin.ext_iff, Fin.lt_def] at *) <;> omega

lemma H_mul_swap {n : ℕ} (w : Fin (n+1) → Fin (n+1) → ℤ) (p : Permutation n) (i : Fin n) :
    H w (p * adjacentSwap i) = H w p
      + (if p i.castSucc < p i.succ then w (p i.castSucc) (p i.succ) else 0)
      - (if p i.succ < p i.castSucc then w (p i.succ) (p i.castSucc) else 0) := by
  have hcd : i.castSucc < i.succ := (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  have hne : p i.castSucc ≠ p i.succ := fun h => hcd.ne (p.injective h)
  have hinv : ∀ v, (p * adjacentSwap i)⁻¹ v = Equiv.swap i.castSucc i.succ (p⁻¹ v) := by
    intro v
    simp [adjacentSwap, mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply]
  have key : H w (p * adjacentSwap i) - H w p =
      ∑ x : Fin (n+1) × Fin (n+1),
        ((if x.1 < x.2 ∧ (p * adjacentSwap i)⁻¹ x.2 < (p * adjacentSwap i)⁻¹ x.1
            then w x.1 x.2 else 0) -
         (if x.1 < x.2 ∧ p⁻¹ x.2 < p⁻¹ x.1 then w x.1 x.2 else 0)) := by
    simp only [H, Finset.sum_sub_distrib]
  have hpi : ∀ x, p⁻¹ (p x) = x := fun x => by simp
  rw [Finset.sum_eq_add (p i.castSucc, p i.succ) (p i.succ, p i.castSucc)] at key
  · simp only [hinv, hpi, Equiv.swap_apply_left,
      Equiv.swap_apply_right, hcd, not_lt.mpr hcd.le, and_true, and_false,
      if_false] at key
    linarith
  · intro h
    simp only [Prod.mk.injEq] at h
    exact hne h.1
  · rintro ⟨a, b⟩ - ⟨h1, h2⟩
    rw [sub_eq_zero]
    by_cases hab : a < b
    · have hab' : p⁻¹ a ≠ p⁻¹ b := fun h => hab.ne (p⁻¹.injective h)
      have k := swap_lt i.castSucc i.succ (p⁻¹ a) (p⁻¹ b) (by simp) hab'
        (by
          rintro ⟨e1, e2⟩
          apply h1
          rw [Equiv.Perm.inv_eq_iff_eq] at e1 e2
          rw [e1, e2])
        (by
          rintro ⟨e1, e2⟩
          apply h2
          rw [Equiv.Perm.inv_eq_iff_eq] at e1 e2
          rw [e1, e2])
      simp only [hinv, k]
    · simp [hab]
  · simp
  · simp

lemma H_lip {n : ℕ} (w : Fin (n+1) → Fin (n+1) → ℤ) (hw : ∀ a b, |w a b| ≤ 1)
    (p : Permutation n) (i : Fin n) :
    |H w (p * adjacentSwap i) - H w p| ≤ 1 := by
  rw [H_mul_swap]
  have h1 := abs_le.mp (hw (p i.castSucc) (p i.succ))
  have h2 := abs_le.mp (hw (p i.succ) (p i.castSucc))
  rw [abs_le]
  split_ifs with ha hb hb
  · exact absurd hb (lt_asymm ha)
  · constructor <;> linarith [h1.1, h1.2]
  · constructor <;> linarith [h2.1, h2.2]
  · constructor <;> linarith

lemma H_adj {n : ℕ} (w : Fin (n+1) → Fin (n+1) → ℤ) (hw : ∀ a b, |w a b| ≤ 1)
    {p q : Permutation n} (h : (graph n).Adj p q) : H w p - H w q ≤ 1 := by
  obtain ⟨-, i, hi | hi⟩ := h
  · subst hi
    have := abs_le.mp (H_lip w hw p i)
    linarith [this.1]
  · subst hi
    have := abs_le.mp (H_lip w hw q i)
    linarith [this.2]

lemma H_walk {n : ℕ} (w : Fin (n+1) → Fin (n+1) → ℤ) (hw : ∀ a b, |w a b| ≤ 1)
    {u v : Permutation n} (c : (graph n).Walk u v) : H w u - H w v ≤ c.length := by
  induction c with
  | nil => simp
  | cons h c ih =>
    rw [Walk.length_cons]
    have := H_adj w hw h
    push_cast
    linarith

lemma H_dist {n : ℕ} (w : Fin (n+1) → Fin (n+1) → ℤ) (hw : ∀ a b, |w a b| ≤ 1)
    {u v : Permutation n} (h : (graph n).Reachable u v) :
    H w u - H w v ≤ (graph n).dist u v := by
  obtain ⟨c, hc⟩ := h.exists_walk_length_eq_dist
  rw [← hc]
  exact H_walk w hw c

lemma H_nonneg {n : ℕ} (p : Permutation n) : 0 ≤ H (fun _ _ => 1) p :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num

lemma exists_descent {n : ℕ} (p : Permutation n) (hp : p ≠ 1) :
    ∃ i : Fin n, p i.succ < p i.castSucc := by
  by_contra hcon
  push_neg at hcon
  apply hp
  have hmono : StrictMono p := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    exact lt_of_le_of_ne (hcon i) (fun h => ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)).ne (p.injective h))
  exact Equiv.ext fun x => by simpa using congrFun hmono.eq_id x

lemma adj_mul {n : ℕ} (v : Permutation n) (i : Fin n) :
    (graph n).Adj v (v * adjacentSwap i) := by
  refine ⟨fun h => ?_, i, Or.inl rfl⟩
  have h2 : v i.castSucc = (v * adjacentSwap i) i.castSucc := by rw [← h]
  simp only [adjacentSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    EmbeddingLike.apply_eq_iff_eq] at h2
  exact ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)).ne h2

lemma bubble {n : ℕ} (k : ℕ) : ∀ (u v : Permutation n), H (fun _ _ => 1) (u⁻¹ * v) ≤ k →
    (graph n).Reachable u v ∧ (graph n).dist u v ≤ k := by
  induction k with
  | zero =>
    intro u v hk
    by_cases huv : u⁻¹ * v = 1
    · rw [inv_mul_eq_one] at huv
      subst huv
      simp
    · exfalso
      obtain ⟨i, hi⟩ := exists_descent _ huv
      have := H_mul_swap (fun _ _ => 1) (u⁻¹ * v) i
      have h0 := H_nonneg (u⁻¹ * v * adjacentSwap i)
      rw [if_neg (not_lt.mpr hi.le), if_pos hi] at this
      push_cast at hk
      linarith
  | succ k ih =>
    intro u v hk
    by_cases huv : u⁻¹ * v = 1
    · rw [inv_mul_eq_one] at huv
      subst huv
      simp
    · obtain ⟨i, hi⟩ := exists_descent _ huv
      have := H_mul_swap (fun _ _ => 1) (u⁻¹ * v) i
      rw [if_neg (not_lt.mpr hi.le), if_pos hi] at this
      obtain ⟨hr, hd⟩ := ih u (v * adjacentSwap i) (by
        rw [← mul_assoc, this]
        push_cast at hk
        linarith)
      have hadj : (graph n).Adj (v * adjacentSwap i) v := (adj_mul v i).symm
      refine ⟨hr.trans hadj.reachable, ?_⟩
      obtain ⟨c, hc⟩ := hr.exists_walk_length_eq_dist
      have := dist_le (c.concat hadj)
      rw [Walk.length_concat] at this
      omega

lemma dist_le_H {n : ℕ} (u v : Permutation n) :
    (graph n).Reachable u v ∧ ((graph n).dist u v : ℤ) ≤ H (fun _ _ => 1) (u⁻¹ * v) := by
  obtain ⟨h1, h2⟩ := bubble (H (fun _ _ => 1) (u⁻¹ * v)).toNat u v (Int.self_le_toNat _)
  refine ⟨h1, ?_⟩
  calc ((graph n).dist u v : ℤ) ≤ ((H (fun _ _ => 1) (u⁻¹ * v)).toNat : ℤ) := by
        exact_mod_cast h2
    _ = H (fun _ _ => 1) (u⁻¹ * v) := Int.toNat_of_nonneg (H_nonneg _)

lemma geo {n : ℕ} {u v : Permutation n} (c : (graph n).Walk u v)
    (hc : c.length = (graph n).dist u v) :
    IsGeodesic (fun i : Fin (c.length + 1) => c.getVert i) := by
  refine ⟨fun i => ?_, ?_⟩
  · have := c.adj_getVert_succ i.isLt
    simpa using this
  · simp only [Fin.val_zero, Fin.val_last, Walk.getVert_zero, Walk.getVert_length]
    exact hc.symm

def rv (n : ℕ) (A B : Bool) (v : Fin (n+1)) : Fin (n+1) :=
  ⟨if A = true ∧ v.val < (n+1)/2 then (n+1)/2 - 1 - v.val
   else if B = true ∧ (n+1)/2 ≤ v.val ∧ v.val < 2*((n+1)/2) then 3*((n+1)/2) - 1 - v.val
   else v.val, by have := v.isLt; split_ifs <;> omega⟩

lemma rv_inv (n : ℕ) (A B : Bool) : Function.Involutive (rv n A B) := by
  intro v
  have := v.isLt
  apply Fin.ext
  cases A <;> cases B <;>
    simp only [rv, Fin.val_mk, Bool.false_eq_true, false_and, true_and, ↓reduceIte] <;>
    split_ifs <;> omega

def X (n : ℕ) (A B : Bool) : Permutation n := Function.Involutive.toPerm _ (rv_inv n A B)

lemma X_apply (n : ℕ) (A B : Bool) (v : Fin (n+1)) : X n A B v = rv n A B v := rfl

lemma X_inv (n : ℕ) (A B : Bool) (v : Fin (n+1)) : (X n A B)⁻¹ v = rv n A B v := rfl

def wB (n : ℕ) (a b : Fin (n+1)) : ℤ :=
  if (n+1)/2 ≤ a.val ∧ b.val < 2*((n+1)/2) then 1 else -1

lemma wB_le (n : ℕ) (a b : Fin (n+1)) : |wB n a b| ≤ 1 := by
  unfold wB
  split_ifs <;> norm_num

lemma one_le (n : ℕ) (a b : Fin (n+1)) : |(fun _ _ => (1:ℤ)) a b| ≤ 1 := by
  norm_num

lemma xinvz (n : ℕ) : (X n true false)⁻¹ * X n true true = X n false true := by
  refine Equiv.ext fun v => Fin.ext ?_
  have := v.isLt
  simp only [Equiv.Perm.mul_apply, X_inv, X_apply, rv, Fin.val_mk, Bool.false_eq_true,
    false_and, true_and, ↓reduceIte]
  split_ifs <;> omega

lemma yinvz (n : ℕ) : (X n false true)⁻¹ * X n true true = X n true false := by
  refine Equiv.ext fun v => Fin.ext ?_
  have := v.isLt
  simp only [Equiv.Perm.mul_apply, X_inv, X_apply, rv, Fin.val_mk, Bool.false_eq_true,
    false_and, true_and, ↓reduceIte]
  split_ifs <;> omega

lemma H_one {n : ℕ} (w : Fin (n+1) → Fin (n+1) → ℤ) : H w (1 : Permutation n) = 0 :=
  Finset.sum_eq_zero fun x _ => if_neg (by
    simp only [inv_one, Equiv.Perm.one_apply]
    exact fun h => lt_asymm h.1 h.2)

lemma Hz (n : ℕ) : H (fun _ _ => 1) (X n true true) =
    H (fun _ _ => 1) (X n true false) + H (fun _ _ => 1) (X n false true) := by
  simp only [H, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨a, b⟩ -
  have := a.isLt
  have := b.isLt
  simp only [X_inv, rv, Fin.lt_def, Fin.val_mk, Bool.false_eq_true,
    false_and, true_and, ↓reduceIte]
  split_ifs <;> omega

lemma idP (n : ℕ) : H (wB n) (X n false true) - H (wB n) (X n true false)
    - H (fun _ _ => 1) (X n true false) = H (fun _ _ => 1) (X n false true) := by
  simp only [H, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨a, b⟩ -
  have := a.isLt
  have := b.isLt
  simp only [X_inv, rv, wB, Fin.lt_def, Fin.val_mk, Bool.false_eq_true,
    false_and, true_and, ↓reduceIte]
  split_ifs <;> omega

lemma idQ (n : ℕ) : H (wB n) (X n false true) - H (wB n) (X n true false)
    - H (fun _ _ => 1) (X n false true) = H (fun _ _ => 1) (X n true false) := by
  simp only [H, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨a, b⟩ -
  have := a.isLt
  have := b.isLt
  simp only [X_inv, rv, wB, Fin.lt_def, Fin.val_mk, Bool.false_eq_true,
    false_and, true_and, ↓reduceIte]
  split_ifs <;> omega

lemma count_lb {n : ℕ} (p : Permutation n) (lo : ℕ) (hlo : lo + (n+1)/2 ≤ n+1)
    (hS : ∀ a b : Fin (n+1), lo ≤ a.val → a < b → b.val < lo + (n+1)/2 → p⁻¹ b < p⁻¹ a) :
    ((((n+1)/2).choose 2 : ℕ) : ℤ) ≤ H (fun _ _ => 1) p := by
  unfold H
  rw [Finset.sum_boole]
  have := Fintype.card_product_filter_lt (α := Fin ((n+1)/2))
  simp only [Fintype.card_fin] at this
  rw [← this]
  have key := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter (fun x : Fin ((n+1)/2) × Fin ((n+1)/2) => x.1 < x.2))
    (t := Finset.univ.filter (fun x : Fin (n+1) × Fin (n+1) =>
      x.1 < x.2 ∧ p⁻¹ x.2 < p⁻¹ x.1))
    (fun x => ((⟨lo + x.1.val, by have := x.1.isLt; omega⟩ : Fin (n+1)),
      (⟨lo + x.2.val, by have := x.2.isLt; omega⟩ : Fin (n+1))))
    (by
      intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
      have h2 := x.2.isLt
      have hlt : (⟨lo + x.1.val, by have := x.1.isLt; omega⟩ : Fin (n+1)) <
          ⟨lo + x.2.val, by omega⟩ := by
        rw [Fin.lt_def]
        simp only [Fin.val_mk]
        have := Fin.lt_def.mp hx
        omega
      exact ⟨hlt, hS _ _ (by simp) hlt (by simp only [Fin.val_mk]; omega)⟩)
    (by
      intro x _ y _ hxy
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hxy
      ext <;> omega)
  exact_mod_cast key

end OMA.P_mo_277488

open OMA.P_mo_277488
open SimpleGraph

theorem OMA.solution : type_of% @OMA.S_mo_277488.main := by
  intro n _
  have hR : ∀ u v : Permutation n, (graph n).Reachable u v := fun u v => (dist_le_H u v).1
  obtain ⟨wP, hwP⟩ := (hR 1 (X n true false)).exists_walk_length_eq_dist
  obtain ⟨wQ, hwQ⟩ := (hR (X n true false) (X n true true)).exists_walk_length_eq_dist
  obtain ⟨w1, hw1⟩ := (hR 1 (X n false true)).exists_walk_length_eq_dist
  obtain ⟨w2, hw2⟩ := (hR (X n false true) (X n true true)).exists_walk_length_eq_dist
  have hd1 := (dist_le_H 1 (X n false true)).2
  have hd2 := (dist_le_H (X n false true) (X n true true)).2
  have hdP := (dist_le_H 1 (X n true false)).2
  have hdQ := (dist_le_H (X n true false) (X n true true)).2
  rw [inv_one, one_mul] at hd1 hdP
  rw [yinvz] at hd2
  rw [xinvz] at hdQ
  have hlow := H_dist (fun _ _ => 1) (one_le n) (hR (X n true true) 1)
  rw [H_one, Hz, SimpleGraph.dist_comm] at hlow
  have hRlen : (w1.append w2).length = (graph n).dist 1 (X n true true) := by
    apply le_antisymm
    · have : ((w1.append w2).length : ℤ) ≤ (graph n).dist 1 (X n true true) := by
        rw [Walk.length_append]
        push_cast
        rw [hw1, hw2]
        linarith
      exact_mod_cast this
    · exact dist_le _
  have hRk : (w1.append w2).getVert w1.length = X n false true := by
    simp [Walk.getVert_append]
  have cy := count_lb (X n false true) ((n+1)/2) (by omega) (by
    intro a b ha hab hb
    have := a.isLt
    have := b.isLt
    rw [Fin.lt_def] at hab ⊢
    simp only [X_inv, rv, Fin.val_mk, Bool.false_eq_true, false_and, true_and, ↓reduceIte]
    split_ifs <;> omega)
  have cx := count_lb (X n true false) 0 (by omega) (by
    intro a b ha hab hb
    have := a.isLt
    have := b.isLt
    rw [Fin.lt_def] at hab ⊢
    simp only [X_inv, rv, Fin.val_mk, Bool.false_eq_true, false_and, true_and, ↓reduceIte]
    split_ifs <;> omega)
  have iP := idP n
  have iQ := idQ n
  refine ⟨wP.length, wQ.length, (w1.append w2).length,
    fun i => wP.getVert i, fun j => wQ.getVert j, fun k => (w1.append w2).getVert k,
    geo wP hwP, geo wQ hwQ, geo _ hRlen, by simp, by simp, by
      show wQ.getVert wQ.length = (w1.append w2).getVert (w1.append w2).length
      rw [Walk.getVert_length, Walk.getVert_length],
    ⟨w1.length, by rw [Walk.length_append]; omega⟩, ?_, ?_⟩
  · intro i
    show ((n + 1) / 2).choose 2 ≤ (graph n).dist ((w1.append w2).getVert w1.length) (wP.getVert i)
    rw [hRk]
    have e1 := H_dist (wB n) (wB_le n) (hR (X n false true) (wP.getVert i))
    have e2 := H_dist (wB n) (wB_le n) (hR (wP.getVert i) (X n true false))
    have e3 : ((graph n).dist (wP.getVert i) (X n true false) : ℤ) ≤ wP.length := by
      have := dist_le (wP.drop i)
      rw [Walk.drop_length] at this
      exact_mod_cast this.trans (Nat.sub_le _ _)
    have : ((((n+1)/2).choose 2 : ℕ) : ℤ) ≤
        (graph n).dist (X n false true) (wP.getVert i) := by
      have hh : (wP.length : ℤ) = (graph n).dist 1 (X n true false) := by exact_mod_cast hwP
      linarith
    exact_mod_cast this
  · intro j
    show ((n + 1) / 2).choose 2 ≤ (graph n).dist ((w1.append w2).getVert w1.length) (wQ.getVert j)
    rw [hRk]
    have e1 := H_dist (wB n) (wB_le n) (hR (X n false true) (wQ.getVert j))
    have e2 := H_dist (wB n) (wB_le n) (hR (wQ.getVert j) (X n true false))
    have e3 : ((graph n).dist (wQ.getVert j) (X n true false) : ℤ) ≤ wQ.length := by
      have := dist_le (wQ.take j)
      rw [Walk.take_length, SimpleGraph.dist_comm] at this
      exact_mod_cast this.trans (min_le_right _ _)
    have : ((((n+1)/2).choose 2 : ℕ) : ℤ) ≤
        (graph n).dist (X n false true) (wQ.getVert j) := by
      have hh : (wQ.length : ℤ) = (graph n).dist (X n true false) (X n true true) := by
        exact_mod_cast hwQ
      linarith
    exact_mod_cast this
