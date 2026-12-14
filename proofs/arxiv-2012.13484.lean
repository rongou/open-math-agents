import OMAStatements.S_arxiv_2012_13484
import Mathlib

open OMA.S_arxiv_2012_13484
open Finset
noncomputable section

private abbrev q1 (m : ℕ) := Fin 4 × Fin m

-- Block inspection order. The second block depends only on whether the
-- other key was visible in the complete first block.
private def q2 (p : Fin 2) (switch : Bool) (b : Fin 4) : ℕ :=
  if p = 0 then
    if switch then ![0,1,2,3] b else ![0,2,1,3] b
  else
    if switch then ![1,0,2,3] b else ![2,0,3,1] b

private def q3 (p : Fin 2) : Fin 2 := if p = 0 then 1 else 0
private def q4 (p : Fin 2) : Fin 4 := if p = 0 then 0 else 1

private def q5 {m : ℕ} (p : Fin 2) (f : Fin 2 ↪ q1 m) (b : q1 m) : ℕ :=
  q2 p (decide ((f (q3 p)).1 = q4 p)) b.1 * m + b.2.val

private theorem q6 (p : Fin 2) (s : Bool) (b : Fin 4) : q2 p s b < 4 := by
  revert p s b
  decide

private theorem q7 (p : Fin 2) (s : Bool) : Function.Injective (q2 p s) := by
  intro b c
  revert p s b c
  decide

private theorem q8 (p : Fin 2) (s : Bool) (b : Fin 4) :
    q2 p s b = 0 ↔ b = q4 p := by
  revert p s b
  decide

private def q9 (m : ℕ) : Plan 2 (q1 m) where
  time := q5
  bounded := by
    intro p f b
    have h := Nat.mul_le_mul_right m (show q2 p (decide ((f (q3 p)).1 = q4 p)) b.1 + 1 ≤ 4 from q6 _ _ _)
    simp [q5, Fintype.card_prod, Nat.succ_mul] at h ⊢
    omega
  separate := by
    intro p f b c he
    have eqOf := congrArg (fun t => t / m) he
    have hr := congrArg (fun t => t % m) he
    have hm : 0 < m := Nat.zero_lt_of_lt b.2.isLt
    simp [q5, Nat.add_comm (_ * m), Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt b.2.isLt, Nat.div_eq_of_lt c.2.isLt] at eqOf
    simp [q5, Nat.add_mod, Nat.mod_eq_of_lt b.2.isLt, Nat.mod_eq_of_lt c.2.isLt] at hr
    exact Prod.ext (q7 p _ eqOf) (Fin.ext hr)
  localChoice := by
    intro p f g a h b
    by_cases hs : ((f (q3 p)).1 = q4 p) ↔ ((g (q3 p)).1 = q4 p)
    · simp [q5, propext hs]
    have vis : ∀ (u : Fin 2 ↪ q1 m) (c : q1 m), c.1 = q4 p → q5 p u c < m := by
      intro u c hc
      simpa [q5, (q8 p _ c.1).2 hc] using c.2.isLt
    have small : a < m := by
      by_contra! hma
      by_cases hf : (f (q3 p)).1 = q4 p
      · have he := h (q3 p) (Or.inl ((vis f _ hf).trans_le hma))
        exact hs (by rw [he])
      · have hg : (g (q3 p)).1 = q4 p := by tauto
        have he := h (q3 p) (Or.inr ((vis f _ hg).trans_le hma))
        exact hs (by rw [he])
    by_cases hb : b.1 = q4 p
    · simp [q5, (q8 p _ b.1).2 hb]
    · have big : ∀ u, m ≤ q5 p u b := by
        intro u
        have e : q2 p (decide ((u (q3 p)).1 = q4 p)) b.1 ≠ 0 := by simpa [q8] using hb
        have q := Nat.mul_le_mul_right m (show 1 ≤ q2 p (decide ((u (q3 p)).1 = q4 p)) b.1 by omega)
        simp [q5] at *
        omega
      exact ⟨fun h => by have := big f; omega, fun h => by have := big g; omega⟩

private def q10 {m : ℕ} (x y : q1 m) (h : x.1 ≠ y.1) : Fin 2 ↪ q1 m where
  toFun i := if i = 0 then x else y
  inj' := by intro i j he; fin_cases i <;> fin_cases j <;> simp_all

@[simp] private theorem q11 {m : ℕ} (x y : q1 m) (h : x.1 ≠ y.1) :
    q10 x y h 0 = x := rfl

@[simp] private theorem q12 {m : ℕ} (x y : q1 m) (h : x.1 ≠ y.1) :
    q10 x y h 1 = y := rfl

private def q13 {m r : ℕ} (hr : r ≤ m) (p : Fin 2) (i : Fin (m+r)) : q1 m :=
  if h : i.val < m then
    (q4 p, ⟨i, h⟩)
  else
    (if p = 0 then 2 else 3, ⟨i-m, by omega⟩)

private theorem q14 {m r : ℕ} (hr : r ≤ m) (p : Fin 2) : Function.Injective (q13 hr p) := by
  intro i j e
  have h₁ := congrArg Prod.fst e
  have h₂ := congrArg (fun b : q1 m => b.2.val) e
  apply Fin.ext
  unfold q13 at h₁ h₂
  split_ifs at h₁ h₂ <;> simp_all [q4] <;> omega

private theorem q15 {m r : ℕ} (hr : r ≤ m) (i j : Fin (m+r)) :
    (q13 hr 0 i).1 ≠ (q13 hr 1 j).1 := by
  simp only [q13, q4, if_pos rfl]
  split_ifs <;> norm_num at * <;> decide

private abbrev q16 (m r : ℕ) := (Fin (m+r) × Fin (m+r)) ⊕ (Fin r × Fin r)

private def q17 {m r : ℕ} (hr : r ≤ m) : q16 m r → (Fin 2 ↪ q1 m)
  | .inl (i,j) => q10 (q13 hr 0 i) (q13 hr 1 j) (q15 hr i j)
  | .inr (i,j) => q10 (1, ⟨i.val, i.isLt.trans_le hr⟩)
      (0, ⟨j.val, j.isLt.trans_le hr⟩) (by change (1 : Fin 4) ≠ 0; decide)

private theorem q18 {m r : ℕ} (hr : r ≤ m) : Function.Injective (q17 hr) := by
  intro u v e
  have h₀ := congrArg (fun f : Fin 2 ↪ q1 m => f 0) e
  have h₁ := congrArg (fun f : Fin 2 ↪ q1 m => f 1) e
  cases u with
  | inl a =>
    cases v with
    | inl b =>
      simp [q17, q11, q12] at h₀ h₁
      exact congrArg Sum.inl (Prod.ext (q14 hr 0 h₀) (q14 hr 1 h₁))
    | inr b =>
      have h := congrArg Prod.fst h₀
      simp [q17, q11, q12, q13, q4] at h
      split_ifs at h <;> norm_num at h <;> exact False.elim (by revert h; decide)
  | inr a =>
    cases v with
    | inl b =>
      have h := congrArg Prod.fst h₀
      simp [q17, q11, q12, q13, q4] at h
      split_ifs at h <;> norm_num at h <;> exact False.elim (by revert h; decide)
    | inr b =>
      have e₀ := congrArg (fun x : q1 m => x.2.val) h₀
      have e₁ := congrArg (fun x : q1 m => x.2.val) h₁
      exact congrArg Sum.inr (Prod.ext (Fin.ext (by simpa [q17, q11, q12] using e₀))
        (Fin.ext (by simpa [q17, q11, q12] using e₁)))

private theorem q19 {m r : ℕ} (hr : r ≤ m) (u : q16 m r) :
    winners (q9 m) (q17 hr u) (m+r) = 2 := by
  have wins (i : Fin 2) : q5 i (q17 hr u) (q17 hr u i) < m+r := by
    cases u with
    | inl a =>
      fin_cases i <;> simp [q5, q17, q11, q12, q3, q4, q13, q2] <;>
        split_ifs <;> simp_all <;> omega
    | inr a =>
      fin_cases i <;> simp [q5, q17, q11, q12, q3, q4, q2] <;> omega
  unfold winners
  change (Finset.univ.filter (fun i => q5 i (q17 hr u) (q17 hr u i) < m+r)).card = 2
  rw [Finset.filter_eq_self.mpr (fun i _ => wins i)]
  simp

private theorem q20 {m r : ℕ} (hm : 0 < m) (hr : r ≤ m) :
    ((m+r:ℕ):ℝ)^2 / (4*(m:ℝ))^2 + (r:ℝ)^2 / (4*(m:ℝ))^2 ≤
      mass (q9 m) (m+r) 2 := by
  classical
  let good := Finset.univ.filter (fun f : Fin 2 ↪ q1 m => winners (q9 m) f (m+r) = 2)
  let inj (u : q16 m r) : ↥good := ⟨q17 hr u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q19 hr u⟩⟩
  have count := Fintype.card_le_of_injective inj (fun _ _ e => q18 hr (congrArg Subtype.val e))
  simp only [q16, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at count
  have denom : 0 < Fintype.card (Fin 2 ↪ q1 m) := by
    rw [Fintype.card_embedding_eq]
    simp [Fintype.card_prod, Nat.descFactorial, Nat.succ_mul]
    omega
  have cap : Fintype.card (Fin 2 ↪ q1 m) ≤ (4*m)^2 := by
    have H := Fintype.card_le_of_injective (fun e : Fin 2 ↪ q1 m => (e : Fin 2 → q1 m)) (fun _ _ h => DFunLike.coe_injective h)
    simpa [Fintype.card_prod] using H
  change _ ≤ (good.card:ℝ) / _
  rw [← add_div]
  calc
    _ ≤ (good.card:ℝ) / (4*(m:ℝ))^2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (by simpa [pow_two] using count : (m+r)^2+r^2 ≤ good.card)
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast denom)
      exact_mod_cast cap

private theorem q21 (k : ℕ) (hk : 0 < k) : (1:ℝ)/1536 ≤ error (q9 (2*k)) := by
  classical
  let m := 2*k
  let N := 4*m
  have hN : Fintype.card (q1 m) = N := by simp [N, Fintype.card_prod]
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  let weight (a : ℕ) := ∑ w ∈ Finset.range (2+1), |mass (q9 m) a w - randomMass N 2 a w|
  have each (a : ℕ) (ha : a ∈ Finset.Ico (3*k) (4*k)) : (1:ℝ)/64 ≤ weight a := by
    have bounds := Finset.mem_Ico.mp ha
    let r := a-m
    have eq : a = m+r := by dsimp [m,r]; omega
    have hr : r ≤ m := by dsimp [r,m]; omega
    have low : k ≤ r := by dsimp [r,m]; omega
    have step := q20 (m:=m) (r:=r) (by dsimp [m]; omega) hr
    rw [← eq] at step
    have rr : (k:ℝ) ≤ r := by exact_mod_cast low
    have gap : (1:ℝ)/64 ≤ (r:ℝ)^2/(4*(m:ℝ))^2 := by
      apply (le_div_iff₀ (by dsimp [m]; positivity)).2
      dsimp [m]; push_cast
      nlinarith [sq_nonneg ((r:ℝ)-k), mul_nonneg hkR.le (sub_nonneg.mpr rr)]
    have hb : randomMass N 2 a 2 = (a:ℝ)^2 / (4*(m:ℝ))^2 := by
      simp [randomMass, N, div_pow]
    calc
      (1:ℝ)/64 ≤ mass (q9 m) a 2 - randomMass N 2 a 2 := by rw [hb]; linarith
      _ ≤ |mass (q9 m) a 2 - randomMass N 2 a 2| := le_abs_self _
      _ ≤ weight a := Finset.single_le_sum (f := fun w => |mass (q9 m) a w - randomMass N 2 a w|)
        (fun _ _ => abs_nonneg _) (by decide : 2 ∈ Finset.range (2+1))
  have sub : Finset.Ico (3*k) (4*k) ⊆ Finset.Icc 1 N := by
    intro a h
    have b := Finset.mem_Ico.mp h
    dsimp [N,m]
    exact Finset.mem_Icc.mpr (by omega)
  have total : (k:ℝ)/64 ≤ ∑ a ∈ Finset.Icc 1 N, weight a := calc
    _ = ∑ _a ∈ Finset.Ico (3*k) (4*k), (1:ℝ)/64 := by
      rw [Finset.sum_const, Nat.card_Ico, show 4*k-3*k=k by omega]
      simp [nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ ∑ a ∈ Finset.Ico (3*k) (4*k), weight a := Finset.sum_le_sum each
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  change (1:ℝ)/1536 ≤ error (q9 m)
  unfold error
  rw [hN]
  change _ ≤ (∑ a ∈ Finset.Icc 1 N, weight a) / (3*(N:ℝ))
  apply (le_div_iff₀ (by dsimp [N,m]; positivity)).2
  calc
    _ = (k:ℝ)/64 := by dsimp [N,m]; push_cast; ring
    _ ≤ _ := total

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2012_13484.main) := by
  intro h
  obtain ⟨δ, hd, he⟩ := h.2 (1/1536) (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (1/δ + 1)
  have hpos : (0:ℝ) < k := by have := one_div_pos.mpr hd; linarith
  have hkn : 0 < k := by exact_mod_cast hpos
  have hc : Fintype.card (q1 (2*k)) = 4*(2*k) := by simp [Fintype.card_prod]
  have small : (2:ℝ)/Fintype.card (q1 (2*k)) < δ := by
    rw [hc]
    apply (div_lt_iff₀ (by positivity)).2
    have hmul := (div_lt_iff₀ hd).1 (show (1:ℝ)/δ < k by linarith)
    push_cast
    nlinarith
  exact (not_lt_of_ge (q21 k hkn)) (he 2 (q1 (2*k)) (by decide) (by rw [hc]; omega) small (q9 (2*k)))

