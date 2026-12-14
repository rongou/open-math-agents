import OMAStatements.S_mo_59886
import Mathlib

open OMA.S_mo_59886

private def row : Fin 8 → Fin 7 → Bool := ![
  ![false,false,false,false,false,false,false],
  ![true,false,false,true,true,false,true],
  ![false,true,false,true,false,true,true],
  ![true,true,false,false,true,true,false],
  ![false,false,true,false,true,true,true],
  ![true,false,true,true,false,true,false],
  ![false,true,true,true,true,false,false],
  ![true,true,true,false,false,false,true]]

private lemma singles : ∀ (i : Fin 7) (c : Bool), (Finset.univ.filter (fun r => row r i = c)).card = 4 := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private lemma doubles : ∀ (i j : Fin 7) (c d : Bool), i ≠ j → (Finset.univ.filter (fun r => row r i = c ∧ row r j = d)).card = 2 := by decide

private noncomputable def wt (x : Fin 7 → Bool) : ℝ := ∑ r : Fin 8, if row r = x then 1/8 else 0

private lemma avg (P : (Fin 7 → Bool) → Prop) [DecidablePred P] :
    ∑ x, (if P x then wt x else 0) = ∑ r : Fin 8, (if P (row r) then (1/8 : ℝ) else 0) := by
  classical
  calc
    _ = ∑ x, ∑ r : Fin 8, (if row r = x then (if P x then (1/8 : ℝ) else 0) else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hp : P x <;> simp [hp, wt]
    _ = _ := by rw [Finset.sum_comm]; simp

private lemma avgCount (P : (Fin 7 → Bool) → Prop) [DecidablePred P] :
    ∑ x, (if P x then wt x else 0) = ((Finset.univ.filter (fun r => P (row r))).card : ℝ) / 8 := by
  rw [avg, ← Finset.sum_filter]
  simp [div_eq_mul_inv]

private lemma total : ∑ x, wt x = 1 := by
  simpa using avgCount (fun _ => True)

private lemma ind2 (S : Finset (Fin 7)) (b : Fin 7 → Bool) (hs : S.card ≤ 2) :
    ∑ x, (if ∀ i ∈ S, x i = b i then wt x else 0) =
      ∏ i ∈ S, ∑ x, (if x i = b i then wt x else 0) := by
  have hm (i : Fin 7) : ∑ x, (if x i = b i then wt x else 0) = (1/2 : ℝ) := by
    rw [avgCount, singles]; norm_num
  rcases show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega with hh | hh | hh
  · obtain rfl := Finset.card_eq_zero.mp hh
    simp [total]
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hh
    simp
  · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hh
    rw [avgCount, Finset.prod_pair hij]
    simp [Finset.forall_mem_insert, doubles i j _ _ hij, hm] <;> norm_num

private lemma rcnt : ∀ r : Fin 8, (Finset.univ.filter (fun i => row r i = true)).card = if r = 0 then 0 else 4 := by decide

private lemma rn (r : Fin 8) : ‖pt (row r)‖ = if r = 0 then 0 else 2 := by
  rw [EuclideanSpace.norm_eq]
  have hh : (∑ i, ‖(pt (row r)).ofLp i‖ ^ 2) = ((Finset.univ.filter (fun i => row r i = true)).card : ℝ) := by
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro i hi
    cases he : row r i <;> norm_num [pt, he]
  rw [hh, rcnt]
  split <;> norm_num

private lemma bound : 2 * Real.exp (-((19/10 : ℝ)^2)) < 1/8 := by
  have he : (27/10:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hc := pow_lt_pow_left₀ he (by norm_num : (0:ℝ) ≤ 27/10) (by decide : (3:ℕ) ≠ 0)
  have h3 : Real.exp (3:ℝ) = Real.exp 1 ^ 3 := by simpa using Real.exp_nat_mul 1 3
  have ht := Real.exp_lt_exp.mpr (by norm_num : (3:ℝ) < (19/10:ℝ)^2)
  rw [h3] at ht
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59886.main) := by
  intro h
  have hn : ∀ x, 0 ≤ wt x := by intro x; unfold wt; positivity
  have hl : LipschitzWith 1 (norm : EuclideanSpace ℝ (Fin 7) → ℝ) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y
  have hm1 : (1/2:ℝ) ≤ ∑ x, (if ‖pt x‖ ≤ 2 then wt x else 0) := by
    rw [avg]; norm_num [rn, Fin.sum_univ_succ]
  have hm2 : (1/2:ℝ) ≤ ∑ x, (if 2 ≤ ‖pt x‖ then wt x else 0) := by
    rw [avg]; norm_num [rn, Fin.sum_univ_succ]
  have ht := h 7 2 (by decide) wt hn total ind2 norm (convexOn_norm convex_univ) hl 2 hm1 hm2 (19/10) (by norm_num)
  rw [avg] at ht
  norm_num [rn, Fin.sum_univ_succ] at ht
  linarith [bound]
