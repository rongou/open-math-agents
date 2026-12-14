import OMAStatements.S_mo_356802
import Mathlib

open OMA.S_mo_356802
private abbrev E := EuclideanSpace ℝ (Fin 2)
private def pt {a b : ℕ} (s : ℝ) (p : Fin a × Fin b) : E := WithLp.toLp 2 ![2 * (p.1.val : ℝ), s * p.2.val]
private lemma sep {n : ℕ} {i j : Fin n} (h : i ≠ j) {s : ℝ} (hs : 0 ≤ s) : s ≤ |s * i.val - s * j.val| := by
  have hn : i.val ≠ j.val := fun e => h (Fin.ext e)
  rcases lt_or_gt_of_ne hn with H | H
  · have H' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast H
    exact le_trans (by nlinarith [mul_nonneg hs (sub_nonneg.mpr H')] : s ≤ -(s * i.val - s * j.val)) (neg_le_abs _)
  · have H' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast H
    exact le_trans (by nlinarith [mul_nonneg hs (sub_nonneg.mpr H')] : s ≤ s * i.val - s * j.val) (le_abs_self _)
private lemma d0 {a b : ℕ} (p q : Fin a × Fin b) (s : ℝ) (h : p.1 ≠ q.1) : 2 ≤ ‖pt s p - pt s q‖ := by
  exact (sep h (by norm_num : (0:ℝ) ≤ 2)).trans (PiLp.norm_apply_le (pt s p - pt s q) 0)
private lemma d1 {a b : ℕ} (p q : Fin a × Fin b) {s : ℝ} (hs : 0 ≤ s) (h : p.2 ≠ q.2) : s ≤ ‖pt s p - pt s q‖ := by
  exact (sep h hs).trans (PiLp.norm_apply_le (pt s p - pt s q) 1)

theorem OMA.solution : type_of% @OMA.S_mo_356802.main := by
  classical
  rintro ⟨c,hc,M,H⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (max (M:ℝ) (16 / c^2 + 1))
  have hM : M < k := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hk)
  have hk' := lt_of_le_of_lt (le_max_right _ _) hk
  have kn : 0 < k := by omega
  have K : (0:ℝ) < k := by exact_mod_cast kn
  have K' : 16 < c^2 * k := by have := (div_lt_iff₀ (sq_pos_of_pos hc)).mp (show 16 / c^2 < k by linarith); linarith
  let e := (@finProdFinEquiv (k^2) (k^3)).symm
  let s : ℝ := 2/k
  have hs : 0 < s := by dsimp [s]; positivity
  let x := fun i => pt s (e i)
  have inj : Function.Injective x := by
    intro i j hij
    have hz : ‖pt s (e i) - pt s (e j)‖ = 0 := by change ‖x i - x j‖ = 0; simp [hij]
    apply e.injective
    apply Prod.ext <;> by_contra hn
    · linarith [d0 (e i) (e j) s hn]
    · linarith [d1 (e i) (e j) hs.le hn]
  have row (i : Fin (k^2*k^3)) : (∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (‖x i - x j‖^2)⁻¹) ≤ (k:ℝ)^5 := by
    let w := fun (q : Fin (k^2) × Fin (k^3)) => (1/4:ℝ) + (if q.1 = (e i).1 then (k:ℝ)^2/4 else 0)
    calc
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), w (e j) := by
        apply Finset.sum_le_sum
        intro j hj
        have hji := (Finset.mem_filter.mp hj).2
        by_cases h : (e j).1 = (e i).1
        · have h₂ : (e i).2 ≠ (e j).2 := fun he => hji (e.injective (Prod.ext h he.symm))
          have hd := d1 (e i) (e j) hs.le h₂
          change s ≤ ‖x i - x j‖ at hd
          have hb := one_div_le_one_div_of_le (sq_pos_of_pos hs) ((sq_le_sq₀ hs.le (norm_nonneg _)).2 hd)
          have heq : 1/s^2 = (k:ℝ)^2/4 := by dsimp [s]; field_simp; ring
          simp [w,h]; rw [heq,one_div] at hb; linarith
        · have hd := d0 (e i) (e j) s (Ne.symm h)
          change 2 ≤ ‖x i - x j‖ at hd
          have hb := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^2) ((sq_le_sq₀ (by norm_num) (norm_nonneg _)).2 hd)
          norm_num [w,h,one_div] at hb ⊢ <;> linarith
      _ ≤ ∑ j, w (e j) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; dsimp [w]; split <;> positivity)
      _ = ∑ q, w q := e.sum_comp w
      _ ≤ _ := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]; simp [w, Finset.sum_add_distrib]; push_cast; nlinarith [pow_pos K 5]
  have hf : F x ≤ 1 := by
    unfold F
    apply le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => row i)) (by positivity))
    simp; push_cast; field_simp <;> nlinarith
  have hsize : M ≤ k^2*k^3 := by
    apply hM.le.trans
    calc k = k * 1 := by simp
         _ ≤ k * k^4 := Nat.mul_le_mul_left _ (by have hp : 0 < k^4 := pow_pos kn _; omega)
         _ = _ := by ring
  have hl := H _ hsize x inj hf
  have hb (i) : ‖x i‖^2 ≤ 8*(k:ℝ)^4 := by
    have ha : ((e i).1.val:ℝ) < (k:ℝ)^2 := by exact_mod_cast (e i).1.isLt
    have hb : ((e i).2.val:ℝ) < (k:ℝ)^3 := by exact_mod_cast (e i).2.isLt
    have h1 : s * (e i).2.val ≤ 2*(k:ℝ)^2 := by dsimp [s]; field_simp; nlinarith
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]; change ‖2 * ((e i).1.val:ℝ)‖^2 + ‖s * ((e i).2.val:ℝ)‖^2 ≤ _
    simp only [Real.norm_eq_abs,sq_abs]; nlinarith [((sq_le_sq₀ (by positivity) (by positivity)).2 h1), ((sq_le_sq₀ (by positivity) (by positivity)).2 (show 2*((e i).1.val:ℝ) ≤ 2*(k:ℝ)^2 by linarith))]
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  simp at hu; push_cast at hu
  unfold confNorm at hl
  push_cast at hl
  have hh := (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).2 hl
  rw [Real.sq_sqrt (by positivity)] at hh
  nlinarith [mul_pos (sub_pos.mpr K') (pow_pos K 9), pow_pos K 9]
