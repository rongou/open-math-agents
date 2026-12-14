import OMAStatements.S_mo_126796
import Mathlib

namespace M126796
open OMA.S_mo_126796 GridWalk Finset
open scoped Matrix

noncomputable def Ψ (p : Point → Move → ℝ) (N : ℕ) (s : Point) (h : Point → ℝ) : ℝ :=
  ∑ w : Fin N → Move, GridWalk.weight p N s w * h (endpoint N s w)

theorem Ψ_zero (p : Point → Move → ℝ) (s : Point) (h : Point → ℝ) : Ψ p 0 s h = h s := by
  simp [Ψ, GridWalk.weight, endpoint]

theorem sum_succ {N : ℕ} (F : (Fin (N + 1) → Move) → ℝ) :
    ∑ w, F w = ∑ m, ∑ t : Fin N → Move, F (Fin.cons m t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Move)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem Ψ_succ (p : Point → Move → ℝ) (N : ℕ) (s : Point) (h : Point → ℝ) :
    Ψ p (N + 1) s h = ∑ m, coefficient p s m * Ψ p N (next s m) h := by
  unfold Ψ
  rw [sum_succ]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [GridWalk.weight, endpoint, Fin.cons_zero, Fin.tail_cons, mul_assoc]

theorem height_retreat {s : Point} (hs : interior s) (m : Move) :
    height (retreat s m) + 1 ≤ height s := by
  obtain ⟨h1, h2, h3⟩ := hs
  cases m <;> simp [height, retreat, step] <;> omega

theorem not_interior_of_height {s : Point} (h : height s = 0) : ¬ interior s := by
  intro ⟨h1, h2, h3⟩; simp [height] at h; omega

theorem sum_coeff_nonint (p : Point → Move → ℝ) {s : Point} (hs : ¬ interior s) (c : Move → ℝ) :
    ∑ m, coefficient p s m * c m = c .x := by
  simp [coefficient, hs]

theorem Ψ_nonint (p : Point → Move → ℝ) {s : Point} (hs : ¬ interior s) (h : Point → ℝ) :
    ∀ N, Ψ p N s h = h s := by
  intro N
  induction N with
  | zero => exact Ψ_zero p s h
  | succ N ih =>
    rw [Ψ_succ, sum_coeff_nonint p hs (fun m => Ψ p N (next s m) h)]
    simp [next, hs, ih]

theorem Ψ_int (p : Point → Move → ℝ) {s : Point} (hs : interior s) (h : Point → ℝ) (N : ℕ) :
    Ψ p (N + 1) s h = ∑ m, p s m * Ψ p N (retreat s m) h := by
  rw [Ψ_succ]; simp [coefficient, next, hs]

theorem Ψ_stable (p : Point → Move → ℝ) (h : Point → ℝ) :
    ∀ N s, height s ≤ N → Ψ p (N + 1) s h = Ψ p N s h := by
  intro N
  induction N with
  | zero =>
    intro s hs
    have hn := not_interior_of_height (Nat.le_zero.1 hs)
    rw [Ψ_nonint p hn, Ψ_nonint p hn]
  | succ N ih =>
    intro s hs
    by_cases hi : interior s
    · rw [Ψ_int p hi, Ψ_int p hi]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [ih _ (by have := height_retreat hi m; omega)]
    · rw [Ψ_nonint p hi, Ψ_nonint p hi]

theorem Ψ_stable' (p : Point → Move → ℝ) (h : Point → ℝ) (s : Point) :
    ∀ k, Ψ p (height s + k) s h = Ψ p (height s) s h := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [← add_assoc, Ψ_stable p h _ s (by omega), ih]

theorem Ψ_ge (p : Point → Move → ℝ) (h : Point → ℝ) (s : Point) (N : ℕ) (hN : height s ≤ N) :
    Ψ p N s h = Ψ p (height s) s h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  exact Ψ_stable' p h s k

theorem value_eq (p : Point → Move → ℝ) (b : Point → ℝ) :
    ∀ N s, value p b N s = Ψ p N s b := by
  intro N
  induction N with
  | zero => intro s; rw [Ψ_zero]; rfl
  | succ N ih =>
    intro s
    by_cases hi : interior s
    · rw [Ψ_int p hi]; simp [value, hi, ih]
    · rw [Ψ_nonint p hi]; simp [value, hi]

theorem isSolution_Ψ (p : Point → Move → ℝ) (b : Point → ℝ) :
    IsSolution p b (fun s => Ψ p (height s) s b) := by
  refine ⟨fun s hs => Ψ_nonint p hs b _, fun s hs => ?_⟩
  have h3 : 1 ≤ height s := by have := height_retreat hs .x; omega
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_le' h3
  simp only
  rw [hN, Ψ_int p hs]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Ψ_ge p b _ N (by have := height_retreat hs m; omega)]

theorem eq_Ψ (p : Point → Move → ℝ) (b f : Point → ℝ) (hf : IsSolution p b f) :
    ∀ N s, height s ≤ N → f s = Ψ p N s b := by
  intro N
  induction N with
  | zero =>
    intro s hs
    have hn := not_interior_of_height (Nat.le_zero.1 hs)
    rw [Ψ_nonint p hn, hf.1 s hn]
  | succ N ih =>
    intro s hs
    by_cases hi : interior s
    · rw [Ψ_int p hi, hf.2 s hi]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [ih _ (by have := height_retreat hi m; omega)]
    · rw [Ψ_nonint p hi, hf.1 s hi]

theorem endpoint_nonint {s : Point} (hs : ¬ interior s) :
    ∀ N (w : Fin N → Move), endpoint N s w = s := by
  intro N
  induction N with
  | zero => intro w; rfl
  | succ N ih => intro w; simp [endpoint, next, hs, ih]

theorem endpoint_not_interior :
    ∀ N s (w : Fin N → Move), height s ≤ N → ¬ interior (endpoint N s w) := by
  intro N
  induction N with
  | zero => intro s w hs; exact not_interior_of_height (Nat.le_zero.1 hs)
  | succ N ih =>
    intro s w hs
    by_cases hi : interior s
    · simp only [endpoint, next, hi, if_true]
      exact ih _ _ (by have := height_retreat hi (w 0); omega)
    · rw [endpoint_nonint hi]; exact hi

theorem weight_nonneg (p : Point → Move → ℝ) (hp : ∀ s, interior s → ∀ m, 0 ≤ p s m) :
    ∀ N s (w : Fin N → Move), 0 ≤ GridWalk.weight p N s w := by
  intro N
  induction N with
  | zero => intro s w; simp [GridWalk.weight]
  | succ N ih =>
    intro s w
    simp only [GridWalk.weight]
    refine mul_nonneg ?_ (ih _ _)
    unfold coefficient
    split_ifs with h1 h2
    · exact hp s h1 _
    · norm_num
    · norm_num

theorem Ψ_one (p : Point → Move → ℝ) (hp1 : ∀ s, interior s → ∑ m, p s m = 1) :
    ∀ N s, Ψ p N s (fun _ => 1) = 1 := by
  intro N
  induction N with
  | zero => intro s; rw [Ψ_zero]
  | succ N ih =>
    intro s
    rw [Ψ_succ]
    simp only [ih, mul_one]
    unfold coefficient
    split_ifs with h
    · exact hp1 s h
    · simp

theorem regroup (p : Point → Move → ℝ) (s : Point) (g : Point → ℝ) :
    ∑ z ∈ exits s, hit p s z * g z = Ψ p (height s) s g := by
  classical
  unfold hit Ψ exits
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single (endpoint (height s) s w)]
  · simp
  · intro z _ hz; simp [Ne.symm hz]
  · intro h; exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ w)) h

theorem part5 (p : Move → ℝ) (j : ℕ) (d : Point) :
    (GridGreen.stepPolynomial p ^ j).coeff d = ∑ k ∈ piAntidiag univ j,
      if GridGreen.displacement k = d then GridGreen.weight p k else 0 := by
  unfold GridGreen.stepPolynomial
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  simp only [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← nsmul_eq_mul, AddMonoidAlgebra.smul_single, nsmul_eq_mul, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rfl

theorem key0 (x : ℝ) (hx : ∀ n : ℕ, x * n ≤ 1 ∧ -1 ≤ x * n) : x = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨n, hn⟩ := exists_nat_gt (1 / -x)
    have : (1 : ℝ) < -x * n := by rwa [div_lt_iff₀' (by linarith)] at hn
    linarith [(hx n).2]
  · obtain ⟨n, hn⟩ := exists_nat_gt (1 / x)
    have : (1 : ℝ) < x * n := by rwa [div_lt_iff₀' hpos] at hn
    linarith [(hx n).1]

theorem part6 (c : ℝ) (a : ℝ × ℝ × ℝ) (h : ∀ s, GridWalk.interior s →
    0 ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ 1) : a = (0, 0, 0) := by
  have h0 := h (1, 1, 1) ⟨by norm_num, by norm_num, by norm_num⟩
  have h1 : a.1 = 0 := key0 _ fun n => by
    have := h (n + 1, 1, 1) ⟨Nat.succ_pos n, by norm_num, by norm_num⟩
    simp only [GridAffine.affine] at this h0; push_cast at this h0
    constructor <;> nlinarith
  have h2 : a.2.1 = 0 := key0 _ fun n => by
    have := h (1, n + 1, 1) ⟨by norm_num, Nat.succ_pos n, by norm_num⟩
    simp only [GridAffine.affine] at this h0; push_cast at this h0
    constructor <;> nlinarith
  have h3 : a.2.2 = 0 := key0 _ fun n => by
    have := h (1, 1, n + 1) ⟨by norm_num, by norm_num, Nat.succ_pos n⟩
    simp only [GridAffine.affine] at this h0; push_cast at this h0
    constructor <;> nlinarith
  ext <;> simp [h1, h2, h3]

theorem pick (a : ℝ) (x T : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ T) :
    ∃ y : ℕ, (y = 1 ∨ y = T) ∧ a * x ≤ a * y := by
  by_cases ha : 0 ≤ a
  · exact ⟨T, Or.inr rfl, mul_le_mul_of_nonneg_left (by exact_mod_cast h2) ha⟩
  · refine ⟨1, Or.inl rfl, ?_⟩
    have : (1 : ℝ) ≤ x := by exact_mod_cast h1
    push_cast; nlinarith

theorem part7 (top : Point) (ht : GridWalk.interior top) (c : ℝ) (a : ℝ × ℝ × ℝ) (l h : ℝ) :
    (∀ s, GridAffine.inBox top s → l ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ h) ↔
    (∀ s, GridAffine.corner top s → l ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ h) := by
  obtain ⟨t1, t2, t3⟩ := ht
  constructor
  · intro H s hs
    apply H
    obtain ⟨c1, c2, c3⟩ := hs
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega
  · intro H s hs
    obtain ⟨⟨i1, i2, i3⟩, b1, b2, b3⟩ := hs
    obtain ⟨y1, hy1, e1⟩ := pick a.1 s.1 top.1 i1 b1
    obtain ⟨y2, hy2, e2⟩ := pick a.2.1 s.2.1 top.2.1 i2 b2
    obtain ⟨y3, hy3, e3⟩ := pick a.2.2 s.2.2 top.2.2 i3 b3
    obtain ⟨z1, hz1, f1⟩ := pick (-a.1) s.1 top.1 i1 b1
    obtain ⟨z2, hz2, f2⟩ := pick (-a.2.1) s.2.1 top.2.1 i2 b2
    obtain ⟨z3, hz3, f3⟩ := pick (-a.2.2) s.2.2 top.2.2 i3 b3
    have hy := (H (y1, y2, y3) ⟨hy1, hy2, hy3⟩).2
    have hz := (H (z1, z2, z3) ⟨hz1, hz2, hz3⟩).1
    simp only [GridAffine.affine] at hy hz ⊢
    constructor <;> linarith

theorem cell_interior {s : Point} (u : GridMatrix.Cell s) : interior u.val := by
  obtain ⟨u, hu⟩ := u
  simp only [Finset.mem_Icc, Prod.le_def] at hu
  show 0 < u.1 ∧ 0 < u.2.1 ∧ 0 < u.2.2
  omega

theorem cell_height {s : Point} (u : GridMatrix.Cell s) : height u.val ≤ height s := by
  obtain ⟨u, hu⟩ := u
  simp only [Finset.mem_Icc, Prod.le_def] at hu
  show u.1 + u.2.1 + u.2.2 ≤ s.1 + s.2.1 + s.2.2
  omega

theorem retreat_mem {s u : Point} (hu : u ∈ Finset.Icc ((1, 1, 1) : Point) s) (m : Move) :
    retreat u m ∈ Finset.Icc ((1, 1, 1) : Point) s ↔ interior (retreat u m) := by
  simp only [Finset.mem_Icc, Prod.le_def] at hu ⊢
  cases m <;> simp only [retreat, step, GridWalk.interior] <;> omega

theorem T_mulVec (p : Point → Move → ℝ) (f : Point → ℝ) {s : Point} (u : GridMatrix.Cell s) :
    (GridMatrix.transition s p *ᵥ (fun t : GridMatrix.Cell s => f t.val)) u =
      ∑ m, if interior (retreat u.val m) then p u.val m * f (retreat u.val m) else 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, GridMatrix.transition, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e : ∀ t : GridMatrix.Cell s, (if retreat u.val m = t.val then p u.val m else 0) * f t.val =
      (fun x => if retreat u.val m = x then p u.val m * f x else 0) t.val := fun t => by
    by_cases h : retreat u.val m = t.val
    · simp only [h, if_true]
    · simp only [h, if_false, zero_mul]
  simp only [e]
  rw [Finset.sum_coe_sort (Finset.Icc ((1, 1, 1) : Point) s)
    (fun x => if retreat u.val m = x then p u.val m * f x else 0), Finset.sum_ite_eq]
  by_cases h : interior (retreat u.val m)
  · rw [if_pos ((retreat_mem u.2 m).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((retreat_mem u.2 m).1 h')), if_neg h]

theorem T_pow (p : Point → Move → ℝ) {s : Point} :
    ∀ k (u t : GridMatrix.Cell s), height u.val < height t.val + k →
      (GridMatrix.transition s p ^ k) u t = 0 := by
  classical
  intro k
  induction k with
  | zero =>
    intro u t h
    rw [pow_zero, Matrix.one_apply_ne]
    rintro rfl; omega
  | succ k ih =>
    intro u t h
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : height c.val + 1 ≤ height u.val
    · rw [ih c t (by omega), mul_zero]
    · have : GridMatrix.transition s p u c = 0 := by
        simp only [GridMatrix.transition, Matrix.of_apply]
        refine Finset.sum_eq_zero fun m _ => if_neg fun hm => hc ?_
        rw [← hm]; exact height_retreat (cell_interior u) m
      rw [this, zero_mul]

theorem part2c (p : Point → Move → ℝ) (b f : Point → ℝ) (hf : IsSolution p b f) (s : Point) :
    (fun u : GridMatrix.Cell s => f u.val) =
      (1 - GridMatrix.transition s p)⁻¹ *ᵥ GridMatrix.boundaryTerm s p b := by
  classical
  have hM : (1 - GridMatrix.transition s p) *ᵥ (fun u : GridMatrix.Cell s => f u.val) =
      GridMatrix.boundaryTerm s p b := by
    funext u
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, T_mulVec]
    rw [hf.2 _ (cell_interior u)]
    unfold GridMatrix.boundaryTerm
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with h
    · ring
    · rw [hf.1 _ h]; ring
  have hnil : IsNilpotent (GridMatrix.transition s p) := by
    refine ⟨height s + 1, ?_⟩
    ext u t
    rw [T_pow p _ u t (by have := cell_height u; omega)]
    rfl
  have hU : IsUnit (1 - GridMatrix.transition s p).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hnil.isUnit_one_sub
  rw [← hM, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec]

theorem coeff_single_mul (a d : Point) (r : ℝ) (Q : GridGreen.Polynomial) :
    (AddMonoidAlgebra.single a r * Q).coeff d = if a ≤ d then r * Q.coeff (d - a) else 0 := by
  split_ifs with h
  · apply AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff
    intro m' _
    simp only [Prod.le_def] at h
    constructor
    · rintro rfl
      simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
      omega
    · rintro rfl
      simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
      omega
  · apply AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne
    intro d' hd
    apply h
    rw [← hd]
    simp only [Prod.le_def, Prod.fst_add, Prod.snd_add]
    omega

noncomputable def cc (p : Move → ℝ) (j : ℕ) (d : Point) : ℝ :=
  (GridGreen.stepPolynomial p ^ j).coeff d

theorem cc_zero (p : Move → ℝ) (d : Point) : cc p 0 d = if d = 0 then 1 else 0 := by
  unfold cc
  rw [pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : d = 0
  · simp [h]
  · simp [h, Ne.symm h]

theorem cc_succ (p : Move → ℝ) (j : ℕ) (d : Point) :
    cc p (j + 1) d = ∑ m, p m * (if step m ≤ d then cc p j (d - step m) else 0) := by
  unfold cc
  rw [pow_succ', GridGreen.stepPolynomial, Finset.sum_mul, AddMonoidAlgebra.coeff_sum,
    Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_single_mul]
  split_ifs <;> simp

theorem height_sub_step {d : Point} (m : Move) (h : step m ≤ d) :
    height (d - step m) + 1 ≤ height d := by
  simp only [Prod.le_def] at h
  cases m <;> simp only [step, height, Prod.fst_sub, Prod.snd_sub] at h ⊢ <;> omega

theorem cc_vanish (p : Move → ℝ) : ∀ j d, height d < j → cc p j d = 0 := by
  intro j
  induction j with
  | zero => intro d h; omega
  | succ j ih =>
    intro d h
    rw [cc_succ]
    refine Finset.sum_eq_zero fun m _ => ?_
    split_ifs with hm
    · rw [ih _ (by have := height_sub_step m hm; omega), mul_zero]
    · rw [mul_zero]

theorem green_eq (p : Move → ℝ) (d : Point) (K : ℕ) (hK : height d ≤ K) :
    ∑ j ∈ range (K + 1), cc p j d = GridGreen.green p d := by
  unfold GridGreen.green
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hK
  rw [show height d + k + 1 = (height d + 1) + k by omega, Finset.sum_range_add]
  rw [Finset.sum_eq_zero (s := range k) (fun j _ => cc_vanish p _ _ (by omega)), add_zero]
  rfl

theorem green_zero (p : Move → ℝ) : GridGreen.green p 0 = 1 := by
  rw [← green_eq p 0 0 (by simp [height])]
  simp [cc_zero]

theorem green_succ (p : Move → ℝ) (d : Point) (hd : d ≠ 0) :
    GridGreen.green p d =
      ∑ m, p m * (if step m ≤ d then GridGreen.green p (d - step m) else 0) := by
  have h1 : 1 ≤ height d := by
    by_contra h0
    apply hd
    simp only [height] at h0
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    omega
  obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le' h1
  rw [← green_eq p d (K + 1) (by omega), Finset.sum_range_succ', cc_zero, if_neg hd, add_zero]
  simp only [cc_succ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  split_ifs with hm
  · exact green_eq p _ K (by have := height_sub_step m hm; omega)
  · simp

noncomputable def RR (p : Move → ℝ) (b : Point → ℝ) (t : Point) : ℝ :=
  ∑ d ∈ Iic t, GridGreen.green p d * GridGreen.lastStep p b (t - d)

theorem RR_nonint (p : Move → ℝ) (b : Point → ℝ) {t : Point} (ht : ¬ interior t) :
    RR p b t = 0 := by
  unfold RR
  refine Finset.sum_eq_zero fun d hd => ?_
  have : ¬ interior (t - d) := by
    intro ⟨h1, h2, h3⟩
    apply ht
    simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2 h3
    exact ⟨by omega, by omega, by omega⟩
  simp [GridGreen.lastStep, this]

theorem reindex (F : Point → Point → ℝ) {a s : Point} (has : a ≤ s) :
    ∑ d ∈ Iic s, (if a ≤ d then F (d - a) (s - d) else 0) =
      ∑ e ∈ Iic (s - a), F e (s - a - e) := by
  rw [← Finset.sum_filter]
  simp only [Prod.le_def] at has
  apply Finset.sum_nbij' (fun d => d - a) (fun e => e + a)
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Iic, Prod.le_def] at hd
    simp only [Finset.mem_coe, Finset.mem_Iic, Prod.le_def, Prod.fst_sub, Prod.snd_sub]
    omega
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_Iic, Prod.le_def, Prod.fst_sub, Prod.snd_sub] at he
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Iic, Prod.le_def, Prod.fst_add,
      Prod.snd_add]
    omega
  · intro d hd
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Iic, Prod.le_def] at hd
    simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
    omega
  · intro e he
    simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
    omega
  · intro d hd
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Iic, Prod.le_def] at hd
    congr 1
    simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
    omega

theorem step_ne_zero (m : Move) : ¬ step m ≤ 0 := by
  cases m <;> simp [step, Prod.le_def]

theorem RR_decomp (p : Move → ℝ) (b : Point → ℝ) {s : Point} (hs : interior s) :
    RR p b s = GridGreen.lastStep p b s + ∑ m, p m * RR p b (s - step m) := by
  unfold RR
  rw [← Finset.add_sum_erase _ _ (Finset.mem_Iic.2 (zero_le (a := s))), green_zero, one_mul, tsub_zero]
  congr 1
  have e1 : ∀ d ∈ (Iic s).erase 0, GridGreen.green p d * GridGreen.lastStep p b (s - d) =
      ∑ m, p m * (if step m ≤ d then GridGreen.green p (d - step m) *
        GridGreen.lastStep p b (s - d) else 0) := by
    intro d hd
    rw [green_succ p d (Finset.ne_of_mem_erase hd), Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have hle : step m ≤ s := by
    obtain ⟨h1, h2, h3⟩ := hs
    cases m <;> simp only [step, Prod.le_def] <;> omega
  rw [← reindex (fun e t => GridGreen.green p e * GridGreen.lastStep p b t) hle]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_Iic.2 (zero_le (a := s))), if_neg (step_ne_zero m), zero_add]

theorem part4 (p : Move → ℝ) (b f : Point → ℝ) (hf : IsSolution (fun _ => p) b f) :
    ∀ n s, height s = n → interior s → f s = RR p b s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn hs
    rw [RR_decomp p b hs, hf.2 s hs]
    simp only [GridGreen.lastStep, hs, if_true]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have er : retreat s m = s - step m := rfl
    rw [er]
    by_cases hi : interior (s - step m)
    · rw [ih _ (by have := height_retreat hs m; rw [er] at this; omega) _ rfl hi, if_pos hi]
      ring
    · rw [hf.1 _ hi, if_neg hi, RR_nonint p b hi]
      ring

end M126796

open M126796 OMA.S_mo_126796 GridWalk Finset in
open scoped Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_126796.main := by
  refine ⟨?_, ?_, ?_, ?_, part5, part6, part7⟩
  · intro p b
    exact ⟨_, isSolution_Ψ p b, fun g hg => funext fun s => eq_Ψ p b g hg (height s) s le_rfl⟩
  · intro p b f hf s
    exact ⟨eq_Ψ p b f hf _ s le_rfl, (eq_Ψ p b f hf _ s le_rfl).trans (regroup p s b).symm,
      part2c p b f hf s⟩
  · intro p hp hp1 s
    refine ⟨fun z => ?_, ?_, ?_, fun b hb => ?_⟩
    · refine Finset.sum_nonneg fun w _ => ?_
      split_ifs
      · exact weight_nonneg p hp _ _ _
      · exact le_rfl
    · have := regroup p s (fun _ => 1)
      simp only [mul_one] at this
      rw [this, Ψ_one p hp1]
    · intro z hz
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hz
      exact endpoint_not_interior _ _ _ le_rfl
    · have hv : GridWalk.solution p b s = Ψ p (height s) s b := value_eq p b _ s
      rw [hv]
      have hb' : ∀ w : Fin (height s) → Move, 0 ≤ b (endpoint (height s) s w) ∧
          b (endpoint (height s) s w) ≤ 1 :=
        fun w => hb _ (endpoint_not_interior _ _ _ le_rfl)
      constructor
      · exact Finset.sum_nonneg fun w _ => mul_nonneg (weight_nonneg p hp _ _ _) (hb' w).1
      · calc Ψ p (height s) s b ≤ Ψ p (height s) s (fun _ => 1) :=
              Finset.sum_le_sum fun w _ =>
                mul_le_mul_of_nonneg_left (hb' w).2 (weight_nonneg p hp _ _ _)
          _ = 1 := Ψ_one p hp1 _ _
  · intro p b f hf s hs
    exact part4 p b f hf _ s rfl hs
