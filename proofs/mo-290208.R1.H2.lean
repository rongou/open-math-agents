import OMAReductions.R_mo_290208_R1
import Mathlib

-- Step mo-290208.R1.H2 of reduction mo-290208.R1.
-- The body below is the ACCEPTED root proof proofs/mo-290208.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_mo_290208, which the reduction imports), its Mathlib
-- imports follow it; and its final theorem is renamed (OMA.solution -> oma_root_main_mo_290208).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

open OMA.S_mo_290208 Finset
namespace OMA_Helpers
abbrev P (n : ℕ) := Fin (n+1)
abbrev N (n : ℕ) : ℤ := (n : ℤ)+1
abbrev ix {n : ℕ} (i : P n) : ℤ := i.val

variable {n : ℕ}

private theorem npos (n : ℕ) : 0 < N n := by change 0 < (n : ℤ)+1; omega
private theorem ix_bounds (i : P n) : 0 ≤ ix i ∧ ix i < N n := by
  have := i.isLt
  change 0 ≤ (i.val : ℤ) ∧ (i.val : ℤ) < (n : ℤ)+1
  omega

private def res (n : ℕ) (x : ℤ) : P n :=
  ⟨(x % N n).toNat, by
    have := Int.emod_lt_of_pos x (npos n)
    have hh := Int.emod_nonneg x (ne_of_gt (npos n))
    have he := Int.toNat_of_nonneg hh
    change x % N n < (n : ℤ)+1 at this
    omega⟩

@[local simp] private theorem ix_res (x : ℤ) : ix (res n x) = x % N n :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt (npos n)))

@[local simp] private theorem res_ix (i : P n) : res n (ix i) = i := by
  apply Fin.ext
  exact_mod_cast (ix_res (n := n) (ix i)).trans
    (Int.emod_eq_of_lt (ix_bounds i).1 (ix_bounds i).2)

private theorem div_bounds (x : ℤ) :
    0 ≤ x - (x / N n)*N n ∧ x - (x / N n)*N n < N n := by
  have he := Int.emod_add_mul_ediv x (N n)
  have hlo := Int.emod_nonneg x (ne_of_gt (npos n))
  have hhi := Int.emod_lt_of_pos x (npos n)
  rw [mul_comm] at he
  omega

private theorem div_unique {x q : ℤ} (h : 0 ≤ x-q*N n ∧ x-q*N n < N n) :
    x / N n = q := by
  have hh : x < (q+1)*N n := by rw [add_mul, one_mul]; omega
  have hu := (Int.ediv_lt_iff_lt_mul (npos n)).mpr hh
  have hl := (Int.le_ediv_iff_mul_le (npos n)).mpr (show q*N n ≤ x by omega)
  omega

private theorem div_shift (x k : ℤ) : (x+k*N n) / N n = x/N n+k :=
  Int.add_mul_ediv_right _ _ (ne_of_gt (npos n))

private theorem res_shift (x k : ℤ) : res n (x+k*N n) = res n x := by
  exact Fin.ext (congrArg Int.toNat (Int.add_mul_emod_self_right x k (N n)))

private theorem decomp (x : ℤ) : ix (res n x) + (x/N n)*N n = x := by
  simpa only [ix_res, mul_comm] using Int.emod_add_mul_ediv x (N n)

private def good (f : P n → ℤ) := Function.Injective (res n ∘ f)
private def disp (f : P n → ℤ) (i : P n) := f i - ix i
-- Compare the winding of the endpoint gap with that of the initial gap.
private def cross (f : P n → ℤ) (i j : P n) :=
  (f i-f j)/N n - (ix i-ix j)/N n
private def total (f : P n → ℤ) : ℤ := ∑ i, ∑ j, |cross f i j|

@[local simp] private theorem cross_self (f : P n → ℤ) (i : P n) : cross f i i = 0 := by
  simp [cross]

private theorem diff_mod_ne (f : P n → ℤ) (hf : good f) {i j : P n} (h : i ≠ j) :
    (f i-f j) % N n ≠ 0 := by
  intro hh
  apply h
  apply hf
  apply Fin.ext
  exact congrArg Int.toNat (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hh)

private theorem div_neg_of_rem {x : ℤ} (h : x % N n ≠ 0) :
    (-x) / N n = -(x/N n)-1 := by
  have hh := div_bounds (n := n) x
  have he := decomp (n := n) x
  rw [ix_res] at he
  apply div_unique
  rw [sub_mul, neg_mul, one_mul]
  omega

private theorem cross_flip (f : P n → ℤ) (hf : good f) (i j : P n) :
    cross f j i = -cross f i j := by
  by_cases h : i = j
  · simp [h]
  · have hid : good (fun i : P n => ix i) := by
      intro a b hab
      simpa [Function.comp_def] using hab
    unfold cross
    rw [show f j-f i = -(f i-f j) by ring, show ix j-ix i = -(ix i-ix j) by ring,
      div_neg_of_rem (diff_mod_ne f hf h),
      div_neg_of_rem (diff_mod_ne _ hid h)]
    ring

private theorem total_nonneg (f : P n → ℤ) : 0 ≤ total f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

private theorem total_reindex (f g : P n → ℤ) (e : Equiv.Perm (P n))
    (h : ∀ i j, cross g i j = cross f (e i) (e j)) : total g = total f := by
  simp only [total, h]
  calc
    _ = ∑ i, ∑ j, |cross f (e i) j| :=
      sum_congr rfl fun i _ => Equiv.sum_comp e _
    _ = _ := Equiv.sum_comp e (fun i => ∑ j, |cross f i j|)

private theorem res_eq_iff {x y : ℤ} :
    res n x = res n y ↔ x % N n = y % N n := by
  constructor
  · intro h
    simpa only [ix_res] using congrArg ix h
  · intro h
    exact Fin.ext (congrArg Int.toNat h)

private theorem good_ix : good (fun i : P n => ix i) := by
  intro i j h
  simpa [Function.comp_def] using h

private theorem cross_mul (f : P n → ℤ) (i j : P n) :
    cross f i j * N n = disp f i - disp f j -
      (ix (res n (f i-f j)) - ix (res n (ix i-ix j))) := by
  unfold cross disp
  rw [sub_mul]
  have h₁ := decomp (n := n) (f i-f j)
  have h₂ := decomp (n := n) (ix i-ix j)
  omega

private theorem cross_nonneg (f : P n → ℤ) (i j : P n) (h : disp f j ≤ disp f i) :
    0 ≤ cross f i j := by
  by_contra! hneg
  have hh := mul_le_mul_of_nonneg_right (show cross f i j ≤ -1 by omega) (npos n).le
  rw [cross_mul, neg_one_mul] at hh
  have ha := ix_bounds (res n (f i-f j))
  have hb := ix_bounds (res n (ix i-ix j))
  omega

private theorem cross_le_one (f : P n → ℤ) (hf : good f) (i j : P n)
    (h : disp f i-disp f j ≤ N n+1) : cross f i j ≤ 1 := by
  by_cases hij : i = j
  · simp [hij]
  by_contra! hgt
  have hh := mul_le_mul_of_nonneg_right (show 2 ≤ cross f i j by omega) (npos n).le
  rw [cross_mul, two_mul] at hh
  have ha := ix_bounds (res n (f i-f j))
  have hb := ix_bounds (res n (ix i-ix j))
  have hc : ix (res n (f i-f j)) ≠ 0 := by
    rw [ix_res]
    exact diff_mod_ne f hf hij
  omega

private theorem sum_rem (f : P n → ℤ) (hf : good f) (a : ℤ) :
    (∑ j, ix (res n (a-f j))) = ∑ j : P n, ix j := by
  have hi : Function.Injective (fun j => res n (a-f j)) := by
    intro i j h
    have hh := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (res_eq_iff.mp h)
    rw [show (a-f i)-(a-f j) = f j-f i by ring] at hh
    exact (hf (res_eq_iff.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hh))).symm
  exact Equiv.sum_comp (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi)) ix

private theorem row_mul (f : P n → ℤ) (hf : good f) (i : P n) :
    (∑ j, cross f i j) * N n = N n * disp f i - ∑ j, disp f j := by
  rw [sum_mul]
  simp_rw [cross_mul]
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib,
    sum_rem f hf, sum_rem _ good_ix]
  simp [N]

private theorem row_diff (f : P n → ℤ) (hf : good f) (i j : P n) :
    (∑ k, cross f i k) - (∑ k, cross f j k) = disp f i-disp f j := by
  apply mul_right_cancel₀ (ne_of_gt (npos n))
  rw [sub_mul, row_mul f hf, row_mul f hf]
  ring

private theorem cross_shift (f : P n → ℤ) (m : P n → ℤ) (i j : P n) :
    cross (fun a => f a + m a * N n) i j = cross f i j + m i - m j := by
  unfold cross
  dsimp only
  rw [show f i + m i*N n - (f j+m j*N n) =
    (f i-f j)+(m i-m j)*N n by ring, div_shift]
  ring

private theorem total_change (f g : P n → ℤ) (hf : good f) (hg : good g) (a : P n)
    (h : ∀ i j, i ≠ a → j ≠ a → cross g i j = cross f i j) :
    total g - total f = 2 * ∑ j, (|cross g a j|-|cross f a j|) := by
  classical
  let d (i j : P n) := |cross g i j|-|cross f i j|
  have hd : ∀ i, ∑ j, d i j = if i = a then ∑ j, d a j else d a i := by
    intro i
    split_ifs with hi
    · subst i; rfl
    · rw [sum_eq_single a]
      · change |cross g i a| - |cross f i a| = _
        rw [cross_flip g hg a i, cross_flip f hf a i, abs_neg, abs_neg]
      · intro j _ hj
        simp [d, h i j hi hj]
      · simp
  unfold total
  simp_rw [← sum_sub_distrib]
  change ∑ i, ∑ j, d i j = _
  have hh : (∑ i ∈ univ.erase a, d a i) = ∑ i, d a i := by
    rw [← sum_erase_add _ (d a) (mem_univ a)]
    simp [d]
  calc
    _ = ∑ i, if i = a then ∑ j, d a j else d a i := sum_congr rfl fun i _ => hd i
    _ = (∑ i ∈ univ.erase a, d a i) + (∑ i, d a i) := by
      rw [← sum_erase_add _ _ (mem_univ a)]
      congr 1
      · exact sum_congr rfl fun i hi => if_neg (ne_of_mem_erase hi)
      · exact if_pos rfl
    _ = _ := by rw [hh]; ring

private def width (n : ℕ) : ℤ := 2*((n : ℤ)/2)
private def spread (f : P n → ℤ) (b : ℤ) := ∀ i j, disp f i - disp f j ≤ b

private def modify (f : P n → ℤ) (a : P n) (s : ℤ) :=
  fun i => f i + (if i = a then -s else 0)*N n

@[local simp] private theorem res_modify (f : P n → ℤ) (a i : P n) (s : ℤ) :
    res n (modify f a s i) = res n (f i) := res_shift _ _

private theorem improve (f : P n → ℤ) (hf : good f) (a : P n) (s : ℤ)
    (hs : s = 1 ∨ s = -1)
    (hr : ∀ j, 0 ≤ s*cross f a j ∧ s*cross f a j ≤ 1)
    (ht : (n : ℤ) < 2*(s * ∑ j, cross f a j)) : total (modify f a s) < total f := by
  let g := modify f a s
  have hg : good g := by
    intro i j h
    apply hf
    simpa [g, Function.comp_def] using h
  have he (i j : P n) : cross g i j =
      cross f i j + (if i = a then -s else 0) - (if j = a then -s else 0) :=
    cross_shift f (fun k => if k = a then -s else 0) i j
  have hc := total_change f g hf hg a (by
    intro i j hi hj
    simpa only [if_neg hi, if_neg hj, add_zero, sub_zero] using he i j)
  have hrow (j : P n) :
      |cross g a j|-|cross f a j| = (if j = a then 0 else 1)-2*(s*cross f a j) := by
    by_cases hj : j = a
    · simp [hj]
    have eq : cross g a j = cross f a j-s := by
      simpa [hj, sub_eq_add_neg] using he a j
    have hh := hr j
    rw [eq, if_neg hj]
    rcases hs with rfl | rfl <;> simp only [one_mul, neg_one_mul] at * <;>
      rw [abs_eq_max_neg, abs_eq_max_neg] <;> omega
  have hsum : (∑ j : P n, if j = a then (0 : ℤ) else 1) = n := by
    rw [← sum_erase_add _ _ (mem_univ a)]
    simp [sum_congr rfl fun j hj => if_neg (ne_of_mem_erase hj), card_erase_of_mem]
  have hr' : (∑ j, (|cross g a j|-|cross f a j|)) =
      (n : ℤ)-2*(s * ∑ j, cross f a j) := by
    simp only [hrow, sum_sub_distrib, ← mul_sum, hsum]
  rw [hr'] at hc
  change total (modify f a s) - total f = _ at hc
  omega

-- A swap widens the displacement interval by at most two.
-- Within that wider interval, an extreme lift can be shifted to reduce the count.
private theorem adjust (f : P n → ℤ) (hf : good f) (hb : spread f (N n+1)) :
    ∃ g : P n → ℤ, (∀ i, res n (g i) = res n (f i)) ∧
      spread g (width n) ∧ total g ≤ total f := by
  classical
  induction k : (total f).toNat using Nat.strong_induction_on generalizing f with
  | h k ih =>
    by_cases hs : spread f (width n)
    · exact ⟨f, fun _ => rfl, hs, le_rfl⟩
    obtain ⟨a, _, ha⟩ := exists_max_image univ (disp f) univ_nonempty
    obtain ⟨b, _, hbb⟩ := exists_min_image univ (disp f) univ_nonempty
    have hmax (i : P n) := ha i (mem_univ i)
    have hmin (i : P n) := hbb i (mem_univ i)
    have hw : width n < disp f a-disp f b := by
      by_contra! h
      exact hs fun i j => by have := hmax i; have := hmin j; omega
    have hspan : (n : ℤ) ≤ disp f a-disp f b := by
      unfold width at hw
      omega
    have hh := row_diff f hf a b
    have ht : (n : ℤ) < 2*(∑ j, cross f a j) ∨ (n : ℤ) < 2*(-∑ j, cross f b j) := by
      unfold width at hw
      omega
    have descend (g : P n → ℤ) (hr : ∀ i, res n (g i) = res n (f i))
        (hg : spread g (N n+1)) (hgt : total g < total f) :
        ∃ g' : P n → ℤ, (∀ i, res n (g' i) = res n (f i)) ∧
          spread g' (width n) ∧ total g' ≤ total f := by
      have hgood : good g := by
        intro i j hij
        exact hf ((hr i).symm.trans (hij.trans (hr j)))
      obtain ⟨g', hm, hb', ht'⟩ := ih (total g).toNat
        (by have := total_nonneg g; have := total_nonneg f; omega) g hgood hg rfl
      exact ⟨g', fun i => (hm i).trans (hr i), hb', ht'.trans hgt.le⟩
    rcases ht with ht | ht
    · refine descend (modify f a 1) (fun i => res_modify f a i 1) ?_ ?_
      · intro i j
        have h₁ := hmax i
        have h₂ := hmin j
        have h₃ := hb i j
        have h₄ := hb a j
        have hn := npos n
        simp only [modify, disp] at h₁ h₂ h₃ h₄ hspan ⊢
        by_cases hi : i = a <;> by_cases hj : j = a <;>
          simp [hi, hj, neg_mul, N] at * <;> subst_vars <;> omega
      · exact improve f hf a 1 (Or.inl rfl)
          (fun j => by
            simp only [one_mul]
            exact ⟨cross_nonneg f a j (hmax j), cross_le_one f hf a j (hb a j)⟩)
          (by simpa using ht)
    · refine descend (modify f b (-1)) (fun i => res_modify f b i (-1)) ?_ ?_
      · intro i j
        have h₁ := hmax i
        have h₂ := hmin j
        have h₃ := hb i j
        have h₄ := hb i b
        have hn := npos n
        simp only [modify, disp] at h₁ h₂ h₃ h₄ hspan ⊢
        by_cases hi : i = b <;> by_cases hj : j = b <;>
          simp [hi, hj, N] at * <;> subst_vars <;> omega
      · refine improve f hf b (-1) (Or.inr rfl) (fun j => ?_) (by simpa using ht)
        simpa only [neg_one_mul, cross_flip f hf b j] using
          And.intro (cross_nonneg f j b (hmin j)) (cross_le_one f hf j b (hb j b))

private theorem res_add (x y : ℤ) : res n (ix (res n x)+y) = res n (x+y) := by
  conv_rhs => rw [← decomp (n := n) x]
  rw [show ix (res n x)+x/N n*N n+y = (ix (res n x)+y)+x/N n*N n by ring,
    res_shift]

private def rot (n : ℕ) (a : ℤ) : Equiv.Perm (P n) where
  toFun i := res n (ix i+a)
  invFun i := res n (ix i-a)
  left_inv i := by
    change res n (ix (res n (ix i+a)) + -a) = i
    rw [res_add, add_neg_cancel_right, res_ix]
  right_inv i := by
    change res n (ix (res n (ix i-a))+a) = i
    rw [res_add, sub_add_cancel, res_ix]

private def pull (f : P n → ℤ) (a : ℤ) (i : P n) :=
  f (rot n a i)+((ix i+a)/N n)*N n

@[local simp] private theorem res_pull (f : P n → ℤ) (a : ℤ) (i : P n) :
    res n (pull f a i) = res n (f (rot n a i)) := res_shift _ _

private theorem pull_disp (f : P n → ℤ) (a : ℤ) (i : P n) :
    disp (pull f a) i = disp f (rot n a i)+a := by
  have hh := decomp (n := n) (ix i+a)
  change ix (rot n a i) + _ = _ at hh
  simp only [pull, disp]
  omega

private theorem pull_good (f : P n → ℤ) (hf : good f) (a : ℤ) : good (pull f a) := by
  intro i j h
  apply (rot n a).injective
  apply hf
  simpa [Function.comp_def] using h

private theorem total_pull (f : P n → ℤ) (a : ℤ) : total (pull f a) = total f := by
  apply total_reindex f _ (rot n a)
  intro i j
  have hi := decomp (n := n) (ix i+a)
  have hj := decomp (n := n) (ix j+a)
  change ix (rot n a i)+_ = _ at hi
  change ix (rot n a j)+_ = _ at hj
  let k := (ix i+a)/N n-(ix j+a)/N n
  have he : ix i-ix j = (ix (rot n a i)-ix (rot n a j))+k*N n := by
    dsimp [k]
    rw [sub_mul]
    omega
  unfold cross pull
  rw [he, div_shift, show f (rot n a i)+(ix i+a)/N n*N n -
      (f (rot n a j)+(ix j+a)/N n*N n) =
      (f (rot n a i)-f (rot n a j))+k*N n by dsimp [k]; ring, div_shift]
  ring

private def sw (n : ℕ) : Equiv.Perm (P n) := Equiv.swap 0 1

@[local simp] private theorem sw_sw (i : P n) : sw n (sw n i) = i :=
  Equiv.swap_apply_self _ _ _

private theorem ix_one (hn : 0 < n) : ix (1 : P n) = 1 := by
  change ((1 : P n).val : ℤ) = 1
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rfl

private theorem zero_ne_one (hn : 0 < n) : (0 : P n) ≠ 1 := by
  intro h
  have hh := congrArg ix h
  rw [ix_one hn] at hh
  norm_num at hh

private theorem ix_div (i j : P n) :
    (ix i-ix j)/N n = if i < j then -1 else 0 := by
  have hi := ix_bounds i
  have hj := ix_bounds j
  split_ifs with h
  · change i.val < j.val at h
    apply div_unique
    simp only [neg_one_mul]
    unfold ix at *
    omega
  · change ¬i.val < j.val at h
    apply div_unique
    simp only [zero_mul, sub_zero]
    unfold ix at *
    omega

private theorem swap_corr (hn : 0 < n) (i j : P n) :
    (ix i-ix j)/N n - (ix (sw n i)-ix (sw n j))/N n =
      if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := by
  have hh := zero_ne_one hn
  have h01 : (0 : P n) < 1 := by
    change 0 < (1 : P n).val
    have h := ix_one hn
    change ((1 : P n).val : ℤ) = 1 at h
    omega
  have classify (x : P n) : x = 0 ∨ x = 1 ∨ (x ≠ 0 ∧ x ≠ 1 ∧ 1 < x) := by
    by_cases h₀ : x = 0
    · exact Or.inl h₀
    by_cases h₁ : x = 1
    · exact Or.inr (Or.inl h₁)
    refine Or.inr (Or.inr ⟨h₀,h₁,?_⟩)
    have hz : x.val ≠ 0 := fun h => h₀ (Fin.ext h)
    have ho : x.val ≠ 1 := fun h => h₁ (Fin.ext (by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      exact h))
    change (1 : P n).val < x.val
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    omega
  rcases classify i with rfl | rfl | ⟨hi₀, hi₁, hi⟩ <;>
    rcases classify j with rfl | rfl | ⟨hj₀, hj₁, hj⟩
  all_goals
    try have hi' := h01.trans hi
    try have hj' := h01.trans hj
    simp [ix_div, sw, hh.symm, not_lt_of_ge h01.le,
      *, Equiv.swap_apply_of_ne_of_ne] <;> exact hi.le

-- Reindexing by the swap leaves only the entries for the swapped pair to update.
private theorem total_swap (hn : 0 < n) (f : P n → ℤ) (hf : good f) :
    total (f ∘ sw n) = if f 1 < f 0 then total f-2 else total f+2 := by
  classical
  have hcorr (i j : P n) :
      cross (f ∘ sw n) (sw n i) (sw n j) = cross f i j +
        (if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0) := by
    have := swap_corr hn i j
    simp only [cross, Function.comp_apply, sw_sw]
    omega
  have he : total (f ∘ sw n) = ∑ i, ∑ j, |cross (f ∘ sw n) (sw n i) (sw n j)| := by
    symm
    calc
      _ = ∑ i, ∑ j, |cross (f ∘ sw n) (sw n i) j| :=
        sum_congr rfl fun i _ => Equiv.sum_comp (sw n) _
      _ = _ := Equiv.sum_comp (sw n) (fun i => ∑ j, |cross (f ∘ sw n) i j|)
  let c := cross f 0 1
  have hadd (i j : P n) :
      |cross (f ∘ sw n) (sw n i) (sw n j)| = |cross f i j| +
        (if i = 0 ∧ j = 1 then |c-1|-|c| else
          if i = 1 ∧ j = 0 then |c-1|-|c| else 0) := by
    rw [hcorr]
    split_ifs with h h
    · rcases h with ⟨rfl,rfl⟩
      change |c + -1| = _
      rw [← sub_eq_add_neg]
      ring
    · rcases h with ⟨rfl,rfl⟩
      rw [cross_flip f hf 0 1]
      change |-c + 1| = |-c| + (|c-1|-|c|)
      rw [show -c+1 = -(c-1) by ring, abs_neg, abs_neg]
      ring
    · simp
  rw [he]
  simp_rw [hadd, sum_add_distrib]
  change total f + _ = _
  have hh := zero_ne_one hn
  have heq (i j : P n) :
      (if i = 0 ∧ j = 1 then |c-1|-|c| else if i = 1 ∧ j = 0 then |c-1|-|c| else 0) =
      (if i = 0 then if j = 1 then |c-1|-|c| else 0 else 0) +
      (if i = 1 then if j = 0 then |c-1|-|c| else 0 else 0) := by
    by_cases hi : i = 0 <;> by_cases hi' : i = 1 <;>
      by_cases hj : j = 0 <;> by_cases hj' : j = 1 <;>
      simp_all
  simp only [heq, sum_add_distrib, sum_ite_irrel, sum_ite_eq', sum_const_zero, mem_univ, if_true]
  have hc : c = (f 0-f 1)/N n+1 := by
    unfold c cross
    rw [ix_div, if_pos]
    · ring
    · change (0 : P n).val < (1 : P n).val
      have := ix_one hn
      change ((1 : P n).val : ℤ) = 1 at this
      simp only [Fin.val_zero]
      omega
  have hne : f 0 ≠ f 1 := fun h => hh (hf (congrArg (res n) h))
  have hd := div_bounds (n := n) (f 0-f 1)
  have hpos := npos n
  by_cases h : f 1 < f 0
  · have hc' : 1 ≤ c := by
      rw [hc]
      have := Int.ediv_nonneg (show 0 ≤ f 0-f 1 by omega) hpos.le
      omega
    rw [if_pos h, abs_of_nonneg (show 0 ≤ c-1 by omega), abs_of_nonneg (show 0 ≤ c by omega)]
    ring
  · have hc' : c ≤ 0 := by
      rw [hc]
      by_contra! hgt
      have hm := mul_nonneg (show 0 ≤ (f 0-f 1)/N n by omega) hpos.le
      omega
    rw [if_neg h, abs_of_nonpos (show c-1 ≤ 0 by omega), abs_of_nonpos hc']
    ring

private def act (w : List Move) (i : P n) :=
  w.foldl (fun x m => step m x) i

@[local simp] private theorem act_cons (m : Move) (w : List Move) (i : P n) :
    act (m::w) i = act w (step m i) := rfl

@[local simp] private theorem act_append (v w : List Move) (i : P n) :
    act (v++w) i = act w (act v i) := List.foldl_append

@[local simp] private theorem step_rotate (i : P n) :
    step Move.rotate i = rot n 1 i := by
  apply Fin.ext
  change (i.val+1)%(n+1) = ((ix i+1)%N n).toNat
  have hh : (((i.val+1)%(n+1) : ℕ) : ℤ) = (ix i+1)%N n := by
    push_cast
    rfl
  omega

@[local simp] private theorem step_swap (i : P n) : step Move.swap i = sw n i := rfl

private theorem act_rot_nat (k : ℕ) (i : P n) :
    act (List.replicate k Move.rotate) i = res n (ix i+k) := by
  induction k generalizing i with
  | zero => simp [act]
  | succ k ih =>
    rw [List.replicate_succ, act_cons, step_rotate, ih]
    change res n (ix (res n (ix i+1))+k) = _
    rw [res_add]
    push_cast
    ring_nf

private def rotWord (n : ℕ) (a : ℤ) := List.replicate (res n a).val Move.rotate

@[local simp] private theorem act_rot (a : ℤ) (i : P n) :
    act (rotWord n a) i = rot n a i := by
  rw [rotWord, act_rot_nat]
  change res n (ix i+ix (res n a)) = res n (ix i+a)
  simpa only [add_comm] using (res_add (n := n) a (ix i))

@[local simp] private theorem cost_cons_rot (w : List Move) :
    cost (Move.rotate::w) = cost w := by simp [cost]

@[local simp] private theorem cost_cons_swap (w : List Move) :
    cost (Move.swap::w) = cost w+1 := by simp [cost]

@[local simp] private theorem cost_rot (a : ℤ) : cost (rotWord n a) = 0 := by
  simp [cost, rotWord, List.count_replicate]

@[local simp] private theorem cost_append (u v : List Move) :
    cost (u++v) = cost u+cost v := by simp [cost]

private theorem sw_good (f : P n → ℤ) (hf : good f) : good (f ∘ sw n) :=
  hf.comp (sw n).injective

private theorem sw_bound (hn : 0 < n) (i : P n) :
    -1 ≤ ix (sw n i)-ix i ∧ ix (sw n i)-ix i ≤ 1 := by
  by_cases h₀ : i = 0
  · subst i
    rw [show sw n 0 = 1 from Equiv.swap_apply_left _ _, ix_one hn]
    change (-1 : ℤ) ≤ 1 - 0 ∧ 1 - 0 ≤ 1
    decide
  by_cases h₁ : i = 1
  · subst i
    rw [show sw n 1 = 0 from Equiv.swap_apply_right _ _, ix_one hn]
    change (-1 : ℤ) ≤ 0 - 1 ∧ 0 - 1 ≤ 1
    decide
  simp [sw, Equiv.swap_apply_of_ne_of_ne h₀ h₁]

private theorem lift_word (hn : 0 < n) (w : List Move) :
    ∃ f : P n → ℤ, good f ∧ spread f (width n) ∧
      (∀ i, res n (f i) = act w i) ∧ total f ≤ 2*(cost w : ℤ) := by
  induction w with
  | nil =>
    refine ⟨ix, good_ix, ?_, fun i => res_ix i, ?_⟩
    · intro i j
      simp only [disp, sub_self]
      unfold width
      omega
    · simp [total, cross, cost]
  | cons m w ih =>
    obtain ⟨f, hf, hb, hr, hc⟩ := ih
    cases m with
    | rotate =>
      refine ⟨pull f 1, pull_good f hf _, ?_, ?_, by simpa [total_pull] using hc⟩
      · intro i j
        rw [pull_disp, pull_disp, add_sub_add_right_eq_sub]
        exact hb _ _
      · intro i
        simp [hr]
    | swap =>
      have hspread : spread (f ∘ sw n) (N n+1) := by
        intro i j
        have h₁ := sw_bound hn i
        have h₂ := sw_bound hn j
        have h₃ := hb (sw n i) (sw n j)
        simp only [disp, Function.comp_apply] at h₃ ⊢
        unfold width N at *
        omega
      obtain ⟨g, hg, hs, ht⟩ := adjust _ (sw_good f hf) hspread
      have hcost := total_swap hn f hf
      refine ⟨g, ?_, hs, fun i => (hg i).trans (hr (sw n i)), ?_⟩
      · intro i j h
        exact sw_good f hf ((hg i).symm.trans (h.trans (hg j)))
      · simp only [cost_cons_swap, Nat.cast_add, Nat.cast_one]
        split_ifs at hcost <;> omega

private def evalAt (f : P n → ℤ) (x : ℤ) :=
  f (res n x)+(x/N n)*N n

private theorem pull_eval (f : P n → ℤ) (a : ℤ) (i : P n) :
    pull f a i = evalAt f (ix i+a) := rfl

@[local simp] private theorem evalAt_ix (f : P n → ℤ) (i : P n) : evalAt f (ix i) = f i := by
  have h : ix i / N n = 0 := div_unique (by simpa using ix_bounds i)
  simp [evalAt, h]

private theorem evalAt_shift (f : P n → ℤ) (x k : ℤ) :
    evalAt f (x+k*N n) = evalAt f x+k*N n := by
  simp only [evalAt, res_shift, div_shift]
  ring

-- An increasing periodic lift has constant displacement.
private theorem no_descent (hn : 0 < n) (f : P n → ℤ) (hf : good f)
    (h : ∀ a : ℤ, ¬ pull f a 1 < pull f a 0) : ∀ i, f i = ix i+f 0 := by
  have hm : Monotone (fun x : ℤ => evalAt f x-x) := by
    apply monotone_int_of_le_succ
    intro x
    have hh := le_of_not_gt (h x)
    rw [pull_eval, pull_eval, ix_one hn] at hh
    change evalAt f (0+x) ≤ evalAt f (1+x) at hh
    rw [zero_add, add_comm 1 x] at hh
    have hne : evalAt f x ≠ evalAt f (x+1) := by
      intro he
      apply zero_ne_one hn
      apply (pull_good f hf x)
      change res n (pull f x 0) = res n (pull f x 1)
      rw [pull_eval, pull_eval, ix_one hn]
      change res n (evalAt f (0+x)) = res n (evalAt f (1+x))
      rw [zero_add, add_comm 1 x, he]
    omega
  have hN : evalAt f (N n)-N n = evalAt f 0 := by
    have he := evalAt_shift f 0 1
    simp only [zero_add, one_mul] at he
    omega
  intro i
  have hlo := hm (ix_bounds i).1
  have hhi := hm (ix_bounds i).2.le
  simp only [evalAt_ix, sub_zero, hN] at hlo hhi
  have h₀ : evalAt f 0 = f 0 := evalAt_ix f 0
  omega

private theorem word_lift (hn : 0 < n) (f : P n → ℤ) (hf : good f) :
    ∃ w : List Move, (∀ i, act w i = res n (f i)) ∧ 2*(cost w : ℤ) = total f := by
  classical
  induction k : (total f).toNat using Nat.strong_induction_on generalizing f with
  | h k ih =>
    by_cases h : ∃ a : ℤ, pull f a 1 < pull f a 0
    · obtain ⟨a, ha⟩ := h
      let g := pull f a ∘ sw n
      have hg := sw_good (pull f a) (pull_good f hf a)
      have hd : total g = total f-2 := by
        rw [show g = pull f a ∘ sw n from rfl, total_swap hn _ (pull_good f hf a),
          if_pos ha, total_pull]
      obtain ⟨w, hw, hc⟩ := ih (total g).toNat
        (by have := total_nonneg g; have := total_nonneg f; omega) g hg rfl
      refine ⟨rotWord n (-a) ++ Move.swap::w, fun i => ?_, ?_⟩
      · simp only [act_append, act_rot, act_cons, step_swap, hw, g, Function.comp_apply,
          sw_sw, res_pull]
        have he : rot n a (rot n (-a) i) = i := by
          change res n (ix (res n (ix i + -a))+a) = i
          rw [res_add, neg_add_cancel_right, res_ix]
        rw [he]
      · simp only [cost_append, cost_rot, cost_cons_swap, zero_add, Nat.cast_add, Nat.cast_one]
        omega
    · have hlin := no_descent hn f hf (fun a ha => h ⟨a, ha⟩)
      refine ⟨rotWord n (f 0), fun i => ?_, ?_⟩
      · rw [act_rot, hlin i]
        rfl
      · simp only [cost_rot, Nat.cast_zero, mul_zero]
        rw [show f = (fun i => ix i+f 0) from funext hlin]
        simp [total, cross, add_sub_add_right_eq_sub]

private def pairScore (f : P n → ℤ) (i j : P n) : ℤ :=
  if i < j ∧ (f j-f i ≤ 0 ∨ N n ≤ f j-f i) then 1 else 0

private theorem abs_cross_pair (f : P n → ℤ) (hf : good f) (hb : spread f (N n+1))
    (i j : P n) (h : i < j) : |cross f i j| = pairScore f i j := by
  have hc : cross f i j = (f i-f j)/N n+1 := by
    rw [cross, ix_div, if_pos h]
    ring
  have hpos := cross_le_one f hf i j (hb i j)
  have hneg := cross_le_one f hf j i (hb j i)
  rw [cross_flip f hf i j] at hneg
  have hN : f j-f i ≠ N n := by
    intro he
    apply diff_mod_ne f hf (ne_of_lt h)
    rw [show f i-f j = 0+(-1)*N n by rw [neg_one_mul, zero_add]; omega,
      Int.add_mul_emod_self_right]
    exact Int.zero_emod _
  have hzero : cross f i j = 0 ↔ 0 < f j-f i ∧ f j-f i < N n := by
    rw [hc]
    constructor
    · intro he
      have hh := div_bounds (n := n) (f i-f j)
      have hd : (f i-f j)/N n = -1 := by omega
      rw [hd, neg_one_mul] at hh
      omega
    · intro he
      have hd : (f i-f j)/N n = -1 := by
        apply div_unique
        rw [neg_one_mul]
        omega
      omega
  unfold pairScore
  by_cases hh : f j-f i ≤ 0 ∨ N n ≤ f j-f i
  · have hne : cross f i j ≠ 0 := fun h0 => by have := hzero.mp h0; omega
    rw [if_pos ⟨h,hh⟩, abs_eq_max_neg]
    omega
  · have h0 := hzero.mpr (by omega)
    rw [if_neg (fun h' => hh h'.2), h0, abs_zero]

private theorem total_eq_pair (f : P n → ℤ) (hf : good f) (hb : spread f (N n+1)) :
    total f = 2*(∑ i, ∑ j, pairScore f i j) := by
  have hh (i j : P n) : |cross f i j| = pairScore f i j + pairScore f j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [abs_cross_pair f hf hb i j hij]
      simp [pairScore, not_lt_of_ge hij.le]
    · simp [pairScore]
    · rw [cross_flip f hf j i, abs_neg, abs_cross_pair f hf hb j i hji]
      simp [pairScore, not_lt_of_ge hji.le]
  unfold total
  simp_rw [hh, sum_add_distrib]
  rw [sum_comm (f := fun i j => pairScore f j i)]
  ring

private def target (π : Equiv.Perm (P n)) (s i : P n) :=
  rot n (ix s) (π i)

private theorem short_calc (π : Equiv.Perm (P n)) (s i : P n) :
    shortEnd π s i =
      let y := ix (target π s i)
      let d := y-ix i
      if N n < 2*d then y-N n else if 2*d < -N n then y+N n else y := by
  unfold shortEnd target
  simp only [rot, Equiv.coe_fn_mk, ix_res]

private theorem short_res (π : Equiv.Perm (P n)) (s i : P n) :
    res n (shortEnd π s i) = target π s i := by
  rw [short_calc]
  dsimp only
  split_ifs
  · simpa only [neg_one_mul, sub_eq_add_neg, res_ix] using
      res_shift (n := n) (ix (target π s i)) (-1)
  · simpa only [one_mul, res_ix] using res_shift (n := n) (ix (target π s i)) 1
  · exact res_ix _

private theorem short_bounds (π : Equiv.Perm (P n)) (s i : P n) :
    -N n ≤ 2*disp (shortEnd π s) i ∧ 2*disp (shortEnd π s) i ≤ N n := by
  have hi := ix_bounds i
  have hy := ix_bounds (target π s i)
  have hn := npos n
  rw [disp, short_calc]
  dsimp only
  split_ifs <;> omega

private theorem short_good (π : Equiv.Perm (P n)) (s : P n) : good (shortEnd π s) := by
  intro i j h
  change res n (shortEnd π s i) = res n (shortEnd π s j) at h
  rw [short_res, short_res] at h
  exact π.injective ((rot n (ix s)).injective h)

private theorem total_short (π : Equiv.Perm (P n)) (s : P n) :
    total (shortEnd π s) = 2*(score π s : ℤ) := by
  have hs : spread (shortEnd π s) (N n+1) := by
    intro i j
    have := short_bounds π s i
    have := short_bounds π s j
    omega
  rw [total_eq_pair _ (short_good π s) hs]
  simp [score, pairScore, N]

private theorem eq_of_res_close {x y : ℤ} (h : res n x = res n y)
    (hlo : -N n < x-y) (hhi : x-y < N n) : x = y := by
  have hx := decomp (n := n) x
  have hy := decomp (n := n) y
  rw [h] at hx
  let k := x/N n-y/N n
  have hk : k*N n = x-y := by dsimp [k]; rw [sub_mul]; omega
  have hn := npos n
  rcases lt_trichotomy k 0 with hneg | heq | hpos
  · have hh := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) hn.le
    rw [hk, neg_one_mul] at hh
    omega
  · rw [heq, zero_mul] at hk
    omega
  · have hh := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) hn.le
    rw [one_mul, hk] at hh
    omega

-- Center the displacement interval so that every route is shorter than half a period.
private theorem center (π : Equiv.Perm (P n)) (f : P n → ℤ)
    (hr : ∀ i, res n (f i) = π i) (hb : spread f (width n)) :
    ∃ s : P n, total f = 2*(score π s : ℤ) := by
  obtain ⟨a, _, ha⟩ := exists_min_image univ (disp f) univ_nonempty
  let t := -((n : ℤ)/2) - disp f a
  let s := res n t
  let g : P n → ℤ := fun i => f i+t
  have he (i : P n) : g i = shortEnd π s i := by
    have h₁ := ha i (mem_univ i)
    have h₂ := hb i a
    have h₃ := short_bounds π s i
    have h₄ : -N n < 2*disp g i ∧ 2*disp g i < N n := by
      simp only [disp, g, t, width] at h₁ h₂ ⊢
      unfold N
      omega
    apply eq_of_res_close
    · rw [short_res]
      change res n (f i+t) = res n (ix (π i)+ix (res n t))
      rw [add_comm (ix (π i)), res_add, add_comm t, ← hr i, res_add]
    · unfold disp at h₃ h₄
      omega
    · unfold disp at h₃ h₄
      omega
  refine ⟨s, ?_⟩
  have hg : total g = total f := by
    simp [total, cross, g, add_sub_add_right_eq_sub]
  rw [← hg, funext he, total_short]

private theorem solution_aux (n : ℕ) (π : Equiv.Perm (P n)) :
    IsLeast {k : ℕ | ∃ w : List Move, realizes w π ∧ cost w = k} (proposed π) := by
  by_cases hn : 0 < n
  · obtain ⟨s, hs, hval⟩ := exists_mem_eq_inf' univ_nonempty (score π)
    have hscore : proposed π = score π s := hval
    obtain ⟨w, hw, hc⟩ := word_lift hn _ (short_good π s)
    constructor
    · refine ⟨w ++ rotWord n (-ix s), ?_, ?_⟩
      · intro i
        change act (w ++ rotWord n (-ix s)) i = π i
        simp only [act_append, act_rot, hw, short_res]
        exact (rot n (ix s)).left_inv (π i)
      · rw [cost_append, cost_rot, add_zero, hscore]
        have := total_short π s
        omega
    · rintro k ⟨v, hv, rfl⟩
      obtain ⟨f, _, hb, hr, hc⟩ := lift_word hn v
      obtain ⟨r, hr'⟩ := center π f (fun i => (hr i).trans (hv i)) hb
      have hh : proposed π ≤ score π r := inf'_le (score π) (mem_univ r)
      omega
  · have hz : n = 0 := by omega
    subst n
    have hp : proposed π = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact (inf'_le (score π) (mem_univ (0 : P 0))).trans (by simp [score])
    rw [hp]
    refine ⟨⟨[], ?_, rfl⟩, fun _ _ => Nat.zero_le _⟩
    intro i
    change i = π i
    apply Fin.ext
    have := i.isLt
    have := (π i).isLt
    omega

end OMA_Helpers

theorem oma_root_main_mo_290208 : type_of% @OMA.S_mo_290208.main := by
  exact OMA_Helpers.solution_aux

theorem OMA.solution : OMA.R_mo_290208_R1.H2 := by
  intro n _ p
  exact oma_root_main_mo_290208 n p
