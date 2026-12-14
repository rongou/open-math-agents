import OMAStatements.S_mo_203620
import Mathlib
open Set Filter Topology OMA.S_mo_203620

theorem OMA.solution : type_of% @OMA.S_mo_203620.main := by
  let a (n : ℕ) : ℝ := -(1 / ((n:ℝ)+1))
  have hal : Tendsto a atTop (𝓝 0) := by simpa [a] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have ham : StrictMono a := strictMono_nat_of_lt_succ fun n => by
    dsimp [a]; push_cast; apply neg_lt_neg; apply one_div_lt_one_div_of_lt <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  have han (n : ℕ) : a n < 0 := by apply neg_lt_zero.mpr; positivity
  let K := insert 0 (range a)
  have ho : IsOpen Kᶜ := hal.isCompact_insert_range.isClosed.isOpen_compl
  obtain ⟨f,hf,hsm,hb⟩ := ho.exists_contDiff_support_eq (n := ⊤)
  have hz (t : ℝ) : f t = 0 ↔ t ∈ K := by
    have hh := Set.ext_iff.mp hf t
    simpa [Function.mem_support, not_iff_not] using hh
  have hn (t : ℝ) : 0 ≤ f t := (hb (mem_range_self t)).1
  have hzero : f 0 = 0 := (hz _).2 (mem_insert _ _)
  refine ⟨f,a,hsm,?_,ham,han,hal,hzero,?_,?_⟩
  · have hp (t : ℝ) (ht : 0 < t) : 0 < f t := by
      apply lt_of_le_of_ne (hn _) ; intro he
      rcases (hz t).1 he.symm with h | ⟨n,rfl⟩
      · linarith
      · linarith [han n]
    have hm : 0 < f (-2) := by
      apply lt_of_le_of_ne (hn _); intro he
      rcases (hz _).1 he.symm with h | ⟨n,hh⟩
      · norm_num at h
      · have := ham.monotone (Nat.zero_le n); norm_num [a] at this hh; linarith
    intro hc
    let y := min (f (-2)) (f 2) / 2
    have hy : 0 < min (f (-2)) (f 2) := lt_min hm (hp 2 (by norm_num))
    have h1 : ((-2,y) : ℝ × ℝ) ∈ table f := by change y < f (-2); dsimp [y]; linarith [min_le_left (f (-2)) (f 2)]
    have h2 : ((2,y) : ℝ × ℝ) ∈ table f := by change y < f 2; dsimp [y]; linarith [min_le_right (f (-2)) (f 2)]
    have hh := hc h1 h2 (a := (1/2:ℝ)) (b := (1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num)
    change 1/2*y + 1/2*y < f (1/2*(-2)+1/2*2) at hh
    norm_num [hzero] at hh
    dsimp [y] at hh; linarith
  · intro t ht; refine ⟨hn _, ?_⟩; rw [hz]; exact or_iff_right (ne_of_lt ht)
  · intro n
    apply IsLocalMin.deriv_eq_zero
    apply Filter.Eventually.of_forall
    intro x
    change f (a n) ≤ f x
    rw [(hz _).2 (Or.inr (mem_range_self n))]; exact hn _
