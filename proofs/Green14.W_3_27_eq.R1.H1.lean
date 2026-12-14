import OMAReductions.R_Green14_W_3_27_eq_R1
import Mathlib

-- Step Green14.W_3_27_eq.R1.H1: hypothesis H1 of reduction Green14.W_3_27_eq.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.AuxStep

open Set

-- Bits 1 through 769 encode the coloring in Appendix A.1 of Ahmed,
-- Kullmann and Snevily. The least significant bit is unused.
def red : ℕ := 97033121078405561285593232859429886114911478811332511888642572531824093671690999382819122443165310513275166576938550121709887635776439856531604117690781675403067483064821625363890738029797664072044736090698320624343375038797316096
def blue : ℕ := 6113039248124430179310324720990580334912632589655453932667565579572379717073816545940694512871420601288675756211585742702976432540682817709245544982473942881414752421018577996837170404496596115229007260684167554379228012376466915326

def runs (m d : ℕ) : ℕ → ℕ
  | 0 => m
  | k+1 => m &&& (runs m d k >>> d)

def checkRuns (m k : ℕ) : ℕ → Bool
  | 0 => true
  | d+1 => (runs m (d+1) k == 0) && checkRuns m k d

theorem red_ok : checkRuns red 2 384 = true := by decide +kernel
theorem blue_ok : checkRuns blue 26 29 = true := by decide +kernel

theorem masks : (red ^^^ blue) ^^^ 1 = 2^770 - 1 := by decide +kernel

lemma checked {m k D d : ℕ} (h : checkRuns m k D = true) (hd : 0 < d)
    (hle : d ≤ D) : runs m d k = 0 := by
  induction D with
  | zero => omega
  | succ D ih =>
    simp only [checkRuns, Bool.and_eq_true, beq_iff_eq] at h
    rcases eq_or_lt_of_le hle with rfl | lt
    · exact h.1
    · exact ih h.2 (by omega)

lemma run_bit {m d k a : ℕ} (h : ∀ i ≤ k, m.testBit (a + i*d) = true) :
    (runs m d k).testBit a = true := by
  induction k generalizing a with
  | zero => simpa [runs] using h 0 le_rfl
  | succ k ih =>
    rw [runs, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ih ?_⟩
    intro i hi
    rw [show d+a+i*d = a+(i+1)*d by ring]
    exact h _ (by omega)

lemma exclude {N m k D : ℕ} (hk : 0 < k) (hD : 768 < (D+1)*k)
    (hc : checkRuns m k D = true) (hN : N < 770)
    (s : Finset (Icc 1 N))
    (hs : {x : ℕ | ∃ y ∈ s, y.val = x}.IsAPOfLength ↑(k+1))
    (hm : ∀ y ∈ s, m.testBit y.val = true) : False := by
  obtain ⟨a,d,card,he⟩ := hs
  have hd : 0 < d := by
    by_contra! h
    obtain rfl : d = 0 := by omega
    rw [he] at card
    have e : {a + n • (0 : ℕ) | (n : ℕ) (_ : (n : ℕ∞) < ↑(k+1))} = {a} := by
      ext x
      simp only [smul_zero, add_zero, mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun ⟨_,_,e⟩ => e.symm, fun e => ⟨0, by exact_mod_cast Nat.zero_lt_succ k, e.symm⟩⟩
    rw [e] at card
    have cc : (1 : ℕ∞) = ↑(k+1) := by simpa only [ENat.card_coe_set_eq, Set.encard_singleton] using card
    have : 1 = k+1 := by exact_mod_cast cc
    omega
  have mem (i : ℕ) (hi : i ≤ k) : ∃ y ∈ s, y.val = a+i*d := by
    change a+i*d ∈ {x : ℕ | ∃ y ∈ s, y.val = x}
    rw [he]
    exact ⟨i, by exact_mod_cast Nat.lt_succ_of_le hi, by simp⟩
  have le : d ≤ D := by
    obtain ⟨x,_,hx⟩ := mem 0 (by omega)
    obtain ⟨y,_,hy⟩ := mem k le_rfl
    simp at hx
    have := x.property.1
    have := y.property.2
    by_contra! h
    have hu := Nat.mul_le_mul_right k (show D+1 ≤ d from h)
    rw [Nat.mul_comm d] at hu
    omega
  have hr : (runs m d k).testBit a = true := by
    apply run_bit
    intro i hi
    obtain ⟨y,hy,ey⟩ := mem i hi
    rw [← ey]
    exact hm y hy
  rw [checked hc hd le] at hr
  simp at hr

lemma makeAP {N k a d : ℕ} (hd : 0 < d) (v : Fin k → Icc 1 N)
    (hv : ∀ i, (v i).val = a + i.val*d)
    (C : Icc 1 N → Fin 2) (c : Fin 2) (hc : ∀ i, C (v i) = c) :
    ∃ s : Finset (Icc 1 N), {x : ℕ | ∃ y ∈ s, y.val = x}.IsAPOfLength ↑k ∧
      ∀ y ∈ s, C y = c := by
  let f : Fin k → ℕ := fun i => a + i.val*d
  have inj : Function.Injective f := by
    intro i j h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h))
  refine ⟨Finset.univ.image v, ?_, ?_⟩
  · have e : {x : ℕ | ∃ y ∈ Finset.univ.image v, y.val = x} = Set.range f := by
      ext x
      simp [hv, Set.mem_range, f]
    rw [e]
    refine ⟨a,d,?_,?_⟩
    · rw [← ENat.card_congr (Equiv.ofInjective f inj), ENat.card_eq_coe_fintype_card,
        Fintype.card_fin]
    · ext x
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i.val, by exact_mod_cast i.isLt, by simp [f]⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,by exact_mod_cast hi⟩, by simp [f]⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact hc i

lemma nonempty : (Green14.mixedMonoAPGuaranteeSet 3 27).Nonempty := by
  classical
  obtain ⟨ι,inst,hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin 27) (Fin 2)
  let F (v : ι → Fin 27) := 1 + ∑ i, (v i).val
  let N := Finset.univ.sup F
  let V (v : ι → Fin 27) : Icc 1 N :=
    ⟨F v, Nat.le_add_right _ _, Finset.le_sup (f := F) (Finset.mem_univ v)⟩
  refine ⟨N, ?_⟩
  intro C
  obtain ⟨l,c,hl⟩ := hι (fun v => C (V v))
  let s := Finset.univ.filter fun i => l.idxFun i = none
  have hd : 0 < s.card := Finset.card_pos.mpr
    ⟨l.proper.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.proper.choose_spec⟩⟩
  let a := 1 + ∑ i ∈ sᶜ, ((l.idxFun i).getD 0).val
  have hv (x : Fin 27) : (V (l x)).val = a + x.val*s.card := by
    change 1 + ∑ i, (l x i).val = _
    rw [← Finset.sum_add_sum_compl s]
    have hs : ∑ i ∈ s, (l x i).val = s.card*x.val := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro i hi
      rw [l.apply_none _ _ (Finset.mem_filter.mp hi).2]
    have ht : ∑ i ∈ sᶜ, (l x i).val = ∑ i ∈ sᶜ, ((l.idxFun i).getD 0).val := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [s] at hi
      obtain ⟨y,hy⟩ := Option.ne_none_iff_exists.mp hi
      rw [l.apply_some hy.symm, ← hy]
      rfl
    rw [hs, ht]
    unfold a
    ring
  fin_cases c
  · left
    exact makeAP hd (fun i : Fin 3 => V (l (i.castLE (by decide : 3 ≤ 27))))
      (fun i => hv _) C 0 (fun i => hl _)
  · right
    exact makeAP hd (fun i => V (l i)) hv C 1 hl

lemma mask_bit {n m : ℕ} (h : m = 2^n - 1) (i : ℕ) : m.testBit i = decide (i < n) := by
  subst m
  exact Nat.testBit_two_pow_sub_one n i

end OMA.AuxStep

open OMA.AuxStep in
theorem OMA.solution : OMA.R_Green14_W_3_27_eq_R1.H1 := by
  unfold OMA.R_Green14_W_3_27_eq_R1.H1 Green14.W
  generalize hn : sInf (Green14.mixedMonoAPGuaranteeSet 3 27) = N
  have h := Nat.sInf_mem nonempty
  rw [hn] at h
  by_contra! hN
  let C : Set.Icc 1 N → Fin 2 := fun y => if red.testBit y.val then 0 else 1
  rcases h C with ⟨s,hs,hm⟩ | ⟨s,hs,hm⟩
  · apply exclude (by decide) (by decide) red_ok hN s hs
    intro y hy
    specialize hm y hy
    unfold C at hm
    split at hm
    · assumption
    · contradiction
  · apply exclude (by decide) (by decide) blue_ok hN s hs
    intro y hy
    specialize hm y hy
    have hr : red.testBit y.val = false := by
      by_contra! he
      simp [C,he] at hm
    have hx := mask_bit (n := 770) (m := (red ^^^ blue) ^^^ 1) masks y.val
    have lo := y.property.1
    have hi := y.property.2
    have ho : Nat.testBit 1 y.val = false :=
      Nat.testBit_eq_false_of_lt (one_lt_pow₀ (by decide) (by omega))
    rw [Nat.testBit_xor, Nat.testBit_xor, hr, ho] at hx
    simp [show y.val < 770 by omega] at hx
    exact hx
