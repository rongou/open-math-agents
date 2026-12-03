import OMAStatements.S_oeis_a324481

/-!
# The upper bound for first occurrences in the greedy square spiral

Source: https://oeis.org/A324481

The first segment of length `n` occupies indices `n*(n-1)` through `n^2`.
Its `n+1` cells lie in one row and therefore have distinct colors. Some
color is at least `n`, and the mex rule implies that color `n` has already
occurred. This proves both existence and the proposed upper bound.

The proposed lower bound is equivalent to the pointwise inequality
`8 * (val k)^2 ≤ 25 * k` at every index. H1 and H2 ask for this inequality
when the next movement of the spiral is horizontal and vertical respectively.
At a corner the direction refers to the outgoing segment.
-/

open Function

namespace OMA.R_oeis_a324481_R1

open OMA.S_oeis_a324481

private theorem advance_run (x y : ℤ) (d len r : ℕ) (hr : r < len) :
    step^[r] (x, y, d, len, len) =
      (x + (r : ℤ) * (dirVec d).1, y + (r : ℤ) * (dirVec d).2, d, len-r, len) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hn : len - r ≠ 1 := by omega
    simp only [step, hn, if_false, Prod.mk.injEq, Nat.cast_succ]
    repeat' apply And.intro
    all_goals first | trivial | omega | ring

private theorem finish_run (x y : ℤ) (d len : ℕ) (hlen : 0 < len) :
    let d' := (d + 1) % 4
    let len' := if d' % 2 = 0 then len + 1 else len
    step^[len] (x, y, d, len, len) =
      (x + (len : ℤ) * (dirVec d).1, y + (len : ℤ) * (dirVec d).2, d', len', len') := by
  change step^[len] (x, y, d, len, len) = _
  have hcalc : step^[len] (x, y, d, len, len) =
      step (step^[len-1] (x, y, d, len, len)) := by
    rw [← Function.iterate_succ_apply' step (len-1), show (len-1).succ = len by omega]
  rw [hcalc, advance_run _ _ _ _ _ (by omega)]
  simp only [step, show len - (len-1) = 1 by omega, if_true, Prod.mk.injEq]
  have hh : ((len - 1 : ℕ) : ℤ) = (len : ℤ) - 1 := by omega
  rw [hh]
  repeat' apply And.intro
  all_goals first | trivial | ring

private theorem run_start (h : ℕ) :
    ∃ x y : ℤ, step^[h*(h+1)] init = (x, y, (2*h)%4, h+1, h+1) := by
  induction h with
  | zero => exact ⟨0, 0, rfl⟩
  | succ h ih =>
    obtain ⟨x, y, hxy⟩ := ih
    have ht : (h+1)*(h+1+1) = (h+1) + ((h+1) + h*(h+1)) := by ring
    have h1 : (((2*h)%4 + 1)%4)%2 ≠ 0 := by omega
    have h2 : ((2*(h+1)) % 4) % 2 = 0 := by omega
    have hd : (((2*h)%4 + 1)%4 + 1)%4 = (2*(h+1))%4 := by omega
    rw [ht, Function.iterate_add_apply step (h+1) ((h+1)+h*(h+1)),
      Function.iterate_add_apply step (h+1) (h*(h+1)), hxy]
    rw [finish_run _ _ _ _ (by omega)]
    simp only [h1, if_false]
    rw [finish_run _ _ _ _ (by omega)]
    simp only [hd, h2, if_true]
    exact ⟨_, _, rfl⟩

private theorem position_along_run (h i : ℕ) (hi : i ≤ h+1) (x y : ℤ)
    (hxy : step^[h*(h+1)] init = (x, y, (2*h)%4, h+1, h+1)) :
    pos (h*(h+1) + i) =
      (x + (i : ℤ) * (dirVec ((2*h)%4)).1,
        y + (i : ℤ) * (dirVec ((2*h)%4)).2) := by
  rw [pos, Nat.add_comm (h*(h+1)) i, Function.iterate_add_apply, hxy]
  rcases lt_or_eq_of_le hi with hlt | heq
  · rw [advance_run _ _ _ _ _ hlt]
  · subst i
    rw [finish_run _ _ _ _ (by omega)]

private theorem collinear_run (h i j : ℕ) (hi : i ≤ h+1) (hj : j ≤ h+1) :
    conflict (pos (h*(h+1) + i)) (pos (h*(h+1) + j)) := by
  obtain ⟨x, y, hxy⟩ := run_start h
  rw [position_along_run h i hi x y hxy, position_along_run h j hj x y hxy]
  have hh : (2*h)%4 = 0 ∨ (2*h)%4 = 2 := by omega
  rcases hh with hd | hd <;> rw [hd] <;> exact Or.inr (Or.inl (by simp [dirVec]))

private theorem length_L (k : ℕ) : (L k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [L, ih]

private theorem previous_value (k i : ℕ) (hi : i < k) : (L k).getD i 0 = val i := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hit : i < k
    · rw [L, List.getD_append _ _ _ _ (by rwa [length_L])]
      exact ih hit
    · obtain rfl : i = k := by omega
      rfl

private def Eligible (k m : ℕ) : Prop :=
  ∀ i < k, conflict (pos i) (pos k) → val i ≠ m

private theorem exists_eligible (k : ℕ) : ∃ m, Eligible k m := by
  let bound := (Finset.range k).sup val
  refine ⟨bound+1, fun i hi _ h => ?_⟩
  have hle : val i ≤ bound := Finset.le_sup (f := val) (Finset.mem_range.mpr hi)
  omega

private theorem val_eq_sInf (k : ℕ) : val k = sInf {m | Eligible k m} := by
  unfold val
  rw [L, List.getD_append_right _ _ _ _ (by rw [length_L])]
  rw [length_L, Nat.sub_self]
  change sInf {m : ℕ | ∀ i < k, conflict (pos i) (pos k) → (L k).getD i 0 ≠ m} = _
  congr 1
  ext m
  change (∀ i < k, conflict (pos i) (pos k) → (L k).getD i 0 ≠ m) ↔ Eligible k m
  constructor
  · intro hm i hi hc
    simpa only [previous_value k i hi] using hm i hi hc
  · intro hm i hi hc
    simpa only [previous_value k i hi] using hm i hi hc

private theorem val_eligible (k : ℕ) : Eligible k (val k) := by
  rw [val_eq_sInf]
  exact Nat.sInf_mem (exists_eligible k)

private theorem earlier_of_lt (k n : ℕ) (hn : n < val k) :
    ∃ i < k, conflict (pos i) (pos k) ∧ val i = n := by
  by_contra hc
  push Not at hc
  have hle : val k ≤ n := by
    rw [val_eq_sInf]
    exact Nat.sInf_le (show n ∈ {m | Eligible k m} from hc)
  omega

def H1 : Prop := ∀ k : ℕ, ((step^[k] init).2.2.1) % 2 = 0 → 8 * (val k)^2 ≤ 25 * k

def H2 : Prop := ∀ k : ℕ, ((step^[k] init).2.2.1) % 2 = 1 → 8 * (val k)^2 ≤ 25 * k

theorem color_exists_by_square (n : ℕ) : ∃ k ≤ n^2, val k = n := by
  cases n with
  | zero =>
    refine ⟨0, by norm_num, ?_⟩
    rw [val_eq_sInf]
    apply Nat.eq_zero_of_le_zero
    exact Nat.sInf_le (show 0 ∈ {m | Eligible 0 m} from fun _ h => by omega)
  | succ h =>
    let f := fun i : Fin (h+2) => val (h*(h+1) + i.val)
    have hinj : Function.Injective f := by
      intro i j hij
      apply Fin.ext
      change val (h*(h+1)+i.val) = val (h*(h+1)+j.val) at hij
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact False.elim (val_eligible (h*(h+1)+j.val) _ (by omega)
          (collinear_run h _ _ (by omega) (by omega)) hij)
      · exact heq
      · exact False.elim (val_eligible (h*(h+1)+i.val) _ (by omega)
          (collinear_run h _ _ (by omega) (by omega)) hij.symm)
    obtain ⟨i, hi⟩ : ∃ i, h+1 ≤ f i := by
      by_contra hc
      push Not at hc
      let g := fun i : Fin (h+2) => (⟨f i, hc i⟩ : Fin (h+1))
      have hg : Function.Injective g := fun i j h => hinj (congrArg Fin.val h)
      have hcard := Fintype.card_le_of_injective g hg
      simp only [Fintype.card_fin] at hcard
      omega
    let k := h*(h+1) + i.val
    have hk : k ≤ (h+1)^2 := by
      have hh : h*(h+1) + (h+1) = (h+1)^2 := by ring
      rw [← hh]
      dsimp [k]
      omega
    change h + 1 ≤ val k at hi
    rcases eq_or_lt_of_le hi with he | hl
    · exact ⟨k, hk, he.symm⟩
    · obtain ⟨t, ht, _, hval⟩ := earlier_of_lt k (h+1) hl
      exact ⟨t, (Nat.le_of_lt ht).trans hk, hval⟩

theorem upper_bound (n : ℕ) : a n ≤ n^2 := by
  obtain ⟨k, hk, he⟩ := color_exists_by_square n
  exact (Nat.sInf_le (show k ∈ {i | val i = n} from he)).trans hk

theorem pointwise_lower_of_original_lower
    (h : ∀ n : ℕ, (32 / 100 : ℝ) * (n : ℝ) ^ 2 ≤ a n) (k : ℕ) :
    8 * (val k)^2 ≤ 25 * k := by
  have hk : a (val k) ≤ k := Nat.sInf_le (show k ∈ {i | val i = val k} from rfl)
  have hk' : (a (val k) : ℝ) ≤ k := by exact_mod_cast hk
  have hl : (8 : ℝ)*(val k : ℝ)^2 ≤ 25*(k : ℝ) := by linarith [h (val k)]
  exact_mod_cast hl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a324481.main := by
  intro h1 h2 n
  obtain ⟨k, _, he⟩ := color_exists_by_square n
  have heq : a n ∈ {i : ℕ | val i = n} := Nat.sInf_mem ⟨k, he⟩
  change val (a n) = n at heq
  have hor : ((step^[a n] init).2.2.1) % 2 = 0 ∨
      ((step^[a n] init).2.2.1) % 2 = 1 := by omega
  have hl : 8*n^2 ≤ 25*a n := by
    rcases hor with h | h
    · simpa only [heq] using h1 (a n) h
    · simpa only [heq] using h2 (a n) h
  constructor
  · have hl' : (8 : ℝ)*(n : ℝ)^2 ≤ 25*(a n : ℝ) := by exact_mod_cast hl
    linarith
  · exact_mod_cast upper_bound n

end OMA.R_oeis_a324481_R1
