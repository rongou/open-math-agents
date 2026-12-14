import OMAStatements.S_mo_478719

-- Credit: @bigdegenenergy
namespace OMA.R_mo_478719_R2

open scoped Cardinal
open OMA.S_mo_478719 (win guarantees)

/-- Sharp value with one observation on a countably infinite domain. -/
def H1 : Prop :=
  ∀ (X : Type), Cardinal.mk X = Cardinal.aleph 0 →
    IsLUB (guarantees X 1) (1 / 2 : ℝ)

/-- The complementary observation counts on countably infinite domains. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Type), n ≠ 1 → Cardinal.mk X = Cardinal.aleph 0 →
    IsLUB (guarantees X n) ((n : ℝ) / (n + 1))

/-- The uncountable alephs at arbitrary observation counts. -/
def H3 : Prop :=
  ∀ (k n : ℕ) (X : Type), 0 < k → Cardinal.mk X = Cardinal.aleph k →
    IsLUB (guarantees X n) (((n - k : ℕ) : ℝ) / (n + 1))

section

open Classical

/-- The enumeration prefix succeeds on at least one orientation of every
pair. The two orientations have the same mass under independent sampling. -/
private theorem prefix_guarantee {X : Type} (e : X ≃ ℕ) :
    (1 / 2 : ℝ) ∈ guarantees X 1 := by
  classical
  let g : List X → Finset X := fun l =>
    match l with
    | [] => ∅
    | x :: _ => (Finset.range (e x + 1)).map e.symm.toEmbedding
  refine ⟨g, ?_⟩
  intro s w hw htotal
  let A : X → X → ℝ := fun x y => if e y ≤ e x then w x * w y else 0
  have hwin : win s w g 1 [] = ∑ x ∈ s, ∑ y ∈ s, A x y := by
    simp only [win, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    have hmem : y ∈ g [x] ↔ e y ≤ e x := by
      simp [g, Finset.mem_map_equiv]
    by_cases h : e y ≤ e x <;> simp [A, h, hmem]
  have hswap : (∑ x ∈ s, ∑ y ∈ s, A y x) = ∑ x ∈ s, ∑ y ∈ s, A x y :=
    Finset.sum_comm
  have hpair : ∀ x ∈ s, ∀ y ∈ s, w x * w y ≤ A x y + A y x := by
    intro x hx y hy
    have hxy := mul_nonneg (hw x hx) (hw y hy)
    have hyx := mul_nonneg (hw y hy) (hw x hx)
    rcases le_total (e y) (e x) with h | h
    · have hnonneg : 0 ≤ A y x := by
        dsimp [A]
        split <;> positivity
      simpa only [A, if_pos h] using (le_add_of_nonneg_right hnonneg :
        w x * w y ≤ w x * w y + A y x)
    · by_cases h' : e y ≤ e x
      · simp only [A, if_pos h, if_pos h']
        linarith
      · simp [A, h, h', mul_comm]
  have hle : (∑ x ∈ s, ∑ y ∈ s, w x * w y) ≤
      ∑ x ∈ s, ∑ y ∈ s, (A x y + A y x) :=
    Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy => hpair x hx y hy))
  simp only [← Finset.mul_sum, htotal, mul_one, Finset.sum_add_distrib, hswap] at hle
  rw [hwin]
  linarith

/-- A new support point can avoid every earlier prediction. Thus enlarging
an `m`-point support adds at most `m+1` successful ordered pairs. -/
private theorem sparse_support {X : Type} [Infinite X] (g : List X → Finset X) (m : ℕ) :
    ∃ s : Finset X, s.card = m ∧
      (∑ x ∈ s, ∑ y ∈ s, (if y ∈ g [x] then (1 : ℝ) else 0)) ≤
        (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  classical
  let A : X → X → ℝ := fun x y => if y ∈ g [x] then 1 else 0
  change ∃ s : Finset X, s.card = m ∧
    (∑ x ∈ s, ∑ y ∈ s, A x y) ≤ (m : ℝ) * ((m : ℝ) + 1) / 2
  induction m with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨s, hs, hcount⟩ := ih
    obtain ⟨a, hfresh⟩ := Infinite.exists_notMem_finset (s ∪ s.biUnion (fun x => g [x]))
    have ha : a ∉ s := fun h => hfresh (Finset.mem_union.mpr (Or.inl h))
    have hrow : (∑ y ∈ insert a s, A a y) ≤ (m : ℝ) + 1 := calc
      _ ≤ ∑ _y ∈ insert a s, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro y _
        dsimp [A]
        split <;> norm_num
      _ = _ := by simp [Finset.card_insert_of_notMem ha, hs]
    have hold : (∑ x ∈ s, ∑ y ∈ insert a s, A x y) =
        ∑ x ∈ s, ∑ y ∈ s, A x y := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hmiss : a ∉ g [x] := fun h =>
        hfresh (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨x, hx, h⟩)))
      have hzero : A x a = 0 := if_neg hmiss
      rw [Finset.sum_insert ha, hzero, zero_add]
    refine ⟨insert a s, by simp [Finset.card_insert_of_notMem ha, hs], ?_⟩
    rw [Finset.sum_insert ha, hold, Nat.cast_succ]
    linarith only [add_le_add hrow hcount]

/-- Uniform laws on arbitrarily large sparse supports rule out every
one-observation guarantee strictly above one half. -/
private theorem one_observation_upper {X : Type} [Infinite X] :
    (1 / 2 : ℝ) ∈ upperBounds (guarantees X 1) := by
  classical
  intro p hp
  rcases hp with ⟨g, hg⟩
  by_contra! hlarge
  have hd : 0 < 2 * p - 1 := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (2 * p - 1))
  have hmpos : 0 < (m : ℝ) := lt_trans (by positivity) hm
  have hstrict : 1 < (m : ℝ) * (2 * p - 1) := (div_lt_iff₀ hd).mp hm
  obtain ⟨s, hs, hcount⟩ := sparse_support g m
  let c : ℝ := 1 / (m : ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hnorm : (∑ _x ∈ s, c) = 1 := by
    simp only [Finset.sum_const, nsmul_eq_mul, hs, c]
    field_simp [hmpos.ne']
  have hpwin := hg s (fun _ => c) (fun _ _ => hc) hnorm
  have hscale : win s (fun _ => c) g 1 [] = c * c *
      (∑ x ∈ s, ∑ y ∈ s, (if y ∈ g [x] then (1 : ℝ) else 0)) := by
    simp only [win, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    split <;> simp
  have hbound : win s (fun _ => c) g 1 [] ≤ ((m : ℝ) + 1) / (2 * (m : ℝ)) := by
    rw [hscale]
    calc
      _ ≤ c * c * ((m : ℝ) * ((m : ℝ) + 1) / 2) :=
        mul_le_mul_of_nonneg_left hcount (mul_nonneg hc hc)
      _ = ((m : ℝ) + 1) / (2 * (m : ℝ)) := by
        dsimp [c]
        field_simp [hmpos.ne']
  have hweak := (le_div_iff₀ (show 0 < 2 * (m : ℝ) by positivity)).mp (hpwin.trans hbound)
  linarith only [hweak, hstrict]

theorem countable_one_observation : H1 := by
  intro X hX
  have hmk : Cardinal.mk X = Cardinal.mk ℕ := by
    simpa only [Cardinal.mk_nat, Nat.cast_zero, Cardinal.aleph_zero] using hX
  obtain ⟨e⟩ := Cardinal.eq.mp hmk
  let _ : Infinite X := Infinite.of_surjective e e.surjective
  have hmem := prefix_guarantee e
  exact ⟨one_observation_upper, fun _ hub => hub hmem⟩

end

/-- Partition by cardinal index first, and then by observation count at index zero. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_478719.main := by
  intro h1 h2 h3 k n X hX
  by_cases hk : k = 0
  · subst k
    by_cases hn : n = 1
    · subst n
      norm_num
      exact h1 X hX
    · simpa only [Nat.sub_zero] using h2 n X hn hX
  · exact h3 k n X (Nat.pos_of_ne_zero hk) hX

end OMA.R_mo_478719_R2
