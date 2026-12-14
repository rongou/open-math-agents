import OMAStatements.S_mo_314495

-- Credit: @bigdegenenergy.

namespace OMA.R_mo_314495_R1

open OMA.S_mo_314495 (Orders valid cut count construction)
open OMA.S_mo_314495.General

/-- The exact two-order maximum is the number of nonempty intervals, plus the empty
set for ground sets of size at least two. Opposite orders attain it. The same orders
make every pair a rainbow. -/
def H1 : Prop :=
  (∀ (n : ℕ) (s : Orders 2 n), valid s → count s ≤ n.choose 2 + n + 1) ∧
  (∀ n : ℕ, 2 ≤ n →
    valid (scores (![Equiv.refl (Fin n), Fin.revPerm] : Templates 2 n)) ∧
    count (scores (![Equiv.refl (Fin n), Fin.revPerm] : Templates 2 n)) =
      n.choose 2 + n + 1) ∧
  (∀ m : ℕ, templateCount 2 m = m.choose 2) ∧ coefficient 2 = 1 / 2

/-- The separate sharp three-order result. -/
def H2 : Prop :=
  (∀ n : ℕ, valid (construction n) ∧
    18 * (n / 3).choose 3 ≤ count (construction n)) ∧
  (∀ (n : ℕ) (s : Orders 3 n), valid s →
    (count s : ℝ) ≤ (n : ℝ)^3 / 9 + 5 * (n : ℝ)^2) ∧
  coefficient 3 = 1 / 9

/-- Template approximation and the count upper bound outside the exact two-order case. -/
def H3 : Prop :=
  ∀ k : ℕ, 0 < k → k ≠ 2 →
    1 / (k : ℝ)^k ≤ coefficient k ∧
    (∀ m : ℕ, 0 < m →
      templateDensity k m ≤ coefficient k ∧
      coefficient k ≤ templateDensity k m + (k : ℝ)^2 / m) ∧
    (∀ (n : ℕ) (s : Orders k n), 0 < n → valid s →
      (count s : ℝ) ≤ coefficient k * (n : ℝ)^k +
        ((k : ℝ)^2 + 1) * (n : ℝ)^(k - 1))

/-- The block lower bound and convergence for the specified sequence of orders. -/
def H4 : Prop :=
  ∀ k : ℕ, 0 < k →
    (∀ (m n : ℕ) (hm : 0 < m), valid (blocks (bestTemplate k m) hm n) ∧
      templateCount k m * (n / m)^k ≤ count (blocks (bestTemplate k m) hm n)) ∧
    (∀ n, valid (asymptoticOrders k n)) ∧
    Filter.Tendsto (fun n : ℕ => (count (asymptoticOrders k n) : ℝ) / (n : ℝ)^k)
      Filter.atTop (nhds (coefficient k))

section TwoOrders

open scoped Classical

private lemma mem_cut {k n : ℕ} {s : Orders k n} {p : Fin k → Fin n} {x : Fin n} :
    x ∈ cut s p ↔ ∀ i, s i x ≤ s i (p i) := by
  simp [cut]

private lemma mem_rainbows {k n : ℕ} {s : Orders k n} {p : Fin k → Fin n} :
    p ∈ rainbows s ↔ Function.Injective p ∧ pivot s p := by
  classical
  simp [rainbows]

private lemma scores_valid {k n : ℕ} (t : Templates k n) : valid (scores t) := by
  intro i x y h
  apply (t i).injective
  apply Fin.ext
  have h' : ((t i x).val : ℤ) = ((t i y).val : ℤ) := h
  exact_mod_cast h'

/-- For a nonempty cut, move each threshold down to the maximum attained in the cut.
This gives its unique tuple of pivots under the injectivity assumption. -/
private lemma pivot_cut_count {k n : ℕ} (s : Orders k n) (hs : valid s) (i₀ : Fin k) :
    ((Finset.univ.image (cut s)).erase ∅).card =
      (Finset.univ.filter (pivot s)).card := by
  classical
  let P := Finset.univ.filter (pivot s)
  have hImage : P.image (cut s) = (Finset.univ.image (cut s)).erase ∅ := by
    ext X
    constructor
    · intro hX
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hX
      have hP : pivot s p := (Finset.mem_filter.mp hp).2
      have hm : p i₀ ∈ cut s p := mem_cut.mpr (fun i => hP i i₀)
      exact Finset.mem_erase.mpr
        ⟨Finset.ne_empty_of_mem hm, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩
    · intro hX
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hX
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hmem
      have hn : (cut s a).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      choose p hp hmax using fun i => Finset.exists_max_image (cut s a) (s i) hn
      have hP : pivot s p := fun i j => hmax i (p j) (hp j)
      refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, ?_⟩
      ext x
      simp only [mem_cut]
      exact ⟨fun hx i => (hx i).trans (mem_cut.mp (hp i) i), fun hx i =>
        hmax i x (mem_cut.mpr hx)⟩
  rw [← hImage]
  apply Finset.card_image_of_injOn
  intro p hp q hq heq
  have hP : pivot s p := (Finset.mem_filter.mp hp).2
  have hQ : pivot s q := (Finset.mem_filter.mp hq).2
  funext i
  apply hs i
  have hp' : p i ∈ cut s p := mem_cut.mpr (fun j => hP j i)
  have hq' : q i ∈ cut s q := mem_cut.mpr (fun j => hQ j i)
  exact le_antisymm (mem_cut.mp (heq ▸ hp') i) (mem_cut.mp (heq.symm ▸ hq') i)

private lemma injective_two_iff {α : Type*} (p : Fin 2 → α) :
    Function.Injective p ↔ p 0 ≠ p 1 := by
  constructor
  · intro h e
    exact (by decide : (0 : Fin 2) ≠ 1) (h e)
  · intro h i j e
    fin_cases i <;> fin_cases j
    · rfl
    · exact (h e).elim
    · exact (h e.symm).elim
    · rfl

private lemma two_nonempty_count {n : ℕ} (s : Orders 2 n) (hs : valid s) :
    ((Finset.univ.image (cut s)).erase ∅).card = (rainbows s).card + n := by
  classical
  rw [pivot_cut_count s hs 0]
  let P := Finset.univ.filter (pivot s)
  have hR : P.filter (Function.Injective : (Fin 2 → Fin n) → Prop) = rainbows s := by
    ext p
    simp [P, mem_rainbows, and_comm]
  have hD : (P.filter fun p => ¬Function.Injective p) =
      Finset.univ.image (fun x : Fin n => fun _ : Fin 2 => x) := by
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      injective_two_iff, not_not]
    constructor
    · rintro ⟨_, he⟩
      refine ⟨p 0, ?_⟩
      funext i
      fin_cases i
      · rfl
      · exact he
    · rintro ⟨x, rfl⟩
      exact ⟨fun _ _ => le_rfl, rfl⟩
  have hc : (Finset.univ.image (fun x : Fin n => fun _ : Fin 2 => x)).card = n := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro x y h
      exact congrFun h 0
  calc
    P.card = (P.filter Function.Injective).card + (P.filter fun p => ¬Function.Injective p).card :=
      (Finset.card_filter_add_card_filter_not (s := P) Function.Injective).symm
    _ = (rainbows s).card + n := by rw [hR, hD, hc]

/-- Forgetting the order of the two pivot indices is injective: the maximum of the
pair in each score recovers the corresponding pivot. -/
private lemma pair_inj {n : ℕ} (s : Orders 2 n) (hs : valid s) :
    Set.InjOn (fun p : Fin 2 → Fin n => ({p 0, p 1} : Finset (Fin n))) (rainbows s) := by
  intro p hp q hq e
  have hP := (mem_rainbows.mp hp).2
  have hQ := (mem_rainbows.mp hq).2
  have hle (a b : Fin 2 → Fin n) (hb : pivot s b)
      (h : ({a 0, a 1} : Finset (Fin n)) = {b 0, b 1}) (i : Fin 2) :
      s i (a i) ≤ s i (b i) := by
    have hm : a i ∈ ({a 0, a 1} : Finset (Fin n)) := by fin_cases i <;> simp
    rw [h] at hm
    rcases Finset.mem_insert.mp hm with e' | hm'
    · rw [e']; exact hb i 0
    · rw [Finset.mem_singleton.mp hm']; exact hb i 1
  funext i
  exact hs i (le_antisymm (hle p q hQ e i) (hle q p hP e.symm i))

private lemma pair_mem {n : ℕ} (s : Orders 2 n) {p : Fin 2 → Fin n}
    (hp : p ∈ rainbows s) : ({p 0, p 1} : Finset (Fin n)) ∈ Finset.univ.powersetCard 2 :=
  Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
    Finset.card_pair (injective_two_iff p |>.mp (mem_rainbows.mp hp).1)⟩

private lemma rainbow_two_le {n : ℕ} (s : Orders 2 n) (hs : valid s) :
    (rainbows s).card ≤ n.choose 2 := by
  have h := Finset.card_le_card_of_injOn (fun p : Fin 2 → Fin n => ({p 0, p 1} : Finset (Fin n)))
    (fun _ hp => pair_mem s hp) (pair_inj s hs)
  simpa [Finset.card_powersetCard] using h

private lemma opposite_mem_cut {n : ℕ} {p : Fin 2 → Fin n} {x : Fin n} :
    x ∈ cut (scores (![Equiv.refl (Fin n), Fin.revPerm] : Templates 2 n)) p ↔
      p 1 ≤ x ∧ x ≤ p 0 := by
  rw [mem_cut]
  have h₀ : ((x.val : ℤ) ≤ ((p 0).val : ℤ)) ↔ x ≤ p 0 := by
    exact Int.ofNat_le
  have h₁ : ((x.rev.val : ℤ) ≤ ((p 1).rev.val : ℤ)) ↔ p 1 ≤ x := by
    rw [Int.ofNat_le]
    change x.rev ≤ (p 1).rev ↔ p 1 ≤ x
    rw [Fin.rev_le_iff, Fin.rev_rev]
  constructor
  · intro h
    exact ⟨h₁.mp (h 1), h₀.mp (h 0)⟩
  · rintro ⟨hL, hU⟩ i
    fin_cases i
    · exact h₀.mpr hU
    · exact h₁.mpr hL

private lemma opposite_rainbows (n : ℕ) :
    (rainbows (scores (![Equiv.refl (Fin n), Fin.revPerm] : Templates 2 n))).card = n.choose 2 := by
  let t : Templates 2 n := ![Equiv.refl (Fin n), Fin.revPerm]
  let R := rainbows (scores t)
  let f := fun p : Fin 2 → Fin n => ({p 0, p 1} : Finset (Fin n))
  have hImage : R.image f = Finset.univ.powersetCard 2 := by
    ext X
    constructor
    · intro h
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      exact pair_mem (scores t) hp
    · intro h
      obtain ⟨x, y, hne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp h).2
      have hpair (a b : Fin n) (hab : a < b) : ![b, a] ∈ R := by
        apply mem_rainbows.mpr
        refine ⟨(injective_two_iff _).mpr hab.ne.symm, ?_⟩
        intro i j
        have hj : (![b, a] : Fin 2 → Fin n) j ∈ cut (scores t) ![b, a] := by
          apply opposite_mem_cut.mpr
          fin_cases j
          · exact ⟨hab.le, le_rfl⟩
          · exact ⟨le_rfl, hab.le⟩
        exact mem_cut.mp hj i
      rcases lt_or_gt_of_ne hne with hxy | hyx
      · refine Finset.mem_image.mpr ⟨![y, x], hpair x y hxy, ?_⟩
        change ({y, x} : Finset (Fin n)) = {x, y}
        exact Finset.pair_comm _ _
      · exact Finset.mem_image.mpr ⟨![x, y], hpair y x hyx, rfl⟩
  change R.card = _
  rw [← Finset.card_image_of_injOn (pair_inj (scores t) (scores_valid t)), hImage]
  simp [Finset.card_powersetCard]

private lemma opposite_empty {n : ℕ} (hn : 2 ≤ n) :
    ∅ ∈ Finset.univ.image (cut (scores (![Equiv.refl (Fin n), Fin.revPerm] : Templates 2 n))) := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a < b := by
    change (0 : ℕ) < 1
    decide
  refine Finset.mem_image.mpr ⟨![a, b], Finset.mem_univ _, ?_⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hl, hu⟩ := opposite_mem_cut.mp hx
  exact hab.not_ge (hl.trans hu)

private lemma two_template (m : ℕ) : templateCount 2 m = m.choose 2 := by
  let t : Templates 2 m := ![Equiv.refl (Fin m), Fin.revPerm]
  apply le_antisymm
  · exact Finset.sup_le (fun u _ => rainbow_two_le (scores u) (scores_valid u))
  · rw [← opposite_rainbows m]
    exact Finset.le_sup (f := fun u : Templates 2 m => (rainbows (scores u)).card)
      (Finset.mem_univ t)

private lemma density_two_formula (ht : ∀ m, templateCount 2 m = m.choose 2) {m : ℕ}
    (hm : 0 < m) : templateDensity 2 m = 1 / 2 - (1 / (m : ℝ)) / 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [templateDensity, ht, Nat.cast_choose_two]
  field_simp

private lemma two_coefficient : coefficient 2 = 1 / 2 := by
  unfold coefficient
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt (Set.range_nonempty _)
  · rintro _ ⟨m, rfl⟩
    by_cases hm : 0 < m
    · rw [density_two_formula two_template hm]
      exact sub_le_self _ (by positivity)
    · have he : m = 0 := by omega
      subst m
      norm_num [templateDensity]
  · intro w hw
    have hp : 0 < (1 / 2 : ℝ) - w := sub_pos.mpr hw
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hp
    refine ⟨templateDensity 2 (m + 1), ⟨m + 1, rfl⟩, ?_⟩
    rw [density_two_formula two_template (Nat.succ_pos _), Nat.cast_succ]
    have hnonneg : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    linarith

/-- The only hypothesis proved here: the exact two-order case. -/
theorem two_order_case : H1 := by
  refine ⟨?_, ?_, two_template, two_coefficient⟩
  · intro n s hs
    let C := Finset.univ.image (cut s)
    have hc : (C.erase ∅).card = (rainbows s).card + n := two_nonempty_count s hs
    have he : C.card ≤ (C.erase ∅).card + 1 := by
      by_cases h : ∅ ∈ C
      · exact (Finset.card_erase_add_one h).ge
      · rw [Finset.erase_eq_of_notMem h]; omega
    have hR := rainbow_two_le s hs
    unfold count
    change C.card ≤ _
    omega
  · intro n hn
    let t : Templates 2 n := ![Equiv.refl (Fin n), Fin.revPerm]
    have hs := scores_valid t
    refine ⟨hs, ?_⟩
    unfold count
    rw [← Finset.card_erase_add_one (opposite_empty hn), two_nonempty_count _ hs, opposite_rainbows]

end TwoOrders

-- In the combination proof the exact two-order formulas supply both the template
-- estimates and the finite count bound; all other cases come from the stated remainder.
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_314495.main := by
  intro h₁ h₂ h₃ h₄
  obtain ⟨hUpper, _, hTemplate, hCoeff⟩ := h₁
  obtain ⟨hConstruction, hThree, hThreeCoeff⟩ := h₂
  refine ⟨⟨hConstruction, hThree⟩, hThreeCoeff, ?_⟩
  intro k hk
  obtain ⟨hBlock, hValid, hLimit⟩ := h₄ k hk
  by_cases he : k = 2
  · subst k
    refine ⟨?_, ?_, ?_, hBlock, hValid, hLimit⟩
    · rw [hCoeff]
      norm_num
    · intro m hm
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      rw [hCoeff, density_two_formula hTemplate hm]
      constructor
      · exact sub_le_self _ (by positivity)
      · rw [show ((2 : ℕ) : ℝ)^2 = 4 by norm_num]
        have h : (1 : ℝ) / m ≤ 4 / m := div_le_div_of_nonneg_right (by norm_num) hm'.le
        have h' : (0 : ℝ) ≤ 1 / m := by positivity
        linarith only [h, h']
    · intro n s hn hs
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hc : (count s : ℝ) ≤ (n.choose 2 : ℝ) + n + 1 := by exact_mod_cast hUpper n s hs
      rw [Nat.cast_choose_two] at hc
      rw [hCoeff]
      norm_num
      nlinarith
  · obtain ⟨hLower, hApprox, hCount⟩ := h₃ k hk he
    exact ⟨hLower, hApprox, hCount, hBlock, hValid, hLimit⟩

end OMA.R_mo_314495_R1
