import OMAReductions.R_oeis_a086642_R1

-- Step oeis-a086642.R1.H2 of reduction oeis-a086642.R1.
-- The body below is the ACCEPTED root proof proofs/oeis-a086642.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_oeis_a086642, which the reduction imports); and its final theorem is renamed (OMA.solution -> oma_root_main_oeis_a086642).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

noncomputable section
open scoped Classical
namespace OMA.S_oeis_a086642.Comb
open Equiv

variable {n : ℕ}

/-- cycle type including fixed points (a partition of `n`) -/
def parts {α : Type} [Fintype α] [DecidableEq α] (x : Perm α) : Multiset ℕ := x.partition.parts

/-- number of cycles including fixed points -/
def cyc (x : Perm (Fin n)) : ℕ := Multiset.card (parts x)

/-- size of the orbit of `a` under `σ` -/
def sz (σ : Perm (Fin n)) (a : Fin n) : ℕ := Function.minimalPeriod σ a

/-! ### K : the pointed core -/

/-! #### basic facts about `sz` -/

theorem sz_pos (σ : Perm (Fin n)) (a : Fin n) : 0 < sz σ a := by
  have h : Function.IsPeriodicPt σ (orderOf σ) a := by
    show (σ ^ orderOf σ) a = a
    rw [pow_orderOf_eq_one, Perm.one_apply]
  exact Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos σ) h

theorem pow_sz_apply (σ : Perm (Fin n)) (a : Fin n) : (σ ^ sz σ a) a = a :=
  Function.iterate_minimalPeriod (f := σ) (x := a)

theorem sz_eq_one_iff (σ : Perm (Fin n)) (a : Fin n) : sz σ a = 1 ↔ σ a = a :=
  Function.minimalPeriod_eq_one_iff_isFixedPt

/-- the points `σ^j a`, `j < sz σ a`, are pairwise distinct -/
theorem pow_inj_of_lt_sz {σ : Perm (Fin n)} {a : Fin n} {i j : ℕ} (hi : i < sz σ a)
    (hj : j < sz σ a) (h : (σ ^ i) a = (σ ^ j) a) : i = j :=
  (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (f := σ) (x := a) hi hj).1 h

theorem pow_ne_self_of_lt_sz {σ : Perm (Fin n)} {a : Fin n} {j : ℕ} (hj0 : 0 < j)
    (hj : j < sz σ a) : (σ ^ j) a ≠ a := by
  intro h
  have h' : (σ ^ j) a = (σ ^ 0) a := by rw [h, pow_zero, Perm.one_apply]
  have := pow_inj_of_lt_sz hj (sz_pos σ a) h'
  omega

theorem sameCycle_pow (σ : Perm (Fin n)) (a : Fin n) (j : ℕ) : σ.SameCycle a ((σ ^ j) a) :=
  ⟨(j : ℤ), by rw [zpow_natCast]⟩

/-- the orbit of `a` is `{σ^j a | j < sz σ a}` -/
theorem sameCycle_iff_pow {σ : Perm (Fin n)} {a u : Fin n} :
    σ.SameCycle a u ↔ ∃ j, j < sz σ a ∧ (σ ^ j) a = u := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
    refine ⟨i % sz σ a, Nat.mod_lt _ (sz_pos σ a), ?_⟩
    have h2 := Function.iterate_mod_minimalPeriod_eq (f := σ) (x := a) (n := i)
    rw [← hi]
    exact h2
  · rintro ⟨j, -, rfl⟩
    exact sameCycle_pow σ a j

theorem sameCycle_iff_exists_pow {σ : Perm (Fin n)} {a u : Fin n} :
    σ.SameCycle a u ↔ ∃ j : ℕ, (σ ^ j) a = u := by
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ := sameCycle_iff_pow.1 h
    exact ⟨j, hj⟩
  · rintro ⟨j, rfl⟩
    exact sameCycle_pow σ a j

theorem sz_eq_of_sameCycle {σ : Perm (Fin n)} {a b : Fin n} (h : σ.SameCycle a b) :
    sz σ a = sz σ b := by
  obtain ⟨j, -, rfl⟩ := sameCycle_iff_pow.1 h
  exact (Function.minimalPeriod_apply_iterate (f := σ) (x := a)
    (Function.minimalPeriod_pos_iff_mem_periodicPts.1 (sz_pos σ a)) j).symm

/-- the orbit of `a` has `sz σ a` points -/
theorem card_sameCycle (σ : Perm (Fin n)) (a : Fin n) :
    (Finset.univ.filter fun u => σ.SameCycle a u).card = sz σ a := by
  have h : (Finset.univ.filter fun u => σ.SameCycle a u) =
      (Finset.range (sz σ a)).image (fun j => (σ ^ j) a) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    exact sameCycle_iff_pow
  rw [h, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  exact pow_inj_of_lt_sz (Finset.mem_range.1 (Finset.mem_coe.1 hi))
    (Finset.mem_range.1 (Finset.mem_coe.1 hj)) hij

/-- two permutations with the same iterates at `u` have the same orbit size at `u` -/
theorem sz_congr {ρ σ : Perm (Fin n)} {u : Fin n} (h : ∀ j : ℕ, (ρ ^ j) u = (σ ^ j) u) :
    sz ρ u = sz σ u := by
  apply le_antisymm
  · refine Function.IsPeriodicPt.minimalPeriod_le (sz_pos σ u) ?_
    show (ρ ^ sz σ u) u = u
    rw [h, pow_sz_apply]
  · refine Function.IsPeriodicPt.minimalPeriod_le (sz_pos ρ u) ?_
    show (σ ^ sz ρ u) u = u
    rw [← h, pow_sz_apply]

theorem sameCycle_congr {ρ σ : Perm (Fin n)} {u : Fin n} (h : ∀ j : ℕ, (ρ ^ j) u = (σ ^ j) u)
    (v : Fin n) : ρ.SameCycle u v ↔ σ.SameCycle u v := by
  rw [sameCycle_iff_exists_pow, sameCycle_iff_exists_pow]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, by rw [← h, hj]⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, by rw [h, hj]⟩

/-- traversal: if `ρ` walks through `f 0 = x, f 1, ..., f (N-1)` and then returns to `x`,
and no `f j` with `0 < j < N` is `x`, then the orbit of `x` under `ρ` has `N` points and
`ρ^j x = f j` for `j < N`. -/
theorem trav (ρ : Perm (Fin n)) (x : Fin n) (N : ℕ) (f : ℕ → Fin n) (hN : 0 < N)
    (h0 : f 0 = x) (hstep : ∀ j, j + 1 < N → ρ (f j) = f (j + 1))
    (hlast : ρ (f (N - 1)) = x) (hne : ∀ j, 0 < j → j < N → f j ≠ x) :
    (∀ j, j < N → (ρ ^ j) x = f j) ∧ sz ρ x = N := by
  have hpow : ∀ j, j < N → (ρ ^ j) x = f j := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [pow_zero, Perm.one_apply, h0]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega), hstep j hj]
  have hN' : (ρ ^ N) x = x := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [pow_succ', Perm.mul_apply, hpow M (by omega)]
    exact hlast
  refine ⟨hpow, le_antisymm ?_ ?_⟩
  · exact Function.IsPeriodicPt.minimalPeriod_le hN hN'
  · by_contra hlt
    have hlt' : sz ρ x < N := by omega
    exact hne _ (sz_pos ρ x) hlt' ((hpow _ hlt').symm.trans (pow_sz_apply ρ x))

theorem swap_mul_apply_pow (σ : Perm (Fin n)) (a b x : Fin n) (j : ℕ) :
    (swap a b * σ) ((σ ^ j) x) = swap a b ((σ ^ (j + 1)) x) := by
  rw [Perm.mul_apply, ← Perm.mul_apply σ, ← pow_succ']

/-! #### K0 : cycle type versus orbit sizes -/

theorem K_parts_pos {σ : Perm (Fin n)} {m : ℕ} (h : m ∈ parts σ) : 0 < m :=
  σ.partition.parts_pos h

theorem card_support_cycleOf_eq_sz {σ : Perm (Fin n)} {u : Fin n} (hu : u ∈ σ.support) :
    (σ.cycleOf u).support.card = sz σ u := by
  rw [← card_sameCycle]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Equiv.Perm.mem_support_cycleOf_iff]
  exact and_iff_left hu

theorem K0_aux (σ : Perm (Fin n)) (m : ℕ) :
    m * σ.cycleType.count m = (σ.support.filter fun u => sz σ u = m).card := by
  rw [Equiv.Perm.cycleType_def, Multiset.count_map]
  have hT : Multiset.card
      (Multiset.filter (fun c => m = (Finset.card ∘ Equiv.Perm.support) c) σ.cycleFactorsFinset.1)
      = (σ.cycleFactorsFinset.filter fun c : Perm (Fin n) => m = c.support.card).card := rfl
  rw [hT]
  have hmaps : ((σ.support.filter fun u => sz σ u = m : Finset (Fin n)) : Set (Fin n)).MapsTo
      (fun u => σ.cycleOf u)
      (σ.cycleFactorsFinset.filter fun c : Perm (Fin n) => m = c.support.card) := by
    intro u hu
    have hu' := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨?_, ?_⟩)
    · exact Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.2 hu'.1
    · rw [card_support_cycleOf_eq_sz hu'.1]
      exact hu'.2.symm
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ c ∈ σ.cycleFactorsFinset.filter fun c : Perm (Fin n) => m = c.support.card,
      ((σ.support.filter fun u => sz σ u = m).filter fun u => σ.cycleOf u = c).card = m := by
    intro c hc
    have hc' := Finset.mem_filter.1 hc
    have hE : ((σ.support.filter fun u => sz σ u = m).filter fun u => σ.cycleOf u = c)
        = c.support := by
      ext u
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hu, -⟩, rfl⟩
        exact Equiv.Perm.mem_support_cycleOf_iff.2 ⟨Equiv.Perm.SameCycle.refl _ _, hu⟩
      · intro hu
        have hcu : c = σ.cycleOf u := Equiv.Perm.cycle_is_cycleOf hu hc'.1
        have hus : u ∈ σ.support :=
          Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.1 (hcu ▸ hc'.1)
        refine ⟨⟨hus, ?_⟩, hcu.symm⟩
        rw [← card_support_cycleOf_eq_sz hus, ← hcu]
        exact hc'.2.symm
    rw [hE]
    exact hc'.2.symm
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

theorem K0 (σ : Perm (Fin n)) (m : ℕ) :
    m * (parts σ).count m = (Finset.univ.filter fun u => sz σ u = m).card := by
  unfold parts
  rw [Equiv.Perm.parts_partition, Multiset.count_add, Multiset.count_replicate, mul_add, K0_aux]
  by_cases hm : m = 1
  · subst hm
    have h1 : (σ.support.filter fun u => sz σ u = 1) = ∅ := by
      ext u
      simp [sz_eq_one_iff]
    have h2 : (Finset.univ.filter fun u => sz σ u = 1) = σ.supportᶜ := by
      ext u
      simp [sz_eq_one_iff]
    rw [h1, h2, Finset.card_compl]
    simp
  · rw [if_neg (Ne.symm hm), mul_zero, add_zero]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro h
    rw [Equiv.Perm.mem_support]
    intro hu
    exact hm (h.symm.trans ((sz_eq_one_iff σ u).2 hu))

theorem sz_mem_parts (σ : Perm (Fin n)) (a : Fin n) : sz σ a ∈ parts σ := by
  rw [← Multiset.count_pos]
  have h := K0 σ (sz σ a)
  have hpos : 0 < (Finset.univ.filter fun u => sz σ u = sz σ a).card :=
    Finset.card_pos.2 ⟨a, by simp⟩
  rw [← h] at hpos
  exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hpos; exact lt_irrefl _ hpos)

theorem exists_sz_of_mem_parts {σ : Perm (Fin n)} {m : ℕ} (h : m ∈ parts σ) :
    ∃ a, sz σ a = m := by
  have hm := K_parts_pos h
  have hc := Multiset.count_pos.2 h
  have hpos : 0 < (Finset.univ.filter fun u => sz σ u = m).card := by
    rw [← K0]
    exact Nat.mul_pos hm hc
  obtain ⟨a, ha⟩ := Finset.card_pos.1 hpos
  exact ⟨a, (Finset.mem_filter.1 ha).2⟩

/-- two different orbits of the same size when the size has multiplicity at least two -/
theorem exists_two_of_count {σ : Perm (Fin n)} {m : ℕ} (h : 2 ≤ (parts σ).count m) :
    ∃ a b, ¬ σ.SameCycle a b ∧ sz σ a = m ∧ sz σ b = m := by
  have hmem : m ∈ parts σ := Multiset.count_pos.1 (by omega)
  have hm := K_parts_pos hmem
  obtain ⟨a, ha⟩ := exists_sz_of_mem_parts hmem
  have hK := K0 σ m
  have h2 : m * 2 ≤ m * (parts σ).count m := Nat.mul_le_mul_left m h
  have hlt : (Finset.univ.filter fun u => σ.SameCycle a u).card <
      (Finset.univ.filter fun u => sz σ u = m).card := by
    rw [card_sameCycle, ha, ← hK]
    omega
  obtain ⟨b, hb1, hb2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨a, b, ?_, ha, (Finset.mem_filter.1 hb1).2⟩
  intro hab
  exact hb2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩)

/-! #### merging two orbits -/

theorem merge_core (σ : Perm (Fin n)) {a b : Fin n} (h : ¬ σ.SameCycle a b) :
    (∀ j, j < sz σ a + sz σ b → ((swap a b * σ) ^ j) a =
        if j < sz σ a then (σ ^ j) a else (σ ^ (j - sz σ a)) b) ∧
      sz (swap a b * σ) a = sz σ a + sz σ b := by
  have hp := sz_pos σ a
  have hq := sz_pos σ b
  have hab : ∀ i : ℕ, (σ ^ i) a ≠ b := fun i e => h (e ▸ sameCycle_pow σ a i)
  have hba : ∀ i : ℕ, (σ ^ i) b ≠ a := fun i e => h (e ▸ sameCycle_pow σ b i).symm
  refine trav (swap a b * σ) a (sz σ a + sz σ b)
    (fun j => if j < sz σ a then (σ ^ j) a else (σ ^ (j - sz σ a)) b) (by omega) ?_ ?_ ?_ ?_
  · show (if 0 < sz σ a then (σ ^ 0) a else (σ ^ (0 - sz σ a)) b) = a
    rw [if_pos hp, pow_zero, Perm.one_apply]
  · intro j hj
    show (swap a b * σ) (if j < sz σ a then (σ ^ j) a else (σ ^ (j - sz σ a)) b) =
      if j + 1 < sz σ a then (σ ^ (j + 1)) a else (σ ^ (j + 1 - sz σ a)) b
    by_cases h1 : j + 1 < sz σ a
    · rw [if_pos (by omega), if_pos h1, swap_mul_apply_pow]
      exact Equiv.swap_apply_of_ne_of_ne (pow_ne_self_of_lt_sz (by omega) h1) (hab _)
    · by_cases h2 : j + 1 = sz σ a
      · rw [if_pos (by omega), if_neg h1, swap_mul_apply_pow, h2, pow_sz_apply,
          Equiv.swap_apply_left, Nat.sub_self, pow_zero, Perm.one_apply]
      · rw [if_neg (by omega), if_neg h1, swap_mul_apply_pow]
        have e : j + 1 - sz σ a = j - sz σ a + 1 := by omega
        rw [e]
        exact Equiv.swap_apply_of_ne_of_ne (hba _)
          (pow_ne_self_of_lt_sz (by omega) (by omega))
  · show (swap a b * σ) (if sz σ a + sz σ b - 1 < sz σ a then (σ ^ (sz σ a + sz σ b - 1)) a
        else (σ ^ (sz σ a + sz σ b - 1 - sz σ a)) b) = a
    rw [if_neg (by omega), swap_mul_apply_pow]
    have e : sz σ a + sz σ b - 1 - sz σ a + 1 = sz σ b := by omega
    rw [e, pow_sz_apply, Equiv.swap_apply_right]
  · intro j hj0 hj
    show (if j < sz σ a then (σ ^ j) a else (σ ^ (j - sz σ a)) b) ≠ a
    by_cases h1 : j < sz σ a
    · rw [if_pos h1]
      exact pow_ne_self_of_lt_sz hj0 h1
    · rw [if_neg h1]
      exact hba _

theorem merge_orbit (σ : Perm (Fin n)) {a b : Fin n} (h : ¬ σ.SameCycle a b) (u : Fin n) :
    (swap a b * σ).SameCycle a u ↔ (σ.SameCycle a u ∨ σ.SameCycle b u) := by
  obtain ⟨hpow, hsz⟩ := merge_core σ h
  constructor
  · intro hu
    obtain ⟨j, hj, rfl⟩ := sameCycle_iff_pow.1 hu
    rw [hsz] at hj
    rw [hpow j hj]
    by_cases h1 : j < sz σ a
    · rw [if_pos h1]
      exact Or.inl (sameCycle_pow σ a j)
    · rw [if_neg h1]
      exact Or.inr (sameCycle_pow σ b _)
  · rintro (hu | hu)
    · obtain ⟨j, hj, rfl⟩ := sameCycle_iff_pow.1 hu
      have e := hpow j (by omega)
      rw [if_pos hj] at e
      rw [← e]
      exact sameCycle_pow _ a j
    · obtain ⟨j, hj, rfl⟩ := sameCycle_iff_pow.1 hu
      have e := hpow (sz σ a + j) (by omega)
      rw [if_neg (by omega), Nat.add_sub_cancel_left] at e
      rw [← e]
      exact sameCycle_pow _ a _

theorem merge_out (σ : Perm (Fin n)) {a b : Fin n} (u : Fin n)
    (hu : ¬ (σ.SameCycle a u ∨ σ.SameCycle b u)) (j : ℕ) :
    ((swap a b * σ) ^ j) u = (σ ^ j) u := by
  induction j with
  | zero => rw [pow_zero, pow_zero]
  | succ j ih =>
    rw [pow_succ', Perm.mul_apply, ih, swap_mul_apply_pow]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro e
      exact hu (Or.inl (e ▸ sameCycle_pow σ u (j + 1)).symm)
    · intro e
      exact hu (Or.inr (e ▸ sameCycle_pow σ u (j + 1)).symm)

theorem card_three (σ : Perm (Fin n)) {a b : Fin n} (h : ¬ σ.SameCycle a b) (P : Fin n → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun u => P u).card =
      (Finset.univ.filter fun u => σ.SameCycle a u ∧ P u).card +
      (Finset.univ.filter fun u => σ.SameCycle b u ∧ P u).card +
      (Finset.univ.filter fun u => ¬ (σ.SameCycle a u ∨ σ.SameCycle b u) ∧ P u).card := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hA : σ.SameCycle a u
  · have hB : ¬ σ.SameCycle b u := fun hB => h (hA.trans hB.symm)
    by_cases hP : P u <;> simp [hA, hB, hP]
  · by_cases hB : σ.SameCycle b u <;> by_cases hP : P u <;> simp [hA, hB, hP]

theorem card_orbit_const (σ : Perm (Fin n)) (c : Fin n) (g : Fin n → ℕ) (c' m : ℕ)
    (hg : ∀ u, σ.SameCycle c u → g u = c') :
    (Finset.univ.filter fun u => σ.SameCycle c u ∧ g u = m).card =
      if c' = m then sz σ c else 0 := by
  split_ifs with hm
  · rw [← card_sameCycle]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.1, fun h => ⟨h, (hg u h).trans hm⟩⟩
  · rw [Finset.card_eq_zero]
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨h1, h2⟩
    exact hm ((hg u h1).symm.trans h2)

/-- left multiplication by a swap joining two different orbits -/
theorem K_merge (σ : Perm (Fin n)) {a b : Fin n} (h : ¬ σ.SameCycle a b) :
    (∀ u v, (swap a b * σ).SameCycle u v ↔
        σ.SameCycle u v ∨
          ((σ.SameCycle a u ∨ σ.SameCycle b u) ∧ (σ.SameCycle a v ∨ σ.SameCycle b v))) ∧
    (∀ u, sz (swap a b * σ) u =
        if σ.SameCycle a u ∨ σ.SameCycle b u then sz σ a + sz σ b else sz σ u) ∧
    parts (swap a b * σ) + {sz σ a, sz σ b} = parts σ + {sz σ a + sz σ b} := by
  have hcore := merge_core σ h
  have horb := merge_orbit σ h
  have hi : ∀ u v, (swap a b * σ).SameCycle u v ↔
        σ.SameCycle u v ∨
          ((σ.SameCycle a u ∨ σ.SameCycle b u) ∧ (σ.SameCycle a v ∨ σ.SameCycle b v)) := by
    intro u v
    by_cases hu : σ.SameCycle a u ∨ σ.SameCycle b u
    · have h1 : (swap a b * σ).SameCycle a u := (horb u).2 hu
      have h2 : (swap a b * σ).SameCycle u v ↔ (swap a b * σ).SameCycle a v :=
        ⟨fun x => h1.trans x, fun x => h1.symm.trans x⟩
      rw [h2, horb v]
      constructor
      · exact fun hv => Or.inr ⟨hu, hv⟩
      · rintro (huv | ⟨-, hv⟩)
        · exact hu.imp (fun x => x.trans huv) (fun x => x.trans huv)
        · exact hv
    · rw [sameCycle_congr (merge_out σ u hu) v]
      exact ⟨Or.inl, fun x => x.elim id (fun y => absurd y.1 hu)⟩
  have hii : ∀ u, sz (swap a b * σ) u =
        if σ.SameCycle a u ∨ σ.SameCycle b u then sz σ a + sz σ b else sz σ u := by
    intro u
    split_ifs with hu
    · rw [← sz_eq_of_sameCycle ((horb u).2 hu)]
      exact hcore.2
    · exact sz_congr (merge_out σ u hu)
  refine ⟨hi, hii, ?_⟩
  have hp := sz_pos σ a
  have hq := sz_pos σ b
  ext m
  have hc1 : Multiset.count m ({sz σ a, sz σ b} : Multiset ℕ) =
      (if m = sz σ a then 1 else 0) + (if m = sz σ b then 1 else 0) := by
    rw [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, add_comm]
  rw [Multiset.count_add, Multiset.count_add, hc1, Multiset.count_singleton]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have z1 : Multiset.count 0 (parts (swap a b * σ)) = 0 :=
      Multiset.count_eq_zero_of_notMem (fun hmem => lt_irrefl _ (K_parts_pos hmem))
    have z2 : Multiset.count 0 (parts σ) = 0 :=
      Multiset.count_eq_zero_of_notMem (fun hmem => lt_irrefl _ (K_parts_pos hmem))
    rw [z1, z2, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · apply Nat.eq_of_mul_eq_mul_left hm
    have hρ := K0 (swap a b * σ) m
    have hσ := K0 σ m
    rw [card_three σ h (fun u => sz (swap a b * σ) u = m),
      card_orbit_const σ a (fun u => sz (swap a b * σ) u) (sz σ a + sz σ b) m
        (fun u hu => by rw [hii u, if_pos (Or.inl hu)]),
      card_orbit_const σ b (fun u => sz (swap a b * σ) u) (sz σ a + sz σ b) m
        (fun u hu => by rw [hii u, if_pos (Or.inr hu)])] at hρ
    rw [card_three σ h (fun u => sz σ u = m),
      card_orbit_const σ a (fun u => sz σ u) (sz σ a) m
        (fun u hu => (sz_eq_of_sameCycle hu).symm),
      card_orbit_const σ b (fun u => sz σ u) (sz σ b) m
        (fun u hu => (sz_eq_of_sameCycle hu).symm)] at hσ
    have hR : (Finset.univ.filter fun u => ¬ (σ.SameCycle a u ∨ σ.SameCycle b u) ∧
          sz (swap a b * σ) u = m).card =
        (Finset.univ.filter fun u => ¬ (σ.SameCycle a u ∨ σ.SameCycle b u) ∧
          sz σ u = m).card := by
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [← h2, hii u, if_neg h1]⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [hii u, if_neg h1, h2]⟩
    rw [hR] at hρ
    rw [mul_add m (Multiset.count m (parts (swap a b * σ))),
      mul_add m (Multiset.count m (parts σ)), hρ, hσ]
    simp only [mul_add, mul_ite, mul_one, mul_zero]
    split_ifs <;> omega

/-! #### splitting an orbit -/

theorem split_core (σ : Perm (Fin n)) (a : Fin n) {k : ℕ} (hk : 0 < k) (hk' : k < sz σ a) :
    (∀ j, j < k → ((swap a ((σ ^ k) a) * σ) ^ j) a = (σ ^ j) a) ∧
      sz (swap a ((σ ^ k) a) * σ) a = k := by
  refine trav (swap a ((σ ^ k) a) * σ) a k (fun j => (σ ^ j) a) hk ?_ ?_ ?_ ?_
  · show (σ ^ 0) a = a
    rw [pow_zero, Perm.one_apply]
  · intro j hj
    show (swap a ((σ ^ k) a) * σ) ((σ ^ j) a) = (σ ^ (j + 1)) a
    rw [swap_mul_apply_pow]
    apply Equiv.swap_apply_of_ne_of_ne
    · exact pow_ne_self_of_lt_sz (by omega) (by omega)
    · intro e
      have := pow_inj_of_lt_sz (by omega) hk' e
      omega
  · show (swap a ((σ ^ k) a) * σ) ((σ ^ (k - 1)) a) = a
    rw [swap_mul_apply_pow, Nat.sub_add_cancel hk, Equiv.swap_apply_right]
  · intro j hj0 hj
    exact pow_ne_self_of_lt_sz hj0 (by omega)

/-- left multiplication by a swap of two points of the same orbit separates them -/
theorem K_split (σ : Perm (Fin n)) {a b : Fin n} (hab : a ≠ b) (h : σ.SameCycle a b) :
    ¬ (swap a b * σ).SameCycle a b := by
  obtain ⟨k, hk', rfl⟩ := sameCycle_iff_pow.1 h
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      exact absurd (by rw [pow_zero, Perm.one_apply]) hab
    · exact h0
  obtain ⟨hpow, hsz⟩ := split_core σ a hk hk'
  intro hs
  obtain ⟨j, hj, hjb⟩ := sameCycle_iff_pow.1 hs
  rw [hsz] at hj
  rw [hpow j hj] at hjb
  have := pow_inj_of_lt_sz (by omega) hk' hjb
  omega

/-- the cut can be placed anywhere -/
theorem K_split_sz (σ : Perm (Fin n)) (a : Fin n) {k : ℕ} (hk : 0 < k) (hk' : k < sz σ a) :
    (σ ^ k) a ≠ a ∧ σ.SameCycle a ((σ ^ k) a) ∧ sz (swap a ((σ ^ k) a) * σ) a = k :=
  ⟨pow_ne_self_of_lt_sz hk hk', sameCycle_pow σ a k, (split_core σ a hk hk').2⟩

/-! ### swap length -/

def SwapLen (k : ℕ) (y : Perm (Fin n)) : Prop :=
  ∃ l : List (Perm (Fin n)), (∀ τ ∈ l, τ.IsSwap) ∧ l.length = k ∧ l.prod = y

theorem SwapLen.one : SwapLen 0 (1 : Perm (Fin n)) :=
  ⟨[], by simp, rfl, rfl⟩

theorem SwapLen.of_isSwap {τ : Perm (Fin n)} (h : τ.IsSwap) : SwapLen 1 τ :=
  ⟨[τ], by simpa using h, rfl, by simp⟩

theorem SwapLen.mul {i j : ℕ} {y y' : Perm (Fin n)} (h : SwapLen i y) (h' : SwapLen j y') :
    SwapLen (i + j) (y * y') := by
  obtain ⟨l, hl, rfl, rfl⟩ := h
  obtain ⟨l', hl', rfl, rfl⟩ := h'
  refine ⟨l ++ l', ?_, by simp, by simp⟩
  intro τ hτ
  rcases List.mem_append.mp hτ with h | h
  · exact hl τ h
  · exact hl' τ h

theorem SwapLen.inv {k : ℕ} {y : Perm (Fin n)} (h : SwapLen k y) : SwapLen k y⁻¹ := by
  obtain ⟨l, hl, rfl, rfl⟩ := h
  refine ⟨(l.map fun x => x⁻¹).reverse, ?_, by simp, (List.prod_inv_reverse l).symm⟩
  intro τ hτ
  rw [List.mem_reverse, List.mem_map] at hτ
  obtain ⟨τ', hτ', rfl⟩ := hτ
  obtain ⟨x, y, hxy, rfl⟩ := hl τ' hτ'
  exact ⟨x, y, hxy, swap_inv x y⟩

theorem SwapLen.of_isConj {k : ℕ} {y y' : Perm (Fin n)} (h : SwapLen k y) (hc : IsConj y y') :
    SwapLen k y' := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp hc
  obtain ⟨l, hl, rfl, rfl⟩ := h
  refine ⟨l.map (MulAut.conj c), ?_, by simp, ?_⟩
  · intro τ hτ
    rw [List.mem_map] at hτ
    obtain ⟨τ', hτ', rfl⟩ := hτ
    obtain ⟨x, y, hxy, rfl⟩ := hl τ' hτ'
    refine ⟨c x, c y, fun h => hxy (c.injective h), ?_⟩
    rw [MulAut.conj_apply, swap_apply_apply]
  · rw [List.prod_hom, MulAut.conj_apply]

/-- a swap word of length zero is the identity -/
theorem SwapLen.eq_one {y : Perm (Fin n)} (h : SwapLen 0 y) : y = 1 := by
  obtain ⟨l, -, hl, rfl⟩ := h
  rw [List.length_eq_zero_iff] at hl
  rw [hl, List.prod_nil]

/-- peel the first swap off a swap word -/
theorem SwapLen.exists_cons {k : ℕ} {y : Perm (Fin n)} (h : SwapLen (k + 1) y) :
    ∃ a b : Fin n, a ≠ b ∧ ∃ y' : Perm (Fin n), SwapLen k y' ∧ y = swap a b * y' := by
  obtain ⟨l, hl, hlen, rfl⟩ := h
  match l, hl, hlen with
  | [], _, hlen => simp at hlen
  | τ :: l', hl, hlen =>
    obtain ⟨a, b, hab, rfl⟩ := hl τ (by simp)
    refine ⟨a, b, hab, l'.prod,
      ⟨l', fun τ' hτ' => hl τ' (by simp [hτ']), by simpa using hlen, rfl⟩, by simp⟩

theorem SwapLen.swap_mul {k : ℕ} {y : Perm (Fin n)} (h : SwapLen k y) {τ : Perm (Fin n)}
    (hτ : τ.IsSwap) : SwapLen (k + 1) (τ * y) := by
  have := SwapLen.mul (SwapLen.of_isSwap hτ) h
  rwa [Nat.add_comm] at this

/-! ### the single swap step -/

theorem merge_cyc (σ : Perm (Fin n)) {a b : Fin n} (h : ¬ σ.SameCycle a b) :
    cyc (swap a b * σ) + 1 = cyc σ := by
  have h3 := congrArg Multiset.card (K_merge σ h).2.2
  simp only [Multiset.card_add, Multiset.card_pair, Multiset.card_singleton] at h3
  unfold cyc
  omega

theorem merge_sameCycle (σ : Perm (Fin n)) {a b : Fin n} (h : ¬ σ.SameCycle a b) {u v : Fin n}
    (huv : σ.SameCycle u v) : (swap a b * σ).SameCycle u v :=
  ((K_merge σ h).1 u v).mpr (Or.inl huv)

/-- the split case of the single swap step -/
theorem split_step (σ : Perm (Fin n)) {a b : Fin n} (hab : a ≠ b) (h : σ.SameCycle a b) :
    ¬ (swap a b * σ).SameCycle a b ∧ cyc (swap a b * σ) = cyc σ + 1 ∧
    (∀ u v, (swap a b * σ).SameCycle u v → σ.SameCycle u v) ∧
    sz σ a = sz (swap a b * σ) a + sz (swap a b * σ) b ∧
    parts σ + {sz (swap a b * σ) a, sz (swap a b * σ) b} =
      parts (swap a b * σ) + {sz (swap a b * σ) a + sz (swap a b * σ) b} := by
  have hs := K_split σ hab h
  have hm := K_merge (swap a b * σ) hs
  rw [swap_mul_self_mul] at hm
  refine ⟨hs, ?_, ?_, ?_, hm.2.2⟩
  · have := merge_cyc (swap a b * σ) hs
    rw [swap_mul_self_mul] at this
    omega
  · intro u v huv
    exact (hm.1 u v).mpr (Or.inl huv)
  · have := hm.2.1 a
    rw [if_pos (Or.inl (Perm.SameCycle.refl _ _))] at this
    exact this

/-- the single swap step: left multiplication by a swap either merges two orbits or splits one -/
theorem swap_step (σ : Perm (Fin n)) {a b : Fin n} (hab : a ≠ b) :
    (¬ σ.SameCycle a b ∧ cyc (swap a b * σ) + 1 = cyc σ ∧
        ∀ u v, σ.SameCycle u v → (swap a b * σ).SameCycle u v) ∨
    (σ.SameCycle a b ∧ cyc (swap a b * σ) = cyc σ + 1 ∧
        ∀ u v, (swap a b * σ).SameCycle u v → σ.SameCycle u v) := by
  by_cases h : σ.SameCycle a b
  · exact Or.inr ⟨h, (split_step σ hab h).2.1, (split_step σ hab h).2.2.1⟩
  · exact Or.inl ⟨h, merge_cyc σ h, fun u v huv => merge_sameCycle σ h huv⟩

/-! ### conjugacy invariants -/

theorem isConj_iff_parts {x y : Perm (Fin n)} : IsConj x y ↔ parts x = parts y := by
  rw [Perm.partition_eq_of_isConj]
  exact ⟨fun h => congrArg Nat.Partition.parts h, fun h => Nat.Partition.ext h⟩

theorem parts_inv' (x : Perm (Fin n)) : parts x⁻¹ = parts x := by
  unfold parts
  rw [Perm.parts_partition, Perm.parts_partition, Perm.cycleType_inv, Perm.support_inv]

theorem parts_mul_comm (x y : Perm (Fin n)) : parts (x * y) = parts (y * x) :=
  isConj_iff_parts.mp (isConj_iff.mpr ⟨y, by group⟩)

theorem parts_sum (x : Perm (Fin n)) : (parts x).sum = n := by
  unfold parts
  rw [x.partition.parts_sum, Fintype.card_fin]

theorem parts_pos {x : Perm (Fin n)} {m : ℕ} (h : m ∈ parts x) : 0 < m :=
  x.partition.parts_pos h

theorem cyc_inv (x : Perm (Fin n)) : cyc x⁻¹ = cyc x := by
  unfold cyc
  rw [parts_inv']

theorem cyc_eq_of_isConj {x y : Perm (Fin n)} (h : IsConj x y) : cyc x = cyc y := by
  unfold cyc
  rw [isConj_iff_parts.mp h]

theorem cyc_le (σ : Perm (Fin n)) : cyc σ ≤ n := by
  have h := Multiset.card_nsmul_le_sum (s := parts σ) (a := 1) (fun x hx => parts_pos hx)
  rw [parts_sum, smul_eq_mul, mul_one] at h
  exact h

theorem exists_two_le_of_cyc_lt (σ : Perm (Fin n)) (h : cyc σ < n) : ∃ m ∈ parts σ, 2 ≤ m := by
  by_contra hcon
  have h1 : parts σ = Multiset.replicate (Multiset.card (parts σ)) 1 :=
    Multiset.eq_replicate_card.mpr fun m hm => by
      have := parts_pos hm
      by_contra hne
      exact hcon ⟨m, hm, by omega⟩
  have h2 := parts_sum σ
  rw [h1, Multiset.sum_replicate, smul_eq_mul, mul_one] at h2
  unfold cyc at h
  omega

theorem eq_one_of_mem_parts_of_cyc_eq (σ : Perm (Fin n)) (h : cyc σ = n) {m : ℕ}
    (hm : m ∈ parts σ) : m = 1 := by
  by_contra hne
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hm
  have h1 := parts_sum σ
  have h2 : Multiset.card t ≤ t.sum := by
    have := Multiset.card_nsmul_le_sum (s := t) (a := 1)
      (fun x hx => parts_pos (x := σ) (by rw [ht]; exact Multiset.mem_cons_of_mem hx))
    rwa [smul_eq_mul, mul_one] at this
  have h3 : cyc σ = Multiset.card t + 1 := by
    unfold cyc
    rw [ht, Multiset.card_cons]
  rw [ht, Multiset.sum_cons] at h1
  have := parts_pos hm
  omega

theorem cyc_of_split_eq {σ σ' : Perm (Fin n)} {m k l : ℕ}
    (h : parts σ' + {m} = parts σ + {k, l}) : cyc σ' = cyc σ + 1 := by
  have h1 := congrArg Multiset.card h
  simp only [Multiset.card_add, Multiset.card_pair, Multiset.card_singleton] at h1
  unfold cyc
  omega

theorem cyc_of_merge_eq {σ σ' : Perm (Fin n)} {m k l : ℕ}
    (h : parts σ' + {k, l} = parts σ + {m}) : cyc σ' + 1 = cyc σ := by
  have h1 := congrArg Multiset.card h
  simp only [Multiset.card_add, Multiset.card_pair, Multiset.card_singleton] at h1
  unfold cyc
  omega

/-! ### E : existence forms (multisets only) -/

theorem E_split (σ : Perm (Fin n)) {m k : ℕ} (hm : m ∈ parts σ) (hk : 0 < k) (hkm : k < m) :
    ∃ τ : Perm (Fin n), τ.IsSwap ∧ parts (τ * σ) + {m} = parts σ + {k, m - k} := by
  obtain ⟨a, rfl⟩ := exists_sz_of_mem_parts hm
  obtain ⟨hne, hsc, hsz⟩ := K_split_sz σ a hk hkm
  obtain ⟨-, -, -, h4, h5⟩ := split_step σ (Ne.symm hne) hsc
  refine ⟨swap a ((σ ^ k) a), ⟨a, _, Ne.symm hne, rfl⟩, ?_⟩
  rw [hsz] at h4 h5
  have h6 : sz (swap a ((σ ^ k) a) * σ) ((σ ^ k) a) = sz σ a - k := by omega
  rw [h6] at h5
  have h7 : k + (sz σ a - k) = sz σ a := by omega
  rw [h7] at h5
  exact h5.symm

/-- two points in different orbits with prescribed orbit sizes -/
theorem exists_pair_of_le (σ : Perm (Fin n)) {m₁ m₂ : ℕ}
    (h : ({m₁, m₂} : Multiset ℕ) ≤ parts σ) :
    ∃ a b, ¬ σ.SameCycle a b ∧ sz σ a = m₁ ∧ sz σ b = m₂ := by
  by_cases hm : m₁ = m₂
  · subst hm
    apply exists_two_of_count
    have h1 := Multiset.count_le_of_le m₁ h
    have h2 : Multiset.count m₁ ({m₁, m₁} : Multiset ℕ) = 2 := by
      rw [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
      simp
    omega
  · have h1 : m₁ ∈ parts σ := Multiset.mem_of_le h (by simp)
    have h2 : m₂ ∈ parts σ := Multiset.mem_of_le h (by simp)
    obtain ⟨a, ha⟩ := exists_sz_of_mem_parts h1
    obtain ⟨b, hb⟩ := exists_sz_of_mem_parts h2
    exact ⟨a, b, fun hs => hm (by rw [← ha, ← hb]; exact sz_eq_of_sameCycle hs), ha, hb⟩

theorem E_merge (σ : Perm (Fin n)) {m₁ m₂ : ℕ} (h : ({m₁, m₂} : Multiset ℕ) ≤ parts σ) :
    ∃ τ : Perm (Fin n), τ.IsSwap ∧ parts (τ * σ) + {m₁, m₂} = parts σ + {m₁ + m₂} := by
  obtain ⟨a, b, hab, rfl, rfl⟩ := exists_pair_of_le σ h
  have hne : a ≠ b := fun e => hab (e ▸ Perm.SameCycle.refl _ _)
  exact ⟨swap a b, ⟨a, b, hne, rfl⟩, (K_merge σ hab).2.2⟩

theorem E_peel_aux (g : Perm (Fin n)) {m : ℕ} (hm : m ∈ parts g) : ∀ s, s + 1 ≤ m →
    ∃ y : Perm (Fin n), SwapLen s y ∧ m - s ∈ parts (y * g) ∧
      parts (y * g) + {m} = parts g + {m - s} + Multiset.replicate s 1 := by
  intro s
  induction s with
  | zero => intro _; exact ⟨1, SwapLen.one, by simpa using hm, by simp⟩
  | succ s ih =>
    intro hs
    obtain ⟨y, hy, hmem, heq⟩ := ih (by omega)
    obtain ⟨τ, hτ, hτeq⟩ := E_split (y * g) hmem (k := 1) (by omega) (by omega)
    refine ⟨τ * y, hy.swap_mul hτ, ?_, ?_⟩
    · rw [mul_assoc]
      have h1 : m - (s + 1) ∈ parts (τ * (y * g)) + {m - s} := by
        rw [hτeq]
        refine Multiset.mem_add.mpr (Or.inr ?_)
        rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
        right
        omega
      rcases Multiset.mem_add.mp h1 with h | h
      · exact h
      · rw [Multiset.mem_singleton] at h
        omega
    · rw [mul_assoc]
      refine Multiset.ext.mpr fun x => ?_
      have h1 := congrArg (Multiset.count x) hτeq
      have h2 := congrArg (Multiset.count x) heq
      simp only [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons,
        Multiset.count_singleton, Multiset.count_replicate] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> omega

theorem E_peel (g : Perm (Fin n)) {m s : ℕ} (hm : m ∈ parts g) (hs : s + 1 ≤ m) :
    ∃ y : Perm (Fin n), SwapLen s y ∧
      parts (y * g) + {m} = parts g + {m - s} + Multiset.replicate s 1 := by
  obtain ⟨y, hy, -, h⟩ := E_peel_aux g hm s hs
  exact ⟨y, hy, h⟩

theorem E_any_split (g : Perm (Fin n)) {i : ℕ} (hi : cyc g + i ≤ n) :
    ∃ y : Perm (Fin n), SwapLen i y ∧ cyc (y * g) = cyc g + i := by
  induction i with
  | zero => exact ⟨1, SwapLen.one, by simp⟩
  | succ i ih =>
    obtain ⟨y, hy, hcy⟩ := ih (by omega)
    obtain ⟨m, hm, hm2⟩ := exists_two_le_of_cyc_lt (y * g) (by omega)
    obtain ⟨τ, hτ, hτeq⟩ := E_split (y * g) hm (k := 1) (by omega) (by omega)
    refine ⟨τ * y, hy.swap_mul hτ, ?_⟩
    rw [mul_assoc]
    have := cyc_of_split_eq hτeq
    omega

theorem exists_pair_le_of_two_le_card (s : Multiset ℕ) (h : 2 ≤ Multiset.card s) :
    ∃ a b, ({a, b} : Multiset ℕ) ≤ s := by
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Multiset.card s)
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.card_cons] at h
  obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Multiset.card t)
  obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hb
  refine ⟨a, b, Multiset.le_iff_count.mpr fun x => ?_⟩
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  split_ifs <;> omega

theorem E_any_merge (g : Perm (Fin n)) {j : ℕ} (hj : j + 1 ≤ cyc g) :
    ∃ y : Perm (Fin n), SwapLen j y ∧ cyc (y * g) + j = cyc g := by
  induction j with
  | zero => exact ⟨1, SwapLen.one, by simp⟩
  | succ j ih =>
    obtain ⟨y, hy, hcy⟩ := ih (by omega)
    obtain ⟨m₁, m₂, hle⟩ := exists_pair_le_of_two_le_card (parts (y * g))
      (by show 2 ≤ cyc (y * g); omega)
    obtain ⟨τ, hτ, hτeq⟩ := E_merge (y * g) hle
    refine ⟨τ * y, hy.swap_mul hτ, ?_⟩
    rw [mul_assoc]
    have := cyc_of_merge_eq hτeq
    omega

/-! ### CH : chains -/

theorem CH1 {k : ℕ} {y : Perm (Fin n)} (h : SwapLen k y) (g : Perm (Fin n)) :
    cyc g ≤ cyc (y * g) + k ∧ cyc (y * g) ≤ cyc g + k ∧ Even (cyc (y * g) + k + cyc g) := by
  induction k generalizing y with
  | zero =>
    rw [h.eq_one, one_mul]
    exact ⟨by omega, by omega, ⟨cyc g, by omega⟩⟩
  | succ k ih =>
    obtain ⟨a, b, hab, y', hy', rfl⟩ := h.exists_cons
    obtain ⟨h1, h2, r, hr⟩ := ih hy'
    rw [mul_assoc]
    rcases swap_step (y' * g) hab with ⟨-, hc, -⟩ | ⟨-, hc, -⟩
    · exact ⟨by omega, by omega, ⟨r, by omega⟩⟩
    · exact ⟨by omega, by omega, ⟨r + 1, by omega⟩⟩

/-- a pure split refines orbits -/
theorem CH2 {k : ℕ} {y : Perm (Fin n)} (h : SwapLen k y) (g : Perm (Fin n))
    (hc : cyc (y * g) = cyc g + k) : ∀ u v, (y * g).SameCycle u v → g.SameCycle u v := by
  induction k generalizing y with
  | zero =>
    rw [h.eq_one, one_mul]
    exact fun u v huv => huv
  | succ k ih =>
    obtain ⟨a, b, hab, y', hy', rfl⟩ := h.exists_cons
    have h1 := (CH1 hy' g).2.1
    rw [mul_assoc] at hc ⊢
    rcases swap_step (y' * g) hab with ⟨-, hc', -⟩ | ⟨-, hc', hs⟩
    · omega
    · exact fun u v huv => ih hy' (by omega) u v (hs u v huv)

/-- a pure merge coarsens orbits -/
theorem CH3 {k : ℕ} {y : Perm (Fin n)} (h : SwapLen k y) (g : Perm (Fin n))
    (hc : cyc (y * g) + k = cyc g) : ∀ u v, g.SameCycle u v → (y * g).SameCycle u v := by
  induction k generalizing y with
  | zero =>
    rw [h.eq_one, one_mul]
    exact fun u v huv => huv
  | succ k ih =>
    obtain ⟨a, b, hab, y', hy', rfl⟩ := h.exists_cons
    have h1 := (CH1 hy' g).1
    rw [mul_assoc] at hc ⊢
    rcases swap_step (y' * g) hab with ⟨-, hc', hs⟩ | ⟨-, hc', -⟩
    · exact fun u v huv => hs u v (ih hy' (by omega) u v huv)
    · omega

theorem eq_one_of_cyc_eq (g : Perm (Fin n)) (h : cyc g = n) : g = 1 :=
  Equiv.ext fun a =>
    (sz_eq_one_iff g a).mp (eq_one_of_mem_parts_of_cyc_eq g h (sz_mem_parts g a))

theorem F_aux : ∀ (d : ℕ) (g : Perm (Fin n)), n - cyc g = d → SwapLen d g := by
  intro d
  induction d with
  | zero =>
    intro g hd
    have := cyc_le g
    rw [eq_one_of_cyc_eq g (by omega)]
    exact SwapLen.one
  | succ d ih =>
    intro g hd
    obtain ⟨m, hm, hm2⟩ := exists_two_le_of_cyc_lt g (by omega)
    obtain ⟨τ, hτ, hτeq⟩ := E_split g hm (k := 1) (by omega) (by omega)
    have hc := cyc_of_split_eq hτeq
    have h1 := (ih (τ * g) (by omega)).swap_mul hτ
    obtain ⟨a, b, hab, rfl⟩ := hτ
    rwa [swap_mul_self_mul] at h1

/-- every permutation is a product of `n - cyc` swaps -/
theorem F (g : Perm (Fin n)) : SwapLen (n - cyc g) g :=
  F_aux _ g rfl

/-- triangle inequality for the degree `n - cyc`, in all three directions -/
theorem DEG3 (y g : Perm (Fin n)) :
    cyc y + cyc g ≤ n + cyc (y * g) ∧ cyc y + cyc (y * g) ≤ n + cyc g ∧
      cyc g + cyc (y * g) ≤ n + cyc y := by
  obtain ⟨h1, h2, -⟩ := CH1 (F y) g
  have h3 := (CH1 (F (y * g)) g⁻¹).1
  rw [mul_inv_cancel_right, cyc_inv] at h3
  have := cyc_le y
  have := cyc_le (y * g)
  exact ⟨by omega, by omega, by omega⟩

theorem PAR (y g : Perm (Fin n)) : Even (cyc y + cyc g + cyc (y * g) + n) := by
  obtain ⟨-, -, r, hr⟩ := CH1 (F y) g
  have := cyc_le y
  exact ⟨r + cyc y, by omega⟩

/-! ### CY : cycles -/

/-- `y` is a cycle of length `r` -/
def IsCyc (r : ℕ) (y : Perm (Fin n)) : Prop := y.IsCycle ∧ y.support.card = r

theorem IsCyc.of_isConj {r : ℕ} {y y' : Perm (Fin n)} (h : IsCyc r y) (hc : IsConj y y') :
    IsCyc r y' := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp hc
  exact ⟨h.1.conj, by rw [Perm.card_support_conj]; exact h.2⟩

theorem IsCyc.inv {r : ℕ} {y : Perm (Fin n)} (h : IsCyc r y) : IsCyc r y⁻¹ :=
  ⟨h.1.inv, by rw [Perm.support_inv]; exact h.2⟩

theorem IsCyc.swapLen {t : ℕ} {y : Perm (Fin n)} (h : IsCyc (t + 1) y) : SwapLen t y := by
  have hF := F y
  have hle : t + 1 ≤ n := by
    have := y.support.card_le_univ
    rwa [h.2, Fintype.card_fin] at this
  have hc : cyc y = 1 + (n - (t + 1)) := by
    unfold cyc parts
    rw [Perm.parts_partition, h.1.cycleType, h.2, Fintype.card_fin, Multiset.card_add,
      Multiset.card_singleton, Multiset.card_replicate]
  rwa [show n - cyc y = t by omega] at hF

theorem isCyc_iff_parts {r : ℕ} {y : Perm (Fin n)} (hr : 2 ≤ r) :
    IsCyc r y ↔ parts y = {r} + Multiset.replicate (n - r) 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    unfold parts
    rw [Perm.parts_partition, h1.cycleType, h2, Fintype.card_fin]
  · intro h
    have hc : y.cycleType = {r} := by
      rw [← Perm.filter_parts_partition_eq_cycleType]
      change (parts y).filter (fun m => 2 ≤ m) = {r}
      rw [h, Multiset.filter_add, Multiset.filter_singleton, if_pos hr,
        Multiset.filter_eq_nil.2 (fun a ha => by rw [Multiset.eq_of_mem_replicate ha]; omega),
        add_zero]
    have h1 : y.IsCycle := Perm.card_cycleType_eq_one.mp (by rw [hc]; rfl)
    refine ⟨h1, ?_⟩
    have h2 := h1.cycleType
    rw [hc] at h2
    exact (Multiset.singleton_inj.mp h2).symm

/-- if `y` fixes the whole `g`-orbit of `v`, the powers of `y * g` and of `g` agree at `v` -/
theorem pow_mul_apply_of_fixed (y g : Perm (Fin n)) (v : Fin n)
    (h : ∀ w, g.SameCycle v w → y w = w) : ∀ j : ℕ, ((y * g) ^ j) v = (g ^ j) v := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [pow_succ', Perm.mul_apply, ih]
    exact h _ (Perm.sameCycle_apply_right.mpr
      (Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl _ _)))

/-- if `y` fixes the whole `g`-orbit of `v`, then `v` has the same orbit size under `y * g` -/
theorem sz_mul_of_fixed (y g : Perm (Fin n)) (v : Fin n)
    (h : ∀ w, g.SameCycle v w → y w = w) : sz (y * g) v = sz g v := by
  unfold sz
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro j
  change ((y * g) ^ j) v = v ↔ (g ^ j) v = v
  rw [pow_mul_apply_of_fixed y g v h j]

/-- if `y` fixes the whole `g`-orbit of `v`, the `y * g`-orbit of `v` is inside its `g`-orbit -/
theorem sameCycle_mul_of_fixed (y g : Perm (Fin n)) (v : Fin n)
    (h : ∀ w, g.SameCycle v w → y w = w) {u : Fin n} (hu : (y * g).SameCycle v u) :
    g.SameCycle v u := by
  obtain ⟨i, -, rfl⟩ := hu.exists_pow_eq'
  rw [pow_mul_apply_of_fixed y g v h i]
  exact Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl _ _)

theorem sameCycle_of_step {y g : Perm (Fin n)} (h : ∀ u, g.SameCycle u (y u)) {u v : Fin n}
    (huv : y.SameCycle u v) : g.SameCycle u v := by
  have hpow : ∀ i : ℕ, g.SameCycle u ((y ^ i) u) := by
    intro i
    induction i with
    | zero => exact Perm.SameCycle.refl _ _
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (h _)
  obtain ⟨i, -, rfl⟩ := huv.exists_pow_eq'
  exact hpow i

/-- a `(t+1)`-cycle that splits `t` times lives inside one orbit and leaves the others alone -/
theorem CY_split_nec {t : ℕ} {y : Perm (Fin n)} (hy : IsCyc (t + 1) y) (g : Perm (Fin n))
    (hc : cyc (y * g) = cyc g + t) :
    ∃ a ∈ parts g, t + 1 ≤ a ∧ parts g ≤ parts (y * g) + {a} := by
  have href := CH2 hy.swapLen g hc
  have hstep : ∀ u, g.SameCycle u (y u) := by
    intro u
    have e : g (g⁻¹ u) = u := by simp
    have h1 : (y * g).SameCycle (g⁻¹ u) (y u) := by
      have e2 : y u = (y * g) (g⁻¹ u) := by rw [Perm.mul_apply, e]
      rw [e2]
      exact Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _)
    have h3 := Perm.sameCycle_apply_left.mpr (href _ _ h1)
    rwa [e] at h3
  obtain ⟨c, -, hcyc⟩ := hy.1
  have hsupp : ∀ u, y u ≠ u → g.SameCycle c u := fun u hu => sameCycle_of_step hstep (hcyc hu)
  refine ⟨sz g c, sz_mem_parts g c, ?_, ?_⟩
  · rw [← card_sameCycle g c, ← hy.2]
    apply Finset.card_le_card
    intro u hu
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hsupp u (Perm.mem_support.mp hu)⟩
  · have hout : ∀ v, ¬ g.SameCycle c v → sz (y * g) v = sz g v := by
      intro v hv
      apply sz_mul_of_fixed
      intro w hw
      by_contra hne
      exact hv ((hsupp w hne).trans hw.symm)
    rw [Multiset.le_iff_count]
    intro m
    rw [Multiset.count_add, Multiset.count_singleton]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 : Multiset.count 0 (parts g) = 0 :=
        Multiset.count_eq_zero.mpr fun h0 => by
          have := parts_pos h0
          omega
      omega
    · have hK := K0 g m
      have hK' := K0 (y * g) m
      have hC := card_sameCycle g c
      by_cases hma : m = sz g c
      · rw [if_pos hma]
        have hsub : (Finset.univ.filter fun u => sz g u = m) ⊆
            (Finset.univ.filter fun u => sz (y * g) u = m) ∪
              (Finset.univ.filter fun u => g.SameCycle c u) := by
          intro u hu
          rw [Finset.mem_filter] at hu
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          by_cases hcu : g.SameCycle c u
          · exact Or.inr ⟨Finset.mem_univ _, hcu⟩
          · exact Or.inl ⟨Finset.mem_univ _, by rw [hout u hcu]; exact hu.2⟩
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [← hK, ← hK', hC, ← hma] at h1
        have h2 : m * Multiset.count m (parts g) ≤
            m * (Multiset.count m (parts (y * g)) + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          exact h1
        exact Nat.le_of_mul_le_mul_left h2 hm
      · rw [if_neg hma, add_zero]
        have hsub : (Finset.univ.filter fun u => sz g u = m) ⊆
            (Finset.univ.filter fun u => sz (y * g) u = m) := by
          intro u hu
          rw [Finset.mem_filter] at hu ⊢
          have hcu : ¬ g.SameCycle c u := fun hcu =>
            hma (by rw [← hu.2]; exact (sz_eq_of_sameCycle hcu).symm)
          exact ⟨Finset.mem_univ _, by rw [hout u hcu]; exact hu.2⟩
        have h1 := Finset.card_le_card hsub
        rw [← hK, ← hK'] at h1
        exact Nat.le_of_mul_le_mul_left h1 hm

theorem CY_merge_nec {t : ℕ} {y : Perm (Fin n)} (hy : IsCyc (t + 1) y) (g : Perm (Fin n))
    (hc : cyc (y * g) + t = cyc g) :
    ∃ m ∈ parts (y * g), parts (y * g) ≤ parts g + {m} := by
  have h := CY_split_nec hy.inv (y * g) (by rw [inv_mul_cancel_left]; omega)
  rw [inv_mul_cancel_left] at h
  obtain ⟨a, ha, -, hle⟩ := h
  exact ⟨a, ha, hle⟩

theorem parts_one_eq (a : Fin n) :
    parts (1 : Perm (Fin n)) = {1} + Multiset.replicate (n - 1) 1 := by
  have hn := a.pos
  unfold parts
  rw [Perm.parts_partition, Perm.cycleType_one, Perm.support_one, Finset.card_empty,
    Fintype.card_fin, zero_add, Nat.sub_zero]
  refine Multiset.ext.mpr fun x => ?_
  simp only [Multiset.count_add, Multiset.count_singleton, Multiset.count_replicate]
  split_ifs <;> omega

/-- growing a star: a new leaf `b` (fixed by `y`) is attached to the centre `a` -/
theorem star_step {y : Perm (Fin n)} {a b : Fin n} {s : ℕ} (hab : a ≠ b) (hyb : y b = b)
    (hp : parts y = {s + 1} + Multiset.replicate (n - (s + 1)) 1) (hsz : sz y a = s + 1)
    (hn : s + 2 ≤ n) :
    parts (swap a b * y) = {s + 2} + Multiset.replicate (n - (s + 2)) 1 ∧
      sz (swap a b * y) a = s + 2 := by
  have hnot : ¬ y.SameCycle a b := by
    intro h
    obtain ⟨i, hi⟩ := h.symm
    rw [Perm.zpow_apply_eq_self_of_apply_eq_self hyb] at hi
    exact hab hi.symm
  obtain ⟨-, h2, h3⟩ := K_merge y hnot
  have hb1 : sz y b = 1 := (sz_eq_one_iff y b).mpr hyb
  rw [hsz, hb1] at h3
  constructor
  · refine Multiset.ext.mpr fun x => ?_
    have h4 := congrArg (Multiset.count x) h3
    rw [hp] at h4
    simp only [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons,
      Multiset.count_singleton, Multiset.count_replicate] at h4 ⊢
    split_ifs at h4 ⊢ <;> omega
  · rw [h2 a, if_pos (Or.inl (Perm.SameCycle.refl _ _)), hsz, hb1]

/-- cutting the last point before `a` out of the orbit of `a` -/
theorem split_star_step (σ : Perm (Fin n)) (a : Fin n) (h2 : 2 ≤ sz σ a) :
    ∃ b, b ≠ a ∧ σ b = a ∧ cyc (swap a b * σ) = cyc σ + 1 ∧
      sz (swap a b * σ) a = sz σ a - 1 := by
  obtain ⟨hne, hsc, hszk⟩ := K_split_sz σ a (k := sz σ a - 1) (by omega) (by omega)
  refine ⟨(σ ^ (sz σ a - 1)) a, hne, ?_, (split_step σ (Ne.symm hne) hsc).2.1, hszk⟩
  have hk : (sz σ a - 1) + 1 = sz σ a := by omega
  have h := pow_sz_apply σ a
  rw [← hk, pow_succ', Perm.mul_apply] at h
  exact h

theorem CY_split_ex (g : Perm (Fin n)) {t m : ℕ} (ht0 : 1 ≤ t) (hm : m ∈ parts g)
    (ht : t + 1 ≤ m) : ∃ y : Perm (Fin n), IsCyc (t + 1) y ∧ cyc (y * g) = cyc g + t := by
  obtain ⟨a, rfl⟩ := exists_sz_of_mem_parts hm
  have hmn : sz g a ≤ n := by
    rw [← card_sameCycle g a]
    have := Finset.card_le_univ (Finset.univ.filter fun u => g.SameCycle a u)
    rwa [Fintype.card_fin] at this
  have key : ∀ s, s + 1 ≤ sz g a → ∃ y : Perm (Fin n),
      parts y = {s + 1} + Multiset.replicate (n - (s + 1)) 1 ∧ sz y a = s + 1 ∧
      cyc (y * g) = cyc g + s ∧ sz (y * g) a = sz g a - s ∧
      ∀ u, u ≠ a → y u ≠ u → (y * g) u = u := by
    intro s
    induction s with
    | zero =>
      intro _
      exact ⟨1, parts_one_eq a, (sz_eq_one_iff 1 a).mpr rfl, by simp, by simp,
        fun u _ hu => absurd rfl hu⟩
    | succ s ih =>
      intro hs
      obtain ⟨y, hp, hsz, hcy, hsza, hfix⟩ := ih (by omega)
      obtain ⟨b, hne, hσb, hcyc', hszk⟩ := split_star_step (y * g) a (by omega)
      have hyb : y b = b := by
        by_contra hyb
        have h1 := hfix b hne hyb
        rw [hσb] at h1
        exact hne h1.symm
      obtain ⟨hp', hsz'⟩ := star_step (Ne.symm hne) hyb hp hsz (by omega)
      refine ⟨swap a b * y, hp', hsz', ?_, ?_, ?_⟩
      · rw [mul_assoc]
        omega
      · rw [mul_assoc]
        omega
      · intro u hua hu
        rw [mul_assoc, Perm.mul_apply]
        by_cases hub : u = b
        · rw [hub, hσb, swap_apply_left]
        · have hyu : y u ≠ u := by
            intro hyu
            apply hu
            rw [Perm.mul_apply, hyu, swap_apply_of_ne_of_ne hua hub]
          rw [hfix u hua hyu, swap_apply_of_ne_of_ne hua hub]
  obtain ⟨y, hp, -, hcy, -, -⟩ := key t ht
  exact ⟨y, (isCyc_iff_parts (by omega)).mpr hp, hcy⟩

theorem exists_not_sameCycle (σ : Perm (Fin n)) (h : 2 ≤ cyc σ) (a : Fin n) :
    ∃ b, ¬ σ.SameCycle a b := by
  obtain ⟨m₁, m₂, hle⟩ := exists_pair_le_of_two_le_card (parts σ) h
  obtain ⟨u, v, huv, -, -⟩ := exists_pair_of_le σ hle
  by_contra hcon
  have hall : ∀ b, σ.SameCycle a b := fun b => by
    by_contra hb
    exact hcon ⟨b, hb⟩
  exact huv ((hall u).symm.trans (hall v))

theorem CY_merge_ex (g : Perm (Fin n)) {t : ℕ} (ht0 : 1 ≤ t) (ht : t + 1 ≤ cyc g) :
    ∃ y : Perm (Fin n), IsCyc (t + 1) y ∧ cyc (y * g) + t = cyc g := by
  obtain ⟨m, hm⟩ := Multiset.card_pos_iff_exists_mem.mp (by show 0 < cyc g; omega)
  obtain ⟨a, -⟩ := exists_sz_of_mem_parts hm
  have hn := cyc_le g
  have key : ∀ s, s + 1 ≤ cyc g → ∃ y : Perm (Fin n),
      parts y = {s + 1} + Multiset.replicate (n - (s + 1)) 1 ∧ sz y a = s + 1 ∧
      cyc (y * g) + s = cyc g ∧ ∀ u, y u ≠ u → (y * g).SameCycle a u := by
    intro s
    induction s with
    | zero =>
      intro _
      exact ⟨1, parts_one_eq a, (sz_eq_one_iff 1 a).mpr rfl, by simp,
        fun u hu => absurd rfl hu⟩
    | succ s ih =>
      intro hs
      obtain ⟨y, hp, hsz, hcy, hin⟩ := ih (by omega)
      obtain ⟨b, hb⟩ := exists_not_sameCycle (y * g) (by omega) a
      have hab : a ≠ b := fun e => hb (e ▸ Perm.SameCycle.refl _ _)
      have hyb : y b = b := by
        by_contra hyb
        exact hb (hin b hyb)
      obtain ⟨hp', hsz'⟩ := star_step hab hyb hp hsz (by omega)
      have hmc := merge_cyc (y * g) hb
      have hK := (K_merge (y * g) hb).1
      refine ⟨swap a b * y, hp', hsz', by rw [mul_assoc]; omega, ?_⟩
      intro u hu
      rw [mul_assoc, hK]
      by_cases hyu : y u = u
      · rw [Perm.mul_apply, hyu] at hu
        rcases eq_or_eq_of_swap_apply_ne_self hu with e | e
        · rw [e]
          exact Or.inl (Perm.SameCycle.refl _ _)
        · rw [e]
          exact Or.inr ⟨Or.inl (Perm.SameCycle.refl _ _), Or.inr (Perm.SameCycle.refl _ _)⟩
      · exact Or.inl (hin u hyu)
  obtain ⟨y, hp, -, hcy, -⟩ := key t ht
  exact ⟨y, (isCyc_iff_parts (by omega)).mpr hp, hcy⟩

/-- a cycle whose points lie in pairwise different orbits merges them all -/
theorem CY_full_merge {t : ℕ} {y : Perm (Fin n)} (hy : IsCyc (t + 1) y) (g : Perm (Fin n))
    (h : ∀ u ∈ y.support, ∀ v ∈ y.support, g.SameCycle u v → u = v) :
    cyc (y * g) + t = cyc g := by
  induction t generalizing y with
  | zero =>
    have h2 := hy.1.two_le_card_support
    rw [hy.2] at h2
    omega
  | succ t ih =>
    obtain ⟨hcyc, hcard⟩ := hy
    obtain ⟨x, hx, -⟩ := id hcyc
    have hxs : x ∈ y.support := Perm.mem_support.mpr hx
    have hyxs : y x ∈ y.support := Perm.apply_mem_support.mpr hxs
    by_cases hffx : y (y x) = x
    · have hy_eq := hcyc.eq_swap_of_apply_apply_eq_self hx hffx
      have hnot : ¬ g.SameCycle x (y x) := fun hs => hx (h x hxs (y x) hyxs hs).symm
      have hm := merge_cyc g hnot
      rw [← hy_eq] at hm
      have ht : t = 0 := by
        have h2 := Perm.card_support_swap (Ne.symm hx)
        rw [← hy_eq, hcard] at h2
        omega
      omega
    · have hcyc' : (swap x (y x) * y).IsCycle := hcyc.swap_mul hx hffx
      have hsupp' := Perm.support_swap_mul_eq y x hffx
      have hcard' : (swap x (y x) * y).support.card = t + 1 := by
        rw [hsupp', Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hxs, hcard]
        rfl
      have hsub : ∀ u, u ∈ (swap x (y x) * y).support → u ∈ y.support ∧ u ≠ x := by
        intro u hu
        rw [hsupp', Finset.mem_sdiff, Finset.mem_singleton] at hu
        exact hu
      have ih' := ih (y := swap x (y x) * y) ⟨hcyc', hcard'⟩
        (fun u hu v hv => h u (hsub u hu).1 v (hsub v hv).1)
      have hfix : ∀ w, g.SameCycle x w → (swap x (y x) * y) w = w := by
        intro w hw
        by_contra hne
        obtain ⟨hw1, hw2⟩ := hsub w (Perm.mem_support.mpr hne)
        exact hw2 (h x hxs w hw1 hw).symm
      have hnot : ¬ (swap x (y x) * y * g).SameCycle x (y x) := by
        intro hs
        have h3 := sameCycle_mul_of_fixed _ g x hfix hs
        exact hx (h x hxs (y x) hyxs h3).symm
      have hm := merge_cyc _ hnot
      have e : swap x (y x) * (swap x (y x) * y * g) = y * g := by
        rw [mul_assoc, swap_mul_self_mul]
      rw [e] at hm
      omega

/-! ### P : tie breakers -/

theorem NUM {μ γ : Multiset ℕ}
    (h : (∃ x x', x ≠ x' ∧ γ.count x < μ.count x ∧ γ.count x' < μ.count x') ∨
      ∃ x, γ.count x + 2 ≤ μ.count x) :
    ¬ ∃ a, μ ≤ γ + {a} := by
  rintro ⟨a, ha⟩
  rw [Multiset.le_iff_count] at ha
  rcases h with ⟨x, x', hne, h1, h2⟩ | ⟨x, h1⟩
  · have e1 := ha x
    have e2 := ha x'
    rw [Multiset.count_add, Multiset.count_singleton] at e1 e2
    split_ifs at e1 e2 <;> omega
  · have e1 := ha x
    rw [Multiset.count_add, Multiset.count_singleton] at e1
    split_ifs at e1 <;> omega

theorem cross_zero {i : ℕ} {ya : Perm (Fin n)} (h : SwapLen i ya) (g zb : Perm (Fin n))
    (hz : cyc zb + i < cyc g ∨ cyc g + i < cyc zb) :
    ∀ y', IsConj y' ya → ¬ IsConj (y' * g) zb := by
  intro y' hy' hcon
  obtain ⟨h3, h4, -⟩ := CH1 (h.of_isConj hy'.symm) g
  have h2 := cyc_eq_of_isConj hcon
  omega

/-- B first: a `(t+1)`-cycle cannot reach a pure split that destroys two orbits -/
theorem P1 {t : ℕ} {g yA yB : Perm (Fin n)} (hB : IsCyc (t + 1) yB)
    (hA : cyc (yA * g) = cyc g + t)
    (hnum : ¬ ∃ a ∈ parts g, t + 1 ≤ a ∧ parts g ≤ parts (yA * g) + {a}) :
    ∀ y', IsConj y' yB → ¬ IsConj (y' * g) (yA * g) := by
  intro y' hy' hcon
  apply hnum
  have h1 : IsCyc (t + 1) y' := hB.of_isConj hy'.symm
  have h2 : cyc (y' * g) = cyc g + t := by
    rw [cyc_eq_of_isConj hcon]
    exact hA
  obtain ⟨a, ha, hta, hle⟩ := CY_split_nec h1 g h2
  rw [isConj_iff_parts.mp hcon] at hle
  exact ⟨a, ha, hta, hle⟩

/-- A first: a `(t+1)`-cycle cannot reach a pure merge that creates two orbits -/
theorem P2 {t : ℕ} {g yA yB : Perm (Fin n)} (hA : IsCyc (t + 1) yA)
    (hB : cyc (yB * g) + t = cyc g)
    (hnum : ¬ ∃ m ∈ parts (yB * g), parts (yB * g) ≤ parts g + {m}) :
    ∀ y', IsConj y' yA → ¬ IsConj (y' * g) (yB * g) := by
  intro y' hy' hcon
  apply hnum
  have h1 : IsCyc (t + 1) y' := hA.of_isConj hy'.symm
  have h2 : cyc (y' * g) + t = cyc g := by
    rw [cyc_eq_of_isConj hcon]
    exact hB
  obtain ⟨m, hm, hle⟩ := CY_merge_nec h1 g h2
  rw [isConj_iff_parts.mp hcon] at hm hle
  exact ⟨m, hm, hle⟩


/-! ### ASM : assembly (T58).  Statements only. -/

/-- a triangular family of size at least `k` for the class of `g`:
rows `y a`, columns `y a * g`; earlier rows never reach later columns -/
def Tri (g : Perm (Fin n)) (k : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (rk : ι → ℕ) (y : ι → Perm (Fin n)),
    Function.Injective rk ∧ k ≤ Fintype.card ι ∧
      ∀ a b, rk a < rk b → ∀ y', IsConj y' (y a) → ¬ IsConj (y' * g) (y b * g)

theorem as_conj (c x : Perm (Fin n)) : IsConj (c * x * c⁻¹) x :=
  (isConj_iff.mpr ⟨c, rfl⟩).symm

theorem as_conj_inv (c x : Perm (Fin n)) : IsConj (c⁻¹ * x * c) x :=
  (isConj_iff.mpr ⟨c⁻¹, by rw [inv_inv]⟩).symm

theorem as_swapLen_cast {k k' : ℕ} {y : Perm (Fin n)} (h : SwapLen k y) (e : k = k') :
    SwapLen k' y := e ▸ h

theorem as_pair_le_of_ne {a b : ℕ} {s : Multiset ℕ} (hab : a ≠ b) (ha : 1 ≤ s.count a)
    (hb : 1 ≤ s.count b) : ({a, b} : Multiset ℕ) ≤ s := by
  refine Multiset.le_iff_count.mpr fun x => ?_
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  split_ifs <;> subst_vars <;> omega

theorem as_pair_le_of_two {a : ℕ} {s : Multiset ℕ} (h : 2 ≤ s.count a) :
    ({a, a} : Multiset ℕ) ≤ s := by
  refine Multiset.le_iff_count.mpr fun x => ?_
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  split_ifs <;> subst_vars <;> omega

theorem as_exists_max (s : Multiset ℕ) (h : 0 < Multiset.card s) :
    ∃ M ∈ s, ∀ x ∈ s, x ≤ M := by
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp h
  obtain ⟨M, hM, hmax⟩ :=
    Finset.exists_max_image s.toFinset id ⟨a, Multiset.mem_toFinset.mpr ha⟩
  exact ⟨M, Multiset.mem_toFinset.mp hM, fun x hx => hmax x (Multiset.mem_toFinset.mpr hx)⟩

/-- merge `k` fixed points into one orbit of size `k` with `k - 1` swaps -/
theorem as_merge_ones (g : Perm (Fin n)) : ∀ k, 1 ≤ k → Multiset.replicate k 1 ≤ parts g →
    ∃ y : Perm (Fin n), SwapLen (k - 1) y ∧
      parts (y * g) + Multiset.replicate k 1 = parts g + {k} := by
  intro k
  induction k with
  | zero =>
    intro h
    omega
  | succ k ih =>
    intro _ hle
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      exact ⟨1, SwapLen.one, by simp⟩
    · have hle' : Multiset.replicate k 1 ≤ parts g :=
        le_trans ((Multiset.replicate_le_replicate 1).mpr (Nat.le_succ k)) hle
      obtain ⟨y, hy, e1⟩ := ih hpos hle'
      have hc1 := Multiset.le_count_iff_replicate_le.mpr hle
      have c1 := fun x => congrArg (Multiset.count x) e1
      simp only [Multiset.count_add, Multiset.count_singleton, Multiset.count_replicate] at c1
      have hpair : ({k, 1} : Multiset ℕ) ≤ parts (y * g) := by
        by_cases hk1 : k = 1
        · rw [hk1]
          refine as_pair_le_of_two ?_
          have a := c1 1
          split_ifs at a <;> omega
        · refine as_pair_le_of_ne hk1 ?_ ?_
          · have a := c1 k
            split_ifs at a <;> omega
          · have a := c1 1
            split_ifs at a <;> omega
      obtain ⟨τ, hτ, e2⟩ := E_merge (y * g) hpair
      rw [← mul_assoc] at e2
      have c2 := fun x => congrArg (Multiset.count x) e2
      simp only [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons,
        Multiset.count_singleton] at c2
      refine ⟨τ * y, as_swapLen_cast (hy.swap_mul hτ) (by omega), ?_⟩
      refine Multiset.ext.mpr fun x => ?_
      have a1 := c1 x
      have a2 := c2 x
      simp only [Multiset.count_add, Multiset.count_singleton, Multiset.count_replicate]
      split_ifs at a1 a2 ⊢ <;> omega

theorem Tri.of_isConj {g g' : Perm (Fin n)} {k : ℕ} (h : Tri g k) (hc : IsConj g g') :
    Tri g' k := by
  obtain ⟨ι, inst, rk, y, hinj, hcard, hz⟩ := h
  obtain ⟨c, rfl⟩ := isConj_iff.mp hc
  refine ⟨ι, inst, rk, fun i => c * y i * c⁻¹, hinj, hcard, ?_⟩
  intro a b hab y' hy' hcon
  refine hz a b hab (c⁻¹ * y' * c) ?_ ?_
  · exact (as_conj_inv c y').trans (hy'.trans (as_conj c (y a)))
  · have e1 : c⁻¹ * y' * c * g = c⁻¹ * (y' * (c * g * c⁻¹)) * c := by group
    have e2 : y b * g = c⁻¹ * (c * y b * c⁻¹ * (c * g * c⁻¹)) * c := by group
    rw [e1, e2]
    exact (as_conj_inv c _).trans (hcon.trans (as_conj_inv c _).symm)

theorem Tri.mono {g : Perm (Fin n)} {k k' : ℕ} (h : Tri g k) (hk : k' ≤ k) : Tri g k' := by
  obtain ⟨ι, inst, rk, y, hinj, hcard, hz⟩ := h
  exact ⟨ι, inst, rk, y, hinj, hk.trans hcard, hz⟩

/-- tie `t` is resolved: a pure split row and a pure merge row of swap length `t`,
one of which never reaches the column of the other -/
def TieOK (g : Perm (Fin n)) (t : ℕ) : Prop :=
  ∃ yA yB : Perm (Fin n), SwapLen t yA ∧ cyc (yA * g) = cyc g + t ∧
    SwapLen t yB ∧ cyc (yB * g) + t = cyc g ∧
      ((∀ y', IsConj y' yB → ¬ IsConj (y' * g) (yA * g)) ∨
        (∀ y', IsConj y' yA → ¬ IsConj (y' * g) (yB * g)))

/-- general assembly: rows `yA i` (`cyc g + i ≤ n`, pure splits of swap length `i`),
`yB j` (`j ∈ J`, pure merges of swap length `j`) and extra rows `yX k` (`k ∈ K`, swap length `k`,
ranked after all `A`, `B` rows of length `≤ k` and before all rows of length `> k`) -/
theorem ASM_gen (g : Perm (Fin n)) (J K : Finset ℕ) (yA yB yX : ℕ → Perm (Fin n))
    (hA : ∀ i, cyc g + i ≤ n → SwapLen i (yA i) ∧ cyc (yA i * g) = cyc g + i)
    (hB : ∀ j ∈ J, SwapLen j (yB j) ∧ cyc (yB j * g) + j = cyc g)
    (hT : ∀ t ∈ J, cyc g + t ≤ n →
      (∀ y', IsConj y' (yB t) → ¬ IsConj (y' * g) (yA t * g)) ∨
        (∀ y', IsConj y' (yA t) → ¬ IsConj (y' * g) (yB t * g)))
    (hX : ∀ k ∈ K, SwapLen k (yX k))
    (hXA : ∀ k ∈ K, ∀ i, i ≤ k → cyc g + i ≤ n →
      ∀ y', IsConj y' (yA i) → ¬ IsConj (y' * g) (yX k * g))
    (hXB : ∀ k ∈ K, ∀ j ∈ J, j ≤ k →
      ∀ y', IsConj y' (yB j) → ¬ IsConj (y' * g) (yX k * g))
    (hXX : ∀ k ∈ K, ∀ k' ∈ K, k < k' →
      ∀ y', IsConj y' (yX k) → ¬ IsConj (y' * g) (yX k' * g)) :
    Tri g (n - cyc g + 1 + J.card + K.card) := by
  have hcl := cyc_le g
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Prop, ∀ t,
      P t ↔ ∀ y', IsConj y' (yB t) → ¬ IsConj (y' * g) (yA t * g) := ⟨_, fun _ => Iff.rfl⟩
  have hA' : ∀ i : Fin (n - cyc g + 1),
      SwapLen (i : ℕ) (yA i) ∧ cyc (yA i * g) = cyc g + i := fun i =>
    hA i (by have := i.2; omega)
  refine ⟨Fin (n - cyc g + 1) ⊕ (↥J ⊕ ↥K), inferInstance,
    Sum.elim (fun i => if P i then 3 * (i : ℕ) + 1 else 3 * (i : ℕ))
      (Sum.elim (fun j => if P j then 3 * (j : ℕ) else 3 * (j : ℕ) + 1)
        (fun k => 3 * (k : ℕ) + 2)),
    Sum.elim (fun i => yA i) (Sum.elim (fun j => yB j) (fun k => yX k)), ?_, ?_, ?_⟩
  · rintro (i | j | k) (i' | j' | k') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h
    · have e : (i : ℕ) = i' := by split_ifs at h <;> omega
      rw [Fin.ext e]
    · exfalso
      by_cases e : (i : ℕ) = j'
      · rw [e] at h
        split_ifs at h <;> omega
      · split_ifs at h <;> omega
    · exfalso
      split_ifs at h <;> omega
    · exfalso
      by_cases e : (j : ℕ) = i'
      · rw [e] at h
        split_ifs at h <;> omega
      · split_ifs at h <;> omega
    · have e : (j : ℕ) = j' := by split_ifs at h <;> omega
      rw [Subtype.ext e]
    · exfalso
      split_ifs at h <;> omega
    · exfalso
      split_ifs at h <;> omega
    · exfalso
      split_ifs at h <;> omega
    · have e : (k : ℕ) = k' := by omega
      rw [Subtype.ext e]
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  · rintro (i | j | k) (i' | j' | k') h y' hy' <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h hy' ⊢
    · have hlt : (i : ℕ) < i' := by
        by_cases e : (i : ℕ) = i'
        · rw [e] at h
          split_ifs at h <;> omega
        · split_ifs at h <;> omega
      exact cross_zero (hA' i).1 g _ (Or.inr (by have := (hA' i').2; omega)) y' hy'
    · rcases Nat.lt_or_ge i j' with hlt | hge
      · exact cross_zero (hA' i).1 g _ (Or.inl (by have := (hB j' j'.2).2; omega)) y' hy'
      · have e : (i : ℕ) = j' := by split_ifs at h <;> omega
        have hnP : ¬ P j' := by
          intro hPj
          rw [e, if_pos hPj, if_pos hPj] at h
          omega
        rcases hT j' j'.2 (by have := i.2; omega) with h1 | h1
        · exact absurd ((hP _).mpr h1) hnP
        · rw [e] at hy'
          exact h1 y' hy'
    · exact hXA k' k'.2 i (by split_ifs at h <;> omega) (by have := i.2; omega) y' hy'
    · rcases Nat.lt_or_ge j i' with hlt | hge
      · exact cross_zero (hB j j.2).1 g _ (Or.inr (by have := (hA' i').2; omega)) y' hy'
      · have e : (j : ℕ) = i' := by split_ifs at h <;> omega
        have hPj : P i' := by
          by_contra hPj
          rw [e, if_neg hPj, if_neg hPj] at h
          omega
        rw [e] at hy'
        exact (hP _).mp hPj y' hy'
    · have hlt : (j : ℕ) < j' := by
        by_cases e : (j : ℕ) = j'
        · rw [e] at h
          split_ifs at h <;> omega
        · split_ifs at h <;> omega
      exact cross_zero (hB j j.2).1 g _ (Or.inl (by have := (hB j' j'.2).2; omega)) y' hy'
    · exact hXB k' k'.2 j j.2 (by split_ifs at h <;> omega) y' hy'
    · have hlt : (k : ℕ) < i' := by split_ifs at h <;> omega
      exact cross_zero (hX k k.2) g _ (Or.inr (by have := (hA' i').2; omega)) y' hy'
    · have hlt : (k : ℕ) < j' := by split_ifs at h <;> omega
      exact cross_zero (hX k k.2) g _ (Or.inl (by have := (hB j' j'.2).2; omega)) y' hy'
    · exact hXX k k.2 k' k'.2 (by omega) y' hy'

/-- standard family: `A_i` for `i ≤ n - cyc g` and `B_j` for `j ∈ J` -/
theorem ASM (g : Perm (Fin n)) (J : Finset ℕ) (hJ : ∀ j ∈ J, j + 1 ≤ cyc g)
    (h : ∀ t ∈ J, cyc g + t ≤ n → TieOK g t) : Tri g (n - cyc g + 1 + J.card) := by
  have hex : ∀ t, ∃ yA yB : Perm (Fin n),
      (cyc g + t ≤ n → SwapLen t yA ∧ cyc (yA * g) = cyc g + t) ∧
      (t ∈ J → SwapLen t yB ∧ cyc (yB * g) + t = cyc g) ∧
      (t ∈ J → cyc g + t ≤ n →
        ((∀ y', IsConj y' yB → ¬ IsConj (y' * g) (yA * g)) ∨
          (∀ y', IsConj y' yA → ¬ IsConj (y' * g) (yB * g)))) := by
    intro t
    by_cases htie : t ∈ J ∧ cyc g + t ≤ n
    · obtain ⟨yA, yB, h1, h2, h3, h4, h5⟩ := h t htie.1 htie.2
      exact ⟨yA, yB, fun _ => ⟨h1, h2⟩, fun _ => ⟨h3, h4⟩, fun _ _ => h5⟩
    · have hA : ∃ yA : Perm (Fin n),
          cyc g + t ≤ n → SwapLen t yA ∧ cyc (yA * g) = cyc g + t := by
        by_cases hd : cyc g + t ≤ n
        · obtain ⟨y, hy⟩ := E_any_split g hd
          exact ⟨y, fun _ => hy⟩
        · exact ⟨1, fun h' => absurd h' hd⟩
      have hB : ∃ yB : Perm (Fin n),
          t ∈ J → SwapLen t yB ∧ cyc (yB * g) + t = cyc g := by
        by_cases hj : t ∈ J
        · obtain ⟨y, hy⟩ := E_any_merge g (hJ t hj)
          exact ⟨y, fun _ => hy⟩
        · exact ⟨1, fun h' => absurd h' hj⟩
      obtain ⟨yA, hyA⟩ := hA
      obtain ⟨yB, hyB⟩ := hB
      exact ⟨yA, yB, hyA, hyB, fun h1 h2 => absurd ⟨h1, h2⟩ htie⟩
  choose yA yB h1 h2 h3 using hex
  have key := ASM_gen g J ∅ yA yB (fun _ => 1) h1 h2 h3 (by simp) (by simp) (by simp)
    (by simp)
  simpa using key

/-! tie branches; `M` is the largest part -/

theorem tie_I (g : Perm (Fin n)) {t : ℕ} (ht : 2 ≤ t) (hd : cyc g + t ≤ n)
    (hl : t + 1 ≤ cyc g) (hI : ∀ x ∈ parts g, x ≤ t) : TieOK g t := by
  obtain ⟨yB, hB, hcB⟩ := CY_merge_ex g (by omega : 1 ≤ t) hl
  obtain ⟨yA, hA, hcA⟩ := E_any_split g hd
  refine ⟨yA, yB, hA, hcA, hB.swapLen, hcB, Or.inl (P1 hB hcA ?_)⟩
  rintro ⟨a, ha, hta, -⟩
  have := hI a ha
  omega

theorem tie_F (g : Perm (Fin n)) {t M : ℕ} (ht : 2 ≤ t) (hl : t + 1 ≤ cyc g)
    (hM : M ∈ parts g) (hmax : ∀ x ∈ parts g, x ≤ M) (hMt : t + 1 ≤ M)
    (h1 : t + 1 ≤ (parts g).count 1) : TieOK g t := by
  have _ := hl
  obtain ⟨yA, hA, hcA⟩ := CY_split_ex g (by omega : 1 ≤ t) hM hMt
  have hrep : Multiset.replicate t 1 ≤ parts g :=
    Multiset.le_count_iff_replicate_le.mp (by omega)
  obtain ⟨y1, hy1, e1⟩ := as_merge_ones g t (by omega) hrep
  have hM1 := Multiset.one_le_count_iff_mem.mpr hM
  have c1 := fun x => congrArg (Multiset.count x) e1
  simp only [Multiset.count_add, Multiset.count_singleton, Multiset.count_replicate] at c1
  have hpair : ({M, 1} : Multiset ℕ) ≤ parts (y1 * g) := by
    refine as_pair_le_of_ne (by omega) ?_ ?_
    · have a := c1 M
      split_ifs at a <;> omega
    · have a := c1 1
      split_ifs at a <;> omega
  obtain ⟨τ, hτ, e2⟩ := E_merge (y1 * g) hpair
  rw [← mul_assoc] at e2
  have c2 := fun x => congrArg (Multiset.count x) e2
  simp only [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons,
    Multiset.count_singleton] at c2
  have hM0 : (parts g).count (M + 1) = 0 :=
    Multiset.count_eq_zero.mpr fun h => by
      have := hmax _ h
      omega
  have hcB : cyc (τ * y1 * g) + t = cyc g := by
    have k1 := congrArg Multiset.card e1
    have k2 := congrArg Multiset.card e2
    simp only [Multiset.card_add, Multiset.card_singleton, Multiset.card_replicate,
      Multiset.card_pair] at k1 k2
    unfold cyc
    omega
  refine ⟨yA, τ * y1, hA.swapLen, hcA, as_swapLen_cast (hy1.swap_mul hτ) (by omega), hcB,
    Or.inr (P2 hA hcB ?_)⟩
  rintro ⟨m, -, hle⟩
  refine NUM (Or.inl ⟨M + 1, t, by omega, ?_, ?_⟩) ⟨m, hle⟩
  · have a1 := c1 (M + 1)
    have a2 := c2 (M + 1)
    split_ifs at a1 a2 <;> omega
  · have a1 := c1 t
    have a2 := c2 t
    split_ifs at a1 a2 <;> omega

theorem tie_Z1 (g : Perm (Fin n)) {t M b : ℕ} (ht : 2 ≤ t) (hl : t + 1 ≤ cyc g)
    (hM : M ∈ parts g) (hmax : ∀ x ∈ parts g, x ≤ M) (hMt : t + 1 ≤ M)
    (hb : b ∈ (parts g).erase M) (hb2 : 2 ≤ b) (hbne : b + t ≠ M + 1) : TieOK g t := by
  obtain ⟨yB, hB, hcB⟩ := CY_merge_ex g (by omega : 1 ≤ t) hl
  have hbM := hmax b (Multiset.mem_of_mem_erase hb)
  have hbc : 1 ≤ ((parts g).erase M).count b := Multiset.one_le_count_iff_mem.mpr hb
  have hbc' : (if b = M then 2 else 1) ≤ (parts g).count b := by
    split_ifs with h
    · rw [h] at hbc ⊢
      rw [Multiset.count_erase_self] at hbc
      omega
    · rwa [Multiset.count_erase_of_ne h] at hbc
  obtain ⟨y1, hy1, e1⟩ := E_peel g hM (s := t - 1) (by omega)
  have c1 := fun x => congrArg (Multiset.count x) e1
  simp only [Multiset.count_add, Multiset.count_singleton, Multiset.count_replicate] at c1
  have hb1 : b ∈ parts (y1 * g) := by
    refine Multiset.one_le_count_iff_mem.mp ?_
    have a := c1 b
    split_ifs at a hbc' <;> omega
  obtain ⟨y2, hy2, e2⟩ := E_peel (y1 * g) hb1 (s := 1) (by omega)
  rw [← mul_assoc] at e2
  have c2 := fun x => congrArg (Multiset.count x) e2
  simp only [Multiset.count_add, Multiset.count_singleton, Multiset.count_replicate] at c2
  have hcA : cyc (y2 * y1 * g) = cyc g + t := by
    have k1 := congrArg Multiset.card e1
    have k2 := congrArg Multiset.card e2
    simp only [Multiset.card_add, Multiset.card_singleton, Multiset.card_replicate] at k1 k2
    unfold cyc
    omega
  refine ⟨y2 * y1, yB, as_swapLen_cast (hy2.mul hy1) (by omega), hcA, hB.swapLen, hcB,
    Or.inl (P1 hB hcA ?_)⟩
  rintro ⟨a, -, -, hle⟩
  refine NUM ?_ ⟨a, hle⟩
  by_cases hbM' : b = M
  · refine Or.inr ⟨M, ?_⟩
    have a1 := c1 M
    have a2 := c2 M
    split_ifs at a1 a2 <;> omega
  · refine Or.inl ⟨M, b, Ne.symm hbM', ?_, ?_⟩
    · have a1 := c1 M
      have a2 := c2 M
      split_ifs at a1 a2 <;> omega
    · have a1 := c1 b
      have a2 := c2 b
      split_ifs at a1 a2 <;> omega

theorem tie_Z2 (g : Perm (Fin n)) {t M b : ℕ} (ht : 2 ≤ t) (hl : t + 1 ≤ cyc g)
    (hM : M ∈ parts g) (hmax : ∀ x ∈ parts g, x ≤ M) (hMt : t + 1 ≤ M)
    (hb : ({b, b} : Multiset ℕ) ≤ (parts g).erase M) (hb2 : 2 ≤ b) (hbe : b + t = M + 1) :
    TieOK g t := by
  obtain ⟨yB, hB, hcB⟩ := CY_merge_ex g (by omega : 1 ≤ t) hl
  have _ := hmax
  have hbne : b ≠ M := by omega
  have hbc : 2 ≤ (parts g).count b := by
    have h2 := Multiset.count_le_of_le b hb
    rw [Multiset.count_erase_of_ne hbne] at h2
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at h2
    split_ifs at h2 <;> omega
  obtain ⟨y1, hy1, e1⟩ := E_peel g hM (s := t - 2) (by omega)
  have c1 := fun x => congrArg (Multiset.count x) e1
  simp only [Multiset.count_add, Multiset.count_singleton, Multiset.count_replicate] at c1
  have hb1 : b ∈ parts (y1 * g) := by
    refine Multiset.one_le_count_iff_mem.mp ?_
    have a := c1 b
    split_ifs at a <;> omega
  obtain ⟨y2, hy2, e2⟩ := E_peel (y1 * g) hb1 (s := 1) (by omega)
  rw [← mul_assoc] at e2
  have c2 := fun x => congrArg (Multiset.count x) e2
  simp only [Multiset.count_add, Multiset.count_singleton, Multiset.count_replicate] at c2
  have hb2' : b ∈ parts (y2 * y1 * g) := by
    refine Multiset.one_le_count_iff_mem.mp ?_
    have a1 := c1 b
    have a2 := c2 b
    split_ifs at a1 a2 <;> omega
  obtain ⟨y3, hy3, e3⟩ := E_peel (y2 * y1 * g) hb2' (s := 1) (by omega)
  rw [← mul_assoc] at e3
  have c3 := fun x => congrArg (Multiset.count x) e3
  simp only [Multiset.count_add, Multiset.count_singleton, Multiset.count_replicate] at c3
  have hcA : cyc (y3 * (y2 * y1) * g) = cyc g + t := by
    have k1 := congrArg Multiset.card e1
    have k2 := congrArg Multiset.card e2
    have k3 := congrArg Multiset.card e3
    simp only [Multiset.card_add, Multiset.card_singleton, Multiset.card_replicate] at k1 k2 k3
    unfold cyc
    omega
  refine ⟨y3 * (y2 * y1), yB, as_swapLen_cast (hy3.mul (hy2.mul hy1)) (by omega), hcA,
    hB.swapLen, hcB, Or.inl (P1 hB hcA ?_)⟩
  rintro ⟨a, -, -, hle⟩
  refine NUM (Or.inr ⟨b, ?_⟩) ⟨a, hle⟩
  have a1 := c1 b
  have a2 := c2 b
  have a3 := c3 b
  split_ifs at a1 a2 a3 <;> omega

theorem tie_Z3 (g : Perm (Fin n)) {t M b : ℕ} (ht : 2 ≤ t) (hl : t + 1 ≤ cyc g)
    (hM : M ∈ parts g) (hmax : ∀ x ∈ parts g, x ≤ M) (hMt : t + 1 ≤ M)
    (hb : b ∈ (parts g).erase M) (hb3 : 3 ≤ b) (hbe : b + t = M + 1) : TieOK g t := by
  have _ := hmax
  have _ := hMt
  obtain ⟨yB, hB, hcB⟩ := CY_merge_ex g (by omega : 1 ≤ t) hl
  have hbne : b ≠ M := by omega
  have hbc : 1 ≤ (parts g).count b :=
    Multiset.one_le_count_iff_mem.mpr (Multiset.mem_of_mem_erase hb)
  obtain ⟨τ, hτ, e1⟩ := E_split g hM (k := 2) (by omega) (by omega)
  have c1 := fun x => congrArg (Multiset.count x) e1
  simp only [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons,
    Multiset.count_singleton] at c1
  have hm2 : M - 2 ∈ parts (τ * g) := by
    refine Multiset.one_le_count_iff_mem.mp ?_
    have a := c1 (M - 2)
    split_ifs at a <;> omega
  obtain ⟨y2, hy2, e2⟩ := E_peel (τ * g) hm2 (s := t - 2) (by omega)
  rw [← mul_assoc] at e2
  have c2 := fun x => congrArg (Multiset.count x) e2
  simp only [Multiset.count_add, Multiset.count_singleton, Multiset.count_replicate] at c2
  have hb2' : b ∈ parts (y2 * τ * g) := by
    refine Multiset.one_le_count_iff_mem.mp ?_
    have a1 := c1 b
    have a2 := c2 b
    split_ifs at a1 a2 <;> omega
  obtain ⟨y3, hy3, e3⟩ := E_peel (y2 * τ * g) hb2' (s := 1) (by omega)
  rw [← mul_assoc] at e3
  have c3 := fun x => congrArg (Multiset.count x) e3
  simp only [Multiset.count_add, Multiset.count_singleton, Multiset.count_replicate] at c3
  have hcA : cyc (y3 * (y2 * τ) * g) = cyc g + t := by
    have k1 := congrArg Multiset.card e1
    have k2 := congrArg Multiset.card e2
    have k3 := congrArg Multiset.card e3
    simp only [Multiset.card_add, Multiset.card_singleton, Multiset.card_replicate,
      Multiset.card_pair] at k1 k2 k3
    unfold cyc
    omega
  refine ⟨y3 * (y2 * τ), yB,
    as_swapLen_cast (hy3.mul (hy2.mul (SwapLen.of_isSwap hτ))) (by omega), hcA,
    hB.swapLen, hcB, Or.inl (P1 hB hcA ?_)⟩
  rintro ⟨a, -, -, hle⟩
  refine NUM (Or.inl ⟨M, b, Ne.symm hbne, ?_, ?_⟩) ⟨a, hle⟩
  · have a1 := c1 M
    have a2 := c2 M
    have a3 := c3 M
    split_ifs at a1 a2 a3 <;> omega
  · have a1 := c1 b
    have a2 := c2 b
    have a3 := c3 b
    split_ifs at a1 a2 a3 <;> omega

theorem tie_R (g : Perm (Fin n)) {t : ℕ} (ht : 3 ≤ t)
    (hp : parts g = {t + 1, 2} + Multiset.replicate t 1) : TieOK g t := by
  have c0 := fun x => congrArg (Multiset.count x) hp
  simp only [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons,
    Multiset.count_singleton, Multiset.count_replicate] at c0
  have hM : t + 1 ∈ parts g := by
    refine Multiset.one_le_count_iff_mem.mp ?_
    have a := c0 (t + 1)
    split_ifs at a <;> omega
  obtain ⟨yA, hA, hcA⟩ := CY_split_ex g (by omega : 1 ≤ t) hM (le_refl _)
  have hrep : Multiset.replicate t 1 ≤ parts g := by
    refine Multiset.le_count_iff_replicate_le.mp ?_
    have a := c0 1
    split_ifs at a <;> omega
  obtain ⟨y1, hy1, e1⟩ := as_merge_ones g t (by omega) hrep
  have c1 := fun x => congrArg (Multiset.count x) e1
  simp only [Multiset.count_add, Multiset.count_singleton, Multiset.count_replicate] at c1
  have hpair : ({t + 1, 2} : Multiset ℕ) ≤ parts (y1 * g) := by
    refine as_pair_le_of_ne (by omega) ?_ ?_
    · have a0 := c0 (t + 1)
      have a := c1 (t + 1)
      split_ifs at a0 a <;> omega
    · have a0 := c0 2
      have a := c1 2
      split_ifs at a0 a <;> omega
  obtain ⟨τ, hτ, e2⟩ := E_merge (y1 * g) hpair
  rw [← mul_assoc] at e2
  have c2 := fun x => congrArg (Multiset.count x) e2
  simp only [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons,
    Multiset.count_singleton] at c2
  have hcB : cyc (τ * y1 * g) + t = cyc g := by
    have k1 := congrArg Multiset.card e1
    have k2 := congrArg Multiset.card e2
    simp only [Multiset.card_add, Multiset.card_singleton, Multiset.card_replicate,
      Multiset.card_pair] at k1 k2
    unfold cyc
    omega
  refine ⟨yA, τ * y1, hA.swapLen, hcA, as_swapLen_cast (hy1.swap_mul hτ) (by omega), hcB,
    Or.inr (P2 hA hcB ?_)⟩
  rintro ⟨m, -, hle⟩
  refine NUM (Or.inl ⟨t + 3, t, by omega, ?_, ?_⟩) ⟨m, hle⟩
  · have a0 := c0 (t + 3)
    have a1 := c1 (t + 3)
    have a2 := c2 (t + 3)
    split_ifs at a0 a1 a2 <;> omega
  · have a0 := c0 t
    have a1 := c1 t
    have a2 := c2 t
    split_ifs at a0 a1 a2 <;> omega

/-- a permutation with one part `2` and all other parts `1` is a swap -/
theorem sp_swap_of_parts {z : Perm (Fin n)}
    (h : parts z = {2} + Multiset.replicate (n - 2) 1) :
    ∃ a b : Fin n, a ≠ b ∧ z = swap a b := by
  have h1 : IsCyc 2 z := (isCyc_iff_parts (le_refl 2)).mpr h
  exact Perm.card_support_eq_two.mp h1.2

/-- an involution has all parts at most `2` -/
theorem sp_parts_le_two {y : Perm (Fin n)} (hyy : y * y = 1) {m : ℕ} (hm : m ∈ parts y) :
    m ≤ 2 := by
  obtain ⟨a, rfl⟩ := exists_sz_of_mem_parts hm
  refine Function.IsPeriodicPt.minimalPeriod_le (by norm_num) ?_
  show y (y a) = a
  rw [← Perm.mul_apply, hyy, Perm.one_apply]

/-- one swap cannot destroy all parts `≥ 3` of a permutation that has a part `≥ 5` -/
theorem sp_big_part (σ : Perm (Fin n)) {a b : Fin n} (hab : a ≠ b) {T : ℕ} (hT : 5 ≤ T)
    (hm : T ∈ parts σ) : ∃ m ∈ parts (swap a b * σ), 3 ≤ m := by
  obtain ⟨c, hc⟩ := exists_sz_of_mem_parts hm
  by_cases h : σ.SameCycle a b
  · obtain ⟨hs, -, hsub, hsum, -⟩ := split_step σ hab h
    by_cases hac : σ.SameCycle a c
    · have e := sz_eq_of_sameCycle hac
      by_cases h3 : 3 ≤ sz (swap a b * σ) a
      · exact ⟨_, sz_mem_parts _ a, h3⟩
      · exact ⟨_, sz_mem_parts _ b, by omega⟩
    · have hK := (K_merge (swap a b * σ) hs).2.1 c
      rw [swap_mul_self_mul] at hK
      rw [if_neg] at hK
      · exact ⟨_, sz_mem_parts _ c, by omega⟩
      · rintro (h1 | h1)
        · exact hac (hsub _ _ h1)
        · exact hac (h.trans (hsub _ _ h1))
  · have hK := (K_merge σ h).2.1 c
    refine ⟨_, sz_mem_parts _ c, ?_⟩
    rw [hK]
    split_ifs with h1
    · rcases h1 with h1 | h1
      · have := sz_eq_of_sameCycle h1
        omega
      · have := sz_eq_of_sameCycle h1
        omega
    · omega

/-- a product of `s` pairwise disjoint swaps, each joining a point of the orbit of `a₀`
to a new orbit: an involution that merges `s + 1` orbits into one -/
theorem sp_invol_merge (g : Perm (Fin n)) (a₀ : Fin n) :
    ∀ s, s + 1 ≤ sz g a₀ → s + 1 ≤ cyc g →
    ∃ y : Perm (Fin n), SwapLen s y ∧ y * y = 1 ∧ cyc (y * g) + s = cyc g ∧
      (∀ u, g.SameCycle a₀ u → (y * g).SameCycle a₀ u) ∧
      (∀ u, y u ≠ u → (y * g).SameCycle a₀ u) ∧
      (Finset.univ.filter fun u => g.SameCycle a₀ u ∧ y u ≠ u).card ≤ s := by
  intro s
  induction s with
  | zero =>
    intro _ _
    refine ⟨1, SwapLen.one, by simp, by simp, fun u hu => by simpa using hu,
      fun u hu => absurd rfl hu, ?_⟩
    simp
  | succ s ih =>
    intro hs1 hs2
    obtain ⟨y, hy, hyy, hcy, h4, h5, h6⟩ := ih (by omega) (by omega)
    obtain ⟨q, hq⟩ := exists_not_sameCycle (y * g) (by omega) a₀
    have hyq : y q = q := by
      by_contra hne
      exact hq (h5 q hne)
    have hgq : ¬ g.SameCycle a₀ q := fun h => hq (h4 q h)
    have hex : ∃ p, g.SameCycle a₀ p ∧ y p = p := by
      by_contra hcon
      have hall : ∀ u, g.SameCycle a₀ u → y u ≠ u := fun u hu hyu => hcon ⟨u, hu, hyu⟩
      have hsub : (Finset.univ.filter fun u => g.SameCycle a₀ u) ⊆
          (Finset.univ.filter fun u => g.SameCycle a₀ u ∧ y u ≠ u) := by
        intro u hu
        rw [Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, hu.2, hall u hu.2⟩
      have := Finset.card_le_card hsub
      rw [card_sameCycle] at this
      omega
    obtain ⟨p, hgp, hyp⟩ := hex
    have hpq : p ≠ q := fun e => hgq (e ▸ hgp)
    have hnot : ¬ (y * g).SameCycle p q := fun h => hq ((h4 p hgp).trans h)
    have hcomm : y * swap p q = swap p q * y := by
      have h1 := swap_apply_apply y p q
      rw [hyp, hyq] at h1
      calc y * swap p q = y * swap p q * y⁻¹ * y := by group
        _ = swap p q * y := by rw [← h1]
    have hK := (K_merge (y * g) hnot).1
    refine ⟨swap p q * y, hy.swap_mul ⟨p, q, hpq, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mul_assoc, ← mul_assoc y, hcomm, mul_assoc, hyy, mul_one, swap_mul_self]
    · have := merge_cyc (y * g) hnot
      rw [mul_assoc]
      omega
    · intro u hu
      rw [mul_assoc]
      exact merge_sameCycle _ hnot (h4 u hu)
    · intro u hu
      rw [mul_assoc]
      by_cases hyu : y u = u
      · rw [Perm.mul_apply, hyu] at hu
        rcases eq_or_eq_of_swap_apply_ne_self hu with e | e
        · rw [e]
          exact merge_sameCycle _ hnot (h4 p hgp)
        · rw [e, hK]
          exact Or.inr ⟨Or.inl (h4 p hgp).symm, Or.inr (Perm.SameCycle.refl _ _)⟩
      · exact merge_sameCycle _ hnot (h5 u hyu)
    · have hsub : (Finset.univ.filter fun u => g.SameCycle a₀ u ∧ (swap p q * y) u ≠ u) ⊆
          insert p (Finset.univ.filter fun u => g.SameCycle a₀ u ∧ y u ≠ u) := by
        intro u hu
        rw [Finset.mem_filter] at hu
        rw [Finset.mem_insert, Finset.mem_filter]
        by_cases hyu : y u = u
        · have hu2 := hu.2.2
          rw [Perm.mul_apply, hyu] at hu2
          rcases eq_or_eq_of_swap_apply_ne_self hu2 with e | e
          · exact Or.inl e
          · exact absurd (e ▸ hu.2.1) hgq
        · exact Or.inr ⟨hu.1, hu.2.1, hyu⟩
      have h7 := Finset.card_le_card hsub
      have h8 := Finset.card_insert_le p
        (Finset.univ.filter fun u => g.SameCycle a₀ u ∧ y u ≠ u)
      omega

theorem tie_P3 (g : Perm (Fin n)) {t : ℕ} (ht : 4 ≤ t)
    (hp : parts g = {t + 1, 2} + Multiset.replicate (t - 1) 1) : TieOK g t := by
  have hT : t + 1 ∈ parts g := by
    rw [hp]
    simp
  have hcg : cyc g = t + 1 := by
    unfold cyc
    rw [hp, Multiset.card_add, Multiset.card_pair, Multiset.card_replicate]
    omega
  have hn : n = 2 * t + 2 := by
    have h := parts_sum g
    rw [hp, Multiset.sum_add, Multiset.insert_eq_cons, Multiset.sum_cons,
      Multiset.sum_singleton, Multiset.sum_replicate, smul_eq_mul, mul_one] at h
    omega
  obtain ⟨a₀, ha₀⟩ := exists_sz_of_mem_parts hT
  obtain ⟨yB, hyB, hyy, hcB, -, -, -⟩ := sp_invol_merge g a₀ t (by omega) (by omega)
  obtain ⟨yA, hyA, heq⟩ := E_peel g hT (s := t) (by omega)
  have e1 : t + 1 - t = 1 := by omega
  rw [e1] at heq
  have hpA : parts (yA * g) = {2} + Multiset.replicate (n - 2) 1 := by
    refine Multiset.ext.mpr fun x => ?_
    have h1 := congrArg (Multiset.count x) heq
    have h2 := congrArg (Multiset.count x) hp
    simp only [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons,
      Multiset.count_singleton, Multiset.count_replicate] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> omega
  have hcA : cyc (yA * g) = cyc g + t := by
    rw [hcg]
    unfold cyc
    rw [hpA, Multiset.card_add, Multiset.card_singleton, Multiset.card_replicate]
    omega
  refine ⟨yA, yB, hyA, hcA, hyB, hcB, Or.inl ?_⟩
  intro y' hy' hcon
  have hpz : parts (y' * g) = {2} + Multiset.replicate (n - 2) 1 := by
    rw [isConj_iff_parts.mp hcon, hpA]
  obtain ⟨a, b, hab, hz⟩ := sp_swap_of_parts hpz
  have hy'eq : y' = swap a b * g⁻¹ := by
    rw [← hz, mul_inv_cancel_right]
  obtain ⟨m, hm, hm3⟩ := sp_big_part g⁻¹ hab (T := t + 1) (by omega)
    (by rw [parts_inv']; exact hT)
  rw [← hy'eq, isConj_iff_parts.mp hy'] at hm
  have := sp_parts_le_two hyy hm
  omega

/-- the four classes with their own families -/
def IsExc (μ : Multiset ℕ) : Prop :=
  μ = {3, 1, 1} ∨ μ = {3, 2, 1} ∨ μ = {3, 2, 1, 1} ∨ μ = {4, 2, 1, 1}

/-- one big cycle and `k ≥ 2` fixed points, `M ≥ k + 1`, `M ≥ 4` -/
def IsHook (μ : Multiset ℕ) : Prop :=
  ∃ M k : ℕ, 2 ≤ k ∧ k + 1 ≤ M ∧ 4 ≤ M ∧ μ = {M} + Multiset.replicate k 1

theorem tie_all (g : Perm (Fin n)) (he : ¬ IsExc (parts g)) (hh : ¬ IsHook (parts g))
    {t : ℕ} (ht : 2 ≤ t) (hd : cyc g + t ≤ n) (hl : t + 1 ≤ cyc g) : TieOK g t := by
  obtain ⟨M, hM, hmax⟩ := as_exists_max (parts g) (by show 0 < cyc g; omega)
  by_cases hMt : M ≤ t
  · exact tie_I g ht hd hl fun x hx => (hmax x hx).trans hMt
  by_cases h1 : t + 1 ≤ (parts g).count 1
  · exact tie_F g ht hl hM hmax (by omega) h1
  by_cases hZ1 : ∃ b ∈ (parts g).erase M, 2 ≤ b ∧ b + t ≠ M + 1
  · obtain ⟨b, hb, hb2, hbne⟩ := hZ1
    exact tie_Z1 g ht hl hM hmax (by omega) hb hb2 hbne
  obtain ⟨bs, hbs⟩ : ∃ bs, bs + t = M + 1 := ⟨M + 1 - t, by omega⟩
  have hcons : M ::ₘ (parts g).erase M = parts g := Multiset.cons_erase hM
  have hsplit : ((parts g).erase M).filter (fun x => 2 ≤ x) +
      ((parts g).erase M).filter (fun x => ¬ 2 ≤ x) = (parts g).erase M :=
    Multiset.filter_add_not _ _
  have hF : ((parts g).erase M).filter (fun x => 2 ≤ x) =
      Multiset.replicate (Multiset.card (((parts g).erase M).filter (fun x => 2 ≤ x))) bs :=
    Multiset.eq_replicate_card.mpr fun x hx => by
      obtain ⟨hxe, hx2⟩ := Multiset.mem_filter.mp hx
      by_contra hne
      exact hZ1 ⟨x, hxe, hx2, by omega⟩
  have hG : ((parts g).erase M).filter (fun x => ¬ 2 ≤ x) =
      Multiset.replicate
        (Multiset.card (((parts g).erase M).filter (fun x => ¬ 2 ≤ x))) 1 :=
    Multiset.eq_replicate_card.mpr fun x hx => by
      obtain ⟨hxe, hx2⟩ := Multiset.mem_filter.mp hx
      have := parts_pos (Multiset.mem_of_mem_erase hxe)
      omega
  obtain ⟨c2, hc2⟩ : ∃ c,
      Multiset.card (((parts g).erase M).filter (fun x => 2 ≤ x)) = c := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c,
      Multiset.card (((parts g).erase M).filter (fun x => ¬ 2 ≤ x)) = c := ⟨_, rfl⟩
  rw [hc2] at hF
  rw [hc1] at hG
  have he' : (parts g).erase M = Multiset.replicate c2 bs + Multiset.replicate c1 1 := by
    rw [← hF, ← hG, hsplit]
  have hμ : parts g = M ::ₘ (Multiset.replicate c2 bs + Multiset.replicate c1 1) := by
    rw [← he', hcons]
  have hbs2 : 2 ≤ bs := by omega
  have cμ := fun x => congrArg (Multiset.count x) hμ
  simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_replicate] at cμ
  have kμ := congrArg Multiset.card hμ
  simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate] at kμ
  have hℓ : cyc g = c2 + c1 + 1 := kμ
  have hc1t : c1 ≤ t := by
    have a := cμ 1
    split_ifs at a <;> omega
  rcases Nat.lt_or_ge c2 2 with hc2lt | hc2ge
  swap
  · refine tie_Z2 g ht hl hM hmax (by omega) ?_ hbs2 hbs
    rw [he']
    exact le_trans (as_pair_le_of_two (by rw [Multiset.count_replicate_self]; exact hc2ge))
      (Multiset.le_add_right _ _)
  rcases Nat.eq_zero_or_pos c2 with h0 | hpos
  · exfalso
    by_cases hM4 : 4 ≤ M
    · refine hh ⟨M, t, ht, by omega, hM4, ?_⟩
      rw [hμ]
      refine Multiset.ext.mpr fun x => ?_
      simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_singleton,
        Multiset.count_replicate]
      split_ifs <;> omega
    · refine he (Or.inl ?_)
      rw [hμ]
      refine Multiset.ext.mpr fun x => ?_
      simp only [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons,
        Multiset.count_singleton, Multiset.count_replicate]
      split_ifs <;> omega
  by_cases hbs3 : 3 ≤ bs
  · refine tie_Z3 g ht hl hM hmax (by omega) ?_ hbs3 hbs
    rw [he']
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
  by_cases hc1e : c1 = t
  · by_cases ht3 : 3 ≤ t
    · refine tie_R g ht3 ?_
      rw [hμ]
      refine Multiset.ext.mpr fun x => ?_
      simp only [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons,
        Multiset.count_singleton, Multiset.count_replicate]
      split_ifs <;> omega
    · exfalso
      refine he (Or.inr (Or.inr (Or.inl ?_)))
      rw [hμ]
      refine Multiset.ext.mpr fun x => ?_
      simp only [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons,
        Multiset.count_singleton, Multiset.count_replicate]
      split_ifs <;> omega
  · by_cases ht4 : 4 ≤ t
    · refine tie_P3 g ht4 ?_
      rw [hμ]
      refine Multiset.ext.mpr fun x => ?_
      simp only [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons,
        Multiset.count_singleton, Multiset.count_replicate]
      split_ifs <;> omega
    · exfalso
      by_cases ht3 : t = 3
      · refine he (Or.inr (Or.inr (Or.inr ?_)))
        rw [hμ]
        refine Multiset.ext.mpr fun x => ?_
        simp only [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons,
          Multiset.count_singleton, Multiset.count_replicate]
        split_ifs <;> omega
      · refine he (Or.inr (Or.inl ?_))
        rw [hμ]
        refine Multiset.ext.mpr fun x => ?_
        simp only [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons,
          Multiset.count_singleton, Multiset.count_replicate]
        split_ifs <;> omega

theorem tri_std (hn : 2 < n) (g : Perm (Fin n)) (he : ¬ IsExc (parts g))
    (hh : ¬ IsHook (parts g)) : Tri g (n - 1) := by
  have hcl := cyc_le g
  have key := ASM g (Finset.Icc 2 (cyc g - 1))
    (fun j hj => by
      have := Finset.mem_Icc.mp hj
      omega)
    (fun t ht hd => tie_all g he hh (Finset.mem_Icc.mp ht).1 hd (by
      have := Finset.mem_Icc.mp ht
      omega))
  refine key.mono ?_
  rw [Nat.card_Icc]
  omega

/-- merge `j + 1` fixed points into one part by `j` swaps -/
theorem sp_merge_ones (h : Perm (Fin n)) :
    ∀ j, Multiset.replicate (j + 1) 1 ≤ parts h →
    ∃ y : Perm (Fin n), SwapLen j y ∧
      parts (y * h) + Multiset.replicate (j + 1) 1 = parts h + {j + 1} := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨1, SwapLen.one, by simp⟩
  | succ j ih =>
    intro hle
    have hle' : Multiset.replicate (j + 1) 1 ≤ parts h := by
      refine Multiset.le_iff_count.mpr fun x => ?_
      have h2 := Multiset.le_iff_count.mp hle x
      simp only [Multiset.count_replicate] at h2 ⊢
      split_ifs at h2 ⊢ <;> omega
    obtain ⟨y, hy, heq⟩ := ih hle'
    have hpair : ({j + 1, 1} : Multiset ℕ) ≤ parts (y * h) := by
      refine Multiset.le_iff_count.mpr fun x => ?_
      have h1 := congrArg (Multiset.count x) heq
      have h2 := Multiset.le_iff_count.mp hle x
      simp only [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons,
        Multiset.count_singleton, Multiset.count_replicate] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> omega
    obtain ⟨τ, hτ, hτeq⟩ := E_merge (y * h) hpair
    refine ⟨τ * y, hy.swap_mul hτ, ?_⟩
    rw [mul_assoc]
    refine Multiset.ext.mpr fun x => ?_
    have h1 := congrArg (Multiset.count x) hτeq
    have h2 := congrArg (Multiset.count x) heq
    simp only [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons,
      Multiset.count_singleton, Multiset.count_replicate] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> omega

/-- hook class, column `{2, M - 2, k}`: a row of swap length `i ≤ k` reaching it has `i = k` -/
theorem sp_hook_len {g y' : Perm (Fin n)} {M k i : ℕ} (hMk : k + 1 ≤ M)
    (hM : 4 ≤ M) (hp : parts g = {M} + Multiset.replicate k 1) (hsl : SwapLen i y')
    (hik : i ≤ k) (hpz : parts (y' * g) = {2, M - 2, k}) : i = k := by
  have hcg : cyc g = k + 1 := by
    unfold cyc
    rw [hp, Multiset.card_add, Multiset.card_singleton, Multiset.card_replicate]
    omega
  have hcz : cyc (y' * g) = 3 := by
    unfold cyc
    rw [hpz]
    simp
  obtain ⟨h1, -, h3⟩ := CH1 hsl g
  rw [hcz, hcg] at h1 h3
  by_contra hne
  have hi : i + 2 = k := by
    obtain ⟨r, hr⟩ := h3
    omega
  have hch := CH3 hsl g (by omega)
  have hMmem : M ∈ parts g := by
    rw [hp]
    simp
  obtain ⟨a, ha⟩ := exists_sz_of_mem_parts hMmem
  have hsub : (Finset.univ.filter fun u => g.SameCycle a u) ⊆
      (Finset.univ.filter fun u => (y' * g).SameCycle a u) := by
    intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, hch a u hu.2⟩
  have hle := Finset.card_le_card hsub
  rw [card_sameCycle, card_sameCycle, ha] at hle
  have hmem := sz_mem_parts (y' * g) a
  rw [hpz] at hmem
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  omega

/-- hook class, column `{2, M - 2, k}`: a `(k + 1)`-cycle row does not reach it -/
theorem sp_hook_cyc {g y' : Perm (Fin n)} {M k : ℕ} (hk : 2 ≤ k)
    (hM : 4 ≤ M) (hp : parts g = {M} + Multiset.replicate k 1) (hy : IsCyc (k + 1) y')
    (hpz : parts (y' * g) = {2, M - 2, k}) : False := by
  have hcg : cyc g = k + 1 := by
    unfold cyc
    rw [hp, Multiset.card_add, Multiset.card_singleton, Multiset.card_replicate]
    omega
  have hcz : cyc (y' * g) = 3 := by
    unfold cyc
    rw [hpz]
    simp
  have hnofix : ∀ u, (y' * g) u ≠ u := by
    intro u hu
    have h1 := sz_mem_parts (y' * g) u
    rw [(sz_eq_one_iff _ u).mpr hu, hpz] at h1
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1
    omega
  have hF : (Finset.univ.filter fun u => sz g u = 1).card = k := by
    rw [← K0 g 1, hp, Multiset.count_add, Multiset.count_singleton, Multiset.count_replicate,
      if_neg (by omega), if_pos rfl]
    omega
  have hFsub : (Finset.univ.filter fun u => sz g u = 1) ⊆ y'.support := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have hgu := (sz_eq_one_iff g u).mp hu.2
    rw [Perm.mem_support]
    intro hyu
    apply hnofix u
    rw [Perm.mul_apply, hgu, hyu]
  have hcard : (y'.support \ (Finset.univ.filter fun u => sz g u = 1)).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hFsub, hy.2, hF]
    omega
  have hinj : ∀ u ∈ y'.support, ∀ v ∈ y'.support, g.SameCycle u v → u = v := by
    intro u hu v hv huv
    by_cases hgu : g u = u
    · exact huv.eq_of_left hgu
    · by_cases hgv : g v = v
      · exact (huv.symm.eq_of_left hgv).symm
      · refine Finset.card_le_one.mp hcard u ?_ v ?_
        · rw [Finset.mem_sdiff, Finset.mem_filter]
          exact ⟨hu, fun h => hgu ((sz_eq_one_iff g u).mp h.2)⟩
        · rw [Finset.mem_sdiff, Finset.mem_filter]
          exact ⟨hv, fun h => hgv ((sz_eq_one_iff g v).mp h.2)⟩
  have := CY_full_merge hy g hinj
  omega

theorem tri_hook (g : Perm (Fin n)) {M k : ℕ} (hk : 2 ≤ k) (hMk : k + 1 ≤ M) (hM : 4 ≤ M)
    (hp : parts g = {M} + Multiset.replicate k 1) : Tri g (n - 1) := by
  have hMmem : M ∈ parts g := by
    rw [hp]
    simp
  have hcg : cyc g = k + 1 := by
    unfold cyc
    rw [hp, Multiset.card_add, Multiset.card_singleton, Multiset.card_replicate]
    omega
  have hn : n = M + k := by
    have h := parts_sum g
    rw [hp, Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_replicate, smul_eq_mul,
      mul_one] at h
    omega
  have hmax : ∀ x ∈ parts g, x ≤ M := by
    intro x hx
    rw [hp, Multiset.mem_add, Multiset.mem_singleton] at hx
    rcases hx with hx | hx
    · omega
    · have := Multiset.eq_of_mem_replicate hx
      omega
  have hc1 : (parts g).count 1 = k := by
    rw [hp, Multiset.count_add, Multiset.count_singleton, Multiset.count_replicate,
      if_neg (by omega), if_pos rfl]
    omega
  have hkk : k - 1 + 1 = k := by omega
  -- the extra column: parts `{2, M - 2, k}`
  obtain ⟨τ, hτ, hτeq⟩ := E_split g hMmem (k := 2) (by omega) (by omega)
  have hpτ : parts (τ * g) = {2, M - 2} + Multiset.replicate k 1 := by
    refine Multiset.ext.mpr fun x => ?_
    have h1 := congrArg (Multiset.count x) hτeq
    have h2 := congrArg (Multiset.count x) hp
    simp only [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons,
      Multiset.count_singleton, Multiset.count_replicate] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> omega
  have hle1 : Multiset.replicate (k - 1 + 1) 1 ≤ parts (τ * g) := by
    rw [hkk, hpτ]
    exact Multiset.le_add_left _ _
  obtain ⟨y1, hy1, hy1eq⟩ := sp_merge_ones (τ * g) (k - 1) hle1
  rw [hkk] at hy1eq
  have hpX : parts (y1 * τ * g) = {2, M - 2, k} := by
    rw [mul_assoc]
    refine Multiset.ext.mpr fun x => ?_
    have h1 := congrArg (Multiset.count x) hy1eq
    have h2 := congrArg (Multiset.count x) hpτ
    simp only [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons,
      Multiset.count_singleton, Multiset.count_replicate] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> omega
  have hslX : SwapLen k (y1 * τ) := by
    have := SwapLen.mul hy1 (SwapLen.of_isSwap hτ)
    rwa [hkk] at this
  -- the cycle row of length `k`
  obtain ⟨yC, hyC, hcC⟩ := CY_split_ex g (t := k) (by omega) hMmem hMk
  -- generic split rows
  have hS : ∀ i, ∃ y : Perm (Fin n),
      cyc g + i ≤ n → SwapLen i y ∧ cyc (y * g) = cyc g + i := by
    intro i
    by_cases hi : cyc g + i ≤ n
    · obtain ⟨y, hy⟩ := E_any_split g hi
      exact ⟨y, fun _ => hy⟩
    · exact ⟨1, fun h => absurd h hi⟩
  choose yS hyS using hS
  -- tie rows
  have hTie : ∀ t, ∃ yA yB : Perm (Fin n), t ∈ Finset.Icc 2 (k - 1) →
      SwapLen t yA ∧ cyc (yA * g) = cyc g + t ∧ SwapLen t yB ∧ cyc (yB * g) + t = cyc g ∧
      ((∀ y', IsConj y' yB → ¬ IsConj (y' * g) (yA * g)) ∨
        (∀ y', IsConj y' yA → ¬ IsConj (y' * g) (yB * g))) := by
    intro t
    by_cases ht : t ∈ Finset.Icc 2 (k - 1)
    · have ht' := Finset.mem_Icc.mp ht
      obtain ⟨yA, yB, h⟩ :=
        tie_F g (t := t) ht'.1 (by omega) hMmem hmax (by omega) (by omega)
      exact ⟨yA, yB, fun _ => h⟩
    · exact ⟨1, 1, fun h => absurd h ht⟩
  choose fA fB hf using hTie
  have hkJ : k ∉ Finset.Icc 2 (k - 1) := by
    rw [Finset.mem_Icc]
    omega
  obtain ⟨yA, hyA_def⟩ : ∃ yA : ℕ → Perm (Fin n), ∀ i, yA i =
      if i ∈ Finset.Icc 2 (k - 1) then fA i else if i = k then yC else yS i :=
    ⟨_, fun _ => rfl⟩
  have hA : ∀ i, cyc g + i ≤ n → SwapLen i (yA i) ∧ cyc (yA i * g) = cyc g + i := by
    intro i hi
    rw [hyA_def]
    split_ifs with h1 h2
    · exact ⟨(hf i h1).1, (hf i h1).2.1⟩
    · rw [h2]
      exact ⟨hyC.swapLen, hcC⟩
    · exact hyS i hi
  have h : Tri g (n - cyc g + 1 + (Finset.Icc 2 (k - 1)).card + ({k} : Finset ℕ).card) := by
    refine ASM_gen g (Finset.Icc 2 (k - 1)) {k} yA fB (fun _ => y1 * τ) hA ?_ ?_ ?_ ?_ ?_ ?_
    · intro j hj
      exact ⟨(hf j hj).2.2.1, (hf j hj).2.2.2.1⟩
    · intro t ht _
      have := (hf t ht).2.2.2.2
      rw [hyA_def, if_pos ht]
      exact this
    · intro k' hk'
      rw [Finset.mem_singleton.mp hk']
      exact hslX
    · intro k' hk' i hik hi y' hy' hcon
      have e := Finset.mem_singleton.mp hk'
      rw [e] at hik
      have hpz : parts (y' * g) = {2, M - 2, k} := by
        rw [isConj_iff_parts.mp hcon]
        exact hpX
      have hsl : SwapLen i y' := (hA i hi).1.of_isConj hy'.symm
      have hi_eq := sp_hook_len hMk hM hp hsl hik hpz
      rw [hi_eq, hyA_def, if_neg hkJ, if_pos rfl] at hy'
      exact sp_hook_cyc hk hM hp (hyC.of_isConj hy'.symm) hpz
    · intro k' hk' j hj hjk y' hy' hcon
      have e := Finset.mem_singleton.mp hk'
      rw [e] at hjk
      have hpz : parts (y' * g) = {2, M - 2, k} := by
        rw [isConj_iff_parts.mp hcon]
        exact hpX
      have hsl : SwapLen j y' := (hf j hj).2.2.1.of_isConj hy'.symm
      have := sp_hook_len hMk hM hp hsl hjk hpz
      rw [Finset.mem_Icc] at hj
      omega
    · intro k1 hk1 k2 hk2 hlt
      rw [Finset.mem_singleton] at hk1 hk2
      omega
  have e : n - cyc g + 1 + (Finset.Icc 2 (k - 1)).card + ({k} : Finset ℕ).card = n - 1 := by
    rw [Nat.card_Icc, Finset.card_singleton, hcg, hn]
    omega
  rw [e] at h
  exact h

/-! ### EXC : the four classes with concrete families -/

/-- `lab` labels the orbits of `σ`, and `μ` is its cycle type -/
def Desc (σ : Perm (Fin n)) (lab : Fin n → ℕ) (μ : Multiset ℕ) : Prop :=
  (∀ u v, σ.SameCycle u v ↔ lab u = lab v) ∧ parts σ = μ

theorem desc_one (hn : 0 < n) :
    Desc (1 : Perm (Fin n)) (fun u => u.val) (Multiset.replicate n 1) := by
  refine ⟨fun u v => ?_, ?_⟩
  · rw [Equiv.Perm.sameCycle_one, Fin.val_inj]
  · rw [parts_one_eq (⟨0, hn⟩ : Fin n)]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [Multiset.replicate_succ]

/-- one more swap joining two different orbits -/
theorem desc_step {σ : Perm (Fin n)} {lab lab' : Fin n → ℕ} {μ μ' : Multiset ℕ} {a b : Fin n}
    (sa sb : ℕ) (h : Desc σ lab μ) (hab : lab a ≠ lab b)
    (hsa : (Finset.univ.filter fun v => lab v = lab a).card = sa)
    (hsb : (Finset.univ.filter fun v => lab v = lab b).card = sb)
    (hl : ∀ u, lab' u = if lab u = lab b then lab a else lab u)
    (hμ : μ' + {sa, sb} = μ + {sa + sb}) : Desc (swap a b * σ) lab' μ' := by
  obtain ⟨h1, h2⟩ := h
  have hnc : ¬ σ.SameCycle a b := fun hc => hab ((h1 a b).mp hc)
  obtain ⟨k1, -, k3⟩ := K_merge σ hnc
  have ea : sz σ a = sa := by
    rw [← card_sameCycle, ← hsa]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h1 a v]
    exact eq_comm
  have eb : sz σ b = sb := by
    rw [← card_sameCycle, ← hsb]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h1 b v]
    exact eq_comm
  refine ⟨fun u v => ?_, ?_⟩
  · rw [k1 u v, h1 u v, h1 a u, h1 b u, h1 a v, h1 b v, hl u, hl v]
    split_ifs with hu hv hv
    · constructor
      · intro _; rfl
      · intro _; exact Or.inr ⟨Or.inr hu.symm, Or.inr hv.symm⟩
    · constructor
      · rintro (h | ⟨_, h | h⟩)
        · exact absurd (h.symm.trans hu) hv
        · exact h
        · exact absurd h.symm hv
      · intro h; exact Or.inr ⟨Or.inr hu.symm, Or.inl h⟩
    · constructor
      · rintro (h | ⟨h | h, _⟩)
        · exact absurd (h.trans hv) hu
        · exact h.symm
        · exact absurd h.symm hu
      · intro h; exact Or.inr ⟨Or.inl h.symm, Or.inr hv.symm⟩
    · constructor
      · rintro (h | ⟨h | h, h' | h'⟩)
        · exact h
        · exact h.symm.trans h'
        · exact absurd h'.symm hv
        · exact absurd h.symm hu
        · exact absurd h.symm hu
      · intro h; exact Or.inl h
  · rw [ea, eb, h2, ← hμ] at k3
    exact add_right_cancel k3

/-- zero by the triangle inequality for `n - cyc` -/
theorem zero_deg {ya g zb : Perm (Fin n)}
    (h : n + cyc zb < cyc ya + cyc g ∨ n + cyc g < cyc ya + cyc zb ∨
      n + cyc ya < cyc g + cyc zb) :
    ∀ y', IsConj y' ya → ¬ IsConj (y' * g) zb := by
  intro y' h1 h2
  have e1 := cyc_eq_of_isConj h1
  have e2 := cyc_eq_of_isConj h2
  have h3 := DEG3 y' g
  omega

/-- zero by sign -/
theorem zero_par {ya g zb : Perm (Fin n)} (h : ¬ Even (cyc ya + cyc g + cyc zb + n)) :
    ∀ y', IsConj y' ya → ¬ IsConj (y' * g) zb := by
  intro y' h1 h2
  have h3 := PAR y' g
  rw [cyc_eq_of_isConj h1, cyc_eq_of_isConj h2] at h3
  exact h h3

/-- the row of the identity -/
theorem zero_id {g zb : Perm (Fin n)} (h : parts g ≠ parts zb) :
    ∀ y', IsConj y' (1 : Perm (Fin n)) → ¬ IsConj (y' * g) zb := by
  intro y' h1 h2
  rw [isConj_one_left.mp h1, one_mul] at h2
  exact h (isConj_iff_parts.mp h2)

theorem zero_cyc_merge {t : ℕ} {ya g zb : Perm (Fin n)} (hy : IsCyc (t + 1) ya)
    (hc : cyc zb + t = cyc g) (hnum : ¬ ∃ m ∈ parts zb, parts zb ≤ parts g + {m}) :
    ∀ y', IsConj y' ya → ¬ IsConj (y' * g) zb := by
  intro y' h1 h2
  have hy' : IsCyc (t + 1) y' := hy.of_isConj h1.symm
  have h3 := CY_merge_nec hy' g (by rw [cyc_eq_of_isConj h2]; exact hc)
  rw [isConj_iff_parts.mp h2] at h3
  exact hnum h3

theorem zero_cyc_split {t : ℕ} {ya g zb : Perm (Fin n)} (hy : IsCyc (t + 1) ya)
    (hc : cyc zb = cyc g + t)
    (hnum : ¬ ∃ a ∈ parts g, t + 1 ≤ a ∧ parts g ≤ parts zb + {a}) :
    ∀ y', IsConj y' ya → ¬ IsConj (y' * g) zb := by
  intro y' h1 h2
  have hy' : IsCyc (t + 1) y' := hy.of_isConj h1.symm
  have h3 := CY_split_nec hy' g (by rw [cyc_eq_of_isConj h2]; exact hc)
  rw [isConj_iff_parts.mp h2] at h3
  exact hnum h3

/-- the column is a cycle: read `y' = z * g⁻¹` -/
theorem zero_cyc_dual {t : ℕ} {ya g zb : Perm (Fin n)} (hz : IsCyc (t + 1) zb)
    (hc : cyc ya + t = cyc g) (hnum : ¬ ∃ m ∈ parts ya, parts ya ≤ parts g + {m}) :
    ∀ y', IsConj y' ya → ¬ IsConj (y' * g) zb := by
  intro y' h1 h2
  have hz' : IsCyc (t + 1) (y' * g) := hz.of_isConj h2.symm
  have e : y' * g * g⁻¹ = y' := mul_inv_cancel_right y' g
  have h3 := CY_merge_nec hz' g⁻¹
    (by rw [e, cyc_inv, cyc_eq_of_isConj h1]; exact hc)
  rw [e, parts_inv', isConj_iff_parts.mp h1] at h3
  exact hnum h3

/-- no product of type `(2,2,2)` times type `(3,3)` has type `(3,2,1)` -/
theorem E321 (y z : Perm (Fin 6)) (hy : parts y = {2, 2, 2}) (hz : parts z = {3, 3}) :
    parts (y * z) ≠ {3, 2, 1} := by
  intro hw
  have y2 : ∀ u, sz y u = 2 := by
    intro u
    have h := sz_mem_parts y u
    rw [hy] at h
    simpa using h
  have z3 : ∀ u, sz z u = 3 := by
    intro u
    have h := sz_mem_parts z u
    rw [hz] at h
    simpa using h
  have yy : ∀ u, y (y u) = u := by
    intro u
    have h := pow_sz_apply y u
    rw [y2 u, pow_two] at h
    exact h
  have yne : ∀ u, y u ≠ u := by
    intro u h
    have h1 := (sz_eq_one_iff y u).mpr h
    rw [y2 u] at h1
    omega
  have zne : ∀ u, z u ≠ u := by
    intro u h
    have h1 := (sz_eq_one_iff z u).mpr h
    rw [z3 u] at h1
    omega
  have zzz : ∀ u, z (z (z u)) = u := by
    intro u
    have h := pow_sz_apply z u
    rw [z3 u, pow_three] at h
    exact h
  obtain ⟨p, hp⟩ := exists_sz_of_mem_parts (σ := y * z) (m := 1) (by rw [hw]; simp)
  have wp : y (z p) = p := (sz_eq_one_iff (y * z) p).mp hp
  obtain ⟨q, hq⟩ : ∃ q, z p = q := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, z q = r := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, y r = u := ⟨_, rfl⟩
  have hyq : y q = p := by rw [← hq]; exact wp
  have hyp : y p = q := by rw [← hyq, yy]
  have hzr : z r = p := by rw [← hr, ← hq]; exact zzz p
  have wr : y (z r) = q := by rw [hzr, hyp]
  have wq : y (z q) = u := by rw [hr, hu]
  have hur : u ≠ r := fun h => yne r (hu.trans h)
  have hrq : q ≠ r := fun h => zne q (hr.trans h.symm)
  have hs := sz_mem_parts (y * z) r
  rw [hw] at hs
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hs
  have hpow := pow_sz_apply (y * z) r
  have hwu : y (z u) = r := by
    rcases hs with h | h | h
    · rw [h, pow_three] at hpow
      simp only [Perm.mul_apply] at hpow
      rw [wr, wq] at hpow
      exact hpow
    · rw [h, pow_two] at hpow
      simp only [Perm.mul_apply] at hpow
      rw [wr, wq] at hpow
      exact absurd hpow hur
    · rw [h, pow_one] at hpow
      simp only [Perm.mul_apply] at hpow
      rw [wr] at hpow
      exact absurd hpow hrq
  have h2 : z u = u := by
    have h3 := congrArg y hwu
    rw [yy, hu] at h3
    exact h3
  exact zne u h2

theorem zero_E321a {ya g zb : Perm (Fin 6)} (hg : parts g = {3, 2, 1})
    (ha : parts ya = {2, 2, 2}) (hb : parts zb = {3, 3}) :
    ∀ y', IsConj y' ya → ¬ IsConj (y' * g) zb := by
  intro y' h1 h2
  have h3 := E321 y'⁻¹ (y' * g) (by rw [parts_inv', isConj_iff_parts.mp h1, ha])
    (by rw [isConj_iff_parts.mp h2, hb])
  rw [inv_mul_cancel_left] at h3
  exact h3 hg

theorem zero_E321b {ya g zb : Perm (Fin 6)} (hg : parts g = {3, 2, 1})
    (ha : parts ya = {3, 3}) (hb : parts zb = {2, 2, 2}) :
    ∀ y', IsConj y' ya → ¬ IsConj (y' * g) zb := by
  intro y' h1 h2
  have h3 := E321 (y' * g) y'⁻¹ (by rw [isConj_iff_parts.mp h2, hb])
    (by rw [parts_inv', isConj_iff_parts.mp h1, ha])
  rw [parts_mul_comm, inv_mul_cancel_left] at h3
  exact h3 hg

/-! #### class (3, 1, 1) -/

def x311_g : Perm (Fin 5) := swap (0 : Fin 5) 1 * (swap (1 : Fin 5) 2 * 1)

theorem x311_g_parts : parts x311_g = {3, 1, 1} := by
  have h0 := desc_one (n := 5) (by norm_num)
  have h1 : Desc (swap (1 : Fin 5) 2 * 1) ![0, 1, 1, 3, 4]
      {2, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (0 : Fin 5) 1 * (swap (1 : Fin 5) 2 * 1)) ![0, 0, 0, 3, 4]
      {3, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h2.2

theorem x311_g_cyc : cyc x311_g = 3 := by
  show Multiset.card (parts x311_g) = 3
  rw [x311_g_parts]
  rfl

def x311_y1 : Perm (Fin 5) := 1

theorem x311_y1_parts : parts x311_y1 = Multiset.replicate 5 1 :=
  (desc_one (n := 5) (by norm_num)).2

theorem x311_y1_cyc : cyc x311_y1 = 5 := by
  show Multiset.card (parts x311_y1) = 5
  rw [x311_y1_parts]
  rfl

def x311_z1 : Perm (Fin 5) := swap (0 : Fin 5) 1 * (swap (1 : Fin 5) 2 * 1)

theorem x311_z1_parts : parts x311_z1 = {3, 1, 1} := by
  have h0 := desc_one (n := 5) (by norm_num)
  have h1 : Desc (swap (1 : Fin 5) 2 * 1) ![0, 1, 1, 3, 4]
      {2, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (0 : Fin 5) 1 * (swap (1 : Fin 5) 2 * 1)) ![0, 0, 0, 3, 4]
      {3, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h2.2

theorem x311_z1_cyc : cyc x311_z1 = 3 := by
  show Multiset.card (parts x311_z1) = 3
  rw [x311_z1_parts]
  rfl

theorem x311_e1 : x311_y1 * x311_g = x311_z1 := by decide

theorem x311_q1 : parts (x311_y1 * x311_g) = {3, 1, 1} := by
  rw [x311_e1]
  exact x311_z1_parts

theorem x311_c1 : cyc (x311_y1 * x311_g) = 3 := by
  rw [x311_e1]
  exact x311_z1_cyc

def x311_y2 : Perm (Fin 5) := swap (0 : Fin 5) 1 * (swap (1 : Fin 5) 2 * (swap (2 : Fin 5) 3 * (swap (3 : Fin 5) 4 * 1)))

theorem x311_y2_parts : parts x311_y2 = {5} := by
  have h0 := desc_one (n := 5) (by norm_num)
  have h1 : Desc (swap (3 : Fin 5) 4 * 1) ![0, 1, 2, 3, 3]
      {2, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (2 : Fin 5) 3 * (swap (3 : Fin 5) 4 * 1)) ![0, 1, 2, 2, 2]
      {3, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (1 : Fin 5) 2 * (swap (2 : Fin 5) 3 * (swap (3 : Fin 5) 4 * 1))) ![0, 1, 1, 1, 1]
      {4, 1} :=
    desc_step 1 3 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : Desc (swap (0 : Fin 5) 1 * (swap (1 : Fin 5) 2 * (swap (2 : Fin 5) 3 * (swap (3 : Fin 5) 4 * 1)))) ![0, 0, 0, 0, 0]
      {5} :=
    desc_step 1 4 h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h4.2

theorem x311_y2_cyc : cyc x311_y2 = 1 := by
  show Multiset.card (parts x311_y2) = 1
  rw [x311_y2_parts]
  rfl

def x311_z2 : Perm (Fin 5) := swap (0 : Fin 5) 2 * (swap (2 : Fin 5) 1 * (swap (1 : Fin 5) 3 * (swap (3 : Fin 5) 4 * 1)))

theorem x311_z2_parts : parts x311_z2 = {5} := by
  have h0 := desc_one (n := 5) (by norm_num)
  have h1 : Desc (swap (3 : Fin 5) 4 * 1) ![0, 1, 2, 3, 3]
      {2, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (1 : Fin 5) 3 * (swap (3 : Fin 5) 4 * 1)) ![0, 1, 2, 1, 1]
      {3, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (2 : Fin 5) 1 * (swap (1 : Fin 5) 3 * (swap (3 : Fin 5) 4 * 1))) ![0, 2, 2, 2, 2]
      {4, 1} :=
    desc_step 1 3 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : Desc (swap (0 : Fin 5) 2 * (swap (2 : Fin 5) 1 * (swap (1 : Fin 5) 3 * (swap (3 : Fin 5) 4 * 1)))) ![0, 0, 0, 0, 0]
      {5} :=
    desc_step 1 4 h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h4.2

theorem x311_z2_cyc : cyc x311_z2 = 1 := by
  show Multiset.card (parts x311_z2) = 1
  rw [x311_z2_parts]
  rfl

theorem x311_e2 : x311_y2 * x311_g = x311_z2 := by decide

theorem x311_q2 : parts (x311_y2 * x311_g) = {5} := by
  rw [x311_e2]
  exact x311_z2_parts

theorem x311_c2 : cyc (x311_y2 * x311_g) = 1 := by
  rw [x311_e2]
  exact x311_z2_cyc

def x311_y3 : Perm (Fin 5) := swap (0 : Fin 5) 2 * (swap (2 : Fin 5) 1 * 1)

theorem x311_y3_parts : parts x311_y3 = {3, 1, 1} := by
  have h0 := desc_one (n := 5) (by norm_num)
  have h1 : Desc (swap (2 : Fin 5) 1 * 1) ![0, 2, 2, 3, 4]
      {2, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (0 : Fin 5) 2 * (swap (2 : Fin 5) 1 * 1)) ![0, 0, 0, 3, 4]
      {3, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h2.2

theorem x311_y3_cyc : cyc x311_y3 = 3 := by
  show Multiset.card (parts x311_y3) = 3
  rw [x311_y3_parts]
  rfl

def x311_z3 : Perm (Fin 5) := 1

theorem x311_z3_parts : parts x311_z3 = Multiset.replicate 5 1 :=
  (desc_one (n := 5) (by norm_num)).2

theorem x311_z3_cyc : cyc x311_z3 = 5 := by
  show Multiset.card (parts x311_z3) = 5
  rw [x311_z3_parts]
  rfl

theorem x311_e3 : x311_y3 * x311_g = x311_z3 := by decide

theorem x311_q3 : parts (x311_y3 * x311_g) = Multiset.replicate 5 1 := by
  rw [x311_e3]
  exact x311_z3_parts

theorem x311_c3 : cyc (x311_y3 * x311_g) = 5 := by
  rw [x311_e3]
  exact x311_z3_cyc

def x311_y4 : Perm (Fin 5) := swap (1 : Fin 5) 3 * (swap (3 : Fin 5) 4 * (swap (4 : Fin 5) 2 * 1))

theorem x311_y4_parts : parts x311_y4 = {4, 1} := by
  have h0 := desc_one (n := 5) (by norm_num)
  have h1 : Desc (swap (4 : Fin 5) 2 * 1) ![0, 1, 4, 3, 4]
      {2, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (3 : Fin 5) 4 * (swap (4 : Fin 5) 2 * 1)) ![0, 1, 3, 3, 3]
      {3, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (1 : Fin 5) 3 * (swap (3 : Fin 5) 4 * (swap (4 : Fin 5) 2 * 1))) ![0, 1, 1, 1, 1]
      {4, 1} :=
    desc_step 1 3 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h3.2

theorem x311_y4_cyc : cyc x311_y4 = 2 := by
  show Multiset.card (parts x311_y4) = 2
  rw [x311_y4_parts]
  rfl

def x311_z4 : Perm (Fin 5) := swap (0 : Fin 5) 3 * (swap (3 : Fin 5) 4 * (swap (4 : Fin 5) 2 * 1))

theorem x311_z4_parts : parts x311_z4 = {4, 1} := by
  have h0 := desc_one (n := 5) (by norm_num)
  have h1 : Desc (swap (4 : Fin 5) 2 * 1) ![0, 1, 4, 3, 4]
      {2, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (3 : Fin 5) 4 * (swap (4 : Fin 5) 2 * 1)) ![0, 1, 3, 3, 3]
      {3, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (0 : Fin 5) 3 * (swap (3 : Fin 5) 4 * (swap (4 : Fin 5) 2 * 1))) ![0, 1, 0, 0, 0]
      {4, 1} :=
    desc_step 1 3 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h3.2

theorem x311_z4_cyc : cyc x311_z4 = 2 := by
  show Multiset.card (parts x311_z4) = 2
  rw [x311_z4_parts]
  rfl

theorem x311_e4 : x311_y4 * x311_g = x311_z4 := by decide

theorem x311_q4 : parts (x311_y4 * x311_g) = {4, 1} := by
  rw [x311_e4]
  exact x311_z4_parts

theorem x311_c4 : cyc (x311_y4 * x311_g) = 2 := by
  rw [x311_e4]
  exact x311_z4_cyc

theorem x311_o12 : ∀ w, IsConj w x311_y1 →
    ¬ IsConj (w * x311_g) (x311_y2 * x311_g) :=
  zero_deg (by rw [x311_y1_cyc, x311_g_cyc, x311_c2]; decide)

theorem x311_o13 : ∀ w, IsConj w x311_y1 →
    ¬ IsConj (w * x311_g) (x311_y3 * x311_g) :=
  zero_deg (by rw [x311_y1_cyc, x311_g_cyc, x311_c3]; decide)

theorem x311_o14 : ∀ w, IsConj w x311_y1 →
    ¬ IsConj (w * x311_g) (x311_y4 * x311_g) :=
  zero_deg (by rw [x311_y1_cyc, x311_g_cyc, x311_c4]; decide)

theorem x311_o23 : ∀ w, IsConj w x311_y2 →
    ¬ IsConj (w * x311_g) (x311_y3 * x311_g) :=
  zero_deg (by rw [x311_y2_cyc, x311_g_cyc, x311_c3]; decide)

theorem x311_o24 : ∀ w, IsConj w x311_y2 →
    ¬ IsConj (w * x311_g) (x311_y4 * x311_g) :=
  zero_par (by rw [x311_y2_cyc, x311_g_cyc, x311_c4]; decide)

theorem x311_o34 : ∀ w, IsConj w x311_y3 →
    ¬ IsConj (w * x311_g) (x311_y4 * x311_g) :=
  zero_par (by rw [x311_y3_cyc, x311_g_cyc, x311_c4]; decide)

theorem x311_tri : Tri x311_g 4 := by
  refine ⟨Fin 4, inferInstance, fun i => i.val,
    ![x311_y1, x311_y2, x311_y3, x311_y4], Fin.val_injective, ?_, ?_⟩
  · simp
  · intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd hab (by decide)
    · exact x311_o12
    · exact x311_o13
    · exact x311_o14
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact x311_o23
    · exact x311_o24
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact x311_o34
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)

/-! #### class (3, 2, 1) -/

def x321_g : Perm (Fin 6) := swap (0 : Fin 6) 1 * (swap (1 : Fin 6) 2 * (swap (3 : Fin 6) 4 * 1))

theorem x321_g_parts : parts x321_g = {3, 2, 1} := by
  have h0 := desc_one (n := 6) (by norm_num)
  have h1 : Desc (swap (3 : Fin 6) 4 * 1) ![0, 1, 2, 3, 3, 5]
      {2, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (1 : Fin 6) 2 * (swap (3 : Fin 6) 4 * 1)) ![0, 1, 1, 3, 3, 5]
      {2, 2, 1, 1} :=
    desc_step 1 1 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (0 : Fin 6) 1 * (swap (1 : Fin 6) 2 * (swap (3 : Fin 6) 4 * 1))) ![0, 0, 0, 3, 3, 5]
      {3, 2, 1} :=
    desc_step 1 2 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h3.2

theorem x321_g_cyc : cyc x321_g = 3 := by
  show Multiset.card (parts x321_g) = 3
  rw [x321_g_parts]
  rfl

def x321_y1 : Perm (Fin 6) := 1

theorem x321_y1_parts : parts x321_y1 = Multiset.replicate 6 1 :=
  (desc_one (n := 6) (by norm_num)).2

theorem x321_y1_cyc : cyc x321_y1 = 6 := by
  show Multiset.card (parts x321_y1) = 6
  rw [x321_y1_parts]
  rfl

def x321_z1 : Perm (Fin 6) := swap (0 : Fin 6) 1 * (swap (1 : Fin 6) 2 * (swap (3 : Fin 6) 4 * 1))

theorem x321_z1_parts : parts x321_z1 = {3, 2, 1} := by
  have h0 := desc_one (n := 6) (by norm_num)
  have h1 : Desc (swap (3 : Fin 6) 4 * 1) ![0, 1, 2, 3, 3, 5]
      {2, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (1 : Fin 6) 2 * (swap (3 : Fin 6) 4 * 1)) ![0, 1, 1, 3, 3, 5]
      {2, 2, 1, 1} :=
    desc_step 1 1 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (0 : Fin 6) 1 * (swap (1 : Fin 6) 2 * (swap (3 : Fin 6) 4 * 1))) ![0, 0, 0, 3, 3, 5]
      {3, 2, 1} :=
    desc_step 1 2 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h3.2

theorem x321_z1_cyc : cyc x321_z1 = 3 := by
  show Multiset.card (parts x321_z1) = 3
  rw [x321_z1_parts]
  rfl

theorem x321_e1 : x321_y1 * x321_g = x321_z1 := by decide

theorem x321_q1 : parts (x321_y1 * x321_g) = {3, 2, 1} := by
  rw [x321_e1]
  exact x321_z1_parts

theorem x321_c1 : cyc (x321_y1 * x321_g) = 3 := by
  rw [x321_e1]
  exact x321_z1_cyc

def x321_y2 : Perm (Fin 6) := swap (0 : Fin 6) 1 * (swap (2 : Fin 6) 3 * (swap (4 : Fin 6) 5 * 1))

theorem x321_y2_parts : parts x321_y2 = {2, 2, 2} := by
  have h0 := desc_one (n := 6) (by norm_num)
  have h1 : Desc (swap (4 : Fin 6) 5 * 1) ![0, 1, 2, 3, 4, 4]
      {2, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (2 : Fin 6) 3 * (swap (4 : Fin 6) 5 * 1)) ![0, 1, 2, 2, 4, 4]
      {2, 2, 1, 1} :=
    desc_step 1 1 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (0 : Fin 6) 1 * (swap (2 : Fin 6) 3 * (swap (4 : Fin 6) 5 * 1))) ![0, 0, 2, 2, 4, 4]
      {2, 2, 2} :=
    desc_step 1 1 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h3.2

theorem x321_y2_cyc : cyc x321_y2 = 3 := by
  show Multiset.card (parts x321_y2) = 3
  rw [x321_y2_parts]
  rfl

def x321_z2 : Perm (Fin 6) := swap (1 : Fin 6) 3 * (swap (3 : Fin 6) 5 * (swap (5 : Fin 6) 4 * (swap (4 : Fin 6) 2 * 1)))

theorem x321_z2_parts : parts x321_z2 = {5, 1} := by
  have h0 := desc_one (n := 6) (by norm_num)
  have h1 : Desc (swap (4 : Fin 6) 2 * 1) ![0, 1, 4, 3, 4, 5]
      {2, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (5 : Fin 6) 4 * (swap (4 : Fin 6) 2 * 1)) ![0, 1, 5, 3, 5, 5]
      {3, 1, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (3 : Fin 6) 5 * (swap (5 : Fin 6) 4 * (swap (4 : Fin 6) 2 * 1))) ![0, 1, 3, 3, 3, 3]
      {4, 1, 1} :=
    desc_step 1 3 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : Desc (swap (1 : Fin 6) 3 * (swap (3 : Fin 6) 5 * (swap (5 : Fin 6) 4 * (swap (4 : Fin 6) 2 * 1)))) ![0, 1, 1, 1, 1, 1]
      {5, 1} :=
    desc_step 1 4 h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h4.2

theorem x321_z2_cyc : cyc x321_z2 = 2 := by
  show Multiset.card (parts x321_z2) = 2
  rw [x321_z2_parts]
  rfl

theorem x321_e2 : x321_y2 * x321_g = x321_z2 := by decide

theorem x321_q2 : parts (x321_y2 * x321_g) = {5, 1} := by
  rw [x321_e2]
  exact x321_z2_parts

theorem x321_c2 : cyc (x321_y2 * x321_g) = 2 := by
  rw [x321_e2]
  exact x321_z2_cyc

def x321_y3 : Perm (Fin 6) := swap (0 : Fin 6) 1 * (swap (1 : Fin 6) 3 * (swap (2 : Fin 6) 4 * (swap (4 : Fin 6) 5 * 1)))

theorem x321_y3_parts : parts x321_y3 = {3, 3} := by
  have h0 := desc_one (n := 6) (by norm_num)
  have h1 : Desc (swap (4 : Fin 6) 5 * 1) ![0, 1, 2, 3, 4, 4]
      {2, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (2 : Fin 6) 4 * (swap (4 : Fin 6) 5 * 1)) ![0, 1, 2, 3, 2, 2]
      {3, 1, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (1 : Fin 6) 3 * (swap (2 : Fin 6) 4 * (swap (4 : Fin 6) 5 * 1))) ![0, 1, 2, 1, 2, 2]
      {3, 2, 1} :=
    desc_step 1 1 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : Desc (swap (0 : Fin 6) 1 * (swap (1 : Fin 6) 3 * (swap (2 : Fin 6) 4 * (swap (4 : Fin 6) 5 * 1)))) ![0, 0, 2, 0, 2, 2]
      {3, 3} :=
    desc_step 1 2 h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h4.2

theorem x321_y3_cyc : cyc x321_y3 = 2 := by
  show Multiset.card (parts x321_y3) = 2
  rw [x321_y3_parts]
  rfl

def x321_z3 : Perm (Fin 6) := swap (0 : Fin 6) 3 * (swap (3 : Fin 6) 5 * (swap (5 : Fin 6) 2 * (swap (2 : Fin 6) 1 * (swap (1 : Fin 6) 4 * 1))))

theorem x321_z3_parts : parts x321_z3 = {6} := by
  have h0 := desc_one (n := 6) (by norm_num)
  have h1 : Desc (swap (1 : Fin 6) 4 * 1) ![0, 1, 2, 3, 1, 5]
      {2, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (2 : Fin 6) 1 * (swap (1 : Fin 6) 4 * 1)) ![0, 2, 2, 3, 2, 5]
      {3, 1, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (5 : Fin 6) 2 * (swap (2 : Fin 6) 1 * (swap (1 : Fin 6) 4 * 1))) ![0, 5, 5, 3, 5, 5]
      {4, 1, 1} :=
    desc_step 1 3 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : Desc (swap (3 : Fin 6) 5 * (swap (5 : Fin 6) 2 * (swap (2 : Fin 6) 1 * (swap (1 : Fin 6) 4 * 1)))) ![0, 3, 3, 3, 3, 3]
      {5, 1} :=
    desc_step 1 4 h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 : Desc (swap (0 : Fin 6) 3 * (swap (3 : Fin 6) 5 * (swap (5 : Fin 6) 2 * (swap (2 : Fin 6) 1 * (swap (1 : Fin 6) 4 * 1))))) ![0, 0, 0, 0, 0, 0]
      {6} :=
    desc_step 1 5 h4 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h5.2

theorem x321_z3_cyc : cyc x321_z3 = 1 := by
  show Multiset.card (parts x321_z3) = 1
  rw [x321_z3_parts]
  rfl

theorem x321_e3 : x321_y3 * x321_g = x321_z3 := by decide

theorem x321_q3 : parts (x321_y3 * x321_g) = {6} := by
  rw [x321_e3]
  exact x321_z3_parts

theorem x321_c3 : cyc (x321_y3 * x321_g) = 1 := by
  rw [x321_e3]
  exact x321_z3_cyc

def x321_y4 : Perm (Fin 6) := swap (1 : Fin 6) 2 * (swap (2 : Fin 6) 3 * (swap (3 : Fin 6) 5 * (swap (5 : Fin 6) 4 * 1)))

theorem x321_y4_parts : parts x321_y4 = {5, 1} := by
  have h0 := desc_one (n := 6) (by norm_num)
  have h1 : Desc (swap (5 : Fin 6) 4 * 1) ![0, 1, 2, 3, 5, 5]
      {2, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (3 : Fin 6) 5 * (swap (5 : Fin 6) 4 * 1)) ![0, 1, 2, 3, 3, 3]
      {3, 1, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (2 : Fin 6) 3 * (swap (3 : Fin 6) 5 * (swap (5 : Fin 6) 4 * 1))) ![0, 1, 2, 2, 2, 2]
      {4, 1, 1} :=
    desc_step 1 3 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : Desc (swap (1 : Fin 6) 2 * (swap (2 : Fin 6) 3 * (swap (3 : Fin 6) 5 * (swap (5 : Fin 6) 4 * 1)))) ![0, 1, 1, 1, 1, 1]
      {5, 1} :=
    desc_step 1 4 h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h4.2

theorem x321_y4_cyc : cyc x321_y4 = 2 := by
  show Multiset.card (parts x321_y4) = 2
  rw [x321_y4_parts]
  rfl

def x321_z4 : Perm (Fin 6) := swap (0 : Fin 6) 2 * (swap (1 : Fin 6) 3 * (swap (4 : Fin 6) 5 * 1))

theorem x321_z4_parts : parts x321_z4 = {2, 2, 2} := by
  have h0 := desc_one (n := 6) (by norm_num)
  have h1 : Desc (swap (4 : Fin 6) 5 * 1) ![0, 1, 2, 3, 4, 4]
      {2, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (1 : Fin 6) 3 * (swap (4 : Fin 6) 5 * 1)) ![0, 1, 2, 1, 4, 4]
      {2, 2, 1, 1} :=
    desc_step 1 1 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (0 : Fin 6) 2 * (swap (1 : Fin 6) 3 * (swap (4 : Fin 6) 5 * 1))) ![0, 1, 0, 1, 4, 4]
      {2, 2, 2} :=
    desc_step 1 1 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h3.2

theorem x321_z4_cyc : cyc x321_z4 = 3 := by
  show Multiset.card (parts x321_z4) = 3
  rw [x321_z4_parts]
  rfl

theorem x321_e4 : x321_y4 * x321_g = x321_z4 := by decide

theorem x321_q4 : parts (x321_y4 * x321_g) = {2, 2, 2} := by
  rw [x321_e4]
  exact x321_z4_parts

theorem x321_c4 : cyc (x321_y4 * x321_g) = 3 := by
  rw [x321_e4]
  exact x321_z4_cyc

def x321_y5 : Perm (Fin 6) := swap (0 : Fin 6) 1 * (swap (1 : Fin 6) 3 * (swap (3 : Fin 6) 2 * (swap (2 : Fin 6) 4 * (swap (4 : Fin 6) 5 * 1))))

theorem x321_y5_parts : parts x321_y5 = {6} := by
  have h0 := desc_one (n := 6) (by norm_num)
  have h1 : Desc (swap (4 : Fin 6) 5 * 1) ![0, 1, 2, 3, 4, 4]
      {2, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (2 : Fin 6) 4 * (swap (4 : Fin 6) 5 * 1)) ![0, 1, 2, 3, 2, 2]
      {3, 1, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (3 : Fin 6) 2 * (swap (2 : Fin 6) 4 * (swap (4 : Fin 6) 5 * 1))) ![0, 1, 3, 3, 3, 3]
      {4, 1, 1} :=
    desc_step 1 3 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : Desc (swap (1 : Fin 6) 3 * (swap (3 : Fin 6) 2 * (swap (2 : Fin 6) 4 * (swap (4 : Fin 6) 5 * 1)))) ![0, 1, 1, 1, 1, 1]
      {5, 1} :=
    desc_step 1 4 h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 : Desc (swap (0 : Fin 6) 1 * (swap (1 : Fin 6) 3 * (swap (3 : Fin 6) 2 * (swap (2 : Fin 6) 4 * (swap (4 : Fin 6) 5 * 1))))) ![0, 0, 0, 0, 0, 0]
      {6} :=
    desc_step 1 5 h4 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h5.2

theorem x321_y5_cyc : cyc x321_y5 = 1 := by
  show Multiset.card (parts x321_y5) = 1
  rw [x321_y5_parts]
  rfl

def x321_z5 : Perm (Fin 6) := swap (0 : Fin 6) 3 * (swap (3 : Fin 6) 5 * (swap (1 : Fin 6) 4 * (swap (4 : Fin 6) 2 * 1)))

theorem x321_z5_parts : parts x321_z5 = {3, 3} := by
  have h0 := desc_one (n := 6) (by norm_num)
  have h1 : Desc (swap (4 : Fin 6) 2 * 1) ![0, 1, 4, 3, 4, 5]
      {2, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (1 : Fin 6) 4 * (swap (4 : Fin 6) 2 * 1)) ![0, 1, 1, 3, 1, 5]
      {3, 1, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (3 : Fin 6) 5 * (swap (1 : Fin 6) 4 * (swap (4 : Fin 6) 2 * 1))) ![0, 1, 1, 3, 1, 3]
      {3, 2, 1} :=
    desc_step 1 1 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : Desc (swap (0 : Fin 6) 3 * (swap (3 : Fin 6) 5 * (swap (1 : Fin 6) 4 * (swap (4 : Fin 6) 2 * 1)))) ![0, 1, 1, 0, 1, 0]
      {3, 3} :=
    desc_step 1 2 h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h4.2

theorem x321_z5_cyc : cyc x321_z5 = 2 := by
  show Multiset.card (parts x321_z5) = 2
  rw [x321_z5_parts]
  rfl

theorem x321_e5 : x321_y5 * x321_g = x321_z5 := by decide

theorem x321_q5 : parts (x321_y5 * x321_g) = {3, 3} := by
  rw [x321_e5]
  exact x321_z5_parts

theorem x321_c5 : cyc (x321_y5 * x321_g) = 2 := by
  rw [x321_e5]
  exact x321_z5_cyc

theorem x321_o12 : ∀ w, IsConj w x321_y1 →
    ¬ IsConj (w * x321_g) (x321_y2 * x321_g) :=
  zero_deg (by rw [x321_y1_cyc, x321_g_cyc, x321_c2]; decide)

theorem x321_o13 : ∀ w, IsConj w x321_y1 →
    ¬ IsConj (w * x321_g) (x321_y3 * x321_g) :=
  zero_deg (by rw [x321_y1_cyc, x321_g_cyc, x321_c3]; decide)

theorem x321_o14 : ∀ w, IsConj w x321_y1 →
    ¬ IsConj (w * x321_g) (x321_y4 * x321_g) :=
  zero_id (by rw [x321_g_parts, x321_q4]; decide)

theorem x321_o15 : ∀ w, IsConj w x321_y1 →
    ¬ IsConj (w * x321_g) (x321_y5 * x321_g) :=
  zero_deg (by rw [x321_y1_cyc, x321_g_cyc, x321_c5]; decide)

theorem x321_o23 : ∀ w, IsConj w x321_y2 →
    ¬ IsConj (w * x321_g) (x321_y3 * x321_g) :=
  zero_par (by rw [x321_y2_cyc, x321_g_cyc, x321_c3]; decide)

theorem x321_o24 : ∀ w, IsConj w x321_y2 →
    ¬ IsConj (w * x321_g) (x321_y4 * x321_g) :=
  zero_par (by rw [x321_y2_cyc, x321_g_cyc, x321_c4]; decide)

theorem x321_o25 : ∀ w, IsConj w x321_y2 →
    ¬ IsConj (w * x321_g) (x321_y5 * x321_g) :=
  zero_E321a x321_g_parts x321_y2_parts x321_q5

theorem x321_o34 : ∀ w, IsConj w x321_y3 →
    ¬ IsConj (w * x321_g) (x321_y4 * x321_g) :=
  zero_E321b x321_g_parts x321_y3_parts x321_q4

theorem x321_o35 : ∀ w, IsConj w x321_y3 →
    ¬ IsConj (w * x321_g) (x321_y5 * x321_g) :=
  zero_par (by rw [x321_y3_cyc, x321_g_cyc, x321_c5]; decide)

theorem x321_o45 : ∀ w, IsConj w x321_y4 →
    ¬ IsConj (w * x321_g) (x321_y5 * x321_g) :=
  zero_par (by rw [x321_y4_cyc, x321_g_cyc, x321_c5]; decide)

theorem x321_tri : Tri x321_g 5 := by
  refine ⟨Fin 5, inferInstance, fun i => i.val,
    ![x321_y1, x321_y2, x321_y3, x321_y4, x321_y5], Fin.val_injective, ?_, ?_⟩
  · simp
  · intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd hab (by decide)
    · exact x321_o12
    · exact x321_o13
    · exact x321_o14
    · exact x321_o15
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact x321_o23
    · exact x321_o24
    · exact x321_o25
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact x321_o34
    · exact x321_o35
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact x321_o45
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)

/-! #### class (3, 2, 1, 1) -/

def x3211_g : Perm (Fin 7) := swap (0 : Fin 7) 1 * (swap (1 : Fin 7) 2 * (swap (3 : Fin 7) 4 * 1))

theorem x3211_g_parts : parts x3211_g = {3, 2, 1, 1} := by
  have h0 := desc_one (n := 7) (by norm_num)
  have h1 : Desc (swap (3 : Fin 7) 4 * 1) ![0, 1, 2, 3, 3, 5, 6]
      {2, 1, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (1 : Fin 7) 2 * (swap (3 : Fin 7) 4 * 1)) ![0, 1, 1, 3, 3, 5, 6]
      {2, 2, 1, 1, 1} :=
    desc_step 1 1 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (0 : Fin 7) 1 * (swap (1 : Fin 7) 2 * (swap (3 : Fin 7) 4 * 1))) ![0, 0, 0, 3, 3, 5, 6]
      {3, 2, 1, 1} :=
    desc_step 1 2 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h3.2

theorem x3211_g_cyc : cyc x3211_g = 4 := by
  show Multiset.card (parts x3211_g) = 4
  rw [x3211_g_parts]
  rfl

def x3211_y1 : Perm (Fin 7) := 1

theorem x3211_y1_parts : parts x3211_y1 = Multiset.replicate 7 1 :=
  (desc_one (n := 7) (by norm_num)).2

theorem x3211_y1_cyc : cyc x3211_y1 = 7 := by
  show Multiset.card (parts x3211_y1) = 7
  rw [x3211_y1_parts]
  rfl

def x3211_z1 : Perm (Fin 7) := swap (0 : Fin 7) 1 * (swap (1 : Fin 7) 2 * (swap (3 : Fin 7) 4 * 1))

theorem x3211_z1_parts : parts x3211_z1 = {3, 2, 1, 1} := by
  have h0 := desc_one (n := 7) (by norm_num)
  have h1 : Desc (swap (3 : Fin 7) 4 * 1) ![0, 1, 2, 3, 3, 5, 6]
      {2, 1, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (1 : Fin 7) 2 * (swap (3 : Fin 7) 4 * 1)) ![0, 1, 1, 3, 3, 5, 6]
      {2, 2, 1, 1, 1} :=
    desc_step 1 1 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (0 : Fin 7) 1 * (swap (1 : Fin 7) 2 * (swap (3 : Fin 7) 4 * 1))) ![0, 0, 0, 3, 3, 5, 6]
      {3, 2, 1, 1} :=
    desc_step 1 2 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h3.2

theorem x3211_z1_cyc : cyc x3211_z1 = 4 := by
  show Multiset.card (parts x3211_z1) = 4
  rw [x3211_z1_parts]
  rfl

theorem x3211_e1 : x3211_y1 * x3211_g = x3211_z1 := by decide

theorem x3211_q1 : parts (x3211_y1 * x3211_g) = {3, 2, 1, 1} := by
  rw [x3211_e1]
  exact x3211_z1_parts

theorem x3211_c1 : cyc (x3211_y1 * x3211_g) = 4 := by
  rw [x3211_e1]
  exact x3211_z1_cyc

def x3211_y2 : Perm (Fin 7) := swap (2 : Fin 7) 3 * 1

theorem x3211_y2_parts : parts x3211_y2 = {2, 1, 1, 1, 1, 1} := by
  have h0 := desc_one (n := 7) (by norm_num)
  have h1 : Desc (swap (2 : Fin 7) 3 * 1) ![0, 1, 2, 2, 4, 5, 6]
      {2, 1, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h1.2

theorem x3211_y2_cyc : cyc x3211_y2 = 6 := by
  show Multiset.card (parts x3211_y2) = 6
  rw [x3211_y2_parts]
  rfl

def x3211_z2 : Perm (Fin 7) := swap (0 : Fin 7) 1 * (swap (1 : Fin 7) 3 * (swap (3 : Fin 7) 4 * (swap (4 : Fin 7) 2 * 1)))

theorem x3211_z2_parts : parts x3211_z2 = {5, 1, 1} := by
  have h0 := desc_one (n := 7) (by norm_num)
  have h1 : Desc (swap (4 : Fin 7) 2 * 1) ![0, 1, 4, 3, 4, 5, 6]
      {2, 1, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (3 : Fin 7) 4 * (swap (4 : Fin 7) 2 * 1)) ![0, 1, 3, 3, 3, 5, 6]
      {3, 1, 1, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (1 : Fin 7) 3 * (swap (3 : Fin 7) 4 * (swap (4 : Fin 7) 2 * 1))) ![0, 1, 1, 1, 1, 5, 6]
      {4, 1, 1, 1} :=
    desc_step 1 3 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : Desc (swap (0 : Fin 7) 1 * (swap (1 : Fin 7) 3 * (swap (3 : Fin 7) 4 * (swap (4 : Fin 7) 2 * 1)))) ![0, 0, 0, 0, 0, 5, 6]
      {5, 1, 1} :=
    desc_step 1 4 h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h4.2

theorem x3211_z2_cyc : cyc x3211_z2 = 3 := by
  show Multiset.card (parts x3211_z2) = 3
  rw [x3211_z2_parts]
  rfl

theorem x3211_e2 : x3211_y2 * x3211_g = x3211_z2 := by decide

theorem x3211_q2 : parts (x3211_y2 * x3211_g) = {5, 1, 1} := by
  rw [x3211_e2]
  exact x3211_z2_parts

theorem x3211_c2 : cyc (x3211_y2 * x3211_g) = 3 := by
  rw [x3211_e2]
  exact x3211_z2_cyc

def x3211_y3 : Perm (Fin 7) := swap (1 : Fin 7) 3 * (swap (3 : Fin 7) 2 * (swap (2 : Fin 7) 4 * (swap (4 : Fin 7) 5 * (swap (5 : Fin 7) 6 * 1))))

theorem x3211_y3_parts : parts x3211_y3 = {6, 1} := by
  have h0 := desc_one (n := 7) (by norm_num)
  have h1 : Desc (swap (5 : Fin 7) 6 * 1) ![0, 1, 2, 3, 4, 5, 5]
      {2, 1, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (4 : Fin 7) 5 * (swap (5 : Fin 7) 6 * 1)) ![0, 1, 2, 3, 4, 4, 4]
      {3, 1, 1, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (2 : Fin 7) 4 * (swap (4 : Fin 7) 5 * (swap (5 : Fin 7) 6 * 1))) ![0, 1, 2, 3, 2, 2, 2]
      {4, 1, 1, 1} :=
    desc_step 1 3 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : Desc (swap (3 : Fin 7) 2 * (swap (2 : Fin 7) 4 * (swap (4 : Fin 7) 5 * (swap (5 : Fin 7) 6 * 1)))) ![0, 1, 3, 3, 3, 3, 3]
      {5, 1, 1} :=
    desc_step 1 4 h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 : Desc (swap (1 : Fin 7) 3 * (swap (3 : Fin 7) 2 * (swap (2 : Fin 7) 4 * (swap (4 : Fin 7) 5 * (swap (5 : Fin 7) 6 * 1))))) ![0, 1, 1, 1, 1, 1, 1]
      {6, 1} :=
    desc_step 1 5 h4 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h5.2

theorem x3211_y3_cyc : cyc x3211_y3 = 2 := by
  show Multiset.card (parts x3211_y3) = 2
  rw [x3211_y3_parts]
  rfl

def x3211_z3 : Perm (Fin 7) := swap (0 : Fin 7) 3 * (swap (3 : Fin 7) 5 * (swap (5 : Fin 7) 6 * (swap (6 : Fin 7) 1 * (swap (1 : Fin 7) 4 * (swap (4 : Fin 7) 2 * 1)))))

theorem x3211_z3_parts : parts x3211_z3 = {7} := by
  have h0 := desc_one (n := 7) (by norm_num)
  have h1 : Desc (swap (4 : Fin 7) 2 * 1) ![0, 1, 4, 3, 4, 5, 6]
      {2, 1, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (1 : Fin 7) 4 * (swap (4 : Fin 7) 2 * 1)) ![0, 1, 1, 3, 1, 5, 6]
      {3, 1, 1, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (6 : Fin 7) 1 * (swap (1 : Fin 7) 4 * (swap (4 : Fin 7) 2 * 1))) ![0, 6, 6, 3, 6, 5, 6]
      {4, 1, 1, 1} :=
    desc_step 1 3 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : Desc (swap (5 : Fin 7) 6 * (swap (6 : Fin 7) 1 * (swap (1 : Fin 7) 4 * (swap (4 : Fin 7) 2 * 1)))) ![0, 5, 5, 3, 5, 5, 5]
      {5, 1, 1} :=
    desc_step 1 4 h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 : Desc (swap (3 : Fin 7) 5 * (swap (5 : Fin 7) 6 * (swap (6 : Fin 7) 1 * (swap (1 : Fin 7) 4 * (swap (4 : Fin 7) 2 * 1))))) ![0, 3, 3, 3, 3, 3, 3]
      {6, 1} :=
    desc_step 1 5 h4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6 : Desc (swap (0 : Fin 7) 3 * (swap (3 : Fin 7) 5 * (swap (5 : Fin 7) 6 * (swap (6 : Fin 7) 1 * (swap (1 : Fin 7) 4 * (swap (4 : Fin 7) 2 * 1)))))) ![0, 0, 0, 0, 0, 0, 0]
      {7} :=
    desc_step 1 6 h5 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h6.2

theorem x3211_z3_cyc : cyc x3211_z3 = 1 := by
  show Multiset.card (parts x3211_z3) = 1
  rw [x3211_z3_parts]
  rfl

theorem x3211_e3 : x3211_y3 * x3211_g = x3211_z3 := by decide

theorem x3211_q3 : parts (x3211_y3 * x3211_g) = {7} := by
  rw [x3211_e3]
  exact x3211_z3_parts

theorem x3211_c3 : cyc (x3211_y3 * x3211_g) = 1 := by
  rw [x3211_e3]
  exact x3211_z3_cyc

def x3211_y4 : Perm (Fin 7) := swap (0 : Fin 7) 2 * (swap (2 : Fin 7) 1 * (swap (3 : Fin 7) 4 * 1))

theorem x3211_y4_parts : parts x3211_y4 = {3, 2, 1, 1} := by
  have h0 := desc_one (n := 7) (by norm_num)
  have h1 : Desc (swap (3 : Fin 7) 4 * 1) ![0, 1, 2, 3, 3, 5, 6]
      {2, 1, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (2 : Fin 7) 1 * (swap (3 : Fin 7) 4 * 1)) ![0, 2, 2, 3, 3, 5, 6]
      {2, 2, 1, 1, 1} :=
    desc_step 1 1 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (0 : Fin 7) 2 * (swap (2 : Fin 7) 1 * (swap (3 : Fin 7) 4 * 1))) ![0, 0, 0, 3, 3, 5, 6]
      {3, 2, 1, 1} :=
    desc_step 1 2 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h3.2

theorem x3211_y4_cyc : cyc x3211_y4 = 4 := by
  show Multiset.card (parts x3211_y4) = 4
  rw [x3211_y4_parts]
  rfl

def x3211_z4 : Perm (Fin 7) := 1

theorem x3211_z4_parts : parts x3211_z4 = Multiset.replicate 7 1 :=
  (desc_one (n := 7) (by norm_num)).2

theorem x3211_z4_cyc : cyc x3211_z4 = 7 := by
  show Multiset.card (parts x3211_z4) = 7
  rw [x3211_z4_parts]
  rfl

theorem x3211_e4 : x3211_y4 * x3211_g = x3211_z4 := by decide

theorem x3211_q4 : parts (x3211_y4 * x3211_g) = Multiset.replicate 7 1 := by
  rw [x3211_e4]
  exact x3211_z4_parts

theorem x3211_c4 : cyc (x3211_y4 * x3211_g) = 7 := by
  rw [x3211_e4]
  exact x3211_z4_cyc

def x3211_y5 : Perm (Fin 7) := swap (0 : Fin 7) 1 * (swap (1 : Fin 7) 2 * (swap (2 : Fin 7) 3 * (swap (3 : Fin 7) 4 * (swap (4 : Fin 7) 5 * (swap (5 : Fin 7) 6 * 1)))))

theorem x3211_y5_parts : parts x3211_y5 = {7} := by
  have h0 := desc_one (n := 7) (by norm_num)
  have h1 : Desc (swap (5 : Fin 7) 6 * 1) ![0, 1, 2, 3, 4, 5, 5]
      {2, 1, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (4 : Fin 7) 5 * (swap (5 : Fin 7) 6 * 1)) ![0, 1, 2, 3, 4, 4, 4]
      {3, 1, 1, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (3 : Fin 7) 4 * (swap (4 : Fin 7) 5 * (swap (5 : Fin 7) 6 * 1))) ![0, 1, 2, 3, 3, 3, 3]
      {4, 1, 1, 1} :=
    desc_step 1 3 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : Desc (swap (2 : Fin 7) 3 * (swap (3 : Fin 7) 4 * (swap (4 : Fin 7) 5 * (swap (5 : Fin 7) 6 * 1)))) ![0, 1, 2, 2, 2, 2, 2]
      {5, 1, 1} :=
    desc_step 1 4 h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 : Desc (swap (1 : Fin 7) 2 * (swap (2 : Fin 7) 3 * (swap (3 : Fin 7) 4 * (swap (4 : Fin 7) 5 * (swap (5 : Fin 7) 6 * 1))))) ![0, 1, 1, 1, 1, 1, 1]
      {6, 1} :=
    desc_step 1 5 h4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6 : Desc (swap (0 : Fin 7) 1 * (swap (1 : Fin 7) 2 * (swap (2 : Fin 7) 3 * (swap (3 : Fin 7) 4 * (swap (4 : Fin 7) 5 * (swap (5 : Fin 7) 6 * 1)))))) ![0, 0, 0, 0, 0, 0, 0]
      {7} :=
    desc_step 1 6 h5 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h6.2

theorem x3211_y5_cyc : cyc x3211_y5 = 1 := by
  show Multiset.card (parts x3211_y5) = 1
  rw [x3211_y5_parts]
  rfl

def x3211_z5 : Perm (Fin 7) := swap (0 : Fin 7) 2 * (swap (2 : Fin 7) 1 * (swap (1 : Fin 7) 3 * (swap (3 : Fin 7) 5 * (swap (5 : Fin 7) 6 * 1))))

theorem x3211_z5_parts : parts x3211_z5 = {6, 1} := by
  have h0 := desc_one (n := 7) (by norm_num)
  have h1 : Desc (swap (5 : Fin 7) 6 * 1) ![0, 1, 2, 3, 4, 5, 5]
      {2, 1, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (3 : Fin 7) 5 * (swap (5 : Fin 7) 6 * 1)) ![0, 1, 2, 3, 4, 3, 3]
      {3, 1, 1, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (1 : Fin 7) 3 * (swap (3 : Fin 7) 5 * (swap (5 : Fin 7) 6 * 1))) ![0, 1, 2, 1, 4, 1, 1]
      {4, 1, 1, 1} :=
    desc_step 1 3 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : Desc (swap (2 : Fin 7) 1 * (swap (1 : Fin 7) 3 * (swap (3 : Fin 7) 5 * (swap (5 : Fin 7) 6 * 1)))) ![0, 2, 2, 2, 4, 2, 2]
      {5, 1, 1} :=
    desc_step 1 4 h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 : Desc (swap (0 : Fin 7) 2 * (swap (2 : Fin 7) 1 * (swap (1 : Fin 7) 3 * (swap (3 : Fin 7) 5 * (swap (5 : Fin 7) 6 * 1))))) ![0, 0, 0, 0, 4, 0, 0]
      {6, 1} :=
    desc_step 1 5 h4 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h5.2

theorem x3211_z5_cyc : cyc x3211_z5 = 2 := by
  show Multiset.card (parts x3211_z5) = 2
  rw [x3211_z5_parts]
  rfl

theorem x3211_e5 : x3211_y5 * x3211_g = x3211_z5 := by decide

theorem x3211_q5 : parts (x3211_y5 * x3211_g) = {6, 1} := by
  rw [x3211_e5]
  exact x3211_z5_parts

theorem x3211_c5 : cyc (x3211_y5 * x3211_g) = 2 := by
  rw [x3211_e5]
  exact x3211_z5_cyc

def x3211_y6 : Perm (Fin 7) := swap (0 : Fin 7) 2 * (swap (2 : Fin 7) 3 * (swap (3 : Fin 7) 4 * (swap (4 : Fin 7) 1 * 1)))

theorem x3211_y6_parts : parts x3211_y6 = {5, 1, 1} := by
  have h0 := desc_one (n := 7) (by norm_num)
  have h1 : Desc (swap (4 : Fin 7) 1 * 1) ![0, 4, 2, 3, 4, 5, 6]
      {2, 1, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (3 : Fin 7) 4 * (swap (4 : Fin 7) 1 * 1)) ![0, 3, 2, 3, 3, 5, 6]
      {3, 1, 1, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (2 : Fin 7) 3 * (swap (3 : Fin 7) 4 * (swap (4 : Fin 7) 1 * 1))) ![0, 2, 2, 2, 2, 5, 6]
      {4, 1, 1, 1} :=
    desc_step 1 3 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : Desc (swap (0 : Fin 7) 2 * (swap (2 : Fin 7) 3 * (swap (3 : Fin 7) 4 * (swap (4 : Fin 7) 1 * 1)))) ![0, 0, 0, 0, 0, 5, 6]
      {5, 1, 1} :=
    desc_step 1 4 h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h4.2

theorem x3211_y6_cyc : cyc x3211_y6 = 3 := by
  show Multiset.card (parts x3211_y6) = 3
  rw [x3211_y6_parts]
  rfl

def x3211_z6 : Perm (Fin 7) := swap (1 : Fin 7) 3 * 1

theorem x3211_z6_parts : parts x3211_z6 = {2, 1, 1, 1, 1, 1} := by
  have h0 := desc_one (n := 7) (by norm_num)
  have h1 : Desc (swap (1 : Fin 7) 3 * 1) ![0, 1, 2, 1, 4, 5, 6]
      {2, 1, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h1.2

theorem x3211_z6_cyc : cyc x3211_z6 = 6 := by
  show Multiset.card (parts x3211_z6) = 6
  rw [x3211_z6_parts]
  rfl

theorem x3211_e6 : x3211_y6 * x3211_g = x3211_z6 := by decide

theorem x3211_q6 : parts (x3211_y6 * x3211_g) = {2, 1, 1, 1, 1, 1} := by
  rw [x3211_e6]
  exact x3211_z6_parts

theorem x3211_c6 : cyc (x3211_y6 * x3211_g) = 6 := by
  rw [x3211_e6]
  exact x3211_z6_cyc

theorem x3211_o12 : ∀ w, IsConj w x3211_y1 →
    ¬ IsConj (w * x3211_g) (x3211_y2 * x3211_g) :=
  zero_deg (by rw [x3211_y1_cyc, x3211_g_cyc, x3211_c2]; decide)

theorem x3211_o13 : ∀ w, IsConj w x3211_y1 →
    ¬ IsConj (w * x3211_g) (x3211_y3 * x3211_g) :=
  zero_deg (by rw [x3211_y1_cyc, x3211_g_cyc, x3211_c3]; decide)

theorem x3211_o14 : ∀ w, IsConj w x3211_y1 →
    ¬ IsConj (w * x3211_g) (x3211_y4 * x3211_g) :=
  zero_deg (by rw [x3211_y1_cyc, x3211_g_cyc, x3211_c4]; decide)

theorem x3211_o15 : ∀ w, IsConj w x3211_y1 →
    ¬ IsConj (w * x3211_g) (x3211_y5 * x3211_g) :=
  zero_deg (by rw [x3211_y1_cyc, x3211_g_cyc, x3211_c5]; decide)

theorem x3211_o16 : ∀ w, IsConj w x3211_y1 →
    ¬ IsConj (w * x3211_g) (x3211_y6 * x3211_g) :=
  zero_deg (by rw [x3211_y1_cyc, x3211_g_cyc, x3211_c6]; decide)

theorem x3211_o23 : ∀ w, IsConj w x3211_y2 →
    ¬ IsConj (w * x3211_g) (x3211_y3 * x3211_g) :=
  zero_deg (by rw [x3211_y2_cyc, x3211_g_cyc, x3211_c3]; decide)

theorem x3211_o24 : ∀ w, IsConj w x3211_y2 →
    ¬ IsConj (w * x3211_g) (x3211_y4 * x3211_g) :=
  zero_deg (by rw [x3211_y2_cyc, x3211_g_cyc, x3211_c4]; decide)

theorem x3211_o25 : ∀ w, IsConj w x3211_y2 →
    ¬ IsConj (w * x3211_g) (x3211_y5 * x3211_g) :=
  zero_deg (by rw [x3211_y2_cyc, x3211_g_cyc, x3211_c5]; decide)

theorem x3211_o26 : ∀ w, IsConj w x3211_y2 →
    ¬ IsConj (w * x3211_g) (x3211_y6 * x3211_g) :=
  zero_deg (by rw [x3211_y2_cyc, x3211_g_cyc, x3211_c6]; decide)

theorem x3211_o34 : ∀ w, IsConj w x3211_y3 →
    ¬ IsConj (w * x3211_g) (x3211_y4 * x3211_g) :=
  zero_deg (by rw [x3211_y3_cyc, x3211_g_cyc, x3211_c4]; decide)

theorem x3211_o35 : ∀ w, IsConj w x3211_y3 →
    ¬ IsConj (w * x3211_g) (x3211_y5 * x3211_g) :=
  zero_par (by rw [x3211_y3_cyc, x3211_g_cyc, x3211_c5]; decide)

theorem x3211_o36 : ∀ w, IsConj w x3211_y3 →
    ¬ IsConj (w * x3211_g) (x3211_y6 * x3211_g) :=
  zero_deg (by rw [x3211_y3_cyc, x3211_g_cyc, x3211_c6]; decide)

theorem x3211_o45 : ∀ w, IsConj w x3211_y4 →
    ¬ IsConj (w * x3211_g) (x3211_y5 * x3211_g) :=
  zero_par (by rw [x3211_y4_cyc, x3211_g_cyc, x3211_c5]; decide)

theorem x3211_o46 : ∀ w, IsConj w x3211_y4 →
    ¬ IsConj (w * x3211_g) (x3211_y6 * x3211_g) :=
  zero_par (by rw [x3211_y4_cyc, x3211_g_cyc, x3211_c6]; decide)

theorem x3211_o56 : ∀ w, IsConj w x3211_y5 →
    ¬ IsConj (w * x3211_g) (x3211_y6 * x3211_g) :=
  zero_deg (by rw [x3211_y5_cyc, x3211_g_cyc, x3211_c6]; decide)

theorem x3211_tri : Tri x3211_g 6 := by
  refine ⟨Fin 6, inferInstance, fun i => i.val,
    ![x3211_y1, x3211_y2, x3211_y3, x3211_y4, x3211_y5, x3211_y6], Fin.val_injective, ?_, ?_⟩
  · simp
  · intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd hab (by decide)
    · exact x3211_o12
    · exact x3211_o13
    · exact x3211_o14
    · exact x3211_o15
    · exact x3211_o16
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact x3211_o23
    · exact x3211_o24
    · exact x3211_o25
    · exact x3211_o26
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact x3211_o34
    · exact x3211_o35
    · exact x3211_o36
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact x3211_o45
    · exact x3211_o46
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact x3211_o56
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)

/-! #### class (4, 2, 1, 1) -/

def x4211_g : Perm (Fin 8) := swap (0 : Fin 8) 1 * (swap (1 : Fin 8) 2 * (swap (2 : Fin 8) 3 * (swap (4 : Fin 8) 5 * 1)))

theorem x4211_g_parts : parts x4211_g = {4, 2, 1, 1} := by
  have h0 := desc_one (n := 8) (by norm_num)
  have h1 : Desc (swap (4 : Fin 8) 5 * 1) ![0, 1, 2, 3, 4, 4, 6, 7]
      {2, 1, 1, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (2 : Fin 8) 3 * (swap (4 : Fin 8) 5 * 1)) ![0, 1, 2, 2, 4, 4, 6, 7]
      {2, 2, 1, 1, 1, 1} :=
    desc_step 1 1 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (1 : Fin 8) 2 * (swap (2 : Fin 8) 3 * (swap (4 : Fin 8) 5 * 1))) ![0, 1, 1, 1, 4, 4, 6, 7]
      {3, 2, 1, 1, 1} :=
    desc_step 1 2 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : Desc (swap (0 : Fin 8) 1 * (swap (1 : Fin 8) 2 * (swap (2 : Fin 8) 3 * (swap (4 : Fin 8) 5 * 1)))) ![0, 0, 0, 0, 4, 4, 6, 7]
      {4, 2, 1, 1} :=
    desc_step 1 3 h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h4.2

theorem x4211_g_cyc : cyc x4211_g = 4 := by
  show Multiset.card (parts x4211_g) = 4
  rw [x4211_g_parts]
  rfl

def x4211_y1 : Perm (Fin 8) := 1

theorem x4211_y1_parts : parts x4211_y1 = Multiset.replicate 8 1 :=
  (desc_one (n := 8) (by norm_num)).2

theorem x4211_y1_cyc : cyc x4211_y1 = 8 := by
  show Multiset.card (parts x4211_y1) = 8
  rw [x4211_y1_parts]
  rfl

def x4211_z1 : Perm (Fin 8) := swap (0 : Fin 8) 1 * (swap (1 : Fin 8) 2 * (swap (2 : Fin 8) 3 * (swap (4 : Fin 8) 5 * 1)))

theorem x4211_z1_parts : parts x4211_z1 = {4, 2, 1, 1} := by
  have h0 := desc_one (n := 8) (by norm_num)
  have h1 : Desc (swap (4 : Fin 8) 5 * 1) ![0, 1, 2, 3, 4, 4, 6, 7]
      {2, 1, 1, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (2 : Fin 8) 3 * (swap (4 : Fin 8) 5 * 1)) ![0, 1, 2, 2, 4, 4, 6, 7]
      {2, 2, 1, 1, 1, 1} :=
    desc_step 1 1 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (1 : Fin 8) 2 * (swap (2 : Fin 8) 3 * (swap (4 : Fin 8) 5 * 1))) ![0, 1, 1, 1, 4, 4, 6, 7]
      {3, 2, 1, 1, 1} :=
    desc_step 1 2 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : Desc (swap (0 : Fin 8) 1 * (swap (1 : Fin 8) 2 * (swap (2 : Fin 8) 3 * (swap (4 : Fin 8) 5 * 1)))) ![0, 0, 0, 0, 4, 4, 6, 7]
      {4, 2, 1, 1} :=
    desc_step 1 3 h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h4.2

theorem x4211_z1_cyc : cyc x4211_z1 = 4 := by
  show Multiset.card (parts x4211_z1) = 4
  rw [x4211_z1_parts]
  rfl

theorem x4211_e1 : x4211_y1 * x4211_g = x4211_z1 := by decide

theorem x4211_q1 : parts (x4211_y1 * x4211_g) = {4, 2, 1, 1} := by
  rw [x4211_e1]
  exact x4211_z1_parts

theorem x4211_c1 : cyc (x4211_y1 * x4211_g) = 4 := by
  rw [x4211_e1]
  exact x4211_z1_cyc

def x4211_y2 : Perm (Fin 8) := swap (3 : Fin 8) 4 * 1

theorem x4211_y2_parts : parts x4211_y2 = {2, 1, 1, 1, 1, 1, 1} := by
  have h0 := desc_one (n := 8) (by norm_num)
  have h1 : Desc (swap (3 : Fin 8) 4 * 1) ![0, 1, 2, 3, 3, 5, 6, 7]
      {2, 1, 1, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h1.2

theorem x4211_y2_cyc : cyc x4211_y2 = 7 := by
  show Multiset.card (parts x4211_y2) = 7
  rw [x4211_y2_parts]
  rfl

def x4211_z2 : Perm (Fin 8) := swap (0 : Fin 8) 1 * (swap (1 : Fin 8) 2 * (swap (2 : Fin 8) 4 * (swap (4 : Fin 8) 5 * (swap (5 : Fin 8) 3 * 1))))

theorem x4211_z2_parts : parts x4211_z2 = {6, 1, 1} := by
  have h0 := desc_one (n := 8) (by norm_num)
  have h1 : Desc (swap (5 : Fin 8) 3 * 1) ![0, 1, 2, 5, 4, 5, 6, 7]
      {2, 1, 1, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (4 : Fin 8) 5 * (swap (5 : Fin 8) 3 * 1)) ![0, 1, 2, 4, 4, 4, 6, 7]
      {3, 1, 1, 1, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (2 : Fin 8) 4 * (swap (4 : Fin 8) 5 * (swap (5 : Fin 8) 3 * 1))) ![0, 1, 2, 2, 2, 2, 6, 7]
      {4, 1, 1, 1, 1} :=
    desc_step 1 3 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : Desc (swap (1 : Fin 8) 2 * (swap (2 : Fin 8) 4 * (swap (4 : Fin 8) 5 * (swap (5 : Fin 8) 3 * 1)))) ![0, 1, 1, 1, 1, 1, 6, 7]
      {5, 1, 1, 1} :=
    desc_step 1 4 h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 : Desc (swap (0 : Fin 8) 1 * (swap (1 : Fin 8) 2 * (swap (2 : Fin 8) 4 * (swap (4 : Fin 8) 5 * (swap (5 : Fin 8) 3 * 1))))) ![0, 0, 0, 0, 0, 0, 6, 7]
      {6, 1, 1} :=
    desc_step 1 5 h4 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h5.2

theorem x4211_z2_cyc : cyc x4211_z2 = 3 := by
  show Multiset.card (parts x4211_z2) = 3
  rw [x4211_z2_parts]
  rfl

theorem x4211_e2 : x4211_y2 * x4211_g = x4211_z2 := by decide

theorem x4211_q2 : parts (x4211_y2 * x4211_g) = {6, 1, 1} := by
  rw [x4211_e2]
  exact x4211_z2_parts

theorem x4211_c2 : cyc (x4211_y2 * x4211_g) = 3 := by
  rw [x4211_e2]
  exact x4211_z2_cyc

def x4211_y3 : Perm (Fin 8) := swap (3 : Fin 8) 4 * (swap (4 : Fin 8) 6 * 1)

theorem x4211_y3_parts : parts x4211_y3 = {3, 1, 1, 1, 1, 1} := by
  have h0 := desc_one (n := 8) (by norm_num)
  have h1 : Desc (swap (4 : Fin 8) 6 * 1) ![0, 1, 2, 3, 4, 5, 4, 7]
      {2, 1, 1, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (3 : Fin 8) 4 * (swap (4 : Fin 8) 6 * 1)) ![0, 1, 2, 3, 3, 5, 3, 7]
      {3, 1, 1, 1, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h2.2

theorem x4211_y3_cyc : cyc x4211_y3 = 6 := by
  show Multiset.card (parts x4211_y3) = 6
  rw [x4211_y3_parts]
  rfl

def x4211_z3 : Perm (Fin 8) := swap (0 : Fin 8) 1 * (swap (1 : Fin 8) 2 * (swap (2 : Fin 8) 4 * (swap (4 : Fin 8) 5 * (swap (5 : Fin 8) 6 * (swap (6 : Fin 8) 3 * 1)))))

theorem x4211_z3_parts : parts x4211_z3 = {7, 1} := by
  have h0 := desc_one (n := 8) (by norm_num)
  have h1 : Desc (swap (6 : Fin 8) 3 * 1) ![0, 1, 2, 6, 4, 5, 6, 7]
      {2, 1, 1, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (5 : Fin 8) 6 * (swap (6 : Fin 8) 3 * 1)) ![0, 1, 2, 5, 4, 5, 5, 7]
      {3, 1, 1, 1, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (4 : Fin 8) 5 * (swap (5 : Fin 8) 6 * (swap (6 : Fin 8) 3 * 1))) ![0, 1, 2, 4, 4, 4, 4, 7]
      {4, 1, 1, 1, 1} :=
    desc_step 1 3 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : Desc (swap (2 : Fin 8) 4 * (swap (4 : Fin 8) 5 * (swap (5 : Fin 8) 6 * (swap (6 : Fin 8) 3 * 1)))) ![0, 1, 2, 2, 2, 2, 2, 7]
      {5, 1, 1, 1} :=
    desc_step 1 4 h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 : Desc (swap (1 : Fin 8) 2 * (swap (2 : Fin 8) 4 * (swap (4 : Fin 8) 5 * (swap (5 : Fin 8) 6 * (swap (6 : Fin 8) 3 * 1))))) ![0, 1, 1, 1, 1, 1, 1, 7]
      {6, 1, 1} :=
    desc_step 1 5 h4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6 : Desc (swap (0 : Fin 8) 1 * (swap (1 : Fin 8) 2 * (swap (2 : Fin 8) 4 * (swap (4 : Fin 8) 5 * (swap (5 : Fin 8) 6 * (swap (6 : Fin 8) 3 * 1)))))) ![0, 0, 0, 0, 0, 0, 0, 7]
      {7, 1} :=
    desc_step 1 6 h5 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h6.2

theorem x4211_z3_cyc : cyc x4211_z3 = 2 := by
  show Multiset.card (parts x4211_z3) = 2
  rw [x4211_z3_parts]
  rfl

theorem x4211_e3 : x4211_y3 * x4211_g = x4211_z3 := by decide

theorem x4211_q3 : parts (x4211_y3 * x4211_g) = {7, 1} := by
  rw [x4211_e3]
  exact x4211_z3_parts

theorem x4211_c3 : cyc (x4211_y3 * x4211_g) = 2 := by
  rw [x4211_e3]
  exact x4211_z3_cyc

def x4211_y4 : Perm (Fin 8) := swap (0 : Fin 8) 1 * (swap (1 : Fin 8) 2 * (swap (3 : Fin 8) 4 * (swap (4 : Fin 8) 6 * (swap (6 : Fin 8) 7 * (swap (7 : Fin 8) 5 * 1)))))

theorem x4211_y4_parts : parts x4211_y4 = {5, 3} := by
  have h0 := desc_one (n := 8) (by norm_num)
  have h1 : Desc (swap (7 : Fin 8) 5 * 1) ![0, 1, 2, 3, 4, 7, 6, 7]
      {2, 1, 1, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (6 : Fin 8) 7 * (swap (7 : Fin 8) 5 * 1)) ![0, 1, 2, 3, 4, 6, 6, 6]
      {3, 1, 1, 1, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (4 : Fin 8) 6 * (swap (6 : Fin 8) 7 * (swap (7 : Fin 8) 5 * 1))) ![0, 1, 2, 3, 4, 4, 4, 4]
      {4, 1, 1, 1, 1} :=
    desc_step 1 3 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : Desc (swap (3 : Fin 8) 4 * (swap (4 : Fin 8) 6 * (swap (6 : Fin 8) 7 * (swap (7 : Fin 8) 5 * 1)))) ![0, 1, 2, 3, 3, 3, 3, 3]
      {5, 1, 1, 1} :=
    desc_step 1 4 h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 : Desc (swap (1 : Fin 8) 2 * (swap (3 : Fin 8) 4 * (swap (4 : Fin 8) 6 * (swap (6 : Fin 8) 7 * (swap (7 : Fin 8) 5 * 1))))) ![0, 1, 1, 3, 3, 3, 3, 3]
      {5, 2, 1} :=
    desc_step 1 1 h4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6 : Desc (swap (0 : Fin 8) 1 * (swap (1 : Fin 8) 2 * (swap (3 : Fin 8) 4 * (swap (4 : Fin 8) 6 * (swap (6 : Fin 8) 7 * (swap (7 : Fin 8) 5 * 1)))))) ![0, 0, 0, 3, 3, 3, 3, 3]
      {5, 3} :=
    desc_step 1 2 h5 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h6.2

theorem x4211_y4_cyc : cyc x4211_y4 = 2 := by
  show Multiset.card (parts x4211_y4) = 2
  rw [x4211_y4_parts]
  rfl

def x4211_z4 : Perm (Fin 8) := swap (0 : Fin 8) 2 * (swap (2 : Fin 8) 4 * (swap (4 : Fin 8) 3 * (swap (3 : Fin 8) 1 * (swap (5 : Fin 8) 6 * (swap (6 : Fin 8) 7 * 1)))))

theorem x4211_z4_parts : parts x4211_z4 = {5, 3} := by
  have h0 := desc_one (n := 8) (by norm_num)
  have h1 : Desc (swap (6 : Fin 8) 7 * 1) ![0, 1, 2, 3, 4, 5, 6, 6]
      {2, 1, 1, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (5 : Fin 8) 6 * (swap (6 : Fin 8) 7 * 1)) ![0, 1, 2, 3, 4, 5, 5, 5]
      {3, 1, 1, 1, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (3 : Fin 8) 1 * (swap (5 : Fin 8) 6 * (swap (6 : Fin 8) 7 * 1))) ![0, 3, 2, 3, 4, 5, 5, 5]
      {3, 2, 1, 1, 1} :=
    desc_step 1 1 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : Desc (swap (4 : Fin 8) 3 * (swap (3 : Fin 8) 1 * (swap (5 : Fin 8) 6 * (swap (6 : Fin 8) 7 * 1)))) ![0, 4, 2, 4, 4, 5, 5, 5]
      {3, 3, 1, 1} :=
    desc_step 1 2 h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 : Desc (swap (2 : Fin 8) 4 * (swap (4 : Fin 8) 3 * (swap (3 : Fin 8) 1 * (swap (5 : Fin 8) 6 * (swap (6 : Fin 8) 7 * 1))))) ![0, 2, 2, 2, 2, 5, 5, 5]
      {4, 3, 1} :=
    desc_step 1 3 h4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6 : Desc (swap (0 : Fin 8) 2 * (swap (2 : Fin 8) 4 * (swap (4 : Fin 8) 3 * (swap (3 : Fin 8) 1 * (swap (5 : Fin 8) 6 * (swap (6 : Fin 8) 7 * 1)))))) ![0, 0, 0, 0, 0, 5, 5, 5]
      {5, 3} :=
    desc_step 1 4 h5 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h6.2

theorem x4211_z4_cyc : cyc x4211_z4 = 2 := by
  show Multiset.card (parts x4211_z4) = 2
  rw [x4211_z4_parts]
  rfl

theorem x4211_e4 : x4211_y4 * x4211_g = x4211_z4 := by decide

theorem x4211_q4 : parts (x4211_y4 * x4211_g) = {5, 3} := by
  rw [x4211_e4]
  exact x4211_z4_parts

theorem x4211_c4 : cyc (x4211_y4 * x4211_g) = 2 := by
  rw [x4211_e4]
  exact x4211_z4_cyc

def x4211_y5 : Perm (Fin 8) := swap (0 : Fin 8) 3 * (swap (3 : Fin 8) 4 * (swap (4 : Fin 8) 5 * (swap (5 : Fin 8) 6 * (swap (6 : Fin 8) 2 * (swap (2 : Fin 8) 1 * 1)))))

theorem x4211_y5_parts : parts x4211_y5 = {7, 1} := by
  have h0 := desc_one (n := 8) (by norm_num)
  have h1 : Desc (swap (2 : Fin 8) 1 * 1) ![0, 2, 2, 3, 4, 5, 6, 7]
      {2, 1, 1, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (6 : Fin 8) 2 * (swap (2 : Fin 8) 1 * 1)) ![0, 6, 6, 3, 4, 5, 6, 7]
      {3, 1, 1, 1, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (5 : Fin 8) 6 * (swap (6 : Fin 8) 2 * (swap (2 : Fin 8) 1 * 1))) ![0, 5, 5, 3, 4, 5, 5, 7]
      {4, 1, 1, 1, 1} :=
    desc_step 1 3 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : Desc (swap (4 : Fin 8) 5 * (swap (5 : Fin 8) 6 * (swap (6 : Fin 8) 2 * (swap (2 : Fin 8) 1 * 1)))) ![0, 4, 4, 3, 4, 4, 4, 7]
      {5, 1, 1, 1} :=
    desc_step 1 4 h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 : Desc (swap (3 : Fin 8) 4 * (swap (4 : Fin 8) 5 * (swap (5 : Fin 8) 6 * (swap (6 : Fin 8) 2 * (swap (2 : Fin 8) 1 * 1))))) ![0, 3, 3, 3, 3, 3, 3, 7]
      {6, 1, 1} :=
    desc_step 1 5 h4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6 : Desc (swap (0 : Fin 8) 3 * (swap (3 : Fin 8) 4 * (swap (4 : Fin 8) 5 * (swap (5 : Fin 8) 6 * (swap (6 : Fin 8) 2 * (swap (2 : Fin 8) 1 * 1)))))) ![0, 0, 0, 0, 0, 0, 0, 7]
      {7, 1} :=
    desc_step 1 6 h5 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h6.2

theorem x4211_y5_cyc : cyc x4211_y5 = 2 := by
  show Multiset.card (parts x4211_y5) = 2
  rw [x4211_y5_parts]
  rfl

def x4211_z5 : Perm (Fin 8) := swap (2 : Fin 8) 4 * (swap (4 : Fin 8) 6 * 1)

theorem x4211_z5_parts : parts x4211_z5 = {3, 1, 1, 1, 1, 1} := by
  have h0 := desc_one (n := 8) (by norm_num)
  have h1 : Desc (swap (4 : Fin 8) 6 * 1) ![0, 1, 2, 3, 4, 5, 4, 7]
      {2, 1, 1, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (2 : Fin 8) 4 * (swap (4 : Fin 8) 6 * 1)) ![0, 1, 2, 3, 2, 5, 2, 7]
      {3, 1, 1, 1, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h2.2

theorem x4211_z5_cyc : cyc x4211_z5 = 6 := by
  show Multiset.card (parts x4211_z5) = 6
  rw [x4211_z5_parts]
  rfl

theorem x4211_e5 : x4211_y5 * x4211_g = x4211_z5 := by decide

theorem x4211_q5 : parts (x4211_y5 * x4211_g) = {3, 1, 1, 1, 1, 1} := by
  rw [x4211_e5]
  exact x4211_z5_parts

theorem x4211_c5 : cyc (x4211_y5 * x4211_g) = 6 := by
  rw [x4211_e5]
  exact x4211_z5_cyc

def x4211_y6 : Perm (Fin 8) := swap (0 : Fin 8) 3 * (swap (3 : Fin 8) 2 * (swap (2 : Fin 8) 1 * (swap (4 : Fin 8) 5 * 1)))

theorem x4211_y6_parts : parts x4211_y6 = {4, 2, 1, 1} := by
  have h0 := desc_one (n := 8) (by norm_num)
  have h1 : Desc (swap (4 : Fin 8) 5 * 1) ![0, 1, 2, 3, 4, 4, 6, 7]
      {2, 1, 1, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (2 : Fin 8) 1 * (swap (4 : Fin 8) 5 * 1)) ![0, 2, 2, 3, 4, 4, 6, 7]
      {2, 2, 1, 1, 1, 1} :=
    desc_step 1 1 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (3 : Fin 8) 2 * (swap (2 : Fin 8) 1 * (swap (4 : Fin 8) 5 * 1))) ![0, 3, 3, 3, 4, 4, 6, 7]
      {3, 2, 1, 1, 1} :=
    desc_step 1 2 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : Desc (swap (0 : Fin 8) 3 * (swap (3 : Fin 8) 2 * (swap (2 : Fin 8) 1 * (swap (4 : Fin 8) 5 * 1)))) ![0, 0, 0, 0, 4, 4, 6, 7]
      {4, 2, 1, 1} :=
    desc_step 1 3 h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h4.2

theorem x4211_y6_cyc : cyc x4211_y6 = 4 := by
  show Multiset.card (parts x4211_y6) = 4
  rw [x4211_y6_parts]
  rfl

def x4211_z6 : Perm (Fin 8) := 1

theorem x4211_z6_parts : parts x4211_z6 = Multiset.replicate 8 1 :=
  (desc_one (n := 8) (by norm_num)).2

theorem x4211_z6_cyc : cyc x4211_z6 = 8 := by
  show Multiset.card (parts x4211_z6) = 8
  rw [x4211_z6_parts]
  rfl

theorem x4211_e6 : x4211_y6 * x4211_g = x4211_z6 := by decide

theorem x4211_q6 : parts (x4211_y6 * x4211_g) = Multiset.replicate 8 1 := by
  rw [x4211_e6]
  exact x4211_z6_parts

theorem x4211_c6 : cyc (x4211_y6 * x4211_g) = 8 := by
  rw [x4211_e6]
  exact x4211_z6_cyc

def x4211_y7 : Perm (Fin 8) := swap (0 : Fin 8) 1 * (swap (1 : Fin 8) 2 * (swap (2 : Fin 8) 4 * (swap (4 : Fin 8) 3 * (swap (3 : Fin 8) 5 * (swap (5 : Fin 8) 6 * (swap (6 : Fin 8) 7 * 1))))))

theorem x4211_y7_parts : parts x4211_y7 = {8} := by
  have h0 := desc_one (n := 8) (by norm_num)
  have h1 : Desc (swap (6 : Fin 8) 7 * 1) ![0, 1, 2, 3, 4, 5, 6, 6]
      {2, 1, 1, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (5 : Fin 8) 6 * (swap (6 : Fin 8) 7 * 1)) ![0, 1, 2, 3, 4, 5, 5, 5]
      {3, 1, 1, 1, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (3 : Fin 8) 5 * (swap (5 : Fin 8) 6 * (swap (6 : Fin 8) 7 * 1))) ![0, 1, 2, 3, 4, 3, 3, 3]
      {4, 1, 1, 1, 1} :=
    desc_step 1 3 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : Desc (swap (4 : Fin 8) 3 * (swap (3 : Fin 8) 5 * (swap (5 : Fin 8) 6 * (swap (6 : Fin 8) 7 * 1)))) ![0, 1, 2, 4, 4, 4, 4, 4]
      {5, 1, 1, 1} :=
    desc_step 1 4 h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 : Desc (swap (2 : Fin 8) 4 * (swap (4 : Fin 8) 3 * (swap (3 : Fin 8) 5 * (swap (5 : Fin 8) 6 * (swap (6 : Fin 8) 7 * 1))))) ![0, 1, 2, 2, 2, 2, 2, 2]
      {6, 1, 1} :=
    desc_step 1 5 h4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6 : Desc (swap (1 : Fin 8) 2 * (swap (2 : Fin 8) 4 * (swap (4 : Fin 8) 3 * (swap (3 : Fin 8) 5 * (swap (5 : Fin 8) 6 * (swap (6 : Fin 8) 7 * 1)))))) ![0, 1, 1, 1, 1, 1, 1, 1]
      {7, 1} :=
    desc_step 1 6 h5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7 : Desc (swap (0 : Fin 8) 1 * (swap (1 : Fin 8) 2 * (swap (2 : Fin 8) 4 * (swap (4 : Fin 8) 3 * (swap (3 : Fin 8) 5 * (swap (5 : Fin 8) 6 * (swap (6 : Fin 8) 7 * 1))))))) ![0, 0, 0, 0, 0, 0, 0, 0]
      {8} :=
    desc_step 1 7 h6 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h7.2

theorem x4211_y7_cyc : cyc x4211_y7 = 1 := by
  show Multiset.card (parts x4211_y7) = 1
  rw [x4211_y7_parts]
  rfl

def x4211_z7 : Perm (Fin 8) := swap (0 : Fin 8) 2 * (swap (2 : Fin 8) 5 * (swap (5 : Fin 8) 3 * (swap (3 : Fin 8) 1 * (swap (1 : Fin 8) 4 * (swap (4 : Fin 8) 6 * (swap (6 : Fin 8) 7 * 1))))))

theorem x4211_z7_parts : parts x4211_z7 = {8} := by
  have h0 := desc_one (n := 8) (by norm_num)
  have h1 : Desc (swap (6 : Fin 8) 7 * 1) ![0, 1, 2, 3, 4, 5, 6, 6]
      {2, 1, 1, 1, 1, 1, 1} :=
    desc_step 1 1 h0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : Desc (swap (4 : Fin 8) 6 * (swap (6 : Fin 8) 7 * 1)) ![0, 1, 2, 3, 4, 5, 4, 4]
      {3, 1, 1, 1, 1, 1} :=
    desc_step 1 2 h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : Desc (swap (1 : Fin 8) 4 * (swap (4 : Fin 8) 6 * (swap (6 : Fin 8) 7 * 1))) ![0, 1, 2, 3, 1, 5, 1, 1]
      {4, 1, 1, 1, 1} :=
    desc_step 1 3 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : Desc (swap (3 : Fin 8) 1 * (swap (1 : Fin 8) 4 * (swap (4 : Fin 8) 6 * (swap (6 : Fin 8) 7 * 1)))) ![0, 3, 2, 3, 3, 5, 3, 3]
      {5, 1, 1, 1} :=
    desc_step 1 4 h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 : Desc (swap (5 : Fin 8) 3 * (swap (3 : Fin 8) 1 * (swap (1 : Fin 8) 4 * (swap (4 : Fin 8) 6 * (swap (6 : Fin 8) 7 * 1))))) ![0, 5, 2, 5, 5, 5, 5, 5]
      {6, 1, 1} :=
    desc_step 1 5 h4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6 : Desc (swap (2 : Fin 8) 5 * (swap (5 : Fin 8) 3 * (swap (3 : Fin 8) 1 * (swap (1 : Fin 8) 4 * (swap (4 : Fin 8) 6 * (swap (6 : Fin 8) 7 * 1)))))) ![0, 2, 2, 2, 2, 2, 2, 2]
      {7, 1} :=
    desc_step 1 6 h5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7 : Desc (swap (0 : Fin 8) 2 * (swap (2 : Fin 8) 5 * (swap (5 : Fin 8) 3 * (swap (3 : Fin 8) 1 * (swap (1 : Fin 8) 4 * (swap (4 : Fin 8) 6 * (swap (6 : Fin 8) 7 * 1))))))) ![0, 0, 0, 0, 0, 0, 0, 0]
      {8} :=
    desc_step 1 7 h6 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h7.2

theorem x4211_z7_cyc : cyc x4211_z7 = 1 := by
  show Multiset.card (parts x4211_z7) = 1
  rw [x4211_z7_parts]
  rfl

theorem x4211_e7 : x4211_y7 * x4211_g = x4211_z7 := by decide

theorem x4211_q7 : parts (x4211_y7 * x4211_g) = {8} := by
  rw [x4211_e7]
  exact x4211_z7_parts

theorem x4211_c7 : cyc (x4211_y7 * x4211_g) = 1 := by
  rw [x4211_e7]
  exact x4211_z7_cyc

theorem x4211_o12 : ∀ w, IsConj w x4211_y1 →
    ¬ IsConj (w * x4211_g) (x4211_y2 * x4211_g) :=
  zero_deg (by rw [x4211_y1_cyc, x4211_g_cyc, x4211_c2]; decide)

theorem x4211_o13 : ∀ w, IsConj w x4211_y1 →
    ¬ IsConj (w * x4211_g) (x4211_y3 * x4211_g) :=
  zero_deg (by rw [x4211_y1_cyc, x4211_g_cyc, x4211_c3]; decide)

theorem x4211_o14 : ∀ w, IsConj w x4211_y1 →
    ¬ IsConj (w * x4211_g) (x4211_y4 * x4211_g) :=
  zero_deg (by rw [x4211_y1_cyc, x4211_g_cyc, x4211_c4]; decide)

theorem x4211_o15 : ∀ w, IsConj w x4211_y1 →
    ¬ IsConj (w * x4211_g) (x4211_y5 * x4211_g) :=
  zero_deg (by rw [x4211_y1_cyc, x4211_g_cyc, x4211_c5]; decide)

theorem x4211_o16 : ∀ w, IsConj w x4211_y1 →
    ¬ IsConj (w * x4211_g) (x4211_y6 * x4211_g) :=
  zero_deg (by rw [x4211_y1_cyc, x4211_g_cyc, x4211_c6]; decide)

theorem x4211_o17 : ∀ w, IsConj w x4211_y1 →
    ¬ IsConj (w * x4211_g) (x4211_y7 * x4211_g) :=
  zero_deg (by rw [x4211_y1_cyc, x4211_g_cyc, x4211_c7]; decide)

theorem x4211_o23 : ∀ w, IsConj w x4211_y2 →
    ¬ IsConj (w * x4211_g) (x4211_y3 * x4211_g) :=
  zero_deg (by rw [x4211_y2_cyc, x4211_g_cyc, x4211_c3]; decide)

theorem x4211_o24 : ∀ w, IsConj w x4211_y2 →
    ¬ IsConj (w * x4211_g) (x4211_y4 * x4211_g) :=
  zero_deg (by rw [x4211_y2_cyc, x4211_g_cyc, x4211_c4]; decide)

theorem x4211_o25 : ∀ w, IsConj w x4211_y2 →
    ¬ IsConj (w * x4211_g) (x4211_y5 * x4211_g) :=
  zero_deg (by rw [x4211_y2_cyc, x4211_g_cyc, x4211_c5]; decide)

theorem x4211_o26 : ∀ w, IsConj w x4211_y2 →
    ¬ IsConj (w * x4211_g) (x4211_y6 * x4211_g) :=
  zero_deg (by rw [x4211_y2_cyc, x4211_g_cyc, x4211_c6]; decide)

theorem x4211_o27 : ∀ w, IsConj w x4211_y2 →
    ¬ IsConj (w * x4211_g) (x4211_y7 * x4211_g) :=
  zero_deg (by rw [x4211_y2_cyc, x4211_g_cyc, x4211_c7]; decide)

theorem x4211_o34 : ∀ w, IsConj w x4211_y3 →
    ¬ IsConj (w * x4211_g) (x4211_y4 * x4211_g) :=
  zero_cyc_merge (t := 2)
    ((isCyc_iff_parts (by norm_num)).mpr (by rw [x4211_y3_parts]; decide))
    (by rw [x4211_c4, x4211_g_cyc])
    (by
      rw [x4211_q4, x4211_g_parts]
      exact fun ⟨m, _, h⟩ =>
        NUM (Or.inl ⟨5, 3, by decide, by decide, by decide⟩) ⟨m, h⟩)

theorem x4211_o35 : ∀ w, IsConj w x4211_y3 →
    ¬ IsConj (w * x4211_g) (x4211_y5 * x4211_g) :=
  zero_cyc_split (t := 2)
    ((isCyc_iff_parts (by norm_num)).mpr (by rw [x4211_y3_parts]; decide))
    (by rw [x4211_c5, x4211_g_cyc])
    (by
      rw [x4211_q5, x4211_g_parts]
      exact fun ⟨a, _, _, h⟩ =>
        NUM (Or.inl ⟨4, 2, by decide, by decide, by decide⟩) ⟨a, h⟩)

theorem x4211_o36 : ∀ w, IsConj w x4211_y3 →
    ¬ IsConj (w * x4211_g) (x4211_y6 * x4211_g) :=
  zero_deg (by rw [x4211_y3_cyc, x4211_g_cyc, x4211_c6]; decide)

theorem x4211_o37 : ∀ w, IsConj w x4211_y3 →
    ¬ IsConj (w * x4211_g) (x4211_y7 * x4211_g) :=
  zero_deg (by rw [x4211_y3_cyc, x4211_g_cyc, x4211_c7]; decide)

theorem x4211_o45 : ∀ w, IsConj w x4211_y4 →
    ¬ IsConj (w * x4211_g) (x4211_y5 * x4211_g) :=
  zero_cyc_dual (t := 2)
    ((isCyc_iff_parts (by norm_num)).mpr (by rw [x4211_q5]; decide))
    (by rw [x4211_y4_cyc, x4211_g_cyc])
    (by
      rw [x4211_y4_parts, x4211_g_parts]
      exact fun ⟨m, _, h⟩ =>
        NUM (Or.inl ⟨5, 3, by decide, by decide, by decide⟩) ⟨m, h⟩)

theorem x4211_o46 : ∀ w, IsConj w x4211_y4 →
    ¬ IsConj (w * x4211_g) (x4211_y6 * x4211_g) :=
  zero_deg (by rw [x4211_y4_cyc, x4211_g_cyc, x4211_c6]; decide)

theorem x4211_o47 : ∀ w, IsConj w x4211_y4 →
    ¬ IsConj (w * x4211_g) (x4211_y7 * x4211_g) :=
  zero_par (by rw [x4211_y4_cyc, x4211_g_cyc, x4211_c7]; decide)

theorem x4211_o56 : ∀ w, IsConj w x4211_y5 →
    ¬ IsConj (w * x4211_g) (x4211_y6 * x4211_g) :=
  zero_deg (by rw [x4211_y5_cyc, x4211_g_cyc, x4211_c6]; decide)

theorem x4211_o57 : ∀ w, IsConj w x4211_y5 →
    ¬ IsConj (w * x4211_g) (x4211_y7 * x4211_g) :=
  zero_par (by rw [x4211_y5_cyc, x4211_g_cyc, x4211_c7]; decide)

theorem x4211_o67 : ∀ w, IsConj w x4211_y6 →
    ¬ IsConj (w * x4211_g) (x4211_y7 * x4211_g) :=
  zero_par (by rw [x4211_y6_cyc, x4211_g_cyc, x4211_c7]; decide)

theorem x4211_tri : Tri x4211_g 7 := by
  refine ⟨Fin 7, inferInstance, fun i => i.val,
    ![x4211_y1, x4211_y2, x4211_y3, x4211_y4, x4211_y5, x4211_y6, x4211_y7], Fin.val_injective, ?_, ?_⟩
  · simp
  · intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd hab (by decide)
    · exact x4211_o12
    · exact x4211_o13
    · exact x4211_o14
    · exact x4211_o15
    · exact x4211_o16
    · exact x4211_o17
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact x4211_o23
    · exact x4211_o24
    · exact x4211_o25
    · exact x4211_o26
    · exact x4211_o27
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact x4211_o34
    · exact x4211_o35
    · exact x4211_o36
    · exact x4211_o37
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact x4211_o45
    · exact x4211_o46
    · exact x4211_o47
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact x4211_o56
    · exact x4211_o57
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact x4211_o67
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)


theorem tri_311 (g : Perm (Fin 5)) (hp : parts g = {3, 1, 1}) : Tri g 4 :=
  Tri.of_isConj x311_tri (isConj_iff_parts.mpr (by rw [hp, x311_g_parts]))

theorem tri_321 (g : Perm (Fin 6)) (hp : parts g = {3, 2, 1}) : Tri g 5 :=
  Tri.of_isConj x321_tri (isConj_iff_parts.mpr (by rw [hp, x321_g_parts]))

theorem tri_3211 (g : Perm (Fin 7)) (hp : parts g = {3, 2, 1, 1}) : Tri g 6 :=
  Tri.of_isConj x3211_tri (isConj_iff_parts.mpr (by rw [hp, x3211_g_parts]))

theorem tri_4211 (g : Perm (Fin 8)) (hp : parts g = {4, 2, 1, 1}) : Tri g 7 :=
  Tri.of_isConj x4211_tri (isConj_iff_parts.mpr (by rw [hp, x4211_g_parts]))

/-- the combinatorial half of the lower bound -/
theorem L_tri (hn : 2 < n) (g : Perm (Fin n)) : Tri g (n - 1) := by
  by_cases he : IsExc (parts g)
  · have hs := parts_sum g
    rcases he with h | h | h | h
    · have hn' : n = 5 := by
        rw [h] at hs
        simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hs
        omega
      subst hn'
      exact tri_311 g h
    · have hn' : n = 6 := by
        rw [h] at hs
        simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hs
        omega
      subst hn'
      exact tri_321 g h
    · have hn' : n = 7 := by
        rw [h] at hs
        simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hs
        omega
      subst hn'
      exact tri_3211 g h
    · have hn' : n = 8 := by
        rw [h] at hs
        simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hs
        omega
      subst hn'
      exact tri_4211 g h
  by_cases hh : IsHook (parts g)
  · obtain ⟨M, k, hk, hMk, hM, hp⟩ := hh
    exact tri_hook g hk hMk hM hp
  exact tri_std hn g he hh

end OMA.S_oeis_a086642.Comb

end

namespace OMA.S_oeis_a086642

namespace Work
abbrev Irr (G : Type) [Group G] := {χ : G → ℂ | IsIrrChar χ}
abbrev Nz {G : Type} [Group G] (g : G) := {χ : G → ℂ // IsIrrChar χ ∧ χ g ≠ 0}

noncomputable section
open scoped MonoidAlgebra
variable {G : Type} [Group G] [Fintype G]

private theorem char_conj_eq (χ : Irr G) {g h : G} (hc : IsConj g h) : χ.val g = χ.val h := by
  obtain ⟨d,ρ,_,hρ⟩ := χ.property
  obtain ⟨a,rfl⟩ := isConj_iff.mp hc
  rw [← hρ, Representation.char_conj]

def classChar (χ : Irr G) : ConjClasses G → ℂ := Quotient.lift χ.val (fun _ _ h => char_conj_eq χ h)

private theorem orth (χ ψ : Irr G) :
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, χ.val g * ψ.val g⁻¹ = if χ = ψ then 1 else 0 := by
  classical
  letI := invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne' : (Nat.card G : ℂ) ≠ 0)
  obtain ⟨d,ρ,hρ,eρ⟩ := χ.property
  obtain ⟨e,σ,hσ,eσ⟩ := ψ.property
  haveI := hρ
  haveI := hσ
  by_cases eq : χ = ψ
  · subst ψ
    rw [if_pos rfl, ← eρ, Representation.char_orthonormal]
    simp [Nonempty.intro (Representation.Equiv.refl ρ)]
  · rw [if_neg eq, ← eρ, ← eσ, Representation.char_orthonormal]
    apply if_neg
    rintro ⟨f⟩
    exact eq (Subtype.ext (eρ.symm.trans ((Representation.char_iso f).symm.trans eσ)))

private def dualChar (χ : Irr G) : (ConjClasses G → ℂ) →ₗ[ℂ] ℂ :=
  (Nat.card G : ℂ)⁻¹ • ∑ g : G, χ.val g⁻¹ • LinearMap.proj (R := ℂ) (φ := fun _ : ConjClasses G => ℂ) (ConjClasses.mk g)

private theorem charLI : LinearIndependent ℂ (classChar (G := G)) := by
  classical
  have eval (i j : Irr G) : dualChar i (classChar j) = if j=i then 1 else 0 := by
    simp only [dualChar, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply, smul_eq_mul]
    change (Nat.card G : ℂ)⁻¹ * ∑ g : G, i.val g⁻¹ * j.val g = _
    simpa only [mul_comm] using orth j i
  exact LinearIndependent.of_pairwise_dual_eq_zero_one _ dualChar
    (fun i j hij => by simp [eval,hij.symm]) (fun i => by simp [eval])

theorem R0 (G : Type) [Group G] [Fintype G] : (Irr G).Finite := by
  letI : Finite (ConjClasses G) := Finite.of_surjective _ ConjClasses.mk_surjective
  letI := Fintype.ofFinite (ConjClasses G)
  exact show Finite (Irr G) from (charLI (G := G)).finite

end

noncomputable section
open scoped MonoidAlgebra
variable {G : Type} [Group G] [Fintype G]

private def element (a : ConjClasses G → ℂ) : ℂ[G] :=
  ∑ g : G, MonoidAlgebra.single g (a (ConjClasses.mk g))

private lemma element_coeff (a : ConjClasses G → ℂ) (g : G) :
    (element a).coeff g = a (ConjClasses.mk g) := by
  classical
  simp [element, Finsupp.single_apply]

private lemma element_comm (a : ConjClasses G → ℂ) (g : G) :
    element a * MonoidAlgebra.single g 1 = MonoidAlgebra.single g 1 * element a := by
  ext h
  simp only [MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_single_mul_apply,
    one_mul, mul_one, element_coeff]
  apply congrArg a
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g⁻¹, by group⟩)

private lemma scalar_action {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (a : ConjClasses G → ℂ) :
    ∃ c : ℂ, ρ.asAlgebraHom (element a) = c • LinearMap.id := by
  let u : ρ.IntertwiningMap ρ :=
    { toLinearMap := ρ.asAlgebraHom (element a)
      isIntertwining' g := by
        change ρ.asAlgebraHom (element a) * ρ g = ρ g * ρ.asAlgebraHom (element a)
        simpa using congrArg ρ.asAlgebraHom (element_comm a g) }
  obtain ⟨c,hc⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).surjective u
  exact ⟨c,(congrArg Representation.IntertwiningMap.toLinearMap hc).symm⟩

private lemma full_irreducible {d : ℕ} [NeZero d] (ρ : Representation ℂ G (Fin d → ℂ))
    (hs : Function.Surjective ρ.asAlgebraHom) : ρ.IsIrreducible := by
  classical
  have hnt : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
    intro h
    have eqn := congrArg Subrepresentation.toSubmodule h
    exact (bot_ne_top : (⊥ : Submodule ℂ (Fin d → ℂ)) ≠ ⊤) eqn
  refine { toNontrivial := ⟨⟨⊥,⊤,hnt⟩⟩, eq_bot_or_eq_top := fun S => ?_ }
  by_cases hz : S = ⊥
  · exact Or.inl hz
  right
  have hn : S.toSubmodule ≠ ⊥ := fun e => hz (Subrepresentation.toSubmodule_injective e)
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv0 (funext h)
  apply Subrepresentation.toSubmodule_injective
  apply top_unique
  intro w _
  let op : Module.End ℂ (Fin d → ℂ) := ((LinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight ((v j)⁻¹ • w))
  obtain ⟨r,hr⟩ := hs op
  have mem : ρ.asAlgebraHom r v ∈ S.toSubmodule := by
    clear hr
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp [S.toSubmodule.zero_mem]
    | add a b ha hb => simpa using S.toSubmodule.add_mem ha hb
    | single g c => simpa using S.toSubmodule.smul_mem c (S.apply_mem_toSubmodule g hv)
  simpa [hr,op,smul_smul,hj] using mem

private def fourier : (ConjClasses G → ℂ) →ₗ[ℂ] (Irr G → ℂ) :=
  LinearMap.pi fun χ => ∑ g : G, χ.val g •
    LinearMap.proj (R := ℂ) (φ := fun _ : ConjClasses G => ℂ) (ConjClasses.mk g)

private lemma fourier_apply (a : ConjClasses G → ℂ) (χ : Irr G) :
    fourier a χ = ∑ g : G, χ.val g * a (ConjClasses.mk g) := by
  simp only [fourier,LinearMap.pi_apply, LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.proj_apply,smul_eq_mul]

private lemma fourier_injective : Function.Injective (fourier (G := G)) := by
  classical
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro a ha
  obtain ⟨n,d,hd,⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ ℂ[G]
  have hzero : e (element a) = 0 := by
    funext i
    letI := hd i
    let proj := Pi.evalAlgHom ℂ (fun i : Fin n => Matrix (Fin (d i)) (Fin (d i)) ℂ) i
    let φ : ℂ[G] →ₐ[ℂ] Module.End ℂ (Fin (d i) → ℂ) :=
      Matrix.toLinAlgEquiv'.toAlgHom.comp (proj.comp e.toAlgHom)
    let ρ : Representation ℂ G (Fin (d i) → ℂ) := (MonoidAlgebra.lift ℂ _ G).symm φ
    have hr : ρ.asAlgebraHom = φ := (MonoidAlgebra.lift ℂ _ G).apply_symm_apply φ
    have hsur : Function.Surjective ρ.asAlgebraHom := by
      rw [hr]
      intro f
      exact ⟨e.symm (Pi.single i (Matrix.toLinAlgEquiv'.symm f)), by simp [φ,proj]⟩
    haveI : ρ.IsIrreducible := full_irreducible ρ hsur
    let χ : Irr G := ⟨ρ.character,d i,ρ,inferInstance,rfl⟩
    have htrace : LinearMap.trace ℂ _ (ρ.asAlgebraHom (element a)) = 0 := by
      have h := congrFun ha χ
      rw [fourier_apply] at h
      simpa [element,Representation.character,χ, mul_comm] using h
    obtain ⟨c,hc⟩ := scalar_action ρ a
    have hcz : c = 0 := by
      simpa [hc, (hd i).out] using htrace
    rw [hcz,zero_smul,hr] at hc
    exact Matrix.toLinAlgEquiv'.injective (by simpa [φ,proj] using hc)
  have he : element a = 0 := e.injective (by simpa using hzero)
  funext C
  obtain ⟨g,rfl⟩ := ConjClasses.mk_surjective C
  rw [← element_coeff a g,he]
  rfl

theorem R1 (G : Type) [Group G] [Fintype G] : Nat.card (Irr G) = Nat.card (ConjClasses G) := by
  classical
  letI := (R0 G).fintype
  letI : Finite (ConjClasses G) := Finite.of_surjective _ ConjClasses.mk_surjective
  letI := Fintype.ofFinite (ConjClasses G)
  apply le_antisymm
  · simpa [Nat.card_eq_fintype_card] using (charLI (G := G)).fintype_card_le_finrank
  · simpa [Nat.card_eq_fintype_card] using LinearMap.finrank_le_finrank_of_injective (fourier_injective (G := G))
end

noncomputable section
open scoped MonoidAlgebra Classical
variable {G : Type} [Group G] [Fintype G]

private lemma char_span : Submodule.span ℂ (Set.range (classChar (G := G))) = ⊤ := by
  letI := (R0 G).fintype
  letI : Finite (ConjClasses G) := Finite.of_surjective _ ConjClasses.mk_surjective
  letI := Fintype.ofFinite (ConjClasses G)
  apply charLI.span_eq_top_of_card_eq_finrank'
  simpa [Nat.card_eq_fintype_card] using R1 G

private def rowAt (y g : G) : (ConjClasses G → ℂ) →ₗ[ℂ] ℂ :=
  ∑ h : G, (if IsConj h y then (1:ℂ) else 0) •
    LinearMap.proj (R := ℂ) (φ := fun _ : ConjClasses G => ℂ) (ConjClasses.mk (h*g))

private lemma rowAt_apply (y g : G) (f : ConjClasses G → ℂ) :
    rowAt y g f = ∑ h : G, if IsConj h y then f (ConjClasses.mk (h*g)) else 0 := by
  simp only [rowAt, LinearMap.sum_apply,LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
    ite_mul,one_mul,zero_mul]

private lemma rowAt_vanish (y g : G) (χ : Irr G) (hz : χ.val g = 0) :
    rowAt y g (classChar χ) = 0 := by
  obtain ⟨d,ρ,hr,hχ⟩ := χ.property
  letI := hr
  let a (c : ConjClasses G) : ℂ := if c=ConjClasses.mk y then 1 else 0
  obtain ⟨c,hc⟩ := scalar_action ρ a
  have h := congrArg (fun T : Module.End ℂ (Fin d → ℂ) => LinearMap.trace ℂ _ (T * ρ g)) hc
  rw [rowAt_apply]
  change (∑ t : G, if IsConj t y then χ.val (t*g) else 0) = 0
  rw [← hχ] at hz ⊢
  change LinearMap.trace ℂ _ (ρ g) = 0 at hz
  simpa [element, a, ← map_mul, Finset.sum_mul, Finset.smul_sum,
    smul_mul_assoc, Representation.character, ConjClasses.mk_eq_mk_iff_isConj, ite_smul,
    hz, apply_ite, show (LinearMap.id : Module.End ℂ (Fin d → ℂ)) = 1 from rfl] using h

private def atomAt (z : G) (C : ConjClasses G) : ℂ := if C = ConjClasses.mk z then 1 else 0

private lemma rowAt_miss (y z g : G) (h : ∀ t, IsConj t y → ¬IsConj (t*g) z) :
    rowAt y g (atomAt z) = 0 := by
  rw [rowAt_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : IsConj t y
  · simp only [if_pos ht,atomAt,ConjClasses.mk_eq_mk_iff_isConj,if_neg (h t ht)]
  · exact if_neg ht

private lemma rowAt_hit (y z g : G) (h : IsConj (y*g) z) :
    rowAt y g (atomAt z) ≠ 0 := by
  let S := Finset.univ.filter fun t : G => IsConj t y ∧ IsConj (t*g) z
  have e : rowAt y g (atomAt z) = (S.card : ℂ) := by
    rw [rowAt_apply]
    simp [S, Finset.card_filter, atomAt, ConjClasses.mk_eq_mk_iff_isConj, ite_and]
  rw [e]
  have hy : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, IsConj.refl _,h⟩
  exact_mod_cast (Finset.card_ne_zero.mpr ⟨y,hy⟩ : S.card ≠ 0)

end

theorem R2 {G : Type} [Group G] [Fintype G] (g : G) (k : ℕ) (y z : Fin k → G)
    (hd : ∀ a, IsConj (y a * g) (z a))
    (ht : ∀ a b, a < b → ∀ y', IsConj y' (y a) → ¬ IsConj (y' * g) (z b)) :
    k ≤ Nat.card (Nz g) := by
  classical
  letI := (R0 G).fintype
  letI : Finite (Nz g) := Finite.of_injective
    (fun χ : Nz g => (⟨χ.val,χ.property.1⟩ : Irr G)) (fun _ _ h => Subtype.ext (congrArg (fun t : Irr G => t.val) h))
  letI := Fintype.ofFinite (Nz g)
  let V (i : Fin k) (χ : Nz g) : ℂ := rowAt (y i) g (classChar ⟨χ.val,χ.property.1⟩)
  have li : LinearIndependent ℂ V := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    let D := ∑ j, c j • rowAt (y j) g
    have ker : Submodule.span ℂ (Set.range (classChar (G := G))) ≤ LinearMap.ker D := by
      apply Submodule.span_le.mpr
      rintro _ ⟨χ,rfl⟩
      change D (classChar χ) = 0
      by_cases h : χ.val g = 0
      · simp [D, LinearMap.sum_apply, rowAt_vanish _ _ χ h]
      · let χ' : Nz g := ⟨χ.val, χ.property,h⟩
        simpa [D,V,χ',LinearMap.sum_apply] using congrFun hc χ'
    rw [char_span] at ker
    by_contra h
    let S := Finset.univ.filter fun j => c j ≠ 0
    have hs : S.Nonempty := ⟨i, by simpa [S] using h⟩
    let b := S.max' hs
    have hb : c b ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hs)).2
    have zero : D (atomAt (z b)) = 0 := ker (Submodule.mem_top)
    have eqn : D (atomAt (z b)) = c b * rowAt (y b) g (atomAt (z b)) := by
      simp only [D,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
      apply Finset.sum_eq_single b
      · intro j _ hj
        by_cases hcj : c j = 0
        · simp [hcj]
        · have hjb : j ≤ b := Finset.le_max' S j (by simpa [S] using hcj)
          rw [rowAt_miss _ _ _ (ht j b (lt_of_le_of_ne hjb hj)), mul_zero]
      · simp
    exact (mul_ne_zero hb (rowAt_hit _ _ _ (hd b))) (eqn.symm.trans zero)
  simpa [Nat.card_eq_fintype_card] using li.fintype_card_le_finrank

theorem P (n : ℕ) :
    Nat.card (ConjClasses (Equiv.Perm (Fin n))) = Fintype.card (Nat.Partition n) := by
  classical
  let f : ConjClasses (Equiv.Perm (Fin n)) → Nat.Partition (Fintype.card (Fin n)) :=
    Quotient.lift Equiv.Perm.partition (fun _ _ h => Equiv.Perm.partition_eq_of_isConj.mp h)
  have inj : Function.Injective f := by
    intro c c' h
    obtain ⟨x,rfl⟩ := ConjClasses.mk_surjective c
    obtain ⟨y,rfl⟩ := ConjClasses.mk_surjective c'
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (Equiv.Perm.partition_eq_of_isConj.mpr h)
  have sur : Function.Surjective f := by
    intro μ
    let t := μ.parts.filter (2 ≤ ·)
    let u := μ.parts.filter (fun a => ¬2 ≤ a)
    have hu : u=Multiset.replicate u.card 1 := Multiset.eq_replicate_card.mpr (by
      intro a ha
      obtain ⟨ha1,ha2⟩ := Multiset.mem_filter.mp ha
      have := μ.parts_pos ha1
      omega)
    have split : t + Multiset.replicate u.card 1 = μ.parts :=
      hu ▸ (Multiset.filter_add_not (2 ≤ ·) μ.parts)
    have tot := congrArg Multiset.sum split
    simp only [Multiset.sum_add,Multiset.sum_replicate,nsmul_eq_mul,mul_one,μ.parts_sum] at tot
    obtain ⟨g,hg⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin n) (m := t)).mpr
      ⟨by omega,fun _ h => (Multiset.mem_filter.mp h).2⟩
    refine ⟨ConjClasses.mk g, Nat.Partition.ext ?_⟩
    change g.cycleType + Multiset.replicate (Fintype.card (Fin n)-g.support.card) 1 = μ.parts
    have eqc : Fintype.card (Fin n)-t.sum=u.card := by
      rw [← tot]
      simp
    rw [← g.sum_cycleType,hg,eqc]
    exact split
  have e := Equiv.ofBijective f ⟨inj,sur⟩
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using Nat.card_congr e

noncomputable section
open scoped Classical
variable {G : Type} [Group G] [Fintype G]

private lemma char_expand (a : ConjClasses G → ℂ) :
    letI := (R0 G).fintype
    ∑ χ : Irr G, dualChar χ a • classChar χ = a := by
  letI := (R0 G).fintype
  let T : (ConjClasses G → ℂ) →ₗ[ℂ] (ConjClasses G → ℂ) :=
    ∑ χ : Irr G, (dualChar χ).smulRight (classChar χ)
  have e : T = LinearMap.id := by
    apply LinearMap.ext_on (char_span (G := G))
    rintro _ ⟨j,rfl⟩
    change T (classChar j) = classChar j
    have eval (i : Irr G) : dualChar i (classChar j) = if j=i then 1 else 0 := by
      simp only [dualChar, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply, smul_eq_mul]
      change (Nat.card G : ℂ)⁻¹ * ∑ g : G, i.val g⁻¹ * j.val g = _
      simpa only [mul_comm] using orth j i
    simp [T,LinearMap.sum_apply,eval,ite_smul]
  simpa [T,LinearMap.sum_apply] using congrArg (fun u : _ →ₗ[ℂ] _ => u a) e

private lemma class_mass {n : ℕ} (hn : 2<n) (g : Equiv.Perm (Fin n)) (hg : g.cycleType={n-1}) :
    Nat.card {h : Equiv.Perm (Fin n) // IsConj g h} * (n-1) = Nat.card (Equiv.Perm (Fin n)) := by
  have e := g.card_isConj_mul_eq
  rw [hg] at e
  convert e using 1
  · congr 1
    simp [show n-(n-1)=1 by omega]
  · simp [Nat.card_eq_fintype_card,Fintype.card_perm]

private lemma perm_char_inv {n : ℕ} (χ : Irr (Equiv.Perm (Fin n))) (g : Equiv.Perm (Fin n)) :
    χ.val g⁻¹ = χ.val g :=
  char_conj_eq χ (Equiv.Perm.isConj_iff_cycleType_eq.mpr g.cycleType_inv)

private def targetPhi {n : ℕ} (g : Equiv.Perm (Fin n)) : ConjClasses (Equiv.Perm (Fin n)) → ℂ :=
  fun c => ((n-1 : ℕ) : ℂ) * atomAt g c

private lemma dual_target {n : ℕ} (hn : 2<n) (g : Equiv.Perm (Fin n)) (hg : g.cycleType={n-1})
    (χ : Irr (Equiv.Perm (Fin n))) : dualChar χ (targetPhi g) = χ.val g := by
  classical
  let S := Finset.univ.filter fun h : Equiv.Perm (Fin n) => IsConj g h
  have card_eq : S.card * (n-1) = Nat.card (Equiv.Perm (Fin n)) := by
    simpa only [S,Nat.card_eq_fintype_card,Fintype.card_subtype] using class_mass hn g hg
  have eqsum : (∑ h : Equiv.Perm (Fin n), χ.val h⁻¹ * targetPhi g (ConjClasses.mk h)) =
      (S.card : ℂ) * ((n-1 : ℕ) : ℂ) * χ.val g := by
    calc
      _ = ∑ h : Equiv.Perm (Fin n), if IsConj g h then ((n-1 : ℕ) : ℂ) * χ.val g else 0 := by
        apply Finset.sum_congr rfl
        intro h _
        by_cases hcon : IsConj g h
        · simp only [targetPhi,atomAt,if_pos hcon,if_pos (ConjClasses.mk_eq_mk_iff_isConj.mpr hcon.symm),
            one_mul,mul_one,perm_char_inv,(char_conj_eq χ hcon).symm,mul_comm]
        · simp only [targetPhi,atomAt,if_neg hcon,if_neg (fun e => hcon (ConjClasses.mk_eq_mk_iff_isConj.mp e).symm),mul_zero]
      _ = _ := by rw [← Finset.sum_filter]; simp [S,mul_assoc]
  simp only [dualChar,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,eqsum,← Nat.cast_mul,card_eq]
  field_simp

private lemma upper_of_integers {n : ℕ} (hn : 2<n) (g : Equiv.Perm (Fin n))
    (hg : g.cycleType={n-1}) (integral : ∀ χ : Irr (Equiv.Perm (Fin n)), ∃ z : ℤ, (z : ℂ)=χ.val g) :
    Nat.card (Nz g) ≤ n-1 := by
  classical
  let G := Equiv.Perm (Fin n)
  letI := (R0 G).fintype
  choose z hz using integral
  have total := congrFun (char_expand (targetPhi g)) (ConjClasses.mk g)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,dual_target hn g hg] at total
  have etarget : targetPhi g (ConjClasses.mk g) = ((n-1 : ℕ) : ℂ) := by simp [targetPhi, atomAt]
  rw [etarget] at total
  replace total : (∑ χ : Irr G, χ.val g * χ.val g) = ((n-1 : ℕ) : ℂ) := total
  simp only [← hz] at total
  have integer_total : ∑ χ : Irr G, z χ * z χ = ((n-1 : ℕ) : ℤ) := by exact_mod_cast total
  let nz := Finset.univ.filter (fun χ : Irr G => χ.val g ≠ 0)
  let e : Nz g ≃ ↥nz :=
    { toFun := fun χ => ⟨⟨χ.val,χ.property.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,χ.property.2⟩⟩
      invFun := fun χ => ⟨χ.val.val,χ.val.property,(Finset.mem_filter.mp χ.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : (nz.card : ℤ) ≤ ∑ χ : Irr G, z χ*z χ := by
    rw [show (nz.card : ℤ) = ∑ χ : Irr G, if χ.val g ≠ 0 then (1:ℤ) else 0 by simp [nz,Finset.card_filter]]
    apply Finset.sum_le_sum
    intro χ _
    by_cases hχ : χ.val g = 0
    · simp [hχ, mul_self_nonneg]
    · have hnon : z χ ≠ 0 := fun eq => hχ (by rw [← hz,eq]; norm_num)
      simp only [if_pos hχ]
      have hpos := mul_self_pos.mpr hnon
      omega
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [integer_total] at h
  exact_mod_cast h

end

noncomputable section
open scoped Classical Pointwise
variable {α : Type} [Fintype α] [DecidableEq α]

private def orbF (g : Equiv.Perm α) (a : α) : Finset α :=
  Finset.univ.filter (g.SameCycle a)

private lemma orb_mem (g : Equiv.Perm α) (a : α) : a ∈ orbF g a := by
  simp [orbF,Equiv.Perm.SameCycle.rfl]

private lemma orb_stable (g : Equiv.Perm α) (a : α) : g • orbF g a = orbF g a := by
  ext y
  rw [Finset.mem_smul_finset]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.apply_right⟩
  · intro hy
    exact ⟨g.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hy).2⟩, g.apply_symm_apply y⟩

private lemma orb_subset (g : Equiv.Perm α) {S : Finset α} (hs : g • S = S)
    {a : α} (ha : a ∈ S) : orbF g a ⊆ S := by
  intro y hy
  obtain ⟨j,rfl⟩ := (Finset.mem_filter.mp hy).2.exists_nat_pow_eq
  clear hy
  induction j with
  | zero => simpa using ha
  | succ j ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    have h := Finset.smul_mem_smul_finset (a := g) ih
    rwa [hs] at h

private def mass (g : Equiv.Perm α) (S : Finset α) : ℂ :=
  ∑ a : α, if orbF g a = S then 1 else 0

private lemma mass_split (g : Equiv.Perm α) {S : Finset α} (hs : g • S = S) :
    mass g S + ∑ T : Finset α, (if T ⊂ S ∧ g • T=T then mass g T else 0) = (S.card : ℂ) := by
  classical
  have all : (∑ T : Finset α, if T ⊆ S ∧ g • T=T then mass g T else 0) = (S.card : ℂ) := by
    have switch (T : Finset α) :
        (if T ⊆ S ∧ g • T=T then mass g T else 0) =
          ∑ a : α, if T ⊆ S ∧ g • T=T then (if orbF g a=T then (1:ℂ) else 0) else 0 := by
      by_cases h : T ⊆ S ∧ g • T=T <;> simp [h,mass]
    simp_rw [switch]
    rw [Finset.sum_comm]
    rw [show (S.card : ℂ) = ∑ a : α, if a∈S then (1:ℂ) else 0 by simp]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single (orbF g a)]
    · by_cases ha : a∈S
      · simp [ha,orb_subset g hs ha,orb_stable]
      · have bad : ¬orbF g a ⊆ S := fun e => ha (e (orb_mem _ _))
        simp [ha,bad]
    · intro T _ ne
      simp [Ne.symm ne]
    · simp
  have one : mass g S = ∑ T : Finset α, if T=S then mass g T else 0 := by simp
  rw [← all,one, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T _
  by_cases ht : T=S
  · subst T; simp [hs]
  · by_cases h : T ⊆ S
    · simp [h, ht, Finset.ssubset_iff_subset_ne.mpr ⟨h,ht⟩]
    · have hn : ¬(T ⊂ S ∧ g • T=T) := fun e => h (le_of_lt e.1)
      simp [h,ht,hn]

variable {G : Type} [Group G] [Fintype G]

private def avg (χ : G → ℂ) : (G → ℂ) →ₗ[ℂ] ℂ :=
  (Nat.card G : ℂ)⁻¹ • ∑ g : G, χ g⁻¹ • LinearMap.proj (R := ℂ) (φ := fun _ : G => ℂ) g

private def fx (X : Type) [Fintype X] [MulAction G X] (g : G) : ℂ :=
  ∑ x : X, if g • x=x then 1 else 0

private lemma fx_int {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (X : Type) [Fintype X] [MulAction G X] :
    ∃ z : ℤ, (z:ℂ)=avg ρ.character (fx X) := by
  classical
  let := invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne' : (Nat.card G : ℂ) ≠ 0)
  let σ : Representation ℂ G (X → ℂ) := Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom.comp
    ((Matrix.permMatrixHom (n := X) (R := ℂ)).comp (MulAction.toPermHom G X))
  have e (g : G) : σ.character g = fx X g := by
    change LinearMap.trace ℂ _ (((MulAction.toPerm g : Equiv.Perm X)⁻¹.permMatrix ℂ).toLin') = _
    rw [Matrix.trace_toLin'_eq,Matrix.trace_permutation,Set.ncard_eq_toFinset_card']
    rw [fx, Finset.sum_boole]
    congr 2
    ext x
    rw [Set.mem_toFinset,Finset.mem_filter]
    simp only [Finset.mem_univ,true_and]
    change (MulAction.toPerm g : Equiv.Perm X).symm x = x ↔ _
    rw [Equiv.symm_apply_eq]
    exact eq_comm
  refine ⟨(Module.finrank ℂ (Representation.IntertwiningMap ρ σ) : ℕ), ?_⟩
  simpa only [avg,LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply,smul_eq_mul,
    Int.cast_natCast,e,mul_comm] using (Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ σ).symm

private def flagMass {X : Type} [Fintype X] [MulAction (Equiv.Perm α) X]
    (S : X → Finset α) (g : Equiv.Perm α) : ℂ :=
  ∑ x : X, if g • x=x then mass g (S x) else 0

private def parts {X : Type} [MulAction (Equiv.Perm α) X]
    (S : X → Finset α) (eqv : ∀ (g : Equiv.Perm α) x, S (g • x) = g • S x) (j : ℕ) :
    SubMulAction (Equiv.Perm α) (X × Finset α) where
  carrier := {p | p.2 ⊆ S p.1 ∧ p.2.card=j}
  smul_mem' g p h := by
    change g • p.2 ⊆ S (g • p.1) ∧ (g • p.2).card=j
    rw [eqv,Finset.card_smul_finset]
    exact ⟨Finset.smul_finset_subset_smul_finset h.1,h.2⟩

private lemma part_sum {X : Type} [Fintype X] [MulAction (Equiv.Perm α) X]
    (S : X → Finset α) (eqv : ∀ (g : Equiv.Perm α) x, S (g • x) = g • S x) (j : ℕ)
    (g : Equiv.Perm α) :
    flagMass (fun p : parts S eqv j => p.val.2) g =
      ∑ x : X, ∑ T : Finset α, if T ⊆ S x ∧ T.card=j ∧ g • x=x ∧ g • T=T then mass g T else 0 := by
  classical
  let q (p : X × Finset α) := p.2 ⊆ S p.1 ∧ p.2.card=j
  let f (p : X × Finset α) : ℂ := if g • p.1=p.1 ∧ g • p.2=p.2 then mass g p.2 else 0
  have aux : flagMass (fun p : parts S eqv j => p.val.2) g = ∑ p : parts S eqv j, f p := by
    unfold flagMass
    apply Finset.sum_congr rfl
    intro p _
    have iff : g • p=p ↔ g • p.val.1=p.val.1 ∧ g • p.val.2=p.val.2 := by
      rw [Subtype.ext_iff, Prod.ext_iff]; rfl
    simp only [iff,f]
  rw [aux, ← Finset.sum_subtype (Finset.univ.filter q) (by intro p; rw [Finset.mem_filter]; simp only [Finset.mem_univ,true_and]; rfl) f, Finset.sum_filter,
      Fintype.sum_prod_type]
  simp only [f,ite_and]

private lemma flag_rec {X : Type} [Fintype X] [MulAction (Equiv.Perm α) X]
    (S : X → Finset α) (eqv : ∀ (g : Equiv.Perm α) x, S (g • x) = g • S x)
    (d : ℕ) (size : ∀ x, (S x).card=d) :
    flagMass S + ∑ j : Fin d, flagMass (fun p : parts S eqv j => p.val.2) =
      (d:ℂ) • fx (G := Equiv.Perm α) X := by
  classical
  funext g
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp_rw [part_sum S eqv]
  simp only [flagMass,fx,Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : g • x=x
  · simp only [hx, true_and, if_true,mul_one]
    rw [Finset.sum_comm]
    have single (T : Finset α) :
        (∑ j : Fin d, if T ⊆ S x ∧ T.card=↑j ∧ g • T=T then mass g T else 0) =
          if T ⊂ S x ∧ g • T=T then mass g T else 0 := by
      by_cases h : T ⊂ S x ∧ g • T=T
      · let k : Fin d := ⟨T.card, by rw [← size x]; exact Finset.card_lt_card h.1⟩
        rw [Finset.sum_eq_single k]
        · simp [k,h,le_of_lt h.1]
        · intro j _ hj
          have ne : T.card ≠ (j:ℕ) := fun e => hj (Fin.ext e.symm)
          simp [ne]
        · simp
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro j _
        have no : ¬(T ⊆ S x ∧ T.card=↑j ∧ g • T=T) := by
          intro ⟨hs,hc,ht⟩
          apply h
          exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hs,fun e => by
            have := j.isLt
            rw [← hc,e,size x] at this
            omega⟩,ht⟩
        simp [no]
    simp_rw [single]
    simpa only [size x] using mass_split g (S := S x) (by rw [← eqv,hx])
  · simp [hx]

private lemma flag_int {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (Equiv.Perm α) V) (d : ℕ) (X : Type)
    [Fintype X] [MulAction (Equiv.Perm α) X]
    (S : X → Finset α) (eqv : ∀ (g : Equiv.Perm α) x, S (g • x) = g • S x)
    (size : ∀ x, (S x).card=d) : ∃ z : ℤ, (z:ℂ)=avg ρ.character (flagMass S) := by
  classical
  induction d using Nat.strong_induction_on generalizing X with
  | h d ih =>
    have ints (j : Fin d) := ih j.val j.isLt (parts S eqv j) (fun p => p.val.2)
      (fun _ _ => rfl) (fun p => p.property.2)
    choose z hz using ints
    obtain ⟨v,hv⟩ := fx_int ρ X
    refine ⟨d*v-∑ j : Fin d, z j, ?_⟩
    have h := congrArg (avg ρ.character) (flag_rec S eqv d size)
    simp only [map_add,map_sum,map_smul,smul_eq_mul] at h
    push_cast
    rw [hv]
    simp_rw [hz]
    linear_combination -h

private def others {n : ℕ} (i : Fin n) := Finset.univ.erase i

private lemma others_size {n : ℕ} (i : Fin n) : (others i).card = n-1 := by simp [others]

private lemma others_eqv {n : ℕ} (g : Equiv.Perm (Fin n)) (i : Fin n) :
    others (g • i) = g • others i := by
  ext y
  rw [Finset.mem_smul_finset]
  simp only [others,Finset.mem_erase,Finset.mem_univ,and_true]
  constructor
  · intro hy
    refine ⟨g.symm y,?_,g.apply_symm_apply y⟩
    intro he
    exact hy ((g.apply_symm_apply y).symm.trans (congrArg g he))
  · rintro ⟨z,hz,rfl⟩
    exact fun e => hz (g.injective e)

private lemma orbit_fixed {n : ℕ} (g : Equiv.Perm (Fin n)) (a : Fin n) (ha : g a=a) :
    orbF g a={a} := by
  ext y
  simp only [orbF,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  exact ⟨fun h => (h.eq_of_left ha).symm,fun e => e ▸ Equiv.Perm.SameCycle.rfl⟩

private lemma type_of_orbit {n : ℕ} (hn : 2<n) (g : Equiv.Perm (Fin n)) {i a : Fin n}
    (hi : g i=i) (h : orbF g a=others i) : g.cycleType={n-1} := by
  have hm (y : Fin n) : g.SameCycle a y ↔ y ≠ i := by
    have := Finset.ext_iff.mp h y
    simpa [orbF,others] using this
  have moved : g a ≠ a := by
    intro e
    rw [orbit_fixed g a e] at h
    have hc := congrArg Finset.card h
    rw [Finset.card_singleton,others_size] at hc
    omega
  have cyc : g.IsCycle := ⟨a,moved,fun {y} hy => (hm y).mpr (fun e => hy (e ▸ hi))⟩
  have hs : g.support=others i := by
    ext y
    simp only [Equiv.Perm.mem_support, others, Finset.mem_erase, Finset.mem_univ,and_true]
    exact ⟨fun hy e => hy (e ▸ hi),fun hy => fun fix => moved (((hm y).mpr hy).apply_eq_self_iff.mpr fix)⟩
  rw [cyc.cycleType,hs,others_size]

private lemma flag_target {n : ℕ} (hn : 2<n) (g : Equiv.Perm (Fin n)) :
    flagMass others g = if g.cycleType={n-1} then ((n-1 : ℕ) : ℂ) else 0 := by
  classical
  by_cases ht : g.cycleType={n-1}
  · rw [if_pos ht]
    have cyc : g.IsCycle := Equiv.Perm.card_cycleType_eq_one.mp (by simp [ht])
    have hc := g.card_fixedPoints
    simp only [Fintype.card_fin,ht,Multiset.sum_singleton] at hc
    have hone : Fintype.card (Function.fixedPoints g) = 1 := by omega
    obtain ⟨i, hall⟩ := Fintype.card_eq_one_iff.mp hone
    have uniq {x} (hx : g x=x) : x=i.val := by exact congrArg Subtype.val (hall ⟨x,hx⟩)
    have hi : g i.val=i.val := i.property
    unfold flagMass
    rw [Finset.sum_eq_single i.val]
    · rw [if_pos (show g • i.val=i.val from hi)]
      have he (a : Fin n) : orbF g a=others i.val ↔ a ≠ i.val := by
        constructor
        · intro h
          have := orb_mem g a
          rw [h] at this
          exact (Finset.mem_erase.mp this).1
        · intro ha
          ext y
          simp only [orbF,others,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,and_true]
          exact ⟨fun sc e => ha (sc.eq_of_right (e ▸ hi) |>.trans e),
            fun hy => cyc.sameCycle (fun h => ha (uniq h)) (fun h => hy (uniq h))⟩
      simp only [mass,he, Finset.sum_boole]
      have eq : Finset.univ.filter (fun a => a ≠ i.val) = others i.val := by ext; simp [others]
      rw [eq,others_size]
    · intro b _ hb
      exact if_neg (fun h => hb (uniq h))
    · simp
  · rw [if_neg ht]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : g • i=i
    · rw [if_pos hi]
      apply Finset.sum_eq_zero
      intro a _
      exact if_neg (fun h => ht (type_of_orbit hn g hi h))
    · exact if_neg hi

end

theorem U {n : ℕ} (hn : 2 < n) (g : Equiv.Perm (Fin n))
    (hg : g.cycleType = {n-1}) : Nat.card (Nz g) ≤ n-1 := by
  classical
  apply upper_of_integers hn g hg
  intro χ
  obtain ⟨d,ρ,_,hρ⟩ := χ.property
  obtain ⟨z,hz⟩ := flag_int ρ (n-1) (Fin n) others others_eqv others_size
  refine ⟨z,hz.trans (?_ : _ = χ.val g)⟩
  rw [← dual_target hn g hg χ]
  simp only [avg,dualChar,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,hρ]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  rw [flag_target hn]
  have same : ConjClasses.mk y = ConjClasses.mk g ↔ y.cycleType={n-1} := by
    rw [ConjClasses.mk_eq_mk_iff_isConj,Equiv.Perm.isConj_iff_cycleType_eq,hg]
  by_cases h : y.cycleType={n-1} <;> simp [h,targetPhi,atomAt,same]

theorem tri_bound {n : ℕ} (g : Equiv.Perm (Fin n)) {k : ℕ} (h : Comb.Tri g k) :
    k ≤ Nat.card (Nz g) := by
  classical
  obtain ⟨ι, _, rk, y, hrk, hk, hz⟩ := h
  let s : Finset ℕ := Finset.univ.image rk
  have hs : s.card = Fintype.card ι := Finset.card_image_of_injective _ hrk
  let e := s.orderIsoOfFin hs
  have hex : ∀ a : Fin (Fintype.card ι), ∃ i : ι, rk i = (e a : ℕ) := by
    intro a
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e a).property
    exact ⟨i, hi⟩
  choose f hf using hex
  refine hk.trans (R2 g (Fintype.card ι) (fun a => y (f a)) (fun a => y (f a) * g)
    (fun a => IsConj.refl _) ?_)
  intro a b hab y' hy'
  apply hz (f a) (f b) _ y' hy'
  rw [hf a, hf b]
  exact_mod_cast e.strictMono hab

private theorem enough_parts (n : ℕ) : n ≤ Fintype.card (Nat.Partition n) := by
  let f (i : Fin n) : Nat.Partition n :=
    { parts := {n - i.val} + Multiset.replicate i.val 1
      parts_pos := by
        intro a ha
        simp only [Multiset.mem_add, Multiset.mem_singleton] at ha
        rcases ha with rfl | h
        · exact Nat.sub_pos_of_lt i.isLt
        · rw [Multiset.eq_of_mem_replicate h]; decide
      parts_sum := by simp }
  have hf : Function.Injective f := by
    intro i j h
    have e := congrArg (fun q : Nat.Partition n => q.parts.card) h
    simpa [f, Fin.ext_iff] using e
  simpa using Fintype.card_le_of_injective f hf

theorem assembled (n : ℕ) (hn : 2 < n) :
    ∃ X : Finset (Equiv.Perm (Fin n) → ℂ), (∀ χ, χ ∈ X ↔ IsIrrChar χ) ∧
      IsGreatest {k : ℕ | ∃ g : Equiv.Perm (Fin n),
        Nat.card {χ : X // (χ : Equiv.Perm (Fin n) → ℂ) g = 0} = k}
        (Fintype.card (Nat.Partition n) - n + 1) := by
  classical
  let G := Equiv.Perm (Fin n)
  let X : Finset (G → ℂ) := (R0 G).toFinset
  have hx (χ : G → ℂ) : χ ∈ X ↔ IsIrrChar χ := (R0 G).mem_toFinset
  refine ⟨X, hx, ?_⟩
  let allEquiv : X ≃ Irr G :=
    { toFun := fun χ => ⟨χ.val, (hx _).mp χ.property⟩
      invFun := fun χ => ⟨χ.val, (hx _).mpr χ.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have size : Fintype.card X = Fintype.card (Nat.Partition n) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr allEquiv, R1 G]
    exact P n
  have split (g : G) :
      Nat.card {χ : X // χ.val g = 0} + Nat.card (Nz g) = Fintype.card (Nat.Partition n) := by
    let nzEquiv : {χ : X // χ.val g ≠ 0} ≃ Nz g :=
      { toFun := fun χ => ⟨χ.val.val, (hx _).mp χ.val.property, χ.property⟩
        invFun := fun χ => ⟨⟨χ.val, (hx _).mpr χ.property.1⟩, χ.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Nat.card_congr nzEquiv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl (fun χ : X => χ.val g = 0)]
    have hle := Fintype.card_subtype_le (fun χ : X => χ.val g = 0)
    omega
  have lb (g : G) : n-1 ≤ Nat.card (Nz g) := by
    exact tri_bound g (Comb.L_tri hn g)
  have pge := enough_parts n
  have zcount (g : G) : Nat.card {χ : X // χ.val g = 0} = Fintype.card (Nat.Partition n) - Nat.card (Nz g) := by
    exact Nat.eq_sub_of_add_eq (split g)
  have arithmetic : Fintype.card (Nat.Partition n) - (n-1) = Fintype.card (Nat.Partition n) - n + 1 := by omega
  constructor
  · obtain ⟨g,hg⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin n) (m := {n-1})).mpr (by
      simp; omega)
    have eqn := le_antisymm (U hn g hg) (lb g)
    exact ⟨g, (zcount g).trans ((congrArg (fun k => Fintype.card (Nat.Partition n) - k) eqn).trans arithmetic)⟩
  · rintro k ⟨g,rfl⟩
    exact (zcount g).le.trans ((Nat.sub_le_sub_left (lb g) _).trans arithmetic.le)

end Work
end OMA.S_oeis_a086642

theorem oma_root_main_oeis_a086642 : type_of% @OMA.S_oeis_a086642.main := by
  intro n hn
  exact OMA.S_oeis_a086642.Work.assembled n hn

/-! ### Step oeis-a086642.R1.H2: the column of an `(n-1)`-cycle

Take `g` an `(n-1)`-cycle. The vendored proof above already contains every ingredient:
* the integrality of the character values at `g` (the first step of `U`),
* column orthogonality at `g`: the squared values sum to `n - 1`
  (the first half of `upper_of_integers`, via `char_expand` and `dual_target`),
* at least `n - 1` irreducible characters do not vanish at `g` (`tri_bound` with `L_tri`).
Integers whose squares sum to `N`, with at least `N` of them nonzero, are all `0` or `±1`
(`h2_unit_values`). The finite set `X` of the step is the set of irreducible characters, so
sums over `X` are sums over `Irr`. -/

namespace OMA.S_oeis_a086642

namespace Work

/-- The defect `x² - [x ≠ 0]` of an integer; it is nonnegative. -/
def h2Defect (x : ℤ) : ℤ := x * x - if x ≠ 0 then 1 else 0

theorem h2Defect_nonneg (x : ℤ) : 0 ≤ h2Defect x := by
  by_cases h : x = 0
  · simp [h2Defect, h]
  · have hp := mul_self_pos.mpr h
    have e : h2Defect x = x * x - 1 := by simp [h2Defect, h]
    omega

/-- Integers whose squares sum to `N`, with at least `N` of them nonzero, lie in `{0, 1, -1}`. -/
theorem h2_unit_values {ι : Type} [Fintype ι] (z : ι → ℤ) (N : ℕ)
    (hsum : ∑ i, z i * z i = (N : ℤ))
    (hcard : N ≤ Nat.card {i // z i ≠ 0}) (i₀ : ι) :
    z i₀ = 0 ∨ z i₀ = 1 ∨ z i₀ = -1 := by
  have hcard' : N ≤ (Finset.univ.filter (fun i => z i ≠ 0)).card := by
    first
    | (rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard; exact hcard)
    | (simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using hcard)
  by_contra hcon
  push_neg at hcon
  obtain ⟨h0, h1, h2⟩ := hcon
  have hcardZ : ((Finset.univ.filter (fun i => z i ≠ 0)).card : ℤ) =
      ∑ i, (if z i ≠ 0 then (1 : ℤ) else 0) := by
    first
    | (rw [Finset.card_filter]; push_cast; done)
    | (rw [Finset.card_filter]; push_cast; rfl)
    | exact_mod_cast (Finset.card_filter (fun i => z i ≠ 0) Finset.univ)
    | (simp [Finset.card_filter]; done)
  have hsplit : ∑ i, z i * z i =
      ((Finset.univ.filter (fun i => z i ≠ 0)).card : ℤ) + ∑ i, h2Defect (z i) := by
    rw [hcardZ, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    show z i * z i = (if z i ≠ 0 then (1 : ℤ) else 0) + h2Defect (z i)
    unfold h2Defect
    ring
  have hle : h2Defect (z i₀) ≤ ∑ i, h2Defect (z i) :=
    Finset.single_le_sum (f := fun i => h2Defect (z i)) (fun i _ => h2Defect_nonneg (z i))
      (Finset.mem_univ i₀)
  have hd0 : h2Defect (z i₀) = z i₀ * z i₀ - 1 := by simp [h2Defect, h0]
  have h4 : 4 ≤ z i₀ * z i₀ := by
    rcases (show 2 ≤ z i₀ ∨ z i₀ ≤ -2 by omega) with h | h
    · nlinarith [mul_self_nonneg (z i₀ - 2)]
    · nlinarith [mul_self_nonneg (z i₀ + 2)]
  have hcardZ' : (N : ℤ) ≤ ((Finset.univ.filter (fun i => z i ≠ 0)).card : ℤ) := by
    exact_mod_cast hcard'
  omega

/-- Character values at an `(n-1)`-cycle are integers (the integrality step of `U`, verbatim). -/
theorem h2_integral {n : ℕ} (hn : 2 < n) (g : Equiv.Perm (Fin n))
    (hg : g.cycleType = {n-1}) :
    ∀ χ : Irr (Equiv.Perm (Fin n)), ∃ z : ℤ, (z : ℂ) = χ.val g := by
  classical
  intro χ
  obtain ⟨d,ρ,_,hρ⟩ := χ.property
  obtain ⟨z,hz⟩ := flag_int ρ (n-1) (Fin n) others others_eqv others_size
  refine ⟨z,hz.trans (?_ : _ = χ.val g)⟩
  rw [← dual_target hn g hg χ]
  simp only [avg,dualChar,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,hρ]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  rw [flag_target hn]
  have same : ConjClasses.mk y = ConjClasses.mk g ↔ y.cycleType={n-1} := by
    rw [ConjClasses.mk_eq_mk_iff_isConj,Equiv.Perm.isConj_iff_cycleType_eq,hg]
  by_cases h : y.cycleType={n-1} <;> simp [h,targetPhi,atomAt,same]

/-- Column orthogonality at an `(n-1)`-cycle: the squared column sums to `n - 1`
(the first half of `upper_of_integers`, verbatim). -/
theorem h2_total {n : ℕ} (hn : 2 < n) (g : Equiv.Perm (Fin n))
    (hg : g.cycleType = {n-1}) :
    letI := (R0 (Equiv.Perm (Fin n))).fintype
    ∑ χ : Irr (Equiv.Perm (Fin n)), χ.val g * χ.val g = ((n-1 : ℕ) : ℂ) := by
  classical
  let G := Equiv.Perm (Fin n)
  letI := (R0 G).fintype
  have total := congrFun (char_expand (targetPhi g)) (ConjClasses.mk g)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,dual_target hn g hg] at total
  have etarget : targetPhi g (ConjClasses.mk g) = ((n-1 : ℕ) : ℂ) := by simp [targetPhi, atomAt]
  rw [etarget] at total
  replace total : (∑ χ : Irr G, χ.val g * χ.val g) = ((n-1 : ℕ) : ℂ) := total
  exact total

/-- The step `H2` of reduction oeis-a086642.R1. -/
theorem h2_step : OMA.R_oeis_a086642_R1.H2 := by
  intro n hn X hX
  classical
  obtain ⟨g,hg⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin n) (m := {n-1})).mpr (by
      simp; omega)
  have integral := h2_integral hn g hg
  letI := (R0 (Equiv.Perm (Fin n))).fintype
  choose z hz using integral
  have total : (∑ χ : Irr (Equiv.Perm (Fin n)), χ.val g * χ.val g) = ((n-1 : ℕ) : ℂ) :=
    h2_total hn g hg
  have total' := total
  simp only [← hz] at total'
  have integer_total : ∑ χ : Irr (Equiv.Perm (Fin n)), z χ * z χ = ((n-1 : ℕ) : ℤ) := by
    exact_mod_cast total'
  have lb : n-1 ≤ Nat.card (Nz g) := tri_bound g (Comb.L_tri hn g)
  have hiff : ∀ χ : Irr (Equiv.Perm (Fin n)), (χ.val g ≠ 0 ↔ z χ ≠ 0) := by
    intro χ
    rw [← hz χ]
    exact Int.cast_ne_zero
  let e : Nz g ≃ {χ : Irr (Equiv.Perm (Fin n)) // z χ ≠ 0} :=
    { toFun := fun χ => ⟨⟨χ.val, χ.property.1⟩, (hiff ⟨χ.val, χ.property.1⟩).mp χ.property.2⟩
      invFun := fun χ => ⟨χ.val.val, χ.val.property, (hiff χ.val).mpr χ.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : n-1 ≤ Nat.card {χ : Irr (Equiv.Perm (Fin n)) // z χ ≠ 0} :=
    lb.trans_eq (Nat.card_congr e)
  refine ⟨g, ?_, ?_⟩
  · intro χ hχ
    have hirr : IsIrrChar χ := (hX χ).mp hχ
    have hzχ : ((z ⟨χ, hirr⟩ : ℤ) : ℂ) = χ g := hz ⟨χ, hirr⟩
    rcases h2_unit_values z (n-1) integer_total hcard ⟨χ, hirr⟩ with h | h | h
    · left
      first
      | (rw [← hzχ, h]; simp; done)
      | (simp [← hzχ, h]; done)
    · right; left
      first
      | (rw [← hzχ, h]; simp; done)
      | (simp [← hzχ, h]; done)
    · right; right
      first
      | (rw [← hzχ, h]; simp; done)
      | (simp [← hzχ, h]; done)
  · have hsum : ∑ χ ∈ X, χ g * χ g =
        ∑ χ : Irr (Equiv.Perm (Fin n)), χ.val g * χ.val g := by
      first
      | exact Finset.sum_subtype X (fun χ => hX χ) (fun χ => χ g * χ g)
      | (rw [← Finset.sum_coe_sort X]
         exact Fintype.sum_equiv
           { toFun := fun χ => ⟨χ.val, (hX _).mp χ.property⟩
             invFun := fun χ => ⟨χ.val, (hX _).mpr χ.property⟩
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl } _ _ (fun _ => rfl))
    have hsq : ∑ χ ∈ X, (χ g)^2 = ∑ χ ∈ X, χ g * χ g := by
      apply Finset.sum_congr rfl
      intro χ _
      ring
    rw [hsq, hsum]
    exact total

end Work

end OMA.S_oeis_a086642

theorem OMA.solution : OMA.R_oeis_a086642_R1.H2 := OMA.S_oeis_a086642.Work.h2_step
