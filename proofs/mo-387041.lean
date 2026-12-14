/-
Copyright 2026 The Open Math Agents Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Open Math Agents
-/
import OMAStatements.S_mo_387041

/-!
# Injectivity of `L → UniversalEnvelopingAlgebra k L` via Birkhoff–Witt Action

We prove that for any field `k` and any Lie algebra `L` over `k`, the canonical Lie algebra
homomorphism `UniversalEnvelopingAlgebra.ι k : L → UniversalEnvelopingAlgebra k L` is injective.
Choosing a `k`-basis `{b_i}_{i ∈ ι}` of `L` and a linear order on `ι`, we construct an explicit
representation `ρ : L →ₗ⁅k⁆ Module.End k (Multiset ι →₀ k)` via the Birkhoff–Witt inductive
action on ordered monomials `Multiset ι`. Since `ρ x (single 0 1)` recovers the basis expansion
of `x`, `ρ` is injective; factoring `ρ` through `UniversalEnvelopingAlgebra.lift` yields
injectivity of `ι`.
-/

namespace OMA.P_mo_387041

open scoped LieAlgebra

section BirkhoffWitt

private noncomputable def actRec {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] (b : Module.Basis ι k L) :
    ℕ → ι → Multiset ι → (Multiset ι →₀ k)
  | 0, i, _ => Finsupp.single {i} 1
  | m + 1, i, M =>
    if hM : M = 0 then Finsupp.single {i} 1
    else
      let j := M.toFinset.min' (Multiset.toFinset_nonempty.mpr hM)
      let M' := M.erase j
      if i ≤ j then Finsupp.single (i ::ₘ M) 1
      else
        let v := actRec b m i M'
        let rem := v - Finsupp.single (i ::ₘ M') 1
        Finsupp.single (i ::ₘ M) 1 +
          Finsupp.linearCombination k (actRec b m j) rem +
          Finsupp.linearCombination k (fun r => actRec b m r M') (b.repr ⁅b i, b j⁆)

private lemma min_mem_multiset {ι : Type*} [LinearOrder ι] {M : Multiset ι} (hM : M ≠ 0) :
    M.toFinset.min' (Multiset.toFinset_nonempty.mpr hM) ∈ M :=
  Multiset.mem_toFinset.mp (Finset.min'_mem M.toFinset (Multiset.toFinset_nonempty.mpr hM))

private lemma min_le_erase {ι : Type*} [LinearOrder ι] {M : Multiset ι} (hM : M ≠ 0) :
    let j := M.toFinset.min' (Multiset.toFinset_nonempty.mpr hM)
    ∀ x ∈ M.erase j, j ≤ x := by
  intro j x hx
  exact Finset.min'_le M.toFinset x (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase hx))

private lemma erase_min_card_le {ι : Type*} [LinearOrder ι] {M : Multiset ι} (hM : M ≠ 0)
    {m : ℕ} (hm : M.card ≤ m + 1) :
    (M.erase (M.toFinset.min' (Multiset.toFinset_nonempty.mpr hM))).card ≤ m := by
  rw [Multiset.card_erase_of_mem (min_mem_multiset hM), Nat.pred_eq_sub_one]
  have hpos : 0 < M.card := Multiset.card_pos.mpr hM
  omega

private lemma linearCombination_support_card_le {k ι α : Type*} [Field k] [DecidableEq ι]
    (f : α → (Multiset ι →₀ k)) (l : α →₀ k) {d : ℕ}
    (hf : ∀ a ∈ l.support, ∀ N ∈ (f a).support, N.card ≤ d) :
    ∀ N ∈ (Finsupp.linearCombination k f l).support, N.card ≤ d := by
  intro N hN
  rw [Finsupp.linearCombination_apply] at hN
  have hsum := Finsupp.support_sum (f := l) (g := fun a c => c • f a) hN
  rw [Finset.mem_biUnion] at hsum
  obtain ⟨a, ha, haN⟩ := hsum
  exact hf a ha N (Finsupp.support_smul haN)

section CommonVars

variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [LinearOrder ι]
  (b : Module.Basis ι k L)

private lemma actRec_card_bounds  :
    ∀ (m : ℕ) (i : ι) (M : Multiset ι), M.card ≤ m →
      (∀ N ∈ (actRec b m i M).support, N.card ≤ M.card + 1) ∧
      (∀ N ∈ (actRec b m i M - Finsupp.single (i ::ₘ M) 1).support, N.card ≤ M.card) := by
  intro m
  induction m with
  | zero =>
    intro i M hm
    have hM : M = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
    subst hM
    have hzero : actRec b 0 i 0 = Finsupp.single (i ::ₘ 0) 1 := by
      simp [actRec, Multiset.cons_zero]
    rw [hzero, sub_self]
    refine ⟨?_, by simp⟩
    intro N hN
    have hN' := Finsupp.support_single_subset hN
    rw [Finset.mem_singleton] at hN'
    subst hN'
    simp
  | succ m ih =>
    intro i M hm
    by_cases hM : M = 0
    · subst hM
      have hzero : actRec b (m + 1) i 0 = Finsupp.single (i ::ₘ 0) 1 := by
        simp [actRec, Multiset.cons_zero]
      rw [hzero, sub_self]
      refine ⟨?_, by simp⟩
      intro N hN
      have hN' := Finsupp.support_single_subset hN
      rw [Finset.mem_singleton] at hN'
      subst hN'
      simp
    · set j := M.toFinset.min' (Multiset.toFinset_nonempty.mpr hM)
      set M' := M.erase j
      have hM'card : M'.card ≤ m := erase_min_card_le hM hm
      have hM'succ : M'.card + 1 = M.card := by
        rw [Multiset.card_erase_of_mem (min_mem_multiset hM), Nat.pred_eq_sub_one]
        have hpos : 0 < M.card := Multiset.card_pos.mpr hM
        omega
      by_cases hij : i ≤ j
      · have hact : actRec b (m + 1) i M = Finsupp.single (i ::ₘ M) 1 := by
          simp [actRec, hM, j, hij]
        rw [hact, sub_self]
        refine ⟨?_, by simp⟩
        intro N hN
        have hN' := Finsupp.support_single_subset hN
        rw [Finset.mem_singleton] at hN'
        subst hN'
        simp
      · have hact : actRec b (m + 1) i M =
            Finsupp.single (i ::ₘ M) 1 +
              Finsupp.linearCombination k (actRec b m j)
                (actRec b m i M' - Finsupp.single (i ::ₘ M') 1) +
              Finsupp.linearCombination k (fun r => actRec b m r M') (b.repr ⁅b i, b j⁆) := by
          simp [actRec, hM, j, M', hij]
        set rem := actRec b m i M' - Finsupp.single (i ::ₘ M') 1
        have hrem_card : ∀ N ∈ rem.support, N.card ≤ M'.card := (ih i M' hM'card).2
        have hterm1 : ∀ N ∈ (Finsupp.linearCombination k (actRec b m j) rem).support,
            N.card ≤ M.card := by
          apply linearCombination_support_card_le
          intro N₁ hN₁ N₂ hN₂
          have h1 : N₁.card ≤ m := (hrem_card N₁ hN₁).trans hM'card
          have h2 := (ih j N₁ h1).1 N₂ hN₂
          have h3 := hrem_card N₁ hN₁
          omega
        have hterm2 : ∀ N ∈ (Finsupp.linearCombination k (fun r => actRec b m r M')
            (b.repr ⁅b i, b j⁆)).support, N.card ≤ M.card := by
          apply linearCombination_support_card_le
          intro r _ N hN
          have h2 := (ih r M' hM'card).1 N hN
          omega
        have hsub : actRec b (m + 1) i M - Finsupp.single (i ::ₘ M) 1 =
            Finsupp.linearCombination k (actRec b m j) rem +
              Finsupp.linearCombination k (fun r => actRec b m r M') (b.repr ⁅b i, b j⁆) := by
          rw [hact]
          abel
        refine ⟨?_, ?_⟩
        · rw [hact]
          intro N hN
          rcases Finset.mem_union.mp (Finsupp.support_add hN) with hN1 | hN2
          · rcases Finset.mem_union.mp (Finsupp.support_add hN1) with hNs | hNt1
            · have hN' := Finsupp.support_single_subset hNs
              rw [Finset.mem_singleton] at hN'
              subst hN'
              simp
            · exact (hterm1 N hNt1).trans (Nat.le_succ _)
          · exact (hterm2 N hN2).trans (Nat.le_succ _)
        · rw [hsub]
          intro N hN
          rcases Finset.mem_union.mp (Finsupp.support_add hN) with hN1 | hN2
          · exact hterm1 N hN1
          · exact hterm2 N hN2

private lemma actRec_succ_eq  :
    ∀ (m : ℕ) (i : ι) (M : Multiset ι), M.card ≤ m →
      actRec b (m + 1) i M = actRec b m i M := by
  intro m
  induction m with
  | zero =>
    intro i M hm
    have hM : M = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
    subst hM
    simp [actRec]
  | succ m ih =>
    intro i M hm
    by_cases hM : M = 0
    · subst hM
      simp [actRec]
    · set j := M.toFinset.min' (Multiset.toFinset_nonempty.mpr hM)
      set M' := M.erase j
      have hM'card : M'.card ≤ m := erase_min_card_le hM hm
      by_cases hij : i ≤ j
      · simp [actRec, hM, j, hij]
      · have hv : actRec b (m + 1) i M' = actRec b m i M' := ih i M' hM'card
        have hrem_card : ∀ N ∈ (actRec b m i M' - Finsupp.single (i ::ₘ M') 1).support,
            N.card ≤ m := fun N hN => ((actRec_card_bounds b m i M' hM'card).2 N hN).trans hM'card
        have hlin1 : Finsupp.linearCombination k (actRec b (m + 1) j)
              (actRec b (m + 1) i M' - Finsupp.single (i ::ₘ M') 1) =
            Finsupp.linearCombination k (actRec b m j)
              (actRec b m i M' - Finsupp.single (i ::ₘ M') 1) := by
          rw [hv]
          simp only [Finsupp.linearCombination_apply, Finsupp.sum]
          refine Finset.sum_congr rfl ?_
          intro N hN
          rw [ih j N (hrem_card N hN)]
        have hlin2 : Finsupp.linearCombination k (fun r => actRec b (m + 1) r M')
              (b.repr ⁅b i, b j⁆) =
            Finsupp.linearCombination k (fun r => actRec b m r M') (b.repr ⁅b i, b j⁆) := by
          simp only [Finsupp.linearCombination_apply, Finsupp.sum]
          refine Finset.sum_congr rfl ?_
          intro r _
          rw [ih r M' hM'card]
        simp only [actRec, dif_neg hM]
        change (if i ≤ j then Finsupp.single (i ::ₘ M) 1 else
            Finsupp.single (i ::ₘ M) 1 +
              Finsupp.linearCombination k (actRec b (m + 1) j)
                (actRec b (m + 1) i M' - Finsupp.single (i ::ₘ M') 1) +
              Finsupp.linearCombination k (fun r => actRec b (m + 1) r M') (b.repr ⁅b i, b j⁆)) =
          (if i ≤ j then Finsupp.single (i ::ₘ M) 1 else
            Finsupp.single (i ::ₘ M) 1 +
              Finsupp.linearCombination k (actRec b m j)
                (actRec b m i M' - Finsupp.single (i ::ₘ M') 1) +
              Finsupp.linearCombination k (fun r => actRec b m r M') (b.repr ⁅b i, b j⁆))
        rw [if_neg hij, if_neg hij, hlin1, hlin2]

private lemma actRec_eq_of_le  {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (i : ι)
    (M : Multiset ι) (hcard : M.card ≤ m₁) :
    actRec b m₂ i M = actRec b m₁ i M := by
  induction hle with
  | refl => rfl
  | @step n hn ih =>
    rw [actRec_succ_eq b n i M (hcard.trans hn), ih]

private noncomputable def act  (i : ι) (M : Multiset ι) : Multiset ι →₀ k :=
  actRec b M.card i M

private lemma actRec_eq_act  {m : ℕ} (i : ι) (M : Multiset ι)
    (hcard : M.card ≤ m) :
    actRec b m i M = act b i M :=
  actRec_eq_of_le b hcard i M le_rfl

private noncomputable def bwRep  :
    L →ₗ[k] Module.End k (Multiset ι →₀ k) :=
  b.constr k fun i => Finsupp.linearCombination k (act b i)

private lemma bwRep_basis_single  (i : ι) (M : Multiset ι) :
    bwRep b (b i) (Finsupp.single M 1) = act b i M := by
  simp [bwRep, Module.Basis.constr_basis, Finsupp.linearCombination_single]

private lemma bwRep_single_eq_linearCombination  (x : L) (M : Multiset ι) :
    bwRep b x (Finsupp.single M 1) =
      Finsupp.linearCombination k (fun r => act b r M) (b.repr x) := by
  have h : (LinearMap.applyₗ (Finsupp.single M 1)).comp (bwRep b) =
      (Finsupp.linearCombination k (fun r => act b r M)).comp b.repr.toLinearMap := by
    apply b.ext
    intro i
    simp [bwRep_basis_single]
  exact LinearMap.congr_fun h x

private lemma act_zero  (i : ι) :
    act b i 0 = Finsupp.single {i} 1 := by
  simp [act, actRec]

private lemma act_card_bounds  (i : ι) (M : Multiset ι) :
    (∀ N ∈ (act b i M).support, N.card ≤ M.card + 1) ∧
    (∀ N ∈ (act b i M - Finsupp.single (i ::ₘ M) 1).support, N.card ≤ M.card) :=
  actRec_card_bounds b M.card i M le_rfl

private lemma act_of_le_all  (i : ι) (M : Multiset ι)
    (hle : ∀ x ∈ M, i ≤ x) :
    act b i M = Finsupp.single (i ::ₘ M) 1 := by
  by_cases hM : M = 0
  · subst hM
    exact act_zero b i
  · have hcard : ∃ m, M.card = m + 1 := Nat.exists_eq_succ_of_ne_zero (mt Multiset.card_eq_zero.mp hM)
    obtain ⟨m, hm⟩ := hcard
    have hact : act b i M = actRec b (m + 1) i M := by simp [act, hm]
    have hij : i ≤ M.toFinset.min' (Multiset.toFinset_nonempty.mpr hM) := by
      apply Finset.le_min'
      intro y hy
      exact hle y (Multiset.mem_toFinset.mp hy)
    rw [hact]
    simp [actRec, hM, hij]

private lemma min'_cons_of_le {ι : Type*} [LinearOrder ι] (j : ι) (M' : Multiset ι)
    (hj : ∀ x ∈ M', j ≤ x) :
    (j ::ₘ M').toFinset.min' (Multiset.toFinset_nonempty.mpr Multiset.cons_ne_zero) = j := by
  apply le_antisymm
  · exact Finset.min'_le _ j (Multiset.mem_toFinset.mpr (Multiset.mem_cons_self j M'))
  · refine Finset.le_min' _ _ _ fun y hy => ?_
    rw [Multiset.mem_toFinset, Multiset.mem_cons] at hy
    rcases hy with rfl | hy'
    · exact le_rfl
    · exact hj y hy'

private lemma act_cons_of_lt  {j i : ι} {M' : Multiset ι}
    (hj : ∀ x ∈ M', j ≤ x) (hji : j < i) :
    act b i (j ::ₘ M') =
      Finsupp.single (i ::ₘ j ::ₘ M') 1 +
        bwRep b (b j) (act b i M' - Finsupp.single (i ::ₘ M') 1) +
        bwRep b ⁅b i, b j⁆ (Finsupp.single M' 1) := by
  have hne : j ::ₘ M' ≠ 0 := Multiset.cons_ne_zero
  have hmin : (j ::ₘ M').toFinset.min' (Multiset.toFinset_nonempty.mpr hne) = j :=
    min'_cons_of_le j M' hj
  have herase : (j ::ₘ M').erase j = M' := Multiset.erase_cons_head j M'
  have hcard : (j ::ₘ M').card = M'.card + 1 := Multiset.card_cons j M'
  have hact_def : act b i (j ::ₘ M') = actRec b (M'.card + 1) i (j ::ₘ M') := by
    simp [act, hcard]
  rw [hact_def]
  simp only [actRec, dif_neg hne, hmin, herase, if_neg (not_le_of_gt hji)]
  have hrem_card : ∀ N ∈ (actRec b M'.card i M' - Finsupp.single (i ::ₘ M') 1).support,
      N.card ≤ M'.card := (act_card_bounds b i M').2
  have h1 : Finsupp.linearCombination k (actRec b M'.card j)
        (actRec b M'.card i M' - Finsupp.single (i ::ₘ M') 1) =
      bwRep b (b j) (act b i M' - Finsupp.single (i ::ₘ M') 1) := by
    change Finsupp.linearCombination k (actRec b M'.card j)
        (act b i M' - Finsupp.single (i ::ₘ M') 1) =
      bwRep b (b j) (act b i M' - Finsupp.single (i ::ₘ M') 1)
    rw [bwRep, Module.Basis.constr_basis]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl ?_
    intro N hN
    rw [actRec_eq_act b j N (hrem_card N hN)]
  have h2 : Finsupp.linearCombination k (fun r => actRec b M'.card r M') (b.repr ⁅b i, b j⁆) =
      bwRep b ⁅b i, b j⁆ (Finsupp.single M' 1) := by
    rw [bwRep_single_eq_linearCombination]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [actRec_eq_act b r M' le_rfl]
  rw [h1, h2]

private lemma bwRep_min_comm_basis  (i j : ι) (M' : Multiset ι)
    (hj : ∀ x ∈ M', j ≤ x) :
    bwRep b (b i) (bwRep b (b j) (Finsupp.single M' 1)) -
      bwRep b (b j) (bwRep b (b i) (Finsupp.single M' 1)) =
      bwRep b ⁅b i, b j⁆ (Finsupp.single M' 1) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hM' : act b i M' = Finsupp.single (i ::ₘ M') 1 := by
      apply act_of_le_all
      intro x hx
      exact hij.le.trans (hj x hx)
    have hj_M' : ∀ x ∈ M', i ≤ x := fun x hx => hij.le.trans (hj x hx)
    have hi_comm := act_cons_of_lt b hj_M' hij
    have hact_j : act b j (i ::ₘ M') =
        Finsupp.single (j ::ₘ i ::ₘ M') 1 +
          bwRep b (b i) (act b j M' - Finsupp.single (j ::ₘ M') 1) +
          bwRep b ⁅b j, b i⁆ (Finsupp.single M' 1) := hi_comm
    have hact_i : act b i M' = Finsupp.single (i ::ₘ M') 1 := hM'
    have hrem : act b j M' = Finsupp.single (j ::ₘ M') 1 + (act b j M' - Finsupp.single (j ::ₘ M') 1) := by
      abel
    have hbj : bwRep b (b i) (bwRep b (b j) (Finsupp.single M' 1)) =
        bwRep b (b i) (Finsupp.single (j ::ₘ M') 1) +
          bwRep b (b i) (act b j M' - Finsupp.single (j ::ₘ M') 1) := by
      rw [bwRep_basis_single]
      nth_rw 1 [hrem]
      rw [map_add]
    have hj_all : ∀ x ∈ j ::ₘ M', i ≤ x := fun x hx => by
      rw [Multiset.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hij.le
      · exact hij.le.trans (hj x hx')
    have hbi_jM' : bwRep b (b i) (Finsupp.single (j ::ₘ M') 1) =
        Finsupp.single (i ::ₘ j ::ₘ M') 1 := by
      rw [bwRep_basis_single, act_of_le_all b i (j ::ₘ M') hj_all]
    have hbj_iM' : bwRep b (b j) (bwRep b (b i) (Finsupp.single M' 1)) =
        Finsupp.single (j ::ₘ i ::ₘ M') 1 +
          bwRep b (b i) (act b j M' - Finsupp.single (j ::ₘ M') 1) +
          bwRep b ⁅b j, b i⁆ (Finsupp.single M' 1) := by
      rw [bwRep_basis_single, hact_i, bwRep_basis_single, hact_j]
    have hswap : i ::ₘ j ::ₘ M' = j ::ₘ i ::ₘ M' := Multiset.cons_swap i j M'
    rw [hbj, hbi_jM', hbj_iM', hswap, ← lie_skew (b i) (b j), map_neg, LinearMap.neg_apply]
    abel
  · simp
  · have hbj : bwRep b (b j) (Finsupp.single M' 1) = Finsupp.single (j ::ₘ M') 1 := by
      rw [bwRep_basis_single, act_of_le_all b j M' hj]
    have hj_all : ∀ x ∈ i ::ₘ M', j ≤ x := fun x hx => by
      rw [Multiset.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hji.le
      · exact hj x hx'
    have hrem : act b i M' = Finsupp.single (i ::ₘ M') 1 + (act b i M' - Finsupp.single (i ::ₘ M') 1) := by
      abel
    have h1 : bwRep b (b i) (bwRep b (b j) (Finsupp.single M' 1)) =
        Finsupp.single (i ::ₘ j ::ₘ M') 1 +
          bwRep b (b j) (act b i M' - Finsupp.single (i ::ₘ M') 1) +
          bwRep b ⁅b i, b j⁆ (Finsupp.single M' 1) := by
      rw [hbj, bwRep_basis_single, act_cons_of_lt b hj hji]
    have h2 : bwRep b (b j) (bwRep b (b i) (Finsupp.single M' 1)) =
        Finsupp.single (j ::ₘ i ::ₘ M') 1 +
          bwRep b (b j) (act b i M' - Finsupp.single (i ::ₘ M') 1) := by
      rw [bwRep_basis_single]
      nth_rw 1 [hrem]
      rw [map_add, bwRep_basis_single, act_of_le_all b j (i ::ₘ M') hj_all]
    have hswap : i ::ₘ j ::ₘ M' = j ::ₘ i ::ₘ M' := Multiset.cons_swap i j M'
    rw [h1, h2, hswap]
    abel

private lemma bwRep_comm_extend_left  (y : L) (v : Multiset ι →₀ k)
    (h : ∀ r : ι, bwRep b (b r) (bwRep b y v) - bwRep b y (bwRep b (b r) v) =
      bwRep b ⁅b r, y⁆ v)
    (x : L) :
    bwRep b x (bwRep b y v) - bwRep b y (bwRep b x v) = bwRep b ⁅x, y⁆ v := by
  let f1 : L →ₗ[k] (Multiset ι →₀ k) :=
    { toFun := fun z => bwRep b z (bwRep b y v) - bwRep b y (bwRep b z v)
      map_add' := fun z₁ z₂ => by
        simp only [map_add, LinearMap.add_apply]
        abel
      map_smul' := fun c z => by
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_sub] }
  let f2 : L →ₗ[k] (Multiset ι →₀ k) :=
    { toFun := fun z => bwRep b ⁅z, y⁆ v
      map_add' := fun z₁ z₂ => by
        simp only [add_lie, map_add, LinearMap.add_apply]
      map_smul' := fun c z => by
        simp only [smul_lie, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have heq : f1 = f2 := b.ext h
  exact LinearMap.congr_fun heq x

private lemma bwRep_comm_extend_right  (x : L) (v : Multiset ι →₀ k)
    (h : ∀ r : ι, bwRep b x (bwRep b (b r) v) - bwRep b (b r) (bwRep b x v) =
      bwRep b ⁅x, b r⁆ v)
    (y : L) :
    bwRep b x (bwRep b y v) - bwRep b y (bwRep b x v) = bwRep b ⁅x, y⁆ v := by
  let f1 : L →ₗ[k] (Multiset ι →₀ k) :=
    { toFun := fun z => bwRep b x (bwRep b z v) - bwRep b z (bwRep b x v)
      map_add' := fun z₁ z₂ => by
        simp only [map_add, LinearMap.add_apply]
        abel
      map_smul' := fun c z => by
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_sub] }
  let f2 : L →ₗ[k] (Multiset ι →₀ k) :=
    { toFun := fun z => bwRep b ⁅x, z⁆ v
      map_add' := fun z₁ z₂ => by
        simp only [lie_add, map_add, LinearMap.add_apply]
      map_smul' := fun c z => by
        simp only [lie_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have heq : f1 = f2 := b.ext h
  exact LinearMap.congr_fun heq y

private lemma bwRep_comm_extend_vec  (x y : L) (v : Multiset ι →₀ k)
    (h : ∀ M ∈ v.support,
      bwRep b x (bwRep b y (Finsupp.single M 1)) -
        bwRep b y (bwRep b x (Finsupp.single M 1)) =
      bwRep b ⁅x, y⁆ (Finsupp.single M 1)) :
    bwRep b x (bwRep b y v) - bwRep b y (bwRep b x v) = bwRep b ⁅x, y⁆ v := by
  have hv2 : v = Finsupp.linearCombination k (fun M => Finsupp.single M 1) v := by
    simp only [Finsupp.linearCombination_apply]
    conv_lhs => rw [← Finsupp.sum_single v]
    refine Finset.sum_congr rfl ?_
    intro M _
    simp [Finsupp.smul_single]
  rw [hv2, Finsupp.linearCombination_apply]
  simp only [map_finsuppSum, map_smul]
  rw [← Finsupp.sum_sub]
  refine Finset.sum_congr rfl ?_
  intro M hM
  dsimp only
  rw [← smul_sub, h M hM]

private lemma bwRep_min_comm_right  (x : L) (j : ι) (M' : Multiset ι)
    (hj : ∀ y ∈ M', j ≤ y) :
    bwRep b x (bwRep b (b j) (Finsupp.single M' 1)) -
      bwRep b (b j) (bwRep b x (Finsupp.single M' 1)) =
      bwRep b ⁅x, b j⁆ (Finsupp.single M' 1) :=
  bwRep_comm_extend_left b (b j) (Finsupp.single M' 1)
    (fun r => bwRep_min_comm_basis b r j M' hj) x

private lemma bwRep_basis_comm_le  :
    ∀ (m : ℕ) (i k_idx : ι) (M : Multiset ι), M.card ≤ m →
      bwRep b (b i) (bwRep b (b k_idx) (Finsupp.single M 1)) -
        bwRep b (b k_idx) (bwRep b (b i) (Finsupp.single M 1)) =
        bwRep b ⁅b i, b k_idx⁆ (Finsupp.single M 1) := by
  intro m
  induction m with
  | zero =>
    intro i k_idx M hm
    have hM : M = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
    subst hM
    exact bwRep_min_comm_basis b i k_idx 0 (by simp)
  | succ m ih =>
    have ih_xy : ∀ (x y : L) (M : Multiset ι), M.card ≤ m →
        bwRep b x (bwRep b y (Finsupp.single M 1)) -
          bwRep b y (bwRep b x (Finsupp.single M 1)) =
          bwRep b ⁅x, y⁆ (Finsupp.single M 1) := fun x y M hm =>
      bwRep_comm_extend_left b y (Finsupp.single M 1)
        (fun i => bwRep_comm_extend_right b (b i) (Finsupp.single M 1)
          (fun r => ih i r M hm) y) x
    have ih_vec : ∀ (x y : L) (v : Multiset ι →₀ k),
        (∀ N ∈ v.support, N.card ≤ m) →
        bwRep b x (bwRep b y v) - bwRep b y (bwRep b x v) = bwRep b ⁅x, y⁆ v :=
      fun x y v hv => bwRep_comm_extend_vec b x y v (fun N hN => ih_xy x y N (hv N hN))
    have h_lt : ∀ (i k_idx : ι) (M : Multiset ι), M.card ≤ m + 1 → k_idx < i →
        bwRep b (b i) (bwRep b (b k_idx) (Finsupp.single M 1)) -
          bwRep b (b k_idx) (bwRep b (b i) (Finsupp.single M 1)) =
          bwRep b ⁅b i, b k_idx⁆ (Finsupp.single M 1) := by
      intro i k_idx M hm hki
      by_cases hm0 : M.card ≤ m
      · exact ih i k_idx M hm0
      · have hne : M ≠ 0 := by
          intro h0
          subst h0
          simp at hm0
        set j := M.toFinset.min' (Multiset.toFinset_nonempty.mpr hne)
        set M' := M.erase j
        have hM_eq : M = j ::ₘ M' := (Multiset.cons_erase (min_mem_multiset hne)).symm
        have hM'card : M'.card ≤ m := erase_min_card_le hne hm
        have hj : ∀ x ∈ M', j ≤ x := min_le_erase hne
        by_cases hkj : k_idx ≤ j
        · have hMall : ∀ x ∈ M, k_idx ≤ x := by
            intro x hx
            rw [hM_eq, Multiset.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact hkj
            · exact hkj.trans (hj x hx')
          exact bwRep_min_comm_basis b i k_idx M hMall
        · have hjk : j < k_idx := lt_of_not_ge hkj
          have hji : j < i := hjk.trans hki
          have hM_single : Finsupp.single M 1 = bwRep b (b j) (Finsupp.single M' 1) := by
            rw [bwRep_basis_single, act_of_le_all b j M' hj, ← hM_eq]
          have h_step_comm : ∀ (u : ι), j < u →
              bwRep b (b u) (bwRep b (b j) (bwRep b (b (if u = i then k_idx else i)) (Finsupp.single M' 1))) =
                bwRep b (b j) (bwRep b (b u) (bwRep b (b (if u = i then k_idx else i)) (Finsupp.single M' 1))) +
                bwRep b ⁅b u, b j⁆ (bwRep b (b (if u = i then k_idx else i)) (Finsupp.single M' 1)) := by
            intro u _
            set w : ι := if u = i then k_idx else i
            have hrem_split : bwRep b (b w) (Finsupp.single M' 1) =
                Finsupp.single (w ::ₘ M') 1 + (act b w M' - Finsupp.single (w ::ₘ M') 1) := by
              rw [bwRep_basis_single]
              abel
            have h_rem_card : ∀ N ∈ (act b w M' - Finsupp.single (w ::ₘ M') 1).support,
                N.card ≤ m := fun N hN => ((act_card_bounds b w M').2 N hN).trans hM'card
            have h_j_wM' : ∀ x ∈ w ::ₘ M', j ≤ x := by
              intro x hx
              rw [Multiset.mem_cons] at hx
              rcases hx with rfl | hx'
              · by_cases hui : u = i
                · subst hui; simp [w, hjk.le]
                · simp [w, hui, hji.le]
              · exact hj x hx'
            have h1 := bwRep_min_comm_basis b u j (w ::ₘ M') h_j_wM'
            have h2 := ih_vec (b u) (b j) (act b w M' - Finsupp.single (w ::ₘ M') 1) h_rem_card
            rw [hrem_split, map_add, map_add, map_add, map_add, map_add]
            rw [eq_add_of_sub_eq h1, eq_add_of_sub_eq h2]
            abel
          have hstep_ik :
              bwRep b (b i) (bwRep b (b j) (bwRep b (b k_idx) (Finsupp.single M' 1))) =
                bwRep b (b j) (bwRep b (b i) (bwRep b (b k_idx) (Finsupp.single M' 1))) +
                bwRep b ⁅b i, b j⁆ (bwRep b (b k_idx) (Finsupp.single M' 1)) := by
            have h := h_step_comm i hji
            simpa [hki.ne'] using h
          have hstep_ki :
              bwRep b (b k_idx) (bwRep b (b j) (bwRep b (b i) (Finsupp.single M' 1))) =
                bwRep b (b j) (bwRep b (b k_idx) (bwRep b (b i) (Finsupp.single M' 1))) +
                bwRep b ⁅b k_idx, b j⁆ (bwRep b (b i) (Finsupp.single M' 1)) := by
            have h := h_step_comm k_idx hjk
            simpa [hki.ne] using h
          have hkj_comm := bwRep_min_comm_basis b k_idx j M' hj
          have hij_comm := bwRep_min_comm_basis b i j M' hj
          have h_ik_M' : bwRep b (b i) (bwRep b (b k_idx) (Finsupp.single M' 1)) -
              bwRep b (b k_idx) (bwRep b (b i) (Finsupp.single M' 1)) =
              bwRep b ⁅b i, b k_idx⁆ (Finsupp.single M' 1) := ih i k_idx M' hM'card
          have h_ij_k : bwRep b ⁅b i, b j⁆ (bwRep b (b k_idx) (Finsupp.single M' 1)) -
              bwRep b (b k_idx) (bwRep b ⁅b i, b j⁆ (Finsupp.single M' 1)) =
              bwRep b ⁅⁅b i, b j⁆, b k_idx⁆ (Finsupp.single M' 1) :=
            ih_xy ⁅b i, b j⁆ (b k_idx) M' hM'card
          have h_i_kj : bwRep b (b i) (bwRep b ⁅b k_idx, b j⁆ (Finsupp.single M' 1)) -
              bwRep b ⁅b k_idx, b j⁆ (bwRep b (b i) (Finsupp.single M' 1)) =
              bwRep b ⁅b i, ⁅b k_idx, b j⁆⁆ (Finsupp.single M' 1) :=
            ih_xy (b i) ⁅b k_idx, b j⁆ M' hM'card
          have h_j_ik := bwRep_min_comm_right b ⁅b i, b k_idx⁆ j M' hj
          have hjac : ⁅⁅b i, b j⁆, b k_idx⁆ + ⁅b i, ⁅b k_idx, b j⁆⁆ + ⁅b j, ⁅b i, b k_idx⁆⁆ = 0 := by
            have hl := lie_jacobi (b i) (b j) (b k_idx)
            rw [← lie_skew ⁅b i, b j⁆ (b k_idx), ← lie_skew (b k_idx) (b j), lie_neg,
              ← lie_skew (b i) (b k_idx), lie_neg]
            calc -⁅b k_idx, ⁅b i, b j⁆⁆ + -⁅b i, ⁅b j, b k_idx⁆⁆ + -⁅b j, ⁅b k_idx, b i⁆⁆
                = -(⁅b i, ⁅b j, b k_idx⁆⁆ + ⁅b j, ⁅b k_idx, b i⁆⁆ + ⁅b k_idx, ⁅b i, b j⁆⁆) := by abel
              _ = -0 := by rw [hl]
              _ = 0 := neg_zero
          have hjac_rep :
              bwRep b ⁅⁅b i, b j⁆, b k_idx⁆ (Finsupp.single M' 1) +
                bwRep b ⁅b i, ⁅b k_idx, b j⁆⁆ (Finsupp.single M' 1) +
                bwRep b ⁅b j, ⁅b i, b k_idx⁆⁆ (Finsupp.single M' 1) = 0 := by
            rw [← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add, ← map_add, hjac, map_zero,
              LinearMap.zero_apply]
          rw [hM_single]
          have h_bk : bwRep b (b k_idx) (bwRep b (b j) (Finsupp.single M' 1)) =
              bwRep b (b j) (bwRep b (b k_idx) (Finsupp.single M' 1)) +
              bwRep b ⁅b k_idx, b j⁆ (Finsupp.single M' 1) :=
            (eq_add_of_sub_eq hkj_comm).trans (add_comm _ _)
          have h_bi : bwRep b (b i) (bwRep b (b j) (Finsupp.single M' 1)) =
              bwRep b (b j) (bwRep b (b i) (Finsupp.single M' 1)) +
              bwRep b ⁅b i, b j⁆ (Finsupp.single M' 1) :=
            (eq_add_of_sub_eq hij_comm).trans (add_comm _ _)
          rw [h_bk, h_bi, map_add, map_add, hstep_ik, hstep_ki]
          have h_j_diff :
              bwRep b (b j) (bwRep b (b i) (bwRep b (b k_idx) (Finsupp.single M' 1))) -
                bwRep b (b j) (bwRep b (b k_idx) (bwRep b (b i) (Finsupp.single M' 1))) =
                bwRep b (b j) (bwRep b ⁅b i, b k_idx⁆ (Finsupp.single M' 1)) := by
            rw [← map_sub, h_ik_M']
          have h_j_ik_eq :
              bwRep b (b j) (bwRep b ⁅b i, b k_idx⁆ (Finsupp.single M' 1)) =
                bwRep b ⁅b i, b k_idx⁆ (bwRep b (b j) (Finsupp.single M' 1)) +
                bwRep b ⁅b j, ⁅b i, b k_idx⁆⁆ (Finsupp.single M' 1) := by
            have h1 : bwRep b ⁅b i, b k_idx⁆ (bwRep b (b j) (Finsupp.single M' 1)) -
                bwRep b (b j) (bwRep b ⁅b i, b k_idx⁆ (Finsupp.single M' 1)) =
                -bwRep b ⁅b j, ⁅b i, b k_idx⁆⁆ (Finsupp.single M' 1) := by
              rw [h_j_ik, ← lie_skew (b j) ⁅b i, b k_idx⁆, map_neg, LinearMap.neg_apply, neg_neg]
            have h2 := congrArg Neg.neg h1
            simp only [neg_sub, neg_neg] at h2
            exact (eq_add_of_sub_eq h2).trans (add_comm _ _)
          have h_j_i_k :
              bwRep b (b j) (bwRep b (b i) (bwRep b (b k_idx) (Finsupp.single M' 1))) =
                bwRep b (b j) (bwRep b (b k_idx) (bwRep b (b i) (Finsupp.single M' 1))) +
                bwRep b (b j) (bwRep b ⁅b i, b k_idx⁆ (Finsupp.single M' 1)) := by
            rw [← map_add, eq_add_of_sub_eq h_ik_M', add_comm]
          rw [h_j_i_k, h_j_ik_eq]
          have h_ij_k' := eq_add_of_sub_eq h_ij_k
          have h_i_kj' := eq_add_of_sub_eq h_i_kj
          rw [h_ij_k', h_i_kj']
          have h_goal :
              (bwRep b (b j) (bwRep b (b k_idx) (bwRep b (b i) (Finsupp.single M' 1))) +
                (bwRep b ⁅b i, b k_idx⁆ (bwRep b (b j) (Finsupp.single M' 1)) +
                  bwRep b ⁅b j, ⁅b i, b k_idx⁆⁆ (Finsupp.single M' 1)) +
                (bwRep b ⁅⁅b i, b j⁆, b k_idx⁆ (Finsupp.single M' 1) +
                  bwRep b (b k_idx) (bwRep b ⁅b i, b j⁆ (Finsupp.single M' 1))) +
                (bwRep b ⁅b i, ⁅b k_idx, b j⁆⁆ (Finsupp.single M' 1) +
                  bwRep b ⁅b k_idx, b j⁆ (bwRep b (b i) (Finsupp.single M' 1)))) -
              (bwRep b (b j) (bwRep b (b k_idx) (bwRep b (b i) (Finsupp.single M' 1))) +
                bwRep b ⁅b k_idx, b j⁆ (bwRep b (b i) (Finsupp.single M' 1)) +
                bwRep b (b k_idx) (bwRep b ⁅b i, b j⁆ (Finsupp.single M' 1))) =
              bwRep b ⁅b i, b k_idx⁆ (bwRep b (b j) (Finsupp.single M' 1)) := by
            calc _ = bwRep b ⁅b i, b k_idx⁆ (bwRep b (b j) (Finsupp.single M' 1)) +
                    (bwRep b ⁅⁅b i, b j⁆, b k_idx⁆ (Finsupp.single M' 1) +
                      bwRep b ⁅b i, ⁅b k_idx, b j⁆⁆ (Finsupp.single M' 1) +
                      bwRep b ⁅b j, ⁅b i, b k_idx⁆⁆ (Finsupp.single M' 1)) := by abel
              _ = _ := by rw [hjac_rep, add_zero]
          exact h_goal
    intro i k_idx M hm
    rcases lt_trichotomy k_idx i with hki | rfl | hik
    · exact h_lt i k_idx M hm hki
    · simp
    · have h := h_lt k_idx i M hm hik
      rw [← lie_skew (b i) (b k_idx), map_neg, LinearMap.neg_apply, ← h, neg_sub]

private lemma bwRep_comm  (x y : L) (v : Multiset ι →₀ k) :
    bwRep b x (bwRep b y v) - bwRep b y (bwRep b x v) = bwRep b ⁅x, y⁆ v := by
  apply bwRep_comm_extend_vec b x y v
  intro M _
  apply bwRep_comm_extend_left b y (Finsupp.single M 1)
  intro i
  apply bwRep_comm_extend_right b (b i) (Finsupp.single M 1)
  intro r
  exact bwRep_basis_comm_le b M.card i r M le_rfl

end CommonVars

section UniversalProperty

private lemma ι_injective_of_basis {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (b : Module.Basis ι k L) :
    Function.Injective (UniversalEnvelopingAlgebra.ι k : L → UniversalEnvelopingAlgebra k L) := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let : LieRing (Module.End k (Multiset ι →₀ k)) := LieRing.ofAssociativeRing
  let ρ : L →ₗ⁅k⁆ Module.End k (Multiset ι →₀ k) :=
    { bwRep b with
      map_lie' := fun {x y} => LinearMap.ext fun v => by
        change bwRep b ⁅x, y⁆ v = (bwRep b x * bwRep b y - bwRep b y * bwRep b x) v
        rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
        exact (bwRep_comm b x y v).symm }
  let F : UniversalEnvelopingAlgebra k L →ₐ[k] Module.End k (Multiset ι →₀ k) :=
    UniversalEnvelopingAlgebra.lift k ρ
  intro x y hxy
  have hF : F (UniversalEnvelopingAlgebra.ι k x) = F (UniversalEnvelopingAlgebra.ι k y) :=
    congrArg F hxy
  rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply] at hF
  have hv : ρ x (Finsupp.single 0 1) = ρ y (Finsupp.single 0 1) :=
    LinearMap.congr_fun hF (Finsupp.single 0 1)
  have h_eval : ∀ (z : L) (i : ι), (ρ z (Finsupp.single 0 1)) ({i} : Multiset ι) = b.repr z i := by
    intro z i
    change (bwRep b z (Finsupp.single 0 1)) {i} = b.repr z i
    rw [bwRep_single_eq_linearCombination, Finsupp.linearCombination_apply, Finsupp.sum_apply]
    have hact0 : ∀ r : ι, act b r 0 = Finsupp.single ({r} : Multiset ι) 1 := act_zero b
    simp_rw [hact0, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finsupp.sum, Finset.sum_eq_single i]
    · simp
    · intro r _ hri
      have hne : ({r} : Multiset ι) ≠ {i} := by
        intro heq
        exact hri (Multiset.singleton_inj.mp heq)
      simp [hne]
    · intro hi
      simp [Finsupp.notMem_support_iff.mp hi]
  apply b.repr.injective
  ext i
  rw [← h_eval x i, ← h_eval y i, hv]

end UniversalProperty

end BirkhoffWitt

end OMA.P_mo_387041

open OMA.S_mo_387041 OMA.P_mo_387041

theorem OMA.solution : type_of% @OMA.S_mo_387041.main := by
  intro k _ _ L _ _
  exact ι_injective_of_basis (Module.Free.chooseBasis k L)
