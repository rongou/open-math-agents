import OMAReductions.R_arxiv_2507_01332_R1_H2_R1
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Reduction of `arxiv-2507.01332.R1.H2.R1.H3` by proving strict positivity in degrees 0, 1, 2

We prove unconditionally that for every loopless finite matroid `M` of rank `r ≥ 3` and every
inverse Kazhdan–Lusztig family `Q`, the inverse `Z`-polynomial `Y = inverseZ Q M` satisfies
`0 < Y.coeff 1`, and for `r ≥ 5` also `0 < Y.coeff 2`.

This completely discharges `rankNat M = 5` and all degrees `j ≤ 2` across every rank `r ≥ 5`
in `H3`, reducing the remaining internal-zero obligation to `H1` (`j = 3`, `6 ≤ rankNat M`)
and `H2` (`4 ≤ j`, `8 ≤ rankNat M`).

Three self-contained pillars are proved here:
1. **Rota's sign alternation theorem** via deletion–contraction of `(characteristic L).coeff 0`:
   `(characteristic L).coeff 0 = 0` if `L` has a loop, and
   `0 < (-1)^(rankNat L) * (characteristic L).coeff 0` if `L` is loopless.
2. **De Bruijn–Erdős inequality** for every rank-3 loopless matroid (`|atoms| ≤ |lines|`) via the
   positive-definite incidence Gram quadratic form `∑ (deg(a) - 1) c_a^2 + (∑ c_a)^2 = 0`, yielding
   `0 ≤ (Q N).coeff 1` for every rank-3 loopless matroid `N`.
3. **Palindromic degree extraction**: combining `inverseZ_palindromic` with `family_flat_formula`
   expresses `Y.coeff j = Y.coeff (r - j)` purely in terms of flats of rank in `[j, 2j)`,
   giving explicit strictly positive sums for `j = 1, 2`.
-/

namespace OMA.R_arxiv_2507_01332_R1_H2_R1_H3_R1

open Finset IncidenceAlgebra Polynomial
open OMA.S_arxiv_2507_01332 OMA.R_arxiv_2507_01332_R1 OMA.R_arxiv_2507_01332_R1_H2_R1
open scoped Classical BigOperators

/-- Degree-three nonvanishing for loopless matroids of rank at least six. -/
def H1 : Prop :=
  ∀ (n : ℕ) (Q : FiniteMatroid n → Polynomial ℤ), IsInverseKLFamily Q →
    ∀ M : FiniteMatroid n, M.Loopless → 6 ≤ rankNat M →
      (inverseZ Q M).coeff 3 ≠ 0

/-- Higher-degree nonvanishing (`4 ≤ j`, `2 * j ≤ rankNat M`) for loopless matroids. -/
def H2 : Prop :=
  ∀ (n : ℕ) (Q : FiniteMatroid n → Polynomial ℤ), IsInverseKLFamily Q →
    ∀ M : FiniteMatroid n, M.Loopless → 8 ≤ rankNat M →
    ∀ i j : ℕ, i < j → 4 ≤ j → 2 * j ≤ rankNat M →
      (inverseZ Q M).coeff i ≠ 0 → (inverseZ Q M).coeff j ≠ 0

section RotaSign

variable {n : ℕ}

private lemma eRk_ne_top (L : FiniteMatroid n) (S : Set (Fin n)) : L.eRk S ≠ ⊤ :=
  Matroid.eRk_ne_top_iff.mpr (L.isRkFinite_of_finite (Set.toFinite _))

private lemma eRank_ne_top (L : FiniteMatroid n) : L.eRank ≠ ⊤ := by
  rw [Matroid.eRank_def]
  exact eRk_ne_top L L.E

private lemma eRk_insert_of_mem_closure (L : FiniteMatroid n) {e : Fin n} {S : Set (Fin n)}
    (hS : S ⊆ L.E) (he : e ∈ L.closure S) : L.eRk (insert e S) = L.eRk S := by
  apply le_antisymm
  · calc L.eRk (insert e S) ≤ L.eRk (L.closure S) :=
          L.eRk_mono (Set.insert_subset he (L.subset_closure S hS))
      _ = L.eRk S := L.eRk_closure_eq S
  · exact L.eRk_mono (Set.subset_insert e S)

private lemma eRk_singleton_eq_zero_of_isLoop (L : FiniteMatroid n) {e : Fin n} (he : L.IsLoop e) :
    L.eRk {e} = 0 := by
  have hcl : e ∈ L.closure ∅ := he.mem_closure ∅
  have hle : L.eRk {e} ≤ L.eRk (L.closure ∅) := L.eRk_mono (Set.singleton_subset_iff.mpr hcl)
  rw [L.eRk_closure_eq, L.eRk_empty] at hle
  exact le_antisymm hle (OrderBot.bot_le _)

private lemma char_coeff_zero_eq (L : FiniteMatroid n) :
    (characteristic L).coeff 0 =
      ∑ A ∈ L.E.toFinite.toFinset.powerset,
        if L.eRk (A : Set (Fin n)) = L.eRank then (-1 : ℤ) ^ A.card else 0 := by
  unfold characteristic
  rw [finsetSum_coeff]
  have hfilt :
      (Finset.univ : Finset (Fin n)).powerset.filter (fun A : Finset (Fin n) => (A : Set (Fin n)) ⊆ L.E) =
        L.E.toFinite.toFinset.powerset := by
    ext A
    simp only [mem_filter, mem_powerset, subset_iff, Set.Finite.mem_toFinset, Set.subset_def, mem_coe]
    exact ⟨fun h => h.2, fun h => ⟨fun _ _ => mem_univ _, h⟩⟩
  rw [hfilt]
  refine sum_congr rfl fun A hA => ?_
  have hAE : (A : Set (Fin n)) ⊆ L.E := by
    intro x hx
    exact (Set.Finite.mem_toFinset _).mp (mem_powerset.mp hA hx)
  have hle : (L.eRk (A : Set (Fin n))).toNat ≤ rankNat L := by
    rw [rankNat, Matroid.eRank_def]
    exact ENat.toNat_le_toNat (L.eRk_mono hAE) (eRk_ne_top L L.E)
  have hiff : 0 = rankNat L - (L.eRk (A : Set (Fin n))).toNat ↔ L.eRk (A : Set (Fin n)) = L.eRank := by
    constructor
    · intro hz
      have heq : (L.eRk (A : Set (Fin n))).toNat = L.eRank.toNat := by
        change (L.eRk (A : Set (Fin n))).toNat = rankNat L
        omega
      rw [← ENat.natCast_toNat (eRk_ne_top L _), ← ENat.natCast_toNat (eRank_ne_top L), heq]
    · intro heq
      rw [rankNat, heq, Nat.sub_self]
  have hneg : ((-1 : Polynomial ℤ) ^ A.card) = C ((-1 : ℤ) ^ A.card) := by
    simp [map_pow]
  rw [hneg, coeff_C_mul, coeff_X_pow]
  by_cases h : L.eRk (A : Set (Fin n)) = L.eRank
  · rw [if_pos h, if_pos (hiff.mpr h), mul_one]
  · rw [if_neg h, if_neg (mt hiff.mp h), mul_zero]

private lemma sum_powerset_insert_split {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {S : Finset α} {e : α} (he : e ∈ S) (f : Finset α → β) :
    ∑ A ∈ S.powerset, f A =
      (∑ B ∈ (S.erase e).powerset, f B) + ∑ B ∈ (S.erase e).powerset, f (insert e B) := by
  have hS : S = insert e (S.erase e) := (insert_erase he).symm
  have hnot : e ∉ S.erase e := notMem_erase e S
  conv_lhs => rw [hS]
  rw [powerset_insert, sum_union]
  · congr 1
    rw [sum_image]
    intro B₁ hB₁ B₂ hB₂ hEq
    have hb1 : e ∉ B₁ := fun h => hnot (mem_powerset.mp hB₁ h)
    have hb2 : e ∉ B₂ := fun h => hnot (mem_powerset.mp hB₂ h)
    have := congrArg (fun T => T.erase e) hEq
    simpa [erase_insert hb1, erase_insert hb2] using this
  · rw [disjoint_left]
    intro A hA1 hA2
    rw [mem_image] at hA2
    rcases hA2 with ⟨B, _, rfl⟩
    exact hnot (mem_powerset.mp hA1 (mem_insert_self e B))

private lemma char_coeff_zero_of_not_loopless (L : FiniteMatroid n) (hL : ¬ L.Loopless) :
    (characteristic L).coeff 0 = 0 := by
  have hne : L.loops.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hL (Matroid.Loopless.mk hemp)
  obtain ⟨e, he⟩ := hne
  have heE : e ∈ L.E := L.loops_subset_ground he
  have heFin : e ∈ L.E.toFinite.toFinset := (Set.Finite.mem_toFinset _).mpr heE
  rw [char_coeff_zero_eq, sum_powerset_insert_split heFin]
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro B hB
  have heB : e ∉ B := fun h => notMem_erase e _ (mem_powerset.mp hB h)
  have hBE : (B : Set (Fin n)) ⊆ L.E := by
    intro x hx
    exact (Set.Finite.mem_toFinset _).mp (mem_erase.mp (mem_powerset.mp hB hx)).2
  have hcl : e ∈ L.closure (B : Set (Fin n)) :=
    L.closure_subset_closure (Set.empty_subset _) (by simpa [Matroid.closure_empty] using he)
  have hrk : L.eRk ((insert e B : Finset (Fin n)) : Set (Fin n)) = L.eRk (B : Set (Fin n)) := by
    rw [coe_insert]
    exact eRk_insert_of_mem_closure L hBE hcl
  rw [hrk, card_insert_of_notMem heB, pow_succ]
  split_ifs <;> ring

private lemma rota_sign_aux : ∀ k : ℕ, ∀ L : FiniteMatroid n,
    L.E.toFinite.toFinset.card = k → L.Loopless →
    0 < (-1 : ℤ) ^ rankNat L * (characteristic L).coeff 0 := by
  intro k
  induction k with
  | zero =>
    intro L hcard _
    have hEfin : L.E.toFinite.toFinset = ∅ := card_eq_zero.mp hcard
    have hE : L.E = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hmem : x ∈ L.E.toFinite.toFinset := (Set.Finite.mem_toFinset _).mpr hx
      rw [hEfin] at hmem
      exact notMem_empty x hmem
    have hrk : rankNat L = 0 := by
      simp [rankNat, Matroid.eRank_def, hE]
    rw [char_coeff_zero_eq, hEfin, powerset_empty, sum_singleton, hrk]
    simp [Matroid.eRank_def, hE]
  | succ k ih =>
    intro L hcard hL
    have hnon : L.E.toFinite.toFinset.Nonempty := card_pos.mp (by omega)
    obtain ⟨e, heFin⟩ := hnon
    have heE : e ∈ L.E := (Set.Finite.mem_toFinset _).mp heFin
    have : L.Loopless := hL
    have heRk : L.eRk {e} = 1 := L.eRk_singleton_eq heE
    have heRkNat : (L.eRk ({e} : Set (Fin n))).toNat = 1 := by simp [heRk]
    let D : FiniteMatroid n := L.restrict (L.E \ {e})
    let C : FiniteMatroid n := L.contract {e}
    have hDE : D.E = L.E \ {e} := L.restrict_ground_eq
    have hCE : C.E = L.E \ {e} := L.contract_ground {e}
    have hDfin : D.E.toFinite.toFinset = L.E.toFinite.toFinset.erase e := by
      ext x; simp [hDE, and_comm]
    have hCfin : C.E.toFinite.toFinset = L.E.toFinite.toFinset.erase e := by
      ext x; simp [hCE, and_comm]
    have hDcard : D.E.toFinite.toFinset.card = k := by
      rw [hDfin, card_erase_of_mem heFin, hcard]; omega
    have hCcard : C.E.toFinite.toFinset.card = k := by
      rw [hCfin, card_erase_of_mem heFin, hcard]; omega
    have hDlp : D.Loopless := (L.restrict_isRestriction _ Set.sdiff_subset).loopless
    have hC_rank : rankNat C + 1 = rankNat L := by
      have h := contract_rank_add L (F := {e}) (S := L.E) (Set.singleton_subset_iff.mpr heE) Set.Subset.rfl
      rw [heRkNat] at h
      simpa only [rankNat, Matroid.eRank_def, hCE] using h
    have hC_sum :
        (-1 : ℤ) ^ rankNat L *
          (∑ B ∈ (L.E.toFinite.toFinset.erase e).powerset,
            if L.eRk ((insert e B : Finset (Fin n)) : Set (Fin n)) = L.eRank then
              (-1 : ℤ) ^ (insert e B).card else 0) =
        (-1 : ℤ) ^ rankNat C * (characteristic C).coeff 0 := by
      rw [char_coeff_zero_eq, hCfin, mul_sum, mul_sum]
      refine sum_congr rfl fun B hB => ?_
      have heB : e ∉ B := fun h => notMem_erase e _ (mem_powerset.mp hB h)
      have hBsub : (B : Set (Fin n)) ⊆ L.E \ {e} := by
        intro x hx
        have hmem := mem_erase.mp (mem_powerset.mp hB hx)
        exact ⟨(Set.Finite.mem_toFinset _).mp hmem.2, hmem.1⟩
      have hB_ins : ((insert e B : Finset (Fin n)) : Set (Fin n)) \ {e} = (B : Set (Fin n)) := by
        ext x
        simp only [coe_insert, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, mem_coe]
        constructor
        · rintro ⟨rfl | hx, hne⟩
          · exact (hne rfl).elim
          · exact hx
        · intro hx
          exact ⟨Or.inr hx, fun h => heB (h ▸ hx)⟩
      have hcr := contract_rank_add L (F := {e}) (S := ((insert e B : Finset (Fin n)) : Set (Fin n)))
        (by simp) (by
          rw [coe_insert]
          exact Set.insert_subset heE (hBsub.trans Set.sdiff_subset))
      rw [hB_ins, heRkNat] at hcr
      have hiff : L.eRk ((insert e B : Finset (Fin n)) : Set (Fin n)) = L.eRank ↔
          C.eRk (B : Set (Fin n)) = C.eRank := by
        constructor
        · intro heq
          have h1 : (C.eRk (B : Set (Fin n))).toNat = rankNat C := by
            have h2 : (L.eRk ((insert e B : Finset (Fin n)) : Set (Fin n))).toNat = rankNat L := by
              rw [heq]; rfl
            change (C.eRk (B : Set (Fin n))).toNat + 1 = (L.eRk ((insert e B : Finset (Fin n)) : Set (Fin n))).toNat at hcr
            omega
          rw [← ENat.natCast_toNat (eRk_ne_top C _), ← ENat.natCast_toNat (eRank_ne_top C)]
          exact congrArg Nat.cast h1
        · intro heq
          have h1 : (L.eRk ((insert e B : Finset (Fin n)) : Set (Fin n))).toNat = rankNat L := by
            have h2 : (C.eRk (B : Set (Fin n))).toNat = rankNat C := by
              rw [heq]; rfl
            change (C.eRk (B : Set (Fin n))).toNat + 1 = (L.eRk ((insert e B : Finset (Fin n)) : Set (Fin n))).toNat at hcr
            omega
          rw [← ENat.natCast_toNat (eRk_ne_top L _), ← ENat.natCast_toNat (eRank_ne_top L)]
          exact congrArg Nat.cast h1
      rw [card_insert_of_notMem heB]
      by_cases h : L.eRk ((insert e B : Finset (Fin n)) : Set (Fin n)) = L.eRank
      · rw [if_pos h, if_pos (hiff.mp h), ← hC_rank, pow_succ, pow_succ]
        ring
      · rw [if_neg h, if_neg (mt hiff.mpr h), mul_zero, mul_zero]
    rw [char_coeff_zero_eq, sum_powerset_insert_split heFin, mul_add, hC_sum]
    have hD_le : D.eRank ≤ L.eRank := by
      rw [Matroid.eRank_def, Matroid.eRank_def, hDE, L.restrict_eRk_eq Set.Subset.rfl]
      exact L.eRk_mono Set.sdiff_subset
    rcases lt_or_eq_of_le hD_le with hlt | heq
    · have hD_zero :
          (∑ B ∈ (L.E.toFinite.toFinset.erase e).powerset,
            if L.eRk (B : Set (Fin n)) = L.eRank then (-1 : ℤ) ^ B.card else 0) = 0 := by
        apply sum_eq_zero
        intro B hB
        have hBsub : (B : Set (Fin n)) ⊆ L.E \ {e} := by
          intro x hx
          have hmem := mem_erase.mp (mem_powerset.mp hB hx)
          exact ⟨(Set.Finite.mem_toFinset _).mp hmem.2, hmem.1⟩
        have hB_lt : L.eRk (B : Set (Fin n)) < L.eRank := by
          calc L.eRk (B : Set (Fin n)) = D.eRk (B : Set (Fin n)) := (L.restrict_eRk_eq hBsub).symm
            _ ≤ D.eRank := by rw [Matroid.eRank_def, hDE]; exact D.eRk_mono (by simpa [hDE] using hBsub)
            _ < L.eRank := hlt
        rw [if_neg (ne_of_lt hB_lt)]
      have hClp : C.Loopless := by
        rw [Matroid.loopless_iff_forall_not_isLoop]
        intro f hfE hf
        have hfCE : f ∈ L.E \ {e} := hCE ▸ hfE
        have hfrk0 : (C.eRk ({f} : Set (Fin n))).toNat = 0 := by
          rw [eRk_singleton_eq_zero_of_isLoop C hf]; simp
        have hpair : ({e, f} : Set (Fin n)) ⊆ L.E := Set.pair_subset heE hfCE.1
        have hcr := contract_rank_add L (F := {e}) (S := {e, f}) (by simp) hpair
        have hsdiff : ({e, f} : Set (Fin n)) \ {e} = {f} := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl, hne⟩
            · exact (hne rfl).elim
            · rfl
          · rintro rfl
            exact ⟨Or.inr rfl, hfCE.2⟩
        rw [hsdiff, hfrk0, heRkNat, zero_add] at hcr
        have hef : L.eRk ({e, f} : Set (Fin n)) = 1 := by
          rw [← ENat.natCast_toNat (eRk_ne_top L _), ← hcr]; simp
        have hf1 : L.eRk ({f} : Set (Fin n)) = 1 := L.eRk_singleton_eq hfCE.1
        have hcl_ef : L.closure {f} = L.closure {e, f} :=
          (L.isRkFinite_of_finite (Set.toFinite _)).closure_eq_closure_of_subset_of_eRk_ge_eRk
            (by simp) (by rw [hf1, hef])
        have he_cl : e ∈ L.closure (L.E \ {e}) := by
          have : e ∈ L.closure {f} := by
            rw [hcl_ef]
            exact L.subset_closure {e, f} hpair (by simp)
          exact L.closure_subset_closure (Set.singleton_subset_iff.mpr hfCE) this
        have hE_eq : L.E = insert e (L.E \ {e}) := by
          ext x; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
          by_cases hxe : x = e
          · subst hxe; simp [heE]
          · simp [hxe]
        have hrank_eq : L.eRank = D.eRank := by
          rw [Matroid.eRank_def, Matroid.eRank_def, hDE, L.restrict_eRk_eq Set.Subset.rfl]
          conv_lhs => rw [hE_eq]
          exact eRk_insert_of_mem_closure L Set.sdiff_subset he_cl
        exact (ne_of_lt hlt) hrank_eq.symm
      rw [hD_zero, mul_zero, zero_add]
      exact ih C hCcard hClp
    · have hD_rank : rankNat D = rankNat L := by simp [rankNat, heq]
      have hD_sum :
          (-1 : ℤ) ^ rankNat L *
            (∑ B ∈ (L.E.toFinite.toFinset.erase e).powerset,
              if L.eRk (B : Set (Fin n)) = L.eRank then (-1 : ℤ) ^ B.card else 0) =
          (-1 : ℤ) ^ rankNat D * (characteristic D).coeff 0 := by
        rw [char_coeff_zero_eq, hDfin, hD_rank]
        congr 1
        refine sum_congr rfl fun B hB => ?_
        have hBsub : (B : Set (Fin n)) ⊆ L.E \ {e} := by
          intro x hx
          have hmem := mem_erase.mp (mem_powerset.mp hB hx)
          exact ⟨(Set.Finite.mem_toFinset _).mp hmem.2, hmem.1⟩
        rw [L.restrict_eRk_eq hBsub, heq]
      rw [hD_sum]
      have hDpos : 0 < (-1 : ℤ) ^ rankNat D * (characteristic D).coeff 0 := ih D hDcard hDlp
      have hCnn : 0 ≤ (-1 : ℤ) ^ rankNat C * (characteristic C).coeff 0 := by
        by_cases hClp : C.Loopless
        · exact le_of_lt (ih C hCcard hClp)
        · rw [char_coeff_zero_of_not_loopless C hClp, mul_zero]
      omega

private lemma rota_sign (L : FiniteMatroid n) (hL : L.Loopless) :
    0 < (-1 : ℤ) ^ rankNat L * (characteristic L).coeff 0 :=
  rota_sign_aux L.E.toFinite.toFinset.card L rfl hL

end RotaSign

section DeBruijnErdos

variable {n : ℕ}

private lemma matroid_debruijn_erdos (N : FiniteMatroid n) (hN : N.Loopless) (hr : rankNat N = 3) :
    let P := {F : Finset (Fin n) // N.IsFlat (F : Set (Fin n))}
    let r (c : P) := (N.eRk (c.val : Set (Fin n))).toNat
    (Finset.univ.filter (fun c : P => r c = 1)).card ≤
      (Finset.univ.filter (fun c : P => r c = 2)).card := by
  have : N.Loopless := hN
  let P := {F : Finset (Fin n) // N.IsFlat (F : Set (Fin n))}
  let r (c : P) := (N.eRk (c.val : Set (Fin n))).toNat
  obtain ⟨o, b, ho, hb, _, up, strict, _, _, _, _⟩ := flat_calculus N hN
  change StrictMono r at strict
  have rb : r b = 3 := by simpa [r, hb, rankNat] using hr
  let A : Finset P := Finset.univ.filter (fun c : P => r c = 1)
  let L : Finset P := Finset.univ.filter (fun c : P => r c = 2)
  let M : A → (L → ℝ) := fun a l => if a.val ≤ l.val then 1 else 0
  have hdeg : ∀ a : A, 2 ≤ (L.filter (fun l => a.val ≤ l)).card := by
    intro a
    have ra : r a.val = 1 := (mem_filter.mp a.property).2
    have h2 := two_flat_successors N a.val b (up a.val) (by change r a.val + 2 ≤ r b; omega)
    have heq : (Icc a.val b).filter (fun c => (N.eRk (c.val : Set (Fin n))).toNat =
        (N.eRk (a.val.val : Set (Fin n))).toNat + 1) = L.filter (fun l => a.val ≤ l) := by
      ext c
      simp only [L, mem_filter, mem_Icc, mem_univ, true_and]
      change (a.val ≤ c ∧ c ≤ b) ∧ r c = r a.val + 1 ↔ r c = 2 ∧ a.val ≤ c
      rw [ra]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨⟨h1, up c⟩, h2⟩⟩
    rw [← heq]
    exact h2
  have huniq : ∀ a₁ a₂ : A, a₁ ≠ a₂ → (L.filter (fun l => a₁.val ≤ l ∧ a₂.val ≤ l)).card = 1 := by
    intro a₁ a₂ hne
    have ra1 : r a₁.val = 1 := (mem_filter.mp a₁.property).2
    have ra2 : r a₂.val = 1 := (mem_filter.mp a₂.property).2
    have hnotle : ¬ a₂.val ≤ a₁.val := by
      intro hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact hne (Subtype.ext heq.symm)
      · have := strict hlt; omega
    have hex : ∃ x ∈ a₂.val.val, x ∉ a₁.val.val := by
      by_contra! hall
      exact hnotle hall
    obtain ⟨x, hxa2, hxa1⟩ := hex
    have hcl_x : N.closure {x} = (a₂.val.val : Set (Fin n)) := by
      have hxG : x ∈ N.E := a₂.val.property.subset_ground hxa2
      have hxrk : N.eRk {x} = 1 := N.eRk_singleton_eq hxG
      have ha2rk : N.eRk (a₂.val.val : Set (Fin n)) = 1 := by
        rw [← ENat.natCast_toNat (eRk_ne_top N _)]; exact_mod_cast ra2
      have := (N.isRkFinite_of_finite (Set.toFinite _)).closure_eq_closure_of_subset_of_eRk_ge_eRk
        (Set.singleton_subset_iff.mpr hxa2) (by rw [hxrk, ha2rk])
      rwa [a₂.val.property.closure] at this
    let U : Set (Fin n) := (a₁.val.val : Set (Fin n)) ∪ (a₂.val.val : Set (Fin n))
    let l₀ : P := ⟨(N.closure U).toFinite.toFinset, by
      rw [Set.Finite.coe_toFinset]; exact N.isFlat_closure _⟩
    have hl₀_coe : (l₀.val : Set (Fin n)) = N.closure U := (N.closure U).toFinite.coe_toFinset
    have hU_cl : N.closure U = N.closure (insert x (a₁.val.val : Set (Fin n))) := by
      apply le_antisymm
      · apply N.closure_subset_closure_of_subset_closure
        intro y hy
        rcases hy with hy1 | hy2
        · exact N.subset_closure _ (Set.insert_subset (a₂.val.property.subset_ground hxa2)
            a₁.val.property.subset_ground) (Or.inr hy1)
        · rw [← hcl_x] at hy2
          exact N.closure_subset_closure (by simp) hy2
      · apply N.closure_subset_closure
        exact Set.insert_subset (Or.inr hxa2) Set.subset_union_left
    have hl₀_rk : r l₀ = 2 := by
      have hout : x ∈ N.E \ N.closure (a₁.val.val : Set (Fin n)) := by
        rw [a₁.val.property.closure]
        exact ⟨a₂.val.property.subset_ground hxa2, hxa1⟩
      simp only [r, hl₀_coe, Matroid.eRk_closure_eq, hU_cl]
      rw [Matroid.eRk_insert_eq_add_one hout,
        ENat.toNat_add (eRk_ne_top N _) (by simp), ENat.toNat_one]
      exact congrArg (· + 1) ra1
    have hU_sub : U ⊆ N.E := Set.union_subset a₁.val.property.subset_ground a₂.val.property.subset_ground
    have ha1_l0 : a₁.val ≤ l₀ := by
      intro y hy
      change y ∈ (l₀.val : Set (Fin n))
      rw [hl₀_coe]
      exact N.subset_closure U hU_sub (Or.inl hy)
    have ha2_l0 : a₂.val ≤ l₀ := by
      intro y hy
      change y ∈ (l₀.val : Set (Fin n))
      rw [hl₀_coe]
      exact N.subset_closure U hU_sub (Or.inr hy)
    have hsing : L.filter (fun l => a₁.val ≤ l ∧ a₂.val ≤ l) = {l₀} := by
      ext l
      simp only [L, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hrl, h1, h2⟩
        have hle : l₀ ≤ l := by
          intro y hy
          have hy' : y ∈ N.closure U := hl₀_coe ▸ hy
          have hcl_sub : N.closure U ⊆ N.closure (l.val : Set (Fin n)) :=
            N.closure_subset_closure (Set.union_subset h1 h2)
          rw [l.property.closure] at hcl_sub
          exact hcl_sub hy'
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact heq.symm
        · have := strict hlt; omega
      · rintro rfl
        exact ⟨hl₀_rk, ha1_l0, ha2_l0⟩
    rw [hsing, card_singleton]
  have hli : LinearIndependent ℝ M := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hrow : ∀ l : L, (∑ a : A, c a * M a l) = 0 := by
      intro l
      have h := congrFun hc l
      simpa [M, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
    have hsq0 : (∑ l : L, (∑ a : A, c a * M a l) ^ 2) = 0 := by
      apply sum_eq_zero; intro l _; rw [hrow l]; ring
    have hexpand :
        (∑ l : L, (∑ a : A, c a * M a l) ^ 2) =
          (∑ a : A, c a) ^ 2 + ∑ a : A, (((L.filter (fun l => a.val ≤ l)).card : ℝ) - 1) * (c a) ^ 2 := by
      have h1 : ∀ l : L, (∑ a : A, c a * M a l) ^ 2 =
          ∑ a : A, ∑ a' : A, c a * c a' * (M a l * M a' l) := by
        intro l
        rw [sq, sum_mul_sum]
        refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => by ring
      simp_rw [h1]
      rw [sum_comm]
      have hswap : (∑ a : A, ∑ l : L, ∑ a' : A, c a * c a' * (M a l * M a' l)) =
          ∑ a : A, ∑ a' : A, c a * c a' * ∑ l : L, M a l * M a' l := by
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun a' _ => (mul_sum _ _ _).symm
      rw [hswap]
      have hinner : ∀ a a' : A,
          (∑ l : L, M a l * M a' l) =
            1 + if a = a' then (((L.filter (fun l => a.val ≤ l)).card : ℝ) - 1) else 0 := by
        intro a a'
        by_cases h : a = a'
        · subst h
          have hprod : (∑ l : L, M a l * M a l) =
              ((Finset.univ.filter (fun l : L => a.val ≤ l.val)).card : ℝ) := by
            rw [card_filter, Nat.cast_sum]
            refine sum_congr rfl fun l _ => ?_
            simp only [M]
            split_ifs <;> norm_num
          have hcard_eq : (Finset.univ.filter (fun l : L => a.val ≤ l.val)).card =
              (L.filter (fun l => a.val ≤ l)).card := by
            refine card_bij (fun l _ => l.val) ?_ ?_ ?_
            · intro l hl
              simp only [mem_filter, mem_univ, true_and] at hl ⊢
              exact ⟨l.property, hl⟩
            · intro l₁ _ l₂ _ hEq; exact Subtype.ext hEq
            · intro l hl
              simp only [mem_filter] at hl
              exact ⟨⟨l, hl.1⟩, by simp [hl.2], rfl⟩
          rw [hprod, hcard_eq, if_pos rfl]
          ring
        · rw [if_neg h, add_zero]
          have hprod : (∑ l : L, M a l * M a' l) =
              ((Finset.univ.filter (fun l : L => a.val ≤ l.val ∧ a'.val ≤ l.val)).card : ℝ) := by
            rw [card_filter, Nat.cast_sum]
            refine sum_congr rfl fun l _ => ?_
            by_cases h1 : a.val ≤ l.val <;> by_cases h2 : a'.val ≤ l.val <;> simp [M, h1, h2]
          have hcard_eq : (Finset.univ.filter (fun l : L => a.val ≤ l.val ∧ a'.val ≤ l.val)).card =
              (L.filter (fun l => a.val ≤ l ∧ a'.val ≤ l)).card := by
            refine card_bij (fun l _ => l.val) ?_ ?_ ?_
            · intro l hl
              simp only [mem_filter, mem_univ, true_and] at hl ⊢
              exact ⟨l.property, hl⟩
            · intro l₁ _ l₂ _ hEq; exact Subtype.ext hEq
            · intro l hl
              simp only [mem_filter] at hl
              exact ⟨⟨l, hl.1⟩, by simp [hl.2], rfl⟩
          rw [hprod, hcard_eq, huniq a a' h]
          norm_num
      simp_rw [hinner, mul_add, mul_one, sum_add_distrib]
      have hsq : (∑ a : A, ∑ a' : A, c a * c a') = (∑ a : A, c a) ^ 2 := by
        rw [sq, sum_mul_sum]
      rw [hsq]
      congr 1
      refine sum_congr rfl fun a _ => ?_
      rw [sum_eq_single a]
      · rw [if_pos rfl]; ring
      · intro a' _ hne; rw [if_neg hne.symm, mul_zero]
      · intro h; exact (h (mem_univ a)).elim
    rw [hexpand] at hsq0
    have hterm_nn : ∀ a ∈ (Finset.univ : Finset A),
        0 ≤ (((L.filter (fun l => a.val ≤ l)).card : ℝ) - 1) * (c a) ^ 2 := by
      intro a _
      have hd : (2 : ℝ) ≤ ((L.filter (fun l => a.val ≤ l)).card : ℝ) := by exact_mod_cast hdeg a
      exact mul_nonneg (by linarith) (sq_nonneg _)
    have hsum_nn : 0 ≤ ∑ a : A, (((L.filter (fun l => a.val ≤ l)).card : ℝ) - 1) * (c a) ^ 2 :=
      sum_nonneg hterm_nn
    have hsum_zero : (∑ a : A, (((L.filter (fun l => a.val ≤ l)).card : ℝ) - 1) * (c a) ^ 2) = 0 := by
      nlinarith [sq_nonneg (∑ a : A, c a)]
    intro a
    have ha0 := (sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero a (mem_univ a)
    have hd : (1 : ℝ) ≤ ((L.filter (fun l => a.val ≤ l)).card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ ((L.filter (fun l => a.val ≤ l)).card : ℝ) := by exact_mod_cast hdeg a
      linarith
    have hca2 : (c a) ^ 2 = 0 := by nlinarith [sq_nonneg (c a)]
    exact sq_eq_zero_iff.mp hca2
  have hcard := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at hcard
  simpa only [Fintype.card_coe] using hcard

private lemma Q_coeff_zero_eq_inverseZ_coeff_zero (Q : FiniteMatroid n → Polynomial ℤ)
    (hQ : IsInverseKLFamily Q) (N : FiniteMatroid n) (hN : N.Loopless) :
    (inverseZ Q N).coeff 0 = (Q N).coeff 0 := by
  let P := {F : Finset (Fin n) // N.IsFlat (F : Set (Fin n))}
  let r (c : P) := (N.eRk (c.val : Set (Fin n))).toNat
  obtain ⟨o, b, _, hb, low, _, strict, _, _, form⟩ := family_flat_formula Q hQ N hN
  change StrictMono r at strict
  have rb : r b = rankNat N := by simp [r, hb, rankNat]
  simp_rw [← change_mu Polynomial.C] at form
  change inverseZ Q N = (-1 : Polynomial ℤ) ^ rankNat N *
    ∑ c ∈ Icc o b, ((-1 : Polynomial ℤ) ^ r c * Q (N.restrict (c.val : Set (Fin n)))) *
      (C (mu ℤ c b) * X ^ (r b - r c)) at form
  rw [form, show (-1 : Polynomial ℤ) ^ rankNat N = C ((-1 : ℤ) ^ rankNat N) by simp [map_pow],
    coeff_C_mul, finsetSum_coeff, sum_eq_single b]
  · have hres : N.restrict (b.val : Set (Fin n)) = N := by
      rw [hb, Set.Finite.coe_toFinset, Matroid.restrict_ground_eq_self]
    rw [rb, Nat.sub_self, mu_self, hres, pow_zero, C_1, mul_one, mul_one,
      show (-1 : Polynomial ℤ) ^ rankNat N = C ((-1 : ℤ) ^ rankNat N) by simp [map_pow],
      coeff_C_mul, ← mul_assoc, ← mul_pow]
    simp
  · intro c hc hne
    have hlt : r c < r b := strict (lt_of_le_of_ne (mem_Icc.mp hc).2 hne)
    rw [show ((-1 : Polynomial ℤ) ^ r c * Q (N.restrict (c.val : Set (Fin n)))) *
        (C (mu ℤ c b) * X ^ (r b - r c)) =
        (C (mu ℤ c b) * ((-1 : Polynomial ℤ) ^ r c * Q (N.restrict (c.val : Set (Fin n))))) *
        X ^ (r b - r c) by ring, coeff_mul_X_pow', if_neg (by omega)]
  · intro h; exact (h (mem_Icc.mpr ⟨low b, le_rfl⟩)).elim

private lemma Q_coeff_zero_rank_two (Q : FiniteMatroid n → Polynomial ℤ) (hQ : IsInverseKLFamily Q)
    (N : FiniteMatroid n) (hN : N.Loopless) (hr : rankNat N = 2) :
    0 < (Q N).coeff 0 := by
  obtain ⟨m, hm, hY⟩ := inverseZ_rank_two Q hQ N hN hr
  rw [← Q_coeff_zero_eq_inverseZ_coeff_zero Q hQ N hN, hY]
  simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X]
  norm_num
  omega

private lemma Q_coeff_zero_rank_two_eq (Q : FiniteMatroid n → Polynomial ℤ)
    (hQ : IsInverseKLFamily Q) (N : FiniteMatroid n) (hN : N.Loopless) (hr : rankNat N = 2) :
    let P := {F : Finset (Fin n) // N.IsFlat (F : Set (Fin n))}
    let r (c : P) := (N.eRk (c.val : Set (Fin n))).toNat
    (Q N).coeff 0 = ((Finset.univ.filter (fun c : P => r c = 1)).card : ℤ) - 1 := by
  let P := {F : Finset (Fin n) // N.IsFlat (F : Set (Fin n))}
  let r (c : P) := (N.eRk (c.val : Set (Fin n))).toNat
  obtain ⟨o, b, ho, hb, low, up, strict, _, _, form⟩ := family_flat_formula Q hQ N hN
  change StrictMono r at strict
  have ro : r o = 0 := by simp [r, ho]
  have rb : r b = 2 := by simpa [r, hb, rankNat] using hr
  have hlp (c : P) : (N.restrict (c.val : Set (Fin n))).Loopless := by
    have : N.Loopless := hN
    exact (N.restrict_isRestriction _ c.property.subset_ground).loopless
  have hpal : (inverseZ Q N).coeff 0 = (inverseZ Q N).coeff 2 := by
    have h := congrArg (fun g : Polynomial ℤ => g.coeff 0) (inverseZ_palindromic Q hQ N hN)
    rw [coeff_reverseAt, hr, if_pos (by decide)] at h
    exact h.symm
  have hc2 : (inverseZ Q N).coeff 2 = mu ℤ o b := by
    simp_rw [← change_mu Polynomial.C] at form
    change inverseZ Q N = (-1 : Polynomial ℤ) ^ rankNat N *
      ∑ c ∈ Icc o b, ((-1 : Polynomial ℤ) ^ r c * Q (N.restrict (c.val : Set (Fin n)))) *
        (C (mu ℤ c b) * X ^ (r b - r c)) at form
    rw [form, hr, show (-1 : Polynomial ℤ) ^ 2 = 1 by ring, one_mul, finsetSum_coeff, sum_eq_single o]
    · rw [ro, rb, Nat.sub_zero, pow_zero, one_mul, ho, Finset.coe_empty, Matroid.restrict_empty,
        (hQ _ emptyOn_loopless).1 rankNat_emptyOn, one_mul, coeff_C_mul, coeff_X_pow_self, mul_one]
    · intro c _ hne
      have hgt : 0 < r c := by
        have := strict (lt_of_le_of_ne (low c) (Ne.symm hne))
        omega
      let R := N.restrict (c.val : Set (Fin n))
      have hqdeg : 2 * (Q R).natDegree < r c := (hQ R (hlp c)).2.1 (by change 0 < r c; omega)
      have hcb : r c ≤ 2 := by rw [← rb]; exact strict.monotone (up c)
      have hdeg : (((-1 : Polynomial ℤ) ^ r c * Q R) * (C (mu ℤ c b) * X ^ (r b - r c))).natDegree < 2 := by
        have hm1 := natDegree_C_mul_le ((-1 : ℤ) ^ r c) (Q R)
        simp only [map_pow, map_neg, map_one] at hm1
        have hm2 := natDegree_C_mul_X_pow_le (mu ℤ c b) (r b - r c)
        have hm3 : (((-1 : Polynomial ℤ) ^ r c * Q R) * (C (mu ℤ c b) * X ^ (r b - r c))).natDegree ≤
            ((-1 : Polynomial ℤ) ^ r c * Q R).natDegree + (C (mu ℤ c b) * X ^ (r b - r c)).natDegree :=
          natDegree_mul_le
        omega
      exact coeff_eq_zero_of_natDegree_lt hdeg
    · intro h; exact (h (mem_Icc.mpr ⟨le_rfl, up o⟩)).elim
  have hmu := (rank_two_intervals r strict o b (low b) ro rb).2.2.2.1
  have hfilt : (Icc o b).filter (fun c => r c = 1) = Finset.univ.filter (fun c : P => r c = 1) := by
    ext c; simp [low c, up c]
  rw [← Q_coeff_zero_eq_inverseZ_coeff_zero Q hQ N hN, hpal, hc2, hmu, hfilt]

private lemma Q_coeff_one_rank_three_nonneg (Q : FiniteMatroid n → Polynomial ℤ)
    (hQ : IsInverseKLFamily Q) (N : FiniteMatroid n) (hN : N.Loopless) (hr : rankNat N = 3) :
    0 ≤ (Q N).coeff 1 := by
  let P := {F : Finset (Fin n) // N.IsFlat (F : Set (Fin n))}
  let r (c : P) := (N.eRk (c.val : Set (Fin n))).toNat
  obtain ⟨o, b, ho, hb, low, up, strict, _, _, form⟩ := family_flat_formula Q hQ N hN
  change StrictMono r at strict
  have ro : r o = 0 := by simp [r, ho]
  have rb : r b = 3 := by simpa [r, hb, rankNat] using hr
  let A := (Icc o b).filter (fun c => r c = 1)
  let L := (Icc o b).filter (fun c => r c = 2)
  have hA_eq : A = Finset.univ.filter (fun c : P => r c = 1) := by
    ext c; simp [A, low c, up c]
  have hL_eq : L = Finset.univ.filter (fun c : P => r c = 2) := by
    ext c; simp [L, low c, up c]
  have hlp (c : P) : (N.restrict (c.val : Set (Fin n))).Loopless := by
    have : N.Loopless := hN
    exact (N.restrict_isRestriction _ c.property.subset_ground).loopless
  have hpal : (inverseZ Q N).coeff 1 = (inverseZ Q N).coeff 2 := by
    have h := congrArg (fun g : Polynomial ℤ => g.coeff 1) (inverseZ_palindromic Q hQ N hN)
    rw [coeff_reverseAt, hr, if_pos (by decide)] at h
    exact h.symm
  simp_rw [← change_mu Polynomial.C] at form
  change inverseZ Q N = (-1 : Polynomial ℤ) ^ rankNat N *
    ∑ c ∈ Icc o b, ((-1 : Polynomial ℤ) ^ r c * Q (N.restrict (c.val : Set (Fin n)))) *
      (C (mu ℤ c b) * X ^ (r b - r c)) at form
  have hc2 : (inverseZ Q N).coeff 2 = ∑ a ∈ A, mu ℤ a b := by
    rw [form, hr, show (-1 : Polynomial ℤ) ^ 3 = -1 by ring, neg_one_mul, coeff_neg, finsetSum_coeff]
    have hsub : (∑ c ∈ A, (((-1 : Polynomial ℤ) ^ r c * Q (N.restrict (c.val : Set (Fin n)))) *
        (C (mu ℤ c b) * X ^ (r b - r c))).coeff 2) =
        ∑ c ∈ Icc o b, (((-1 : Polynomial ℤ) ^ r c * Q (N.restrict (c.val : Set (Fin n)))) *
        (C (mu ℤ c b) * X ^ (r b - r c))).coeff 2 := by
      refine sum_subset (filter_subset _ _) fun c hc hcA => ?_
      have hrc : r c ≠ 1 := fun e => hcA (mem_filter.mpr ⟨hc, e⟩)
      by_cases h0 : r c = 0
      · have hco : c = o := by
          rcases eq_or_lt_of_le (low c) with heq | hlt
          · exact heq.symm
          · have := strict hlt; omega
        subst hco
        rw [ro, rb, Nat.sub_zero, pow_zero, one_mul, ho, Finset.coe_empty, Matroid.restrict_empty,
          (hQ _ emptyOn_loopless).1 rankNat_emptyOn, one_mul, coeff_C_mul, coeff_X_pow]
        simp
      · let R := N.restrict (c.val : Set (Fin n))
        have hqdeg : 2 * (Q R).natDegree < r c := (hQ R (hlp c)).2.1 (by change 0 < r c; omega)
        have hcb : r c ≤ 3 := by rw [← rb]; exact strict.monotone (up c)
        have hdeg : (((-1 : Polynomial ℤ) ^ r c * Q R) * (C (mu ℤ c b) * X ^ (r b - r c))).natDegree < 2 := by
          have hm1 := natDegree_C_mul_le ((-1 : ℤ) ^ r c) (Q R)
          simp only [map_pow, map_neg, map_one] at hm1
          have hm2 := natDegree_C_mul_X_pow_le (mu ℤ c b) (r b - r c)
          have hm3 : (((-1 : Polynomial ℤ) ^ r c * Q R) * (C (mu ℤ c b) * X ^ (r b - r c))).natDegree ≤
              ((-1 : Polynomial ℤ) ^ r c * Q R).natDegree + (C (mu ℤ c b) * X ^ (r b - r c)).natDegree :=
            natDegree_mul_le
          omega
        exact coeff_eq_zero_of_natDegree_lt hdeg
    rw [← hsub, ← sum_neg_distrib]
    refine sum_congr rfl fun a ha => ?_
    have hra : r a = 1 := (mem_filter.mp ha).2
    have hq1 : Q (N.restrict (a.val : Set (Fin n))) = 1 := inverseKL_of_rank_one hQ (hlp a) hra
    rw [hra, rb, hq1]
    simp [pow_one, coeff_X_pow]
  have hc1 : (inverseZ Q N).coeff 1 = (Q N).coeff 1 + ∑ l ∈ L, (Q (N.restrict (l.val : Set (Fin n)))).coeff 0 := by
    rw [form, hr, show (-1 : Polynomial ℤ) ^ 3 = -1 by ring, neg_one_mul, coeff_neg, finsetSum_coeff]
    have hsub : (∑ c ∈ insert b L, (((-1 : Polynomial ℤ) ^ r c * Q (N.restrict (c.val : Set (Fin n)))) *
        (C (mu ℤ c b) * X ^ (r b - r c))).coeff 1) =
        ∑ c ∈ Icc o b, (((-1 : Polynomial ℤ) ^ r c * Q (N.restrict (c.val : Set (Fin n)))) *
        (C (mu ℤ c b) * X ^ (r b - r c))).coeff 1 := by
      refine sum_subset ?_ ?_
      · intro c hc
        rcases mem_insert.mp hc with rfl | hL'
        · exact mem_Icc.mpr ⟨low c, le_rfl⟩
        · exact (mem_filter.mp hL').1
      · intro c hc hnot
        have hneb : c ≠ b := fun h => hnot (h ▸ mem_insert_self b L)
        have hlt3 : r c < 3 := by
          have := strict (lt_of_le_of_ne (mem_Icc.mp hc).2 hneb)
          omega
        have hne2 : r c ≠ 2 := fun e => hnot (mem_insert_of_mem (mem_filter.mpr ⟨hc, e⟩))
        rw [show ((-1 : Polynomial ℤ) ^ r c * Q (N.restrict (c.val : Set (Fin n)))) *
            (C (mu ℤ c b) * X ^ (r b - r c)) =
            (C (mu ℤ c b) * ((-1 : Polynomial ℤ) ^ r c * Q (N.restrict (c.val : Set (Fin n))))) *
            X ^ (r b - r c) by ring, coeff_mul_X_pow', if_neg (by omega)]
    rw [← hsub, sum_insert (by simp [L, rb]), neg_add, ← sum_neg_distrib]
    congr 1
    · have hres : N.restrict (b.val : Set (Fin n)) = N := by
        rw [hb, Set.Finite.coe_toFinset, Matroid.restrict_ground_eq_self]
      rw [rb, Nat.sub_self, mu_self, hres, show (-1 : Polynomial ℤ) ^ 3 = -1 by ring]
      simp
    · refine sum_congr rfl fun l hl => ?_
      have hrl : r l = 2 := (mem_filter.mp hl).2
      have hmu : mu ℤ l b = -1 := cover_mu r strict (up l) (by omega)
      rw [hrl, rb, hmu, show (-1 : Polynomial ℤ) ^ 2 = 1 by ring, one_mul,
        show Q (N.restrict (l.val : Set (Fin n))) * (C (-1 : ℤ) * X ^ (3 - 2)) =
          (-Q (N.restrict (l.val : Set (Fin n)))) * X ^ 1 by simp,
        coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, coeff_neg, neg_neg]
  have hQl : ∀ l ∈ L, (Q (N.restrict (l.val : Set (Fin n)))).coeff 0 =
      (((Icc o l).filter (fun c => r c = 1)).card : ℤ) - 1 := by
    intro l hl
    have hrl : r l = 2 := (mem_filter.mp hl).2
    let R := N.restrict (l.val : Set (Fin n))
    have hQeq := Q_coeff_zero_rank_two_eq Q hQ R (hlp l) hrl
    let P' := {F : Finset (Fin n) // R.IsFlat (F : Set (Fin n))}
    let r' (c : P') := (R.eRk (c.val : Set (Fin n))).toNat
    have hflat_iff : ∀ F : Finset (Fin n), R.IsFlat (F : Set (Fin n)) ↔
        N.IsFlat (F : Set (Fin n)) ∧ F ⊆ l.val := by
      intro F
      constructor
      · intro hF
        have hsub : (F : Set (Fin n)) ⊆ (l.val : Set (Fin n)) := by
          have := hF.subset_ground
          rwa [Matroid.restrict_ground_eq] at this
        refine ⟨?_, Finset.coe_subset.mp hsub⟩
        have hcl_sub : N.closure (F : Set (Fin n)) ⊆ (l.val : Set (Fin n)) := by
          have := N.closure_subset_closure hsub
          rwa [l.property.closure] at this
        have hcl_R := hF.closure
        rw [Matroid.restrict_closure_eq N hsub l.property.subset_ground] at hcl_R
        rw [Matroid.isFlat_iff_closure_eq]
        exact (Set.inter_eq_left.mpr hcl_sub).symm.trans hcl_R
      · rintro ⟨hF, hsub⟩
        rw [Matroid.isFlat_iff_closure_eq,
          Matroid.restrict_closure_eq N (Finset.coe_subset.mpr hsub) l.property.subset_ground,
          hF.closure]
        exact Set.inter_eq_left.mpr (Finset.coe_subset.mpr hsub)
    have hcard_eq : (Finset.univ.filter (fun c : P' => r' c = 1)).card =
        ((Icc o l).filter (fun c => r c = 1)).card := by
      refine card_bij
        (fun c _ => (⟨c.val, ((hflat_iff c.val).mp c.property).1⟩ : P))
        ?_ ?_ ?_
      · intro c hc
        have hrc : r' c = 1 := (mem_filter.mp hc).2
        have hsub : c.val ⊆ l.val := ((hflat_iff c.val).mp c.property).2
        have hr_eq : r ⟨c.val, ((hflat_iff c.val).mp c.property).1⟩ = 1 := by
          simpa only [r, r', R, N.restrict_eRk_eq (Finset.coe_subset.mpr hsub)] using hrc
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨low _, hsub⟩, hr_eq⟩
      · intro c₁ _ c₂ _ hEq
        exact Subtype.ext (congrArg (fun p : P => p.val) hEq)
      · intro c hc
        have hcl : c ≤ l := (mem_Icc.mp (mem_filter.mp hc).1).2
        have hrc : r c = 1 := (mem_filter.mp hc).2
        let c' : P' := ⟨c.val, (hflat_iff c.val).mpr ⟨c.property, hcl⟩⟩
        have hrc' : r' c' = 1 := by
          simpa only [r, r', c', R, N.restrict_eRk_eq (Finset.coe_subset.mpr hcl)] using hrc
        exact ⟨c', mem_filter.mpr ⟨mem_univ _, hrc'⟩, Subtype.ext rfl⟩
    rw [hQeq, hcard_eq]
  have hI_A : (∑ a ∈ A, mu ℤ a b) =
      (∑ a ∈ A, (((Icc a b).filter (fun c => r c = 2)).card : ℤ)) - (A.card : ℤ) := by
    have h1 : ∀ a ∈ A, mu ℤ a b = (((Icc a b).filter (fun c => r c = 2)).card : ℤ) - 1 := by
      intro a ha
      have hra : r a = 1 := (mem_filter.mp ha).2
      exact (rank_two_intervals r strict a b (up a) hra (by omega)).2.2.2.1
    rw [sum_congr rfl h1, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  have hI_L : (∑ l ∈ L, (Q (N.restrict (l.val : Set (Fin n)))).coeff 0) =
      (∑ l ∈ L, (((Icc o l).filter (fun c => r c = 1)).card : ℤ)) - (L.card : ℤ) := by
    rw [sum_congr rfl hQl, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  have hdouble :
      (∑ a ∈ A, (((Icc a b).filter (fun c => r c = 2)).card : ℤ)) =
        ∑ l ∈ L, (((Icc o l).filter (fun c => r c = 1)).card : ℤ) := by
    have hlhs : ∀ a ∈ A, (((Icc a b).filter (fun c => r c = 2)).card : ℤ) =
        ∑ l ∈ L, if a ≤ l then (1 : ℤ) else 0 := by
      intro a _
      have heq : (Icc a b).filter (fun c => r c = 2) = L.filter (fun l => a ≤ l) := by
        ext l; simp only [L, mem_filter, mem_Icc]
        exact ⟨fun ⟨⟨h1, h2⟩, hr2⟩ => ⟨⟨⟨low l, h2⟩, hr2⟩, h1⟩,
          fun ⟨⟨⟨_, h2⟩, hr2⟩, h1⟩ => ⟨⟨h1, h2⟩, hr2⟩⟩
      rw [heq, sum_boole]
    have hrhs : ∀ l ∈ L, (((Icc o l).filter (fun c => r c = 1)).card : ℤ) =
        ∑ a ∈ A, if a ≤ l then (1 : ℤ) else 0 := by
      intro l _
      have heq : (Icc o l).filter (fun c => r c = 1) = A.filter (fun a => a ≤ l) := by
        ext a; simp only [A, mem_filter, mem_Icc]
        exact ⟨fun ⟨⟨h1, h2⟩, hr1⟩ => ⟨⟨⟨h1, up a⟩, hr1⟩, h2⟩,
          fun ⟨⟨⟨h1, _⟩, hr1⟩, h2⟩ => ⟨⟨h1, h2⟩, hr1⟩⟩
      rw [heq, sum_boole]
    rw [sum_congr rfl hlhs, sum_comm, sum_congr rfl hrhs]
  have hdbe : A.card ≤ L.card := by
    rw [hA_eq, hL_eq]
    exact matroid_debruijn_erdos N hN hr
  omega

end DeBruijnErdos

section PositivityLowDegrees

variable {n : ℕ}

private lemma mu_sign_pos (M : FiniteMatroid n) (hM : M.Loopless)
    (a b : {F : Finset (Fin n) // M.IsFlat (F : Set (Fin n))}) (hab : a ≤ b) :
    0 < (-1 : ℤ) ^ ((M.eRk (b.val : Set (Fin n))).toNat - (M.eRk (a.val : Set (Fin n))).toNat) *
      mu ℤ a b := by
  let N := (M.restrict (b.val : Set (Fin n))).contract (a.val : Set (Fin n))
  obtain ⟨_, _, _, _, _, _, _, ranks, chi0, _, _⟩ := flat_calculus M hM
  have hNlp : N.Loopless := by
    rw [Matroid.loopless_iff_forall_not_isLoop]
    intro e heE he
    have heG : e ∈ (b.val : Set (Fin n)) \ (a.val : Set (Fin n)) := by
      simpa only [N, Matroid.contract_ground, Matroid.restrict_ground_eq] using heE
    have her0 : (N.eRk ({e} : Set (Fin n))).toNat = 0 := by
      rw [eRk_singleton_eq_zero_of_isLoop N he]; simp
    have hsub_ab : (a.val : Set (Fin n)) ⊆ (b.val : Set (Fin n)) := Finset.coe_subset.mpr hab
    have hsub_ins : insert e (a.val : Set (Fin n)) ⊆ (b.val : Set (Fin n)) :=
      Set.insert_subset heG.1 hsub_ab
    have hcr := contract_rank_add (M.restrict (b.val : Set (Fin n)))
      (F := (a.val : Set (Fin n))) (S := insert e (a.val : Set (Fin n)))
      (Set.subset_insert _ _) (by simpa [Matroid.restrict_ground_eq] using hsub_ins)
    have hdiff : insert e (a.val : Set (Fin n)) \ (a.val : Set (Fin n)) = {e} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | hx, hnot⟩
        · rfl
        · exact (hnot hx).elim
      · rintro rfl
        exact ⟨Or.inl rfl, heG.2⟩
    rw [hdiff, her0, zero_add, M.restrict_eRk_eq hsub_ab, M.restrict_eRk_eq hsub_ins] at hcr
    have hout : e ∈ M.E \ M.closure (a.val : Set (Fin n)) := by
      rw [a.property.closure]
      exact ⟨b.property.subset_ground heG.1, heG.2⟩
    rw [Matroid.eRk_insert_eq_add_one hout, ENat.toNat_add (eRk_ne_top M _) (by simp),
      ENat.toNat_one] at hcr
    omega
  have h := rota_sign N hNlp
  rwa [ranks a b hab, chi0 a b hab] at h

private lemma inverseZ_coeff_one_pos (Q : FiniteMatroid n → Polynomial ℤ) (hQ : IsInverseKLFamily Q)
    (M : FiniteMatroid n) (hM : M.Loopless) (hr : 3 ≤ rankNat M) :
    0 < (inverseZ Q M).coeff 1 := by
  let P := {F : Finset (Fin n) // M.IsFlat (F : Set (Fin n))}
  let r (c : P) := (M.eRk (c.val : Set (Fin n))).toNat
  obtain ⟨o, b, ho, hb, _, up, strict, _, _, form⟩ := family_flat_formula Q hQ M hM
  change StrictMono r at strict
  have ro : r o = 0 := by simp [r, ho]
  have rb : r b = rankNat M := by simp [r, hb, rankNat]
  have hlp (c : P) : (M.restrict (c.val : Set (Fin n))).Loopless := by
    have : M.Loopless := hM
    exact (M.restrict_isRestriction _ c.property.subset_ground).loopless
  have hpal : (inverseZ Q M).coeff 1 = (inverseZ Q M).coeff (rankNat M - 1) := by
    have h := congrArg (fun g : Polynomial ℤ => g.coeff 1) (inverseZ_palindromic Q hQ M hM)
    rw [coeff_reverseAt, if_pos (by omega)] at h
    exact h.symm
  let A := (Icc o b).filter (fun c => r c = 1)
  have heq : (inverseZ Q M).coeff (rankNat M - 1) =
      ∑ a ∈ A, (-1 : ℤ) ^ (r b - 1) * mu ℤ a b := by
    simp_rw [← change_mu Polynomial.C] at form
    change inverseZ Q M = (-1 : Polynomial ℤ) ^ rankNat M *
      ∑ c ∈ Icc o b, ((-1 : Polynomial ℤ) ^ r c * Q (M.restrict (c.val : Set (Fin n)))) *
        (C (mu ℤ c b) * X ^ (r b - r c)) at form
    rw [form, show (-1 : Polynomial ℤ) ^ rankNat M = C ((-1 : ℤ) ^ rankNat M) by simp [map_pow],
      coeff_C_mul, finsetSum_coeff, mul_sum]
    have hsub : (∑ c ∈ A, (-1 : ℤ) ^ rankNat M *
        (((-1 : Polynomial ℤ) ^ r c * Q (M.restrict (c.val : Set (Fin n)))) *
          (C (mu ℤ c b) * X ^ (r b - r c))).coeff (rankNat M - 1)) =
        ∑ c ∈ Icc o b, (-1 : ℤ) ^ rankNat M *
        (((-1 : Polynomial ℤ) ^ r c * Q (M.restrict (c.val : Set (Fin n)))) *
          (C (mu ℤ c b) * X ^ (r b - r c))).coeff (rankNat M - 1) := by
      refine sum_subset (filter_subset _ _) fun c hc hcA => ?_
      have hrc : r c ≠ 1 := fun e => hcA (mem_filter.mpr ⟨hc, e⟩)
      suffices h0 : (((-1 : Polynomial ℤ) ^ r c * Q (M.restrict (c.val : Set (Fin n)))) *
          (C (mu ℤ c b) * X ^ (r b - r c))).coeff (rankNat M - 1) = 0 by rw [h0, mul_zero]
      by_cases hrc0 : r c = 0
      · rw [show ((-1 : Polynomial ℤ) ^ r c * Q (M.restrict (c.val : Set (Fin n)))) *
            (C (mu ℤ c b) * X ^ (r b - r c)) =
            (C (mu ℤ c b) * ((-1 : Polynomial ℤ) ^ r c * Q (M.restrict (c.val : Set (Fin n))))) *
            X ^ (r b - r c) by ring, coeff_mul_X_pow', if_neg (by omega)]
      · let R := M.restrict (c.val : Set (Fin n))
        have hqdeg : 2 * (Q R).natDegree < r c := (hQ R (hlp c)).2.1 (by change 0 < r c; omega)
        have hcb : r c ≤ r b := strict.monotone (up c)
        have hdeg : (((-1 : Polynomial ℤ) ^ r c * Q R) * (C (mu ℤ c b) * X ^ (r b - r c))).natDegree < rankNat M - 1 := by
          have hm1 := natDegree_C_mul_le ((-1 : ℤ) ^ r c) (Q R)
          simp only [map_pow, map_neg, map_one] at hm1
          have hm2 := natDegree_C_mul_X_pow_le (mu ℤ c b) (r b - r c)
          have hm3 : (((-1 : Polynomial ℤ) ^ r c * Q R) * (C (mu ℤ c b) * X ^ (r b - r c))).natDegree ≤
              ((-1 : Polynomial ℤ) ^ r c * Q R).natDegree + (C (mu ℤ c b) * X ^ (r b - r c)).natDegree :=
            natDegree_mul_le
          omega
        exact coeff_eq_zero_of_natDegree_lt hdeg
    rw [← hsub]
    refine sum_congr rfl fun a ha => ?_
    have hra : r a = 1 := (mem_filter.mp ha).2
    have hq1 : Q (M.restrict (a.val : Set (Fin n))) = 1 := inverseKL_of_rank_one hQ (hlp a) hra
    rw [hra, hq1, pow_one, mul_one, ← rb]
    simp only [neg_one_mul, coeff_neg, coeff_C_mul, coeff_X_pow_self, mul_one]
    have hrb : r b = (r b - 1) + 1 := by omega
    conv_lhs => rw [hrb, pow_succ]
    ring
  rw [hpal, heq]
  have hA_nonempty : A.Nonempty := by
    have h2 := two_flat_successors M o b (up o) (by change r o + 2 ≤ r b; omega)
    have hcard : 2 ≤ A.card := by simpa only [A, r, ro, zero_add] using h2
    exact card_pos.mp (by omega)
  refine sum_pos (fun a ha => ?_) hA_nonempty
  have hra : r a = 1 := (mem_filter.mp ha).2
  have hpos := mu_sign_pos M hM a b (up a)
  change 0 < (-1 : ℤ) ^ (r b - r a) * mu ℤ a b at hpos
  rwa [hra] at hpos

private lemma inverseZ_coeff_two_pos (Q : FiniteMatroid n → Polynomial ℤ) (hQ : IsInverseKLFamily Q)
    (M : FiniteMatroid n) (hM : M.Loopless) (hr : 5 ≤ rankNat M) :
    0 < (inverseZ Q M).coeff 2 := by
  let P := {F : Finset (Fin n) // M.IsFlat (F : Set (Fin n))}
  let r (c : P) := (M.eRk (c.val : Set (Fin n))).toNat
  obtain ⟨o, b, ho, hb, low, up, strict, _, _, form⟩ := family_flat_formula Q hQ M hM
  change StrictMono r at strict
  have ro : r o = 0 := by simp [r, ho]
  have rb : r b = rankNat M := by simp [r, hb, rankNat]
  have hlp (c : P) : (M.restrict (c.val : Set (Fin n))).Loopless := by
    have : M.Loopless := hM
    exact (M.restrict_isRestriction _ c.property.subset_ground).loopless
  have hpal : (inverseZ Q M).coeff 2 = (inverseZ Q M).coeff (rankNat M - 2) := by
    have h := congrArg (fun g : Polynomial ℤ => g.coeff 2) (inverseZ_palindromic Q hQ M hM)
    rw [coeff_reverseAt, if_pos (by omega)] at h
    exact h.symm
  let F2 := (Icc o b).filter (fun c => r c = 2)
  let F3 := (Icc o b).filter (fun c => r c = 3)
  have hdisj : Disjoint F2 F3 := by
    rw [disjoint_left]
    intro c h2 h3
    have := (mem_filter.mp h2).2
    have := (mem_filter.mp h3).2
    omega
  have heq : (inverseZ Q M).coeff (rankNat M - 2) =
      (∑ c ∈ F2, (Q (M.restrict (c.val : Set (Fin n)))).coeff 0 * ((-1 : ℤ) ^ (r b - 2) * mu ℤ c b)) +
      (∑ c ∈ F3, (Q (M.restrict (c.val : Set (Fin n)))).coeff 1 * ((-1 : ℤ) ^ (r b - 3) * mu ℤ c b)) := by
    simp_rw [← change_mu Polynomial.C] at form
    change inverseZ Q M = (-1 : Polynomial ℤ) ^ rankNat M *
      ∑ c ∈ Icc o b, ((-1 : Polynomial ℤ) ^ r c * Q (M.restrict (c.val : Set (Fin n)))) *
        (C (mu ℤ c b) * X ^ (r b - r c)) at form
    rw [form, show (-1 : Polynomial ℤ) ^ rankNat M = C ((-1 : ℤ) ^ rankNat M) by simp [map_pow],
      coeff_C_mul, finsetSum_coeff, mul_sum]
    have hsub : (∑ c ∈ F2 ∪ F3, (-1 : ℤ) ^ rankNat M *
        (((-1 : Polynomial ℤ) ^ r c * Q (M.restrict (c.val : Set (Fin n)))) *
          (C (mu ℤ c b) * X ^ (r b - r c))).coeff (rankNat M - 2)) =
        ∑ c ∈ Icc o b, (-1 : ℤ) ^ rankNat M *
        (((-1 : Polynomial ℤ) ^ r c * Q (M.restrict (c.val : Set (Fin n)))) *
          (C (mu ℤ c b) * X ^ (r b - r c))).coeff (rankNat M - 2) := by
      refine sum_subset ?_ ?_
      · intro c hc
        rcases mem_union.mp hc with h2 | h3
        · exact (mem_filter.mp h2).1
        · exact (mem_filter.mp h3).1
      · intro c hc hnot
        have hne2 : r c ≠ 2 := fun e => hnot (mem_union_left _ (mem_filter.mpr ⟨hc, e⟩))
        have hne3 : r c ≠ 3 := fun e => hnot (mem_union_right _ (mem_filter.mpr ⟨hc, e⟩))
        suffices h0 : (((-1 : Polynomial ℤ) ^ r c * Q (M.restrict (c.val : Set (Fin n)))) *
            (C (mu ℤ c b) * X ^ (r b - r c))).coeff (rankNat M - 2) = 0 by rw [h0, mul_zero]
        by_cases hlt2 : r c < 2
        · rw [show ((-1 : Polynomial ℤ) ^ r c * Q (M.restrict (c.val : Set (Fin n)))) *
              (C (mu ℤ c b) * X ^ (r b - r c)) =
              (C (mu ℤ c b) * ((-1 : Polynomial ℤ) ^ r c * Q (M.restrict (c.val : Set (Fin n))))) *
              X ^ (r b - r c) by ring, coeff_mul_X_pow', if_neg (by omega)]
        · have hge4 : 4 ≤ r c := by omega
          let R := M.restrict (c.val : Set (Fin n))
          have hqdeg : 2 * (Q R).natDegree < r c := (hQ R (hlp c)).2.1 (by change 0 < r c; omega)
          have hcb : r c ≤ r b := strict.monotone (up c)
          have hdeg : (((-1 : Polynomial ℤ) ^ r c * Q R) * (C (mu ℤ c b) * X ^ (r b - r c))).natDegree < rankNat M - 2 := by
            have hm1 := natDegree_C_mul_le ((-1 : ℤ) ^ r c) (Q R)
            simp only [map_pow, map_neg, map_one] at hm1
            have hm2 := natDegree_C_mul_X_pow_le (mu ℤ c b) (r b - r c)
            have hm3 : (((-1 : Polynomial ℤ) ^ r c * Q R) * (C (mu ℤ c b) * X ^ (r b - r c))).natDegree ≤
                ((-1 : Polynomial ℤ) ^ r c * Q R).natDegree + (C (mu ℤ c b) * X ^ (r b - r c)).natDegree :=
              natDegree_mul_le
            omega
          exact coeff_eq_zero_of_natDegree_lt hdeg
    rw [← hsub, sum_union hdisj]
    congr 1
    · refine sum_congr rfl fun c hc => ?_
      have hrc : r c = 2 := (mem_filter.mp hc).2
      rw [hrc, ← rb,
        show ((-1 : Polynomial ℤ) ^ 2 * Q (M.restrict (c.val : Set (Fin n)))) *
          (C (mu ℤ c b) * X ^ (r b - 2)) =
          (C (mu ℤ c b) * Q (M.restrict (c.val : Set (Fin n)))) * X ^ (r b - 2) by ring,
        coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, coeff_C_mul]
      have hrb : r b = (r b - 2) + 2 := by omega
      conv_lhs => rw [hrb, pow_add]
      ring
    · refine sum_congr rfl fun c hc => ?_
      have hrc : r c = 3 := (mem_filter.mp hc).2
      rw [hrc, ← rb,
        show ((-1 : Polynomial ℤ) ^ 3 * Q (M.restrict (c.val : Set (Fin n)))) *
          (C (mu ℤ c b) * X ^ (r b - 3)) =
          (-(C (mu ℤ c b) * Q (M.restrict (c.val : Set (Fin n))))) * X ^ (r b - 3) by ring,
        coeff_mul_X_pow', if_pos (by omega), show r b - 2 - (r b - 3) = 1 by omega,
        coeff_neg, coeff_C_mul]
      have hrb : r b = (r b - 3) + 3 := by omega
      conv_lhs => rw [hrb, pow_add]
      ring
  rw [hpal, heq]
  have hF2_nonempty : F2.Nonempty := by
    have ha2 := two_flat_successors M o b (up o) (by change r o + 2 ≤ r b; omega)
    have hA_ne : ((Icc o b).filter (fun c => r c = 1)).Nonempty :=
      card_pos.mp (by simpa only [r, ro, zero_add] using (lt_of_lt_of_le (by decide : 0 < 2) ha2))
    obtain ⟨a, ha⟩ := hA_ne
    have hra : r a = 1 := (mem_filter.mp ha).2
    have hb2 := two_flat_successors M a b (up a) (by change r a + 2 ≤ r b; omega)
    have hB_ne : ((Icc a b).filter (fun c => r c = 2)).Nonempty :=
      card_pos.mp (by simpa only [r, hra] using (lt_of_lt_of_le (by decide : 0 < 2) hb2))
    obtain ⟨c, hc⟩ := hB_ne
    exact ⟨c, mem_filter.mpr ⟨mem_Icc.mpr ⟨low c, up c⟩, (mem_filter.mp hc).2⟩⟩
  have hsum2_pos :
      0 < ∑ c ∈ F2, (Q (M.restrict (c.val : Set (Fin n)))).coeff 0 * ((-1 : ℤ) ^ (r b - 2) * mu ℤ c b) := by
    refine sum_pos (fun c hc => ?_) hF2_nonempty
    have hrc : r c = 2 := (mem_filter.mp hc).2
    have hqpos : 0 < (Q (M.restrict (c.val : Set (Fin n)))).coeff 0 :=
      Q_coeff_zero_rank_two Q hQ (M.restrict (c.val : Set (Fin n))) (hlp c) hrc
    have hmupos := mu_sign_pos M hM c b (up c)
    change 0 < (-1 : ℤ) ^ (r b - r c) * mu ℤ c b at hmupos
    rw [hrc] at hmupos
    exact mul_pos hqpos hmupos
  have hsum3_nn :
      0 ≤ ∑ c ∈ F3, (Q (M.restrict (c.val : Set (Fin n)))).coeff 1 * ((-1 : ℤ) ^ (r b - 3) * mu ℤ c b) := by
    refine sum_nonneg fun c hc => ?_
    have hrc : r c = 3 := (mem_filter.mp hc).2
    have hqnn : 0 ≤ (Q (M.restrict (c.val : Set (Fin n)))).coeff 1 :=
      Q_coeff_one_rank_three_nonneg Q hQ (M.restrict (c.val : Set (Fin n))) (hlp c) hrc
    have hmupos := mu_sign_pos M hM c b (up c)
    change 0 < (-1 : ℤ) ^ (r b - r c) * mu ℤ c b at hmupos
    rw [hrc] at hmupos
    exact mul_nonneg hqnn (le_of_lt hmupos)
  omega

end PositivityLowDegrees

theorem main : H1 → H2 → OMA.R_arxiv_2507_01332_R1_H2_R1.H3 := by
  intro h1 h2 n Q hQ M hM hr i j hij h2j hi
  by_cases hj1 : j = 1
  · subst hj1
    exact ne_of_gt (inverseZ_coeff_one_pos Q hQ M hM (by omega))
  · by_cases hj2 : j = 2
    · subst hj2
      exact ne_of_gt (inverseZ_coeff_two_pos Q hQ M hM hr)
    · by_cases hj3 : j = 3
      · subst hj3
        exact h1 n Q hQ M hM (by omega)
      · exact h2 n Q hQ M hM (by omega) i j hij (by omega) h2j hi

end OMA.R_arxiv_2507_01332_R1_H2_R1_H3_R1
