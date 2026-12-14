import OMAStatements.S_mo_194805
import Mathlib
-- Shorter proof of mo-194805. Credit: @AssamTx

open Polynomial OMA.S_mo_194805
open scoped ENNReal

namespace OMA

def mo194805SwapPairs {K : Type} [Semiring K] (b : Bool) (p : Five K) : Five K :=
  if b then ⟨p.x₅, p.x₆, p.x₃, p.x₁, p.x₂⟩ else p

def mo194805SwapLast {K : Type} [Semiring K] (b : Bool) (p : Five K) : Five K :=
  if b then { p with x₅ := p.x₆, x₆ := p.x₅ } else p

noncomputable def mo194805Patch {K : Type} [Field K] (c : Polynomial K) (p : Five K) : Five K :=
  { p with x₅ := p.x₅ - p.x₂ + c }

noncomputable def mo194805Unpatch {K : Type} [Field K] (c : Polynomial K) (p : Five K) : Five K :=
  { p with x₅ := p.x₅ + p.x₂ - c }

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_194805.main := by
  intro K _ _ γ hγ n
  classical
  let r := ENNReal.ofReal ((Fintype.card K : ℝ) ^ (-γ))
  have hq : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast (Fintype.one_lt_card (α := K)).le
  have hr : r ≤ 1 := by
    simpa [r] using ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos hq (neg_nonpos.mpr hγ.le))
  let P (q : Five K) : Prop := q.nonzero ∧ q.x₁ + q.x₂ + q.x₃ = n ∧ q.x₁ + q.x₂ = q.x₅ + q.x₆
  have hpair (b : Bool) (p : Source n) : P (mo194805SwapPairs b p.val) := by
    rcases p with ⟨p, ⟨h₁, h₂, h₃, h₅, h₆⟩, hn, hb⟩
    cases b
    · exact ⟨⟨h₁, h₂, h₃, h₅, h₆⟩, hn, hb⟩
    · exact ⟨⟨h₅, h₆, h₃, h₁, h₂⟩, by simpa [mo194805SwapPairs, ← hb] using hn, hb.symm⟩
  have hlast (b : Bool) (p : Source n) : P (mo194805SwapLast b p.val) := by
    rcases p with ⟨p, ⟨h₁, h₂, h₃, h₅, h₆⟩, hn, hb⟩
    cases b
    · exact ⟨⟨h₁, h₂, h₃, h₅, h₆⟩, hn, hb⟩
    · exact ⟨⟨h₁, h₂, h₃, h₆, h₅⟩, hn, by simpa [mo194805SwapLast, add_comm] using hb⟩
  have horient (p : Source n) :
      ∃ a b : Bool, let z := mo194805SwapLast b (mo194805SwapPairs a p.val)
        z.x₂.natDegree ≤ z.x₅.natDegree := by
    by_cases hp : p.val.x₂.natDegree ≤ max p.val.x₅.natDegree p.val.x₆.natDegree
    · by_cases h : p.val.x₅.natDegree ≤ p.val.x₆.natDegree
      · exact ⟨false, true, by simpa [mo194805SwapPairs, mo194805SwapLast, max_eq_right h] using hp⟩
      · have hm := max_eq_left (le_of_not_ge h)
        exact ⟨false, false, by simpa [mo194805SwapPairs, mo194805SwapLast, hm] using hp⟩
    · refine ⟨true, true, ?_⟩
      exact le_of_lt (lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge hp))
  choose a b hab using horient
  let z (p : Source n) : Five K := mo194805SwapLast (b p) (mo194805SwapPairs (a p) p.val)
  let c (p : Source n) : Polynomial K := if (z p).x₅ - (z p).x₂ + 1 = 0 then X else 1
  have hc (p : Source n) : c p ≠ 0 ∧ (c p).natDegree ≤ 1 ∧
      (mo194805Patch (c p) (z p)).x₅ ≠ 0 := by
    dsimp only [c, mo194805Patch]
    split_ifs with h
    · refine ⟨X_ne_zero, by simp, ?_⟩
      have hz : (z p).x₅ - (z p).x₂ = -1 := by linear_combination h
      rw [hz, neg_add_eq_sub]
      apply sub_ne_zero.mpr
      intro he
      have hn := congrArg natDegree he
      simp at hn
    · exact ⟨one_ne_zero, by simp, h⟩
  let F (p : Source n) : (Bool × Bool) × Target n :=
    let hz := hlast (b p) ⟨mo194805SwapPairs (a p) p.val, hpair (a p) p⟩
    let hd := hc p
    ((a p, b p), ⟨(mo194805Patch (c p) (z p), c p),
      ⟨hz.1.1, hz.1.2.1, hz.1.2.2.1, hd.2.2, hz.1.2.2.2.2⟩,
      hd.1, hz.2.1, by
        change (z p).x₁ + c p = (z p).x₅ - (z p).x₂ + c p + (z p).x₆
        have hb' : (z p).x₁ + (z p).x₂ = (z p).x₅ + (z p).x₆ := hz.2.2
        linear_combination hb'⟩)
  let recover (t : (Bool × Bool) × Target n) : Five K :=
    mo194805SwapPairs t.1.1 (mo194805SwapLast t.1.2
      (mo194805Unpatch t.2.val.2 t.2.val.1))
  have hunpatch (d : Polynomial K) (p : Five K) :
      mo194805Unpatch d (mo194805Patch d p) = p := by
    cases p
    simp [mo194805Unpatch, mo194805Patch]
    abel
  have hswapLast (j : Bool) (p : Five K) :
      mo194805SwapLast j (mo194805SwapLast j p) = p := by cases j <;> cases p <;> rfl
  have hswapPairs (j : Bool) (p : Five K) :
      mo194805SwapPairs j (mo194805SwapPairs j p) = p := by cases j <;> cases p <;> rfl
  have hrecover (p : Source n) : recover (F p) = p.val := by
    simp [recover, F, z, hunpatch, hswapLast, hswapPairs]
  have hinj : Function.Injective F := by
    intro p q hpq
    apply Subtype.ext
    rw [← hrecover p, ← hrecover q, hpq]
  have hdegree (p : Source n) :
      (F p).2.val.1.totalDegree + (F p).2.val.2.natDegree ≤ p.val.totalDegree + 2 := by
    have hsame : (z p).totalDegree = p.val.totalDegree := by
      unfold z
      cases a p <;> cases b p <;>
        simp only [mo194805SwapPairs, mo194805SwapLast, Bool.false_eq_true, ↓reduceIte,
          Five.totalDegree] <;> omega
    have hdist : ((z p).x₅ - (z p).x₂).natDegree ≤ (z p).x₅.natDegree :=
      (natDegree_sub_le _ _).trans (max_le le_rfl (hab p))
    have hchange : ((z p).x₅ - (z p).x₂ + c p).natDegree ≤ (z p).x₅.natDegree + 1 :=
      natDegree_add_le_of_degree_le (hdist.trans (Nat.le_succ _))
        ((hc p).2.1.trans (by omega))
    change (mo194805Patch (c p) (z p)).totalDegree + (c p).natDegree ≤ p.val.totalDegree + 2
    rw [← hsame]
    unfold Five.totalDegree
    dsimp only [mo194805Patch]
    have hc' := (hc p).2.1
    omega
  change r ^ 2 * (∑' p : Source n, r ^ p.val.totalDegree) ≤
    4 * (∑' p : Target n, r ^ (p.val.1.totalDegree + p.val.2.natDegree))
  let weight (t : Target n) := r ^ (t.val.1.totalDegree + t.val.2.natDegree)
  rw [← ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' p : Source n, weight (F p).2 := by
      apply ENNReal.tsum_le_tsum
      intro p
      rw [← pow_add, add_comm 2]
      exact pow_le_pow_right_of_le_one' hr (hdegree p)
    _ ≤ ∑' t : (Bool × Bool) × Target n, weight t.2 :=
      ENNReal.tsum_comp_le_tsum_of_injective hinj _
    _ = _ := by
      rw [ENNReal.tsum_prod']
      change (∑' _ : Bool × Bool, ∑' t : Target n, weight t) = 4 * ∑' t : Target n, weight t
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod]
      norm_num [nsmul_eq_mul]
