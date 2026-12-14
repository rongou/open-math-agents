import OMAReductions.R_Erdos835_erdos_835_variants_johnson_R3
open Finset Multiset

/-!
A split polynomial `X^p + g` over `ZMod p` with `2 * deg g < p` and `g' ≠ 0` has distinct roots.

Idea. Let `M` be its multiset of roots (all in `ZMod p`) and `k` the number of distinct ones.
* Every root `x` satisfies `x^p = x`, so `x` is a root of `X + g`. If `X + g ≠ 0`, then `k ≤ deg g`.
* The derivative of `X^p + g` is `g'` (characteristic `p`). A root of multiplicity `m` is a root of `g'`
  of multiplicity at least `m - 1`, so `p - k ≤ deg g' ≤ deg g - 1`.
* Together `p ≤ 2 deg g - 1 < p`, impossible. Hence `g = -X`, the polynomial is `X^p - X`, and every
  element of `ZMod p` is a root: the `p` roots are distinct.
-/

open Finset Polynomial

namespace OMA.S835j

/-- The excess multiplicity of the roots of `F` is bounded by the degree of its derivative. -/
lemma card_sub_dedup_le {K : Type*} [Field K] [DecidableEq K] (F : K[X])
    (hF' : derivative F ≠ 0) :
    card (F.roots - F.roots.dedup) ≤ (derivative F).natDegree := by
  have hle : F.roots - F.roots.dedup ≤ (derivative F).roots := by
    rw [le_iff_count]
    intro a
    rw [count_sub, count_dedup]
    split_ifs with ha
    · rw [count_roots, count_roots]
      exact rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero F a hF'
    · simp [count_eq_zero.2 ha]
  exact (card_le_card hle).trans (card_roots' _)

lemma nodup_of_gap (p : ℕ) [hp : Fact p.Prime] (h3 : 3 ≤ p) (M : Multiset (ZMod p))
    (hM : card M = p) (g : (ZMod p)[X]) (hg : 2 * g.natDegree < p)
    (hg' : derivative g ≠ 0) (hF : (M.map fun a => X - C a).prod = X ^ p + g) : M.Nodup := by
  set F := (M.map fun a => X - C a).prod with hFdef
  have hroots : F.roots = M := roots_multiset_prod_X_sub_C M
  have hFd : derivative F = derivative g := by
    rw [hF, derivative_add, derivative_X_pow]
    simp
  have hF0 : F ≠ 0 := fun h => hg' (by rw [← hFd, h, derivative_zero])
  have hdeg1 : 1 ≤ g.natDegree := by
    by_contra h
    push Not at h
    apply hg'
    rw [eq_C_of_natDegree_eq_zero (by omega : g.natDegree = 0), derivative_C]
  have hex : card (M - M.dedup) ≤ g.natDegree - 1 := by
    have := card_sub_dedup_le F (by rw [hFd]; exact hg')
    rw [hroots, hFd] at this
    exact this.trans (natDegree_derivative_le g)
  have hcard : card (M - M.dedup) = p - card M.dedup := by
    rw [card_sub (dedup_le M), hM]
  have hdle : card M.dedup ≤ p := (card_le_card (dedup_le M)).trans hM.le
  have hroot : ∀ x ∈ M, x + g.eval x = 0 := by
    intro x hx
    rw [← hroots, mem_roots hF0, IsRoot, hF, eval_add, eval_pow, eval_X, ZMod.pow_card] at hx
    exact hx
  -- it suffices to show that there are `p` distinct roots
  suffices hk : p ≤ card M.dedup by
    have heq : M.dedup = M :=
      eq_of_le_of_card_le (dedup_le M) (by rw [hM]; exact hk)
    exact dedup_eq_self.1 heq
  by_cases hXg : X + g = 0
  · have hgX : g = -X := eq_neg_of_add_eq_zero_right hXg
    have hall : ∀ x : ZMod p, x ∈ M := by
      intro x
      rw [← hroots, mem_roots hF0, IsRoot, hF, hgX, eval_add, eval_pow, eval_X, eval_neg, eval_X,
        ZMod.pow_card, add_neg_cancel]
    have huniv : M.toFinset = univ := eq_univ_of_forall fun x => by
      rw [mem_toFinset]; exact hall x
    have h1 : M.toFinset.card = p := by rw [huniv, card_univ, ZMod.card]
    rw [card_toFinset] at h1
    omega
  · exfalso
    have hsub : M.dedup ≤ (X + g).roots := by
      rw [le_iff_subset (nodup_dedup M)]
      intro x hx
      rw [mem_dedup] at hx
      rw [mem_roots hXg, IsRoot, eval_add, eval_X]
      exact hroot x hx
    have hk : card M.dedup ≤ g.natDegree := by
      refine (card_le_card hsub).trans ((card_roots' _).trans ?_)
      refine (natDegree_add_le _ _).trans ?_
      rw [natDegree_X]
      exact max_le hdeg1 le_rfl
    omega

end OMA.S835j

theorem OMA.solution : OMA.R_Erdos835_erdos_835_variants_johnson_R3.H2 := by
  intro p hp h3 n D hD f g hg hg' hprod
  haveI := Fact.mk hp
  have hM : (∏ a ∈ D, (X - C (f a))) = ((D.val.map f).map fun c => X - C c).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  have hnd := OMA.S835j.nodup_of_gap p h3 (D.val.map f) (by rw [Multiset.card_map]; exact hD) g
    hg hg' (hM ▸ hprod)
  intro x hx y hy hxy
  exact inj_on_of_nodup_map hnd x hx y hy hxy
