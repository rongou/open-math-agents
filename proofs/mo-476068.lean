import OMAStatements.S_mo_476068
import Mathlib

-- Problem: mo-476068
-- Upstream: https://mathoverflow.net/questions/476068
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_476068

lemma quotientZero {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (p : Submodule R M) : Module.length R (M ⧸ p) = 0 ↔ p = ⊤ := by
  rw [Module.length_eq_zero_iff, Submodule.Quotient.subsingleton_iff]

lemma lengthRestrict (k R M : Type*) [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] :
    Module.length R M ≤ Module.length k M := by
  rw [← WithBot.coe_le_coe, Module.coe_length, Module.coe_length]
  exact Order.krullDim_le_of_orderEmbedding (Submodule.restrictScalarsEmbedding k R M)

lemma sumRigid {X : Type*} [DecidableEq X] (S : Finset X) (f : X → ℕ∞)
    (p : X) (hp : p ∈ S) (hn : f p ≠ 0) (hs : ∑ x ∈ S, f x ≤ 1) :
    f p = 1 ∧ ∀ x ∈ S, x ≠ p → f x = 0 := by
  have h1 : f p = 1 := le_antisymm
    ((Finset.single_le_sum (f := f) (fun _ _ => zero_le) hp).trans hs)
    (Order.one_le_iff_ne_zero.mpr hn)
  refine ⟨h1, ?_⟩
  have h2 := Finset.sum_erase_add S f hp
  rw [h1] at h2
  have h3 : (∑ x ∈ S.erase p, f x) + 1 ≤ 0 + 1 := by
    rw [h2, zero_add]
    exact hs
  have h4 := (ENat.add_le_add_iff_right (k := 1) (by simp)).mp h3
  intro x hx hxp
  exact le_antisymm
    ((Finset.single_le_sum (f := f) (fun _ _ => zero_le)
      (Finset.mem_erase.mpr ⟨hxp, hx⟩)).trans h4) (zero_le)

lemma maximalStep {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (p q : Submodule R M) (hp : Module.length R (M ⧸ p) = 1) (h : p ≤ q) :
    q = p ∨ q = ⊤ := by
  let : IsSimpleModule R (M ⧸ p) := Module.length_eq_one_iff.mp hp
  have hh := Submodule.comap_map_mkQ p q
  rw [sup_eq_right.mpr h] at hh
  rcases eq_bot_or_eq_top (q.map p.mkQ) with hb | ht
  · left
    rw [hb, Submodule.comap_bot, Submodule.ker_mkQ] at hh
    exact hh.symm
  · right
    rw [ht, Submodule.comap_top] at hh
    exact hh.symm

end OMA.Aux_mo_476068

open OMA.Aux_mo_476068 in
theorem OMA.solution : type_of% @OMA.S_mo_476068.main := by
  classical
  intro k _ X _ P O _ _ FNext _ _ _ _ Fn PullFn _ _ α S
    hflag_supp hflag_len hflag_P hcoker_supp hnot_surj
    H0Pull H1Pull H0Next H1Next H0Coker _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    H0α H0q δ H1α hH0α_inj hex1 hex2 hex3 hH1α_surj ecoker hχ
  have hd1 := H0q.finrank_range_add_finrank_ker
  have hd2 := δ.finrank_range_add_finrank_ker
  have hd3 := H1α.finrank_range_add_finrank_ker
  rw [LinearMap.exact_iff.mp hex1, LinearMap.finrank_range_of_inj hH0α_inj] at hd1
  rw [LinearMap.exact_iff.mp hex2] at hd2
  rw [LinearMap.exact_iff.mp hex3, LinearMap.range_eq_top.mpr hH1α_surj, finrank_top] at hd3
  unfold OMA.S_mo_476068.eulerChar at hχ
  have hdim : Module.finrank k H0Coker = 1 := by omega
  have hCk : Module.length k (∀ x : S, FNext x.1 ⧸ LinearMap.range (α x.1)) = 1 := by
    rw [← ecoker.length_eq, Module.length_eq_finrank, hdim]
    rfl
  rw [Module.length_pi_of_fintype] at hCk
  let fc : X → ℕ∞ := fun x => Module.length (O x) (FNext x ⧸ LinearMap.range (α x))
  have hb : ∑ x ∈ S, fc x ≤ 1 := by
    rw [Finset.sum_subtype S (fun _ => Iff.rfl)]
    rw [← hCk]
    exact Finset.sum_le_sum (fun x _ => lengthRestrict k (O x.1) _)
  obtain ⟨Q, hQP, hnQ⟩ := hnot_surj
  have hQS : Q ∈ S := by
    by_contra hn
    exact hnQ (hcoker_supp Q hn)
  have hnQc : fc Q ≠ 0 := by
    intro hz
    exact hnQ (LinearMap.range_eq_top.mp ((quotientZero _).mp hz))
  obtain ⟨hQl, hothers⟩ := sumRigid S fc Q hQS hnQc hb
  have hsurj : ∀ x : X, x ≠ Q → Function.Surjective (α x) := by
    intro x hx
    by_cases hxs : x ∈ S
    · exact LinearMap.range_eq_top.mp ((quotientZero _).mp (hothers x hxs hx))
    · exact hcoker_supp x hxs
  have hsumc : OMA.S_mo_476068.totalStalkLength O
      (fun x => FNext x ⧸ LinearMap.range (α x)) S = 1 := by
    change ∑ x ∈ S, fc x = 1
    rw [Finset.sum_eq_single Q hothers (fun h => (h hQS).elim), hQl]
  have hPS : P ∈ S := by
    by_contra hn
    exact hflag_P (hflag_supp P hn)
  let ff : X → ℕ∞ := fun x => Module.length (O x) (FNext x ⧸ Fn x)
  have hnf : ff P ≠ 0 := fun h => hflag_P ((quotientZero _).mp h)
  have hfb : ∑ x ∈ S, ff x ≤ 1 := hflag_len.le
  obtain ⟨hPl, hfothers⟩ := sumRigid S ff P hPS hnf hfb
  have hFn : ∀ x : X, x ≠ P → Fn x = ⊤ := by
    intro x hx
    by_cases hxs : x ∈ S
    · exact (quotientZero _).mp (hfothers x hxs hx)
    · exact hflag_supp x hxs
  have hPs : Function.Surjective (α P) := hsurj P (Ne.symm hQP)
  refine ⟨⟨hsumc, hdim⟩, ⟨hPs, ?_⟩, ⟨?_ , ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro Q' _ hn
    have he : Q' = Q := by
      by_contra hne
      exact hn (hsurj Q' hne)
    subst Q'
    exact ⟨hQl, hsurj⟩
  · intro G hG
    rcases maximalStep (Fn P) (G P) hPl (hG P) with he | he
    · left
      intro x
      by_cases hx : x = P
      · subst x
        exact he
      · rw [hFn x hx]
        exact top_unique (hFn x hx ▸ hG x)
    · right
      intro x
      by_cases hx : x = P
      · subst x
        exact he
      · exact top_unique (hFn x hx ▸ hG x)
  · intro x
    by_cases hx : x = P
    · subst x
      rw [LinearMap.range_eq_top.mpr hPs, sup_top_eq]
    · rw [hFn x hx, top_sup_eq]
  · intro hz
    have hr : LinearMap.range (α P) = ⊤ := LinearMap.range_eq_top.mpr hPs
    rw [hz, LinearMap.range_zero] at hr
    exact hflag_P (top_unique (hr ▸ bot_le))
  · intro hz
    have hr : LinearMap.range (α P) = ⊤ := LinearMap.range_eq_top.mpr hPs
    rw [hz P, LinearMap.range_zero] at hr
    exact hflag_P (top_unique (hr ▸ bot_le))
  · intro s hs h
    exact hs (hH0α_inj (h.trans H0α.map_zero.symm))
  · intro σPull s0 hinj hzero hs0 m
    induction m with
    | zero => exact hs0
    | succ m ih =>
      intro h
      have hh := hH0α_inj (h.trans H0α.map_zero.symm)
      exact ih (hinj (hh.trans hzero.symm))
