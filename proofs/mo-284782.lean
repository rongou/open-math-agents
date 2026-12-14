import OMAStatements.S_mo_284782
import Mathlib

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_284782.main := by
  rintro ⟨X, hInf, f, hf, hsub⟩
  have hpair : ∀ a : Set X, (f a).Nontrivial →
      ∃ p : X × X, p.1 ∈ f a ∧ p.2 ∈ f a ∧ p.1 ≠ p.2 := by
    rintro a ⟨x, hx, y, hy, hxy⟩
    exact ⟨(x, y), hx, hy, hxy⟩
  let g : Set X → (X × X) ⊕ Option X := fun a =>
    if h : (f a).Nontrivial then
      Sum.inl (hpair a h).choose
    else if hne : (f a).Nonempty then
      Sum.inr (some hne.choose)
    else
      Sum.inr none
  have hginj : Function.Injective g := by
    intro a b hab
    by_cases ha : (f a).Nontrivial <;> by_cases hb : (f b).Nontrivial
    · simp only [g, dif_pos ha, dif_pos hb, Sum.inl.injEq] at hab
      by_contra hne
      have hx1 : (hpair a ha).choose.1 ∈ f a ∩ f b :=
        ⟨(hpair a ha).choose_spec.1, hab ▸ (hpair b hb).choose_spec.1⟩
      have hx2 : (hpair a ha).choose.2 ∈ f a ∩ f b :=
        ⟨(hpair a ha).choose_spec.2.1, hab ▸ (hpair b hb).choose_spec.2.1⟩
      exact (hpair a ha).choose_spec.2.2 (hsub a b hne hx1 hx2)
    · simp only [g, dif_pos ha, dif_neg hb] at hab
      split_ifs at hab
    · simp only [g, dif_neg ha, dif_pos hb] at hab
      split_ifs at hab
    · have ha_sub : (f a).Subsingleton := Set.not_nontrivial_iff.mp ha
      have hb_sub : (f b).Subsingleton := Set.not_nontrivial_iff.mp hb
      simp only [g, dif_neg ha, dif_neg hb] at hab
      by_cases hnea : (f a).Nonempty <;> by_cases hneb : (f b).Nonempty
      · simp only [dif_pos hnea, dif_pos hneb, Sum.inr.injEq, Option.some.injEq] at hab
        have hfa : f a = {hnea.choose} := ha_sub.eq_singleton_of_mem hnea.choose_spec
        have hfb : f b = {hneb.choose} := hb_sub.eq_singleton_of_mem hneb.choose_spec
        exact hf (by rw [hfa, hfb, hab])
      · simp only [dif_pos hnea, dif_neg hneb, Sum.inr.injEq, reduceCtorEq] at hab
      · simp only [dif_neg hnea, dif_pos hneb, Sum.inr.injEq, reduceCtorEq] at hab
      · have hfa : f a = ∅ := Set.not_nonempty_iff_eq_empty.mp hnea
        have hfb : f b = ∅ := Set.not_nonempty_iff_eq_empty.mp hneb
        exact hf (by rw [hfa, hfb])
  have hle : Cardinal.mk (Set X) ≤ Cardinal.mk ((X × X) ⊕ Option X) :=
    Cardinal.mk_le_of_injective hginj
  have hinf : Cardinal.aleph0 ≤ Cardinal.mk X := Cardinal.aleph0_le_mk X
  have hmul : Cardinal.mk (X × X) = Cardinal.mk X := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self hinf]
  have hopt : Cardinal.mk (Option X) = Cardinal.mk X := by
    rw [Cardinal.mk_option, Cardinal.add_one_eq hinf]
  have hsum : Cardinal.mk ((X × X) ⊕ Option X) = Cardinal.mk X := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, hmul, hopt, Cardinal.add_eq_self hinf]
  rw [hsum] at hle
  exact not_le_of_gt (Cardinal.cantor (Cardinal.mk X)) (by simpa [Cardinal.mk_set] using hle)
