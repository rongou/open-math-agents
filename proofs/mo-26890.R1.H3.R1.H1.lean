import OMAReductions.R_mo_26890_R1_H3_R1
import Mathlib

open Finset
open scoped Classical

variable {n : ℕ} (p : Sym2 (Fin n) → Fin n × Fin n) (F : Finset (Sym2 (Fin n)))

private def cut (X : Finset (Fin n)) : ℕ :=
  (F.filter (fun i => ((p i).1 ∈ X) ≠ ((p i).2 ∈ X))).card

private def between (X Y : Finset (Fin n)) : ℕ :=
  (F.filter (fun i => ((p i).1 ∈ X ∧ (p i).2 ∈ Y) ∨ ((p i).1 ∈ Y ∧ (p i).2 ∈ X))).card

private lemma cut_compl (X : Finset (Fin n)) : cut p F Xᶜ = cut p F X := by
  unfold cut
  congr 1
  ext i
  simp only [mem_filter, mem_compl]
  constructor <;> rintro ⟨hi, h⟩ <;> exact ⟨hi, by tauto⟩

private lemma cut_singleton_eq_inc (hloop : ∀ i ∈ F, (p i).1 ≠ (p i).2) (x : Fin n) :
    cut p F {x} = (F.filter (fun i => (p i).1 = x ∨ (p i).2 = x)).card := by
  unfold cut
  congr 1
  ext i
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hi, h⟩
    refine ⟨hi, ?_⟩
    by_contra hne
    push Not at hne
    exact h (by simp [hne.1, hne.2])
  · rintro ⟨hi, h | h⟩
    · exact ⟨hi, fun he => hloop i hi (h.trans (Eq.mp he h).symm)⟩
    · exact ⟨hi, fun he => hloop i hi ((Eq.mpr he h).trans h.symm)⟩

private lemma cut_add_cut_submod (X Y : Finset (Fin n)) :
    cut p F (X ∪ Y) + cut p F (X ∩ Y) + 2 * between p F (X \ Y) (Y \ X) =
      cut p F X + cut p F Y := by
  unfold cut between
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1X : (p i).1 ∈ X <;> by_cases h1Y : (p i).1 ∈ Y <;>
    by_cases h2X : (p i).2 ∈ X <;> by_cases h2Y : (p i).2 ∈ Y <;>
    simp [h1X, h1Y, h2X, h2Y]

private lemma cut_add_cut_posimod (X Y : Finset (Fin n)) :
    cut p F (X \ Y) + cut p F (Y \ X) + 2 * between p F (X ∩ Y) (X ∪ Y)ᶜ =
      cut p F X + cut p F Y := by
  unfold cut between
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1X : (p i).1 ∈ X <;> by_cases h1Y : (p i).1 ∈ Y <;>
    by_cases h2X : (p i).2 ∈ X <;> by_cases h2Y : (p i).2 ∈ Y <;>
    simp [h1X, h1Y, h2X, h2Y]

private lemma cut_disjoint_union {X Y : Finset (Fin n)} (hdis : Disjoint X Y) :
    cut p F (X ∪ Y) + 2 * between p F X Y = cut p F X + cut p F Y := by
  have h := cut_add_cut_submod p F X Y
  have hinter : X ∩ Y = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdis
  have hXY : X \ Y = X := Finset.sdiff_eq_self_of_disjoint hdis
  have hYX : Y \ X = Y := Finset.sdiff_eq_self_of_disjoint hdis.symm
  have hempty : cut p F ∅ = 0 := by simp [cut]
  rw [hinter, hXY, hYX, hempty, add_zero] at h
  exact h

private lemma between_mono_right {X Y Z : Finset (Fin n)} (hYZ : Y ⊆ Z) :
    between p F X Y ≤ between p F X Z := by
  unfold between
  refine Finset.card_le_card fun i hi => ?_
  simp only [mem_filter] at hi ⊢
  rcases hi with ⟨hiF, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact ⟨hiF, Or.inl ⟨h1, hYZ h2⟩⟩
  · exact ⟨hiF, Or.inr ⟨hYZ h1, h2⟩⟩

private lemma between_mono_left {X Y Z : Finset (Fin n)} (hXY : X ⊆ Y) :
    between p F X Z ≤ between p F Y Z := by
  unfold between
  refine Finset.card_le_card fun i hi => ?_
  simp only [mem_filter] at hi ⊢
  rcases hi with ⟨hiF, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact ⟨hiF, Or.inl ⟨hXY h1, h2⟩⟩
  · exact ⟨hiF, Or.inr ⟨h1, hXY h2⟩⟩

private lemma between_disjoint_union_left {A B C : Finset (Fin n)} (hdis : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) :
    between p F (A ∪ B) C = between p F A C + between p F B C := by
  unfold between
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1A : (p i).1 ∈ A <;> by_cases h1B : (p i).1 ∈ B <;> by_cases h1C : (p i).1 ∈ C <;>
    by_cases h2A : (p i).2 ∈ A <;> by_cases h2B : (p i).2 ∈ B <;> by_cases h2C : (p i).2 ∈ C
  all_goals
    first
      | (exfalso; exact Finset.disjoint_left.mp hdis h1A h1B)
      | (exfalso; exact Finset.disjoint_left.mp hdis h2A h2B)
      | (exfalso; exact Finset.disjoint_left.mp hAC h1A h1C)
      | (exfalso; exact Finset.disjoint_left.mp hAC h2A h2C)
      | (exfalso; exact Finset.disjoint_left.mp hBC h1B h1C)
      | (exfalso; exact Finset.disjoint_left.mp hBC h2B h2C)
      | simp [h1A, h1B, h1C, h2A, h2B, h2C]

private lemma between_comm (X Y : Finset (Fin n)) : between p F X Y = between p F Y X := by
  unfold between
  congr 1; ext i; simp only [mem_filter]; tauto

private lemma between_compl_eq_cut (X : Finset (Fin n)) : between p F X Xᶜ = cut p F X := by
  unfold between cut
  congr 1; ext i; simp only [mem_filter, mem_compl]; tauto

private lemma split_cut_drop {e g : Sym2 (Fin n)} {x a b : Fin n}
    (heF : e ∈ F) (hgF : g ∈ F) (heg : e ≠ g)
    (he : p e = (a, x) ∨ p e = (x, a)) (hg : p g = (x, b) ∨ p g = (b, x))
    (X : Finset (Fin n)) (hx : x ∉ X) :
    ((if a = b then (F.erase g).erase e else F.erase g).filter (fun i =>
      ((Function.update p e (a, b) i).1 ∈ X) ≠ ((Function.update p e (a, b) i).2 ∈ X))).card +
      (if a ∈ X ∧ b ∈ X then 2 else 0) = cut p F X := by
  unfold cut
  rw [Finset.card_filter, Finset.card_filter]
  have he_erase : e ∈ F.erase g := Finset.mem_erase.mpr ⟨heg, heF⟩
  have hF_split : ∀ (f : Sym2 (Fin n) → ℕ),
      ∑ i ∈ F, f i = f g + f e + ∑ i ∈ (F.erase g).erase e, f i := fun f => by
    rw [← Finset.add_sum_erase F f hgF, ← Finset.add_sum_erase (F.erase g) f he_erase, add_assoc]
  have hother : ∀ i ∈ (F.erase g).erase e,
      (if ((Function.update p e (a, b) i).1 ∈ X) ≠ ((Function.update p e (a, b) i).2 ∈ X) then 1 else 0) =
      (if ((p i).1 ∈ X) ≠ ((p i).2 ∈ X) then 1 else 0) := by
    intro i hi
    have hie : i ≠ e := (Finset.mem_erase.mp hi).1
    rw [Function.update_of_ne hie]
  have he_old : (if ((p e).1 ∈ X) ≠ ((p e).2 ∈ X) then 1 else 0) = if a ∈ X then 1 else 0 := by
    rcases he with h | h <;> simp [h, hx]
  have hg_old : (if ((p g).1 ∈ X) ≠ ((p g).2 ∈ X) then 1 else 0) = if b ∈ X then 1 else 0 := by
    rcases hg with h | h <;> simp [h, hx]
  rw [hF_split, he_old, hg_old]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, Finset.sum_congr rfl hother]
    by_cases haX : a ∈ X <;> simp [haX] <;> omega
  · rw [if_neg hab, ← Finset.add_sum_erase (F.erase g) _ he_erase, Function.update_self,
      Finset.sum_congr rfl hother]
    by_cases haX : a ∈ X <;> by_cases hbX : b ∈ X <;> simp [haX, hbX] <;> omega

private lemma split_cut_compl (e g : Sym2 (Fin n)) (a b : Fin n) (X : Finset (Fin n)) :
    ((if a = b then (F.erase g).erase e else F.erase g).filter (fun i =>
      ((Function.update p e (a, b) i).1 ∈ Xᶜ) ≠ ((Function.update p e (a, b) i).2 ∈ Xᶜ))).card =
    ((if a = b then (F.erase g).erase e else F.erase g).filter (fun i =>
      ((Function.update p e (a, b) i).1 ∈ X) ≠ ((Function.update p e (a, b) i).2 ∈ X))).card := by
  congr 1; ext i; simp only [mem_filter, mem_compl]; tauto

theorem OMA.solution : OMA.R_mo_26890_R1_H3_R1.H1 := by
  classical
  intro k n hk p F hloop hconn f₁ f₂ x hdeg
  have hcutx : k + 2 ≤ cut p F {x} := by
    rwa [cut_singleton_eq_inc p F hloop x]
  let inc := F.filter (fun i => (p i).1 = x ∨ (p i).2 = x)
  change k + 2 ≤ inc.card at hdeg
  let I := (inc.erase f₁).erase f₂
  have hIsub : I ⊆ inc := (Finset.erase_subset f₂ _).trans (Finset.erase_subset f₁ _)
  have hIcard : inc.card ≤ I.card + 2 := by
    have h1 : inc.card ≤ (inc.erase f₁).card + 1 := by
      by_cases hf : f₁ ∈ inc
      · rw [Finset.card_erase_of_mem hf]; have := Finset.card_pos.mpr ⟨f₁, hf⟩; omega
      · rw [Finset.erase_eq_of_notMem hf]; omega
    have h2 : (inc.erase f₁).card ≤ I.card + 1 := by
      by_cases hf : f₂ ∈ inc.erase f₁
      · rw [show I = (inc.erase f₁).erase f₂ from rfl, Finset.card_erase_of_mem hf]
        have := Finset.card_pos.mpr ⟨f₂, hf⟩; omega
      · rw [show I = (inc.erase f₁).erase f₂ from rfl, Finset.erase_eq_of_notMem hf]; omega
    omega
  have hIk : k ≤ I.card := by omega
  let other (i : Sym2 (Fin n)) : Fin n := if (p i).1 = x then (p i).2 else (p i).1
  have hother_spec : ∀ i ∈ inc, (p i = (other i, x) ∨ p i = (x, other i)) ∧ other i ≠ x := by
    intro i hi
    obtain ⟨hiF, h1 | h2⟩ := Finset.mem_filter.mp hi
    · have hne : (p i).2 ≠ x := fun h => hloop i hiF (h1.trans h.symm)
      refine ⟨Or.inr ?_, by simp [other, h1, hne]⟩
      ext <;> simp [other, h1]
    · have hne : (p i).1 ≠ x := fun h => hloop i hiF (h.trans h2.symm)
      refine ⟨Or.inl ?_, by simp [other, hne]⟩
      ext <;> simp [other, hne, h2]
  have hinc_bet : ∀ X : Finset (Fin n), x ∉ X →
      (I.filter (fun i => other i ∈ X)).card ≤ between p F X {x} := by
    intro X _
    unfold between
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨hiI, hmem⟩ := Finset.mem_filter.mp hi
    have hiinc := hIsub hiI
    have hiF := (Finset.mem_filter.mp hiinc).1
    obtain ⟨hp, _⟩ := hother_spec i hiinc
    refine Finset.mem_filter.mpr ⟨hiF, ?_⟩
    rcases hp with h | h <;> rw [h]
    · exact Or.inl ⟨hmem, Finset.mem_singleton_self x⟩
    · exact Or.inr ⟨Finset.mem_singleton_self x, hmem⟩
  let dang (X : Finset (Fin n)) : Prop := X.Nonempty ∧ x ∉ X ∧ cut p F X ≤ k + 1
  by_contra hnone
  push Not at hnone
  have hblock : ∀ e ∈ I, ∀ g ∈ I, e ≠ g →
      ∃ X : Finset (Fin n), dang X ∧ other e ∈ X ∧ other g ∈ X := by
    intro e heI g hgI heg
    have heinc := hIsub heI; have hginc := hIsub hgI
    have heF := (Finset.mem_filter.mp heinc).1
    have hgF := (Finset.mem_filter.mp hginc).1
    have hef1 : e ≠ f₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp heI).2).1
    have hef2 : e ≠ f₂ := (Finset.mem_erase.mp heI).1
    have hgf1 : g ≠ f₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hgI).2).1
    have hgf2 : g ≠ f₂ := (Finset.mem_erase.mp hgI).1
    obtain ⟨hpe, _⟩ := hother_spec e heinc
    obtain ⟨hpg, _⟩ := hother_spec g hginc
    have hpg' : p g = (x, other g) ∨ p g = (other g, x) := hpg.symm
    obtain ⟨X, hXne, hXuniv, hXlt⟩ := hnone e g (other e) (other g) heF hgF heg hef1 hef2 hgf1 hgf2 hpe hpg'
    by_cases hxX : x ∈ X
    · have hXcne : Xᶜ.Nonempty := by
        obtain ⟨y, hy⟩ : ∃ y, y ∉ X := by
          by_contra hall; push Not at hall; exact hXuniv (Finset.eq_univ_iff_forall.mpr hall)
        exact ⟨y, Finset.mem_compl.mpr hy⟩
      have hXcuniv : Xᶜ ≠ Finset.univ := fun h =>
        (Finset.mem_compl.mp (h ▸ Finset.mem_univ x)) hxX
      have hdrop := split_cut_drop p F heF hgF heg hpe hpg' Xᶜ (by simp [hxX])
      rw [split_cut_compl p F e g (other e) (other g) X] at hdrop
      have hck : k ≤ cut p F Xᶜ := hconn Xᶜ hXcne hXcuniv
      have hboth : other e ∈ Xᶜ ∧ other g ∈ Xᶜ := by
        by_contra hnot; rw [if_neg hnot, add_zero] at hdrop; omega
      rw [if_pos hboth] at hdrop
      exact ⟨Xᶜ, ⟨hXcne, by simp [hxX], by omega⟩, hboth.1, hboth.2⟩
    · have hdrop := split_cut_drop p F heF hgF heg hpe hpg' X hxX
      have hck : k ≤ cut p F X := hconn X hXne hXuniv
      have hboth : other e ∈ X ∧ other g ∈ X := by
        by_contra hnot; rw [if_neg hnot, add_zero] at hdrop; omega
      rw [if_pos hboth] at hdrop
      exact ⟨X, ⟨hXne, hxX, by omega⟩, hboth.1, hboth.2⟩
  -- Helper: no dangerous set covers all of I
  have hno_cover : ∀ X : Finset (Fin n), dang X → ∃ e ∈ I, other e ∉ X := by
    intro X ⟨hXne, hxX, hXcut⟩
    by_contra hall
    push Not at hall
    have hIeq : I.filter (fun i => other i ∈ X) = I :=
      Finset.filter_true_of_mem (fun i hi => hall i hi)
    have hbet : I.card ≤ between p F X {x} := by
      simpa [hIeq] using hinc_bet X hxX
    have hdis : Disjoint X {x} := Finset.disjoint_singleton_right.mpr hxX
    have hunion := cut_disjoint_union p F hdis
    by_cases hfull : X ∪ {x} = Finset.univ
    · have hXcompl : X = ({x} : Finset (Fin n))ᶜ := by
        ext y; simp only [mem_compl, mem_singleton]
        constructor
        · intro hy hyeq; subst hyeq; exact hxX hy
        · intro hy
          have : y ∈ X ∪ {x} := hfull ▸ Finset.mem_univ y
          rcases Finset.mem_union.mp this with h | h
          · exact h
          · exact absurd (Finset.mem_singleton.mp h) hy
      rw [hXcompl, cut_compl] at hXcut
      omega
    · have hYne : (X ∪ {x})ᶜ.Nonempty := by
        obtain ⟨y, hy⟩ : ∃ y, y ∉ X ∪ {x} := by
          by_contra h; push Not at h; exact hfull (Finset.eq_univ_iff_forall.mpr h)
        exact ⟨y, Finset.mem_compl.mpr hy⟩
      have hYuniv : (X ∪ {x})ᶜ ≠ Finset.univ := fun h => by
        have : x ∈ (X ∪ {x})ᶜ := h ▸ Finset.mem_univ x
        exact (Finset.mem_compl.mp this) (Finset.mem_union_right X (Finset.mem_singleton_self x))
      have hYcut : k ≤ cut p F (X ∪ {x}) := by
        rw [← cut_compl]; exact hconn _ hYne hYuniv
      have hcx : inc.card = cut p F {x} := (cut_singleton_eq_inc p F hloop x).symm
      omega
  -- Pick two distinct edges in I to get a dangerous set with ≥ 2 I-edges, then maximize card
  have hI2 : 2 ≤ I.card := by omega
  obtain ⟨e₀, he₀, g₀, hg₀, heg₀⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
  obtain ⟨A₀, hA₀d, he₀A₀, hg₀A₀⟩ := hblock e₀ he₀ g₀ hg₀ heg₀
  let Dset := (Finset.univ : Finset (Finset (Fin n))).filter
    (fun X => dang X ∧ 2 ≤ (I.filter (fun i => other i ∈ X)).card)
  have hDne : Dset.Nonempty := by
    refine ⟨A₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA₀d, ?_⟩⟩
    have hsub : ({e₀, g₀} : Finset (Sym2 (Fin n))) ⊆ I.filter (fun i => other i ∈ A₀) := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact Finset.mem_filter.mpr ⟨he₀, he₀A₀⟩
      · rw [Finset.mem_singleton.mp hi']; exact Finset.mem_filter.mpr ⟨hg₀, hg₀A₀⟩
    have h2 : ({e₀, g₀} : Finset (Sym2 (Fin n))).card = 2 := Finset.card_pair heg₀
    exact h2 ▸ Finset.card_le_card hsub
  obtain ⟨A, hAD, hAmax⟩ := Finset.exists_max_image Dset Finset.card hDne
  obtain ⟨_, hAdang, hAc2⟩ := Finset.mem_filter.mp hAD
  obtain ⟨hAne, hxA, hAcut⟩ := hAdang
  have hAmax' : ∀ X : Finset (Fin n), dang X → A ⊆ X → X = A := by
    intro X hXd hAX
    have hX2 : 2 ≤ (I.filter (fun i => other i ∈ X)).card :=
      hAc2.trans (Finset.card_le_card fun i hi => by
        obtain ⟨hiI, hmem⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hiI, hAX hmem⟩)
    have hXD : X ∈ Dset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXd, hX2⟩
    have hle := hAmax X hXD
    exact (Finset.eq_of_subset_of_card_le hAX hle).symm
  -- Pick e₂ ∈ I outside A, and e₁ ∈ I inside A; let B be dangerous containing both
  obtain ⟨e₂, he₂I, ha₂A⟩ := hno_cover A ⟨hAne, hxA, hAcut⟩
  obtain ⟨e₁, he₁f⟩ := Finset.card_pos.mp (by omega : 0 < (I.filter (fun i => other i ∈ A)).card)
  obtain ⟨he₁I, ha₁A⟩ := Finset.mem_filter.mp he₁f
  have he12 : e₁ ≠ e₂ := fun h => ha₂A (h ▸ ha₁A)
  obtain ⟨B, hBdang, ha₁B, ha₂B⟩ := hblock e₁ he₁I e₂ he₂I he12
  obtain ⟨hBne, hxB, hBcut⟩ := hBdang
  have hAB_inter_ne : (A ∩ B).Nonempty := ⟨other e₁, Finset.mem_inter.mpr ⟨ha₁A, ha₁B⟩⟩
  have hBA_ne : (B \ A).Nonempty := ⟨other e₂, Finset.mem_sdiff.mpr ⟨ha₂B, ha₂A⟩⟩
  have hAB_ne : (A \ B).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact ha₂A ((hAmax' B ⟨hBne, hxB, hBcut⟩ h) ▸ ha₂B)
  have hne_univ : ∀ X : Finset (Fin n), x ∉ X → X ≠ Finset.univ := fun X hx h =>
    hx (h ▸ Finset.mem_univ x)
  have hposAB := cut_add_cut_posimod p F A B
  have hsubAB := cut_add_cut_submod p F A B
  have hx_compl_AB : ({x} : Finset (Fin n)) ⊆ (A ∪ B)ᶜ := by
    intro y hy; rw [Finset.mem_singleton.mp hy, mem_compl, mem_union]; exact not_or.mpr ⟨hxA, hxB⟩
  have hbet_inter_x : 1 ≤ between p F (A ∩ B) {x} := by
    have h1 : 1 ≤ (I.filter (fun i => other i ∈ A ∩ B)).card :=
      Finset.card_pos.mpr ⟨e₁, Finset.mem_filter.mpr ⟨he₁I, Finset.mem_inter.mpr ⟨ha₁A, ha₁B⟩⟩⟩
    exact h1.trans (hinc_bet (A ∩ B) (fun h => hxA (Finset.mem_inter.mp h).1))
  have hbet_inter_compl : between p F (A ∩ B) {x} ≤ between p F (A ∩ B) (A ∪ B)ᶜ :=
    between_mono_right p F hx_compl_AB
  have hdAB : k ≤ cut p F (A \ B) := hconn _ hAB_ne (hne_univ _ (fun h => hxA (Finset.mem_sdiff.mp h).1))
  have hdBA : k ≤ cut p F (B \ A) := hconn _ hBA_ne (hne_univ _ (fun h => hxB (Finset.mem_sdiff.mp h).1))
  have hdInter : k ≤ cut p F (A ∩ B) := hconn _ hAB_inter_ne (hne_univ _ (fun h => hxA (Finset.mem_inter.mp h).1))
  have hdUnion : k + 2 ≤ cut p F (A ∪ B) := by
    by_contra hlt
    have hU : dang (A ∪ B) := ⟨hAne.mono Finset.subset_union_left,
      fun h => (Finset.mem_union.mp h).elim hxA hxB, by omega⟩
    have heq := hAmax' (A ∪ B) hU Finset.subset_union_left
    exact ha₂A (heq ▸ Finset.mem_union_right A ha₂B)
  have hAeq : cut p F A = k + 1 := by omega
  have hBeq : cut p F B = k + 1 := by omega
  have hdABeq : cut p F (A \ B) = k := by omega
  have hdBAeq : cut p F (B \ A) = k := by omega
  have hdIntereq : cut p F (A ∩ B) = k := by omega
  have hdUnioneq : cut p F (A ∪ B) = k + 2 := by omega
  have hbetInter1 : between p F (A ∩ B) {x} = 1 := by omega
  have hbetAB_BA : between p F (A \ B) (B \ A) = 0 := by omega
  -- Disjoint decompositions of A and B
  have hA_eq : A = (A \ B) ∪ (A ∩ B) := (Finset.sdiff_union_inter A B).symm
  have hB_eq : B = (B \ A) ∪ (A ∩ B) := by rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter B A).symm
  have hA_dis : Disjoint (A \ B) (A ∩ B) := Finset.disjoint_left.mpr fun y h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hB_dis : Disjoint (B \ A) (A ∩ B) := Finset.disjoint_left.mpr fun y h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hA_cut_split := cut_disjoint_union p F hA_dis
  rw [← hA_eq, hAeq, hdABeq, hdIntereq] at hA_cut_split
  have hB_cut_split := cut_disjoint_union p F hB_dis
  rw [← hB_eq, hBeq, hdBAeq, hdIntereq] at hB_cut_split
  -- Since c(A) ≥ 2 and c(A ∩ B) ≤ 1, there is e₃ ∈ I with other e₃ ∈ A \ B
  have hcInter1 : (I.filter (fun i => other i ∈ A ∩ B)).card ≤ 1 := by
    have := hinc_bet (A ∩ B) (fun h => hxA (Finset.mem_inter.mp h).1); omega
  have hI_AB_ne : (I.filter (fun i => other i ∈ A \ B)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hsub : I.filter (fun i => other i ∈ A) ⊆ I.filter (fun i => other i ∈ A ∩ B) := by
      intro i hi
      obtain ⟨hiI, hiA⟩ := Finset.mem_filter.mp hi
      by_cases hiB : other i ∈ B
      · exact Finset.mem_filter.mpr ⟨hiI, Finset.mem_inter.mpr ⟨hiA, hiB⟩⟩
      · exfalso
        have : i ∈ I.filter (fun i => other i ∈ A \ B) :=
          Finset.mem_filter.mpr ⟨hiI, Finset.mem_sdiff.mpr ⟨hiA, hiB⟩⟩
        rw [h] at this; exact Finset.notMem_empty _ this
    have := Finset.card_le_card hsub
    omega
  obtain ⟨e₃, he₃f⟩ := hI_AB_ne
  obtain ⟨he₃I, ha₃AB⟩ := Finset.mem_filter.mp he₃f
  have he32 : e₃ ≠ e₂ := fun h => ha₂A (h ▸ (Finset.mem_sdiff.mp ha₃AB).1)
  obtain ⟨C, hCdang, ha₃C, ha₂C⟩ := hblock e₃ he₃I e₂ he₂I he32
  obtain ⟨hCne, hxC, hCcut⟩ := hCdang
  -- Prove A \ B ⊆ C by posimodularity with A \ B (cut = k)
  have hAB_sub_C : A \ B ⊆ C := by
    by_contra hnot
    obtain ⟨y, hy1, hy2⟩ := Finset.not_subset.mp hnot
    have hpos := cut_add_cut_posimod p F (A \ B) C
    have h1 : ((A \ B) \ C).Nonempty := ⟨y, Finset.mem_sdiff.mpr ⟨hy1, hy2⟩⟩
    have h2 : (C \ (A \ B)).Nonempty := ⟨other e₂, Finset.mem_sdiff.mpr ⟨ha₂C, fun h => ha₂A (Finset.mem_sdiff.mp h).1⟩⟩
    have h3 : 1 ≤ between p F ((A \ B) ∩ C) {x} := by
      have hpos : 0 < (I.filter (fun i => other i ∈ (A \ B) ∩ C)).card :=
        Finset.card_pos.mpr ⟨e₃, Finset.mem_filter.mpr ⟨he₃I, Finset.mem_inter.mpr ⟨ha₃AB, ha₃C⟩⟩⟩
      exact Nat.lt_of_lt_of_le hpos (hinc_bet ((A \ B) ∩ C) (fun h => hxC (Finset.mem_inter.mp h).2))
    have h4 : between p F ((A \ B) ∩ C) {x} ≤ between p F ((A \ B) ∩ C) ((A \ B) ∪ C)ᶜ :=
      between_mono_right p F fun z hz => by
        rw [Finset.mem_singleton.mp hz, mem_compl, mem_union]
        exact not_or.mpr ⟨fun h => hxA (Finset.mem_sdiff.mp h).1, hxC⟩
    have hc1 : k ≤ cut p F ((A \ B) \ C) := hconn _ h1 (hne_univ _ (fun h => hxA (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1))
    have hc2 : k ≤ cut p F (C \ (A \ B)) := hconn _ h2 (hne_univ _ (fun h => hxC (Finset.mem_sdiff.mp h).1))
    omega
  -- Prove B \ A ⊆ C by posimodularity with B \ A (cut = k)
  have hBA_sub_C : B \ A ⊆ C := by
    by_contra hnot
    obtain ⟨y, hy1, hy2⟩ := Finset.not_subset.mp hnot
    have hpos := cut_add_cut_posimod p F (B \ A) C
    have h1 : ((B \ A) \ C).Nonempty := ⟨y, Finset.mem_sdiff.mpr ⟨hy1, hy2⟩⟩
    have h2 : (C \ (B \ A)).Nonempty := ⟨other e₃, Finset.mem_sdiff.mpr ⟨ha₃C, fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp ha₃AB).1⟩⟩
    have h3 : 1 ≤ between p F ((B \ A) ∩ C) {x} := by
      have hpos : 0 < (I.filter (fun i => other i ∈ (B \ A) ∩ C)).card :=
        Finset.card_pos.mpr ⟨e₂, Finset.mem_filter.mpr ⟨he₂I, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha₂B, ha₂A⟩, ha₂C⟩⟩⟩
      exact Nat.lt_of_lt_of_le hpos (hinc_bet ((B \ A) ∩ C) (fun h => hxC (Finset.mem_inter.mp h).2))
    have h4 : between p F ((B \ A) ∩ C) {x} ≤ between p F ((B \ A) ∩ C) ((B \ A) ∪ C)ᶜ :=
      between_mono_right p F fun z hz => by
        rw [Finset.mem_singleton.mp hz, mem_compl, mem_union]
        exact not_or.mpr ⟨fun h => hxB (Finset.mem_sdiff.mp h).1, hxC⟩
    have hc1 : k ≤ cut p F ((B \ A) \ C) := hconn _ h1 (hne_univ _ (fun h => hxB (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1))
    have hc2 : k ≤ cut p F (C \ (B \ A)) := hconn _ h2 (hne_univ _ (fun h => hxC (Finset.mem_sdiff.mp h).1))
    omega
  -- Prove Disjoint (A ∩ B) C by submodularity with A ∩ B (cut = k) + maximality of A
  have hInter_dis_C : Disjoint (A ∩ B) C := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hne' : ((A ∩ B) ∩ C).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    have hsub := cut_add_cut_submod p F (A ∩ B) C
    have hc1 : k ≤ cut p F ((A ∩ B) ∩ C) := hconn _ hne' (hne_univ _ (fun h => hxC (Finset.mem_inter.mp h).2))
    have hU_dang : dang ((A ∩ B) ∪ C) := ⟨hCne.mono Finset.subset_union_right,
      fun h => (Finset.mem_union.mp h).elim (fun h' => hxA (Finset.mem_inter.mp h').1) hxC, by omega⟩
    have hA_sub_U : A ⊆ (A ∩ B) ∪ C := by
      intro y hy
      by_cases hyB : y ∈ B
      · exact Finset.mem_union_left C (Finset.mem_inter.mpr ⟨hy, hyB⟩)
      · exact Finset.mem_union_right (A ∩ B) (hAB_sub_C (Finset.mem_sdiff.mpr ⟨hy, hyB⟩))
    have heq := hAmax' _ hU_dang hA_sub_U
    exact ha₂A (heq ▸ Finset.mem_union_right (A ∩ B) ha₂C)
  -- Now count edges leaving C to reach k ≤ 1 contradiction!
  have hbet_AB_x : 1 ≤ between p F (A \ B) {x} := by
    have hpos : 0 < (I.filter (fun i => other i ∈ A \ B)).card :=
      Finset.card_pos.mpr ⟨e₃, Finset.mem_filter.mpr ⟨he₃I, ha₃AB⟩⟩
    exact Nat.lt_of_lt_of_le hpos (hinc_bet (A \ B) (fun h => hxA (Finset.mem_sdiff.mp h).1))
  have hbet_BA_x : 1 ≤ between p F (B \ A) {x} := by
    have hpos : 0 < (I.filter (fun i => other i ∈ B \ A)).card :=
      Finset.card_pos.mpr ⟨e₂, Finset.mem_filter.mpr ⟨he₂I, Finset.mem_sdiff.mpr ⟨ha₂B, ha₂A⟩⟩⟩
    exact Nat.lt_of_lt_of_le hpos (hinc_bet (B \ A) (fun h => hxB (Finset.mem_sdiff.mp h).1))
  -- C = (A \ B) ∪ (B \ A) ∪ W, with W = C \ ((A \ B) ∪ (B \ A))
  let U := (A \ B) ∪ (B \ A)
  let W := C \ U
  have hAB_BA_dis : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun y h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hU_sub_C : U ⊆ C := Finset.union_subset hAB_sub_C hBA_sub_C
  have hC_eq : C = U ∪ W := (Finset.union_sdiff_of_subset hU_sub_C).symm
  have hU_W_dis : Disjoint U W := Finset.disjoint_left.mpr fun y h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
  -- Edges from U to (A ∩ B) ∪ {x} all leave C!
  have hIx_dis : Disjoint (A ∩ B) {x} := Finset.disjoint_singleton_right.mpr (fun h => hxA (Finset.mem_inter.mp h).1)
  have hU_Ix_dis : Disjoint U ((A ∩ B) ∪ {x}) := by
    refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
    · exact Finset.disjoint_union_left.mpr ⟨hA_dis, hB_dis⟩
    · exact Finset.disjoint_singleton_right.mpr fun h => (Finset.mem_union.mp h).elim
        (fun h' => hxA (Finset.mem_sdiff.mp h').1) (fun h' => hxB (Finset.mem_sdiff.mp h').1)
  have hIx_sub_Cc : (A ∩ B) ∪ {x} ⊆ Cᶜ := by
    intro y hy
    rw [mem_compl]
    rcases Finset.mem_union.mp hy with h | h
    · exact Finset.disjoint_left.mp hInter_dis_C h
    · rw [Finset.mem_singleton.mp h]; exact hxC
  have hC_lower : between p F U ((A ∩ B) ∪ {x}) ≤ cut p F C := by
    rw [← between_compl_eq_cut p F C]
    exact (between_mono_left p F hU_sub_C).trans (between_mono_right p F hIx_sub_Cc)
  have hU_Ix_expand : between p F U ((A ∩ B) ∪ {x}) =
      between p F (A \ B) (A ∩ B) + between p F (B \ A) (A ∩ B) +
      between p F (A \ B) {x} + between p F (B \ A) {x} := by
    rw [between_comm p F U ((A ∩ B) ∪ {x}),
      between_disjoint_union_left p F hIx_dis (Finset.disjoint_union_left.mpr ⟨hA_dis, hB_dis⟩).symm
        (Finset.disjoint_singleton_left.mpr (fun h => (Finset.mem_union.mp h).elim
          (fun h' => hxA (Finset.mem_sdiff.mp h').1) (fun h' => hxB (Finset.mem_sdiff.mp h').1))),
      between_comm p F (A ∩ B) U, between_comm p F {x} U,
      between_disjoint_union_left p F hAB_BA_dis hA_dis hB_dis,
      between_disjoint_union_left p F hAB_BA_dis
        (Finset.disjoint_singleton_right.mpr (fun h => hxA (Finset.mem_sdiff.mp h).1))
        (Finset.disjoint_singleton_right.mpr (fun h => hxB (Finset.mem_sdiff.mp h).1))]
    omega
  -- Wait: hA_cut_split says 2 * between (A \ B) (A ∩ B) = k - 1, hB_cut_split says 2 * between (B \ A) (A ∩ B) = k - 1
  -- So between (A \ B) (A ∩ B) + between (B \ A) (A ∩ B) = k - 1!
  -- Combined with hbet_AB_x ≥ 1, hbet_BA_x ≥ 1, we get between U ((A ∩ B) ∪ {x}) ≥ k + 1 ≥ cut C!
  have hU_cut : cut p F U = 2 * k := by
    have h : cut p F U + 2 * between p F (A \ B) (B \ A) = cut p F (A \ B) + cut p F (B \ A) :=
      cut_disjoint_union p F hAB_BA_dis
    rw [hdABeq, hdBAeq, hbetAB_BA] at h
    omega
  have hC_split := cut_disjoint_union p F hU_W_dis
  rw [← hC_eq] at hC_split
  -- Also between U W ≤ cut U - between U ((A ∩ B) ∪ {x}) = 2k - (k + 1) = k - 1!
  have hW_dis_Ix : Disjoint W ((A ∩ B) ∪ {x}) :=
    Finset.disjoint_left.mpr fun y h1 h2 => (Finset.mem_compl.mp (hIx_sub_Cc h2)) (Finset.mem_sdiff.mp h1).1
  have hW_Ix_sub_Uc : W ∪ ((A ∩ B) ∪ {x}) ⊆ Uᶜ := by
    intro y hy
    rw [mem_compl]
    rcases Finset.mem_union.mp hy with h | h
    · exact (Finset.mem_sdiff.mp h).2
    · exact Finset.disjoint_right.mp hU_Ix_dis h
  have hU_out : between p F U W + between p F U ((A ∩ B) ∪ {x}) ≤ cut p F U := by
    rw [← between_compl_eq_cut p F U,
      ← between_comm p F W U, ← between_comm p F ((A ∩ B) ∪ {x}) U,
      ← between_disjoint_union_left p F hW_dis_Ix hU_W_dis.symm hU_Ix_dis.symm,
      between_comm]
    exact between_mono_right p F hW_Ix_sub_Uc
  by_cases hWne : W.Nonempty
  · have hWcut : k ≤ cut p F W := hconn _ hWne (hne_univ _ (fun h => hxC (Finset.mem_sdiff.mp h).1))
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hWne
    have hCU : C = U := by rw [hC_eq, hWne, Finset.union_empty]
    rw [hCU, hU_cut] at hCcut
    omega
