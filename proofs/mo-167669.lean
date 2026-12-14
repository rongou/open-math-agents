import OMAStatements.S_mo_167669
import Mathlib.Tactic

namespace OMA.S_mo_167669

open SimpleGraph

private abbrev V (n : ℕ) := Bool × Fin (n + 3)

/-- Two equally sized cliques, joined by a perfect matching. -/
private def ladder (n : ℕ) : SimpleGraph (V n) where
  Adj x y := (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.1 ≠ y.1 ∧ x.2 = y.2)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inl ⟨h₁.symm,h₂.symm⟩
    · exact Or.inr ⟨h₁.symm,h₂.symm⟩⟩
  loopless := ⟨fun _ h => by simp at h⟩

private theorem short (n : ℕ) (x y : V n) :
    ∃ p : (ladder n).Walk x y, p.length ≤ 2 := by
  rcases x with ⟨a,i⟩
  rcases y with ⟨b,j⟩
  by_cases h₁ : a = b
  · subst b
    by_cases h₂ : i = j
    · subst j
      exact ⟨Walk.nil, by simp⟩
    · have he : (ladder n).Adj (a,i) (a,j) := Or.inl ⟨rfl,h₂⟩
      exact ⟨Walk.cons he Walk.nil, by simp⟩
  · by_cases h₂ : i = j
    · subst j
      have he : (ladder n).Adj (a,i) (b,i) := Or.inr ⟨h₁,rfl⟩
      exact ⟨Walk.cons he Walk.nil, by simp⟩
    · let z : V n := (a,j)
      have hx : (ladder n).Adj (a,i) z := Or.inl ⟨rfl,h₂⟩
      have hy : (ladder n).Adj z (b,j) := Or.inr ⟨h₁,rfl⟩
      exact ⟨Walk.cons hx (Walk.cons hy Walk.nil), by simp⟩

private theorem ladder_connected (n : ℕ) : (ladder n).Connected := by
  apply (ladder n).connected_of_ediam_ne_top
  apply ne_top_of_le_ne_top (by decide : (2 : ℕ∞) ≠ ⊤)
  apply (ladder n).ediam_le_of_edist_le
  intro x y
  obtain ⟨p,hp⟩ := short n x y
  exact ((ladder n).edist_le p).trans (by exact_mod_cast hp)

private theorem diam_upper (n : ℕ) : (ladder n).diam ≤ 2 := by
  obtain ⟨x,y,hxy⟩ := exists_dist_eq_diam (G := ladder n)
  obtain ⟨p,hp⟩ := short n x y
  exact hxy ▸ ((ladder n).dist_le p).trans hp

private theorem top_iff {n : ℕ} {x y : V n} (hx : (ladder n).Adj x y) :
    1 ≤ (ladder n).diam := by
  rw [← (dist_eq_one_iff_adj.mpr hx)]
  exact dist_le_diam ((connected_iff_ediam_ne_top (G := ladder n)).mp (ladder_connected n))

private theorem layer_zero (n : ℕ) (x : V n) : layerSize (ladder n) x 0 = 1 := by
  let e : {y : V n // (ladder n).dist x y = 0} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨x, by simp⟩
      left_inv := fun y => Subtype.ext (((ladder_connected n).preconnected x y.val).dist_eq_zero_iff.mp y.2)
      right_inv := fun y => by cases y; rfl }
  exact (Nat.card_congr e).trans (by simp)

private theorem layer_one_pos (n : ℕ) (x : V n) : 0 < layerSize (ladder n) x 1 := by
  have h : x.1 ≠ !x.1 := by cases x.1 <;> decide
  haveI : Nonempty {y : V n // (ladder n).dist x y = 1} :=
    ⟨⟨(!x.1,x.2),dist_eq_one_iff_adj.mpr (Or.inr ⟨h,rfl⟩)⟩⟩
  exact Nat.card_pos

private theorem regular (n : ℕ) (x y : V n) :
    layerSize (ladder n) x 1 = layerSize (ladder n) y 1 := by
  classical
  let e : V n ≃ V n := Equiv.prodCongr (Equiv.swap x.1 y.1) (Equiv.swap x.2 y.2)
  have hxy : e x = y := by
    apply Prod.ext <;> simp [e]
  apply Nat.card_congr
  refine Equiv.subtypeEquiv e fun z => ?_
  simp only [dist_eq_one_iff_adj]
  rw [← hxy]
  change ((x.1=z.1 ∧ x.2≠z.2) ∨ (x.1≠z.1 ∧ x.2=z.2)) ↔
    (((Equiv.swap x.1 y.1) x.1 = (Equiv.swap x.1 y.1) z.1 ∧
        (Equiv.swap x.2 y.2) x.2 ≠ (Equiv.swap x.2 y.2) z.2) ∨
     ((Equiv.swap x.1 y.1) x.1 ≠ (Equiv.swap x.1 y.1) z.1 ∧
        (Equiv.swap x.2 y.2) x.2 = (Equiv.swap x.2 y.2) z.2))
  simp only [ne_eq, Equiv.apply_eq_iff_eq]

private theorem unimodal (n : ℕ) : HasUnimodalSubdegrees (ladder n) := by
  intro x
  have hdiam := diam_upper n
  have hx : (ladder n).Adj x (!x.1,x.2) := by
    have hn : x.1 ≠ !x.1 := by cases x.1 <;> decide
    exact Or.inr ⟨hn, rfl⟩
  have hlo := top_iff hx
  have h01 : layerSize (ladder n) x 0 ≤ layerSize (ladder n) x 1 := by
    rw [layer_zero]
    exact layer_one_pos n x
  by_cases h12 : layerSize (ladder n) x 1 ≤ layerSize (ladder n) x 2
  · refine ⟨(ladder n).diam,le_rfl,?_,?_⟩
    · intro i hi
      have hi' : i=0 ∨ i=1 := by omega
      rcases hi' with rfl | rfl
      · exact h01
      · exact h12
    · intro i hi hi'
      omega
  · refine ⟨1,hlo,?_,?_⟩
    · intro i hi
      have he : i = 0 := by omega
      simpa [he] using h01
    · intro i hi hi'
      have he : i = 1 := by omega
      simpa [he] using (le_of_not_ge h12)

private theorem not_dist_reg (n : ℕ) : ¬ IsDistanceRegular (ladder n) := by
  let x : V n := (false, ⟨0,by omega⟩)
  let y : V n := (true, ⟨0,by omega⟩)
  let u : V n := (false, ⟨1,by omega⟩)
  let z : V n := (false, ⟨2,by omega⟩)
  have hxy : (ladder n).Adj x y := Or.inr ⟨by change false ≠ true; decide,rfl⟩
  have hxu : (ladder n).Adj x u := Or.inl ⟨rfl,by
    intro he
    have hh := congrArg Fin.val he
    change (0 : ℕ) = 1 at hh
    omega⟩
  have hxz : (ladder n).Adj x z := Or.inl ⟨rfl,by
    intro he
    have hh := congrArg Fin.val he
    change (0 : ℕ) = 2 at hh
    omega⟩
  have huz : (ladder n).Adj u z := Or.inl ⟨rfl,by
    intro he
    have hh := congrArg Fin.val he
    change (1 : ℕ) = 2 at hh
    omega⟩
  have hnone {v : V n} (hv : (ladder n).Adj x v) (hy : (ladder n).Adj y v) : False := by
    rcases v with ⟨b,j⟩
    change (false=b ∧ x.2≠j) ∨ (false≠b ∧ x.2=j) at hv
    change (true=b ∧ y.2≠j) ∨ (true≠b ∧ y.2=j) at hy
    have he : x.2 = y.2 := rfl
    rw [← he] at hy
    cases b <;> simp at hv hy <;> tauto
  haveI : IsEmpty {v : V n // (ladder n).Adj y v ∧ (ladder n).dist x v = 1} :=
    ⟨fun v => hnone (dist_eq_one_iff_adj.mp v.2.2) v.2.1⟩
  haveI : Nonempty {v : V n // (ladder n).Adj u v ∧ (ladder n).dist x v = 1} :=
    ⟨⟨z,huz,dist_eq_one_iff_adj.mpr hxz⟩⟩
  intro h
  have he := h x y x u ((dist_eq_one_iff_adj.mpr hxy).trans (dist_eq_one_iff_adj.mpr hxu).symm) 1
  rw [Nat.card_of_isEmpty] at he
  have hp : 0 < Nat.card {v : V n // (ladder n).Adj u v ∧ (ladder n).dist x v = 1} := Nat.card_pos
  omega

end OMA.S_mo_167669

open OMA.S_mo_167669 in
theorem OMA.solution : type_of% @OMA.S_mo_167669.main := by
  intro n
  let x : V n := (false, ⟨0, by omega⟩)
  refine ⟨V n,inferInstance,ladder n,?_,ladder_connected n,⟨layerSize (ladder n) x 1,fun y => regular n y x⟩,
    unimodal n,not_dist_reg n⟩
  simp [V, Nat.card_eq_fintype_card, Fintype.card_bool, Fintype.card_fin] <;> omega
