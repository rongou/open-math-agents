import OMAStatements.S_arxiv_2107_10918
import Mathlib

namespace OMA.P210710918

open OMA.S_arxiv_2107_10918

theorem rel_zero (Γ : Subgroup IntegralSL) {r : SymbolSpace} (h : Relation Γ r) :
    (relations Γ).mkQ r = 0 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span h

theorem act_inv (g : IntegralSL) (x : Vectors) : actVector g⁻¹ (actVector g x) = x := by
  unfold actVector
  rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, inv_mul_cancel,
    map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

theorem dep (x y w : Vectors) (P : Submodule ℚ Vectors) (hP : Module.finrank ℚ P = 2)
    (hx : x ∈ P) (hy : y ∈ P) (hw : w ∈ P) : ¬ LinearIndependent ℚ ![x, y, w] := by
  intro hli
  have h1 := (linearIndependent_iff_card_eq_finrank_span.mp hli)
  have h2 : Submodule.span ℚ (Set.range ![x, y, w]) ≤ P := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simpa
  have h3 := Submodule.finrank_mono h2
  unfold Set.finrank at h1
  rw [← h1, hP] at h3
  simp at h3

end OMA.P210710918

open OMA.S_arxiv_2107_10918 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2107_10918.main := by
  intro Γ _ x y z hx hy hz P hP hxP hyP hzP g hg hgz
  have hgx : actVector g x ∈ (P : Set Vectors) := by rw [← hg]; exact ⟨x, hxP, rfl⟩
  have hgx0 : actVector g x ≠ 0 := by
    intro h
    apply hx
    have := OMA.P210710918.act_inv g x
    rw [h] at this
    rw [← this]
    simp [actVector]
  have hgy : actVector g y ∈ (P : Set Vectors) := by rw [← hg]; exact ⟨y, hyP, rfl⟩
  -- [x, gx, z] = [y, gx, z] + [x, y, z]
  have e1 : symbol Γ x (actVector g x) z = symbol Γ y (actVector g x) z + symbol Γ x y z := by
    have h := OMA.P210710918.rel_zero Γ (Relation.pass x (actVector g x) z y hy)
    have hd := OMA.P210710918.rel_zero Γ (Relation.dependent ![x, actVector g x, y]
      (OMA.P210710918.dep _ _ _ P hP hxP hgx hyP))
    simp only [map_sub, map_add] at h
    unfold symbol
    rw [sub_eq_zero] at h
    rw [h, hd]
    abel
  -- [y, gy, z] = [gx, gy, z] + [y, gx, z]
  have e2 : symbol Γ y (actVector g y) z =
      symbol Γ (actVector g x) (actVector g y) z + symbol Γ y (actVector g x) z := by
    have h := OMA.P210710918.rel_zero Γ (Relation.pass y (actVector g y) z (actVector g x) hgx0)
    have hd := OMA.P210710918.rel_zero Γ (Relation.dependent ![y, actVector g y, actVector g x]
      (OMA.P210710918.dep _ _ _ P hP hyP hgy hgx))
    simp only [map_sub, map_add] at h
    unfold symbol
    rw [sub_eq_zero] at h
    rw [h, hd]
    abel
  -- [gx, gy, z] = [x, y, z]
  have e3 : symbol Γ (actVector g x) (actVector g y) z = symbol Γ x y z := by
    have ho := OMA.P210710918.rel_zero Γ (Relation.orbit ![x, y, z] g)
    have hcomp : actVector g ∘ ![x, y, z] = ![actVector g x, actVector g y, actVector g z] := by
      funext i; fin_cases i <;> rfl
    rw [hcomp, map_sub, sub_eq_zero] at ho
    unfold symbol
    rcases hgz with h | h
    · rw [h] at ho; exact ho
    · have hs := OMA.P210710918.rel_zero Γ (Relation.scale
        ![actVector g x, actVector g y, actVector g z] 2 (-1) (by norm_num))
      have hupd : Function.update ![actVector g x, actVector g y, actVector g z] 2
          ((-1 : ℚ) • ![actVector g x, actVector g y, actVector g z] 2) =
          ![actVector g x, actVector g y, z] := by
        funext i; fin_cases i <;> simp [h]
      rw [hupd, map_sub, sub_eq_zero] at hs
      rw [← hs]; exact ho
  rw [e1, e2, e3, add_comm]
