import OMAStatements.S_mo_345677

open OMA.S_mo_345677 CategoryTheory CategoryTheory.Limits

open scoped ZeroObject

private abbrev M := ModuleCat.{0} (ZMod 2)

theorem OMA.solution : type_of% @OMA.S_mo_345677.main := by
  let A : M := ModuleCat.of (ZMod 2) (ZMod 2)
  let Z : Three := ShortComplex.mk (0 : (0 : M) ⟶ (0 : M)) (0 : (0 : M) ⟶ (0 : M)) (by simp)
  let X : Three := ShortComplex.mk (0 : (0 : M) ⟶ A) (𝟙 A) (by simp)
  let Y : Three := ShortComplex.mk (𝟙 A) (0 : A ⟶ (0 : M)) (by simp)
  have hz : IsZero Z := by
    apply (IsZero.iff_id_eq_zero Z).2
    apply ShortComplex.hom_ext <;> simp only [ShortComplex.id_τ₁,
      ShortComplex.id_τ₂, ShortComplex.id_τ₃, ShortComplex.zero_τ₁,
      ShortComplex.zero_τ₂, ShortComplex.zero_τ₃] <;>
      exact (isZero_zero M).eq_of_src _ _
  let zsplit : Z.Splitting :=
    { r := 0
      s := 0
      f_r := (isZero_zero M).eq_of_src _ _
      s_g := (isZero_zero M).eq_of_src _ _
      id := (isZero_zero M).eq_of_src _ _ }
  let xsplit : X.Splitting :=
    { r := 0
      s := 𝟙 A
      f_r := (isZero_zero M).eq_of_src _ _
      s_g := by change 𝟙 A ≫ 𝟙 A = 𝟙 A; simp
      id := by change 0 ≫ (0 : (0 : M) ⟶ A) + 𝟙 A ≫ 𝟙 A = 𝟙 A; simp }
  let ysplit : Y.Splitting :=
    { r := 𝟙 A
      s := 0
      f_r := by change 𝟙 A ≫ 𝟙 A = 𝟙 A; simp
      s_g := (isZero_zero M).eq_of_src _ _
      id := by change 𝟙 A ≫ 𝟙 A + (0 : A ⟶ (0 : M)) ≫ 0 = 𝟙 A; simp }
  let a : X ⟶ Y := ShortComplex.homMk 0 (𝟙 A) 0 (by
    change (0 : (0 : M) ⟶ A) ≫ 𝟙 A = 0 ≫ 𝟙 A
    rfl) (by
    change 𝟙 A ≫ (0 : A ⟶ (0 : M)) = 𝟙 A ≫ 0
    rfl)
  let S : ShortComplex Three := ShortComplex.mk (0 : Z ⟶ X) (𝟙 X) (by simp)
  let T : ShortComplex Three := ShortComplex.mk (𝟙 Y) (0 : Y ⟶ Z) (by simp)
  let u : S ⟶ T := ShortComplex.homMk 0 a 0
    (by change (0 : Z ⟶ Y) ≫ 𝟙 Y = 0 ≫ a; simp)
    (by change a ≫ (0 : Y ⟶ Z) = 𝟙 X ≫ 0; simp)
  refine ⟨S, T, u, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨ShortComplex.Splitting.ofIsZeroOfIsIso S hz (by change IsIso (𝟙 X); infer_instance)⟩
  · exact ⟨ShortComplex.Splitting.ofIsIsoOfIsZero T (by change IsIso (𝟙 Y); infer_instance) hz⟩
  · exact ⟨zsplit, ysplit, by change _ ≫ (0 : Z.X₁ ⟶ Y.X₁) = 0 ≫ _; simp,
      by change _ ≫ (0 : Z.X₂ ⟶ Y.X₂) = 0 ≫ _; simp⟩
  · exact ⟨xsplit, zsplit, by change _ ≫ (0 : X.X₁ ⟶ Z.X₁) = 0 ≫ _; simp,
      by change _ ≫ (0 : X.X₂ ⟶ Z.X₂) = 0 ≫ _; simp⟩
  · rintro ⟨h, k, e, _⟩
    change h.r ≫ (0 : (0 : M) ⟶ A) = 𝟙 A ≫ k.r at e
    have hk := k.f_r
    change 𝟙 A ≫ k.r = 𝟙 A at hk
    rw [hk, comp_zero] at e
    have ee := congrArg (fun f : A ⟶ A => f (1 : ZMod 2)) e
    change (0 : ZMod 2) = 1 at ee
    exact zero_ne_one ee
