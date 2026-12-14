import OMAStatements.S_mo_96892
import Mathlib

-- Module HeightFromIndex
section
/-! Height descent from Michael Stoll, EllipticCurves, version 4.33.1, Apache License 2.0.
The weak Mordell-Weil input below is supplied by the explicit square-class calculation. -/
namespace WeierstrassCurve.Affine
variable {R : Type*} [CommRing R] {W' : Affine R}
open MvPolynomial Nat
lemma den_duplication_eq {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = (2 * y + W'.a₁ * x + W'.a₃) ^ 2 := by
  have Heq := (W'.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq
lemma den_duplication_eq_zero_iff [IsReduced R] {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = 0 ↔ y = W'.negY x y := by
  rw [den_duplication_eq h, sq_eq_zero_iff, negY]
  grind only
variable {F : Type*} [Field F] {W : Affine F}
lemma den_duplication_ne_zero_or_num_duplication_ne_zero {x y : F} (h : W.Nonsingular x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 ∨
      x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ ≠ 0 := by
  have ⟨h₁, h₂⟩ := (W.nonsingular_iff x y).mp h
  rw [equation_iff x y] at h₁
  by_cases H : 2 * y + W.a₁ * x + W.a₃ = 0
  · right
    replace h₂ : W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by grind
    contrapose! h₂
    rw [b₄, b₆, b₈] at h₂
    grobner
  · left
    clear h₂
    contrapose! H
    rw [b₂, b₄, b₆] at H
    grobner
section Decidable
variable [DecidableEq F]
lemma addX_self_of_Y_ne {x y : F} (h : W.Equation x y) (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  have aux {a b c : F} (h : a ≠ 0) : a ^ 2 * (b * (c / a)) = a * b * c := by field
  have hn' := (den_duplication_eq_zero_iff h).not.mpr hn
  refine mul_left_cancel₀ hn' ?_
  have hn'' : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [den_duplication_eq h] at hn'
    grind
  rw [mul_div_cancel₀ _ hn', addX, sub_sub, sub_sub, mul_sub, mul_add]
  simp only [slope, ↓reduceIte, hn]
  rw [negY, show y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ by ring, div_pow]
  nth_rewrite 1 2 [den_duplication_eq h]
  rw [mul_div_cancel₀ _ <| pow_ne_zero 2 hn'', aux hn'', b₂, b₄, b₆, b₈]
  linear_combination -W.a₁ ^ 2 * (W.equation_iff x y).mp h
lemma addX_of_X_ne {xP yP xQ yQ : F} (hn : xP ≠ xQ) :
     W.addX xP xQ (W.slope xP xQ yP yQ) =
       ((yP - yQ) ^ 2 + W.a₁ * (yP - yQ) * (xP - xQ) - (W.a₂ + xP + xQ) * (xP - xQ) ^2) /
         (xP - xQ) ^ 2 := by
  have hxPQ' : xP - xQ ≠ 0 := by grind only
  simp [addX, slope, hn, div_pow]
  field
lemma Point.xRep_add_self_of_Y_ne {x y : F} (h : W.Nonsingular x y) (hn : y ≠ W.negY x y) :
    (some x y h + some x y h).xRep =
      ![(x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆), 1] := by
  simp only [add_self_of_Y_ne hn, ← addX_self_of_Y_ne h.1 hn, xRep_some]
lemma Point.xRep_add_self_of_Y_eq {x y : F} (h : W.Nonsingular x y) (hn : y = W.negY x y) :
    (some x y h + some x y h).xRep = ![1, 0] := by
  simp only [add_self_of_Y_eq hn, xRep_zero]
lemma Point.xRep_add_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP + some xQ yQ hQ).xRep =
      ![((yP - yQ) ^ 2 + W.a₁ * (yP - yQ) * (xP - xQ) - (W.a₂ + xP + xQ) * (xP - xQ) ^2) /
         (xP - xQ) ^ 2, 1] := by
  simp only [add_of_X_ne (h₁ := hP) (h₂ := hQ) hn, xRep_some, addX_of_X_ne hn]
lemma Point.xRep_sub_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP - some xQ yQ hQ).xRep =
      ![((yP + yQ + W.a₁ * xQ + W.a₃) ^ 2 + W.a₁ * (yP + yQ + W.a₁ * xQ + W.a₃) * (xP - xQ)
           - (W.a₂ + xP + xQ) * (xP - xQ) ^2) / (xP - xQ) ^ 2, 1] := by
  simp only [sub_eq_add_neg (some ..), neg_some hQ,
    add_of_X_ne (h₁ := hP) (h₂ := (nonsingular_neg ..).mpr hQ) hn, xRep_some,
    addX_of_X_ne hn]
  grind only [negY]
end Decidable
lemma finite_preimage_xRep (x : F) : {P : W.Point | P.xRep = ![x, 1]}.Finite := by
  rcases Set.eq_empty_or_nonempty {P : W.Point | P.xRep = ![x, 1]} with h | h
  · exact h ▸ Set.finite_empty
  choose Q hQ using h
  simp only [Set.mem_ofPred_eq] at hQ
  rw [show {P | P.xRep = ![x, 1]} = {Q, -Q} by ext : 1; simp [← hQ, Point.xRep_eq_xRep_iff]]
  simp
lemma finite_preimage_xRep0 (x : F) : {P : W.Point | P.xRep 0 = x}.Finite := by
  have : {P : W.Point | P.xRep 0 = x} ⊆ {P | P.xRep = ![x, 1]} ∪ {0} := by
    intro P hP
    match P with
    | 0 => simp
    | .some x' y h => simp_all [Point.xRep_some]
  exact (finite_preimage_xRep x).union (Set.finite_singleton 0) |>.subset this
lemma Point.sym2x_eq (P Q : W.Point) :
    P.sym2x Q = ![P.xRep 0 * Q.xRep 0, P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0,
      P.xRep 1 * Q.xRep 1] := by
  match P, Q with
  | 0, 0 => simp [Point.xRep_zero]
  | 0, .some x y h => simp [Point.xRep_zero, Point.xRep_some]
  | .some x y h, 0 => simp [Point.xRep_zero, Point.xRep_some]
  | .some x y h, .some x' y' h' => simp [Point.xRep_some]
private lemma Point.sym2x_P_P_eq_addSubMap (P : W.Point) :
    sym2x P P = fun i ↦ (addSubMap W i).eval <| P.sym2x 0 := by
  match P with
  | 0 =>
    simp only [sym2x_zero_zero, succ_eq_add_one, reduceAdd, addSubMap, Fin.isValue]
    ext i : 1
    fin_cases i <;> simp
  | some .. =>
    simp only [sym2x_some_some, succ_eq_add_one, reduceAdd, sym2x_some_zero, addSubMap, Fin.isValue]
    ext i : 1
    fin_cases i <;> simp [pow_two, two_mul]
section Decidable
variable [DecidableEq F]
private lemma Point.sym2x_P_add_P_zero (P : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + P) 0 = fun i ↦ (addSubMap W i).eval <| P.sym2x P := by
  match P with
  | 0 =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [add_zero, sym2x_zero_zero, one_smul, addSubMap]
    ext i : 1
    fin_cases i <;> simp
  | some x y h =>
    have Heq := (W.equation_iff x y).mp h.1
    have Hrs : (fun i ↦ (addSubMap W i).eval <| (some x y h).sym2x (some x y h)) =
          ![x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈,
            4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆, 0] := by
      ext i : 1
      fin_cases i <;> simp [addSubMap] <;> ring
    rw [Hrs]
    by_cases! H : y = W.negY x y
    · have H' := (den_duplication_eq_zero_iff h.1).mpr H
      rw [H', add_self_of_Y_eq H, sym2x_zero_zero]
      refine ⟨_, den_duplication_ne_zero_or_num_duplication_ne_zero h |>.neg_resolve_left H', ?_⟩
      simp
    · have H' := (den_duplication_eq_zero_iff h.1).not.mpr H
      refine ⟨_, H', ?_⟩
      simp [Point.sym2x_eq, Point.xRep_add_self_of_Y_ne h H, mul_div_cancel₀ _ H']
lemma Point.sym2x_add_sub_eq_addSubMap_sym2x (P Q : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + Q) (P - Q) = fun i ↦ (addSubMap W i).eval <| sym2x P Q := by
  rcases eq_or_ne P Q with rfl | hPQ
  · simpa using P.sym2x_P_add_P_zero
  rcases eq_or_ne Q (-P) with rfl | hPQ'
  · simpa [sym2x_neg_right, Point.sym2x_comm 0] using P.sym2x_P_add_P_zero
  match P, Q with
  | P, 0 =>  exact ⟨1, one_ne_zero, by simpa using P.sym2x_P_P_eq_addSubMap⟩
  | 0, Q =>
    refine ⟨1, one_ne_zero, ?_⟩
    simpa [sym2x_neg_right, sym2x_comm _ Q] using Q.sym2x_P_P_eq_addSubMap
  | some xP yP hP, some xQ yQ hQ =>
    have hxPQ : xP ≠ xQ := fun Heq ↦ by grind only [X_eq_iff.mp Heq]
    have Hrs : (fun i ↦ (addSubMap W i).eval <| (some xP yP hP).sym2x (some xQ yQ hQ)) =
        ![(xP * xQ) ^ 2 - W.b₄ * (xP * xQ) - W.b₆ * (xP + xQ) - W.b₈,
          2 * (xP + xQ) * (xP * xQ) + W.b₂ * (xP * xQ) + W.b₄ * (xP + xQ) + W.b₆,
          (xP - xQ) ^ 2] := by
      ext i : 1
      fin_cases i <;> simp [addSubMap]
      ring
    have : xP - xQ ≠ 0 := sub_ne_zero_of_ne hxPQ
    refine ⟨(xP - xQ) ^ 2, pow_ne_zero 2 this, ?_⟩
    have HeqP := (W.equation_iff xP yP).mp hP.1
    have HeqQ := (W.equation_iff xQ yQ).mp hQ.1
    rw [Hrs, Point.sym2x_eq, Point.xRep_add_of_X_ne hP hQ hxPQ, Point.xRep_sub_of_X_ne hP hQ hxPQ,
      b₂, b₄, b₆, b₈]
    ext i : 1
    fin_cases i <;> simp [field] <;> grobner
end Decidable
section AAV
open Height
variable [AdmissibleAbsValues F]
noncomputable def Point.naiveHeight (P : W.Point) : ℝ :=
  logHeight P.xRep
lemma Point.naiveHeight_eq_logHeight (P : W.Point) : P.naiveHeight = logHeight P.xRep :=
  rfl
lemma Point.naiveHeight_eq_logHeight₁ {P : W.Point} :
    P.naiveHeight = logHeight₁ (P.xRep 0) := by
  match P with
  | 0 => simp [naiveHeight, xRep]
  | some .. => simpa [naiveHeight] using (logHeight₁_eq_logHeight _).symm
variable (W)
lemma abs_logHeight_sym2x_sub_le :
    ∃ C, ∀ P Q : W.Point, |logHeight (P.sym2x Q) - (P.naiveHeight + Q.naiveHeight)| ≤ C := by
  obtain ⟨C, hC⟩ := abs_logHeight_sym2_sub_le F
  refine ⟨C, fun P Q ↦ ?_⟩
  rw [P.naiveHeight_eq_logHeight, Q.naiveHeight_eq_logHeight, Point.sym2x_eq]
  have H₁ := logHeight_fun_mul_eq P.xRep_ne_zero Q.xRep_ne_zero
  have H (v : Fin 2 → F) : ![v 0, v 1] = v := by ext i : 1; fin_cases i <;> simp
  have h₀ (P : W.Point) : ![P.xRep 0, P.xRep 1] ≠ 0 := H P.xRep ▸ P.xRep_ne_zero
  specialize hC (h₀ P) (h₀ Q)
  rw [H P.xRep, H Q.xRep] at *
  grind only [= abs.eq_1, = max_def]
variable [W.toAffine.IsElliptic]
theorem approx_parallelogram_law [DecidableEq F] :
    ∃ C, ∀ (P Q : W.Point),
      |(P + Q).naiveHeight + (P - Q).naiveHeight - 2 * (P.naiveHeight + Q.naiveHeight)| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := abs_logHeight_sym2x_sub_le W
  obtain ⟨C₂, hC₂⟩ := abs_logHeight_addSubMap_sub_two_mul_logHeight_le W
  refine ⟨3 * C₁ + C₂, fun P Q ↦ ?_⟩
  obtain ⟨t, ht₀, ht⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  replace ht := congrArg logHeight ht
  rw [Height.logHeight_smul_eq_logHeight _ ht₀] at ht
  have hPQ := hC₁ P Q
  have haddsub := hC₁ (P + Q) (P - Q)
  have hC := ht ▸ hC₂ (P.sym2x Q)
  generalize (P + Q).naiveHeight + (P - Q).naiveHeight = A at haddsub ⊢
  generalize logHeight ((P + Q).sym2x (P - Q)) = B at hC haddsub
  generalize logHeight (P.sym2x Q) = B' at hPQ hC
  generalize P.naiveHeight + Q.naiveHeight = A' at hPQ ⊢
  grind only [= abs.eq_1, = max_def]
end AAV
section Northcott
open Height
variable [AdmissibleAbsValues F]
instance [Northcott (logHeight₁ (K := F))] : Northcott (Point.naiveHeight (F := F) (W := W)) := by
  eta_expand
  simp only [Point.naiveHeight_eq_logHeight₁]
  rw [← Function.comp_def]
  have : Filter.TendstoCofinite fun P : W.Point ↦ P.xRep 0 :=
    (Filter.tendstoCofinite_iff_finite_preimage_singleton _).mpr finite_preimage_xRep0
  exact Northcott.comp_of_finite_fibers ..
variable [Northcott (logHeight₁ (K := F))]
variable (W) in
lemma finite_naiveHeight_le (B : ℝ) : {P : W.Point | P.naiveHeight ≤ B}.Finite :=
  Northcott.finite_le B
variable [DecidableEq F] [W.toAffine.IsElliptic]
theorem fg_point_from_index
    (h : (nsmulAddMonoidHom (α := W.Point) 2).range.FiniteIndex) : AddGroup.FG W.Point := by
  have H₂ (P : W.Point) : 0 ≤ P.naiveHeight := by
    rw [Point.naiveHeight_eq_logHeight P]
    positivity
  obtain ⟨C,hC⟩ := approx_parallelogram_law W
  exact AddCommGroup.fg_of_descent' h H₂ hC
end Northcott
end WeierstrassCurve.Affine
end

-- Module LocalParity
section
namespace MO96892.Descent
def cofactor {R : Type*} [CommRing R] (a b r x z : R) : R :=
  x^2 + (r+a)*x*z^2 + (r^2+a*r+b)*z^4
theorem simpleRoot_unit_or_unit {R : Type*} [CommRing R] [IsLocalRing R]
    (a b r x z : R) (hd : IsUnit (3*r^2+2*a*r+b))
    (hp : IsUnit x ∨ IsUnit z) :
    IsUnit (x-r*z^2) ∨ IsUnit (cofactor a b r x z) := by
  by_cases hz : IsUnit z
  · have id : cofactor a b r x z + (x-r*z^2)*(-(x+(2*r+a)*z^2)) =
        (3*r^2+2*a*r+b)*z^4 := by unfold cofactor; ring
    obtain hu | hu := IsLocalRing.isUnit_or_isUnit_of_isUnit_add (id.symm ▸ hd.mul (hz.pow 4))
    · exact Or.inr hu
    · exact Or.inl (isUnit_of_mul_isUnit_left hu)
  · have hx := hp.resolve_right hz
    have id : x-r*z^2+(r*z)*z = x := by ring
    obtain hu | hu := IsLocalRing.isUnit_or_isUnit_of_isUnit_add (id.symm ▸ hx)
    · exact Or.inl hu
    · exact (hz (isUnit_of_mul_isUnit_right hu)).elim
theorem simpleRoot_unit_squareclass {R : Type*} [CommRing R] [IsLocalRing R]
    (a b c r x z y : R)
    (hr : r^3+a*r^2+b*r+c=0)
    (hd : IsUnit (3*r^2+2*a*r+b)) (hp : IsUnit x ∨ IsUnit z)
    (hy : y^2=x^3+a*x^2*z^2+b*x*z^4+c*z^6) :
    ∃ u : Rˣ, IsSquare ((x-r*z^2) * (u : R)) := by
  obtain hu | hu := simpleRoot_unit_or_unit a b r x z hd hp
  · obtain ⟨v, hv⟩ := hu
    refine ⟨v⁻¹, 1, ?_⟩
    rw [← hv]
    simp
  · obtain ⟨v, hv⟩ := hu
    refine ⟨v, y, ?_⟩
    rw [hv]
    unfold cofactor
    linear_combination -z^6*hr - hy
theorem model_at_three {R : Type*} [CommRing R] (x : R) :
    (9*x+3)^3 - 80140234196187*(9*x+3) + 276094164364591510134 =
      729*(x^3+x^2-989385607360*x+378729662474470400) := by ring
theorem residual_roots :
    ((1 : ZMod 3)^3+1^2-989385607360*1+378729662474470400=0 ∧
      3*(1 : ZMod 3)^2+2*1-989385607360 ≠ 0) ∧
    ((4 : ZMod 5)^3-80140234196187*4+276094164364591510134=0 ∧
      3*(4 : ZMod 5)^2-80140234196187 ≠ 0) ∧
    ((28 : ZMod 53)^3-80140234196187*28+276094164364591510134=0 ∧
      3*(28 : ZMod 53)^2-80140234196187 ≠ 0) := by decide
end MO96892.Descent
end

-- Module LocalKummerField
section
namespace MO96892.Descent
private theorem one_add_nonunit_mul {R : Type*} [CommRing R] [IsLocalRing R]
    {z : R} (hz : ¬IsUnit z) (w : R) : IsUnit (1+z*w) := by
  have h : IsUnit ((1+z*w) + z*(-w)) := (by rw [show (1+z*w) + z*(-w) = 1 by ring]; exact isUnit_one)
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add h).resolve_right (fun hu => hz (isUnit_of_mul_isUnit_left hu))
theorem simpleRoot_squareclass_of_field_point {R F : Type*} [CommRing R] [IsLocalRing R]
    [Field F] (ι : R →+* F) (a b c r : R) (x y : F)
    (hr : r^3+a*r^2+b*r+c=0) (hd : IsUnit (3*r^2+2*a*r+b))
    (chart : (∃ s : R, ι s = x) ∨ (∃ s : R, ι s=x⁻¹ ∧ ¬IsUnit s ∧ x≠0))
    (hy : y^2=x^3+ι a*x^2+ι b*x+ι c) :
    ∃ u : Rˣ, IsSquare ((x-ι r) * ι (u : R)) := by
  rcases chart with ⟨s,rfl⟩ | ⟨s,hs,hns,hx⟩
  · obtain hu | hu := simpleRoot_unit_or_unit a b r s 1 hd (Or.inr isUnit_one)
    · simp only [one_pow, mul_one] at hu
      obtain ⟨u,hu⟩ := hu
      refine ⟨u⁻¹, 1, ?_⟩
      rw [← map_sub, ← hu, ← map_mul]
      simp
    · obtain ⟨u,hu⟩ := hu
      refine ⟨u,y,?_⟩
      rw [hu]
      have hroot := congrArg ι hr
      simp only [map_add,map_zero,map_mul,map_pow] at hroot
      simp only [cofactor,one_pow,mul_one,map_add,map_mul,map_pow]
      linear_combination -hroot - hy
  · obtain ⟨L,hL⟩ := one_add_nonunit_mul hns (-r)
    obtain ⟨N,hN⟩ := one_add_nonunit_mul hns (a+s*(b+s*c))
    refine ⟨L⁻¹*N,y/x,?_⟩
    have hl : ι (L : R) ≠ 0 := (L.isUnit.map ι).ne_zero
    have hLi : ι (↑L⁻¹ : R) = (ι (L : R))⁻¹ := by
      change ((Units.map ι.toMonoidHom L)⁻¹ : Fˣ).val = ((Units.map ι.toMonoidHom L).val)⁻¹
      exact Units.val_inv_eq_inv_val _
    have hxL : x * ι (L : R) = x-ι r := by
      rw [hL]
      simp only [map_add,map_mul,map_neg,map_one,hs]
      field_simp
      ring
    have hyN : x^3 * ι (N : R) = y^2 := by
      rw [hN,hy]
      simp only [map_add,map_mul,map_one,hs]
      field_simp
      ring
    calc
      (x-ι r)*ι (↑(L⁻¹*N) : R) = (x*ι (L : R))*((ι (L : R))⁻¹*ι (N : R)) := by
        rw [hxL,Units.val_mul,map_mul,hLi]
      _ = x*ι (N : R) := by field_simp
      _ = y/x * (y/x) := by
        field_simp
        linear_combination hyN
end MO96892.Descent
end

-- Module UnramifiedKummer
section
namespace MO96892.Descent
private def discA : ℤ := -80140234196187
private def discB : ℤ := 276094164364591510134
private def support : ℤ := 2*3*5*13*53*73*8221
private theorem unit_derivative {R : Type*} [CommRing R] (r : R)
    (hr : r^3+(discA:R)*r+discB=0) (hs : IsUnit (support : R)) :
    IsUnit (3*r^2+(discA:R)) := by
  have he : (4*discA^3+27*discB^2 : ℤ) ∣ support^19 := by decide +kernel
  have ha := map_dvd (Int.castRingHom R) he
  simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom] at ha
  have hdisc : IsUnit (4*(discA:R)^3+27*(discB:R)^2) := isUnit_of_dvd_unit ha (hs.pow 19)
  have heq : (3*r^2+(discA:R))*(4*(discA:R)^2+6*(discA:R)*r^2-9*(discB:R)*r) =
      4*(discA:R)^3+27*(discB:R)^2 := by
    linear_combination (18*(discA:R)*r-27*(discB:R))*hr
  exact isUnit_of_mul_isUnit_left (heq ▸ hdisc)
private theorem val_chart {F : Type*} [Field F] (V : ValuationSubring F) (x : F) :
    (∃ s : V, V.toSubring.subtype s = x) ∨
     (∃ s : V, V.toSubring.subtype s = x⁻¹ ∧ ¬IsUnit s ∧ x≠0) := by
  by_cases hx : x ∈ V
  · exact Or.inl ⟨⟨x,hx⟩,rfl⟩
  · have hi := (V.mem_or_inv_mem x).resolve_left hx
    have hn : x ≠ 0 := fun h => hx (h ▸ V.zero_mem)
    refine Or.inr ⟨⟨x⁻¹,hi⟩,rfl,?_,hn⟩
    intro hu
    obtain ⟨u,he⟩ := hu
    have hv := congrArg (fun a : V => (a:F)) he
    have hi' : ((u : V) : F)⁻¹ = ((↑u⁻¹ : V) : F) := by
      change (((Units.map V.toSubring.subtype.toMonoidHom u : Fˣ) : F))⁻¹ = _
      exact (Units.val_inv_eq_inv_val _).symm
    apply hx
    have h0 : x = ((↑u⁻¹ : V) : F) := by rw [←hi',hv]; exact (inv_inv _).symm
    exact h0 ▸ (↑u⁻¹ : V).property
theorem unit_squareclass_away {F : Type*} [Field F] (V : ValuationSubring F)
    (r : V) (x y : F) (hunit : IsUnit ((2*3*5*13*53*73*8221 : ℤ) : V))
    (hr : r^3-80140234196187*r+276094164364591510134=0)
    (hp : y^2=x^3-80140234196187*x+276094164364591510134) :
    ∃ u : Vˣ, IsSquare ((x-(r:F))*((u:V):F)) := by
  have hr' : r^3+(discA:V)*r+discB=0 := by simpa [discA,discB,sub_eq_add_neg] using hr
  apply simpleRoot_squareclass_of_field_point (R := V) (F := F) V.subtype 0 (discA:V) (discB:V) r x y
  · simpa using hr'
  · simpa using unit_derivative r hr' hunit
  · exact val_chart V x
  · simp only [map_zero,zero_mul,add_zero,map_intCast]
    simpa [discA,discB,sub_eq_add_neg] using hp
end MO96892.Descent
end

-- Module GlobalMembership
section
namespace MO96892.Descent
open IsDedekindDomain
open scoped NumberField
section
variable {K : Type*} [Field K] [NumberField K]
def supportSet (K : Type*) [Field K] [NumberField K] : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | ((2*3*5*13*53*73*8221 : ℤ) : 𝓞 K) ∈ v.asIdeal}
private theorem val_unit_mod (w : HeightOneSpectrum (𝓞 K)) (u : (w.valuation K).valuationSubringˣ) :
    w.valuationOfNeZeroMod 2 (QuotientGroup.mk (Units.map (w.valuation K).valuationSubring.subtype.toMonoidHom u)) = 1 := by
  let V := (w.valuation K).valuationSubring
  let v := Units.map V.subtype.toMonoidHom u
  have hu : w.valuation K (v:K) = 1 :=
    (Valuation.mem_unitGroup_iff K (w.valuation K) v).mp (V.unitGroupMulEquiv.symm u).property
  have h : w.valuationOfNeZero v=1 := by
    apply WithZero.coe_inj.mp
    rw [HeightOneSpectrum.valuationOfNeZero_eq]
    exact hu
  change Multiplicative.ofAdd ((Multiplicative.toAdd (w.valuationOfNeZero v) : ℤ) : ZMod 2) = 1
  simp [h]
private theorem val_square_mod (w : HeightOneSpectrum (𝓞 K)) (g : Kˣ)
    (h : ∃ u : (w.valuation K).valuationSubringˣ,
      IsSquare ((g:K) * ((u:(w.valuation K).valuationSubring):K))) :
    w.valuationOfNeZeroMod 2 (QuotientGroup.mk g) = 1 := by
  let V := (w.valuation K).valuationSubring
  obtain ⟨u,s,hs⟩ := h
  let v := Units.map V.subtype.toMonoidHom u
  have sne : s≠0 := by
    intro he
    exact (mul_ne_zero g.ne_zero v.ne_zero) (hs.trans (by simp [he]))
  have hgu : g*v = (Units.mk0 s sne)^2 := by ext; simpa [v,pow_two] using hs
  have hq : QuotientGroup.mk (g*v) = (1 : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) :=
    (QuotientGroup.eq_one_iff _).mpr ⟨Units.mk0 s sne,hgu.symm⟩
  have hh := congrArg (w.valuationOfNeZeroMod 2) hq
  rw [QuotientGroup.mk_mul,map_mul,map_one,val_unit_mod w u,mul_one] at hh
  exact hh
theorem kummer_mem_supported (r : 𝓞 K) (x y : K) (g : Kˣ) (hg : (g:K)=x-(r:K))
    (hr : r^3-80140234196187*r+276094164364591510134=0)
    (hp : y^2=x^3-80140234196187*x+276094164364591510134) :
    QuotientGroup.mk g ∈ selmerGroup (K:=K) (S:=supportSet K) (n:=2) := by
  intro w hw
  apply val_square_mod w g
  let V := (w.valuation K).valuationSubring
  let R : V := ⟨(r:K), w.valuation_le_one (K:=K) r⟩
  let D : ℤ := 2*3*5*13*53*73*8221
  have hdv : w.valuation K (D:K)=1 := by
    have h := (w.valuation_eq_one_iff_notMem (K:=K) (r:=(D:𝓞 K))).mpr hw
    simpa using h
  have hunit : IsUnit (D:V) := by
    apply (Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.integer.integers (w.valuation K))).mpr
    exact hdv
  have hr' : R^3-80140234196187*R+276094164364591510134=0 := by
    apply Subtype.ext
    exact congrArg (fun t : 𝓞 K => (t:K)) hr
  rw [hg]
  exact unit_squareclass_away V R x y hunit hr' hp
end
end MO96892.Descent
end

-- Module NormFormula
section
namespace MO96892.DescentNorm
open Polynomial
private theorem norm_sub_root {K : Type*} [Field K] (f : K[X]) (hf : f.Monic) (x : K) :
    Algebra.norm K (algebraMap K (AdjoinRoot f) x - AdjoinRoot.root f) = f.eval x := by
  classical
  let b := AdjoinRoot.powerBasis hf.ne_zero
  rw [Algebra.norm_eq_matrix_det b.basis, map_sub, AlgHom.commutes]
  change (Matrix.scalar _ x - Algebra.leftMulMatrix b.basis b.gen).det = _
  rw [← Matrix.eval_charpoly, charpoly_leftMulMatrix, AdjoinRoot.minpoly_powerBasis_gen_of_monic hf]
def reducedCubic : Cubic ℚ := ⟨1, -1, -1606, 17470⟩
def symmetricNorm {K : Type*} [CommRing K] (a b c s t u : K) : K :=
  a^3 + a^2*b*s + a^2*c*(s^2-2*t) + a*b^2*t + a*b*c*(s*t-3*u) +
  a*c^2*(t^2-2*s*u) + b^3*u + b^2*c*s*u + b*c^2*t*u + c^3*u^2
private theorem conjugates {K : Type*} [CommRing K] (a b c x y z : K) :
    (a+b*x+c*x^2)*(a+b*y+c*y^2)*(a+b*z+c*z^2) =
      symmetricNorm a b c (x+y+z) (x*y+x*z+y*z) (x*y*z) := by
  unfold symmetricNorm
  ring
noncomputable abbrev RootAlgebra := AdjoinRoot reducedCubic.toPoly
noncomputable abbrev root := AdjoinRoot.root reducedCubic.toPoly
noncomputable def elt (a b c : ℚ) : RootAlgebra :=
  algebraMap ℚ RootAlgebra a + algebraMap ℚ RootAlgebra b * root +
    algebraMap ℚ RootAlgebra c * root^2
theorem fieldNormFormula [Fact (Irreducible reducedCubic.toPoly)] (a b c : ℚ) :
    Algebra.norm ℚ (elt a b c) = symmetricNorm a b c 1 (-1606) (-17470) := by
  classical
  let F := reducedCubic.toPoly
  let L := AdjoinRoot F
  let E := AlgebraicClosure ℚ
  let ι := algebraMap ℚ E
  have hm : F.Monic := Cubic.monic_of_a_eq_one rfl
  let : FiniteDimensional ℚ L := (AdjoinRoot.powerBasis hm.ne_zero).finite
  have hd : Module.finrank ℚ L = 3 := by
    change Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {F}) = 3
    rw [finrank_quotient_span_eq_natDegree]
    exact Cubic.natDegree_of_a_ne_zero one_ne_zero
  let e : (L →ₐ[ℚ] E) ≃ Fin 3 := Fintype.equivOfCardEq (by simp [hd])
  let σ := e.symm
  have hn (z : L) : ι (Algebra.norm ℚ z) = σ 0 z * σ 1 z * σ 2 z := by
    rw [show ι (Algebra.norm ℚ z) = ∏ φ : L →ₐ[ℚ] E, φ z from
      Algebra.norm_eq_prod_embeddings ℚ E z]
    exact (Fintype.prod_equiv e (fun φ => φ z) (fun j => σ j z)
      (by intro φ; simp [σ])).trans (Fin.prod_univ_three _)
  have hp (d : ℚ) :
      (ι d - σ 0 root)*(ι d - σ 1 root)*(ι d - σ 2 root) =
        ι d^3 - ι d^2 - 1606*ι d + 17470 := by
    have h := hn (algebraMap ℚ L d - root)
    rw [show Algebra.norm ℚ (algebraMap ℚ L d - root) = F.eval d from norm_sub_root F hm d] at h
    have hz (j : Fin 3) : σ j (algebraMap ℚ L d - root) = ι d - σ j root := by
      exact (map_sub (σ j) _ _).trans (by rw [AlgHom.commutes])
    rw [hz 0, hz 1, hz 2] at h
    simpa [F, reducedCubic, Cubic.toPoly, sub_eq_add_neg, map_ofNat, ι] using h.symm
  have H := hp 0
  have H1 := hp 1
  have H2 := hp (-1)
  simp only [map_zero, map_one, map_neg] at H H1 H2
  have hs : σ 0 root + σ 1 root + σ 2 root = 1 := by linear_combination -H1/2-H2/2+H
  have ht : σ 0 root*σ 1 root + σ 0 root*σ 2 root + σ 1 root*σ 2 root = -1606 := by
    linear_combination H1/2-H2/2
  have hu : σ 0 root*σ 1 root*σ 2 root = -17470 := by linear_combination -H
  have he (j : Fin 3) : σ j (elt a b c) =
      ι a + ι b * σ j root + ι c * (σ j root)^2 := by
    have hc (d : ℚ) : σ j (algebraMap ℚ RootAlgebra d) = ι d := (σ j).commutes d
    simp only [elt, map_add, map_mul, map_pow]
    exact congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (hc a) (congrArg (· * σ j root) (hc b)))
      (congrArg (· * (σ j root)^2) (hc c))
  apply ι.injective
  rw [hn, he 0, he 1, he 2, conjugates, hs, ht, hu]
  simp [symmetricNorm, ι] <;> ring
theorem pointNorm [Fact (Irreducible reducedCubic.toPoly)] (x y : ℚ)
    (hp : y^2 = x^3 - 80140234196187*x + 276094164364591510134) :
    Algebra.norm ℚ (elt (x+13742691) (-137016) (-12789)) = y^2 := by
  rw [fieldNormFormula, hp]
  unfold symmetricNorm
  ring
end MO96892.DescentNorm
end

-- Module NormData
section
namespace MO96892.DescentNorm
def coefficients : Fin 17 → ℤ × ℤ × ℤ
  | 0 => (-13, 0, 0)
  | 1 => (497, -33, -1)
  | 2 => (-2098315045881233953371206259206983011465343151664024430230669339565835199630090996534681065172055372205760706544692068711154530121361554580543555902217955641572132244854586033213519251695073947333268570456624532830718240462422522411507451119688498239152771008195987423465729559727258647050216677994105992620076087736555444246343739665203, 130101707395537160143288800692765226055823887907052844511796859879685858737444422240924982656861824326075957714848267604926037992510337283486178260454757193827656233819733184343525930537832371704553568892579793829184456585640537127999911646864466289176753040814789544942922374710384328101223768572512904444908175582724345293603700302600, 4013543534872938050372219800310838832391814078846605913432119690560370691542381119344399643412872924270796092427229359593135244685858518355222008071159261329972753463255574689411555348443586212088740256165720158273893336132223281412748956067825879346751944861103999948776309637408537600993852634429978213613250985062756285398392429174)
  | 3 => (-69590910344900168193820696377379459377509865112198904366595261396069490769005091851702914608156857560160517650519773478021140775258655677166921090885560703726863556904105968914830226, 4314841221223230131614301936655512349384848985064002022230730625497196516022050838039459056509992942785057583989612089536482236462325879508683685109436390597157684111029397676989081, 133109729565607494518371610733825668825051739814875156074080302811686438220382207844917399303424212060404631004538658869347140560704385787290325014815294698912971998419651353694616)
  | 4 => (-3910014011735815715321902792989168857549608264952677732775019748530673520358144207050688532565481265599504419383570141175439222281434601024213025532488148325444947227207897451037503074085906351070734488273119, 242432374426245347815465591815631890052678653521848147530650180562204545715534989170788942299305127955752294364525216920567863820398065108824128287754918517696657753122928670343597068439851767089111288556256, 7478863333162754398004405230858167739455774376996728697601326743297600984668596174769848162428829242285626534904346504696172892984566115518491137321936508348500170166387779722812961054239653788658637054213)
  | 5 => (543833536933135003221278972505233561203759370838481754529599963990733607141212202985854362667362136491587785747665782324297218900142205563309401, -33719279587131877765454537445909668585986508607099368811162095329720506991755149044142565498463829103788460611890098291465848700181951232756272, -1040215376851760628292438650286771454728924062665928270920802534660567736392528226463533205800644819722246804043421810968182108172918700197432)
  | 6 => (724888279605286824008204120448924731009988472032104459706945290159514783500923696404674962979714184296214652586063828799413624316601191075486123559955029721211064876146781188817798231918799526377121939726823150026564428931481245418922921139987077252611243962833355267017362147143291, -44945206408723105559995374152220396672812003617863622714464643338131806146890497110193565275102905664575597731999553770225910589624165983737982142553997698903731322119395068655767638008793078909447277747956828016775884417076874955148361729204196530748000943687367377936137023940227, -1386527096503333135821795986486124765075044633972179898492661014831693868216761657691871337906624764907370203055698709686220556983858539030358164277655525561141545466518378275207828394739049343776377933632972191756319424564610495173488559485989248018698722019016439239904566667317)
  | 7 => (-143640112933531360608614738715143871714393553609210782202698825397681340086041280247290836680669705019535662877261175618505974600243601541554555513391221084290200015386285263648460019693583921132754259859308408527182833884414836220239015826040103181993673181422950641712975, 8906109680632749627252493877995256248020258949950920305483531703796736987797853055820253122937407169249624644730528703019286751505653162816248311019440222025057925214620081199625421738035499187475236492933572306046923671612123403377725114924656349655802417540784880752573, 274747039413558160222277703254306081333009539956717875877202296968213775171743168207645251944480199434064074882855137714820194396142173871454986320488256772505747776302355626954872729781598728876521369582310950184352688057760670902298455251395585384905538299416554833767)
  | 8 => (25772767750177882747011515424335131685828414745045187243262669689348114900594407852464385947745442579043535614211296351, -188640377182615016555173737340109717066293935456376146421024036284534468431711603102988909587887568935045968215897966, -17436055448190778368303357163384240957247481920884795133928640746036882592352083334750323070603988218875620396084272)
  | 9 => (8528154973085309651255803081647758788376010716499735023522679179487842352118712066262126841045007244185447161346766682812049236995317639804287409393821512873132868562530336153992400830127713682441021085855392209, -62420706475481402676724006723504865438877141170915789761619060926265891670141157702086786083242718012119007495149132631810534396828558239940675413292067149252649509951439494484794142542530228518962456996347578, -5769554299438914163036789406871381888947604626213238664267793530249964213751677374259108151965899584474914305791182354319604937267468338442598522437722236115410949296292797429765407203715965428990683299839478)
  | 10 => (-146181419476178878955784730993643696528942518189346727405138378681503308427145856691448267305906593629044306554757193310957304979901067071100536513768136502405671672721795492678788105972286734070197468292395394774798970330938865804535013330805533, 9063678164384929420325155943641882237573691091131719092283973184842973345615454054557417445895853115995872204508124535436024529313343360537832878164321879568777297338331215297069957080993628845501683305106159813319737371942428883451812465275134, 279607913124774236798040076668792902578035586808742525420072489091169344228131501287362461008217318823693384210973288050326066134191254166538111500951673412336699810588939367085751660102301417463223649488768191207551557831399737926802214728618)
  | 11 => (981638722205450294802347432847463548881663680804365611014149236103877685278911320176551557748671, -7184975265709221448889582686005884034654428626970626030465563932475142303575637258442820720114, -664108230686525401420262595719933693312108793594693335063694922151492357954100302009108999340)
  | 12 => (-39978483680903068920221996041061243681463088123466947591, 2478783629836538760730308639358229564643019027414784767, 76468681395802970440624097070173299654972096421987587)
  | 13 => (33950892762618911117730433171541384432630925203829667177996636628218749, -248499085488509166600090731608382245019432827245647426855740975209364, -22968803912048467434405920923257166783932916689720930870047511378756)
  | 14 => (-492834418236793969496623468326751069601482155978643708740740737181085299035805093, 30557184156759989132477671376787270239410771102825704537795383625950807239072396, 942667020836444437680216534928265926540714467035452473507524300625757931234684)
  | 15 => (-6231261413, 45609213, 4215627)
  | _ => (7523828353336761325281598491074931548914408942536408226605738052350782933195193941990503879618858190260056377254918307215144981961419259763951444037671510674107457980814293577990774640475175633565921688683165801465024898651933527348331655969403, -55069670133542562942726476895120579842577409829842183550788477915750269481205939884728033799226697858489373329002317698860613455106171734854272468284476694213219593516849221425252724311387560202551326278657504955615671734425527054344651999065, -5090097021129763975012825051555214707229782843426467075636857477865970863964164038277556193828951889046503087855881164895607012977956984258626461064462598366875078083834220471967051953604609412549820035688631250314691132783579654164208919239)
def rationalNorm (i : Fin 17) : ℤ :=
  ![-1, 1, -1, 2, -2, -3, -3, -5, 5, 13, -169, 53, 53, 73, -5329, 8221, 8221] i
end MO96892.DescentNorm
end

-- Module NormGenerators
section
namespace MO96892.DescentNorm
noncomputable def representative (i : Fin 17) : RootAlgebra :=
  let (a,b,c) := coefficients i
  elt (a/13) (b/13) (c/13)
private theorem coeffNorm (i : Fin 17) :
    symmetricNorm (coefficients i).1 (coefficients i).2.1 (coefficients i).2.2
      1 (-1606) (-17470) = 13^3 * rationalNorm i := by
  fin_cases i <;> decide +kernel
theorem representative_norm [Fact (Irreducible reducedCubic.toPoly)] (i : Fin 17) :
    Algebra.norm ℚ (representative i) = (rationalNorm i : ℚ) := by
  have h := congrArg (fun n : ℤ => (n : ℚ)) (coeffNorm i)
  simp only [symmetricNorm] at h
  push_cast at h
  unfold representative
  rw [fieldNormFormula]
  unfold symmetricNorm
  linear_combination h / 2197
theorem encodedPointSquare [Fact (Irreducible reducedCubic.toPoly)]
    (x y : ℚ) (u : RootAlgebra) (hu : u ≠ 0) (bit : Fin 17 → ℕ)
    (hp : y^2 = x^3 - 80140234196187*x + 276094164364591510134)
    (encoded : elt (x+13742691) (-137016) (-12789) = u^2 * ∏ i, representative i ^ bit i) :
    IsSquare (∏ i, (rationalNorm i : ℚ)^bit i) := by
  have hm : reducedCubic.toPoly.Monic := Cubic.monic_of_a_eq_one rfl
  letI : FiniteDimensional ℚ RootAlgebra := (AdjoinRoot.powerBasis hm.ne_zero).finite
  have hd : (Algebra.norm ℚ u) ≠ 0 := by
    exact Algebra.norm_ne_zero_iff.mpr hu
  have h := congrArg (Algebra.norm ℚ) encoded
  rw [pointNorm x y hp] at h
  simp only [map_mul, map_pow, map_prod, representative_norm] at h
  refine ⟨y / Algebra.norm ℚ u, ?_⟩
  field_simp
  linear_combination -h
end MO96892.DescentNorm
end

-- Module ResidueCharacters
section
namespace MO96892.ResidueCharacters
def prime : Fin 17 → ℕ := ![7, 11, 17, 23, 29, 31, 43, 43, 43, 47, 47, 47, 59, 79, 79, 83, 97]
def residueRoot : Fin 17 → ℕ := ![3, 10, 16, 13, 23, 17, 4, 16, 24, 20, 37, 38, 52, 43, 56, 31, 35]
def characters : Matrix (Fin 17) (Fin 17) (ZMod 2) :=
  ![![1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0], ![1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1], ![1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0], ![0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1], ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1], ![1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0], ![1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0], ![1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1], ![1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1], ![1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0], ![1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1], ![1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0], ![1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0], ![1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0], ![0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0]]
private def decode : Matrix (Fin 17) (Fin 17) (ZMod 2) :=
  ![![0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1], ![1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0], ![1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0], ![1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1], ![1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0], ![1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1], ![0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1], ![0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1], ![1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0], ![0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1], ![1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1], ![0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0], ![1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0], ![0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0]]
theorem simple_roots (i : Fin 17) :
    let p := prime i
    let r : ZMod p := residueRoot i
    Nat.Prime p ∧ r^3-r^2-1606*r+17470=0 ∧ 3*r^2-2*r-1606≠0 := by
  fin_cases i <;> decide +kernel
private theorem decode_mul : decode * characters = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel
theorem characters_injective : Function.Injective characters.mulVec := by
  intro v w h
  have h' := congrArg decode.mulVec h
  simpa only [Matrix.mulVec_mulVec, decode_mul, Matrix.one_mulVec] using h'
end MO96892.ResidueCharacters
end

-- Module GeneratorResidues
section
namespace MO96892.ResidueCharacters
open MO96892.DescentNorm
def integralGenerator {R : Type*} [CommRing R] (i : Fin 17) (t : R) : R :=
  let (a,b,c) := coefficients i
  13*((a : R)+(b : R)*t+(c : R)*t^2)
theorem generator_euler_values (j i : Fin 17) :
    let p := prime j
    let r : ZMod p := residueRoot j
    integralGenerator i r ^ ((p-1)/2) =
      if characters j i = 0 then (1 : ZMod p) else -1 := by
  fin_cases j <;> fin_cases i <;> decide +kernel
end MO96892.ResidueCharacters
end

-- Module DetectSquares
section
namespace MO96892.ResidueCharacters
open scoped BigOperators
private def signValue {R : Type*} [Ring R] (a : ZMod 2) : R := if a=0 then 1 else -1
private theorem signValue_add {R : Type*} [Ring R] (a b : ZMod 2) :
    signValue (a+b) = (signValue a : R)*signValue b := by
  have h : (1:ZMod 2) + 1 = 0 := by decide
  have two : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases two a with rfl|rfl <;> rcases two b with rfl|rfl <;>
    simp [signValue, h]
private theorem signValue_sum {R : Type*} [CommRing R] (f : Fin 17 → ZMod 2)
    (s : Finset (Fin 17)) :
    signValue (∑ i ∈ s, f i) = ∏ i ∈ s, (signValue (f i) : R) := by
  induction s using Finset.induction_on with
  | empty => simp [signValue]
  | insert i s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, signValue_add, ih]
def maskVector (v : BitVec 17) (i : Fin 17) : ZMod 2 := if v.getLsbD i.val then 1 else 0
def integralProduct {R : Type*} [CommRing R] (v : BitVec 17) (r : R) : R :=
  ∏ i : Fin 17, if v.getLsbD i.val then integralGenerator i r else 1
theorem detected_by_squares (v : BitVec 17)
    (hs : ∀ j, IsSquare (integralProduct v (residueRoot j : ZMod (prime j)))) :
    maskVector v = 0 := by
  apply characters_injective
  rw [Matrix.mulVec_zero]
  funext j
  let r : ZMod (prime j) := residueRoot j
  let h := (prime j - 1) / 2
  have hn : ∀ k : Fin 17, ∀ x : ZMod (prime k), (x*x)^((prime k - 1) / 2) ≠ -1 := by
    intro k
    fin_cases k
    · exact (by decide +kernel : ∀ x : ZMod 7, (x*x)^3 ≠ -1)
    · exact (by decide +kernel : ∀ x : ZMod 11, (x*x)^5 ≠ -1)
    · exact (by decide +kernel : ∀ x : ZMod 17, (x*x)^8 ≠ -1)
    · exact (by decide +kernel : ∀ x : ZMod 23, (x*x)^11 ≠ -1)
    · exact (by decide +kernel : ∀ x : ZMod 29, (x*x)^14 ≠ -1)
    · exact (by decide +kernel : ∀ x : ZMod 31, (x*x)^15 ≠ -1)
    · exact (by decide +kernel : ∀ x : ZMod 43, (x*x)^21 ≠ -1)
    · exact (by decide +kernel : ∀ x : ZMod 43, (x*x)^21 ≠ -1)
    · exact (by decide +kernel : ∀ x : ZMod 43, (x*x)^21 ≠ -1)
    · exact (by decide +kernel : ∀ x : ZMod 47, (x*x)^23 ≠ -1)
    · exact (by decide +kernel : ∀ x : ZMod 47, (x*x)^23 ≠ -1)
    · exact (by decide +kernel : ∀ x : ZMod 47, (x*x)^23 ≠ -1)
    · exact (by decide +kernel : ∀ x : ZMod 59, (x*x)^29 ≠ -1)
    · exact (by decide +kernel : ∀ x : ZMod 79, (x*x)^39 ≠ -1)
    · exact (by decide +kernel : ∀ x : ZMod 79, (x*x)^39 ≠ -1)
    · exact (by decide +kernel : ∀ x : ZMod 83, (x*x)^41 ≠ -1)
    · exact (by decide +kernel : ∀ x : ZMod 97, (x*x)^48 ≠ -1)
  have hz : integralProduct v r ^ h = signValue ((characters.mulVec (maskVector v)) j) := by
    change (∏ i : Fin 17, if v.getLsbD i.val then integralGenerator i r else 1)^h =
      signValue (∑ i : Fin 17, characters j i * maskVector v i)
    rw [signValue_sum, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    cases hv : v.getLsbD i.val <;> simp only [maskVector, hv, Bool.false_eq_true, ↓reduceIte,
      one_pow, mul_zero, mul_one, signValue, if_true]
    exact generator_euler_values j i
  have hne : (integralProduct v r)^h ≠ -1 := by
    obtain ⟨x,hx⟩ := hs j
    change integralProduct v (residueRoot j : ZMod (prime j)) ^ ((prime j - 1)/2) ≠ -1
    rw [hx]
    exact hn j x
  change characters.mulVec (maskVector v) j = 0
  by_contra ht
  apply hne
  rw [hz, signValue, if_neg ht]
end MO96892.ResidueCharacters
end

-- Module ResidueSpecialization
section
namespace MO96892.ResidueCharacters
open Polynomial
variable {p : ℕ} [Fact p.Prime]
theorem lift_residue (F : ℤ[X]) (a : ZMod p) (ha : aeval a F = 0)
    (hd : aeval a F.derivative ≠ 0) :
    ∃ z : ℤ_[p], aeval z F = 0 ∧ PadicInt.toZMod z = a := by
  let r : ℤ_[p] := a.val
  have hr : PadicInt.toZMod r = a := by simp [r]
  have red (G : ℤ[X]) : PadicInt.toZMod (aeval r G) = aeval a G := by
    rw [← hr]
    exact (Polynomial.aeval_algHom_apply (PadicInt.toZMod.toIntAlgHom) r _).symm
  have small (b : ℤ_[p]) : ‖b‖ < 1 ↔ PadicInt.toZMod b = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]
  have hunit : ‖aeval r F.derivative‖ = 1 :=
    le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun h => hd ((red _).symm.trans ((small _).mp h)))
  have hlt : ‖aeval r F‖ < ‖aeval r F.derivative‖ ^ 2 := by
    rw [hunit,one_pow,small,red,ha]
  obtain ⟨z,hz,hs,_,_⟩ := hensels_lemma hlt
  rw [hunit, small,map_sub,hr,sub_eq_zero] at hs
  exact ⟨z,hz,hs⟩
theorem reduction_square {a : ℤ_[p]}
    (h : IsSquare (algebraMap ℤ_[p] ℚ_[p] a)) : IsSquare (PadicInt.toZMod a) := by
  obtain ⟨x,hx⟩ := h
  have hxx : ‖x‖ ^ 2 ≤ 1 := by
    rw [← norm_pow, pow_two, ← hx]
    exact a.property
  let y : ℤ_[p] := ⟨x, by nlinarith [norm_nonneg x]⟩
  have hy : algebraMap ℤ_[p] ℚ_[p] y = x := rfl
  have ha : a = y*y := by
    apply (IsFractionRing.injective ℤ_[p] ℚ_[p])
    rw [map_mul,hy,hx]
  exact ⟨PadicInt.toZMod y, by rw [ha,map_mul]⟩
end MO96892.ResidueCharacters
end

-- Module GlobalSquares
section
namespace MO96892.ResidueCharacters
open Polynomial MO96892.DescentNorm
private noncomputable def equationZ : ℤ[X] := X^3-X^2-C 1606*X+C 17470
private theorem map_integralGenerator {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (i : Fin 17) (t : A) :
    f (integralGenerator i t) = integralGenerator i (f t) := by
  simp [integralGenerator, map_ofNat]
private theorem map_integralProduct {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (v : BitVec 17) (t : A) :
    f (integralProduct v t) = integralProduct v (f t) := by
  simp only [integralProduct, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  split <;> simp [map_integralGenerator]
private theorem specialized_square (j : Fin 17) (v : BitVec 17)
    (h : IsSquare (integralProduct v root)) :
    IsSquare (integralProduct v (residueRoot j : ZMod (prime j))) := by
  let p := prime j
  let a : ZMod p := residueRoot j
  obtain ⟨hp,hr,hd⟩ := simple_roots j
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨z, hz, haz⟩ := lift_residue equationZ a
    (by simpa [equationZ, map_ofNat, a] using hr)
    (by simpa [equationZ, map_ofNat, a, derivative_sub, derivative_add, derivative_pow] using hd)
  have hpoly : z^3 - z^2 - 1606*z + 17470 = 0 := by simpa [equationZ, map_ofNat, a] using hz
  have hq : (z : ℚ_[p])^3 - (z : ℚ_[p])^2 - 1606*(z : ℚ_[p])+17470 = 0 := by
    simpa only [map_zero, map_add, map_sub, map_mul, map_pow, map_ofNat, PadicInt.algebraMap_apply]
      using congrArg (algebraMap ℤ_[p] ℚ_[p]) hpoly
  let e : RootAlgebra →+* ℚ_[p] := AdjoinRoot.lift (algebraMap ℚ _) (z : ℚ_[p])
    (by simpa [reducedCubic,Cubic.toPoly,sub_eq_add_neg,map_ofNat] using hq)
  have hroot : e root = (z : ℚ_[p]) := AdjoinRoot.lift_root _
  have hh := h.map e
  rw [map_integralProduct, hroot] at hh
  have hh' : IsSquare (algebraMap ℤ_[p] ℚ_[p] (integralProduct v z)) := by
    rw [map_integralProduct]; exact hh
  have hh'' := reduction_square hh'
  simpa only [map_integralProduct, haz] using hh''
theorem generator_squareclass_independence (v : BitVec 17)
    (h : IsSquare (integralProduct v root)) : maskVector v = 0 :=
  detected_by_squares v (fun j => specialized_square j v h)
end MO96892.ResidueCharacters
end

-- Module CubicModel
section
namespace MO96892.Descent
def descentRoot {F : Type*} [CommRing F] (t : F) : F :=
  12789*t^2 + 137016*t - 13742691
theorem descentRoot_cubic {F : Type*} [CommRing F] (t : F)
    (ht : t^3-t^2-1606*t+17470=0) :
    (descentRoot t)^3-80140234196187*(descentRoot t)+276094164364591510134=0 := by
  unfold descentRoot
  linear_combination (2091749925069*t^3 + 69322152865077*t^2 - 2594251677284190*t - 69721200069702966) * ht
theorem recover_reduced {F : Type*} [CommRing F] (t : F)
    (ht : t^3-t^2-1606*t+17470=0) :
    -1421*(descentRoot t)^2 - 7377114183*(descentRoot t) + 75929429820303018 = 29743875345600*t := by
  unfold descentRoot
  linear_combination (-232416658341*t - 5212446505749) * ht
end MO96892.Descent
end

-- Module CubicArithmetic
section
namespace MO96892.Descent
open Polynomial
local instance bundleInstCubicArithmetic12 : Fact (Nat.Prime 19) := ⟨by decide⟩
noncomputable def originalZ : ℤ[X] := X^3 - C 80140234196187 * X + C 276094164364591510134
noncomputable def reducedZ : ℤ[X] := X^3 - X^2 - C 1606 * X + C 17470
noncomputable def original : ℚ[X] := originalZ.map (algebraMap ℤ ℚ)
noncomputable def reduced : ℚ[X] := reducedZ.map (algebraMap ℤ ℚ)
theorem original_irreducible : Irreducible original := by
  have hmon : originalZ.Monic := by unfold originalZ; monicity!
  apply (hmon.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
  apply hmon.irreducible_of_irreducible_map (Int.castRingHom (ZMod 19)) _
  have hd : (originalZ.map (Int.castRingHom (ZMod 19))).natDegree = 3 := by
    simp [originalZ]; compute_degree!
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide)
  intro x
  simp [originalZ, Polynomial.IsRoot]
  revert x
  decide
theorem reduced_irreducible : Irreducible reduced := by
  have hmon : reducedZ.Monic := by unfold reducedZ; monicity!
  apply (hmon.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
  apply hmon.irreducible_of_irreducible_map (Int.castRingHom (ZMod 19)) _
  have hd : (reducedZ.map (Int.castRingHom (ZMod 19))).natDegree = 3 := by
    simp [reducedZ]; compute_degree!
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide)
  intro x
  simp [reducedZ, Polynomial.IsRoot]
  revert x
  decide
end MO96892.Descent
end

-- Module NormParity
section
namespace MO96892.NormParity
def place (j : Fin 8) : Option ℕ := ![none,some 2,some 3,some 5,some 13,some 53,some 73,some 8221] j
def indicator : Option ℕ → ℚ → Bool
  | none, x => decide (x < 0)
  | some p, x => decide (padicValRat p x % 2 = 1)
private theorem parity_add (a b : ℤ) :
    decide ((a+b)%2=1) = Bool.xor (decide (a%2=1)) (decide (b%2=1)) := by
  by_cases ha : a%2 = 1 <;> by_cases hb : b%2 = 1 <;> simp [ha,hb] <;> omega
set_option maxRecDepth 4096 in
private theorem place_prime (j : Fin 8) : (place j).elim True Nat.Prime := by
  fin_cases j
  · trivial
  · change Nat.Prime 2
    norm_num
  · change Nat.Prime 3
    norm_num
  · change Nat.Prime 5
    norm_num
  · change Nat.Prime 13
    norm_num
  · change Nat.Prime 53
    norm_num
  · change Nat.Prime 73
    norm_num
  · change Nat.Prime 8221
    norm_num
private theorem indicator_mul (j : Fin 8) (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) :
    indicator (place j) (x*y) = Bool.xor (indicator (place j) x) (indicator (place j) y) := by
  rcases hp : place j with _ | p
  · rcases lt_or_gt_of_ne hx with hx|hx <;> rcases lt_or_gt_of_ne hy with hy|hy
    · simp [indicator, hx, hy, (mul_pos_of_neg_of_neg hx hy).not_gt]
    · simp [indicator, hx, hy.not_gt, mul_neg_of_neg_of_pos hx hy]
    · simp [indicator, hx.not_gt, hy, mul_neg_of_pos_of_neg hx hy]
    · simp [indicator, hx.not_gt, hy.not_gt, (mul_pos hx hy).not_gt]
  · have : Fact p.Prime := ⟨by simpa only [hp, Option.elim] using place_prime j⟩
    change decide (padicValRat p (x*y) % 2 = 1) = Bool.xor (decide (padicValRat p x % 2 = 1)) (decide (padicValRat p y % 2 = 1))
    rw [padicValRat.mul hx hy]
    exact parity_add _ _
private theorem indicator_one (j : Fin 8) : indicator (place j) 1 = false := by
  cases place j <;> simp [indicator]
def norms (i : Fin 17) : ℤ :=
  ![-1,1,-1,2,-2,-3,-3,-5,5,13,-169,53,53,73,-5329,8221,8221] i
private theorem norms_ne_zero (i : Fin 17) : (norms i : ℚ) ≠ 0 := by
  fin_cases i <;> decide
def selected (v : BitVec 17) (i : Fin 17) : ℚ :=
  if v.getLsbD i.val then norms i else 1
private theorem selected_ne_zero (v : BitVec 17) (i : Fin 17) : selected v i ≠ 0 := by
  unfold selected
  split
  · exact norms_ne_zero i
  · exact one_ne_zero
def row (j : Fin 8) (v : BitVec 17) (l : List (Fin 17)) : Bool :=
  l.foldr (fun i r => Bool.xor (v.getLsbD i.val && indicator (place j) (norms i)) r) false
private theorem indicator_prod (j : Fin 8) (v : BitVec 17) (l : List (Fin 17)) :
    indicator (place j) (l.map (selected v)).prod = row j v l := by
  induction l with
  | nil => exact indicator_one j
  | cons i l ih =>
    have htail : (l.map (selected v)).prod ≠ 0 := List.prod_ne_zero (by
      intro h
      obtain ⟨i, _, hi⟩ := List.mem_map.mp h
      exact selected_ne_zero v i hi)
    rw [List.map_cons, List.prod_cons, indicator_mul j _ _ (selected_ne_zero v i) htail, ih]
    change Bool.xor (indicator (place j) (selected v i)) (row j v l) =
      Bool.xor (v.getLsbD i.val && indicator (place j) (norms i)) (row j v l)
    congr 1
    unfold selected
    cases h : v.getLsbD i.val <;> simp [indicator_one]
theorem square_norm_rows (v : BitVec 17) (hs : IsSquare (((List.finRange 17).map (selected v)).prod)) :
    ∀ j, row j v (List.finRange 17) = false := by
  intro j
  rw [← indicator_prod]
  obtain ⟨q,h⟩ := hs
  have hn : q ≠ 0 := by
    intro hz
    have hzero : (((List.finRange 17).map (selected v)).prod) = 0 := by simp [h,hz]
    apply List.prod_ne_zero _ hzero
    intro hm
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hm
    exact selected_ne_zero v i hi
  rw [h, indicator_mul j q q hn hn]
  cases indicator (place j) q <;> rfl
def columnMask (j : Fin 8) : BitVec 17 :=
  ![17653,24,96,384,512,6144,8192,98304] j
theorem computed_column_masks (j : Fin 8) (i : Fin 17) :
    indicator (place j) (norms i) = (columnMask j).getLsbD i.val := by
  revert i
  fin_cases j <;> decide +kernel
end MO96892.NormParity
end

-- Module EncodedNorm
section
namespace MO96892.DescentNorm
open Polynomial
theorem reduced_eq : reducedCubic.toPoly = MO96892.Descent.reduced := by
  simp [reducedCubic, Cubic.toPoly, Descent.reduced, Descent.reducedZ, map_ofNat]
  ring
instance : Fact (Irreducible reducedCubic.toPoly) :=
  ⟨reduced_eq ▸ Descent.reduced_irreducible⟩
theorem encoded_norm_rows (x y : ℚ) (u : RootAlgebra) (hu : u ≠ 0) (v : BitVec 17)
    (hp : y^2 = x^3 - 80140234196187*x + 276094164364591510134)
    (h : elt (x+13742691) (-137016) (-12789) =
      u^2 * ∏ i : Fin 17, representative i ^ (v.getLsbD i.val).toNat) :
    ∀ j, NormParity.row j v (List.finRange 17) = false := by
  apply NormParity.square_norm_rows
  have he := encodedPointSquare x y u hu (fun i => (v.getLsbD i.val).toNat) hp h
  rw [← Fin.prod_univ_def]
  convert he using 1
  congr 1
  funext i
  unfold NormParity.selected
  cases hv : v.getLsbD i.val <;> simp [NormParity.norms,rationalNorm]
end MO96892.DescentNorm
end

-- Module SquareClassBasis
section
namespace MO96892.ResidueCharacters
open MO96892.DescentNorm
theorem integral_generator_eq (i : Fin 17) :
    integralGenerator i root = (13 : RootAlgebra)^2 * representative i := by
  unfold integralGenerator representative elt
  simp only [map_div₀, map_intCast, map_ofNat]
  field_simp
theorem original_generators_independent (v : BitVec 17)
    (h : IsSquare (∏ i : Fin 17, if v.getLsbD i.val then representative i else 1)) :
    v = 0 := by
  let k (i : Fin 17) : RootAlgebra := if v.getLsbD i.val then 13 else 1
  have hh : integralProduct v root = (∏ i, k i)^2 *
      ∏ i : Fin 17, if v.getLsbD i.val then representative i else 1 := by
    unfold integralProduct
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [k]
    cases hi : v.getLsbD i.val <;> simp only [Bool.false_eq_true, if_false, if_true, one_pow, one_mul, integral_generator_eq]
  have allSquare : IsSquare (integralProduct v root) := by
    rw [hh]; exact (IsSquare.sq _).mul h
  have hv := generator_squareclass_independence v allSquare
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h0 : maskVector v ⟨i,hi⟩ = 0 := congrFun hv ⟨i,hi⟩
  change (if v.getLsbD i then (1 : ZMod 2) else 0) = 0 at h0
  cases he : v.getLsbD i <;> simp_all
end MO96892.ResidueCharacters
end

-- Module UnitClasses
section
namespace MO96892.ResidueCharacters
open MO96892.DescentNorm
noncomputable abbrev squares := (powMonoidHom 2 : RootAlgebraˣ →* RootAlgebraˣ).range
abbrev Classes := RootAlgebraˣ ⧸ squares
noncomputable local instance bundleInstUnitClasses10 : CommGroup Classes := QuotientGroup.Quotient.commGroup squares
noncomputable local instance bundleInstUnitClasses11 : Group Classes := (inferInstance : CommGroup Classes).toGroup
noncomputable abbrev classOf := QuotientGroup.mk' squares
theorem generator_ne_zero (i : Fin 17) : representative i ≠ 0 := by
  have h : rationalNorm i ≠ 0 := by fin_cases i <;> decide
  have hm : reducedCubic.toPoly.Monic := Cubic.monic_of_a_eq_one rfl
  let : FiniteDimensional ℚ RootAlgebra := (AdjoinRoot.powerBasis hm.ne_zero).finite
  intro hz
  apply h
  have hv := representative_norm i
  rw [hz, Algebra.norm_zero] at hv
  exact_mod_cast hv.symm
noncomputable def generatorUnit (i : Fin 17) : RootAlgebraˣ :=
  Units.mk0 (representative i) (generator_ne_zero i)
noncomputable def classProduct (v : BitVec 17) : Classes :=
  ∏ i : Fin 17, if v.getLsbD i.val then classOf (generatorUnit i) else 1
private theorem prod_one_mask (v : BitVec 17) (h : classProduct v = 1) : v = 0 := by
  apply original_generators_independent
  let u := ∏ i : Fin 17, if v.getLsbD i.val then generatorUnit i else 1
  have hu : classOf u = 1 := by simpa [u, classProduct, apply_ite] using h
  obtain ⟨c,hc⟩ := (QuotientGroup.eq_one_iff u).mp hu
  refine ⟨(c : RootAlgebra), ?_⟩
  have hx := congrArg (fun t : RootAlgebraˣ => (t : RootAlgebra)) hc
  simpa [u, generatorUnit, pow_two, apply_ite] using hx.symm
private theorem class_mul_self (a : RootAlgebraˣ) : classOf a * classOf a = 1 := by
  rw [← map_mul]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨a, by simp [pow_two]⟩
theorem classProduct_xor (v w : BitVec 17) :
    classProduct (v ^^^ w) = classProduct v * classProduct w := by
  unfold classProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [BitVec.getLsbD_xor]
  cases v.getLsbD i.val <;> cases w.getLsbD i.val
  · exact (one_mul (1 : Classes)).symm
  · exact (one_mul (classOf (generatorUnit i) : Classes)).symm
  · exact (mul_one (classOf (generatorUnit i) : Classes)).symm
  · exact (class_mul_self _).symm
theorem classProduct_injective : Function.Injective classProduct := by
  intro v w h
  have hz : classProduct (w ^^^ w) = 1 := by simp [classProduct]
  rw [classProduct_xor] at hz
  have hw := prod_one_mask (v ^^^ w) (by rwa [classProduct_xor,h])
  exact BitVec.xor_eq_zero_iff.mp hw
theorem spans_of_card_le (H : Subgroup Classes) [Finite H]
    (gens : ∀ i, classOf (generatorUnit i) ∈ H) (bound : Nat.card H ≤ 2^17) :
    ∀ u ∈ H, ∃ v, classProduct v = u := by
  have mem (v : BitVec 17) : classProduct v ∈ H := by
    unfold classProduct
    apply H.prod_mem
    intro i _
    split
    · exact gens i
    · exact H.one_mem
  let f (v : BitVec 17) : H := ⟨_,mem v⟩
  have hf : Function.Injective f := fun _ _ h => classProduct_injective (congrArg Subtype.val h)
  let equiv : BitVec 17 ≃ Fin (2^17) := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
  have card : Nat.card (BitVec 17) = 2^17 := (Nat.card_congr equiv).trans (Nat.card_fin _)
  have hs : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨hf, (Nat.card_le_card_of_injective _ hf).antisymm (card ▸ bound)⟩
  intro u hu
  obtain ⟨v,hv⟩ := hs.surjective ⟨u,hu⟩
  exact ⟨v,congrArg Subtype.val hv⟩
end MO96892.ResidueCharacters
end

-- Module SUnitGenerators
section
namespace MO96892.DescentNorm
open Polynomial
local instance bundleInstSUnitGenerators6 : CharZero RootAlgebra := charZero_of_injective_algebraMap (algebraMap ℚ RootAlgebra).injective
def supportProduct : ℤ := 2*3*5*13*53*73*8221
private def numerator {A : Type*} [CommRing A] (a b c t : A) : A := a+b*t+c*t^2
private def adjugate {A : Type*} [CommRing A] (a b c t : A) : A :=
  a^2+a*b+3213*a*c-1606*b^2+15864*b*c+2596706*c^2 +
  (-a*b-b^2-b*c-15864*c^2)*t + (-a*c+b^2+b*c-1606*c^2)*t^2
private theorem norm_identity {A : Type*} [CommRing A] {t : A}
    (ht : t^3-t^2-1606*t+17470=0) (a b c : A) :
    numerator a b c t * adjugate a b c t = symmetricNorm a b c 1 (-1606) (-17470) := by
  unfold numerator adjugate symmetricNorm
  linear_combination (-2*a*b*c-a*c^2+b^3+b^2*c-1606*b*c^2-17470*c^3+
    t*(-a*c^2+b^2*c+b*c^2-1606*c^3))*ht
private theorem root_eqn : root^3-root^2-1606*root+17470=0 := by
  have h : (aeval root) reducedCubic.toPoly = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  have hh := (congrArg (fun q : ℚ[X] => (aeval root : ℚ[X] →ₐ[ℚ] RootAlgebra) q) reduced_eq.symm).trans h
  simpa [Descent.reduced,Descent.reducedZ,map_ofNat] using hh
private theorem inv_of_dvd (R : Subring RootAlgebra) (hD : ((supportProduct : RootAlgebra)⁻¹) ∈ R)
    (n : ℤ) (hn : n ∣ supportProduct^2) : (n : RootAlgebra)⁻¹ ∈ R := by
  obtain ⟨k,hk⟩ := hn
  have h0 : (supportProduct : RootAlgebra) ≠ 0 := by norm_num [supportProduct]
  have hk' : (supportProduct : RootAlgebra)^2 = (n : RootAlgebra)*k := by simpa using congrArg (Int.castRingHom RootAlgebra) hk
  have hn0 : (n : RootAlgebra) ≠ 0 := by intro h; rw [h,zero_mul] at hk'; exact pow_ne_zero _ h0 hk'
  have eq : (n : RootAlgebra)⁻¹ = k*((supportProduct : RootAlgebra)⁻¹)^2 := by
    field_simp
    linear_combination hk'
  exact eq ▸ R.mul_mem (intCast_mem R k) (R.pow_mem hD 2)
private theorem denominator_identity (i : Fin 17) :
    (13 : RootAlgebra)*representative i =
    numerator ((coefficients i).1 : RootAlgebra) (coefficients i).2.1 (coefficients i).2.2 root := by
  unfold representative elt numerator
  simp only [map_div₀,map_ofNat,map_intCast]
  field_simp
private theorem coeff_norm (i : Fin 17) :
    symmetricNorm (coefficients i).1 (coefficients i).2.1 (coefficients i).2.2 1 (-1606) (-17470)
      = 13^3*rationalNorm i := by fin_cases i <;> decide +kernel
private theorem symmetric_cast (a b c : ℤ) :
    ((symmetricNorm a b c 1 (-1606) (-17470) : ℤ) : RootAlgebra) =
      symmetricNorm (a:RootAlgebra) b c 1 (-1606) (-17470) := by
  unfold symmetricNorm
  push_cast
  ring
set_option maxHeartbeats 800000 in
theorem generators_are_S_units (R : Subring RootAlgebra) (ht : root ∈ R)
    (hD : ((supportProduct : RootAlgebra)⁻¹) ∈ R) (i : Fin 17) :
    representative i ∈ R ∧ (representative i)⁻¹ ∈ R := by
  let a := (coefficients i).1
  let b := (coefficients i).2.1
  let c := (coefficients i).2.2
  have h13 : (13:RootAlgebra)⁻¹ ∈ R := inv_of_dvd R hD 13 (by decide)
  have hn : ((rationalNorm i:RootAlgebra)⁻¹) ∈ R := inv_of_dvd R hD _ (by fin_cases i <;> decide)
  have rn : (rationalNorm i : RootAlgebra) ≠ 0 := by
    exact_mod_cast (show rationalNorm i ≠ 0 by fin_cases i <;> decide)
  let T : R := ⟨root,ht⟩
  have num_mem : numerator (a:RootAlgebra) b c root ∈ R := by
    exact (numerator (a:R) b c T).property
  have adj_mem : adjugate (a:RootAlgebra) b c root ∈ R := by
    exact (adjugate (a:R) b c T).property
  have hnum := denominator_identity i
  change 13*representative i = numerator (a:RootAlgebra) b c root at hnum
  constructor
  · have hrep : representative i = 13⁻¹*numerator (a:RootAlgebra) b c root := by rw [←hnum]; ring_nf
    exact hrep ▸ R.mul_mem h13 num_mem
  · have identity := norm_identity root_eqn (a:RootAlgebra) (b:RootAlgebra) (c:RootAlgebra)
    have cn : symmetricNorm (a:RootAlgebra) b c 1 (-1606) (-17470) = 13^3 * (rationalNorm i : RootAlgebra) := by
      rw [←symmetric_cast]
      change ((symmetricNorm (coefficients i).1 (coefficients i).2.1 (coefficients i).2.2 1 (-1606) (-17470) : ℤ) : RootAlgebra) = _
      rw [coeff_norm]
      push_cast
      norm_num
    rw [cn,←hnum] at identity
    have hrep0 : representative i ≠ 0 := by
      intro h
      rw [h,mul_zero,zero_mul] at identity
      exact (mul_ne_zero (by norm_num) rn) identity.symm
    have hi : (representative i)⁻¹ = adjugate (a:RootAlgebra) b c root * (13⁻¹)^2 * (rationalNorm i : RootAlgebra)⁻¹ := by
      field_simp
      linear_combination -identity/13
    exact hi ▸ R.mul_mem (R.mul_mem adj_mem (R.pow_mem h13 2)) hn
end MO96892.DescentNorm
end

-- Module CubicPlaces
section
namespace MO96892.SPlaces
open scoped NumberField
open NumberField
theorem card_le_two_of_weight {α : Type*} [Fintype α] (w : α → ℕ)
    (hpos : ∀ a, 0 < w a) (hs : ∑ a, w a = 3) (hbig : ∃ a, 1 < w a) :
    Fintype.card α ≤ 2 := by
  classical
  obtain ⟨a,ha⟩ := hbig
  have H : ∑ _ : α, (1:ℕ) < ∑ a, w a :=
    Finset.sum_lt_sum (fun i _ => hpos i) ⟨a,Finset.mem_univ _,ha⟩
  have h : Fintype.card α < 3 := by simpa [hs] using H
  omega
theorem card_above_dvd_discriminant {K : Type*} [Field K] [NumberField K]
    (h3 : Module.finrank ℚ K = 3) {p : ℕ} (hp : Nat.Prime p)
    (hdisc : (p:ℤ) ∣ NumberField.discr K) :
    Nat.card ((Ideal.span {(p:ℤ)}).primesOver (𝓞 K)) ≤ 2 := by
  classical
  let I : Ideal ℤ := Ideal.span {(p:ℤ)}
  have hip : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr hp
  letI : Fact p.Prime := ⟨hp⟩
  letI : I.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let F := I.primesOver (𝓞 K)
  have hnr : ¬ Algebra.IsUnramifiedIn (𝓞 K) I := fun h =>
    (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) hip).2 h hdisc
  have ex : ∃ q : F, (q.1.ramificationIdx ℤ) ≠ 1 := by
    by_contra! hall
    apply hnr
    apply Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr
    intro q hq hlie
    exact hall ⟨q,hq,hlie⟩
  have weightPos (q : F) : 0 < q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := by
    letI : q.1.IsPrime := q.2.1
    exact Nat.mul_pos (q.1.ramificationIdx_pos ℤ) (q.1.inertiaDeg_pos ℤ)
  have big : ∃ q : F, 1 < q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := by
    obtain ⟨q,hq⟩ := ex
    letI : q.1.IsPrime := q.2.1
    have hq' := q.1.ramificationIdx_pos ℤ
    have hf := q.1.inertiaDeg_pos ℤ
    exact ⟨q, (show 1 < q.1.ramificationIdx ℤ by omega).trans_le
      (Nat.le_mul_of_pos_right _ hf)⟩
  have hsum := I.sum_ramification_inertia_eq_finrank (𝓞 K)
  have hdeg : Module.finrank ℤ (𝓞 K) = 3 := by
    rw [← IsFractionRing.finrank_eq ℤ ℚ (𝓞 K) K, h3]
  change Nat.card F ≤ 2
  rw [Nat.card_eq_fintype_card]
  exact card_le_two_of_weight _ weightPos (hsum.trans hdeg) big
end MO96892.SPlaces
end

-- Module FieldBase
section
namespace MO96892.ClassNumber
open Polynomial MO96892.DescentNorm
instance reducedCubic_irreducible : Fact (Irreducible reducedCubic.toPoly) := by
  refine ⟨?_⟩
  have he : reducedCubic.toPoly = MO96892.Descent.reduced := by
    simp [Cubic.toPoly,reducedCubic, MO96892.Descent.reduced, MO96892.Descent.reducedZ, map_ofNat]
    ring
  rw [he]
  exact MO96892.Descent.reduced_irreducible
theorem reduced_finrank : Module.finrank ℚ RootAlgebra = 3 := by
  change Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {reducedCubic.toPoly}) = 3
  rw [finrank_quotient_span_eq_natDegree]
  exact Cubic.natDegree_of_a_ne_zero one_ne_zero
end MO96892.ClassNumber
end

-- Module IntegralFamilyDiscr
section
namespace MO96892.ClassNumber
open NumberField Module
theorem discr_of_integral_triple {K : Type*} [Field K] [NumberField K]
    (hn : finrank ℚ K = 3) (v : Fin 3 → K) (hv : ∀ i, IsIntegral ℤ (v i))
    (d : ℤ) (hd : Algebra.discr ℚ v = (d : ℚ)) :
    ∃ q : ℤ, d = discr K * q ^ 2 := by
  classical
  let e := Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_basis (integralBasis K), hn, Fintype.card_fin] :
    Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = Fintype.card (Fin 3))
  let b := (integralBasis K).reindex e
  have hP (i j : Fin 3) : IsIntegral ℤ (b.toMatrix v i j) := by
    rw [Basis.toMatrix_apply, Basis.repr_reindex_apply,
      ← IsIntegralClosure.algebraMap_mk' (𝓞 K) (v j) (hv j), integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.det hP)
  rw [eq_intCast (algebraMap ℤ ℚ)] at hq
  have key : Algebra.discr ℚ v = (b.toMatrix v).det ^ 2 * Algebra.discr ℚ b := by
    nth_rw 1 [← b.toMatrix_map_vecMul v]
    rw [Algebra.discr_of_matrix_vecMul]
  have hb : Algebra.discr ℚ ⇑b = (discr K : ℚ) := by
    rw [Basis.coe_reindex, Algebra.discr_reindex, ← coe_discr]
  refine ⟨q, ?_⟩
  have h : (d : ℚ) = ((discr K * q ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [← hd, key, hb, ← hq]
    ring
  exact_mod_cast h
end MO96892.ClassNumber
end

-- Module OrderIdentities
section
namespace MO96892.ClassNumber
def secondGenerator {K : Type*} [Field K] (t : K) : K :=
  (t^2+20*t-1082)/13
theorem secondGenerator_equation {K : Type*} [Field K] [CharZero K] (t : K)
    (h : t^3-t^2-1606*t+17470=0) :
    (secondGenerator t)^3+(secondGenerator t)^2-2936*secondGenerator t-2256=0 := by
  unfold secondGenerator
  field_simp
  linear_combination (t^3 + 61*t^2 - 366*t - 41190) * h
theorem firstGenerator_recovered {K : Type*} [Field K] [CharZero K] (t : K)
    (h : t^3-t^2-1606*t+17470=0) :
    (secondGenerator t)^2+9*(secondGenerator t)-1940=44*t := by
  unfold secondGenerator
  field_simp
  linear_combination (t+41) * h
end MO96892.ClassNumber
end

-- Module FieldDiscriminant
section
namespace MO96892.ClassNumber
open Polynomial MO96892.DescentNorm
private theorem norm_sub_root {K : Type*} [Field K] (f : K[X]) (hf : f.Monic) (x : K) :
    Algebra.norm K (algebraMap K (AdjoinRoot f) x - AdjoinRoot.root f) = f.eval x := by
  classical
  let b := AdjoinRoot.powerBasis hf.ne_zero
  rw [Algebra.norm_eq_matrix_det b.basis, map_sub, AlgHom.commutes]
  change (Matrix.scalar _ x - Algebra.leftMulMatrix b.basis b.gen).det = _
  rw [← Matrix.eval_charpoly, charpoly_leftMulMatrix, AdjoinRoot.minpoly_powerBasis_gen_of_monic hf]
variable [Fact (Irreducible reducedCubic.toPoly)]
theorem rootEquation : root^3-root^2-1606*root+17470=0 := by
  have h : (aeval root) reducedCubic.toPoly = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  have he : reducedCubic.toPoly = (X^3-X^2-C 1606*X+C 17470 : ℚ[X]) := by
    simp [Cubic.toPoly,reducedCubic]
    ring
  have H := (congrArg (fun q : ℚ[X] => (aeval root : ℚ[X] →ₐ[ℚ] RootAlgebra) q) he.symm).trans h
  simpa only [map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,map_ofNat] using H
noncomputable def triple : Fin 3 → RootAlgebra := ![1,root,secondGenerator root]
theorem integralTriple : ∀ i, IsIntegral ℤ (triple i) := by
  intro i
  fin_cases i
  · exact isIntegral_one
  · refine ⟨X^3-X^2-C 1606*X+C 17470, by monicity!, ?_⟩
    simpa [triple, Polynomial.aeval_def] using rootEquation
  · refine ⟨X^3+X^2-C 2936*X-C 2256, by monicity!, ?_⟩
    simpa [triple, Polynomial.aeval_def] using secondGenerator_equation root rootEquation
private theorem vandermondeDisc {E : Type*} [Field E] [CharZero E] (x y z : E)
    (hs : x+y+z=1) (ht : x*y+x*z+y*z = -1606) (hu : x*y*z = -17470) :
    (y*secondGenerator z-z*secondGenerator y-x*secondGenerator z+z*secondGenerator x
      +x*secondGenerator y-y*secondGenerator x)^2 = 52285560 := by
  let S:=x+y+z
  let T:=x*y+x*z+y*z
  let U:=x*y*z
  have h : (y*secondGenerator z-z*secondGenerator y-x*secondGenerator z+z*secondGenerator x
      +x*secondGenerator y-y*secondGenerator x)^2 =
      (S^2*T^2-4*T^3-4*S^3*U-27*U^2+18*S*T*U)/169 := by
    dsimp [secondGenerator,S,T,U]
    ring
  rw [h,show S=1 from hs,show T= -1606 from ht,show U= -17470 from hu]
  norm_num
set_option maxHeartbeats 2000000 in
theorem tripleDiscr : Algebra.discr ℚ triple = 52285560 := by
  classical
  let F := reducedCubic.toPoly
  let L := AdjoinRoot F
  let E := AlgebraicClosure ℚ
  let ι := algebraMap ℚ E
  have hm : F.Monic := Cubic.monic_of_a_eq_one rfl
  let : FiniteDimensional ℚ L := (AdjoinRoot.powerBasis hm.ne_zero).finite
  have hd : Module.finrank ℚ L = 3 := by
    change Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {F}) = 3
    rw [finrank_quotient_span_eq_natDegree]
    exact Cubic.natDegree_of_a_ne_zero one_ne_zero
  let e : (L →ₐ[ℚ] E) ≃ Fin 3 := Fintype.equivOfCardEq (by simp [hd])
  let σ := e.symm
  have hn (z : L) : ι (Algebra.norm ℚ z) = σ 0 z * σ 1 z * σ 2 z := by
    rw [show ι (Algebra.norm ℚ z) = ∏ φ : L →ₐ[ℚ] E, φ z from
      Algebra.norm_eq_prod_embeddings ℚ E z]
    exact (Fintype.prod_equiv e (fun φ => φ z) (fun j => σ j z)
      (by intro φ; simp [σ])).trans (Fin.prod_univ_three _)
  have hp (d : ℚ) :
      (ι d - σ 0 root)*(ι d - σ 1 root)*(ι d - σ 2 root) =
        ι d^3 - ι d^2 - 1606*ι d + 17470 := by
    have h := hn (algebraMap ℚ L d - root)
    rw [show Algebra.norm ℚ (algebraMap ℚ L d - root) = F.eval d from norm_sub_root F hm d] at h
    have hz (j : Fin 3) : σ j (algebraMap ℚ L d - root) = ι d - σ j root := by
      exact (map_sub (σ j) _ _).trans (by rw [AlgHom.commutes])
    rw [hz 0, hz 1, hz 2] at h
    simpa [F, reducedCubic, Cubic.toPoly, sub_eq_add_neg, map_ofNat, ι] using h.symm
  have H := hp 0
  have H1 := hp 1
  have H2 := hp (-1)
  simp only [map_zero, map_one, map_neg] at H H1 H2
  have hs : σ 0 root + σ 1 root + σ 2 root = 1 := by linear_combination -H1/2-H2/2+H
  have ht : σ 0 root*σ 1 root + σ 0 root*σ 2 root + σ 1 root*σ 2 root = -1606 := by
    linear_combination H1/2-H2/2
  have hu : σ 0 root*σ 1 root*σ 2 root = -17470 := by linear_combination -H
  apply ι.injective
  rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ E triple σ, map_ofNat, Matrix.det_fin_three]
  have he (i j : Fin 3) : Algebra.embeddingsMatrixReindex ℚ E triple σ i j = σ j (triple i) := rfl
  change ((σ 0 (1:RootAlgebra)*σ 1 root*σ 2 (secondGenerator root)
    - σ 0 1*σ 2 root*σ 1 (secondGenerator root)
    - σ 1 1*σ 0 root*σ 2 (secondGenerator root)
    + σ 1 1*σ 2 root*σ 0 (secondGenerator root)
    + σ 2 1*σ 0 root*σ 1 (secondGenerator root)
    - σ 2 1*σ 1 root*σ 0 (secondGenerator root))^2) = 52285560
  have hw (j : Fin 3) : σ j (secondGenerator root) = secondGenerator (σ j root) := by
    simp [secondGenerator, map_ofNat]
  simp only [map_one, one_mul, hw]
  exact vandermondeDisc _ _ _ hs ht hu
theorem field_discr_square : ∃ q : ℤ,
    52285560 = NumberField.discr RootAlgebra * q^2 := by
  have hd : Module.finrank ℚ RootAlgebra = 3 := by
    change Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {reducedCubic.toPoly}) = 3
    rw [finrank_quotient_span_eq_natDegree]
    exact Cubic.natDegree_of_a_ne_zero one_ne_zero
  exact discr_of_integral_triple hd triple integralTriple _ (by exact_mod_cast tripleDiscr)
end MO96892.ClassNumber
end

-- Module MinkowskiBound
section
namespace MO96892.ClassNumber
open scoped NumberField nonZeroDivisors
open NumberField Ideal
theorem classNumber_one_of_small_primes {K : Type*} [Field K] [NumberField K]
    (hn : Module.finrank ℚ K = 3)
    (hr : InfinitePlace.nrComplexPlaces K = 0)
    (hd : |NumberField.discr K| ≤ 52285560)
    (hp : ∀ (I : (Ideal (𝓞 K))⁰), (I : Ideal (𝓞 K)).IsPrime →
      Ideal.absNorm (I : Ideal (𝓞 K)) ≤ 1606 → Submodule.IsPrincipal (I : Ideal (𝓞 K))) :
    NumberField.classNumber K = 1 := by
  apply NumberField.classNumber_eq_one_iff.mpr
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hI hM
  apply hp I hI
  rw [hn, hr] at hM
  have hu : |(NumberField.discr K : ℝ)| ≤ 52285560 := by exact_mod_cast hd
  have hs := Real.sq_sqrt (abs_nonneg (NumberField.discr K : ℝ))
  have upper : Real.sqrt |(NumberField.discr K : ℝ)| < 7231 := by nlinarith
  norm_num at hM
  by_contra! hh
  have hi : (1607 : ℝ) ≤ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) := by exact_mod_cast hh
  linarith
end MO96892.ClassNumber
end

-- Module FieldSpecialization
section
namespace MO96892.ClassNumber
open MO96892.DescentNorm NumberField
open scoped NumberField nonZeroDivisors
theorem reduced_discr_pos : 0 < NumberField.discr RootAlgebra := by
  obtain ⟨q,hq⟩ := field_discr_square
  by_contra! hn
  have hm := mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg q)
  omega
theorem reduced_discr_bound : |NumberField.discr RootAlgebra| ≤ 52285560 := by
  obtain ⟨q,hq⟩ := field_discr_square
  rw [abs_of_pos reduced_discr_pos]
  exact Int.le_of_dvd (by decide) ⟨q^2,hq⟩
theorem reduced_totally_real : InfinitePlace.nrComplexPlaces RootAlgebra = 0 := by
  have h := InfinitePlace.card_add_two_mul_card_eq_rank RootAlgebra
  rw [reduced_finrank] at h
  by_contra! hn
  have hc : InfinitePlace.nrComplexPlaces RootAlgebra = 1 := by omega
  have hs := sign_discr RootAlgebra
  rw [Int.sign_eq_one_of_pos reduced_discr_pos, hc] at hs
  norm_num at hs
theorem reduced_classNumber_of_prime_rows
    (hp : ∀ (I : (Ideal (𝓞 RootAlgebra))⁰), (I : Ideal (𝓞 RootAlgebra)).IsPrime →
      Ideal.absNorm (I : Ideal (𝓞 RootAlgebra)) ≤ 1606 →
      Submodule.IsPrincipal (I : Ideal (𝓞 RootAlgebra))) :
    NumberField.classNumber RootAlgebra = 1 :=
  classNumber_one_of_small_primes reduced_finrank reduced_totally_real reduced_discr_bound hp
end MO96892.ClassNumber
end

-- Module MinkowskiArithmetic
section
namespace MO96892.ClassNumber
structure Coord where
  a : Int
  b : Int
  c : Int
def coordNorm (u : Coord) : Int :=
  let A := 1082*u.b+404*u.c
  let B := u.a-20*u.b+8*u.c
  let C := 13*u.b+21*u.c
  let D := 404*u.b+1940*u.c
  let E := 8*u.b+44*u.c
  let F := u.a+21*u.b-9*u.c
  u.a*(B*F-C*E)-A*(u.b*F-u.c*E)+D*(u.b*C-u.c*B)
structure Factor where
  coeff : List Int
  e : Nat
  gen : Option Coord
def addPoly : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x::xs,y::ys => (x+y)::addPoly xs ys
def mulPoly : List Int → List Int → List Int
  | [], _ => []
  | x::xs, ys => addPoly (ys.map (x*·)) (0::mulPoly xs ys)
def polyAt (a : Int) (cs : List Int) : Int :=
  cs.foldr (fun z v => z+a*v) 0
def modZero (p : Nat) (z : Int) : Bool := z % (p:Int) == 0
def residuePolynomial (p : Nat) (z : Coord) : List Int :=
  if p == 13 then [44*z.a-1940*z.b, 9*z.b+44*z.c, z.b]
  else [13*z.a-1082*z.c,13*z.b+20*z.c,z.c]
def factorDivides (p : Nat) (x : List Int) (v : List Int) : Bool :=
  match v,x with
  | [u,v,w], [c] => modZero p (u-c*v+c*c*w)
  | [u,v,w], [c,d] => modZero p (u-w*c) && modZero p (v-w*d)
  | [u,v,w], [_,_,_] => modZero p u && modZero p v && modZero p w
  | _,_ => false
def checkFactor (p : Nat) (r : Factor) : Bool :=
  let d := r.coeff.length
  let degOK := 1 ≤ d && d ≤ 3 && 0 < r.e
  let irr := d == 1 || (List.range p).all (fun x =>
    !modZero p (polyAt x (r.coeff ++ [1])))
  let witness := match r.gen with
    | none => decide (1606 < p^d)
    | some z => (coordNorm z).natAbs == p^d &&
      factorDivides p r.coeff (residuePolynomial p z)
  degOK && irr && witness
def defining (p : Nat) : List Int :=
  if p == 13 then [-2256,-2936,1,1] else [17470,-1606,-1,1]
def checkPrime (row : Nat × List Factor) : Bool :=
  let (p,rs) := row
  let product := rs.foldl (fun v r =>
    (List.replicate r.e (r.coeff ++ [1])).foldl mulPoly v) [1]
  let goal := defining p
  rs.all (checkFactor p) && product.length == goal.length &&
    (product.zip goal).all (fun (a,b) => modZero p (a-b))
end MO96892.ClassNumber
namespace MO96892.ClassNumber
def certifiesComposite (n d : Nat) : Bool :=
  decide (n < 2) || (decide (1 < d) && decide (d < n) && decide (n % d = 0))
def covers (lo : Nat) (rows : List (Nat × List Factor)) (divisors : List Nat) : Bool :=
  (divisors.zipIdx).all fun (d,i) =>
    if d = 0 then (rows.map Prod.fst).contains (lo+i) else certifiesComposite (lo+i) d
private def near (a b d : Int) : Int := (2*a*b+d)/(2*d)
private def w0 (a b c : Int) : Option Coord := some ⟨a,b,c⟩
private def w1 (a b c : Int) : Option Coord :=
  let d := 0x31fd2c0ace1fe2642a74ee8000ba2236bc97f54bc3a5c7b6162e786989ccbb637a32b525369cb4e60b069c5be06421c8615c2b4b401a464dedfdebe72ad96d081acdeb5e03fb7a861c53139e9805bd64546c21951ad55c535353a051a41aeb06743679df201c2f
  some ⟨a,near a 0x11c2263e61269a26006897bb4118d637141bf01a412ee6676b32be0882e5c3013b3f319c029e2cbacbee6268fcf556ccef6e061333c5887ead960363c855b5591be73e3ff2baea68d08af4994191457086d6d7887599b2aca18c87ca479edf0b9c780c142b8cf d+b,near a 0x12981bc8072256539ab0ae61f6f16f1634e4576b7fc4aeafbf7f7fb3e7b6de277f27c2006d743a33efc8cabafb5e8837b080783003c1cee95cbbda70290bbb6fd4f26437ddb9031414c893c937b8c8bafe866e7ca5b5131a46536b3266e8f066acd7d3ada40bf d+c⟩
private def w2 (a b c : Int) : Option Coord :=
  let d := 0x16d86a0f09579c23de76dfe7398820165d52343aede929b86e2e7a75ca8d7a634dd0fa7e4c2c86fdfa42fb5a0449febadc2df00402506b7e46ddee940222023cfbe589d97100db9ca93e602d7c45982f25a6e64acb9562f439acb0b477f2ed4313b434416bb
  some ⟨a,near a 0x878c1499fb433f4fc0c5928de7d8cf36d7da23c44ad25b83a8ddea43fc3a1fe427c6019ed868643ece85870bd02e1dcfbde8c06e2dc5ffe5c58a3375572e71de7eed620e924a8721821a69bd17416bac6b92e64faf41c80a827174d2d28856475c6f8eb02 d+b,near a (-0xbfee19df55a53846dbea05e4f2a12c07d7958b145a01f02d1e0ac220506b53d3040c7dd714feaa3a9b3b88afee9dfe6b33ca198e1172d1db7aa173511c638e44a248961a1ceb05be8075ee1a2380bcfc9320ae2a685762bb584ee4c5e8e5b54c2046d271e) d+c⟩
private def divisorWitness (n : Nat) : Nat :=
  if n < 2 then 1 else
    ([2,3,5,7,11,13,17,19,23,29,31,37].find? (fun d => d<n && n%d==0)).getD 0
def classRows0 : List (Nat × List Factor) := [
(2,[⟨[0],2,w1 0x1613d5cdf74d0e63c1b64bded804e35d33847a8216559d5449834aea576a1d17b61f3a1e0272b26884ac68957a55c56bb0d978153496fa6d41d90e3418200d1e5e4f7056af028fbb56ab6d6 0 0⟩,⟨[1],1,w1 0x402111e70d859518aea1ab64fecf661a0964b62f82cb520e3d1a91996ce85d6f8a4d0c9e6d34d17e2e3e3275998d8386c166eb15f0025eb1516f03ab5587014e852694d294227a853e5e911f2e2f4a6563f145d0638f 0 0⟩]),
(3,[⟨[1],1,w1 (-0x1a48fbdf51e062eb62c543f7307b825a6ac357f9d44ec0b26508df308cc6cae3632671579d3805021a56087d0dcee52aed76dc89c1dbe489d5bfccea5678536dc68b5064b4d06dd7f18dc43118ee5afd5fc8591033d9046137d1025f5ce250190447863933ea7d52eac84385276b54f2816d324ee3) 0 0⟩,⟨[2],2,w1 (-0x3ab56d1daacfff7afe75049e541e5b05bc283388b251803cbb8428d7a1466817cc0c9d303b85bb748f48e6b8da92d6931a9d30d0d7acd3bb4baabf3) 0 0⟩]),
(5,[⟨[0],1,w1 0x165ed386d16beeed7bcfdd586d51efb10acd0bd9c08b4c0ea7ab7c75cd4467a9cd79ed7a20db1418932f321509fd5b571c23a1869cc967023a5df40ec61d7cae6b2b70f0699bcabba34430ae4927d34f7210432d3e3402621fb2bb6a4b38fd8fe091df2fa3ecc2796429e66b71f490d963 0 0⟩,⟨[2],2,w2 0xd7bf4207b169842880cf24ebc4034dee105369b29fcf810f49debf3eac59b8fb52f6dcab34ec300af3f07b1bbfac5c0bb 0x1ded9a9fcb181399 (-0x127edbd9b51e017f)⟩]),
(7,[⟨[4],1,w1 0x136e0d29edc49251fc803bee29a94a2a699a06860b7d1a65bd9 0 0⟩,⟨[3,2],1,w2 0xde2e0c108c724ffc5a8893723dd511fee192aa411fd (-58961080) 36437851⟩]),
(11,[⟨[1],1,w2 (-0x451fc6e9bb0d213600f2d7161f4a8deaa5e93ea725de7d719df581baea4411f) (-6040456165) 3732992069⟩,⟨[2,9],1,w1 0x10ef15c129d76dbdd53e4d1dc71fb63525025b748b8ee4b7dd44896721b8f196f1d5f452b 0 0⟩]),
(13,[⟨[5],1,w2 0x88e625f3be86544c7dc7db0551826da740bba69f82d575b567ddefeae514eebcf9a1b7ef0fd22c2ad8a520a6eed276d01fecdae0e04ebdb99057a7e5f9208fc4c099bfa67b2ef234e321b6fd2b938b1cefdeecc6203629 0x4ba3d8546b63ece6da91318fe25f (-0x2ebed31eb535ee1b3b1b672da973)⟩,⟨[9,9],1,w1 0x70bb952ae7ce6bd2794dd3b61a3bab9223766e42bce21758598798cd723f4a8b43a1c157a81a6e04d3973cfbc08f90f8d4b61cfc00c475fa5f5d340728e37e14e021a417f8c4fe20003ea695302077c110d3f514c94ac44f17d7161492abfa9805d21e74e43 0 0⟩]),
(17,[⟨[1],1,w1 (-0x58a7879d778e350208883edc356a80cf02a7d29a72123afda73d6a5620e15e93a52767) 0 0⟩,⟨[11,15],1,w2 (-0x77943b40aae29589ec3d2f22d532a26c3db269a999f27818b38ad7bcf4cb5) (-19422987620) 12003374706⟩]),
(19,[⟨[9,9,18],1,none⟩]),
(23,[⟨[10],1,w1 0x12944795271e40f1535c707778a68074e36cecc3373000f8fbda14241b8bd5bf64b9f9d05cbc6fc7199d4b65bb9eedddb1559b8f490b412105c3464fcd71b 0 0⟩,⟨[22,12],1,w2 (-0x546a8c5548b827813635e4e4868cdaca4aff2c8f89718c0430e9462b5800bc924571ae1a7d1d7a9cbf14dad0123bd218d0198b11f71) 0x1d0fa1176ca7e4e079 (-0x11f5adc387f210e6de)⟩]),
(29,[⟨[6],1,w1 0x436f5b1e164ba8f58832000b953cbe8f00ff948fbfa3f57d1744ad00ca031f05e69f0c39253106806fd4842622033a4cea66630d36303bae7b7798e31e4bb85285d5de1528991b98c2efc907c8e53b098b754f0e9b36abd4b718333f82f 0 0⟩,⟨[2,22],1,w2 (-0x357c106b2f660eda99ed68339d65ecf0c6cd0bfeda518015e7538ecad604a05d24ca8103d5c61825caa8af6a587196cfedfb5b9594d43e1f75b86f127c2f8cb6e97046fd30936f709948d35ede62ee2c3) 0xd1e956e626aa3d21358a251803 (-0x81b9969688dc77fea3d218e53e)⟩]),
(31,[⟨[14],1,w1 (-0x1dc4cfa517cb6b89aab5364c0ce7c05391bb15516140bcf708fc6ff347ce921730dd3f0774bea148765abe2b9834962bd08da0d77983d70ace314e028120fd714796b96fea325534e59) 0 0⟩,⟨[30,16],1,w2 0x1fe0391f3f20c8285e8188029da2b0a986563d6d828d05e9b176e6fbf0f0a07abddf6fd99dd67f5f9033ba85145944e484edd3b32928f82bd75667000b4a6c4b 0xa634598495aa068892b (-0x66b6cf8f9a5d68900f5)⟩]),
(37,[⟨[6,22,36],1,none⟩]),
(41,[⟨[4,34,40],1,none⟩]),
(43,[⟨[19],1,w0 85 2 2⟩,⟨[27],1,w1 (-0x186b4f5657dbfce3503f1b608f06ad0cc7a2508a78d5394e6a4274de36548f0fa42c449508ac60bf12209e2c4ca0a9d1911d90bcf60b535a005110384046ce86c0227) 0 0⟩,⟨[39],1,w2 (-0x213fb790d96f65d75a738c3a5a9b2140b027cba548edf622711ffabffc3688d2b1d7e2d751b5ea997311e1a085ec77f0c56dfb357ac531f2f0c07) 0x448227b643e0f3447 (-0x2a568d21aefa2cb4e)⟩]),
(47,[⟨[9],1,w1 (-0x5955e1e470319f9b7ae353f2f45a5f37c0f24b99038b8d5e24badd8e71fd4aac27284ac1de9c73d8872a4bd50267005197a5ceec397fef90c89603084afd18377ffbda4d7de2c90b4fc3bb59) 0 0⟩,⟨[10],1,w1 0x3e340fe4e8a2559bb6592a42c4421d3d5bfc0bf056be6851d6a7267301e4c97997ba5f8ebf5d75c5bbc22b88173a822885ba1f1e9a5735e176e62f47816318d69ed538c2f146f8bcb9466dfcc42b1176f445d83eaa7409d4426e75456f8ee03de85347418b997f504af 0 0⟩,⟨[27],1,w1 0xff6b410d018a96fb89de271c4778f7e1987d83f6d51c68bc984fff80a99e4fe4893c814e00257d9a4618b2991d365c9982623e57c01b1 0 0⟩]),
(53,[⟨[2],2,w1 0x22577828518ad0dad7751d73e8679dfc38df35bbdc3c83 0 0⟩,⟨[48],1,w2 0x26ce40ee065bfce825254b8ef98348edce9725c3f111b9ccfdaa04dfaa4263a43d9b8ced4d8e323 (-35956666526558) 22221161335265⟩]),
(59,[⟨[7],1,w2 (-0xa11dd5055595f6aa8b39e06335b7d) (-50349) 31116⟩,⟨[43,51],1,none⟩]),
(61,[⟨[24,41,60],1,none⟩]),
(67,[⟨[50,2,66],1,none⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem classRows0_valid : classRows0.all checkPrime = true := by decide +kernel
def divisors0 := (List.range 70).map fun i => divisorWitness (0+i)
theorem coverage0 : divisors0.length = 70 ∧ covers 0 classRows0 divisors0 = true := by decide +kernel
def classRows1 : List (Nat × List Factor) := [
(71,[⟨[4,27,70],1,none⟩]),
(73,[⟨[15],1,w2 0x19f5e8badc5bb6bc74c87dca1d62079be145f08ed0e6e679b4b2424429 1299223665 (-802918108)⟩,⟨[21,57],1,none⟩]),
(79,[⟨[19],1,w2 (-0x377af031f73d3c023022633a8e3fd5dd3eeeb7b1f21ca1c72bf2b5e88c880b3ab8f4d788820e4b797810f448dc97) (-0x5d82e2ed29a3ba) 0x39ca315c521893⟩,⟨[23],1,w1 (-0x401214a46234ba949cfd6f50e4d757572f3129649c3e8004f12a52f2f8cd212f6ec64411e3f89aa47a418c03f4598d4ec08f6e86ffacef9098fd9827ca5a5b105f5d81e203edb3f45d3b28f6ebd341dc484987970ddcf43af90081128fe787c8f037f7110b53737b9b99) 0 0⟩,⟨[36],1,w2 0x10bf0aefa59a66191fd8e2b6bd5193d44dbdf4a8f4baf7a208cd92c7d9acc445fa8b807d8fa8e608fa29ef224501 0xa3e86a59855046 (-0x654b77e7792e5b)⟩]),
(83,[⟨[52],1,w1 (-0x2c0e4fd1c65d2279cc433d1b91e530382fc4a6bbe8c196a1f14c0ee6375df42cd4be0a60b69dac14b24b86354f8a7b5723e74da7eb922b8164bbaba91583975ef8eb) 0 0⟩,⟨[71,30],1,none⟩]),
(89,[⟨[26,85,88],1,none⟩]),
(97,[⟨[62],1,w2 (-0xe731b3798c55eea48511a2c3058a91cc31a452c1011731a061125726e4a5a9f213b29371e21c531edd88ea02a961264512a2d0d683d9011a7fa59ee7ef0010537a7cad337) (-0x1391fad82fd8ea59da1cfc) 0xc1828cdefa359b9c9c7ac⟩,⟨[69,34],1,none⟩]),
(101,[⟨[98,10,100],1,none⟩]),
(103,[⟨[63,42,102],1,none⟩]),
(107,[⟨[29,106,106],1,none⟩]),
(109,[⟨[47],1,w2 0x2f15eaf6a47375cbf0b2a4993321bceaee2bdafc8f3 (-33717309) 20837242⟩,⟨[73],1,w1 (-0x6277d59938311b7b3f814dbe618e5b91ba4e19ca23806eef2cd47971f043b54863f7668cdd630b3b0fe86f1a393ae5c28e816d241ddf7980f2d02db512e220adef96a355868d472b633517f52390219a5a71b4d7e90918da0470e2d0c152bd4ae37895) 0 0⟩,⟨[97],1,w2 0x724a3e085a13948900241d51494386f70091ce49496500dcdfeaf2f930a8fc5e9048b0b87476759a29e97e880494a015008081d52dfa91d24a9955ea2ecd1ca4b 0xae811f8c517753de9b7 (-0x6bd7ead9768f241e0ed)⟩]),
(113,[⟨[68,89,112],1,none⟩]),
(127,[⟨[71,45,126],1,none⟩]),
(131,[⟨[90],1,w2 0xcb4036daa50cafc8624700853bba2083f399a357b793056db625f8ca5687b665c12fa891f2c98d4b1bee679461f04ea866ba96877fec7b1796d1a7a7fb1e1ac261f86179c8afc62045fc3cea4b0718a3ba8715fc596873e138dd 0xf09c44d1b3361b1157d729d8950 (-0x94b264cf1c7f160bdbe6790d6e5)⟩,⟨[34,40],1,none⟩]),
(137,[⟨[123],1,w2 0x273162c0a2ef4cd08f04a8713731d4d4dd5523172202a120e8bf5fb998f0b3cd7af3a033adce4012bfd6160b327223db6003612f4860d950fcdeaaf84dc95 0x561c4cebd9c1a943db25 (-0x3537577ee06e9cdf27e1)⟩,⟨[83,13],1,none⟩]),
(139,[⟨[74],1,w1 (-0xe5abad166053cef5cb3fb91cd721e84f783c2894f9d) 0 0⟩,⟨[52,64],1,none⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem classRows1_valid : classRows1.all checkPrime = true := by decide +kernel
def divisors1 := (List.range 70).map fun i => divisorWitness (70+i)
theorem coverage1 : divisors1.length = 70 ∧ covers 70 classRows1 divisors1 = true := by decide +kernel
def classRows2 : List (Nat × List Factor) := [
(149,[⟨[37,33,148],1,none⟩]),
(151,[⟨[30],1,w1 0xab533fc3795aea7265a97e013b08fbfdc5d3be2ea48e450198b08e9f37c4e04c6a84cf1058dbd510e419cac28131436d1228f1e004f7cfacd0a5 0 0⟩,⟨[79,120],1,none⟩]),
(157,[⟨[109],1,w2 0x2b437efd20abfcac9bec706a46e748ee22d5d62cacd69d74f58a5e9bf12f59ecdc576e0e98ede061ace668df02d338d967f7b85db78b8bb41261f43bc68df614015b122fac1f496db5cbe02ca65210d1 (-0x42c706cc3905fd9ee8da58ea) 0x2944b2d4d632a668ce4bd507⟩,⟨[22,47],1,none⟩]),
(163,[⟨[41],1,w2 (-0xea8b37ed3d83a663cefb29812659de09c093266859f6c2f5fe3a76384d1e5569a656fc0bc1c87) 0xc0bed3ce5d25 (-0x771dc9740fe2)⟩,⟨[116,121],1,none⟩]),
(167,[⟨[32],1,w2 (-0x452d40bc86ebd83a0c3d524afec2588fd8c40c17160bf6cbf04d201b2d109604f15457bcd7f6e8720e17d0dcac16c8ba73f2fcf5471f2067f1dc3f10e0d1b50ed4f58d6e0b10c8314c1094bfa4a0f2a8354d5d67916834989d3) 0x47223d7e076b1aa4a0af5ce2be9 (-0x2bf5e61667ba82cab12dfedc1ba)⟩,⟨[53],1,w1 (-0x1b0c05ffd94d32e782ca8ac15055b25ab15f0bf02cb768c1ee5979beb31ed05236adf39dcc8fbd6af6d) 0 0⟩,⟨[81],1,w1 0x5780780211e699fc7b55ddc9f7e0e4701871f0ccbfafe5325f4748d1095facb0d7a5816d7a88e3e9d16864e8626b7e2ab639c8cbb5ccfcc6c9f147d24b865b 0 0⟩]),
(173,[⟨[36],1,w2 (-0xea6e9b3e9b90eeb511825f0e8130730b6a19ebb) 1245502 (-769718)⟩,⟨[48],1,w2 (-0x7e8e005f23675cac8b9b79c1bb754e2c9521f4728f7b22d7142d) 730741982 (-451597354)⟩,⟨[88],1,w1 (-0x327510604ebae295c390ca00785d2efe82f49e0e38e5f057b5d1d3976d4f5e2bd66725831725008d5b6d8bf85795375087cd44ca3) 0 0⟩]),
(179,[⟨[40],1,w1 (-0x4a594bd77294da14d34b39ec25876bea0b77db05c380a8ab51027e298516e91ce5d73c04ad3da6b3db2b5f3b9608f2f411b075) 0 0⟩,⟨[34,138],1,none⟩]),
(181,[⟨[178],1,w2 (-0x229f5b4759278635054db030af8525c62239ea5ecdec852238330b68dfeeaf7d96cc40064ca2f3fefde144a6347e63) (-0x577422efda6ae7d) 0x360bd4f5374d2a3⟩,⟨[29,2],1,none⟩]),
(191,[⟨[80],1,w2 (-0xb9a9d06c7d55457a58297838988d15850c04bae35) 95595560 (-59077900)⟩,⟨[99,110],1,none⟩]),
(193,[⟨[46],1,w1 (-0x24b49e60108d1ef301814c5cd8724c731f6a6187) 0 0⟩,⟨[170,146],1,none⟩]),
(197,[⟨[25],1,w2 0x8b22796c3cb3858a2721b214dcf4b4b62b8f4554454441ad9eaade93ac68449906073372b89a93de687c8852e45e6a08080ec33aa1b035e5b5b025e5c5ddc2f99ef4c0e5a645009cb88ae7b6e7858994a2f0aa7222ba126cb19d (-0x685f7d9b43bf587da70ba94a7888) 0x40809a0882f526f976d975ea068b⟩,⟨[29,171],1,none⟩]),
(199,[⟨[14],1,w1 (-0xc5fe723f46c47a22870b0ff2d81dca2bb0eec8ce60fb7d858f0e8483) 0 0⟩,⟨[196,184],1,none⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem classRows2_valid : classRows2.all checkPrime = true := by decide +kernel
def divisors2 := (List.range 70).map fun i => divisorWitness (140+i)
theorem coverage2 : divisors2.length = 70 ∧ covers 140 classRows2 divisors2 = true := by decide +kernel
def classRows3 : List (Nat × List Factor) := [
(211,[⟨[83],1,w2 (-0xc2227477a4658231b2c2c1b828a127f621537879c09ae914b25aef058cd83902e4343245d6ef8c5154453abb871eca287930fc5cb4dcad17b8caefafd1c82b902e65d03732049dbdc14baec4d5452f45ae3805) 0x5d5836ce246ec43d0696dfe77a (-0x39afd245839c8423593729f10f)⟩,⟨[155],1,w2 (-0x2146640fab1b781d4a0d0d6c017b25d145f80264b57ebe9d15f653c4fc2e6af9eec3c5f004005538cb208c01d4102d49d2a64648f5d) (-0x14757c54a3d0ea7d5) 0xca4c1f2af9c5e02b⟩,⟨[183],1,w2 0x436b5ac2e4dc3a983c3736d179d724a4f3fc7e8bb1c3dc446e779fc06e6a7b04ceeb225f1b3c7f9b35d1d8ee04fee9d0657473ff121049dc9a2beff52afd454a5f9f598d 0x131dcde9dfe970980d518 (-0xbd05cf5248eb320f9874)⟩]),
(223,[⟨[149],1,w1 0x6a267a5ce131908f625c60d51144d9ce70756dad26d7 0 0⟩,⟨[5,73],1,none⟩]),
(227,[⟨[218,210,226],1,none⟩]),
(229,[⟨[97],1,w2 0x210be4fd9c7f3552a0aebe0a1052f5193cdeaf892641216c472067faeae3ae74e1e5ae8cd9c32fca28128c046fa03c487103147163eafba3f1599459f5e5 0x61f52eea651692f1ad4f (-0x3c89a88d1c23329cc34f)⟩,⟨[140],1,w2 0x14bbbdb73874039a1fc7a8418f00678af2b56833975bd275509834652e1783b361b0fc36a901b79fd10b1f67153af6bd81435 0x14854e58c6abf9215 (-0xcae88d9f3f9f80cd)⟩,⟨[220],1,w2 0x112224f47a5c3d0b8be86892628ec5044d4ea89c701a4b29301c85671da19ffa2ab495328f3c7c6a643ea42d3ea2a20b1f529ee204c996fdbeba9920445f914cbeb61d7fc79474f7372a808ab16cdc04af476bcf329590b5b4b3be741 0x19ab9da324854fb5b6211bae00621 (-0xfdd3f7274b62e44a9a1878b110b6)⟩]),
(233,[⟨[171],1,w1 0x15d1f16b02636e1d46210acf79a540bc423195cd61d0b753bad74d5be5e4c7ff40d4f5d06eab5bb6ee58726c7f7c2488907a2df183402ab2814a01db9a37424dee44a716a5d 0 0⟩,⟨[79,61],1,none⟩]),
(239,[⟨[23,67,238],1,none⟩]),
(241,[⟨[118,81,240],1,none⟩]),
(251,[⟨[151,151,250],1,none⟩]),
(257,[⟨[251,193,256],1,none⟩]),
(263,[⟨[112,235,262],1,none⟩]),
(269,[⟨[254,8,268],1,none⟩]),
(271,[⟨[126,20,270],1,none⟩]),
(277,[⟨[117],1,w2 0x20ea9a20e0144a294b6314c5f226bf8c5c157b836de5cb1c5bbd71e549497147f0bf64900c444e5b415c72c16327b00496f75030a9c7e9d88c35d72409b61f020249b828f4124fabb (-0x728355c64fe6cd7b3432fe) 0x46c4d44d73f4243f939caa⟩,⟨[12,159],1,none⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem classRows3_valid : classRows3.all checkPrime = true := by decide +kernel
def divisors3 := (List.range 70).map fun i => divisorWitness (210+i)
theorem coverage3 : divisors3.length = 70 ∧ covers 210 classRows3 divisors3 = true := by decide +kernel
def classRows4 : List (Nat × List Factor) := [
(281,[⟨[115],1,w2 0x7df8729206216341c4f3a77509bc1b7b435f78f5d310b7b0eeddf374dbd07920274fc1a1197ed020e5b8008969f9701b755d889bb97209e77837df355fa92888feb11be85437a23f2b1c664d89f03231baa905d7f728767809d7b62a8a07179a9f 0xbc4f1c9e6037b67169fc71ecfcb61a (-0x745feaa31e3f38aa17b71c81b3ae35)⟩,⟨[213,165],1,none⟩]),
(283,[⟨[146],1,w1 0x2fda853cceda3dd3612282e80e7fc1996225f595a41156ad9928e352884a0fba61cd37 0 0⟩,⟨[46,136],1,none⟩]),
(293,[⟨[209],1,w1 0x42f1058a45ef58b6c012709ce4cc3ff86a9036615 0 0⟩,⟨[92,83],1,none⟩]),
(307,[⟨[278,236,306],1,none⟩]),
(311,[⟨[54,260,310],1,none⟩]),
(313,[⟨[255,272,312],1,none⟩]),
(317,[⟨[12],1,w1 (-0x2c859d51ab718ee85f2cb6f478ac41e8d6df) 0 0⟩,⟨[82],1,w2 (-0x398c50ff63fa0c1814741f0d1125553ac64462b82386346fc563d497222cb3b67c4c9fdd6e7f8e7815640c84c831423759c3f64ee4b212e53fcf8f) (-0x68a0f10a515ae6beaf7) 0x40a90cdd31c57c0f04f⟩,⟨[222],1,w1 (-0x7daecdbaff118e24d98a195e52b03f9f431e1f25171eb2af23cd8792b49799621f6bc9a64066eeadb58cebd903c3b7941583cb) 0 0⟩]),
(331,[⟨[9],1,w1 (-0x73b5cbdf8adbf86c2eee2811d27c068d4f7f8d901b0eefb7335fd5246825c160765fcac461c6b172026fb38abeebddd853ecbcb5b44f2be8d0dd7b413adf1ae9ef0d987833b75f562f1e7d) 0 0⟩,⟨[139,321],1,none⟩]),
(337,[⟨[233],1,w1 (-0x4e427bb76f2d17c75dd1e49e83ae3f2fe97718dcd62f757c15) 0 0⟩,⟨[7,103],1,none⟩]),
(347,[⟨[332],1,w1 0xc89fb489e26033b5a4c32b8c1f213c0c5781a454b45b9dc072fe82a9ea42a95c0958fee12e8b 0 0⟩,⟨[339,14],1,none⟩]),
(349,[⟨[20,139,348],1,none⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem classRows4_valid : classRows4.all checkPrime = true := by decide +kernel
def divisors4 := (List.range 70).map fun i => divisorWitness (280+i)
theorem coverage4 : divisors4.length = 70 ∧ covers 280 classRows4 divisors4 = true := by decide +kernel
def classRows5 : List (Nat × List Factor) := [
(353,[⟨[173,159,352],1,none⟩]),
(359,[⟨[238,189,358],1,none⟩]),
(367,[⟨[140],1,w1 0x3a73c11058998ba0d85eef1febd5ff8eb777226bb73f12673f1a5d0c777eb420d9b3b496c1012341331a5b417cc65b 0 0⟩,⟨[151,226],1,none⟩]),
(373,[⟨[312,259,372],1,none⟩]),
(379,[⟨[156],1,w2 (-0x16d86a0f09579c23de76dfe7398820165d52343aede929b86e2e7a75ca8d7a634dd0fa7e4c2c86fdfa42fb5a0449febadc2df00402506b7e46ddee940222023cfbe589d97100db9ca93e602d7c45982f25a6e64acb9562f439acb0b477f2ed4313b434416bb) 0 0⟩,⟨[146,222],1,none⟩]),
(383,[⟨[307],1,w1 2453689 0 0⟩,⟨[264,75],1,none⟩]),
(389,[⟨[227],1,w2 (-0x864d8130236341cdcf30cdf909c3f57f6a8c0b3978e8cd2d6cb0a8e8832bb05b67f88d0fc6ca1eb4b1ce957769c216a64081c3516e702857eb1b976f) (-0x243078e63150323abd) 0x165d6dc38d9c78b01d⟩,⟨[358,161],1,none⟩]),
(397,[⟨[73],1,w2 (-0x1c86163480f12aa1fc902a94feec32a31b07b61263ea7b85e04c4bc1679b4e79a2c48ecbbb213b669fc038699a40987f2e6c62150b6c59e22d) (-0x2a8b7405129145c14) 0x1a4ae67c62ab847dd⟩,⟨[223,323],1,none⟩]),
(401,[⟨[11],1,w2 0x8cd1075031e212b3adb19807fb9f9911b59 (-452539) 279668⟩,⟨[192],1,w1 0xc4b749f0884a67b0b944037f0fb76b61043dc31185767012d09f04f30a185daa153c12c154007312822daa6bdb3052b2858e3141743c378845f0cc1dba99c986bc4052633271bb1cfa34be54310a68ec795dcb61 0 0⟩,⟨[197],1,w2 0x116ca588fd5d25afd75f687294803e36b5f2563d5122c4d721170502cdb35ec677fb79565d06eae35220937b0717807be916d1b0589977f (-0x332ac5183a938f22d3) 0x1f9f04b9bd6b270083⟩]),
(409,[⟨[292,30,408],1,none⟩]),
(419,[⟨[291,70,418],1,none⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem classRows5_valid : classRows5.all checkPrime = true := by decide +kernel
def divisors5 := (List.range 70).map fun i => divisorWitness (350+i)
theorem coverage5 : divisors5.length = 70 ∧ covers 350 classRows5 divisors5 = true := by decide +kernel
def classRows6 : List (Nat × List Factor) := [
(421,[⟨[209,78,420],1,none⟩]),
(431,[⟨[43],1,w2 0x342b81fa79c72c9fb1ce5641a5d35241d0e65442bb2344efaca43a756cc2ca89af9bff7c5ae29a782ef3e7c454b (-6446771426461172) 0xe278339dcb10b⟩,⟨[184],1,w1 0xffacc459ebbe8792c990c4562d511e62c5e547b9c3f3bcbf6e6df8da435ae9592f3dc5e61eb87bf101b33cc3ab 0 0⟩,⟨[203],1,w1 0x457d77b1fa271c7 0 0⟩]),
(433,[⟨[123],1,w1 0x83469c8d0ef079321083e46efec9119bfaafdd1bb63630d349cbaa70d395275f46798c21324827d791a24121a465266032dc7c072a2e8835109ab94cdf0e8ad38fd35512a853edf4a31ea6e7c2949dc32c8dda6bbeee4a970e08ea1c206e88e84e975ce30bc9f74de72a1ae481fc7261 0 0⟩,⟨[223,309],1,none⟩]),
(439,[⟨[90],1,w2 0x894d46ce564af337df2b0e301b01b62deb0889f9c4d1e1cbb22de39df3da7c40d47c1cacd353f811b7ac425160f2873c2e128f0dea8388133a0cd978c23de0ead9fb47137f0040605 (-0x1212e504a7dc29c9bd9e5137) 0xb2b69cfc232925cb51aca11⟩,⟨[438,348],1,none⟩]),
(443,[⟨[193,166,442],1,none⟩]),
(449,[⟨[408,190,448],1,none⟩]),
(457,[⟨[105],1,w2 0x11d9c0aefaefeae956dda1ab94605b7bcdbce514a4e54da8ad92520d8b8429bce03a9986e0ba11e7cac632df2c318f6cf14bf455c90086ae6b320a0b46e3602073453 (-0x61d1fea8bd8b0951e6bc7) 0x3c73e976a0df88a8d1a50⟩,⟨[384,351],1,none⟩]),
(461,[⟨[189],1,w1 (-0x19c28842ef69a085ed90d41ffbad49c4a8261eafbb537293d379ef871c10555f5c87bd0903200270d5716d8b26055a3ac62540a34977b1c5e1233ef030fde8aefe120f7b6c40586d7d05e8809198b1f7ea5d31e451226d997af35c5b22daceb3100ad5f7b3fd78904d5351c2a0aa451b0ba49ea31) 0 0⟩,⟨[301],1,w1 (-0x13880847c8008d92f28a953c0b82f2c5a03b68f414ac91115530e63c19610699ea60620c8b203443021406e826b334128285806898421f113a01bfed9c417012447c000736a8aabd) 0 0⟩,⟨[431],1,w1 0x6c1682e2ba564e556f7b5ae6a17923e6577a3c0217ea39d1b9e1b6b57e242a083f4e1b96db198a86c0aa6181b8dcb77cb 0 0⟩]),
(463,[⟨[6],1,w1 0x19dc5170a2a67c16b90dc3de75fb353f144be0fbb6f638490d36db6ab3c927bc7ecb8d162669eb35cae1dca13f2570d126f778c72b0ed88521e7f0a652476cc7b09c25761 0 0⟩,⟨[22],1,w2 0x5dc46705d0caa9d66295cfcfc837 (-548532) 338992⟩,⟨[434],1,w2 0x1059cc6925048f4ae11b173ba7044b34c9f6783b8f7c6fed42f9a14db27890b9e947e4e166e19ed5d707a7c1c45 0x54e8b7eb7b83792 (-0x347941af5c585d3)⟩]),
(467,[⟨[84],1,w1 0x165fc0e75bfc0cca87d7e4965e6828f0dd451e35f6565640dfaa46b27fb76d1f8bf3cd7bfe36c7ed79aa26180b5e08748d182000ccd2b8d9921fb80df09103b54c0a8e4a661 0 0⟩,⟨[397,382],1,none⟩]),
(479,[⟨[34],1,w1 (-0x20be44411d79111d8498b0a40e6cc631f9f10c3bc1550e440116a4b5adc20ad45e6505b0cef386b3b93e7fd3a753f4a989cffe8400500bcec815e4013ec65f065ca39128d85a49bffe233f8a966687aefb) 0 0⟩,⟨[84],1,w1 (-0x1c0a5c8b20bd717cb94e817834539e73174eebad14e9c2fa5b5c8212746a2e6e711afa59af73abe7189886c8ccb13960eb6e9f4d7575e84eaba1cc865b44c1fb04fafb2d9627b504f2a32f876afec418b342a3a7d8bb480466913c57) 0 0⟩,⟨[360],1,w1 (-0x3d8b1f6404f6c48edf414d59eab275cf5a46f7a3b6341df8fcd39f34af59611511461292bd2487409d39d23b66a14338c599485e7f5684e310f5d675d710f841) 0 0⟩]),
(487,[⟨[227],1,w2 (-0x1507965dbf9c557cc9b6402715fc137e20919ff1d6046ceb99dfc65d39e9903b5a51a866a0f5ed4eb86e2f711060aed2a1c4a7c561d9cc1eaa275caa2f7403629c5290c190d3aed61a5931b1a2660b6693da920806a8b663daf3059) 0xfbc752069da2082bae672c9ac1616 (-0x9b9948734c283f7c84bbac873b6a2)⟩,⟨[476,259],1,none⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem classRows6_valid : classRows6.all checkPrime = true := by decide +kernel
def divisors6 := (List.range 70).map fun i => divisorWitness (420+i)
theorem coverage6 : divisors6.length = 70 ∧ covers 420 classRows6 divisors6 = true := by decide +kernel
def classRows7 : List (Nat × List Factor) := [
(491,[⟨[376],1,w1 0x45a7c1cd56c6f259e8c771c6cac9437cf26e4fa5ba1d695614f7dfbf3d1731335206ad170e02f5707ebdf5f91ef76627f8e4f05888d3 0 0⟩,⟨[211,114],1,none⟩]),
(499,[⟨[375],1,w2 5922690611659991 193 (-119)⟩,⟨[173,123],1,none⟩]),
(503,[⟨[368,406,502],1,none⟩]),
(509,[⟨[28],1,w2 0xf47275d50f7a43ca56675c803c869bc3adaa95873413e3bd2c6423511397af7fb75690cae24a1a94bf7984138da2bbd3cd4abfcc2e06511978eda7d4eadda561be5ff2e73159433353758d98c35b3 (-0xd067a5b4c1e3da9c45707105) 0x80cb3b29e4776c76d2fbda2b⟩,⟨[117],1,w1 0x4e297c7fad7b1ca7fd5a1df665ee88e9960b2c54832720886aa7c1fa957f24cbd77038f7c6d066a73cd953b1b4ea8c9fa419c75e37493 0 0⟩,⟨[363],1,w1 0x25db5d3aa4721bccff1c5f5c83b0493d340d7fcaf292dcef45d4b4a8ce4cfbfc104bf85203 0 0⟩]),
(521,[⟨[158],1,w1 0x1f6fcc7f0dec87b0f150afe76a3b502174f693a4a00176d2faeb939e1223960ba2a0a0a586f62bcf7a9f9 0 0⟩,⟨[402],1,w2 0xa5e471650228d2df542a07d91ef2e31ac2914db423088eb591f99 (-125167396) 77353247⟩,⟨[481],1,w2 0x46326aa784fd22be677d3 8486 (-5244)⟩]),
(523,[⟨[353],1,w1 (-0xb21e2cfed0ad94474e285a1082f3df0a834f5d93b1da97bee6a368d6945705280760f49400c2b3b61d5e53bcd42f63ec5e757949c75e90e9e4978e467e44c4d2a21b6d82f4e67af) 0 0⟩,⟨[451,169],1,none⟩]),
(541,[⟨[282],1,w1 (-0x1d9cc3b0a597e3b2fb5a3ffe2fd0c45bd3d853) 0 0⟩,⟨[363],1,w1 0xd1109ae87fb33965d3e83782c918e364af2589e35e856660d6596f7 0 0⟩,⟨[436],1,w2 0x5c287d158cf0a612ab5f8abd0b0252102fff2f0a41a2843e67b8d920cad4c6dd2f51d674cf77111 0x48492130254c6 (-785885554671539)⟩]),
(547,[⟨[76],1,w1 0x5344950e580632fe741dc7dc19779a267d61e4de79d34bc16cb23fa2a79b46c9dc3767355cfdf65f72be7dcf35b1c3e48c3a81fcc0b068a861edb92bc8312ea4e7e499b181d608ccd702286356ec7ac6d703220b048200b0c8a9b 0 0⟩,⟨[417,470],1,none⟩]),
(557,[⟨[349],1,w2 (-0x1d20285a6c5751628b50782dff87e994d1311cc903eac8f9f2811b11ffe481e4ced97c2775f57b162d064135c755e254e8b146d3b795f77f7547b53dd6975d8fa7b2f03ccd0484ed9e413d8f38f7ff91c539ecaf) (-0x25934ff605c0ca4a8f67678d1a) 0x1738b827f67f318ad04cf1dbbd⟩,⟨[232,207],1,none⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem classRows7_valid : classRows7.all checkPrime = true := by decide +kernel
def divisors7 := (List.range 70).map fun i => divisorWitness (490+i)
theorem coverage7 : divisors7.length = 70 ∧ covers 490 classRows7 divisors7 = true := by decide +kernel
def classRows8 : List (Nat × List Factor) := [
(563,[⟨[107],1,w2 0x3aa4026b9a950ad230fb23 (-567) 351⟩,⟨[379,455],1,none⟩]),
(569,[⟨[210],1,w2 0x28c38404d95f71101918bb2ad1 (-57650) 35628⟩,⟨[29,358],1,none⟩]),
(571,[⟨[447],1,w1 0x22fca27e724322731e302f6a51906c6d1b7db3138bc9a03f07c7f90f064c4e743601f7baf419ea807b36e3e2515623b732ec3152b7d7dbfbcd34ecf9663dbd93c3ec116b22f100418e22dc0bf4925e8c0e308dd124c80b51bd9a83e4c3b082427188787590abe27931da8c3c15 0 0⟩,⟨[513,123],1,none⟩]),
(577,[⟨[85],1,w1 0xaf0aecfa9886c6ac96e0cc460163035a2cbb3290e5b6ec8d4bcf8a1782a346f3242d86200055afc4dd0749 0 0⟩,⟨[207],1,w1 (-0x2afec61dca06b7e5f88b1ecbaf8c6ca36bcd7a224d639558f0406d3a504d795b6fe7f51da273564d0e8162c65e8c0845d19e4be446738195) 0 0⟩,⟨[284],1,w2 0x3315c20cc099e73844a7b770c28fa81a7492667efc7ac537e9bb28681683b8c937a45e2183b4beb266f1cbdb49a57db5c552b312aa941d90a3d402182a4f7408d43a2d45daa8ef9f7cceae7d62d24a803e4dbe31645 0x9e86d9664bac19a4a7134525eb (-0x61f8227bca5fb9bcbbd237986a)⟩]),
(587,[⟨[447,155,586],1,none⟩]),
(593,[⟨[224],1,w1 (-0x27ab8bc9b110076bd439677e13086ca4ba5df2869e560ad450ed2886425d621cf96cc083016f10eaea0563a74d820a59cd2e7cc63132f32328b50a5f9) 0 0⟩,⟨[386],1,w2 (-0x3b583b38b079e2d44986c24ae19a5578eb38d3ae19a516c2a08f9a9125f2d742527007747) (-2588863734482) 1599913570310⟩,⟨[575],1,w2 (-0x25a21010c15f56a6ff99f0708b7bc1ff9) (-201378) 124451⟩]),
(599,[⟨[99,191,598],1,none⟩]),
(601,[⟨[41,197,600],1,none⟩]),
(607,[⟨[162],1,w2 (-0x125aaabdd2bb7b7b15163dfb8978ec3c00b1bf4d65d7466d1650a44bf2aa103b69d1570a9e2fd974755524d17a2be3286f1a4a9b3664f849cb) 0x14a13312faf1d8eb9f (-0xcbfc5cf2b4bf154b1)⟩,⟨[177],1,w1 (-0x9842573785915dbddd10d176faee609e48e3647785d7414a9f322da173d1d5114b61a0dabf39a32ae8699560fe2019ef1dd0c1c1ed34e564268d7c95) 0 0⟩,⟨[267],1,w1 (-40656675506545) 0 0⟩]),
(613,[⟨[512],1,w2 (-0x2b341e0743f52f20791f3c0f48f9e6968c8789d5eb90182e37beb7db1f571529ec60a8c6da81d8e46538478c6d1f55071c9e33ad6d083860f848965aaf75754762cd36f04b9478f93ad17305257d7eb0295cff388309a427bf6183244e2f78dd65) 0xa837e6d1d36d06124ae52097c56b0fb (-0x67f56bca579e7312acb42f1680bbbc8)⟩,⟨[525,100],1,none⟩]),
(617,[⟨[187],1,w2 (-0x93c4835144c8fd4488e14bbaacef8dbafbedefcd4eac6e50d1dfaf05fe6e051d9d7bcc9ca23e4fe53184534b9adc3d00b442eabef56d69c67b9f390bfc9fd6455116a6a354027c3d45ad0a6f3956c6192ba37ad) (-0x202e218d309d5eca3a0caf4a659) 0x13e326cd95aa33757f0497e760f⟩,⟨[232,429],1,none⟩]),
(619,[⟨[568],1,w2 0x18700b16327b189f4a2e421c7e6c53744b73d77cdf3a1e4770bb7027e76f66b44efba3388b548b306859b480590212807ecf85d72a214aff295c577cb904b327c7b02e4ca6137a70c582ddd42a4c8c8cf481a33441a56df50d645025b759 0xd559c9c715b7b414fe0db4296eb348 (-0x83d9b4417e36d43f74aab6a05c1769)⟩,⟨[325,50],1,none⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem classRows8_valid : classRows8.all checkPrime = true := by decide +kernel
def divisors8 := (List.range 70).map fun i => divisorWitness (560+i)
theorem coverage8 : divisors8.length = 70 ∧ covers 560 classRows8 divisors8 = true := by decide +kernel
def classRows9 : List (Nat × List Factor) := [
(631,[⟨[130],1,w2 0x2ec4b75133c923c126d044f36fa270c1129a9640b6ff488771385abb0a7199693c6fb48cbaa8fe6a09fcc846bee1a73f75b26037a72910c46a456fc21103369cd3cfb425e705fee293b46df 0xcb6f2638f90fb4283a231acb (-0x7db8d45561d4629174d5772c)⟩,⟨[154],1,w1 (-0xed757667c3142ad41d8d63e40622f4bcfd52e720eec72e760940927ad20dabfad6e13723903aab803059e71ae9021c436ab5fff45c758f) 0 0⟩,⟨[346],1,w1 (-0x253c456f70dfd6cf08b8c6cbbf23a3466d9da2703ecd017dc6617bc8d962095c9f) 0 0⟩]),
(641,[⟨[163,317,640],1,none⟩]),
(643,[⟨[79],1,w1 0xd531550ede458819341630014316aabf2e499132c01932cc07f17473b815e0fa4d7924973 0 0⟩,⟨[194],1,w1 (-0x37d40bc119bc866d8a993e0194f714078108feba2a69e2c49c46826fcae2c1ae7371b5f25b02806620c8ae267b66de78df7c65f7950c831ed3a471e2db92bb9594c44b8c61c12f4fff0389969348d3a7aea47161b383c49ee63fd594fb) 0 0⟩,⟨[369],1,w1 0x34c52d7965b6175960b666e2904f133d0a3be6856d05cfce6f2d7ac66ecfdf83f00644f905555863c5cfc7639fcbdd7e9b3290d3eaf51125663e0f1548455e77a7a61fc189a6251230e39a11d3e9280307244bd8f350011781c8239bfef6abce60565d5d0f6c7f64cf4a095b 0 0⟩]),
(647,[⟨[1,335,646],1,none⟩]),
(653,[⟨[492,353,652],1,none⟩]),
(659,[⟨[137],1,w1 0x3b859ac4222e2ccc1361fd4410f3686a7806a17a7fef74e09bafa97e99b172c18195bdd02f6412edd8e22951332d87ba3768c4c152421e7565df3d87fa1c04eed5f3ea0507fe7e56e29ea68b7cef02e12db89316d7272b7 0 0⟩,⟨[162],1,w1 0xd8575de565f73b3b463a93b2c46bef7bc2fb29d25abddab24e15ce9f712b8215a956d3a7c2e58e938ce7df4cf0e4c3 0 0⟩,⟨[359],1,w1 0x31fd2c0ace1fe2642a74ee8000ba2236bc97f54bc3a5c7b6162e786989ccbb637a32b525369cb4e60b069c5be06421c8615c2b4b401a464dedfdebe72ad96d081acdeb5e03fb7a861c53139e9805bd64546c21951ad55c535353a051a41aeb06743679df201c2f 0 0⟩]),
(661,[⟨[660],1,w2 (-0x3821f1fa0afb30e1337b38e84c8d6e880ae7c1afc2033ba378481498aac2372268115962e66a2a2ff4069b522f50df17f1e41725ebf17bc5ac4516960ea82ef9ab5dd6f9681d) (-0x81221a53a6844093d214e1) 0x4fcdda8bfb13df14cb1e3a⟩,⟨[377,0],1,none⟩]),
(673,[⟨[645,413,672],1,none⟩]),
(677,[⟨[545,425,676],1,none⟩]),
(683,[⟨[395,443,682],1,none⟩]),
(691,[⟨[195,467,690],1,none⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem classRows9_valid : classRows9.all checkPrime = true := by decide +kernel
def divisors9 := (List.range 70).map fun i => divisorWitness (630+i)
theorem coverage9 : divisors9.length = 70 ∧ covers 630 classRows9 divisors9 = true := by decide +kernel
def classRows10 : List (Nat × List Factor) := [
(701,[⟨[499],1,w1 0xce9aafc6804309f8a240d93fcb8d50c7ef43a2b3b663a991e39806b4c844675190b4444811857bb0e2e80912ff1d41a8e202eb3950ee0c3270596c1af32a98c64eebdd69afecec333094e03d4e8664975bf29e0a71f2f4204147629b5d15553b2cba6ce0d61b4c412ed83d7aabb 0 0⟩,⟨[441,201],1,none⟩]),
(709,[⟨[241],1,w2 0x6f1cc7bf440a7e0839a3df4f9127f8d770d14ae5fe90e601927af65e1dc1b92ffd9f1 27393232293481 (-0xf65956afc8a)⟩,⟨[705,467],1,none⟩]),
(719,[⟨[424],1,w1 0xbbb1463d41f92db8a718ff3b196638fd029845a2824ccdb3c5a1d5996c2cafe93 0 0⟩,⟨[282,294],1,none⟩]),
(727,[⟨[33],1,w1 0x367304a77eed0f9dc559d117633a721fbbdc9f914f85904ea709d7865b9659e51829ab5f92b8cc372b2cd08b4f14b6d7231b47a27db1d0577fc319fa976ffb4b44231b1216b9252e2feddfa3f05f6e08c901cf9311800b8c13 0 0⟩,⟨[164],1,w1 0x14a8084c19c9e6c5552d1a0bd6a6839a0482c9 0 0⟩,⟨[529],1,w2 (-0x196dabd08ef2a4057f552a26dd1e91fa853b896ef0e7d06fc4e9e7a16c3b7974068132dedf00a46281ee5c1b7df2825178b5bf2617613677c01d0ffb11db725fa227e2bf6a84426091f2e69b8ed36acbbd31ac707f13de0b1ddcb0bc31) (-0x2f98423e3074fc8c628805bacffa3) 0x1d69da20eb3cdcd5feb46cc35711e⟩]),
(733,[⟨[506],1,w2 (-0x219ae510e65f412ff4312c2882003a809b6358ad361b73dc7ba0bf4eb5bd780b55) (-41098946674) 25399082089⟩,⟨[585,226],1,none⟩]),
(739,[⟨[473,611,738],1,none⟩]),
(743,[⟨[485],1,w1 (-0xfd63084d67fbe206adc0b38a6e1839594eb7b3641a9b5552766243d5eaa1) 0 0⟩,⟨[59,257],1,none⟩]),
(751,[⟨[197,647,750],1,none⟩]),
(757,[⟨[247],1,w1 0x3716b11949d83ec9b0215bf5cc97382dd87b64a478045b413c14866d25bb1dd797d7cba2d018794ba3630eb47d1bbae173adb2b1fb5625de691589cc10ffc6e9eb30937194f9d990ab1bf 0 0⟩,⟨[604,509],1,none⟩]),
(761,[⟨[89],1,w2 0x1a94a5a1c3d4c7a7c440706e00319a7f9a191a99a4e429f7462eba1b88d7aecd4a8d59299cc495336973d5c2c46e347dad2374171174584fdd077b9d06382b9 (-0x55e54163eadee7aa7fe) 0x351552f3d1a8fa9241d⟩,⟨[316,671],1,none⟩]),
(769,[⟨[552,701,768],1,none⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem classRows10_valid : classRows10.all checkPrime = true := by decide +kernel
def divisors10 := (List.range 70).map fun i => divisorWitness (700+i)
theorem coverage10 : divisors10.length = 70 ∧ covers 700 classRows10 divisors10 = true := by decide +kernel
def classRows11 : List (Nat × List Factor) := [
(773,[⟨[464,713,772],1,none⟩]),
(787,[⟨[156,755,786],1,none⟩]),
(797,[⟨[610],1,w1 0x5f7cc6a85d7caf629b185bef728b6313f228548470f6742fc6ebecd01ab241e60a9064e0609241bc959c121119d703931604d6a119b1ef6b97316f6dc16199242339f3bd7fa0af13227a118d9a1935ed2b374bec4a7295e8f041f32d 0 0⟩,⟨[499,186],1,none⟩]),
(809,[⟨[707],1,w2 0x1ad893d594d50a436421ae58853b018c6f021e0a82815981a3e35262da523238d46a273 89234156781483 (-55146563516755)⟩,⟨[606,101],1,none⟩]),
(811,[⟨[654],1,w2 (-0x14f098b6e3bc8431f89dc96d4b4ca6614366a98a0953e7336ac3e7867bc1f0cfccbdd8fcb93) (-0xd942364cb32) 9226653956993⟩,⟨[178,156],1,none⟩]),
(821,[⟨[229,36,820],1,none⟩]),
(823,[⟨[604],1,w2 0x244508637fee2b46a6365f35005237825352f5ee836d640e0bcebd102336b77aa07c6968c442b7c84d2760c02356fbc08644e3660ab1fe7f6ceb399b5598f3d69fe24c90bcf85e3e6c6d7627804ab8a6cd02c678f52d0b27df4a725a3b2ea8dc7baba8e3193 0x2a69eadad81b946d8d48e1c8fc66c5204 (-0x1a362cde30561770af4aa1a141f8942c6)⟩,⟨[48,218],1,none⟩]),
(827,[⟨[103,48,826],1,none⟩]),
(829,[⟨[37],1,w1 (-0xcfc4c7d695f777d436491d5d802bda3e5d7c7b2c9ef1503bebcf16f63e736b75e5f2f1c588d60d88fb2e45cf694d44b2b28e3041c119e7fd930bea6ceabd3ee44c20606511831960c33bb48c9dc9ff4a18a953ea6c8e31673c49) 0 0⟩,⟨[95],1,w1 0x300c325ab1c4300a686eb989e451f1a893f 0 0⟩,⟨[696],1,w2 0x2b1a4f98e54c7efe90f49d94d379e74db386ec69de6c25c7012ee084d7dc113774ecad08140463d3504eace9f50ed77e3b711b8a63b834b62044a1f53437d254231ef65764701edb4add0f3da4823c578b3e3d37f36bfae15754d8a4eb 0x80f9f7b2d6a137936624defc0f800e (-0x4fb50cd7e45c4acd6d199067b3cd6b)⟩]),
(839,[⟨[64],1,w2 (-0x2ee26e6d4798279e6447812815bc00a063b4fafb78c682ddadfe1b52cf014960b3313d12d5f0e23bcc5d9) (-0xe1693f8276e5e) 0x8b4dbfd29145c⟩,⟨[37,774],1,none⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem classRows11_valid : classRows11.all checkPrime = true := by decide +kernel
def divisors11 := (List.range 70).map fun i => divisorWitness (770+i)
theorem coverage11 : divisors11.length = 70 ∧ covers 770 classRows11 divisors11 = true := by decide +kernel
def classRows12 : List (Nat × List Factor) := [
(853,[⟨[215],1,w2 0x28f01a5ce2784fdf81aa0657c5b4c4523d33c7deafb7edfaa5193da2c662cdb642494fe39340f4bb3e9d122ef11a1402d152ad94bea4c9a1ccd2461d0f57a9057e7c8c563f54a6cf935fe6a310fa0630f1b3e2a479 0x169c6e393f19e7f148e6961673fd (-0xdf93d9bab9486c4ea52d161858c)⟩,⟨[478,637],1,none⟩]),
(857,[⟨[93],1,w2 0x25aeeb2a208e4a27f9e42e2480bc1b4d8499d5c49524d0f9fe0a15e13613e5f2c814c8a126c1d11231496130b7e78e9eea811a42380926c77d9def6107b53007deb6d3f (-0x2030c2f9063eb5a1859171) 0x13e4c6f9edf30641189b83⟩,⟨[280,763],1,none⟩]),
(859,[⟨[469],1,w1 0x67e171d512b4cfb0e36eca9f23657e60b2b5f6c5616e19a18e3c540e3cb585ef7f 0 0⟩,⟨[638,389],1,none⟩]),
(863,[⟨[210,120,862],1,none⟩]),
(877,[⟨[672],1,w2 0x4f72303e1bc254f2f7b78fae3b7d (-54389) 33612⟩,⟨[749,204],1,none⟩]),
(881,[⟨[602],1,w1 (-0x11ed214c5f8b5e9598a8d48e10534526719a5d02d8a0cbc29081e459d5987dcd19c556ec7c59147bc953b8109197ca98f7e37a3a6554e17943f89b31f8e13e12c5cfc8f4fb668ad00b50a5fcdad9231887d1064ae78f12bf152cb3550366409334f0af4aa369b935bdf) 0 0⟩,⟨[190,278],1,none⟩]),
(883,[⟨[432],1,w2 0x11cdd0dd353b98132d82c05839e4a7c4a57de6c7c8a4147c5aa0a07f1e74c79b2d3b4fba5c189a3e00b7f62d494ccfdeb7787f6320fd4cd1047fe7b43b69893597eb32dd49b91d298b4e99bc4c96a69c72d6391b5315f1b0be9124f63196ac9ec550d (-0x24e7492689d2df0a01054ea4ca6d9c2f) 0x16ce683e334f7da5c3b874e38d080365⟩,⟨[20,450],1,none⟩]),
(887,[⟨[636],1,w1 (-0x128f84b925a9237c48e6b5c1f32dfca32e0010e0976076158ede1e2c0392c807c76b67dbaa642b3bfab421d4f0e9a3bd83f0ba210e9c9a84563f8659ab5f33c70a6e2a01) 0 0⟩,⟨[828,250],1,none⟩]),
(907,[⟨[42],1,w2 (-0x8235c6e4712c1e76bda6dfeffe2a8aa25) (-2410800) 1489871⟩,⟨[200,864],1,none⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem classRows12_valid : classRows12.all checkPrime = true := by decide +kernel
def divisors12 := (List.range 70).map fun i => divisorWitness (840+i)
theorem coverage12 : divisors12.length = 70 ∧ covers 840 classRows12 divisors12 = true := by decide +kernel
def classRows13 : List (Nat × List Factor) := [
(911,[⟨[702],1,w1 0x1f732b7a68ee392b169eff41b64fd1 0 0⟩,⟨[871,208],1,none⟩]),
(919,[⟨[461],1,w2 0x36888e57220802c633507fa2d87b884068b0e0adf1cda56b11303d30eb178fc4188002f56c430e8a6c3d0b89379 0x45e7acbe637410 (-0x2b337f73bb857b)⟩,⟨[6,457],1,none⟩]),
(929,[⟨[284],1,w2 0x7b44fecdc4d206b53f8a1afbef24b54c3746d4f4b8557e9887cda91ce45422dc36cd1dac771c286d126649ab4fa5ae253eca3e4753 0x1072d433a5af886bfc (-0xa2a4910846fb143af)⟩,⟨[308],1,w2 0xebadc4a75f29735b392ee63b77e7986420515d3e4bd753eac5 (-6315435427) 3902928805⟩,⟨[336],1,w1 (-0x84fc6dcca9da891ce20a2d1a28edb23f4e4c2831681549f339f4fb76f8aa42233db29c2a17931f752a7ce2212e7888548ebb3d64b52bb37ff5171c3c9aea04bae03cfeebb79d3f99cd2c095862dc8d125fb33aea394e2bcfaf77) 0 0⟩]),
(937,[⟨[356],1,w2 0x28d7e80a3f358f41b0ab9791ab9a22ba3b684edd13a7f2d66e58f1709add60024cfb812d61df84e8a69c5aa7b0235fd 0x327a358c1bc994 (-8780594542197416)⟩,⟨[865,580],1,none⟩]),
(941,[⟨[368],1,w2 0x72fcdcf32729e43a6ca4fc2c2e7428ac24825b14d7bdf2c0cd09d4c5e3d923 (-1220921791758) 754527678264⟩,⟨[718],1,w1 0x4716a3d20e9e03b7c9c8c85540c2cc5312b070ab3bdac4dad9686e613 0 0⟩,⟨[795],1,w1 (-0x1ab50c8a9f118f477) 0 0⟩]),
(947,[⟨[424,288,946],1,none⟩]),
(953,[⟨[164],1,w1 (-0x4a401931f05e7749a3c1d7cfc00560af81b0e78ea3cdb342a97973adca32ef78bc9e8c1e7abd5476e8734d9cbf40d51bb4796716df260c80164b77736c186e982ee8e7f7c1ea8c6c9223a546ceab1ae304ac15) 0 0⟩,⟨[676,788],1,none⟩]),
(967,[⟨[750],1,w2 0xcffbee0ce36e02144ba334478fd7118dd73a0ace62445c463fc990928fe4e235fcd1218eaf17302faca17fcafb640b3161 (-0xc254cc7809a3cb15) 0x7818ad3299a6ac5e⟩,⟨[784,216],1,none⟩]),
(971,[⟨[649],1,w2 0x15a0688e86ff3499 (-393) 243⟩,⟨[772,321],1,none⟩]),
(977,[⟨[861,348,976],1,none⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem classRows13_valid : classRows13.all checkPrime = true := by decide +kernel
def divisors13 := (List.range 70).map fun i => divisorWitness (910+i)
theorem coverage13 : divisors13.length = 70 ∧ covers 910 classRows13 divisors13 = true := by decide +kernel
def classRows14 : List (Nat × List Factor) := [
(983,[⟨[759,360,982],1,none⟩]),
(991,[⟨[50],1,w2 (-0x99fc9bd78cdd73c3dbf63) (-581) 359⟩,⟨[426],1,w2 0x21f2559d6ff012364e090f9821dbd5598c04ce43def19efb6064e59c973c1970eb930f2eb7de43da9bfbc385a90ddbdc8d4ab519eff0f8472f 0x1f215da2389b94253eb (-0x133d0e180b8da62ea6a)⟩,⟨[514],1,w1 0x21e67a73e46e6459f4cdbbfbad02fc685a37ea7d781d9aafea1701910e94ba3904eec631c442ae01045060248b6c38e069495e9362257adf90c0cc1d20d8ea41879723754dbc18e020508563ee5f 0 0⟩]),
(997,[⟨[508],1,w2 0x1faae1782fe29f5c335a7ef08956e675091d2963df8d1cf55051a4313db1a07921b (-1732841181777) 0xf95632cff0⟩,⟨[737,488],1,none⟩]),
(1009,[⟨[317,412,1008],1,none⟩]),
(1013,[⟨[750],1,w1 0xfb72aa039ea2407ad54e889b4f4d2c48409cf4916e776eef2b09e9968373a3269f46b7c7fcc2e01d20550142d717d7bc40316b61dfc7e4b8bc660a010d4dcd1aaac753974e1a0a8f1be4065c78f2ecefdfca1294ffd59f04156d6dc2da9600a427a4024d9960c685 0 0⟩,⟨[442,262],1,none⟩]),
(1019,[⟨[147,432,1018],1,none⟩]),
(1021,[⟨[823],1,w1 0x1e644089166691b81abc97fd364b33582945d2d7eff835e06db32100afcc372b96157582e21eb48b1d36d5e994388bd2dcbbf8d49fdb31a28a0f463aa381aa7d82c1e375e8a9980e1f1fec1efc9c39b33cb522e74d45f4510f 0 0⟩,⟨[644,197],1,none⟩]),
(1031,[⟨[680],1,w2 0x13e9cccd34e40cc6bfa4d7bdf72615bf4c86aa1 (-41014385) 25346823⟩,⟨[617,350],1,none⟩]),
(1033,[⟨[942,460,1032],1,none⟩]),
(1039,[⟨[508],1,w2 0x2492887583a98691a8de69506025f9fd3ad6c1358eb7e5ef09d0e2356a79d0dedd80a71412af87399846c663a71b96e7697d2b3 0xda7471bbc0f2190a (-0x87013727d09e64c7)⟩,⟨[333,530],1,none⟩]),
(1049,[⟨[808],1,w2 (-0x2089991266253c4096887ec844f0213ff786eb1df59f47fc78d91cab599100f6129a5d0e6b173703bcc87e3e127aa543cf22c60ea4a361a11aec652b5af2cfdd63838409048fde2fedc6f4b51b3e36595ce1) 0x13276709b3018cd23f2ce45857 (-0xbd64b74d77557df9a0b255368)⟩,⟨[637,240],1,none⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem classRows14_valid : classRows14.all checkPrime = true := by decide +kernel
def divisors14 := (List.range 70).map fun i => divisorWitness (980+i)
theorem coverage14 : divisors14.length = 70 ∧ covers 980 classRows14 divisors14 = true := by decide +kernel
def classRows15 : List (Nat × List Factor) := [
(1051,[⟨[654,496,1050],1,none⟩]),
(1061,[⟨[494,516,1060],1,none⟩]),
(1063,[⟨[986],1,w1 (-0xba185c2386bdbfeb721d5a3b14105aaef8105454dc7aae261f5513165f52ef5245dc0437167c1885c38d600dc19d47eb251ea44433575a3c8b4be9d694e2f44f679c96cee3927) 0 0⟩,⟨[1057,76],1,none⟩]),
(1069,[⟨[487],1,w1 (-394273) 0 0⟩,⟨[870,581],1,none⟩]),
(1087,[⟨[1080],1,w1 (-0x6da7ab2a962afa29cf2281945c791c7153c3017e5348962ad431c74b0a099da16d212604d959deffbcaa7877d8c9832e172d44a0a3b935184824d11651f2f47e5bcb4f11dcfbedac8f6efe0fd6f19f1c9222e656109802d29a5ca03) 0 0⟩,⟨[610,6],1,none⟩]),
(1091,[⟨[1072],1,w1 (-0x3bd7639924ab14a713c0496317e748eebcd2db2b2a6136929c9965a314430701652619c6359690b929c48192a05b864238b1137ab61972d0f0d72a915f39a11a9e26e2d1e5c3c3a4bdf2ff23958bb21abee0c3bdacf63be74cfef27) 0 0⟩,⟨[918,18],1,none⟩]),
(1093,[⟨[1075,580,1092],1,none⟩]),
(1097,[⟨[497],1,w2 0x32a1e4a06056cf8b0f488555 2905 (-1795)⟩,⟨[172,599],1,none⟩]),
(1103,[⟨[925,600,1102],1,none⟩]),
(1109,[⟨[168],1,w2 0x20da5d83a21bf9b21b2add807d92f63113cbc554b6145194608f261a75c948bea8529549483f50d878be24fb3f7d0e22edcf9b64bbfa5 (-0x4702d049410eb87b) 0x2be27a29c9205512⟩,⟨[170,940],1,none⟩]),
(1117,[⟨[715,628,1116],1,none⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem classRows15_valid : classRows15.all checkPrime = true := by decide +kernel
def divisors15 := (List.range 70).map fun i => divisorWitness (1050+i)
theorem coverage15 : divisors15.length = 70 ∧ covers 1050 classRows15 divisors15 = true := by decide +kernel
def classRows16 : List (Nat × List Factor) := [
(1123,[⟨[460],1,w1 (-0x702edd4e555ca5b691f07ca5d3e6faa3f0e3daecb6f78cb5ec0d7f25744c11b) 0 0⟩,⟨[453,662],1,none⟩]),
(1129,[⟨[535,652,1128],1,none⟩]),
(1151,[⟨[298],1,w1 485449694677997 0 0⟩,⟨[20,852],1,none⟩]),
(1153,[⟨[263],1,w2 (-0x10ec62a3d05742d6d4b06559b2f9113121d99ee8fe4e22f95008ddaecd33445600a345cac8b2c909b5d3c33674c7d6759f71315ce2cacec80f28783d12dc5b16b9468fea826e7564db1c85071b3c257aeacadd3317eafd57f61) 0xafaeec093039b34a69b5355f4f1 (-0x6c926db47da490b975209d8a0ff)⟩,⟨[952,889],1,none⟩]),
(1163,[⟨[25,720,1162],1,none⟩]),
(1171,[⟨[911],1,w1 0x3e63a5245affdf186af75bb8f32f27ce75366682b92426b1cb2a520a611899e87bc05e5a93 0 0⟩,⟨[158,259],1,none⟩]),
(1181,[⟨[627],1,w2 (-0x47897f92241e1e87f6c40bf4050fa3aa3a194433aa58cafe9c30e1f194d0e9dedcdfcb6e065) (-330570333729683) 0xb9cd6bc7fb23⟩,⟨[58,553],1,none⟩]),
(1187,[⟨[951],1,w1 0x328c705abebaa1528db5da5d0485f7d4fa91aa228838a373c3d034ff 0 0⟩,⟨[439,235],1,none⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem classRows16_valid : classRows16.all checkPrime = true := by decide +kernel
def divisors16 := (List.range 70).map fun i => divisorWitness (1120+i)
theorem coverage16 : divisors16.length = 70 ∧ covers 1120 classRows16 divisors16 = true := by decide +kernel
def classRows17 : List (Nat × List Factor) := [
(1193,[⟨[768,780,1192],1,none⟩]),
(1201,[⟨[656,796,1200],1,none⟩]),
(1213,[⟨[530],1,w1 (-0x4e488d22cbc7c90015115af3bcd0b1e0f96b14e0138a382dd4073265063d9d933995d4a699ac440ec2198c5) 0 0⟩,⟨[794],1,w2 (-0x13b53d62c366e8a218265b5be7f3de468e8db1d32eca904ea6699a32b5c6197c15b65da0ffa5) (-0xbfad213a8213) 0x7674a46c2e56⟩,⟨[1101],1,w0 47 1 1⟩]),
(1217,[⟨[365],1,w1 0x437fa4e5b0bb23fc848420d54189f63c0063a016e6c5c0dfee37b55f2f 0 0⟩,⟨[548,851],1,none⟩]),
(1223,[⟨[309],1,w1 (-0x1b12387e9c40828c70977e884e48ceaa6ffbb1605e7633e1406a25d0adf04ce4e40866ba68704e0ca4114f953d8e92b09ae211da592847e30bdce9b48b3f8ed7cd5e7f613f245) 0 0⟩,⟨[13,913],1,none⟩]),
(1229,[⟨[264,852,1228],1,none⟩]),
(1231,[⟨[1205],1,w1 (-0xc7b7aef6fd55d423cf02f62f72352c7d8d355cf33e9dc99697bed2f032a6d65eb78cbd96847b38621d43c0f43) 0 0⟩,⟨[275,25],1,none⟩]),
(1237,[⟨[152,868,1236],1,none⟩]),
(1249,[⟨[368],1,w1 0xb608c844668a2722d9d3f7e509689f66158af134a3ffb53da354d33828ca0a96752b0878fbd07ac0e0c81158d3de045d8c130b85bb368a2c07c89f798ea6ba8cf1c73f5b6418efd06e275e80fe38f4a0fbe3300eaeeaa1efdd7fa5a2d9e3d4335debb9ac860ed56637f0b21919159a47 0 0⟩,⟨[943],1,w1 0x772a36f8f006eaa097301b93abd1a8c1ea27f08521ddd9f343522ad835feae9c8130d20f9516f54619f976d484ac12f2bdbbc39495 0 0⟩,⟨[1186],1,w1 (-0x383e1cb990823435419e6e56d70fb5c13c6d5b2cdf16da296125535fe1510ac0438023d6a4927907fe1099a73d980fa9417ab0401b3af619310493987b9b8c3bd0516e6ce0491165b) 0 0⟩]),
(1259,[⟨[1103,912,1258],1,none⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem classRows17_valid : classRows17.all checkPrime = true := by decide +kernel
def divisors17 := (List.range 70).map fun i => divisorWitness (1190+i)
theorem coverage17 : divisors17.length = 70 ∧ covers 1190 classRows17 divisors17 = true := by decide +kernel
def classRows18 : List (Nat × List Factor) := [
(1277,[⟨[327],1,w1 (-0x57d9506dd8a4ede6c59df166f0b46830dd7e72bce589a0d7aeaf3b795d62c6a32551973d97846f33f2111a93f649dd5927973c7de8a8b44057dccde41557069195087) 0 0⟩,⟨[936,949],1,none⟩]),
(1279,[⟨[843,952,1278],1,none⟩]),
(1283,[⟨[1261],1,w1 0x109f9e25fe846b07bd4448c4fdf40430060119dbc49066de9da9b018608867a92e075ab672a0628977ca35dcdfdb03fbd188ac30e8b78c2eb6d5c0d3049db00ef388f72626465ca4b4011caef59033416f8143877a841f00bb4bf929a085145273b64621c77 0 0⟩,⟨[139,21],1,none⟩]),
(1289,[⟨[1099],1,w2 (-0x8c68897ca0cdbe57b30774dafcbb59f75c012f70c395d9cc623d4abdd6aff1782b9a7257bceab024f577219a0449bda2707148597ee93f63417fc3846e339827bb19af722a45be383a93a1cc1368c00d9e690e0707cf032504fccd0653f21200559) (-0x46653fc8a8ccb6c809522872d5fb97) 0x2b811a453fad6cf1e5bd7cab2c951c⟩,⟨[790,189],1,none⟩]),
(1291,[⟨[592],1,w1 0x5edad757ee04e3346b50e6eaaa5b980f0dd36a398920f4b3371bb04907d7d1f214b019495f392072a85565fa60fc71ac83dc2cf186a5ae2c190c469551051b7f178fb66329a36cfa256e96b1 0 0⟩,⟨[880,698],1,none⟩]),
(1297,[⟨[609,988,1296],1,none⟩]),
(1301,[⟨[1114],1,w2 (-211) 0 0⟩,⟨[651,186],1,none⟩]),
(1303,[⟨[531,1000,1302],1,none⟩]),
(1307,[⟨[657],1,w2 (-0x33a43438cbadb1cb86472f5ed4d93af8a6ab4f1997496f8ef2f5a58196c211f8d10524d0abc0b9f5a01c2720bd5340d197b2eacf8270e58dea98793878c68e4e1d525b94fd15ba752a4c7c0dc0b4c13de04042f70de65c2bf46ecfde0c0fa2ca8714fb) 0x159b526362e8d10f66f7894b5e6df46 (-0xd5a590e9a7524e68e82cb5f066bdb2)⟩,⟨[702],1,w1 (-0x1a0c73bc867df195bcfc07ffe2c6c5d9e8fafe24bef6a580d272ba2a1a804629a36527e995fdd3549a975bcfdb92aecd8084eb9d4ec56a569f0961179e78057fc25ce843d7803844f967426335442bce7bb376122f6a9444b3c0d3ec49efefad70f365f61329d732da59697b34e7) 0 0⟩,⟨[1254],1,w1 (-170972089465) 0 0⟩]),
(1319,[⟨[17],1,w2 0xcc58d9aa8e992122446803a7367555b625b83aadbbaf4986512266ff7a4f16400ce2e5aa78c92079b88a43b2c8d3a386bfee811a53151e24d95f8c1893567214edcb5545718c0e6fe47ad66785 0xc4d542b3a2a04be9a889bf7 (-0x79a47b1e50c28d9d558e69b)⟩,⟨[365],1,w2 (-0xa3c5cc95e16292d20ed9c200f96156d4bc22cf7077c40ef2af6def7ed87bfaf07de82144161d14242358fd4e7) 6149255521284068 (-0xd8049f8e8b1f9)⟩,⟨[936],1,w2 0x51599aa7c63d3fdc65c89b88dc6296c3948b3c7224b4a7f0647b631e757d14d9457dcd0f5fb1d7ba637cfcd1ae240dbedc2a6f5421cd59a8cd6b326ae20a06d54e33b19325fe9ad0cc4bbc5e93a1b0c0c58443 0x351244baa7dc80b5a81aad9c22b (-0x20cc4ab243597716dc103c07286)⟩]),
(1321,[⟨[1086],1,w1 (-0xef24b5ade08e8feb2be4ef71b6752b4adaa868d68377516f0e991affb7fb4ef090fbb54223770cacd8c65bb12e27) 0 0⟩,⟨[544,234],1,none⟩]),
(1327,[⟨[49],1,w2 0x743f0370fb6c7141ea34b2f15de89692d59baab9a6e9df60977b226b200fc76f1b8d1ee8e450d63520cf17276bd4f0e16e9560925b166652c6b7b45521f35b638a6df03de0321103 (-0xc06f67ae5950c1de6a7a49) 0x76ecb43bb351a1bea14aa2⟩,⟨[844,1277],1,none⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem classRows18_valid : classRows18.all checkPrime = true := by decide +kernel
def divisors18 := (List.range 70).map fun i => divisorWitness (1260+i)
theorem coverage18 : divisors18.length = 70 ∧ covers 1260 classRows18 divisors18 = true := by decide +kernel
def classRows19 : List (Nat × List Factor) := [
(1361,[⟨[1138,1116,1360],1,none⟩]),
(1367,[⟨[921],1,w1 0x2e5a9d54cd5e597f1227b1bd2ff910c03b96f4bf9153d4ab34496ae2e11be997 0 0⟩,⟨[16,445],1,none⟩]),
(1373,[⟨[20],1,w2 (-0x4f424457dc3f419870251) 2442 (-1509)⟩,⟨[397],1,w2 0x1b6be1f088db71e68ff1061670801b6d57d091970e0765206faa8994d09834c871 (-1481905039122) 915814899959⟩,⟨[955],1,w1 (-0x1d9f8d2b1430dbf2b4710e8af9fdee16022367b60e592fd70a6fbd997c18f81fbf1837e3d916d54f052aa9c77ef466c8e489) 0 0⟩]),
(1381,[⟨[533],1,w1 0x43f3b9ea85bc406b7bb7da5a3a68ac36b921c893fc901b15370238afbb5d9d0243 0 0⟩,⟨[937],1,w1 0x66908ce44ffa0b691a94434bbd18efaee10a39040ea0452b19b74491b32a9f581c521718f3ecfb8f4718c5cec4cd0cdfafd9e53e395f0dc16b2ac17a7f4c9ce6c6e58a4a72d83f6e5189c6add7e5d6b3e19b28ea99f43a021b 0 0⟩,⟨[1291],1,w1 0xc18d5d6f0480106cee69e78514dda9f79785e08359bc5e940cbc744d968f8666181e5d506ab08466369489587c416e7df2b12624fa2a3a545d6a745487982fc53e0a391774d38785f3418bba51af3ccd04c23d3d0429d87718e31e02e5e3f32247385f5c72a432a03e11c982b9d71f56ea777cf 0 0⟩]),
(1399,[⟨[440],1,w1 (-0x3a6ca132649e33278b9f7e1f90ceb242237c25bd72d633423473a84eb5d6565d00d6020aa76f6b187083a7f80f5627541cefb040beee883d3b889fa9862b1c128bd410ad6cd55cbadef07be6771392ea10fa661733331dd425b34b468a4ead613) 0 0⟩,⟨[771,958],1,none⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem classRows19_valid : classRows19.all checkPrime = true := by decide +kernel
def divisors19 := (List.range 70).map fun i => divisorWitness (1330+i)
theorem coverage19 : divisors19.length = 70 ∧ covers 1330 classRows19 divisors19 = true := by decide +kernel
def classRows20 : List (Nat × List Factor) := [
(1409,[⟨[1092],1,w1 (-0x81c6dd1eceba7a1eac67895d46ab371991eb67d58f92fe83d65e0a8de7e08b002e683c674b47d032b1721a5b4c9c47237f2b437) 0 0⟩,⟨[1345,316],1,none⟩]),
(1423,[⟨[1285],1,w1 0x6c29764a60f01db3d624cc21be11c6ae32a55cfce5cbef3516f26bd10f8a435f4e4e5e2a6419f5338c37a3d1cfd97cb88ece7ed8e304d7d30c538e4f6237cd359c27918a88ff12623651b4e93128959e8d7accf06578c48908816fc744b37f78ceb7d70f97ba8af192caf72d4d436c9818811d7b97 0 0⟩,⟨[224,137],1,none⟩]),
(1427,[⟨[66],1,w2 (-0x27a742614b2a4defd9e4c79bb54bdd27a17ddd26e31744722e6b46cdf1d1237330e4ad537f37222340ea79356cacf662a6e495) (-0x29dd0919ad97f53b) 0x19df1c4a556c4d21⟩,⟨[595],1,w1 0x14d660405a71922fb316087f2716c86420839aa2ba11c75014efef6e85163a78eaea8f7b5dc41c9ee90863a329617d4ea3ad6244840241b5afa66237154ef0b25f65962b4728e20c268471381b4892974686ac9f963 0 0⟩,⟨[765],1,w2 (-0x5b81c14f596a92c041b7f47cada10ff411ee70333802065) (-36092176) 22304906⟩]),
(1429,[⟨[322,1252,1428],1,none⟩]),
(1433,[⟨[642],1,w2 0x39b07e4c60f6e39334a98d586a82bd1f65f4f116d3cbf057ef533a95c64ab4c389763661545ff11 (-0xc16fe3d12c6) 8214986977763⟩,⟨[1044],1,w2 0x7d6bdc1b737a63822faf71bf03f98c592be02707d2e615d8cc27b080d4cad62444488bca188ed1cc3964171dbc87db7f2f486cd4bf074ca7b2e8488db3793b017fc2192fe641f38f9804b4341cc635e56bbdfa216ea4687 (-0x53c0304bd79b5703c3879aa0ffc) 0x33c2006cdfe3f3fe053acb15e1d⟩,⟨[1179],1,w2 0x198ca788564aef678d5f0be4545131fe6d16118b84d11d15dffa8bc49742b6a0deab3d657284cdb7c092623d1c2b0883c6a3473881b4b33d0284273a9694c77835cb4ea6c5ba290d7c22c0b9cea1 (-0xf4de7eff0fb3ce49c3cea92bc) 0x9754270720e7f345aa9c4bad6⟩]),
(1439,[⟨[745],1,w1 0x49af2782cf14d8926d513e7d3e8100a4cf1923257bec74a26d56305eb9f3f31b6cbc47f0561f393f4f7055acbb22476c3d879f8539dc1f9d9a65 0 0⟩,⟨[149,693],1,none⟩]),
(1447,[⟨[333],1,w1 0x19d333a584ff79141a9ee5620dacf6a3ab9b211c6975aedaabbb2b20f1 0 0⟩,⟨[1091,1113],1,none⟩]),
(1451,[⟨[388],1,w1 (-0x318c70f18a5233d07a7acba964d347704deeb2de140c94f94742cf523d1e7df5049849e34b3628d911cc8f1c82ffe24901faac61a8228367f62b3f2ea49a275d0b1c50d1b3e380ad7300e43d646d8c51b1374970d19d55be46649e74e89a611d4af54e479fc464ffede69df19f409116f00e105dbb) 0 0⟩,⟨[1324,1062],1,none⟩]),
(1453,[⟨[34,1300,1452],1,none⟩]),
(1459,[⟨[1421,1312,1458],1,none⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem classRows20_valid : classRows20.all checkPrime = true := by decide +kernel
def divisors20 := (List.range 70).map fun i => divisorWitness (1400+i)
theorem coverage20 : divisors20.length = 70 ∧ covers 1400 classRows20 divisors20 = true := by decide +kernel
def classRows21 : List (Nat × List Factor) := [
(1471,[⟨[779],1,w2 0x1354005bcf971916da6d22d181da3f69b347446a6120de4321aa50760bccdf 559695358132 (-345890819508)⟩,⟨[1056],1,w1 (-0x35d0b1c59dd716ad6d7b7689d01db301f29465eb2beedeadeca7f7) 0 0⟩,⟨[1106],1,w1 0x540b957178762b8a5 0 0⟩]),
(1481,[⟨[988],1,w1 0x2820f6a3ec65a76aca3651874fb0a95ac5d642edafbaadd4ca6430d7f19feeed2904d9bd61e61c61d323f574bf373006f363b727d2e24cca9f4c5fddf 0 0⟩,⟨[1028,492],1,none⟩]),
(1483,[⟨[1157,1360,1482],1,none⟩]),
(1487,[⟨[627],1,w2 (-0x3a78b521c09db6e641476d6f16b5f2723ba89db00ba38514772925e9f354b15bb282538187269506a584e68a83984208063110edf37576a8a2051a5a4fa69a31acd5f988ec0f0cdcb2fcfb17a510d0e2cce8333f) 0x18c17a1504599d336a5520dba9e (-0xf4c8ce64ef9b97b2ec83917a50)⟩,⟨[1069,859],1,none⟩]),
(1489,[⟨[1091,1372,1488],1,none⟩]),
(1493,[⟨[1047,1380,1492],1,none⟩]),
(1499,[⟨[981,1392,1498],1,none⟩]),
(1511,[⟨[60],1,w1 (-0x62071adbb21d6911ec6fb8daaa5f675d988771286bb485) 0 0⟩,⟨[231],1,w2 (-0x94bf42784bf75371292c5ab52938531bf76856de991bf8572a976f9d59704da80ccd7eceedfb2fa197101c1f9) 0xa40c8139d4b66a (-0x6561c583bf75e8)⟩,⟨[1219],1,w1 (-0x1bf007104b7cca7b6e9a571373364dae9fb59f52a4062c4086ebbe691) 0 0⟩]),
(1523,[⟨[449],1,w2 (-0x13007007d861d07d86f8e4588d64bbd8a8647bc8c164e7142875ad9342ec354d8741a7) (-2926147096746) 1808354138710⟩,⟨[931,1073],1,none⟩]),
(1531,[⟨[242],1,w1 0x3f6739845af5d65aeb8fa282f8fb9580d6d3af4b45a650507fb1bd0ecde47128ebbdcc64cd7f0e8a066a9a610ce335f58ef91a4ffee689b3a366df88fb3a478118fde3 0 0⟩,⟨[435],1,w1 0x7c42b9ddd812b45c75f2b39c01d56ed0107d065eb332a4e79e8699c7504d1391a13848b7556f06ee83e164bc20198ce87b7cb32a5 0 0⟩,⟨[853],1,w1 (-0xbdd123e76a1e9f174274ae42998dbf32108037fd20caac7fcc91f88473b6fda0158e96200c5fd2de6afe83c6088976ca9cdfb6f9f8741b503b892755f8c33dab6283ea79f77e506d49f9d0093045a4bacc5ecb386d0ca03a9386dec5b8248cab7b1ef2dc13a4f0e1a12f72c70f641bf97acb3168f961) 21 5⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem classRows21_valid : classRows21.all checkPrime = true := by decide +kernel
def divisors21 := (List.range 70).map fun i => divisorWitness (1470+i)
theorem coverage21 : divisors21.length = 70 ∧ covers 1470 classRows21 divisors21 = true := by decide +kernel
def classRows22 : List (Nat × List Factor) := [
(1543,[⟨[497,1480,1542],1,none⟩]),
(1549,[⟨[431,1492,1548],1,none⟩]),
(1553,[⟨[387,1500,1552],1,none⟩]),
(1559,[⟨[203],1,w2 109965 0 0⟩,⟨[831,1355],1,none⟩]),
(1567,[⟨[723],1,w1 0xa4c74d46833dec790ea4de278a3aa3593a7586f5f02f645895c1f3cc11329c7ff4dec652236474aa52ca4e7d74e5b20ec51e920df217639fc8fb07e244df80cb7be9e163ace69 0 0⟩,⟨[35,843],1,none⟩]),
(1571,[⟨[1318],1,w1 (-1825) 5 98⟩,⟨[881,252],1,none⟩]),
(1579,[⟨[719],1,w1 (-0x56663fec631dcb4bf01e141d073aa0ab7894e62b902f10f7a129740952ed01) 0 0⟩,⟨[1320,859],1,none⟩]),
(1583,[⟨[1110],1,w2 (-0x62b5894b4dd41b5760d447d5b5067b9180e0e1d53ef136c7140db4116528e356b0c9ad1e9faa31) 0x632da89320d35 (-0x3d4ac48091b3a)⟩,⟨[30,472],1,none⟩]),
(1597,[⟨[677],1,w2 (-0x8e4e675528535152d665fbe761b65263226c8d34f441fe06b00750ac9dcdb841763) (-2108681755949) 1303161889856⟩,⟨[1060],1,w2 (-0xaf840870ed158ca38df119b50787b65dd880dd3a7252e9a4aa1aa92642dfaf60def4e8ab2cc87143038c5639a8d15) (-0x545193d1a66bdc) 0x341bda0798de85⟩,⟨[1456],1,w1 (-0xe621b1894a0789f77640554d58971e6b4301d0d5e34c65d5ad8dc35923c857725778c71eaec078a021aa064c66532c7cd1f1664826483dafe9932d29a5d39373413addf92612812ba7a3c5ad55c7c196cae8bd4d289ccff16317217b) 0 0⟩]),
(1601,[⟨[737],1,w1 (-0x2675bd790ddaa1e7dca1114104f6360d88c26af2406f83764140b568b498ae9966d00e3bb7df3163bdfa14d4c54b021e37) 0 0⟩,⟨[1186],1,w2 (-0xf8ffacca8f9d7a5b670233e36972cd1aab8ea2b20646f3e8c22f1015956a5141ffd5cc9b07303a08087ef) (-0xe84cdb99e9f31) 0x8f8fa8416fb00⟩,⟨[1278],1,w1 (-87) 0 0⟩])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem classRows22_valid : classRows22.all checkPrime = true := by decide +kernel
def divisors22 := (List.range 67).map fun i => divisorWitness (1540+i)
theorem coverage22 : divisors22.length = 67 ∧ covers 1540 classRows22 divisors22 = true := by decide +kernel
end MO96892.ClassNumber
end

-- Module WitnessNorm
section
namespace MO96892.ClassNumber
open MO96892.DescentNorm
variable [Fact (Irreducible reducedCubic.toPoly)]
noncomputable def witnessValue (z : Coord) : RootAlgebra :=
  (z.a : RootAlgebra) + (z.b : RootAlgebra)*root +
    (z.c : RootAlgebra)*secondGenerator root
theorem fieldNorm_witness (z : Coord) :
    Algebra.norm ℚ (witnessValue z) = ((coordNorm z : ℤ) : ℚ) := by
  let a : ℚ := z.a
  let b : ℚ := z.b
  let c : ℚ := z.c
  have hx : witnessValue z =
      elt (a-1082*c/13) (b+20*c/13) (c/13) := by
    unfold witnessValue elt secondGenerator
    simp only [a,b,c,map_add,map_sub,map_div₀,map_mul,map_ofNat,map_intCast]
    push_cast
    ring
  rw [hx,fieldNormFormula]
  unfold symmetricNorm coordNorm
  dsimp [a,b,c]
  push_cast
  ring
end MO96892.ClassNumber
end

-- Module IntegralWitnessNorm
section
namespace MO96892.ClassNumber
open MO96892.DescentNorm
open scoped NumberField nonZeroDivisors
noncomputable def integralRoot : 𝓞 RootAlgebra :=
  ⟨root, integralTriple 1⟩
noncomputable def integralSecond : 𝓞 RootAlgebra :=
  ⟨secondGenerator root,integralTriple 2⟩
noncomputable def integralWitness (z : Coord) : 𝓞 RootAlgebra :=
  (z.a : 𝓞 RootAlgebra) + (z.b : 𝓞 RootAlgebra)*integralRoot +
    (z.c : 𝓞 RootAlgebra)*integralSecond
theorem integralWitness_coe (z : Coord) :
    (algebraMap (𝓞 RootAlgebra) RootAlgebra) (integralWitness z) = witnessValue z := by
  simp only [integralWitness,witnessValue,map_add,map_mul,map_intCast]
  rfl
theorem integralNorm_witness (z : Coord) :
    Algebra.norm ℤ (integralWitness z) = coordNorm z := by
  apply RingHom.injective_int (algebraMap ℤ ℚ)
  rw [← Algebra.norm_localization (Sₘ := RootAlgebra) ℤ (nonZeroDivisors ℤ)]
  rw [integralWitness_coe]
  have hn := fieldNorm_witness z
  convert! hn using 3 <;> first | apply Subsingleton.elim | rfl
end MO96892.ClassNumber
end

-- Module SevenPlaces
section
namespace MO96892.SPlaces
open NumberField DescentNorm ClassNumber
open scoped NumberField
private theorem prime8221 : Nat.Prime 8221 := by norm_num
private theorem divides_of_valuation_one {a p q d : ℤ} (hp : Prime p) (hd : d=a*q^2)
    (hone : p ∣ d) (htwo : ¬p^2 ∣ d) : p ∣ a := by
  by_contra ha
  have hpq := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp (hd ▸ hone)).resolve_left ha)
  obtain ⟨k,rfl⟩ := hpq
  apply htwo
  exact ⟨a*k^2, by rw [hd]; ring⟩
private theorem ramified_primes_int {a q:ℤ} (h : (52285560:ℤ) = a*q^2) :
    (2:ℤ)∣a ∧ (3:ℤ)∣a ∧ (5:ℤ)∣a ∧ (53:ℤ)∣a ∧ (8221:ℤ)∣a := by
  constructor
  · by_contra ha
    have hp : Prime (2:ℤ) := by norm_num
    have hd : (2:ℤ)∣a*q^2 := h ▸ (by decide : (2:ℤ)∣52285560)
    obtain ⟨k,hk⟩ := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd).resolve_left ha)
    apply ha
    apply divides_of_valuation_one hp (q:=k) (d:=13071390) _ (by decide) (by decide)
    rw [hk] at h
    linarith only [h]
  · exact ⟨divides_of_valuation_one (by norm_num) h (by decide) (by decide),
      divides_of_valuation_one (by norm_num) h (by decide) (by decide),
      divides_of_valuation_one (by norm_num) h (by decide) (by decide),
      divides_of_valuation_one (by norm_num) h (by decide) (by decide)⟩
noncomputable abbrev above (p:ℕ) := (Ideal.span {(p:ℤ)}).primesOver (𝓞 RootAlgebra)
theorem five_ramified_place_counts : Nat.card (above 2) ≤ 2 ∧ Nat.card (above 3) ≤ 2 ∧
    Nat.card (above 5) ≤ 2 ∧ Nat.card (above 53) ≤ 2 ∧ Nat.card (above 8221) ≤ 2 := by
  obtain ⟨q,hq⟩ := field_discr_square
  obtain ⟨h1,h2,h3,h4,h5⟩ := ramified_primes_int hq
  exact ⟨card_above_dvd_discriminant reduced_finrank (by decide) h1,
    card_above_dvd_discriminant reduced_finrank (by decide) h2,
    card_above_dvd_discriminant reduced_finrank (by decide) h3,
    card_above_dvd_discriminant reduced_finrank (by decide) h4,
    card_above_dvd_discriminant reduced_finrank prime8221 h5⟩
end MO96892.SPlaces
namespace MO96892.SPlaces
open NumberField DescentNorm ClassNumber
open scoped NumberField
private noncomputable def distinguished (p : ℕ) : 𝓞 RootAlgebra :=
  if p = 13 then integralSecond+5 else integralRoot+15
private theorem first_eq : integralRoot^3-integralRoot^2-1606*integralRoot+17470=0 := by
  apply Subtype.ext
  exact rootEquation
private theorem second_eq : integralSecond^3+integralSecond^2-2936*integralSecond-2256=0 := by
  apply Subtype.ext
  exact secondGenerator_equation root rootEquation
private theorem unique_root13 : ∀ x : ZMod 13, x^3+x^2-2936*x-2256=0 → x+5=0 := by decide +kernel
private theorem unique_root73 : ∀ x : ZMod 73, x^3-x^2-1606*x+17470=0 → x+15=0 := by decide +kernel
private theorem in_small_residue {p : ℕ} (hp : p = 13 ∨ p = 73)
    (P : Ideal (𝓞 RootAlgebra)) (hn : P.absNorm = p) : distinguished p ∈ P := by
  classical
  have hpr : p.Prime := by obtain rfl | rfl := hp <;> decide
  let k := (𝓞 RootAlgebra) ⧸ P
  have hpos : 0 < Nat.card k := by change 0 < P.absNorm; rw [hn]; exact hpr.pos
  letI : Finite k := (Nat.card_pos_iff.mp hpos).2
  letI : Fintype k := Fintype.ofFinite k
  have hk : Fintype.card k = p := by rw [← Nat.card_eq_fintype_card]; exact hn
  let e := ZMod.ringEquivOfPrime k hpr hk
  let f := e.symm.toRingHom.comp (Ideal.Quotient.mk P)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply e.symm.injective
  rw [map_zero]
  change f (distinguished p) = 0
  rcases hp with rfl | rfl
  · have he := congrArg f second_eq
    simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_zero] at he
    simpa [distinguished,map_ofNat] using unique_root13 _ he
  · have he := congrArg f first_eq
    simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_zero] at he
    simpa [distinguished,map_ofNat] using unique_root73 _ he
private theorem norm_once {p : ℕ} (hp : p = 13 ∨ p = 73) :
    ¬p^2 ∣ (Algebra.norm ℤ (distinguished p)).natAbs := by
  rcases hp with rfl | rfl
  · have h : distinguished 13 = integralWitness ⟨5,0,1⟩ := by simp [distinguished, integralWitness] <;> ring
    rw [h,integralNorm_witness]
    decide +kernel
  · have h : distinguished 73 = integralWitness ⟨15,1,0⟩ := by simp [distinguished, integralWitness] <;> ring
    rw [h,integralNorm_witness]
    decide +kernel
private theorem degree_one_unique {p : ℕ} (hp : p=13 ∨ p=73) {q r : above p}
    (hq : q.1.inertiaDeg ℤ=1) (hr : r.1.inertiaDeg ℤ=1) : q=r := by
  classical
  letI : Fact p.Prime := ⟨by rcases hp with rfl | rfl <;> decide⟩
  let I : Ideal ℤ := Ideal.span {(p:ℤ)}
  letI : q.1.IsPrime := q.2.1
  letI : r.1.IsPrime := r.2.1
  letI : q.1.LiesOver I := q.2.2
  letI : r.1.LiesOver I := r.2.2
  letI : q.1.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q.1 I
  letI : r.1.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal r.1 I
  have hnq : q.1.absNorm=p := by simpa [hq] using (Ideal.pow_inertiaDeg p q.1).symm
  have hnr : r.1.absNorm=p := by simpa [hr] using (Ideal.pow_inertiaDeg p r.1).symm
  apply Subtype.ext
  by_contra hne
  have hi : Ideal.span {distinguished p} ≤ q.1*r.1 := by
    rw [Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_of_isMaximal hne)]
    exact (Ideal.span_singleton_le_iff_mem _).mpr ⟨in_small_residue hp _ hnq,in_small_residue hp _ hnr⟩
  have hd := Ideal.absNorm_dvd_absNorm_of_le hi
  rw [map_mul,Ideal.absNorm_span_singleton,hnq,hnr,← sq] at hd
  exact norm_once hp hd
theorem two_remaining_place_counts {p : ℕ} (hp : p=13 ∨ p=73) : Nat.card (above p) ≤ 2 := by
  classical
  letI : Fact p.Prime := ⟨by rcases hp with rfl | rfl <;> decide⟩
  let I : Ideal ℤ := Ideal.span {(p:ℤ)}
  let w (q : above p) := q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ
  have hpos (q : above p) : 0 < w q := by
    letI : q.1.IsPrime := q.2.1
    exact Nat.mul_pos (q.1.ramificationIdx_pos ℤ) (q.1.inertiaDeg_pos ℤ)
  have hs : ∑ q, w q = 3 := by
    exact (I.sum_ramification_inertia_eq_finrank (𝓞 RootAlgebra)).trans
      ((IsFractionRing.finrank_eq ℤ ℚ (𝓞 RootAlgebra) RootAlgebra).symm.trans reduced_finrank)
  rw [Nat.card_eq_fintype_card]
  by_cases hb : ∃ q, 1 < w q
  · exact card_le_two_of_weight _ hpos hs hb
  · have he (q : above p) : q.1.inertiaDeg ℤ=1 := by
      letI : q.1.IsPrime := q.2.1
      have he := q.1.ramificationIdx_pos ℤ
      have hf := q.1.inertiaDeg_pos ℤ
      have ha := Nat.le_mul_of_pos_left (q.1.inertiaDeg ℤ) he
      have hz : ¬(1 < w q) := fun hn => hb ⟨q,hn⟩
      dsimp [w] at hz
      omega
    exact (Fintype.card_le_one_iff_subsingleton.mpr ⟨fun q r => degree_one_unique hp (he q) (he r)⟩).trans (by decide)
noncomputable def allowedPrimes : Fin 7 → ℕ := ![2,3,5,13,53,73,8221]
theorem seven_place_count : (⋃ i, above (allowedPrimes i)).ncard ≤ 14 := by
  classical
  have h (i : Fin 7) : (above (allowedPrimes i)).ncard ≤ 2 := by
    obtain ⟨a,b,c,d,e⟩ := five_ramified_place_counts
    change Nat.card (above (allowedPrimes i)) ≤ 2
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact two_remaining_place_counts (Or.inl rfl)
    · exact d
    · exact two_remaining_place_counts (Or.inr rfl)
    · exact e
  refine (Set.ncard_iUnion_le_of_fintype _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
  simp
noncomputable def allowedPlaces : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 RootAlgebra)) :=
  IsDedekindDomain.HeightOneSpectrum.asIdeal ⁻¹' (⋃ i, above (allowedPrimes i))
private theorem union_above_finite : (⋃ i, above (allowedPrimes i)).Finite := by
  refine Set.finite_iUnion (fun i => ?_)
  have hp : (allowedPrimes i).Prime := by fin_cases i <;> first | exact prime8221 | decide
  letI : Fact (allowedPrimes i).Prime := ⟨hp⟩
  exact IsDedekindDomain.primesOver_finite _ _
theorem allowedPlaces_finite : allowedPlaces.Finite :=
  union_above_finite.preimage IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn
theorem allowedPlaces_ncard : allowedPlaces.ncard ≤ 14 := by
  classical
  rw [←Set.ncard_image_of_injective allowedPlaces
    IsDedekindDomain.HeightOneSpectrum.asIdeal_injective]
  exact (Set.ncard_le_ncard (Set.image_preimage_subset _ _) union_above_finite).trans seven_place_count
end MO96892.SPlaces
end

-- Module PlaceSupport
section
namespace MO96892.SPlaces
open DescentNorm NumberField
open scoped NumberField
private theorem listed_prime_mem_iff (w : IsDedekindDomain.HeightOneSpectrum (𝓞 RootAlgebra))
    (i : Fin 7) : (((allowedPrimes i : ℕ) : ℤ) : 𝓞 RootAlgebra) ∈ w.asIdeal ↔
      w.asIdeal ∈ above (allowedPrimes i) := by
  let p := allowedPrimes i
  let I : Ideal ℤ := Ideal.span {(p:ℤ)}
  have hlarge : Nat.Prime 8221 := by norm_num
  have hp : p.Prime := by fin_cases i <;> first | exact hlarge | decide
  letI : Fact p.Prime := ⟨hp⟩
  have hmax : I.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  constructor
  · intro hm
    have hle : I ≤ w.asIdeal.under ℤ :=
      (Ideal.span_singleton_le_iff_mem _).mpr hm
    exact ⟨w.isPrime, ⟨hmax.eq_of_le (w.isPrime.comap (algebraMap ℤ _)).ne_top hle⟩⟩
  · rintro ⟨_, hl⟩
    letI : w.asIdeal.LiesOver I := hl
    exact (Ideal.mem_of_liesOver w.asIdeal I (p:ℤ)).mp (Ideal.mem_span_singleton_self _)
theorem mem_allowedPlaces_iff_product_mem (w : IsDedekindDomain.HeightOneSpectrum (𝓞 RootAlgebra)) :
    w ∈ allowedPlaces ↔ ((2*3*5*13*53*73*8221 : ℤ) : 𝓞 RootAlgebra) ∈ w.asIdeal := by
  have h : (2*3*5*13*53*73*8221 : ℤ) = ∏ i, (allowedPrimes i : ℤ) := by decide +kernel
  change w.asIdeal ∈ (⋃ i, above (allowedPrimes i)) ↔ _
  rw [h, Int.cast_prod, Ideal.IsPrime.prod_mem_iff, Set.mem_iUnion]
  simp only [Finset.mem_univ,true_and,listed_prime_mem_iff w]
theorem prime_product_notMem_of_notMem_allowed
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 RootAlgebra)) (hw : w ∉ allowedPlaces) :
    ((2*3*5*13*53*73*8221 : ℤ) : 𝓞 RootAlgebra) ∉ w.asIdeal :=
  fun h => hw ((mem_allowedPlaces_iff_product_mem w).mpr h)
end MO96892.SPlaces
end

-- Module SupportedGenerators
section
namespace MO96892.Descent
open Polynomial IsDedekindDomain MO96892.DescentNorm MO96892.ClassNumber MO96892.SPlaces MO96892.ResidueCharacters
open scoped NumberField
noncomputable abbrev ambient := selmerGroup (K:=RootAlgebra) (S:=allowedPlaces) (n:=2)
private theorem support_eq : supportSet RootAlgebra=allowedPlaces := by
  ext w
  exact (mem_allowedPlaces_iff_product_mem w).symm
theorem representative_mem_ambient (i : Fin 17) : classOf (generatorUnit i) ∈ ambient := by
  intro w hw
  let V := (w.valuation RootAlgebra).valuationSubring
  have ht : root ∈ V.toSubring := w.valuation_le_one (K:=RootAlgebra) integralRoot
  have hd : w.valuation RootAlgebra (supportProduct:RootAlgebra)=1 := by
    have h := (w.valuation_eq_one_iff_notMem (K:=RootAlgebra) (r:=(supportProduct:𝓞 RootAlgebra))).mpr
      (prime_product_notMem_of_notMem_allowed w hw)
    simpa using h
  have hi : (supportProduct:RootAlgebra)⁻¹ ∈ V.toSubring := by
    change w.valuation RootAlgebra (supportProduct:RootAlgebra)⁻¹ ≤ 1
    rw [map_inv₀,hd,inv_one]
  have hb := generators_are_S_units V.toSubring ht hi i
  have hle : w.valuation RootAlgebra (representative i) ≤ 1 := hb.1
  have hge : w.valuation RootAlgebra (representative i)⁻¹ ≤ 1 := hb.2
  rw [map_inv₀] at hge
  have hn := (w.valuation RootAlgebra).ne_zero_iff.mpr (generator_ne_zero i)
  have hv : w.valuation RootAlgebra (representative i)=1 :=
    hle.antisymm ((inv_le_one₀ (pos_iff_ne_zero.mpr hn)).mp hge)
  have h : w.valuationOfNeZero (generatorUnit i)=1 := by
    apply WithZero.coe_inj.mp
    rw [HeightOneSpectrum.valuationOfNeZero_eq]
    exact hv
  change Multiplicative.ofAdd ((Multiplicative.toAdd (w.valuationOfNeZero (generatorUnit i)) : ℤ) : ZMod 2) = 1
  simp [h]
theorem affine_mem_ambient (x y : ℚ) (g : RootAlgebraˣ)
    (hg : (g:RootAlgebra)=elt (x+13742691) (-137016) (-12789))
    (hy : y^2=x^3-80140234196187*x+276094164364591510134) : classOf g ∈ ambient := by
  let r := descentRoot integralRoot
  have ht : integralRoot^3-integralRoot^2-1606*integralRoot+17470=0 := by
    apply Subtype.ext
    exact rootEquation
  have hr := descentRoot_cubic integralRoot ht
  have hvr : (r:RootAlgebra) = descentRoot root := by rfl
  have he : (g:RootAlgebra) = algebraMap ℚ RootAlgebra x-(r:RootAlgebra) := by
    rw [hg,hvr]
    unfold elt descentRoot
    simp only [map_add,map_neg,map_ofNat]
    ring_nf
    <;> simp only [sub_eq_add_neg,add_assoc,add_left_comm,add_comm]
    <;> ac_rfl
  have hpy := congrArg (algebraMap ℚ RootAlgebra) hy
  simp only [map_pow,map_add,map_sub,map_mul,map_ofNat] at hpy
  have h := kummer_mem_supported r (algebraMap ℚ RootAlgebra x) (algebraMap ℚ RootAlgebra y) g he hr hpy
  change QuotientGroup.mk g ∈ selmerGroup (K:=RootAlgebra) (S:=allowedPlaces) (n:=2)
  rw [←support_eq]
  exact h
end MO96892.Descent
end

-- Module Numeric
section
namespace MO96892
def aa : Int := -80140234196187
def bb : Int := 276094164364591510134
def cubic (x : Int) : Int := (x*x+aa)*x+bb
def pairs : List (Int × Int) :=
  [(7485123,9777736800),(5252763,261186120),(5435283,1039268880),
   (14926323,49044949200),(40077579,247865627880),(5800323,2529727200),
   (5221758,40740570),(6111363,3818365920),(84354123,770550229800)]
theorem nine_points : pairs.length = 9 ∧ pairs.Nodup ∧
    pairs.all (fun (x,y) => decide (0 < y ∧ y*y=cubic x)) = true := by decide
theorem rational_witness :
    (134698238330760 : Int)^2 = 6126940947^3 + aa * 6126940947 * 37^4 + bb * 37^6 ∧
    (6126940947 : Int) < 5200000*37^2 ∧ cubic 5200000 < 0 := by decide
theorem smaller_rational_witness :
    (373179225168 : Int)^2 = 109716699^3 + aa * 109716699 * 5^4 + bb * 5^6 ∧
    (109716699 : Int) < 5200000*5^2 := by decide
private def tile (p s : Nat) : Nat → Nat
  | 0 => s
  | k+1 => let z := tile p s k; z ||| (z <<< (p * 2^k))
private theorem tile_sound {p s k n : Nat} (hn : n < p * 2^k)
    (hs : s.testBit (n % p) = true) : (tile p s k).testBit n = true := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one] at hn
    simpa [tile, Nat.mod_eq_of_lt hn] using hs
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at hn
    simp only [tile,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases h : n < p*2^k
    · simp [ih h hs]
    · have h' : p * 2^k ≤ n := by omega
      have h'' : n - p * 2^k < p * 2^k := by omega
      have ms := Nat.sub_mul_mod h'
      have hbit := ih h'' (by rwa [ms])
      simp [h',hbit]
private theorem addC {p x y z w : Int} (h : x%p=y%p) (k : z%p=w%p) :
    (x+z)%p=(y+w)%p := by rw [Int.add_emod x z,Int.add_emod y w,h,k]
private theorem subC {p x y z w : Int} (h : x%p=y%p) (k : z%p=w%p) :
    (x-z)%p=(y-w)%p := by rw [Int.sub_emod x z,Int.sub_emod y w,h,k]
private theorem mulC {p x y z w : Int} (h : x%p=y%p) (k : z%p=w%p) :
    (x*z)%p=(y*w)%p := by rw [Int.mul_emod x z,Int.mul_emod y w,h,k]
private theorem cubicC {p x y : Int} (h : x%p=y%p) : cubic x%p=cubic y%p :=
  addC (mulC (addC (mulC h h) rfl) h) rfl
private def squareCheck (p s : Nat) :=
  ∀ i : Fin p, s.testBit (((i.val : Int)*i.val % p).toNat) = true
private def curveCheck (p s m : Nat) :=
  ∀ i : Fin p, s.testBit ((cubic ((i.val : Int)-11000000) % p).toNat) = true →
    m.testBit i.val = true
private theorem residue_sound {n p s m : Nat} {y : Int} (hp : 0 < p)
    (eqn : y*y = cubic ((n : Int)-11000000))
    (hc : squareCheck p s) (hd : curveCheck p s m) :
    m.testBit (n % p) = true := by
  let ry := (y % (p : Int)).toNat
  have pos : 0 < (p : Int) := by omega
  have hy0 := Int.emod_nonneg y (by omega : (p : Int) ≠ 0)
  have hy1 := Int.emod_lt_of_pos y pos
  have he : (ry : Int) = y % (p : Int) := Int.toNat_of_nonneg hy0
  have hy : ry < p := by omega
  have yy : (ry : Int) % p = y % (p : Int) := by rw [he,Int.emod_emod]
  have nn : ((n % p : Nat) : Int) % p = (n : Int) % p := by
    rw [Int.natCast_emod,Int.emod_emod]
  apply hd ⟨n % p,Nat.mod_lt _ hp⟩
  have r := hc ⟨ry,hy⟩
  change s.testBit ((((ry : Int)*ry) % p).toNat) = true at r
  change s.testBit ((cubic (((n%p : Nat) : Int)-11000000) % p).toNat) = true
  rwa [cubicC (subC nn (z := 11000000) (w := 11000000) rfl),←eqn,←mulC yy yy]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def sieve : Nat :=
  ((1 <<< 16200001)-1)
  &&& tile 128 101063028969916644334873888185079303176 17
  &&& tile 81 496818829978614729331305 18
  &&& tile 25 9741625 20
  &&& tile 7 95 22
  &&& tile 11 1450 21
  &&& tile 13 1772 21
  &&& tile 17 57706 20
  &&& tile 19 154706 20
  &&& tile 23 5987985 20
  &&& tile 29 353651295 20
  &&& tile 31 354810681 19
  &&& tile 37 32792610320 19
  &&& tile 41 1830974652241 19
  &&& tile 43 6020262182262 19
  &&& tile 47 104612732700001 19
  &&& tile 53 6151161387168515 19
  &&& tile 59 111663443412014312 19
  &&& tile 61 1216858569533686604 19
  &&& tile 67 98296539338559078904 18
  &&& tile 71 192872082567507577608 18
  &&& tile 73 6582670719752448666622 18
  &&& tile 79 343790601499238787612277 18
  &&& tile 83 4882379917110968109968401 18
  &&& tile 89 177639732816287603885613659 18
  &&& tile 97 143979932682601345438220619806 18
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem sieve_zero : sieve = 0 := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem lowmask {n N : Nat} (hn : n < N) : (((1 : Nat) <<< N)-1).testBit n = true := by
  simp [Nat.shiftLeft_eq,hn]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem bounded {n : Nat} {y : Int} (hn : n < 16200001)
    (eqn : y*y = cubic ((n : Int)-11000000)) : False := by
  have b0 : (((1 : Nat) <<< 16200001)-1).testBit n = true := by
    exact lowmask hn
  have b128 : (tile 128 101063028969916644334873888185079303176 17).testBit n = true := by
    apply tile_sound (Nat.lt_of_lt_of_le hn (by decide))
    exact residue_sound (s := 2668882576834431627811302641479385619) (by decide) eqn (by unfold squareCheck; decide) (by unfold curveCheck; decide)
  have b81 : (tile 81 496818829978614729331305 18).testBit n = true := by
    apply tile_sound (Nat.lt_of_lt_of_le hn (by decide))
    exact residue_sound (s := 690823977437607959799443) (by decide) eqn (by unfold squareCheck; decide) (by unfold curveCheck; decide)
  have b25 : (tile 25 9741625 20).testBit n = true := by
    apply tile_sound (Nat.lt_of_lt_of_le hn (by decide))
    exact residue_sound (s := 19483219) (by decide) eqn (by unfold squareCheck; decide) (by unfold curveCheck; decide)
  have b7 : (tile 7 95 22).testBit n = true := by
    apply tile_sound (Nat.lt_of_lt_of_le hn (by decide))
    exact residue_sound (s := 23) (by decide) eqn (by unfold squareCheck; decide) (by unfold curveCheck; decide)
  have b11 : (tile 11 1450 21).testBit n = true := by
    apply tile_sound (Nat.lt_of_lt_of_le hn (by decide))
    exact residue_sound (s := 571) (by decide) eqn (by unfold squareCheck; decide) (by unfold curveCheck; decide)
  have b13 : (tile 13 1772 21).testBit n = true := by
    apply tile_sound (Nat.lt_of_lt_of_le hn (by decide))
    exact residue_sound (s := 5659) (by decide) eqn (by unfold squareCheck; decide) (by unfold curveCheck; decide)
  have b17 : (tile 17 57706 20).testBit n = true := by
    apply tile_sound (Nat.lt_of_lt_of_le hn (by decide))
    exact residue_sound (s := 107287) (by decide) eqn (by unfold squareCheck; decide) (by unfold curveCheck; decide)
  have b19 : (tile 19 154706 20).testBit n = true := by
    apply tile_sound (Nat.lt_of_lt_of_le hn (by decide))
    exact residue_sound (s := 199411) (by decide) eqn (by unfold squareCheck; decide) (by unfold curveCheck; decide)
  have b23 : (tile 23 5987985 20).testBit n = true := by
    apply tile_sound (Nat.lt_of_lt_of_le hn (by decide))
    exact residue_sound (s := 340831) (by decide) eqn (by unfold squareCheck; decide) (by unfold curveCheck; decide)
  have b29 : (tile 29 353651295 20).testBit n = true := by
    apply tile_sound (Nat.lt_of_lt_of_le hn (by decide))
    exact residue_sound (s := 332473075) (by decide) eqn (by unfold squareCheck; decide) (by unfold curveCheck; decide)
  have b31 : (tile 31 354810681 19).testBit n = true := by
    apply tile_sound (Nat.lt_of_lt_of_le hn (by decide))
    exact residue_sound (s := 303908791) (by decide) eqn (by unfold squareCheck; decide) (by unfold curveCheck; decide)
  have b37 : (tile 37 32792610320 19).testBit n = true := by
    apply tile_sound (Nat.lt_of_lt_of_le hn (by decide))
    exact residue_sound (s := 96068509339) (by decide) eqn (by unfold squareCheck; decide) (by unfold curveCheck; decide)
  have b41 : (tile 41 1830974652241 19).testBit n = true := by
    apply tile_sound (Nat.lt_of_lt_of_le hn (by decide))
    exact residue_sound (s := 1870503675703) (by decide) eqn (by unfold squareCheck; decide) (by unfold curveCheck; decide)
  have b43 : (tile 43 6020262182262 19).testBit n = true := by
    apply tile_sound (Nat.lt_of_lt_of_le hn (by decide))
    exact residue_sound (s := 3678700564051) (by decide) eqn (by unfold squareCheck; decide) (by unfold curveCheck; decide)
  have b47 : (tile 47 104612732700001 19).testBit n = true := by
    apply tile_sound (Nat.lt_of_lt_of_le hn (by decide))
    exact residue_sound (s := 4626135339999) (by decide) eqn (by unfold squareCheck; decide) (by unfold curveCheck; decide)
  have b53 : (tile 53 6151161387168515 19).testBit n = true := by
    apply tile_sound (Nat.lt_of_lt_of_le hn (by decide))
    exact residue_sound (s := 5310023542746835) (by decide) eqn (by unfold squareCheck; decide) (by unfold curveCheck; decide)
  have b59 : (tile 59 111663443412014312 19).testBit n = true := by
    apply tile_sound (Nat.lt_of_lt_of_le hn (by decide))
    exact residue_sound (s := 156326468341437115) (by decide) eqn (by unfold squareCheck; decide) (by unfold curveCheck; decide)
  have b61 : (tile 61 1216858569533686604 19).testBit n = true := by
    apply tile_sound (Nat.lt_of_lt_of_le hn (by decide))
    exact residue_sound (s := 1662926210933060155) (by decide) eqn (by unfold squareCheck; decide) (by unfold curveCheck; decide)
  have b67 : (tile 67 98296539338559078904 18).testBit n = true := by
    apply tile_sound (Nat.lt_of_lt_of_le hn (by decide))
    exact residue_sound (s := 61808106872519771731) (by decide) eqn (by unfold squareCheck; decide) (by unfold curveCheck; decide)
  have b71 : (tile 71 192872082567507577608 18).testBit n = true := by
    apply tile_sound (Nat.lt_of_lt_of_le hn (by decide))
    exact residue_sound (s := 20052041432995567487) (by decide) eqn (by unfold squareCheck; decide) (by unfold curveCheck; decide)
  have b73 : (tile 73 6582670719752448666622 18).testBit n = true := by
    apply tile_sound (Nat.lt_of_lt_of_le hn (by decide))
    exact residue_sound (s := 9059857384996697084767) (by decide) eqn (by unfold squareCheck; decide) (by unfold curveCheck; decide)
  have b79 : (tile 79 343790601499238787612277 18).testBit n = true := by
    apply tile_sound (Nat.lt_of_lt_of_le hn (by decide))
    exact residue_sound (s := 89932533647391829339959) (by decide) eqn (by unfold squareCheck; decide) (by unfold curveCheck; decide)
  have b83 : (tile 83 4882379917110968109968401 18).testBit n = true := by
    apply tile_sound (Nat.lt_of_lt_of_le hn (by decide))
    exact residue_sound (s := 2911111237809585785085595) (by decide) eqn (by unfold squareCheck; decide) (by unfold curveCheck; decide)
  have b89 : (tile 89 177639732816287603885613659 18).testBit n = true := by
    apply tile_sound (Nat.lt_of_lt_of_le hn (by decide))
    exact residue_sound (s := 526807005835216593886842679) (by decide) eqn (by unfold squareCheck; decide) (by unfold curveCheck; decide)
  have b97 : (tile 97 143979932682601345438220619806 18).testBit n = true := by
    apply tile_sound (Nat.lt_of_lt_of_le hn (by decide))
    exact residue_sound (s := 152076272278209298711361952607) (by decide) eqn (by unfold squareCheck; decide) (by unfold curveCheck; decide)
  have bit : sieve.testBit n = true := by
    unfold sieve
    simp only [Nat.testBit_and,b0,b128,b81,b25,b7,b11,b13,b17,b19,b23,b29,b31,b37,b41,b43,b47,b53,b59,b61,b67,b71,b73,b79,b83,b89,b97,Bool.true_and]
  rw [sieve_zero,Nat.zero_testBit] at bit
  contradiction
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem integral_above_cutoff {x y : Int} (hy : y*y = cubic x) : 5200000 < x := by
  by_cases h : x < -11000000
  · let z := -11000000-x
    have hz : 0 ≤ z := by dsimp [z]; omega
    have hz2 := Int.mul_nonneg hz hz
    have hz3 := Int.mul_nonneg hz2 hz
    have hz4 := Int.mul_nonneg (by decide : (0 : Int) ≤ 33000000) hz2
    have hz5 := Int.mul_nonneg (by decide : (0 : Int) ≤ 282859765803813) hz
    have hyy : 0 ≤ y*y := by
      by_cases hypos : 0 ≤ y
      · exact Int.mul_nonneg hypos hypos
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have repr : cubic x = -(z*z*z) - 33000000*(z*z) - 282859765803813*z - 173363259477351489866 := by
      simp only [cubic,aa,bb,z]
      grind
    omega
  · by_cases hi : 5200000 < x
    · exact hi
    · let n := (x+11000000).toNat
      have he : (n : Int) = x+11000000 := Int.toNat_of_nonneg (by omega)
      have hn : n < 16200001 := by omega
      have hx : (n : Int)-11000000 = x := by omega
      exact False.elim (bounded hn (by rwa [hx]))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem quasi_minimal (p : Nat) (hp : 2 ≤ p) :
    ¬ ((p : Int)^4 ∣ aa ∧ (p : Int)^6 ∣ bb) := by
  intro ⟨ha,hb⟩
  rw [← Int.natCast_pow] at ha hb
  have ha' := Nat.pow_dvd_pow p (show 4 ≤ 6 by decide)
  have dv := Int.dvd_gcd ha (Int.dvd_trans (Int.natCast_dvd_natCast.mpr ha') hb)
  have g : aa.gcd bb = 27 := by decide
  rw [g] at dv
  by_cases h2 : p=2
  · subst p; exact (by decide : ¬ (2^4 ∣ (27 : Nat))) dv
  · have h3 : 3^4 ≤ p^4 := Nat.pow_le_pow_left (by omega) 4
    have hh := Nat.le_of_dvd (by decide) dv
    omega
end MO96892
end

-- Module KummerHalving
section
namespace MO96892.Descent
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open OMA.S_mo_96892
abbrev E := curve aa bb
noncomputable def curvePoly : ℚ[X] := X^3+C (aa:ℚ)*X+C (bb:ℚ)
theorem curvePoly_eq : curvePoly=original := by
  simp [curvePoly, original, originalZ, aa, bb, sub_eq_add_neg, Polynomial.C_ofNat]
theorem curvePoly_irreducible : Irreducible curvePoly := curvePoly_eq ▸ original_irreducible
theorem curvePoly_monic : curvePoly.Monic := by unfold curvePoly; monicity!
theorem curvePoly_deg : curvePoly.natDegree = 3 := by unfold curvePoly; compute_degree!
private theorem noroot (ξ : ℚ) : ξ^3+(aa:ℚ)*ξ+(bb:ℚ) ≠ 0 := by
  have hn := curvePoly_irreducible.not_isRoot_of_natDegree_ne_one
    (by rw [curvePoly_deg]; decide) (x:=ξ)
  simpa [Polynomial.IsRoot, curvePoly] using hn
private instance bundleInstKummerHalving28 : E.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by norm_num [E, curve, aa, bb, Δ, b₂, b₄, b₆, b₈])⟩
theorem half_of_tangent_coefficients {x y : ℚ} (h : E.Nonsingular x y) (ξ l m : ℚ)
    (h2 : x+2*ξ=l^2) (h1 : 2*x*ξ+ξ^2=(aa:ℚ)-2*l*m)
    (h0 : x*ξ^2= -(bb:ℚ)+m^2) :
    ∃ Q : E.Point, (2 : ℕ) • Q = Point.some x y h := by
  have eqn : ξ^3+(aa:ℚ)*ξ+bb=(l*ξ+m)^2 := by
    linear_combination ξ^2*h2 - ξ*h1 + h0
  have hn : l*ξ+m ≠ 0 := fun he => noroot ξ (by simp [he] at eqn; exact eqn)
  have heq : E.Equation ξ (l*ξ+m) := (E.equation_iff _ _).mpr (by simpa [E,curve] using eqn.symm)
  let Q : E.Point := Point.some ξ (l*ξ+m) (E.equation_iff_nonsingular.mp heq)
  have hy : l*ξ+m ≠ E.negY ξ (l*ξ+m) := by
    intro hy; apply hn
    simp only [E,curve,negY,zero_mul,zero_sub,sub_zero] at hy
    linarith
  have hsl : E.slope ξ ξ (l*ξ+m) (l*ξ+m)=l := by
    rw [slope_of_Y_ne rfl hy]
    change (3*ξ^2+2*0*ξ+(aa:ℚ)-0*(l*ξ+m)) /
      (l*ξ+m-(-(l*ξ+m)-0*ξ-0))=l
    apply (div_eq_iff (by simpa [E,curve,negY] using sub_ne_zero.mpr hy)).mpr
    linear_combination 2*ξ*h2-h1
  have hx : x = E.addX ξ ξ (E.slope ξ ξ (l*ξ+m) (l*ξ+m)) := by
    rw [hsl]
    change x=l^2+0*l-0-ξ-ξ
    linear_combination h2
  have hh := nonsingular_add (E.equation_iff_nonsingular.mp heq) (E.equation_iff_nonsingular.mp heq)
    (fun he => hy he.2)
  have hd : (2 : ℕ) • Q = Point.some _ _ hh := by
    rw [two_nsmul]
    exact Point.add_self_of_Y_ne hy
  rcases (Point.X_eq_iff (h₁:=h) (h₂:=hh)).mp hx with hp|hp
  · exact ⟨Q,hd.trans hp.symm⟩
  · refine ⟨-Q,?_⟩
    rw [two_nsmul,←neg_add_rev,←two_nsmul Q,hd,←hp]
end MO96892.Descent
end

-- Module KummerKernel
section
/-!
The quadratic-representative argument specializes the two-descent proof of
Michael Stoll, `EllipticCurves/WeakMordellWeil.lean`,
https://github.com/MichaelStollBayreuth/EllipticCurves (Apache 2.0).
-/
namespace MO96892.Descent
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open OMA.S_mo_96892
private abbrev A := AdjoinRoot curvePoly
private noncomputable abbrev mk := AdjoinRoot.mk curvePoly
private theorem monic' : curvePoly.Monic := by unfold curvePoly; monicity!
private theorem natDeg' : curvePoly.natDegree = 3 := by unfold curvePoly; compute_degree!
private theorem exists_mk_quadratic (z : A) :
    ∃ (w v u : ℚ), z = mk (C w*X^2+C v*X+C u) := by
  obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective z
  let g := q %ₘ curvePoly
  have hne : curvePoly ≠ 1 := by
    intro e
    have h := natDeg'
    simp [e] at h
  have hg : g.natDegree < 3 := by
    rw [←natDeg']
    exact natDegree_modByMonic_lt q monic' hne
  have he : mk q = mk g := by
    change mk q=mk (q %ₘ curvePoly)
    rw [←AdjoinRoot.modByMonicHom_mk monic' q]
    exact (AdjoinRoot.mk_leftInverse monic' (mk q)).symm
  exact ⟨_,_,_,he.trans (congrArg mk (eq_quadratic_of_degree_le_two (p:=g)
    ((natDegree_le_iff_degree_le (n:=2)).mp (Nat.le_of_lt_succ hg))))⟩
private theorem small_inj (p q : ℚ[X]) (hp : p.natDegree ≤ 2) (hq : q.natDegree ≤ 2)
    (he : mk p=mk q) : p=q := by
  apply sub_eq_zero.mp
  by_contra hn
  apply monic'.not_dvd_of_degree_lt hn _ (AdjoinRoot.mk_eq_mk.mp he)
  exact (degree_sub_le p q).trans_lt (max_lt
    (degree_lt_degree (by rw [natDeg']; omega)) (degree_lt_degree (by rw [natDeg']; omega)))
theorem tangent_polynomial_of_square (x : ℚ) (hx : IsSquare (mk (C x-X))) :
    ∃ ξ l m : ℚ, (X-C ξ)^2*(X-C x)+(C l*X+C m)^2=curvePoly := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨w,v,u,hrep⟩ := exists_mk_quadratic z
  let p : ℚ[X] := C w*X^2+C v*X+C u
  have hs : mk (C x-X) = (mk p)^2 := by rw [pow_two,←hrep]; exact hz
  have hw : w≠0 := by
    intro h0
    have h1 : mk (C x-X) = mk ((C v*X+C u)^2) := by
      simpa only [p,h0,map_zero,zero_mul,zero_add,map_pow] using hs
    have he := small_inj (C x-X) ((C v*X+C u)^2) (by compute_degree!) (by compute_degree!) h1
    have hd := congrArg Polynomial.natDegree he
    have hd1 : (C x-X).natDegree=1 := by compute_degree!
    rw [hd1,natDegree_pow] at hd
    omega
  let ξ := v/w
  let l := u-w*(aa:ℚ)-ξ*v
  let m := -w*(bb:ℚ)-ξ*u
  let s : ℚ[X] := C l*X+C m
  have hline : (X-C ξ)*p = C w*curvePoly + s := by
    have hξ : ξ*w=v := by dsimp [ξ]; field_simp
    simp only [p,curvePoly,s,l,m,map_sub,map_mul,map_neg]
    have hξ' : C ξ*C w = (C v : ℚ[X]) := by rw [←map_mul,hξ]
    linear_combination -X^2*hξ'
  have hls : (mk (X-C ξ))*(mk p)=mk s := by
    rw [←map_mul,hline,map_add,map_mul,AdjoinRoot.mk_self,mul_zero,zero_add]
  let q : ℚ[X] := (X-C ξ)^2*(X-C x)+s^2
  have hq : curvePoly ∣ q := by
    apply AdjoinRoot.mk_eq_zero.mp
    have hm : mk (X-C x) = -(mk p)^2 := by rw [←hs,←map_neg]; congr 1; ring
    change mk ((X-C ξ)^2*(X-C x)+s^2)=0
    rw [map_add,map_mul,map_pow,map_pow,hm,←hls]
    ring
  have hqm : q.Monic := by dsimp [q,s]; monicity!
  have he := eq_of_dvd_of_natDegree_le_of_leadingCoeff hq
    (show q.natDegree ≤ curvePoly.natDegree by rw [natDeg']; dsimp [q,s]; compute_degree!)
    (monic'.leadingCoeff.trans hqm.leadingCoeff.symm)
  exact ⟨ξ,l,m,he.symm⟩
theorem half_of_kummer_square {x y : ℚ} (h : E.Nonsingular x y)
    (hs : IsSquare (AdjoinRoot.mk curvePoly (C x-X))) :
    ∃ Q : E.Point, (2 : ℕ) • Q= Point.some x y h := by
  obtain ⟨ξ,l,m,hpol⟩ := tangent_polynomial_of_square x hs
  have ev (u : ℚ) := congrArg (Polynomial.eval u) hpol
  have h0 := ev 0
  have h1 := ev 1
  have hn := ev (-1)
  simp only [curvePoly,eval_add,eval_pow,eval_mul,eval_sub,eval_X,eval_C] at h0 h1 hn
  apply half_of_tangent_coefficients h ξ l m
  · linear_combination h0-(h1+hn)/2
  · linear_combination (h1-hn)/2
  · linear_combination -h0
private instance bundleInstKummerKernel103 : Fact (Irreducible curvePoly) := ⟨curvePoly_irreducible⟩
noncomputable def kummer : E.Point → AdjoinRoot curvePoly
  | .zero => 1
  | .some x _ _ => mk (C x-X)
theorem kummer_ne_zero (P : E.Point) : kummer P ≠ 0 := by
  cases P with
  | zero => exact one_ne_zero
  | some x y h =>
    have hd : (C x-X).natDegree=1 := by compute_degree!
    apply AdjoinRoot.mk_ne_zero_of_natDegree_lt monic'
    · intro he; simp [he] at hd
    · rw [hd,natDeg']; decide
@[simp] theorem kummer_neg (P : E.Point) : kummer (-P)=kummer P := by
  cases P <;> rfl
private theorem short_addPolynomial (x y s : ℚ) :
    E.addPolynomial x y s = (C s*(X-C x)+C y)^2-curvePoly := by
  rw [addPolynomial_eq]
  simp [curvePoly,E,curve,Cubic.toPoly,C_pow,C_ofNat]
  ring
theorem kummer_add_square (P Q : E.Point) :
    IsSquare (kummer P*kummer Q*kummer (P+Q)) := by
  cases P with
  | zero => exact ⟨kummer Q,by change 1*_ *kummer (0+Q) = _; simp⟩
  | some x y h =>
    cases Q with
    | zero => exact ⟨kummer (.some x y h),by simp [show Point.zero=(0:E.Point) by rfl,kummer]⟩
    | some x' y' h' =>
      by_cases he : x=x' ∧ y=E.negY x' y'
      · obtain ⟨rfl,hy⟩ := he
        rw [Point.add_of_Y_eq rfl hy]
        exact ⟨_, mul_one _⟩
      · rw [Point.add_some he]
        let s := E.slope x x' y y'
        let u := E.addX x x' s
        let p : ℚ[X] := C s*(X-C x)+C y
        have hh : p^2-curvePoly = -((X-C x)*(X-C x')*(X-C u)) :=
          (short_addPolynomial x y s).symm.trans (addPolynomial_slope h.1 h'.1 he)
        have hs : p^2-curvePoly = (C x-X)*(C x'-X)*(C u-X) := by rw [hh]; ring
        have hmk := congrArg mk hs
        simp only [map_pow,map_sub,AdjoinRoot.mk_self,sub_zero,map_mul] at hmk
        exact ⟨mk p,by simpa only [kummer,map_sub,pow_two,s,u] using hmk.symm⟩
theorem kummer_square_iff_double (P : E.Point) :
    IsSquare (kummer P) ↔ ∃ Q : E.Point, (2 : ℕ) • Q=P := by
  constructor
  · cases P with
    | zero => exact fun _ => ⟨0,by simp [←Point.zero_def]⟩
    | some x y h => exact half_of_kummer_square h
  · rintro ⟨Q,rfl⟩
    have he := (kummer_add_square Q Q).div (show IsSquare (kummer Q*kummer Q) from ⟨_,rfl⟩)
    simpa [two_nsmul,kummer_ne_zero] using he
theorem double_difference_of_kummer_square {P Q : E.Point}
    (hs : IsSquare (kummer P*kummer Q)) : ∃ R : E.Point, (2 : ℕ) • R=P-Q := by
  apply (kummer_square_iff_double _).mp
  have hh := kummer_add_square P (-Q)
  rw [kummer_neg] at hh
  simpa [sub_eq_add_neg,kummer_ne_zero] using hh.div hs
theorem doubles_of_common_representative {P Q : E.Point} {s u v : AdjoinRoot curvePoly}
    (hP : kummer P=s*u^2) (hQ : kummer Q=s*v^2) :
    ∃ R : E.Point, (2 : ℕ) • R=P-Q := by
  apply double_difference_of_kummer_square
  exact ⟨s*u*v,by rw [hP,hQ]; ring⟩
end MO96892.Descent
end

-- Module CubicEquivalence
section
namespace MO96892.Descent
open Polynomial MO96892.DescentNorm
local instance bundleInstCubicEquivalence7 : Fact (Irreducible original) := ⟨original_irreducible⟩
private theorem reducedRootEq : root^3-root^2-1606*root+17470=0 := by
  have h : (aeval root) reducedCubic.toPoly = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  have hh := (congrArg (fun q : ℚ[X] => (aeval root : ℚ[X] →ₐ[ℚ] RootAlgebra) q) reduced_eq.symm).trans h
  simpa [reduced,reducedZ,map_ofNat] using hh
private theorem imageRootEq : original.eval₂ (algebraMap ℚ RootAlgebra) (descentRoot root) = 0 := by
  simpa [original,originalZ,map_ofNat] using descentRoot_cubic root reducedRootEq
noncomputable def cubicHom : AdjoinRoot original →ₐ[ℚ] RootAlgebra :=
  AdjoinRoot.liftAlgHom original (Algebra.ofId ℚ _) (descentRoot root) imageRootEq
private theorem cubicHom_bijective : Function.Bijective cubicHom := by
  have hm : reducedCubic.toPoly.Monic := Cubic.monic_of_a_eq_one rfl
  let : FiniteDimensional ℚ RootAlgebra := (AdjoinRoot.powerBasis hm.ne_zero).finite
  let : FiniteDimensional ℚ (AdjoinRoot original) := (AdjoinRoot.powerBasis original_irreducible.ne_zero).finite
  have e : Module.finrank ℚ (AdjoinRoot original) = Module.finrank ℚ RootAlgebra := by
    change Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {original}) = Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {reducedCubic.toPoly})
    rw [finrank_quotient_span_eq_natDegree,finrank_quotient_span_eq_natDegree,Cubic.natDegree_of_a_ne_zero one_ne_zero]
    simp [original,originalZ]
    compute_degree!
  exact ⟨cubicHom.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp (show Function.Injective cubicHom.toLinearMap from cubicHom.injective)⟩
noncomputable def cubicEquiv : AdjoinRoot original ≃ₐ[ℚ] RootAlgebra :=
  AlgEquiv.ofBijective cubicHom cubicHom_bijective
theorem cubicEquiv_root : cubicEquiv (AdjoinRoot.root original) = descentRoot root :=
  AdjoinRoot.liftAlgHom_root original (Algebra.ofId ℚ _) (descentRoot root) imageRootEq
theorem kummer_square_iff (x : ℚ) :
    IsSquare (AdjoinRoot.mk original (C x-X)) ↔
    IsSquare (algebraMap ℚ RootAlgebra x-descentRoot root) := by
  have h : cubicEquiv (AdjoinRoot.mk original (C x-X)) = algebraMap ℚ RootAlgebra x-descentRoot root := by
    rw [map_sub,AdjoinRoot.mk_C,map_sub]
    change cubicEquiv (algebraMap ℚ (AdjoinRoot original) x) - cubicEquiv (AdjoinRoot.root original) = _
    rw [AlgEquiv.commutes,cubicEquiv_root]
  rw [← h]
  constructor
  · intro hs
    exact hs.map cubicEquiv
  · intro hs
    simpa using hs.map cubicEquiv.symm
end MO96892.Descent
end

-- Module RightComponent
section
namespace RightComponent
open WeierstrassCurve Polynomial
open WeierstrassCurve.Affine
def short (a b : ℚ) : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, a, b⟩
def rightOf (a b c : ℚ) : (short a b).Point → Prop
  | .zero => True
  | .some x _ _ => c < x
private theorem rightOf_addX {a b c x₁ x₂ y₁ y₂ : ℚ}
    (hc : c^3 + a*c + b < 0) (h₁ : (short a b).Nonsingular x₁ y₁)
    (h₂ : (short a b).Nonsingular x₂ y₂)
    (hxy : ¬ (x₁ = x₂ ∧ y₁ = (short a b).negY x₂ y₂))
    (hx₁ : c < x₁) (hx₂ : c < x₂) :
    c < (short a b).addX x₁ x₂ ((short a b).slope x₁ x₂ y₁ y₂) := by
  let W := short a b
  let m := W.slope x₁ x₂ y₁ y₂
  have H := congrArg (Polynomial.eval c) (addPolynomial_slope h₁.1 h₂.1 hxy)
  change (W.addPolynomial x₁ y₁ m).eval c = _ at H
  simp only [addPolynomial, linePolynomial, polynomial, eval_C, eval_X, eval_neg,
    eval_add, eval_sub, eval_mul, eval_pow] at H
  change (m * (c - x₁) + y₁)^2 + (0 * c + 0) * (m * (c - x₁) + y₁) -
      (c^3 + 0 * c^2 + a*c + b) =
    -((c-x₁) * (c-x₂) * (c - W.addX x₁ x₂ m)) at H
  have hprod : (c-x₁) * (c-x₂) * (c - W.addX x₁ x₂ m) < 0 := by
    linarith only [hc, H, sq_nonneg (m * (c-x₁) + y₁)]
  have hpos : 0 < (c-x₁) * (c-x₂) := mul_pos_of_neg_of_neg (sub_neg.mpr hx₁) (sub_neg.mpr hx₂)
  apply lt_of_not_ge
  intro h
  exact (not_lt_of_ge (mul_nonneg hpos.le (sub_nonneg.mpr h))) hprod
def rightSubgroup (a b c : ℚ) (hc : c^3 + a*c + b < 0) : AddSubgroup (short a b).Point where
  carrier := {P | rightOf a b c P}
  zero_mem' := trivial
  neg_mem' := by
    rintro (_ | ⟨x,y,h⟩) hP <;> exact hP
  add_mem' := by
    rintro (_ | ⟨x₁,y₁,h₁⟩) (_ | ⟨x₂,y₂,h₂⟩) hP hQ
    · trivial
    · exact hQ
    · exact hP
    · by_cases hxy : x₁ = x₂ ∧ y₁ = (short a b).negY x₂ y₂
      · rw [Point.add_of_Y_eq hxy.1 hxy.2]
        trivial
      · rw [Point.add_some hxy]
        exact rightOf_addX hc h₁ h₂ hxy hP hQ
end RightComponent
end

-- Module Integration
section
namespace MO96892
open OMA.S_mo_96892
open WeierstrassCurve WeierstrassCurve.Affine
private theorem elliptic : (curve aa bb).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by norm_num [curve, aa, bb, Δ, b₂, b₄, b₆, b₈])⟩
private theorem many :
    ∃ S : Finset (ℤ × ℤ), 2^(2+1) < S.card ∧
      ∀ P ∈ S, 0 < P.2 ∧ P.2^2 = P.1^3 + aa*P.1 + bb := by
  refine ⟨pairs.toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup nine_points.2.1, nine_points.1]
    decide
  · rintro ⟨x,y⟩ hp
    have hm : (x,y) ∈ pairs := List.mem_toFinset.mp hp
    have h := List.all_eq_true.mp nine_points.2.2 (x,y) hm
    have h' : 0 < y ∧ y*y = cubic x := of_decide_eq_true h
    refine ⟨h'.1, ?_⟩
    calc y^2 = y*y := pow_two y
         _ = cubic x := h'.2
         _ = x^3 + aa*x + bb := by unfold cubic; ring
private theorem cut_neg : (5200000:ℚ)^3 + (aa:ℚ)*5200000 + bb < 0 := by norm_num [aa,bb]
private abbrev subgroup := RightComponent.rightSubgroup (aa:ℚ) (bb:ℚ) 5200000 cut_neg
private theorem integral_mem {P : (curve aa bb).Point} (hP : integralPoint aa bb P) :
    P ∈ subgroup := by
  cases P with
  | zero => exact hP.elim
  | some x y h =>
    rcases hP with ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩
    have he := ((curve aa bb).equation_iff _ _).mp h.1
    have hq : (n:ℚ)^2 = (m:ℚ)^3 + (aa:ℚ)*m + bb := by simpa [curve] using he
    have hi : n^2 = m^3 + aa*m + bb := by exact_mod_cast hq
    have hy : n*n = cubic m := by
      calc n*n = n^2 := (pow_two n).symm
           _ = m^3 + aa*m + bb := hi
           _ = cubic m := by unfold cubic; ring
    change (5200000 : ℚ) < (m : ℚ)
    exact_mod_cast integral_above_cutoff hy
private theorem subgroup_ne_top : subgroup ≠ ⊤ := by
  let x : ℚ := 109716699/25
  let y : ℚ := 373179225168/125
  let : (curve aa bb).IsElliptic := elliptic
  have he : (curve aa bb).Equation x y := by
    apply ((curve aa bb).equation_iff _ _).mpr
    norm_num [x,y,curve,aa,bb]
  let Q : (curve aa bb).Point := .some x y ((curve aa bb).equation_iff_nonsingular.mp he)
  have hπ : Q ∉ subgroup := by
    change ¬ ((5200000 : ℚ) < x)
    norm_num [x]
  intro ht
  exact hπ (by rw [ht]; exact AddSubgroup.mem_top Q)
theorem integralClosure_ne_top :
    AddSubgroup.closure {P : (curve aa bb).Point | integralPoint aa bb P} ≠ ⊤ := by
  intro heq
  have hc : AddSubgroup.closure {P : (curve aa bb).Point | integralPoint aa bb P} ≤ subgroup :=
    (AddSubgroup.closure_le subgroup).mpr (fun _ h => integral_mem h)
  rw [heq] at hc
  exact subgroup_ne_top (top_unique hc)
theorem disproof_of_mordell_weil
    (hMW : Nonempty ((curve aa bb).Point ≃+ (Fin 2 → ℤ))) :
    ¬ (type_of% @OMA.S_mo_96892.main) := by
  intro hall
  obtain ⟨G,hG,hgen⟩ := hall aa bb 2 elliptic (fun p hp => quasi_minimal p hp.two_le) hMW many
  have hc : AddSubgroup.closure (Set.range G) ≤ subgroup := by
    apply (AddSubgroup.closure_le subgroup).mpr
    rintro _ ⟨i,rfl⟩
    exact integral_mem (hG i)
  rw [hgen] at hc
  exact subgroup_ne_top (top_unique hc)
end MO96892
end

-- Module SelmerMatrix
section
namespace MO96892
def inSelmerMatrixKernel (v : BitVec 17) : Prop :=
  ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor (v.getLsbD 0) (v.getLsbD 2))) (v.getLsbD 4))) (v.getLsbD 5))) (v.getLsbD 6))) (v.getLsbD 7))) (v.getLsbD 10))) (v.getLsbD 14))) = false ∧
  ((Bool.xor (v.getLsbD 3) (v.getLsbD 4))) = false ∧
  ((Bool.xor (v.getLsbD 5) (v.getLsbD 6))) = false ∧
  ((Bool.xor (v.getLsbD 7) (v.getLsbD 8))) = false ∧
  (v.getLsbD 9) = false ∧
  ((Bool.xor (v.getLsbD 11) (v.getLsbD 12))) = false ∧
  (v.getLsbD 13) = false ∧
  ((Bool.xor (v.getLsbD 15) (v.getLsbD 16))) = false ∧
  ((Bool.xor ((Bool.xor ((Bool.xor (v.getLsbD 1) (v.getLsbD 6))) (v.getLsbD 7))) (v.getLsbD 15))) = false ∧
  ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor (v.getLsbD 1) (v.getLsbD 6))) (v.getLsbD 7))) (v.getLsbD 12))) (v.getLsbD 15))) (v.getLsbD 16))) = false ∧
  (v.getLsbD 3) = false ∧
  (v.getLsbD 5) = false ∧
  (v.getLsbD 8) = false ∧
  ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor (v.getLsbD 8) (v.getLsbD 9))) (v.getLsbD 10))) (v.getLsbD 13))) (v.getLsbD 14))) (v.getLsbD 16))) = false ∧
  (v.getLsbD 12) = false
private theorem eq_of_bits (v w : BitVec 17)
    (h0 : v.getLsbD 0 = w.getLsbD 0)
    (h1 : v.getLsbD 1 = w.getLsbD 1)
    (h2 : v.getLsbD 2 = w.getLsbD 2)
    (h3 : v.getLsbD 3 = w.getLsbD 3)
    (h4 : v.getLsbD 4 = w.getLsbD 4)
    (h5 : v.getLsbD 5 = w.getLsbD 5)
    (h6 : v.getLsbD 6 = w.getLsbD 6)
    (h7 : v.getLsbD 7 = w.getLsbD 7)
    (h8 : v.getLsbD 8 = w.getLsbD 8)
    (h9 : v.getLsbD 9 = w.getLsbD 9)
    (h10 : v.getLsbD 10 = w.getLsbD 10)
    (h11 : v.getLsbD 11 = w.getLsbD 11)
    (h12 : v.getLsbD 12 = w.getLsbD 12)
    (h13 : v.getLsbD 13 = w.getLsbD 13)
    (h14 : v.getLsbD 14 = w.getLsbD 14)
    (h15 : v.getLsbD 15 = w.getLsbD 15)
    (h16 : v.getLsbD 16 = w.getLsbD 16)
    : v = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
theorem selmerMatrixKernel_eq (v : BitVec 17) :
    inSelmerMatrixKernel v ↔ v = 0 ∨ v = 5 ∨ v = 17408 ∨ v = 17413 := by
  constructor
  · intro h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    cases b9 : v.getLsbD 9 with
    | false =>
      cases b13 : v.getLsbD 13 with
      | false =>
        cases b3 : v.getLsbD 3 with
        | false =>
          cases b4 : v.getLsbD 4 with
          | false =>
            cases b5 : v.getLsbD 5 with
            | false =>
              cases b6 : v.getLsbD 6 with
              | false =>
                cases b8 : v.getLsbD 8 with
                | false =>
                  cases b7 : v.getLsbD 7 with
                  | false =>
                    cases b12 : v.getLsbD 12 with
                    | false =>
                      cases b11 : v.getLsbD 11 with
                      | false =>
                        cases b15 : v.getLsbD 15 with
                        | false =>
                          cases b16 : v.getLsbD 16 with
                          | false =>
                            cases b1 : v.getLsbD 1 with
                            | false =>
                              cases b10 : v.getLsbD 10 with
                              | false =>
                                cases b14 : v.getLsbD 14 with
                                | false =>
                                  cases b0 : v.getLsbD 0 with
                                  | false =>
                                    cases b2 : v.getLsbD 2 with
                                    | false =>
                                      left
                                      apply eq_of_bits <;> assumption
                                    | true =>
                                      rw [b0, b2, b4, b5, b6, b7, b10, b14] at h0
                                      contradiction
                                  | true =>
                                    cases b2 : v.getLsbD 2 with
                                    | false =>
                                      rw [b0, b2, b4, b5, b6, b7, b10, b14] at h0
                                      contradiction
                                    | true =>
                                      right; left
                                      apply eq_of_bits <;> assumption
                                | true =>
                                  rw [b8, b9, b10, b13, b14, b16] at h13
                                  contradiction
                              | true =>
                                cases b14 : v.getLsbD 14 with
                                | false =>
                                  rw [b8, b9, b10, b13, b14, b16] at h13
                                  contradiction
                                | true =>
                                  cases b0 : v.getLsbD 0 with
                                  | false =>
                                    cases b2 : v.getLsbD 2 with
                                    | false =>
                                      right; right; left
                                      apply eq_of_bits <;> assumption
                                    | true =>
                                      rw [b0, b2, b4, b5, b6, b7, b10, b14] at h0
                                      contradiction
                                  | true =>
                                    cases b2 : v.getLsbD 2 with
                                    | false =>
                                      rw [b0, b2, b4, b5, b6, b7, b10, b14] at h0
                                      contradiction
                                    | true =>
                                      right; right; right
                                      apply eq_of_bits <;> assumption
                            | true =>
                              rw [b1, b6, b7, b15] at h8
                              contradiction
                          | true =>
                            rw [b15, b16] at h7
                            contradiction
                        | true =>
                          cases b16 : v.getLsbD 16 with
                          | false =>
                            rw [b15, b16] at h7
                            contradiction
                          | true =>
                            cases b1 : v.getLsbD 1 with
                            | false =>
                              rw [b1, b6, b7, b15] at h8
                              contradiction
                            | true =>
                              rw [b1, b6, b7, b12, b15, b16] at h9
                              contradiction
                      | true =>
                        rw [b11, b12] at h5
                        contradiction
                    | true =>
                      rw [b12] at h14
                      contradiction
                  | true =>
                    rw [b7, b8] at h3
                    contradiction
                | true =>
                  rw [b8] at h12
                  contradiction
              | true =>
                rw [b5, b6] at h2
                contradiction
            | true =>
              rw [b5] at h11
              contradiction
          | true =>
            rw [b3, b4] at h1
            contradiction
        | true =>
          rw [b3] at h10
          contradiction
      | true =>
        rw [b13] at h6
        contradiction
    | true =>
      rw [b9] at h4
      contradiction
  · rintro (rfl | rfl | rfl | rfl) <;> unfold inSelmerMatrixKernel <;> decide
end MO96892
end

-- Module RankBridge
section
namespace MO96892
abbrev doubles (G : Type*) [AddCommGroup G] : Submodule ℤ G :=
  (nsmulAddMonoidHom (α := G) 2).range.toIntSubmodule
theorem card_mod_doubles (G : Type*) [AddCommGroup G] [Module.Finite ℤ G]
    [Module.IsTorsionFree ℤ G] :
    Nat.card (G ⧸ doubles G) = 2 ^ Module.finrank ℤ G := by
  change (nsmulAddMonoidHom (α := G) 2).range.index = _
  exact AddSubgroup.index_range_nsmul G 2
theorem equiv_rank_two_of_card_mod_doubles (G : Type*) [AddCommGroup G]
    [Module.Finite ℤ G] [Module.IsTorsionFree ℤ G]
    (hc : Nat.card (G ⧸ doubles G) = 4) :
    Nonempty (G ≃+ (Fin 2 → ℤ)) := by
  have hp : 2 ^ Module.finrank ℤ G = (2 : ℕ) ^ 2 :=
    (card_mod_doubles G).symm.trans hc
  have hr := Nat.pow_right_injective (by decide : 2 ≤ 2) hp
  exact ⟨(Module.finBasisOfFinrankEq ℤ G hr).equivFun.toAddEquiv⟩
open OMA.S_mo_96892
open WeierstrassCurve WeierstrassCurve.Affine
theorem disproof_of_doubling_bound
    [Module.Finite ℤ (curve aa bb).Point] [Module.IsTorsionFree ℤ (curve aa bb).Point]
    (hc : Nat.card ((curve aa bb).Point ⧸ doubles (curve aa bb).Point) ≤ 4) :
    ¬ (type_of% @OMA.S_mo_96892.main) := by
  let G := (curve aa bb).Point
  let r := Module.finrank ℤ G
  have hpow : 2 ^ r ≤ (2 : ℕ)^2 := (card_mod_doubles G).symm.le.trans hc
  have hr : r ≤ 2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hsize : 2 ^ (r+1) < 9 := by
    calc
      2^(r+1) ≤ 2^(2+1) := Nat.pow_le_pow_right (by decide) (by omega)
      _ < 9 := by decide
  have he : (curve aa bb).IsElliptic :=
    ⟨isUnit_iff_ne_zero.mpr (by norm_num [curve, aa, bb, Δ, b₂, b₄, b₆, b₈])⟩
  have hmany : ∃ S : Finset (ℤ × ℤ), 2^(r+1) < S.card ∧
      ∀ P ∈ S, 0 < P.2 ∧ P.2^2 = P.1^3 + aa*P.1 + bb := by
    refine ⟨pairs.toFinset, ?_, ?_⟩
    · rwa [List.toFinset_card_of_nodup nine_points.2.1, nine_points.1]
    · rintro ⟨x,y⟩ hp
      have hm : (x,y) ∈ pairs := List.mem_toFinset.mp hp
      have hh := List.all_eq_true.mp nine_points.2.2 (x,y) hm
      have hy : 0 < y ∧ y*y = cubic x := of_decide_eq_true hh
      exact ⟨hy.1, by rw [pow_two, hy.2]; unfold cubic; ring⟩
  intro hall
  obtain ⟨basisPoints, hint, hgen⟩ := hall aa bb r he
    (fun p hp ↦ quasi_minimal p hp.two_le)
    ⟨(Module.finBasis ℤ G).equivFun.toAddEquiv⟩ hmany
  apply integralClosure_ne_top
  apply top_unique
  rw [← hgen]
  apply AddSubgroup.closure_mono
  rintro _ ⟨i,rfl⟩
  exact hint i
theorem descent_kernel_card : Nat.card {v : BitVec 17 // inSelmerMatrixKernel v} = 4 := by
  let s : Finset (BitVec 17) := {0, 5, 17408, 17413}
  have hs : {v | inSelmerMatrixKernel v} = (s : Set (BitVec 17)) := by
    ext v
    simp [s, selmerMatrixKernel_eq]
  change Nat.card ({v | inSelmerMatrixKernel v} : Set (BitVec 17)) = 4
  rw [hs, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide
theorem card_doubles_le_four_of_descent (G : Type*) [AddCommGroup G]
    (code : G → BitVec 17)
    (localConditions : ∀ x, inSelmerMatrixKernel (code x))
    (separates : ∀ x y, code x = code y → ∃ z : G, (2 : ℕ) • z = x-y) :
    Nat.card (G ⧸ doubles G) ≤ 4 := by
  let f (q : G ⧸ doubles G) : {v : BitVec 17 // inSelmerMatrixKernel v} :=
    ⟨code q.out, localConditions q.out⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    have hs := separates x.out y.out (congrArg Subtype.val hxy)
    obtain ⟨z,hz⟩ := hs
    have hq := (Submodule.Quotient.eq (doubles G) (x := x.out) (y := y.out)).2
      (show x.out - y.out ∈ doubles G from ⟨z, by simpa using hz⟩)
    simpa using hq
  let : Finite {v : BitVec 17 // inSelmerMatrixKernel v} :=
    Nat.finite_of_card_ne_zero (by rw [descent_kernel_card]; decide)
  rw [← descent_kernel_card]
  exact Nat.card_le_card_of_injective f hinj
open OMA.S_mo_96892
theorem disproof_of_descent_invariant
    (hfg : AddGroup.FG (curve aa bb).Point) (htf : IsAddTorsionFree (curve aa bb).Point)
    (code : (curve aa bb).Point → BitVec 17)
    (localConditions : ∀ x, inSelmerMatrixKernel (code x))
    (separates : ∀ x y, code x = code y → ∃ z : (curve aa bb).Point, (2 : ℕ) • z = x-y) :
    ¬ (type_of% @OMA.S_mo_96892.main) := by
  let : Module.Finite ℤ (curve aa bb).Point := Module.Finite.iff_addGroup_fg.mpr hfg
  let : Module.IsTorsionFree ℤ (curve aa bb).Point :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.mpr htf
  apply disproof_of_doubling_bound
  exact card_doubles_le_four_of_descent _ code localConditions separates
end MO96892
end

-- Module ProjectionKernel
section
namespace MO96892.Projection
def localRows (v : BitVec 17) : Prop :=
  ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor (v.getLsbD 0) (v.getLsbD 2))) (v.getLsbD 4))) (v.getLsbD 5))) (v.getLsbD 6))) (v.getLsbD 7))) (v.getLsbD 10))) (v.getLsbD 14))) = false ∧
  ((Bool.xor (v.getLsbD 3) (v.getLsbD 4))) = false ∧
  ((Bool.xor (v.getLsbD 5) (v.getLsbD 6))) = false ∧
  ((Bool.xor (v.getLsbD 7) (v.getLsbD 8))) = false ∧
  (v.getLsbD 9) = false ∧
  ((Bool.xor (v.getLsbD 11) (v.getLsbD 12))) = false ∧
  (v.getLsbD 13) = false ∧
  ((Bool.xor (v.getLsbD 15) (v.getLsbD 16))) = false ∧
  (v.getLsbD 4) = false ∧
  ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor (v.getLsbD 0) (v.getLsbD 1))) (v.getLsbD 2))) (v.getLsbD 3))) (v.getLsbD 4))) (v.getLsbD 6))) (v.getLsbD 10))) (v.getLsbD 12))) (v.getLsbD 14))) (v.getLsbD 15))) (v.getLsbD 16))) = false ∧
  ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor (v.getLsbD 1) (v.getLsbD 3))) (v.getLsbD 5))) (v.getLsbD 8))) (v.getLsbD 9))) (v.getLsbD 11))) = false ∧
  (v.getLsbD 6) = false ∧
  (v.getLsbD 7) = false ∧
  ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor (v.getLsbD 3) (v.getLsbD 4))) (v.getLsbD 7))) (v.getLsbD 9))) (v.getLsbD 10))) (v.getLsbD 14))) (v.getLsbD 15))) = false ∧
  (v.getLsbD 11) = false ∧
  ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor (v.getLsbD 0) (v.getLsbD 1))) (v.getLsbD 2))) (v.getLsbD 4))) (v.getLsbD 5))) (v.getLsbD 10))) (v.getLsbD 14))) (v.getLsbD 15))) = false
private theorem eq_of_bits (v w : BitVec 17)
    (h0 : v.getLsbD 0 = w.getLsbD 0)
    (h1 : v.getLsbD 1 = w.getLsbD 1)
    (h2 : v.getLsbD 2 = w.getLsbD 2)
    (h3 : v.getLsbD 3 = w.getLsbD 3)
    (h4 : v.getLsbD 4 = w.getLsbD 4)
    (h5 : v.getLsbD 5 = w.getLsbD 5)
    (h6 : v.getLsbD 6 = w.getLsbD 6)
    (h7 : v.getLsbD 7 = w.getLsbD 7)
    (h8 : v.getLsbD 8 = w.getLsbD 8)
    (h9 : v.getLsbD 9 = w.getLsbD 9)
    (h10 : v.getLsbD 10 = w.getLsbD 10)
    (h11 : v.getLsbD 11 = w.getLsbD 11)
    (h12 : v.getLsbD 12 = w.getLsbD 12)
    (h13 : v.getLsbD 13 = w.getLsbD 13)
    (h14 : v.getLsbD 14 = w.getLsbD 14)
    (h15 : v.getLsbD 15 = w.getLsbD 15)
    (h16 : v.getLsbD 16 = w.getLsbD 16)
    : v = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
theorem localRows_iff (v : BitVec 17) :
    localRows v ↔ v = 0 ∨ v = 5 ∨ v = 17408 ∨ v = 17413 := by
  constructor
  · rintro ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩
    cases b9 : v.getLsbD 9 with
    | false =>
      cases b13 : v.getLsbD 13 with
      | false =>
        cases b4 : v.getLsbD 4 with
        | false =>
          cases b3 : v.getLsbD 3 with
          | false =>
            cases b6 : v.getLsbD 6 with
            | false =>
              cases b5 : v.getLsbD 5 with
              | false =>
                cases b7 : v.getLsbD 7 with
                | false =>
                  cases b8 : v.getLsbD 8 with
                  | false =>
                    cases b11 : v.getLsbD 11 with
                    | false =>
                      cases b12 : v.getLsbD 12 with
                      | false =>
                        cases b1 : v.getLsbD 1 with
                        | false =>
                          cases b15 : v.getLsbD 15 with
                          | false =>
                            cases b16 : v.getLsbD 16 with
                            | false =>
                              cases b10 : v.getLsbD 10 with
                              | false =>
                                cases b14 : v.getLsbD 14 with
                                | false =>
                                  cases b0 : v.getLsbD 0 with
                                  | false =>
                                    cases b2 : v.getLsbD 2 with
                                    | false =>
                                      left
                                      apply eq_of_bits <;> assumption
                                    | true =>
                                      rw [b0, b2, b4, b5, b6, b7, b10, b14] at r0
                                      contradiction
                                  | true =>
                                    cases b2 : v.getLsbD 2 with
                                    | false =>
                                      rw [b0, b2, b4, b5, b6, b7, b10, b14] at r0
                                      contradiction
                                    | true =>
                                      right; left
                                      apply eq_of_bits <;> assumption
                                | true =>
                                  rw [b3, b4, b7, b9, b10, b14, b15] at r13
                                  contradiction
                              | true =>
                                cases b14 : v.getLsbD 14 with
                                | false =>
                                  rw [b3, b4, b7, b9, b10, b14, b15] at r13
                                  contradiction
                                | true =>
                                  cases b0 : v.getLsbD 0 with
                                  | false =>
                                    cases b2 : v.getLsbD 2 with
                                    | false =>
                                      right; right; left
                                      apply eq_of_bits <;> assumption
                                    | true =>
                                      rw [b0, b2, b4, b5, b6, b7, b10, b14] at r0
                                      contradiction
                                  | true =>
                                    cases b2 : v.getLsbD 2 with
                                    | false =>
                                      rw [b0, b2, b4, b5, b6, b7, b10, b14] at r0
                                      contradiction
                                    | true =>
                                      right; right; right
                                      apply eq_of_bits <;> assumption
                            | true =>
                              rw [b15, b16] at r7
                              contradiction
                          | true =>
                            cases b16 : v.getLsbD 16 with
                            | false =>
                              rw [b15, b16] at r7
                              contradiction
                            | true =>
                              cases b10 : v.getLsbD 10 with
                              | false =>
                                cases b14 : v.getLsbD 14 with
                                | false =>
                                  rw [b3, b4, b7, b9, b10, b14, b15] at r13
                                  contradiction
                                | true =>
                                  cases b0 : v.getLsbD 0 with
                                  | false =>
                                    cases b2 : v.getLsbD 2 with
                                    | false =>
                                      rw [b0, b2, b4, b5, b6, b7, b10, b14] at r0
                                      contradiction
                                    | true =>
                                      rw [b0, b1, b2, b4, b5, b10, b14, b15] at r15
                                      contradiction
                                  | true =>
                                    cases b2 : v.getLsbD 2 with
                                    | false =>
                                      rw [b0, b1, b2, b4, b5, b10, b14, b15] at r15
                                      contradiction
                                    | true =>
                                      rw [b0, b2, b4, b5, b6, b7, b10, b14] at r0
                                      contradiction
                              | true =>
                                cases b14 : v.getLsbD 14 with
                                | false =>
                                  cases b0 : v.getLsbD 0 with
                                  | false =>
                                    cases b2 : v.getLsbD 2 with
                                    | false =>
                                      rw [b0, b2, b4, b5, b6, b7, b10, b14] at r0
                                      contradiction
                                    | true =>
                                      rw [b0, b1, b2, b4, b5, b10, b14, b15] at r15
                                      contradiction
                                  | true =>
                                    cases b2 : v.getLsbD 2 with
                                    | false =>
                                      rw [b0, b1, b2, b4, b5, b10, b14, b15] at r15
                                      contradiction
                                    | true =>
                                      rw [b0, b2, b4, b5, b6, b7, b10, b14] at r0
                                      contradiction
                                | true =>
                                  rw [b3, b4, b7, b9, b10, b14, b15] at r13
                                  contradiction
                        | true =>
                          rw [b1, b3, b5, b8, b9, b11] at r10
                          contradiction
                      | true =>
                        rw [b11, b12] at r5
                        contradiction
                    | true =>
                      rw [b11] at r14
                      contradiction
                  | true =>
                    rw [b7, b8] at r3
                    contradiction
                | true =>
                  rw [b7] at r12
                  contradiction
              | true =>
                rw [b5, b6] at r2
                contradiction
            | true =>
              rw [b6] at r11
              contradiction
          | true =>
            rw [b3, b4] at r1
            contradiction
        | true =>
          rw [b4] at r8
          contradiction
      | true =>
        rw [b13] at r6
        contradiction
    | true =>
      rw [b9] at r4
      contradiction
  · rintro (rfl|rfl|rfl|rfl) <;> unfold localRows <;> decide
end MO96892.Projection
end

-- Module ProjectionBridge
section
namespace MO96892
open OMA.S_mo_96892
theorem localRows_iff_inSelmerMatrixKernel (v : BitVec 17) :
    Projection.localRows v ↔ inSelmerMatrixKernel v :=
  (Projection.localRows_iff v).trans (selmerMatrixKernel_eq v).symm
theorem disproof_of_projection_invariant
    (hfg : AddGroup.FG (curve aa bb).Point) (htf : IsAddTorsionFree (curve aa bb).Point)
    (code : (curve aa bb).Point → BitVec 17)
    (localConditions : ∀ x, Projection.localRows (code x))
    (separates : ∀ x y, code x = code y → ∃ z : (curve aa bb).Point, (2 : ℕ) • z = x-y) :
    ¬ (type_of% @OMA.S_mo_96892.main) :=
  disproof_of_descent_invariant hfg htf code
    (fun x ↦ (localRows_iff_inSelmerMatrixKernel (code x)).mp (localConditions x)) separates
end MO96892
end

-- Module EncodedKummer
section
namespace MO96892.Descent
open Polynomial WeierstrassCurve.Affine MO96892.DescentNorm
noncomputable def shortCubicEquiv : AdjoinRoot curvePoly ≃ₐ[ℚ] RootAlgebra :=
  (AdjoinRoot.algEquivOfEq ℚ curvePoly original curvePoly_eq).trans cubicEquiv
noncomputable def reducedKummer (P : E.Point) : RootAlgebra :=
  shortCubicEquiv (kummer P)
theorem reducedKummer_some {x y : ℚ} (h : E.Nonsingular x y) :
    reducedKummer (.some x y h) = elt (x+13742691) (-137016) (-12789) := by
  have hr : shortCubicEquiv (AdjoinRoot.root curvePoly) = descentRoot root := by
    exact (congrArg (fun z : AdjoinRoot original => cubicEquiv z)
      (AdjoinRoot.algEquivOfEq_root (R:=ℚ) curvePoly original curvePoly_eq)).trans cubicEquiv_root
  change shortCubicEquiv (AdjoinRoot.mk curvePoly (C x-X)) = _
  rw [map_sub,AdjoinRoot.mk_C,map_sub]
  change shortCubicEquiv (algebraMap ℚ (AdjoinRoot curvePoly) x) -
    shortCubicEquiv (AdjoinRoot.root curvePoly) = _
  rw [shortCubicEquiv.commutes x,hr]
  letI : CharZero RootAlgebra := charZero_of_injective_algebraMap (algebraMap ℚ RootAlgebra).injective
  have scalar (f : ℚ →+* RootAlgebra) (q : ℚ) : f q = (q : RootAlgebra) :=
    eq_ratCast f q
  simp only [elt,descentRoot,scalar]
  simp only [Rat.cast_add,Rat.cast_neg,Rat.cast_ofNat]
  ring
@[simp] theorem reducedKummer_zero : reducedKummer (0 : E.Point)=1 :=
  shortCubicEquiv.map_one
theorem reducedKummer_ne_zero (P : E.Point) : reducedKummer P≠0 := by
  intro h
  exact kummer_ne_zero P (shortCubicEquiv.injective (h.trans shortCubicEquiv.map_zero.symm))
theorem doubles_of_common_reduced_representative {P Q : E.Point} {s u v : RootAlgebra}
    (hp : reducedKummer P=u^2*s) (hq : reducedKummer Q=v^2*s) :
    ∃ R : E.Point, (2 : ℕ) • R=P-Q := by
  apply doubles_of_common_representative (s:=shortCubicEquiv.symm s)
    (u:=shortCubicEquiv.symm u) (v:=shortCubicEquiv.symm v)
  · apply shortCubicEquiv.injective
    simpa only [reducedKummer,map_mul,map_pow,AlgEquiv.apply_symm_apply,mul_comm] using hp
  · apply shortCubicEquiv.injective
    simpa only [reducedKummer,map_mul,map_pow,AlgEquiv.apply_symm_apply,mul_comm] using hq
noncomputable def maskProduct (v : BitVec 17) : RootAlgebra :=
  ∏ i : Fin 17, representative i ^ (v.getLsbD i.val).toNat
private theorem maskProduct_zero : maskProduct 0=1 := by simp [maskProduct]
theorem disproof_of_affine_descent
    (hfg : AddGroup.FG E.Point) (htf : IsAddTorsionFree E.Point)
    (coverage : ∀ x y : ℚ, E.Nonsingular x y → ∃ (v : BitVec 17) (u : RootAlgebra),
      elt (x+13742691) (-137016) (-12789)=u^2*maskProduct v)
    (rows : ∀ x y : ℚ, E.Nonsingular x y → ∀ (v : BitVec 17) (u : RootAlgebra), u≠0 →
      elt (x+13742691) (-137016) (-12789)=u^2*maskProduct v → Projection.localRows v) :
    ¬ (type_of% @OMA.S_mo_96892.main) := by
  classical
  have enc (P : E.Point) : ∃ v : BitVec 17, Projection.localRows v ∧
      ∃ u : RootAlgebra, reducedKummer P=u^2*maskProduct v := by
    cases P with
    | zero =>
      exact ⟨0, (Projection.localRows_iff 0).mpr (Or.inl rfl), 1, by
        change reducedKummer (0:E.Point)=_
        rw [reducedKummer_zero,one_pow,one_mul]
        exact maskProduct_zero.symm⟩
    | some x y h =>
      obtain ⟨v,u,hu⟩ := coverage x y h
      have hn : u≠0 := by
        intro he
        apply reducedKummer_ne_zero (.some x y h)
        rw [reducedKummer_some,hu,he]
        simp
      exact ⟨v,rows x y h v u hn hu,u,(reducedKummer_some h).trans hu⟩
  apply disproof_of_projection_invariant hfg htf (fun P => (enc P).choose)
    (fun P => (enc P).choose_spec.1)
  intro P Q he
  obtain ⟨u,hu⟩ := (enc P).choose_spec.2
  obtain ⟨v,hv⟩ := (enc Q).choose_spec.2
  rw [he] at hu
  exact doubles_of_common_reduced_representative hu hv
end MO96892.Descent
end

-- Module KummerCoverage
section
namespace MO96892.Descent
open MO96892.DescentNorm MO96892.ResidueCharacters WeierstrassCurve.Affine
noncomputable local instance bundleInstKummerCoverage7 : CommGroup Classes := QuotientGroup.Quotient.commGroup squares
noncomputable local instance bundleInstKummerCoverage8 : Group Classes := (inferInstance : CommGroup Classes).toGroup
noncomputable def reducedKummerUnit (P : E.Point) : RootAlgebraˣ :=
  Units.mk0 (reducedKummer P) (reducedKummer_ne_zero P)
noncomputable def maskUnit (v : BitVec 17) : RootAlgebraˣ :=
  ∏ i : Fin 17, generatorUnit i ^ (v.getLsbD i.val).toNat
theorem maskUnit_val (v : BitVec 17) : (maskUnit v : RootAlgebra)=maskProduct v := by
  simp [maskProduct,maskUnit,generatorUnit]
theorem maskUnit_class (v : BitVec 17) : classOf (maskUnit v)=classProduct v := by
  simp only [maskUnit,classProduct,map_prod,map_pow]
  apply Finset.prod_congr rfl
  intro i _
  cases v.getLsbD i.val <;> simp
theorem square_factor_of_classProduct_eq (w : RootAlgebraˣ) (v : BitVec 17)
    (h : classProduct v=classOf w) : ∃ u : RootAlgebra, (w : RootAlgebra)=u^2*maskProduct v := by
  have hg : classOf w=classOf (maskUnit v) := h.symm.trans (maskUnit_class v).symm
  obtain ⟨u,hu⟩ := (QuotientGroup.eq_iff_div_mem (N:=squares) (x:=w) (y:=maskUnit v)).mp hg
  change u^2=w/maskUnit v at hu
  have hw : w=u^2*maskUnit v := by rw [hu,div_mul_cancel]
  refine ⟨(u : RootAlgebra),?_⟩
  simpa only [pow_two,Units.val_mul,maskUnit_val] using
    congrArg (fun z : RootAlgebraˣ => (z : RootAlgebra)) hw
theorem affine_coverage_of_subgroup (H : Subgroup Classes) [Finite H]
    (bound : Nat.card H≤2^17) (gens : ∀ i, classOf (generatorUnit i) ∈ H)
    (points : ∀ (x y : ℚ) (g : RootAlgebraˣ), (g : RootAlgebra)=elt (x+13742691) (-137016) (-12789) →
      y^2=x^3-80140234196187*x+276094164364591510134 → classOf g∈H)
    (x y : ℚ) (h : E.Nonsingular x y) :
    ∃ (v : BitVec 17) (u : RootAlgebra), elt (x+13742691) (-137016) (-12789)=u^2*maskProduct v := by
  have hp : y^2=x^3-80140234196187*x+276094164364591510134 := by
    have he := (E.equation_iff x y).mp h.1
    simpa [E,OMA.S_mo_96892.curve,aa,bb,sub_eq_add_neg] using he
  obtain ⟨v,hv⟩ := spans_of_card_le H gens bound _
    (points x y (reducedKummerUnit (.some x y h)) (reducedKummer_some h) hp)
  obtain ⟨u,hu⟩ := square_factor_of_classProduct_eq _ v hv
  exact ⟨v,u,(reducedKummer_some h).symm.trans hu⟩
theorem disproof_of_squareclass_subgroup
    (hfg : AddGroup.FG E.Point) (htf : IsAddTorsionFree E.Point)
    (H : Subgroup Classes) [Finite H]
    (bound : Nat.card H≤2^17) (gens : ∀ i, classOf (generatorUnit i) ∈ H)
    (points : ∀ (x y : ℚ) (g : RootAlgebraˣ), (g : RootAlgebra)=elt (x+13742691) (-137016) (-12789) →
      y^2=x^3-80140234196187*x+276094164364591510134 → classOf g∈H)
    (rows : ∀ x y : ℚ, E.Nonsingular x y → ∀ (v : BitVec 17) (u : RootAlgebra), u≠0 →
      elt (x+13742691) (-137016) (-12789)=u^2*maskProduct v → Projection.localRows v) :
    ¬ (type_of% @OMA.S_mo_96892.main) :=
  disproof_of_affine_descent hfg htf (affine_coverage_of_subgroup H bound gens points) rows
end MO96892.Descent
end

-- Module DescentIndex
section
namespace MO96892.Descent
open MO96892.DescentNorm
theorem finite_index_doubles [Finite ambient] (bound : Nat.card ambient ≤ 2^17) :
    (nsmulAddMonoidHom (α:=E.Point) 2).range.FiniteIndex := by
  classical
  have cover (P : E.Point) : ∃ v : BitVec 17, ∃ u : RootAlgebra, reducedKummer P=u^2*maskProduct v := by
    cases P with
    | zero =>
      refine ⟨0,1,?_⟩
      change reducedKummer (0:E.Point) = _
      rw [reducedKummer_zero]
      simp [maskProduct]
    | some x y h =>
      obtain ⟨v,u,he⟩ := affine_coverage_of_subgroup ambient bound representative_mem_ambient
        affine_mem_ambient x y h
      exact ⟨v,u,(reducedKummer_some h).trans he⟩
  let H := (nsmulAddMonoidHom (α:=E.Point) 2).range
  let f (q : E.Point ⧸ H) : BitVec 17 := (cover q.out).choose
  have inj : Function.Injective f := by
    intro q₁ q₂ he
    obtain ⟨u,hu⟩ := (cover q₁.out).choose_spec
    obtain ⟨v,hv⟩ := (cover q₂.out).choose_spec
    change (cover q₁.out).choose=(cover q₂.out).choose at he
    rw [he] at hu
    obtain ⟨z,hz⟩ := doubles_of_common_reduced_representative hu hv
    have hm : q₁.out-q₂.out ∈ H := ⟨z,by simpa using hz⟩
    have hh := (QuotientAddGroup.eq_iff_sub_mem (N:=H)).mpr hm
    simpa using hh
  let : Finite (BitVec 17) := Finite.of_injective BitVec.toFin (fun _ _ h => congrArg BitVec.ofFin h)
  let : Finite (E.Point ⧸ H) := Finite.of_injective f inj
  exact AddSubgroup.finiteIndex_of_finite_quotient
end MO96892.Descent
end

-- Module CounterexampleBridge
section
namespace MO96892.Descent
theorem disproof_of_bound_and_point_rows (hfg : AddGroup.FG E.Point)
    (htf : IsAddTorsionFree E.Point) [Finite ambient]
    (bound : Nat.card ambient ≤ 2^17)
    (rows : ∀ (x y : ℚ) (h : E.Nonsingular x y) (v : BitVec 17) (u : DescentNorm.RootAlgebra),
      u ≠ 0 → DescentNorm.elt (x+13742691) (-137016) (-12789) = u^2*maskProduct v →
      Projection.localRows v) : ¬(type_of% @OMA.S_mo_96892.main) :=
  disproof_of_squareclass_subgroup hfg htf ambient bound representative_mem_ambient
    affine_mem_ambient rows
end MO96892.Descent
end

-- Module LocalResidues
section
namespace MO96892.Descent
open MO96892.DescentNorm
def numeratorAt (i : Fin 17) (t : ℤ) : ℤ :=
  let (a,b,c) := coefficients i
  a+t*(b+t*c)
def reducedAt (t : ℤ) : ℤ := t^3-t^2-1606*t+17470
theorem three_residue_tables :
    reducedAt 5 % 9 = 0 ∧ reducedAt 20 % 25 = 0 ∧ reducedAt 2390 % 2809 = 0 ∧
    (∀ i : Fin 17, numeratorAt i 5 % 9 ≠ 0 ∧
      (numeratorAt i 5 % 3 = 0 ↔ i=6)) ∧
    (∀ i : Fin 17, numeratorAt i 20 % 25 ≠ 0 ∧
      (numeratorAt i 20 % 5 = 0 ↔ i=7)) ∧
    (∀ i : Fin 17, numeratorAt i 2390 % 2809 ≠ 0 ∧
      (numeratorAt i 2390 % 53 = 0 ↔ i=11)) := by decide +kernel
end MO96892.Descent
end

-- Module LocalThirteen
section
namespace MO96892.Descent
theorem localThirteen_residue_cover :
    ∀ x z y : ZMod 13, (x ≠ 0 ∨ z ≠ 0) →
      y^2 = x^3 - 80140234196187*x*z^4 + 276094164364591510134*z^6 →
      (∃ v : ZMod 13, v ≠ 0 ∧ v^2 = x-8*z^2) ∨
      (∃ v : ZMod 13, v ≠ 0 ∧ v^2 = cofactor 0 (-80140234196187) 8 x z) := by
  decide +kernel
theorem localThirteen_square {R : Type*} [CommRing R] (red : R →+* ZMod 13)
    (liftSquare : ∀ v : R, (∃ s : ZMod 13, s≠0 ∧ s^2=red v) →
      ∃ w : Rˣ, (w:R)^2=v)
    (r x z y : R) (hr : r^3-80140234196187*r+276094164364591510134=0)
    (hred : red r=8) (hp : red x≠0 ∨ red z≠0)
    (hy : y^2=x^3-80140234196187*x*z^4+276094164364591510134*z^6) :
    IsSquare (x-r*z^2) := by
  have heq : (red y)^2=(red x)^3-80140234196187*(red x)*(red z)^4+276094164364591510134*(red z)^6 := by
    simpa only [map_pow,map_add,map_sub,map_mul,map_ofNat] using congrArg red hy
  rcases localThirteen_residue_cover (red x) (red z) (red y) hp heq with hm | hn
  · obtain ⟨w,hw⟩ := liftSquare (x-r*z^2) (by simpa only [map_sub,map_mul,map_pow,hred] using hm)
    exact ⟨w, by rw [←hw,pow_two]⟩
  · obtain ⟨w,hw⟩ := liftSquare (cofactor 0 (-80140234196187) r x z) (by
      simpa only [cofactor,map_add,map_mul,map_pow,map_ofNat,map_neg,map_zero,hred] using hn)
    have hprod : (x-r*z^2)*(w:R)^2=y^2 := by
      rw [hw]
      unfold cofactor
      linear_combination -z^6*hr - hy
    use y*(↑w⁻¹:R)
    calc
      x-r*z^2 = (x-r*z^2)*(w:R)^2*(↑w⁻¹:R)^2 := by
        rw [mul_assoc, ← mul_pow]; simp
      _ = (y*(↑w⁻¹:R))*(y*(↑w⁻¹:R)) := by rw [hprod]; ring
theorem thirteen_residue_table :
    reducedAt 1363 % (13^3) = 0 ∧
    (12789*(1363:ℤ)^2+137016*1363-13742691) % 13 = 8 ∧
    ∀ i : Fin 17,
      let v := (numeratorAt i 1363 % (13^3)) / 13
      numeratorAt i 1363 % 13 = 0 ∧ v ≠ 0 ∧
      (v % 13 = 0 ↔ i=9) ∧
      (((v / (if i=9 then 13 else 1))^6 % 13 = 12) ↔
        (i=3 ∨ i=4 ∨ i=7 ∨ i=9 ∨ i=10 ∨ i=14 ∨ i=15)) := by
  decide +kernel
end MO96892.Descent
end

-- Module ThirteenPadic
section
namespace MO96892.Descent
open Polynomial
local instance bundleInstThirteenPadic8 : Fact (Nat.Prime 13) := ⟨by decide⟩
private theorem reduction_zero_iff {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.toZMod x=0 ↔ ‖x‖<1 := by
  rw [←RingHom.mem_ker,PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff,PadicInt.not_isUnit_iff]
theorem thirteen_unit_square (v : ℤ_[13])
    (h : ∃ s : ZMod 13, s≠0 ∧ s^2=PadicInt.toZMod v) :
    ∃ w : ℤ_[13]ˣ, (w:ℤ_[13])^2=v := by
  obtain ⟨s, hs, hs'⟩ := h
  let a : ℤ_[13] := s.val
  have ha : PadicInt.toZMod a=s := by simp [a]
  let f : ℤ_[13][X] := X^2 - C v
  have he (x : ℤ_[13]) : f.aeval x=x^2-v := by simp [f]
  have hd (x : ℤ_[13]) : f.derivative.aeval x=2*x := by norm_num [f]
  have hz : ‖f.aeval a‖<1 := by rw [he,←reduction_zero_iff]; simp [ha, hs']
  have hn : ‖f.derivative.aeval a‖=1 := by
    apply le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt ?_)
    rw [hd, ←reduction_zero_iff, map_mul,map_ofNat,ha]
    exact mul_ne_zero (by decide) hs
  obtain ⟨r,hr,_,hdr,_⟩ := hensels_lemma (p:=13) (F:=f) (a:=a)
    (show ‖f.aeval a‖ < ‖f.derivative.aeval a‖^2 by rw [hn,one_pow]; exact hz)
  have hru : IsUnit (2*r) := PadicInt.isUnit_iff.mpr (by rw [←hd,hdr,hn])
  obtain ⟨w,hw⟩ := isUnit_of_mul_isUnit_right hru
  exact ⟨w,hw ▸ sub_eq_zero.mp ((he r).symm.trans hr)⟩
theorem kummer_at_thirteen (r x z y : ℤ_[13])
    (hr : r^3-80140234196187*r+276094164364591510134=0)
    (hred : PadicInt.toZMod r=8) (hp : PadicInt.toZMod x ≠0 ∨ PadicInt.toZMod z ≠0)
    (hy : y^2=x^3-80140234196187*x*z^4+276094164364591510134*z^6) :
    IsSquare (x-r*z^2) :=
  localThirteen_square PadicInt.toZMod thirteen_unit_square r x z y hr hred hp hy
theorem exists_thirteen_branch :
    ∃ r : ℤ_[13], r^3-80140234196187*r+276094164364591510134=0 ∧
      PadicInt.toZMod r=8 ∧
      ∀ x z y : ℤ_[13], (PadicInt.toZMod x ≠0 ∨ PadicInt.toZMod z ≠0) →
      y^2=x^3-80140234196187*x*z^4+276094164364591510134*z^6 → IsSquare (x-r*z^2) := by
  let f : ℤ_[13][X] := X^3-C 80140234196187*X+C 276094164364591510134
  have he (x : ℤ_[13]) : f.aeval x=x^3-80140234196187*x+276094164364591510134 := by simp [f]
  have hd (x : ℤ_[13]) : f.derivative.aeval x=3*x^2-80140234196187 := by norm_num [f]
  have h0 : ‖f.aeval (8 : ℤ_[13])‖ < 1 := by
    rw [he, ←reduction_zero_iff,map_add,map_sub,map_mul,map_pow,map_ofNat,map_ofNat,map_ofNat]
    decide
  have h1 : ‖f.derivative.aeval (8 : ℤ_[13])‖ = 1 := by
    apply le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt ?_)
    rw [hd, ←reduction_zero_iff,map_sub,map_mul,map_pow,map_ofNat,map_ofNat,map_ofNat]
    decide
  obtain ⟨r,hr,hclose,_,_⟩ := hensels_lemma (p:=13) (F:=f) (a:=8)
      (show ‖f.aeval (8 : ℤ_[13])‖ < ‖f.derivative.aeval (8 : ℤ_[13])‖^2 by rw [h1,one_pow]; exact h0)
  have hroot := (he r).symm.trans hr
  have hred : PadicInt.toZMod r=8 := by
    rw [h1, ←reduction_zero_iff, map_sub, map_ofNat, sub_eq_zero] at hclose
    exact hclose
  exact ⟨r,hroot,hred,fun x z y => kummer_at_thirteen r x z y hroot hred⟩
end MO96892.Descent
end

-- Module AllThirteen
section
namespace MO96892.Descent
local instance bundleInstAllThirteen6 : Fact (Nat.Prime 13) := ⟨by decide⟩
theorem thirteen_all_local {t : ℤ_[13]} {x y : ℚ_[13]}
    (hr : t^3-80140234196187*t+276094164364591510134=0)
    (ht : PadicInt.toZMod t=8)
    (hp : y^2=x^3-80140234196187*x+276094164364591510134) :
    IsSquare (x-(t:ℚ_[13])) := by
  by_cases hx : ‖x‖ ≤ 1
  · let X : ℤ_[13] := ⟨x,hx⟩
    have hsum : ‖x^3-80140234196187*x+276094164364591510134‖ ≤ 1 :=
      (X^3-80140234196187*X+276094164364591510134 : ℤ_[13]).prop
    rw [←hp,norm_pow] at hsum
    let Y : ℤ_[13] := ⟨y,by nlinarith [norm_nonneg y]⟩
    have hloc := kummer_at_thirteen t X 1 Y hr ht (Or.inr (by simp))
      (by simpa using (show Y^2=X^3-80140234196187*X+276094164364591510134 from Subtype.ext hp))
    obtain ⟨s,hs⟩ := hloc
    refine ⟨(s:ℚ_[13]),?_⟩
    have hh := congrArg (fun a : ℤ_[13] => (a:ℚ_[13])) hs
    change (X:ℚ_[13])-(t:ℚ_[13]) = (s:ℚ_[13])*(s:ℚ_[13])
    rw [← PadicInt.coe_sub]
    simpa only [one_pow,mul_one,PadicInt.coe_mul] using hh
  · have hlarge : 1 < ‖x‖ := lt_of_not_ge hx
    have hne : x ≠ 0 := fun h => by rw [h,norm_zero] at hlarge; linarith
    have hsmall : ‖x⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hlarge
    let w : ℤ_[13] := ⟨x⁻¹,hsmall.le⟩
    obtain ⟨k,hk⟩ := (PadicInt.norm_lt_one_iff_dvd w).mp hsmall
    change w=(13:ℤ_[13])*k at hk
    let u : ℤ_[13] := 1+t*w+(t^2-80140234196187)*w^2
    have hw : PadicInt.toZMod w=0 := by rw [hk,map_mul,map_ofNat,show (13:ZMod 13)=0 by decide,zero_mul]
    have hu : PadicInt.toZMod u=1 := by simp [u,hw]
    obtain ⟨s,hs⟩ := thirteen_unit_square u ⟨1,one_ne_zero,by simpa using hu.symm⟩
    have hsu : ((s:ℤ_[13]):ℚ_[13]) ≠ 0 := PadicInt.coe_ne_zero.mpr (Units.ne_zero s)
    have htr : (t:ℚ_[13])^3-80140234196187*(t:ℚ_[13])+276094164364591510134=0 :=
      congrArg (fun j:ℤ_[13] => (j:ℚ_[13])) hr
    have hf : y^2=(x-t)*(x^2+(t:ℚ_[13])*x+t^2-80140234196187) := by
      linear_combination hp + htr
    have hq : (y*x⁻¹)^2=(x-t)*((s:ℤ_[13]):ℚ_[13])^2 := by
      rw [←PadicInt.coe_pow,hs]
      change (y*x⁻¹)^2=(x-t)*(1+(t:ℚ_[13])*x⁻¹+((t:ℚ_[13])^2-80140234196187)*(x⁻¹)^2)
      rw [mul_pow,hf]
      field_simp
      ring
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨(y*x⁻¹)/((s:ℤ_[13]):ℚ_[13]), ?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero _ hsu)]
    exact hq.symm
end MO96892.Descent
end

-- Module NormBitThirteen
section
namespace MO96892.LocalThirteen
open MO96892.NormParity
theorem finRange17 : List.finRange 17 =
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] := by decide
theorem norm_thirteen_bit (v : BitVec 17)
    (h : row 4 v (List.finRange 17) = false) : v.getLsbD 9 = false := by
  have coeff (i : Fin 17) :
      indicator (place 4) (norms i) = decide (i = 9) := by
    fin_cases i <;> decide +kernel
  rw [finRange17] at h
  simpa [row,coeff] using h
end MO96892.LocalThirteen
end

-- Module ThirteenColumns
section
namespace MO96892.LocalThirteen
open MO96892.Descent MO96892.DescentNorm
local instance bundleInstThirteenColumns9 : Fact (Nat.Prime 13) := ⟨by decide⟩
def constantCoeff (i : Fin 17) : ℤ := numeratorAt i 11 / 13
private theorem constant_exact (i : Fin 17) : 13*constantCoeff i=numeratorAt i 11 := by
  fin_cases i <;> decide +kernel
private def signIndex (i : Fin 17) : Bool := decide (i=3 ∨ i=4 ∨ i=7 ∨ i=10 ∨ i=14 ∨ i=15)
private def eps (b : Bool) : ZMod 13 := if b then -1 else 1
private theorem char_table (i : Fin 17) (hi : i ≠ 9) :
    ((constantCoeff i : ℤ) : ZMod 13)^6 = eps (signIndex i) := by
  revert hi
  fin_cases i <;> decide +kernel
noncomputable def localColumn (w : ℤ_[13]) (i : Fin 17) : ℤ_[13] :=
  (constantCoeff i:ℤ_[13])+13*w*((coefficients i).2.1+22*((coefficients i).2.2:ℤ_[13]))+
  2197*((coefficients i).2.2:ℤ_[13])*w^2
theorem column_eq (w : ℤ_[13]) (i : Fin 17) :
    13*localColumn w i =
    let t := 11+13^2*w
    ((coefficients i).1:ℤ_[13])+((coefficients i).2.1:ℤ_[13])*t+((coefficients i).2.2:ℤ_[13])*t^2 := by
  have h := congrArg (Int.castRingHom ℤ_[13]) (constant_exact i)
  simp only [Int.coe_castRingHom, Int.cast_mul,Int.cast_add,Int.cast_ofNat,numeratorAt] at h
  dsimp [localColumn]
  linear_combination h
private theorem reduc (w : ℤ_[13]) (i : Fin 17) :
    PadicInt.toZMod (localColumn w i) = (constantCoeff i:ZMod 13) := by
  simp only [localColumn,map_add,map_mul,map_intCast,map_ofNat,map_pow]
  rw [show (13:ZMod 13)=0 by decide,show (2197:ZMod 13)=0 by decide]
  ring
private theorem eps_xor (a b : Bool) : eps a*eps b=eps (a^^b) := by
  cases a <;> cases b <;> decide
private def pmask (v : BitVec 17) (l : List (Fin 17)) :=
  l.foldr (fun i r => (v.getLsbD i.val && signIndex i) ^^ r) false
private theorem product_char (w : ℤ_[13]) (v : BitVec 17) (h9 : v.getLsbD 9=false)
    (l : List (Fin 17)) :
    ((l.map (fun i => if v.getLsbD i.val then PadicInt.toZMod (localColumn w i) else 1)).prod)^6 =
      eps (pmask v l) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,mul_pow,ih,pmask,List.foldr_cons]
    by_cases hi : i=9
    · subst i
      have h9' : v.getLsbD ((9:Fin 17).val) = false := h9
      rw [h9']
      simp
    · cases he : v.getLsbD i.val
      · simp [eps]
      · simp only [if_true,Bool.true_and,reduc,char_table i hi,eps_xor]
theorem character_row (w : ℤ_[13]) (v : BitVec 17) (h9 : v.getLsbD 9=false)
    (h : IsSquare (algebraMap ℤ_[13] ℚ_[13] (∏ i : Fin 17, if v.getLsbD i.val then localColumn w i else 1))) :
    (v.getLsbD 3 ^^ v.getLsbD 4 ^^ v.getLsbD 7 ^^ v.getLsbD 9 ^^ v.getLsbD 10 ^^ v.getLsbD 14 ^^ v.getLsbD 15) = false := by
  obtain ⟨s,hs⟩ := MO96892.ResidueCharacters.reduction_square h
  have hns : ∀ j : ZMod 13, (j*j)^6 ≠ (-1:ZMod 13) := by decide +kernel
  have ht := product_char w v h9 (List.finRange 17)
  rw [Fin.prod_univ_def] at hs
  simp only [map_list_prod, List.map_map] at hs
  have hcon : ((List.finRange 17).map (fun i => if v.getLsbD i.val then PadicInt.toZMod (localColumn w i) else 1)).prod = s*s := by
    simpa [Function.comp_def,apply_ite] using hs
  have hz : pmask v (List.finRange 17)=false := by
    cases he : pmask v (List.finRange 17)
    · rfl
    · rw [he,hcon] at ht
      exact (hns s ht).elim
  have hm : pmask v (List.finRange 17) =
      (v.getLsbD 3 ^^ (v.getLsbD 4 ^^ (v.getLsbD 7 ^^ (v.getLsbD 10 ^^
        (v.getLsbD 14 ^^ v.getLsbD 15))))) := by
    rw [finRange17]
    simp [pmask,signIndex]
  rw [hm] at hz
  rw [h9]
  simpa only [Bool.xor_false,Bool.false_xor,Bool.xor_assoc] using hz
end MO96892.LocalThirteen
end

-- Module OddReducedRoots
section
namespace MO96892.LocalOdd
open Polynomial MO96892.Descent
theorem root_in_disk {p : ℕ} [Fact p.Prime] (s h c k : ℤ)
    (hdisk : h = s+(p:ℤ)^2*k)
    (hval : h^3-h^2-1606*h+17470 = (p:ℤ)^2*c) (hc : (p:ℤ) ∣ c)
    (hd : ¬ (p:ℤ) ∣ 3*h^2-2*h-1606) :
    ∃ t w : ℤ_[p], t^3-t^2-1606*t+17470=0 ∧ t=(s:ℤ_[p])+(p:ℤ_[p])^2*w := by
  let F : ℤ[X] := C ((p:ℤ)^4)*X^3 + C ((3*h-1)*(p:ℤ)^2)*X^2 + C (3*h^2-2*h-1606)*X + C c
  have h1 : F.aeval (0:ℤ_[p]) = c := by simp [F]
  have h2 : F.derivative.aeval (0:ℤ_[p]) = ((3*h^2-2*h-1606:ℤ):ℤ_[p]) := by simp [F,derivative_pow,map_ofNat]
  have H : ‖((3*h^2-2*h-1606:ℤ):ℤ_[p])‖ = 1 := by
    apply le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt ?_)
    exact fun H => hd ((PadicInt.norm_int_lt_one_iff_dvd _).mp H)
  have err : ‖F.aeval (0:ℤ_[p])‖ < ‖F.derivative.aeval (0:ℤ_[p])‖^2 := by
    rw [h1,h2,H,one_pow]
    exact (PadicInt.norm_int_lt_one_iff_dvd _).mpr hc
  obtain ⟨z,hz,_⟩ := hensels_lemma err
  have hf : (p:ℤ_[p])^4*z^3 + (3*(h:ℤ_[p])-1)*(p:ℤ_[p])^2*z^2 +
      (3*(h:ℤ_[p])^2-2*(h:ℤ_[p])-1606)*z+(c:ℤ_[p])=0 := by simpa [F,map_ofNat] using hz
  have hc' := congrArg (fun m:ℤ => (m:ℤ_[p])) hval
  have hk' := congrArg (fun m:ℤ => (m:ℤ_[p])) hdisk
  push_cast at hc' hk'
  refine ⟨(h:ℤ_[p])+(p:ℤ_[p])^2*z,(k:ℤ_[p])+z,?_,?_⟩
  · linear_combination hc'+(p:ℤ_[p])^2*hf
  · linear_combination hk'
local instance bundleInstOddReducedRoots34 : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance bundleInstOddReducedRoots35 : Fact (Nat.Prime 53) := ⟨by decide⟩
theorem odd_reduced_roots :
    (∃ t w : ℤ_[3], t^3-t^2-1606*t+17470=0 ∧ t=5+3^2*w) ∧
    (∃ t w : ℤ_[5], t^3-t^2-1606*t+17470=0 ∧ t=20+5^2*w) ∧
    (∃ t w : ℤ_[53], t^3-t^2-1606*t+17470=0 ∧ t=2390+53^2*w) := by
  exact ⟨root_in_disk (p:=3) 5 23 (-870) 2 (by decide) (by decide) (by decide) (by decide),
    root_in_disk (p:=5) 20 95 28530 3 (by decide) (by decide) (by decide) (by decide),
    root_in_disk (p:=53) 2390 50143 44881799730 17 (by decide) (by decide) (by decide) (by decide)⟩
end MO96892.LocalOdd
end

-- Module LocalSimplePlaces
section
namespace MO96892.Descent
open Polynomial
local instance bundleInstLocalSimplePlaces8 : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance bundleInstLocalSimplePlaces9 : Fact (Nat.Prime 53) := ⟨by decide⟩
private theorem lift_cubic {p : ℕ} [Fact p.Prime] (a b c u : ℤ)
    (hu : (p : ℤ) ∣ u^3+a*u^2+b*u+c)
    (hd : ¬ (p : ℤ) ∣ 3*u^2+2*a*u+b) :
    ∃ r : ℤ_[p], r^3+(a : ℤ_[p])*r^2+(b : ℤ_[p])*r+(c : ℤ_[p])=0 ∧
      IsUnit (3*r^2+2*(a : ℤ_[p])*r+(b : ℤ_[p])) := by
  let f : ℤ[X] := X^3+C a*X^2+C b*X+C c
  have he (v : ℤ_[p]) : f.aeval v=v^3+(a : ℤ_[p])*v^2+(b : ℤ_[p])*v+(c : ℤ_[p]) := by
    simp [f]
  have he' (v : ℤ_[p]) : f.derivative.aeval v=3*v^2+2*(a : ℤ_[p])*v+(b : ℤ_[p]) := by
    have h3 : aeval v (3 : ℤ[X]) = 3 := map_ofNat _ _
    have h2 : aeval v (2 : ℤ[X]) = 2 := map_ofNat _ _
    simp [f, h3, h2]
    ring
  have h1 : ‖f.aeval (u : ℤ_[p])‖ < 1 := by
    rw [he]
    exact_mod_cast (PadicInt.norm_int_lt_one_iff_dvd (p := p) _).mpr hu
  have h2 : ‖f.derivative.aeval (u : ℤ_[p])‖=1 := by
    apply le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt ?_)
    rw [he']
    intro h
    apply hd
    apply (PadicInt.norm_int_lt_one_iff_dvd (p := p) _).mp
    push_cast
    exact h
  obtain ⟨r,hr,_,hdr,_⟩ := hensels_lemma (p := p) (F := f) (a := (u : ℤ_[p]))
    (show ‖f.aeval (u : ℤ_[p])‖ < ‖f.derivative.aeval (u : ℤ_[p])‖^2 from by rw [h2,one_pow]; exact h1)
  refine ⟨r, (he r).symm.trans hr, PadicInt.isUnit_iff.mpr ?_⟩
  rw [← he', hdr, h2]
theorem three_simple_places :
    (∃ r : ℤ_[3], r^3+r^2-989385607360*r+378729662474470400=0 ∧
      IsUnit (3*r^2+2*r-989385607360)) ∧
    (∃ r : ℤ_[5], r^3-80140234196187*r+276094164364591510134=0 ∧
      IsUnit (3*r^2-80140234196187)) ∧
    (∃ r : ℤ_[53], r^3-80140234196187*r+276094164364591510134=0 ∧
      IsUnit (3*r^2-80140234196187)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [sub_eq_add_neg] using lift_cubic (p:=3) 1 (-989385607360) 378729662474470400 1 (by decide) (by decide)
  · simpa [sub_eq_add_neg] using lift_cubic (p:=5) 0 (-80140234196187) 276094164364591510134 4 (by decide) (by decide)
  · simpa [sub_eq_add_neg] using lift_cubic (p:=53) 0 (-80140234196187) 276094164364591510134 28 (by decide) (by decide)
end MO96892.Descent
end

-- Module SimplePadicValuations
section
namespace MO96892.Descent
theorem simple_padic_valuation_even {p : ℕ} [Fact p.Prime] (a b c r : ℤ_[p])
    (x y : ℚ_[p]) (hr : r^3+a*r^2+b*r+c=0) (hd : IsUnit (3*r^2+2*a*r+b))
    (hy : y^2=x^3+(a:ℚ_[p])*x^2+(b:ℚ_[p])*x+(c:ℚ_[p])) :
    Even (x-(r:ℚ_[p])).valuation := by
  let ι := algebraMap ℤ_[p] ℚ_[p]
  have hchart : (∃ s : ℤ_[p], ι s=x) ∨ (∃ s : ℤ_[p], ι s=x⁻¹ ∧ ¬IsUnit s ∧ x≠0) := by
    by_cases hx : ‖x‖≤1
    · exact Or.inl ⟨⟨x,hx⟩,rfl⟩
    · have hi : ‖x⁻¹‖<1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (lt_of_not_ge hx)
      have hn : x ≠ 0 := by rintro rfl; simp at hx
      exact Or.inr ⟨⟨x⁻¹,hi.le⟩,rfl,PadicInt.not_isUnit_iff.mpr hi,hn⟩
  obtain ⟨u, s, hs⟩ := simpleRoot_squareclass_of_field_point ι a b c r x y hr hd hchart hy
  by_cases hz : x-ι r=0
  · change Even (x-ι r).valuation
    rw [hz]; simp
  have hu : ι (↑u : ℤ_[p]) ≠ 0 := (u.isUnit.map ι).ne_zero
  have hval : (ι (↑u : ℤ_[p])).valuation = 0 := by
    change (u.val : ℚ_[p]).valuation = 0
    rw [PadicInt.valuation_coe]
    have hv := PadicInt.valuation_mul u.ne_zero u⁻¹.ne_zero
    simp only [Units.mul_inv, PadicInt.valuation_one] at hv
    omega
  have hs' : (x-ι r)*ι (↑u:ℤ_[p])=s^2 := hs.trans (pow_two s).symm
  have he := congrArg Padic.valuation hs'
  rw [Padic.valuation_mul hz hu,hval,add_zero,Padic.valuation_pow] at he
  exact ⟨s.valuation, by change (x-ι r).valuation = _; omega⟩
end MO96892.Descent
end

-- Module OddLocalGlue
section
namespace MO96892.Descent
local instance bundleInstOddLocalGlue5 : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance bundleInstOddLocalGlue6 : Fact (Nat.Prime 53) := ⟨by decide⟩
def evenAtOriginalRoot (p : ℕ) [Fact p.Prime] (r : ℤ_[p]) : Prop :=
  ∀ x y : ℚ_[p], y^2=x^3-80140234196187*x+276094164364591510134 →
    Even (x-(r:ℚ_[p])).valuation
theorem short_simple_at {p : ℕ} [Fact p.Prime] (r : ℤ_[p])
    (hr : r^3-80140234196187*r+276094164364591510134=0)
    (hd : IsUnit (3*r^2-80140234196187)) : evenAtOriginalRoot p r := by
  intro x y hy
  apply simple_padic_valuation_even 0 (-80140234196187) 276094164364591510134 r x y
  · simpa [sub_eq_add_neg] using hr
  · simpa [sub_eq_add_neg] using hd
  · have ha : ((80140234196187 : ℤ_[p]):ℚ_[p])=80140234196187 := rfl
    have hb : ((276094164364591510134 : ℤ_[p]):ℚ_[p])=276094164364591510134 := rfl
    simpa [sub_eq_add_neg,ha,hb] using hy
theorem normalized_at_three (r : ℤ_[3])
    (hr : r^3+r^2-989385607360*r+378729662474470400=0)
    (hd : IsUnit (3*r^2+2*r-989385607360)) : evenAtOriginalRoot 3 (9*r+3) := by
  intro x y hy
  let u := (x-3)/9
  let v := y/27
  have h' : v^2=u^3+u^2-989385607360*u+378729662474470400 := by
    dsimp [v,u]
    field_simp
    linear_combination 729*hy
  have even : Even (u-(r:ℚ_[3])).valuation := by
    apply simple_padic_valuation_even 1 (-989385607360) 378729662474470400 r u v
    · simpa [sub_eq_add_neg] using hr
    · simpa [sub_eq_add_neg] using hd
    · have ha : ((989385607360 : ℤ_[3]):ℚ_[3])=989385607360 := rfl
      have hb : ((378729662474470400 : ℤ_[3]):ℚ_[3])=378729662474470400 := rfl
      simpa [sub_eq_add_neg,ha,hb] using h'
  have hx : x-(↑(9*r+3) : ℚ_[3]) = 9*(u-(r:ℚ_[3])) := by
    push_cast
    rw [show ((9:ℤ_[3]):ℚ_[3])=9 from rfl,show ((3:ℤ_[3]):ℚ_[3])=3 from rfl]
    dsimp [u]
    ring
  rw [hx]
  by_cases h0 : u-(r:ℚ_[3])=0
  · simp [h0]
  · rw [Padic.valuation_mul (by norm_num) h0]
    have hn : (9:ℚ_[3]).valuation=2 := by
      rw [show (9 : ℚ_[3])=3^2 by norm_num,Padic.valuation_pow]
      change (2:ℤ)*((3:ℕ):ℚ_[3]).valuation=2
      rw [Padic.valuation_p]; decide
    rw [hn]
    obtain ⟨k,hk⟩ := even
    exact ⟨k+1,by omega⟩
theorem original_odd_local_parities :
    (∃ r : ℤ_[3], r^3-80140234196187*r+276094164364591510134=0 ∧ evenAtOriginalRoot 3 r) ∧
    (∃ r : ℤ_[5], r^3-80140234196187*r+276094164364591510134=0 ∧ evenAtOriginalRoot 5 r) ∧
    (∃ r : ℤ_[53], r^3-80140234196187*r+276094164364591510134=0 ∧ evenAtOriginalRoot 53 r) := by
  obtain ⟨⟨r3,h3,d3⟩, ⟨r5,h5,d5⟩, ⟨r53,h53,d53⟩⟩ := three_simple_places
  exact ⟨⟨9*r3+3,by rw [model_at_three,h3,mul_zero],normalized_at_three r3 h3 d3⟩,
    ⟨r5,h5,short_simple_at r5 h5 d5⟩,⟨r53,h53,short_simple_at r53 h53 d53⟩⟩
end MO96892.Descent
end

-- Module OddPointValues
section
namespace MO96892.LocalOdd
open MO96892.Descent
local instance bundleInstOddPointValues7 : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance bundleInstOddPointValues8 : Fact (Nat.Prime 53) := ⟨by decide⟩
private theorem unit_of_residue {p : ℕ} [Fact p.Prime] {z : ℤ_[p]} (h : PadicInt.toZMod z ≠ 0) : IsUnit z := by
  by_contra hn
  obtain ⟨w,hw⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hn)
  exact h (by rw [hw,map_mul,map_natCast,ZMod.natCast_self,zero_mul])
private theorem image_three {t w : ℤ_[3]} (he : t^3-t^2-1606*t+17470=0) (hw : t=5+3^2*w) :
    evenAtOriginalRoot 3 (descentRoot t) := by
  let r := 1421*t^2+15224*t-1526966
  have h : descentRoot t=9*r+3 := by unfold descentRoot r; ring
  rw [h]
  apply normalized_at_three
  · have hr := descentRoot_cubic t he
    rw [h,model_at_three] at hr
    exact (mul_eq_zero.mp hr).resolve_left (by norm_num)
  · apply unit_of_residue
    have ht : PadicInt.toZMod t = 2 := by
      rw [hw,map_add,map_mul,map_pow,map_ofNat,map_ofNat]
      exact (show ∀ z : ZMod 3, 5+3^2*z=2 by decide +kernel) _
    simp only [r,map_sub,map_add,map_mul,map_pow,map_ofNat,ht]
    decide +kernel
private theorem image_five {t w : ℤ_[5]} (he : t^3-t^2-1606*t+17470=0) (hw : t=20+5^2*w) :
    evenAtOriginalRoot 5 (descentRoot t) := by
  apply short_simple_at _ (descentRoot_cubic t he)
  apply unit_of_residue
  have ht : PadicInt.toZMod t = 0 := by
    rw [hw,map_add,map_mul,map_pow,map_ofNat,map_ofNat]
    exact (show ∀ z : ZMod 5, 20+5^2*z=0 by decide +kernel) _
  simp only [descentRoot,map_sub,map_add,map_mul,map_pow,map_ofNat,ht]
  decide +kernel
private theorem image_fifty_three {t w : ℤ_[53]} (he : t^3-t^2-1606*t+17470=0) (hw : t=2390+53^2*w) :
    evenAtOriginalRoot 53 (descentRoot t) := by
  apply short_simple_at _ (descentRoot_cubic t he)
  apply unit_of_residue
  have ht : PadicInt.toZMod t = 5 := by
    rw [hw,map_add,map_mul,map_pow,map_ofNat,map_ofNat]
    exact (show ∀ z : ZMod 53, 2390+53^2*z=5 by decide +kernel) _
  simp only [descentRoot,map_sub,map_add,map_mul,map_pow,map_ofNat,ht]
  decide +kernel
def Branch (p : ℕ) [Fact p.Prime] (s : ℤ) : Prop :=
  ∃ t w : ℤ_[p], t^3-t^2-1606*t+17470=0 ∧ t=(s:ℤ_[p])+(p:ℤ_[p])^2*w ∧ evenAtOriginalRoot p (descentRoot t)
theorem odd_branches : Branch 3 5 ∧ Branch 5 20 ∧ Branch 53 2390 := by
  obtain ⟨⟨t3,w3,h3,f3⟩,⟨t5,w5,h5,f5⟩,⟨t53,w53,h53,f53⟩⟩ := odd_reduced_roots
  exact ⟨⟨t3,w3,h3,f3,image_three h3 f3⟩,⟨t5,w5,h5,f5,image_five h5 f5⟩,
    ⟨t53,w53,h53,f53,image_fifty_three h53 f53⟩⟩
end MO96892.LocalOdd
end

-- Module OddColumnValues
section
namespace MO96892.LocalOdd
open MO96892.Descent MO96892.DescentNorm
def numerator {R : Type*} [CommRing R] (t : R) (i : Fin 17) : R :=
  let (a,b,c) := coefficients i
  (a:R) + t*((b:R)+t*(c:R))
theorem residue_in_disk {p : ℕ} [Fact p.Prime] (s : ℤ) (w : ℤ_[p])
    (n : ℕ) (hn : n ≤ 2) (i : Fin 17) :
    PadicInt.toZModPow n (numerator ((s:ℤ_[p])+(p:ℤ_[p])^2*w) i) =
    ((numeratorAt i s:ℤ):ZMod (p^n)) := by
  have hzero : (p:ZMod (p^n))^2=0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow p hn
  unfold numerator numeratorAt
  obtain ⟨a,b,c⟩ := coefficients i
  simp [hzero]
private theorem residue_zero_iff {p : ℕ} [Fact p.Prime] (z : ℤ_[p]) (hz : z ≠ 0) (n : ℕ) :
    PadicInt.toZModPow n z = 0 ↔ n ≤ z.valuation := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,PadicInt.mem_span_pow_iff_le_valuation z hz]
theorem column_values {p : ℕ} [Fact p.Prime] (s : ℤ) (j : Fin 17) (w : ℤ_[p])
    (hd : (13:ℚ_[p]).valuation=0)
    (hc : ∀ i, numeratorAt i s % ((p:ℤ)^2) ≠ 0 ∧ (numeratorAt i s % p=0 ↔ i=j))
    (i : Fin 17) :
    let n := numerator ((s:ℤ_[p])+(p:ℤ_[p])^2*w) i
    ((n:ℚ_[p])/13) ≠ 0 ∧ ((n:ℚ_[p])/13).valuation = if i=j then 1 else 0 := by
  let n := numerator ((s:ℤ_[p])+(p:ℤ_[p])^2*w) i
  change ((n:ℚ_[p])/13) ≠ 0 ∧ ((n:ℚ_[p])/13).valuation = _
  have h2 : PadicInt.toZModPow 2 n ≠ 0 := by
    rw [show PadicInt.toZModPow 2 n = _ from residue_in_disk s w 2 (by decide) i]
    rw [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.dvd_iff_emod_eq_zero]
    simpa using (hc i).1
  have hn : n ≠ 0 := by intro hz; exact h2 (by rw [hz,map_zero])
  have h1 : PadicInt.toZModPow 1 n = 0 ↔ i=j := by
    rw [show PadicInt.toZModPow 1 n = _ from residue_in_disk s w 1 (by decide) i]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Int.dvd_iff_emod_eq_zero]
    simpa using (hc i).2
  have ht : n.valuation < 2 := Nat.lt_of_not_ge fun h => h2 ((residue_zero_iff n hn 2).mpr h)
  have ho := (residue_zero_iff n hn 1).symm.trans h1
  have hn' : (n:ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hn
  have h13 : (13:ℚ_[p]) ≠ 0 := by norm_num
  refine ⟨div_ne_zero hn' h13,?_⟩
  rw [div_eq_mul_inv,Padic.valuation_mul hn' (inv_ne_zero h13),Padic.valuation_inv,hd,
    neg_zero,add_zero,PadicInt.valuation_coe]
  split <;> omega
end MO96892.LocalOdd
end

-- Module EncodedOdd
section
namespace MO96892.LocalOdd
open MO96892.Descent MO96892.DescentNorm Polynomial
local instance bundleInstEncodedOdd7 : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance bundleInstEncodedOdd8 : Fact (Nat.Prime 53) := ⟨by decide⟩
private theorem eval_reduced {p : ℕ} [Fact p.Prime] (t : ℤ_[p]) (ht : t^3-t^2-1606*t+17470=0) :
    reducedCubic.toPoly.eval₂ (algebraMap ℚ ℚ_[p]) (t:ℚ_[p]) = 0 := by
  have h : (t:ℚ_[p])^3-(t:ℚ_[p])^2-1606*(t:ℚ_[p])+17470=0 := congrArg (fun z:ℤ_[p] => (z:ℚ_[p])) ht
  simpa [reducedCubic,Cubic.toPoly,sub_eq_add_neg] using h
noncomputable def place {p : ℕ} [Fact p.Prime] {t : ℤ_[p]} (ht : t^3-t^2-1606*t+17470=0) :
    RootAlgebra →ₐ[ℚ] ℚ_[p] :=
  AdjoinRoot.liftAlgHom reducedCubic.toPoly (Algebra.ofId ℚ ℚ_[p]) t (eval_reduced t ht)
theorem eval_elt {p : ℕ} [Fact p.Prime] {t : ℤ_[p]} (ht : t^3-t^2-1606*t+17470=0) (a b c : ℚ) :
    place ht (elt a b c) = (a:ℚ_[p])+(b:ℚ_[p])*(t:ℚ_[p])+(c:ℚ_[p])*(t:ℚ_[p])^2 := by
  have hroot : place ht root = t := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hc (d : ℚ) : place ht (algebraMap ℚ RootAlgebra d) = (d:ℚ_[p]) := (place ht).commutes d
  simp only [elt,map_add,map_mul,map_pow,hroot]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (hc a) (congrArg (· * (t:ℚ_[p])) (hc b)))
    (congrArg (· * (t:ℚ_[p])^2) (hc c))
theorem eval_rep {p : ℕ} [Fact p.Prime] {t : ℤ_[p]} (ht : t^3-t^2-1606*t+17470=0) (i : Fin 17) :
    place ht (representative i) = ((numerator t i:ℤ_[p]):ℚ_[p])/13 := by
  unfold representative numerator
  obtain ⟨a,b,c⟩ := coefficients i
  rw [eval_elt]
  push_cast
  ring
private theorem val_prod {p : ℕ} [Fact p.Prime] (s : Finset (Fin 17)) (c : Fin 17 → ℚ_[p])
    (hc : ∀ i, c i ≠ 0) : (∏ i ∈ s, c i).valuation = ∑ i ∈ s, (c i).valuation := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Padic.valuation_mul (hc i)
      (Finset.prod_ne_zero_iff.mpr fun k _ => hc k),ih]
private theorem one_row {p : ℕ} [Fact p.Prime] [Fact (Irreducible reducedCubic.toPoly)]
    (s : ℤ) (j : Fin 17) (hb : Branch p s) (hd : (13:ℚ_[p]).valuation=0)
    (hc : ∀ i, numeratorAt i s % ((p:ℤ)^2) ≠ 0 ∧ (numeratorAt i s % p=0 ↔ i=j))
    (x y : ℚ) (u : RootAlgebra) (hu : u ≠ 0) (v : BitVec 17)
    (hp : y^2=x^3-80140234196187*x+276094164364591510134)
    (encoded : elt (x+13742691) (-137016) (-12789) = u^2*∏ i, representative i^(v.getLsbD i.val).toNat) :
    v.getLsbD j.val = false := by
  obtain ⟨t,w,ht,hw,he⟩ := hb
  have hloc := he (x:ℚ_[p]) (y:ℚ_[p]) (by exact_mod_cast hp)
  let c (i : Fin 17) : ℚ_[p] := ((numerator t i:ℤ_[p]):ℚ_[p])/13
  have hv (i : Fin 17) : c i ≠ 0 ∧ (c i).valuation = if i=j then 1 else 0 := by
    dsimp [c]
    rw [hw]
    exact column_values s j w hd hc i
  let f (i : Fin 17) := c i ^ (v.getLsbD i.val).toNat
  have hn (i : Fin 17) : f i ≠ 0 := pow_ne_zero _ (hv i).1
  have hprod : (∏ i, f i).valuation = (v.getLsbD j.val).toNat := by
    rw [val_prod _ _ hn]
    simp only [f,Padic.valuation_pow,fun i => (hv i).2,mul_ite,mul_one,mul_zero]
    simp
  have h := congrArg (place ht) encoded
  simp only [map_mul,map_pow,map_prod,eval_rep,eval_elt] at h
  push_cast at h
  have hx : (x:ℚ_[p])-((descentRoot t:ℤ_[p]):ℚ_[p]) = (place ht u)^2 * ∏ i, f i := by
    change (x:ℚ_[p])-(12789*(t:ℚ_[p])^2+137016*(t:ℚ_[p])-13742691) =
      (place ht u)^2 * ∏ i, (((numerator t i:ℤ_[p]):ℚ_[p])/13)^(v.getLsbD i.val).toNat
    linear_combination h
  have hn' : place ht u ≠ 0 := by
    intro hz
    exact hu ((place ht).injective (by simpa using hz))
  rw [hx,Padic.valuation_mul (pow_ne_zero _ hn') (Finset.prod_ne_zero_iff.mpr fun i _ => hn i),
      Padic.valuation_pow,hprod] at hloc
  obtain ⟨k,hk⟩ := hloc
  have heven : 2*(place ht u).valuation + ((v.getLsbD j.val).toNat:ℤ) = k+k := hk
  have hbound : (v.getLsbD j.val).toNat ≤ 1 := (show ∀ b : Bool, b.toNat ≤ 1 by decide) _
  have hz : (v.getLsbD j.val).toNat = 0 := by omega
  exact (show ∀ b : Bool, b.toNat=0 → b=false by decide) _ hz
theorem encoded_odd_valuations [Fact (Irreducible reducedCubic.toPoly)]
    (x y : ℚ) (u : RootAlgebra) (hu : u≠0) (v : BitVec 17)
    (hp : y^2=x^3-80140234196187*x+276094164364591510134)
    (encoded : elt (x+13742691) (-137016) (-12789) = u^2 * ∏ i, representative i^(v.getLsbD i.val).toNat) :
    v.getLsbD 6 = false ∧ v.getLsbD 7 = false ∧ v.getLsbD 11 = false := by
  obtain ⟨b3,b5,b53⟩ := odd_branches
  obtain ⟨_,_,_,h3,h5,h53⟩ := three_residue_tables
  exact ⟨one_row (p:=3) 5 6 b3 (by rw [Padic.valuation_ofNat 13]; decide +kernel) h3 x y u hu v hp encoded,
    one_row (p:=5) 20 7 b5 (by rw [Padic.valuation_ofNat 13]; decide +kernel) h5 x y u hu v hp encoded,
    one_row (p:=53) 2390 11 b53 (by rw [Padic.valuation_ofNat 13]; decide +kernel) h53 x y u hu v hp encoded⟩
end MO96892.LocalOdd
end

-- Module EncodedThirteen
section
namespace MO96892.LocalThirteen
open MO96892.Descent MO96892.DescentNorm
local instance bundleInstEncodedThirteen7 : Fact (Nat.Prime 13) := ⟨by decide⟩
private theorem eval_column {t : ℤ_[13]} (w : ℤ_[13])
    (ht : t^3-t^2-1606*t+17470=0) (hw : t = 11+13^2*w) (i : Fin 17) :
    LocalOdd.place ht (representative i) = (localColumn w i : ℚ_[13]) := by
  rw [LocalOdd.eval_rep]
  have hc : 13*localColumn w i = LocalOdd.numerator t i := by
    rw [hw]
    calc
      13*localColumn w i = _ := column_eq w i
      _ = LocalOdd.numerator (11+13^2*w) i := by
        unfold LocalOdd.numerator
        obtain ⟨a,b,c⟩ := coefficients i
        dsimp
        ring
  rw [← hc]
  push_cast
  field_simp
  exact mul_comm 13 _
private theorem cast_selection (w : ℤ_[13]) (v : BitVec 17) :
    algebraMap ℤ_[13] ℚ_[13] (∏ i : Fin 17, if v.getLsbD i.val then localColumn w i else 1) =
      ∏ i : Fin 17, (localColumn w i : ℚ_[13])^(v.getLsbD i.val).toNat := by
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases h : v.getLsbD i.val <;> simp
theorem encoded_thirteen_row [Fact (Irreducible reducedCubic.toPoly)]
    (x y : ℚ) (u : RootAlgebra) (hu : u ≠ 0) (v : BitVec 17)
    (hp : y^2=x^3-80140234196187*x+276094164364591510134)
    (encoded : elt (x+13742691) (-137016) (-12789) =
      u^2*∏ i : Fin 17, representative i^(v.getLsbD i.val).toNat) :
    (v.getLsbD 3 ^^ v.getLsbD 4 ^^ v.getLsbD 7 ^^ v.getLsbD 9 ^^ v.getLsbD 10 ^^
      v.getLsbD 14 ^^ v.getLsbD 15) = false := by
  obtain ⟨t,w,ht,hw⟩ := LocalOdd.root_in_disk (p:=13) 11 1363 14959230 8
    (by decide) (by decide) (by decide) (by decide)
  have hw' : t = 11+13^2*w := by simpa using hw
  have hr : PadicInt.toZMod t = 11 := by
    rw [hw']
    simp [map_ofNat,show (13:ZMod 13)=0 by decide]
  have hθ : PadicInt.toZMod (descentRoot t) = 8 := by
    simp only [descentRoot,map_add,map_sub,map_mul,map_pow,map_ofNat,hr]
    decide
  have hc : (descentRoot t)^3-80140234196187*(descentRoot t)+276094164364591510134 = 0 :=
    descentRoot_cubic t ht
  obtain ⟨s,hs⟩ := thirteen_all_local (x := (x:ℚ_[13])) (y := (y:ℚ_[13])) hc hθ
    (by exact_mod_cast hp)
  have hn : LocalOdd.place ht u ≠ 0 := by
    intro hz
    exact hu ((LocalOdd.place ht).injective (by simpa using hz))
  have h := congrArg (LocalOdd.place ht) encoded
  simp only [map_mul,map_pow,map_prod,eval_column w ht hw',LocalOdd.eval_elt] at h
  push_cast at h
  have hx : (x:ℚ_[13])-((descentRoot t:ℤ_[13]):ℚ_[13]) = (LocalOdd.place ht u)^2 *
      ∏ i : Fin 17, (localColumn w i : ℚ_[13])^(v.getLsbD i.val).toNat := by
    change (x:ℚ_[13])-(12789*(t:ℚ_[13])^2+137016*(t:ℚ_[13])-13742691) = _
    linear_combination h
  rw [hx] at hs
  apply character_row w v (norm_thirteen_bit v (encoded_norm_rows x y u hu v hp encoded 4))
  rw [cast_selection]
  refine ⟨s/LocalOdd.place ht u,?_⟩
  rw [div_mul_div_comm,eq_div_iff (mul_ne_zero hn hn)]
  linear_combination hs
end MO96892.LocalThirteen
end

-- Module LocalTwo
section
namespace MO96892.LocalTwo
def mod8 : ZMod 128 →+* ZMod 8 := ZMod.castHom (by decide : 8 ∣ 128) _
private theorem numerator_check :
    ∀ x y : ZMod 128, y*y = (x*x+37)*x+118 →
      mod8 x = 3 ∨ (mod8 x)^2 + 2*mod8 x + 4 + 5 = 1 := by decide +kernel
theorem integral_alternative (x y : ZMod 128) (theta : ZMod 8)
    (h : y^2 = x^3 + (aa : ZMod 128)*x + (bb : ZMod 128)) (ht : theta = 2) :
    mod8 x - theta = 1 ∨ (mod8 x)^2 + theta*mod8 x + theta^2 + (aa:ZMod 8) = 1 := by
  have ha : (aa:ZMod 128) = 37 := by decide +kernel
  have hb : (bb:ZMod 128) = 118 := by decide +kernel
  have ha8 : (aa:ZMod 8) = 5 := by decide +kernel
  rw [ha,hb] at h
  have h' : y*y=(x*x+37)*x+118 := by rw [←pow_two,h]; ring
  rcases numerator_check x y h' with hl | hr
  · left
    rw [hl,ht]
    decide
  · right
    simpa [ht,ha8,show (2:ZMod 8)^2 = 4 by decide] using hr
private theorem denominator_check :
    ∀ a b d : ZMod 8, a^4 = 1 → d^3 = 0 →
      b^2 = a^3 + 5*a*d^4 + 6*d^6 → a - 2*d^2 = 1 := by decide +kernel
theorem even_denominator (a b d theta : ZMod 8) (ha : a^4=1) (hd : d^3=0)
    (h : b^2=a^3 + (aa:ZMod 8)*a*d^4 + (bb:ZMod 8)*d^6) (ht : theta=2) :
    a - theta*d^2 = 1 := by
  have hac : (aa:ZMod 8) = 5 := by decide +kernel
  have hbc : (bb:ZMod 8) = 6 := by decide +kernel
  rw [ht]
  exact denominator_check a b d ha hd (by simpa [hac,hbc] using h)
theorem even_root (t : ZMod 128) (ht : (mod8 t)^3 = 0)
    (h : t^3 + (aa:ZMod 128)*t + (bb:ZMod 128) = 0) : mod8 t = 2 := by
  have hall : ∀ z : ZMod 128, (mod8 z)^3 = 0 → z^3+37*z+118=0 → z=58 := by decide +kernel
  have ha : (aa:ZMod 128) = 37 := by decide +kernel
  have hb : (bb:ZMod 128) = 118 := by decide +kernel
  rw [hall t ht (by simpa [ha,hb] using h)]
  decide +kernel
end MO96892.LocalTwo
end

-- Module PadicSquare
section
namespace MO96892.LocalTwo
open Polynomial
noncomputable abbrev r8 : ℤ_[2] →+* ZMod 8 := PadicInt.toZModPow 3
noncomputable abbrev r128 : ℤ_[2] →+* ZMod 128 := PadicInt.toZModPow 7
private theorem reduce_reduce (x : ℤ_[2]) : mod8 (r128 x) = r8 x :=
  PadicInt.cast_toZModPow 3 7 (by decide) x
theorem square_of_one_mod_eight {z : ℤ_[2]} (h : r8 z = 1) : IsSquare z := by
  have hker : (1-z : ℤ_[2]) ∈ RingHom.ker (PadicInt.toZModPow 3) := by
    rw [RingHom.mem_ker,map_sub,map_one]
    exact sub_eq_zero.mpr h.symm
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
  obtain ⟨k,hk⟩ := hker
  change 1-z = (2:ℤ_[2])^3*k at hk
  have h2 : ‖(2:ℤ_[2])‖ = (1/2:ℝ) := by simpa using (PadicInt.norm_p (p:=2))
  have hsmall : ‖(1-z:ℤ_[2])‖ < ‖(2:ℤ_[2])‖^2 := by
    rw [hk,norm_mul,norm_pow,h2]
    linarith [PadicInt.norm_le_one k]
  let F : Polynomial ℤ_[2] := X^2-C z
  have deriv : F.derivative.aeval (1:ℤ_[2]) = 2 := by simp [F,derivative_pow]
  have val : F.aeval (1:ℤ_[2]) = 1-z := by simp [F]
  have hn : ‖F.aeval (1:ℤ_[2])‖ < ‖F.derivative.aeval (1:ℤ_[2])‖^2 := by rwa [val,deriv]
  obtain ⟨t,ht,_⟩ := hensels_lemma hn
  apply (isSquare_iff_exists_sq _).mpr
  exact ⟨t, (sub_eq_zero.mp (by simpa [F] using ht : t^2-z=0)).symm⟩
theorem integral_square {x y t : ℤ_[2]}
    (hx : y^2=x^3+(aa:ℤ_[2])*x+bb)
    (ht : t^3+(aa:ℤ_[2])*t+bb=0) (ht8 : r8 t=2) :
    IsSquare ((x:ℚ_[2])-(t:ℚ_[2])) := by
  have hmod : (r128 y)^2=(r128 x)^3+(aa:ZMod 128)*r128 x+bb := by
    simpa using congrArg r128 hx
  rcases integral_alternative _ _ (r8 t) hmod ht8 with h1|h2
  · rw [reduce_reduce] at h1
    obtain ⟨s,hs⟩ := square_of_one_mod_eight (show r8 (x-t)=1 by rwa [map_sub])
    exact ⟨s, congrArg (fun j : ℤ_[2] => (j:ℚ_[2])) hs⟩
  · rw [reduce_reduce] at h2
    let u := x^2+t*x+t^2+(aa:ℤ_[2])
    have hu : r8 u=1 := by simpa [u] using h2
    obtain ⟨s,hs⟩ := square_of_one_mod_eight hu
    have su : s ≠ 0 := by
      intro he
      rw [hs,he,zero_mul,map_zero] at hu
      exact (by decide : (0:ZMod 8) ≠ 1) hu
    have hf : y^2=(x-t)*u := by
      dsimp [u]
      linear_combination hx + ht
    have hq : (y:ℚ_[2])^2=((x:ℚ_[2])-(t:ℚ_[2]))*((s:ℚ_[2])*(s:ℚ_[2])) := by
      rw [hs] at hf
      exact congrArg (fun j : ℤ_[2] => (j:ℚ_[2])) hf
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨(y:ℚ_[2])/(s:ℚ_[2]), ?_⟩
    have hsq : (s:ℚ_[2]) ≠ 0 := PadicInt.coe_ne_zero.mpr su
    field_simp
    linear_combination -hq
theorem cleared_square {a b d t : ℤ_[2]} (ha : (r8 a)^4=1) (hd : (r8 d)^3=0)
    (hc : b^2=a^3 + (aa:ℤ_[2])*a*d^4 + (bb:ℤ_[2])*d^6) (ht : r8 t=2) :
    IsSquare (a-t*d^2) := by
  apply square_of_one_mod_eight
  simp only [map_sub,map_mul,map_pow]
  apply even_denominator (r8 a) (r8 b) (r8 d) (r8 t) ha hd _ ht
  simpa using congrArg r8 hc
theorem all_local_square {x y : ℚ_[2]} {t : ℤ_[2]}
    (hpoint : y^2=x^3+(aa:ℚ_[2])*x+bb)
    (ht : t^3+(aa:ℤ_[2])*t+bb=0) (ht8 : r8 t = 2) :
    IsSquare (x - (t:ℚ_[2])) := by
  by_cases hx : ‖x‖ ≤ 1
  · let X : ℤ_[2] := ⟨x,hx⟩
    have hsum : ‖x^3+(aa:ℚ_[2])*x+bb‖ ≤ 1 :=
      (X^3+(aa:ℤ_[2])*X+bb : ℤ_[2]).prop
    rw [← hpoint, norm_pow] at hsum
    let Y : ℤ_[2] := ⟨y, by nlinarith [norm_nonneg y]⟩
    apply integral_square (x := X) (y := Y) _ ht ht8
    exact Subtype.ext hpoint
  · have hlarge : 1 < ‖x‖ := lt_of_not_ge hx
    have hx0 : x ≠ 0 := by intro hz; rw [hz,norm_zero] at hlarge; linarith
    have hsmall : ‖x⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hlarge
    let w : ℤ_[2] := ⟨x⁻¹,le_of_lt hsmall⟩
    obtain ⟨k,hk⟩ := (PadicInt.norm_lt_one_iff_dvd w).mp hsmall
    change w = (2:ℤ_[2])*k at hk
    let u : ℤ_[2] := 1+t*w+(t^2+aa)*w^2
    have hu : r8 u = 1 := by
      have hco : (aa:ZMod 8)=5 := by decide +kernel
      have hfin : ∀ j : ZMod 8, 1+2*(2*j)+(2^2+5)*(2*j)^2=1 := by decide +kernel
      simpa [u,hk,ht8,hco,show r8 2 = 2 by exact map_ofNat r8 2] using hfin (r8 k)
    obtain ⟨s,hs⟩ := square_of_one_mod_eight hu
    have su : s ≠ 0 := by
      intro he
      rw [hs,he,zero_mul,map_zero] at hu
      exact (by decide : (0:ZMod 8) ≠ 1) hu
    have hsq : (s:ℚ_[2]) ≠ 0 := PadicInt.coe_ne_zero.mpr su
    have htr : (t:ℚ_[2])^3+(aa:ℚ_[2])*t+bb=0 :=
      congrArg (fun j : ℤ_[2] => (j:ℚ_[2])) ht
    have hf : y^2=(x-t)*(x^2+(t:ℚ_[2])*x+(t:ℚ_[2])^2+aa) := by
      linear_combination hpoint + htr
    have hq : (y*x⁻¹)^2 = (x-(t:ℚ_[2]))*((s:ℚ_[2])*(s:ℚ_[2])) := by
      rw [← PadicInt.coe_mul, ← hs]
      change (y*x⁻¹)^2 = (x-(t:ℚ_[2]))*(1+(t:ℚ_[2])*x⁻¹+((t:ℚ_[2])^2+aa)*(x⁻¹)^2)
      rw [mul_pow,hf]
      field_simp
      ring
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨(y*x⁻¹)/(s:ℚ_[2]), ?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero _ hsq)]
    simpa [pow_two] using hq.symm
end MO96892.LocalTwo
end

-- Module SimpleRootTwo
section
namespace MO96892.LocalTwo
open Polynomial
theorem exists_simple_root_square_condition :
    ∃ t : ℤ_[2], t^3+(aa:ℤ_[2])*t+bb=0 ∧ r8 t=2 ∧
      ∀ x y : ℚ_[2], y^2=x^3+(aa:ℚ_[2])*x+bb → IsSquare (x-(t:ℚ_[2])) := by
  let F : ℤ_[2][X] := X^3 + C (aa:ℤ_[2])*X + C (bb:ℤ_[2])
  have hA : ‖(aa:ℤ_[2])‖=1 := by
    apply le_antisymm (PadicInt.norm_le_one _)
    by_contra! h
    obtain ⟨s,hs⟩ := (PadicInt.norm_lt_one_iff_dvd (aa:ℤ_[2])).mp h
    change (aa:ℤ_[2])=2*s at hs
    have h8 : (5:ZMod 8) = 2*r8 s := by
      simpa [map_ofNat, show (aa:ZMod 8)=5 by decide +kernel] using congrArg r8 hs
    have hbad : ∀ j : ZMod 8, (5:ZMod 8)≠2*j := by decide +kernel
    exact hbad _ h8
  have hB : ‖(bb:ℤ_[2])‖ < 1 := by
    apply (PadicInt.norm_lt_one_iff_dvd _).mpr
    refine ⟨((bb/2:ℤ):ℤ_[2]), ?_⟩
    exact_mod_cast (show bb=2*(bb/2) by decide)
  have val : F.aeval (0:ℤ_[2]) = bb := by simp [F]
  have deriv : F.derivative.aeval (0:ℤ_[2]) = aa := by simp [F,derivative_pow]
  have herr : ‖F.aeval (0:ℤ_[2])‖ < ‖F.derivative.aeval (0:ℤ_[2])‖^2 := by
    rw [val,deriv,hA,one_pow]; exact hB
  obtain ⟨t,ht,hclose,_⟩ := hensels_lemma herr
  have he : t^3+(aa:ℤ_[2])*t+bb=0 := by simpa [F] using ht
  have hmod : (r128 t)^3+(aa:ZMod 128)*r128 t+bb=0 := by simpa using congrArg r128 he
  have hsmall : ‖t‖ < 1 := by simpa [deriv,hA] using hclose
  obtain ⟨j,hj⟩ := (PadicInt.norm_lt_one_iff_dvd t).mp hsmall
  change t = 2*j at hj
  have hred : mod8 (r128 t)=r8 t := PadicInt.cast_toZModPow 3 7 (by decide) t
  have hc : (mod8 (r128 t))^3=0 := by
    have hall : ∀ z : ZMod 8, (2*z)^3=0 := by decide +kernel
    rw [hred,hj,map_mul,map_ofNat]
    exact hall _
  have ht8 : r8 t=2 := hred ▸ even_root (r128 t) hc hmod
  exact ⟨t,he,ht8,fun _ _ hxy => all_local_square hxy he ht8⟩
end MO96892.LocalTwo
end

-- Module TwoColumns
section
namespace MO96892.LocalTwo
open MO96892.Descent MO96892.DescentNorm Polynomial
def cleared {R : Type*} [CommRing R] (t : R) (i : Fin 17) : R :=
  let (a,b,c) := coefficients i
  13*((a:R)+t*((b:R)+t*(c:R)))
private theorem reduce_cleared (t : ℤ_[2]) (i : Fin 17) :
    r8 (cleared t i) = cleared (r8 t) i := by
  unfold cleared
  obtain ⟨a,b,c⟩ := coefficients i
  simp [map_ofNat]
private def columnTable : Fin 17 → ZMod 8 := ![7,3,7,3,6,5,7,1,5,5,7,5,7,1,7,7,7]
theorem columns_mod_eight (t : ℤ_[2]) (ht : r8 t=1) (i : Fin 17) :
    r8 (cleared t i) = columnTable i := by
  rw [reduce_cleared,ht]
  exact (show ∀ j : Fin 17, cleared (1:ZMod 8) j = columnTable j by decide +kernel) i
private def encode (even minus five : Bool) : ZMod 8 :=
  (if even then 2 else 1)*(if minus then 7 else 1)*(if five then 5 else 1)
private theorem step1 : ∀ b e m f : Bool, (if b then (1:ZMod 8) else 1)*encode e m f = encode e m f := by decide +kernel
private theorem step3 : ∀ b e m f : Bool, (if b then (3:ZMod 8) else 1)*encode e m f = encode e ((Bool.xor (b) (m))) ((Bool.xor (b) (f))) := by decide +kernel
private theorem step5 : ∀ b e m f : Bool, (if b then (5:ZMod 8) else 1)*encode e m f = encode e m ((Bool.xor (b) (f))) := by decide +kernel
private theorem step6 : ∀ b m f : Bool, (if b then (6:ZMod 8) else 1)*encode false m f = encode b ((Bool.xor (b) (m))) f := by decide +kernel
private theorem step7 : ∀ b e m f : Bool, (if b then (7:ZMod 8) else 1)*encode e m f = encode e ((Bool.xor (b) (m))) f := by decide +kernel
def selected {R : Type*} [CommMonoid R] (c : Fin 17 → R) (v : BitVec 17) : R :=
  (if v.getLsbD 0 then c 0 else 1) * ((if v.getLsbD 1 then c 1 else 1) * ((if v.getLsbD 2 then c 2 else 1) * ((if v.getLsbD 3 then c 3 else 1) * ((if v.getLsbD 4 then c 4 else 1) * ((if v.getLsbD 5 then c 5 else 1) * ((if v.getLsbD 6 then c 6 else 1) * ((if v.getLsbD 7 then c 7 else 1) * ((if v.getLsbD 8 then c 8 else 1) * ((if v.getLsbD 9 then c 9 else 1) * ((if v.getLsbD 10 then c 10 else 1) * ((if v.getLsbD 11 then c 11 else 1) * ((if v.getLsbD 12 then c 12 else 1) * ((if v.getLsbD 13 then c 13 else 1) * ((if v.getLsbD 14 then c 14 else 1) * ((if v.getLsbD 15 then c 15 else 1) * ((if v.getLsbD 16 then c 16 else 1) * (1)))))))))))))))))
private theorem reduce_selected (t : ℤ_[2]) (ht : r8 t=1) (v : BitVec 17) :
    r8 (selected (cleared t) v) = selected columnTable v := by
  simp only [selected,map_mul,apply_ite,map_one,columns_mod_eight t ht]
private theorem even_unit_test :
    ∀ (e m f : Bool) (w : ZMod 8), encode e m f = w*w → e=false ∧ m=false ∧ f=false := by
  decide +kernel
theorem two_rows_of_square (t : ℤ_[2]) (ht : r8 t=1) (v : BitVec 17)
    (hs : IsSquare ((selected (cleared t) v : ℤ_[2]):ℚ_[2])) :
    v.getLsbD 4 = false ∧ ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor (v.getLsbD 0) (v.getLsbD 1))) (v.getLsbD 2))) (v.getLsbD 3))) (v.getLsbD 4))) (v.getLsbD 6))) (v.getLsbD 10))) (v.getLsbD 12))) (v.getLsbD 14))) (v.getLsbD 15))) (v.getLsbD 16)))=false ∧
      ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor (v.getLsbD 1) (v.getLsbD 3))) (v.getLsbD 5))) (v.getLsbD 8))) (v.getLsbD 9))) (v.getLsbD 11)))=false := by
  obtain ⟨w,hw⟩ := hs
  have hnorm : ‖w‖*‖w‖ ≤ 1 := by
    rw [←norm_mul,←hw]
    exact (selected (cleared t) v).prop
  let W : ℤ_[2] := ⟨w,by nlinarith [norm_nonneg w]⟩
  have h : selected (cleared t) v = W*W := Subtype.ext hw
  have hres := congrArg r8 h
  rw [reduce_selected t ht,map_mul] at hres
  unfold selected at hres
  change ((if v.getLsbD 0 then (7:ZMod 8) else 1) * ((if v.getLsbD 1 then (3:ZMod 8) else 1) * ((if v.getLsbD 2 then (7:ZMod 8) else 1) * ((if v.getLsbD 3 then (3:ZMod 8) else 1) * ((if v.getLsbD 4 then (6:ZMod 8) else 1) * ((if v.getLsbD 5 then (5:ZMod 8) else 1) * ((if v.getLsbD 6 then (7:ZMod 8) else 1) * ((if v.getLsbD 7 then (1:ZMod 8) else 1) * ((if v.getLsbD 8 then (5:ZMod 8) else 1) * ((if v.getLsbD 9 then (5:ZMod 8) else 1) * ((if v.getLsbD 10 then (7:ZMod 8) else 1) * ((if v.getLsbD 11 then (5:ZMod 8) else 1) * ((if v.getLsbD 12 then (7:ZMod 8) else 1) * ((if v.getLsbD 13 then (1:ZMod 8) else 1) * ((if v.getLsbD 14 then (7:ZMod 8) else 1) * ((if v.getLsbD 15 then (7:ZMod 8) else 1) * ((if v.getLsbD 16 then (7:ZMod 8) else 1) * (1)))))))))))))))))) = r8 W*r8 W at hres
  conv at hres =>
    lhs
    rhs
    rhs
    rhs
    rhs
    rhs
    rhs
    rhs
    rhs
    rhs
    rhs
    rhs
    rhs
    rhs
    rhs
    rhs
    rhs
    rhs
    change encode false false false
  rw [step7] at hres
  rw [step7] at hres
  rw [step7] at hres
  rw [step1] at hres
  rw [step7] at hres
  rw [step5] at hres
  rw [step7] at hres
  rw [step5] at hres
  rw [step5] at hres
  rw [step1] at hres
  rw [step7] at hres
  rw [step5] at hres
  rw [step6] at hres
  rw [step3] at hres
  rw [step7] at hres
  rw [step3] at hres
  rw [step7] at hres
  have hv := even_unit_test _ _ _ _ hres
  simpa only [Bool.xor_false, Bool.xor_assoc] using hv
end MO96892.LocalTwo
end

-- Module TwoRows
section
namespace MO96892.LocalTwo
open MO96892.Descent MO96892.DescentNorm Polynomial
theorem exists_reduced_root_two :
    ∃ t : ℤ_[2], t^3-t^2-1606*t+17470=0 ∧ r8 t=1 ∧ r8 (descentRoot t)=2 := by
  let F : ℤ_[2][X] := X^3-X^2-C 1606*X+C 17470
  have hval : F.aeval (1:ℤ_[2]) = 15864 := by norm_num [F]
  have hder : F.derivative.aeval (1:ℤ_[2]) = -1605 := by norm_num [F,derivative_pow]
  have hd : ‖(-1605:ℤ_[2])‖=1 := by
    apply le_antisymm (PadicInt.norm_le_one _)
    by_contra! h
    have hl : (2:ℤ) ∣ (-1605) :=
      (PadicInt.norm_int_lt_one_iff_dvd (p:=2) (-1605)).mp (by simpa using h)
    norm_num at hl
  have hv : ‖(15864:ℤ_[2])‖<1 := by
    simpa using (PadicInt.norm_int_lt_one_iff_dvd (p:=2) 15864).mpr (by decide)
  have herr : ‖F.aeval (1:ℤ_[2])‖ < ‖F.derivative.aeval (1:ℤ_[2])‖^2 := by
    rwa [hval,hder,hd,one_pow]
  obtain ⟨t,ht,hclose,_⟩ := hensels_lemma herr
  have he : t^3-t^2-1606*t+17470=0 := by simpa [F] using ht
  have hsmall : ‖t-1‖ < 1 := by simpa [hder,hd] using hclose
  obtain ⟨j,hj⟩ := (PadicInt.norm_lt_one_iff_dvd (t-1)).mp hsmall
  change t-1 = 2*j at hj
  have hmod : (r8 t)^3-(r8 t)^2-1606*r8 t+17470=0 := by
    simpa only [map_pow,map_sub,map_add,map_mul,map_ofNat,map_zero] using congrArg r8 he
  have hpar : r8 t-1=2*r8 j := by
    simpa only [map_sub,map_one,map_mul,map_ofNat] using congrArg r8 hj
  have check : ∀ a b : ZMod 8, a-1=2*b → a^3-a^2-1606*a+17470=0 → a=1 := by decide +kernel
  have ht8 := check _ _ hpar hmod
  refine ⟨t, he, ht8, ?_⟩
  simp only [descentRoot,map_sub,map_add,map_mul,map_pow,map_ofNat,ht8]
  decide +kernel
noncomputable def original (t : ℤ_[2]) (i : Fin 17) : ℚ_[2] :=
  let (a,b,c) := coefficients i
  ((a:ℚ_[2])+(t:ℚ_[2])*((b:ℚ_[2])+(t:ℚ_[2])*(c:ℚ_[2])))/13
private theorem cleared_cast (t : ℤ_[2]) (i : Fin 17) :
    ((cleared t i:ℤ_[2]):ℚ_[2]) = original t i * 13^2 := by
  unfold cleared original
  obtain ⟨a,b,c⟩ := coefficients i
  change 13*((a:ℚ_[2])+(t:ℚ_[2])*((b:ℚ_[2])+(t:ℚ_[2])*(c:ℚ_[2]))) = _/13*13^2
  ring
private theorem selected_map {R S : Type*} [CommMonoid R] [CommMonoid S] (f : R →* S)
    (c : Fin 17 → R) (v : BitVec 17) : f (selected c v) = selected (fun i => f (c i)) v := by
  simp only [selected,map_mul,apply_ite,map_one]
private theorem selected_mul {R : Type*} [CommMonoid R] (c d : Fin 17 → R) (v : BitVec 17) :
    selected (fun i => c i*d i) v = selected c v * selected d v := by
  have aux (b : Bool) (x y : R) : (if b then x*y else 1)=(if b then x else 1)*(if b then y else 1) := by
    cases b <;> simp
  simp only [selected,aux]
  ac_rfl
private theorem cleared_selected (t : ℤ_[2]) (v : BitVec 17) :
    ((selected (cleared t) v:ℤ_[2]):ℚ_[2]) =
      selected (original t) v * (selected (fun _ => (13:ℚ_[2])) v)^2 := by
  let f := (PadicInt.Coe.ringHom (p:=2)).toMonoidHom
  change f (selected (cleared t) v) = _
  rw [selected_map]
  change selected (fun i => ((cleared t i:ℤ_[2]):ℚ_[2])) v = _
  simp only [cleared_cast]
  rw [selected_mul]
  congr 1
  simpa only [pow_two] using selected_mul (fun _ => (13:ℚ_[2])) (fun _ => 13) v
theorem exists_two_rows :
    ∃ t : ℤ_[2], t^3-t^2-1606*t+17470=0 ∧ r8 t=1 ∧
      ∀ (x y : ℚ_[2]) (v : BitVec 17) (z : ℚ_[2]),
        y^2 = x^3 + (aa:ℚ_[2])*x+bb →
        selected (original t) v = (x - (descentRoot t:ℤ_[2])) * z^2 →
        v.getLsbD 4 = false ∧
        ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor (v.getLsbD 0) (v.getLsbD 1))) (v.getLsbD 2))) (v.getLsbD 3))) (v.getLsbD 4))) (v.getLsbD 6))) (v.getLsbD 10))) (v.getLsbD 12))) (v.getLsbD 14))) (v.getLsbD 15))) (v.getLsbD 16)))=false ∧
        ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor (v.getLsbD 1) (v.getLsbD 3))) (v.getLsbD 5))) (v.getLsbD 8))) (v.getLsbD 9))) (v.getLsbD 11)))=false := by
  obtain ⟨t, he, ht8, hθ⟩ := exists_reduced_root_two
  have hf : (descentRoot t)^3+(aa:ℤ_[2])*(descentRoot t)+bb=0 := by
    simpa [aa,bb,sub_eq_add_neg] using descentRoot_cubic t he
  refine ⟨t,he,ht8,?_⟩
  intro x y v z hpoint hclass
  obtain ⟨w,hw⟩ := all_local_square hpoint hf hθ
  apply two_rows_of_square t ht8 v
  rw [cleared_selected,hclass,hw]
  refine ⟨w*z*(selected (fun _ => (13:ℚ_[2])) v),?_⟩
  ring
end MO96892.LocalTwo
end

-- Module EncodedTwo
section
namespace MO96892.LocalTwo
open MO96892.Descent MO96892.DescentNorm Polynomial
private theorem eval_reduced (t : ℤ_[2]) (ht : t^3-t^2-1606*t+17470=0) :
    reducedCubic.toPoly.eval₂ (algebraMap ℚ ℚ_[2]) (t:ℚ_[2]) = 0 := by
  have h : (t:ℚ_[2])^3-(t:ℚ_[2])^2-1606*(t:ℚ_[2])+17470=0 := congrArg (fun j:ℤ_[2] => (j:ℚ_[2])) ht
  simpa [reducedCubic,Cubic.toPoly,sub_eq_add_neg] using h
private noncomputable def twoMap {t : ℤ_[2]} (ht : t^3-t^2-1606*t+17470=0) : RootAlgebra →ₐ[ℚ] ℚ_[2] :=
  AdjoinRoot.liftAlgHom reducedCubic.toPoly (Algebra.ofId ℚ ℚ_[2]) t (eval_reduced t ht)
private theorem on_element {t : ℤ_[2]} (ht : t^3-t^2-1606*t+17470=0) (a b c : ℚ) :
    twoMap ht (elt a b c) = (a:ℚ_[2])+(b:ℚ_[2])*(t:ℚ_[2])+(c:ℚ_[2])*(t:ℚ_[2])^2 := by
  have hroot : twoMap ht root = t := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hc (d : ℚ) : twoMap ht (algebraMap ℚ RootAlgebra d) = (d:ℚ_[2]) := (twoMap ht).commutes d
  simp only [elt,map_add,map_mul,map_pow,hroot]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (hc a) (congrArg (· * (t:ℚ_[2])) (hc b)))
    (congrArg (· * (t:ℚ_[2])^2) (hc c))
private theorem on_representative {t : ℤ_[2]} (ht : t^3-t^2-1606*t+17470=0) (i : Fin 17) :
    twoMap ht (representative i) = original t i := by
  unfold representative original
  obtain ⟨a,b,c⟩ := coefficients i
  rw [on_element]
  push_cast
  ring
private theorem selected_eq {R : Type*} [CommMonoid R] (v : BitVec 17) (c : Fin 17 → R) :
    (∏ i : Fin 17, c i ^ (v.getLsbD i.val).toNat) = selected c v := by
  have hb (b : Bool) (a : R) : a^b.toNat = (if b then a else 1) := by cases b <;> simp
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,hb]
  rfl
theorem encoded_two_rows [Fact (Irreducible reducedCubic.toPoly)]
    (x y : ℚ) (u : RootAlgebra) (hu : u≠0) (v : BitVec 17)
    (hp : y^2=x^3-80140234196187*x+276094164364591510134)
    (encoded : elt (x+13742691) (-137016) (-12789) =
      u^2 * ∏ i, representative i^(v.getLsbD i.val).toNat) :
    v.getLsbD 4 = false ∧
    ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor (v.getLsbD 0) (v.getLsbD 1))) (v.getLsbD 2))) (v.getLsbD 3))) (v.getLsbD 4))) (v.getLsbD 6))) (v.getLsbD 10))) (v.getLsbD 12))) (v.getLsbD 14))) (v.getLsbD 15))) (v.getLsbD 16)))=false ∧
    ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor (v.getLsbD 1) (v.getLsbD 3))) (v.getLsbD 5))) (v.getLsbD 8))) (v.getLsbD 9))) (v.getLsbD 11)))=false := by
  obtain ⟨t,ht,_,rows⟩ := exists_two_rows
  apply rows (x:ℚ_[2]) (y:ℚ_[2]) v ((twoMap ht u)⁻¹)
  · have hh : (y:ℚ_[2])^2=(x:ℚ_[2])^3-80140234196187*(x:ℚ_[2])+276094164364591510134 := by exact_mod_cast hp
    simpa [aa,bb,sub_eq_add_neg] using hh
  · have hn : twoMap ht u ≠ 0 := by
      intro hz
      exact hu ((twoMap ht).injective (by simpa using hz))
    have h := congrArg (twoMap ht) encoded
    simp only [map_mul,map_pow,map_prod,on_representative,on_element] at h
    rw [selected_eq] at h
    push_cast at h
    have hx : (x:ℚ_[2]) - ((descentRoot t : ℤ_[2]):ℚ_[2]) = twoMap ht u^2 * selected (original t) v := by
      change (x:ℚ_[2]) - (12789*(t:ℚ_[2])^2+137016*(t:ℚ_[2])-13742691) = _
      linear_combination h
    rw [hx]
    field_simp
end MO96892.LocalTwo
end

-- Module ArchRowData
section
namespace MO96892.Archimedean
def denominator : ℤ := 10^1000
def lower : ℤ := 118189824093607682099413547496641994268082866264430546772342158283470688700567831984452250197437197847442836548067784567045290704408332988102808505489994780578129658398859000072739747814728931105170610763083168277537646314314778182601177924223194363376387801617284816734451967161119259460661271167994454649319073604229741049129752606308000136466332814653103202776039115352460905378817977866736194293244889935498642891898120663096706537557316688328513616449972378631856119425268258393897280287632320540378473829662753909261794191058727635227771139816926429331815972886316790085346759614397372919929840152944326910717930840122476160790749440978393833522271062161099098533798474331269204009968013698407890696551220847629121101346280996345477319169204184481540011250402671167689117768184937903458140540673811935433622626158300269316276900067981404717365652009816969014907644516474197330781326735758879647820181270313492938045005065541714538114165163349376667691954085473981402145442949722157677826389404226
def side (i : Fin 17) : ℤ := ![-1,-1,-1,1,-1,-1,1,1,1,1,-1,1,1,1,-1,-1,1] i
def coordinates : Fin 17 → ℤ × ℤ × ℤ := MO96892.DescentNorm.coefficients
def scaledCubic {R : Type*} [CommRing R] (d t : R) : R :=
  t^3-d*t^2-1606*d^2*t+17470*d^3
theorem endpoints :
    0 < denominator ∧ 11*denominator < lower ∧ lower+1 < 12*denominator ∧
    0 < scaledCubic denominator lower ∧ scaledCubic denominator (lower+1) < 0 := by
  decide +kernel
def qLeft {R : Type*} [CommRing R] (a b c d l : R) := a*d^2+b*d*l+c*l^2
def qMiddle {R : Type*} [CommRing R] (a b c d l : R) :=
  2*a*d^2+b*d*(2*l+1)+2*c*l*(l+1)
def qRight {R : Type*} [CommRing R] (a b c d l : R) :=
  a*d^2+b*d*(l+1)+c*(l+1)^2
theorem coefficientCertificate (i : Fin 17) :
    let (a,b,c) := coordinates i
    0 < side i * qLeft a b c denominator lower ∧
    0 < side i * qMiddle a b c denominator lower ∧
    0 < side i * qRight a b c denominator lower := by
  fin_cases i <;> decide +kernel
end MO96892.Archimedean
end

-- Module ArchRow
section
namespace MO96892.Archimedean
private theorem sign_inside (a b c d l s t : ℝ)
    (hd : 0 < d) (ht : l ≤ d*t ∧ d*t ≤ l+1)
    (h₀ : 0 < s*qLeft a b c d l) (h₁ : 0 < s*qMiddle a b c d l)
    (h₂ : 0 < s*qRight a b c d l) : 0 < s*(a+b*t+c*t^2) := by
  let w := d*t-l
  have hw : 0 ≤ w := sub_nonneg.mpr ht.1
  have hv : 0 ≤ 1-w := by dsimp [w]; linarith [ht.2]
  have h₁' := mul_nonneg (mul_nonneg h₁.le hw) hv
  have h₂' := mul_nonneg h₂.le (sq_nonneg w)
  have h₀' := mul_nonneg h₀.le (sq_nonneg (1-w))
  have hsum : 0 < s*qLeft a b c d l*(1-w)^2 +
      s*qMiddle a b c d l*w*(1-w) + s*qRight a b c d l*w^2 := by
    rcases eq_or_lt_of_le hw with hw | hw
    · rw [← hw]; simpa using h₀
    · linarith [mul_pos h₂ (sq_pos_of_pos hw)]
  have hid : s*qLeft a b c d l*(1-w)^2 +
      s*qMiddle a b c d l*w*(1-w) + s*qRight a b c d l*w^2 =
      d^2 * (s*(a+b*t+c*t^2)) := by
    unfold qLeft qMiddle qRight w
    ring
  rw [hid] at hsum
  exact pos_of_mul_pos_right hsum (sq_nonneg d)
def numeratorAt (r : ℝ) (i : Fin 17) : ℝ :=
  (coordinates i).1+(coordinates i).2.1*r+(coordinates i).2.2*r^2
structure IsChosenRoot (r : ℝ) : Prop where
  cubic : r^3-r^2-1606*r+17470=0
  strict : 11 < r ∧ r < 12
  sign_at : ∀ i, 0 < (side i : ℝ)*numeratorAt r i
private theorem realEndpointBounds (d l : ℤ)
    (hb : 0 < d ∧ 11*d < l ∧ l+1 < 12*d ∧
      0 < scaledCubic d l ∧ scaledCubic d (l+1) < 0) :
    0 < (d:ℝ) ∧ 11*(d:ℝ) < (l:ℝ) ∧ (l:ℝ)+1 < 12*(d:ℝ) ∧
      0 < scaledCubic (d:ℝ) (l:ℝ) ∧ scaledCubic (d:ℝ) ((l:ℝ)+1) < 0 := by
  rcases hb with ⟨a,b,c,e,f⟩
  unfold scaledCubic at e f ⊢
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact_mod_cast a
  · exact_mod_cast b
  · exact_mod_cast c
  · exact_mod_cast e
  · exact_mod_cast f
private theorem realCoefficientBounds (s a b c d l : ℤ)
    (h : 0 < s*qLeft a b c d l ∧ 0 < s*qMiddle a b c d l ∧ 0 < s*qRight a b c d l) :
    0 < (s:ℝ)*qLeft (a:ℝ) (b:ℝ) (c:ℝ) (d:ℝ) (l:ℝ) ∧
      0 < (s:ℝ)*qMiddle (a:ℝ) (b:ℝ) (c:ℝ) (d:ℝ) (l:ℝ) ∧
      0 < (s:ℝ)*qRight (a:ℝ) (b:ℝ) (c:ℝ) (d:ℝ) (l:ℝ) := by
  rcases h with ⟨a',b',c'⟩
  unfold qLeft qMiddle qRight at *
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast a'
  · exact_mod_cast b'
  · exact_mod_cast c'
theorem exists_chosen_root : ∃ r : ℝ, IsChosenRoot r := by
  let d : ℝ := denominator
  let l : ℝ := lower
  have numeric := realEndpointBounds denominator lower endpoints
  have hd : 0 < d := numeric.1
  have h11 : 11*d < l := numeric.2.1
  have h12 : l+1 < 12*d := numeric.2.2.1
  have h0 : 0 < scaledCubic d l := numeric.2.2.2.1
  have h1 : scaledCubic d (l+1) < 0 := numeric.2.2.2.2
  have hc : Continuous (scaledCubic d) := by unfold scaledCubic; fun_prop
  obtain ⟨t, ht, hrt⟩ := intermediate_value_Icc' (show l ≤ l+1 by linarith)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (scaledCubic d (l+1)) (scaledCubic d l) from
      ⟨h1.le, h0.le⟩)
  refine ⟨t/d, ⟨?_, ?_, ?_⟩⟩
  · unfold scaledCubic at hrt
    field_simp [hd.ne']
    linarith only [hrt]
  · exact ⟨(lt_div_iff₀ hd).mpr (h11.trans_le ht.1),
      (div_lt_iff₀ hd).mpr (ht.2.trans_lt h12)⟩
  · intro i
    let a := (coordinates i).1
    let b := (coordinates i).2.1
    let c := (coordinates i).2.2
    have H : 0 < side i * qLeft a b c denominator lower ∧
        0 < side i * qMiddle a b c denominator lower ∧
        0 < side i * qRight a b c denominator lower := coefficientCertificate i
    have hR := realCoefficientBounds (side i) a b c denominator lower H
    apply sign_inside (a:ℝ) (b:ℝ) (c:ℝ) d l (side i) (t/d) hd
    · rw [mul_div_cancel₀ t hd.ne']; exact ht
    · exact hR.1
    · exact hR.2.1
    · exact hR.2.2
def theta (r : ℝ) : ℝ := 12789*r^2+137016*r-13742691
private theorem theta_cubic {r : ℝ} (hr : IsChosenRoot r) :
    (theta r)^3-80140234196187*theta r+276094164364591510134=0 := by
  unfold theta
  linear_combination (2091749925069*r^3 + 69322152865077*r^2 - 2594251677284190*r -
    69721200069702966) * hr.cubic
theorem nonnegative_point_class {r x y : ℝ} (hr : IsChosenRoot r)
    (hp : y^2=x^3-80140234196187*x+276094164364591510134) : 0 ≤ x-theta r := by
  have hlo := hr.strict.1
  have hhi := hr.strict.2
  have ht : theta r < -10000000 := by
    unfold theta
    nlinarith [mul_nonneg (show 0 ≤ 12-r by linarith) (show 0 ≤ 12+r by linarith)]
  by_contra! h
  have hx : x < 0 := by linarith
  have hθ : theta r < 0 := by linarith
  have hquad : 0 < x^2+x*theta r+(theta r)^2-80140234196187 := by
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hx.le hθ.le, sq_nonneg x, sq_nonneg (theta r+10000000)]
  have hprod := mul_neg_of_neg_of_pos h hquad
  nlinarith only [hp, theta_cubic hr, hprod, sq_nonneg y]
theorem encoded_arch_sign {r x y w : ℝ} (hr : IsChosenRoot r)
    (hp : y^2=x^3-80140234196187*x+276094164364591510134)
    (hw : w ≠ 0) (bits : Fin 17 → ℕ)
    (encoded : x-theta r = w^2 * ∏ i, (numeratorAt r i / 13)^bits i) :
    0 < ∏ i, (side i : ℝ)^bits i := by
  have hn := nonnegative_point_class hr hp
  rw [encoded] at hn
  have hab : 0 ≤ ∏ i, (numeratorAt r i / 13)^bits i :=
    nonneg_of_mul_nonneg_right hn (sq_pos_of_ne_zero hw)
  have hh : 0 < ∏ i, ((side i : ℝ)*(numeratorAt r i / 13))^bits i :=
    Finset.prod_pos fun i _ => pow_pos (by rw [← mul_div_assoc]; exact div_pos (hr.sign_at i) (by norm_num)) _
  simp only [mul_pow, Finset.prod_mul_distrib] at hh
  exact pos_of_mul_pos_left hh hab
theorem encoded_arch_even {r x y w : ℝ} (hr : IsChosenRoot r)
    (hp : y^2=x^3-80140234196187*x+276094164364591510134)
    (hw : w ≠ 0) (bits : Fin 17 → ℕ)
    (enc : x-theta r = w^2 * ∏ i, (numeratorAt r i / 13)^bits i) :
    Even (∑ i, if side i < 0 then bits i else 0) := by
  have h := encoded_arch_sign hr hp hw bits enc
  have sides : ∀ i, side i = -1 ∨ side i = 1 := by decide +kernel
  have hprod : (∏ i, (side i : ℝ)^bits i) =
      (-1:ℝ) ^ (∑ i, if side i < 0 then bits i else 0) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro i _
    rcases sides i with hi | hi <;> simp [hi]
  rw [hprod] at h
  by_contra he
  rw [(Nat.not_even_iff_odd.mp he).neg_one_pow] at h
  norm_num at h
end MO96892.Archimedean
end

-- Module ArchEmbedding
section
namespace MO96892.Archimedean
open DescentNorm
theorem agree_coordinates : ∀ i, coordinates i = coefficients i := by decide +kernel
private theorem eval_reduced {r : ℝ} (hr : IsChosenRoot r) :
    reducedCubic.toPoly.eval₂ (algebraMap ℚ ℝ) r = 0 := by
  simpa [reducedCubic, Cubic.toPoly, sub_eq_add_neg] using hr.cubic
noncomputable def realMap {r : ℝ} (hr : IsChosenRoot r) : RootAlgebra →ₐ[ℚ] ℝ :=
  AdjoinRoot.liftAlgHom reducedCubic.toPoly (Algebra.ofId ℚ ℝ) r (eval_reduced hr)
private theorem on_element {r : ℝ} (hr : IsChosenRoot r) (a b c : ℚ) :
    realMap hr (elt a b c) = (a:ℝ)+(b:ℝ)*r+(c:ℝ)*r^2 := by
  have hroot : realMap hr root = r := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hc (d : ℚ) : realMap hr (algebraMap ℚ RootAlgebra d) = (d:ℝ) := (realMap hr).commutes d
  simp only [elt,map_add,map_mul,map_pow,hroot]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (hc a) (congrArg (· * r) (hc b)))
    (congrArg (· * r^2) (hc c))
private theorem on_representative {r : ℝ} (hr : IsChosenRoot r) (i : Fin 17) :
    realMap hr (representative i) = numeratorAt r i / 13 := by
  change realMap hr (elt ((coefficients i).1/13) ((coefficients i).2.1/13)
    ((coefficients i).2.2/13)) = _
  rw [on_element, numeratorAt, agree_coordinates]
  push_cast
  ring
theorem archimedean_parity [Fact (Irreducible reducedCubic.toPoly)]
    (x y : ℚ) (u : RootAlgebra) (hu : u ≠ 0) (bits : Fin 17 → ℕ)
    (hp : y^2=x^3-80140234196187*x+276094164364591510134)
    (encoded : elt (x+13742691) (-137016) (-12789) = u^2 * ∏ i, representative i^bits i) :
    Even (∑ i, if side i < 0 then bits i else 0) := by
  obtain ⟨r,hr⟩ := exists_chosen_root
  apply encoded_arch_even (x:=(x:ℝ)) (y:=(y:ℝ)) (w:=realMap hr u) hr
  · exact_mod_cast hp
  · intro hzero
    exact hu ((realMap hr).injective (by simpa using hzero))
  · have h := congrArg (realMap hr) encoded
    simp only [map_mul, map_pow, map_prod, on_representative, on_element] at h
    push_cast at h
    unfold theta
    linarith only [h]
end MO96892.Archimedean
end

-- Module ArchBinary
section
namespace MO96892.Archimedean
open DescentNorm
theorem realRow_of_norm_and_embedding (bits : Fin 17 → ℕ)
    (hN : Even (∑ i, if rationalNorm i < 0 then bits i else 0))
    (hR : Even (∑ i, if side i < 0 then bits i else 0)) :
    Even (bits 1 + bits 6 + bits 7 + bits 15) := by
  simp [Fin.sum_univ_succ, rationalNorm] at hN
  simp [Fin.sum_univ_succ, side] at hR
  rcases hN with ⟨n,hn⟩
  rcases hR with ⟨r,hr⟩
  rw [Nat.even_iff]
  omega
private theorem normSignOfSquare (bits : Fin 17 → ℕ)
    (h : IsSquare (∏ i, (rationalNorm i : ℚ)^bits i)) :
    Even (∑ i, if rationalNorm i < 0 then bits i else 0) := by
  let eps (i : Fin 17) : ℚ := if rationalNorm i < 0 then -1 else 1
  have hpos : ∀ i, 0 < eps i * (rationalNorm i : ℚ) := by decide +kernel
  have hn : 0 ≤ ∏ i, (rationalNorm i : ℚ)^bits i := by
    obtain ⟨q,hq⟩ := h
    rw [hq]
    exact mul_self_nonneg q
  have hprod : 0 < ∏ i, (eps i * (rationalNorm i : ℚ))^bits i :=
    Finset.prod_pos fun i _ => pow_pos (hpos i) _
  simp only [mul_pow, Finset.prod_mul_distrib] at hprod
  have hh := pos_of_mul_pos_left hprod hn
  have hid : (∏ i, eps i ^ bits i) =
    (-1:ℚ) ^ (∑ i, if rationalNorm i < 0 then bits i else 0) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hneg : rationalNorm i < 0 <;> simp [eps,hneg]
  rw [hid] at hh
  by_contra he
  rw [(Nat.not_even_iff_odd.mp he).neg_one_pow] at hh
  norm_num at hh
theorem ninth_matrix_row [Fact (Irreducible reducedCubic.toPoly)]
    (x y : ℚ) (u : RootAlgebra) (hu : u ≠ 0) (v : BitVec 17)
    (hp : y^2=x^3-80140234196187*x+276094164364591510134)
    (encoded : elt (x+13742691) (-137016) (-12789) =
      u^2 * ∏ i, representative i^(v.getLsbD i.val).toNat) :
    (Bool.xor ((Bool.xor ((Bool.xor (v.getLsbD 1) (v.getLsbD 6))) (v.getLsbD 7))) (v.getLsbD 15)) = false := by
  let bits (i : Fin 17) := (v.getLsbD i.val).toNat
  have hsq := encodedPointSquare x y u hu bits hp encoded
  have hR := archimedean_parity x y u hu bits hp encoded
  have h := realRow_of_norm_and_embedding bits (normSignOfSquare bits hsq) hR
  change Even ((v.getLsbD 1).toNat+(v.getLsbD 6).toNat+(v.getLsbD 7).toNat+
    (v.getLsbD 15).toNat) at h
  cases h_one : v.getLsbD 1 <;> cases h_six : v.getLsbD 6 <;>
    cases h_seven : v.getLsbD 7 <;> cases h_fifteen : v.getLsbD 15 <;> simp_all [Nat.even_iff]
end MO96892.Archimedean
end

-- Module AllRows
section
namespace MO96892.LocalRows
open DescentNorm
def NormRows (v : BitVec 17) : Prop :=
  ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor (v.getLsbD 0) (v.getLsbD 2))) (v.getLsbD 4))) (v.getLsbD 5))) (v.getLsbD 6))) (v.getLsbD 7))) (v.getLsbD 10))) (v.getLsbD 14))) = false ∧
  ((Bool.xor (v.getLsbD 3) (v.getLsbD 4))) = false ∧
  ((Bool.xor (v.getLsbD 5) (v.getLsbD 6))) = false ∧
  ((Bool.xor (v.getLsbD 7) (v.getLsbD 8))) = false ∧
  (v.getLsbD 9) = false ∧
  ((Bool.xor (v.getLsbD 11) (v.getLsbD 12))) = false ∧
  (v.getLsbD 13) = false ∧
  ((Bool.xor (v.getLsbD 15) (v.getLsbD 16))) = false
private theorem explicit_norm (v : BitVec 17)
    (rows : ∀ j, NormParity.row j v (List.finRange 17) = false) : NormRows v := by
  have h (j : Fin 8) :
      ((Bool.xor ((v.getLsbD 0 && (NormParity.columnMask j).getLsbD 0)) (((Bool.xor ((v.getLsbD 1 && (NormParity.columnMask j).getLsbD 1)) (((Bool.xor ((v.getLsbD 2 && (NormParity.columnMask j).getLsbD 2)) (((Bool.xor ((v.getLsbD 3 && (NormParity.columnMask j).getLsbD 3)) (((Bool.xor ((v.getLsbD 4 && (NormParity.columnMask j).getLsbD 4)) (((Bool.xor ((v.getLsbD 5 && (NormParity.columnMask j).getLsbD 5)) (((Bool.xor ((v.getLsbD 6 && (NormParity.columnMask j).getLsbD 6)) (((Bool.xor ((v.getLsbD 7 && (NormParity.columnMask j).getLsbD 7)) (((Bool.xor ((v.getLsbD 8 && (NormParity.columnMask j).getLsbD 8)) (((Bool.xor ((v.getLsbD 9 && (NormParity.columnMask j).getLsbD 9)) (((Bool.xor ((v.getLsbD 10 && (NormParity.columnMask j).getLsbD 10)) (((Bool.xor ((v.getLsbD 11 && (NormParity.columnMask j).getLsbD 11)) (((Bool.xor ((v.getLsbD 12 && (NormParity.columnMask j).getLsbD 12)) (((Bool.xor ((v.getLsbD 13 && (NormParity.columnMask j).getLsbD 13)) (((Bool.xor ((v.getLsbD 14 && (NormParity.columnMask j).getLsbD 14)) (((Bool.xor ((v.getLsbD 15 && (NormParity.columnMask j).getLsbD 15)) (((Bool.xor ((v.getLsbD 16 && (NormParity.columnMask j).getLsbD 16)) (false))))))))))))))))))))))))))))))))))))))))))))))))))) = false := by
    have h := rows j
    simp only [NormParity.row,NormParity.computed_column_masks] at h
    exact h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hj := h 0
    change ((Bool.xor ((v.getLsbD 0 && true)) (((Bool.xor ((v.getLsbD 1 && false)) (((Bool.xor ((v.getLsbD 2 && true)) (((Bool.xor ((v.getLsbD 3 && false)) (((Bool.xor ((v.getLsbD 4 && true)) (((Bool.xor ((v.getLsbD 5 && true)) (((Bool.xor ((v.getLsbD 6 && true)) (((Bool.xor ((v.getLsbD 7 && true)) (((Bool.xor ((v.getLsbD 8 && false)) (((Bool.xor ((v.getLsbD 9 && false)) (((Bool.xor ((v.getLsbD 10 && true)) (((Bool.xor ((v.getLsbD 11 && false)) (((Bool.xor ((v.getLsbD 12 && false)) (((Bool.xor ((v.getLsbD 13 && false)) (((Bool.xor ((v.getLsbD 14 && true)) (((Bool.xor ((v.getLsbD 15 && false)) (((Bool.xor ((v.getLsbD 16 && false)) (false))))))))))))))))))))))))))))))))))))))))))))))))))) = false at hj
    simpa only [Bool.and_true,Bool.and_false,Bool.false_xor,Bool.xor_false,Bool.xor_assoc] using hj
  · have hj := h 1
    change ((Bool.xor ((v.getLsbD 0 && false)) (((Bool.xor ((v.getLsbD 1 && false)) (((Bool.xor ((v.getLsbD 2 && false)) (((Bool.xor ((v.getLsbD 3 && true)) (((Bool.xor ((v.getLsbD 4 && true)) (((Bool.xor ((v.getLsbD 5 && false)) (((Bool.xor ((v.getLsbD 6 && false)) (((Bool.xor ((v.getLsbD 7 && false)) (((Bool.xor ((v.getLsbD 8 && false)) (((Bool.xor ((v.getLsbD 9 && false)) (((Bool.xor ((v.getLsbD 10 && false)) (((Bool.xor ((v.getLsbD 11 && false)) (((Bool.xor ((v.getLsbD 12 && false)) (((Bool.xor ((v.getLsbD 13 && false)) (((Bool.xor ((v.getLsbD 14 && false)) (((Bool.xor ((v.getLsbD 15 && false)) (((Bool.xor ((v.getLsbD 16 && false)) (false))))))))))))))))))))))))))))))))))))))))))))))))))) = false at hj
    simpa only [Bool.and_true,Bool.and_false,Bool.false_xor,Bool.xor_false,Bool.xor_assoc] using hj
  · have hj := h 2
    change ((Bool.xor ((v.getLsbD 0 && false)) (((Bool.xor ((v.getLsbD 1 && false)) (((Bool.xor ((v.getLsbD 2 && false)) (((Bool.xor ((v.getLsbD 3 && false)) (((Bool.xor ((v.getLsbD 4 && false)) (((Bool.xor ((v.getLsbD 5 && true)) (((Bool.xor ((v.getLsbD 6 && true)) (((Bool.xor ((v.getLsbD 7 && false)) (((Bool.xor ((v.getLsbD 8 && false)) (((Bool.xor ((v.getLsbD 9 && false)) (((Bool.xor ((v.getLsbD 10 && false)) (((Bool.xor ((v.getLsbD 11 && false)) (((Bool.xor ((v.getLsbD 12 && false)) (((Bool.xor ((v.getLsbD 13 && false)) (((Bool.xor ((v.getLsbD 14 && false)) (((Bool.xor ((v.getLsbD 15 && false)) (((Bool.xor ((v.getLsbD 16 && false)) (false))))))))))))))))))))))))))))))))))))))))))))))))))) = false at hj
    simpa only [Bool.and_true,Bool.and_false,Bool.false_xor,Bool.xor_false,Bool.xor_assoc] using hj
  · have hj := h 3
    change ((Bool.xor ((v.getLsbD 0 && false)) (((Bool.xor ((v.getLsbD 1 && false)) (((Bool.xor ((v.getLsbD 2 && false)) (((Bool.xor ((v.getLsbD 3 && false)) (((Bool.xor ((v.getLsbD 4 && false)) (((Bool.xor ((v.getLsbD 5 && false)) (((Bool.xor ((v.getLsbD 6 && false)) (((Bool.xor ((v.getLsbD 7 && true)) (((Bool.xor ((v.getLsbD 8 && true)) (((Bool.xor ((v.getLsbD 9 && false)) (((Bool.xor ((v.getLsbD 10 && false)) (((Bool.xor ((v.getLsbD 11 && false)) (((Bool.xor ((v.getLsbD 12 && false)) (((Bool.xor ((v.getLsbD 13 && false)) (((Bool.xor ((v.getLsbD 14 && false)) (((Bool.xor ((v.getLsbD 15 && false)) (((Bool.xor ((v.getLsbD 16 && false)) (false))))))))))))))))))))))))))))))))))))))))))))))))))) = false at hj
    simpa only [Bool.and_true,Bool.and_false,Bool.false_xor,Bool.xor_false,Bool.xor_assoc] using hj
  · have hj := h 4
    change ((Bool.xor ((v.getLsbD 0 && false)) (((Bool.xor ((v.getLsbD 1 && false)) (((Bool.xor ((v.getLsbD 2 && false)) (((Bool.xor ((v.getLsbD 3 && false)) (((Bool.xor ((v.getLsbD 4 && false)) (((Bool.xor ((v.getLsbD 5 && false)) (((Bool.xor ((v.getLsbD 6 && false)) (((Bool.xor ((v.getLsbD 7 && false)) (((Bool.xor ((v.getLsbD 8 && false)) (((Bool.xor ((v.getLsbD 9 && true)) (((Bool.xor ((v.getLsbD 10 && false)) (((Bool.xor ((v.getLsbD 11 && false)) (((Bool.xor ((v.getLsbD 12 && false)) (((Bool.xor ((v.getLsbD 13 && false)) (((Bool.xor ((v.getLsbD 14 && false)) (((Bool.xor ((v.getLsbD 15 && false)) (((Bool.xor ((v.getLsbD 16 && false)) (false))))))))))))))))))))))))))))))))))))))))))))))))))) = false at hj
    simpa only [Bool.and_true,Bool.and_false,Bool.false_xor,Bool.xor_false,Bool.xor_assoc] using hj
  · have hj := h 5
    change ((Bool.xor ((v.getLsbD 0 && false)) (((Bool.xor ((v.getLsbD 1 && false)) (((Bool.xor ((v.getLsbD 2 && false)) (((Bool.xor ((v.getLsbD 3 && false)) (((Bool.xor ((v.getLsbD 4 && false)) (((Bool.xor ((v.getLsbD 5 && false)) (((Bool.xor ((v.getLsbD 6 && false)) (((Bool.xor ((v.getLsbD 7 && false)) (((Bool.xor ((v.getLsbD 8 && false)) (((Bool.xor ((v.getLsbD 9 && false)) (((Bool.xor ((v.getLsbD 10 && false)) (((Bool.xor ((v.getLsbD 11 && true)) (((Bool.xor ((v.getLsbD 12 && true)) (((Bool.xor ((v.getLsbD 13 && false)) (((Bool.xor ((v.getLsbD 14 && false)) (((Bool.xor ((v.getLsbD 15 && false)) (((Bool.xor ((v.getLsbD 16 && false)) (false))))))))))))))))))))))))))))))))))))))))))))))))))) = false at hj
    simpa only [Bool.and_true,Bool.and_false,Bool.false_xor,Bool.xor_false,Bool.xor_assoc] using hj
  · have hj := h 6
    change ((Bool.xor ((v.getLsbD 0 && false)) (((Bool.xor ((v.getLsbD 1 && false)) (((Bool.xor ((v.getLsbD 2 && false)) (((Bool.xor ((v.getLsbD 3 && false)) (((Bool.xor ((v.getLsbD 4 && false)) (((Bool.xor ((v.getLsbD 5 && false)) (((Bool.xor ((v.getLsbD 6 && false)) (((Bool.xor ((v.getLsbD 7 && false)) (((Bool.xor ((v.getLsbD 8 && false)) (((Bool.xor ((v.getLsbD 9 && false)) (((Bool.xor ((v.getLsbD 10 && false)) (((Bool.xor ((v.getLsbD 11 && false)) (((Bool.xor ((v.getLsbD 12 && false)) (((Bool.xor ((v.getLsbD 13 && true)) (((Bool.xor ((v.getLsbD 14 && false)) (((Bool.xor ((v.getLsbD 15 && false)) (((Bool.xor ((v.getLsbD 16 && false)) (false))))))))))))))))))))))))))))))))))))))))))))))))))) = false at hj
    simpa only [Bool.and_true,Bool.and_false,Bool.false_xor,Bool.xor_false,Bool.xor_assoc] using hj
  · have hj := h 7
    change ((Bool.xor ((v.getLsbD 0 && false)) (((Bool.xor ((v.getLsbD 1 && false)) (((Bool.xor ((v.getLsbD 2 && false)) (((Bool.xor ((v.getLsbD 3 && false)) (((Bool.xor ((v.getLsbD 4 && false)) (((Bool.xor ((v.getLsbD 5 && false)) (((Bool.xor ((v.getLsbD 6 && false)) (((Bool.xor ((v.getLsbD 7 && false)) (((Bool.xor ((v.getLsbD 8 && false)) (((Bool.xor ((v.getLsbD 9 && false)) (((Bool.xor ((v.getLsbD 10 && false)) (((Bool.xor ((v.getLsbD 11 && false)) (((Bool.xor ((v.getLsbD 12 && false)) (((Bool.xor ((v.getLsbD 13 && false)) (((Bool.xor ((v.getLsbD 14 && false)) (((Bool.xor ((v.getLsbD 15 && true)) (((Bool.xor ((v.getLsbD 16 && true)) (false))))))))))))))))))))))))))))))))))))))))))))))))))) = false at hj
    simpa only [Bool.and_true,Bool.and_false,Bool.false_xor,Bool.xor_false,Bool.xor_assoc] using hj
theorem encoded_bit_nine (x y : ℚ) (u : RootAlgebra) (hu : u≠0) (v : BitVec 17)
    (hp : y^2=x^3-80140234196187*x+276094164364591510134)
    (encoded : elt (x+13742691) (-137016) (-12789) = u^2 * ∏ i, representative i^(v.getLsbD i.val).toNat) : v.getLsbD 9 = false := by
  obtain ⟨_,_,_,_,h,_,_,_⟩ := explicit_norm v (encoded_norm_rows x y u hu v hp encoded)
  exact h
private theorem projected_real (v : BitVec 17)
    (s : ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor (v.getLsbD 0) (v.getLsbD 2))) (v.getLsbD 4))) (v.getLsbD 5))) (v.getLsbD 6))) (v.getLsbD 7))) (v.getLsbD 10))) (v.getLsbD 14))) = false)
    (h : ((Bool.xor ((Bool.xor ((Bool.xor (v.getLsbD 1) (v.getLsbD 6))) (v.getLsbD 7))) (v.getLsbD 15))) = false) : ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor (v.getLsbD 0) (v.getLsbD 1))) (v.getLsbD 2))) (v.getLsbD 4))) (v.getLsbD 5))) (v.getLsbD 10))) (v.getLsbD 14))) (v.getLsbD 15))) = false := by
  have parity : ∀ a b c d e f g h i j : Bool,
      (Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor (a) (c))) (d))) (e))) (f))) (g))) (h))) (i)) = false → (Bool.xor ((Bool.xor ((Bool.xor (b) (f))) (g))) (j)) = false →
      (Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor (a) (b))) (c))) (d))) (e))) (h))) (i))) (j)) = false := by decide +kernel
  exact parity _ _ _ _ _ _ _ _ _ _ s h
theorem all_rows_of_thirteen (x y : ℚ) (u : RootAlgebra) (hu : u≠0) (v : BitVec 17)
    (hp : y^2=x^3-80140234196187*x+276094164364591510134)
    (encoded : elt (x+13742691) (-137016) (-12789) = u^2 * ∏ i, representative i^(v.getLsbD i.val).toNat)
    (h13 : ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor ((Bool.xor (v.getLsbD 3) (v.getLsbD 4))) (v.getLsbD 7))) (v.getLsbD 9))) (v.getLsbD 10))) (v.getLsbD 14))) (v.getLsbD 15))) = false) : Projection.localRows v := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := explicit_norm v (encoded_norm_rows x y u hu v hp encoded)
  obtain ⟨h8,h9,h10⟩ := LocalTwo.encoded_two_rows x y u hu v hp encoded
  obtain ⟨h11,h12,h14⟩ := LocalOdd.encoded_odd_valuations x y u hu v hp encoded
  have h15 := projected_real v h0 (Archimedean.ninth_matrix_row x y u hu v hp encoded)
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
end MO96892.LocalRows
end

-- Module EncodedLocalRows
section
namespace MO96892.LocalRows
open DescentNorm
theorem encoded_local_rows (x y : ℚ) (u : RootAlgebra) (hu : u ≠ 0) (v : BitVec 17)
    (hp : y^2=x^3-80140234196187*x+276094164364591510134)
    (encoded : elt (x+13742691) (-137016) (-12789) =
      u^2*∏ i : Fin 17, representative i^(v.getLsbD i.val).toNat) :
    Projection.localRows v := by
  apply all_rows_of_thirteen x y u hu v hp encoded
  simpa only [Bool.xor_assoc] using LocalThirteen.encoded_thirteen_row x y u hu v hp encoded
theorem encoded_four_masks (x y : ℚ) (u : RootAlgebra) (hu : u ≠ 0) (v : BitVec 17)
    (hp : y^2=x^3-80140234196187*x+276094164364591510134)
    (encoded : elt (x+13742691) (-137016) (-12789) =
      u^2*∏ i : Fin 17, representative i^(v.getLsbD i.val).toNat) :
    v=0 ∨ v=5 ∨ v=17408 ∨ v=17413 :=
  (Projection.localRows_iff v).mp (encoded_local_rows x y u hu v hp encoded)
end MO96892.LocalRows
end

-- Module ArithmeticBridge
section
namespace MO96892.Descent
open OMA.S_mo_96892
theorem disproof_of_group_and_ambient_bound
    (hfg : AddGroup.FG E.Point) (htf : IsAddTorsionFree E.Point)
    (hfinite : Finite ambient) (bound : Nat.card ambient ≤ 2^17) :
    ¬ (type_of% @OMA.S_mo_96892.main) := by
  let : Finite ambient := hfinite
  apply disproof_of_bound_and_point_rows hfg htf bound
  intro x y h v u hu hrep
  have hp := (E.equation_iff x y).mp h.1
  apply LocalRows.encoded_local_rows x y u hu v _ hrep
  simpa [E,curve,aa,bb,sub_eq_add_neg] using hp
end MO96892.Descent
end

-- Module HeightBridge
section
namespace MO96892.Descent
open WeierstrassCurve OMA.S_mo_96892
theorem fg_of_ambient_bound [Finite ambient] (bound : Nat.card ambient ≤ 2^17) :
    AddGroup.FG E.Point := by
  letI : E.IsElliptic :=
    ⟨isUnit_iff_ne_zero.mpr (by norm_num [E,curve,aa,bb,Δ,b₂,b₄,b₆,b₈])⟩
  exact Affine.fg_point_from_index (W:=E) (finite_index_doubles bound)
theorem disproof_of_torsion_and_ambient_bound (htf : IsAddTorsionFree E.Point)
    (hfinite : Finite ambient) (bound : Nat.card ambient ≤ 2^17) :
    ¬ (type_of% @OMA.S_mo_96892.main) := by
  letI := hfinite
  exact disproof_of_group_and_ambient_bound (fg_of_ambient_bound bound) htf hfinite bound
end MO96892.Descent
end

-- Module DoublingFormula
section
namespace MO96892.Doubling
def F {R : Type*} [CommRing R] (u v : R) :=
  let a : R := -61836600460
  let b : R := 5917650976163600
  u^4-2*a*u^2*v^2-8*b*u*v^3+(a^2-b)*v^4
def H {R : Type*} [CommRing R] (u v : R) :=
  let a : R := -61836600460
  let b : R := 5917650976163600
  4*u^3+u^2*v+4*a*u*v^2+4*b*v^3
end MO96892.Doubling
end

-- Module NoThreeCycle
section
namespace MO96892.Doubling
def tripleFixed {R : Type*} [CommRing R] (u v : R) :=
  let u1 := F u v
  let h1 := H u v
  let v1 := v*h1
  let u2 := F u1 v1
  let h2 := H u1 v1
  let v2 := v1*h2
  F u2 v2-u*(h1*h2*H u2 v2)
private theorem fixed_mod19 : ∀ u v : ZMod 19, (u≠0 ∨ v≠0) → tripleFixed u v ≠ 0 := by
  decide +kernel
private theorem map_tripleFixed {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (u v : R) :
    f (tripleFixed u v) = tripleFixed (f u) (f v) := by
  simp only [tripleFixed,F,H,map_add,map_mul,map_sub,map_pow,map_neg,map_ofNat]
private theorem no_integers (u v : ℤ) (hc : IsCoprime u v) : tripleFixed u v ≠ 0 := by
  intro hz
  let m := Int.castRingHom (ZMod 19)
  have hn : m u ≠ 0 ∨ m v ≠ 0 := by
    by_contra! h
    obtain ⟨a,b,hab⟩ := hc
    have hi := congrArg m hab
    simp only [map_add,map_mul,map_one,h.1,h.2,mul_zero,add_zero] at hi
    exact (show (0 : ZMod 19) ≠ 1 by decide) hi
  apply fixed_mod19 _ _ hn
  rw [←map_tripleFixed, hz, map_zero]
theorem triple_orbit_impossible {x y z : ℚ} (hx : y*H x 1 = F x 1)
    (hy : z*H y 1=F y 1) (hz : x*H z 1=F z 1) : False := by
  let u : ℤ := x.num
  let v : ℤ := x.den
  have hv : (v:ℚ) ≠ 0 := by dsimp [v]; exact_mod_cast x.den_nz
  have heu : x*(v:ℚ)=(u:ℚ) := (eq_div_iff hv).mp (Rat.num_div_den x).symm
  have he (a b c : ℚ) (h : c*H a 1=F a 1) : c * (b*H (a*b) b) = F (a*b) b := by
    dsimp [F,H] at h ⊢
    linear_combination b^4 * h
  let U1 := F (u:ℚ) (v:ℚ)
  let h1 := H (u:ℚ) (v:ℚ)
  let V1 := (v:ℚ)*h1
  have hy1 : y*V1=U1 := by simpa only [heu] using he x (v:ℚ) y hx
  let U2 := F U1 V1
  let h2 := H U1 V1
  let V2 := V1*h2
  have hz2 : z*V2=U2 := by simpa only [hy1] using he y V1 z hy
  have hx3 : x*(V2*H U2 V2)=F U2 V2 := by simpa only [hz2] using he z V2 x hz
  have htt : tripleFixed (u:ℚ) (v:ℚ) = 0 := by
    change F U2 V2-(u:ℚ)*(h1*h2*H U2 V2)=0
    rw [←hx3,←heu]
    dsimp only [V2,V1]
    ring
  have hc : IsCoprime u v := by exact Int.isCoprime_iff_gcd_eq_one.mpr x.reduced
  apply no_integers u v hc
  apply (RingHom.injective_int (Int.castRingHom ℚ))
  rw [map_tripleFixed,map_zero]
  exact htt
end MO96892.Doubling
end

-- Module LocalDynamics
section
namespace MO96892.Doubling
local instance bundleInstLocalDynamics6 : Fact (Nat.Prime 2) := ⟨by decide⟩
def differenceFactor {R : Type*} [CommRing R] (x y : R) := 4*x^3*y^3+x^3*y^2-247346401840*x^3*y+23670603904654400*x^3+x^2*y^3-742039205520*x^2*y^2+213035435141889600*x^2*y-15295036955194784192000*x^2-247346401840*x*y^3+213035435141889600*x*y^2-45885110865584352576000*x*y+2927415528838821335666000000*x+23670603904654400*y^3-15295036955194784192000*y^2+2927415528838821335666000000*y-174801889202765463655338950400000
theorem difference_identity {R : Type*} [CommRing R] (x y : R) :
    F x 1 * H y 1 - F y 1 * H x 1 = (x-y)*differenceFactor x y := by
  unfold F H differenceFactor
  ring
private theorem norm_odd {u : ℤ_[2]} (h : PadicInt.toZMod u ≠ 0) : ‖u‖ = 1 := by
  apply PadicInt.isUnit_iff.mp
  apply IsLocalRing.notMem_maximalIdeal.mp
  rw [←PadicInt.ker_toZMod]
  exact h
private theorem norm_factor_exact (n : ℕ) (z u : ℤ_[2]) (h : z = 2^n*u)
    (hu : PadicInt.toZMod u ≠ 0) : ‖z‖=1/(2:ℝ)^n := by
  rw [h,norm_mul,norm_pow,show ‖(2:ℤ_[2])‖=(2:ℝ)⁻¹ from PadicInt.norm_p,norm_odd hu]
  simp [one_div]
private theorem norm_factor_le (n : ℕ) (z u : ℤ_[2]) (h : z = 2^n*u) :
    ‖z‖≤1/(2:ℝ)^n := by
  rw [h,norm_mul,norm_pow,show ‖(2:ℤ_[2])‖=(2:ℝ)⁻¹ from PadicInt.norm_p]
  simpa [one_div] using mul_le_mul_of_nonneg_left (PadicInt.norm_le_one u) (by positivity : 0≤((2:ℝ)⁻¹)^n)
theorem local_F0 (x : ℤ_[2]) : ‖F (1+2*x) 1‖ = 1/(2:ℝ)^0 := by
  let q {R : Type} [CommRing R] (x : R) : R := 16*x^4+32*x^3+494692803704*x^2-94681920925813912*x+3823711897714559940121
  apply norm_factor_exact 0 _ (q x)
  · dsimp [F,q]
    ring
  · have he : ∀ x : ZMod 2, q x ≠ 0 := by decide +kernel
    simpa only [q,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat] using he (PadicInt.toZMod x)
theorem local_H0 (x : ℤ_[2]) : ‖H (1+2*x) 1‖ = 1/(2:ℝ)^0 := by
  let q {R : Type} [CommRing R] (x : R) : R := 32*x^3+52*x^2-494692803652*x+23670356558252565
  apply norm_factor_exact 0 _ (q x)
  · dsimp [H,q]
    ring
  · have he : ∀ x : ZMod 2, q x ≠ 0 := by decide +kernel
    simpa only [q,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat] using he (PadicInt.toZMod x)
theorem local_B0 (x y : ℤ_[2]) : ‖differenceFactor (1+2*x) (1+2*y)‖ ≤ 1/(2:ℝ)^1 := by
  let q {R : Type} [CommRing R] (x y : R) : R := 128*x^3*y^3+208*x^3*y^2-1978771214608*x^3*y+94681426233010260*x^3+208*x^2*y^3-5936313643824*x^2*y^2+852132836097092340*x^2*y-30589505818864013500448*x^2-1978771214608*x*y^3+852132836097092340*x*y^2-91768517456592040501344*x*y+2927339054364161005420653617*x+94681426233010260*y^3-30589505818864013500448*y^2+2927339054364161005420653617*y-87398017224091248688900089140597
  apply norm_factor_le 1 _ (q x y)
  · dsimp [differenceFactor,q]
    ring
theorem local_F1 (x : ℤ_[2]) : ‖F (2+4*x) 1‖ = 1/(2:ℝ)^4 := by
  let q {R : Type} [CommRing R] (x : R) : R := 16*x^4+32*x^3+123673200944*x^2-11835178279126272*x+238979034804860639631
  apply norm_factor_exact 4 _ (q x)
  · dsimp [F,q]
    ring
  · have he : ∀ x : ZMod 2, q x ≠ 0 := by decide +kernel
    simpa only [q,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat] using he (PadicInt.toZMod x)
theorem local_H1 (x : ℤ_[2]) : ‖H (2+4*x) 1‖ = 1/(2:ℝ)^2 := by
  let q {R : Type} [CommRing R] (x : R) : R := 64*x^3+100*x^2-247346401788*x+5917527302962689
  apply norm_factor_exact 2 _ (q x)
  · dsimp [H,q]
    ring
  · have he : ∀ x : ZMod 2, q x ≠ 0 := by decide +kernel
    simpa only [q,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat] using he (PadicInt.toZMod x)
theorem local_B1 (x y : ℤ_[2]) : ‖differenceFactor (2+4*x) (2+4*y)‖ ≤ 1/(2:ℝ)^6 := by
  let q {R : Type} [CommRing R] (x y : R) : R := 256*x^3*y^3+400*x^3*y^2-989385607152*x^3*y+23670109211850756*x^3+400*x^2*y^3-2968156821456*x^2*y^2+213030982906656804*x^2*y-3823617216659346532584*x^2-989385607152*x*y^3+213030982906656804*x*y^2-11470851649978039597752*x*y+182953911331857629291903829*x+23670109211850756*y^3-3823617216659346532584*y^2+182953911331857629291903829*y-2731096560102297815578983401295
  apply norm_factor_le 6 _ (q x y)
  · dsimp [differenceFactor,q]
    ring
theorem local_F2 (x : ℤ_[2]) : ‖F (4+8*x) 1‖ = 1/(2:ℝ)^9 := by
  let q {R : Type} [CommRing R] (x : R) : R := 8*x^4+16*x^3+15459150127*x^2-739690912870331*x+7467909913957480523
  apply norm_factor_exact 9 _ (q x)
  · dsimp [F,q]
    ring
  · have he : ∀ x : ZMod 2, q x ≠ 0 := by decide +kernel
    simpa only [q,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat] using he (PadicInt.toZMod x)
theorem local_H2 (x : ℤ_[2]) : ‖H (4+8*x) 1‖ = 1/(2:ℝ)^4 := by
  let q {R : Type} [CommRing R] (x : R) : R := 128*x^3+196*x^2-123673200820*x+1479350907440457
  apply norm_factor_exact 4 _ (q x)
  · dsimp [H,q]
    ring
  · have he : ∀ x : ZMod 2, q x ≠ 0 := by decide +kernel
    simpa only [q,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat] using he (PadicInt.toZMod x)
theorem local_B2 (x y : ℤ_[2]) : ‖differenceFactor (4+8*x) (4+8*y)‖ ≤ 1/(2:ℝ)^10 := by
  let q {R : Type} [CommRing R] (x y : R) : R := 1024*x^3*y^3+1568*x^3*y^2-989385606560*x^3*y+11834807259523656*x^3+1568*x^2*y^3-2968156819680*x^2*y^2+106513265335712904*x^2*y-955868799372038459632*x^2-989385606560*x*y^3+106513265335712904*x*y^2-2867606398116115378896*x*y+22868044058292570410305531*x+11834807259523656*y^3-955868799372038459632*y^2+22868044058292570410305531*y-170682100685651768988126752407
  apply norm_factor_le 10 _ (q x y)
  · dsimp [differenceFactor,q]
    ring
theorem local_F3 (x : ℤ_[2]) : ‖F (8+16*x) 1‖ = 1/(2:ℝ)^7 := by
  let q {R : Type} [CommRing R] (x : R) : R := 512*x^4+1024*x^3+247346402608*x^2-5917403629761504*x+29870160289463331567
  apply norm_factor_exact 7 _ (q x)
  · dsimp [F,q]
    ring
  · have he : ∀ x : ZMod 2, q x ≠ 0 := by decide +kernel
    simpa only [q,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat] using he (PadicInt.toZMod x)
theorem local_H3 (x : ℤ_[2]) : ‖H (8+16*x) 1‖ ≤ 1/(2:ℝ)^8 := by
  let q {R : Type} [CommRing R] (x : R) : R := 64*x^3+97*x^2-15459150066*x+92455566927507
  apply norm_factor_le 8 _ (q x)
  · dsimp [H,q]
    ring
theorem local_F4 (x : ℤ_[2]) : ‖F (16+32*x) 1‖ = 1/(2:ℝ)^7 := by
  let q {R : Type} [CommRing R] (x : R) : R := 8192*x^4+16384*x^3+989385619648*x^2-11834312566715744*x+29867201649485051627
  apply norm_factor_exact 7 _ (q x)
  · dsimp [F,q]
    ring
  · have he : ∀ x : ZMod 2, q x ≠ 0 := by decide +kernel
    simpa only [q,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat] using he (PadicInt.toZMod x)
theorem local_H4 (x : ℤ_[2]) : ‖H (16+32*x) 1‖ = 1/(2:ℝ)^6 := by
  let q {R : Type} [CommRing R] (x : R) : R := 2048*x^3+3088*x^2-123673199368*x+369791349410025
  apply norm_factor_exact 6 _ (q x)
  · dsimp [H,q]
    ring
  · have he : ∀ x : ZMod 2, q x ≠ 0 := by decide +kernel
    simpa only [q,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat] using he (PadicInt.toZMod x)
theorem local_F5 (x : ℤ_[2]) : ‖F (32+64*x) 1‖ = 1/(2:ℝ)^7 := by
  let q {R : Type} [CommRing R] (x : R) : R := 131072*x^4+262144*x^3+3957542626048*x^2-23666646362159424*x+29861284740548101227
  apply norm_factor_exact 7 _ (q x)
  · dsimp [F,q]
    ring
  · have he : ∀ x : ZMod 2, q x ≠ 0 := by decide +kernel
    simpa only [q,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat] using he (PadicInt.toZMod x)
theorem local_H5 (x : ℤ_[2]) : ‖H (32+64*x) 1‖ = 1/(2:ℝ)^6 := by
  let q {R : Type} [CommRing R] (x : R) : R := 16384*x^3+24640*x^2-247346389488*x+369729512811369
  apply norm_factor_exact 6 _ (q x)
  · dsimp [H,q]
    ring
  · have he : ∀ x : ZMod 2, q x ≠ 0 := by decide +kernel
    simpa only [q,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat] using he (PadicInt.toZMod x)
theorem local_B5 (x y : ℤ_[2]) : ‖differenceFactor (32+64*x) (32+64*y)‖ ≤ 1/(2:ℝ)^11 := by
  let q {R : Type} [CommRing R] (x y : R) : R := 134217728*x^3*y^3+201850880*x^3*y^2-2026261622685696*x^3*y+3028824168950734848*x^3+201850880*x^2*y^3-6078784868057088*x^2*y^2+27259417520556613632*x^2*y-30571897925983354186752*x^2-2026261622685696*x*y^3+27259417520556613632*x*y^2-91715693777950062560256*x*y+91405282812684114144731652*x+3028824168950734848*y^3-30571897925983354186752*y^2+91405282812684114144731652*y-85261041457030038827976561855
  apply norm_factor_le 11 _ (q x y)
  · dsimp [differenceFactor,q]
    ring
theorem local_F6 (x : ℤ_[2]) : ‖F (0+64*x) 1‖ = 1/(2:ℝ)^7 := by
  let q {R : Type} [CommRing R] (x : R) : R := 131072*x^4+3957542429440*x^2-23670603904654400*x+29873119053114812875
  apply norm_factor_exact 7 _ (q x)
  · dsimp [F,q]
    ring
  · have he : ∀ x : ZMod 2, q x ≠ 0 := by decide +kernel
    simpa only [q,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat] using he (PadicInt.toZMod x)
theorem local_H6 (x : ℤ_[2]) : ‖H (0+64*x) 1‖ = 1/(2:ℝ)^6 := by
  let q {R : Type} [CommRing R] (x : R) : R := 16384*x^3+64*x^2-247346401840*x+369853186010225
  apply norm_factor_exact 6 _ (q x)
  · dsimp [H,q]
    ring
  · have he : ∀ x : ZMod 2, q x ≠ 0 := by decide +kernel
    simpa only [q,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat] using he (PadicInt.toZMod x)
end MO96892.Doubling
end

-- Module DynamicsStep
section
namespace MO96892.Doubling
local instance bundleInstDynamicsStep4 : Fact (Nat.Prime 2) := ⟨by decide⟩
private theorem residue_nonzero {z : ℤ_[2]} : PadicInt.toZMod z ≠ 0 ↔ ‖z‖ = 1 := by
  rw [←PadicInt.isUnit_iff,←IsLocalRing.notMem_maximalIdeal,←PadicInt.ker_toZMod]
  rfl
private theorem coord_exact (n:ℕ) {x:ℚ_[2]} (hn : ‖x‖ = 1/(2:ℝ)^n) :
    ∃ u:ℤ_[2], x = 2^n + 2^(n+1)*(u:ℚ_[2]) := by
  have hnorm : ‖x/(2:ℚ_[2])^n‖ = 1 := by
    rw [norm_div,norm_pow,show ‖(2:ℚ_[2])‖=(2:ℝ)⁻¹ from Padic.norm_p,hn]
    simp [one_div]
  let v : ℤ_[2] := ⟨x/2^n, hnorm.le⟩
  have hunit : PadicInt.toZMod v ≠ 0 := residue_nonzero.mpr hnorm
  have hred : PadicInt.toZMod v = 1 :=
    (show ∀ r:ZMod 2, r≠0 → r=1 by decide +kernel) _ hunit
  have hd : (2:ℤ_[2]) ∣ v-1 := by
    apply Ideal.mem_span_singleton.mp
    change v-1 ∈ Ideal.span {((2:ℕ):ℤ_[2])}
    rw [←PadicInt.maximalIdeal_eq_span_p (p := 2),←PadicInt.ker_toZMod,RingHom.mem_ker,map_sub,map_one,hred,sub_self]
  obtain ⟨u,hu⟩ := hd
  have h := congrArg (fun t:ℤ_[2] => (t:ℚ_[2])) hu
  change x/2^n-1 = 2*(u:ℚ_[2]) at h
  field_simp at h
  exact ⟨u, by rw [pow_succ]; linear_combination h⟩
private theorem coord_small {x:ℚ_[2]} (hn : ‖x‖ ≤ 1/64) :
    ∃u:ℤ_[2], x=0+64*(u:ℚ_[2]) := by
  have h64 : ‖(64:ℚ_[2])‖ = 1/64 := by
    rw [show (64:ℚ_[2])=2^6 by norm_num,norm_pow,show ‖(2:ℚ_[2])‖=(2:ℝ)⁻¹ from Padic.norm_p]
    norm_num
  have hu : ‖x/(64:ℚ_[2])‖ ≤ 1 := by rw [norm_div,h64]; linarith
  exact ⟨⟨x/64,hu⟩, by change x=0+64*(x/64); ring⟩
private theorem next_norm {x y : ℚ_[2]} (h : y*H x 1=F x 1) (hd : H x 1 ≠ 0) :
    ‖y‖ = ‖F x 1‖ / ‖H x 1‖ := by
  rw [(eq_div_iff hd).mpr h,norm_div]
private theorem diff_norm {x y u v : ℚ_[2]} (hx : u*H x 1=F x 1) (hy : v*H y 1=F y 1) :
    ‖u-v‖*(‖H x 1‖*‖H y 1‖)=‖x-y‖*‖differenceFactor x y‖ := by
  have he : (u-v)*(H x 1*H y 1)=(x-y)*differenceFactor x y := by
    rw [←difference_identity]
    linear_combination H y 1*hx-H x 1*hy
  simpa only [norm_mul] using congrArg norm he
theorem next_norm_0 {x y:ℚ_[2]} (hn : ‖x‖=1/1) (h : y*H x 1=F x 1) (hd : H x 1≠0) :
    ‖y‖ = 1/1 := by
  obtain ⟨t,ht⟩ := coord_exact 0 (x:=x) (by convert hn using 1 <;> norm_num)
  norm_num at ht
  rw [ht] at h hd
  have hF : ‖F (1+2*(t:ℚ_[2])) 1‖=1/(2:ℝ)^0 := local_F0 t
  have hH : ‖H (1+2*(t:ℚ_[2])) 1‖=1/(2:ℝ)^0 := local_H0 t
  norm_num at hF hH
  rw [next_norm h hd,hF,hH] <;> norm_num
theorem diff_bound_0 {x y u v:ℚ_[2]} (h1 : ‖x‖=1/1) (h2 : ‖y‖=1/1)
    (hx : u*H x 1=F x 1) (hy : v*H y 1=F y 1) : ‖u-v‖ ≤ (1/2:ℝ)*‖x-y‖ := by
  obtain ⟨a,ha⟩ := coord_exact 0 (x:=x) (by convert h1 using 1 <;> norm_num)
  obtain ⟨b,hb⟩ := coord_exact 0 (x:=y) (by convert h2 using 1 <;> norm_num)
  have ed := diff_norm hx hy
  have hA : ‖H (1+2*(a:ℚ_[2])) 1‖=1/(2:ℝ)^0 := local_H0 a
  have hB : ‖H (1+2*(b:ℚ_[2])) 1‖=1/(2:ℝ)^0 := local_H0 b
  have hC : ‖differenceFactor (1+2*(a:ℚ_[2])) (1+2*(b:ℚ_[2]))‖≤1/(2:ℝ)^1 := local_B0 a b
  norm_num at ha hb hA hB hC
  rw [←ha] at hA hC
  rw [←hb] at hB hC
  rw [hA,hB] at ed
  nlinarith only [ed,mul_le_mul_of_nonneg_left hC (norm_nonneg (x-y))]
theorem next_norm_1 {x y:ℚ_[2]} (hn : ‖x‖=1/2) (h : y*H x 1=F x 1) (hd : H x 1≠0) :
    ‖y‖ = 1/4 := by
  obtain ⟨t,ht⟩ := coord_exact 1 (x:=x) (by convert hn using 1 <;> norm_num)
  norm_num at ht
  rw [ht] at h hd
  have hF : ‖F (2+4*(t:ℚ_[2])) 1‖=1/(2:ℝ)^4 := local_F1 t
  have hH : ‖H (2+4*(t:ℚ_[2])) 1‖=1/(2:ℝ)^2 := local_H1 t
  norm_num at hF hH
  rw [next_norm h hd,hF,hH] <;> norm_num
theorem diff_bound_1 {x y u v:ℚ_[2]} (h1 : ‖x‖=1/2) (h2 : ‖y‖=1/2)
    (hx : u*H x 1=F x 1) (hy : v*H y 1=F y 1) : ‖u-v‖ ≤ (1/4:ℝ)*‖x-y‖ := by
  obtain ⟨a,ha⟩ := coord_exact 1 (x:=x) (by convert h1 using 1 <;> norm_num)
  obtain ⟨b,hb⟩ := coord_exact 1 (x:=y) (by convert h2 using 1 <;> norm_num)
  have ed := diff_norm hx hy
  have hA : ‖H (2+4*(a:ℚ_[2])) 1‖=1/(2:ℝ)^2 := local_H1 a
  have hB : ‖H (2+4*(b:ℚ_[2])) 1‖=1/(2:ℝ)^2 := local_H1 b
  have hC : ‖differenceFactor (2+4*(a:ℚ_[2])) (2+4*(b:ℚ_[2]))‖≤1/(2:ℝ)^6 := local_B1 a b
  norm_num at ha hb hA hB hC
  rw [←ha] at hA hC
  rw [←hb] at hB hC
  rw [hA,hB] at ed
  nlinarith only [ed,mul_le_mul_of_nonneg_left hC (norm_nonneg (x-y))]
theorem next_norm_2 {x y:ℚ_[2]} (hn : ‖x‖=1/4) (h : y*H x 1=F x 1) (hd : H x 1≠0) :
    ‖y‖ = 1/32 := by
  obtain ⟨t,ht⟩ := coord_exact 2 (x:=x) (by convert hn using 1 <;> norm_num)
  norm_num at ht
  rw [ht] at h hd
  have hF : ‖F (4+8*(t:ℚ_[2])) 1‖=1/(2:ℝ)^9 := local_F2 t
  have hH : ‖H (4+8*(t:ℚ_[2])) 1‖=1/(2:ℝ)^4 := local_H2 t
  norm_num at hF hH
  rw [next_norm h hd,hF,hH] <;> norm_num
theorem diff_bound_2 {x y u v:ℚ_[2]} (h1 : ‖x‖=1/4) (h2 : ‖y‖=1/4)
    (hx : u*H x 1=F x 1) (hy : v*H y 1=F y 1) : ‖u-v‖ ≤ (1/4:ℝ)*‖x-y‖ := by
  obtain ⟨a,ha⟩ := coord_exact 2 (x:=x) (by convert h1 using 1 <;> norm_num)
  obtain ⟨b,hb⟩ := coord_exact 2 (x:=y) (by convert h2 using 1 <;> norm_num)
  have ed := diff_norm hx hy
  have hA : ‖H (4+8*(a:ℚ_[2])) 1‖=1/(2:ℝ)^4 := local_H2 a
  have hB : ‖H (4+8*(b:ℚ_[2])) 1‖=1/(2:ℝ)^4 := local_H2 b
  have hC : ‖differenceFactor (4+8*(a:ℚ_[2])) (4+8*(b:ℚ_[2]))‖≤1/(2:ℝ)^10 := local_B2 a b
  norm_num at ha hb hA hB hC
  rw [←ha] at hA hC
  rw [←hb] at hB hC
  rw [hA,hB] at ed
  nlinarith only [ed,mul_le_mul_of_nonneg_left hC (norm_nonneg (x-y))]
theorem next_norm_3 {x y:ℚ_[2]} (hn : ‖x‖=1/8) (h : y*H x 1=F x 1) (hd : H x 1≠0) :
    1<‖y‖ := by
  obtain ⟨t,ht⟩ := coord_exact 3 (x:=x) (by convert hn using 1 <;> norm_num)
  norm_num at ht
  rw [ht] at h hd
  have hF : ‖F (8+16*(t:ℚ_[2])) 1‖=1/(2:ℝ)^7 := local_F3 t
  have hH : ‖H (8+16*(t:ℚ_[2])) 1‖≤1/(2:ℝ)^8 := local_H3 t
  norm_num at hF hH
  rw [next_norm h hd]
  apply (lt_div_iff₀ (norm_pos_iff.mpr hd)).mpr
  rw [hF]
  linarith
theorem next_norm_4 {x y:ℚ_[2]} (hn : ‖x‖=1/16) (h : y*H x 1=F x 1) (hd : H x 1≠0) :
    ‖y‖ = 1/2 := by
  obtain ⟨t,ht⟩ := coord_exact 4 (x:=x) (by convert hn using 1 <;> norm_num)
  norm_num at ht
  rw [ht] at h hd
  have hF : ‖F (16+32*(t:ℚ_[2])) 1‖=1/(2:ℝ)^7 := local_F4 t
  have hH : ‖H (16+32*(t:ℚ_[2])) 1‖=1/(2:ℝ)^6 := local_H4 t
  norm_num at hF hH
  rw [next_norm h hd,hF,hH] <;> norm_num
theorem next_norm_5 {x y:ℚ_[2]} (hn : ‖x‖=1/32) (h : y*H x 1=F x 1) (hd : H x 1≠0) :
    ‖y‖ = 1/2 := by
  obtain ⟨t,ht⟩ := coord_exact 5 (x:=x) (by convert hn using 1 <;> norm_num)
  norm_num at ht
  rw [ht] at h hd
  have hF : ‖F (32+64*(t:ℚ_[2])) 1‖=1/(2:ℝ)^7 := local_F5 t
  have hH : ‖H (32+64*(t:ℚ_[2])) 1‖=1/(2:ℝ)^6 := local_H5 t
  norm_num at hF hH
  rw [next_norm h hd,hF,hH] <;> norm_num
theorem diff_bound_5 {x y u v:ℚ_[2]} (h1 : ‖x‖=1/32) (h2 : ‖y‖=1/32)
    (hx : u*H x 1=F x 1) (hy : v*H y 1=F y 1) : ‖u-v‖ ≤ (2:ℝ)*‖x-y‖ := by
  obtain ⟨a,ha⟩ := coord_exact 5 (x:=x) (by convert h1 using 1 <;> norm_num)
  obtain ⟨b,hb⟩ := coord_exact 5 (x:=y) (by convert h2 using 1 <;> norm_num)
  have ed := diff_norm hx hy
  have hA : ‖H (32+64*(a:ℚ_[2])) 1‖=1/(2:ℝ)^6 := local_H5 a
  have hB : ‖H (32+64*(b:ℚ_[2])) 1‖=1/(2:ℝ)^6 := local_H5 b
  have hC : ‖differenceFactor (32+64*(a:ℚ_[2])) (32+64*(b:ℚ_[2]))‖≤1/(2:ℝ)^11 := local_B5 a b
  norm_num at ha hb hA hB hC
  rw [←ha] at hA hC
  rw [←hb] at hB hC
  rw [hA,hB] at ed
  nlinarith only [ed,mul_le_mul_of_nonneg_left hC (norm_nonneg (x-y))]
theorem next_norm_6 {x y:ℚ_[2]} (hn : ‖x‖≤1/64) (h : y*H x 1=F x 1) (hd : H x 1≠0) :
    ‖y‖ = 1/2 := by
  obtain ⟨t,ht⟩ := coord_small hn
  norm_num at ht
  rw [ht] at h hd
  have hF : ‖F (0+64*(t:ℚ_[2])) 1‖=1/(2:ℝ)^7 := local_F6 t
  have hH : ‖H (0+64*(t:ℚ_[2])) 1‖=1/(2:ℝ)^6 := local_H6 t
  norm_num at hF hH
  rw [next_norm h hd,hF,hH] <;> norm_num
end MO96892.Doubling
end

-- Module Escape
section
namespace MO96892.Doubling
local instance bundleInstEscape3 : Fact (Nat.Prime 2) := ⟨by decide⟩
private theorem residue_zero_iff {z : ℤ_[2]} : PadicInt.toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [←PadicInt.not_isUnit_iff,←IsLocalRing.notMem_maximalIdeal,not_not,←PadicInt.ker_toZMod]
  rfl
theorem escape {x y:ℚ_[2]} (hn : 1<‖x‖) (h : y*H x 1=F x 1) : ‖x‖<‖y‖ := by
  have hxn : x≠0 := by intro hx; norm_num [hx] at hn
  have hh : ‖x⁻¹‖<1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hn
  let z : ℤ_[2] := ⟨x⁻¹,hh.le⟩
  have hz : PadicInt.toZMod z = 0 := residue_zero_iff.mpr hh
  have hF : ‖F 1 (x⁻¹)‖=1 := by
    change ‖F 1 z‖=1
    apply PadicInt.isUnit_iff.mp
    apply IsLocalRing.notMem_maximalIdeal.mp
    rw [←PadicInt.ker_toZMod, RingHom.mem_ker]
    simp [F,hz,map_ofNat] <;> decide
  have hH : ‖H 1 (x⁻¹)‖<1 := by
    change ‖H 1 z‖<1
    apply residue_zero_iff.mp
    simp [H,hz,map_ofNat] <;> decide
  have he : y*H 1 x⁻¹=x*F 1 x⁻¹ := by
    unfold F H at h ⊢
    field_simp [hxn]
    linear_combination h
  have hr := congrArg norm he
  simp only [norm_mul,hF,mul_one] at hr
  have hy : 0<‖y‖ := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro hh
    rw [←hh,zero_mul] at hr
    linarith
  nlinarith only [hr, mul_pos hy (sub_pos.mpr hH)]
theorem transient {x y:ℚ_[2]} (h : y*H x 1=F x 1) (hd : H x 1≠0)
    (h0 : ‖x‖≠1) (h1 : ‖x‖≠1/2) (h2 : ‖x‖≠1/4) (h5 : ‖x‖≠1/32)
    (hb : ‖x‖≤1) : 1<‖y‖ ∨ ‖y‖=1/2 := by
  by_cases he : x=0
  · exact Or.inr (next_norm_6 (by simp [he]) h hd)
  have hu := Padic.norm_eq_zpow_neg_valuation he
  norm_num only [Nat.cast_ofNat] at hu
  have hv : 0≤x.valuation := by
    by_contra! hf
    have hgt := one_lt_zpow₀ (by norm_num : (1:ℝ)<2) (show 0 < -x.valuation by omega)
    rw [hu] at hb
    linarith
  have hr (i:ℕ) (hi : x.valuation = i) : ‖x‖=1/(2:ℝ)^i := by
    rw [hu,hi,zpow_neg,zpow_natCast,one_div]
  rcases (show x.valuation=0 ∨ x.valuation=1 ∨ x.valuation=2 ∨ x.valuation=3 ∨
      x.valuation=4 ∨ x.valuation=5 ∨ 6≤x.valuation by omega) with a|a|a|a|a|a|a
  · exact (h0 (by simpa using hr 0 a)).elim
  · exact (h1 (by simpa using hr 1 a)).elim
  · exact (h2 (by convert hr 2 a using 1 <;> norm_num)).elim
  · exact Or.inl (next_norm_3 (by convert hr 3 a using 1 <;> norm_num) h hd)
  · exact Or.inr (next_norm_4 (by convert hr 4 a using 1 <;> norm_num) h hd)
  · exact (h5 (by convert hr 5 a using 1 <;> norm_num)).elim
  · apply Or.inr
    apply next_norm_6 _ h hd
    rw [hu]
    have H := zpow_le_zpow_right₀ (by norm_num : (1:ℝ)≤2) (show -x.valuation ≤ (-6:ℤ) by omega)
    norm_num at H ⊢
    exact H
end MO96892.Doubling
end

-- Module TwoTorsion
section
namespace MO96892.TwoTorsion
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
abbrev rationalModel : Affine ℚ := ⟨0,0,0,aa,bb⟩
theorem cubic_no_rational_root (x : ℚ) :
    x^3 + (aa:ℚ)*x + (bb:ℚ) ≠ 0 := by
  intro h
  let f : ℤ[X] := X^3 + (C aa*X + C bb)
  have hmonic : f.Monic := by dsimp [f]; monicity!
  have he : aeval x f = 0 := by simpa [f,add_assoc] using h
  obtain ⟨z,hz,_⟩ := exists_integer_of_is_root_of_monic hmonic he
  have hroot : z^3 + aa*z + bb = 0 := by
    rw [hz] at h
    exact_mod_cast (show (z:ℚ)^3 + (aa:ℚ)*z + bb = 0 from h)
  have hz19 := congrArg (Int.castRingHom (ZMod 19)) hroot
  have hmod : (z : ZMod 19)^3 + (aa:ZMod 19)*z + (bb:ZMod 19) = 0 := by simpa using hz19
  have hall : ∀ t : ZMod 19, t^3+(aa:ZMod 19)*t+(bb:ZMod 19) ≠ 0 := by decide +kernel
  exact hall _ hmod
theorem point_eq_zero_of_two_nsmul {P : rationalModel.Point}
    (hP : (2:ℕ) • P = 0) : P = 0 := by
  have hneg : -P = P := (neg_eq_of_add_eq_zero_left (by simpa [two_nsmul] using hP))
  cases P with
  | zero => rfl
  | some x y h =>
    rw [Point.neg_some,Point.some.injEq] at hneg
    have hy : y=0 := by
      have hy' := hneg.2
      simp [WeierstrassCurve.Affine.negY,rationalModel] at hy'
      linarith
    have hf := (rationalModel.equation_iff x y).mp h.1
    exfalso
    exact cubic_no_rational_root x (by simpa [hy,rationalModel,eq_comm] using hf)
end MO96892.TwoTorsion
end

-- Module CurveOrbit
section
namespace MO96892.Doubling
open WeierstrassCurve WeierstrassCurve.Affine Function
abbrev C := TwoTorsion.rationalModel
def abscissa : C.Point → ℚ
  | .zero => 0
  | .some x _ _ => (x-3)/36
theorem rational_recurrence (P : C.Point) (hn : P ≠ 0) :
    H (abscissa P) 1 ≠ 0 ∧
    abscissa ((2:ℕ) • P) * H (abscissa P) 1 = F (abscissa P) 1 := by
  cases P with
  | zero => exact (hn rfl).elim
  | some x y h =>
    have he : y^2 = x^3+(aa:ℚ)*x+bb := by
      simpa [C,TwoTorsion.rationalModel] using ((C.equation_iff x y).mp h.1)
    have hy : y ≠ 0 := by
      intro hz
      apply TwoTorsion.cubic_no_rational_root x
      rw [←he,hz,zero_pow (by decide)]
    have hneg : y ≠ C.negY x y := by
      intro hh
      apply hy
      simp [C,TwoTorsion.rationalModel,negY] at hh
      linarith
    have hd : H ((x-3)/36) 1 = y^2/11664 := by
      unfold H
      norm_num [aa,bb] at he
      linear_combination -he/11664
    constructor
    · change H ((x-3)/36) 1 ≠ 0
      rw [hd]
      exact div_ne_zero (pow_ne_zero _ hy) (by norm_num)
    · rw [two_nsmul,Point.add_self_of_Y_ne hneg]
      simp only [abscissa,slope_of_Y_ne rfl hneg,addX,C,TwoTorsion.rationalModel,negY,zero_mul,zero_add,add_zero]
      rw [hd]
      have hform : (((3*x^2+(aa:ℚ))/(2*y))^2-2*x-3)/36*(y^2/11664) =
          ((3*x^2+(aa:ℚ))^2-4*(2*x+3)*y^2)/(4*36*11664) := by
        field_simp [hy]
        <;> ring
      calc
        _ = (((3*x^2+(aa:ℚ))/(2*y))^2-2*x-3)/36*(y^2/11664) := by ring_nf
        _ = _ := hform
        _ = F ((x-3)/36) 1 := by rw [he]; norm_num [F,aa,bb] <;> ring
private theorem double_inj : Function.Injective (fun P : C.Point => (2:ℕ) • P) := by
  intro P Q h
  change (2:ℕ) • P = 2 • Q at h
  apply sub_eq_zero.mp
  exact TwoTorsion.point_eq_zero_of_two_nsmul (by rw [nsmul_sub,h,sub_self])
theorem periodic_orbit_of_torsion (P : C.Point) (hn : P ≠ 0) (hfin : IsOfFinAddOrder P) :
    ∃ u : ℕ → ℚ, ∃ n > 0, (∀ i, u (i+n)=u i) ∧ (∀ i, H (u i) 1≠0) ∧
      (∀ i, u (i+1)*H (u i) 1=F (u i) 1) := by
  classical
  let G := AddSubgroup.zmultiples P
  let q : G := ⟨P,AddSubgroup.mem_zmultiples P⟩
  let g : G → G := fun t => (2:ℕ) • t
  let : Finite G := (hfin.finite_zmultiples).to_subtype
  have inj : Injective g := fun _ _ h => Subtype.ext (double_inj (congrArg Subtype.val h))
  have per : q ∈ periodicPts g := by rw [(injective_iff_periodicPts_eq_univ).mp inj]; trivial
  obtain ⟨n,hnn,hq⟩ := per
  change g^[n] q = q at hq
  let s (i : ℕ) : C.Point := ((g^[i] q : G) : C.Point)
  have nz (i : ℕ) : s i ≠ 0 := by
    intro hi
    have iz : g^[i] (0:G)=0 := Function.iterate_fixed (by simp [g]) i
    have hh : g^[i] q=g^[i] (0:G) := by rw [iz]; exact Subtype.ext hi
    have hz := inj.iterate i hh
    exact hn (congrArg Subtype.val hz)
  have nxt (i : ℕ) : s (i+1)=(2:ℕ) • s i := by
    exact congrArg (fun t : G => (t : C.Point)) (Function.iterate_succ_apply' g i q)
  refine ⟨fun i => abscissa (s i),n,hnn,?_,?_,?_⟩
  · intro i
    simp only [s,iterate_add_apply,hq]
  · exact fun i => (rational_recurrence (s i) (nz i)).1
  · intro i
    change abscissa (s (i+1)) * H (abscissa (s i)) 1 = _
    rw [nxt]
    exact (rational_recurrence (s i) (nz i)).2
end MO96892.Doubling
end

-- Module PeriodicOrbits
section
namespace MO96892.Dynamics
def recurrentNorm (t : ℝ) : Prop :=
  t = 1 ∨ t = 1/2 ∨ t = 1/4 ∨ t = 1/32
theorem period_three_of_norm_states {X : Type*} (u : ℕ → X) (r : X → ℝ)
    (d : X → X → ℝ) (hd : ∀ x y, 0 ≤ d x y) (hz : ∀ x y, d x y = 0 → x = y)
    {p : ℕ} (hp : 0 < p) (period : ∀ n, u (n+p) = u n)
    (escape : ∀ n, 1 < r (u n) → r (u n) < r (u (n+1)))
    (enter : ∀ n, r (u n) ≤ 1 → ¬recurrentNorm (r (u n)) →
      recurrentNorm (r (u (n+1))) ∨ 1 < r (u (n+1)))
    (A : ∀ n, r (u n) = 1 → r (u (n+1)) = 1)
    (B : ∀ n, r (u n) = 1/2 → r (u (n+1)) = 1/4)
    (C : ∀ n, r (u n) = 1/4 → r (u (n+1)) = 1/32)
    (E : ∀ n, r (u n) = 1/32 → r (u (n+1)) = 1/2)
    (cA : ∀ i j, r (u i) = 1 → r (u j) = 1 →
      d (u (i+1)) (u (j+1)) ≤ 1/2 * d (u i) (u j))
    (cB : ∀ i j, r (u i) = 1/2 → r (u j) = 1/2 →
      d (u (i+1)) (u (j+1)) ≤ 1/4 * d (u i) (u j))
    (cC : ∀ i j, r (u i) = 1/4 → r (u j) = 1/4 →
      d (u (i+1)) (u (j+1)) ≤ 1/4 * d (u i) (u j))
    (cE : ∀ i j, r (u i) = 1/32 → r (u j) = 1/32 →
      d (u (i+1)) (u (j+1)) ≤ 2 * d (u i) (u j)) : u 3 = u 0 := by
  have noEscape (i : ℕ) : r (u i) ≤ 1 := by
    by_contra! hi
    have grow (k : ℕ) : r (u i) < r (u (i+1+k)) := by
      induction k with
      | zero => exact escape i hi
      | succ k ih => exact ih.trans (escape _ (hi.trans ih))
    have h := grow (p-1)
    rw [show i+1+(p-1) = i+p by omega, period] at h
    exact lt_irrefl _ h
  have step (i : ℕ) (h : recurrentNorm (r (u i))) : recurrentNorm (r (u (i+1))) := by
    rcases h with h|h|h|h
    · exact Or.inl (A _ h)
    · exact Or.inr <| Or.inr <| Or.inl (B _ h)
    · exact Or.inr <| Or.inr <| Or.inr (C _ h)
    · exact Or.inr <| Or.inl (E _ h)
  have states (i : ℕ) : recurrentNorm (r (u i)) := by
    by_contra h
    have hs := (enter i (noEscape i) h).resolve_right (not_lt_of_ge (noEscape (i+1)))
    have stay (k : ℕ) : recurrentNorm (r (u (i+1+k))) := by
      induction k with
      | zero => exact hs
      | succ k ih => exact step _ ih
    have hc := stay (p-1)
    rw [show i+1+(p-1) = i+p by omega, period] at hc
    exact h hc
  have returnState (i : ℕ) : r (u (i+3)) = r (u i) := by
    rcases states i with h|h|h|h
    · exact (A _ (A _ (A _ h))).trans h.symm
    · exact (E _ (C _ (B _ h))).trans h.symm
    · exact (B _ (E _ (C _ h))).trans h.symm
    · exact (C _ (B _ (E _ h))).trans h.symm
  have contract (i j : ℕ) (hij : r (u i) = r (u j)) :
      d (u (i+3)) (u (j+3)) ≤ 1/8 * d (u i) (u j) := by
    rcases states i with h|h|h|h <;> have h' := hij.symm.trans h
    · linarith only [cA _ _ h h', cA _ _ (A _ h) (A _ h'),
        cA _ _ (A _ (A _ h)) (A _ (A _ h'))]
    · linarith only [cB _ _ h h', cC _ _ (B _ h) (B _ h'),
        cE _ _ (C _ (B _ h)) (C _ (B _ h'))]
    · linarith only [cC _ _ h h', cE _ _ (C _ h) (C _ h'),
        cB _ _ (E _ (C _ h)) (E _ (C _ h'))]
    · linarith only [cE _ _ h h', cB _ _ (E _ h) (E _ h'),
        cC _ _ (B _ (E _ h)) (B _ (E _ h'))]
  let t (k : ℕ) := d (u (3*k)) (u (3*k+3))
  have hstep (k : ℕ) : t (k+1) ≤ 1/8 * t k := by
    simpa only [t, Nat.mul_add, Nat.mul_one] using
      contract (3*k) (3*k+3) (returnState _).symm
  have decrease (k : ℕ) : t (k+1) ≤ t k := by
    have hn : 0 ≤ t k := hd _ _
    linarith [hstep k]
  have small (k : ℕ) : t (k+1) ≤ 1/8 * t 0 := by
    induction k with
    | zero => exact hstep 0
    | succ k ih => exact (decrease (k+1)).trans ih
  have hfinal := small (p-1)
  rw [show p-1+1=p by omega] at hfinal
  have loop (i : ℕ) : u (3*p+i) = u i := by
    rw [show 3*p+i = ((i+p)+p)+p by omega, period, period, period]
  have tp : t p = t 0 := by
    exact congrArg₂ d (by simpa using loop 0) (loop 3)
  rw [tp] at hfinal
  apply Eq.symm
  apply hz
  have hn : 0 ≤ t 0 := hd _ _
  change t 0 = 0
  linarith
end MO96892.Dynamics
end

-- Module DynamicalTorsion
section
namespace MO96892.Doubling
theorem actual_curve_torsion_free : IsAddTorsionFree C.Point := by
  refine isAddTorsionFree_iff_not_isOfFinAddOrder.mpr ?_
  intro P hne hfin
  obtain ⟨u,n,hn,hper,hden,hrec⟩ := periodic_orbit_of_torsion P hne hfin
  let f := algebraMap ℚ ℚ_[2]
  let v : ℕ → ℚ_[2] := fun i => f (u i)
  have mapsH (i : ℕ) : f (H (u i) 1) = H (v i) 1 := by simp [H,v,map_ofNat]
  have mapsF (i : ℕ) : f (F (u i) 1) = F (v i) 1 := by simp [F,v,map_ofNat]
  have hd (i : ℕ) : H (v i) 1≠0 := by rw [←mapsH]; exact fun he => hden i (f.injective (he.trans f.map_zero.symm))
  have hs (i : ℕ) : v (i+1)*H (v i) 1=F (v i) 1 := by
    simpa only [map_mul,mapsH,mapsF,v] using congrArg f (hrec i)
  have h3 : v 3=v 0 := by
    apply MO96892.Dynamics.period_three_of_norm_states v norm (fun x y => ‖x-y‖)
      (fun x y => norm_nonneg _) (fun x y h => sub_eq_zero.mp (norm_eq_zero.mp h))
      hn (fun i => congrArg f (hper i)) (fun i h => escape h (hs i))
    · intro i hi ha
      have hh := transient (hs i) (hd i) (fun h => ha (Or.inl h))
        (fun h => ha (Or.inr (Or.inl h))) (fun h => ha (Or.inr (Or.inr (Or.inl h))))
        (fun h => ha (Or.inr (Or.inr (Or.inr h)))) hi
      rcases hh with he | he
      · exact Or.inr he
      · exact Or.inl (Or.inr (Or.inl he))
    · intro i h
      simpa using next_norm_0 (by simpa using h) (hs i) (hd i)
    · exact fun i h => next_norm_1 h (hs i) (hd i)
    · exact fun i h => next_norm_2 h (hs i) (hd i)
    · exact fun i h => next_norm_5 h (hs i) (hd i)
    · intro i j h1 h2
      exact diff_bound_0 (by simpa using h1) (by simpa using h2) (hs i) (hs j)
    · exact fun i j hi hj => diff_bound_1 hi hj (hs i) (hs j)
    · exact fun i j hi hj => diff_bound_2 hi hj (hs i) (hs j)
    · exact fun i j hi hj => diff_bound_5 hi hj (hs i) (hs j)
  have hr : u 3 = u 0 := f.injective h3
  exact triple_orbit_impossible (hrec 0) (hrec 1) (by simpa only [show 2+1=3 by decide,hr] using hrec 2)
end MO96892.Doubling
end

-- Module EmptySelmer
section
namespace MO96892.PIDSelmer
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped nonZeroDivisors
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [IsPrincipalIdealRing R]
private theorem valuation_finite (x : Kˣ) :
    {v : HeightOneSpectrum R | v.valuation K (x:K) ≠ 1}.Finite := by
  refine ((Support.finite R (x:K)).union (Support.finite R (x:K)⁻¹)).subset fun v hv ↦ ?_
  rcases lt_or_gt_of_ne hv with h | h
  · refine .inr ?_
    rw [Support,Set.mem_ofPred_eq,map_inv₀,one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr x.ne_zero))]
    exact h
  · exact .inl h
open scoped Classical in
private theorem exists_prime_generator (v : HeightOneSpectrum R) :
    ∃ π : Kˣ, ∀ w : HeightOneSpectrum R,
      Multiplicative.toAdd (w.valuationOfNeZero π) = if w=v then -1 else 0 := by
  classical
  obtain ⟨a,ha⟩ := IsPrincipalIdealRing.principal v.asIdeal
  have he : v.asIdeal = Ideal.span {a} := ha
  have hn : a ≠ 0 := fun h => v.ne_bot (by simp [he,h])
  let π := Units.mk0 (algebraMap R K a) ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hn)
  refine ⟨π,fun w => ?_⟩
  apply Multiplicative.ofAdd.injective
  rw [ofAdd_toAdd,← WithZero.coe_inj,w.valuationOfNeZero_eq]
  by_cases hw : w=v
  · subst w
    simpa [π,HeightOneSpectrum.valuation_of_algebraMap,WithZero.exp_eq_coe_ofAdd]
      using v.intValuation_singleton hn he
  · have hm : a ∉ w.asIdeal := fun h => hw (HeightOneSpectrum.ext
        (v.isMaximal.eq_of_le w.isPrime.ne_top (he ▸ (Ideal.span_singleton_le_iff_mem _).mpr h))).symm
    have hval : w.valuation K (algebraMap R K a) = 1 := w.valuation_eq_one_iff_notMem.mpr hm
    simpa [hw,π] using hval
private theorem from_integral_unit (u : Kˣ) (h : ∀ v : HeightOneSpectrum R,
    Multiplicative.toAdd (v.valuationOfNeZero u)=0) :
    ∃ a : Rˣ, Units.map (algebraMap R K : R →* K) a = u := by
  have he (v : HeightOneSpectrum R) : v.valuation K (u:K) = 1 := by
    rw [←v.valuationOfNeZero_eq]
    have H := congrArg Multiplicative.ofAdd (h v)
    simpa using congrArg (fun a : Multiplicative ℤ => (a : WithZero (Multiplicative ℤ))) H
  obtain ⟨a,ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R:=R) K (u:K) (fun v => (he v).le)
  obtain ⟨b,hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R:=R) K (u:K)⁻¹
    (fun v => by rw [map_inv₀,he,inv_one])
  have hab : a*b=1 := IsFractionRing.injective R K (by rw [map_mul,ha,hb,map_one,mul_inv_cancel₀ u.ne_zero])
  exact ⟨⟨a,b,hab,(mul_comm _ _).trans hab⟩,Units.ext ha⟩
theorem empty_represented_by_unit :
    Function.Surjective (selmerGroup.fromUnit (R:=R) (K:=K) (n:=2)) := by
  classical
  rintro ⟨c,hc⟩
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective c
  choose π hπ using exists_prime_generator (R:=R) (K:=K)
  let ord (v : HeightOneSpectrum R) (z : Kˣ) := Multiplicative.toAdd (v.valuationOfNeZero z)
  have even (v : HeightOneSpectrum R) : (2:ℤ) ∣ ord v u := by
    have h := hc v (Set.notMem_empty _)
    change Multiplicative.ofAdd ((ord v u : ℤ) : ZMod 2) = 1 at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ((ofAdd_eq_one).mp h)
  let T := (valuation_finite (R:=R) u).toFinset
  let z := ∏ v ∈ T, (π v)^(-(ord v u / 2))
  have hval (w : HeightOneSpectrum R) : ord w z = ord w u / 2 := by
    simp only [ord,z,map_prod,map_zpow,toAdd_prod,toAdd_zpow,hπ]
    simp only [smul_ite,zsmul_eq_mul,mul_neg,mul_one,mul_zero,neg_neg]
    by_cases hw : w ∈ T
    · simp [hw]
    · have hn : w.valuation K (u:K) = 1 := by simpa [T] using hw
      have hh : w.valuationOfNeZero u = 1 := by rwa [←WithZero.coe_inj,w.valuationOfNeZero_eq]
      simp [hw,hh]
  have hu (w : HeightOneSpectrum R) : ord w (u/z^2)=0 := by
    obtain ⟨m,hm⟩ := even w
    change Multiplicative.toAdd (w.valuationOfNeZero (u/z^2))=0
    rw [map_div,map_pow,toAdd_div,toAdd_pow]
    change ord w u - 2 • ord w z = 0
    rw [hval,hm,nsmul_eq_mul]
    omega
  obtain ⟨a,ha⟩ := from_integral_unit (u/z^2) hu
  refine ⟨a,Subtype.ext ?_⟩
  change QuotientGroup.mk (Units.map (algebraMap R K : R →* K) a) = QuotientGroup.mk u
  rw [ha,QuotientGroup.mk_div,show (QuotientGroup.mk (z^2) :
    Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) = 1 from (QuotientGroup.eq_one_iff _).mpr ⟨z,rfl⟩,div_one]
end MO96892.PIDSelmer
end

-- Module UnitParameters
section
namespace MO96892.PIDSelmer
open NumberField IsDedekindDomain
open scoped NumberField
variable (K : Type*) [Field K] [NumberField K]
noncomputable abbrev emptyGroup := selmerGroup (K:=K) (S:=(∅ : Set (HeightOneSpectrum (𝓞 K)))) (n:=2)
private theorem square_one (a : (𝓞 K)ˣ) :
    (selmerGroup.fromUnit (K:=K) (n:=2) a)^2=1 := by
  apply Subtype.ext
  change (QuotientGroup.mk (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) a))^2 = 1
  rw [←QuotientGroup.mk_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩
private theorem binaryExponent {G : Type*} [CommGroup G] (a : G) (h : a^2=1) (e : ℤ) :
    a^e = a^((e%2).toNat) := by
  have hd : e=e%2 + 2*(e/2) := by omega
  have ht : 0 ≤ e%2 := by omega
  calc
    a^e = a^(e%2 + 2*(e/2)) := congrArg (a ^ ·) hd
    _ = _ := by rw [zpow_add,zpow_mul,show a^(2:ℤ)=1 by simpa using h,one_zpow,mul_one,
                   ←Int.toNat_of_nonneg ht,zpow_natCast,Int.toNat_natCast]
theorem empty_bound (hd : Module.finrank ℚ K = 3)
    (surj : Function.Surjective (selmerGroup.fromUnit (R:=𝓞 K) (K:=K) (n:=2))) :
    Finite (emptyGroup K) ∧ Nat.card (emptyGroup K) ≤ 8 := by
  classical
  let G := NumberField.Units.torsion K × (Fin (NumberField.Units.rank K) → Fin 2)
  let f : (𝓞 K)ˣ →* (emptyGroup K) := selmerGroup.fromUnit
  let F : G → emptyGroup K := fun t =>
    f (t.1 : (𝓞 K)ˣ) * ∏ i, (f (NumberField.Units.fundSystem K i))^(t.2 i).val
  have hs : Function.Surjective F := by
    intro c
    obtain ⟨a,ha⟩ := surj c
    obtain ⟨⟨z,b⟩,he,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K a
    refine ⟨⟨z,fun i => ⟨((b i)%2).toNat, by omega⟩⟩,?_⟩
    change f (z:(𝓞 K)ˣ) * ∏ i, f (NumberField.Units.fundSystem K i)^((b i)%2).toNat = _
    rw [←ha]
    change _ = f a
    rw [he,map_mul,map_prod]
    simp only [map_zpow]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    exact (binaryExponent (G:=emptyGroup K) (f (NumberField.Units.fundSystem K i))
      (square_one K _) (b i)).symm
  letI := Finite.of_surjective F hs
  refine ⟨inferInstance,(Nat.card_le_card_of_surjective F hs).trans ?_⟩
  have hu : NumberField.Units.rank K ≤ 2 := by
    unfold NumberField.Units.rank
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
    have hr := InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  have ht : Nat.card (NumberField.Units.torsion K) = 2 :=
    NumberField.Units.torsionOrder_eq_two_of_odd_finrank (hd ▸ (by decide : Odd 3))
  change Nat.card (NumberField.Units.torsion K × (Fin (NumberField.Units.rank K) → Fin 2)) ≤ 8
  rw [Nat.card_prod,Nat.card_fun, ht]
  simp only [Nat.card_fin]
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hu)
end MO96892.PIDSelmer
end

-- Module PrimeParityCount
section
namespace MO96892.PIDSelmer
open NumberField IsDedekindDomain
open scoped NumberField
theorem prime_parity_count (K : Type*) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) (hs : S.Finite) (hcount : S.ncard ≤ 14)
    (hempty : Finite (selmerGroup (K:=K) (S:=(∅ : Set (HeightOneSpectrum (𝓞 K)))) (n:=2)) ∧
      Nat.card (selmerGroup (K:=K) (S:=(∅ : Set (HeightOneSpectrum (𝓞 K)))) (n:=2)) ≤ 8) :
    Finite (selmerGroup (K:=K) (S:=S) (n:=2)) ∧
      Nat.card (selmerGroup (K:=K) (S:=S) (n:=2)) ≤ 2^17 := by
  classical
  letI : Finite S := hs.to_subtype
  let E := selmerGroup (K:=K) (S:=(∅ : Set (HeightOneSpectrum (𝓞 K)))) (n:=2)
  let G := selmerGroup (K:=K) (S:=S) (n:=2)
  let f : G →* S → Multiplicative (ZMod 2) := selmerGroup.valuation
  have he : E ≤ G := selmerGroup.monotone (Set.empty_subset _)
  have ek : f.ker ≃ E :=
    (MulEquiv.subgroupCongr selmerGroup.valuation_ker_eq).toEquiv.trans
      (Subgroup.subgroupOfEquivOfLe he).toEquiv
  letI : Finite E := hempty.1
  letI : Finite f.ker := Finite.of_equiv _ ek.symm
  letI : Finite f.range := inferInstance
  letI : Finite G := f.finite_iff_finite_ker_range.mpr ⟨inferInstance,inferInstance⟩
  refine ⟨inferInstance,?_⟩
  have hr : Nat.card f.range ≤ 2^S.ncard := by
    calc
      Nat.card f.range ≤ Nat.card (S → Multiplicative (ZMod 2)) :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
      _ = 2^S.ncard := by
        rw [Nat.card_fun,Nat.card_coe_set_eq]
        exact congrArg (· ^ S.ncard) (show Nat.card (ZMod 2) = 2 from Nat.card_zmod 2)
  calc
    Nat.card G = Nat.card (G ⧸ f.ker) * Nat.card f.ker := f.ker.card_eq_card_quotient_mul_card_subgroup
    _ = Nat.card f.range * Nat.card E := by
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv,Nat.card_congr ek]
    _ ≤ (2^14)*8 := Nat.mul_le_mul (hr.trans (Nat.pow_le_pow_right (by decide) hcount)) hempty.2
    _ = 2^17 := by decide
end MO96892.PIDSelmer
end

-- Module CoverageBridge
section
namespace MO96892.ClassNumber
theorem covers_prime {lo n : Nat} {rows : List (Nat × List Factor)} {ds : List Nat}
    (hp : n.Prime) (hl : lo ≤ n) (hu : n < lo + ds.length)
    (hc : covers lo rows ds = true) : n ∈ rows.map Prod.fst := by
  let i := n-lo
  have hi : i < ds.length := by dsimp [i]; omega
  have hn : lo+i=n := Nat.add_sub_of_le hl
  unfold covers at hc
  have hh := List.forall_mem_zipIdx'.mp (List.all_eq_true.mp hc) i hi
  dsimp at hh
  rw [hn] at hh
  split at hh
  · simpa using hh
  · simp only [certifiesComposite, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hh
    rcases hh with h | ⟨⟨hl',hu'⟩, hd⟩
    · have := hp.two_le
      omega
    · rcases hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega
end MO96892.ClassNumber
end

-- Module MinkowskiTableComplete
section
namespace MO96892.ClassNumber
private theorem interval_prime {p lo width : Nat} {rows : List (Nat × List Factor)} {ds : List Nat}
    (hp : p.Prime) (hlo : lo ≤ p) (hhi : p < lo+width)
    (hc : ds.length=width ∧ covers lo rows ds=true) (hv : rows.all checkPrime = true) :
    ∃ row, row.1 = p ∧ checkPrime row = true := by
  have hr := covers_prime hp hlo (by simpa only [hc.1] using hhi : p < lo + ds.length) hc.2
  obtain ⟨r,hm,he⟩ := List.mem_map.mp hr
  exact ⟨r,he,List.all_eq_true.mp hv r hm⟩
theorem prime_has_checked_row (p : Nat) (hp : p.Prime) (h : p ≤ 1606) :
    ∃ row : Nat × List Factor, row.1 = p ∧ checkPrime row = true := by
  by_cases h0 : p < 70
  · exact interval_prime hp (by omega) h0 coverage0 classRows0_valid
  by_cases h1 : p < 140
  · exact interval_prime hp (by omega) h1 coverage1 classRows1_valid
  by_cases h2 : p < 210
  · exact interval_prime hp (by omega) h2 coverage2 classRows2_valid
  by_cases h3 : p < 280
  · exact interval_prime hp (by omega) h3 coverage3 classRows3_valid
  by_cases h4 : p < 350
  · exact interval_prime hp (by omega) h4 coverage4 classRows4_valid
  by_cases h5 : p < 420
  · exact interval_prime hp (by omega) h5 coverage5 classRows5_valid
  by_cases h6 : p < 490
  · exact interval_prime hp (by omega) h6 coverage6 classRows6_valid
  by_cases h7 : p < 560
  · exact interval_prime hp (by omega) h7 coverage7 classRows7_valid
  by_cases h8 : p < 630
  · exact interval_prime hp (by omega) h8 coverage8 classRows8_valid
  by_cases h9 : p < 700
  · exact interval_prime hp (by omega) h9 coverage9 classRows9_valid
  by_cases h10 : p < 770
  · exact interval_prime hp (by omega) h10 coverage10 classRows10_valid
  by_cases h11 : p < 840
  · exact interval_prime hp (by omega) h11 coverage11 classRows11_valid
  by_cases h12 : p < 910
  · exact interval_prime hp (by omega) h12 coverage12 classRows12_valid
  by_cases h13 : p < 980
  · exact interval_prime hp (by omega) h13 coverage13 classRows13_valid
  by_cases h14 : p < 1050
  · exact interval_prime hp (by omega) h14 coverage14 classRows14_valid
  by_cases h15 : p < 1120
  · exact interval_prime hp (by omega) h15 coverage15 classRows15_valid
  by_cases h16 : p < 1190
  · exact interval_prime hp (by omega) h16 coverage16 classRows16_valid
  by_cases h17 : p < 1260
  · exact interval_prime hp (by omega) h17 coverage17 classRows17_valid
  by_cases h18 : p < 1330
  · exact interval_prime hp (by omega) h18 coverage18 classRows18_valid
  by_cases h19 : p < 1400
  · exact interval_prime hp (by omega) h19 coverage19 classRows19_valid
  by_cases h20 : p < 1470
  · exact interval_prime hp (by omega) h20 coverage20 classRows20_valid
  by_cases h21 : p < 1540
  · exact interval_prime hp (by omega) h21 coverage21 classRows21_valid
  exact interval_prime hp (by omega) (by omega) coverage22 classRows22_valid
end MO96892.ClassNumber
end

-- Module FactorSemantics
section
namespace MO96892.ClassNumber
open Polynomial
noncomputable def monicFactor (p : ℕ) : List ℤ → (ZMod p)[X]
  | [] => 1
  | c :: cs => C (c : ZMod p) + X * monicFactor p cs
theorem int_modZero_iff (p : ℕ) (a : ℤ) :
    modZero p a = true ↔ (a : ZMod p) = 0 := by
  simp only [modZero, beq_iff_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
theorem monicFactor_value (p : ℕ) (x : ℕ) (cs : List ℤ) :
    (monicFactor p cs).eval (x : ZMod p) = (polyAt x (cs++[1]) : ZMod p) := by
  induction cs with
  | nil => simp [monicFactor,polyAt]
  | cons c cs ih =>
    simp [monicFactor,polyAt] at ih ⊢
    rw [ih]
theorem monicFactor_degree (p : ℕ) [Fact p.Prime] (cs : List ℤ) :
    (monicFactor p cs).natDegree = cs.length := by
  induction cs with
  | nil => simp [monicFactor]
  | cons c cs ih =>
    have hn : (monicFactor p cs) ≠ 0 := by
      cases cs with
      | nil => simp [monicFactor]
      | cons a as =>
        intro h
        rw [h] at ih
        simp at ih
    have hmul : (X * monicFactor p cs).natDegree = cs.length + 1 := by
      rw [Polynomial.natDegree_mul X_ne_zero hn, natDegree_X, ih, Nat.add_comm]
    simp only [monicFactor,List.length_cons]
    rw [natDegree_add_eq_right_of_natDegree_lt (by simpa [hmul])]
    exact hmul
theorem monicFactor_irreducible (p : ℕ) [Fact p.Prime] (r : Factor)
    (h : checkFactor p r = true) : Irreducible (monicFactor p r.coeff) := by
  have hdeg := monicFactor_degree p r.coeff
  simp only [checkFactor,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hl,hu⟩,he⟩,hir⟩,hw⟩ := h
  by_cases h1 : r.coeff.length = 1
  · apply irreducible_of_degree_eq_one
    exact degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 1) |>.mpr (hdeg.trans h1)
  · apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; exact Finset.mem_Icc.mpr ⟨hl,hu⟩)
    intro x hx
    have hi : (List.range p).all (fun x => !modZero p (polyAt (x : ℤ) (r.coeff ++ [1]))) = true := by
      simpa [h1] using hir
    have hb := List.all_eq_true.mp hi x.val (List.mem_range.mpr x.val_lt)
    have hz : (polyAt (x.val : ℤ) (r.coeff ++ [1]) : ZMod p) = 0 := by
      rw [← monicFactor_value, ZMod.natCast_zmod_val]
      exact hx
    change (!modZero p (polyAt (x.val : ℤ) (r.coeff ++ [1]))) = true at hb
    rw [(int_modZero_iff p _).mpr hz] at hb
    contradiction
end MO96892.ClassNumber
end

-- Module ListValue
section
namespace MO96892.ClassNumber
open Polynomial
def listValue {k : Type*} [CommRing k] (r : k) : List ℤ → k
  | [] => 0
  | c::cs => (c:k) + r * listValue r cs
end MO96892.ClassNumber
end

-- Module ProductSemantics
section
namespace MO96892.ClassNumber
open Polynomial
theorem listValue_add {k : Type*} [CommRing k] (r : k) (a b : List ℤ) :
    listValue r (addPoly a b) = listValue r a + listValue r b := by
  induction a generalizing b with
  | nil => simp [listValue,addPoly]
  | cons c cs ih =>
    cases b with
    | nil => simp [listValue,addPoly]
    | cons d ds => simp only [addPoly,listValue,Int.cast_add,ih]; ring
theorem listValue_mul {k : Type*} [CommRing k] (r : k) (a b : List ℤ) :
    listValue r (mulPoly a b) = listValue r a * listValue r b := by
  have hs (c : ℤ) (x : List ℤ) :
      listValue r (x.map (c * ·)) = (c:k) * listValue r x := by
    induction x with
    | nil => simp [listValue]
    | cons d ds ih => simp only [List.map_cons,listValue,Int.cast_mul,ih]; ring
  induction a with
  | nil => simp [mulPoly,listValue]
  | cons c cs ih => simp only [mulPoly,listValue_add,hs,listValue,ih,Int.cast_zero,zero_add]; ring
theorem congruentValue {k : Type*} [CommRing k] (p : ℕ) (ι : ZMod p →+* k) (r : k)
    (a b : List ℤ) (hl : a.length=b.length)
    (hmod : (a.zip b).all (fun (x,y) => modZero p (x-y)) = true) :
    listValue r a = listValue r b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [listValue]
  | cons c cs ih =>
    cases b with
    | nil => simp at hl
    | cons d ds =>
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at hmod
      have hz := (int_modZero_iff p _).mp hmod.1
      have hcd : (c:k)=(d:k) := by
        have hh := congrArg ι hz
        simpa [map_sub,map_intCast,sub_eq_zero] using hh
      simp [listValue, hcd, ih ds (Nat.succ.inj hl) hmod.2]
theorem loopValue {k : Type*} [CommRing k] (r : k) (a : List ℤ) (xs : List (List ℤ)) :
    listValue r (xs.foldl mulPoly a) = listValue r a * (xs.map (listValue r)).prod := by
  induction xs generalizing a with
  | nil => simp
  | cons b bs ih => simp only [List.foldl_cons,ih, listValue_mul,List.map_cons,List.prod_cons,mul_assoc]
theorem rowValue {k : Type*} [CommRing k] (r : k) (a : List ℤ) (xs : List Factor) :
    listValue r (xs.foldl (fun v f =>
      (List.replicate f.e (f.coeff ++ [1])).foldl mulPoly v) a) =
      listValue r a * (xs.map (fun f => (listValue r (f.coeff ++ [1]))^f.e)).prod := by
  induction xs generalizing a with
  | nil => simp
  | cons f fs ih =>
    simp [List.foldl_cons,ih,loopValue,mul_assoc]
theorem eval_monicFactor {k : Type*} [CommRing k] (p : ℕ) (ι : ZMod p →+* k) (r : k) (cs : List ℤ) :
    (monicFactor p cs).eval₂ ι r = listValue r (cs ++ [1]) := by
  induction cs with
  | nil => simp [listValue,monicFactor]
  | cons c cs ih =>
    have hconst : eval₂ ι r (c : (ZMod p)[X]) = (c:k) := map_intCast (eval₂RingHom ι r) c
    simp only [monicFactor,List.cons_append,listValue,eval₂_add,eval₂_mul,eval₂_X,map_intCast,ih,hconst]
theorem checked_row_has_vanishing_factor {k : Type*} [Field k] (p : ℕ) (ι : ZMod p →+* k) (r : k)
    (xs : List Factor) (hc : checkPrime (p,xs) = true)
    (hr : listValue r (defining p) = 0) :
    ∃ f ∈ xs, checkFactor p f = true ∧ (monicFactor p f.coeff).eval₂ ι r = 0 := by
  simp only [checkPrime,Bool.and_eq_true,beq_iff_eq] at hc
  have he := congruentValue p ι r _ _ hc.1.2 hc.2
  rw [rowValue,hr] at he
  simp only [listValue,Int.cast_one,mul_zero,add_zero,one_mul] at he
  by_contra! hn
  apply (List.prod_ne_zero _) he
  intro h
  obtain ⟨f,hf,h0⟩ := List.mem_map.mp h
  have hbad := hn f hf (List.all_eq_true.mp hc.1.1 f hf)
  rw [eval_monicFactor] at hbad
  exact pow_ne_zero _ hbad h0
end MO96892.ClassNumber
end

-- Module ResidueFieldData
section
namespace MO96892.ClassNumber
open MO96892.DescentNorm NumberField Ideal
open scoped NumberField nonZeroDivisors
noncomputable def rowRoot (p : ℕ) (P : Ideal (𝓞 RootAlgebra)) : ((𝓞 RootAlgebra) ⧸ P) :=
  Ideal.Quotient.mk P (if p = 13 then integralSecond else integralRoot)
private theorem rootEqIntegral : integralRoot^3-integralRoot^2-1606*integralRoot+17470=0 := by
  apply Subtype.ext
  exact rootEquation
private theorem secondEqIntegral : integralSecond^3+integralSecond^2-2936*integralSecond-2256=0 := by
  apply Subtype.ext
  exact secondGenerator_equation root rootEquation
private theorem firstRelation :
    13*integralSecond = integralRoot^2+20*integralRoot-1082 := by
  apply Subtype.ext
  change 13*secondGenerator root = root^2+20*root-1082
  simp [secondGenerator]
  ring
private theorem secondRelation :
    44*integralRoot = integralSecond^2+9*integralSecond-1940 := by
  apply Subtype.ext
  exact (firstGenerator_recovered root rootEquation).symm
theorem defining_rowRoot (p : ℕ) (P : Ideal (𝓞 RootAlgebra)) :
    listValue (rowRoot p P) (defining p) = 0 := by
  by_cases he : p = 13
  · have h := congrArg (Ideal.Quotient.mk P) secondEqIntegral
    simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_zero] at h
    simp [rowRoot,defining,he,listValue]
    linear_combination h
  · have h := congrArg (Ideal.Quotient.mk P) rootEqIntegral
    simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_zero] at h
    simp [rowRoot,defining,he,listValue]
    linear_combination h
theorem residue_witness_equation (p : ℕ) (P : Ideal (𝓞 RootAlgebra)) (z : Coord) :
    ((if p = 13 then 44 else 13) : ((𝓞 RootAlgebra) ⧸ P)) *
      Ideal.Quotient.mk P (integralWitness z) =
      listValue (rowRoot p P) (residuePolynomial p z) := by
  by_cases he : p = 13
  · have h := congrArg (Ideal.Quotient.mk P) secondRelation
    simp only [map_add,map_sub,map_pow,map_mul,map_ofNat] at h
    simp [rowRoot,integralWitness,residuePolynomial,he,listValue,map_intCast]
    linear_combination (z.b : ((𝓞 RootAlgebra) ⧸ P))*h
  · have h := congrArg (Ideal.Quotient.mk P) firstRelation
    simp only [map_add,map_sub,map_pow,map_mul,map_ofNat] at h
    simp [rowRoot,integralWitness,residuePolynomial,he,listValue,map_intCast]
    linear_combination (z.c : ((𝓞 RootAlgebra) ⧸ P))*h
end MO96892.ClassNumber
end

-- Module FactorDivisibility
section
namespace MO96892.ClassNumber
theorem field_zero_of_mod {k : Type*} [CommRing k] {p : ℕ} (ι : ZMod p →+* k) (x : ℤ)
    (h : modZero p x = true) : (x:k)=0 := by
  have hz := congrArg ι ((int_modZero_iff p x).mp h)
  simpa only [map_intCast,map_zero] using hz
theorem vanishes_of_factorDivides {k : Type*} [Field k] (p : ℕ) (ι : ZMod p →+* k) (r : k)
    (cs : List ℤ) (u v w : ℤ) (h : factorDivides p cs [u,v,w] = true)
    (hr : listValue r (cs ++ [1]) = 0) : listValue r [u,v,w] = 0 := by
  cases cs with
  | nil => simp [factorDivides] at h
  | cons c cs =>
    cases cs with
    | nil =>
      have he := field_zero_of_mod ι _ h
      simp [listValue] at hr ⊢
      push_cast at he
      linear_combination he + ((v:k) + ((r:k)-(c:k))*(w:k))*hr
    | cons d cs =>
      cases cs with
      | nil =>
        obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
        have hu := field_zero_of_mod ι _ ha
        have hv := field_zero_of_mod ι _ hb
        simp [listValue] at hr ⊢
        push_cast at hu hv
        linear_combination hu + r*hv + (w:k)*hr
      | cons e cs =>
        cases cs with
        | nil =>
          obtain ⟨hab,hc⟩ := Bool.and_eq_true_iff.mp h
          obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hab
          simp [listValue,field_zero_of_mod ι _ ha,field_zero_of_mod ι _ hb,field_zero_of_mod ι _ hc]
        | cons f fs => simp [factorDivides] at h
end MO96892.ClassNumber
end

-- Module ResiduePrincipal
section
namespace MO96892.ClassNumber
open scoped NumberField nonZeroDivisors
open NumberField Ideal
theorem ideal_eq_principal_of_witness {K : Type*} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} {z : 𝓞 K} (hz : z ∈ P) (hP : P ≠ ⊥)
    (hsize : (Algebra.norm ℤ z).natAbs = P.absNorm) :
    P = Ideal.span {z} := by
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hz)
  have hp : 0 < P.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hP)
  have hx := congrArg Ideal.absNorm hJ
  rw [Ideal.absNorm_span_singleton, map_mul, hsize] at hx
  have hunit : J.absNorm = 1 := by nlinarith
  have hj : J = ⊤ := Ideal.absNorm_eq_one_iff.mp hunit
  simpa only [hj, Ideal.mul_top] using hJ.symm
theorem principal_of_residue_factor {K : Type*} [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) [P.IsMaximal] (hP : P ≠ ⊥)
    (p : Nat) [Fact p.Prime] (ι : ZMod p →+* ((𝓞 K) ⧸ P))
    (F : Polynomial (ZMod p)) (hirr : Irreducible F)
    (r : (𝓞 K) ⧸ P) (hr : F.eval₂ ι r = 0)
    (z : 𝓞 K) (hz : z ∈ P) (hsize : (Algebra.norm ℤ z).natAbs = p ^ F.natDegree) :
    P = Ideal.span {z} := by
  classical
  let : Fact (Irreducible F) := ⟨hirr⟩
  let : Finite ((𝓞 K) ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp
    (mt Ideal.absNorm_eq_zero_iff.mp hP)
  let f := AdjoinRoot.lift ι r hr
  have hcard : Nat.card (AdjoinRoot F) = p ^ F.natDegree := by
    rw [Nat.card_congr (AdjoinRoot.powerBasisAux hirr.ne_zero).equivFun.toEquiv]
    simp [Nat.card_eq_fintype_card]
  have hlo : p ^ F.natDegree ≤ P.absNorm := by
    rw [← hcard]
    have hj : Nat.card (AdjoinRoot F) ≤ Nat.card ((𝓞 K) ⧸ P) :=
      Nat.card_le_card_of_injective f f.injective
    exact hj
  have hdiv := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).mpr hz)
  rw [Ideal.absNorm_span_singleton, hsize] at hdiv
  have hhi := Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos _) hdiv
  exact ideal_eq_principal_of_witness hz hP (hsize.trans (Nat.le_antisymm hlo hhi))
end MO96892.ClassNumber
end

-- Module CertifiedClassNumber
section
namespace MO96892.ClassNumber
open MO96892.DescentNorm NumberField Ideal
open scoped NumberField nonZeroDivisors
private theorem residueDegree_le (P : Ideal (𝓞 RootAlgebra)) [P.IsMaximal] (hP : P ≠ ⊥)
    (p : ℕ) [Fact p.Prime] (ι : ZMod p →+* ((𝓞 RootAlgebra) ⧸ P))
    (F : Polynomial (ZMod p)) (hirr : Irreducible F) (r : (𝓞 RootAlgebra) ⧸ P)
    (hr : F.eval₂ ι r = 0) : p ^ F.natDegree ≤ P.absNorm := by
  classical
  let : Fact (Irreducible F) := ⟨hirr⟩
  let : Finite ((𝓞 RootAlgebra) ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp
    (mt Ideal.absNorm_eq_zero_iff.mp hP)
  let f := AdjoinRoot.lift ι r hr
  have hcard : Nat.card (AdjoinRoot F) = p ^ F.natDegree := by
    rw [Nat.card_congr (AdjoinRoot.powerBasisAux hirr.ne_zero).equivFun.toEquiv]
    simp [Nat.card_eq_fintype_card]
  rw [← hcard]
  have hj : Nat.card (AdjoinRoot F) ≤ Nat.card ((𝓞 RootAlgebra) ⧸ P) :=
    Nat.card_le_card_of_injective f f.injective
  exact hj
theorem reduced_classNumber : NumberField.classNumber RootAlgebra = 1 := by
  apply reduced_classNumber_of_prime_rows
  intro I hI hsmall
  let P := (I : Ideal (𝓞 RootAlgebra))
  change P.absNorm ≤ 1606 at hsmall
  have hP : P ≠ ⊥ := nonZeroDivisors.ne_zero I.2
  letI : P.IsPrime := hI
  letI : P.IsMaximal := hI.isMaximal hP
  let k := (𝓞 RootAlgebra) ⧸ P
  letI : Field ((𝓞 RootAlgebra) ⧸ P) := Ideal.Quotient.field P
  letI : Finite k := (Ideal.absNorm_ne_zero_iff P).mp (mt Ideal.absNorm_eq_zero_iff.mp hP)
  let p := ringChar k
  have hp : p.Prime := CharP.prime_ringChar k
  letI : Fact p.Prime := ⟨hp⟩
  let ι := ZMod.castHom (dvd_refl p) k
  have hd : p ≤ P.absNorm := by
    have hc : Nat.card (ZMod p) ≤ Nat.card k := Nat.card_le_card_of_injective ι ι.injective
    rw [Nat.card_zmod] at hc
    exact hc
  obtain ⟨⟨p',rs⟩,rfl,hrow⟩ := prime_has_checked_row p hp (hd.trans hsmall)
  obtain ⟨f,hf,hcheck,hroot⟩ := checked_row_has_vanishing_factor p ι (rowRoot p P) rs hrow
    (defining_rowRoot p P)
  have hir := monicFactor_irreducible p f hcheck
  have hbound := residueDegree_le P hP p ι _ hir _ hroot
  rw [monicFactor_degree] at hbound
  simp only [checkFactor,Bool.and_eq_true,decide_eq_true_eq] at hcheck
  have hw := hcheck.2
  cases he : f.gen with
  | none =>
    simp [he] at hw
    omega
  | some z =>
    simp only [he,Bool.and_eq_true,beq_iff_eq] at hw
    have hsize : (Algebra.norm ℤ (integralWitness z)).natAbs =
        p ^ (monicFactor p f.coeff).natDegree := by
      rw [integralNorm_witness,monicFactor_degree]
      exact hw.1
    have hval : listValue (rowRoot p P) (residuePolynomial p z) = 0 := by
      rw [eval_monicFactor] at hroot
      by_cases h13 : p = 13
      · simp only [residuePolynomial,beq_iff_eq,if_pos h13] at hw ⊢
        exact vanishes_of_factorDivides p ι _ _ _ _ _ hw.2 hroot
      · simp only [residuePolynomial,beq_iff_eq,if_neg h13] at hw ⊢
        exact vanishes_of_factorDivides p ι _ _ _ _ _ hw.2 hroot
    have hz := residue_witness_equation p P z
    rw [hval] at hz
    have hscalar : ((if p = 13 then 44 else 13) : k) ≠ 0 := by
      by_cases h13 : p = 13
      · simp only [h13,if_pos]
        have hchar : CharP k 13 := h13 ▸ (inferInstance : CharP k p)
        exact (CharP.cast_eq_zero_iff k 13 44).not.mpr (by decide)
      · simp only [h13,if_false]
        have hi := CharP.cast_eq_zero_iff k p 13
        intro h
        rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp (hi.mp h) with ho|ht
        · exact hp.ne_one ho
        · exact h13 ht
    have hi := principal_of_residue_factor P hP p ι _ hir _ hroot (integralWitness z)
      (Ideal.Quotient.eq_zero_iff_mem.mp ((mul_eq_zero.mp hz).resolve_left hscalar)) hsize
    exact ⟨integralWitness z, hi⟩
end MO96892.ClassNumber
end

-- Module PIDBound
section
namespace MO96892.PIDSelmer
open IsDedekindDomain NumberField SPlaces DescentNorm ClassNumber
open scoped NumberField
theorem supported_square_classes :
    Finite (selmerGroup (K:=RootAlgebra) (S:=allowedPlaces) (n:=2)) ∧
      Nat.card (selmerGroup (K:=RootAlgebra) (S:=allowedPlaces) (n:=2)) ≤ 2^17 := by
  letI : IsPrincipalIdealRing (𝓞 RootAlgebra) := NumberField.classNumber_eq_one_iff.mp reduced_classNumber
  exact prime_parity_count RootAlgebra allowedPlaces allowedPlaces_finite allowedPlaces_ncard
    (empty_bound RootAlgebra reduced_finrank empty_represented_by_unit)
end MO96892.PIDSelmer
end

-- Module FinalProof
section
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_96892.main) :=
  MO96892.Descent.disproof_of_torsion_and_ambient_bound
    MO96892.Doubling.actual_curve_torsion_free
    MO96892.PIDSelmer.supported_square_classes.1
    MO96892.PIDSelmer.supported_square_classes.2
end
