import OMAStatements.S_mo_247865

/- Crux. For every universe u, scheme X of level u, open U of X,
resolution E of U, affine W in U and a in E.group 0 W with E.aug W a = 1,
there exist a resolution F of W.val and a refinement g from F to E along
W.val ≤ U such that for every n : ℕ, every affine T in W.val and every
b in F.group (n + 1) T, g.app (n + 1) T b = 0. -/

open AlgebraicGeometry CategoryTheory OMA.S_mo_247865

universe u

namespace LocalMotivic

variable {X : Scheme.{u}} {U : X.Opens}

private def term : ℕ → AddCommGrpCat.{u}
  | 0 => AddCommGrpCat.of (ULift.{u} ℤ)
  | _ + 1 => AddCommGrpCat.of PUnit.{u+1}

private def lower : ULift.{u} ℤ →+ ℤ where
  toFun := ULift.down
  map_zero' := rfl
  map_add' _ _ := rfl

-- On the chosen affine neighborhood the constant integers resolve themselves.
private def integers (W : Affines U) : Resolution W.val where
  group n _ := term n
  res := fun _ {_ _} _ => AddMonoidHom.id _
  res_id _ _ _ := rfl
  res_comp := by intros; rfl
  diff _ _ := 0
  natural_diff := by intros; rfl
  square _ _ _ := rfl
  aug _ := lower
  natural_aug := by intros; rfl
  aug_diff _ _ := rfl
  locally_onto x hx m := ⟨⟨W.val, le_rfl, W.property.2⟩, hx, ULift.up m, rfl⟩
  exact_aug T a ha x hx := by
    refine ⟨T, le_rfl, hx, 0, ?_⟩
    change (0 : ULift.{u} ℤ) = a
    exact ULift.down_injective ha.symm
  exact_diff n T a _ x hx := by
    refine ⟨T, le_rfl, hx, 0, ?_⟩
    change (0 : PUnit.{u+1}) = a
    exact Subsingleton.elim _ _

-- A lift of one gives compatible lifts of all integers on smaller opens.
private theorem localRefinement (E : Resolution U) (W : Affines U)
    (a : E.group 0 W) (ha : E.aug W a = 1) :
    ∃ (F : Resolution W.val) (g : Refinement W.property.1 F E),
      ∀ n T (b : F.group (n + 1) T), g.app (n + 1) T b = 0 := by
  let h := W.property.1
  let incl (T : Affines W.val) : inside h T ≤ W := T.property.1
  let lift : ∀ n T, (integers W).group n T →+ E.group n (inside h T)
    | 0, T => (zmultiplesHom _ (E.res 0 (incl T) a)).comp lower
    | _ + 1, _ => 0
  refine ⟨integers W, { app := lift, natural := ?_, chain := ?_, augmented := ?_ }, ?_⟩
  · intro n T S k b
    cases n with
    | zero =>
      change lower b • E.res 0 (incl S) a =
        E.res 0 (show inside h S ≤ inside h T from k) (lower b • E.res 0 (incl T) a)
      rw [map_zsmul, E.res_comp]
    | succ n =>
      change 0 = E.res _ _ 0
      exact (map_zero _).symm
  · intro n T b
    change E.diff n (inside h T) 0 = lift n T 0
    rw [map_zero, map_zero]
  · intro T b
    change E.aug (inside h T) (lower b • E.res 0 (incl T) a) = lower b
    rw [map_zsmul, E.natural_aug, ha]
    simp
  · intro n T b
    rfl

private noncomputable def zeroMap (E : Resolution U) (r s : ℕ) : GradedMap E r s 1 where
  app _ _ := 0
  natural := by intros; simp [restriction]

theorem vanishes (X : Scheme.{u}) (r s : ℕ) (hs : s < r) :
    MotivicSheafVanishes X r s := by
  intro U z x hx
  obtain ⟨W, hxW, a, ha⟩ := z.E.locally_onto x hx 1
  obtain ⟨F, g, hg⟩ := localRefinement z.E W a ha
  refine ⟨W.val, W.property.1, hxW, F, g, zeroMap F r s, ?_, ?_⟩
  · intro T b p
    have hp := p.nonneg
    omega
  · intro n T b p
    rw [hg, map_zero]
    simp [zeroMap, boundary]
    rfl

end LocalMotivic

theorem OMA.solution : type_of% @OMA.S_mo_247865.main := by
  intro k _ X _ π _ _ _ r s hs
  exact LocalMotivic.vanishes X r s hs
