import OMAStatements.S_mo_254892
import Mathlib.Algebra.SkewMonoidAlgebra.Basic

namespace OMA.P_mo_254892

open SkewMonoidAlgebra

noncomputable section

private lemma single_one_mul_single {A G : Type} [Ring A] [Group G] [MulSemiringAction G A]
    (a : A) (g : G) :
    single (1 : G) a * single g (1 : A) = single g a := by
  rw [single_mul_single, one_mul, one_smul, mul_one]

private lemma single_mul_single_one {A G : Type} [Ring A] [Group G] [MulSemiringAction G A]
    (g : G) (a : A) :
    single g (1 : A) * single (1 : G) a = single g (g • a) := by
  rw [single_mul_single, mul_one, one_mul]

private lemma induction_linear {A G : Type} [Ring A] {P : SkewMonoidAlgebra A G → Prop}
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsingle : ∀ g a, P (single g a)) (f : SkewMonoidAlgebra A G) : P f := by
  rcases f with ⟨f⟩
  induction f using Finsupp.induction_linear with
  | zero => exact h0
  | add x y hx hy =>
    rw [ofCoeff_add]
    exact hadd ⟨x⟩ ⟨y⟩ hx hy
  | single g a => exact hsingle g a

private def toPair {A G M : Type} [Ring A] [Group G] [MulSemiringAction G A] [AddCommGroup M]
    (mod : Module (SkewMonoidAlgebra A G) M) :
    { p : Module A M × DistribMulAction G M //
      ∀ (g : G) (a : A) (m : M),
        @HSMul.hSMul G M M (@instHSMul _ _ p.2.toSMul) g
          (@HSMul.hSMul A M M (@instHSMul _ _ p.1.toSMul) a m) =
        @HSMul.hSMul A M M (@instHSMul _ _ p.1.toSMul) (g • a)
          (@HSMul.hSMul G M M (@instHSMul _ _ p.2.toSMul) g m) } := by
  letI : Module (SkewMonoidAlgebra A G) M := mod
  let modA : Module A M := Module.compHom M (singleOneRingHom (k := A) (G := G))
  let actG : DistribMulAction G M :=
    { smul := fun g m => single g (1 : A) • m
      one_smul := fun m => by
        change single (1 : G) (1 : A) • m = m
        rw [← one_def, one_smul]
      mul_smul := fun g h m => by
        change single (g * h) (1 : A) • m = single g (1 : A) • (single h (1 : A) • m)
        rw [← mul_smul, single_mul_single, smul_one, mul_one]
      smul_zero := fun g => smul_zero (single g (1 : A))
      smul_add := fun g m₁ m₂ => smul_add (single g (1 : A)) m₁ m₂ }
  refine ⟨(modA, actG), ?_⟩
  intro g a m
  change single g (1 : A) • (single (1 : G) a • m) = single (1 : G) (g • a) • (single g (1 : A) • m)
  rw [← mul_smul, ← mul_smul, single_mul_single_one, single_one_mul_single]

private def ofPair {A G M : Type} [Ring A] [Group G] [MulSemiringAction G A] [AddCommGroup M]
    (p : { p : Module A M × DistribMulAction G M //
      ∀ (g : G) (a : A) (m : M),
        @HSMul.hSMul G M M (@instHSMul _ _ p.2.toSMul) g
          (@HSMul.hSMul A M M (@instHSMul _ _ p.1.toSMul) a m) =
        @HSMul.hSMul A M M (@instHSMul _ _ p.1.toSMul) (g • a)
          (@HSMul.hSMul G M M (@instHSMul _ _ p.2.toSMul) g m) }) :
    Module (SkewMonoidAlgebra A G) M := by
  classical
  letI : Module A M := p.1.1
  letI : DistribMulAction G M := p.1.2
  have hcompat : ∀ (g : G) (a : A) (m : M), g • (a • m) = (g • a) • (g • m) := p.2
  let smulFn : SkewMonoidAlgebra A G → M → M := fun f m => f.sum (fun g a => a • (g • m))
  have hzero : ∀ m : M, smulFn 0 m = 0 := fun m => by
    simp [smulFn]
  have hsingle : ∀ (g : G) (a : A) (m : M), smulFn (single g a) m = a • (g • m) := fun g a m => by
    simp only [smulFn]
    exact sum_single_index (by simp)
  have hadd : ∀ (f₁ f₂ : SkewMonoidAlgebra A G) (m : M),
      smulFn (f₁ + f₂) m = smulFn f₁ m + smulFn f₂ m := fun f₁ f₂ m => by
    simp only [smulFn]
    exact sum_add_index (fun _ _ => by simp) (fun _ _ _ _ => by rw [add_smul])
  have hsmul_zero : ∀ f : SkewMonoidAlgebra A G, smulFn f 0 = 0 := fun f => by
    simp [smulFn, SkewMonoidAlgebra.sum]
  have hsmul_add : ∀ (f : SkewMonoidAlgebra A G) (m₁ m₂ : M),
      smulFn f (m₁ + m₂) = smulFn f m₁ + smulFn f m₂ := fun f m₁ m₂ => by
    simp [smulFn, SkewMonoidAlgebra.sum]
  have hmul : ∀ (f₁ f₂ : SkewMonoidAlgebra A G) (m : M),
      smulFn (f₁ * f₂) m = smulFn f₁ (smulFn f₂ m) := by
    intro f₁
    induction f₁ using induction_linear with
    | h0 =>
      intro f₂ m
      rw [zero_mul, hzero, hzero]
    | hadd x y hx hy =>
      intro f₂ m
      rw [add_mul, hadd, hadd, hx, hy]
    | hsingle g₁ a₁ =>
      intro f₂
      induction f₂ using induction_linear with
      | h0 =>
        intro m
        rw [mul_zero, hzero, hsmul_zero]
      | hadd x y hx hy =>
        intro m
        rw [mul_add, hadd, hadd, hsmul_add, hx, hy]
      | hsingle g₂ a₂ =>
        intro m
        rw [single_mul_single, hsingle, hsingle, hsingle, mul_smul, mul_smul, ← hcompat]
  exact
    { smul := smulFn
      one_smul := fun m => by
        change smulFn 1 m = m
        rw [one_def, hsingle, one_smul, one_smul]
      mul_smul := hmul
      smul_zero := hsmul_zero
      smul_add := hsmul_add
      add_smul := hadd
      zero_smul := hzero }

end

end OMA.P_mo_254892

theorem OMA.solution : type_of% @OMA.S_mo_254892.main := by
  classical
  intro A G M _ _ _ _
  refine ⟨fun a b g h => SkewMonoidAlgebra.single_mul_single, ⟨?_⟩⟩
  refine
    { toFun := OMA.P_mo_254892.toPair
      invFun := OMA.P_mo_254892.ofPair
      left_inv := ?_
      right_inv := ?_ }
  · intro mod
    let _ : Module (SkewMonoidAlgebra A G) M := mod
    ext f m
    change (f.sum (fun g a => SkewMonoidAlgebra.single (1 : G) a •
      (SkewMonoidAlgebra.single g (1 : A) • m))) = f • m
    induction f using OMA.P_mo_254892.induction_linear with
    | h0 => simp
    | hadd x y hx hy =>
      rw [SkewMonoidAlgebra.sum_add_index (fun _ _ => by simp)
        (fun _ _ _ _ => by rw [SkewMonoidAlgebra.single_add, add_smul])]
      rw [hx, hy, add_smul]
    | hsingle g a =>
      rw [SkewMonoidAlgebra.sum_single_index (by simp)]
      rw [← mul_smul, OMA.P_mo_254892.single_one_mul_single]
  · rintro ⟨⟨modA, actG⟩, hcompat⟩
    apply Subtype.ext
    apply Prod.ext
    · ext a m
      change (SkewMonoidAlgebra.single (1 : G) a).sum
        (fun g b => @HSMul.hSMul A M M (@instHSMul _ _ modA.toSMul) b
          (@HSMul.hSMul G M M (@instHSMul _ _ actG.toSMul) g m)) =
        @HSMul.hSMul A M M (@instHSMul _ _ modA.toSMul) a m
      let _ : Module A M := modA
      let _ : DistribMulAction G M := actG
      rw [SkewMonoidAlgebra.sum_single_index (by simp), one_smul]
    · ext g m
      change (SkewMonoidAlgebra.single g (1 : A)).sum
        (fun h b => @HSMul.hSMul A M M (@instHSMul _ _ modA.toSMul) b
          (@HSMul.hSMul G M M (@instHSMul _ _ actG.toSMul) h m)) =
        @HSMul.hSMul G M M (@instHSMul _ _ actG.toSMul) g m
      let _ : Module A M := modA
      let _ : DistribMulAction G M := actG
      rw [SkewMonoidAlgebra.sum_single_index (by simp), one_smul]
