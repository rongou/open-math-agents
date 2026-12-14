import OMAStatements.S_mo_293725

namespace OMA.P_mo_293725

open OMA.S_mo_293725

/-! ## Abelian Group Helpers -/

private theorem ab_add_right_neg (A : AbGroup) (a : A.Carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [A.add_zero] at h
  exact h

private theorem ab_add_left_comm (A : AbGroup) (a b c : A.Carrier) :
    A.add a (A.add b c) = A.add b (A.add a c) := by
  rw [← A.add_assoc, A.add_comm a b, A.add_assoc]

private theorem ab_neg_eq_of_add_eq_zero (A : AbGroup) {a b : A.Carrier}
    (h : A.add a b = A.zero) : A.neg a = b := by
  have h1 : A.add (A.neg a) (A.add a b) = A.add (A.neg a) A.zero := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, A.add_zero] at h1
  exact h1.symm

private theorem ab_neg_neg (A : AbGroup) (a : A.Carrier) : A.neg (A.neg a) = a :=
  ab_neg_eq_of_add_eq_zero A (A.add_left_neg a)

private theorem ab_neg_add (A : AbGroup) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply ab_neg_eq_of_add_eq_zero
  rw [A.add_assoc, ab_add_left_comm A b (A.neg a) (A.neg b),
      ← A.add_assoc, ab_add_right_neg, A.zero_add, ab_add_right_neg]

private theorem ab_sub_add_sub (A : AbGroup) (a b c : A.Carrier) :
    A.add (A.add a (A.neg b)) (A.add b (A.neg c)) = A.add a (A.neg c) := by
  rw [A.add_assoc, ← A.add_assoc (A.neg b), A.add_left_neg, A.zero_add]

private theorem ab_sub_neg_swap (A : AbGroup) (a b : A.Carrier) :
    A.neg (A.add a (A.neg b)) = A.add b (A.neg a) := by
  rw [ab_neg_add, ab_neg_neg, A.add_comm]

private theorem ab_add_sub_cancel (A : AbGroup) (a b : A.Carrier) :
    A.add (A.add a (A.neg b)) b = a := by
  rw [A.add_assoc, A.add_left_neg, A.add_zero]

private theorem ab_sub_add_cancel (A : AbGroup) (a b : A.Carrier) :
    A.add (A.add a b) (A.neg b) = a := by
  rw [A.add_assoc, ab_add_right_neg, A.add_zero]

private theorem ab_four_add (A : AbGroup) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ab_add_left_comm A b c d, ← A.add_assoc]

/-! ## Filtration Monotonicity and Subgroup Properties of `ZCycle`, `BBdry`, `DDenom` -/

private theorem filt_mono_nat {C : ChainComplex} (F : Filtration C) (k : Int) :
    ∀ (n : Nat) {x : C.obj.Carrier}, (F.level k).mem x → (F.level (k + (n : Int))).mem x
  | 0, x, hx => by
    have h : k + (0 : Nat) = k := by omega
    rw [h]; exact hx
  | n + 1, x, hx => by
    have h : k + ((n + 1 : Nat) : Int) = (k + (n : Int)) + 1 := by omega
    rw [h]
    exact F.mono _ _ (filt_mono_nat F k n hx)

private theorem filt_mono_le {C : ChainComplex} (F : Filtration C) {k₁ k₂ : Int}
    (hle : k₁ ≤ k₂) {x : C.obj.Carrier} (hx : (F.level k₁).mem x) : (F.level k₂).mem x := by
  have h := filt_mono_nat F k₁ (k₂ - k₁).toNat hx
  have heq : k₁ + ((k₂ - k₁).toNat : Int) = k₂ := by omega
  rw [heq] at h
  exact h

private theorem zCycle_zero {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int) :
    ZCycle F r p C.obj.zero :=
  ⟨(F.level p).zero_mem, by rw [C.d.map_zero]; exact (F.level (p - (r : Int))).zero_mem⟩

private theorem zCycle_add {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int)
    {x y : C.obj.Carrier} (hx : ZCycle F r p x) (hy : ZCycle F r p y) :
    ZCycle F r p (C.obj.add x y) :=
  ⟨(F.level p).add_mem hx.1 hy.1,
    by rw [C.d.map_add]; exact (F.level (p - (r : Int))).add_mem hx.2 hy.2⟩

private theorem zCycle_neg {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int)
    {x : C.obj.Carrier} (hx : ZCycle F r p x) : ZCycle F r p (C.obj.neg x) :=
  ⟨(F.level p).neg_mem hx.1,
    by rw [C.d.map_neg]; exact (F.level (p - (r : Int))).neg_mem hx.2⟩

private theorem bBdry_zero {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int) :
    BBdry F r p C.obj.zero :=
  ⟨(F.level p).zero_mem, ⟨C.obj.zero, (F.level (p + (r : Int) - 1)).zero_mem, C.d.map_zero⟩⟩

private theorem bBdry_add {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int)
    {x y : C.obj.Carrier} (hx : BBdry F r p x) (hy : BBdry F r p y) :
    BBdry F r p (C.obj.add x y) := by
  rcases hx with ⟨hxF, wx, hwx, rfl⟩
  rcases hy with ⟨hyF, wy, hwy, rfl⟩
  exact ⟨(F.level p).add_mem hxF hyF,
    ⟨C.obj.add wx wy, (F.level (p + (r : Int) - 1)).add_mem hwx hwy, C.d.map_add wx wy⟩⟩

private theorem bBdry_neg {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int)
    {x : C.obj.Carrier} (hx : BBdry F r p x) : BBdry F r p (C.obj.neg x) := by
  rcases hx with ⟨hxF, wx, hwx, rfl⟩
  exact ⟨(F.level p).neg_mem hxF,
    ⟨C.obj.neg wx, (F.level (p + (r : Int) - 1)).neg_mem hwx, C.d.map_neg wx⟩⟩

private theorem dDenom_zero {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int) :
    DDenom F r p C.obj.zero :=
  ⟨C.obj.zero, C.obj.zero, zCycle_zero F (r - 1) (p - 1), bBdry_zero F r p,
    (C.obj.zero_add C.obj.zero).symm⟩

private theorem dDenom_add {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int)
    {x y : C.obj.Carrier} (hx : DDenom F r p x) (hy : DDenom F r p y) :
    DDenom F r p (C.obj.add x y) := by
  rcases hx with ⟨u1, v1, hu1, hv1, rfl⟩
  rcases hy with ⟨u2, v2, hu2, hv2, rfl⟩
  exact ⟨C.obj.add u1 u2, C.obj.add v1 v2,
    zCycle_add F (r - 1) (p - 1) hu1 hu2,
    bBdry_add F r p hv1 hv2,
    ab_four_add C.obj u1 v1 u2 v2⟩

private theorem dDenom_neg {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int)
    {x : C.obj.Carrier} (hx : DDenom F r p x) : DDenom F r p (C.obj.neg x) := by
  rcases hx with ⟨u, v, hu, hv, rfl⟩
  exact ⟨C.obj.neg u, C.obj.neg v,
    zCycle_neg F (r - 1) (p - 1) hu,
    bBdry_neg F r p hv,
    ab_neg_add C.obj u v⟩

private theorem pageRel_refl {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int)
    (x : { x // ZCycle F r p x }) : PageRel F r p x x := by
  show DDenom F r p (C.obj.add x.1 (C.obj.neg x.1))
  rw [ab_add_right_neg]
  exact dDenom_zero F r p

private theorem pageRel_symm {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int)
    {x y : { x // ZCycle F r p x }} (h : PageRel F r p x y) : PageRel F r p y x := by
  show DDenom F r p (C.obj.add y.1 (C.obj.neg x.1))
  rw [← ab_sub_neg_swap C.obj x.1 y.1]
  exact dDenom_neg F r p h

private theorem pageRel_trans {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int)
    {x y z : { x // ZCycle F r p x }} (h1 : PageRel F r p x y) (h2 : PageRel F r p y z) :
    PageRel F r p x z := by
  show DDenom F r p (C.obj.add x.1 (C.obj.neg z.1))
  rw [← ab_sub_add_sub C.obj x.1 y.1 z.1]
  exact dDenom_add F r p h1 h2

private theorem pageRel_of_mk_eq {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int)
    {x y : { x // ZCycle F r p x }}
    (h : (Quot.mk (PageRel F r p) x : PageElem F r p) = Quot.mk (PageRel F r p) y) :
    PageRel F r p x y := by
  let P : PageElem F r p → Prop :=
    Quot.lift (fun z => PageRel F r p x z)
      (fun a b hab => propext
        ⟨fun hxa => pageRel_trans F r p hxa hab,
         fun hxb => pageRel_trans F r p hxb (pageRel_symm F r p hab)⟩)
  have hP : P (Quot.mk _ x) = P (Quot.mk _ y) := congrArg P h
  exact hP.mp (pageRel_refl F r p x)

/-! ## Part 1: Page Differential `d_r`, `d_r² = 0`, and Canonical Bijection `E_p^{r+1} → H(E_p^r, d_r)` -/

private theorem pageDiff_respects {C : ChainComplex} (F : Filtration C) (r : Nat) (hr : 1 ≤ r)
    (p : Int) {x y : { x // ZCycle F r p x }} (h : PageRel F r p x y) :
    PageRel F r (p - (r : Int)) (pageDiffRep F r p x) (pageDiffRep F r p y) := by
  rcases h with ⟨u, v, hu, hv, huv⟩
  rcases hv with ⟨_, w, _, rfl⟩
  have hdiff : C.obj.add (C.d.toFun x.1) (C.obj.neg (C.d.toFun y.1)) = C.d.toFun u := by
    rw [← C.d.map_neg, ← C.d.map_add, huv, C.d.map_add, C.d_sq, C.obj.add_zero]
  show DDenom F r (p - (r : Int)) (C.obj.add (C.d.toFun x.1) (C.obj.neg (C.d.toFun y.1)))
  rw [hdiff]
  refine ⟨C.obj.zero, C.d.toFun u, zCycle_zero F (r - 1) (p - (r : Int) - 1), ?_, (C.obj.zero_add _).symm⟩
  have hsub : p - 1 - ((r - 1 : Nat) : Int) = p - (r : Int) := by omega
  have hdu : (F.level (p - (r : Int))).mem (C.d.toFun u) := by
    rw [← hsub]; exact hu.2
  have hidx : p - (r : Int) + (r : Int) - 1 = p - 1 := by omega
  exact ⟨hdu, ⟨u, by rw [hidx]; exact hu.1, rfl⟩⟩

private def pageDiff {C : ChainComplex} (F : Filtration C) (r : Nat) (hr : 1 ≤ r) (p : Int) :
    PageElem F r p → PageElem F r (p - (r : Int)) :=
  Quot.lift (fun x => Quot.mk _ (pageDiffRep F r p x))
    (fun _ _ h => Quot.sound (pageDiff_respects F r hr p h))

private theorem pageDiff_sq {C : ChainComplex} (F : Filtration C) (r : Nat) (hr : 1 ≤ r) (p : Int)
    (c : PageElem F r p) :
    pageDiff F r hr (p - (r : Int)) (pageDiff F r hr p c) =
      pageZero F r (p - (r : Int) - (r : Int)) := by
  refine Quot.inductionOn c (fun x => ?_)
  apply Quot.sound
  show DDenom F r (p - (r : Int) - (r : Int)) (C.obj.add (C.d.toFun (C.d.toFun x.1)) (C.obj.neg C.obj.zero))
  rw [C.d_sq, ab_neg_zero, C.obj.add_zero]
  exact dDenom_zero F r _

private theorem pageHomolRel_refl {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int)
    (c : { c : PageElem F r p // IsPageCycle F r p c }) : PageHomolRel F r p c c := by
  rcases c.2 with ⟨x, hx, _⟩
  refine ⟨x, x, ⟨C.obj.zero, zCycle_zero F r (p + (r : Int))⟩, hx, hx, ?_⟩
  rw [ab_add_right_neg, C.d.map_zero, ab_neg_zero, C.obj.add_zero]
  exact dDenom_zero F r p

private theorem pageHomolRel_symm {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int)
    {c₁ c₂ : { c : PageElem F r p // IsPageCycle F r p c }}
    (h : PageHomolRel F r p c₁ c₂) : PageHomolRel F r p c₂ c₁ := by
  rcases h with ⟨x₁, x₂, a, hx₁, hx₂, hd⟩
  refine ⟨x₂, x₁, zCycleNeg F r (p + (r : Int)) a, hx₂, hx₁, ?_⟩
  have heq : C.obj.add (C.obj.add x₂.1 (C.obj.neg x₁.1)) (C.obj.neg (C.d.toFun (C.obj.neg a.1))) =
      C.obj.neg (C.obj.add (C.obj.add x₁.1 (C.obj.neg x₂.1)) (C.obj.neg (C.d.toFun a.1))) := by
    rw [ab_neg_add, ab_sub_neg_swap, C.d.map_neg]
  dsimp only [zCycleNeg]
  rw [heq]
  exact dDenom_neg F r p hd

private theorem pageHomolRel_trans {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int)
    {c₁ c₂ c₃ : { c : PageElem F r p // IsPageCycle F r p c }}
    (h1 : PageHomolRel F r p c₁ c₂) (h2 : PageHomolRel F r p c₂ c₃) :
    PageHomolRel F r p c₁ c₃ := by
  rcases h1 with ⟨x₁, x₂, a₁, hx₁, hx₂, hd1⟩
  rcases h2 with ⟨x₂', x₃, a₂, hx₂', hx₃, hd2⟩
  have hmid : PageRel F r p x₂ x₂' := pageRel_of_mk_eq F r p (hx₂.trans hx₂'.symm)
  refine ⟨x₁, x₃, zCycleAdd F r (p + (r : Int)) a₁ a₂, hx₁, hx₃, ?_⟩
  have hsum := dDenom_add F r p (dDenom_add F r p hd1 hmid) hd2
  have heq : C.obj.add (C.obj.add (C.obj.add (C.obj.add x₁.1 (C.obj.neg x₂.1)) (C.obj.neg (C.d.toFun a₁.1)))
        (C.obj.add x₂.1 (C.obj.neg x₂'.1)))
      (C.obj.add (C.obj.add x₂'.1 (C.obj.neg x₃.1)) (C.obj.neg (C.d.toFun a₂.1))) =
      C.obj.add (C.obj.add x₁.1 (C.obj.neg x₃.1)) (C.obj.neg (C.d.toFun (C.obj.add a₁.1 a₂.1))) := by
    rw [C.d.map_add, ab_neg_add]
    -- group the x terms and the da terms
    have hA : C.obj.add (C.obj.add (C.obj.add x₁.1 (C.obj.neg x₂.1)) (C.obj.neg (C.d.toFun a₁.1)))
        (C.obj.add x₂.1 (C.obj.neg x₂'.1)) =
        C.obj.add (C.obj.add x₁.1 (C.obj.neg x₂'.1)) (C.obj.neg (C.d.toFun a₁.1)) := by
      rw [C.obj.add_assoc, C.obj.add_comm (C.obj.neg (C.d.toFun a₁.1)),
          ← C.obj.add_assoc, ab_sub_add_sub]
    rw [hA, ab_four_add C.obj, ab_sub_add_sub]
  dsimp only [zCycleAdd]
  rw [← heq]
  exact hsum

private theorem pageHomolRel_of_mk_eq {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int)
    {c₁ c₂ : { c : PageElem F r p // IsPageCycle F r p c }}
    (h : (Quot.mk (PageHomolRel F r p) c₁ : PageHomology F r p) = Quot.mk (PageHomolRel F r p) c₂) :
    PageHomolRel F r p c₁ c₂ := by
  let P : PageHomology F r p → Prop :=
    Quot.lift (fun z => PageHomolRel F r p c₁ z)
      (fun a b hab => propext
        ⟨fun h1a => pageHomolRel_trans F r p h1a hab,
         fun h1b => pageHomolRel_trans F r p h1b (pageHomolRel_symm F r p hab)⟩)
  have hP : P (Quot.mk _ c₁) = P (Quot.mk _ c₂) := congrArg P h
  exact hP.mp (pageHomolRel_refl F r p c₁)

private theorem zCycleSucc_isPageCycle {C : ChainComplex} (F : Filtration C) (r : Nat) (p : Int)
    (y : { y // ZCycle F (r + 1) p y }) :
    IsPageCycle F r p (Quot.mk _ (zCycleSuccToCurr F r p y)) := by
  refine ⟨zCycleSuccToCurr F r p y, rfl, ?_⟩
  refine ⟨C.d.toFun y.1, C.obj.zero, ?_, bBdry_zero F r (p - (r : Int)), (C.obj.add_zero _).symm⟩
  have hidx : p - (r : Int) - 1 = p - ((r + 1 : Nat) : Int) := by omega
  exact ⟨by rw [hidx]; exact y.2.2,
    by rw [C.d_sq]; exact (F.level _).zero_mem⟩

private theorem pageMap_respects {C : ChainComplex} (F : Filtration C) (r : Nat) (hr : 1 ≤ r)
    (p : Int) {y₁ y₂ : { y // ZCycle F (r + 1) p y }} (h : PageRel F (r + 1) p y₁ y₂) :
    PageHomolRel F r p
      ⟨Quot.mk _ (zCycleSuccToCurr F r p y₁), zCycleSucc_isPageCycle F r p y₁⟩
      ⟨Quot.mk _ (zCycleSuccToCurr F r p y₂), zCycleSucc_isPageCycle F r p y₂⟩ := by
  rcases h with ⟨u, v, hu, hv, huv⟩
  rcases hv with ⟨hvF, w, hwF, rfl⟩
  have hw_idx : p + ((r + 1 : Nat) : Int) - 1 = p + (r : Int) := by omega
  have hwF' : (F.level (p + (r : Int))).mem w := by rw [← hw_idx]; exact hwF
  have hdw_idx : p + (r : Int) - (r : Int) = p := by omega
  have hwZ : ZCycle F r (p + (r : Int)) w := ⟨hwF', by rw [hdw_idx]; exact hvF⟩
  refine ⟨zCycleSuccToCurr F r p y₁, zCycleSuccToCurr F r p y₂, ⟨w, hwZ⟩, rfl, rfl, ?_⟩
  have heq : C.obj.add (C.obj.add y₁.1 (C.obj.neg y₂.1)) (C.obj.neg (C.d.toFun w)) = u := by
    rw [huv, ab_sub_add_cancel]
  dsimp only [zCycleSuccToCurr]
  rw [heq]
  refine ⟨u, C.obj.zero, ?_, bBdry_zero F r p, (C.obj.add_zero u).symm⟩
  have hle : p - 1 - ((r : Nat) : Int) ≤ p - 1 - ((r - 1 : Nat) : Int) := by omega
  exact ⟨hu.1, filt_mono_le F hle hu.2⟩

private def pageMap {C : ChainComplex} (F : Filtration C) (r : Nat) (hr : 1 ≤ r) (p : Int) :
    PageElem F (r + 1) p → PageHomology F r p :=
  Quot.lift
    (fun y => Quot.mk _ ⟨Quot.mk _ (zCycleSuccToCurr F r p y), zCycleSucc_isPageCycle F r p y⟩)
    (fun _ _ h => Quot.sound (pageMap_respects F r hr p h))

private theorem pageMap_injective {C : ChainComplex} (F : Filtration C) (r : Nat) (hr : 1 ≤ r)
    (p : Int) : Function.Injective (pageMap F r hr p) := by
  intro c₁ c₂
  refine Quot.inductionOn c₁ (fun y₁ => ?_)
  refine Quot.inductionOn c₂ (fun y₂ h => ?_)
  have hrel := pageHomolRel_of_mk_eq F r p h
  rcases hrel with ⟨x₁, x₂, a, hx₁, hx₂, hd⟩
  have h1 : PageRel F r p (zCycleSuccToCurr F r p y₁) x₁ := pageRel_of_mk_eq F r p hx₁.symm
  have h2 : PageRel F r p x₂ (zCycleSuccToCurr F r p y₂) := pageRel_of_mk_eq F r p hx₂
  have hcomb : DDenom F r p (C.obj.add (C.obj.add y₁.1 (C.obj.neg y₂.1)) (C.obj.neg (C.d.toFun a.1))) := by
    have hsum := dDenom_add F r p (dDenom_add F r p h1 hd) h2
    have heq : C.obj.add (C.obj.add (C.obj.add y₁.1 (C.obj.neg x₁.1))
          (C.obj.add (C.obj.add x₁.1 (C.obj.neg x₂.1)) (C.obj.neg (C.d.toFun a.1))))
        (C.obj.add x₂.1 (C.obj.neg y₂.1)) =
        C.obj.add (C.obj.add y₁.1 (C.obj.neg y₂.1)) (C.obj.neg (C.d.toFun a.1)) := by
      have hA : C.obj.add (C.obj.add y₁.1 (C.obj.neg x₁.1))
          (C.obj.add (C.obj.add x₁.1 (C.obj.neg x₂.1)) (C.obj.neg (C.d.toFun a.1))) =
          C.obj.add (C.obj.add y₁.1 (C.obj.neg x₂.1)) (C.obj.neg (C.d.toFun a.1)) := by
        rw [← C.obj.add_assoc, ab_sub_add_sub]
      rw [hA, C.obj.add_assoc, C.obj.add_comm (C.obj.neg (C.d.toFun a.1)),
          ← C.obj.add_assoc, ab_sub_add_sub]
    rw [← heq]
    exact hsum
  rcases hcomb with ⟨u, v, hu, hv, huv⟩
  rcases hv with ⟨hvF, w, hwF, rfl⟩
  have hy_eq : C.obj.add y₁.1 (C.obj.neg y₂.1) = C.obj.add u (C.d.toFun (C.obj.add a.1 w)) := by
    have hadd := congrArg (fun t => C.obj.add t (C.d.toFun a.1)) huv
    rw [ab_add_sub_cancel] at hadd
    rw [hadd, C.obj.add_assoc, C.obj.add_comm (C.d.toFun w), C.d.map_add]
  apply Quot.sound
  refine ⟨u, C.d.toFun (C.obj.add a.1 w), ?_, ?_, hy_eq⟩
  · -- u ∈ ZCycle F r (p - 1)
    have hdu : C.d.toFun u = C.obj.add (C.d.toFun y₁.1) (C.obj.neg (C.d.toFun y₂.1)) := by
      have h' := congrArg C.d.toFun hy_eq
      rw [C.d.map_add, C.d.map_neg, C.d.map_add, C.d_sq, C.obj.add_zero] at h'
      exact h'.symm
    have hidx : p - 1 - ((r + 1 - 1 : Nat) : Int) = p - ((r + 1 : Nat) : Int) := by omega
    exact ⟨hu.1, by rw [hdu, hidx]; exact (F.level _).add_mem y₁.2.2 ((F.level _).neg_mem y₂.2.2)⟩
  · -- d(a + w) ∈ BBdry F (r + 1) p
    have hdw_eq : C.d.toFun (C.obj.add a.1 w) = C.obj.add (C.obj.add y₁.1 (C.obj.neg y₂.1)) (C.obj.neg u) := by
      rw [hy_eq, C.obj.add_comm u, ab_sub_add_cancel]
    have huFp : (F.level p).mem u := filt_mono_le F (by omega) hu.1
    have hmemFp : (F.level p).mem (C.d.toFun (C.obj.add a.1 w)) := by
      rw [hdw_eq]
      exact (F.level p).add_mem ((F.level p).add_mem y₁.2.1 ((F.level p).neg_mem y₂.2.1)) ((F.level p).neg_mem huFp)
    have hidx : p + ((r + 1 : Nat) : Int) - 1 = p + (r : Int) := by omega
    have hwF' : (F.level (p + (r : Int))).mem w := filt_mono_le F (by omega) hwF
    exact ⟨hmemFp, ⟨C.obj.add a.1 w, by rw [hidx]; exact (F.level _).add_mem a.2.1 hwF', rfl⟩⟩

private theorem pageMap_surjective {C : ChainComplex} (F : Filtration C) (r : Nat) (hr : 1 ≤ r)
    (p : Int) : Function.Surjective (pageMap F r hr p) := by
  intro h
  refine Quot.inductionOn h (fun ⟨c, hc⟩ => ?_)
  rcases hc with ⟨x, rfl, hdx⟩
  rcases hdx with ⟨u, v, hu, hv, hdx_eq⟩
  rcases hv with ⟨hvF, w, hwF, rfl⟩
  have hw_idx : p - (r : Int) + (r : Int) - 1 = p - 1 := by omega
  have hwF' : (F.level (p - 1)).mem w := by rw [← hw_idx]; exact hwF
  have hwFp : (F.level p).mem w := filt_mono_le F (by omega) hwF'
  have hx'_mem : ZCycle F (r + 1) p (C.obj.add x.1 (C.obj.neg w)) := by
    refine ⟨(F.level p).add_mem x.2.1 ((F.level p).neg_mem hwFp), ?_⟩
    have hdx' : C.d.toFun (C.obj.add x.1 (C.obj.neg w)) = u := by
      rw [C.d.map_add, C.d.map_neg, hdx_eq, ab_sub_add_cancel]
    have hidx : p - ((r + 1 : Nat) : Int) = p - (r : Int) - 1 := by omega
    rw [hdx', hidx]
    exact hu.1
  refine ⟨Quot.mk _ ⟨C.obj.add x.1 (C.obj.neg w), hx'_mem⟩, ?_⟩
  apply Quot.sound
  refine ⟨zCycleSuccToCurr F r p ⟨C.obj.add x.1 (C.obj.neg w), hx'_mem⟩, x,
    ⟨C.obj.zero, zCycle_zero F r (p + (r : Int))⟩, rfl, rfl, ?_⟩
  have hdiff : C.obj.add (C.obj.add (C.obj.add x.1 (C.obj.neg w)) (C.obj.neg x.1))
      (C.obj.neg (C.d.toFun C.obj.zero)) = C.obj.neg w := by
    rw [C.d.map_zero, ab_neg_zero, C.obj.add_zero, C.obj.add_comm x.1, C.obj.add_assoc,
        ab_add_right_neg, C.obj.add_zero]
  dsimp only [zCycleSuccToCurr]
  rw [hdiff]
  refine ⟨C.obj.neg w, C.obj.zero, ?_, bBdry_zero F r p, (C.obj.add_zero _).symm⟩
  have hsub : p - 1 - ((r - 1 : Nat) : Int) = p - (r : Int) := by omega
  exact ⟨(F.level (p - 1)).neg_mem hwF',
    by rw [C.d.map_neg, hsub]; exact (F.level _).neg_mem hvF⟩

/-! ## Part 2 & 3: Second Filtration Compatibility & Deligne Strictness Criterion -/

private theorem directFilt_implies_recurrentFilt {C : ChainComplex} (F G : Filtration C)
    (r : Nat) (p q : Int) (c : PageElem F (r + 1) p)
    (h : DirectFilt F G (r + 1) p q c) : RecurrentFilt F G r p q c := by
  rcases h with ⟨y, hyG, rfl⟩
  refine ⟨zCycleSuccToCurr F r p y, y, hyG, ?_, rfl, ?_⟩
  · refine ⟨C.d.toFun y.1, C.obj.zero, ?_, bBdry_zero F r (p - (r : Int)), (C.obj.add_zero _).symm⟩
    have hidx : p - (r : Int) - 1 = p - ((r + 1 : Nat) : Int) := by omega
    exact ⟨by rw [hidx]; exact y.2.2, by rw [C.d_sq]; exact (F.level _).zero_mem⟩
  · show DDenom F r p (C.obj.add y.1 (C.obj.neg y.1))
    rw [ab_add_right_neg]
    exact dDenom_zero F r p

private theorem recurrentFilt_implies_directFilt_of_strict {C : ChainComplex} (F G : Filtration C)
    (hstrict : IsStrictPair F G) (r : Nat) (hr : 1 ≤ r) (p q : Int) (c : PageElem F (r + 1) p)
    (h : RecurrentFilt F G r p q c) : DirectFilt F G (r + 1) p q c := by
  rcases h with ⟨x, y, hxG, hdx, rfl, hxy⟩
  rcases hdx with ⟨u, v, hu, hv, hdx_eq⟩
  rcases hv with ⟨_, w, hwF, rfl⟩
  have hw_idx : p - (r : Int) + (r : Int) - 1 = p - 1 := by omega
  have hwF' : (F.level (p - 1)).mem w := by rw [← hw_idx]; exact hwF
  have hdxG : (G.level q).mem (C.d.toFun x.1) := G.d_inv q x.1 hxG
  rcases hstrict p q r hr (C.d.toFun x.1) hdxG ⟨u, w, hu.1, hwF', hdx_eq⟩ with
    ⟨u', w', hu'G, hu'F, hw'G, hw'F, hdx_eq'⟩
  have hw'Fp : (F.level p).mem w' := filt_mono_le F (by omega) hw'F
  have hx'_mem : ZCycle F (r + 1) p (C.obj.add x.1 (C.obj.neg w')) := by
    refine ⟨(F.level p).add_mem x.2.1 ((F.level p).neg_mem hw'Fp), ?_⟩
    have hdx' : C.d.toFun (C.obj.add x.1 (C.obj.neg w')) = u' := by
      rw [C.d.map_add, C.d.map_neg, hdx_eq', ab_sub_add_cancel]
    have hidx : p - ((r + 1 : Nat) : Int) = p - (r : Int) - 1 := by omega
    rw [hdx', hidx]
    exact hu'F
  have hx'G : (G.level q).mem (C.obj.add x.1 (C.obj.neg w')) :=
    (G.level q).add_mem hxG ((G.level q).neg_mem hw'G)
  refine ⟨⟨C.obj.add x.1 (C.obj.neg w'), hx'_mem⟩, hx'G, ?_⟩
  -- Show [x - w']_{r+1} = [y]_{r+1}
  have hdw'F : (F.level (p - (r : Int))).mem (C.d.toFun w') := by
    have hdw'_eq : C.d.toFun w' = C.obj.add (C.d.toFun x.1) (C.obj.neg u') := by
      rw [hdx_eq', C.obj.add_comm u', ab_sub_add_cancel]
    rw [hdw'_eq]
    exact (F.level _).add_mem x.2.2 ((F.level _).neg_mem (filt_mono_le F (by omega) hu'F))
  have hw'_denom : DDenom F r p (C.obj.neg w') := by
    refine ⟨C.obj.neg w', C.obj.zero, ?_, bBdry_zero F r p, (C.obj.add_zero _).symm⟩
    have hsub : p - 1 - ((r - 1 : Nat) : Int) = p - (r : Int) := by omega
    exact ⟨(F.level (p - 1)).neg_mem hw'F, by rw [C.d.map_neg, hsub]; exact (F.level _).neg_mem hdw'F⟩
  have hx'y_r : DDenom F r p (C.obj.add (C.obj.add x.1 (C.obj.neg w')) (C.obj.neg y.1)) := by
    have hsum := dDenom_add F r p hxy hw'_denom
    have heq : C.obj.add (C.obj.add x.1 (C.obj.neg y.1)) (C.obj.neg w') =
        C.obj.add (C.obj.add x.1 (C.obj.neg w')) (C.obj.neg y.1) := by
      rw [C.obj.add_assoc, C.obj.add_comm (C.obj.neg y.1), ← C.obj.add_assoc]
    rw [← heq]
    exact hsum
  rcases hx'y_r with ⟨u₀, v₀, hu₀, hv₀, huv₀⟩
  rcases hv₀ with ⟨hv₀F, w₀, hw₀F, rfl⟩
  apply Quot.sound
  refine ⟨u₀, C.d.toFun w₀, ?_, ?_, huv₀⟩
  · have hdu₀ : C.d.toFun u₀ =
        C.obj.add (C.d.toFun (C.obj.add x.1 (C.obj.neg w'))) (C.obj.neg (C.d.toFun y.1)) := by
      have h' := congrArg C.d.toFun huv₀
      rw [C.d.map_add (C.obj.add x.1 (C.obj.neg w')) (C.obj.neg y.1), C.d.map_neg y.1,
          C.d.map_add u₀ (C.d.toFun w₀), C.d_sq, C.obj.add_zero] at h'
      exact h'.symm
    have hidx : p - 1 - ((r + 1 - 1 : Nat) : Int) = p - ((r + 1 : Nat) : Int) := by omega
    exact ⟨hu₀.1, by rw [hdu₀, hidx]; exact (F.level _).add_mem hx'_mem.2 ((F.level _).neg_mem y.2.2)⟩
  · exact ⟨hv₀F, ⟨w₀, filt_mono_le F (by omega) hw₀F, rfl⟩⟩

/-! ## Part 4: Non-Degenerate Positive Witness `(posComplex, posF, posG)` -/

private theorem pos_d_nonzero :
    ∃ x : posComplex.obj.Carrier, posComplex.d.toFun x ≠ posComplex.obj.zero :=
  ⟨(1, 0, 0), fun h => by cases h⟩

private theorem pos_isStrictPair : IsStrictPair posF posG := by
  intro p q r hr z hzG ⟨u, v, huF, hvF, hzeq⟩
  by_cases hq0 : q ≤ 0
  · have hz0 : z = posComplex.obj.zero := (posG.zero_le q hq0 z).mp hzG
    subst hz0
    exact ⟨posComplex.obj.zero, posComplex.obj.zero,
      (posG.level q).zero_mem, (posF.level _).zero_mem,
      (posG.level q).zero_mem, (posF.level _).zero_mem,
      by rw [posComplex.d.map_zero, posComplex.obj.add_zero]⟩
  · by_cases hq1 : q = 1
    · subst hq1
      have hzB : z.1 = 0 ∧ z.2.2 = 0 := by
        change (if (1 : Int) ≤ 0 then zeroSub posComplex.obj else if (1 : Int) = 1 then posSubB else topSub posComplex.obj).mem z at hzG
        simpa [posSubB] using hzG
      by_cases hk0 : p - (r : Int) - 1 ≤ 0
      · have hu0 : u = (0, 0, 0) := (posF.zero_le _ hk0 u).mp huF
        have hz2 : z.2.1 = 0 := by
          have := congrArg (fun t : Int × Int × Int => t.2.1) hzeq
          dsimp [posComplex, int3AbGroup] at this
          rw [hu0] at this; dsimp at this; omega
        have hz0 : z = posComplex.obj.zero := Prod.ext hzB.1 (Prod.ext hz2 hzB.2)
        rw [hz0]
        exact ⟨posComplex.obj.zero, posComplex.obj.zero,
          (posG.level 1).zero_mem, (posF.level _).zero_mem,
          (posG.level 1).zero_mem, (posF.level _).zero_mem,
          by rw [posComplex.d.map_zero, posComplex.obj.add_zero]⟩
      · by_cases hk1 : p - (r : Int) - 1 = 1
        · have huC : u.1 = 0 ∧ u.2.1 = 0 := by
            rw [hk1] at huF
            change (if (1 : Int) ≤ 0 then zeroSub posComplex.obj else if (1 : Int) = 1 then posSubC else topSub posComplex.obj).mem u at huF
            simpa [posSubC] using huF
          have hz2 : z.2.1 = 0 := by
            have := congrArg (fun t : Int × Int × Int => t.2.1) hzeq
            dsimp [posComplex, int3AbGroup] at this
            omega
          have hz0 : z = posComplex.obj.zero := Prod.ext hzB.1 (Prod.ext hz2 hzB.2)
          rw [hz0]
          exact ⟨posComplex.obj.zero, posComplex.obj.zero,
            (posG.level 1).zero_mem, (posF.level _).zero_mem,
            (posG.level 1).zero_mem, (posF.level _).zero_mem,
            by rw [posComplex.d.map_zero, posComplex.obj.add_zero]⟩
        · have hzF : (posF.level (p - (r : Int) - 1)).mem z := by
            change (if p - (r : Int) - 1 ≤ 0 then zeroSub posComplex.obj
              else if p - (r : Int) - 1 = 1 then posSubC else topSub posComplex.obj).mem z
            rw [if_neg hk0, if_neg hk1]
            trivial
          exact ⟨z, posComplex.obj.zero, hzG, hzF,
            (posG.level 1).zero_mem, (posF.level _).zero_mem,
            by rw [posComplex.d.map_zero, posComplex.obj.add_zero]⟩
    · have huG : (posG.level q).mem u := by
        change (if q ≤ 0 then zeroSub posComplex.obj else if q = 1 then posSubB else topSub posComplex.obj).mem u
        rw [if_neg hq0, if_neg hq1]; trivial
      have hvG : (posG.level q).mem v := by
        change (if q ≤ 0 then zeroSub posComplex.obj else if q = 1 then posSubB else topSub posComplex.obj).mem v
        rw [if_neg hq0, if_neg hq1]; trivial
      exact ⟨u, v, huG, huF, hvG, hvF, hzeq⟩

private theorem pos_nontrivial_direct :
    ∃ c : PageElem posF 2 2, c ≠ pageZero posF 2 2 ∧ DirectFilt posF posG 2 2 1 c := by
  let x : { x // ZCycle posF 2 2 x } :=
    ⟨(0, 1, 0),
      ⟨by change (if (2 : Int) ≤ 0 then zeroSub posComplex.obj else if (2 : Int) = 1 then posSubC else topSub posComplex.obj).mem (0, 1, 0); simp [topSub],
       by change (if (2 : Int) - (2 : Nat) ≤ 0 then zeroSub posComplex.obj else if (2 : Int) - (2 : Nat) = 1 then posSubC else topSub posComplex.obj).mem (0, 0, 0); simp [zeroSub, posComplex, int3AbGroup]⟩⟩
  refine ⟨Quot.mk _ x, ?_, ⟨x, ?_, rfl⟩⟩
  · intro h
    have hrel := pageRel_of_mk_eq posF 2 2 h
    rcases hrel with ⟨u, v, hu, hv, huv⟩
    rcases hv with ⟨_, w, _, rfl⟩
    have hu1 : u.2.1 = 0 := by
      have huF := hu.1
      change (if (2 : Int) - 1 ≤ 0 then zeroSub posComplex.obj else if (2 : Int) - 1 = 1 then posSubC else topSub posComplex.obj).mem u at huF
      have h' : posSubC.mem u := by simpa using huF
      exact h'.2
    have h2 := congrArg (fun t : Int × Int × Int => t.2.1) huv
    dsimp [x, posComplex, int3AbGroup] at h2
    omega
  · change (if (1 : Int) ≤ 0 then zeroSub posComplex.obj else if (1 : Int) = 1 then posSubB else topSub posComplex.obj).mem (0, 1, 0)
    simp [posSubB]

/-! ## Part 5: Non-Degenerate Counterexample Witness `(negComplex, negF, negG)` -/

private theorem neg_counterexample :
    ∃ c : PageElem negF 2 2,
      c ≠ pageZero negF 2 2 ∧
      RecurrentFilt negF negG 1 2 1 c ∧
      ¬ DirectFilt negF negG 2 2 1 c := by
  let y : { y // ZCycle negF 2 2 y } :=
    ⟨(1, -1, 0),
      ⟨by change (if (2 : Int) ≤ 0 then zeroSub negComplex.obj else if (2 : Int) = 1 then negSubBC else topSub negComplex.obj).mem (1, -1, 0); simp [topSub],
       by change (if (2 : Int) - (2 : Nat) ≤ 0 then zeroSub negComplex.obj else if (2 : Int) - (2 : Nat) = 1 then negSubBC else topSub negComplex.obj).mem (0, 0, 1 + -1); simp [zeroSub, negComplex, int3AbGroup]⟩⟩
  let x : { x // ZCycle negF 1 2 x } :=
    ⟨(1, 0, 0),
      ⟨by change (if (2 : Int) ≤ 0 then zeroSub negComplex.obj else if (2 : Int) = 1 then negSubBC else topSub negComplex.obj).mem (1, 0, 0); simp [topSub],
       by change (if (2 : Int) - (1 : Nat) ≤ 0 then zeroSub negComplex.obj else if (2 : Int) - (1 : Nat) = 1 then negSubBC else topSub negComplex.obj).mem (0, 0, 1 + 0); simp [negSubBC]⟩⟩
  refine ⟨Quot.mk _ y, ?_, ?_, ?_⟩
  · -- c ≠ 0
    intro h
    have hrel := pageRel_of_mk_eq negF 2 2 h
    rcases hrel with ⟨u, v, hu, hv, huv⟩
    rcases hv with ⟨_, w, _, rfl⟩
    have hu1 : u.1 = 0 := by
      have huF := hu.1
      change (if (2 : Int) - 1 ≤ 0 then zeroSub negComplex.obj else if (2 : Int) - 1 = 1 then negSubBC else topSub negComplex.obj).mem u at huF
      have h' : negSubBC.mem u := by simpa using huF
      exact h'
    have h1 := congrArg (fun t : Int × Int × Int => t.1) huv
    dsimp [y, negComplex, int3AbGroup] at h1
    omega
  · -- RecurrentFilt negF negG 1 2 1 c
    refine ⟨x, y, ?_, ?_, rfl, ?_⟩
    · change (if (1 : Int) ≤ 0 then zeroSub negComplex.obj else if (1 : Int) = 1 then negSubAC else topSub negComplex.obj).mem (1, 0, 0)
      simp [negSubAC]
    · -- d(1,0,0) = (0,0,1) ∈ DDenom negF 1 1
      refine ⟨(0, 0, 0), (0, 0, 1), zCycle_zero negF 0 0, ?_, rfl⟩
      refine ⟨by change (if (2 : Int) - (1 : Nat) ≤ 0 then zeroSub negComplex.obj else if (2 : Int) - (1 : Nat) = 1 then negSubBC else topSub negComplex.obj).mem (0, 0, 1); simp [negSubBC],
        ⟨(0, 1, 0),
          by change (if (2 : Int) - (1 : Nat) + (1 : Nat) - 1 ≤ 0 then zeroSub negComplex.obj else if (2 : Int) - (1 : Nat) + (1 : Nat) - 1 = 1 then negSubBC else topSub negComplex.obj).mem (0, 1, 0); simp [negSubBC],
          rfl⟩⟩
    · -- (1,0,0) - (1,-1,0) = (0,1,0) ∈ DDenom negF 1 2
      refine ⟨(0, 1, 0), (0, 0, 0), ?_, bBdry_zero negF 1 2, rfl⟩
      exact ⟨by change (if (2 : Int) - 1 ≤ 0 then zeroSub negComplex.obj else if (2 : Int) - 1 = 1 then negSubBC else topSub negComplex.obj).mem (0, 1, 0); simp [negSubBC],
        by change (if (2 : Int) - 1 - ((1 - 1 : Nat) : Int) ≤ 0 then zeroSub negComplex.obj else if (2 : Int) - 1 - ((1 - 1 : Nat) : Int) = 1 then negSubBC else topSub negComplex.obj).mem (0, 0, 0 + 1); simp [negSubBC]⟩
  · -- ¬ DirectFilt negF negG 2 2 1 c
    rintro ⟨z, hzG, hzy⟩
    have hz2 : z.1.2.1 = 0 := by
      change (if (1 : Int) ≤ 0 then zeroSub negComplex.obj else if (1 : Int) = 1 then negSubAC else topSub negComplex.obj).mem z.1 at hzG
      have h' : negSubAC.mem z.1 := by simpa using hzG
      exact h'
    have hdz0 : negComplex.d.toFun z.1 = (0, 0, 0) :=
      (negF.zero_le (2 - (2 : Nat)) (by omega) _).mp z.2.2
    have hz12 : z.1.1 + z.1.2.1 = 0 := by
      have h3 := congrArg (fun t : Int × Int × Int => t.2.2) hdz0
      dsimp [negComplex] at h3
      exact h3
    have hz1 : z.1.1 = 0 := by omega
    have hrel := pageRel_of_mk_eq negF 2 2 hzy
    rcases hrel with ⟨u, v, hu, hv, huv⟩
    rcases hv with ⟨_, w, _, rfl⟩
    have hu1 : u.1 = 0 := by
      have huF := hu.1
      change (if (2 : Int) - 1 ≤ 0 then zeroSub negComplex.obj else if (2 : Int) - 1 = 1 then negSubBC else topSub negComplex.obj).mem u at huF
      have h' : negSubBC.mem u := by simpa using huF
      exact h'
    have h1 := congrArg (fun t : Int × Int × Int => t.1) huv
    dsimp [y, negComplex, int3AbGroup] at h1
    omega

/-! ## Assemble Main Theorem -/

private theorem main_proof : type_of% @OMA.S_mo_293725.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C F r hr
    refine ⟨⟨fun p => pageDiff F r hr p, fun p x => rfl, fun p c => pageDiff_sq F r hr p c⟩, ?_⟩
    intro p
    exact ⟨pageMap F r hr p, fun y hy => rfl,
      ⟨pageMap_injective F r hr p, pageMap_surjective F r hr p⟩⟩
  · intro C F G r hr
    refine ⟨?_, ?_⟩
    · intro p q x hxG
      exact ⟨pageDiffRep F r p x, G.d_inv q x.1 hxG, rfl⟩
    · intro p q c hc
      exact directFilt_implies_recurrentFilt F G r p q c hc
  · intro C F G hstrict r hr p q c
    exact ⟨directFilt_implies_recurrentFilt F G r p q c,
      recurrentFilt_implies_directFilt_of_strict F G hstrict r hr p q c⟩
  · exact ⟨pos_d_nonzero, pos_isStrictPair, pos_nontrivial_direct⟩
  · exact neg_counterexample

end OMA.P_mo_293725

theorem OMA.solution : type_of% @OMA.S_mo_293725.main :=
  OMA.P_mo_293725.main_proof
