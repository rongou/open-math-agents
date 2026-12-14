import OMAStatements.S_mo_277284
/- Crux. For every universe u and all additive commutative monoids A and B
in Type u, if for every a in A there exists t in A with a + a + t = a,
then for every injective additive monoid homomorphism f from A to B
and every additive monoid homomorphism g from A to WithTop (AddCircle (1 : ℚ)),
there exists an additive monoid homomorphism h from B to WithTop (AddCircle (1 : ℚ))
such that for every a in A, h (f a) = g a. -/
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

open OMA.S_mo_277284
open Algebra GrothendieckAddGroup

namespace SemimoduleProof

universe u

abbrev Circle := AddCircle (1 : ℚ)
abbrev Target := WithTop Circle

section Completion

variable {A B : Type u} [AddCommMonoid A] [AddCommMonoid B]

lemma of_eq_iff (a b : A) :
    of a = of b ↔ ∃ c : A, c + a = c + b := by
  have e := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid A)).eq_iff_exists
    (x := a) (y := b)
  exact ⟨fun h => let ⟨c, hc⟩ := e.mp h; ⟨c.val, hc⟩,
    fun ⟨c, hc⟩ => e.mpr ⟨⟨c, trivial⟩, hc⟩⟩

lemma lift_of {G : Type*} [AddCommGroup G] (f : A →+ G) (a : A) :
    lift f (of a) = f a :=
  DFunLike.congr_fun (GrothendieckAddGroup.lift.symm_apply_apply f) a

-- Cofinality lets us move every witness to an equality in the group
-- completion back into the image of f. Characters then extend by duality.
lemma extend_cofinal (f : A →+ B) (hf : Function.Injective f)
    (cofinal : ∀ b : B, ∃ a : A, ∃ c : B, b + c = f a)
    (g : A →+ Circle) : ∃ h : B →+ Circle, ∀ a, h (f a) = g a := by
  let F : GrothendieckAddGroup A →+ GrothendieckAddGroup B := lift (of.comp f)
  have Fof (a : A) : F (of a) = of (f a) := lift_of _ a
  have inj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨a, b⟩, hab⟩ :=
      (AddLocalization.addMonoidOf (⊤ : AddSubmonoid A)).surj z
    change z + of (b.val) = of a at hab
    have e := congrArg F hab
    rw [map_add, hz, zero_add, Fof, Fof] at e
    obtain ⟨d, hd⟩ := (of_eq_iff _ _).mp e
    obtain ⟨w, c, hw⟩ := cofinal d
    have eq : of b.val = of a := by
      apply (of_eq_iff _ _).mpr
      refine ⟨w, hf ?_⟩
      rw [map_add, map_add, ← hw, add_right_comm d c, hd, add_right_comm]
    rw [← eq] at hab
    exact add_right_cancel (hab.trans (zero_add _).symm)
  obtain ⟨χ, hχ⟩ := (CharacterModule.dual_surjective_iff_injective
    (f := F.toIntLinearMap)).mpr inj (lift g)
  refine ⟨(show GrothendieckAddGroup B →+ Circle from χ).comp of, fun a => ?_⟩
  have e := DFunLike.congr_fun hχ (of a)
  change χ (F (of a)) = (lift g) (of a) at e
  rw [Fof, lift_of] at e
  exact e

def IsFace (S : AddSubmonoid A) : Prop :=
  ∀ x y : A, x + y ∈ S → x ∈ S

-- A character on a face is additive on the whole monoid after assigning
-- the absorbing value to the complement.
noncomputable def onFace (S : AddSubmonoid A) (hS : IsFace S) (g : S →+ Circle) :
    A →+ Target := by
  classical
  let v : A → Target := fun a => if ha : a ∈ S then ↑(g ⟨a, ha⟩) else ⊤
  refine { toFun := v, map_zero' := ?_, map_add' := ?_ }
  · dsimp [v]
    rw [dif_pos S.zero_mem]
    change (↑(g 0) : Target) = 0
    rw [map_zero, WithTop.coe_zero]
  · intro a b
    dsimp [v]
    by_cases ha : a ∈ S
    · by_cases hb : b ∈ S
      · rw [dif_pos ha, dif_pos hb, dif_pos (S.add_mem ha hb), ← WithTop.coe_add]
        exact congrArg (fun x : Circle => (↑x : Target)) (map_add g ⟨a, ha⟩ ⟨b, hb⟩)
      · have hn : a + b ∉ S := fun h => hb (hS b a (by rwa [add_comm]))
        rw [dif_neg hb, dif_neg hn, WithTop.add_top]
    · have hn : a + b ∉ S := fun h => ha (hS a b h)
      rw [dif_neg ha, dif_neg hn, WithTop.top_add]

lemma onFace_in {S : AddSubmonoid A} (hS : IsFace S) (g : S →+ Circle)
    {a : A} (ha : a ∈ S) : onFace S hS g a = ↑(g ⟨a, ha⟩) := by
  classical
  exact dif_pos ha

lemma onFace_out {S : AddSubmonoid A} (hS : IsFace S) (g : S →+ Circle)
    {a : A} (ha : a ∉ S) : onFace S hS g a = ⊤ := by
  classical
  exact dif_neg ha

def Regular (A : Type u) [AddCommMonoid A] : Prop :=
  ∀ a : A, ∃ t : A, a + a + t = a

lemma extend_top (reg : Regular A) (f : A →+ B) (hf : Function.Injective f)
    (g : A →+ Target) : ∃ h : B →+ Target, ∀ a, h (f a) = g a := by
  -- Restrict g to its finite locus.
  let S : AddSubmonoid A := {
    carrier := {a | g a ≠ ⊤}
    zero_mem' := by change g 0 ≠ ⊤; rw [map_zero]; exact WithTop.zero_ne_top
    add_mem' := by
      intro a b ha hb
      change g (a + b) ≠ ⊤
      rw [map_add, WithTop.add_ne_top]
      exact ⟨ha, hb⟩ }
  let g' : S →+ Circle := AddMonoidHom.mk' (fun a : S => (g a.val).untop a.property)
    (by
      intro a b
      apply WithTop.coe_injective
      change (↑((g (a + b).val).untop _) : Target) =
        ↑((g a.val).untop _ + (g b.val).untop _)
      rw [WithTop.coe_add, WithTop.coe_untop, WithTop.coe_untop, WithTop.coe_untop,
        S.coe_add, map_add])
  -- The summands of elements of f(S) form a face. Regularity ensures
  -- that its preimage under f is exactly S.
  let T : AddSubmonoid B := {
    carrier := {b | ∃ a : S, ∃ c : B, b + c = f a.val}
    zero_mem' := by
      refine ⟨0, 0, ?_⟩
      change 0 + 0 = f 0
      rw [map_zero, add_zero]
    add_mem' := by
      rintro x y ⟨a, c, hc⟩ ⟨b, d, hd⟩
      refine ⟨a + b, c + d, ?_⟩
      rw [add_add_add_comm, hc, hd, S.coe_add, map_add] }
  have hT : IsFace T := by
    rintro b c ⟨a, d, hd⟩
    exact ⟨a, c + d, by rw [← add_assoc, hd]⟩
  have mem (a : A) : f a ∈ T ↔ a ∈ S := by
    constructor
    · rintro ⟨d, c, hc⟩
      obtain ⟨t, ht⟩ := reg a
      have eq : a + t + d.val = d.val := by
        apply hf
        rw [map_add, map_add, ← hc, ← add_assoc, add_right_comm (f a) (f t) (f a),
          ← map_add, ← map_add, ht]
      have h : g (a + t + d.val) ≠ ⊤ := eq.symm ▸ (show g d.val ≠ ⊤ from d.property)
      rw [map_add, map_add, WithTop.add_ne_top, WithTop.add_ne_top] at h
      exact h.1.1
    · intro ha
      exact ⟨⟨a, ha⟩, 0, add_zero _⟩
  let F : S →+ T := (f.comp S.subtype).codRestrict T (fun a => (mem _).mpr a.property)
  have hF : Function.Injective F := fun _ _ h =>
    Subtype.ext (hf (congrArg Subtype.val h))
  have cf : ∀ b : T, ∃ a : S, ∃ c : T, b + c = F a := by
    rintro ⟨b, a, c, hc⟩
    have hm : c ∈ T := ⟨a, b, (add_comm c b).trans hc⟩
    exact ⟨a, ⟨c, hm⟩, Subtype.ext hc⟩
  obtain ⟨h, he⟩ := extend_cofinal F hF cf g'
  refine ⟨onFace T hT h, fun a => ?_⟩
  by_cases ha : a ∈ S
  · rw [onFace_in hT h ((mem _).mpr ha)]
    change (↑(h (F ⟨a, ha⟩)) : Target) = g a
    rw [he]
    exact WithTop.coe_untop (g a) ha
  · rw [onFace_out hT h (mt (mem _).mp ha)]
    exact (not_ne_iff.mp ha).symm

-- Use the face of summands of x. The zero character detects membership,
-- and all characters together detect equality in its group completion.
lemma compare_characters (reg : Regular A) {x y : A}
    (h : ∀ g : A →+ Target, g x = g y) :
    (∃ d, y + d = x) ∧ x + x = x + y := by
  obtain ⟨t, ht⟩ := reg x
  let S : AddSubmonoid A := {
    carrier := {a | ∃ b, a + b = x}
    zero_mem' := ⟨x, zero_add x⟩
    add_mem' := by
      rintro a b ⟨c, hc⟩ ⟨d, hd⟩
      refine ⟨c + d + t, ?_⟩
      rw [← add_assoc, add_add_add_comm a b c d, hc, hd, ht] }
  have hS : IsFace S := by
    rintro a b ⟨c, hc⟩
    exact ⟨b + c, by rw [← add_assoc, hc]⟩
  have hx : x ∈ S := ⟨0, add_zero _⟩
  have hy : y ∈ S := by
    by_contra hn
    have e := h (onFace S hS 0)
    rw [onFace_in hS _ hx, onFace_out hS _ hn] at e
    exact WithTop.coe_ne_top e
  refine ⟨hy, ?_⟩
  have e : of (⟨x, hx⟩ : S) = of (⟨y, hy⟩ : S) := by
    apply sub_eq_zero.mp
    apply CharacterModule.eq_zero_of_character_apply
    intro χ
    let g : S →+ Circle := (show GrothendieckAddGroup S →+ Circle from χ).comp of
    have he := h (onFace S hS g)
    rw [onFace_in hS _ hx, onFace_in hS _ hy, WithTop.coe_inj] at he
    rw [map_sub]
    exact sub_eq_zero.mpr he
  obtain ⟨c, hc⟩ := (of_eq_iff _ _).mp e
  have ec : c.val + x = c.val + y := congrArg Subtype.val hc
  obtain ⟨d, hd⟩ := c.property
  calc
    x + x = c.val + d + x := congrArg (· + x) hd.symm
    _ = c.val + d + y := by rw [add_right_comm, ec, add_right_comm]
    _ = x + y := by rw [hd]

lemma separate (reg : Regular A) {x y : A} (h : ∀ g : A →+ Target, g x = g y) :
    x = y := by
  obtain ⟨t, ht⟩ := reg x
  have e := (compare_characters reg h).2
  obtain ⟨d, hd⟩ := (compare_characters reg (x := y) (y := x) (fun g => (h g).symm)).1
  calc
    x = x + x + t := ht.symm
    _ = x + y + t := by rw [e]
    _ = y := by rw [← hd, ← add_assoc, add_right_comm (x + x) d t, ht]

end Completion

section Coinduction

variable {R : Type u} [Semiring R]
variable {M : Type u} [AddCommMonoid M] [Module R M]

lemma regular_of_identity (hs : ∃ s : R, (1 : R) + 1 + s = 1) : Regular M := by
  obtain ⟨s, hs⟩ := hs
  intro x
  refine ⟨s • x, ?_⟩
  have e := congrArg (fun r : R => r • x) hs
  simpa only [add_smul, one_smul] using e

-- Precomposition by right multiplication gives a left action, even if R
-- is noncommutative. Evaluation at 1 recovers the original additive map.
local instance coModule (R : Type u) [Semiring R] : Module R (R →+ Target) where
  smul r g := g.comp (AddMonoidHom.mulRight r)
  one_smul g := by
    ext r
    change g (r * 1) = g r
    rw [mul_one]
  mul_smul a b g := by
    ext r
    change g (r * (a * b)) = g (r * a * b)
    rw [mul_assoc]
  smul_zero _ := by ext; rfl
  smul_add _ _ _ := by ext; rfl
  add_smul a b g := by
    ext r
    change g (r * (a + b)) = g (r * a) + g (r * b)
    rw [mul_add, map_add]
  zero_smul g := by
    ext r
    change g (r * 0) = 0
    rw [mul_zero, map_zero]

noncomputable def coLift (g : M →+ Target) : M →ₗ[R] (R →+ Target) where
  toFun m := {
    toFun := fun r => g (r • m)
    map_zero' := by rw [zero_smul, map_zero]
    map_add' := by intro a b; rw [add_smul, map_add] }
  map_add' := by
    intro a b
    ext r
    change g (r • (a + b)) = g (r • a) + g (r • b)
    rw [smul_add, map_add]
  map_smul' := by
    intro a m
    ext r
    change g (r • a • m) = g ((r * a) • m)
    rw [mul_smul]

lemma coInjective (hs : ∃ s : R, (1 : R) + 1 + s = 1) :
    SemimoduleInjective R (R →+ Target) := by
  intro A B _ _ _ _ f hf g
  let g' : A →+ Target := (AddMonoidHom.eval (1 : R)).comp g.toAddMonoidHom
  obtain ⟨h, he⟩ := extend_top (regular_of_identity hs) f.toAddMonoidHom hf g'
  refine ⟨coLift h, fun a => ?_⟩
  ext r
  change h (r • f a) = g a r
  rw [← map_smul]
  have e := he (r • a)
  change h (f (r • a)) = g (r • a) 1 at e
  rw [map_smul g] at e
  change h (f (r • a)) = g a (1 * r) at e
  rwa [one_mul] at e

lemma sufficient (hs : ∃ s : R, (1 : R) + 1 + s = 1) : SemimodHasEnoughInjectives R := by
  intro N _ _
  let J := N →+ Target
  refine ⟨J → (R →+ Target), inferInstance, inferInstance, ?_, ?_⟩
  · intro A B _ _ _ _ f hf g
    have ex (j : J) := coInjective hs A B f hf ((LinearMap.proj j).comp g)
    choose h he using ex
    exact ⟨LinearMap.pi h, fun a => funext fun j => he j a⟩
  · let i : N →ₗ[R] (J → (R →+ Target)) := LinearMap.pi fun g : J => coLift g
    refine ⟨i, fun x y e => separate (regular_of_identity hs) ?_⟩
    intro g
    have he := DFunLike.congr_fun (congrFun e g) (1 : R)
    change g ((1 : R) • x) = g ((1 : R) • y) at he
    rwa [one_smul, one_smul] at he

-- The face of summands of multiples of b has an idempotent indicator.
-- Extending its linear lift into an injective forces a into this face.
lemma domination (H : SemimodHasEnoughInjectives R)
    {N : Type u} [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N)
    (hf : Function.Injective f) (a b : M) (w : N) (hw : f a + w = f b) :
    ∃ n : ℕ, ∃ c : M, a + c = n • b := by
  let S : AddSubmonoid M := {
    carrier := {x | ∃ n : ℕ, ∃ y, x + y = n • b}
    zero_mem' := ⟨0, 0, by rw [zero_smul, add_zero]⟩
    add_mem' := by
      rintro x y ⟨m, c, hc⟩ ⟨n, d, hd⟩
      exact ⟨m + n, c + d, by rw [add_add_add_comm, hc, hd, add_nsmul]⟩ }
  have hS : IsFace S := by
    rintro x y ⟨n, c, hc⟩
    exact ⟨n, y + c, by rw [← add_assoc, hc]⟩
  have hb : b ∈ S := ⟨1, 0, by rw [one_smul, add_zero]⟩
  let g := onFace S hS 0
  let G : M →ₗ[R] (R →+ Target) := coLift g
  have ga : G a + G a = G a := by
    ext r
    change g (r • a) + g (r • a) = g (r • a)
    dsimp [g]
    by_cases h : r • a ∈ S
    · rw [onFace_in hS _ h, AddMonoidHom.zero_apply, WithTop.coe_zero, add_zero]
    · rw [onFace_out hS _ h, WithTop.add_top]
  obtain ⟨I, hI, mI, injI, i, hi⟩ := H (R →+ Target)
  obtain ⟨h, he⟩ := injI M N f hf (i.comp G)
  have e : i (G a) + h w = i (G b) := by
    change (i.comp G) a + h w = (i.comp G) b
    rw [← he, ← he, ← map_add, hw]
  have e' : G a + G b = G b := by
    apply hi
    rw [map_add, ← e, ← add_assoc, ← map_add, ga]
  have e1 := DFunLike.congr_fun e' (1 : R)
  change g ((1 : R) • a) + g ((1 : R) • b) = g ((1 : R) • b) at e1
  rw [one_smul, one_smul] at e1
  change a ∈ S
  by_contra ha
  dsimp [g] at e1
  rw [onFace_out hS _ ha, WithTop.top_add, onFace_in hS _ hb] at e1
  exact WithTop.coe_ne_top e1.symm

end Coinduction

section Pairs

variable {R : Type u} [Semiring R]

def pairs (R : Type u) [Semiring R] : Submodule R (R × R) where
  carrier := {p | ∃ z, p.2 + z = p.1}
  zero_mem' := ⟨0, zero_add _⟩
  add_mem' := by
    rintro x y ⟨z, hz⟩ ⟨w, hw⟩
    refine ⟨z + w, ?_⟩
    change x.2 + y.2 + (z + w) = x.1 + y.1
    rw [add_add_add_comm, hz, hw]
  smul_mem' := by
    rintro r x ⟨z, hz⟩
    refine ⟨r • z, ?_⟩
    change r • x.2 + r • z = r • x.1
    rw [← smul_add, hz]

lemma has_diff (p : pairs R) : ∃ z, p.val.2 + z = p.val.1 := p.property

noncomputable def value (p : pairs R) : R := p.val.1 + (has_diff p).choose

-- Although a difference z with y + z = x need not be unique, x + z is.
lemma value_eq (p : pairs R) (z : R) (hz : p.val.2 + z = p.val.1) :
    value p = p.val.1 + z := by
  unfold value
  calc
    _ = p.val.2 + z + (has_diff p).choose :=
      congrArg (· + (has_diff p).choose) hz.symm
    _ = _ := by rw [add_right_comm, (has_diff p).choose_spec]

noncomputable def pairMap (R : Type u) [Semiring R] : pairs R →ₗ[R] R where
  toFun := value
  map_add' := by
    intro p q
    obtain ⟨z, hz⟩ := has_diff p
    obtain ⟨w, hw⟩ := has_diff q
    have h : (p + q).val.2 + (z + w) = (p + q).val.1 := by
      change p.val.2 + q.val.2 + (z + w) = p.val.1 + q.val.1
      rw [add_add_add_comm, hz, hw]
    rw [value_eq _ _ h, value_eq _ _ hz, value_eq _ _ hw]
    exact add_add_add_comm _ _ _ _
  map_smul' := by
    intro r p
    obtain ⟨z, hz⟩ := has_diff p
    have h : (r • p).val.2 + r • z = (r • p).val.1 := by
      change r • p.val.2 + r • z = r • p.val.1
      rw [← smul_add, hz]
    rw [value_eq _ _ h, value_eq _ _ hz]
    exact (smul_add r p.val.1 z).symm

lemma multiples {I : Type u} [AddCommMonoid I] (x t : I) (ht : x + x + t = x)
    (n : ℕ) : ∃ u, n • x + u = x := by
  induction n with
  | zero => exact ⟨x, by rw [zero_smul, zero_add]⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨u + t, by rw [succ_nsmul, add_add_add_comm, hu, ← add_assoc, ht]⟩

lemma necessary (H : SemimodHasEnoughInjectives R) : ∃ s : R, (1 : R) + 1 + s = 1 := by
  let a : pairs R := ⟨(1, 0), 1, zero_add _⟩
  let b : pairs R := ⟨(1, 1), 0, add_zero _⟩
  let f := (pairs R).subtype
  have hf : Function.Injective f := (pairs R).subtype_injective
  have hab : f a + (0, 1) = f b := Prod.ext (add_zero _) (zero_add _)
  -- First find s in R satisfying 1 + n + s = n.
  obtain ⟨n, c, hc⟩ := domination H f hf a b (0, 1) hab
  obtain ⟨s, hs⟩ := has_diff c
  have eq := congrArg f hc
  rw [map_add, map_nsmul] at eq
  have e₁ : 1 + c.val.1 = n • (1 : R) := congrArg Prod.fst eq
  have e₂ : 0 + c.val.2 = n • (1 : R) := congrArg Prod.snd eq
  rw [zero_add] at e₂
  rw [← hs, e₂, ← add_assoc] at e₁
  -- The pair map applied in an injective extension makes i 1 regular.
  -- Thus n copies of i 1 can be supplemented to a single copy.
  obtain ⟨I, hI, mI, injI, i, hi⟩ := H R
  obtain ⟨h, he⟩ := injI (pairs R) (R × R) f hf (i.comp (pairMap R))
  have ha : pairMap R a = 1 + 1 := value_eq a 1 (zero_add _)
  have hb : pairMap R b = 1 := (value_eq b 0 (add_zero _)).trans (add_zero _)
  have ht : i 1 + i 1 + h (0, 1) = i 1 := by
    have e := congrArg h hab
    rw [map_add, he, he, LinearMap.comp_apply, LinearMap.comp_apply, ha, hb, map_add i] at e
    exact e
  obtain ⟨u, hu⟩ := multiples _ _ ht n
  refine ⟨s, hi ?_⟩
  have e := congrArg i e₁
  rw [map_add, map_add, map_nsmul] at e
  have e' := congrArg (· + u) e
  change i 1 + n • i 1 + i s + u = n • i 1 + u at e'
  rw [add_right_comm (i 1 + n • i 1), add_assoc (i 1), hu] at e'
  rw [map_add, map_add]
  exact e'

end Pairs

end SemimoduleProof

open SemimoduleProof in
theorem OMA.solution : type_of% @OMA.S_mo_277284.main := by
  intro R _
  exact ⟨necessary, sufficient⟩
