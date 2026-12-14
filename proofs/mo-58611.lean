import OMAStatements.S_mo_58611
/- References:
Torsten Ekedahl, universal coefficient formula, MathOverflow comment (2011), https://mathoverflow.net/questions/58611
-/

-- Problem: mo-58611 (statement written in this run, statements/mo-58611.lean)
-- Credit: @julianibarz

namespace OMA.Mo58611

open OMA.S_mo_58611

private theorem extend_dual {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (P : Submodule k V) (g : Module.Dual k P) :
    ∃ F : Module.Dual k V, F.comp P.subtype = g := by
  obtain ⟨s, hs⟩ := LinearMap.exists_leftInverse_of_injective P.subtype
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  exact ⟨g.comp s, LinearMap.ext fun x => congrArg g (LinearMap.congr_fun hs x)⟩

section Duality

variable {k U V W : Type} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (d : U →ₗ[k] V) (e : V →ₗ[k] W)

private abbrev cycles := LinearMap.ker e

private abbrev cocycles := LinearMap.ker d.dualMap

private abbrev homology := (cycles e).map (LinearMap.range d).mkQ

private abbrev cohomology := (cocycles d).map (LinearMap.range e.dualMap).mkQ

private theorem desc (f : cocycles d) : LinearMap.range d ≤ LinearMap.ker f.val := by
  rintro _ ⟨x, rfl⟩
  exact LinearMap.congr_fun (LinearMap.mem_ker.mp f.property) x

/-- A cocycle descends to a functional on the quotient by the boundaries. -/
private def descend : cocycles d →ₗ[k] Module.Dual k (V ⧸ LinearMap.range d) where
  toFun f := (LinearMap.range d).liftQ f.val (desc d f)
  map_add' f g := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := (LinearMap.range d).mkQ_surjective x
    rfl
  map_smul' a f := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := (LinearMap.range d).mkQ_surjective x
    rfl

private abbrev toDual : cocycles d →ₗ[k] Module.Dual k (homology d e) :=
  (homology d e).dualRestrict.comp (descend d)

private theorem toDual_apply (f : cocycles d) (v : V) (hv : v ∈ cycles e) :
    toDual d e f ⟨(LinearMap.range d).mkQ v, ⟨v, hv, rfl⟩⟩ = f.val v := rfl

private theorem toDual_surjective : Function.Surjective (toDual d e) := by
  intro g
  obtain ⟨F, hF⟩ := extend_dual (homology d e) g
  let f : cocycles d := ⟨F.comp (LinearMap.range d).mkQ, by
    apply LinearMap.mem_ker.mpr
    ext x
    have hx : (LinearMap.range d).mkQ (d x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
    change F ((LinearMap.range d).mkQ (d x)) = 0
    rw [hx, map_zero]⟩
  refine ⟨f, LinearMap.ext fun x => ?_⟩
  obtain ⟨v, hv, heq⟩ := x.property
  have hx : (⟨(LinearMap.range d).mkQ v, ⟨v, hv, rfl⟩⟩ : homology d e) = x :=
    Subtype.ext heq
  rw [← hx, toDual_apply d e f v hv]
  exact LinearMap.congr_fun hF (⟨_, v, hv, rfl⟩ : homology d e)

/-- A functional vanishing on the cycles factors through the outgoing map. -/
private theorem factors_through (f : Module.Dual k V) (he : cycles e ≤ LinearMap.ker f) :
    f ∈ LinearMap.range e.dualMap := by
  let ebar := e.quotKerEquivRange
  let F := (LinearMap.ker e).liftQ f he
  let g := F.comp ebar.symm.toLinearMap
  obtain ⟨G, hG⟩ := extend_dual (LinearMap.range e) g
  refine ⟨G, LinearMap.ext fun v => ?_⟩
  change G (e v) = f v
  have hv := LinearMap.congr_fun hG (ebar ((LinearMap.ker e).mkQ v))
  change G (e v) = F (ebar.symm (ebar ((LinearMap.ker e).mkQ v))) at hv
  rw [ebar.symm_apply_apply] at hv
  exact hv

private theorem toDual_zero_iff (f : cocycles d) :
    toDual d e f = 0 ↔ f.val ∈ LinearMap.range e.dualMap := by
  constructor
  · intro hf
    apply factors_through e
    intro v hv
    change f.val v = 0
    rw [← toDual_apply d e f v hv, hf]
    rfl
  · rintro ⟨g, hg⟩
    ext x
    obtain ⟨v, hv, heq⟩ := x.property
    have hx : (⟨(LinearMap.range d).mkQ v, ⟨v, hv, rfl⟩⟩ : homology d e) = x :=
      Subtype.ext heq
    rw [← hx, toDual_apply d e f v hv, ← hg]
    change g (e v) = 0
    rw [LinearMap.mem_ker.mp hv, map_zero]

private abbrev toCohom : cocycles d →ₗ[k] cohomology d e :=
  ((LinearMap.range e.dualMap).mkQ.comp (cocycles d).subtype).codRestrict _ fun f =>
    ⟨f.val, f.property, rfl⟩

private theorem toCohom_surjective : Function.Surjective (toCohom d e) := by
  rintro ⟨_, v, hv, rfl⟩
  exact ⟨⟨v, hv⟩, rfl⟩

private theorem same_kernel : LinearMap.ker (toCohom d e) = LinearMap.ker (toDual d e) := by
  ext f
  change toCohom d e f = 0 ↔ toDual d e f = 0
  rw [toDual_zero_iff, ← Subtype.coe_inj]
  exact Submodule.Quotient.mk_eq_zero _

private theorem duality : Nonempty (cohomology d e ≃ₗ[k] Module.Dual k (homology d e)) := by
  let a := LinearMap.quotKerEquivOfSurjective (R := k) (M := ↥(cocycles d))
    (M₂ := ↥(cohomology d e)) (toCohom d e) (toCohom_surjective d e)
  let b := LinearMap.quotKerEquivOfSurjective (R := k) (M := ↥(cocycles d))
    (M₂ := Module.Dual k (homology d e)) (toDual d e) (toDual_surjective d e)
  let c := Submodule.quotEquivOfEq (R := k) (M := ↥(cocycles d))
    (LinearMap.ker (toCohom d e)) (LinearMap.ker (toDual d e)) (same_kernel d e)
  exact ⟨a.symm.trans (c.trans b)⟩

end Duality

private theorem separate {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {z : V} (hz : z ≠ 0) : ∃ f : V →ₗ[k] k, f z = 1 := by
  let i := LinearMap.toSpanSingleton k V z
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective i (LinearMap.ker_toSpanSingleton k hz)
  refine ⟨f, ?_⟩
  simpa [i, LinearMap.toSpanSingleton_apply] using LinearMap.congr_fun hf 1

private abbrev OneDimLifts {k L A : Type} [Field k] [LieRing L] [LieAlgebra k L]
    [LieRing A] [LieAlgebra k A] (α : A →ₗ⁅k⁆ L) : Prop :=
  ∀ (E : Type) [LieRing E] [LieAlgebra k E] (β : E →ₗ⁅k⁆ L),
    IsCentralExtension β → Module.finrank k (LinearMap.ker β.toLinearMap) = 1 →
      ∃! γ : A →ₗ⁅k⁆ E, β.comp γ = α

private abbrev brackets (A : Type) [LieRing A] : Set A :=
  {w | ∃ x y : A, w = ⁅x, y⁆}

/-- The split extension forces the domain to be spanned by brackets. -/
private theorem perfect_of_one_dim {k L A : Type} [Field k] [LieRing L] [LieAlgebra k L]
    [LieRing A] [LieAlgebra k A] {α : A →ₗ⁅k⁆ L} (h : OneDimLifts α) :
    Submodule.span k (brackets A) = ⊤ := by
  let : LieRing k := LieRing.ofAssociativeRing
  let : LieAlgebra k k := LieAlgebra.ofAssociativeAlgebra
  have abelian (x y : k) : ⁅x, y⁆ = 0 := by
    change x * y - y * x = 0
    rw [mul_comm x y, sub_self]
  let β := LieHom.fst k L k
  have hβ : IsCentralExtension β := by
    constructor
    · intro x
      exact ⟨(x, 0), rfl⟩
    · intro z hz u
      change z.1 = 0 at hz
      change (⁅z.1, u.1⁆, ⁅z.2, u.2⁆) = (0, 0)
      rw [hz, zero_lie, abelian]
  let K := LinearMap.ker β.toLinearMap
  let f := (LinearMap.snd k L k).domRestrict K
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      have hx : x.val.1 = 0 := x.property
      have hy : y.val.1 = 0 := y.property
      exact Prod.ext (hx.trans hy.symm) hxy
    · intro a
      exact ⟨⟨(0, a), rfl⟩, rfl⟩
  have hdim : Module.finrank k K = 1 :=
    (LinearEquiv.ofBijective f hf).finrank_eq.trans (Module.finrank_self k)
  obtain ⟨γ, _, huniq⟩ := h (L × k) β hβ hdim
  apply top_unique
  intro z _
  by_contra hz
  let D := Submodule.span k (brackets A)
  have hzq : D.mkQ z ≠ 0 := fun hzq => hz ((Submodule.Quotient.mk_eq_zero D).1 hzq)
  obtain ⟨g, hg⟩ := separate (k := k) hzq
  let F : A →ₗ⁅k⁆ k :=
    { toLinearMap := g.comp D.mkQ
      map_lie' := by
        intro x y
        have hx : D.mkQ ⁅x, y⁆ = 0 :=
          (Submodule.Quotient.mk_eq_zero D).2 (Submodule.subset_span ⟨x, y, rfl⟩)
        change g (D.mkQ ⁅x, y⁆) = ⁅g (D.mkQ x), g (D.mkQ y)⁆
        rw [hx, map_zero, abelian] }
  have eq : α.prod F = α.prod (0 : A →ₗ⁅k⁆ k) :=
    (huniq (α.prod F) (LieHom.ext fun _ => rfl)).trans
      (huniq (α.prod 0) (LieHom.ext fun _ => rfl)).symm
  have hh : g (D.mkQ z) = 0 := congrArg Prod.snd (LieHom.congr_fun eq z)
  exact one_ne_zero (hg.symm.trans hh)

private theorem bracket_eq_of_images {k L B : Type} [Field k] [LieRing L] [LieAlgebra k L]
    [LieRing B] [LieAlgebra k B] {β : B →ₗ⁅k⁆ L} (hβ : IsCentralExtension β)
    {x y x' y' : B} (hx : β x = β x') (hy : β y = β y') :
    ⁅x, y⁆ = ⁅x', y'⁆ := by
  have hleft := hβ.2 (x - x') (by rw [map_sub, hx, sub_self]) y
  have hright := hβ.2 (y - y') (by rw [map_sub, hy, sub_self]) x'
  rw [sub_lie, sub_eq_zero] at hleft
  have hright' : ⁅x', y - y'⁆ = 0 := by
    rw [← lie_skew x' (y - y'), hright, neg_zero]
  rw [lie_sub, sub_eq_zero] at hright'
  exact hleft.trans hright'

/-- One-dimensional quotients of a central extension separate the elements of its kernel. -/
private theorem detect_in_quotients {k L B : Type} [Field k] [LieRing L] [LieAlgebra k L]
    [LieRing B] [LieAlgebra k B] {β : B →ₗ⁅k⁆ L} (hβ : IsCentralExtension β)
    {z : B} (hzβ : β z = 0)
    (test : ∀ (E : Type) [LieRing E] [LieAlgebra k E]
      (δ : E →ₗ⁅k⁆ L) (q : B →ₗ⁅k⁆ E), IsCentralExtension δ →
      Module.finrank k (LinearMap.ker δ.toLinearMap) = 1 → δ.comp q = β → q z = 0) :
    z = 0 := by
  by_contra hz
  obtain ⟨f, hf⟩ := separate (k := k) hz
  let I : LieIdeal k B :=
    { toSubmodule := LinearMap.ker β.toLinearMap ⊓ LinearMap.ker f
      lie_mem := by
        intro x y hy
        have hyβ : β y = 0 := hy.1
        have hh : ⁅x, y⁆ = 0 := by rw [← lie_skew x y, hβ.2 y hyβ x, neg_zero]
        rw [hh]
        exact Submodule.zero_mem _ }
  let q : B →ₗ⁅k⁆ B ⧸ I :=
    { toLinearMap := I.toSubmodule.mkQ
      map_lie' := by
        intro x y
        exact LieSubmodule.Quotient.mk_bracket I x y }
  have hq : Function.Surjective q := I.toSubmodule.mkQ_surjective
  have hq0 (b : B) : q b = 0 ↔ β b = 0 ∧ f b = 0 :=
    Submodule.Quotient.mk_eq_zero I.toSubmodule
  let δ : B ⧸ I →ₗ⁅k⁆ L :=
    { toLinearMap := I.toSubmodule.liftQ β.toLinearMap fun _ hb => hb.1
      map_lie' := by
        intro x y
        obtain ⟨a, rfl⟩ := hq x
        obtain ⟨b, rfl⟩ := hq y
        rw [← q.map_lie]
        exact β.map_lie a b }
  have hδ (b : B) : δ (q b) = β b := rfl
  have hδcentral : IsCentralExtension δ := by
    constructor
    · intro x
      obtain ⟨b, rfl⟩ := hβ.1 x
      exact ⟨q b, hδ b⟩
    · intro x hx y
      obtain ⟨a, rfl⟩ := hq x
      obtain ⟨b, rfl⟩ := hq y
      rw [← q.map_lie, hβ.2 a hx b, map_zero]
  let K := LinearMap.ker δ.toLinearMap
  let g := (I.toSubmodule.liftQ f fun _ hb => hb.2).domRestrict K
  have hg (b : B) (hb : β b = 0) : g ⟨q b, hb⟩ = f b := rfl
  have hg_bij : Function.Bijective g := by
    constructor
    · rw [← LinearMap.ker_eq_bot (f := g), LinearMap.ker_eq_bot']
      intro x hx
      obtain ⟨b, hb⟩ := hq x.val
      have hbβ : β b = 0 := by rw [← hδ, hb]; exact x.property
      have hbx : (⟨q b, hbβ⟩ : K) = x := Subtype.ext hb
      rw [← hbx, hg b hbβ] at hx
      exact Subtype.ext (hb.symm.trans ((hq0 b).2 ⟨hbβ, hx⟩))
    · intro a
      have hb : β (a • z) = 0 := by rw [map_smul, hzβ, smul_zero]
      refine ⟨⟨q (a • z), hb⟩, ?_⟩
      rw [hg, map_smul, hf, smul_eq_mul, mul_one]
  have hdim := (LinearEquiv.ofBijective g hg_bij).finrank_eq.trans (Module.finrank_self k)
  have hzero := test (B ⧸ I) δ q hδcentral hdim (LieHom.ext hδ)
  exact one_ne_zero (hf.symm.trans ((hq0 z).1 hzero).2)

private theorem lift_all {k L A B : Type} [Field k] [LieRing L] [LieAlgebra k L]
    [LieRing A] [LieAlgebra k A] [LieRing B] [LieAlgebra k B]
    (α : A →ₗ⁅k⁆ L) (h : OneDimLifts α) (β : B →ₗ⁅k⁆ L) (hβ : IsCentralExtension β) :
    ∃! γ : A →ₗ⁅k⁆ B, β.comp γ = α := by
  classical
  have perfect := perfect_of_one_dim h
  let s : A → B := fun x => (hβ.1 (α x)).choose
  have hs (x : A) : β (s x) = α x := (hβ.1 (α x)).choose_spec
  -- The span of paired brackets will be the graph of the lift.
  let S : Set (A × B) := {w | ∃ x y : A, w = (⁅x, y⁆, ⁅s x, s y⁆)}
  let D := Submodule.span k S
  let p := LinearMap.fst k A B
  let r := LinearMap.snd k A B
  have gen (x y : A) : (⁅x, y⁆, ⁅s x, s y⁆) ∈ D :=
    Submodule.subset_span ⟨x, y, rfl⟩
  have compat {w : A × B} (hw : w ∈ D) : β w.2 = α w.1 := by
    apply LinearMap.eqOn_span (f := β.toLinearMap.comp r) (g := α.toLinearMap.comp p) _ hw
    rintro _ ⟨x, y, rfl⟩
    change β ⁅s x, s y⁆ = α ⁅x, y⁆
    rw [β.map_lie, α.map_lie, hs, hs]
  have surj : Function.Surjective (p.domRestrict D) := by
    have hspan : Submodule.span k (brackets A) ≤ D.map p := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, y, rfl⟩
      exact ⟨_, gen x y, rfl⟩
    rw [perfect] at hspan
    intro x
    obtain ⟨w, hw, he⟩ := hspan (Submodule.mem_top (R := k) (x := x))
    exact ⟨⟨w, hw⟩, he⟩
  have inj : Function.Injective (p.domRestrict D) := by
    rw [← LinearMap.ker_eq_bot (f := p.domRestrict D), LinearMap.ker_eq_bot']
    rintro ⟨⟨a, b⟩, hw⟩ ha
    change a = 0 at ha
    subst a
    have hb : β b = 0 := (compat hw).trans (map_zero α)
    have hb0 : b = 0 := by
      apply detect_in_quotients hβ hb
      intro E _ _ δ q hδ hdim hcomp
      obtain ⟨γ, hγ, _⟩ := h E δ hδ hdim
      have hspan : Set.EqOn (q.toLinearMap.comp r) (γ.toLinearMap.comp p) S := by
        rintro _ ⟨x, y, rfl⟩
        change q ⁅s x, s y⁆ = γ ⁅x, y⁆
        rw [q.map_lie, γ.map_lie]
        apply bracket_eq_of_images hδ
        · exact (LieHom.congr_fun hcomp (s x)).trans
            ((hs x).trans (LieHom.congr_fun hγ x).symm)
        · exact (LieHom.congr_fun hcomp (s y)).trans
            ((hs y).trans (LieHom.congr_fun hγ y).symm)
      have hq : q b = γ 0 := LinearMap.eqOn_span hspan hw
      exact hq.trans (map_zero γ)
    exact Subtype.ext (Prod.ext rfl hb0)
  let equiv := LinearEquiv.ofBijective (p.domRestrict D) ⟨inj, surj⟩
  let g : A →ₗ[k] B := (r.domRestrict D).comp equiv.symm.toLinearMap
  have equiv_fst (x : A) : (equiv.symm x).val.1 = x := equiv.apply_symm_apply x
  have lift_over (x : A) : β (g x) = α x :=
    (compat (equiv.symm x).property).trans (congrArg α (equiv_fst x))
  have on_brackets (x y : A) : g ⁅x, y⁆ = ⁅s x, s y⁆ := by
    have he : equiv.symm ⁅x, y⁆ = ⟨(⁅x, y⁆, ⁅s x, s y⁆), gen x y⟩ := by
      apply equiv.injective
      exact equiv.apply_symm_apply _
    exact congrArg (r.domRestrict D) he
  let lift : A →ₗ⁅k⁆ B :=
    { toLinearMap := g
      map_lie' := by
        intro x y
        change g ⁅x, y⁆ = ⁅g x, g y⁆
        rw [on_brackets]
        exact bracket_eq_of_images hβ ((hs x).trans (lift_over x).symm)
          ((hs y).trans (lift_over y).symm) }
  refine ⟨lift, LieHom.ext lift_over, ?_⟩
  intro other hother
  have agree : Set.EqOn other.toLinearMap lift.toLinearMap (brackets A) := by
    rintro _ ⟨x, y, rfl⟩
    change other ⁅x, y⁆ = lift ⁅x, y⁆
    rw [other.map_lie, lift.map_lie]
    exact bracket_eq_of_images hβ
      ((LieHom.congr_fun hother x).trans (lift_over x).symm)
      ((LieHom.congr_fun hother y).trans (lift_over y).symm)
  apply LieHom.ext
  intro x
  apply LinearMap.eqOn_span agree
  rw [perfect]
  exact Submodule.mem_top

end OMA.Mo58611

open OMA.S_mo_58611 OMA.Mo58611

theorem OMA.solution : type_of% @OMA.S_mo_58611.main := by
  constructor
  · intro k L _ _ _
    exact duality (ceBoundary3 k L) (ceBoundary2 k L)
  · intro k L A _ _ _ _ _ α _ h B _ _ β hβ
    exact lift_all α h β hβ
