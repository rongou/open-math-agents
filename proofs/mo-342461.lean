import OMAStatements.S_mo_342461

open CategoryTheory OMA.S_mo_342461

namespace OMA.Adjacent

universe u v

variable {F : Type v} [Field F]

abbrev R (F : Type*) := F × F

def coord (b : Bool) : R F →+* F :=
  if b then RingHom.snd F F else RingHom.fst F F

def axis (b : Bool) (x : F) : R F := if b then (0, x) else (x, 0)

abbrev action (b : Bool) : Module (R F) F := Module.compHom F (coord b)
def P (F : Type*) [Field F] (b : Bool) : ModuleCat (R F) := @ModuleCat.of (R F) _ F _ (action b)

@[local simp] lemma coord_axis (b : Bool) (x : F) : coord b (axis b x) = x := by
  cases b <;> rfl

@[local simp] lemma coord_other (b : Bool) (x : F) : coord b (axis (!b) x) = 0 := by
  cases b <;> rfl

lemma coord_alg {K : Type*} [Field K] [Algebra K F] (b : Bool) (x : K) :
    coord b (algebraMap K (R F) x) = (algebraMap K F x : F) := by
  cases b <;> rfl

lemma axis_add (b : Bool) (x y : F) : axis b (x + y) = axis b x + axis b y := by
  cases b <;> simp [axis, Prod.mk_add_mk]

lemma axis_mul (b : Bool) (r : R F) (x : F) :
    axis b (coord b r * x) = r * axis b x := by
  rcases r with ⟨r,s⟩
  cases b <;> simp [axis, coord, Prod.mk_mul_mk]

def incl (b : Bool) : P F b ⟶ ModuleCat.of (R F) (R F) :=
  ConcreteCategory.ofHom {
    toFun := axis (F := F) b
    map_add' := axis_add (F := F) b
    map_smul' := axis_mul (F := F) b }

def proj (b : Bool) : ModuleCat.of (R F) (R F) ⟶ P F b :=
  ConcreteCategory.ofHom {
    toFun := coord b
    map_add' := map_add (coord b)
    map_smul' := map_mul (coord b) }

instance (b : Bool) : Projective (P F b) := by
  let : Projective (ModuleCat.of (R F) (R F)) := inferInstance
  exact (show Retract (P F b) (ModuleCat.of (R F) (R F)) from
    ⟨incl b, proj b, by
      apply ConcreteCategory.hom_ext
      intro x
      change coord b (axis (F := F) b x) = x
      exact coord_axis b (id (α := F) x)⟩).projective

lemma exceptional {K : Type*} [Field K] [Algebra K F]
    (he : Function.Bijective (algebraMap K F)) (b : Bool) : Exceptional K (P F b) := by
  constructor
  · intro f
    let one : P F b := (1 : F)
    let g : F → F := fun z => f z
    obtain ⟨c, hc⟩ := he.2 (g 1)
    refine ⟨c, ?_, ?_⟩
    · intro x
      let y : F := x
      have hf := f.map_smul' (axis b y) one
      change g (coord b (axis b y) * 1) = coord b (axis b y) * g 1 at hf
      change g y = coord b (algebraMap K (R F) c) * y
      rw [coord_alg, hc, mul_comm]
      simpa only [coord_axis, mul_one] using hf
    · intro d hd
      apply he.1
      have hh := hd one
      change g 1 = coord b (algebraMap K (R F) d) * 1 at hh
      rw [coord_alg, mul_one] at hh
      exact hh.symm.trans hc.symm
  · intro n hn
    cases n with
    | zero => omega
    | succ n => exact Abelian.Ext.subsingleton_of_projective (P F b) (P F b) n

lemma pair {K : Type*} [Field K] [Algebra K F]
    (he : Function.Bijective (algebraMap K F)) (b : Bool) : ExceptionalPair K (P F b) (P F (!b)) := by
  refine ⟨exceptional he b, exceptional he (!b), ?_, ?_⟩
  · have hz (f : P F (!b) ⟶ P F b) : f = 0 := by
      apply ConcreteCategory.hom_ext
      intro x
      let y : F := x
      let one : P F (!b) := (1 : F)
      let g : F → F := fun z => f.hom z
      have hf := f.hom.map_smul' (axis (!b) y) one
      change g (coord (!b) (axis (!b) y) * 1) = coord b (axis (!b) y) * g 1 at hf
      change g y = 0
      simpa only [coord_axis, coord_other, mul_one, zero_mul] using hf
    exact ⟨fun f g => (hz f).trans (hz g).symm⟩
  · intro n hn
    cases n with
    | zero => omega
    | succ n => exact Abelian.Ext.subsingleton_of_projective (P F (!b)) (P F b) n

lemma simpleP (b : Bool) : Simple (P F b) := by
  apply (simple_iff_isSimpleModule' (P F b)).2
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨(inferInstance : Nontrivial F), ?_⟩
  intro x hx y
  refine ⟨axis b (id (α := F) y / id (α := F) x), ?_⟩
  change coord b (axis b (id (α := F) y / id (α := F) x)) * id (α := F) x = y
  rw [coord_axis, div_mul_cancel₀ _ hx]
  rfl

lemma simple_cases (M : ModuleCat.{v} (R F)) [Simple M] : ∃ b, Nonempty (P F b ≅ M) := by
  classical
  let : IsSimpleModule (R F) M := isSimpleModule_of_simple M
  let : Nontrivial M := IsSimpleModule.nontrivial (R F) M
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  let f (b : Bool) : P F b ⟶ M := incl b ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton (R F) M x)
  have he : ∃ b, f b ≠ 0 := by
    by_contra! h
    have hz (b : Bool) : axis b (1 : F) • x = 0 := by
      let one : P F b := (1 : F)
      have h₀ := congrArg (fun g : P F b ⟶ M => g.hom one) (h b)
      rw [ModuleCat.hom_zero, LinearMap.zero_apply] at h₀
      exact h₀
    have hs : axis false (1 : F) + axis true 1 = 1 := by
      change ((1 : F), 0) + (0, (1 : F)) = ((1 : F), (1 : F))
      simp [Prod.mk_add_mk]
    apply hx
    calc
      x = (axis false (1 : F) + axis true 1) • x := by rw [hs, one_smul]
      _ = 0 := by rw [add_smul, hz false, hz true, add_zero]
  obtain ⟨b, hb⟩ := he
  let : Simple (P F b) := simpleP b
  let : Epi (f b) := epi_of_nonzero_to_simple hb
  let : IsIso (f b) := isIso_of_epi_of_nonzero hb
  exact ⟨b, ⟨asIso (f b)⟩⟩

lemma bound : Cardinal.mk (Skeleton (ObjectProperty.FullSubcategory
    (fun M : ModuleCat.{v} (R F) => Simple M))) ≤ 2 := by
  let S : ObjectProperty (ModuleCat.{v} (R F)) := fun M => Simple M
  let T (b : Bool) : S.FullSubcategory := ⟨P F b, simpleP b⟩
  let g (b : ULift Bool) : Skeleton S.FullSubcategory := toSkeleton (T b.down)
  have hg : Function.Surjective g := by
    intro q
    let M := (fromSkeleton S.FullSubcategory).obj q
    let : Simple M.obj := M.property
    obtain ⟨b, ⟨e⟩⟩ := simple_cases M.obj
    refine ⟨⟨b⟩, ?_⟩
    exact toSkeleton_eq_iff.mpr ⟨S.isoMk e⟩
  simpa using Cardinal.mk_le_of_surjective hg

lemma refute (h : ∀ (k : Type u) [Field k] (A : Type v) [Ring A] [Algebra k A]
    [FiniteDimensional k A], LengthBound k A) : False := by
  let K := ULift.{u} ℚ
  let F := ULift.{v} ℚ
  let e : K ≃+* F := ULift.ringEquiv.trans ULift.ringEquiv.symm
  let : Algebra K F := e.toRingHom.toAlgebra
  have he : Function.Bijective (algebraMap K F) := e.bijective
  let : FiniteDimensional K F := Module.Finite.of_surjective (Algebra.linearMap K F) he.2
  have hfin : FiniteDimensional K (R F) := Module.Finite.prod
  have hchain : List.IsChain (ExceptionalPair K) [P F false, P F true, P F false] := by
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨pair he false, pair he true⟩
  have hh := @h K _ (R F) _ _ hfin [P F false, P F true, P F false] hchain
  have bad : (3 : Cardinal) ≤ 2 := le_trans hh (bound (F := F))
  norm_cast at bad

end OMA.Adjacent

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342461.main) := by
  exact OMA.Adjacent.refute
