import OMAStatements.S_mo_427557
import Mathlib

-- Problem: mo-427557
-- Upstream: https://mathoverflow.net/questions/427557
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_427557

open OMA.S_mo_427557
open scoped commutatorElement

theorem perm_inj {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Function.Injective (Matrix.permMatrixHom (n := ι) (R := ℂ)) := by
  intro a b h
  apply inv_injective
  ext i
  have h' := congrArg (fun M : Matrix ι ι ℂ => M i (a⁻¹ i)) h
  simp only [Matrix.permMatrixHom_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply] at h'
  simp at h'
  first | exact h' | exact h'.symm

theorem sep_card (G : Type) [Group G] [Fintype G] :
    SeparatesUpTo G (Fintype.card G) := by
  classical
  let e := Fintype.equivFin G
  let f : G →* Equiv.Perm G := MulAction.toPermHom G G
  let r := ((Units.mapEquiv (Matrix.reindexRingEquiv (R := ℂ) e).toMulEquiv).toMonoidHom).comp
    ((Matrix.permMatrixHom (n := G) (R := ℂ)).toHomUnits.comp f)
  have hr : Function.Injective r := by
    intro a b hab
    have hab' := (Units.mapEquiv (Matrix.reindexRingEquiv (R := ℂ) e).toMulEquiv).injective hab
    have h := perm_inj (congrArg Units.val hab')
    simpa [f] using congrArg (fun s : Equiv.Perm G => s 1) h
  intro g hg
  exact ⟨_, le_rfl, r, fun h => hg (hr (h.trans (map_one r).symm))⟩

theorem sep_mono (G : Type) [Group G] {m n : ℕ} (h : m ≤ n) (hm : SeparatesUpTo G m) :
    SeparatesUpTo G n := by
  intro g hg
  obtain ⟨d, hd, r, hr⟩ := hm g hg
  exact ⟨d, hd.trans h, r, hr⟩

theorem least_sep (G : Type) [Group G] [Fintype G] :
    ∃ d : ℕ, d ≤ Fintype.card G ∧ IsLeast {n : ℕ | SeparatesUpTo G n} d := by
  classical
  have he : ∃ n, SeparatesUpTo G n := ⟨_, sep_card G⟩
  exact ⟨Nat.find he, Nat.find_min' he (sep_card G), Nat.find_spec he,
    fun n hn => Nat.find_min' he hn⟩

theorem dim_one (G : Type) [Group G] [Fintype G] :
    SeparatesUpTo G 1 ↔ ∀ g h : G, g * h = h * g := by
  classical
  constructor
  · intro h a b
    by_contra hab
    have hne : a * b * (b * a)⁻¹ ≠ 1 := fun h => hab (mul_inv_eq_one.mp h)
    obtain ⟨d, hd, r, hr⟩ := h _ hne
    interval_cases d
    · exact hr (Subsingleton.elim _ _)
    · let e := Units.mapEquiv (Matrix.uniqueRingEquiv (m := Fin 1) (A := ℂ)).toMulEquiv
      apply hr
      apply e.injective
      simp only [map_mul, map_inv, map_one]
      rw [mul_comm (e (r a)) (e (r b)), mul_inv_cancel]
  · intro h g hg
    let : CommGroup G := { ‹Group G› with mul_comm := h }
    obtain ⟨r, hr⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hg
    let e := Units.mapEquiv (Matrix.uniqueRingEquiv (m := Fin 1) (A := ℂ)).symm.toMulEquiv
    exact ⟨1, le_rfl, e.toMonoidHom.comp r, fun he => hr (e.injective (he.trans (map_one e).symm))⟩

theorem sep_prod (G H : Type) [Group G] [Group H] (n : ℕ) :
    SeparatesUpTo (G × H) n ↔ SeparatesUpTo G n ∧ SeparatesUpTo H n := by
  constructor
  · intro h
    constructor
    · intro g hg
      obtain ⟨d, hd, r, hr⟩ := h (g, 1) (by simpa using hg)
      exact ⟨d, hd, r.comp (MonoidHom.inl G H), hr⟩
    · intro g hg
      obtain ⟨d, hd, r, hr⟩ := h (1, g) (by simpa using hg)
      exact ⟨d, hd, r.comp (MonoidHom.inr G H), hr⟩
  · rintro ⟨hG, hH⟩ ⟨g, h⟩ hn
    by_cases hg : g = 1
    · have hh : h ≠ 1 := by simpa [hg] using hn
      obtain ⟨d, hd, r, hr⟩ := hH h hh
      exact ⟨d, hd, r.comp (MonoidHom.snd G H), hr⟩
    · obtain ⟨d, hd, r, hr⟩ := hG g hg
      exact ⟨d, hd, r.comp (MonoidHom.fst G H), hr⟩

end OMA.Aux_mo_427557

namespace OMA.Aux_mo_427557

open OMA.S_mo_427557
open scoped commutatorElement

structure H (p : ℕ) where
  a : ZMod p
  b : ZMod p
  c : ZMod p

theorem H.eq_of_fields {p : ℕ} {x y : H p} (ha : x.a = y.a)
    (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x
  cases y
  cases ha
  cases hb
  cases hc
  rfl

def H.equivProd (p : ℕ) : H p ≃ ZMod p × ZMod p × ZMod p where
  toFun x := (x.a, x.b, x.c)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

instance (p : ℕ) [NeZero p] : Fintype (H p) :=
  Fintype.ofEquiv _ (H.equivProd p).symm

def H.mulDef {p : ℕ} (x y : H p) : H p :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c + y.b * x.a⟩

def H.invDef {p : ℕ} (x : H p) : H p :=
  ⟨-x.a, -x.b, -x.c + x.b * x.a⟩

def H.oneDef (p : ℕ) : H p := ⟨0, 0, 0⟩

instance (p : ℕ) : Group (H p) where
  one := H.oneDef p
  mul := H.mulDef
  inv := H.invDef
  mul_assoc x y z := by
    change H.mulDef (H.mulDef x y) z = H.mulDef x (H.mulDef y z)
    apply H.eq_of_fields <;> dsimp [H.mulDef] <;> ring
  one_mul x := by
    change H.mulDef (H.oneDef p) x = x
    apply H.eq_of_fields <;> dsimp [H.mulDef, H.oneDef] <;> ring
  mul_one x := by
    change H.mulDef x (H.oneDef p) = x
    apply H.eq_of_fields <;> dsimp [H.mulDef, H.oneDef] <;> ring
  inv_mul_cancel x := by
    change H.mulDef (H.invDef x) x = H.oneDef p
    apply H.eq_of_fields <;> dsimp [H.mulDef, H.invDef, H.oneDef] <;> ring

theorem H.mul_a {p : ℕ} (x y : H p) : (x * y).a = x.a + y.a := rfl
theorem H.mul_b {p : ℕ} (x y : H p) : (x * y).b = x.b + y.b := rfl
theorem H.mul_c {p : ℕ} (x y : H p) : (x * y).c = x.c + y.c + y.b * x.a := rfl
theorem H.one_a {p : ℕ} : (1 : H p).a = 0 := rfl
theorem H.one_b {p : ℕ} : (1 : H p).b = 0 := rfl
theorem H.one_c {p : ℕ} : (1 : H p).c = 0 := rfl
theorem H.inv_a {p : ℕ} (x : H p) : x⁻¹.a = -x.a := rfl
theorem H.inv_b {p : ℕ} (x : H p) : x⁻¹.b = -x.b := rfl
theorem H.inv_c {p : ℕ} (x : H p) : x⁻¹.c = -x.c + x.b * x.a := rfl

def H.x (p : ℕ) : H p := ⟨1, 0, 0⟩
def H.y (p : ℕ) : H p := ⟨0, 1, 0⟩
def H.z (p : ℕ) : H p := ⟨0, 0, 1⟩

theorem H.central {p : ℕ} (x : H p) (ha : x.a = 0) (hb : x.b = 0) :
    x ∈ Subgroup.center (H p) := by
  rw [Subgroup.mem_center_iff]
  intro y
  apply H.eq_of_fields
  · simp [H.mul_a, add_comm]
  · simp [H.mul_b, add_comm]
  · simp [H.mul_c, ha, hb, add_comm]

theorem H.commutator_eq {p : ℕ} : ⁅H.x p, H.y p⁆ = H.z p := by
  apply H.eq_of_fields <;> simp [commutatorElement_def, H.x, H.y, H.z,
    H.mul_a, H.mul_b, H.mul_c, H.inv_a, H.inv_b, H.inv_c]

theorem H.z_ne_one {p : ℕ} [Fact p.Prime] : H.z p ≠ 1 := by
  intro h
  exact one_ne_zero (congrArg H.c h)

theorem H.z_pow (p : ℕ) : H.z p ^ p = 1 := by
  have he (n : ℕ) : H.z p ^ n = ⟨0, 0, n⟩ := by
    induction n with
    | zero => apply H.eq_of_fields <;> simp [H.one_a, H.one_b, H.one_c]
    | succ n ih =>
      rw [pow_succ, ih]
      apply H.eq_of_fields <;> simp [H.mul_a, H.mul_b, H.mul_c, H.z, Nat.cast_succ]
  rw [he]
  apply H.eq_of_fields
  · rfl
  · rfl
  · exact ZMod.natCast_self p

theorem H.comm_le_center (p : ℕ) : commutator (H p) ≤ Subgroup.center (H p) := by
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  apply H.central <;> simp [commutatorElement_def, H.mul_a, H.mul_b, H.inv_a, H.inv_b]

theorem H.comm_ne_bot (p : ℕ) [Fact p.Prime] : commutator (H p) ≠ ⊥ := by
  intro h
  have hh : ⁅H.x p, H.y p⁆ ∈ commutator (H p) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [H.commutator_eq, h, Subgroup.mem_bot] at hh
  exact H.z_ne_one hh

noncomputable def H.repLin {p : ℕ} (χ : Multiplicative (ZMod p) →* ℂˣ) (x : H p) :
    Module.End ℂ (ZMod p → ℂ) where
  toFun f i := (χ (Multiplicative.ofAdd (x.c + x.b * i)) : ℂ) * f (i + x.a)
  map_add' f g := by ext i; simp [mul_add]
  map_smul' a f := by ext i; simp [mul_left_comm]

noncomputable def H.repHom {p : ℕ} (χ : Multiplicative (ZMod p) →* ℂˣ) :
    H p →* Module.End ℂ (ZMod p → ℂ) where
  toFun := H.repLin χ
  map_one' := by ext f i; simp [H.repLin, H.one_a, H.one_b, H.one_c]
  map_mul' x y := by
    ext f i
    change (χ (Multiplicative.ofAdd ((x*y).c + (x*y).b*i)) : ℂ) * f (i + (x*y).a) =
      (χ (Multiplicative.ofAdd (x.c + x.b*i)) : ℂ) *
        ((χ (Multiplicative.ofAdd (y.c + y.b*(i+x.a))) : ℂ) * f ((i+x.a)+y.a))
    rw [H.mul_a, H.mul_b, H.mul_c]
    have he : x.c + y.c + y.b * x.a + (x.b + y.b) * i =
        (x.c + x.b*i) + (y.c + y.b*(i+x.a)) := by ring
    rw [he, ofAdd_add, map_mul, Units.val_mul, add_assoc, mul_assoc]

theorem H.repHom_inj {p : ℕ} (χ : Multiplicative (ZMod p) →* ℂˣ)
    (hc : Function.Injective χ) : Function.Injective (H.repHom χ) := by
  classical
  intro x y h
  have he (f : ZMod p → ℂ) (i : ZMod p) :
      (χ (Multiplicative.ofAdd (x.c + x.b*i)) : ℂ) * f (i+x.a) =
      (χ (Multiplicative.ofAdd (y.c + y.b*i)) : ℂ) * f (i+y.a) :=
    congrArg (fun L : Module.End ℂ (ZMod p → ℂ) => L f i) h
  have c : x.c = y.c := by
    apply Multiplicative.ofAdd.injective
    apply hc
    apply Units.ext
    simpa using he (fun _ => 1) 0
  have b : x.b = y.b := by
    have h' := he (fun _ => 1) 1
    simp only [mul_one] at h'
    have h'' := Multiplicative.ofAdd.injective (hc (Units.ext h'))
    exact add_left_cancel (c ▸ h'')
  have a : x.a = y.a := by
    by_contra hn
    have h' := he (fun i => if i = x.a then 1 else 0) 0
    simp [Ne.symm hn] at h'
  exact H.eq_of_fields a b c

end OMA.Aux_mo_427557

namespace OMA.Aux_mo_427557

open OMA.S_mo_427557
open scoped commutatorElement

theorem H.sep_p (p : ℕ) [Fact p.Prime] : SeparatesUpTo (H p) p := by
  classical
  obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
    (Multiplicative (ZMod p)) ℂ
    (a := Multiplicative.ofAdd 1) (show (1 : ZMod p) ≠ 0 from one_ne_zero)
  have hcard : Nat.card (Multiplicative (ZMod p)) = p := by simp
  let : Fact (Nat.card (Multiplicative (ZMod p))).Prime := ⟨hcard.symm ▸ Fact.out⟩
  have hinj : Function.Injective χ := by
    apply (MonoidHom.ker_eq_bot_iff χ).mp
    rcases χ.ker.eq_bot_or_eq_top_of_prime_card with h | h
    · exact h
    · exfalso
      apply hχ
      show Multiplicative.ofAdd 1 ∈ χ.ker
      rw [h]
      trivial
  let e : ZMod p ≃ Fin p := (Fintype.equivFin (ZMod p)).trans (Equiv.cast (congrArg Fin (ZMod.card p)))
  let r := (Units.mapEquiv (Matrix.reindexRingEquiv (R := ℂ) e).toMulEquiv).toMonoidHom.comp
    ((Matrix.GeneralLinearGroup.toLin (n := ZMod p) (R := ℂ)).symm.toMonoidHom.comp
      (H.repHom χ).toHomUnits)
  intro g hg
  refine ⟨p, le_rfl, r, ?_⟩
  intro h
  apply hg
  apply H.repHom_inj χ hinj
  have he := (Units.mapEquiv (Matrix.reindexRingEquiv (R := ℂ) e).toMulEquiv).injective
    (h.trans (map_one r).symm)
  have he' := (Matrix.GeneralLinearGroup.toLin (n := ZMod p) (R := ℂ)).symm.injective he
  exact congrArg Units.val he'

theorem eigen_ne_one {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : Module.End ℂ V) {p : ℕ} (hp : p ≠ 0) (hpow : C ^ p = 1) (hne : C ≠ 1) :
    ∃ μ : ℂ, μ ≠ 1 ∧ C.HasEigenvalue μ := by
  classical
  have hss : C.IsSemisimple := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C (1 : ℂ) (by exact_mod_cast hp) one_ne_zero).squarefree
    simp [hpow]
  by_contra hn
  push Not at hn
  have he : ∀ μ : ℂ, C.eigenspace μ ≤ C.eigenspace 1 := by
    intro μ
    by_cases he : μ = 1
    · rw [he]
    · have hb : C.eigenspace μ = ⊥ := by
        exact not_not.mp (fun h => hn μ he h)
      rw [hb]
      exact bot_le
  have ht : C.eigenspace 1 = ⊤ := by
    apply top_unique
    rw [← hss.iSup_eigenspace_eq_top]
    exact iSup_le he
  apply hne
  ext x
  have hx : x ∈ C.eigenspace 1 := by rw [ht]; trivial
  simpa using Module.End.mem_eigenspace_iff.mp hx

theorem H.lower {p d : ℕ} [Fact p.Prime]
    (r : H p →* Matrix.GeneralLinearGroup (Fin d) ℂ) (h : r (H.z p) ≠ 1) :
    p ≤ d := by
  classical
  let R : H p →* Module.End ℂ (Fin d → ℂ) :=
    (Units.coeHom _).comp ((Matrix.GeneralLinearGroup.toLin (n := Fin d) (R := ℂ)).toMonoidHom.comp r)
  let C := R (H.z p)
  have hC : C ≠ 1 := by
    intro he
    apply h
    apply (Matrix.GeneralLinearGroup.toLin (n := Fin d) (R := ℂ)).injective
    apply Units.ext
    rw [map_one]
    exact he
  have hCp : C ^ p = 1 := by
    rw [show C = R (H.z p) from rfl, ← map_pow, H.z_pow, map_one]
  obtain ⟨μ, hμ, he⟩ := eigen_ne_one C (Fact.out : p.Prime).ne_zero hCp hC
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  have hμp : μ ^ p = 1 := by
    have hh := hv.pow_apply p
    rw [hCp] at hh
    have := (smul_left_injective ℂ hv.2) (show μ ^ p • v = (1 : ℂ) • v by simpa using hh.symm)
    exact this
  let E := C.eigenspace μ
  have hE (x : H p) : ∀ v ∈ E, R x v ∈ E := by
    have hc : Commute C (R x) :=
      (show Commute (H.z p) x from (Subgroup.mem_center_iff.mp (H.central (H.z p) rfl rfl) x).symm).map R
    exact Module.End.mapsTo_genEigenspace_of_comm hc μ 1
  let RE : H p →* Module.End ℂ E :=
    { toFun := fun x => (R x).restrict (hE x)
      map_one' := by
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        exact congrArg (fun L : Module.End ℂ (Fin d → ℂ) => L v) (map_one R)
      map_mul' := by
        intro x y
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        exact congrArg (fun L : Module.End ℂ (Fin d → ℂ) => L v) (map_mul R x y) }
  have hRE : RE (H.z p) = μ • (1 : Module.End ℂ E) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact Module.End.mem_eigenspace_iff.mp v.property
  let D := (LinearMap.det.comp RE).toHomUnits
  have hd : D (H.z p) = 1 := by
    rw [← H.commutator_eq, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  have hd' : μ ^ Module.finrank ℂ E = 1 := by
    have hd'' := congrArg Units.val hd
    change LinearMap.det (RE (H.z p)) = 1 at hd''
    rw [hRE, LinearMap.det_smul, map_one, mul_one] at hd''
    exact hd''
  have hord : orderOf μ = p := orderOf_eq_prime hμp hμ
  have hdiv : p ∣ Module.finrank ℂ E := hord ▸ orderOf_dvd_of_pow_eq_one hd'
  have hpos : 0 < Module.finrank ℂ E := by
    have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr he
    exact Module.finrank_pos
  have hle : Module.finrank ℂ E ≤ d := by
    simpa using Submodule.finrank_le E
  exact (Nat.le_of_dvd hpos hdiv).trans hle

theorem H.example (p : ℕ) (hp : p.Prime) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G),
        Fintype.card G = p ^ 3 ∧
        commutator G ≤ Subgroup.center G ∧
        commutator G ≠ ⊥ ∧
        IsLeast {n : ℕ | SeparatesUpTo G n} p := by
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨H p, inferInstance, inferInstance, ?_, H.comm_le_center p, H.comm_ne_bot p,
    H.sep_p p, ?_⟩
  · rw [Fintype.card_congr (H.equivProd p)]
    simp [pow_succ, mul_assoc]
  · intro n hn
    obtain ⟨d, hd, r, hr⟩ := hn (H.z p) H.z_ne_one
    exact (H.lower r hr).trans hd

end OMA.Aux_mo_427557

theorem OMA.solution : type_of% @OMA.S_mo_427557.main := by
  exact ⟨OMA.Aux_mo_427557.least_sep, OMA.Aux_mo_427557.dim_one,
    OMA.Aux_mo_427557.sep_prod, OMA.Aux_mo_427557.H.example⟩
