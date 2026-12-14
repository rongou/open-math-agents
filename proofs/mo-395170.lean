import OMAStatements.S_mo_395170
import Mathlib

namespace OMA.W207

theorem pi_ext {I : Type} [Fintype I] [DecidableEq I] {Mz : Type} [CommGroup Mz] {N : Type}
    [Group N] (g h : (I → Mz) →* N)
    (H : ∀ i x, g (Pi.mulSingle i x) = h (Pi.mulSingle i x)) : g = h := by
  ext f
  rw [← Finset.univ_prod_mulSingle f]
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, map_mul, map_mul, H, ih]

abbrev Z := Multiplicative ℤ
abbrev Q (p : ℕ) := Multiplicative (ZMod p)
abbrev C (p : ℕ) := Monoid.Coprod Z (Q p)
abbrev N (p : ℕ) : Subgroup (C p) := OMA.S_mo_395170.relationSubgroup p
abbrev L (p : ℕ) := C p ⧸ N p
abbrev W (p : ℕ) := RegularWreathProduct Z (Q p)

def α (p : ℕ) : Z →* W p where
  toFun z := ⟨Pi.mulSingle 1 z, 1⟩
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext x
    · simp [RegularWreathProduct.mul_def, Pi.mulSingle_mul]
    · simp [RegularWreathProduct.mul_def]

def Φ (p : ℕ) : C p →* W p := Monoid.Coprod.lift (α p) RegularWreathProduct.inl

theorem Φ_right (p : ℕ) (c : C p) : (Φ p c).right = Monoid.Coprod.snd c := by
  have : (RegularWreathProduct.rightHom).comp (Φ p) = Monoid.Coprod.snd := by
    apply Monoid.Coprod.hom_ext
    · ext; simp [Φ, α, RegularWreathProduct.rightHom]
    · ext q; simp [Φ, RegularWreathProduct.rightHom]
  exact DFunLike.congr_fun this c

theorem base_comm (p : ℕ) (w v : W p) (hw : w.right = 1) (hv : v.right = 1) : w * v = v * w := by
  ext x
  · simp [RegularWreathProduct.mul_def, hw, hv, mul_comm]
  · simp [RegularWreathProduct.mul_def, hw, hv]

theorem hN (p : ℕ) : N p ≤ (Φ p).ker := by
  rw [N, OMA.S_mo_395170.relationSubgroup, Subgroup.commutator_le]
  intro a ha b hb
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  apply base_comm
  · rw [Φ_right]; exact ha
  · rw [Φ_right]; exact hb

def Φb (p : ℕ) : L p →* W p := QuotientGroup.lift (N p) (Φ p) (hN p)

def ι (p : ℕ) : Q p →* L p := (QuotientGroup.mk' (N p)).comp Monoid.Coprod.inr

def ϕ (p : ℕ) (x : Q p) : Z →* L p :=
  (QuotientGroup.mk' (N p)).comp
    ((MulAut.conj (Monoid.Coprod.inr x : C p)).toMonoidHom.comp Monoid.Coprod.inl)

theorem ϕ_apply (p : ℕ) (x : Q p) (z : Z) :
    ϕ p x z = ((Monoid.Coprod.inr x * Monoid.Coprod.inl z * (Monoid.Coprod.inr x)⁻¹ : C p) : L p) := by
  simp [ϕ]

theorem mem_K (p : ℕ) (x : Q p) (z : Z) :
    (Monoid.Coprod.inr x * Monoid.Coprod.inl z * (Monoid.Coprod.inr x)⁻¹ : C p) ∈
      (OMA.S_mo_395170.filling p).ker := by
  simp [OMA.S_mo_395170.filling]

theorem comm_K (p : ℕ) (a b : C p) (ha : a ∈ (OMA.S_mo_395170.filling p).ker)
    (hb : b ∈ (OMA.S_mo_395170.filling p).ker) : Commute (a : L p) (b : L p) := by
  rw [← commutatorElement_eq_one_iff_commute]
  have := Subgroup.commutator_mem_commutator ha hb
  rw [← QuotientGroup.eq_one_iff] at this
  simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv, commutatorElement_def] using this

theorem hcomm (p : ℕ) : Pairwise fun x y : Q p => ∀ a b, Commute (ϕ p x a) (ϕ p y b) := by
  intro x y _ a b
  rw [ϕ_apply, ϕ_apply]
  exact comm_K p _ _ (mem_K p x a) (mem_K p y b)

variable (p : ℕ) [NeZero p]

def B : (Q p → Z) →* L p := MonoidHom.noncommPiCoprod (N := fun _ => Z) (ϕ p) (hcomm p)

def shift (q : Q p) : (Q p → Z) →* (Q p → Z) where
  toFun g x := g (q⁻¹ * x)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem conj_B (q : Q p) (g : Q p → Z) : ι p q * B p g = B p (fun x => g (q⁻¹ * x)) * ι p q := by
  have h : (MulAut.conj (ι p q)).toMonoidHom.comp (B p) = (B p).comp (shift p q) := by
    apply pi_ext
    intro x z
    have hs : shift p q (Pi.mulSingle x z) = Pi.mulSingle (q * x) z := by
      funext y
      simp only [shift, MonoidHom.coe_mk, OneHom.coe_mk, Pi.mulSingle_apply, inv_mul_eq_iff_eq_mul]
    simp only [MonoidHom.comp_apply, hs, B, MonoidHom.noncommPiCoprod_mulSingle, ϕ_apply,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ι, QuotientGroup.coe_mk',
      QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul]
    group
  have := DFunLike.congr_fun h g
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at this
  change _ = B p (shift p q g) * _
  rw [← this]
  group

def Ψ : W p →* L p where
  toFun w := B p w.left * ι p w.right
  map_one' := by simp
  map_mul' a b := by
    simp only [RegularWreathProduct.mul_def, map_mul]
    rw [mul_assoc, ← mul_assoc (B p _) (ι p a.right), ← conj_B]
    group

theorem Ψ_Φb : (Ψ p).comp (Φb p) = MonoidHom.id _ := by
  apply QuotientGroup.monoidHom_ext
  apply Monoid.Coprod.hom_ext
  · ext
    simp [Ψ, Φb, Φ, α, B, ϕ_apply, ι]
  · ext q
    simp [Ψ, Φb, Φ, B, ι]

def β : (Q p → Z) →* W p where
  toFun f := ⟨f, 1⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp [RegularWreathProduct.mul_def]

theorem Φb_B : (Φb p).comp (B p) = β p := by
  apply pi_ext
  intro x z
  simp only [MonoidHom.comp_apply, B, MonoidHom.noncommPiCoprod_mulSingle, ϕ_apply, Φb,
    QuotientGroup.lift_mk, map_mul, map_inv, Φ, Monoid.Coprod.lift_apply_inl,
    Monoid.Coprod.lift_apply_inr, β, MonoidHom.coe_mk, OneHom.coe_mk]
  ext y
  · simp only [RegularWreathProduct.mul_def, RegularWreathProduct.inv_left,
      RegularWreathProduct.inv_right, RegularWreathProduct.left_inl,
      RegularWreathProduct.right_inl, α, MonoidHom.coe_mk, OneHom.coe_mk]
    simp only [Pi.mul_apply, one_mul, mul_one, Pi.mulSingle_apply,
      inv_mul_eq_one]
    split_ifs <;> simp_all [eq_comm]
  · simp [RegularWreathProduct.mul_def, α]

theorem Φb_Ψ : (Φb p).comp (Ψ p) = MonoidHom.id _ := by
  ext w
  · have h := DFunLike.congr_fun (Φb_B p) w.left
    simp only [MonoidHom.comp_apply] at h
    simp only [MonoidHom.comp_apply, Ψ, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, h]
    simp [β, ι, Φb, Φ, RegularWreathProduct.mul_def]
  · have h := DFunLike.congr_fun (Φb_B p) w.left
    simp only [MonoidHom.comp_apply] at h
    simp only [MonoidHom.comp_apply, Ψ, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, h]
    simp [β, ι, Φb, Φ, RegularWreathProduct.mul_def]

def iso : L p ≃* W p := MonoidHom.toMulEquiv (Φb p) (Ψ p) (Ψ_Φb p) (Φb_Ψ p)


theorem sub1 (a b : Q 1) : a = b := by
  apply Multiplicative.toAdd.injective
  exact Subsingleton.elim _ _

def W1 : W 1 →* Z where
  toFun w := w.left 1
  map_one' := rfl
  map_mul' a b := by
    simp only [RegularWreathProduct.mul_def, Pi.mul_apply]
    rw [sub1 (a.right⁻¹ * 1) 1]

def Z1 : Z →* W 1 where
  toFun z := ⟨fun _ => z, 1⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp [RegularWreathProduct.mul_def]

def isoW1 : W 1 ≃* Z := MonoidHom.toMulEquiv W1 Z1
  (by
    ext w x
    · change w.left 1 = w.left x
      rw [sub1 x 1]
    · exact sub1 _ _)
  (by ext; rfl)

def isoC1 : C 1 ≃* Z := MonoidHom.toMulEquiv Monoid.Coprod.fst Monoid.Coprod.inl
  (by
    apply Monoid.Coprod.hom_ext
    · ext; rfl
    · apply MonoidHom.ext
      intro q
      change Monoid.Coprod.inl (1 : Z) = (Monoid.Coprod.inr q : C 1)
      rw [map_one, sub1 q 1, map_one])
  (by ext; rfl)

theorem not_iso (p : ℕ) (hp : 1 < p) (e : L p ≃* C p) : False := by
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨hp⟩
  let g : Q p := Multiplicative.ofAdd (1 : ZMod p)
  have hg : g ≠ 1 := by
    intro h
    have : (1 : ZMod p) = 0 := congrArg Multiplicative.toAdd h
    exact one_ne_zero this
  let τ : Equiv.Perm (Option (Q p)) := Equiv.swap none (some 1)
  let ψ0 : C p →* Equiv.Perm (Option (Q p)) :=
    Monoid.Coprod.lift (zpowersHom (Equiv.Perm (Option (Q p))) τ) (MulAction.toPermHom (Q p) (Option (Q p)))
  let F : (C p →* Equiv.Perm (Option (Q p))) → (C p →* Equiv.Perm (Option (Q p))) := fun ψ => (ψ.comp e.toMonoidHom).comp (QuotientGroup.mk' (N p))
  have hF : Function.Injective F := by
    intro ψ ψ' h
    have h1 : ψ.comp e.toMonoidHom = ψ'.comp e.toMonoidHom := QuotientGroup.monoidHom_ext _ h
    apply MonoidHom.ext
    intro c
    have := DFunLike.congr_fun h1 (e.symm c)
    simpa using this
  have hfin : Finite (C p →* Equiv.Perm (Option (Q p))) := by
    refine Finite.of_injective (fun ψ : C p →* Equiv.Perm (Option (Q p)) => (ψ (Monoid.Coprod.inl (Multiplicative.ofAdd 1)),
      fun q : Q p => ψ (Monoid.Coprod.inr q))) ?_
    intro ψ ψ' h
    simp only [Prod.mk.injEq] at h
    apply Monoid.Coprod.hom_ext
    · exact MonoidHom.ext_mint h.1
    · apply MonoidHom.ext
      intro q
      exact congrFun h.2 q
  obtain ⟨ψ, hψ⟩ := (Finite.injective_iff_surjective.mp hF) ψ0
  let t : C p := Monoid.Coprod.inl (Multiplicative.ofAdd 1)
  let s : C p := Monoid.Coprod.inr g
  have ht : t ∈ (OMA.S_mo_395170.filling p).ker := by simp [t, OMA.S_mo_395170.filling]
  have hu : s * t * s⁻¹ ∈ (OMA.S_mo_395170.filling p).ker := by
    simp [s, t, OMA.S_mo_395170.filling]
  have hx := Subgroup.commutator_mem_commutator ht hu
  rw [commutatorElement_def] at hx
  have h1 : ψ0 (t * (s * t * s⁻¹) * t⁻¹ * (s * t * s⁻¹)⁻¹) = 1 := by
    rw [← hψ]
    simp only [F, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
    rw [(QuotientGroup.eq_one_iff _).mpr hx, map_one, map_one]
  simp only [map_mul, map_inv] at h1
  rw [← commutatorElement_def, commutatorElement_eq_one_iff_mul_comm] at h1
  let P : Equiv.Perm (Option (Q p)) := MulAction.toPerm g
  have hP0 : P none = none := by
    show g • (none : Option (Q p)) = none
    rfl
  have hP1 : P (some 1) = some g := by
    show g • (some 1 : Option (Q p)) = some g
    rw [Option.smul_some, smul_eq_mul, mul_one]
  have hP2 : P (some g⁻¹) = some 1 := by
    show g • (some g⁻¹ : Option (Q p)) = some 1
    rw [Option.smul_some, smul_eq_mul, mul_inv_cancel]
  have hQ0 : P⁻¹ none = none := by rw [Equiv.Perm.inv_eq_iff_eq, hP0]
  have hQ1 : P⁻¹ (some 1) = some g⁻¹ := by rw [Equiv.Perm.inv_eq_iff_eq, hP2]
  have hgi : g⁻¹ ≠ 1 := inv_ne_one.mpr hg
  have hne1 : (some g : Option (Q p)) ≠ none := by simp
  have hne2 : (some g : Option (Q p)) ≠ some 1 := by simpa using hg
  have hne3 : (some g⁻¹ : Option (Q p)) ≠ none := by simp
  have hne4 : (some g⁻¹ : Option (Q p)) ≠ some 1 := by simpa using hgi
  have hτ0 : τ none = some 1 := Equiv.swap_apply_left _ _
  have hτg : τ (some g) = some g := Equiv.swap_apply_of_ne_of_ne hne1 hne2
  have hτg' : τ (some g⁻¹) = some g⁻¹ := Equiv.swap_apply_of_ne_of_ne hne3 hne4
  have hl : ψ0 (Monoid.Coprod.inl (Multiplicative.ofAdd 1)) = τ := by
    simp [ψ0]
  have hr : ψ0 (Monoid.Coprod.inr g) = P := by
    simp only [ψ0, Monoid.Coprod.lift_apply_inr]; rfl
  rw [show ψ0 t = τ from hl, show ψ0 s = P from hr] at h1
  have h2 : (τ * (P * τ * P⁻¹)) none = (P * τ * P⁻¹ * τ) none := by rw [h1]
  simp only [Equiv.Perm.coe_mul, Function.comp_apply] at h2
  rw [hQ0, hτ0, hP1, hτg, hQ1, hτg', hP2] at h2
  exact hne2 h2

end OMA.W207

theorem OMA.solution : type_of% @OMA.S_mo_395170.main := by
  intro p hp
  have : NeZero p := ⟨by omega⟩
  refine ⟨⟨OMA.W207.iso p⟩, ?_⟩
  constructor
  · rintro ⟨e⟩
    by_contra h
    exact OMA.W207.not_iso p (by omega) e
  · rintro rfl
    exact ⟨((OMA.W207.iso 1).trans OMA.W207.isoW1).trans OMA.W207.isoC1.symm⟩
