import OMAStatements.S_mo_177678
import Mathlib

namespace X177678
open OMA.S_mo_177678 FreeAbelianGroup

theorem surj (n : ℤ) (hn : n ≠ 0) : Function.Surjective (fun a : Additive ℂˣ => n • a) := by
  intro w
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul w : ℂˣ) : ℂ) (Int.natAbs_pos.mpr hn)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (Int.natAbs_pos.mpr hn).ne'] at hz
    exact (Additive.toMul w).ne_zero hz.symm
  set u := Units.mk0 z hz0
  have hu : u ^ n.natAbs = Additive.toMul w := Units.ext (by simp [u, hz])
  rcases Int.natAbs_eq n with h | h
  · refine ⟨Additive.ofMul u, ?_⟩
    simp only
    rw [← ofMul_zpow, h, zpow_natCast, hu]
    rfl
  · refine ⟨Additive.ofMul u⁻¹, ?_⟩
    simp only
    rw [← ofMul_zpow, h, zpow_neg, zpow_natCast, inv_pow, inv_inv, hu]
    rfl

noncomputable instance : DivisibleBy (Additive ℂˣ) ℤ := divisibleByOfSMulRightSurj _ _ (fun {n} hn => surj n hn)

theorem cocycle_sub {G : Type*} [Group G] (a : G × G → Additive ℂˣ) (ha : Cocycle a)
    (c : G → Additive ℂˣ) : Cocycle (fun p => a p - (c p.1 + c p.2 - c (p.1 * p.2))) := by
  intro x y z
  simp only
  rw [sub_add_sub_comm, sub_add_sub_comm, ha x y z, mul_assoc]
  abel

theorem rel_le {G : Type*} [Group G] (a : G × G → Additive ℂˣ) (ha : Cocycle a) :
    relations G ≤ (FreeAbelianGroup.lift a).ker := by
  unfold relations
  rw [AddSubgroup.closure_le]
  rintro r ⟨x, y, z, rfl⟩
  simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_add, lift_apply_of]
  rw [ha x y z, sub_self]

end X177678

open OMA.S_mo_177678 FreeAbelianGroup in
theorem OMA.solution : type_of% @OMA.S_mo_177678.main := by
  intro G _ _ K b hb
  intro j
  constructor
  · intro h
    let f0 := QuotientAddGroup.lift j.ker (FreeAbelianGroup.lift b) h
    let e := QuotientAddGroup.quotientKerEquivRange j
    let g : j.range →+ Additive ℂˣ := f0.comp e.symm.toAddMonoidHom
    obtain ⟨Φ, hΦ⟩ := Module.Baer.extension_property_addMonoidHom (Module.Baer.of_divisible _)
      j.range.subtype Subtype.val_injective g
    refine ⟨fun p => Φ (QuotientAddGroup.mk (of p)), ?_, fun _ => 0, ?_⟩
    · intro x y z
      have hr : (of (x, y) + of (x * y, z) - (of (x, y * z) + of (y, z)) :
          FreeAbelianGroup (G × G)) ∈ relations G :=
        AddSubgroup.subset_closure ⟨x, y, z, rfl⟩
      have h0 : (QuotientAddGroup.mk (of (x, y) + of (x * y, z) - (of (x, y * z) + of (y, z))) :
          FreeAbelianGroup (G × G) ⧸ relations G) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hr
      have := congrArg Φ h0
      simp only [QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub, map_add, map_sub, map_zero] at this
      exact sub_eq_zero.mp this
    · intro x y
      have hj : j (of (x, y)) = QuotientAddGroup.mk (of ((x : G), (y : G))) := by
        simp [j, FreeAbelianGroup.map_of_apply]
      have key : Φ (QuotientAddGroup.mk (of ((x : G), (y : G)))) = b (x, y) := by
        have h1 := DFunLike.congr_fun hΦ ⟨j (of (x, y)), ⟨of (x, y), rfl⟩⟩
        simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddSubgroup.coe_subtype] at h1
        rw [← hj, h1]
        simp only [g, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
        have : e.symm ⟨j (of (x, y)), ⟨of (x, y), rfl⟩⟩ =
            QuotientAddGroup.mk (of (x, y)) := by
          rw [AddEquiv.symm_apply_eq]
          rfl
        rw [this]
        simp [f0]
      simp [key]
  · rintro ⟨a, ha, c, hc⟩
    classical
    let c' : G → Additive ℂˣ := fun g => if hg : g ∈ K then c ⟨g, hg⟩ else 0
    let a' : G × G → Additive ℂˣ := fun p => a p - (c' p.1 + c' p.2 - c' (p.1 * p.2))
    have ha' : Cocycle a' := X177678.cocycle_sub a ha c'
    have hab : ∀ x y : K, a' ((x : G), (y : G)) = b (x, y) := by
      intro x y
      have := hc x y
      simp only [a', c', dif_pos x.2, dif_pos y.2, dif_pos (K.mul_mem x.2 y.2)]
      rw [← sub_eq_zero]
      rw [← sub_eq_zero] at this
      rw [← this]
      simp only [Subtype.coe_eta]
      have hxy : (⟨(x : G) * y, K.mul_mem x.2 y.2⟩ : K) = x * y := rfl
      rw [hxy]
      abel
    let Ψ := QuotientAddGroup.lift (relations G) (FreeAbelianGroup.lift a') (X177678.rel_le a' ha')
    have hcomp : (FreeAbelianGroup.lift b) = Ψ.comp j := by
      ext p
      simp [Ψ, j, FreeAbelianGroup.map_of_apply, hab]
    intro w hw
    rw [AddMonoidHom.mem_ker] at hw ⊢
    rw [hcomp, AddMonoidHom.comp_apply, hw, map_zero]
