import OMAStatements.S_mo_260117
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.Zsqrtd.Basic

open OMA.S_mo_260117

namespace OMA.P_mo_260117

universe u v

lemma card_ne_zero {k : Type u} [Field k] [CharZero k] {G : Type v} [Group G] [Fintype G] :
    (Nat.card G : k) ≠ 0 := by
  have hpos : 0 < Nat.card G := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)

noncomputable instance instInvertibleCard {k : Type u} [Field k] [CharZero k] {G : Type v}
    [Group G] [Fintype G] : Invertible (Nat.card G : k) :=
  invertibleOfNonzero (card_ne_zero (k := k) (G := G))

section Part1A

variable {k : Type u} {G : Type v} {V : Type u}
  [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- The G-action on bilinear forms on V: (g • B)(v, w) = B(g⁻¹ v, g⁻¹ w). -/
def bilinRep (ρ : Representation k G V) : Representation k G (LinearMap.BilinForm k V) where
  toFun g :=
    { toFun := fun B =>
        LinearMap.mk₂ k (fun v w => B (ρ g⁻¹ v) (ρ g⁻¹ w))
          (fun v₁ v₂ w => by simp)
          (fun c v w => by simp)
          (fun v w₁ w₂ => by simp)
          (fun c v w => by simp)
      map_add' := fun B₁ B₂ => by ext v w; simp
      map_smul' := fun c B => by ext v w; simp }
  map_one' := by ext B v w; simp
  map_mul' := fun g h => by
    ext B v w
    change B (ρ (g * h)⁻¹ v) (ρ (g * h)⁻¹ w) = B (ρ h⁻¹ (ρ g⁻¹ v)) (ρ h⁻¹ (ρ g⁻¹ w))
    rw [mul_inv_rev, map_mul]
    rfl

@[simp]
lemma bilinRep_apply (ρ : Representation k G V) (g : G) (B : LinearMap.BilinForm k V) (v w : V) :
    bilinRep ρ g B v w = B (ρ g⁻¹ v) (ρ g⁻¹ w) := rfl

variable (k V) in
/-- Swap involution on bilinear forms: (swap B)(v, w) = B(w, v). -/
def bilinSwap : LinearMap.BilinForm k V →ₗ[k] LinearMap.BilinForm k V where
  toFun B :=
    LinearMap.mk₂ k (fun v w => B w v)
      (fun v₁ v₂ w => by simp)
      (fun c v w => by simp)
      (fun v w₁ w₂ => by simp)
      (fun c v w => by simp)
  map_add' B₁ B₂ := by ext v w; simp
  map_smul' c B := by ext v w; simp

@[simp]
lemma bilinSwap_apply (B : LinearMap.BilinForm k V) (v w : V) :
    bilinSwap k V B v w = B w v := rfl

variable [Fintype G]

/-- Averaging operator on bilinear forms. -/
noncomputable def avgBilin (ρ : Representation k G V) :
    LinearMap.BilinForm k V →ₗ[k] LinearMap.BilinForm k V :=
  (Nat.card G : k)⁻¹ • ∑ g : G, bilinRep ρ g

lemma avgBilin_apply (ρ : Representation k G V) (B : LinearMap.BilinForm k V) (v w : V) :
    avgBilin ρ B v w = (Nat.card G : k)⁻¹ * ∑ g : G, B (ρ g⁻¹ v) (ρ g⁻¹ w) := by
  rw [avgBilin]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, bilinRep_apply, smul_eq_mul]

lemma avgBilin_inv [CharZero k] (ρ : Representation k G V) (B : LinearMap.BilinForm k V)
    (h : IsInvariantBilin ρ B) : avgBilin ρ B = B := by
  ext v w
  rw [avgBilin_apply]
  simp_rw [show ∀ g : G, B (ρ g⁻¹ v) (ρ g⁻¹ w) = B v w from fun g => h g⁻¹ v w]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← Nat.card_eq_fintype_card,
    inv_mul_cancel₀ (card_ne_zero (k := k) (G := G)), one_mul]

lemma avgBilin_isInv (ρ : Representation k G V) (B : LinearMap.BilinForm k V) :
    IsInvariantBilin ρ (avgBilin ρ B) := by
  intro h v w
  rw [avgBilin_apply, avgBilin_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ (fun g => ?_)
  simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]

lemma swap_isInv (ρ : Representation k G V) (B : LinearMap.BilinForm k V)
    (h : IsInvariantBilin ρ B) : IsInvariantBilin ρ (bilinSwap k V B) := by
  intro g v w
  simp [h g w v]

variable [CharZero k]

/-- Projection onto invariant symmetric forms. -/
noncomputable def projSym (ρ : Representation k G V) :
    LinearMap.BilinForm k V →ₗ[k] LinearMap.BilinForm k V :=
  (2 : k)⁻¹ • (((LinearMap.id : LinearMap.BilinForm k V →ₗ[k] LinearMap.BilinForm k V) +
    bilinSwap k V) ∘ₗ avgBilin ρ)

/-- Projection onto invariant alternating forms. -/
noncomputable def projAlt (ρ : Representation k G V) :
    LinearMap.BilinForm k V →ₗ[k] LinearMap.BilinForm k V :=
  (2 : k)⁻¹ • (((LinearMap.id : LinearMap.BilinForm k V →ₗ[k] LinearMap.BilinForm k V) +
    (-1 : k) • bilinSwap k V) ∘ₗ avgBilin ρ)

lemma projSym_isProj (ρ : Representation k G V) :
    LinearMap.IsProj (invSymBilinSubmodule ρ) (projSym ρ) where
  map_mem B := by
    have hA := avgBilin_isInv ρ B
    refine ⟨fun g v w => ?_, fun v w => ?_⟩
    · simp only [projSym, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.id_apply, bilinSwap_apply, hA g v w, hA g w v]
    · simp only [projSym, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.id_apply, bilinSwap_apply, smul_eq_mul]
      ring
  map_id B hB := by
    obtain ⟨hinv, hsym⟩ := hB
    ext v w
    simp only [projSym, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.id_apply, bilinSwap_apply, smul_eq_mul, avgBilin_inv ρ B hinv]
    rw [hsym w v]
    ring

lemma projAlt_isProj (ρ : Representation k G V) :
    LinearMap.IsProj (invAltBilinSubmodule ρ) (projAlt ρ) where
  map_mem B := by
    have hA := avgBilin_isInv ρ B
    refine ⟨fun g v w => ?_, fun v w => ?_⟩
    · simp only [projAlt, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.id_apply, bilinSwap_apply, hA g v w, hA g w v]
    · simp only [projAlt, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.id_apply, bilinSwap_apply, smul_eq_mul]
      ring
  map_id B hB := by
    obtain ⟨hinv, halt⟩ := hB
    ext v w
    simp only [projAlt, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.id_apply, bilinSwap_apply, smul_eq_mul, avgBilin_inv ρ B hinv]
    rw [halt w v]
    ring

variable [FiniteDimensional k V]

lemma projSym_eq_projAlt_add (ρ : Representation k G V) :
    projSym ρ = projAlt ρ + (Nat.card G : k)⁻¹ • ∑ g : G, bilinSwap k V ∘ₗ bilinRep ρ g := by
  ext B v w
  simp only [projSym, projAlt, avgBilin, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, LinearMap.sum_apply,
    bilinSwap_apply, smul_eq_mul, bilinRep_apply]
  ring

/-- Coordinate equivalence between BilinForm k V and (Fin n × Fin n → k) given a basis. -/
noncomputable def bilinToCoord {n : ℕ} (b : Module.Basis (Fin n) k V) :
    LinearMap.BilinForm k V ≃ₗ[k] (Fin n × Fin n → k) where
  toFun B p := B (b p.1) (b p.2)
  map_add' B₁ B₂ := by ext p; simp
  map_smul' c B := by ext p; simp
  invFun f :=
    LinearMap.mk₂ k (fun v w => ∑ i : Fin n, ∑ j : Fin n, b.repr v i * b.repr w j * f (i, j))
      (fun v₁ v₂ w => by
        simp only [map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib])
      (fun c v w => by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
      (fun v w₁ w₂ => by
        simp only [map_add, Finsupp.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
      (fun c v w => by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        ring)
  left_inv B := by
    ext v w
    simp only [LinearMap.mk₂_apply]
    conv_rhs => rw [← b.sum_repr v, ← b.sum_repr w]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  right_inv f := by
    ext ⟨i, j⟩
    simp only [LinearMap.mk₂_apply, Module.Basis.repr_self, Finsupp.single_apply,
      ite_mul, one_mul, zero_mul]
    rw [Fintype.sum_eq_single i (fun x hx => by simp [Ne.symm hx]),
      Fintype.sum_eq_single j (fun x hx => by simp [Ne.symm hx])]
    simp

lemma trace_conj_swap (ρ : Representation k G V) (g : G) :
    LinearMap.trace k (Fin (Module.finrank k V) × Fin (Module.finrank k V) → k)
      ((bilinToCoord (Module.finBasis k V)).conj (bilinSwap k V ∘ₗ bilinRep ρ g)) =
      ρ.character (g⁻¹ * g⁻¹) := by
  classical
  let b := Module.finBasis k V
  let n := Module.finrank k V
  let e := bilinToCoord b
  change LinearMap.trace k (Fin n × Fin n → k) (e.conj (bilinSwap k V ∘ₗ bilinRep ρ g)) = _
  rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin n × Fin n)), Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  have hterm : ∀ p : Fin n × Fin n,
      (e.conj (bilinSwap k V ∘ₗ bilinRep ρ g)) (Pi.single p 1) p =
        b.repr (ρ g⁻¹ (b p.2)) p.1 * b.repr (ρ g⁻¹ (b p.1)) p.2 := by
    intro ⟨a, c⟩
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      e, bilinToCoord, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.coe_symm_mk, bilinRep_apply, bilinSwap_apply, LinearMap.mk₂_apply]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single c]
    · simp
    · intro j _ hj
      simp [Pi.single_apply, hj]
    · intro h; exact absurd (Finset.mem_univ c) h
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      simp [Pi.single_apply, hi]
    · intro h; exact absurd (Finset.mem_univ a) h
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  have hchar : ρ.character (g⁻¹ * g⁻¹) =
      ∑ a : Fin n, b.repr (ρ g⁻¹ (ρ g⁻¹ (b a))) a := by
    rw [Representation.character, LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, map_mul, Module.End.mul_apply]
    rfl
  rw [hchar]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  conv_rhs => rw [← b.sum_repr (ρ g⁻¹ (b a))]
  simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  ring

lemma isProj_conj {M N : Type u} [AddCommMonoid M] [Module k M] [AddCommMonoid N] [Module k N]
    (e : M ≃ₗ[k] N) {p : Submodule k M} {f : M →ₗ[k] M} (hf : LinearMap.IsProj p f) :
    LinearMap.IsProj (p.map (e : M →ₗ[k] N)) (e.conj f) where
  map_mem x := by
    rw [LinearEquiv.conj_apply_apply]
    exact Submodule.mem_map_of_mem (hf.map_mem _)
  map_id x hx := by
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    rw [LinearEquiv.conj_apply_apply]
    simp [hf.map_id y hy]

theorem part1a (ρ : Representation k G V) :
    frobeniusSchurIndicator ρ =
      (Module.finrank k (invSymBilinSubmodule ρ) : k) -
      (Module.finrank k (invAltBilinSubmodule ρ) : k) := by
  let b := Module.finBasis k V
  let n := Module.finrank k V
  let e := bilinToCoord b
  have hs : LinearMap.trace k (Fin n × Fin n → k) (e.conj (projSym ρ)) =
      (Module.finrank k (invSymBilinSubmodule ρ) : k) := by
    rw [(isProj_conj e (projSym_isProj ρ)).trace, LinearEquiv.finrank_map_eq]
  have ha : LinearMap.trace k (Fin n × Fin n → k) (e.conj (projAlt ρ)) =
      (Module.finrank k (invAltBilinSubmodule ρ) : k) := by
    rw [(isProj_conj e (projAlt_isProj ρ)).trace, LinearEquiv.finrank_map_eq]
  have hsw : ∀ g : G, LinearMap.trace k (Fin n × Fin n → k) (e.conj (bilinSwap k V ∘ₗ bilinRep ρ g)) =
      ρ.character (g⁻¹ * g⁻¹) := fun g => trace_conj_swap ρ g
  rw [← hs, ← ha, projSym_eq_projAlt_add, map_add, map_add, add_sub_cancel_left, map_smul,
    map_smul, map_sum, map_sum, smul_eq_mul]
  simp_rw [hsw]
  unfold frobeniusSchurIndicator
  congr 1
  exact (Fintype.sum_equiv (Equiv.inv G) _ _ (fun _ => rfl)).symm

end Part1A


section BilinSub

variable {k : Type u} {G : Type v} {V : Type u}
  [Field k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

lemma finrank_bilinSub_eq_zero_iff (p : Submodule k (LinearMap.BilinForm k V)) :
    Module.finrank k p = 0 ↔ ∀ B ∈ p, B = 0 := by
  rw [← LinearEquiv.finrank_map_eq (bilinToCoord (Module.finBasis k V)) p,
    Submodule.finrank_eq_zero]
  constructor
  · intro h B hB
    have hm : bilinToCoord (Module.finBasis k V) B ∈
        p.map (bilinToCoord (Module.finBasis k V) : _ →ₗ[k] _) := Submodule.mem_map_of_mem hB
    rw [h, Submodule.mem_bot] at hm
    exact (LinearEquiv.map_eq_zero_iff _).mp hm
  · intro h
    rw [Submodule.eq_bot_iff]
    rintro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    simp [h y hy]

variable [Fintype G] [CharZero k]

lemma avgBilin_isProj (ρ : Representation k G V) :
    LinearMap.IsProj (invBilinSubmodule ρ) (avgBilin ρ) where
  map_mem B := avgBilin_isInv ρ B
  map_id B hB := avgBilin_inv ρ B hB

lemma avgBilin_eq_add (ρ : Representation k G V) : avgBilin ρ = projSym ρ + projAlt ρ := by
  ext B v w
  simp only [projSym, projAlt, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.id_apply, bilinSwap_apply, smul_eq_mul]
  ring

lemma finrank_invBilin_eq_add (ρ : Representation k G V) :
    Module.finrank k (invBilinSubmodule ρ) =
      Module.finrank k (invSymBilinSubmodule ρ) + Module.finrank k (invAltBilinSubmodule ρ) := by
  let e := bilinToCoord (Module.finBasis k V)
  have h1 := (isProj_conj e (avgBilin_isProj ρ)).trace
  have h2 := (isProj_conj e (projSym_isProj ρ)).trace
  have h3 := (isProj_conj e (projAlt_isProj ρ)).trace
  rw [LinearEquiv.finrank_map_eq] at h1 h2 h3
  rw [avgBilin_eq_add, map_add, map_add, h2, h3] at h1
  exact_mod_cast h1.symm

end BilinSub

section Part1B

variable {k : Type u} {G : Type v} {V : Type u}
  [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

omit [IsAlgClosed k] [CharZero k] [Fintype G] [FiniteDimensional k V] in
lemma nontrivial_of_irred (ρ : Representation k G V) [ρ.IsIrreducible] : Nontrivial V := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have htop : (⊤ : Subrepresentation ρ) = ⊥ := by
    apply Subrepresentation.toSubmodule_injective
    ext v
    simp [Subsingleton.elim v 0]
  exact bot_ne_top htop.symm

omit [IsAlgClosed k] [CharZero k] [Fintype G] in
lemma dual_isIrreducible (ρ : Representation k G V) [ρ.IsIrreducible] :
    ρ.dual.IsIrreducible := by
  have hneV : Nontrivial V := nontrivial_of_irred ρ
  have hneDual : Nontrivial (Module.Dual k V) := by
    have hpos : 0 < Module.finrank k (Module.Dual k V) := by
      rw [Subspace.dual_finrank_eq]
      exact Module.finrank_pos
    exact Module.finrank_pos_iff.mp hpos
  haveI : Nontrivial (Subrepresentation ρ.dual) := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro h
    have htop : (⊤ : Submodule k (Module.Dual k V)) = ⊥ :=
      congr_arg Subrepresentation.toSubmodule h.symm
    obtain ⟨f, g, hfg⟩ := hneDual
    have hf : f = 0 := (Submodule.mem_bot k).mp (htop ▸ (Submodule.mem_top (x := f)))
    have hg : g = 0 := (Submodule.mem_bot k).mp (htop ▸ (Submodule.mem_top (x := g)))
    exact hfg (hf.trans hg.symm)
  refine ⟨fun W => ?_⟩
  let W0 : Subrepresentation ρ :=
    { toSubmodule := W.toSubmodule.dualCoannihilator
      apply_mem_toSubmodule := fun g v hv => by
        rw [Submodule.mem_dualCoannihilator] at hv ⊢
        intro f hf
        have := hv (ρ.dual g⁻¹ f) (W.apply_mem_toSubmodule g⁻¹ hf)
        simpa [Representation.dual_apply, Module.Dual.transpose_apply] using this }
  rcases eq_bot_or_eq_top W0 with hbot | htop
  · right
    apply Subrepresentation.toSubmodule_injective
    change W.toSubmodule = ⊤
    have h0 : W.toSubmodule.dualCoannihilator = ⊥ := congr_arg Subrepresentation.toSubmodule hbot
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W.toSubmodule), h0,
      Submodule.dualAnnihilator_bot]
  · left
    apply Subrepresentation.toSubmodule_injective
    change W.toSubmodule = ⊥
    rw [Submodule.eq_bot_iff]
    intro f hf
    ext v
    have h1 : W.toSubmodule.dualCoannihilator = ⊤ := congr_arg Subrepresentation.toSubmodule htop
    have hv : v ∈ W.toSubmodule.dualCoannihilator := by rw [h1]; exact Submodule.mem_top
    exact (Submodule.mem_dualCoannihilator v).mp hv f hf

omit [IsAlgClosed k] [CharZero k] [Fintype G] [FiniteDimensional k V] in
def invBilinEquivIntertwining (ρ : Representation k G V) :
    invBilinSubmodule ρ ≃ₗ[k] Representation.IntertwiningMap ρ ρ.dual where
  toFun B :=
    { toLinearMap := B.1
      isIntertwining' := fun g => by
        ext v w
        have h := B.2 g v (ρ g⁻¹ w)
        have hgw : ρ g (ρ g⁻¹ w) = w := by
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
        rw [hgw] at h
        simpa [Representation.dual_apply, Module.Dual.transpose_apply] using h }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨f.toLinearMap, fun g v w => by
      have h := LinearMap.congr_fun (LinearMap.congr_fun (f.isIntertwining' g) v) (ρ g w)
      have hgw : ρ g⁻¹ (ρ g w) = w := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      simpa [Representation.dual_apply, Module.Dual.transpose_apply, hgw] using h⟩
  left_inv _ := rfl
  right_inv _ := rfl

open scoped Classical in
lemma finrank_invBilin_eq_ite (ρ : Representation k G V) [ρ.IsIrreducible] :
    Module.finrank k (invBilinSubmodule ρ) =
      if Nonempty (ρ.Equiv ρ.dual) then 1 else 0 := by
  haveI : ρ.dual.IsIrreducible := dual_isIrreducible ρ
  rw [(invBilinEquivIntertwining ρ).finrank_eq]
  have h1 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ.dual
  have h2 := Representation.char_orthonormal ρ.dual ρ
  rw [h2] at h1
  by_cases h : Nonempty (ρ.Equiv ρ.dual)
  · simp only [if_pos h] at h1 ⊢
    exact Nat.cast_injective (R := k) (by simpa using h1.symm)
  · simp only [if_neg h] at h1 ⊢
    exact Nat.cast_injective (R := k) (by simpa using h1.symm)

omit [IsAlgClosed k] [CharZero k] [Fintype G] in
lemma orth_iff (ρ : Representation k G V) :
    IsOrthogonalRep ρ ↔ Module.finrank k (invSymBilinSubmodule ρ) ≠ 0 := by
  rw [Ne, finrank_bilinSub_eq_zero_iff]
  push_neg
  constructor
  · rintro ⟨B, hB0, hinv, hsym⟩
    exact ⟨B, (⟨hinv, hsym⟩ : IsInvariantBilin ρ B ∧ ∀ v w, B v w = B w v), hB0⟩
  · rintro ⟨B, hB, hB0⟩
    obtain ⟨hinv, hsym⟩ := hB
    exact ⟨B, hB0, hinv, hsym⟩

omit [IsAlgClosed k] [CharZero k] [Fintype G] in
lemma quat_iff (ρ : Representation k G V) :
    IsQuaternionicRep ρ ↔ Module.finrank k (invAltBilinSubmodule ρ) ≠ 0 := by
  rw [Ne, finrank_bilinSub_eq_zero_iff]
  push_neg
  constructor
  · rintro ⟨B, hB0, hinv, halt⟩
    exact ⟨B, (⟨hinv, halt⟩ : IsInvariantBilin ρ B ∧ ∀ v w, B v w = -B w v), hB0⟩
  · rintro ⟨B, hB, hB0⟩
    obtain ⟨hinv, halt⟩ := hB
    exact ⟨B, hB0, hinv, halt⟩

omit [IsAlgClosed k] [CharZero k] [Fintype G] in
lemma comp_iff (ρ : Representation k G V) :
    IsComplexRep ρ ↔ Module.finrank k (invBilinSubmodule ρ) = 0 := by
  rw [finrank_bilinSub_eq_zero_iff]
  exact ⟨fun h B hB => h B hB, fun h B hB => h B hB⟩

theorem part1b (ρ : Representation k G V) [ρ.IsIrreducible] :
    (frobeniusSchurIndicator ρ = 1 ∨
      frobeniusSchurIndicator ρ = 0 ∨
      frobeniusSchurIndicator ρ = -1) ∧
    (frobeniusSchurIndicator ρ = 1 ↔ IsOrthogonalRep ρ) ∧
    (frobeniusSchurIndicator ρ = -1 ↔ IsQuaternionicRep ρ) ∧
    (frobeniusSchurIndicator ρ = 0 ↔ IsComplexRep ρ) ∧
    Module.finrank k (invBilinSubmodule ρ) ≤ 1 := by
  have hle : Module.finrank k (invBilinSubmodule ρ) ≤ 1 := by
    rw [finrank_invBilin_eq_ite ρ]
    split_ifs <;> omega
  have hsum := finrank_invBilin_eq_add ρ
  have hfs := part1a ρ
  have hO := orth_iff ρ
  have hQ := quat_iff ρ
  have hC := comp_iff ρ
  obtain ⟨a, ha⟩ : ∃ a, Module.finrank k (invSymBilinSubmodule ρ) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, Module.finrank k (invAltBilinSubmodule ρ) = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, Module.finrank k (invBilinSubmodule ρ) = c := ⟨_, rfl⟩
  rw [ha, hb] at hfs hsum
  rw [ha] at hO
  rw [hb] at hQ
  rw [hc] at hC hsum hle
  rw [hc]
  have h10 : (1 : k) ≠ 0 := one_ne_zero
  have h1m1 : (1 : k) ≠ -1 := by
    intro h; have : (2 : k) = 0 := by linear_combination h
    norm_num at this
  have hm10 : (-1 : k) ≠ 0 := by norm_num
  rcases (by omega : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 0)) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hnu : frobeniusSchurIndicator ρ = 1 := by rw [hfs]; norm_num
    rw [hnu]
    refine ⟨Or.inl rfl, ⟨fun _ => hO.mpr (by omega), fun _ => rfl⟩,
      ⟨fun h => absurd h h1m1, fun h => absurd (hQ.mp h) (by omega)⟩,
      ⟨fun h => absurd h h10, fun h => absurd (hC.mp h) (by omega)⟩, by omega⟩
  · have hnu : frobeniusSchurIndicator ρ = -1 := by rw [hfs]; norm_num
    rw [hnu]
    refine ⟨Or.inr (Or.inr rfl), ⟨fun h => absurd h.symm h1m1, fun h => absurd (hO.mp h) (by omega)⟩,
      ⟨fun _ => hQ.mpr (by omega), fun _ => rfl⟩,
      ⟨fun h => absurd h hm10, fun h => absurd (hC.mp h) (by omega)⟩, by omega⟩
  · have hnu : frobeniusSchurIndicator ρ = 0 := by rw [hfs]; norm_num
    rw [hnu]
    refine ⟨Or.inr (Or.inl rfl), ⟨fun h => absurd h.symm h10, fun h => absurd (hO.mp h) (by omega)⟩,
      ⟨fun h => absurd h.symm hm10, fun h => absurd (hQ.mp h) (by omega)⟩,
      ⟨fun _ => hC.mpr (by omega), fun _ => rfl⟩, by omega⟩

omit [Fintype G] [CharZero k] in
theorem part1c {H : Type v} [CommGroup H] [Fintype H] [CharZero k]
    (ρ : Representation k H V) [ρ.IsIrreducible] :
    ¬ IsQuaternionicRep ρ := by
  have hdim : Module.finrank k V = 1 :=
    Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ
  rintro ⟨B, hB0, _, hBalt⟩
  have hdiag : ∀ v : V, B v v = 0 := fun v => by
    have h := hBalt v v
    have h2 : (2 : k) * B v v = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  obtain ⟨e, -, he⟩ := finrank_eq_one_iff'.mp hdim
  apply hB0
  ext v w
  obtain ⟨c, rfl⟩ := he v
  obtain ⟨d, rfl⟩ := he w
  simp [hdiag e]

theorem part1d (ρ : Representation k G V) [ρ.IsIrreducible]
    (hodd : Odd (Fintype.card G)) :
    ¬ IsQuaternionicRep ρ := by
  intro hq
  have hnu : frobeniusSchurIndicator ρ = -1 := (part1b ρ).2.2.1.mpr hq
  rcases hodd with ⟨m, hm⟩
  let sqEquiv : G ≃ G :=
    { toFun := fun g => g * g
      invFun := fun g => g ^ (m + 1)
      left_inv := fun g => by
        have hpow : g ^ (Fintype.card G) = 1 := pow_card_eq_one
        calc (g * g) ^ (m + 1) = (g ^ 2) ^ (m + 1) := by rw [sq]
          _ = g ^ (2 * (m + 1)) := by rw [← pow_mul]
          _ = g ^ (2 * m + 1 + 1) := by ring_nf
          _ = g ^ (Fintype.card G) * g := by rw [← hm, pow_succ]
          _ = g := by rw [hpow, one_mul]
      right_inv := fun g => by
        have hpow : g ^ (Fintype.card G) = 1 := pow_card_eq_one
        calc g ^ (m + 1) * g ^ (m + 1) = g ^ ((m + 1) + (m + 1)) := by rw [← pow_add]
          _ = g ^ (2 * m + 1 + 1) := by ring_nf
          _ = g ^ (Fintype.card G) * g := by rw [← hm, pow_succ]
          _ = g := by rw [hpow, one_mul] }
  have hsum : ∑ g : G, ρ.character (g * g) = ∑ g : G, ρ.character g :=
    Fintype.sum_equiv sqEquiv _ _ (fun _ => rfl)
  have hinv := Representation.card_inv_mul_sum_char_eq_finrank ρ
  unfold frobeniusSchurIndicator at hnu
  rw [hsum, hinv] at hnu
  have hzero : ((Module.finrank k (Representation.invariants ρ) + 1 : ℕ) : k) = 0 := by
    push_cast
    linear_combination hnu
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) hzero

end Part1B

section Part2

variable {k : Type u} {G : Type v}
  [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]

/-- Subspace of class functions G → k. -/
def ClassFun (k : Type u) (G : Type v) [Field k] [Group G] : Submodule k (G → k) where
  carrier := {f | ∀ g h : G, f (h * g * h⁻¹) = f g}
  add_mem' {f₁ f₂} h₁ h₂ g h := by simp [h₁ g h, h₂ g h]
  zero_mem' _ _ := rfl
  smul_mem' c {f} hf g h := by simp [hf g h]

noncomputable def classFunEquivConj (k : Type u) (G : Type v) [Field k] [Group G] :
    ClassFun k G ≃ₗ[k] (ConjClasses G → k) where
  toFun f := Quotient.lift (fun g => f.1 g) (by
    intro g₁ g₂ h
    rcases isConj_iff.mp h with ⟨x, rfl⟩
    exact (f.2 g₁ x).symm)
  map_add' f₁ f₂ := by
    ext c
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    rfl
  map_smul' a f := by
    ext c
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    rfl
  invFun φ := ⟨fun g => φ (ConjClasses.mk g), fun g h =>
    congrArg φ (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h, rfl⟩).symm)⟩
  left_inv f := by
    apply Subtype.ext
    ext g
    rfl
  right_inv φ := by
    ext c
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    rfl

noncomputable instance instFintypeConjClasses : Fintype (ConjClasses G) := by
  classical
  exact Fintype.ofSurjective ConjClasses.mk ConjClasses.mk_surjective

instance instFiniteDimensionalClassFun : FiniteDimensional k (ClassFun k G) :=
  (classFunEquivConj k G).symm.finiteDimensional

lemma finrank_classFun : Module.finrank k (ClassFun k G) = Nat.card (ConjClasses G) := by
  rw [(classFunEquivConj k G).finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]

/-- Maschke complement for any subrepresentation of a finite-dimensional representation. -/
lemma exists_subrep_compl {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G W) (U : Subrepresentation ρ) :
    ∃ U' : Subrepresentation ρ, U ⊓ U' = ⊥ ∧ U ⊔ U' = ⊤ := by
  obtain ⟨V, hV⟩ := Submodule.exists_isCompl U.toSubmodule
  let π0 : W →ₗ[k] W := U.toSubmodule.subtype.comp (Submodule.linearProjOfIsCompl U.toSubmodule V hV)
  have hπ0_mem : ∀ w : W, π0 w ∈ U.toSubmodule := fun w =>
    (Submodule.linearProjOfIsCompl U.toSubmodule V hV w).2
  have hπ0_id : ∀ u ∈ U.toSubmodule, π0 u = u := fun u hu => by
    change ((Submodule.linearProjOfIsCompl U.toSubmodule V hV u) : W) = u
    exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hV ⟨u, hu⟩)
  let π : W →ₗ[k] W :=
    (Nat.card G : k)⁻¹ • ∑ g : G, (ρ g).comp (π0.comp (ρ g⁻¹))
  have hπ_mem : ∀ w : W, π w ∈ U.toSubmodule := fun w => by
    apply U.toSubmodule.smul_mem
    rw [LinearMap.sum_apply]
    apply U.toSubmodule.sum_mem
    intro g _
    exact U.apply_mem_toSubmodule g (hπ0_mem _)
  have hπ_id : ∀ u ∈ U.toSubmodule, π u = u := fun u hu => by
    simp only [π, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    have hterm : ∀ g : G, ρ g (π0 (ρ g⁻¹ u)) = u := fun g => by
      rw [hπ0_id _ (U.apply_mem_toSubmodule g⁻¹ hu)]
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      ← Nat.card_eq_fintype_card, inv_mul_cancel₀ (card_ne_zero (k := k) (G := G)), one_smul]
  have hπ_comm : ∀ h : G, ∀ w : W, π (ρ h w) = ρ h (π w) := fun h w => by
    simp only [π, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      map_smul, map_sum]
    congr 1
    have hw : ρ h⁻¹ (ρ h w) = w := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    refine (Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => ?_)).symm
    simp only [Equiv.coe_mulLeft, mul_inv_rev, map_mul, Module.End.mul_apply, hw]
  let U' : Subrepresentation ρ :=
    { toSubmodule := LinearMap.ker π
      apply_mem_toSubmodule := fun g w hw => by
        rw [LinearMap.mem_ker] at hw ⊢
        rw [hπ_comm g w, hw, map_zero] }
  refine ⟨U', ?_, ?_⟩
  · apply Subrepresentation.toSubmodule_injective
    rw [Subrepresentation.toSubmodule_inf]
    change _ = (⊥ : Submodule k W)
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxU, hxK⟩
    change π x = 0 at hxK
    rw [hπ_id x hxU] at hxK
    exact hxK
  · apply Subrepresentation.toSubmodule_injective
    rw [Subrepresentation.toSubmodule_sup]
    change _ = (⊤ : Submodule k W)
    rw [eq_top_iff]
    intro w _
    rw [Submodule.mem_sup]
    refine ⟨π w, hπ_mem w, w - π w, ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, hπ_id (π w) (hπ_mem w), sub_self]

/-- Every nonzero finite-dimensional subrepresentation contains an irreducible one. -/
lemma exists_irred_le {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G W) :
    ∀ n : ℕ, ∀ U : Subrepresentation ρ, Module.finrank k U.toSubmodule = n → U ≠ ⊥ →
      ∃ M : Subrepresentation ρ, M ≤ U ∧ M.toRepresentation.IsIrreducible := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hn hUne
    by_cases hirr : ∀ N : Subrepresentation ρ, N ≤ U → N = ⊥ ∨ N = U
    · refine ⟨U, le_rfl, ?_⟩
      have hne : Nontrivial (Subrepresentation U.toRepresentation) := by
        refine ⟨⟨⊥, ⊤, ?_⟩⟩
        intro h
        apply hUne
        apply Subrepresentation.toSubmodule_injective
        change _ = (⊥ : Submodule k W)
        rw [Submodule.eq_bot_iff]
        intro u hu
        have htop : (⊤ : Subrepresentation U.toRepresentation).toSubmodule =
            (⊥ : Subrepresentation U.toRepresentation).toSubmodule :=
          congr_arg Subrepresentation.toSubmodule h.symm
        have : (⟨u, hu⟩ : U.toSubmodule) ∈ (⊥ : Submodule k U.toSubmodule) := by
          have h2 : (⊤ : Submodule k U.toSubmodule) = ⊥ := htop
          rw [← h2]; exact Submodule.mem_top
        exact congr_arg Subtype.val ((Submodule.mem_bot k).mp this)
      refine ⟨fun N => ?_⟩
      let N' : Subrepresentation ρ :=
        { toSubmodule := N.toSubmodule.map U.toSubmodule.subtype
          apply_mem_toSubmodule := fun g w hw => by
            rcases Submodule.mem_map.mp hw with ⟨⟨u, hu⟩, huN, rfl⟩
            exact Submodule.mem_map.mpr ⟨⟨ρ g u, U.apply_mem_toSubmodule g hu⟩,
              N.apply_mem_toSubmodule g huN, rfl⟩ }
      have hN'le : N' ≤ U := fun w hw => by
        rcases Submodule.mem_map.mp hw with ⟨⟨u, hu⟩, _, rfl⟩
        exact hu
      rcases hirr N' hN'le with hbot | htop
      · left
        apply Subrepresentation.toSubmodule_injective
        change _ = (⊥ : Submodule k U.toSubmodule)
        rw [Submodule.eq_bot_iff]
        intro ⟨u, hu⟩ huN
        have : u ∈ N'.toSubmodule := Submodule.mem_map.mpr ⟨⟨u, hu⟩, huN, rfl⟩
        have hb : N'.toSubmodule = ⊥ := congr_arg Subrepresentation.toSubmodule hbot
        rw [hb] at this
        exact Subtype.ext ((Submodule.mem_bot k).mp this)
      · right
        apply Subrepresentation.toSubmodule_injective
        change _ = (⊤ : Submodule k U.toSubmodule)
        rw [eq_top_iff]
        intro ⟨u, hu⟩ _
        have ht : N'.toSubmodule = U.toSubmodule := congr_arg Subrepresentation.toSubmodule htop
        have : u ∈ N'.toSubmodule := by rw [ht]; exact hu
        rcases Submodule.mem_map.mp this with ⟨⟨u', hu'⟩, hu'N, heq⟩
        have : (⟨u', hu'⟩ : U.toSubmodule) = ⟨u, hu⟩ := Subtype.ext heq
        rwa [← this]
    · push_neg at hirr
      rcases hirr with ⟨N, hNle, hNbot, hNne⟩
      have hlt : Module.finrank k N.toSubmodule < n := by
        rw [← hn]
        apply Submodule.finrank_lt_finrank_of_lt
        exact lt_of_le_of_ne hNle (fun h => hNne (Subrepresentation.toSubmodule_injective h))
      obtain ⟨M, hMN, hMirr⟩ := ih _ hlt N rfl hNbot
      exact ⟨M, le_trans hMN hNle, hMirr⟩

/-- Transported regular representation of G on Fin (Fintype.card G) → k (in Type u). -/
noncomputable def regRep (k : Type u) (G : Type v) [Field k] [Group G] [Fintype G]
    (e : G ≃ Fin (Fintype.card G)) :
    Representation k G (Fin (Fintype.card G) → k) where
  toFun g :=
    { toFun := fun φ i => φ (e (g⁻¹ * e.symm i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext φ i; simp
  map_mul' g h := by
    refine LinearMap.ext fun φ => funext fun i => ?_
    change φ (e ((g * h)⁻¹ * e.symm i)) = φ (e (h⁻¹ * e.symm (e (g⁻¹ * e.symm i))))
    simp [mul_inv_rev, mul_assoc]

/-- Class function as element of ClassFun k G for the i-th irrep in S. -/
noncomputable def charClassFun (S : CompleteIrrepSystem k G) (i : S.ι) : ClassFun k G :=
  ⟨systemChar S i, fun g h => by
    letI := S.addCommGroup i
    letI := S.module i
    exact (S.rep i).char_conj g h⟩

lemma charClassFun_linearIndependent (S : CompleteIrrepSystem k G) :
    LinearIndependent k (charClassFun S) := by
  letI := S.fintypeι
  letI := S.decEqι
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  letI := S.addCommGroup j
  letI := S.module j
  letI := S.finDim j
  letI := S.irred j
  have h0 : (Nat.card G : k)⁻¹ * ∑ g : G,
      (∑ i : S.ι, c i * systemChar S i g) * systemChar S j g⁻¹ = 0 := by
    have hfun : ∀ g : G, ∑ i : S.ι, c i * systemChar S i g = 0 := fun g => by
      have h := congr_arg (fun f : ClassFun k G => f.1 g) hc
      simpa [charClassFun, smul_eq_mul] using h
    simp [hfun]
  have hsum : (Nat.card G : k)⁻¹ * ∑ g : G,
      (∑ i : S.ι, c i * systemChar S i g) * systemChar S j g⁻¹ = c j := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ i : S.ι, (Nat.card G : k)⁻¹ *
        ∑ g : G, c i * (systemChar S i g * systemChar S j g⁻¹) = if i = j then c j else 0 := by
      intro i
      letI := S.addCommGroup i
      letI := S.module i
      letI := S.finDim i
      letI := S.irred i
      rw [← Finset.mul_sum, mul_left_comm]
      have horth := Representation.char_orthonormal (S.rep i) (S.rep j)
      change c i * ((Nat.card G : k)⁻¹ * ∑ g : G, (S.rep i).character g * (S.rep j).character g⁻¹) = _
      rw [horth]
      split_ifs with h1 h2 h2
      · subst h2; simp
      · exact absurd (S.pairwise_noniso j i h1).symm h2
      · subst h2; exact absurd ⟨Representation.Equiv.refl _⟩ h1
      · simp
    simp_rw [hterm]
    simp
  rw [← hsum, h0]

lemma classFun_orth_eq_zero (S : CompleteIrrepSystem k G) (f : ClassFun k G)
    (horth : ∀ i : S.ι, ∑ g : G, f.1 g * systemChar S i g⁻¹ = 0) :
    f = 0 := by
  classical
  -- For any representation ρ, T_ρ = ∑ g, f g • ρ g⁻¹ is an intertwining map
  have hT_irred : ∀ (W : Type u) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (σ : Representation k G W) [σ.IsIrreducible],
      ∑ g : G, f.1 g • σ g⁻¹ = 0 := by
    intro W _ _ _ σ _
    obtain ⟨i, ⟨φ⟩⟩ := S.complete W σ
    letI := S.addCommGroup i
    letI := S.module i
    letI := S.finDim i
    letI := S.irred i
    let T : Representation.IntertwiningMap σ σ :=
      { toLinearMap := ∑ g : G, f.1 g • σ g⁻¹
        isIntertwining' := fun h => by
          ext w
          simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
            map_sum, map_smul]
          let e : G ≃ G :=
            { toFun := fun g => h * g * h⁻¹
              invFun := fun g => h⁻¹ * g * h
              left_inv := fun g => by group
              right_inv := fun g => by group }
          rw [← Fintype.sum_equiv e _ _ (fun g => by
            simp only [e, Equiv.coe_fn_mk, f.2 g h]
            have hmul : (h * g * h⁻¹)⁻¹ * h = h * g⁻¹ := by group
            rw [← Module.End.mul_apply, ← map_mul, hmul, map_mul, Module.End.mul_apply])] }
    obtain ⟨c, hc⟩ :=
      (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := σ)).2 T
    have hTeq : T.toLinearMap = c • LinearMap.id := by
      have h := congr_arg Representation.IntertwiningMap.toLinearMap hc
      ext w
      simpa [Algebra.algebraMap_eq_smul_one] using LinearMap.congr_fun h.symm w
    have htr : LinearMap.trace k W T.toLinearMap = 0 := by
      simp only [T, map_sum, map_smul, smul_eq_mul]
      have hch : ∀ g : G, LinearMap.trace k W (σ g⁻¹) = systemChar S i g⁻¹ := fun g => by
        change σ.character g⁻¹ = (S.rep i).character g⁻¹
        rw [Representation.char_iso φ]
      simp_rw [hch]
      exact horth i
    rw [hTeq, map_smul, LinearMap.trace_id, smul_eq_mul] at htr
    have hdim0 : (Module.finrank k W : k) ≠ 0 := by
      have hneW : Nontrivial W := by
        by_contra h
        rw [not_nontrivial_iff_subsingleton] at h
        have htop : (⊤ : Subrepresentation σ) = ⊥ := by
          apply Subrepresentation.toSubmodule_injective
          ext v; simp [Subsingleton.elim v 0]
        exact bot_ne_top htop.symm
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt Module.finrank_pos)
    have hc0 : c = 0 := (mul_eq_zero.mp htr).resolve_right hdim0
    rw [hc0, zero_smul] at hTeq
    exact hTeq
  -- Apply to regular representation on Fin (Fintype.card G) → k
  let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  let ρ := regRep k G e
  let Treg : (Fin (Fintype.card G) → k) →ₗ[k] (Fin (Fintype.card G) → k) :=
    ∑ g : G, f.1 g • ρ g⁻¹
  have hTreg_comm : ∀ h : G, ∀ w, Treg (ρ h w) = ρ h (Treg w) := fun h w => by
    simp only [Treg, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    let econj : G ≃ G :=
      { toFun := fun g => h * g * h⁻¹
        invFun := fun g => h⁻¹ * g * h
        left_inv := fun g => by group
        right_inv := fun g => by group }
    rw [← Fintype.sum_equiv econj _ _ (fun g => by
      simp only [econj, Equiv.coe_fn_mk, f.2 g h]
      have hmul : (h * g * h⁻¹)⁻¹ * h = h * g⁻¹ := by group
      rw [← Module.End.mul_apply, ← map_mul, hmul, map_mul, Module.End.mul_apply])]
  let U : Subrepresentation ρ :=
    { toSubmodule := LinearMap.ker Treg
      apply_mem_toSubmodule := fun g w hw => by
        rw [LinearMap.mem_ker] at hw ⊢
        rw [hTreg_comm g w, hw, map_zero] }
  have hUtop : U = ⊤ := by
    by_contra hne
    obtain ⟨U', hinf, hsup⟩ := exists_subrep_compl ρ U
    have hU'ne : U' ≠ ⊥ := by
      intro hbot
      rw [hbot, sup_bot_eq] at hsup
      exact hne hsup
    obtain ⟨M, hMU', hMirr⟩ := exists_irred_le ρ _ U' rfl hU'ne
    have hTM := hT_irred M.toSubmodule M.toRepresentation
    have hMU : M ≤ U := by
      intro w hwM
      change w ∈ LinearMap.ker Treg
      rw [LinearMap.mem_ker]
      have h0 := LinearMap.congr_fun hTM ⟨w, hwM⟩
      have hval := congr_arg Subtype.val h0
      simpa [Treg, Subrepresentation.toRepresentation] using hval
    have hMbot : M = ⊥ := by
      rw [← le_bot_iff, ← hinf]
      exact le_inf hMU hMU'
    have hneM : Nontrivial (Subrepresentation M.toRepresentation) := hMirr.toNontrivial
    obtain ⟨x, y, hxy⟩ := hneM
    apply hxy
    apply Subrepresentation.toSubmodule_injective
    ext ⟨v, hv⟩
    have hv0 : v = 0 := by
      have : M.toSubmodule = ⊥ := congr_arg Subrepresentation.toSubmodule hMbot
      rw [this] at hv
      exact (Submodule.mem_bot k).mp hv
    have : (⟨v, hv⟩ : M.toSubmodule) = 0 := Subtype.ext hv0
    simp [this]
  have hTreg0 : Treg = 0 := by
    rw [← LinearMap.ker_eq_top]
    exact congr_arg Subrepresentation.toSubmodule hUtop
  apply Subtype.ext
  funext x
  have h0 : Treg (Pi.single (e 1) 1) (e x⁻¹) = 0 := by rw [hTreg0]; rfl
  have hcalc : Treg (Pi.single (e 1) 1) (e x⁻¹) = f.1 x := by
    simp only [Treg, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Fintype.sum_eq_single x]
    · show f.1 x * (Pi.single (e 1) (1 : k) : Fin (Fintype.card G) → k)
        (e (x⁻¹⁻¹ * e.symm (e x⁻¹))) = f.1 x
      simp
    · intro g hgx
      show f.1 g * (Pi.single (e 1) (1 : k) : Fin (Fintype.card G) → k)
        (e (g⁻¹⁻¹ * e.symm (e x⁻¹))) = 0
      have hne : e (g * x⁻¹) ≠ e 1 := by
        intro heq
        apply hgx
        exact mul_inv_eq_one.mp (e.injective heq)
      simp [Pi.single_eq_of_ne hne]
  simpa using hcalc.symm.trans h0

lemma card_irrep_eq_card_conjClasses (S : CompleteIrrepSystem k G) :
    letI := S.fintypeι
    Fintype.card S.ι = Nat.card (ConjClasses G) := by
  letI := S.fintypeι
  letI := S.decEqι
  have hle2 : Fintype.card S.ι ≤ Module.finrank k (ClassFun k G) :=
    (charClassFun_linearIndependent S).fintype_card_le_finrank
  let ev : ClassFun k G →ₗ[k] (S.ι → k) :=
    { toFun := fun f i => ∑ g : G, f.1 g * systemChar S i g⁻¹
      map_add' := fun f₁ f₂ => by
        ext i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        ext i
        simp [mul_assoc, Finset.mul_sum] }
  have hinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    exact classFun_orth_eq_zero S f (fun i => congr_fun (LinearMap.mem_ker.mp hf) i)
  have hle1 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card] at hle1
  rw [finrank_classFun] at hle1 hle2
  omega

/-- Basis of ClassFun k G formed by the irreducible characters of S. -/
noncomputable def charBasis (S : CompleteIrrepSystem k G) :
    Module.Basis S.ι k (ClassFun k G) := by
  letI := S.fintypeι
  letI := S.decEqι
  refine basisOfLinearIndependentOfCardEqFinrank' (charClassFun S)
    (charClassFun_linearIndependent S) ?_
  rw [finrank_classFun, card_irrep_eq_card_conjClasses S]

lemma charBasis_apply (S : CompleteIrrepSystem k G) (i : S.ι) :
    charBasis S i = charClassFun S i := by
  simp [charBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

lemma classFun_expand (S : CompleteIrrepSystem k G) (f : ClassFun k G) :
    letI := S.fintypeι
    f = ∑ i : S.ι,
      ((Nat.card G : k)⁻¹ * ∑ g : G, f.1 g * systemChar S i g⁻¹) • charClassFun S i := by
  letI := S.fintypeι
  letI := S.decEqι
  have hsum := (charBasis S).sum_repr f
  have hcoeff : ∀ j : S.ι, (charBasis S).repr f j =
      (Nat.card G : k)⁻¹ * ∑ g : G, f.1 g * systemChar S j g⁻¹ := by
    intro j
    letI := S.addCommGroup j
    letI := S.module j
    letI := S.finDim j
    letI := S.irred j
    have hfg : ∀ g : G, f.1 g = ∑ i : S.ι, (charBasis S).repr f i * systemChar S i g := fun g => by
      have h := congr_arg (fun φ : ClassFun k G => φ.1 g) hsum.symm
      simpa [charBasis_apply, charClassFun, smul_eq_mul] using h
    simp_rw [hfg, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ i : S.ι, (Nat.card G : k)⁻¹ *
        ∑ g : G, (charBasis S).repr f i * (systemChar S i g * systemChar S j g⁻¹) =
          if i = j then (charBasis S).repr f j else 0 := by
      intro i
      letI := S.addCommGroup i
      letI := S.module i
      letI := S.finDim i
      letI := S.irred i
      rw [← Finset.mul_sum, mul_left_comm]
      have horth := Representation.char_orthonormal (S.rep i) (S.rep j)
      change (charBasis S).repr f i *
        ((Nat.card G : k)⁻¹ * ∑ g : G, (S.rep i).character g * (S.rep j).character g⁻¹) = _
      rw [horth]
      split_ifs with h1 h2 h2
      · subst h2; simp
      · exact absurd (S.pairwise_noniso j i h1).symm h2
      · subst h2; exact absurd ⟨Representation.Equiv.refl _⟩ h1
      · simp
    simp_rw [hterm]
    simp
  conv_lhs => rw [← hsum]
  congr 1
  ext i
  rw [hcoeff i, charBasis_apply]

lemma part2_counts (S : CompleteIrrepSystem k G) :
    letI := S.fintypeι
    orthCount S + quatCount S + complexCount S = Fintype.card S.ι := by
  letI := S.fintypeι
  letI := S.decEqι
  classical
  unfold orthCount quatCount complexCount
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hdisj1 : Disjoint
      (Finset.univ.filter fun i : S.ι =>
        letI := S.addCommGroup i; letI := S.module i; IsOrthogonalRep (S.rep i))
      (Finset.univ.filter fun i : S.ι =>
        letI := S.addCommGroup i; letI := S.module i; IsQuaternionicRep (S.rep i)) := by
    rw [Finset.disjoint_filter]
    intro i _ ho hq
    letI := S.addCommGroup i; letI := S.module i; letI := S.finDim i; letI := S.irred i
    have h1 := (part1b (S.rep i)).2.1.mpr ho
    have h2 := (part1b (S.rep i)).2.2.1.mpr hq
    have : (1 : k) = -1 := h1.symm.trans h2
    have : (2 : k) = 0 := by linear_combination this
    norm_num at this
  have hdisj2 : Disjoint
      ((Finset.univ.filter fun i : S.ι =>
        letI := S.addCommGroup i; letI := S.module i; IsOrthogonalRep (S.rep i)) ∪
       (Finset.univ.filter fun i : S.ι =>
        letI := S.addCommGroup i; letI := S.module i; IsQuaternionicRep (S.rep i)))
      (Finset.univ.filter fun i : S.ι =>
        letI := S.addCommGroup i; letI := S.module i; IsComplexRep (S.rep i)) := by
    rw [Finset.disjoint_left]
    intro i hi hc
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi hc
    letI := S.addCommGroup i; letI := S.module i; letI := S.finDim i; letI := S.irred i
    have h0 := (part1b (S.rep i)).2.2.2.1.mpr hc
    rcases hi with ho | hq
    · have h1 := (part1b (S.rep i)).2.1.mpr ho
      exact one_ne_zero (h1.symm.trans h0)
    · have hm1 := (part1b (S.rep i)).2.2.1.mpr hq
      have : (-1 : k) = 0 := hm1.symm.trans h0
      norm_num at this
  rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2]
  have hunion :
      (Finset.univ.filter fun i : S.ι =>
        letI := S.addCommGroup i; letI := S.module i; IsOrthogonalRep (S.rep i)) ∪
      (Finset.univ.filter fun i : S.ι =>
        letI := S.addCommGroup i; letI := S.module i; IsQuaternionicRep (S.rep i)) ∪
      (Finset.univ.filter fun i : S.ι =>
        letI := S.addCommGroup i; letI := S.module i; IsComplexRep (S.rep i)) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    letI := S.addCommGroup i; letI := S.module i; letI := S.finDim i; letI := S.irred i
    have h := part1b (S.rep i)
    rcases h.1 with h1 | h0 | hm1
    · exact Or.inl (Or.inl (h.2.1.mp h1))
    · exact Or.inr (h.2.2.2.1.mp h0)
    · exact Or.inl (Or.inr (h.2.2.1.mp hm1))
  rw [hunion, Finset.card_univ]

/-- Brauer's Permutation Lemma via trace of the inversion operator on ClassFun k G. -/
lemma part2_brauer (S : CompleteIrrepSystem k G) :
    orthCount S + quatCount S = realConjClassCount G := by
  letI := S.fintypeι
  letI := S.decEqι
  classical
  let J : ClassFun k G →ₗ[k] ClassFun k G :=
    { toFun := fun f => ⟨fun g => f.1 g⁻¹, fun g h => by
        have : (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ := by group
        show f.1 (h * g * h⁻¹)⁻¹ = f.1 g⁻¹
        rw [this, f.2 g⁻¹ h]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Trace of J in the conjugacy class basis
  have htr_conj : LinearMap.trace k (ClassFun k G) J = (realConjClassCount G : k) := by
    let e := classFunEquivConj k G
    rw [← LinearMap.trace_conj' J e, LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (ConjClasses G)),
      Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    have hterm : ∀ c : ConjClasses G,
        (e.conj J) (Pi.single c 1) c = if IsRealConjClass c then (1 : k) else 0 := by
      intro c
      obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
      change (Pi.single (ConjClasses.mk g) (1 : k) : ConjClasses G → k) (ConjClasses.mk g⁻¹) = _
      have hreal : IsRealConjClass (ConjClasses.mk g) ↔ ConjClasses.mk g⁻¹ = ConjClasses.mk g := by
        constructor
        · rintro ⟨x, hx1, hx2⟩
          rw [← hx1] at hx2 ⊢
          have hconj := ConjClasses.mk_eq_mk_iff_isConj.mp hx1
          rcases isConj_iff.mp hconj with ⟨y, hy⟩
          have hinv : y * x⁻¹ * y⁻¹ = g⁻¹ := by rw [← hy]; group
          have h1 : ConjClasses.mk g⁻¹ = ConjClasses.mk x⁻¹ :=
            ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨y, hinv⟩).symm
          rw [h1, hx2, hx1]
        · intro h
          exact ⟨g, rfl, h⟩
      rw [hreal]
      by_cases h : ConjClasses.mk g⁻¹ = ConjClasses.mk g
      · rw [if_pos h, h, Pi.single_eq_same]
      · rw [if_neg h, Pi.single_eq_of_ne h]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    unfold realConjClassCount
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  -- Trace of J in the irreducible character basis
  have htr_irr : LinearMap.trace k (ClassFun k G) J = ((orthCount S + quatCount S : ℕ) : k) := by
    rw [LinearMap.trace_eq_matrix_trace k (charBasis S), Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
    have hterm : ∀ i : S.ι,
        (charBasis S).repr (J (charBasis S i)) i =
          if (letI := S.addCommGroup i; letI := S.module i;
              IsOrthogonalRep (S.rep i) ∨ IsQuaternionicRep (S.rep i))
          then (1 : k) else 0 := by
      intro i
      letI := S.addCommGroup i; letI := S.module i; letI := S.finDim i; letI := S.irred i
      haveI : (S.rep i).dual.IsIrreducible := dual_isIrreducible (S.rep i)
      obtain ⟨j, ⟨φ⟩⟩ := S.complete (Module.Dual k (S.V i)) (S.rep i).dual
      have hJeq : J (charBasis S i) = charBasis S j := by
        apply Subtype.ext
        ext g
        simp only [J, charBasis_apply, charClassFun, LinearMap.coe_mk, AddHom.coe_mk, systemChar]
        letI := S.addCommGroup j; letI := S.module j
        rw [← (S.rep i).char_dual g, Representation.char_iso φ]
      rw [hJeq, Module.Basis.repr_self, Finsupp.single_apply]
      have hij : j = i ↔ (IsOrthogonalRep (S.rep i) ∨ IsQuaternionicRep (S.rep i)) := by
        constructor
        · intro hji
          subst hji
          have hfin := finrank_invBilin_eq_ite (S.rep j)
          rw [if_pos ⟨φ⟩] at hfin
          have hb := part1b (S.rep j)
          rcases hb.1 with h1 | h0 | hm1
          · exact Or.inl (hb.2.1.mp h1)
          · exfalso
            have hc := hb.2.2.2.1.mp h0
            have h0' : Module.finrank k (invBilinSubmodule (S.rep j)) = 0 :=
              (comp_iff (S.rep j)).mp hc
            omega
          · exact Or.inr (hb.2.2.1.mp hm1)
        · intro hoq
          have hb := part1b (S.rep i)
          have hnc : ¬ IsComplexRep (S.rep i) := by
            intro hc
            have h0 := hb.2.2.2.1.mpr hc
            rcases hoq with ho | hq
            · exact one_ne_zero ((hb.2.1.mpr ho).symm.trans h0)
            · have : (-1 : k) = 0 := (hb.2.2.1.mpr hq).symm.trans h0
              norm_num at this
          have hpos : 0 < Module.finrank k (invBilinSubmodule (S.rep i)) := by
            by_contra h0
            have hz : Module.finrank k (invBilinSubmodule (S.rep i)) = 0 := by omega
            exact hnc ((comp_iff (S.rep i)).mpr hz)
          rw [finrank_invBilin_eq_ite (S.rep i)] at hpos
          have hne : Nonempty ((S.rep i).Equiv (S.rep i).dual) := by
            by_contra h
            rw [if_neg h] at hpos
            omega
          obtain ⟨ψ⟩ := hne
          letI := S.addCommGroup j; letI := S.module j
          exact S.pairwise_noniso j i ⟨φ.trans ψ.symm⟩
      by_cases h : j = i
      · rw [if_pos h, if_pos (hij.mp h)]
      · rw [if_neg h, if_neg (mt hij.mpr h)]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter fun i : S.ι =>
        letI := S.addCommGroup i; letI := S.module i;
        IsOrthogonalRep (S.rep i) ∨ IsQuaternionicRep (S.rep i)).card =
        orthCount S + quatCount S := by
      unfold orthCount quatCount
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hdisj : Disjoint
          (Finset.univ.filter fun i : S.ι =>
            letI := S.addCommGroup i; letI := S.module i; IsOrthogonalRep (S.rep i))
          (Finset.univ.filter fun i : S.ι =>
            letI := S.addCommGroup i; letI := S.module i; IsQuaternionicRep (S.rep i)) := by
        rw [Finset.disjoint_filter]
        intro i _ ho hq
        letI := S.addCommGroup i; letI := S.module i; letI := S.finDim i; letI := S.irred i
        have h1 := (part1b (S.rep i)).2.1.mpr ho
        have h2 := (part1b (S.rep i)).2.2.1.mpr hq
        have : (2 : k) = 0 := by linear_combination h1.symm.trans h2
        norm_num at this
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext i
      simp
    rw [hcard]
  exact Nat.cast_injective (R := k) (htr_irr.symm.trans htr_conj)

lemma part2_involution (S : CompleteIrrepSystem k G) :
    letI := S.fintypeι
    ∑ i : S.ι, systemFSIndicator S i * (systemDim S i : k) = (involutionCount G : k) := by
  letI := S.fintypeι
  letI := S.decEqι
  classical
  let δ1 : ClassFun k G :=
    ⟨fun g => if g = 1 then (Nat.card G : k) else 0, fun g h => by
      simp only [conj_eq_one_iff]⟩
  have hexp := classFun_expand S δ1
  have hval : ∀ x : G, ∑ i : S.ι, (systemDim S i : k) * systemChar S i x =
      if x = 1 then (Nat.card G : k) else 0 := by
    intro x
    have hx := congr_arg (fun φ : ClassFun k G => φ.1 x) hexp
    simp only [δ1, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, charClassFun] at hx
    rw [hx]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1
    have hsum1 : ∑ g : G, (if g = 1 then (Nat.card G : k) else 0) * systemChar S i g⁻¹ =
        (Nat.card G : k) * (systemDim S i : k) := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, inv_one]
      congr 1
      letI := S.addCommGroup i; letI := S.module i; letI := S.finDim i
      exact (S.rep i).char_one
    rw [hsum1, inv_mul_cancel_left₀ (card_ne_zero (k := k) (G := G))]
  calc ∑ i : S.ι, systemFSIndicator S i * (systemDim S i : k)
      = ∑ i : S.ι, ((Nat.card G : k)⁻¹ * ∑ g : G, systemChar S i (g * g)) * (systemDim S i : k) := rfl
    _ = (Nat.card G : k)⁻¹ * ∑ g : G, ∑ i : S.ι, (systemDim S i : k) * systemChar S i (g * g) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        congr 1; ext i
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl (fun g _ => ?_)
        ring
    _ = (Nat.card G : k)⁻¹ * ∑ g : G, (if g * g = 1 then (Nat.card G : k) else 0) := by
        simp_rw [hval]
    _ = (involutionCount G : k) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_comm ((Nat.card G : k)⁻¹), mul_assoc,
          mul_inv_cancel₀ (card_ne_zero (k := k) (G := G)), mul_one]
        unfold involutionCount
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma part2_quat_formula (S : CompleteIrrepSystem k G) :
    letI := S.fintypeι
    (2 * quatCount S : k) =
      (realConjClassCount G : k) -
      (Nat.card G : k)⁻¹ * ∑ g : G, ∑ i : S.ι, systemChar S i (g * g) := by
  letI := S.fintypeι
  letI := S.decEqι
  classical
  have hbrauer : (realConjClassCount G : k) = (orthCount S : k) + (quatCount S : k) := by
    rw [← part2_brauer S, Nat.cast_add]
  have hsum : (Nat.card G : k)⁻¹ * ∑ g : G, ∑ i : S.ι, systemChar S i (g * g) =
      (orthCount S : k) - (quatCount S : k) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ i : S.ι,
        (Nat.card G : k)⁻¹ * ∑ g : G, systemChar S i (g * g) =
          (if (letI := S.addCommGroup i; letI := S.module i; IsOrthogonalRep (S.rep i))
            then (1 : k) else 0) -
          (if (letI := S.addCommGroup i; letI := S.module i; IsQuaternionicRep (S.rep i))
            then (1 : k) else 0) := by
      intro i
      letI := S.addCommGroup i; letI := S.module i; letI := S.finDim i; letI := S.irred i
      have hb := part1b (S.rep i)
      change frobeniusSchurIndicator (S.rep i) = _
      rcases hb.1 with h1 | h0 | hm1
      · have ho := hb.2.1.mp h1
        have hnq : ¬ IsQuaternionicRep (S.rep i) := fun hq => by
          have : (2 : k) = 0 := by linear_combination h1.symm.trans (hb.2.2.1.mpr hq)
          norm_num at this
        rw [h1, if_pos ho, if_neg hnq, sub_zero]
      · have hno : ¬ IsOrthogonalRep (S.rep i) := fun ho =>
          one_ne_zero ((hb.2.1.mpr ho).symm.trans h0)
        have hnq : ¬ IsQuaternionicRep (S.rep i) := fun hq => by
          have : (-1 : k) = 0 := (hb.2.2.1.mpr hq).symm.trans h0
          norm_num at this
        rw [h0, if_neg hno, if_neg hnq, sub_self]
      · have hq := hb.2.2.1.mp hm1
        have hno : ¬ IsOrthogonalRep (S.rep i) := fun ho => by
          have : (2 : k) = 0 := by linear_combination (hb.2.1.mpr ho).symm.trans hm1
          norm_num at this
        rw [hm1, if_neg hno, if_pos hq, zero_sub]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_boole]
    unfold orthCount quatCount
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hbrauer, hsum]
  ring

end Part2

section Part3

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- Helper: any 1-dimensional representation is irreducible. -/
lemma isIrreducible_of_finrank_eq_one {G : Type v} [Group G]
    {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) (h1 : Module.finrank k V = 1) :
    ρ.IsIrreducible := by
  have hne : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro h
    have h0 : Module.finrank k V = 0 := by
      have htop : (⊤ : Submodule k V) = ⊥ := congr_arg Subrepresentation.toSubmodule h.symm
      rw [← finrank_top k V, htop, finrank_bot]
    omega
  refine ⟨fun W => ?_⟩
  have hle : Module.finrank k W.toSubmodule ≤ 1 := by
    rw [← h1]; exact Submodule.finrank_le W.toSubmodule
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1'
  · left
    apply Subrepresentation.toSubmodule_injective
    exact Submodule.finrank_eq_zero.mp h0
  · right
    apply Subrepresentation.toSubmodule_injective
    exact Submodule.eq_top_of_finrank_eq (h1'.trans h1.symm)

/-- Helper: a 2-dimensional representation on Fin 2 → k is irreducible if no nonzero vector
is a common eigenvector of two given elements g₁, g₂. -/
lemma isIrreducible_fin2 {G : Type v} [Group G]
    (ρ : Representation k G (Fin 2 → k)) (g₁ g₂ : G)
    (hno : ∀ v : Fin 2 → k, v ≠ 0 →
      (∃ c₁ : k, ρ g₁ v = c₁ • v) → (∃ c₂ : k, ρ g₂ v = c₂ • v) → False) :
    ρ.IsIrreducible := by
  have hne : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro h
    have h0 : Module.finrank k (Fin 2 → k) = 0 := by
      have htop : (⊤ : Submodule k (Fin 2 → k)) = ⊥ :=
        congr_arg Subrepresentation.toSubmodule h.symm
      rw [← finrank_top k (Fin 2 → k), htop, finrank_bot]
    simp at h0
  refine ⟨fun W => ?_⟩
  have hle : Module.finrank k W.toSubmodule ≤ 2 := by
    have := Submodule.finrank_le W.toSubmodule
    simpa using this
  rcases (by omega : Module.finrank k W.toSubmodule = 0 ∨
      Module.finrank k W.toSubmodule = 1 ∨ Module.finrank k W.toSubmodule = 2) with h0 | h1 | h2
  · left
    apply Subrepresentation.toSubmodule_injective
    exact Submodule.finrank_eq_zero.mp h0
  · exfalso
    obtain ⟨⟨v, hvW⟩, hvne, hspan⟩ := finrank_eq_one_iff'.mp h1
    have hv0 : v ≠ 0 := fun h => hvne (Subtype.ext h)
    obtain ⟨c₁, hc₁⟩ := hspan ⟨ρ g₁ v, W.apply_mem_toSubmodule g₁ hvW⟩
    obtain ⟨c₂, hc₂⟩ := hspan ⟨ρ g₂ v, W.apply_mem_toSubmodule g₂ hvW⟩
    exact hno v hv0 ⟨c₁, (congr_arg Subtype.val hc₁).symm⟩ ⟨c₂, (congr_arg Subtype.val hc₂).symm⟩
  · right
    apply Subrepresentation.toSubmodule_injective
    exact Submodule.eq_top_of_finrank_eq (by simpa using h2)

/-- Helper: completeness of 5 pairwise non-isomorphic irreps when |ConjClasses G| = 5. -/
lemma complete_of_five_irreps {G : Type} [Group G] [Fintype G]
    (hconj : Nat.card (ConjClasses G) = 5)
    (d : Fin 5 → ℕ)
    (rep : ∀ i : Fin 5, Representation k G (Fin (d i) → k))
    (hirred : ∀ i : Fin 5, (rep i).IsIrreducible)
    (hnoniso : ∀ i j : Fin 5, Nonempty ((rep i).Equiv (rep j)) → i = j)
    (W : Type u) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (σ : Representation k G W) [σ.IsIrreducible] :
    ∃ i : Fin 5, Nonempty ((rep i).Equiv σ) := by
  let cf : Fin 5 → ClassFun k G := fun i => ⟨(rep i).character, fun g h => (rep i).char_conj g h⟩
  have hli : LinearIndependent k cf := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    haveI := hirred j
    have h0 : (Nat.card G : k)⁻¹ * ∑ g : G,
        (∑ i : Fin 5, c i * (rep i).character g) * (rep j).character g⁻¹ = 0 := by
      have hfun : ∀ g : G, ∑ i : Fin 5, c i * (rep i).character g = 0 := fun g => by
        have h := congr_arg (fun f : ClassFun k G => f.1 g) hc
        simpa [cf, smul_eq_mul] using h
      simp [hfun]
    have hsum : (Nat.card G : k)⁻¹ * ∑ g : G,
        (∑ i : Fin 5, c i * (rep i).character g) * (rep j).character g⁻¹ = c j := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, Finset.mul_sum]
      have hterm : ∀ i : Fin 5, (Nat.card G : k)⁻¹ *
          ∑ g : G, c i * ((rep i).character g * (rep j).character g⁻¹) = if i = j then c j else 0 := by
        intro i
        haveI := hirred i
        rw [← Finset.mul_sum, mul_left_comm, Representation.char_orthonormal (rep i) (rep j)]
        split_ifs with h1 h2 h2
        · subst h2; simp
        · exact absurd (hnoniso j i h1).symm h2
        · subst h2; exact absurd ⟨Representation.Equiv.refl _⟩ h1
        · simp
      simp_rw [hterm]; simp
    rw [← hsum, h0]
  have hspan : Submodule.span k (Set.range cf) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, finrank_classFun, hconj, Fintype.card_fin]
  by_contra hnone
  push_neg at hnone
  let σcf : ClassFun k G := ⟨σ.character, fun g h => σ.char_conj g h⟩
  have hmem : σcf ∈ Submodule.span k (Set.range cf) := by rw [hspan]; trivial
  let hbasis : Module.Basis (Fin 5) k (ClassFun k G) :=
    basisOfLinearIndependentOfCardEqFinrank' cf hli (by rw [finrank_classFun, hconj, Fintype.card_fin])
  have hsum := hbasis.sum_repr σcf
  have hcoeff : ∀ i : Fin 5, hbasis.repr σcf i = 0 := by
    intro i
    haveI := hirred i
    have hfg : ∀ g : G, σ.character g = ∑ j : Fin 5, hbasis.repr σcf j * (rep j).character g := fun g => by
      have h := congr_arg (fun φ : ClassFun k G => φ.1 g) hsum.symm
      simpa [hbasis, cf, σcf, smul_eq_mul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
        coe_basisOfLinearIndependentOfCardEqFinrank'] using h
    have horth0 : (Nat.card G : k)⁻¹ * ∑ g : G, σ.character g * (rep i).character g⁻¹ = 0 := by
      rw [Representation.char_orthonormal σ (rep i), if_neg (not_nonempty_iff.mpr (hnone i))]
    rw [← horth0]
    simp_rw [hfg, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ j : Fin 5, (Nat.card G : k)⁻¹ *
        ∑ g : G, hbasis.repr σcf j * ((rep j).character g * (rep i).character g⁻¹) =
          if j = i then hbasis.repr σcf i else 0 := by
      intro j
      haveI := hirred j
      rw [← Finset.mul_sum, mul_left_comm, Representation.char_orthonormal (rep j) (rep i)]
      split_ifs with h1 h2 h2
      · subst h2; simp
      · exact absurd (hnoniso i j h1).symm h2
      · subst h2; exact absurd ⟨Representation.Equiv.refl _⟩ h1
      · simp
    simp_rw [hterm]; simp
  have hσ0 : σcf = 0 := by
    rw [← hsum]
    simp [hcoeff]
  have hnorm := Representation.char_orthonormal σ σ
  rw [if_pos ⟨Representation.Equiv.refl _⟩] at hnorm
  have h0 : ∀ g : G, σ.character g = 0 := fun g => congr_arg (fun φ : ClassFun k G => φ.1 g) hσ0
  simp [h0] at hnorm

/-- Helper to build a 1D representation on Fin 1 → k from a scalar character. -/
def rep1D {G : Type} [Group G] (χ : G → k) (h1 : χ 1 = 1) (hmul : ∀ g h, χ (g * h) = χ g * χ h) :
    Representation k G (Fin 1 → k) where
  toFun g :=
    { toFun := fun v j => χ g * v j
      map_add' := fun _ _ => by ext j; simp [mul_add]
      map_smul' := fun c v => by ext j; simp [mul_left_comm] }
  map_one' := by ext v j; simp [h1]
  map_mul' g h := by ext v j; simp [hmul, mul_assoc]

lemma char_rep1D {G : Type} [Group G] (χ : G → k) (h1 : χ 1 = 1)
    (hmul : ∀ g h, χ (g * h) = χ g * χ h) (g : G) :
    (rep1D χ h1 hmul).character g = χ g := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin 1)),
    Matrix.trace]
  simp [rep1D]

/-- Helper to build a 2D representation on Fin 2 → k from 2x2 matrices. -/
def rep2D {G : Type} [Group G] (M : G → Matrix (Fin 2) (Fin 2) k)
    (h1 : M 1 = 1) (hmul : ∀ g h, M (g * h) = M g * M h) :
    Representation k G (Fin 2 → k) where
  toFun g := Matrix.toLin' (M g)
  map_one' := by rw [h1, Matrix.toLin'_one]; rfl
  map_mul' g h := by rw [hmul, Matrix.toLin'_mul]; rfl

lemma char_rep2D {G : Type} [Group G] (M : G → Matrix (Fin 2) (Fin 2) k)
    (h1 : M 1 = 1) (hmul : ∀ g h, M (g * h) = M g * M h) (g : G) :
    (rep2D M h1 hmul).character g = M g 0 0 + M g 1 1 := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin 2)),
    Matrix.trace]
  simp [rep2D, Fin.sum_univ_two]

/-- 2x2 matrices for the 2D irrep of DihedralGroup 4. -/
def d8Mat (k : Type u) [Field k] : DihedralGroup 4 → Matrix (Fin 2) (Fin 2) k
  | .r 0 => !![1, 0; 0, 1]
  | .r 1 => !![0, -1; 1, 0]
  | .r 2 => !![-1, 0; 0, -1]
  | .r 3 => !![0, 1; -1, 0]
  | .sr 0 => !![1, 0; 0, -1]
  | .sr 1 => !![0, -1; -1, 0]
  | .sr 2 => !![-1, 0; 0, 1]
  | .sr 3 => !![0, 1; 1, 0]

lemma d8Mat_one : d8Mat k 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Integer model of d8Mat. -/
def d8MatZ : DihedralGroup 4 → Matrix (Fin 2) (Fin 2) ℤ
  | .r 0 => !![1, 0; 0, 1]
  | .r 1 => !![0, -1; 1, 0]
  | .r 2 => !![-1, 0; 0, -1]
  | .r 3 => !![0, 1; -1, 0]
  | .sr 0 => !![1, 0; 0, -1]
  | .sr 1 => !![0, -1; -1, 0]
  | .sr 2 => !![-1, 0; 0, 1]
  | .sr 3 => !![0, 1; 1, 0]

lemma d8MatZ_mul : ∀ g h : DihedralGroup 4, d8MatZ (g * h) = d8MatZ g * d8MatZ h := by
  decide +kernel

lemma d8Mat_eq (g : DihedralGroup 4) : d8Mat k g = (d8MatZ g).map (Int.castRingHom k) := by
  cases g with
  | r i => fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [d8Mat, d8MatZ]
  | sr i => fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [d8Mat, d8MatZ]

lemma d8Mat_mul (g h : DihedralGroup 4) : d8Mat k (g * h) = d8Mat k g * d8Mat k h := by
  rw [d8Mat_eq, d8Mat_eq, d8Mat_eq, d8MatZ_mul, Matrix.map_mul]

/-- 2x2 matrices for the 2D irrep of QuaternionGroup 2, given I with I * I = -1. -/
def q8Mat (I : k) : QuaternionGroup 2 → Matrix (Fin 2) (Fin 2) k
  | .a 0 => !![1, 0; 0, 1]
  | .a 1 => !![I, 0; 0, -I]
  | .a 2 => !![-1, 0; 0, -1]
  | .a 3 => !![-I, 0; 0, I]
  | .xa 0 => !![0, -1; 1, 0]
  | .xa 1 => !![0, I; I, 0]
  | .xa 2 => !![0, 1; -1, 0]
  | .xa 3 => !![0, -I; -I, 0]

lemma q8Mat_one (I : k) : q8Mat I 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Gaussian-integer model of q8Mat. -/
def q8MatZ : QuaternionGroup 2 → Matrix (Fin 2) (Fin 2) (ℤ√(-1))
  | .a 0 => !![1, 0; 0, 1]
  | .a 1 => !![Zsqrtd.sqrtd, 0; 0, -Zsqrtd.sqrtd]
  | .a 2 => !![-1, 0; 0, -1]
  | .a 3 => !![-Zsqrtd.sqrtd, 0; 0, Zsqrtd.sqrtd]
  | .xa 0 => !![0, -1; 1, 0]
  | .xa 1 => !![0, Zsqrtd.sqrtd; Zsqrtd.sqrtd, 0]
  | .xa 2 => !![0, 1; -1, 0]
  | .xa 3 => !![0, -Zsqrtd.sqrtd; -Zsqrtd.sqrtd, 0]

lemma q8MatZ_mul : ∀ g h : QuaternionGroup 2, q8MatZ (g * h) = q8MatZ g * q8MatZ h := by
  decide +kernel

lemma q8Mat_eq (I : k) (hI : I * I = ((-1 : ℤ) : k)) (g : QuaternionGroup 2) :
    q8Mat I g = (q8MatZ g).map (Zsqrtd.lift ⟨I, hI⟩) := by
  cases g with
  | a i => fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [q8Mat, q8MatZ, Zsqrtd.lift_apply_apply]
  | xa i => fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [q8Mat, q8MatZ, Zsqrtd.lift_apply_apply]

lemma q8Mat_mul (I : k) (hI : I * I = -1) (g h : QuaternionGroup 2) :
    q8Mat I (g * h) = q8Mat I g * q8Mat I h := by
  have hI' : I * I = ((-1 : ℤ) : k) := by rw [hI]; simp
  rw [q8Mat_eq I hI', q8Mat_eq I hI', q8Mat_eq I hI', q8MatZ_mul, Matrix.map_mul]

/-- Class index (Fin 5) for DihedralGroup 4. -/
def d8ClassIdx : DihedralGroup 4 → Fin 5
  | .r 0 => 0
  | .r 2 => 1
  | .r 1 => 2
  | .r 3 => 2
  | .sr 0 => 3
  | .sr 2 => 3
  | .sr 1 => 4
  | .sr 3 => 4

/-- Class index (Fin 5) for QuaternionGroup 2. -/
def q8ClassIdx : QuaternionGroup 2 → Fin 5
  | .a 0 => 0
  | .a 2 => 1
  | .a 1 => 2
  | .a 3 => 2
  | .xa 0 => 3
  | .xa 2 => 3
  | .xa 1 => 4
  | .xa 3 => 4

lemma d8_isConj_iff (g₁ g₂ : DihedralGroup 4) :
    IsConj g₁ g₂ ↔ d8ClassIdx g₁ = d8ClassIdx g₂ := by
  have h : ∀ x y : DihedralGroup 4, (∃ c : DihedralGroup 4, c * x * c⁻¹ = y) ↔
      d8ClassIdx x = d8ClassIdx y := by decide
  simpa [isConj_iff] using h g₁ g₂

lemma q8_isConj_iff (g₁ g₂ : QuaternionGroup 2) :
    IsConj g₁ g₂ ↔ q8ClassIdx g₁ = q8ClassIdx g₂ := by
  have h : ∀ x y : QuaternionGroup 2, (∃ c : QuaternionGroup 2, c * x * c⁻¹ = y) ↔
      q8ClassIdx x = q8ClassIdx y := by decide
  simpa [isConj_iff] using h g₁ g₂

def d8ConjEquiv : ConjClasses (DihedralGroup 4) ≃ Fin 5 where
  toFun := Quotient.lift d8ClassIdx (fun _ _ h => (d8_isConj_iff _ _).mp h)
  invFun
    | 0 => ConjClasses.mk (.r 0)
    | 1 => ConjClasses.mk (.r 2)
    | 2 => ConjClasses.mk (.r 1)
    | 3 => ConjClasses.mk (.sr 0)
    | 4 => ConjClasses.mk (.sr 1)
  left_inv c := by
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    cases g with
    | r i =>
      fin_cases i <;>
      · change ConjClasses.mk _ = ConjClasses.mk _
        rw [ConjClasses.mk_eq_mk_iff_isConj, d8_isConj_iff]
        rfl
    | sr i =>
      fin_cases i <;>
      · change ConjClasses.mk _ = ConjClasses.mk _
        rw [ConjClasses.mk_eq_mk_iff_isConj, d8_isConj_iff]
        rfl
  right_inv i := by fin_cases i <;> rfl

def q8ConjEquiv : ConjClasses (QuaternionGroup 2) ≃ Fin 5 where
  toFun := Quotient.lift q8ClassIdx (fun _ _ h => (q8_isConj_iff _ _).mp h)
  invFun
    | 0 => ConjClasses.mk (.a 0)
    | 1 => ConjClasses.mk (.a 2)
    | 2 => ConjClasses.mk (.a 1)
    | 3 => ConjClasses.mk (.xa 0)
    | 4 => ConjClasses.mk (.xa 1)
  left_inv c := by
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    cases g with
    | a i =>
      fin_cases i <;>
      · change ConjClasses.mk _ = ConjClasses.mk _
        rw [ConjClasses.mk_eq_mk_iff_isConj, q8_isConj_iff]
        rfl
    | xa i =>
      fin_cases i <;>
      · change ConjClasses.mk _ = ConjClasses.mk _
        rw [ConjClasses.mk_eq_mk_iff_isConj, q8_isConj_iff]
        rfl
  right_inv i := by fin_cases i <;> rfl

lemma d8_all_real (c : ConjClasses (DihedralGroup 4)) : IsRealConjClass c := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
  refine ⟨g, rfl, ?_⟩
  rw [ConjClasses.mk_eq_mk_iff_isConj, d8_isConj_iff]
  cases g with
  | r i => fin_cases i <;> rfl
  | sr i => fin_cases i <;> rfl

lemma q8_all_real (c : ConjClasses (QuaternionGroup 2)) : IsRealConjClass c := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
  refine ⟨g, rfl, ?_⟩
  rw [ConjClasses.mk_eq_mk_iff_isConj, q8_isConj_iff]
  cases g with
  | a i => fin_cases i <;> rfl
  | xa i => fin_cases i <;> rfl

/-- Dimensions of the 5 irreps of D8 and Q8. -/
abbrev fiveDim : Fin 5 → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 2

/-- Helper to build a 1D representation on Fin 1 → k from a Bool homomorphism. -/
def rep1DBool {G : Type} [Group G] (b : G → Bool) (h1 : b 1 = true)
    (hmul : ∀ g h, b (g * h) = (b g == b h)) : Representation k G (Fin 1 → k) :=
  rep1D (fun g => if b g then (1 : k) else -1) (by simp [h1]) (fun g h => by
    rw [hmul]; cases b g <;> cases b h <;> simp)

lemma char_rep1DBool {G : Type} [Group G] (b : G → Bool) (h1 : b 1 = true)
    (hmul : ∀ g h, b (g * h) = (b g == b h)) (g : G) :
    (rep1DBool (k := k) b h1 hmul).character g = if b g then (1 : k) else -1 :=
  char_rep1D _ _ _ g

def d8Bool1 : DihedralGroup 4 → Bool
  | .r _ => true
  | .sr _ => false

def d8Bool2 : DihedralGroup 4 → Bool
  | .r i => i.val % 2 == 0
  | .sr i => i.val % 2 == 0

def d8Bool3 : DihedralGroup 4 → Bool
  | .r i => i.val % 2 == 0
  | .sr i => i.val % 2 != 0

def q8Bool1 : QuaternionGroup 2 → Bool
  | .a _ => true
  | .xa _ => false

def q8Bool2 : QuaternionGroup 2 → Bool
  | .a i => i.val % 2 == 0
  | .xa i => i.val % 2 == 0

def q8Bool3 : QuaternionGroup 2 → Bool
  | .a i => i.val % 2 == 0
  | .xa i => i.val % 2 != 0

/-- The 5 irreducible representations of DihedralGroup 4. -/
def d8Rep (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    ∀ i : Fin 5, Representation k (DihedralGroup 4) (Fin (fiveDim i) → k)
  | 0 => rep1D (fun _ => 1) rfl (fun _ _ => by simp)
  | 1 => rep1DBool d8Bool1 (by decide) (by decide)
  | 2 => rep1DBool d8Bool2 (by decide) (by decide)
  | 3 => rep1DBool d8Bool3 (by decide) (by decide)
  | 4 => rep2D (d8Mat k) d8Mat_one d8Mat_mul

/-- The 5 irreducible representations of QuaternionGroup 2, given I with I * I = -1. -/
def q8Rep (I : k) (hI : I * I = -1) :
    ∀ i : Fin 5, Representation k (QuaternionGroup 2) (Fin (fiveDim i) → k)
  | 0 => rep1D (fun _ => 1) rfl (fun _ _ => by simp)
  | 1 => rep1DBool q8Bool1 (by decide) (by decide)
  | 2 => rep1DBool q8Bool2 (by decide) (by decide)
  | 3 => rep1DBool q8Bool3 (by decide) (by decide)
  | 4 => rep2D (q8Mat I) (q8Mat_one I) (q8Mat_mul I hI)

/-- Common character table value indexed by (irrep : Fin 5, class : Fin 5). -/
def tableVal (k : Type u) [Field k] : Fin 5 → Fin 5 → k
  | 0, _ => 1
  | 1, 0 => 1
  | 1, 1 => 1
  | 1, 2 => 1
  | 1, 3 => -1
  | 1, 4 => -1
  | 2, 0 => 1
  | 2, 1 => 1
  | 2, 2 => -1
  | 2, 3 => 1
  | 2, 4 => -1
  | 3, 0 => 1
  | 3, 1 => 1
  | 3, 2 => -1
  | 3, 3 => -1
  | 3, 4 => 1
  | 4, 0 => 2
  | 4, 1 => -2
  | 4, 2 => 0
  | 4, 3 => 0
  | 4, 4 => 0

lemma d8Rep_char (i : Fin 5) (g : DihedralGroup 4) :
    (d8Rep k i).character g = tableVal k i (d8ClassIdx g) := by
  match i with
  | 0 => exact char_rep1D (fun _ => 1) rfl (fun _ _ => by simp) g
  | 1 =>
    refine (char_rep1DBool d8Bool1 (by decide) (by decide) g).trans ?_
    cases g with
    | r j => fin_cases j <;> rfl
    | sr j => fin_cases j <;> rfl
  | 2 =>
    refine (char_rep1DBool d8Bool2 (by decide) (by decide) g).trans ?_
    cases g with
    | r j => fin_cases j <;> rfl
    | sr j => fin_cases j <;> rfl
  | 3 =>
    refine (char_rep1DBool d8Bool3 (by decide) (by decide) g).trans ?_
    cases g with
    | r j => fin_cases j <;> rfl
    | sr j => fin_cases j <;> rfl
  | 4 =>
    refine (char_rep2D (d8Mat k) d8Mat_one d8Mat_mul g).trans ?_
    cases g with
    | r j => fin_cases j <;> simp [d8Mat, d8ClassIdx, tableVal] <;> ring
    | sr j => fin_cases j <;> simp [d8Mat, d8ClassIdx, tableVal]

lemma q8Rep_char (I : k) (hI : I * I = -1) (i : Fin 5) (g : QuaternionGroup 2) :
    (q8Rep I hI i).character g = tableVal k i (q8ClassIdx g) := by
  match i with
  | 0 => exact char_rep1D (fun _ => 1) rfl (fun _ _ => by simp) g
  | 1 =>
    refine (char_rep1DBool q8Bool1 (by decide) (by decide) g).trans ?_
    cases g with
    | a j => fin_cases j <;> rfl
    | xa j => fin_cases j <;> rfl
  | 2 =>
    refine (char_rep1DBool q8Bool2 (by decide) (by decide) g).trans ?_
    cases g with
    | a j => fin_cases j <;> rfl
    | xa j => fin_cases j <;> rfl
  | 3 =>
    refine (char_rep1DBool q8Bool3 (by decide) (by decide) g).trans ?_
    cases g with
    | a j => fin_cases j <;> rfl
    | xa j => fin_cases j <;> rfl
  | 4 =>
    refine (char_rep2D (q8Mat I) (q8Mat_one I) (q8Mat_mul I hI) g).trans ?_
    cases g with
    | a j => fin_cases j <;> simp [q8Mat, q8ClassIdx, tableVal] <;> ring
    | xa j => fin_cases j <;> simp [q8Mat, q8ClassIdx, tableVal]

lemma d8Rep_irred (i : Fin 5) : (d8Rep k i).IsIrreducible := by
  match i with
  | 0 => exact isIrreducible_of_finrank_eq_one _ (by simp [fiveDim])
  | 1 => exact isIrreducible_of_finrank_eq_one _ (by simp [fiveDim])
  | 2 => exact isIrreducible_of_finrank_eq_one _ (by simp [fiveDim])
  | 3 => exact isIrreducible_of_finrank_eq_one _ (by simp [fiveDim])
  | 4 =>
    refine isIrreducible_fin2 (d8Rep k 4) (.sr 0) (.r 1) ?_
    intro v hv ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    have hc₁' : (d8Mat k (.sr 0)).mulVec v = c₁ • v := hc₁
    have hc₂' : (d8Mat k (.r 1)).mulVec v = c₂ • v := hc₂
    have h10 := congr_fun hc₁' 0
    have h11 := congr_fun hc₁' 1
    have h20 := congr_fun hc₂' 0
    have h21 := congr_fun hc₂' 1
    simp only [d8Mat, Matrix.mulVec, dotProduct, Matrix.empty_val', Matrix.cons_val_fin_one,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.smul_apply, smul_eq_mul,
      one_mul, zero_mul, neg_mul, add_zero, zero_add] at h10 h11 h20 h21
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := by
        intro h1; apply hv; ext j; fin_cases j <;> assumption
      rw [hv0, mul_zero] at h20
      exact hv1 (neg_eq_zero.mp h20)
    · have hc1_eq : c₁ = 1 := by
        have : (c₁ - 1) * v 0 = 0 := by linear_combination h10.symm
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hv0)
      rw [hc1_eq, one_mul] at h11
      have hv1 : v 1 = 0 := by
        have : (2 : k) * v 1 = 0 := by linear_combination h11.symm
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      rw [hv1, mul_zero] at h21
      exact hv0 h21

lemma q8Rep_irred (I : k) (hI : I * I = -1) (i : Fin 5) : (q8Rep I hI i).IsIrreducible := by
  match i with
  | 0 => exact isIrreducible_of_finrank_eq_one _ (by simp [fiveDim])
  | 1 => exact isIrreducible_of_finrank_eq_one _ (by simp [fiveDim])
  | 2 => exact isIrreducible_of_finrank_eq_one _ (by simp [fiveDim])
  | 3 => exact isIrreducible_of_finrank_eq_one _ (by simp [fiveDim])
  | 4 =>
    refine isIrreducible_fin2 (q8Rep I hI 4) (.a 1) (.xa 0) ?_
    intro v hv ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    have hI0 : I ≠ 0 := by
      intro h; rw [h, zero_mul] at hI; norm_num at hI
    have hc₁' : (q8Mat I (.a 1)).mulVec v = c₁ • v := hc₁
    have hc₂' : (q8Mat I (.xa 0)).mulVec v = c₂ • v := hc₂
    have h10 := congr_fun hc₁' 0
    have h11 := congr_fun hc₁' 1
    have h20 := congr_fun hc₂' 0
    have h21 := congr_fun hc₂' 1
    simp only [q8Mat, Matrix.mulVec, dotProduct, Matrix.empty_val', Matrix.cons_val_fin_one,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.smul_apply, smul_eq_mul,
      one_mul, zero_mul, neg_mul, add_zero, zero_add] at h10 h11 h20 h21
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := by
        intro h1; apply hv; ext j; fin_cases j <;> assumption
      rw [hv0, mul_zero] at h20
      exact hv1 (neg_eq_zero.mp h20)
    · have hc1_eq : c₁ = I := by
        have : (c₁ - I) * v 0 = 0 := by linear_combination h10.symm
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hv0)
      rw [hc1_eq] at h11
      have hv1 : v 1 = 0 := by
        have : (2 : k) * I * v 1 = 0 := by linear_combination h11.symm
        have h2I : (2 : k) * I ≠ 0 := mul_ne_zero (by norm_num) hI0
        exact (mul_eq_zero.mp this).resolve_left h2I
      rw [hv1, mul_zero] at h21
      exact hv0 h21

lemma tableVal_inj (i j : Fin 5) (h : ∀ c : Fin 5, tableVal k i c = tableVal k j c) : i = j := by
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | (have := h 0; norm_num [tableVal] at this; done)
    | (have := h 2; norm_num [tableVal] at this; done)
    | (have := h 3; norm_num [tableVal] at this; done)
    | (have := h 4; norm_num [tableVal] at this; done)

lemma d8Rep_noniso (i j : Fin 5) (h : Nonempty ((d8Rep k i).Equiv (d8Rep k j))) : i = j := by
  obtain ⟨φ⟩ := h
  apply tableVal_inj (k := k)
  intro c
  obtain ⟨g, hg⟩ : ∃ g : DihedralGroup 4, d8ClassIdx g = c := by
    fin_cases c
    · exact ⟨.r 0, rfl⟩
    · exact ⟨.r 2, rfl⟩
    · exact ⟨.r 1, rfl⟩
    · exact ⟨.sr 0, rfl⟩
    · exact ⟨.sr 1, rfl⟩
  rw [← hg, ← d8Rep_char, ← d8Rep_char, Representation.char_iso φ]

lemma q8Rep_noniso (I : k) (hI : I * I = -1) (i j : Fin 5)
    (h : Nonempty ((q8Rep I hI i).Equiv (q8Rep I hI j))) : i = j := by
  obtain ⟨φ⟩ := h
  apply tableVal_inj (k := k)
  intro c
  obtain ⟨g, hg⟩ : ∃ g : QuaternionGroup 2, q8ClassIdx g = c := by
    fin_cases c
    · exact ⟨.a 0, rfl⟩
    · exact ⟨.a 2, rfl⟩
    · exact ⟨.a 1, rfl⟩
    · exact ⟨.xa 0, rfl⟩
    · exact ⟨.xa 1, rfl⟩
  rw [← hg, ← q8Rep_char I hI, ← q8Rep_char I hI, Representation.char_iso φ]

noncomputable def d8System (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    CompleteIrrepSystem k (DihedralGroup 4) where
  ι := Fin 5
  fintypeι := inferInstance
  decEqι := inferInstance
  V := fun i => Fin (fiveDim i) → k
  addCommGroup := fun _ => inferInstance
  module := fun _ => inferInstance
  finDim := fun _ => inferInstance
  rep := d8Rep k
  irred := d8Rep_irred
  pairwise_noniso := d8Rep_noniso
  complete := complete_of_five_irreps
    (by rw [Nat.card_congr d8ConjEquiv, Nat.card_eq_fintype_card, Fintype.card_fin])
    fiveDim (d8Rep k) d8Rep_irred d8Rep_noniso

noncomputable def q8System (I : k) (hI : I * I = -1) :
    CompleteIrrepSystem k (QuaternionGroup 2) where
  ι := Fin 5
  fintypeι := inferInstance
  decEqι := inferInstance
  V := fun i => Fin (fiveDim i) → k
  addCommGroup := fun _ => inferInstance
  module := fun _ => inferInstance
  finDim := fun _ => inferInstance
  rep := q8Rep I hI
  irred := q8Rep_irred I hI
  pairwise_noniso := q8Rep_noniso I hI
  complete := complete_of_five_irreps
    (by rw [Nat.card_congr q8ConjEquiv, Nat.card_eq_fintype_card, Fintype.card_fin])
    fiveDim (q8Rep I hI) (q8Rep_irred I hI) (q8Rep_noniso I hI)

lemma d8_fs_indicator (i : Fin 5) :
    frobeniusSchurIndicator (d8Rep k i) = 1 := by
  unfold frobeniusSchurIndicator
  have hcard : (Nat.card (DihedralGroup 4) : k) = 8 := by
    rw [Nat.card_eq_fintype_card, show Fintype.card (DihedralGroup 4) = 8 by decide]; norm_num
  rw [hcard]
  have hsum : ∑ g : DihedralGroup 4, (d8Rep k i).character (g * g) = 8 := by
    simp_rw [d8Rep_char]
    let e : Fin 8 ≃ DihedralGroup 4 :=
      { toFun
          | 0 => .r 0 | 1 => .r 1 | 2 => .r 2 | 3 => .r 3
          | 4 => .sr 0 | 5 => .sr 1 | 6 => .sr 2 | 7 => .sr 3
        invFun
          | .r 0 => 0 | .r 1 => 1 | .r 2 => 2 | .r 3 => 3
          | .sr 0 => 4 | .sr 1 => 5 | .sr 2 => 6 | .sr 3 => 7
        left_inv := by decide
        right_inv := by decide }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fin.sum_univ_eight]
    change tableVal k i 0 + tableVal k i 1 + tableVal k i 0 + tableVal k i 1 +
      tableVal k i 0 + tableVal k i 0 + tableVal k i 0 + tableVal k i 0 = 8
    fin_cases i <;> simp [tableVal] <;> norm_num
  rw [hsum]
  norm_num

lemma q8_fs_indicator (I : k) (hI : I * I = -1) (i : Fin 5) :
    frobeniusSchurIndicator (q8Rep I hI i) = if i = 4 then -1 else 1 := by
  unfold frobeniusSchurIndicator
  have hcard : (Nat.card (QuaternionGroup 2) : k) = 8 := by
    rw [Nat.card_eq_fintype_card, show Fintype.card (QuaternionGroup 2) = 8 by decide]; norm_num
  rw [hcard]
  have hsum : ∑ g : QuaternionGroup 2, (q8Rep I hI i).character (g * g) =
      if i = 4 then -8 else 8 := by
    simp_rw [q8Rep_char]
    let e : Fin 8 ≃ QuaternionGroup 2 :=
      { toFun
          | 0 => .a 0 | 1 => .a 1 | 2 => .a 2 | 3 => .a 3
          | 4 => .xa 0 | 5 => .xa 1 | 6 => .xa 2 | 7 => .xa 3
        invFun
          | .a 0 => 0 | .a 1 => 1 | .a 2 => 2 | .a 3 => 3
          | .xa 0 => 4 | .xa 1 => 5 | .xa 2 => 6 | .xa 3 => 7
        left_inv := by decide
        right_inv := by decide }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fin.sum_univ_eight]
    change tableVal k i 0 + tableVal k i 1 + tableVal k i 0 + tableVal k i 1 +
      tableVal k i 1 + tableVal k i 1 + tableVal k i 1 + tableVal k i 1 =
      if i = 4 then -8 else 8
    fin_cases i <;> simp [tableVal] <;> norm_num
  rw [hsum]
  split_ifs <;> norm_num

theorem part3 :
    ∃ (G₁ G₂ : Type) (_ : Group G₁) (_ : Fintype G₁) (_ : Group G₂) (_ : Fintype G₂)
        (S₁ : CompleteIrrepSystem k G₁) (S₂ : CompleteIrrepSystem k G₂),
      Fintype.card G₁ = 8 ∧ Fintype.card G₂ = 8 ∧
      realConjClassCount G₁ = 5 ∧ realConjClassCount G₂ = 5 ∧
      HasIsomorphicCharacterTable S₁ S₂ ∧
      quatCount S₁ = 0 ∧ quatCount S₂ = 1 := by
  have hroot : ∃ I : k, I * I = -1 := by
    have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial k).degree ≠ 0 := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt]
      · simp
      · simp
    obtain ⟨I, hI⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + 1 : Polynomial k) hdeg
    refine ⟨I, ?_⟩
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at hI
    linear_combination hI
  obtain ⟨I, hI⟩ := hroot
  refine ⟨DihedralGroup 4, QuaternionGroup 2, inferInstance, inferInstance,
    inferInstance, inferInstance, d8System k, q8System I hI, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · unfold realConjClassCount
    have e1 : {c : ConjClasses (DihedralGroup 4) // IsRealConjClass c} ≃
        ConjClasses (DihedralGroup 4) :=
      { toFun := Subtype.val
        invFun := fun c => ⟨c, d8_all_real c⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr (e1.trans d8ConjEquiv), Nat.card_eq_fintype_card, Fintype.card_fin]
  · unfold realConjClassCount
    have e2 : {c : ConjClasses (QuaternionGroup 2) // IsRealConjClass c} ≃
        ConjClasses (QuaternionGroup 2) :=
      { toFun := Subtype.val
        invFun := fun c => ⟨c, q8_all_real c⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr (e2.trans q8ConjEquiv), Nat.card_eq_fintype_card, Fintype.card_fin]
  · refine ⟨d8ConjEquiv.trans q8ConjEquiv.symm, Equiv.refl (Fin 5), ?_, ?_, ?_⟩
    · intro c
      obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
      unfold conjClassCard
      have heq1 : ∀ x : DihedralGroup 4,
          ConjClasses.mk x = ConjClasses.mk g ↔ d8ClassIdx x = d8ClassIdx g := fun x => by
        rw [ConjClasses.mk_eq_mk_iff_isConj, d8_isConj_iff]
      have heq2 : ∀ y : QuaternionGroup 2,
          ConjClasses.mk y = (d8ConjEquiv.trans q8ConjEquiv.symm) (ConjClasses.mk g) ↔
            q8ClassIdx y = d8ClassIdx g := fun y => by
        have hd8 : d8ConjEquiv (ConjClasses.mk g) = d8ClassIdx g := rfl
        have hq8 : q8ConjEquiv (ConjClasses.mk y) = q8ClassIdx y := rfl
        constructor
        · intro h
          have := congr_arg q8ConjEquiv h
          simpa [hd8, hq8] using this
        · intro h
          apply q8ConjEquiv.injective
          simpa [hd8, hq8] using h
      have hcard : ∀ idx : Fin 5,
          Fintype.card {x : DihedralGroup 4 // d8ClassIdx x = idx} =
          Fintype.card {y : QuaternionGroup 2 // q8ClassIdx y = idx} := by decide
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      trans Fintype.card {x : DihedralGroup 4 // d8ClassIdx x = d8ClassIdx g}
      · exact Fintype.card_congr (Equiv.subtypeEquivRight heq1)
      · rw [hcard (d8ClassIdx g)]
        exact Fintype.card_congr (Equiv.subtypeEquivRight (fun y => (heq2 y).symm))
    · intro g₁ g₂ h
      have h1 : ConjClasses.mk g₁⁻¹ = ConjClasses.mk g₁ := by
        rw [ConjClasses.mk_eq_mk_iff_isConj, d8_isConj_iff]
        cases g₁ with
        | r i => fin_cases i <;> rfl
        | sr i => fin_cases i <;> rfl
      have h2 : ConjClasses.mk g₂⁻¹ = ConjClasses.mk g₂ := by
        rw [ConjClasses.mk_eq_mk_iff_isConj, q8_isConj_iff]
        cases g₂ with
        | a i => fin_cases i <;> rfl
        | xa i => fin_cases i <;> rfl
      rw [h1, h2, h]
    · intro i g₁ g₂ h
      have hd8 : d8ConjEquiv (ConjClasses.mk g₁) = d8ClassIdx g₁ := rfl
      have hq8 : q8ConjEquiv (ConjClasses.mk g₂) = q8ClassIdx g₂ := rfl
      have hidx : d8ClassIdx g₁ = q8ClassIdx g₂ := by
        have := congr_arg q8ConjEquiv h
        simpa [hd8, hq8] using this
      exact (d8Rep_char i g₁).trans (by rw [hidx]; exact (q8Rep_char I hI i g₂).symm)
  · unfold quatCount
    classical
    change Nat.card {i : Fin 5 // IsQuaternionicRep (d8Rep k i)} = 0
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hempty : (Finset.univ.filter fun i : Fin 5 => IsQuaternionicRep (d8Rep k i)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ hq
      haveI := d8Rep_irred (k := k) i
      have h1 := d8_fs_indicator (k := k) i
      have hm1 := (part1b (d8Rep k i)).2.2.1.mpr hq
      have : (2 : k) = 0 := by linear_combination h1.symm.trans hm1
      norm_num at this
    rw [hempty, Finset.card_empty]
  · unfold quatCount
    classical
    change Nat.card {i : Fin 5 // IsQuaternionicRep (q8Rep I hI i)} = 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsing : (Finset.univ.filter fun i : Fin 5 => IsQuaternionicRep (q8Rep I hI i)) = {4} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      haveI := q8Rep_irred I hI i
      rw [← (part1b (q8Rep I hI i)).2.2.1, q8_fs_indicator I hI i]
      by_cases hi : i = 4
      · simp [hi]
      · simp only [hi, ↓reduceIte, iff_false]
        intro h
        have : (2 : k) = 0 := by linear_combination h
        norm_num at this
    rw [hsing, Finset.card_singleton]

end Part3

end OMA.P_mo_260117

theorem OMA.solution : type_of% @OMA.S_mo_260117.main := by
  intro k _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ _ V _ _ _ ρ
    exact OMA.P_mo_260117.part1a ρ
  · intro G _ _ V _ _ _ ρ _
    exact OMA.P_mo_260117.part1b ρ
  · intro G _ _ V _ _ _ ρ _
    exact OMA.P_mo_260117.part1c ρ
  · intro G _ _ V _ _ _ ρ _ hodd
    exact OMA.P_mo_260117.part1d ρ hodd
  · intro G _ _ S
    exact ⟨OMA.P_mo_260117.part2_counts S,
           OMA.P_mo_260117.card_irrep_eq_card_conjClasses S,
           OMA.P_mo_260117.part2_brauer S,
           OMA.P_mo_260117.part2_involution S,
           OMA.P_mo_260117.part2_quat_formula S⟩
  · exact OMA.P_mo_260117.part3

