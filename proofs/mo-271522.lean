import OMAStatements.S_mo_271522
import Mathlib

namespace OMA.P_mo_271522

abbrev G3 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

lemma card_G3 : Nat.card G3 = 24 := by
  rw [Nat.card_eq_fintype_card]
  decide

def Q8 : Subgroup G3 where
  carrier := {g : G3 | g ^ 8 = 1}
  mul_mem' {a b} ha hb := by
    change a ^ 8 = 1 at ha
    change b ^ 8 = 1 at hb
    change (a * b) ^ 8 = 1
    revert a b ha hb
    decide +kernel
  one_mem' := by
    change (1 : G3) ^ 8 = 1
    simp
  inv_mem' {a} ha := by
    change a ^ 8 = 1 at ha
    change a⁻¹ ^ 8 = 1
    rw [inv_pow, ha, inv_one]

lemma Q8_normal : Q8.Normal where
  conj_mem n hn g := by
    change n ^ 8 = 1 at hn
    change (g * n * g⁻¹) ^ 8 = 1
    rw [conj_pow, hn, mul_one, mul_inv_cancel]

def u3 : G3 := ⟨!![1, 1; 0, 1], by decide⟩
def v3 : G3 := ⟨!![1, 0; 1, 1], by decide⟩
def a3 : G3 := u3 * v3⁻¹ * u3
def b3 : G3 := u3 * a3 * u3⁻¹

lemma u3_eq_sq : u3 = (u3 ^ 2) ^ 2 := by decide
lemma v3_eq_sq : v3 = (v3 ^ 2) ^ 2 := by decide

lemma a3_mem_Q8 : a3 ∈ Q8 := by change a3 ^ 8 = 1; decide
lemma b3_mem_Q8 : b3 ∈ Q8 := by change b3 ^ 8 = 1; decide
lemma comm_a3_b3 : a3 * b3 * a3⁻¹ * b3⁻¹ = -1 := by decide
lemma a3_b3_ne : a3 * b3 ≠ b3 * a3 := by decide

lemma Q8_eq_elements (g : G3) (hg : g ∈ Q8) :
    g = 1 ∨ g = a3 ∨ g = a3 ^ 2 ∨ g = a3 ^ 3 ∨
    g = b3 ∨ g = a3 * b3 ∨ g = a3 ^ 2 * b3 ∨ g = a3 ^ 3 * b3 := by
  change g ^ 8 = 1 at hg
  revert g hg
  decide

lemma card_Q8 : Nat.card Q8 = 8 := by
  let S : Finset G3 := {1, a3, a3 ^ 2, a3 ^ 3, b3, a3 * b3, a3 ^ 2 * b3, a3 ^ 3 * b3}
  have hS : (Q8 : Set G3) = (S : Set G3) := by
    ext g
    simp only [SetLike.mem_coe, Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact Q8_eq_elements g
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Q8.one_mem
      · exact a3_mem_Q8
      · exact Q8.pow_mem a3_mem_Q8 2
      · exact Q8.pow_mem a3_mem_Q8 3
      · exact b3_mem_Q8
      · exact Q8.mul_mem a3_mem_Q8 b3_mem_Q8
      · exact Q8.mul_mem (Q8.pow_mem a3_mem_Q8 2) b3_mem_Q8
      · exact Q8.mul_mem (Q8.pow_mem a3_mem_Q8 3) b3_mem_Q8
  rw [show Nat.card Q8 = Nat.card (Q8 : Set G3) from rfl, hS, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

lemma index_Q8 : Q8.index = 3 := by
  have h := Subgroup.index_mul_card Q8
  rw [card_Q8, card_G3] at h
  omega

lemma no_index_two (H : Subgroup G3) : H.index ≠ 2 := by
  intro hidx
  have hnorm : H.Normal := Subgroup.normal_of_index_eq_two hidx
  have hcardH : Nat.card H = 12 := by
    have h := Subgroup.index_mul_card H
    rw [hidx, card_G3] at h
    omega
  have hsq : ∀ g : G3, g ^ 2 ∈ H := by
    intro g
    have hq : Nat.card (G3 ⧸ H) = 2 := by
      rw [← Subgroup.index_eq_card, hidx]
    haveI : Fintype (G3 ⧸ H) := Fintype.ofFinite (G3 ⧸ H)
    have hpow : (QuotientGroup.mk g : G3 ⧸ H) ^ Nat.card (G3 ⧸ H) = 1 := by
      rw [Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    rw [hq] at hpow
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hpow
    exact hpow
  have hu : u3 ∈ H := by rw [u3_eq_sq]; exact hsq (u3 ^ 2)
  have hv : v3 ∈ H := by rw [v3_eq_sq]; exact hsq (v3 ^ 2)
  have ha : a3 ∈ H := H.mul_mem (H.mul_mem hu (H.inv_mem hv)) hu
  have hb : b3 ∈ H := H.mul_mem (H.mul_mem hu ha) (H.inv_mem hu)
  have hle : Q8 ≤ H := by
    intro g hg
    rcases Q8_eq_elements g hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact H.one_mem
    · exact ha
    · exact H.pow_mem ha 2
    · exact H.pow_mem ha 3
    · exact hb
    · exact H.mul_mem ha hb
    · exact H.mul_mem (H.pow_mem ha 2) hb
    · exact H.mul_mem (H.pow_mem ha 3) hb
  have hdvd : Nat.card Q8 ∣ Nat.card H := Subgroup.card_dvd_of_le hle
  rw [card_Q8, hcardH] at hdvd
  norm_num at hdvd

lemma eq_Q8_of_index_three (H : Subgroup G3) (hidx : H.index = 3) : H = Q8 := by
  have hcardH : Nat.card H = 8 := by
    have h := Subgroup.index_mul_card H
    rw [hidx, card_G3] at h
    omega
  have hle : H ≤ Q8 := by
    intro g hg
    change g ^ 8 = 1
    haveI : Fintype H := Fintype.ofFinite H
    have hpow : (⟨g, hg⟩ : H) ^ Nat.card H = 1 := by
      rw [Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    rw [hcardH] at hpow
    exact congrArg Subtype.val hpow
  exact Subgroup.eq_of_le_of_card_ge hle (by rw [card_Q8, hcardH])

end OMA.P_mo_271522

theorem OMA.solution : type_of% @OMA.S_mo_271522.main := by
  refine ⟨OMA.P_mo_271522.no_index_two,
    ⟨OMA.P_mo_271522.Q8, OMA.P_mo_271522.index_Q8, OMA.P_mo_271522.eq_Q8_of_index_three⟩, ?_⟩
  intro H hidx
  have hH : H = OMA.P_mo_271522.Q8 := OMA.P_mo_271522.eq_Q8_of_index_three H hidx
  subst hH
  refine ⟨OMA.P_mo_271522.Q8_normal, ?_, ?_⟩
  · intro hcomm
    exact OMA.P_mo_271522.a3_b3_ne
      (hcomm OMA.P_mo_271522.a3 OMA.P_mo_271522.a3_mem_Q8
        OMA.P_mo_271522.b3 OMA.P_mo_271522.b3_mem_Q8)
  · intro ρ hneg v hv heig
    obtain ⟨c₁, hc₁⟩ := heig OMA.P_mo_271522.a3 OMA.P_mo_271522.a3_mem_Q8
    obtain ⟨c₂, hc₂⟩ := heig OMA.P_mo_271522.b3 OMA.P_mo_271522.b3_mem_Q8
    obtain ⟨c₃, hc₃⟩ := heig OMA.P_mo_271522.a3⁻¹ (OMA.P_mo_271522.Q8.inv_mem OMA.P_mo_271522.a3_mem_Q8)
    obtain ⟨c₄, hc₄⟩ := heig OMA.P_mo_271522.b3⁻¹ (OMA.P_mo_271522.Q8.inv_mem OMA.P_mo_271522.b3_mem_Q8)
    have hmul : ∀ (x y : OMA.P_mo_271522.G3) (cx cy : ℂ),
        (ρ x).val.mulVec v = cx • v → (ρ y).val.mulVec v = cy • v →
        (ρ (x * y)).val.mulVec v = (cx * cy) • v := by
      intro x y cx cy hx hy
      rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul, hx, smul_smul, mul_comm]
    have h13 : c₁ * c₃ = 1 := by
      have h := hmul OMA.P_mo_271522.a3 OMA.P_mo_271522.a3⁻¹ c₁ c₃ hc₁ hc₃
      rw [mul_inv_cancel, map_one, Units.val_one, Matrix.one_mulVec] at h
      have h' : (c₁ * c₃ - 1) • v = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
      rcases smul_eq_zero.mp h' with h0 | h0
      · exact sub_eq_zero.mp h0
      · exact absurd h0 hv
    have h24 : c₂ * c₄ = 1 := by
      have h := hmul OMA.P_mo_271522.b3 OMA.P_mo_271522.b3⁻¹ c₂ c₄ hc₂ hc₄
      rw [mul_inv_cancel, map_one, Units.val_one, Matrix.one_mulVec] at h
      have h' : (c₂ * c₄ - 1) • v = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
      rcases smul_eq_zero.mp h' with h0 | h0
      · exact sub_eq_zero.mp h0
      · exact absurd h0 hv
    have hcomm_vec : (ρ (OMA.P_mo_271522.a3 * OMA.P_mo_271522.b3 * OMA.P_mo_271522.a3⁻¹ * OMA.P_mo_271522.b3⁻¹)).val.mulVec v =
        (c₁ * c₂ * c₃ * c₄) • v :=
      hmul _ _ _ _ (hmul _ _ _ _ (hmul _ _ _ _ hc₁ hc₂) hc₃) hc₄
    rw [OMA.P_mo_271522.comm_a3_b3, hneg, Units.val_neg, Units.val_one,
      Matrix.neg_mulVec, Matrix.one_mulVec] at hcomm_vec
    have hprod : c₁ * c₂ * c₃ * c₄ = 1 := by
      calc c₁ * c₂ * c₃ * c₄ = (c₁ * c₃) * (c₂ * c₄) := by ring
        _ = 1 * 1 := by rw [h13, h24]
        _ = 1 := one_mul 1
    rw [hprod, one_smul] at hcomm_vec
    have h2v : (2 : ℂ) • v = 0 := by
      calc (2 : ℂ) • v = v + v := two_smul ℂ v
        _ = v + (-v) := by rw [hcomm_vec]
        _ = 0 := add_neg_cancel v
    rcases smul_eq_zero.mp h2v with h0 | h0
    · norm_num at h0
    · exact hv h0
