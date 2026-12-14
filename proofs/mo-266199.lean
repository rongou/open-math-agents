import OMAStatements.S_mo_266199
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib

open OMA.S_mo_266199

namespace OMA.P_mo_266199

noncomputable abbrev asField {K : Type} (F : FieldData K) : Field K := by
  classical
  letI : Zero K := ⟨F.zero⟩
  letI : One K := ⟨F.one⟩
  letI : Add K := ⟨F.add⟩
  letI : Neg K := ⟨F.neg⟩
  letI : Mul K := ⟨F.mul⟩
  letI : Inv K := ⟨fun x => if x = F.zero then F.zero else F.inv x⟩
  refine Field.ofMinimalAxioms K F.add_assoc F.zero_add ?_ F.mul_assoc F.mul_comm
    F.one_mul ?_ ?_ F.left_distrib ⟨F.one, F.zero, F.one_ne_zero⟩
  · intro x
    exact (F.add_comm _ _).trans (F.add_neg x)
  · intro x hx
    change x ≠ F.zero at hx
    change F.mul x (if x = F.zero then F.zero else F.inv x) = F.one
    rw [if_neg hx]
    exact F.mul_inv x hx
  · change (if F.zero = F.zero then F.zero else F.inv F.zero) = F.zero
    rw [if_pos rfl]

theorem inv_eq {K : Type} (F : FieldData K) (x : K) (hx : x ≠ F.zero) :
    letI := asField F
    F.inv x = x⁻¹ := by
  classical
  change F.inv x = (if x = F.zero then F.zero else F.inv x)
  rw [if_neg hx]

theorem npow_eq {K : Type} (F : FieldData K) (x : K) (n : Nat) :
    letI := asField F
    OMA.S_mo_266199.npow F x n = x ^ n := by
  letI := asField F
  induction n with
  | zero => exact (pow_zero x).symm
  | succ n ih =>
    change x * OMA.S_mo_266199.npow F x n = x ^ (n + 1)
    rw [ih, pow_succ']

theorem zpow_eq {K : Type} (F : FieldData K) (x : K) (hx : x ≠ F.zero) (n : Int) :
    letI := asField F
    OMA.S_mo_266199.zpow F x n = x ^ n := by
  letI := asField F
  cases n with
  | ofNat n =>
    change OMA.S_mo_266199.npow F x n = x ^ (n : Int)
    rw [npow_eq, zpow_natCast]
  | negSucc n =>
    change OMA.S_mo_266199.npow F (F.inv x) (n + 1) = x ^ (Int.negSucc n)
    rw [npow_eq, inv_eq F x hx, zpow_negSucc, inv_pow]

theorem term_identity {K : Type} (F : FieldData K) (r w z t : K)
    (hr : r ≠ F.zero) (hw : w ≠ F.zero) (hz : z ≠ F.zero) (ht : t ≠ F.zero) (n : Int)
    (h : F.sub F.one (F.mul (F.mul w w) (OMA.S_mo_266199.zpow F (F.mul r r) n)) ≠ F.zero) :
    F.mul (F.mul w (F.inv t)) (zwegTerm F r (F.mul w w) z n) =
      F.mul (F.neg (F.mul (F.inv w) (F.inv t)))
        (polTerm F r (F.inv (F.mul w w)) (F.neg (F.mul r z)) n) := by
  letI := asField F
  have hww : w * w ≠ 0 := mul_ne_zero hw hw
  have hrr : r * r ≠ 0 := mul_ne_zero hr hr
  have hrz : -(r * z) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hr hz)
  have hm : -(1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  unfold zwegTerm polTerm at *
  have hq : F.mul r r ≠ F.zero := hrr
  have hs : F.neg (F.mul r z) ≠ F.zero := hrz
  have ho : F.neg F.one ≠ F.zero := hm
  have ha : F.mul w w ≠ F.zero := hww
  simp only [zpow_eq F _ hr, zpow_eq F _ hz, zpow_eq F _ hq, zpow_eq F _ hs,
    zpow_eq F _ ho, inv_eq F _ hw, inv_eq F _ ht, inv_eq F _ ha] at h ⊢
  change 1 - (w * w) * (r * r) ^ n ≠ 0 at h
  have hd : (r * r) ^ n - (w * w)⁻¹ = -(1 - (w * w) * (r * r) ^ n) * (w * w)⁻¹ := by
    apply (eq_mul_inv_iff_mul_eq₀ hww).2
    rw [sub_mul, inv_mul_cancel₀ hww]
    ring
  have hd' : (r * r) ^ n - (w * w)⁻¹ ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (neg_ne_zero.mpr h) (inv_ne_zero hww)
  have hnum : r ^ (n * n) * (-(r * z)) ^ n =
      (-1 : K) ^ n * (r ^ (n * (n + 1)) * z ^ n) := by
    rw [show -(r * z) = (-1 : K) * (r * z) by ring,
      show n * (n + 1) = n * n + n by ring, zpow_add₀ hr]
    simp only [mul_zpow]
    ring
  change (w * t⁻¹) * (((-1 : K) ^ n * (r ^ (n * (n + 1)) * z ^ n)) *
      F.inv (1 - (w * w) * (r * r) ^ n)) =
    -(w⁻¹ * t⁻¹) * ((r ^ (n * n) * (-(r * z)) ^ n) *
      F.inv ((r * r) ^ n - (w * w)⁻¹))
  rw [inv_eq F _ h, inv_eq F _ hd', hnum, hd, mul_inv_rev, inv_neg, inv_inv]
  field_simp [hw] <;> ring

theorem smul_eq {K : Type} (F : FieldData K) (b : K) (n : Int) :
    letI := asField F
    OMA.S_mo_266199.zsmul F b n = n • b := by
  letI := asField F
  have hn (m : Nat) : OMA.S_mo_266199.nsmul F b m = m • b := by
    induction m with
    | zero => exact (zero_nsmul b).symm
    | succ m ih =>
      change OMA.S_mo_266199.nsmul F b m + b = (m + 1) • b
      rw [ih, succ_nsmul]
  cases n with
  | ofNat m =>
    change OMA.S_mo_266199.nsmul F b m = (m : Int) • b
    rw [natCast_zsmul, hn]
  | negSucc m =>
    change -(OMA.S_mo_266199.nsmul F b (m + 1)) = (Int.negSucc m) • b
    rw [negSucc_zsmul, hn]

end OMA.P_mo_266199

open OMA.P_mo_266199

theorem OMA.solution : type_of% @OMA.S_mo_266199.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨ℚ, ⟨⟨0, 1, (· + ·), (- ·), (· * ·), (·⁻¹), add_assoc, add_comm,
      zero_add, add_neg_cancel, mul_assoc, mul_comm, one_mul, mul_add,
      fun _ h => mul_inv_cancel₀ h, one_ne_zero⟩⟩⟩
  · intro K F r w z t hr hw hz ht
    dsimp only
    have h := term_identity F r w z t hr hw hz ht
    refine ⟨h, ?_⟩
    intro N hN
    induction N with
    | zero => exact h 0 (hN 0)
    | succ N ih =>
      simp only [symSum, F.left_distrib, ih, h _ (hN _)]
  · intro K G F op M hd hm g j
    letI := asField F
    have hdg : (M g).d ≠ (0 : K) := hd g
    have hdj : (M j).d ≠ (0 : K) := hd j
    have hdp : F.mul (M g).d (M j).d ≠ F.zero := mul_ne_zero hdg hdj
    rw [hm]
    simp only [ratioChar, shadowVal, utMul, inv_eq F _ hdp,
      inv_eq F _ hdg, inv_eq F _ hdj]
    change (M g).a * (M j).a * ((M g).d * (M j).d)⁻¹ =
        (M g).a * (M g).d⁻¹ * ((M j).a * (M j).d⁻¹) ∧
      ((M g).a * (M j).c + (M g).c * (M j).d) * ((M g).d * (M j).d)⁻¹ =
        (M g).a * (M g).d⁻¹ * ((M j).c * (M j).d⁻¹) + (M g).c * (M g).d⁻¹
    constructor <;> field_simp [hdg, hdj] <;> ring
  · intro K F M k t k' t' hd ht hv
    letI := asField F
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv.symm
    have hp : F.mul M.d t ≠ F.zero := mul_ne_zero hd ht
    refine ⟨hp, ?_⟩
    simp only [ratioChar, shadowVal, inv_eq F _ hp, inv_eq F _ ht, inv_eq F _ hd]
    change (M.a * k + M.c * t) * (M.d * t)⁻¹ =
      M.a * M.d⁻¹ * (k * t⁻¹) + M.c * M.d⁻¹
    have hd' : M.d ≠ (0 : K) := hd
    have ht' : t ≠ (0 : K) := ht
    field_simp [hd', ht'] <;> ring
  · intro K F M m m' R S hd hm
    letI := asField F
    subst m'
    have hd' : M.d ≠ (0 : K) := hd
    simp only [ratioChar, shadowVal, inv_eq F _ hd', FieldData.sub]
    constructor
    · change ((M.a * M.d⁻¹ * m + M.c * M.d⁻¹) + S = M.a * M.d⁻¹ * (m + R)) ↔
        S + -(M.a * M.d⁻¹ * R) = -(M.c * M.d⁻¹)
      constructor <;> intro h <;> linear_combination h
    · change (S + -(M.a * M.d⁻¹ * R) = -(M.c * M.d⁻¹)) ↔ _
      simp only [utMul, utUnip, utDiag, UTMat.mk.injEq]
      change (S + -(M.a * M.d⁻¹ * R) = -(M.c * M.d⁻¹)) ↔
        ((1 * M.a) * 1 = M.a ∧
          (1 * M.a) * -R + (1 * M.c + S * M.d) * 1 = 0 ∧ (1 * M.d) * 1 = M.d)
      simp only [one_mul, mul_one, true_and, and_true]
      constructor <;> intro h <;> field_simp [hd'] at h ⊢ <;> linear_combination h
  · intro K F b hb
    letI := asField F
    dsimp only
    have gauge (s r : K) :
        utMul F (utMul F (utUnip F s) ⟨F.one, b, F.one⟩) (utUnip F (F.neg r)) =
          utDiag F F.one F.one ↔ -r + (b + s) = 0 := by
      simp only [utMul, utUnip, utDiag, UTMat.mk.injEq]
      change ((1 * (1 : K)) * 1 = 1 ∧ (1 * (1 : K)) * -r +
        (1 * b + s * 1) * 1 = 0 ∧ (1 * (1 : K)) * 1 = 1) ↔ _
      simp
    constructor
    · rintro ⟨R, hi, hs⟩
      have he := (gauge _ _).mp (hs 0)
      rw [hi] at he
      apply hb
      change b = 0
      linear_combination he
    · intro n
      apply (gauge _ _).mpr
      change -(-(OMA.S_mo_266199.zsmul F b n)) +
        (b + -(OMA.S_mo_266199.zsmul F b (n + 1))) = 0
      rw [smul_eq, smul_eq, add_zsmul, one_zsmul]
      ring
