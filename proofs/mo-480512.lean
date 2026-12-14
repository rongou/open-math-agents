import OMAStatements.S_mo_480512
import Mathlib

open OMA.S_mo_480512

namespace OMA.P_mo_480512

def integerRep : DihedralGroup 4 → Matrix (Fin 2) (Fin 2) ℤ
  | .r i => match i.val with
    | 0 => Matrix.of ![![1, 0], ![0, 1]]
    | 1 => Matrix.of ![![0, -1], ![1, 0]]
    | 2 => Matrix.of ![![-1, 0], ![0, -1]]
    | _ => Matrix.of ![![0, 1], ![-1, 0]]
  | .sr i => match i.val with
    | 0 => Matrix.of ![![1, 0], ![0, -1]]
    | 1 => Matrix.of ![![0, -1], ![-1, 0]]
    | 2 => Matrix.of ![![-1, 0], ![0, 1]]
    | _ => Matrix.of ![![0, 1], ![1, 0]]

lemma faithful : Function.Injective stdRepD4 := by
  have hinj : Function.Injective integerRep := by decide
  intro g h eq
  apply hinj
  ext i j
  apply Int.cast_injective (α := ℂ)
  have rep (x) : stdRepD4 x = (integerRep x).map (Int.castRingHom ℂ) := by
    cases x <;> rfl
  simpa only [rep, Matrix.map_apply, Int.coe_castRingHom] using congrFun (congrFun eq i) j

lemma irreducible (v : Fin 2 → ℂ)
    (hr : ∃ c : ℂ, Matrix.mulVec (stdRepD4 (DihedralGroup.r 1)) v = c • v)
    (hs : ∃ c : ℂ, Matrix.mulVec (stdRepD4 (DihedralGroup.sr 0)) v = c • v) : v = 0 := by
  rcases hr with ⟨r, hr⟩
  rcases hs with ⟨s, hs⟩
  have rmat : stdRepD4 (DihedralGroup.r 1) = Matrix.of ![![0, -1], ![1, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [stdRepD4, show ZMod.val (1 : ZMod 4) = 1 from rfl]
  have smat : stdRepD4 (DihedralGroup.sr 0) = Matrix.of ![![1, 0], ![0, -1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [stdRepD4, show ZMod.val (0 : ZMod 4) = 0 from rfl]
  rw [rmat] at hr
  rw [smat] at hs
  have r0 : -(v 1) = r * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hr (0 : Fin 2)
  have r1 : v 0 = r * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hr (1 : Fin 2)
  have s0 : v 0 = s * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hs (0 : Fin 2)
  have s1 : -(v 1) = s * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hs (1 : Fin 2)
  have hz : v 0 * v 1 = 0 := by
    linear_combination (v 1 * s0 - v 0 * s1) / 2
  rcases mul_eq_zero.mp hz with h | h
  · have h' : v 1 = 0 := by simpa [h] using r0
    funext i
    fin_cases i <;> first | exact h | exact h'
  · have h' : v 0 = 0 := by simpa [h] using r1
    funext i
    fin_cases i <;> first | exact h | exact h'

lemma middle : stdRepD4 (DihedralGroup.r 2) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [stdRepD4, Matrix.one_apply, show ZMod.val (2 : ZMod 4) = 2 from rfl]

lemma rotation_commutator : (DihedralGroup.r 2 : DihedralGroup 4) =
    DihedralGroup.r 1 * DihedralGroup.sr 0 * (DihedralGroup.r 1)⁻¹ * (DihedralGroup.sr 0)⁻¹ := by
  decide

lemma square_five : unit5 ^ 2 = unit9 := by decide
lemma square_nine : unit9 ^ 2 = 1 := by decide

def diagonal : compositumGal := ⟨(DihedralGroup.r 2, unit9), by
  change piG (DihedralGroup.r 2) = piH' unit9
  decide⟩

instance (p : DihedralGroup 4 × (ZMod 16)ˣ) : Decidable (p ∈ compositumGal) :=
  inferInstanceAs (Decidable (piG p.1 = piH' p.2))

instance (p : compositumGal) : Decidable (p ∈ ramSubgroup3) :=
  inferInstanceAs (Decidable (p.1 = (1, 1) ∨ p.1 = (DihedralGroup.r 2, unit9)))

lemma unique_diagonal (K : Subgroup compositumGal)
    (hK : ∃ a : compositumGal, a ≠ 1 ∧ ∀ p : compositumGal, p ∈ K ↔ p = 1 ∨ p = a)
    (hG : ∃ p ∈ K, p.1.1 = DihedralGroup.r 2)
    (hH : ∃ p ∈ K, p.1.2 = unit9) : K = ramSubgroup3 := by
  obtain ⟨a, _, ha⟩ := hK
  obtain ⟨g, hg, hrg⟩ := hG
  obtain ⟨u, hu, hru⟩ := hH
  have hg' : g ≠ 1 := by
    rintro rfl
    exact (by decide : (1 : DihedralGroup 4) ≠ DihedralGroup.r 2) hrg
  have hu' : u ≠ 1 := by
    rintro rfl
    exact (by decide : (1 : (ZMod 16)ˣ) ≠ unit9) hru
  have hga := ((ha g).mp hg).resolve_left hg'
  have hua := ((ha u).mp hu).resolve_left hu'
  have hd : a = diagonal := Subtype.ext (Prod.ext (hga ▸ hrg) (hua ▸ hru))
  ext p
  rw [ha, hd]
  change (p = 1 ∨ p = diagonal) ↔ p.1 = (1, 1) ∨ p.1 = (DihedralGroup.r 2, unit9)
  exact or_congr Subtype.ext_iff Subtype.ext_iff

def exponent (u : (ZMod 16)ˣ) : ZMod 4 :=
  match (u : ZMod 16).val with
  | 5 | 11 => 1
  | 9 | 7 => 2
  | 13 | 3 => 3
  | _ => 0

lemma character_exists : ∃ χ : (ZMod 16)ˣ →* ℂˣ, χ unit9 ≠ 1 := by
  let i : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hi : i ^ 4 = 1 := by
    apply Units.ext
    change Complex.I ^ 4 = 1
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq]
    norm_num
  have hexp : ∀ u v : (ZMod 16)ˣ, exponent (u * v) = exponent u + exponent v := by decide
  let χ : (ZMod 16)ˣ →* ℂˣ :=
    { toFun := fun u => i ^ (exponent u).val
      map_one' := by change i ^ 0 = 1; simp
      map_mul' := fun u v => by
        change i ^ (exponent (u * v)).val = i ^ (exponent u).val * i ^ (exponent v).val
        rw [hexp, ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ hi] }
  refine ⟨χ, fun h => ?_⟩
  have hh : Complex.I ^ 2 = (1 : ℂ) := congrArg (fun u : ℂˣ => (u : ℂ)) h
  rw [Complex.I_sq] at hh
  norm_num at hh

lemma nine_iff (χ : (ZMod 16)ˣ →* ℂˣ) : χ unit9 ≠ 1 ↔ χ unit9 = -1 := by
  have h : χ unit9 ^ 2 = 1 ^ 2 := by rw [← map_pow, square_nine, map_one, one_pow]
  rcases Units.sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · simp [h]
  · simp [h, show (-1 : ℂˣ) ≠ 1 from fun e => by
      have hh : (-1 : ℂ) = 1 := congrArg (fun u : ℂˣ => (u : ℂ)) e
      norm_num at hh]

lemma twist_iff (χ : (ZMod 16)ˣ →* ℂˣ) :
    (∀ p : compositumGal, p ∈ ramSubgroup3 → (χ p.1.2 : ℂ) • stdRepD4 p.1.1 = 1) ↔ χ unit9 ≠ 1 := by
  rw [nine_iff]
  constructor
  · intro h
    have hm : (χ unit9 : ℂ) • stdRepD4 (DihedralGroup.r 2) = 1 := h diagonal (Or.inr rfl)
    rw [middle] at hm
    have hv := congrFun (congrFun hm (0 : Fin 2)) (0 : Fin 2)
    apply Units.ext
    change (χ unit9 : ℂ) = -1
    simp at hv
    linear_combination -hv
  · intro h p hp
    change p.1 = (1, 1) ∨ p.1 = (DihedralGroup.r 2, unit9) at hp
    rcases hp with hp | hp
    · rw [hp]
      simp
    · rw [hp]
      simp [h, middle]

end OMA.P_mo_480512

open OMA.P_mo_480512

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_480512.main := by
  refine ⟨⟨faithful, irreducible, rotation_commutator, by decide, middle, ?_⟩,
    ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_, unique_diagonal⟩,
    ⟨character_exists, ?_, ?_, ?_⟩⟩
  · intro χ
    have h : χ (DihedralGroup.r 2) = 1 := by
      rw [rotation_commutator]
      simp only [map_mul, map_inv]
      rw [mul_comm (χ (DihedralGroup.r 1) * χ (DihedralGroup.sr 0)),
        ← mul_assoc, inv_mul_cancel, one_mul, mul_inv_cancel]
    refine ⟨h, fun hm => ?_⟩
    simp only [h, Units.val_one, one_smul, middle] at hm
    have hv := congrFun (congrFun hm (0 : Fin 2)) (0 : Fin 2)
    norm_num at hv
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_eq_fintype_card]; decide
  · change ∀ p : compositumGal, p ∈ ramSubgroup3 → p ∈ Subgroup.center compositumGal
    decide
  · intro χ
    refine ⟨twist_iff χ, nine_iff χ, ?_⟩
    rw [Units.ext_iff, ← square_five, map_pow, Units.val_pow_eq_pow_val]
    change (χ unit5 : ℂ) ^ 2 = -1 ↔ _
    rw [← Complex.I_sq, sq_eq_sq_iff_eq_or_eq_neg]
  · rintro ⟨χ, h⟩
    have hs : (χ unit5 : ℝ) ^ 2 = -1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, square_five, h]
      rfl
    nlinarith [sq_nonneg (χ unit5 : ℝ)]
  · intro W inst q W3 h χ
    rw [← twist_iff χ]
    constructor
    · intro hw p hp
      rw [← h] at hp
      obtain ⟨w, hw3, rfl⟩ := hp
      exact hw w hw3
    · intro ht w hw
      apply ht
      rw [← h]
      exact ⟨w, hw, rfl⟩
