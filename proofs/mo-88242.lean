import OMAStatements.S_mo_88242
import Mathlib

namespace OMA.Aux88242

open OMA.S_mo_88242 Polynomial

theorem no_rat_root (p : ℕ) (hp : p.Prime) : ∀ b : ℚ, b ^ p ≠ (p : ℚ) := by
  intro b hb
  have := Fact.mk hp
  have h1 : padicValRat p (b ^ p) = (p : ℤ) * padicValRat p b := padicValRat.pow b
  rw [hb, padicValRat.self hp.one_lt] at h1
  have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  rcases le_or_gt (padicValRat p b) 0 with h | h <;> nlinarith

def S (p : ℕ) : Set ℕ := Set.range (fun k : ℕ => p ^ k)

theorem K_eq (p : ℕ) (hp0 : p ≠ 0) :
    K p = IntermediateField.adjoin ℚ {b : ℂ | ∃ n ∈ S p, n ≠ 0 ∧ b ^ n = 1} := by
  unfold K
  congr 1
  ext z
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨p ^ k, ⟨k, rfl⟩, pow_ne_zero _ hp0, hk⟩
  · rintro ⟨n, ⟨k, rfl⟩, -, h⟩
    exact ⟨k, h⟩

theorem odd_case (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : ¬ ∃ x ∈ K p, x ^ p = (p : ℂ) := by
  rintro ⟨x, hx, hxp⟩
  have hp0 : p ≠ 0 := hp.ne_zero
  obtain ⟨L, hL⟩ : ∃ L : IntermediateField ℚ ℂ, L = K p := ⟨_, rfl⟩
  have hLdef : L = IntermediateField.adjoin ℚ {b : ℂ | ∃ n ∈ S p, n ≠ 0 ∧ b ^ n = 1} := by
    rw [hL, K_eq p hp0]
  have : IsCyclotomicExtension (S p) ℚ L := by
    rw [hLdef]
    exact IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot (S p) ℚ ℂ
      (fun n _ hn => ⟨_, Complex.isPrimitiveRoot_exp n hn⟩)
  have : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois (S p) ℚ L
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r ^ p = (p : ℝ) :=
    ⟨_, Real.rpow_inv_natCast_pow (Nat.cast_nonneg p) hp0⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hp0] at hr
    exact hp0 (by exact_mod_cast hr.symm)
  have hrc : (r : ℂ) ^ p = (p : ℂ) := by exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) hr
  have hrc0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
  have hgen : ∀ z : ℂ, z ^ p = 1 → z ∈ L := by
    intro z hz
    rw [hL]
    exact IntermediateField.subset_adjoin ℚ _ ⟨1, by rw [pow_one]; exact hz⟩
  have hxL : x ∈ L := hL ▸ hx
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp0
  have hrL : (r : ℂ) ∈ L := by
    have h1 : ((r : ℂ) / x) ^ p = 1 := by rw [div_pow, hrc, hxp]; exact div_self hpc
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow hp0] at hxp
      exact hpc hxp.symm
    have h2 : (r : ℂ) = (r : ℂ) / x * x := by field_simp
    rw [h2]; exact mul_mem (hgen _ h1) hxL
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ p := ⟨_, Complex.isPrimitiveRoot_exp p hp0⟩
  have hζL : ζ ∈ L := hgen ζ hζ.pow_eq_one
  let x' : L := ⟨(r : ℂ), hrL⟩
  let ζ' : L := ⟨ζ, hζL⟩
  let q : ℚ[X] := X ^ p - C (p : ℚ)
  have hirr : Irreducible q := X_pow_sub_C_irreducible_of_prime hp (no_rat_root p hp)
  have hmon : q.Monic := monic_X_pow_sub_C _ hp0
  let F : IntermediateField ℚ L := IntermediateField.adjoin ℚ {x'}
  let g : F := ⟨x', IntermediateField.mem_adjoin_simple_self ℚ x'⟩
  have hx'p : x' ^ p = (p : L) := Subtype.ext (by simpa using hrc)
  have hg : g ^ p = (p : F) := Subtype.ext (by simpa using hx'p)
  have hag : aeval g q = 0 := by simp [q, hg]
  have hmg : minpoly ℚ g = q := (minpoly.eq_of_irreducible_of_monic hirr hag hmon).symm
  have hab : IsAbelianGalois ℚ F := IsAbelianGalois.tower_bot ℚ F L
  have hgal : IsGalois ℚ F := hab.toIsGalois
  have hnorm : Normal ℚ F := hgal.to_normal
  have hsplit : (q.map (algebraMap ℚ F)).Splits := by rw [← hmg]; exact Normal.splits hnorm g
  let y : L := x' * ζ'
  have hζ'p : ζ' ^ p = 1 := Subtype.ext (by simpa using hζ.pow_eq_one)
  have hy : y ^ p = (p : L) := by rw [mul_pow, hx'p, hζ'p, mul_one]
  have hay : aeval y q = 0 := by simp [q, hy]
  have hmy : minpoly ℚ y = q := (minpoly.eq_of_irreducible_of_monic hirr hay hmon).symm
  have hyF : y ∈ F :=
    IsIntegral.mem_intermediateField_of_minpoly_splits ⟨q, hmon, hay⟩ (by rw [hmy]; exact hsplit)
  have hreal : ∀ z : L, z ∈ F → (starRingEnd ℂ) (z : ℂ) = (z : ℂ) := by
    intro z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff] at hz
      rw [hz]; exact Complex.conj_ofReal r
    | algebraMap c => simp
    | add a b _ _ ha hb => rw [AddMemClass.coe_add, map_add, ha, hb]
    | mul a b _ _ ha hb => rw [MulMemClass.coe_mul, map_mul, ha, hb]
    | inv a _ ha => rw [IntermediateField.coe_inv, map_inv₀, ha]
  have h3 := hreal y hyF
  have h4 : (starRingEnd ℂ) ζ = ζ := by
    have h8 : ((y : L) : ℂ) = (r : ℂ) * ζ := rfl
    rw [h8, map_mul, Complex.conj_ofReal] at h3
    exact mul_left_cancel₀ hrc0 h3
  have h5 : ζ ^ 2 = 1 := by
    have h6 : ζ * (starRingEnd ℂ) ζ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ.norm'_eq_one hp0]; simp
    rw [h4] at h6; rw [sq]; exact h6
  have h7 : p ∣ 2 := hζ.dvd_of_pow_eq_one 2 h5
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h7)

theorem two_case : ∃ x ∈ K 2, x ^ 2 = (2 : ℂ) := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, ζ ^ 2 = Complex.I := IsAlgClosed.exists_pow_nat_eq Complex.I (by norm_num)
  have h4 : ζ ^ 4 = -1 := by rw [show ζ ^ 4 = (ζ ^ 2) ^ 2 by ring, hζ, Complex.I_sq]
  have hmem : ζ ∈ K 2 := by
    refine IntermediateField.subset_adjoin ℚ _ ⟨3, ?_⟩
    rw [show ζ ^ (2 ^ 3) = (ζ ^ 4) ^ 2 by ring, h4]; norm_num
  refine ⟨ζ - ζ ^ 3, sub_mem hmem (pow_mem hmem 3), ?_⟩
  calc (ζ - ζ ^ 3) ^ 2 = ζ ^ 2 - 2 * ζ ^ 4 + ζ ^ 4 * ζ ^ 2 := by ring
    _ = 2 := by rw [h4, hζ]; ring

end OMA.Aux88242

theorem OMA.solution : type_of% @OMA.S_mo_88242.main :=
  ⟨OMA.Aux88242.odd_case, OMA.Aux88242.two_case⟩
