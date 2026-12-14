import OMAStatements.S_arxiv_2109_04938
import Mathlib

open OMA.S_arxiv_2109_04938

private lemma neg_action (n : ℕ) (K : Type*) [Field K] [Algebra ℚ K] [IsCyclotomicExtension {n.succ} ℚ K] (e : K →ₐ[ℚ] ℂ) (x : K) : e (residueAut n K (-1) x) = star (e x) := by
  let ζ := IsCyclotomicExtension.zeta n.succ ℚ K
  have hz := IsCyclotomicExtension.zeta_spec n.succ ℚ K
  let p := hz.powerBasis ℚ
  let f := e.comp (residueAut n K (-1)).toAlgHom
  let g := (Complex.conjAe.restrictScalars ℚ).toAlgHom.comp e
  have he : f = g := by
    apply p.algHom_ext
    change e (residueAut n K (-1) ζ) = star (e ζ)
    unfold residueAut
    rw [IsCyclotomicExtension.autEquivPow_symm_apply]
    change e ((p.equivOfMinpoly _ _) p.gen) = _
    rw [PowerBasis.equivOfMinpoly_gen]
    simp [IsPrimitiveRoot.powerBasis_gen]
    let z := e ζ
    change z ^ n = (starRingEnd ℂ) z
    have hp : z ^ n.succ = 1 := by
      change e ζ ^ n.succ = 1
      rw [← map_pow, hz.pow_eq_one, map_one]
    have hn : Complex.normSq z ^ n.succ = 1 := by rw [← map_pow, hp, map_one]
    have hs : Complex.normSq z = 1 := by
      apply le_antisymm
      · by_contra! hh
        exact (ne_of_gt (one_lt_pow₀ hh (Nat.succ_ne_zero n))) hn
      · by_contra! hh
        exact (ne_of_lt (pow_lt_one₀ (Complex.normSq_nonneg z) hh (Nat.succ_ne_zero n))) hn
    have hz0 : z ≠ 0 := by intro hh; simp [hh] at hp
    apply mul_left_cancel₀ hz0
    rw [← pow_succ', hp, Complex.mul_conj, hs]
    norm_num 
  exact DFunLike.congr_fun he x

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_04938.main := by
  intro n K G V hK hQ hCycl hGroup hFinite hAdd hMod hFD ρ e χ h
  simp only [definingResidues, Set.mem_setOf_eq]
  constructor
  · apply forall_congr'
    intro g
    rw [← e.injective.eq_iff]
    change _ ↔ e (residueAut n K (-1) (χ g)) = e (χ g)
    rw [neg_action, h, Complex.ext_iff]
    simp [Complex.star_def]
    constructor <;> intro ha <;> linarith
  · constructor
    · intro hm u hu g
      rw [← neg_one_mul u, map_mul, AlgEquiv.mul_apply, hu, hm]
    · intro hc
      simpa using hc 1 (by intro g; simp)
