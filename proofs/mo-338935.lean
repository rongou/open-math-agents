import OMAStatements.S_mo_338935
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_338935.main := by
  intro p _ f
  classical
  have hp2 := (Fact.out : p.Prime).two_le
  set d := Nat.sqrt (2 * p - 1) with hd
  have hd1 : d * d ≤ 2 * p - 1 := Nat.sqrt_le _
  have hd2 : 2 * p - 1 < (d + 1) * (d + 1) := Nat.lt_succ_sqrt _
  have hd3 : 2 * p < (d + 1) * (d + 2) := by
    have : 2 * p ≤ (d + 1) * (d + 1) := by omega
    nlinarith
  refine ⟨d, ?_, ?_⟩
  · rw [Real.lt_sqrt (by positivity)]
    have : d ^ 2 < 2 * p := by rw [sq]; omega
    exact_mod_cast this
  let S : Finset (Σ _ : ℕ, ℕ × ℕ) := (Finset.range (d + 1)).sigma (fun k => Finset.HasAntidiagonal.antidiagonal k)
  let e : (Σ _ : ℕ, ℕ × ℕ) → (Fin 2 →₀ ℕ) :=
    fun s => Finsupp.single 0 s.2.1 + Finsupp.single 1 s.2.2
  have he : Set.InjOn e S := by
    rintro ⟨a, i, j⟩ ha ⟨b, i', j'⟩ hb hab
    have h0 := congrArg (fun m : Fin 2 →₀ ℕ => m 0) hab
    have h1 := congrArg (fun m : Fin 2 →₀ ℕ => m 1) hab
    simp [e] at h0 h1
    simp [S] at ha hb
    subst h0 h1
    have : a = b := by omega
    subst this
    rfl
  let M := S.image e
  have hsum : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), (k + 1)) * 2 = (n + 1) * (n + 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  have hcard : M.card * 2 = (d + 1) * (d + 2) := by
    rw [Finset.card_image_of_injOn he, Finset.card_sigma]
    simp only [Finset.Nat.card_antidiagonal]
    exact hsum d
  let g : M → (ZMod p → ZMod p) :=
    fun m x => MvPolynomial.eval ![x, f x] (MvPolynomial.monomial m.1 (1 : ZMod p))
  let L : (M → ZMod p) →ₗ[ZMod p] (ZMod p → ZMod p) :=
    ∑ m : M, (LinearMap.proj m).smulRight (g m)
  have hL : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      ZMod.card, Fintype.card_coe]
    omega
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hL
  obtain ⟨m0, hm0⟩ := Function.ne_iff.1 hc0
  refine ⟨∑ m : M, MvPolynomial.monomial m.1 (c m), ?_, ?_, ?_⟩
  · intro hP
    have := congrArg (MvPolynomial.coeff m0.1) hP
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero,
      Finset.sum_eq_single m0] at this
    · simp at this
      exact hm0 this
    · intro b _ hb
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro h
      exact hb (Subtype.ext h)
    · simp
  · apply (MvPolynomial.totalDegree_finsetSum _ _).trans
    apply Finset.sup_le
    intro m _
    apply (MvPolynomial.totalDegree_monomial_le _ _).trans
    obtain ⟨s, hs, hsm⟩ := Finset.mem_image.1 m.2
    rw [← hsm]
    rcases s with ⟨k, i, j⟩
    simp [S] at hs
    simp only [e]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    simp only [id]
    omega
  · intro x
    have hx := congrFun (LinearMap.mem_ker.1 hc) x
    simp only [L, Finset.sum_apply, LinearMap.smulRight_apply, LinearMap.sum_apply,
      LinearMap.proj_apply, g, Pi.zero_apply] at hx
    rw [map_sum]
    rw [← hx]
    apply Finset.sum_congr rfl
    intro m _
    simp [MvPolynomial.eval_monomial]

