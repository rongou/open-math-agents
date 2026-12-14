import OMAStatements.S_mo_79728
import Mathlib
-- Credit: @pankajarm

namespace OMA.X177W3A

open OMA.S_mo_79728

theorem ep_prod {R : Type} [CommRing R] : ∀ (n : ℕ) (x : Fin n → R),
    eulerPoly n x = ∏ i, x i
  | 0, x => by simp [eulerPoly]
  | n + 1, x => by
    rw [Fin.prod_univ_succ, eulerPoly, ep_prod n]

theorem swap_eq {R : Type} {n : ℕ} (a b : Fin n) (x : Fin n → R) :
    swapFin a b x = x ∘ Equiv.swap a b := by
  funext i
  simp only [swapFin, Function.comp, Equiv.swap_apply_def]
  split_ifs <;> rfl

theorem part7 {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    ∃ x y : Fin n → F, topPontryagin n x = topPontryagin n y ∧
      eulerPoly n y = -eulerPoly n x ∧ eulerPoly n x ≠ eulerPoly n y := by
  have hne : (-1 : F) ≠ 1 := by
    intro h
    apply h2
    have : (2 : F) = 1 - (-1) := by ring
    rw [this, h]; ring
  let i0 : Fin n := ⟨0, hn⟩
  let y : Fin n → F := Function.update 1 i0 (-1)
  have hy : ∏ i, y i = -1 := by
    rw [Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp
  have hy2 : ∀ i, y i ^ 2 = 1 := by
    intro i
    by_cases h : i = i0
    · subst h; simp [y]
    · simp [y, Function.update_of_ne h]
  refine ⟨1, y, ?_, ?_, ?_⟩
  · unfold topPontryagin
    rw [ep_prod, ep_prod]
    simp [hy2]
  · rw [ep_prod, ep_prod, hy]; simp
  · rw [ep_prod, ep_prod, hy]; simpa using hne.symm

theorem all : type_of% @OMA.S_mo_79728.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _
    refine ⟨?_, ?_⟩
    · intro h2 e he
      have : (2 : F) * e = 0 := by
        have : (2 : F) * e = e - (-e) := by ring
        rw [this, he, sub_self]
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h2
      · exact h
    · intro h2
      refine ⟨1, one_ne_zero, ?_⟩
      have : (2 : F) = 1 + 1 := by norm_num
      rw [this] at h2
      exact neg_eq_of_add_eq_zero_left h2
  · intro R _ n ε x
    rw [ep_prod, ep_prod, ep_prod, Finset.prod_mul_distrib]
  · intro R _ n ε x
    have hm : eulerPoly n (fun i => ε i * x i) = eulerPoly n ε * eulerPoly n x := by
      rw [ep_prod, ep_prod, ep_prod, Finset.prod_mul_distrib]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hm, h, one_mul]
    · rw [hm, h, neg_one_mul]
  · intro R _ n a b x
    rw [swap_eq, ep_prod, ep_prod]
    exact Equiv.prod_comp (Equiv.swap a b) x
  · intro R _ n x
    unfold topPontryagin
    rw [ep_prod, ep_prod, Finset.prod_pow]
  · intro R _ n ε x hε
    unfold topPontryagin
    rw [ep_prod, ep_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    show (ε i * x i) ^ 2 = x i ^ 2
    rcases hε i with h | h <;> rw [h] <;> ring
  · intro F _ h2 n hn
    exact part7 h2 n hn
  · intro H_M H_N gStar target e₁ e₂ hinj h1 h2
    exact hinj (h1.trans h2.symm)
  · intro H_M H_N _ _ gStar hadd ⟨k, hk, hk0⟩ e
    refine ⟨e + k, ?_, ?_⟩
    · intro h; apply hk
      simpa using h
    · rw [hadd, hk0, add_zero]

end OMA.X177W3A

theorem OMA.solution : type_of% @OMA.S_mo_79728.main := OMA.X177W3A.all
