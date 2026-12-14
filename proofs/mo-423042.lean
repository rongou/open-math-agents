import OMAStatements.S_mo_423042
import Mathlib

-- Problem: mo-423042
-- Upstream: https://mathoverflow.net/questions/423042
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_423042 Equiv MonoidAlgebra

namespace OMA.Aux_mo_423042

lemma commuteSum (R : Type) [CommRing R] {n N : ℕ}
    (f : Fin n → Fin N) (hf : ∀ i, (f i).val = i.val)
    (a : Fin N) (σ : Perm (Fin N)) (ha : σ a = a)
    (h : ∀ i, (σ (f i)).val < n) :
    single σ (1 : R) * (∑ i, single (swap (f i) a) (1 : R)) =
      (∑ i, single (swap (f i) a) (1 : R)) * single σ (1 : R) := by
  let g : Fin n → Fin n := fun i => ⟨_, h i⟩
  have hg (i) : f (g i) = σ (f i) := Fin.ext (hf (g i))
  have hi : Function.Injective g := by
    intro i j e
    have eq := σ.injective ((hg i).symm.trans ((congrArg f e).trans (hg j)))
    exact Fin.ext ((hf i).symm.trans ((congrArg Fin.val eq).trans (hf j)))
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Fintype.sum_equiv (Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hi, rfl⟩))
  intro i
  simp only [Equiv.ofBijective_apply, hg, single_mul_single, mul_swap_eq_swap_mul, ha]

lemma second (R : Type) [CommRing R] {m : ℕ} (σ : Perm (Fin (m + 2)))
    (hb : σ (Fin.last (m+1)) = Fin.last (m+1)) :
    single σ (1 : R) * jmX2 R m = jmX2 R m * single σ (1 : R) := by
  apply commuteSum R (fun i : Fin (m+1) => i.castSucc) (fun _ => rfl) _ σ hb
  intro i
  have ne : σ i.castSucc ≠ Fin.last (m+1) := by
    rw [← hb]
    exact σ.injective.ne (Fin.castSucc_ne_last i)
  have hn : (σ i.castSucc).val ≠ m+1 := fun e => ne (Fin.ext e)
  omega

end OMA.Aux_mo_423042

open OMA.Aux_mo_423042

theorem OMA.solution : type_of% @OMA.S_mo_423042.main := by
  intro R _ m a b X1 X2 s
  have ss : s * s = 1 := by
    simp only [s, jmS, single_mul_single, swap_mul_self, mul_one, MonoidAlgebra.one_def]
  refine ⟨?_, ss, ?_, ?_⟩
  · intro σ ha hb e
    refine ⟨?_, second R σ hb, ?_⟩
    · apply commuteSum R (fun i : Fin m => i.castSucc.castSucc) (fun _ => rfl) a σ ha
      intro i
      have na : σ i.castSucc.castSucc ≠ a := by
        rw [← ha]
        exact σ.injective.ne (by simp [a])
      have nb : σ i.castSucc.castSucc ≠ b := by
        rw [← hb]
        exact σ.injective.ne (Fin.castSucc_ne_last _)
      have hn : (σ i.castSucc.castSucc).val ≠ m := fun e => na (Fin.ext e)
      have hn2 : (σ i.castSucc.castSucc).val ≠ m+1 := fun e => nb (Fin.ext e)
      omega
    · change single σ (1 : R) * single (swap a b) 1 = single (swap a b) 1 * single σ 1
      rw [single_mul_single, single_mul_single, mul_swap_eq_swap_mul, ha, hb]
  · unfold X2 jmX2
    rw [Fin.sum_univ_castSucc, mul_add]
    change _ + s * s - _ = _
    rw [ss, add_comm _ (1 : MonoidAlgebra R (Perm (Fin (m+2)))), add_sub_assoc, add_eq_left]
    unfold X1 jmX1
    rw [Finset.mul_sum, Finset.sum_mul]
    apply sub_eq_zero.mpr
    apply Finset.sum_congr rfl
    intro i _
    have fix : swap a b i.castSucc.castSucc = i.castSucc.castSucc :=
      swap_apply_of_ne_of_ne (by simp [a]) (Fin.castSucc_ne_last _)
    change single (swap a b) (1 : R) * single (swap i.castSucc.castSucc b) 1 =
      single (swap i.castSucc.castSucc a) 1 * single (swap a b) 1
    rw [single_mul_single, single_mul_single, mul_swap_eq_swap_mul, fix, swap_apply_right]
  · unfold X1 jmX1
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply second
    exact swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm (Fin.castSucc_ne_last _).symm
