import OMAStatements.S_mo_181472
import Mathlib

open OMA.S_mo_181472

namespace OMA.P_mo_181472

lemma roots {K : Type} [Field K] (lam : Vec5 K) :
    HasFiveDistinctDiscRoots lam ↔ PairwiseDistinct lam := by
  classical
  constructor
  · rintro ⟨r, hr, hz, hn⟩
    have hex (k : Fin 5) : ∃ j : Fin 5, (r k).1 + (r k).2 * lam j = 0 := by
      have h := hz k
      simp only [pencilDiscriminant, mul_eq_zero] at h
      rcases h with ((((h|h)|h)|h)|h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨4, h⟩
    choose f hf using hex
    have sep (i j : Fin 5) (h : lam (f i) = lam (f j)) : i = j := by
      by_contra hij
      apply hn i j hij
      have h' := hf j
      rw [← h] at h'
      calc
        (r i).1 * (r j).2 - (r i).2 * (r j).1 =
            ((r i).1 + (r i).2 * lam (f i)) * (r j).2 -
              (r i).2 * ((r j).1 + (r j).2 * lam (f i)) := by ring
        _ = 0 := by rw [hf i, h']; ring
    have inj : Function.Injective f := fun i j h => sep i j (congrArg lam h)
    have surj := Finite.surjective_of_injective inj
    intro i j hij heq
    obtain ⟨a, ha⟩ := surj i
    obtain ⟨b, hb⟩ := surj j
    have hab : a = b := sep a b (by rw [ha, hb, heq])
    exact hij (ha.symm.trans (hab ▸ hb))
  · intro h
    refine ⟨fun k => (-lam k, 1), ?_, ?_, ?_⟩
    · intro k
      exact Or.inr one_ne_zero
    · intro k
      fin_cases k <;> simp [pencilDiscriminant]
    · intro i j hij
      intro he
      apply h i j hij
      change (-lam i) * 1 - 1 * (-lam j) = 0 at he
      linear_combination -he

lemma smooth {K : Type} [Field K] (lam : Vec5 K) (ht : (2 : K) ≠ 0)
    (hd : PairwiseDistinct lam) : IsSmoothBaseLocus lam := by
  intro x hx
  obtain ⟨⟨i, hi⟩, hq, _⟩ := hx
  by_contra hh
  have hz (j : Fin 5) (hij : i ≠ j) : x j = 0 := by
    by_contra hj
    apply hh
    refine ⟨i, j, ?_⟩
    have he : jacobianMinor lam x i j =
        (2 * 2) * x i * x j * (lam j - lam i) := by
      unfold jacobianMinor
      ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ht ht) hi) hj)
      (sub_ne_zero.mpr (hd j i hij.symm))
  have hs : (∑ j : Fin 5, x j * x j) = 0 := by
    simpa [Fin.sum_univ_succ, quadric0, add_assoc] using hq
  rw [Finset.sum_eq_single i] at hs
  · exact (mul_ne_zero hi hi) hs
  · intro j _ hji
    simp [hz j hji.symm]
  · simp

lemma nonsmooth {K : Type} [Field K] (lam : Vec5 K) (u : K)
    (hu : u * u = -1) {i j : Fin 5} (hij : i ≠ j) (hl : lam i = lam j) :
    ¬ IsSmoothBaseLocus lam := by
  classical
  let x : Vec5 K := fun k => if k = i then 1 else if k = j then u else 0
  have hxi : x i = 1 := by simp [x]
  have hxj : x j = u := by simp [x, hij.symm]
  have hx : OnBaseLocus lam x := by
    refine ⟨⟨i, by rw [hxi]; exact one_ne_zero⟩, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;>
        simp_all [x, quadric0]
    · fin_cases i <;> fin_cases j <;>
        simp_all [x, quadric1] <;> ring
  intro hs
  obtain ⟨a, b, hab⟩ := hs x hx
  apply hab
  by_cases hai : a = i
  · subst a
    by_cases hbi : b = i
    · subst b
      simp [jacobianMinor]
    · by_cases hbj : b = j
      · subst b
        rw [jacobianMinor, hl]
        ring
      · simp [jacobianMinor, x, hbi, hbj]
  · by_cases haj : a = j
    · subst a
      by_cases hbi : b = i
      · subst b
        rw [jacobianMinor, hl]
        ring
      · by_cases hbj : b = j
        · subst b
          simp [jacobianMinor]
        · simp [jacobianMinor, x, hbi, hbj]
    · simp [jacobianMinor, x, hai, haj]

lemma pd_of_smooth {K : Type} [Field K] (lam : Vec5 K) (u : K)
    (hu : u * u = -1) (h : IsSmoothBaseLocus lam) : PairwiseDistinct lam := by
  intro i j hij he
  exact nonsmooth lam u hu hij he h

end OMA.P_mo_181472

open OMA.P_mo_181472

theorem OMA.solution : type_of% @OMA.S_mo_181472.main := by
  refine ⟨fun K _ lam => roots lam, ?_, ?_, ?_⟩
  · intro K _ lam ht hd
    exact smooth lam ht ((roots lam).mp hd)
  · intro K _ lam u ht hu
    have h : IsSmoothBaseLocus lam ↔ PairwiseDistinct lam :=
      ⟨pd_of_smooth lam u hu, smooth lam ht⟩
    exact ⟨h.trans (roots lam).symm, h⟩
  · have h : PairwiseDistinct smoothLamQ := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> norm_num [smoothLamQ] at *
    refine ⟨⟨(roots _).mpr h, smooth _ (by norm_num) h⟩, ?_⟩
    intro K _ u ht hu
    exact nonsmooth (singularLam K) u hu (i := 0) (j := 1) (by decide) rfl
