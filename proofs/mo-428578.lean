import OMAStatements.S_mo_428578
import Mathlib

namespace W245C

open OMA.S_mo_428578

lemma exists_pos_le {ι : Type} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ε, hε, h⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min ε (f a), lt_min hε (hf a (Finset.mem_insert_self _ _)), ?_⟩
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (h i hi)

def phi {m n : ℕ} (a : Fin m → Fin n → ℝ) (i : Fin m) (z : Fin n → ℤ) : ℝ :=
  ∑ j, a i j * (z j : ℝ)

def Phi {m n : ℕ} (a : Fin m → Fin n → ℝ) : (Fin n → ℤ) →+ ℝ where
  toFun z := ∑ i, phi a i z
  map_zero' := by simp [phi]
  map_add' x y := by
    simp only [phi, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

lemma phi_sub {m n : ℕ} (a : Fin m → Fin n → ℝ) (i : Fin m) (x y : Fin n → ℤ) :
    phi a i (x - y) = phi a i x - phi a i y := by
  simp only [phi, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

lemma phi_neg {m n : ℕ} (a : Fin m → Fin n → ℝ) (i : Fin m) (x : Fin n → ℤ) :
    phi a i (-x) = - phi a i x := by
  simp only [phi, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]

lemma mem_H {m n : ℕ} (a : Fin m → Fin n → ℝ) (z : Fin n → ℤ) :
    z ∈ H a ↔ ∀ i, 0 ≤ phi a i z := Iff.rfl

lemma phi_le_Phi {m n : ℕ} (a : Fin m → Fin n → ℝ) (z : Fin n → ℤ) (hz : z ∈ H a) (i : Fin m) :
    phi a i z ≤ Phi a z :=
  Finset.single_le_sum (f := fun i => phi a i z) (fun j _ => hz j) (Finset.mem_univ i)

def P {m n : ℕ} (a : Fin m → Fin n → ℝ) (F : Finset (Fin m)) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ y ∈ H a, y ≠ 0 → (∀ i ∈ F, phi a i y = 0) → ε ≤ Phi a y

noncomputable def epsF {m n : ℕ} (a : Fin m → Fin n → ℝ) (F : Finset (Fin m)) : ℝ := by
  classical
  exact if h : ∃ ε, P a F ε then Classical.choose h else 1

lemma epsF_pos {m n : ℕ} (a : Fin m → Fin n → ℝ) (F : Finset (Fin m)) : 0 < epsF a F := by
  classical
  unfold epsF
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact one_pos

lemma atom_bound {m n : ℕ} (a : Fin m → Fin n → ℝ)
    (hℓ : ∃ ℓ : Fin n → ℝ, ∀ z ∈ H a, z ≠ 0 → 0 < ∑ j, ℓ j * (z j : ℝ))
    (x : Fin n → ℤ) (hx : IsAtom a x) : epsF a (Finset.univ.filter (fun i => phi a i x = 0)) ≤ Phi a x := by
  classical
  obtain ⟨hxH, hx0, hxat⟩ := hx
  set F := Finset.univ.filter (fun i => phi a i x = 0) with hF
  have hex : ∃ ε, P a F ε := by
    by_contra hne
    have hpos : ∀ i ∈ Fᶜ, 0 < phi a i x := by
      intro i hi
      have : phi a i x ≠ 0 := by simpa [hF] using hi
      exact lt_of_le_of_ne (hxH i) (Ne.symm this)
    obtain ⟨ε, hε, hεle⟩ := exists_pos_le Fᶜ (fun i => phi a i x) hpos
    have : ¬ P a F ε := fun h => hne ⟨ε, h⟩
    unfold P at this
    push Not at this
    obtain ⟨y, hyH, hy0, hyF, hyε⟩ := this hε
    have hxy : x - y ∈ H a := by
      intro i
      show 0 ≤ phi a i (x - y)
      rw [phi_sub]
      by_cases hi : i ∈ F
      · rw [hyF i hi, (Finset.mem_filter.1 hi).2]; simp
      · have h1 := phi_le_Phi a y hyH i
        have h2 := hεle i (Finset.mem_compl.2 hi)
        linarith
    -- F is not everything
    have hFne : ∃ i, i ∉ F := by
      by_contra hall
      push Not at hall
      obtain ⟨ℓ, hℓ⟩ := hℓ
      have hnegH : -x ∈ H a := by
        intro i
        show 0 ≤ phi a i (-x)
        rw [phi_neg, (Finset.mem_filter.1 (hall i)).2]; simp
      have h1 := hℓ x hxH hx0
      have h2 := hℓ (-x) hnegH (neg_ne_zero.2 hx0)
      simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib] at h2
      linarith
    obtain ⟨i0, hi0⟩ := hFne
    have hxy0 : x - y ≠ 0 := by
      intro h
      have hxy' : x = y := sub_eq_zero.1 h
      have h1 := phi_le_Phi a y hyH i0
      have h2 := hεle i0 (Finset.mem_compl.2 hi0)
      rw [← hxy'] at h1
      linarith [show phi a i0 x ≤ Phi a y from hxy' ▸ h1]
    rcases hxat y hyH (x - y) hxy (by abel) with h | h
    · exact hy0 h
    · exact hxy0 h
  have hspec : P a F (epsF a F) := by
    unfold epsF
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  exact hspec.2 x hxH hx0 (fun i hi => (Finset.mem_filter.1 hi).2)

lemma len_le {α : Type} (l : List α) (f : α → ℝ) (c : ℝ) (h : ∀ x ∈ l, c ≤ f x) :
    (l.length : ℝ) * c ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_succ]
    have h1 := h x (List.mem_cons_self)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    linarith

end W245C

theorem OMA.solution : type_of% @OMA.S_mo_428578.main := by
  classical
  intro m n a _ hℓ hat
  refine ⟨hat, ?_⟩
  obtain ⟨c, hc, hcle⟩ := W245C.exists_pos_le (Finset.univ : Finset (Finset (Fin m)))
    (fun F => W245C.epsF a F) (fun F _ => W245C.epsF_pos a F)
  have hatom : ∀ x, OMA.S_mo_428578.IsAtom a x → c ≤ W245C.Phi a x := fun x hx =>
    le_trans (hcle _ (Finset.mem_univ _)) (W245C.atom_bound a hℓ x hx)
  intro z _
  refine ⟨Nat.ceil (W245C.Phi a z / c), ?_⟩
  intro l hl hsum
  have hmap : W245C.Phi a z = (l.map (W245C.Phi a)).sum := by
    rw [← hsum, map_list_sum]
  have hge : (l.length : ℝ) * c ≤ (l.map (W245C.Phi a)).sum := by
    exact W245C.len_le l _ c (fun x hx => hatom x (hl x hx))
  have : (l.length : ℝ) ≤ W245C.Phi a z / c := by
    rw [le_div_iff₀ hc]; linarith
  exact_mod_cast le_trans this (Nat.le_ceil _)
