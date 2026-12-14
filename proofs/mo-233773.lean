import OMAStatements.S_mo_233773

open OMA.S_mo_233773
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_233773.main := by
  classical
  intro S A _ _ γ r P π v hg hlt hp hs hπ hv hopt
  have hex : ∀ s, ∃ a, 0 < π s a := by
    intro s
    have hpos : 0 < ∑ a, π s a := by rw [hπ.2 s]; norm_num
    obtain ⟨a, _, ha⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun a _ => hπ.1 s a)).mp hpos
    exact ⟨a, ha⟩
  refine ⟨⟨fun s => Classical.choose (hex s), fun s => Classical.choose_spec (hex s)⟩, ?_, ?_⟩
  · intro d hd s
    have hz : ∑ a, π s a * (v s - actionValue γ r P v s a) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ.2 s, one_mul, ← hv s, sub_self]
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => mul_nonneg (hπ.1 s a) (sub_nonneg.mpr (hopt s a)))).mp hz (d s) (mem_univ _)
    rcases mul_eq_zero.mp he with he | he
    · exact False.elim ((ne_of_gt (hd s)) he)
    · linarith
  · intro η w hη hw s
    by_contra! hbad
    obtain ⟨t, _, ht⟩ := Finset.exists_max_image (univ : Finset S)
      (fun i => w i - v i) ⟨s, mem_univ s⟩
    let M := w t - v t
    have hM : 0 < M := by
      have hh := ht s (mem_univ s)
      dsimp [M]
      linarith
    have hb : ∀ i, w i ≤ v i + M := by
      intro i
      have hh := ht i (mem_univ i)
      dsimp [M]
      linarith
    have ha : ∀ a, actionValue γ r P w t a ≤ v t + γ * M := by
      intro a
      have hsum : (∑ i, P t a i * w i) ≤ ∑ i, P t a i * (v i + M) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hb i) (hp t a i))
      have hsplit : (∑ i, P t a i * (v i + M)) =
          (∑ i, P t a i * v i) + M := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs t a, one_mul]
      rw [hsplit] at hsum
      have hh := mul_le_mul_of_nonneg_left hsum hg
      have ho := hopt t a
      unfold actionValue at ho ⊢
      linarith
    have hfinal : w t ≤ v t + γ * M := calc
      w t = ∑ a, η t a * actionValue γ r P w t a := hw t
      _ ≤ ∑ a, η t a * (v t + γ * M) :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (ha a) (hη.1 t a))
      _ = v t + γ * M := by rw [← Finset.sum_mul, hη.2 t, one_mul]
    have hc := mul_lt_mul_of_pos_right hlt hM
    rw [one_mul] at hc
    dsimp [M] at hc hfinal
    linarith
