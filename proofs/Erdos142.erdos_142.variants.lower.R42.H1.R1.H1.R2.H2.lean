import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R1_H1_R2

open OMA.R_Erdos142_erdos_142_variants_lower_R42
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R1_H1_R2.H2 := by
  classical
  intro k hk P hP
  let m := P.sup id
  let c := (k+1)*m+1
  let b := 2*c
  let f (x : ℕ) := b*x+c
  have hc : 0 < c := by dsimp [c]; omega
  have hb : 0 < b := by dsimp [b]; omega
  have hmc : m < c := by dsimp [c]; rw [Nat.add_mul]; simp
  have hp {x} (hx : x ∈ P) : x ≤ m := Finset.le_sup (f := id) hx
  have hf : Function.Injective f := by
    intro x y h
    exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel h)
  refine ⟨((b+c : ℕ) : ℝ), by positivity, ?_⟩
  intro S hS
  let T := P ∪ S.image f
  refine ⟨T, Finset.subset_union_left, ?_, ?_⟩
  · apply (apFree_iff (by omega)).2
    rintro ⟨a,d,hd,h⟩
    have mem (i : ℕ) (hi : i < k) := Finset.mem_union.mp (h i hi : a+i*d ∈ T)
    have large {x} (hx : x ∈ S.image f) : c ≤ x := by
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
      dsimp [f]; omega
    rcases mem 1 (by omega) with h1 | h1
    · have hsmall := hp h1
      simp at hsmall
      apply (apFree_iff (by omega)).1 hP
      refine ⟨a,d,hd,fun i hi => ?_⟩
      rcases mem i hi with hiP | hiS
      · exact hiP
      have hbig := large hiS
      have hprod := Nat.mul_le_mul (Nat.le_of_lt hi) (show d ≤ m by omega)
      dsimp [c] at hbig
      rw [Nat.add_mul] at hbig
      simp at hbig
      omega
    · obtain ⟨v,hv,ev⟩ := Finset.mem_image.mp h1
      simp [f] at ev
      have third : a+2*d ∈ S.image f := by
        rcases mem 2 (by omega) with p | p
        · have := hp p
          omega
        · exact p
      obtain ⟨w,hw,ew⟩ := Finset.mem_image.mp third
      change b*w+c = a+2*d at ew
      have hvw : v ≤ w := by
        by_contra! hn
        have := Nat.mul_lt_mul_of_pos_left hn hb
        omega
      let e := w-v
      have he : v+e=w := by dsimp [e]; omega
      rw [← he, Nat.mul_add] at ew
      have de : d=b*e := by omega
      have amod : a % b = c := by
        have eq : a+b*e=b*v+c := by omega
        have hh := congrArg (fun z => z % b) eq
        simpa [Nat.add_mod, Nat.mod_eq_of_lt (show c < b by dsimp [b]; omega)] using hh
      have ca : c ≤ a := amod ▸ Nat.mod_le a b
      have allImg (i : ℕ) (hi : i < k) : a+i*d ∈ S.image f := by
        rcases mem i hi with p | p
        · have := hp p
          omega
        · exact p
      obtain ⟨u,hu,eu⟩ := Finset.mem_image.mp (allImg 0 (by omega))
      simp at eu
      apply (apFree_iff (by omega)).1 hS
      have epos : 0 < e := by
        by_contra! hz
        have ez : e = 0 := by omega
        rw [ez, Nat.mul_zero] at de
        omega
      refine ⟨u,e,epos,fun i hi => ?_⟩
      obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp (allImg i hi)
      have eq : x=u+i*e := hf (by rw [ex, ← eu,de]; dsimp [f]; ring)
      exact eq ▸ hx
  · calc
      _ ≤ ∑ x ∈ S, ((b+c : ℕ) : ℝ) * ((f x : ℕ) : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro x hx
        by_cases hz : x=0
        · subst x; simp; positivity
        have hxpos : (0:ℝ) < x := by exact_mod_cast Nat.pos_of_ne_zero hz
        have hfx : (0:ℝ) < f x := by exact_mod_cast (show 0 < b*x+c by omega)
        rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hxpos hfx]
        have hz' := Nat.mul_le_mul_left c (show 1 ≤ x by omega)
        dsimp [f]
        exact_mod_cast (show 1*(b*x+c) ≤ (b+c)*x by rw [Nat.add_mul]; omega)
      _ = ((b+c : ℕ) : ℝ) * ∑ x ∈ S.image f, (x : ℝ)⁻¹ := by
        rw [Finset.mul_sum, Finset.sum_image (fun _ _ _ _ h => hf h)]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (by intros; positivity)
