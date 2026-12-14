import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R2_H2_R1
import Mathlib.Order.WellFoundedSet

/-! In the balance equation the final one is added to the whole product.
After division, the ratio is the product of the base terms plus the product of the extra terms.
For fixed arity this expression is monotone in the pairs (base, base + extra). -/

open Finset

private def atom (u l : ℕ) : ℚ :=
  ((2:ℚ)^l * (u-1 : ℕ) + 1) / (((u:ℚ)+1) * 2^l)

private def atoms : Set ℚ := {z | ∃ u l : ℕ, 3 ≤ u ∧ l < u-1 ∧ z = atom u l}

private theorem atom_bounds (u l : ℕ) (hu : 3 ≤ u) :
    ((u:ℚ)-1)/(u+1) ≤ atom u l ∧ atom u l ≤ (u:ℚ)/(u+1) := by
  have he : (1:ℚ) ≤ 2^l := one_le_pow₀ (by norm_num)
  have hp : 0 < (2:ℚ)^l := by positivity
  have hpos : 0 < (u:ℚ)+1 := by positivity
  unfold atom
  rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
  constructor
  · rw [le_div_iff₀ (mul_pos hpos hp), ← mul_assoc, div_mul_cancel₀ _ hpos.ne']
    linarith
  · rw [div_le_iff₀ (mul_pos hpos hp), ← mul_assoc, div_mul_cancel₀ _ hpos.ne']
    linarith

private theorem atoms_pwo : atoms.IsPWO := by
  apply Set.IsWF.isPWO
  rw [Set.isWF_iff_no_descending_seq]
  intro f hf hmem
  choose u l hu hl he using hmem
  let b := 2 * u 0 + 1
  have hb (n : ℕ) : u n ≤ b := by
    have h := hf.antitone (Nat.zero_le n)
    rw [he n, he 0] at h
    have hh := ((atom_bounds _ _ (hu n)).1.trans h).trans (atom_bounds _ _ (hu 0)).2
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hh
    dsimp [b]
    exact_mod_cast (show (u n : ℚ) ≤ 2 * u 0 + 1 by linarith)
  apply Set.infinite_range_of_injective hf.injective
  apply ((((Set.finite_le_nat b).prod (Set.finite_le_nat b)).image
    (fun p : ℕ × ℕ ↦ atom p.1 p.2))).subset
  apply Set.range_subset_iff.mpr
  intro n
  exact ⟨(u n, l n), ⟨hb n, (by have := hl n; have := hb n; omega : l n ≤ b)⟩, (he n).symm⟩

private def base (u : ℕ) : ℚ := ((u:ℚ)-1)/(u+1)

private def extra (u l : ℕ) : ℚ := 1 / (((u:ℚ)+1)*2^l)

private theorem base_extra (u l : ℕ) (hu : 3 ≤ u) :
    base u + extra u l = atom u l ∧ 0 ≤ extra u l ∧ extra u l ≤ base u := by
  unfold base extra atom
  rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
  have hp : (1:ℚ) ≤ 2^l := one_le_pow₀ (by norm_num)
  have hu' : (3:ℚ) ≤ u := by exact_mod_cast hu
  constructor
  · field_simp
  constructor
  · positivity
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_right hp
      (mul_nonneg (show 0 ≤ (u:ℚ)-1 by linarith) (by positivity : 0 ≤ (u:ℚ)+1))
    nlinarith

private def pairs : Set (ℚ × ℚ) :=
  {p | ∃ u l : ℕ, 3 ≤ u ∧ l < u-1 ∧ p = (base u, atom u l)}

private theorem pairs_pwo : pairs.IsPWO := by
  have hb : Monotone base := by
    intro i j hij
    unfold base
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (i:ℚ) ≤ j := by exact_mod_cast hij
    linarith
  apply (((Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set ℕ)).image_of_monotone hb).prod
    atoms_pwo).mono
  rintro _ ⟨u, l, hu, hl, rfl⟩
  exact ⟨⟨u, Set.mem_univ _, rfl⟩, u, l, hu, hl, rfl⟩

private theorem pair_valid {p : ℚ × ℚ} (h : p ∈ pairs) :
    0 ≤ p.2-p.1 ∧ p.2-p.1 ≤ p.1 := by
  obtain ⟨u,l,hu,_,rfl⟩ := h
  obtain ⟨he,h0,hb⟩ := base_extra u l hu
  change 0 ≤ atom u l - base u ∧ atom u l - base u ≤ base u
  rw [← he]
  constructor <;> linarith

private theorem step_mono {b e c t v w : ℚ}
    (hb : b ≤ c) (hs : b+e ≤ c+t) (hw : 0 ≤ w) (hv : w ≤ v) :
    b*v + e*w ≤ c*v + t*w := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hv),
    mul_le_mul_of_nonneg_right hs hw]

private def ratio {m : ℕ} (f : Fin m → ℚ × ℚ) (s : Finset (Fin m)) : ℚ :=
  (∏ i ∈ s, (f i).1) + ∏ i ∈ s, ((f i).2-(f i).1)

private theorem ratio_mono {m : ℕ} (s : Finset (Fin m)) :
    MonotoneOn (fun f ↦ ratio f s) (Set.univ.pi (fun _ ↦ pairs)) := by
  intro f hf g hg hfg
  have hF i := pair_valid (hf i (Set.mem_univ i))
  have hG i := pair_valid (hg i (Set.mem_univ i))
  induction s using Finset.induction_on with
  | empty => simp [ratio]
  | @insert i s hi ih =>
    let F := ∏ j ∈ s, (f j).1
    let E := ∏ j ∈ s, ((f j).2-(f j).1)
    let G := ∏ j ∈ s, (g j).1
    let D := ∏ j ∈ s, ((g j).2-(g j).1)
    have hEF : E ≤ F := prod_le_prod (fun j _ ↦ (hF j).1) (fun j _ ↦ (hF j).2)
    have hE : 0 ≤ E := prod_nonneg (fun j _ ↦ (hF j).1)
    have hFG : F ≤ G := prod_le_prod (fun j _ ↦ (hF j).1.trans (hF j).2)
      (fun j _ ↦ (hfg j).1)
    change F + E ≤ G + D at ih
    simp only [ratio, prod_insert hi]
    change (f i).1*F + ((f i).2-(f i).1)*E ≤ (g i).1*G + ((g i).2-(g i).1)*D
    calc
      _ ≤ (g i).1*F + ((g i).2-(g i).1)*E :=
        step_mono (hfg i).1 (by simpa using (hfg i).2) hE hEF
      _ ≤ _ := by
        simpa only [mul_comm] using step_mono hFG ih (hG i).1 (hG i).2

private def products (m : ℕ) : Set ℚ :=
  (fun f : Fin m → ℚ × ℚ ↦ ratio f univ) '' (Set.univ.pi (fun _ ↦ pairs))

private theorem products_pwo (m : ℕ) : (products m).IsPWO :=
  (Set.IsPWO.pi (fun _ : Fin m ↦ pairs_pwo)).image_of_monotoneOn (ratio_mono univ)

private def target (d k a : ℕ) : ℚ :=
  ((2:ℚ)^k / (2*d)) * (1 + 1/2^a)

private theorem target_anti (d k : ℕ) (hd : 1 < d) : StrictAnti (target d k) := by
  intro a b hab
  unfold target
  apply mul_lt_mul_of_pos_left _ (by positivity)
  exact add_lt_add_right (one_div_lt_one_div_of_lt (by positivity)
    (pow_lt_pow_right₀ (by norm_num : 1 < (2:ℚ)) hab)) _

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R2_H2_R1.H2 := by
  classical
  intro d k M hd _ _
  have bounds (m : ℕ) : BddAbove ((target d k) ⁻¹' products m) :=
    Set.PartiallyWellOrderedOn.bddAbove_preimage (products_pwo m)
      (fun i j hij ↦ ((target_anti d k hd) hij).not_ge)
  choose bound hbound using bounds
  refine ⟨(range (M+1)).sup bound, ?_⟩
  intro a m u l hka hm hul eqn
  apply le_trans _ (Finset.le_sup (f := bound) (mem_range.mpr (by omega : m < M+1)))
  apply hbound m
  refine ⟨fun i ↦ (base (u i), atom (u i) (l i)), ?_, ?_⟩
  · intro i _
    exact ⟨u i, l i, (hul i).1, (hul i).2, rfl⟩
  · let num (i : Fin m) : ℚ := 2^(l i)*((u i-1:ℕ):ℚ)
    let den (i : Fin m) : ℚ := ((u i:ℚ)+1)*2^(l i)
    have hb i : base (u i) = num i / den i := by
      dsimp [base, num, den]
      rw [Nat.cast_sub (by have := (hul i).1; omega : 1 ≤ u i), Nat.cast_one]
      field_simp
    have ht i : atom (u i) (l i) - base (u i) = 1 / den i := by
      rw [← (base_extra _ _ (hul i).1).1]
      simp [extra, den]
    change (∏ i, base (u i)) + (∏ i, (atom (u i) (l i) - base (u i))) = target d k a
    simp_rw [ht, hb]
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const_one, ← add_div]
    unfold target
    have he : ((2:ℚ)^a+1) * (∏ i, ((u i:ℚ)+1)*2^(l i)) =
        2^(a+1-k)*d * ((∏ i, (2:ℚ)^(l i)*((u i-1:ℕ):ℚ)) + 1) := by
      exact_mod_cast eqn
    have hp : (2:ℚ)^(a+1-k) * 2^k = 2^a * 2 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega), pow_succ]
    change (2^a+1) * (∏ i, den i) = (2:ℚ)^(a+1-k)*d*((∏ i, num i)+1) at he
    have hn : (∏ i, den i) ≠ 0 := by dsimp [den]; positivity
    have hdz : (d:ℚ) ≠ 0 := by positivity
    field_simp
    linear_combination - (2:ℚ)^k * he - (d * ((∏ i, num i)+1)) * hp
