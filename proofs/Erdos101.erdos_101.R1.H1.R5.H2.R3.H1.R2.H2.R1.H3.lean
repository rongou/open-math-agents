import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R2_H2_R1

-- Step Erdos101.erdos_101.R1.H1.R5.H2.R3.H1.R2.H2.R1.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H1.R5.H2.R3.H1.R2.H2.R1
-- Credit: @MatEE404
-- H3 := a linear family of 4-sets, each meeting every block at most once and meeting T, has a
-- choice of four distinct blocks (first one cut down to T) carrying at least a 1/k^4 fraction
-- of the family as pairs (a,b) extended inside the family.
-- Proof: for every set fix a point t in T, list its other three points and record the blocks of
-- the four points; these blocks are pairwise distinct as a set meets a block at most once.
-- By pigeonhole one block pattern holds for at least |F|/k^4 sets. Take A = T in the first block
-- and B, C, D the other three blocks. Sending a set to its pair (t, b) is injective because two
-- distinct sets share at most one point, and blocks with different indices are separated in x.

open EuclideanGeometry

namespace OMA.E101E0G

def Good (k : ℕ) (P : Fin k → Finset ℝ²) (T e : Finset ℝ²)
    (x : (ℝ² × ℝ² × ℝ² × ℝ²) × (Fin k × Fin k × Fin k × Fin k)) : Prop :=
  e = {x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2} ∧ x.1.1 ∈ T ∧
    x.1.1 ∈ P x.2.1 ∧ x.1.2.1 ∈ P x.2.2.1 ∧ x.1.2.2.1 ∈ P x.2.2.2.1 ∧
    x.1.2.2.2 ∈ P x.2.2.2.2 ∧ x.1.1 ≠ x.1.2.1 ∧
    x.2.1 ≠ x.2.2.1 ∧ x.2.1 ≠ x.2.2.2.1 ∧ x.2.1 ≠ x.2.2.2.2 ∧
    x.2.2.1 ≠ x.2.2.2.1 ∧ x.2.2.1 ≠ x.2.2.2.2 ∧ x.2.2.2.1 ≠ x.2.2.2.2

lemma mem4 {s : Finset ℝ²} {a b c d : ℝ²} (h : s = {a, b, c, d}) : a ∈ s ∧ b ∈ s := by
  subst h
  simp

end OMA.E101E0G

open OMA.E101E0G

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R2_H2_R1.H3 := by
  classical
  intro k P S T F hFne hPS hcov hord hF hpart hinter
  have key : ∀ i j : Fin k, i ≠ j → ∀ U V : Finset ℝ², U ⊆ P i → V ⊆ P j →
      (∀ u ∈ U, ∀ v ∈ V, u 0 < v 0) ∨ (∀ u ∈ U, ∀ v ∈ V, v 0 < u 0) := by
    intro i j hij U V hU hV
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl (fun u hu v hv => hord i j h u (hU hu) v (hV hv))
    · exact Or.inr (fun u hu v hv => hord j i h v (hV hv) u (hU hu))
  have hne : ∀ i j : Fin k, i ≠ j → ∀ U V : Finset ℝ², U ⊆ P i → V ⊆ P j →
      U.Nonempty → U ≠ V := by
    intro i j hij U V hU hV hUn hUV
    obtain ⟨u, hu⟩ := hUn
    subst hUV
    rcases key i j hij U U hU hV with h | h
    · exact lt_irrefl _ (h u hu u hu)
    · exact lt_irrefl _ (h u hu u hu)
  have hdata : ∀ e ∈ F, ∃ x, Good k P T e x := by
    intro e he
    obtain ⟨heS, hc4, t, ht⟩ := hF e he
    rw [Finset.mem_inter] at ht
    have h3 : (e.erase t).card = 3 := by rw [Finset.card_erase_of_mem ht.1, hc4]
    obtain ⟨b, u, v, hbu, hbv, huv, hev⟩ := Finset.card_eq_three.1 h3
    have hb : b ∈ e.erase t := by rw [hev]; simp
    have hu : u ∈ e.erase t := by rw [hev]; simp
    have hv : v ∈ e.erase t := by rw [hev]; simp
    rw [Finset.mem_erase] at hb hu hv
    have heq : e = {t, b, u, v} := by
      rw [← Finset.insert_erase ht.1, hev]
    obtain ⟨i0, hi0⟩ := hcov t (heS ht.1)
    obtain ⟨i1, hi1⟩ := hcov b (heS hb.2)
    obtain ⟨i2, hi2⟩ := hcov u (heS hu.2)
    obtain ⟨i3, hi3⟩ := hcov v (heS hv.2)
    have dist : ∀ (x y : ℝ²) (i j : Fin k), x ∈ e → y ∈ e → x ≠ y → x ∈ P i → y ∈ P j →
        i ≠ j := by
      intro x y i j hx hy hxy hxi hyj hij
      subst hij
      have h1 := hpart e he i
      have h2 : ({x, y} : Finset ℝ²) ⊆ e ∩ P i := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.2 ⟨hx, hxi⟩
        · exact Finset.mem_inter.2 ⟨hy, hyj⟩
      have h3 := (Finset.card_le_card h2).trans h1
      rw [Finset.card_pair hxy] at h3
      omega
    exact ⟨((t, b, u, v), (i0, i1, i2, i3)), heq, ht.2, hi0, hi1, hi2, hi3, hb.1.symm,
      dist t b i0 i1 ht.1 hb.2 hb.1.symm hi0 hi1,
      dist t u i0 i2 ht.1 hu.2 hu.1.symm hi0 hi2,
      dist t v i0 i3 ht.1 hv.2 hv.1.symm hi0 hi3,
      dist b u i1 i2 hb.2 hu.2 hbu hi1 hi2,
      dist b v i1 i3 hb.2 hv.2 hbv hi1 hi3,
      dist u v i2 i3 hu.2 hv.2 huv hi2 hi3⟩
  obtain ⟨e0, he0⟩ := hFne
  obtain ⟨x0, -⟩ := hdata e0 he0
  let W : Finset ℝ² → (ℝ² × ℝ² × ℝ² × ℝ²) × (Fin k × Fin k × Fin k × Fin k) := fun e =>
    if h : e ∈ F then Classical.choose (hdata e h) else x0
  have hW : ∀ e ∈ F, Good k P T e (W e) := by
    intro e h
    simp only [W, dif_pos h]
    exact Classical.choose_spec (hdata e h)
  obtain ⟨σ, -, hσmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin k × Fin k × Fin k × Fin k))
    (fun σ => (F.filter (fun e => (W e).2 = σ)).card) ⟨x0.2, Finset.mem_univ _⟩
  have hsum : F.card = ∑ σ' ∈ (Finset.univ : Finset (Fin k × Fin k × Fin k × Fin k)),
      (F.filter (fun e => (W e).2 = σ')).card :=
    Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_univ (W e).2)
  have hbound : F.card ≤ k ^ 4 * (F.filter (fun e => (W e).2 = σ)).card := by
    rw [hsum]
    calc _ ≤ ∑ _σ' ∈ (Finset.univ : Finset (Fin k × Fin k × Fin k × Fin k)),
          (F.filter (fun e => (W e).2 = σ)).card :=
          Finset.sum_le_sum (fun σ' _ => hσmax σ' (Finset.mem_univ _))
      _ = k ^ 4 * (F.filter (fun e => (W e).2 = σ)).card := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            smul_eq_mul]
          ring
  obtain ⟨i0, i1, i2, i3⟩ := σ
  have hpos : 0 < (F.filter (fun e => (W e).2 = (i0, i1, i2, i3))).card := by
    have : 0 < F.card := Finset.card_pos.2 ⟨e0, he0⟩
    rcases Nat.eq_zero_or_pos (F.filter (fun e => (W e).2 = (i0, i1, i2, i3))).card with h | h
    · rw [h] at hbound; omega
    · exact h
  obtain ⟨e1, he1⟩ := Finset.card_pos.1 hpos
  obtain ⟨he1F, hpat1⟩ := Finset.mem_filter.1 he1
  have g1 := hW e1 he1F
  unfold Good at g1
  rw [hpat1] at g1
  obtain ⟨-, ht1, hi0, hi1, hi2, hi3, -, h01, h02, h03, h12, h13, h23⟩ := g1
  obtain ⟨A1, hA1⟩ : ∃ A1 : Finset ℝ², A1 = (P i0).filter (fun x => x ∈ T) := ⟨_, rfl⟩
  have hA : A1 ⊆ P i0 := by rw [hA1]; exact Finset.filter_subset _ _
  have hAn : A1.Nonempty := ⟨_, by rw [hA1]; exact Finset.mem_filter.2 ⟨hi0, ht1⟩⟩
  obtain ⟨B1, hB1⟩ : ∃ B1 : Finset ℝ², B1 = P i1 := ⟨_, rfl⟩
  obtain ⟨C1, hC1⟩ : ∃ C1 : Finset ℝ², C1 = P i2 := ⟨_, rfl⟩
  obtain ⟨D1, hD1⟩ : ∃ D1 : Finset ℝ², D1 = P i3 := ⟨_, rfl⟩
  have hB : B1 ⊆ P i1 := by rw [hB1]
  have hC : C1 ⊆ P i2 := by rw [hC1]
  have hD : D1 ⊆ P i3 := by rw [hD1]
  have hBn : B1.Nonempty := ⟨_, by rw [hB1]; exact hi1⟩
  have hCn : C1.Nonempty := ⟨_, by rw [hC1]; exact hi2⟩
  have hDn : D1.Nonempty := ⟨_, by rw [hD1]; exact hi3⟩
  have hinj : (F.filter (fun e => (W e).2 = (i0, i1, i2, i3))).card ≤
      ((A1 ×ˢ B1).filter (fun ab => ∃ u ∈ C1, ∃ v ∈ D1, {ab.1, ab.2, u, v} ∈ F)).card := by
    apply Finset.card_le_card_of_injOn (fun e => ((W e).1.1, (W e).1.2.1))
    · intro e he
      rw [Finset.mem_coe] at he ⊢
      obtain ⟨heF, hpat⟩ := Finset.mem_filter.1 he
      have g := hW e heF
      unfold Good at g
      rw [hpat] at g
      obtain ⟨heq, ht, gi0, gi1, gi2, gi3, -⟩ := g
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, (W e).1.2.2.1, ?_, (W e).1.2.2.2, ?_, ?_⟩
      · rw [hA1]; exact Finset.mem_filter.2 ⟨gi0, ht⟩
      · rw [hB1]; exact gi1
      · rw [hC1]; exact gi2
      · rw [hD1]; exact gi3
      · rw [← heq]; exact heF
    · intro e he e' he' hee
      rw [Finset.mem_coe] at he he'
      obtain ⟨heF, hpat⟩ := Finset.mem_filter.1 he
      obtain ⟨heF', hpat'⟩ := Finset.mem_filter.1 he'
      have g := hW e heF
      have g' := hW e' heF'
      unfold Good at g g'
      obtain ⟨heq, -, -, -, -, -, htb, -⟩ := g
      obtain ⟨heq', -⟩ := g'
      simp only [Prod.mk.injEq] at hee
      by_contra hne'
      have h1 := hinter e heF e' heF' hne'
      have h2 : ({(W e).1.1, (W e).1.2.1} : Finset ℝ²) ⊆ e ∩ e' := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Finset.mem_inter]
        rcases hz with rfl | rfl
        · exact ⟨(mem4 heq).1, by rw [hee.1]; exact (mem4 heq').1⟩
        · exact ⟨(mem4 heq).2, by rw [hee.2]; exact (mem4 heq').2⟩
      have h3 := (Finset.card_le_card h2).trans h1
      rw [Finset.card_pair htb] at h3
      omega
  refine ⟨A1, B1, C1, D1, ?_, ?_, ?_, ?_, ?_, ?_, hbound.trans (Nat.mul_le_mul_left _ hinj)⟩
  · rw [hA1]; exact fun x hx => (Finset.mem_filter.1 hx).2
  · rw [hB1]; exact hPS i1
  · rw [hC1]; exact hPS i2
  · rw [hD1]; exact hPS i3
  · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
      (List.Pairwise.cons ?_ List.Pairwise.nil)))
    all_goals intro a' ha'
    all_goals simp at ha'
    · rcases ha' with rfl | rfl | rfl <;> first
      | exact hne i0 i1 h01 _ _ hA hB hAn
      | exact hne i0 i2 h02 _ _ hA hC hAn
      | exact hne i0 i3 h03 _ _ hA hD hAn
      | exact hne i1 i0 h01.symm _ _ hB hA hBn
      | exact hne i1 i2 h12 _ _ hB hC hBn
      | exact hne i1 i3 h13 _ _ hB hD hBn
      | exact hne i2 i0 h02.symm _ _ hC hA hCn
      | exact hne i2 i1 h12.symm _ _ hC hB hCn
      | exact hne i2 i3 h23 _ _ hC hD hCn
      | exact hne i3 i0 h03.symm _ _ hD hA hDn
      | exact hne i3 i1 h13.symm _ _ hD hB hDn
      | exact hne i3 i2 h23.symm _ _ hD hC hDn
    · rcases ha' with rfl | rfl <;> first
      | exact hne i0 i1 h01 _ _ hA hB hAn
      | exact hne i0 i2 h02 _ _ hA hC hAn
      | exact hne i0 i3 h03 _ _ hA hD hAn
      | exact hne i1 i0 h01.symm _ _ hB hA hBn
      | exact hne i1 i2 h12 _ _ hB hC hBn
      | exact hne i1 i3 h13 _ _ hB hD hBn
      | exact hne i2 i0 h02.symm _ _ hC hA hCn
      | exact hne i2 i1 h12.symm _ _ hC hB hCn
      | exact hne i2 i3 h23 _ _ hC hD hCn
      | exact hne i3 i0 h03.symm _ _ hD hA hDn
      | exact hne i3 i1 h13.symm _ _ hD hB hDn
      | exact hne i3 i2 h23.symm _ _ hD hC hDn
    · rcases ha' with rfl <;> first
      | exact hne i0 i1 h01 _ _ hA hB hAn
      | exact hne i0 i2 h02 _ _ hA hC hAn
      | exact hne i0 i3 h03 _ _ hA hD hAn
      | exact hne i1 i0 h01.symm _ _ hB hA hBn
      | exact hne i1 i2 h12 _ _ hB hC hBn
      | exact hne i1 i3 h13 _ _ hB hD hBn
      | exact hne i2 i0 h02.symm _ _ hC hA hCn
      | exact hne i2 i1 h12.symm _ _ hC hB hCn
      | exact hne i2 i3 h23 _ _ hC hD hCn
      | exact hne i3 i0 h03.symm _ _ hD hA hDn
      | exact hne i3 i1 h13.symm _ _ hD hB hDn
      | exact hne i3 i2 h23.symm _ _ hD hC hDn
  · intro U hU V hV hUV
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hU hV
    rcases hU with rfl | rfl | rfl | rfl <;> rcases hV with rfl | rfl | rfl | rfl <;> first
      | exact absurd rfl hUV
      | exact key i0 i1 h01 _ _ hA hB
      | exact key i0 i2 h02 _ _ hA hC
      | exact key i0 i3 h03 _ _ hA hD
      | exact key i1 i0 h01.symm _ _ hB hA
      | exact key i1 i2 h12 _ _ hB hC
      | exact key i1 i3 h13 _ _ hB hD
      | exact key i2 i0 h02.symm _ _ hC hA
      | exact key i2 i1 h12.symm _ _ hC hB
      | exact key i2 i3 h23 _ _ hC hD
      | exact key i3 i0 h03.symm _ _ hD hA
      | exact key i3 i1 h13.symm _ _ hD hB
      | exact key i3 i2 h23.symm _ _ hD hC
