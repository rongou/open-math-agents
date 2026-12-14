import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R2

/-! Pin two anchors by averaging incidences twice and discarding collinear triples. -/
open scoped Classical

private lemma line_bound (Z : Finset ℂ) (u v : ℂ) (huv : u ≠ v)
    (h5 : ∀ F : Finset ℂ, F ⊆ Z → F.card = 5 →
      ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ t ∈ F, ((b-a) * starRingEnd ℂ (t-a)).im = 0)) :
    (Z.filter (fun x => ((v-u) * starRingEnd ℂ (x-u)).im = 0)).card ≤ 4 := by
  by_contra! h
  obtain ⟨G, hG, hGc⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ (Z.filter (fun x => ((v-u) * starRingEnd ℂ (x-u)).im = 0)).card)
  have hreal_ratio : ∀ x : ℂ, ((v - u) * starRingEnd ℂ (x - u)).im = 0 →
      ∃ t : ℝ, x - u = (t : ℂ) * (v - u) := by
    intro x hx
    have dvu : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
    have hn : 0 < (v - u).re ^ 2 + (v - u).im ^ 2 := by
      by_contra hle
      have hre : (v - u).re = 0 := by nlinarith
      have him : (v - u).im = 0 := by nlinarith
      exact dvu (Complex.ext (by simpa using hre) (by simpa using him))
    let t : ℝ := ((x - u).re * (v - u).re + (x - u).im * (v - u).im) /
      ((v - u).re ^ 2 + (v - u).im ^ 2)
    refine ⟨t, ?_⟩
    have hdet : (v - u).im * (x - u).re - (v - u).re * (x - u).im = 0 := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hx; linarith
    have hnne : (v - u).re ^ 2 + (v - u).im ^ 2 ≠ 0 := ne_of_gt hn
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, t]
      field_simp [hnne]; linear_combination (v - u).im * hdet
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, t]
      field_simp [hnne]; linear_combination -(v - u).re * hdet
  have hcol_line : ∀ x ∈ G, ∃ t : ℝ, x - u = (t : ℂ) * (v - u) := by
    intro x hx
    exact hreal_ratio x (Finset.mem_filter.mp (hG hx)).2
  apply h5 G (hG.trans (Finset.filter_subset _ _)) hGc
  intro a ha b hb c hc
  obtain ⟨ta, hta⟩ := hcol_line a ha
  obtain ⟨tb, htb⟩ := hcol_line b hb
  obtain ⟨tc, htc⟩ := hcol_line c hc
  have hba : b - a = ((tb - ta : ℝ) : ℂ) * (v - u) := by
    have : b - a = (b - u) - (a - u) := by ring
    rw [this, htb, hta]; push_cast; ring
  have hca : c - a = ((tc - ta : ℝ) : ℂ) * (v - u) := by
    have : c - a = (c - u) - (a - u) := by ring
    rw [this, htc, hta]; push_cast; ring
  rw [hba, hca, map_mul]
  have hconjR : starRingEnd ℂ ((tc - ta : ℝ) : ℂ) = ((tc - ta : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [hconjR]
  have hmul : (((tb - ta : ℝ) : ℂ) * (v - u)) * (((tc - ta : ℝ) : ℂ) * starRingEnd ℂ (v - u)) =
      ((((tb - ta) * (tc - ta) : ℝ) : ℂ)) * ((v - u) * starRingEnd ℂ (v - u)) := by
    push_cast; ring
  rw [hmul, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero]
  have hnorm_im : ((v - u) * starRingEnd ℂ (v - u)).im = 0 := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [hnorm_im, mul_zero]


private lemma pin (A B : Finset ℂ) (hb : B.Nonempty) (r : ℂ → ℂ → Prop) [∀ a b, Decidable (r a b)]
    (k : ℝ) (hk : ∀ a ∈ A, k ≤ ((B.filter (r a)).card : ℝ)) :
    ∃ b ∈ B, (A.card : ℝ) * k ≤ B.card * ((A.filter (fun a => r a b)).card : ℝ) := by
  obtain ⟨b, h, hm⟩ := Finset.exists_max_image B (fun b => (A.filter (fun a => r a b)).card) hb
  refine ⟨b, h, ?_⟩
  have H := Finset.card_nsmul_le_card_nsmul (r := r) hk
    (fun x hx => (by exact_mod_cast hm x hx :
      ((A.filter (fun a => r a x)).card : ℝ) ≤ (A.filter (fun a => r a b)).card))
  simpa [nsmul_eq_mul] using H

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2.H1 := by
  classical
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt (8 / c)
  refine ⟨c*c/2, by positivity, N+1, ?_⟩
  intro Z Q W D hn hW h5 hQ hd hdeg
  have hn0 : 0 < Z.card := by omega
  have hZ := Finset.card_pos.mp hn0
  have hz : 0 < (Z.card : ℝ) := by exact_mod_cast hn0
  have hnc : 8 < c * Z.card := by
    have hlt : (N : ℝ) < Z.card := by exact_mod_cast (by omega : N < Z.card)
    linarith [(div_lt_iff₀ hc).mp (hN.trans hlt)]
  have hw : (W.card : ℝ) ≤ Z.card := by exact_mod_cast Finset.card_le_card hW
  have hcd : c * Z.card ≤ D := by
    apply (mul_le_mul_iff_left₀ hz).mp
    nlinarith [mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg D)]
  let r := fun z p : ℂ => z ≠ p ∧ ∃ F ∈ Q, p ∈ F ∧ z ∈ F
  have hrow (z : ℂ) (hzw : z ∈ W) : D ≤ (Z.filter (r z)).card := by
    apply (hdeg z hzw).trans
    apply Finset.card_le_card_of_forall_subsingleton (fun F p => p ∈ F ∧ p ≠ z)
    · intro F hF
      obtain ⟨hf, hzf⟩ := Finset.mem_filter.mp hF
      have h4 := (hQ F hf).2.1
      obtain ⟨p, hp, hne⟩ := Finset.exists_mem_ne (by omega : 1 < F.card) z
      exact ⟨p, Finset.mem_filter.mpr ⟨(hQ F hf).1 hp, hne.symm, F, hf, hp, hzf⟩, hp, hne⟩
    · intro p hp F hF G hG
      obtain ⟨hf, hpf, hne⟩ := hF
      obtain ⟨hg, hpg, _⟩ := hG
      obtain ⟨hf, hzf⟩ := Finset.mem_filter.mp hf
      obtain ⟨hg, hzg⟩ := Finset.mem_filter.mp hg
      obtain ⟨h1,h2,h3⟩ := hQ F hf
      obtain ⟨h4,h5g,h6⟩ := hQ G hg
      exact OMA.R_Erdos101_erdos_101_R11.complex_quad_unique_of_two_pts h5
        h1 h2 h3 h4 h5g h6 hne hpf hzf hpg hzg
  obtain ⟨p,hp,hpcount⟩ := pin W Z hZ r D (fun z h => by exact_mod_cast hrow z h)
  let A := W.filter (fun z => r z p)
  have ha : c * Z.card ≤ (A.card : ℝ) := by
    apply (mul_le_mul_iff_left₀ hz).mp
    change (W.card : ℝ) * D ≤ Z.card * (A.card : ℝ) at hpcount
    nlinarith
  let s := fun z q : ℂ => ((p-z) * starRingEnd ℂ (q-z)).im ≠ 0 ∧ r z q
  have hs (z : ℂ) (hm : z ∈ A) : c * Z.card / 2 ≤ ((Z.filter (s z)).card : ℝ) := by
    obtain ⟨hzw, hzp⟩ := Finset.mem_filter.mp hm
    have hb := line_bound Z z p hzp.1 h5
    let L := Z.filter (fun x => ((p-z) * starRingEnd ℂ (x-z)).im = 0)
    have sub : Z.filter (r z) ⊆ (Z.filter (s z)) ∪ L := by
      intro x hx
      obtain ⟨hx, hr⟩ := Finset.mem_filter.mp hx
      by_cases he : ((p-z) * starRingEnd ℂ (x-z)).im = 0
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, he⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, he, hr⟩)
    have H := ((hrow z hzw).trans (Finset.card_le_card sub)).trans (Finset.card_union_le _ _)
    change L.card ≤ 4 at hb
    have H' : (D : ℝ) ≤ ((Z.filter (s z)).card : ℝ) + 4 := by
      exact_mod_cast (by omega : D ≤ (Z.filter (s z)).card + 4)
    linarith
  obtain ⟨q,hq,hcount⟩ := pin A Z hZ s _ hs
  refine ⟨p,hp,q,hq,A.filter (fun z => s z q), (Finset.filter_subset _ _).trans
    (Finset.filter_subset _ _), ?_, ?_⟩
  · apply (mul_le_mul_iff_left₀ hz).mp
    nlinarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ c * Z.card / 2 by positivity)]
  · intro z hz'
    obtain ⟨hza, hg⟩ := Finset.mem_filter.mp hz'
    exact ⟨hg.1, (show r z p from (Finset.mem_filter.mp hza).2).2, hg.2.2⟩
