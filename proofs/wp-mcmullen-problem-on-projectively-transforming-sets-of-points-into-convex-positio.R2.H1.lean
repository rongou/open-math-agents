import OMAReductions.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2

namespace LarmanProof

open OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio
open OMA.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2

def homLift {d : ℕ} (p : Fin d → ℝ) : Fin d ⊕ Unit → ℝ :=
  Sum.elim p (fun _ => 1)

lemma genPos_homLift_linearIndependent {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    (hx : GenPos x) {s : Finset (Fin n)} (hs : s.card = d + 1) :
    LinearIndependent ℝ (fun i : s => homLift (x i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : ∑ i : s, g i = 0 := by
    have h1 := congr_fun hg (Sum.inr ())
    simpa [homLift] using h1
  have hvec : ∑ i : s, g i • x i = 0 := by
    ext p
    have hp := congr_fun hg (Sum.inl p)
    simpa [homLift] using hp
  have haff := (affineIndependent_iff_of_fintype ℝ (fun i : s => x i)).1 (hx s hs) g hsum
  apply haff
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum 0,
    Finset.weightedVSubOfPoint_apply]
  simpa [vsub_eq_sub, sub_zero] using hvec

def splitEquiv (d : ℕ) : Fin (d + 1) ⊕ Fin d ≃ Fin (2 * d + 1) :=
  finSumFinEquiv.trans (finCongr (by omega))

lemma exists_invertible_fromBlocks {d : ℕ} (c : Fin d → ℝ) (δ : ℝ)
    (hne : (∃ p, c p ≠ 0) ∨ δ ≠ 0) :
    ∃ (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ),
      (Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => b i)
        (Matrix.of fun (_ : Unit) j => c j)
        (Matrix.of fun (_ : Unit) (_ : Unit) => δ)).det ≠ 0 := by
  by_cases hδ : δ = 0
  · subst hδ
    rcases hne with ⟨p, hp⟩ | hδ
    · refine ⟨1, c, ?_⟩
      rw [Matrix.det_fromBlocks_one₁₁, Matrix.det_unique]
      simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, zero_sub, neg_ne_zero]
      have hpos : 0 < ∑ j : Fin d, c j * c j := by
        refine Finset.sum_pos' (fun j _ => mul_self_nonneg (c j)) ⟨p, Finset.mem_univ p, ?_⟩
        exact mul_self_pos.2 hp
      exact ne_of_gt hpos
    · exact (hδ rfl).elim
  · refine ⟨1, 0, ?_⟩
    rw [Matrix.det_fromBlocks_one₁₁]
    have hsub : (Matrix.of fun (_ : Unit) (_ : Unit) => δ) -
        (Matrix.of fun (_ : Unit) j => c j) * (Matrix.of fun i (_ : Unit) => (0 : Fin d → ℝ) i) =
        Matrix.of fun (_ : Unit) (_ : Unit) => δ := by
      ext ⟨⟩ ⟨⟩
      simp [Matrix.mul_apply]
    rw [hsub, Matrix.det_unique]
    exact hδ

lemma fromBlocks_mulVec_homLift {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b c : Fin d → ℝ) (δ : ℝ)
    (p : Fin d → ℝ) :
    (Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => b i)
      (Matrix.of fun (_ : Unit) j => c j)
      (Matrix.of fun (_ : Unit) (_ : Unit) => δ)).mulVec (homLift p) =
      Sum.elim (A.mulVec p + b) (fun _ => c ⬝ᵥ p + δ) := by
  ext z
  cases z with
  | inl i =>
    simp [Matrix.mulVec, dotProduct, homLift, Matrix.fromBlocks]
  | inr u =>
    cases u
    simp [Matrix.mulVec, dotProduct, homLift, Matrix.fromBlocks]

lemma projToConvex_of_signed_functional {d n : ℕ} (hn : 0 < n) {x : Fin n → (Fin d → ℝ)}
    (ε : Fin n → ℝ)
    (c : Fin d → ℝ) (δ : ℝ)
    (hpos : ∀ k, 0 < ε k * (c ⬝ᵥ x k + δ))
    (hext : ∀ (i : Fin n) (α : Fin n → ℝ), (∀ j, j ≠ i → 0 ≤ α j) →
      ∑ j ∈ Finset.univ.erase i, α j • (ε j • homLift (x j)) ≠ ε i • homLift (x i)) :
    ProjToConvex x := by
  have hcδ_ne : (∃ p, c p ≠ 0) ∨ δ ≠ 0 := by
    by_contra h
    have hc0 : ∀ p, c p = 0 := fun p => by
      by_contra hp
      exact h (Or.inl ⟨p, hp⟩)
    have hδ0 : δ = 0 := by
      by_contra hδ
      exact h (Or.inr hδ)
    have hc_eq : c = 0 := funext hc0
    have h0 := hpos ⟨0, hn⟩
    simp [hc_eq, hδ0] at h0
  obtain ⟨A, b, hdet⟩ := exists_invertible_fromBlocks c δ hcδ_ne
  have hden_ne : ∀ k, c ⬝ᵥ x k + δ ≠ 0 := by
    intro k hk
    have h0 := hpos k
    simp [hk] at h0
  refine ⟨A, b, c, δ, hdet, hden_ne, ?_⟩
  intro i hi
  let y : Fin n → (Fin d → ℝ) := fun k => (c ⬝ᵥ x k + δ)⁻¹ • (A.mulVec (x k) + b)
  rw [mem_convexHull_iff_exists_fintype] at hi
  rcases hi with ⟨ι, hι, w, z, hw_nonneg, hw_sum, hz_mem, hz_eq⟩
  choose idx hidx_ne hidx_eq using fun t => hz_mem t
  let W : Fin n → ℝ := fun j => ∑ t : ι, if idx t = j then w t else 0
  have hW_nonneg : ∀ j, 0 ≤ W j := fun j =>
    Finset.sum_nonneg fun t _ => by split_ifs <;> [exact hw_nonneg t; exact le_refl 0]
  have hW_i : W i = 0 := by
    simp only [W]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [if_neg (hidx_ne t)]
  have hW_sum : ∑ j ∈ Finset.univ.erase i, W j = 1 := by
    have htot : ∑ j : Fin n, W j = 1 := by
      simp only [W]
      rw [Finset.sum_comm]
      simp [hw_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hW_i, zero_add] at htot
    exact htot
  have hW_y : ∑ j ∈ Finset.univ.erase i, W j • y j = y i := by
    have htot : ∑ j : Fin n, W j • y j = y i := by
      simp only [W, Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hz_eq' : ∑ t : ι, w t • y (idx t) = y i := by
        simpa only [y, hidx_eq] using hz_eq
      exact hz_eq'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hW_i, zero_smul, zero_add] at htot
    exact htot
  let L : Fin n → ℝ := fun k => ε k * (c ⬝ᵥ x k + δ)
  have hL_pos : ∀ k, 0 < L k := hpos
  let α : Fin n → ℝ := fun j => W j * L i / L j
  have hα_nonneg : ∀ j, j ≠ i → 0 ≤ α j := fun j _ =>
    div_nonneg (mul_nonneg (hW_nonneg j) (le_of_lt (hL_pos i))) (le_of_lt (hL_pos j))
  apply hext i α hα_nonneg
  let M := Matrix.fromBlocks A (Matrix.of fun r (_ : Unit) => b r)
    (Matrix.of fun (_ : Unit) col => c col) (Matrix.of fun (_ : Unit) (_ : Unit) => δ)
  apply Matrix.mulVec_injective_of_det_ne_zero hdet
  have hM_term : ∀ k, M.mulVec (ε k • homLift (x k)) = Sum.elim (L k • y k) (fun _ => L k) := by
    intro k
    rw [Matrix.mulVec_smul, fromBlocks_mulVec_homLift]
    have hLk : L k • y k = ε k • (A.mulVec (x k) + b) := by
      simp only [L, y, smul_smul]
      congr 1
      exact mul_inv_cancel_right₀ (hden_ne k) (ε k)
    ext s
    cases s with
    | inl r =>
      have hr := congr_fun hLk r
      simpa [L] using hr.symm
    | inr u =>
      cases u
      simp [L]
  have hM_sum : M.mulVec (∑ j ∈ Finset.univ.erase i, α j • (ε j • homLift (x j))) =
      ∑ j ∈ Finset.univ.erase i, α j • M.mulVec (ε j • homLift (x j)) := by
    have hlin := map_sum M.mulVecLin (fun j => α j • (ε j • homLift (x j))) (Finset.univ.erase i)
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_smul] using hlin
  rw [hM_sum, hM_term i]
  have hαL : ∀ j, α j * L j = W j * L i := fun j =>
    div_mul_cancel₀ (W j * L i) (ne_of_gt (hL_pos j))
  ext s
  cases s with
  | inl r =>
    simp only [Finset.sum_apply, Pi.smul_apply, hM_term, Sum.elim_inl, smul_eq_mul, ← mul_assoc,
      hαL]
    have hyr := congr_fun hW_y r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hyr
    calc
      ∑ j ∈ Finset.univ.erase i, W j * L i * y j r
          = L i * ∑ j ∈ Finset.univ.erase i, W j * y j r := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = L i * y i r := by rw [hyr]
  | inr u =>
    cases u
    simp only [Finset.sum_apply, Pi.smul_apply, hM_term, Sum.elim_inr, smul_eq_mul, hαL]
    rw [← Finset.sum_mul, hW_sum, one_mul]

lemma upgrade_pos_rel {d : ℕ} (hd : 2 ≤ d)
    (w : Fin (2 * d + 1) → (Fin d → ℝ))
    (hw : ∀ D : Finset (Fin (2 * d + 1)), D.card = d →
      LinearIndependent ℝ (fun k : D => w k))
    (U : Finset (Fin (2 * d + 1)))
    (c : Fin (2 * d + 1) → ℝ)
    (hc_nonneg : ∀ k ∈ U, 0 ≤ c k)
    (hc_pos : ∃ k ∈ U, 0 < c k)
    (hc_sum : ∑ k ∈ U, c k • w k = 0) :
    ∃ γ : Fin (2 * d + 1) → ℝ, (∀ k ∈ U, 0 < γ k) ∧ ∑ k ∈ U, γ k • w k = 0 := by
  let S := U.filter (fun k => 0 < c k)
  rcases hc_pos with ⟨k₀, hk₀U, hk₀_pos⟩
  have hk₀S : k₀ ∈ S := Finset.mem_filter.2 ⟨hk₀U, hk₀_pos⟩
  have hS_sum : ∑ k ∈ S, c k • w k = 0 := by
    rw [← hc_sum]
    refine Finset.sum_subset (Finset.filter_subset _ U) fun k hkU hkS => ?_
    have hle : c k ≤ 0 := not_lt.1 (fun hpos => hkS (Finset.mem_filter.2 ⟨hkU, hpos⟩))
    have hcz : c k = 0 := le_antisymm hle (hc_nonneg k hkU)
    simp [hcz]
  have hS_gt_d : d < S.card := by
    by_contra hle
    have hle' : S.card ≤ d := not_lt.1 hle
    have hcompl : d - S.card ≤ (Finset.univ \ S).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hcompl
    let D := S ∪ E
    have hSD : S ⊆ D := Finset.subset_union_left
    have hD_card : D.card = d := by
      have hdisj : Disjoint S E :=
        Finset.disjoint_left.2 fun x hxS hxE => (Finset.mem_sdiff.1 (hE_sub hxE)).2 hxS
      rw [Finset.card_union_of_disjoint hdisj, hE_card]
      omega
    have hliD := hw D hD_card
    have hliS : LinearIndependent ℝ (fun k : S => w k) :=
      hliD.comp (fun k : S => ⟨k.1, hSD k.2⟩) (fun a b hab => Subtype.ext (Subtype.mk.inj hab))
    have hrel : ∑ k : S, c k.1 • w k.1 = 0 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach S (fun k => c k • w k)]
      exact hS_sum
    have hzero := Fintype.linearIndependent_iff.1 hliS (fun k : S => c k.1) hrel ⟨k₀, hk₀S⟩
    linarith
  obtain ⟨D, hDS, hD_card⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hS_gt_d)
  have hD_ne : D.Nonempty := Finset.card_pos.1 (by omega)
  have _ : Nonempty D := hD_ne.to_subtype
  have hD_finrank : Fintype.card D = Module.finrank ℝ (Fin d → ℝ) := by
    simp [Fintype.card_coe, hD_card]
  let BD : Module.Basis D ℝ (Fin d → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank (hw D hD_card) hD_finrank
  let z : Fin d → ℝ := - ∑ k ∈ U \ S, w k
  let q : Fin (2 * d + 1) → ℝ := fun k => if hk : k ∈ D then BD.repr z ⟨k, hk⟩ else 0
  have hq_sum : ∑ k ∈ D, q k • w k = z := by
    have hrepr := BD.sum_repr z
    rw [← Finset.sum_attach D (fun k => q k • w k)]
    convert hrepr using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [q, k.2, BD]
  let m : ℝ := D.inf' hD_ne c
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hD_ne).2 fun k hkD =>
    (Finset.mem_filter.1 (hDS hkD)).2
  let M : ℝ := 2 * (1 + ∑ k ∈ D, |q k|)
  have hM_pos : 0 < M := by
    have hsum_nn : 0 ≤ ∑ k ∈ D, |q k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let η : ℝ := m / M
  have hη_pos : 0 < η := div_pos hm_pos hM_pos
  let γ : Fin (2 * d + 1) → ℝ := fun k =>
    if k ∈ U \ S then η else if k ∈ D then c k + η * q k else c k
  refine ⟨γ, ?_, ?_⟩
  · intro k hkU
    by_cases hkUS : k ∈ U \ S
    · dsimp only [γ]
      rw [if_pos hkUS]
      exact hη_pos
    · have hkS : k ∈ S := by
        by_contra hknotS
        exact hkUS (Finset.mem_sdiff.2 ⟨hkU, hknotS⟩)
      by_cases hkD : k ∈ D
      · dsimp only [γ]
        rw [if_neg hkUS, if_pos hkD]
        have hck : m ≤ c k := Finset.inf'_le c hkD
        have hqk_le : |q k| ≤ ∑ j ∈ D, |q j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (q j)) hkD
        have hbound : η * |q k| < m := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hM_pos]
          have : m * |q k| ≤ m * (∑ j ∈ D, |q j|) :=
            mul_le_mul_of_nonneg_left hqk_le (le_of_lt hm_pos)
          have : m * (∑ j ∈ D, |q j|) < m * M := by
            apply mul_lt_mul_of_pos_left _ hm_pos
            have hsum_nn : 0 ≤ ∑ j ∈ D, |q j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
            linarith
          linarith
        have _ := neg_abs_le (q k)
        have : - (η * |q k|) ≤ η * q k := by
          nlinarith [abs_nonneg (q k)]
        linarith
      · dsimp only [γ]
        rw [if_neg hkUS, if_neg hkD]
        exact (Finset.mem_filter.1 hkS).2
  · have hpart1 : U = S ∪ (U \ S) := (Finset.union_sdiff_of_subset (Finset.filter_subset _ U)).symm
    have hdisj1 : Disjoint S (U \ S) := disjoint_sdiff_self_right
    have hpart2 : S = D ∪ (S \ D) := (Finset.union_sdiff_of_subset hDS).symm
    have hdisj2 : Disjoint D (S \ D) := disjoint_sdiff_self_right
    have h1 : ∑ k ∈ D, γ k • w k = ∑ k ∈ D, c k • w k + η • ∑ k ∈ D, q k • w k := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hkD => ?_
      have hkUS : k ∉ U \ S := fun h => (Finset.mem_sdiff.1 h).2 (hDS hkD)
      dsimp only [γ]
      rw [if_neg hkUS, if_pos hkD, add_smul, mul_smul]
    have h2 : ∑ k ∈ S \ D, γ k • w k = ∑ k ∈ S \ D, c k • w k := by
      refine Finset.sum_congr rfl fun k hkSD => ?_
      have hkS := (Finset.mem_sdiff.1 hkSD).1
      have hkD := (Finset.mem_sdiff.1 hkSD).2
      have hkUS : k ∉ U \ S := fun h => (Finset.mem_sdiff.1 h).2 hkS
      dsimp only [γ]
      rw [if_neg hkUS, if_neg hkD]
    have h3 : ∑ k ∈ U \ S, γ k • w k = η • ∑ k ∈ U \ S, w k := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k hkUS => ?_
      dsimp only [γ]
      rw [if_pos hkUS]
    have hS_split_γ : ∑ k ∈ S, γ k • w k = ∑ k ∈ D, γ k • w k + ∑ k ∈ S \ D, γ k • w k := by
      conv_lhs => rw [hpart2, Finset.sum_union hdisj2]
    have hU_split : ∑ k ∈ U, γ k • w k =
        (∑ k ∈ D, γ k • w k + ∑ k ∈ S \ D, γ k • w k) + ∑ k ∈ U \ S, γ k • w k := by
      rw [← hS_split_γ]
      conv_lhs => rw [hpart1, Finset.sum_union hdisj1]
    have hS_split : ∑ k ∈ D, c k • w k + ∑ k ∈ S \ D, c k • w k = ∑ k ∈ S, c k • w k := by
      conv_rhs => rw [hpart2, Finset.sum_union hdisj2]
    rw [hU_split, h1, h2, h3, hq_sum]
    calc
      (∑ k ∈ D, c k • w k + η • z + ∑ k ∈ S \ D, c k • w k) + η • ∑ k ∈ U \ S, w k
          = (∑ k ∈ D, c k • w k + ∑ k ∈ S \ D, c k • w k) +
              (η • (- ∑ k ∈ U \ S, w k) + η • ∑ k ∈ U \ S, w k) := by
            simp only [z]
            abel
      _ = 0 := by
            rw [hS_split, hS_sum, smul_neg, neg_add_cancel, add_zero]


lemma projToConvex_of_gale_reorient {d : ℕ} (hd : 2 ≤ d)
    (hgale : ∀ (g : Fin (2 * d + 1) → (Fin d → ℝ)),
      (∀ D : Finset (Fin (2 * d + 1)), D.card = d →
        LinearIndependent ℝ (fun k : D => g k)) →
      ∃ ε : Fin (2 * d + 1) → ℝ,
        (∀ k, ε k = 1 ∨ ε k = -1) ∧
        ∀ i : Fin (2 * d + 1), ∃ c : Fin (2 * d + 1) → ℝ,
          (∀ k ∈ Finset.univ.erase i, 0 ≤ c k) ∧
          (∃ k ∈ Finset.univ.erase i, 0 < c k) ∧
          ∑ k ∈ Finset.univ.erase i, c k • (ε k • g k) = 0)
    (x : Fin (2 * d + 1) → (Fin d → ℝ)) (hx : GenPos x) :
    ProjToConvex x := by
  let e := splitEquiv d
  let sIdx : Fin (d + 1) → Fin (2 * d + 1) := fun a => e (Sum.inl a)
  let tIdx : Fin d → Fin (2 * d + 1) := fun j => e (Sum.inr j)
  have hsIdx_inj : Function.Injective sIdx := fun a₁ a₂ h => Sum.inl_injective (e.injective h)
  let S₀ : Finset (Fin (2 * d + 1)) := Finset.univ.map ⟨sIdx, hsIdx_inj⟩
  have hS₀_card : S₀.card = d + 1 := by simp [S₀]
  have hli_S₀_sub := genPos_homLift_linearIndependent hx hS₀_card
  have hli_sIdx : LinearIndependent ℝ (fun a : Fin (d + 1) => homLift (x (sIdx a))) := by
    have hcomp := hli_S₀_sub.comp
      (fun a : Fin (d + 1) => ⟨sIdx a, Finset.mem_map.2 ⟨a, Finset.mem_univ a, rfl⟩⟩)
      (fun a₁ a₂ h => hsIdx_inj (Subtype.mk.inj h))
    exact hcomp
  have hfinrank_V : Fintype.card (Fin (d + 1)) = Module.finrank ℝ (Fin d ⊕ Unit → ℝ) := by
    simp
  let BV : Module.Basis (Fin (d + 1)) ℝ (Fin d ⊕ Unit → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hli_sIdx hfinrank_V
  have hBV_apply : ∀ a : Fin (d + 1), BV a = homLift (x (sIdx a)) := fun a => by
    simp [BV]
  let C : Fin d → Fin (d + 1) → ℝ := fun j a => BV.repr (homLift (x (tIdx j))) a
  have hC_sum : ∀ j : Fin d, ∑ a : Fin (d + 1), C j a • homLift (x (sIdx a)) = homLift (x (tIdx j)) := by
    intro j
    simpa [C, hBV_apply] using BV.sum_repr (homLift (x (tIdx j)))
  let r : Fin d → Fin (2 * d + 1) → ℝ := fun j k =>
    match e.symm k with
    | Sum.inl a => - C j a
    | Sum.inr m => if m = j then 1 else 0
  have hr_sIdx : ∀ j a, r j (sIdx a) = - C j a := fun j a => by simp [r, sIdx]
  have hr_tIdx : ∀ j m, r j (tIdx m) = if m = j then 1 else 0 := fun j m => by simp [r, tIdx]
  have hr_rel : ∀ j : Fin d, ∑ k : Fin (2 * d + 1), r j k • homLift (x k) = 0 := by
    intro j
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_sum_type]
    change (∑ a : Fin (d + 1), r j (sIdx a) • homLift (x (sIdx a))) +
      (∑ m : Fin d, r j (tIdx m) • homLift (x (tIdx m))) = 0
    simp only [hr_sIdx, hr_tIdx, neg_smul, Finset.sum_neg_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hC_sum, neg_add_cancel]
  let g : Fin (2 * d + 1) → (Fin d → ℝ) := fun k j => r j k
  have hker_span : ∀ β : Fin (2 * d + 1) → ℝ,
      ∑ k : Fin (2 * d + 1), β k • homLift (x k) = 0 →
      ∃ u : Fin d → ℝ, ∀ k, β k = u ⬝ᵥ g k := by
    intro β hβ
    let u : Fin d → ℝ := fun m => β (tIdx m)
    refine ⟨u, ?_⟩
    have hu_rel : ∑ k : Fin (2 * d + 1), (u ⬝ᵥ g k) • homLift (x k) = 0 := by
      have : ∀ k, (u ⬝ᵥ g k) • homLift (x k) = ∑ j : Fin d, (u j * r j k) • homLift (x k) := by
        intro k
        simp [dotProduct, g, Finset.sum_smul]
      simp_rw [this]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : ∑ k : Fin (2 * d + 1), (u j * r j k) • homLift (x k) =
          u j • ∑ k : Fin (2 * d + 1), r j k • homLift (x k) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [mul_smul]
      rw [this, hr_rel j, smul_zero]
    let δ : Fin (2 * d + 1) → ℝ := fun k => β k - u ⬝ᵥ g k
    have hδ_sum : ∑ k : Fin (2 * d + 1), δ k • homLift (x k) = 0 := by
      simp only [δ, sub_smul, Finset.sum_sub_distrib, hβ, hu_rel, sub_zero]
    have hδ_tIdx : ∀ m : Fin d, δ (tIdx m) = 0 := by
      intro m
      simp [δ, dotProduct, g, hr_tIdx, u]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type] at hδ_sum
    change (∑ a : Fin (d + 1), δ (sIdx a) • homLift (x (sIdx a))) +
      (∑ m : Fin d, δ (tIdx m) • homLift (x (tIdx m))) = 0 at hδ_sum
    simp only [hδ_tIdx, zero_smul, Finset.sum_const_zero, add_zero] at hδ_sum
    have hδ_sIdx : ∀ a : Fin (d + 1), δ (sIdx a) = 0 :=
      Fintype.linearIndependent_iff.1 hli_sIdx (fun a => δ (sIdx a)) hδ_sum
    intro k
    obtain ⟨s, rfl⟩ := e.surjective k
    cases s with
    | inl a => exact sub_eq_zero.1 (hδ_sIdx a)
    | inr m => exact sub_eq_zero.1 (hδ_tIdx m)
  have hg_genPos : ∀ D : Finset (Fin (2 * d + 1)), D.card = d →
      LinearIndependent ℝ (fun k : D => g k) := by
    intro D hD_card
    let eD : Fin d ≃ D := (D.equivFinOfCardEq hD_card).symm
    let N : Matrix (Fin d) (Fin d) ℝ := fun r_idx c_idx => g (eD r_idx).1 c_idx
    have hN_inj : ∀ u : Fin d → ℝ, N.mulVec u = 0 → u = 0 := by
      intro u hu
      have huD : ∀ k ∈ D, u ⬝ᵥ g k = 0 := by
        intro k hk
        let idx : Fin d := eD.symm ⟨k, hk⟩
        have hrow := congr_fun hu idx
        have heq : (eD idx).1 = k := by simp [idx]
        simpa [Matrix.mulVec, dotProduct, N, heq, mul_comm] using hrow
      let Dc := Finset.univ \ D
      have hDc_card : Dc.card = d + 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hD_card]
        omega
      have hli_Dc := genPos_homLift_linearIndependent hx hDc_card
      have hrel_all : ∑ k : Fin (2 * d + 1), (u ⬝ᵥ g k) • homLift (x k) = 0 := by
        have : ∀ k, (u ⬝ᵥ g k) • homLift (x k) = ∑ j : Fin d, (u j * r j k) • homLift (x k) := by
          intro k; simp [dotProduct, g, Finset.sum_smul]
        simp_rw [this]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        have : ∑ k : Fin (2 * d + 1), (u j * r j k) • homLift (x k) =
            u j • ∑ k : Fin (2 * d + 1), r j k • homLift (x k) := by
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [mul_smul]
        rw [this, hr_rel j, smul_zero]
      have hrel_Dc : ∑ k ∈ Dc, (u ⬝ᵥ g k) • homLift (x k) = 0 := by
        rw [← hrel_all]
        refine Finset.sum_subset (Finset.subset_univ Dc) fun k _ hkDc => ?_
        have hkD : k ∈ D := by
          by_contra hknotD
          exact hkDc (Finset.mem_sdiff.2 ⟨Finset.mem_univ k, hknotD⟩)
        simp [huD k hkD]
      have hrel_Dc_sub : ∑ k : Dc, (u ⬝ᵥ g k.1) • homLift (x k.1) = 0 := by
        rw [Finset.univ_eq_attach, Finset.sum_attach Dc (fun k => (u ⬝ᵥ g k) • homLift (x k))]
        exact hrel_Dc
      have hzero_Dc := Fintype.linearIndependent_iff.1 hli_Dc (fun k : Dc => u ⬝ᵥ g k.1) hrel_Dc_sub
      have hzero_all : ∀ k : Fin (2 * d + 1), u ⬝ᵥ g k = 0 := by
        intro k
        by_cases hkD : k ∈ D
        · exact huD k hkD
        · exact hzero_Dc ⟨k, Finset.mem_sdiff.2 ⟨Finset.mem_univ k, hkD⟩⟩
      ext j
      have hj := hzero_all (tIdx j)
      simpa [dotProduct, g, hr_tIdx] using hj
    have hdet_N : N.det ≠ 0 := by
      intro hdet0
      obtain ⟨u, hu_ne, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
      exact hu_ne (hN_inj u hu0)
    have hdet_NT : N.transpose.det ≠ 0 := by simpa [Matrix.det_transpose] using hdet_N
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let c' : Fin d → ℝ := fun r_idx => c (eD r_idx)
    have hNT_c : N.transpose.mulVec c' = 0 := by
      ext j
      have hj := congr_fun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      rw [← Equiv.sum_comp eD] at hj
      simp only [Matrix.mulVec, dotProduct, c', Pi.zero_apply]
      convert hj using 2 with x
      change N x j * c (eD x) = c (eD x) * g (eD x).1 j
      exact mul_comm _ _
    have hc'_zero : c' = 0 :=
      Matrix.mulVec_injective_of_det_ne_zero hdet_NT (by simp [hNT_c])
    intro k
    have hk := congr_fun hc'_zero (eD.symm k)
    simpa [c'] using hk
  obtain ⟨ε, hε, hrel⟩ := hgale g hg_genPos
  have hε_sq : ∀ k, ε k * ε k = 1 := by
    intro k; rcases hε k with h | h <;> simp [h]
  have hε_ne : ∀ k, ε k ≠ 0 := by
    intro k hk; have := hε_sq k; simp [hk] at this
  let w : Fin (2 * d + 1) → (Fin d → ℝ) := fun k => ε k • g k
  have hw_genPos : ∀ D : Finset (Fin (2 * d + 1)), D.card = d →
      LinearIndependent ℝ (fun k : D => w k) := by
    intro D hD_card
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ k : D, (c k * ε k.1) • g k.1 = 0 := by
      simpa [w, mul_smul] using hc
    have hz := Fintype.linearIndependent_iff.1 (hg_genPos D hD_card) (fun k : D => c k * ε k.1) hc'
    intro k
    exact (mul_eq_zero.1 (hz k)).resolve_right (hε_ne k.1)
  have hγ_all : ∀ i : Fin (2 * d + 1), ∃ γ : Fin (2 * d + 1) → ℝ,
      (∀ k ∈ Finset.univ.erase i, 0 < γ k) ∧ ∑ k ∈ Finset.univ.erase i, γ k • w k = 0 := by
    intro i
    obtain ⟨c, hc_nn, hc_pos, hc_sum⟩ := hrel i
    exact upgrade_pos_rel hd w hw_genPos (Finset.univ.erase i) c hc_nn hc_pos hc_sum
  choose γ hγ_pos hγ_sum using hγ_all
  let i₀ : Fin (2 * d + 1) := ⟨0, by omega⟩
  let i₁ : Fin (2 * d + 1) := ⟨1, by omega⟩
  let g₀ : Fin (2 * d + 1) → ℝ := fun k => if k = i₀ then 0 else γ i₀ k
  let g₁ : Fin (2 * d + 1) → ℝ := fun k => if k = i₁ then 0 else γ i₁ k
  let Γ : Fin (2 * d + 1) → ℝ := fun k => g₀ k + g₁ k
  have hΓ_pos : ∀ k, 0 < Γ k := by
    intro k
    by_cases hk0 : k = i₀
    · subst hk0
      have hne1 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
      have hg1 : 0 < g₁ i₀ := by
        dsimp only [g₁]; rw [if_neg hne1]
        exact hγ_pos i₁ i₀ (Finset.mem_erase.2 ⟨hne1, Finset.mem_univ _⟩)
      dsimp only [Γ, g₀]; rw [if_pos rfl, zero_add]; exact hg1
    · have hg0 : 0 < g₀ k := by
        dsimp only [g₀]; rw [if_neg hk0]
        exact hγ_pos i₀ k (Finset.mem_erase.2 ⟨hk0, Finset.mem_univ _⟩)
      have hg1 : 0 ≤ g₁ k := by
        dsimp only [g₁]; split_ifs with hk1
        · exact le_refl 0
        · exact le_of_lt (hγ_pos i₁ k (Finset.mem_erase.2 ⟨hk1, Finset.mem_univ _⟩))
      dsimp only [Γ]; linarith
  have hΓ_sum : ∑ k : Fin (2 * d + 1), Γ k • w k = 0 := by
    have hs0 : ∑ k : Fin (2 * d + 1), g₀ k • w k = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h0 : g₀ i₀ • w i₀ = 0 := by simp [g₀]
      rw [h0, zero_add]
      convert hγ_sum i₀ using 1
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [g₀, (Finset.mem_erase.1 hk).1]
    have hs1 : ∑ k : Fin (2 * d + 1), g₁ k • w k = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
      have h1 : g₁ i₁ • w i₁ = 0 := by simp [g₁]
      rw [h1, zero_add]
      convert hγ_sum i₁ using 1
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [g₁, (Finset.mem_erase.1 hk).1]
    simp only [Γ, add_smul, Finset.sum_add_distrib, hs0, hs1, add_zero]
  let ell : (Fin d ⊕ Unit → ℝ) →ₗ[ℝ] ℝ :=
    BV.constr ℝ (fun a : Fin (d + 1) => Γ (sIdx a) * ε (sIdx a))
  have hell_sIdx : ∀ a : Fin (d + 1), ell (homLift (x (sIdx a))) = Γ (sIdx a) * ε (sIdx a) := by
    intro a
    rw [← hBV_apply a]
    exact BV.constr_basis ℝ _ a
  have hell_all : ∀ k : Fin (2 * d + 1), ell (homLift (x k)) = Γ k * ε k := by
    intro k
    obtain ⟨s, rfl⟩ := e.surjective k
    cases s with
    | inl a => exact hell_sIdx a
    | inr j =>
      change ell (homLift (x (tIdx j))) = Γ (tIdx j) * ε (tIdx j)
      rw [← hC_sum j, map_sum]
      simp only [map_smul, hell_sIdx, smul_eq_mul]
      have hcoord := congr_fun hΓ_sum j
      simp only [Finset.sum_apply, Pi.smul_apply, w, smul_eq_mul, Pi.zero_apply] at hcoord
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type] at hcoord
      change (∑ a : Fin (d + 1), Γ (sIdx a) * (ε (sIdx a) * g (sIdx a) j)) +
        (∑ m : Fin d, Γ (tIdx m) * (ε (tIdx m) * g (tIdx m) j)) = 0 at hcoord
      simp only [g, hr_sIdx, hr_tIdx, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hcoord
      have hsum_eq : ∑ a : Fin (d + 1), Γ (sIdx a) * (ε (sIdx a) * -C j a) =
          - ∑ a : Fin (d + 1), C j a * (Γ (sIdx a) * ε (sIdx a)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      linarith
  let c_vec : Fin d → ℝ := fun p => ell (Pi.single (Sum.inl p) 1)
  let δ_val : ℝ := ell (Pi.single (Sum.inr ()) 1)
  have hhomLift_decomp : ∀ p : Fin d → ℝ,
      homLift p = (∑ j : Fin d, p j • (Pi.single (Sum.inl j) (1 : ℝ) : Fin d ⊕ Unit → ℝ)) +
        (Pi.single (Sum.inr ()) (1 : ℝ) : Fin d ⊕ Unit → ℝ) := by
    intro p
    ext z
    cases z with
    | inl j₀ => simp [homLift, Pi.single_apply]
    | inr u => cases u; simp [homLift]
  have hell_eval : ∀ p : Fin d → ℝ, ell (homLift p) = c_vec ⬝ᵥ p + δ_val := by
    intro p
    rw [hhomLift_decomp p, map_add, map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, c_vec, δ_val, mul_comm]
  have hpos : ∀ k : Fin (2 * d + 1), 0 < ε k * (c_vec ⬝ᵥ x k + δ_val) := by
    intro k
    rw [← hell_eval (x k), hell_all k]
    have h1 : ε k * (Γ k * ε k) = Γ k * (ε k * ε k) := by ring
    rw [h1, hε_sq k, mul_one]
    exact hΓ_pos k
  refine projToConvex_of_signed_functional (by omega) ε c_vec δ_val hpos ?_
  intro i α hα_nn hsum_eq
  let β : Fin (2 * d + 1) → ℝ := fun k => if k = i then -ε i else α k * ε k
  have hβ_sum : ∑ k : Fin (2 * d + 1), β k • homLift (x k) = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hbi : β i • homLift (x i) = -(ε i • homLift (x i)) := by
      simp [β, neg_smul]
    have hrest : ∑ k ∈ Finset.univ.erase i, β k • homLift (x k) =
        ∑ k ∈ Finset.univ.erase i, α k • (ε k • homLift (x k)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : k ≠ i := (Finset.mem_erase.1 hk).1
      simp [β, hne, mul_smul]
    rw [hbi, hrest, hsum_eq, neg_add_cancel]
  obtain ⟨u, hu⟩ := hker_span β hβ_sum
  have huw : ∀ j ∈ Finset.univ.erase i, u ⬝ᵥ w j = α j := by
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.1 hj).1
    have h1 : u ⬝ᵥ w j = ε j * (u ⬝ᵥ g j) := by
      simp only [dotProduct, w, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [h1, ← hu j]
    dsimp only [β]
    rw [if_neg hne]
    calc
      ε j * (α j * ε j) = α j * (ε j * ε j) := by ring
      _ = α j * 1 := by rw [hε_sq j]
      _ = α j := mul_one _
  have h_dot : ∑ j ∈ Finset.univ.erase i, γ i j * α j = 0 := by
    calc
      ∑ j ∈ Finset.univ.erase i, γ i j * α j
          = ∑ j ∈ Finset.univ.erase i, γ i j * (u ⬝ᵥ w j) := by
            refine Finset.sum_congr rfl fun j hj => by rw [huw j hj]
      _ = ∑ j ∈ Finset.univ.erase i, ∑ p : Fin d, γ i j * (u p * w j p) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [dotProduct, Finset.mul_sum]
      _ = ∑ p : Fin d, u p * ∑ j ∈ Finset.univ.erase i, γ i j * w j p := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            have hp := congr_fun (hγ_sum i) p
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp
            rw [hp, mul_zero]
  have hα_zero : ∀ j ∈ Finset.univ.erase i, α j = 0 := by
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
      mul_nonneg (le_of_lt (hγ_pos i j hj)) (hα_nn j (Finset.mem_erase.1 hj).1)).1 h_dot
    intro j hj
    exact (mul_eq_zero.1 (hterm_zero j hj)).resolve_left (ne_of_gt (hγ_pos i j hj))
  have hlhs_zero : ∑ j ∈ Finset.univ.erase i, α j • (ε j • homLift (x j)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [hα_zero j hj, zero_smul]
  rw [hlhs_zero] at hsum_eq
  have hinr_eq := congr_fun hsum_eq (Sum.inr ())
  simp only [Pi.zero_apply, Pi.smul_apply, homLift, Sum.elim_inr, smul_eq_mul, mul_one] at hinr_eq
  exact hε_ne i hinr_eq.symm

/-! ### Module A: Moment Curve Base Configuration -/

def GenPosVec (d n : ℕ) (g : Fin n → (Fin d → ℝ)) : Prop :=
  ∀ D : Finset (Fin n), D.card = d → LinearIndependent ℝ (fun k : D => g k)

def GaleReorientable (d : ℕ) (g : Fin (2 * d + 1) → (Fin d → ℝ)) : Prop :=
  ∃ ε : Fin (2 * d + 1) → ℝ,
    (∀ k, ε k = 1 ∨ ε k = -1) ∧
    ∀ i : Fin (2 * d + 1), ∃ c : Fin (2 * d + 1) → ℝ,
      (∀ k ∈ Finset.univ.erase i, 0 ≤ c k) ∧
      (∃ k ∈ Finset.univ.erase i, 0 < c k) ∧
      ∑ k ∈ Finset.univ.erase i, c k • (ε k • g k) = 0

def momentVec (d : ℕ) (t : ℝ) : Fin d → ℝ :=
  fun j => t ^ (j : ℕ)

def g_base (d : ℕ) : Fin (2 * d + 1) → (Fin d → ℝ) :=
  fun k => momentVec d (k : ℝ)

lemma vandermonde_det_pos_of_strictMono {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t) :
    0 < (Matrix.vandermonde t).det := by
  rw [Matrix.det_vandermonde]
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
  have hij : i < j := Finset.mem_Ioi.1 hj
  exact sub_pos.2 (ht hij)

lemma momentVec_linearIndependent_of_strictMono {d : ℕ} {s : Fin d → ℝ} (hs : StrictMono s) :
    LinearIndependent ℝ (fun r : Fin d => momentVec d (s r)) := by
  let V : Matrix (Fin d) (Fin d) ℝ := Matrix.vandermonde s
  have hdet_VT : V.transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact ne_of_gt (vandermonde_det_pos_of_strictMono hs)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hVT_c : V.transpose.mulVec c = 0 := by
    ext j
    have hj := congr_fun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, momentVec] at hj
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    convert hj using 2 with r
    change V r j * c r = c r * s r ^ (j : ℕ)
    simp [V, Matrix.vandermonde, mul_comm]
  have hc_zero : c = 0 := Matrix.mulVec_injective_of_det_ne_zero hdet_VT (by simp [hVT_c])
  intro r
  exact congr_fun hc_zero r

lemma g_base_genPos (d : ℕ) : GenPosVec d (2 * d + 1) (g_base d) := by
  intro D hD
  let e : Fin d ≃o D := D.orderIsoOfFin hD
  have hs : StrictMono (fun r : Fin d => ((e r : Fin (2 * d + 1)) : ℝ)) := by
    intro a b hab
    have hlt : (e a : Fin (2 * d + 1)) < (e b : Fin (2 * d + 1)) := e.strictMono hab
    exact Nat.cast_lt.2 hlt
  have hli := momentVec_linearIndependent_of_strictMono hs
  have hcomp := hli.comp e.toEquiv.symm e.toEquiv.symm.injective
  convert hcomp using 1
  ext k j
  simp [g_base, momentVec]

lemma momentVec_alternating_dep {d : ℕ} {t : Fin (d + 1) → ℝ} (ht : StrictMono t) :
    ∃ α : Fin (d + 1) → ℝ, (∀ r, 0 < α r) ∧
      ∑ r : Fin (d + 1), α r • ((-1 : ℝ) ^ (r : ℕ) • momentVec d (t r)) = 0 := by
  let α : Fin (d + 1) → ℝ := fun r => (Matrix.vandermonde (t ∘ r.succAbove)).det
  refine ⟨α, ?_, ?_⟩
  · intro r
    exact vandermonde_det_pos_of_strictMono (ht.comp (Fin.strictMono_succAbove r))
  · ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, momentVec]
    let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      Matrix.of fun r col => Fin.cases ((t r) ^ (j : ℕ)) (fun m : Fin d => (t r) ^ (m : ℕ)) col
    have hdet0 : A.det = 0 := by
      refine Matrix.det_zero_of_column_eq (Fin.succ_ne_zero j).symm fun r => ?_
      simp [A]
    have hlap := Matrix.det_succ_column_zero A
    rw [hdet0] at hlap
    have hsub : ∀ r : Fin (d + 1),
        A.submatrix r.succAbove Fin.succ = Matrix.vandermonde (t ∘ r.succAbove) := by
      intro r
      ext a m
      simp [A, Matrix.vandermonde]
    calc
      ∑ r : Fin (d + 1), α r * ((-1 : ℝ) ^ (r : ℕ) * t r ^ (j : ℕ))
          = ∑ r : Fin (d + 1), (-1 : ℝ) ^ (r : ℕ) * A r 0 *
              (A.submatrix r.succAbove Fin.succ).det := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [hsub r]
            dsimp only [α, A]
            simp only [Matrix.of_apply, Fin.cases_zero]
            ring
      _ = 0 := hlap.symm

lemma neg_one_pow_one_or_neg_one (n : ℕ) : (-1 : ℝ) ^ n = 1 ∨ (-1 : ℝ) ^ n = -1 := by
  induction n with
  | zero => left; simp
  | succ m ih =>
    rw [pow_succ]
    rcases ih with h | h
    · right; rw [h]; ring
    · left; rw [h]; ring

lemma g_base_reorientable {d : ℕ} (hd : 2 ≤ d) : GaleReorientable d (g_base d) := by
  let ε : Fin (2 * d + 1) → ℝ := fun k => (-1 : ℝ) ^ (k : ℕ)
  refine ⟨ε, fun k => neg_one_pow_one_or_neg_one k.1, ?_⟩
  intro i
  have hm_exists : ∃ m : Fin (d + 1) → Fin (2 * d + 1),
      StrictMono m ∧ (∀ r, m r ≠ i) ∧ (∀ r, ε (m r) = (-1 : ℝ) ^ (r : ℕ)) := by
    by_cases hi : (i : ℕ) = 2 * d
    · refine ⟨fun r => ⟨r.1, by omega⟩, ?_, ?_, ?_⟩
      · intro a b hab; exact hab
      · intro r hr
        have hval := congr_arg Fin.val hr
        dsimp only at hval
        omega
      · intro r; rfl
    · let p : ℕ := (i : ℕ) / 2
      let m : Fin (d + 1) → Fin (2 * d + 1) :=
        fun r => ⟨if r.1 < 2 * p then r.1 else r.1 + 2, by split_ifs <;> omega⟩
      refine ⟨m, ?_, ?_, ?_⟩
      · intro a b hab
        have hab' : a.1 < b.1 := hab
        change (m a).1 < (m b).1
        dsimp only [m]
        split_ifs <;> omega
      · intro r hr
        have hval := congr_arg Fin.val hr
        dsimp only [m] at hval
        split_ifs at hval <;> omega
      · intro r
        dsimp only [ε, m]
        split_ifs with hlt
        · rfl
        · rw [pow_add]; ring
  obtain ⟨m, hm_mono, hm_ne, hm_sign⟩ := hm_exists
  have ht_mono : StrictMono (fun r : Fin (d + 1) => ((m r : ℕ) : ℝ)) := by
    intro a b hab
    exact Nat.cast_lt.2 (hm_mono hab)
  obtain ⟨α, hα_pos, hα_sum⟩ := momentVec_alternating_dep ht_mono
  let c : Fin (2 * d + 1) → ℝ := fun k => ∑ r : Fin (d + 1), if m r = k then α r else 0
  have hci : c i = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [if_neg (hm_ne r)]
  refine ⟨c, ?_, ?_, ?_⟩
  · intro k _
    exact Finset.sum_nonneg fun r _ => by split_ifs <;> [exact le_of_lt (hα_pos r); exact le_refl 0]
  · let r₀ : Fin (d + 1) := ⟨0, by omega⟩
    refine ⟨m r₀, Finset.mem_erase.2 ⟨hm_ne r₀, Finset.mem_univ _⟩, ?_⟩
    have hcm0 : c (m r₀) = α r₀ := by
      dsimp only [c]
      refine (Finset.sum_eq_single r₀ (fun r _ hr => ?_) (fun h => (h (Finset.mem_univ r₀)).elim)).trans ?_
      · rw [if_neg (fun heq => hr (hm_mono.injective heq))]
      · rw [if_pos rfl]
    rw [hcm0]
    exact hα_pos r₀
  · have htot : ∑ k : Fin (2 * d + 1), c k • (ε k • g_base d k) = 0 := by
      simp only [c, Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      convert hα_sum using 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hm_sign r]
      rfl
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hci, zero_smul, zero_add] at htot
    exact htot

/-! ### Module B: Choosing Vectors Avoiding Finitely Many Proper Subspaces -/

lemma linearIndependent_of_erase_of_not_mem_span {ι : Type*} [DecidableEq ι] {d : ℕ}
    {v : ι → (Fin d → ℝ)} {D : Finset ι} {k₀ : ι} (hk₀ : k₀ ∈ D)
    (hli : LinearIndependent ℝ (fun k : D.erase k₀ => v k))
    (hnot : v k₀ ∉ Submodule.span ℝ (v '' (D.erase k₀ : Set ι))) :
    LinearIndependent ℝ (fun k : D => v k) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let c_ext : ι → ℝ := fun k => if hk : k ∈ D then c ⟨k, hk⟩ else 0
  have hsum_D : ∑ k ∈ D, c_ext k • v k = 0 := by
    rw [← Finset.sum_attach D (fun k => c_ext k • v k)]
    convert hc using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [c_ext, k.2]
  rw [← Finset.add_sum_erase _ _ hk₀] at hsum_D
  have hc_k0_eq : c_ext k₀ = c ⟨k₀, hk₀⟩ := by simp [c_ext, hk₀]
  rw [hc_k0_eq] at hsum_D
  have hc0 : c ⟨k₀, hk₀⟩ = 0 := by
    by_contra hne
    have hvk0 : v k₀ = (-(c ⟨k₀, hk₀⟩)⁻¹) • ∑ k ∈ D.erase k₀, c_ext k • v k := by
      have h1 : c ⟨k₀, hk₀⟩ • v k₀ = - ∑ k ∈ D.erase k₀, c_ext k • v k :=
        eq_neg_of_add_eq_zero_left hsum_D
      calc
        v k₀ = (c ⟨k₀, hk₀⟩)⁻¹ • (c ⟨k₀, hk₀⟩ • v k₀) := (inv_smul_smul₀ hne (v k₀)).symm
        _ = (c ⟨k₀, hk₀⟩)⁻¹ • (- ∑ k ∈ D.erase k₀, c_ext k • v k) := by rw [h1]
        _ = (-(c ⟨k₀, hk₀⟩)⁻¹) • ∑ k ∈ D.erase k₀, c_ext k • v k := by rw [smul_neg, neg_smul]
    have hmem : v k₀ ∈ Submodule.span ℝ (v '' (D.erase k₀ : Set ι)) := by
      rw [hvk0]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k hk => ?_)
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    exact hnot hmem
  rw [hc0, zero_smul, zero_add] at hsum_D
  have hsum_erase : ∑ k : D.erase k₀, c ⟨k.1, Finset.mem_of_mem_erase k.2⟩ • v k.1 = 0 := by
    rw [Finset.univ_eq_attach, ← hsum_D]
    rw [← Finset.sum_attach (D.erase k₀) (fun k => c_ext k • v k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [c_ext, Finset.mem_of_mem_erase k.2]
  have hz := Fintype.linearIndependent_iff.1 hli
    (fun k : D.erase k₀ => c ⟨k.1, Finset.mem_of_mem_erase k.2⟩) hsum_erase
  intro x
  by_cases hx : x.1 = k₀
  · have hxeq : x = ⟨k₀, hk₀⟩ := Subtype.ext hx
    rw [hxeq, hc0]
  · exact hz ⟨x.1, Finset.mem_erase.2 ⟨hx, x.2⟩⟩

lemma subset_li_of_genPos {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ}
    (hcard_ge : d ≤ Fintype.card α) {v : α → (Fin d → ℝ)}
    (hv : ∀ D : Finset α, D.card = d → LinearIndependent ℝ (fun k : D => v k))
    {E : Finset α} (hE : E.card ≤ d) :
    LinearIndependent ℝ (fun k : E => v k) := by
  have hcompl : d - E.card ≤ (Finset.univ \ E).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  obtain ⟨F, hF_sub, hF_card⟩ := Finset.exists_subset_card_eq hcompl
  let D := E ∪ F
  have hED : E ⊆ D := Finset.subset_union_left
  have hD_card : D.card = d := by
    have hdisj : Disjoint E F :=
      Finset.disjoint_left.2 fun x hxE hxF => (Finset.mem_sdiff.1 (hF_sub hxF)).2 hxE
    rw [Finset.card_union_of_disjoint hdisj, hF_card]
    omega
  exact (hv D hD_card).comp (fun k : E => ⟨k.1, hED k.2⟩)
    (fun a b hab => Subtype.ext (Subtype.mk.inj hab))

lemma finset_abs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [abs_add_le (f a) (∑ i ∈ s, f i)]

lemma exists_bound_momentVec_dot_ne_zero {d : ℕ} {n : Fin d → ℝ} (hn : n ≠ 0) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ t : ℝ, R ≤ t → momentVec d t ⬝ᵥ n ≠ 0 := by
  let supp : Finset (Fin d) := Finset.univ.filter (fun j => n j ≠ 0)
  have hsupp_ne : supp.Nonempty := by
    have ⟨j₀, hj₀⟩ : ∃ j₀, n j₀ ≠ 0 := by
      by_contra hall
      exact hn (funext fun j => Classical.not_not.1 fun hnj => hall ⟨j, hnj⟩)
    exact ⟨j₀, Finset.mem_filter.2 ⟨Finset.mem_univ j₀, hj₀⟩⟩
  let j_max : Fin d := supp.max' hsupp_ne
  have hn_max : n j_max ≠ 0 := (Finset.mem_filter.1 (Finset.max'_mem supp hsupp_ne)).2
  have habs_pos : 0 < |n j_max| := abs_pos.2 hn_max
  have h_gt_zero : ∀ j : Fin d, j_max < j → n j = 0 := by
    intro j hj
    by_contra hnj
    have hj_mem : j ∈ supp := Finset.mem_filter.2 ⟨Finset.mem_univ j, hnj⟩
    exact not_le_of_gt hj (Finset.le_max' supp j hj_mem)
  let S_abs : ℝ := ∑ j : Fin d, |n j|
  have hS_nn : 0 ≤ S_abs := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let R : ℝ := 1 + S_abs / |n j_max|
  have hR_ge1 : 1 ≤ R := by
    dsimp only [R]
    have : 0 ≤ S_abs / |n j_max| := div_nonneg hS_nn (le_of_lt habs_pos)
    linarith
  refine ⟨R, hR_ge1, ?_⟩
  intro t ht hdot0
  have ht_ge1 : 1 ≤ t := le_trans hR_ge1 ht
  have ht_pos : 0 < t := by linarith
  let L : Finset (Fin d) := Finset.univ.filter (fun j => j < j_max)
  have hsplit : momentVec d t ⬝ᵥ n =
      t ^ (j_max : ℕ) * n j_max + ∑ j ∈ L, t ^ (j : ℕ) * n j := by
    simp only [dotProduct, momentVec]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j_max)]
    congr 1
    symm
    refine Finset.sum_subset (fun j hj => Finset.mem_erase.2 ⟨ne_of_lt (Finset.mem_filter.1 hj).2, Finset.mem_univ j⟩) ?_
    intro j hj_er hj_notL
    have hne : j ≠ j_max := (Finset.mem_erase.1 hj_er).1
    have hnotlt : ¬ j < j_max := fun hlt => hj_notL (Finset.mem_filter.2 ⟨Finset.mem_univ j, hlt⟩)
    have hgt : j_max < j := lt_of_le_of_ne (not_lt.1 hnotlt) hne.symm
    rw [h_gt_zero j hgt, mul_zero]
  rw [hsplit] at hdot0
  by_cases hjm0 : (j_max : ℕ) = 0
  · have hL_empty : L = ∅ := by
      ext j
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hjlt
        have : (j : ℕ) < (j_max : ℕ) := hjlt
        omega
      · intro hmem
        cases hmem
    rw [hL_empty, hjm0, pow_zero, one_mul, Finset.sum_empty, add_zero] at hdot0
    exact hn_max hdot0
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hjm0
    let rem : ℝ := ∑ j ∈ L, t ^ (j : ℕ) * n j
    have hrem_bound : |rem| ≤ t ^ m * S_abs := by
      calc
        |rem| ≤ ∑ j ∈ L, |t ^ (j : ℕ) * n j| := finset_abs_sum_le L _
        _ = ∑ j ∈ L, t ^ (j : ℕ) * |n j| := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt ht_pos) _)]
        _ ≤ ∑ j ∈ L, t ^ m * |n j| := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjlt : (j : ℕ) < m + 1 := by
                have : (j : ℕ) < (j_max : ℕ) := (Finset.mem_filter.1 hj).2
                omega
              have hjle : (j : ℕ) ≤ m := by omega
              exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht_ge1 hjle) (abs_nonneg _)
        _ = t ^ m * ∑ j ∈ L, |n j| := (Finset.mul_sum _ _ _).symm
        _ ≤ t ^ m * S_abs := by
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (le_of_lt ht_pos) m)
              exact Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
    have hS_lt : S_abs < t * |n j_max| := by
      have h1 : 1 + S_abs / |n j_max| ≤ t := ht
      have h2 : |n j_max| * (1 + S_abs / |n j_max|) ≤ |n j_max| * t :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt habs_pos)
      have h3 : |n j_max| * (S_abs / |n j_max|) = S_abs := mul_div_cancel₀ S_abs (ne_of_gt habs_pos)
      linarith
    have hlead_gt : |rem| < |t ^ (j_max : ℕ) * n j_max| := by
      have htm_pos : 0 < t ^ m := pow_pos ht_pos m
      have h1 : t ^ m * S_abs < t ^ m * (t * |n j_max|) := mul_lt_mul_of_pos_left hS_lt htm_pos
      have h2 : |t ^ (j_max : ℕ) * n j_max| = t ^ m * (t * |n j_max|) := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt ht_pos) _), hm, pow_succ]
        ring
      linarith
    have heq_abs : |t ^ (j_max : ℕ) * n j_max| = |rem| := by
      have hneg : t ^ (j_max : ℕ) * n j_max = -rem := eq_neg_of_add_eq_zero_left hdot0
      rw [hneg, abs_neg]
    linarith

lemma exists_vec_avoiding_spans {d M : ℕ} (hd : 2 ≤ d) (pool : Fin M → (Fin d → ℝ)) :
    ∃ v : Fin d → ℝ, ∀ H : Finset (Fin M), H.card ≤ d - 1 →
      v ∉ Submodule.span ℝ (pool '' (H : Set (Fin M))) := by
  have hex_R : ∀ H : Finset (Fin M), ∃ R : ℝ, 1 ≤ R ∧
      (H.card ≤ d - 1 → ∀ t : ℝ, R ≤ t → momentVec d t ∉ Submodule.span ℝ (pool '' (H : Set (Fin M)))) := by
    intro H
    by_cases hH : H.card ≤ d - 1
    · let eH : Fin H.card ≃ H := H.equivFin.symm
      let B_H : Matrix (Fin d) (Fin d) ℝ :=
        Matrix.of fun (r : Fin d) (col : Fin d) =>
          if hr : r.1 < H.card then pool (eH ⟨r.1, hr⟩).1 col else 0
      let r_last : Fin d := ⟨d - 1, by omega⟩
      have hdet0 : B_H.det = 0 := by
        refine Matrix.det_eq_zero_of_row_eq_zero r_last fun col => ?_
        have hnotlt : ¬ r_last.1 < H.card := by dsimp [r_last]; omega
        simp [B_H, hnotlt]
      obtain ⟨n, hn_ne, hn_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
      have horth : ∀ k ∈ H, pool k ⬝ᵥ n = 0 := by
        intro k hk
        let idx : Fin H.card := eH.symm ⟨k, hk⟩
        let r : Fin d := ⟨idx.1, by omega⟩
        have hrow := congr_fun hn_mul r
        have hr_lt : r.1 < H.card := idx.2
        have heq_k : (eH ⟨r.1, hr_lt⟩).1 = k := by
          have : (⟨r.1, hr_lt⟩ : Fin H.card) = idx := Fin.ext rfl
          rw [this]
          simp [idx]
        simpa [Matrix.mulVec, dotProduct, B_H, hr_lt, heq_k] using hrow
      obtain ⟨R, hR1, hR_dot⟩ := exists_bound_momentVec_dot_ne_zero hn_ne
      refine ⟨R, hR1, fun _ t ht hmem => ?_⟩
      have hspan_orth : ∀ z ∈ Submodule.span ℝ (pool '' (H : Set (Fin M))), z ⬝ᵥ n = 0 := by
        intro z hz
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨k, hk, rfl⟩
          exact horth k hk
        · simp
        · intro a b _ _ ha hb
          simp [add_dotProduct, ha, hb]
        · intro c a _ ha
          simp [smul_dotProduct, ha]
      exact hR_dot t ht (hspan_orth _ hmem)
    · exact ⟨1, le_refl 1, fun h => (hH h).elim⟩
  choose R hR1 hR_avoid using hex_R
  let T : ℝ := 1 + ∑ H : Finset (Fin M), R H
  refine ⟨momentVec d T, fun H hH => hR_avoid H hH T ?_⟩
  have hle : R H ≤ ∑ H' : Finset (Fin M), R H' :=
    Finset.single_le_sum (fun H' _ => by linarith [hR1 H']) (Finset.mem_univ H)
  dsimp only [T]
  linarith

def JointGenPos (d n m : ℕ) (u : Fin n → (Fin d → ℝ)) (h : Fin m → (Fin d → ℝ)) : Prop :=
  ∀ D : Finset (Fin n ⊕ Fin m), D.card = d →
    LinearIndependent ℝ (fun k : D => Sum.elim u h k)

lemma exists_intermediate_genPos {d : ℕ} (hd : 2 ≤ d)
    (u₁ u₂ : Fin (2 * d + 1) → (Fin d → ℝ))
    (hu₁ : GenPosVec d (2 * d + 1) u₁)
    (hu₂ : GenPosVec d (2 * d + 1) u₂) :
    ∃ h : Fin (2 * d + 1) → (Fin d → ℝ),
      JointGenPos d (2 * d + 1) (2 * d + 1) u₁ h ∧
      JointGenPos d (2 * d + 1) (2 * d + 1) u₂ h := by
  have step : ∀ m : ℕ, ∃ h : Fin m → (Fin d → ℝ),
      JointGenPos d (2 * d + 1) m u₁ h ∧ JointGenPos d (2 * d + 1) m u₂ h := by
    intro m
    induction m with
    | zero =>
      have base_joint : ∀ (u : Fin (2 * d + 1) → (Fin d → ℝ)),
          GenPosVec d (2 * d + 1) u → JointGenPos d (2 * d + 1) 0 u Fin.elim0 := by
        intro u hu D hD
        let proj : Fin (2 * d + 1) ⊕ Fin 0 → Fin (2 * d + 1) :=
          fun x => match x with | Sum.inl k => k | Sum.inr z => Fin.elim0 z
        have hbij : ∀ x : Fin (2 * d + 1) ⊕ Fin 0, Sum.inl (proj x) = x := by
          intro x
          rcases x with k | z
          · rfl
          · exact Fin.elim0 z
        have hinj : Function.Injective proj := by
          intro a b hab
          have := congr_arg (Sum.inl (β := Fin 0)) hab
          rwa [hbij a, hbij b] at this
        let D' : Finset (Fin (2 * d + 1)) := D.image proj
        have hD'_card : D'.card = d := by
          rw [Finset.card_image_of_injective D hinj, hD]
        have hli := hu D' hD'_card
        have hcomp := hli.comp
          (fun x : D => ⟨proj x.1, Finset.mem_image_of_mem _ x.2⟩)
          (fun a b hab => Subtype.ext (hinj (Subtype.mk.inj hab)))
        convert hcomp using 1
        ext x j
        rcases x with ⟨k | z, hx⟩
        · rfl
        · exact Fin.elim0 z
      exact ⟨Fin.elim0, base_joint u₁ hu₁, base_joint u₂ hu₂⟩
    | succ m ih =>
      obtain ⟨h_prev, hj₁, hj₂⟩ := ih
      let ePool : ((Fin (2 * d + 1) ⊕ Fin (2 * d + 1)) ⊕ Fin m) ≃ Fin ((2 * d + 1 + (2 * d + 1)) + m) :=
        (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
      let pool : Fin ((2 * d + 1 + (2 * d + 1)) + m) → (Fin d → ℝ) :=
        fun idx => match ePool.symm idx with
          | Sum.inl (Sum.inl k) => u₁ k
          | Sum.inl (Sum.inr k) => u₂ k
          | Sum.inr r => h_prev r
      obtain ⟨v_new, hv_avoid⟩ := exists_vec_avoiding_spans hd pool
      let h_next : Fin (m + 1) → (Fin d → ℝ) := Fin.snoc h_prev v_new
      have extend_joint : ∀ (u : Fin (2 * d + 1) → (Fin d → ℝ))
          (emb_u : Fin (2 * d + 1) → Fin (2 * d + 1) ⊕ Fin (2 * d + 1)),
          (∀ k, (match emb_u k with | Sum.inl a => u₁ a | Sum.inr b => u₂ b) = u k) →
          Function.Injective emb_u →
          JointGenPos d (2 * d + 1) m u h_prev →
          JointGenPos d (2 * d + 1) (m + 1) u h_next := by
        intro u emb_u hemb_eq hemb_inj hj_prev D hD
        let x_last : Fin (2 * d + 1) ⊕ Fin (m + 1) := Sum.inr (Fin.last m)
        let liftPrev : Fin (2 * d + 1) ⊕ Fin m → Fin (2 * d + 1) ⊕ Fin (m + 1) :=
          Sum.map id Fin.castSucc
        have hlift_inj : Function.Injective liftPrev :=
          Sum.map_injective.2 ⟨Function.injective_id, Fin.castSucc_injective m⟩
        have hlift_val : ∀ z : Fin (2 * d + 1) ⊕ Fin m,
            Sum.elim u h_next (liftPrev z) = Sum.elim u h_prev z := by
          rintro (k | r)
          · rfl
          · simp [liftPrev, h_next, Fin.snoc_castSucc]
        have hsub_prev : ∀ E : Finset (Fin (2 * d + 1) ⊕ Fin (m + 1)),
            x_last ∉ E → E.card ≤ d →
            LinearIndependent ℝ (fun k : E => Sum.elim u h_next k) := by
          intro E hx_not hE_le
          let unlift : {x // x ∈ E} → Fin (2 * d + 1) ⊕ Fin m := fun ⟨x, hx⟩ =>
            match x with
            | Sum.inl k => Sum.inl k
            | Sum.inr r =>
              Sum.inr (r.castPred (fun hlast => hx_not (by simpa [x_last, hlast] using hx)))
          have hunlift_eq : ∀ z : {x // x ∈ E}, liftPrev (unlift z) = z.1 := by
            rintro ⟨k | r, hx⟩
            · rfl
            · simp [unlift, liftPrev]
          have hunlift_inj : Function.Injective unlift := by
            intro a b hab
            have := congr_arg liftPrev hab
            rw [hunlift_eq a, hunlift_eq b] at this
            exact Subtype.ext this
          let E' : Finset (Fin (2 * d + 1) ⊕ Fin m) := Finset.univ.image unlift
          have hE'_le : E'.card ≤ d := by
            calc
              E'.card ≤ (Finset.univ : Finset {x // x ∈ E}).card := Finset.card_image_le
              _ = E.card := by simp
              _ ≤ d := hE_le
          have hcard_tot : d ≤ Fintype.card (Fin (2 * d + 1) ⊕ Fin m) := by
            simp only [Fintype.card_sum, Fintype.card_fin]
            omega
          have hli_E' := subset_li_of_genPos hcard_tot hj_prev hE'_le
          have hcomp := hli_E'.comp
            (fun z : E => ⟨unlift z, Finset.mem_image_of_mem _ (Finset.mem_univ z)⟩)
            (fun a b hab => hunlift_inj (Subtype.mk.inj hab))
          convert hcomp using 1
          ext z j
          have h1 := hlift_val (unlift z)
          rw [hunlift_eq z] at h1
          exact congr_fun h1 j
        by_cases hxD : x_last ∈ D
        · have herase_not : x_last ∉ D.erase x_last := fun h => (Finset.mem_erase.1 h).1 rfl
          have herase_card : (D.erase x_last).card = d - 1 := by
            rw [Finset.card_erase_of_mem hxD, hD]
          have hli_er := hsub_prev (D.erase x_last) herase_not (by omega)
          refine linearIndependent_of_erase_of_not_mem_span hxD hli_er ?_
          have hv_eq : Sum.elim u h_next x_last = v_new := by
            simp [x_last, h_next, Fin.snoc_last]
          rw [hv_eq]
          let toPool : {x // x ∈ D.erase x_last} → Fin ((2 * d + 1 + (2 * d + 1)) + m) :=
            fun ⟨x, hx⟩ => match x with
              | Sum.inl k => ePool (Sum.inl (emb_u k))
              | Sum.inr r => ePool (Sum.inr (r.castPred (fun hlast =>
                  herase_not (by subst hlast; exact hx))))
          have htoPool_val : ∀ z : {x // x ∈ D.erase x_last},
              pool (toPool z) = Sum.elim u h_next z.1 := by
            rintro ⟨k | r, hx⟩
            · simp only [toPool, pool, Equiv.symm_apply_apply, Sum.elim_inl]
              have hk_eq := hemb_eq k
              rcases h : emb_u k with a | b <;> simpa [h] using hk_eq
            · simp only [toPool, pool, Equiv.symm_apply_apply, h_next, Sum.elim_inr]
              have hr_ne : r ≠ Fin.last m := fun hlast => herase_not (by subst hlast; exact hx)
              conv_rhs => rw [← Fin.castSucc_castPred r hr_ne, Fin.snoc_castSucc]
          let H : Finset (Fin ((2 * d + 1 + (2 * d + 1)) + m)) := Finset.univ.image toPool
          have hH_le : H.card ≤ d - 1 := by
            calc
              H.card ≤ (Finset.univ : Finset {x // x ∈ D.erase x_last}).card := Finset.card_image_le
              _ = (D.erase x_last).card := by simp
              _ = d - 1 := herase_card
          intro hmem_span
          apply hv_avoid H hH_le
          refine Submodule.span_mono ?_ hmem_span
          rintro _ ⟨x, hx, rfl⟩
          let z : {y // y ∈ D.erase x_last} := ⟨x, hx⟩
          exact ⟨toPool z, Finset.mem_image_of_mem _ (Finset.mem_univ z), htoPool_val z⟩
        · exact hsub_prev D hxD (le_of_eq hD)
      refine ⟨h_next, ?_, ?_⟩
      · exact extend_joint u₁ Sum.inl (fun _ => rfl) Sum.inl_injective hj₁
      · exact extend_joint u₂ Sum.inr (fun _ => rfl) Sum.inr_injective hj₂
  exact step (2 * d + 1)

/-! ### Module C: Single-Vector Homotopy Step (`gale_step`) -/

lemma exists_basis_subset_of_span_eq_top {ι : Type*} [DecidableEq ι] {d : ℕ}
    (v : ι → (Fin d → ℝ)) (S : Finset ι)
    (hspan : Submodule.span ℝ (v '' (S : Set ι)) = ⊤) :
    ∃ B ⊆ S, B.card = d ∧ LinearIndependent ℝ (fun k : B => v k) := by
  suffices ∀ n : ℕ, ∀ S : Finset ι, S.card = n →
      Submodule.span ℝ (v '' (S : Set ι)) = ⊤ →
      ∃ B ⊆ S, B.card = d ∧ LinearIndependent ℝ (fun k : B => v k) from
    this S.card S rfl hspan
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hScard hSspan
    by_cases hli : LinearIndependent ℝ (fun k : S => v k)
    · have hrange : Set.range (fun k : S => v k) = v '' (S : Set ι) := by
        ext z; simp
      have htop : ⊤ ≤ Submodule.span ℝ (Set.range (fun k : S => v k)) := by
        rw [hrange, hSspan]
      let BS : Module.Basis S ℝ (Fin d → ℝ) := Module.Basis.mk hli htop
      have hcard_eq : d = S.card := by
        have hfr := Module.finrank_eq_card_basis BS
        simpa using hfr
      exact ⟨S, Finset.Subset.refl S, hcard_eq.symm, hli⟩
    · have hdep : ∃ (g : S → ℝ) (k₀ : S), ∑ k : S, g k • v k.1 = 0 ∧ g k₀ ≠ 0 := by
        by_contra hall
        apply hli
        rw [Fintype.linearIndependent_iff]
        intro g hg k₀
        by_contra hgk0
        exact hall ⟨g, k₀, hg, hgk0⟩
      rcases hdep with ⟨g, k₀, hg_sum, hgk0⟩
      let S' : Finset ι := S.erase k₀.1
      have hS'_lt : S'.card < n := by
        rw [← hScard]
        exact Finset.card_erase_lt_of_mem k₀.2
      let g_ext : ι → ℝ := fun k => if hk : k ∈ S then g ⟨k, hk⟩ else 0
      have hsum_S : ∑ k ∈ S, g_ext k • v k = 0 := by
        rw [← Finset.sum_attach S (fun k => g_ext k • v k)]
        convert hg_sum using 1
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [g_ext, k.2]
      rw [← Finset.add_sum_erase _ _ k₀.2] at hsum_S
      have hgk0_eq : g_ext k₀.1 = g k₀ := by simp [g_ext, k₀.2]
      rw [hgk0_eq] at hsum_S
      have hvk0_mem : v k₀.1 ∈ Submodule.span ℝ (v '' (S' : Set ι)) := by
        have hvk0 : v k₀.1 = (-(g k₀)⁻¹) • ∑ k ∈ S', g_ext k • v k := by
          have h1 : g k₀ • v k₀.1 = - ∑ k ∈ S', g_ext k • v k :=
            eq_neg_of_add_eq_zero_left hsum_S
          calc
            v k₀.1 = (g k₀)⁻¹ • (g k₀ • v k₀.1) := (inv_smul_smul₀ hgk0 (v k₀.1)).symm
            _ = (g k₀)⁻¹ • (- ∑ k ∈ S', g_ext k • v k) := by rw [h1]
            _ = (-(g k₀)⁻¹) • ∑ k ∈ S', g_ext k • v k := by rw [smul_neg, neg_smul]
        rw [hvk0]
        refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k hk => ?_)
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
      have hS'_span : Submodule.span ℝ (v '' (S' : Set ι)) = ⊤ := by
        apply top_unique
        rw [← hSspan]
        refine Submodule.span_le.2 ?_
        rintro _ ⟨k, hkS, rfl⟩
        by_cases hk : k = k₀.1
        · subst hk; exact hvk0_mem
        · exact Submodule.subset_span ⟨k, Finset.mem_erase.2 ⟨hk, hkS⟩, rfl⟩
      obtain ⟨B, hBS', hBcard, hBli⟩ := ih S'.card hS'_lt S' rfl hS'_span
      exact ⟨B, hBS'.trans (Finset.erase_subset _ _), hBcard, hBli⟩

def galePath {d : ℕ} (v₀ y : Fin d → ℝ) (rest : Fin (2 * d) → (Fin d → ℝ)) (t : ℝ) :
    Fin (2 * d + 1) → (Fin d → ℝ) :=
  Fin.cons ((1 - t) • v₀ + t • y) rest

lemma continuous_galePath {d : ℕ} (v₀ y : Fin d → ℝ) (rest : Fin (2 * d) → (Fin d → ℝ))
    (m : Fin (2 * d + 1)) :
    Continuous (fun t : ℝ => galePath v₀ y rest t m) := by
  refine Fin.cases ?_ ?_ m
  · simp only [galePath, Fin.cons_zero]
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  · intro r
    simp only [galePath, Fin.cons_succ]
    exact continuous_const

def WeaklyGale {d : ℕ} (g : Fin (2 * d + 1) → (Fin d → ℝ)) : Prop :=
  ∃ ε : Fin (2 * d + 1) → ℝ,
    (∀ k, ε k = 1 ∨ ε k = -1) ∧
    ∀ i : Fin (2 * d + 1), ∃ c : Fin (2 * d + 1) → ℝ,
      c i = 0 ∧ (∀ m, 0 ≤ c m) ∧ (∑ m, c m = 1) ∧
      ∑ m, c m • (ε m • g m) = 0

lemma weaklyGale_iff_galeReorientable {d : ℕ} (g : Fin (2 * d + 1) → (Fin d → ℝ)) :
    WeaklyGale g ↔ GaleReorientable d g := by
  constructor
  · rintro ⟨ε, hε, hrel⟩
    refine ⟨ε, hε, fun i => ?_⟩
    obtain ⟨c, hci, hc_nn, hc_sum1, hc_vec⟩ := hrel i
    refine ⟨c, fun k _ => hc_nn k, ?_, ?_⟩
    · by_contra hno
      have hall0 : ∀ k ∈ Finset.univ.erase i, c k = 0 := by
        intro k hk
        have hnotpos : ¬ 0 < c k := fun hp => hno ⟨k, hk, hp⟩
        exact le_antisymm (not_lt.1 hnotpos) (hc_nn k)
      have htot0 : ∑ m : Fin (2 * d + 1), c m = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hci, zero_add]
        exact Finset.sum_eq_zero hall0
      linarith
    · rw [← hc_vec, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hci, zero_smul, zero_add]
  · rintro ⟨ε, hε, hrel⟩
    refine ⟨ε, hε, fun i => ?_⟩
    obtain ⟨c₀, hc₀_nn, ⟨k₀, hk₀_er, hk₀_pos⟩, hc₀_vec⟩ := hrel i
    let c₁ : Fin (2 * d + 1) → ℝ := fun m => if m = i then 0 else c₀ m
    have hc₁_nn : ∀ m, 0 ≤ c₁ m := by
      intro m
      dsimp only [c₁]
      split_ifs with hm
      · exact le_refl 0
      · exact hc₀_nn m (Finset.mem_erase.2 ⟨hm, Finset.mem_univ m⟩)
    let S_tot : ℝ := ∑ m : Fin (2 * d + 1), c₁ m
    have hS_pos : 0 < S_tot := by
      have hk₀_ne : k₀ ≠ i := (Finset.mem_erase.1 hk₀_er).1
      have hc₁_k0 : 0 < c₁ k₀ := by dsimp [c₁]; rw [if_neg hk₀_ne]; exact hk₀_pos
      have hle : c₁ k₀ ≤ S_tot := Finset.single_le_sum (fun m _ => hc₁_nn m) (Finset.mem_univ k₀)
      linarith
    let c : Fin (2 * d + 1) → ℝ := fun m => c₁ m / S_tot
    refine ⟨c, ?_, ?_, ?_, ?_⟩
    · simp [c, c₁]
    · intro m; exact div_nonneg (hc₁_nn m) (le_of_lt hS_pos)
    · dsimp only [c]
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt hS_pos)
    · have hc₁_sum : ∑ m : Fin (2 * d + 1), c₁ m • (ε m • g m) = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hi0 : c₁ i • (ε i • g i) = 0 := by simp [c₁]
        rw [hi0, zero_add]
        convert hc₀_vec using 1
        refine Finset.sum_congr rfl fun m hm => ?_
        simp [c₁, (Finset.mem_erase.1 hm).1]
      have : ∑ m : Fin (2 * d + 1), c m • (ε m • g m) =
          S_tot⁻¹ • ∑ m : Fin (2 * d + 1), c₁ m • (ε m • g m) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        dsimp only [c]
        rw [div_eq_inv_mul, mul_smul]
      rw [this, hc₁_sum, smul_zero]

lemma isCompact_weaklyGale_Icc {d : ℕ} (v₀ y : Fin d → ℝ) (rest : Fin (2 * d) → (Fin d → ℝ)) :
    IsCompact { t ∈ Set.Icc (0 : ℝ) 1 | WeaklyGale (galePath v₀ y rest t) } := by
  let Signs : Finset (Fin (2 * d + 1) → ℝ) :=
    Fintype.piFinset (fun _ : Fin (2 * d + 1) => ({1, -1} : Finset ℝ))
  have hSigns : ∀ ε : Fin (2 * d + 1) → ℝ, ε ∈ Signs ↔ ∀ k, ε k = 1 ∨ ε k = -1 := by
    intro ε
    simp [Signs, Fintype.mem_piFinset]
  let Box : Set (ℝ × (Fin (2 * d + 1) → ℝ)) :=
    Set.Icc (0 : ℝ) 1 ×ˢ Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
  have hBox_comp : IsCompact Box :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  let K_pair (ε : Fin (2 * d + 1) → ℝ) (i : Fin (2 * d + 1)) :
      Set (ℝ × (Fin (2 * d + 1) → ℝ)) :=
    Box ∩ ({ tc | tc.2 i = 0 } ∩ ({ tc | ∑ m, tc.2 m = 1 } ∩
      { tc | ∑ m, tc.2 m • (ε m • galePath v₀ y rest tc.1 m) = 0 }))
  have hK_closed_proj : ∀ (ε : Fin (2 * d + 1) → ℝ) (i : Fin (2 * d + 1)),
      IsClosed (Prod.fst '' K_pair ε i) := by
    intro ε i
    have hcl1 : IsClosed { tc : ℝ × (Fin (2 * d + 1) → ℝ) | tc.2 i = 0 } :=
      isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const
    have hcl2 : IsClosed { tc : ℝ × (Fin (2 * d + 1) → ℝ) | ∑ m, tc.2 m = 1 } :=
      isClosed_eq (continuous_finsetSum _ fun m _ => (continuous_apply m).comp continuous_snd)
        continuous_const
    have hcl3 : IsClosed { tc : ℝ × (Fin (2 * d + 1) → ℝ) |
        ∑ m, tc.2 m • (ε m • galePath v₀ y rest tc.1 m) = 0 } := by
      refine isClosed_eq ?_ continuous_const
      refine continuous_finsetSum _ fun m _ => ?_
      have hpath : Continuous (fun tc : ℝ × (Fin (2 * d + 1) → ℝ) =>
          ε m • galePath v₀ y rest tc.1 m) :=
        (continuous_const : Continuous fun _ : ℝ × (Fin (2 * d + 1) → ℝ) => ε m).smul
          ((continuous_galePath v₀ y rest m).comp continuous_fst)
      exact ((continuous_apply m).comp continuous_snd).smul hpath
    have hcomp : IsCompact (K_pair ε i) :=
      hBox_comp.inter_right (hcl1.inter (hcl2.inter hcl3))
    exact (hcomp.image continuous_fst).isClosed
  let T_set : Set ℝ :=
    ⋃ ε ∈ (Signs : Set (Fin (2 * d + 1) → ℝ)),
      (Set.Icc (0 : ℝ) 1 ∩ ⋂ i : Fin (2 * d + 1), Prod.fst '' K_pair ε i)
  have hT_closed : IsClosed T_set := by
    refine Signs.finite_toSet.isClosed_biUnion fun ε _ => ?_
    exact isClosed_Icc.inter (isClosed_iInter fun i => hK_closed_proj ε i)
  have hT_eq : { t ∈ Set.Icc (0 : ℝ) 1 | WeaklyGale (galePath v₀ y rest t) } = T_set := by
    ext t
    simp only [Set.mem_sep_iff, T_set, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_coe, hSigns]
    constructor
    · rintro ⟨htIcc, ε, hε, hrel⟩
      refine ⟨ε, hε, htIcc, fun i => ?_⟩
      obtain ⟨c, hci, hc_nn, hc_sum1, hc_vec⟩ := hrel i
      refine ⟨(t, c), ⟨⟨htIcc, fun m _ => ⟨hc_nn m, ?_⟩⟩, hci, hc_sum1, hc_vec⟩, rfl⟩
      rw [← hc_sum1]
      exact Finset.single_le_sum (fun m' _ => hc_nn m') (Finset.mem_univ m)
    · rintro ⟨ε, hε, htIcc, hall⟩
      refine ⟨htIcc, ε, hε, fun i => ?_⟩
      rcases hall i with ⟨⟨t', c⟩, ⟨⟨_, hcIcc⟩, hci, hc_sum1, hc_vec⟩, hfst⟩
      dsimp only at hfst hci hc_sum1 hc_vec
      subst hfst
      exact ⟨c, hci, fun m => (hcIcc m (Set.mem_univ m)).1, hc_sum1, hc_vec⟩
  rw [hT_eq]
  refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset hT_closed ?_
  rintro t ht
  simp only [T_set, Set.mem_iUnion, Set.mem_inter_iff] at ht
  rcases ht with ⟨_, _, htIcc, _⟩
  exact htIcc

lemma gale_step_case_all_span_top {d : ℕ} (hd : 2 ≤ d)
    (v₀ y : Fin d → ℝ) (rest : Fin (2 * d) → (Fin d → ℝ))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (ht₀_lt : t₀ < 1)
    (ε : Fin (2 * d + 1) → ℝ) (hε : ∀ k, ε k = 1 ∨ ε k = -1)
    (c_fam : Fin (2 * d + 1) → Fin (2 * d + 1) → ℝ)
    (hci : ∀ i, c_fam i i = 0)
    (hc_nn : ∀ i m, 0 ≤ c_fam i m)
    (hc_vec : ∀ i, ∑ m, c_fam i m • (ε m • galePath v₀ y rest t₀ m) = 0)
    (hspan_top : ∀ i : Fin (2 * d + 1),
      Submodule.span ℝ ((fun m => ε m • galePath v₀ y rest t₀ m) ''
        (Finset.univ.filter (fun m => 0 < c_fam i m) : Set (Fin (2 * d + 1)))) = ⊤) :
    ∃ t₁ ∈ Set.Icc (0 : ℝ) 1, t₀ < t₁ ∧ WeaklyGale (galePath v₀ y rest t₁) := by
  let w : ℝ → Fin (2 * d + 1) → (Fin d → ℝ) := fun t m => ε m • galePath v₀ y rest t m
  have hcont_w : ∀ m : Fin (2 * d + 1), Continuous (fun t => w t m) :=
    fun m => (continuous_const : Continuous fun _ : ℝ => ε m).smul (continuous_galePath v₀ y rest m)
  have hev_each : ∀ i : Fin (2 * d + 1), ∀ᶠ t in nhds t₀,
      ∃ c : Fin (2 * d + 1) → ℝ,
        c i = 0 ∧ (∀ m, 0 ≤ c m) ∧ (∑ m, c m = 1) ∧ ∑ m, c m • w t m = 0 := by
    intro i
    let S_i : Finset (Fin (2 * d + 1)) := Finset.univ.filter (fun m => 0 < c_fam i m)
    obtain ⟨B, hBS, hB_card, hB_li⟩ := exists_basis_subset_of_span_eq_top (w t₀) S_i (hspan_top i)
    let eB : Fin d ≃ B := (B.equivFinOfCardEq hB_card).symm
    let M : ℝ → Matrix (Fin d) (Fin d) ℝ :=
      fun t => Matrix.of fun row col => w t (eB col).1 row
    have hcont_M : Continuous M := by
      refine continuous_matrix fun row col => ?_
      exact (continuous_apply row).comp (hcont_w (eB col).1)
    have hdet_t0 : (M t₀).det ≠ 0 := by
      intro hdet0
      obtain ⟨u, hu_ne, hu_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
      have hrel_B : ∑ k : B, u (eB.symm k) • w t₀ k.1 = 0 := by
        ext row
        have hrow := congr_fun hu_mul row
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← Equiv.sum_comp eB]
        simp only [Equiv.symm_apply_apply]
        simpa [Matrix.mulVec, dotProduct, M, mul_comm] using hrow
      have hz := Fintype.linearIndependent_iff.1 hB_li (fun k : B => u (eB.symm k)) hrel_B
      apply hu_ne
      ext col
      simpa using hz (eB col)
    let rhs : ℝ → (Fin d → ℝ) := fun t => - ∑ m ∈ S_i \ B, c_fam i m • w t m
    have hcont_rhs : Continuous rhs :=
      (continuous_finsetSum _ fun m _ =>
        (continuous_const : Continuous fun _ : ℝ => c_fam i m).smul (hcont_w m)).neg
    let cB₀ : Fin d → ℝ := fun col => c_fam i (eB col).1
    have hM_t0_eq : (M t₀).mulVec cB₀ = rhs t₀ := by
      have hS_sum : ∑ m ∈ S_i, c_fam i m • w t₀ m = 0 := by
        rw [← hc_vec i]
        refine Finset.sum_subset (Finset.subset_univ S_i) fun m _ hmS => ?_
        have hnotpos : ¬ 0 < c_fam i m := fun hp => hmS (Finset.mem_filter.2 ⟨Finset.mem_univ m, hp⟩)
        have hcz : c_fam i m = 0 := le_antisymm (not_lt.1 hnotpos) (hc_nn i m)
        simp [hcz]
      have hpart : S_i = B ∪ (S_i \ B) := (Finset.union_sdiff_of_subset hBS).symm
      have hdisj : Disjoint B (S_i \ B) := disjoint_sdiff_self_right
      rw [hpart, Finset.sum_union hdisj] at hS_sum
      have hB_sum : ∑ m ∈ B, c_fam i m • w t₀ m = rhs t₀ := eq_neg_of_add_eq_zero_left hS_sum
      ext row
      have hrow := congr_fun hB_sum row
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrow
      rw [← Finset.sum_attach B (fun m => c_fam i m * w t₀ m row), ← Finset.univ_eq_attach,
        ← Equiv.sum_comp eB] at hrow
      simpa [Matrix.mulVec, dotProduct, M, cB₀, mul_comm] using hrow
    have hscalar_one : ∀ (a : ℝ) (v : Fin d → ℝ),
        (a • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec v = a • v := by
      intro a v
      ext r
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    let sol : ℝ → (Fin d → ℝ) := fun t => ((M t).det)⁻¹ • ((M t).adjugate.mulVec (rhs t))
    have hsol_t0 : sol t₀ = cB₀ := by
      dsimp only [sol]
      rw [← hM_t0_eq, Matrix.mulVec_mulVec, Matrix.adjugate_mul, hscalar_one,
        inv_smul_smul₀ hdet_t0]
    have hsol_mul : ∀ t, (M t).det ≠ 0 → (M t).mulVec (sol t) = rhs t := by
      intro t hdet
      dsimp only [sol]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, hscalar_one,
        inv_smul_smul₀ hdet]
    have hcont_det : Continuous (fun t => (M t).det) := hcont_M.matrix_det
    have hcont_adj_rhs : Continuous (fun t => (M t).adjugate.mulVec (rhs t)) := by
      refine continuous_pi fun row => ?_
      simp only [Matrix.mulVec, dotProduct]
      refine continuous_finsetSum _ fun col _ => ?_
      exact ((continuous_apply col).comp ((continuous_apply row).comp hcont_M.matrix_adjugate)).mul
        ((continuous_apply col).comp hcont_rhs)
    have hev_det : ∀ᶠ t in nhds t₀, (M t).det ≠ 0 :=
      (isOpen_ne.preimage hcont_det).mem_nhds hdet_t0
    have hev_pos_all : ∀ᶠ t in nhds t₀, ∀ col : Fin d, 0 < sol t col := by
      rw [Filter.eventually_all]
      intro col
      have hca : ContinuousAt (fun t => sol t col) t₀ := by
        change ContinuousAt (fun t => ((M t).det)⁻¹ * ((M t).adjugate.mulVec (rhs t) col)) t₀
        exact (hcont_det.continuousAt.inv₀ hdet_t0).mul
          ((continuous_apply col).comp hcont_adj_rhs).continuousAt
      have hpos0 : 0 < sol t₀ col := by
        rw [hsol_t0]
        exact (Finset.mem_filter.1 (hBS (eB col).2)).2
      exact hca.tendsto (isOpen_Ioi.mem_nhds hpos0)
    filter_upwards [hev_det, hev_pos_all] with t hdet hpos
    let c_raw : Fin (2 * d + 1) → ℝ := fun m =>
      if hmB : m ∈ B then sol t (eB.symm ⟨m, hmB⟩)
      else if m ∈ S_i \ B then c_fam i m
      else 0
    have hi_not_S : i ∉ S_i := by
      intro hiS
      have := (Finset.mem_filter.1 hiS).2
      linarith [hci i]
    have hc_raw_i : c_raw i = 0 := by
      have hi_not_B : i ∉ B := fun h => hi_not_S (hBS h)
      have hi_not_diff : i ∉ S_i \ B := fun h => hi_not_S (Finset.mem_sdiff.1 h).1
      dsimp only [c_raw]
      rw [dif_neg hi_not_B, if_neg hi_not_diff]
    have hc_raw_nn : ∀ m, 0 ≤ c_raw m := by
      intro m
      dsimp only [c_raw]
      split_ifs with hmB hmDiff
      · exact le_of_lt (hpos _)
      · exact hc_nn i m
      · exact le_refl 0
    let col₀ : Fin d := ⟨0, by omega⟩
    have hS_raw_pos : 0 < ∑ m, c_raw m := by
      have hm₀B : (eB col₀).1 ∈ B := (eB col₀).2
      have hc_m0 : 0 < c_raw (eB col₀).1 := by
        dsimp only [c_raw]
        rw [dif_pos hm₀B]
        simpa using hpos col₀
      have hle : c_raw (eB col₀).1 ≤ ∑ m, c_raw m :=
        Finset.single_le_sum (fun m _ => hc_raw_nn m) (Finset.mem_univ _)
      linarith
    have hc_raw_vec : ∑ m, c_raw m • w t m = 0 := by
      have hsub_S : ∑ m, c_raw m • w t m = ∑ m ∈ S_i, c_raw m • w t m := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S_i) fun m _ hm_notS => ?_
        have hm_notB : m ∉ B := fun h => hm_notS (hBS h)
        have hm_notDiff : m ∉ S_i \ B := fun h => hm_notS (Finset.mem_sdiff.1 h).1
        have hcz : c_raw m = 0 := by
          dsimp only [c_raw]
          rw [dif_neg hm_notB, if_neg hm_notDiff]
        simp [hcz]
      have hpart : S_i = B ∪ (S_i \ B) := (Finset.union_sdiff_of_subset hBS).symm
      have hdisj : Disjoint B (S_i \ B) := disjoint_sdiff_self_right
      rw [hsub_S, hpart, Finset.sum_union hdisj]
      have hsum_B : ∑ m ∈ B, c_raw m • w t m = (M t).mulVec (sol t) := by
        ext row
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.sum_attach B (fun m => c_raw m * w t m row), ← Finset.univ_eq_attach,
          ← Equiv.sum_comp eB]
        simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
        refine Finset.sum_congr rfl fun col _ => ?_
        have hmB : (eB col).1 ∈ B := (eB col).2
        dsimp only [c_raw]
        rw [dif_pos hmB]
        simp [mul_comm]
      have hsum_diff : ∑ m ∈ S_i \ B, c_raw m • w t m = ∑ m ∈ S_i \ B, c_fam i m • w t m := by
        refine Finset.sum_congr rfl fun m hmDiff => ?_
        have hm_notB : m ∉ B := (Finset.mem_sdiff.1 hmDiff).2
        have hcm : c_raw m = c_fam i m := by
          dsimp only [c_raw]
          rw [dif_neg hm_notB, if_pos hmDiff]
        rw [hcm]
      rw [hsum_B, hsol_mul t hdet, hsum_diff]
      dsimp only [rhs]
      exact neg_add_cancel _
    let tot := ∑ m, c_raw m
    refine ⟨fun m => c_raw m / tot, ?_, ?_, ?_, ?_⟩
    · simp [hc_raw_i]
    · intro m; exact div_nonneg (hc_raw_nn m) (le_of_lt hS_raw_pos)
    · rw [← Finset.sum_div]; exact div_self (ne_of_gt hS_raw_pos)
    · have : ∑ m, (c_raw m / tot) • w t m = tot⁻¹ • ∑ m, c_raw m • w t m := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ => by rw [div_eq_inv_mul, mul_smul]
      rw [this, hc_raw_vec, smul_zero]
  have hev_all : ∀ᶠ t in nhds t₀,
      ∀ i : Fin (2 * d + 1), ∃ c : Fin (2 * d + 1) → ℝ,
        c i = 0 ∧ (∀ m, 0 ≤ c m) ∧ (∑ m, c m = 1) ∧ ∑ m, c m • w t m = 0 :=
    Filter.eventually_all.2 hev_each
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 hev_all
  let step_len : ℝ := min ((1 - t₀) / 2) (δ / 2)
  have hstep_pos : 0 < step_len := lt_min (by linarith) (by linarith)
  have hstep_le1 : step_len ≤ (1 - t₀) / 2 := min_le_left _ _
  have hstep_leδ : step_len ≤ δ / 2 := min_le_right _ _
  let t₁ : ℝ := t₀ + step_len
  refine ⟨t₁, ⟨by linarith [ht₀.1], by linarith⟩, by linarith, ?_⟩
  refine ⟨ε, hε, hδ ?_⟩
  rw [Real.dist_eq]
  have hdiff : t₁ - t₀ = step_len := by dsimp [t₁]; ring
  rw [hdiff, abs_of_pos hstep_pos]
  linarith

lemma gale_step_case_degenerate {d : ℕ} (hd : 2 ≤ d)
    (v₀ y : Fin d → ℝ) (rest : Fin (2 * d) → (Fin d → ℝ))
    (hall : GenPosVec d (2 * d + 2) (Fin.cons v₀ (Fin.cons y rest)))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (ht₀_lt : t₀ < 1)
    (ε : Fin (2 * d + 1) → ℝ) (hε : ∀ k, ε k = 1 ∨ ε k = -1)
    (c₀ : Fin (2 * d + 1) → ℝ)
    (hc₀_nn : ∀ m, 0 ≤ c₀ m)
    (hc₀_sum1 : ∑ m, c₀ m = 1)
    (hc₀_vec : ∑ m, c₀ m • (ε m • galePath v₀ y rest t₀ m) = 0)
    (hspan_ne : Submodule.span ℝ ((fun m => ε m • galePath v₀ y rest t₀ m) ''
      (Finset.univ.filter (fun m => 0 < c₀ m) : Set (Fin (2 * d + 1)))) ≠ ⊤) :
    ∃ t₁ ∈ Set.Icc (0 : ℝ) 1, t₀ < t₁ ∧ WeaklyGale (galePath v₀ y rest t₁) := by
  let allVec : Fin (2 * d + 2) → (Fin d → ℝ) := Fin.cons v₀ (Fin.cons y rest)
  let p : ℝ → Fin (2 * d + 1) → (Fin d → ℝ) := galePath v₀ y rest
  let w : ℝ → Fin (2 * d + 1) → (Fin d → ℝ) := fun t m => ε m • p t m
  have hε_ne : ∀ k, ε k ≠ 0 := by
    intro k; rcases hε k with h | h <;> simp [h]
  have hp_ne_zero : ∀ (t : ℝ) (m : Fin (2 * d + 1)), m ≠ 0 → p t m = allVec m.succ := by
    intro t m hm
    obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.2 hm
    simp [p, galePath, allVec]
  have hp_indep_t : ∀ (t₁ t₂ : ℝ) (m : Fin (2 * d + 1)), m ≠ 0 → p t₁ m = p t₂ m := by
    intro t₁ t₂ m hm
    rw [hp_ne_zero t₁ m hm, hp_ne_zero t₂ m hm]
  have hall_sub_li : ∀ E : Finset (Fin (2 * d + 2)), E.card ≤ d →
      LinearIndependent ℝ (fun k : E => allVec k) := by
    intro E hE
    have htot : d ≤ Fintype.card (Fin (2 * d + 2)) := by simp; omega
    exact subset_li_of_genPos htot hall hE
  have hrest_li_p : ∀ (t : ℝ) (E : Finset (Fin (2 * d + 1))), (0 : Fin (2 * d + 1)) ∉ E →
      E.card ≤ d → LinearIndependent ℝ (fun k : E => p t k) := by
    intro t E h0E hE_le
    let E' : Finset (Fin (2 * d + 2)) := E.map ⟨Fin.succ, Fin.succ_injective _⟩
    have hE'_le : E'.card ≤ d := by simpa [E'] using hE_le
    have hli' := hall_sub_li E' hE'_le
    have hcomp := hli'.comp
      (fun k : E => ⟨k.1.succ, Finset.mem_map.2 ⟨k.1, k.2, rfl⟩⟩)
      (fun a b hab => Subtype.ext (Fin.succ_injective _ (Subtype.mk.inj hab)))
    convert hcomp using 1
    ext k j
    have hk0 : k.1 ≠ 0 := fun h => h0E (h ▸ k.2)
    exact congr_fun (hp_ne_zero t k.1 hk0) j
  have hrest_li_w : ∀ (t : ℝ) (E : Finset (Fin (2 * d + 1))), (0 : Fin (2 * d + 1)) ∉ E →
      E.card ≤ d → LinearIndependent ℝ (fun k : E => w t k) := by
    intro t E h0E hE_le
    have hli_p := hrest_li_p t E h0E hE_le
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ k : E, (g k * ε k.1) • p t k.1 = 0 := by simpa [w, mul_smul] using hg
    have hz := Fintype.linearIndependent_iff.1 hli_p (fun k : E => g k * ε k.1) hg'
    intro k
    exact (mul_eq_zero.1 (hz k)).resolve_right (hε_ne k.1)
  have hrest_span_top : ∀ (t : ℝ) (D : Finset (Fin (2 * d + 1))), (0 : Fin (2 * d + 1)) ∉ D →
      D.card = d → Submodule.span ℝ (w t '' (D : Set (Fin (2 * d + 1)))) = ⊤ := by
    intro t D h0D hD_card
    have hli := hrest_li_w t D h0D (le_of_eq hD_card)
    have _ : Nonempty D := (Finset.card_pos.1 (by omega)).to_subtype
    have hfr : Fintype.card D = Module.finrank ℝ (Fin d → ℝ) := by simp [hD_card]
    let BD : Module.Basis D ℝ (Fin d → ℝ) := basisOfLinearIndependentOfCardEqFinrank hli hfr
    rw [eq_top_iff]
    intro z _
    have hrepr := BD.sum_repr z
    rw [← hrepr]
    refine Submodule.sum_mem _ fun k _ => ?_
    have hBDk : BD k = w t k.1 := by simp [BD]
    rw [hBDk]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k.1, k.2, rfl⟩)
  let S₀ : Finset (Fin (2 * d + 1)) := Finset.univ.filter (fun m => 0 < c₀ m)
  have hS₀_ne : S₀.Nonempty := by
    by_contra hempty
    have hall0 : ∀ m : Fin (2 * d + 1), c₀ m = 0 := by
      intro m
      have hnot : ¬ 0 < c₀ m := fun hp => hempty ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ m, hp⟩⟩
      exact le_antisymm (not_lt.1 hnot) (hc₀_nn m)
    have : ∑ m, c₀ m = 0 := Finset.sum_eq_zero fun m _ => hall0 m
    linarith
  have hS₀_sum : ∑ m ∈ S₀, c₀ m • w t₀ m = 0 := by
    rw [← hc₀_vec]
    refine Finset.sum_subset (Finset.subset_univ S₀) fun m _ hmS => ?_
    have hnot : ¬ 0 < c₀ m := fun hp => hmS (Finset.mem_filter.2 ⟨Finset.mem_univ m, hp⟩)
    have hcz : c₀ m = 0 := le_antisymm (not_lt.1 hnot) (hc₀_nn m)
    simp [hcz]
  have h0_mem : (0 : Fin (2 * d + 1)) ∈ S₀ := by
    by_contra h0not
    by_cases hle : S₀.card ≤ d
    · have hli := hrest_li_w t₀ S₀ h0not hle
      have hrel : ∑ k : S₀, c₀ k.1 • w t₀ k.1 = 0 := by
        rw [Finset.univ_eq_attach, Finset.sum_attach S₀ (fun m => c₀ m • w t₀ m)]
        exact hS₀_sum
      rcases hS₀_ne with ⟨m₀, hm₀⟩
      have hz := Fintype.linearIndependent_iff.1 hli (fun k : S₀ => c₀ k.1) hrel ⟨m₀, hm₀⟩
      have hpos : 0 < c₀ m₀ := (Finset.mem_filter.1 hm₀).2
      linarith
    · have hd_le : d ≤ S₀.card := by omega
      obtain ⟨D, hDS, hD_card⟩ := Finset.exists_subset_card_eq hd_le
      have h0D : (0 : Fin (2 * d + 1)) ∉ D := fun h => h0not (hDS h)
      have htop := hrest_span_top t₀ D h0D hD_card
      apply hspan_ne
      apply top_unique
      rw [← htop]
      exact Submodule.span_mono (Set.image_mono hDS)
  have hc₀_zero_pos : 0 < c₀ 0 := (Finset.mem_filter.1 h0_mem).2
  let R : Finset (Fin (2 * d + 1)) := S₀.erase 0
  have h0_not_R : (0 : Fin (2 * d + 1)) ∉ R := fun h => (Finset.mem_erase.1 h).1 rfl
  have hR_sub_S₀ : R ⊆ S₀ := Finset.erase_subset _ _
  have hR_sum : c₀ 0 • w t₀ 0 + ∑ r ∈ R, c₀ r • w t₀ r = 0 := by
    rwa [← Finset.add_sum_erase _ _ h0_mem] at hS₀_sum
  have hR_card : R.card = d - 1 := by
    have hle : R.card ≤ d - 1 := by
      by_contra hgt
      have hd_le : d ≤ R.card := by omega
      obtain ⟨D, hDR, hD_card⟩ := Finset.exists_subset_card_eq hd_le
      have htop := hrest_span_top t₀ D (fun h => h0_not_R (hDR h)) hD_card
      apply hspan_ne
      apply top_unique
      rw [← htop]
      exact Submodule.span_mono (Set.image_mono (hDR.trans hR_sub_S₀))
    by_contra hne_card
    have hle2 : R.card ≤ d - 2 := by omega
    let R_all : Finset (Fin (2 * d + 2)) := R.map ⟨Fin.succ, Fin.succ_injective _⟩
    have h0_not_Rall : (0 : Fin (2 * d + 2)) ∉ R_all := by
      simp [R_all]
    have h1_not_Rall : (1 : Fin (2 * d + 2)) ∉ R_all := by
      intro h1
      rcases Finset.mem_map.1 h1 with ⟨r, hrR, hr_eq⟩
      have hr0 : r = 0 := Fin.succ_injective _ hr_eq
      exact h0_not_R (hr0 ▸ hrR)
    let E_all : Finset (Fin (2 * d + 2)) := insert 0 (insert 1 R_all)
    have hE_le : E_all.card ≤ d := by
      have h0_not_ins : (0 : Fin (2 * d + 2)) ∉ insert 1 R_all := by
        simp [h0_not_Rall]
      rw [Finset.card_insert_of_notMem h0_not_ins, Finset.card_insert_of_notMem h1_not_Rall,
        Finset.card_map]
      omega
    have hli_E := hall_sub_li E_all hE_le
    let coeff : Fin (2 * d + 2) → ℝ := fun idx =>
      if idx = 0 then c₀ 0 * ε 0 * (1 - t₀)
      else if idx = 1 then c₀ 0 * ε 0 * t₀
      else ∑ r ∈ R, if r.succ = idx then c₀ r * ε r else 0
    have hcoeff_sum : ∑ k : E_all, coeff k.1 • allVec k.1 = 0 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach E_all (fun idx => coeff idx • allVec idx)]
      have h0_not_ins : (0 : Fin (2 * d + 2)) ∉ insert 1 R_all := by simp [h0_not_Rall]
      rw [Finset.sum_insert h0_not_ins, Finset.sum_insert h1_not_Rall]
      have hc0_val : coeff 0 = c₀ 0 * ε 0 * (1 - t₀) := by simp [coeff]
      have h10 : (1 : Fin (2 * d + 2)) ≠ 0 := by
        intro h; have := congr_arg Fin.val h; simp at this
      have hc1_val : coeff 1 = c₀ 0 * ε 0 * t₀ := by
        simp [coeff, h10]
      have hRall_sum : ∑ idx ∈ R_all, coeff idx • allVec idx = ∑ r ∈ R, c₀ r • w t₀ r := by
        simp only [R_all, Finset.sum_map, Function.Embedding.coeFn_mk]
        refine Finset.sum_congr rfl fun r hrR => ?_
        have hr0 : r ≠ 0 := fun h => h0_not_R (h ▸ hrR)
        have hs0 : r.succ ≠ 0 := Fin.succ_ne_zero r
        have hs1 : r.succ ≠ 1 := fun h => hr0 (Fin.succ_injective _ h)
        have hcr : coeff r.succ = c₀ r * ε r := by
          dsimp only [coeff]
          rw [if_neg hs0, if_neg hs1]
          refine (Finset.sum_eq_single r (fun r' _ hr' => ?_) (fun h => (h hrR).elim)).trans ?_
          · rw [if_neg (fun heq => hr' (Fin.succ_injective _ heq))]
          · rw [if_pos rfl]
        rw [hcr, ← hp_ne_zero t₀ r hr0]
        simp [w, mul_smul]
      rw [hc0_val, hc1_val, hRall_sum]
      have hall01 : (c₀ 0 * ε 0 * (1 - t₀)) • allVec 0 + (c₀ 0 * ε 0 * t₀) • allVec 1 =
          c₀ 0 • w t₀ 0 := by
        ext j
        have hall1 : allVec 1 = y := by simp [allVec]
        rw [hall1]
        simp only [allVec, w, p, galePath, Fin.cons_zero, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      rw [← add_assoc, hall01]
      exact hR_sum
    have hz := Fintype.linearIndependent_iff.1 hli_E (fun k : E_all => coeff k.1) hcoeff_sum
    have hz0 : coeff 0 = 0 := hz ⟨0, Finset.mem_insert_self _ _⟩
    have hz1 : coeff 1 = 0 := hz ⟨1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    have h10 : (1 : Fin (2 * d + 2)) ≠ 0 := by
      intro h; have := congr_arg Fin.val h; simp at this
    simp only [coeff, ↓reduceIte, h10] at hz0 hz1
    have hprod0 : c₀ 0 * ε 0 = 0 := by linarith
    exact (mul_eq_zero.1 hprod0).elim (ne_of_gt hc₀_zero_pos) (hε_ne 0)
  let eR : Fin (d - 1) ≃ R := (R.equivFinOfCardEq hR_card).symm
  let v_H : Fin (d - 1) ⊕ Unit → (Fin d → ℝ) := fun z =>
    match z with
    | Sum.inl a => w t₀ (eR a).1
    | Sum.inr () => ε 0 • (y - v₀)
  have hli_vH : LinearIndependent ℝ v_H := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type, (Finset.univ_unique : (Finset.univ : Finset Unit) = {()}),
      Finset.sum_singleton] at hg
    have hg_inr : g (Sum.inr ()) = 0 := by
      by_contra hne_inr
      have hden1 : g (Sum.inr ()) * ε 0 ≠ 0 := mul_ne_zero hne_inr (hε_ne 0)
      have hden2 : c₀ 0 * ε 0 ≠ 0 := mul_ne_zero (ne_of_gt hc₀_zero_pos) (hε_ne 0)
      let α : R → ℝ := fun r => - (g (Sum.inl (eR.symm r)) * ε r.1) / (g (Sum.inr ()) * ε 0)
      have hy_sub_v0 : y - v₀ = ∑ r : R, α r • p t₀ r.1 := by
        ext j
        have hj := congr_fun hg j
        simp only [v_H, w, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul, Pi.zero_apply] at hj
        simp only [Pi.sub_apply]
        rw [← Equiv.sum_comp eR]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, α, Equiv.symm_apply_apply]
        have hsum_eq : ∑ a : Fin (d - 1),
            (-(g (Sum.inl a) * ε (eR a).1) / (g (Sum.inr ()) * ε 0)) * p t₀ (eR a).1 j =
            (- ∑ a : Fin (d - 1), g (Sum.inl a) * (ε (eR a).1 * p t₀ (eR a).1 j)) /
              (g (Sum.inr ()) * ε 0) := by
          rw [← Finset.sum_neg_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [hsum_eq, eq_div_iff hden1]
        linarith
      let β_R : R → ℝ := fun r => - (c₀ r.1 * ε r.1) / (c₀ 0 * ε 0)
      have hp0_eq : p t₀ 0 = ∑ r : R, β_R r • p t₀ r.1 := by
        ext j
        have hj := congr_fun hR_sum j
        simp only [w, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at hj
        rw [← Finset.sum_attach R (fun r => c₀ r * (ε r * p t₀ r j)),
          ← Finset.univ_eq_attach, ← Equiv.sum_comp eR] at hj
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [← Equiv.sum_comp eR]
        simp only [β_R]
        have hsum_eq : ∑ a : Fin (d - 1),
            (-(c₀ (eR a).1 * ε (eR a).1) / (c₀ 0 * ε 0)) * p t₀ (eR a).1 j =
            (- ∑ a : Fin (d - 1), c₀ (eR a).1 * (ε (eR a).1 * p t₀ (eR a).1 j)) /
              (c₀ 0 * ε 0) := by
          rw [← Finset.sum_neg_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [hsum_eq, eq_div_iff hden2]
        linarith
      have hy_comb : y = ∑ r : R, (β_R r + (1 - t₀) * α r) • p t₀ r.1 := by
        have hy_id : y = p t₀ 0 + (1 - t₀) • (y - v₀) := by
          ext j
          simp only [p, galePath, Fin.cons_zero, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
            smul_eq_mul]
          ring
        rw [hy_id, hp0_eq, hy_sub_v0, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by rw [add_smul, mul_smul]
      let R_all : Finset (Fin (2 * d + 2)) := R.map ⟨Fin.succ, Fin.succ_injective _⟩
      have h1_not_Rall : (1 : Fin (2 * d + 2)) ∉ R_all := by
        intro h1
        rcases Finset.mem_map.1 h1 with ⟨r, hrR, hr_eq⟩
        have hr0 : r = 0 := by
          ext
          have hv := congr_arg Fin.val hr_eq
          simpa using hv
        exact h0_not_R (hr0 ▸ hrR)
      let D_y : Finset (Fin (2 * d + 2)) := insert 1 R_all
      have hDy_card : D_y.card = d := by
        rw [Finset.card_insert_of_notMem h1_not_Rall, Finset.card_map, hR_card]
        omega
      have hli_Dy := hall D_y hDy_card
      let cy : Fin (2 * d + 2) → ℝ := fun idx =>
        if idx = 1 then -1
        else ∑ r : R, if r.1.succ = idx then β_R r + (1 - t₀) * α r else 0
      have hcy_sum : ∑ k : D_y, cy k.1 • allVec k.1 = 0 := by
        rw [Finset.univ_eq_attach, Finset.sum_attach D_y (fun idx => cy idx • allVec idx),
          Finset.sum_insert h1_not_Rall]
        have hcy1 : cy 1 = -1 := by simp [cy]
        have hRall_eq : ∑ idx ∈ R_all, cy idx • allVec idx = y := by
          rw [hy_comb]
          simp only [R_all, Finset.sum_map, Function.Embedding.coeFn_mk]
          rw [← Finset.sum_attach R]
          rw [Finset.univ_eq_attach]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hr0 : r.1 ≠ 0 := fun h => h0_not_R (h ▸ r.2)
          have hs1 : r.1.succ ≠ 1 := fun h => hr0 (Fin.succ_injective _ h)
          have hcyr : cy r.1.succ = β_R r + (1 - t₀) * α r := by
            dsimp only [cy]
            rw [if_neg hs1]
            refine (Finset.sum_eq_single r (fun r' _ hr' => ?_)
              (fun h => (h (Finset.mem_univ r)).elim)).trans ?_
            · rw [if_neg (fun heq => hr' (Subtype.ext (Fin.succ_injective _ heq)))]
            · rw [if_pos rfl]
          rw [hcyr, ← hp_ne_zero t₀ r.1 hr0]
        rw [hcy1, hRall_eq, neg_one_smul]
        have hall1 : allVec 1 = y := by simp [allVec]
        rw [hall1, neg_add_cancel]
      have hz1 := Fintype.linearIndependent_iff.1 hli_Dy (fun k : D_y => cy k.1) hcy_sum
        ⟨1, Finset.mem_insert_self _ _⟩
      simp [cy] at hz1
    rw [hg_inr, zero_smul, add_zero] at hg
    have hli_R := hrest_li_w t₀ R h0_not_R (by omega)
    have hg_R : ∑ r : R, g (Sum.inl (eR.symm r)) • w t₀ r.1 = 0 := by
      rw [← Equiv.sum_comp eR]
      simpa [v_H] using hg
    have hzR := Fintype.linearIndependent_iff.1 hli_R (fun r : R => g (Sum.inl (eR.symm r))) hg_R
    rintro (a | ⟨⟩)
    · simpa using hzR (eR a)
    · exact hg_inr
  have hcard_vH : Fintype.card (Fin (d - 1) ⊕ Unit) = Module.finrank ℝ (Fin d → ℝ) := by
    simp; omega
  let B_H : Module.Basis (Fin (d - 1) ⊕ Unit) ℝ (Fin d → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hli_vH hcard_vH
  have hBH_inl : ∀ a : Fin (d - 1), B_H (Sum.inl a) = w t₀ (eR a).1 := fun a => by
    simp [B_H, v_H]
  have hBH_inr : B_H (Sum.inr ()) = ε 0 • (y - v₀) := by
    simp [B_H, v_H]
  let L : (Fin d → ℝ) →ₗ[ℝ] ℝ := (Finsupp.lapply (Sum.inr ())).comp B_H.repr.toLinearMap
  have hL_apply : ∀ z : Fin d → ℝ, L z = B_H.repr z (Sum.inr ()) := fun _ => rfl
  have hL_R : ∀ r ∈ R, L (w t₀ r) = 0 := by
    intro r hr
    let a : Fin (d - 1) := eR.symm ⟨r, hr⟩
    have heq : w t₀ r = B_H (Sum.inl a) := by
      rw [hBH_inl a]
      simp [a]
    rw [heq, hL_apply, B_H.repr_self]
    simp
  have hL_inr : L (ε 0 • (y - v₀)) = 1 := by
    rw [← hBH_inr, hL_apply, B_H.repr_self]
    simp
  let Q₀ : Finset (Fin (2 * d + 1)) := Finset.univ \ S₀
  have hS₀_eq_ins : S₀ = insert 0 R := (Finset.insert_erase h0_mem).symm
  have hS₀_card : S₀.card = d := by
    rw [hS₀_eq_ins, Finset.card_insert_of_notMem h0_not_R, hR_card]
    omega
  have hQ₀_card : Q₀.card = d + 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS₀_card]
    omega
  have h0_not_Q₀ : (0 : Fin (2 * d + 1)) ∉ Q₀ := fun h => (Finset.mem_sdiff.1 h).2 h0_mem
  have hL_Q₀_ne : ∀ q ∈ Q₀, L (p t₀ q) ≠ 0 := by
    intro q hq hLq0
    have hq_not_S₀ : q ∉ S₀ := (Finset.mem_sdiff.1 hq).2
    have hq_not_R : q ∉ R := fun h => hq_not_S₀ (hR_sub_S₀ h)
    have hq0 : q ≠ 0 := fun h => h0_not_Q₀ (h ▸ hq)
    have hrepr := B_H.sum_repr (p t₀ q)
    rw [Fintype.sum_sum_type, (Finset.univ_unique : (Finset.univ : Finset Unit) = {()}),
      Finset.sum_singleton] at hrepr
    simp only [hBH_inl, hBH_inr, ← hL_apply, hLq0, zero_smul, add_zero] at hrepr
    let D_q : Finset (Fin (2 * d + 1)) := insert q R
    have h0_not_Dq : (0 : Fin (2 * d + 1)) ∉ D_q := by
      simp [D_q, hq0.symm, h0_not_R]
    have hDq_card : D_q.card = d := by
      rw [Finset.card_insert_of_notMem hq_not_R, hR_card]
      omega
    have hli_Dq := hrest_li_p t₀ D_q h0_not_Dq (le_of_eq hDq_card)
    let cq : Fin (2 * d + 1) → ℝ := fun m =>
      if m = q then -1
      else if hmR : m ∈ R then B_H.repr (p t₀ q) (Sum.inl (eR.symm ⟨m, hmR⟩)) * ε m
      else 0
    have hcq_sum : ∑ k : D_q, cq k.1 • p t₀ k.1 = 0 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach D_q (fun m => cq m • p t₀ m),
        Finset.sum_insert hq_not_R]
      have hcq_q : cq q = -1 := by simp [cq]
      have hR_part : ∑ r ∈ R, cq r • p t₀ r = p t₀ q := by
        rw [← hrepr, ← Finset.sum_attach R (fun r => cq r • p t₀ r),
          ← Finset.univ_eq_attach, ← Equiv.sum_comp eR]
        refine Finset.sum_congr rfl fun a _ => ?_
        have ha_ne_q : (eR a).1 ≠ q := fun h => hq_not_R (h ▸ (eR a).2)
        have ha_R : (eR a).1 ∈ R := (eR a).2
        have hcqa : cq (eR a).1 = B_H.repr (p t₀ q) (Sum.inl a) * ε (eR a).1 := by
          dsimp only [cq]
          rw [if_neg ha_ne_q, dif_pos ha_R]
          simp
        rw [hcqa, mul_smul]
      rw [hcq_q, hR_part, neg_one_smul, neg_add_cancel]
    have hzq := Fintype.linearIndependent_iff.1 hli_Dq (fun k : D_q => cq k.1) hcq_sum
      ⟨q, Finset.mem_insert_self _ _⟩
    simp [cq] at hzq
  have hQ₀_ne : Q₀.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨q_top, hq_top⟩ := hQ₀_ne
  let B_Q : Finset (Fin (2 * d + 1)) := Q₀.erase q_top
  have hq_top_not_BQ : q_top ∉ B_Q := fun h => (Finset.mem_erase.1 h).1 rfl
  have hBQ_sub_Q₀ : B_Q ⊆ Q₀ := Finset.erase_subset _ _
  have h0_not_BQ : (0 : Fin (2 * d + 1)) ∉ B_Q := fun h => h0_not_Q₀ (hBQ_sub_Q₀ h)
  have hBQ_card : B_Q.card = d := by
    rw [Finset.card_erase_of_mem hq_top, hQ₀_card]
    rfl
  have hli_BQ := hrest_li_p t₀ B_Q h0_not_BQ (le_of_eq hBQ_card)
  have _ : Nonempty B_Q := (Finset.card_pos.1 (by omega)).to_subtype
  have hfr_BQ : Fintype.card B_Q = Module.finrank ℝ (Fin d → ℝ) := by simp [hBQ_card]
  let Basis_Q : Module.Basis B_Q ℝ (Fin d → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hli_BQ hfr_BQ
  have hBasisQ_apply : ∀ k : B_Q, Basis_Q k = p t₀ k.1 := fun k => by simp [Basis_Q]
  let α_Q : B_Q → ℝ := fun k => Basis_Q.repr (-p t₀ q_top) k
  have hα_Q_sum : ∑ k : B_Q, α_Q k • p t₀ k.1 = -p t₀ q_top := by
    simpa [α_Q, hBasisQ_apply] using Basis_Q.sum_repr (-p t₀ q_top)
  have hα_Q_ne : ∀ k₀ : B_Q, α_Q k₀ ≠ 0 := by
    intro k₀ hk0_z
    let D_bad : Finset (Fin (2 * d + 1)) := Q₀.erase k₀.1
    have hk0_Q0 : k₀.1 ∈ Q₀ := hBQ_sub_Q₀ k₀.2
    have h0_not_Dbad : (0 : Fin (2 * d + 1)) ∉ D_bad :=
      fun h => h0_not_Q₀ (Finset.erase_subset _ _ h)
    have hDbad_card : D_bad.card = d := by
      rw [Finset.card_erase_of_mem hk0_Q0, hQ₀_card]
      rfl
    have hli_Dbad := hrest_li_p t₀ D_bad h0_not_Dbad (le_of_eq hDbad_card)
    have hq_ne_k0 : q_top ≠ k₀.1 := fun h => hq_top_not_BQ (h ▸ k₀.2)
    have hq_mem_Dbad : q_top ∈ D_bad := Finset.mem_erase.2 ⟨hq_ne_k0, hq_top⟩
    let c_bad : Fin (2 * d + 1) → ℝ := fun m =>
      if m = q_top then 1
      else if hmBQ : m ∈ B_Q then α_Q ⟨m, hmBQ⟩
      else 0
    have hc_bad_sum : ∑ k : D_bad, c_bad k.1 • p t₀ k.1 = 0 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach D_bad (fun m => c_bad m • p t₀ m),
        ← Finset.add_sum_erase _ _ hq_mem_Dbad]
      have hcb_q : c_bad q_top = 1 := by simp [c_bad]
      have her_eq : D_bad.erase q_top = B_Q.erase k₀.1 := by
        ext m
        simp [D_bad, B_Q, and_left_comm]
      rw [hcb_q, one_smul, her_eq]
      have hBQ_full : ∑ m ∈ B_Q, c_bad m • p t₀ m = -p t₀ q_top := by
        rw [← hα_Q_sum, Finset.univ_eq_attach,
          ← Finset.sum_attach B_Q (fun m => c_bad m • p t₀ m)]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk_ne_q : k.1 ≠ q_top := (Finset.mem_erase.1 k.2).1
        have hck : c_bad k.1 = α_Q k := by
          dsimp only [c_bad]
          rw [if_neg hk_ne_q, dif_pos k.2]
        rw [hck]
      rw [← Finset.add_sum_erase _ _ k₀.2] at hBQ_full
      have hck0 : c_bad k₀.1 = 0 := by
        have hk0_ne_q : k₀.1 ≠ q_top := (Finset.mem_erase.1 k₀.2).1
        dsimp only [c_bad]
        rw [if_neg hk0_ne_q, dif_pos k₀.2, hk0_z]
      rw [hck0, zero_smul, zero_add] at hBQ_full
      rw [hBQ_full, add_neg_cancel]
    have hzq := Fintype.linearIndependent_iff.1 hli_Dbad (fun k : D_bad => c_bad k.1) hc_bad_sum
      ⟨q_top, hq_mem_Dbad⟩
    simp [c_bad] at hzq
  let ε_hat : Fin (2 * d + 1) → ℝ := fun m =>
    if hm : m ∈ B_Q then (if 0 < α_Q ⟨m, hm⟩ then 1 else -1) else 1
  have hε_hat : ∀ m, ε_hat m = 1 ∨ ε_hat m = -1 := by
    intro m; dsimp only [ε_hat]; split_ifs <;> [left; right; left] <;> rfl
  let β : Fin (2 * d + 1) → ℝ := fun m =>
    if hm : m ∈ B_Q then |α_Q ⟨m, hm⟩| else if m = q_top then 1 else 0
  have hβ_nn : ∀ m, 0 ≤ β m := by
    intro m
    dsimp only [β]
    split_ifs <;> [exact abs_nonneg _; exact zero_le_one; exact le_refl 0]
  have hβ_out : ∀ m, m ∉ Q₀ → β m = 0 := by
    intro m hmQ
    have hmBQ : m ∉ B_Q := fun h => hmQ (hBQ_sub_Q₀ h)
    have hmq : m ≠ q_top := fun h => hmQ (h ▸ hq_top)
    dsimp only [β]
    rw [dif_neg hmBQ, if_neg hmq]
  have hβ_qtop : β q_top = 1 := by
    dsimp only [β]
    rw [dif_neg hq_top_not_BQ, if_pos rfl]
  have hβ_sum_Q₀ : ∑ q ∈ Q₀, β q • (ε_hat q • p t₀ q) = 0 := by
    rw [← Finset.add_sum_erase _ _ hq_top]
    have htop_term : β q_top • (ε_hat q_top • p t₀ q_top) = p t₀ q_top := by
      have heh : ε_hat q_top = 1 := by dsimp [ε_hat]; rw [dif_neg hq_top_not_BQ]
      rw [hβ_qtop, heh, one_smul, one_smul]
    have hBQ_term : ∑ q ∈ B_Q, β q • (ε_hat q • p t₀ q) = -p t₀ q_top := by
      rw [← hα_Q_sum, Finset.univ_eq_attach,
        ← Finset.sum_attach B_Q (fun q => β q • (ε_hat q • p t₀ q))]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hkBQ : k.1 ∈ B_Q := k.2
      have hprod : β k.1 * ε_hat k.1 = α_Q k := by
        dsimp only [β, ε_hat]
        rw [dif_pos hkBQ, dif_pos hkBQ]
        by_cases hpos : 0 < α_Q k
        · rw [if_pos hpos, mul_one, abs_of_pos hpos]
        · rw [if_neg hpos]
          have hneg : α_Q k < 0 := lt_of_le_of_ne (not_lt.1 hpos) (hα_Q_ne k)
          rw [abs_of_neg hneg]
          ring
      rw [← mul_smul]
      change (β k.1 * ε_hat k.1) • p t₀ k.1 = α_Q k • p t₀ k.1
      rw [hprod]
    change β q_top • (ε_hat q_top • p t₀ q_top) + ∑ q ∈ B_Q, β q • (ε_hat q • p t₀ q) = 0
    rw [htop_term, hBQ_term, add_neg_cancel]
  let Q_neg : Finset (Fin (2 * d + 1)) := Q₀.filter (fun q => L (ε_hat q • p t₀ q) < 0)
  let Q_pos : Finset (Fin (2 * d + 1)) := Q₀.filter (fun q => 0 < L (ε_hat q • p t₀ q))
  have hQ_union : Q₀ = Q_neg ∪ Q_pos := by
    ext q
    simp only [Q_neg, Q_pos, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq
      have hne0 : L (ε_hat q • p t₀ q) ≠ 0 := by
        rw [map_smul, smul_eq_mul]
        have heh_ne : ε_hat q ≠ 0 := by rcases hε_hat q with h | h <;> simp [h]
        exact mul_ne_zero heh_ne (hL_Q₀_ne q hq)
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · left; exact ⟨hq, hlt⟩
      · right; exact ⟨hq, hgt⟩
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  have hQ_disj : Disjoint Q_neg Q_pos := by
    refine Finset.disjoint_left.2 fun q h1 h2 => ?_
    have hlt := (Finset.mem_filter.1 h1).2
    have hgt := (Finset.mem_filter.1 h2).2
    linarith
  have hQ_cards : Q_neg.card + Q_pos.card = d + 1 := by
    rw [← Finset.card_union_of_disjoint hQ_disj, ← hQ_union, hQ₀_card]
  have hs_exists : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      2 ≤ (Q₀.filter (fun q => L ((s * ε_hat q) • p t₀ q) < 0)).card := by
    by_cases hneg2 : 2 ≤ Q_neg.card
    · refine ⟨1, Or.inl rfl, ?_⟩
      simpa [Q_neg] using hneg2
    · have hpos2 : 2 ≤ Q_pos.card := by omega
      refine ⟨-1, Or.inr rfl, ?_⟩
      have heq_f : Q₀.filter (fun q => L (((-1 : ℝ) * ε_hat q) • p t₀ q) < 0) = Q_pos := by
        ext q
        simp only [Q_pos, Finset.mem_filter, neg_one_mul, neg_smul, map_neg, neg_lt_zero]
      rw [heq_f]
      exact hpos2
  rcases hs_exists with ⟨s, hs_pm, hQ_neg'_card⟩
  let Q_neg' : Finset (Fin (2 * d + 1)) := Q₀.filter (fun q => L ((s * ε_hat q) • p t₀ q) < 0)
  let ε' : Fin (2 * d + 1) → ℝ := fun m => if m ∈ S₀ then ε m else s * ε_hat m
  have hε' : ∀ m, ε' m = 1 ∨ ε' m = -1 := by
    intro m
    dsimp only [ε']
    split_ifs with hm
    · exact hε m
    · rcases hs_pm with hs | hs <;> rcases hε_hat m with hh | hh <;> simp [hs, hh]
  let w' : ℝ → Fin (2 * d + 1) → (Fin d → ℝ) := fun t m => ε' m • p t m
  have hw'_S₀ : ∀ (t : ℝ) (m : Fin (2 * d + 1)), m ∈ S₀ → w' t m = w t m := by
    intro t m hm; simp [w', w, ε', hm]
  have hw'_Q₀ : ∀ (t : ℝ) (q : Fin (2 * d + 1)), q ∈ Q₀ → w' t q = (s * ε_hat q) • p t₀ q := by
    intro t q hq
    have hnotS : q ∉ S₀ := (Finset.mem_sdiff.1 hq).2
    have hq0 : q ≠ 0 := fun h => h0_not_Q₀ (h ▸ hq)
    simp [w', ε', hnotS, hp_indep_t t t₀ q hq0]
  have hev_each : ∀ i : Fin (2 * d + 1), ∀ᶠ δ in nhds (0 : ℝ),
      0 < δ → ∃ c : Fin (2 * d + 1) → ℝ,
        c i = 0 ∧ (∀ m, 0 ≤ c m) ∧ (∑ m, c m = 1) ∧ ∑ m, c m • w' (t₀ + δ) m = 0 := by
    intro i
    by_cases hiS : i ∈ S₀
    · refine Filter.Eventually.of_forall fun δ _ => ?_
      have hi_not_Q₀ : i ∉ Q₀ := fun h => (Finset.mem_sdiff.1 h).2 hiS
      have hβ_i : β i = 0 := hβ_out i hi_not_Q₀
      have htot_pos : 0 < ∑ m, β m := by
        have hle : β q_top ≤ ∑ m, β m :=
          Finset.single_le_sum (fun m _ => hβ_nn m) (Finset.mem_univ q_top)
        linarith [hβ_qtop]
      have hvec : ∑ m, β m • w' (t₀ + δ) m = 0 := by
        have hsub : ∑ m, β m • w' (t₀ + δ) m = ∑ q ∈ Q₀, β q • w' (t₀ + δ) q := by
          symm
          refine Finset.sum_subset (Finset.subset_univ Q₀) fun m _ hmQ => ?_
          rw [hβ_out m hmQ, zero_smul]
        rw [hsub]
        have hs_pull : ∑ q ∈ Q₀, β q • w' (t₀ + δ) q =
            s • ∑ q ∈ Q₀, β q • (ε_hat q • p t₀ q) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [hw'_Q₀ (t₀ + δ) q hq]
          ext j; simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [hs_pull, hβ_sum_Q₀, smul_zero]
      let tot := ∑ m, β m
      refine ⟨fun m => β m / tot, ?_, ?_, ?_, ?_⟩
      · simp [hβ_i]
      · intro m; exact div_nonneg (hβ_nn m) (le_of_lt htot_pos)
      · rw [← Finset.sum_div]; exact div_self (ne_of_gt htot_pos)
      · have : ∑ m, (β m / tot) • w' (t₀ + δ) m = tot⁻¹ • ∑ m, β m • w' (t₀ + δ) m := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun m _ => by rw [div_eq_inv_mul, mul_smul]
        rw [this, hvec, smul_zero]
    · have hiQ₀ : i ∈ Q₀ := Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hiS⟩
      have her_ne : (Q_neg'.erase i).Nonempty := by
        have hQn_ge2 : 2 ≤ Q_neg'.card := hQ_neg'_card
        apply Finset.card_pos.1
        by_cases hiQn : i ∈ Q_neg'
        · rw [Finset.card_erase_of_mem hiQn]; omega
        · rw [Finset.erase_eq_of_notMem hiQn]; omega
      obtain ⟨q_star, hq_star_er⟩ := her_ne
      have hq_ne_i : q_star ≠ i := (Finset.mem_erase.1 hq_star_er).1
      have hq_Qn : q_star ∈ Q_neg' := (Finset.mem_erase.1 hq_star_er).2
      have hq_Q₀ : q_star ∈ Q₀ := (Finset.mem_filter.1 hq_Qn).1
      have hq_not_S₀ : q_star ∉ S₀ := (Finset.mem_sdiff.1 hq_Q₀).2
      have hq_not_R : q_star ∉ R := fun h => hq_not_S₀ (hR_sub_S₀ h)
      have hq_ne_0 : q_star ≠ 0 := fun h => h0_not_Q₀ (h ▸ hq_Q₀)
      have hL_qstar_neg : L (w' t₀ q_star) < 0 := by
        rw [hw'_Q₀ t₀ q_star hq_Q₀]
        exact (Finset.mem_filter.1 hq_Qn).2
      let μ : ℝ := - L (w' t₀ q_star)
      have hμ_pos : 0 < μ := by dsimp [μ]; linarith
      let γ_R : ℝ → Fin (d - 1) → ℝ :=
        fun δ a => c₀ (eR a).1 - (c₀ 0 * δ / μ) * B_H.repr (w' t₀ q_star) (Sum.inl a)
      have hev_γ : ∀ᶠ δ in nhds (0 : ℝ), ∀ a : Fin (d - 1), 0 < γ_R δ a := by
        rw [Filter.eventually_all]
        intro a
        have hcont_γ : Continuous (fun δ => γ_R δ a) := by
          dsimp only [γ_R]
          exact continuous_const.sub
            (((continuous_const.mul continuous_id).div_const μ).mul continuous_const)
        have hpos0 : 0 < γ_R 0 a := by
          dsimp only [γ_R]
          simp only [mul_zero, zero_div, zero_mul, sub_zero]
          exact (Finset.mem_filter.1 (hR_sub_S₀ (eR a).2)).2
        exact hcont_γ.continuousAt.tendsto (isOpen_Ioi.mem_nhds hpos0)
      filter_upwards [hev_γ] with δ hγ_pos hδ_pos
      let c_raw : Fin (2 * d + 1) → ℝ := fun m =>
        if m = 0 then c₀ 0
        else if m = q_star then c₀ 0 * δ / μ
        else if hmR : m ∈ R then γ_R δ (eR.symm ⟨m, hmR⟩)
        else 0
      have hi_ne_0 : i ≠ 0 := fun h => hiS (h ▸ h0_mem)
      have hi_not_R : i ∉ R := fun h => hiS (hR_sub_S₀ h)
      have hc_raw_i : c_raw i = 0 := by
        dsimp only [c_raw]
        rw [if_neg hi_ne_0, if_neg hq_ne_i.symm, dif_neg hi_not_R]
      have hc_raw_nn : ∀ m, 0 ≤ c_raw m := by
        intro m
        dsimp only [c_raw]
        split_ifs with hm0 hmq hmR
        · exact le_of_lt hc₀_zero_pos
        · exact div_nonneg (mul_nonneg (le_of_lt hc₀_zero_pos) (le_of_lt hδ_pos)) (le_of_lt hμ_pos)
        · exact le_of_lt (hγ_pos _)
        · exact le_refl 0
      have hc_raw_0 : c_raw 0 = c₀ 0 := by simp [c_raw]
      have htot_pos : 0 < ∑ m, c_raw m := by
        have hle : c_raw 0 ≤ ∑ m, c_raw m :=
          Finset.single_le_sum (fun m _ => hc_raw_nn m) (Finset.mem_univ 0)
        linarith
      have hc_raw_vec : ∑ m, c_raw m • w' (t₀ + δ) m = 0 := by
        let U_supp : Finset (Fin (2 * d + 1)) := insert 0 (insert q_star R)
        have h0_not_ins : (0 : Fin (2 * d + 1)) ∉ insert q_star R := by
          simp [hq_ne_0.symm, h0_not_R]
        have hsub_U : ∑ m, c_raw m • w' (t₀ + δ) m = ∑ m ∈ U_supp, c_raw m • w' (t₀ + δ) m := by
          symm
          refine Finset.sum_subset (Finset.subset_univ U_supp) fun m _ hmU => ?_
          have hm0 : m ≠ 0 := fun h => hmU (h ▸ Finset.mem_insert_self _ _)
          have hmq : m ≠ q_star :=
            fun h => hmU (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          have hmR : m ∉ R :=
            fun h => hmU (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
          have hcz : c_raw m = 0 := by
            dsimp only [c_raw]
            rw [if_neg hm0, if_neg hmq, dif_neg hmR]
          rw [hcz, zero_smul]
        rw [hsub_U, Finset.sum_insert h0_not_ins, Finset.sum_insert hq_not_R]
        have hcr_q : c_raw q_star = c₀ 0 * δ / μ := by
          dsimp only [c_raw]
          rw [if_neg hq_ne_0, if_pos rfl]
        have hsum_R_part : ∑ r ∈ R, c_raw r • w' (t₀ + δ) r =
            ∑ a : Fin (d - 1), γ_R δ a • w t₀ (eR a).1 := by
          rw [← Finset.sum_attach R (fun r => c_raw r • w' (t₀ + δ) r),
            ← Finset.univ_eq_attach, ← Equiv.sum_comp eR]
          refine Finset.sum_congr rfl fun a _ => ?_
          have haR : (eR a).1 ∈ R := (eR a).2
          have ha0 : (eR a).1 ≠ 0 := fun h => h0_not_R (h ▸ haR)
          have haq : (eR a).1 ≠ q_star := fun h => hq_not_R (h ▸ haR)
          have hcra : c_raw (eR a).1 = γ_R δ a := by
            dsimp only [c_raw]
            rw [if_neg ha0, if_neg haq, dif_pos haR]
            simp
          rw [hcra, hw'_S₀ (t₀ + δ) (eR a).1 (hR_sub_S₀ haR)]
          simp [w, hp_indep_t (t₀ + δ) t₀ (eR a).1 ha0]
        have hw'_0_decomp : w' (t₀ + δ) 0 = w t₀ 0 + δ • (ε 0 • (y - v₀)) := by
          rw [hw'_S₀ (t₀ + δ) 0 h0_mem]
          ext j
          simp only [w, p, galePath, Fin.cons_zero, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
            smul_eq_mul]
          ring
        have hw'_q_decomp : w' (t₀ + δ) q_star =
            (∑ a : Fin (d - 1), B_H.repr (w' t₀ q_star) (Sum.inl a) • w t₀ (eR a).1) +
              (-μ) • (ε 0 • (y - v₀)) := by
          have h1 : w' (t₀ + δ) q_star = w' t₀ q_star := by
            rw [hw'_Q₀ (t₀ + δ) q_star hq_Q₀, hw'_Q₀ t₀ q_star hq_Q₀]
          rw [h1]
          have hrepr := B_H.sum_repr (w' t₀ q_star)
          rw [Fintype.sum_sum_type, (Finset.univ_unique : (Finset.univ : Finset Unit) = {()}),
            Finset.sum_singleton] at hrepr
          simp only [hBH_inl, hBH_inr, ← hL_apply] at hrepr
          have hmu_eq : L (w' t₀ q_star) = -μ := by dsimp [μ]; ring
          rw [hmu_eq] at hrepr
          exact hrepr.symm
        have hc0_w0 : c₀ 0 • w t₀ 0 = - ∑ a : Fin (d - 1), c₀ (eR a).1 • w t₀ (eR a).1 := by
          have h1 : c₀ 0 • w t₀ 0 = - ∑ r ∈ R, c₀ r • w t₀ r := eq_neg_of_add_eq_zero_left hR_sum
          rw [h1, ← Finset.sum_attach R (fun r => c₀ r • w t₀ r),
            ← Finset.univ_eq_attach, ← Equiv.sum_comp eR]
        rw [hc_raw_0, hcr_q, hsum_R_part, hw'_0_decomp, hw'_q_decomp, smul_add, hc0_w0]
        ext j
        simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Pi.zero_apply, γ_R]
        have hcancel_inr : c₀ 0 * (δ * (ε 0 * (y j - v₀ j))) +
            (c₀ 0 * δ / μ) * (-μ * (ε 0 * (y j - v₀ j))) = 0 := by
          have hdiv : (c₀ 0 * δ / μ) * (-μ) = -(c₀ 0 * δ) := by
            calc
              (c₀ 0 * δ / μ) * (-μ) = -((c₀ 0 * δ / μ) * μ) := by ring
              _ = -(c₀ 0 * δ) := by rw [div_mul_cancel₀ _ (ne_of_gt hμ_pos)]
          calc
            c₀ 0 * (δ * (ε 0 * (y j - v₀ j))) +
                (c₀ 0 * δ / μ) * (-μ * (ε 0 * (y j - v₀ j)))
                = (c₀ 0 * δ + (c₀ 0 * δ / μ) * (-μ)) * (ε 0 * (y j - v₀ j)) := by ring
            _ = 0 := by rw [hdiv]; ring
        have hcancel_R : - (∑ a : Fin (d - 1), c₀ (eR a).1 * w t₀ (eR a).1 j) +
            (c₀ 0 * δ / μ) * (∑ a : Fin (d - 1), B_H.repr (w' t₀ q_star) (Sum.inl a) *
              w t₀ (eR a).1 j) +
            (∑ a : Fin (d - 1), (c₀ (eR a).1 - (c₀ 0 * δ / μ) *
              B_H.repr (w' t₀ q_star) (Sum.inl a)) * w t₀ (eR a).1 j) = 0 := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_eq_zero fun a _ => by ring
        linarith
      let tot := ∑ m, c_raw m
      refine ⟨fun m => c_raw m / tot, ?_, ?_, ?_, ?_⟩
      · simp [hc_raw_i]
      · intro m; exact div_nonneg (hc_raw_nn m) (le_of_lt htot_pos)
      · rw [← Finset.sum_div]; exact div_self (ne_of_gt htot_pos)
      · have : ∑ m, (c_raw m / tot) • w' (t₀ + δ) m =
            tot⁻¹ • ∑ m, c_raw m • w' (t₀ + δ) m := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun m _ => by rw [div_eq_inv_mul, mul_smul]
        rw [this, hc_raw_vec, smul_zero]
  have hev_all : ∀ᶠ δ in nhds (0 : ℝ),
      ∀ i : Fin (2 * d + 1), 0 < δ → ∃ c : Fin (2 * d + 1) → ℝ,
        c i = 0 ∧ (∀ m, 0 ≤ c m) ∧ (∑ m, c m = 1) ∧ ∑ m, c m • w' (t₀ + δ) m = 0 :=
    Filter.eventually_all.2 hev_each
  obtain ⟨r_nhds, hr_pos, hr_nhds⟩ := Metric.eventually_nhds_iff.1 hev_all
  let δ : ℝ := min ((1 - t₀) / 2) (r_nhds / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_le1 : δ ≤ (1 - t₀) / 2 := min_le_left _ _
  have hδ_ler : δ ≤ r_nhds / 2 := min_le_right _ _
  have hdist : dist δ 0 < r_nhds := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    linarith
  refine ⟨t₀ + δ, ⟨by linarith [ht₀.1], by linarith⟩, by linarith, ?_⟩
  exact ⟨ε', hε', fun i => hr_nhds hdist i hδ_pos⟩

lemma gale_step {d : ℕ} (hd : 2 ≤ d)
    (v₀ y : Fin d → ℝ) (rest : Fin (2 * d) → (Fin d → ℝ))
    (hall : GenPosVec d (2 * d + 2) (Fin.cons v₀ (Fin.cons y rest)))
    (h0 : GaleReorientable d (galePath v₀ y rest 0)) :
    GaleReorientable d (galePath v₀ y rest 1) := by
  let T : Set ℝ := { t ∈ Set.Icc (0 : ℝ) 1 | WeaklyGale (galePath v₀ y rest t) }
  have hT_comp : IsCompact T := isCompact_weaklyGale_Icc v₀ y rest
  have h0_mem : (0 : ℝ) ∈ T :=
    ⟨⟨le_refl 0, zero_le_one⟩, (weaklyGale_iff_galeReorientable _).2 h0⟩
  let t₀ : ℝ := sSup T
  have ht₀_mem : t₀ ∈ T := hT_comp.sSup_mem ⟨0, h0_mem⟩
  rcases ht₀_mem with ⟨ht₀_Icc, hwg_t0⟩
  have ht₀_eq1 : t₀ = 1 := by
    by_contra hne1
    have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_Icc.2 hne1
    rcases hwg_t0 with ⟨ε, hε, hrel⟩
    choose c_fam hci hc_nn hc_sum1 hc_vec using hrel
    by_cases hall_top : ∀ i : Fin (2 * d + 1),
        Submodule.span ℝ ((fun m => ε m • galePath v₀ y rest t₀ m) ''
          (Finset.univ.filter (fun m => 0 < c_fam i m) : Set (Fin (2 * d + 1)))) = ⊤
    · obtain ⟨t₁, ht₁_Icc, ht₁_gt, hwg₁⟩ :=
        gale_step_case_all_span_top hd v₀ y rest ht₀_Icc ht₀_lt ε hε c_fam hci hc_nn hc_vec hall_top
      have hle : t₁ ≤ t₀ := le_csSup hT_comp.bddAbove ⟨ht₁_Icc, hwg₁⟩
      linarith
    · have ⟨i₀, hi₀_ne⟩ : ∃ i₀ : Fin (2 * d + 1),
          Submodule.span ℝ ((fun m => ε m • galePath v₀ y rest t₀ m) ''
            (Finset.univ.filter (fun m => 0 < c_fam i₀ m) : Set (Fin (2 * d + 1)))) ≠ ⊤ := by
        by_contra h
        exact hall_top fun i => Classical.not_not.1 fun hne => h ⟨i, hne⟩
      obtain ⟨t₁, ht₁_Icc, ht₁_gt, hwg₁⟩ :=
        gale_step_case_degenerate hd v₀ y rest hall ht₀_Icc ht₀_lt ε hε
          (c_fam i₀) (hc_nn i₀) (hc_sum1 i₀) (hc_vec i₀) hi₀_ne
      have hle : t₁ ≤ t₀ := le_csSup hT_comp.bddAbove ⟨ht₁_Icc, hwg₁⟩
      linarith
  rw [ht₀_eq1] at hwg_t0
  exact (weaklyGale_iff_galeReorientable _).1 hwg_t0

/-! ### Chaining `gale_step` and Final Theorem -/

lemma gale_reorient_equiv {d : ℕ} {g : Fin (2 * d + 1) → (Fin d → ℝ)}
    (σ : Fin (2 * d + 1) ≃ Fin (2 * d + 1))
    (h : GaleReorientable d (g ∘ σ)) :
    GaleReorientable d g := by
  rcases h with ⟨ε₀, hε₀, hrel₀⟩
  refine ⟨fun k => ε₀ (σ.symm k), fun k => hε₀ (σ.symm k), fun i => ?_⟩
  obtain ⟨c₀, hc₀_nn, ⟨m₀, hm₀_er, hm₀_pos⟩, hc₀_sum⟩ := hrel₀ (σ.symm i)
  refine ⟨fun k => c₀ (σ.symm k), ?_, ?_, ?_⟩
  · intro k hk
    have hne : σ.symm k ≠ σ.symm i :=
      fun heq => (Finset.mem_erase.1 hk).1 (σ.symm.injective heq)
    exact hc₀_nn (σ.symm k) (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)
  · refine ⟨σ m₀, ?_, ?_⟩
    · refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
      intro heq
      apply (Finset.mem_erase.1 hm₀_er).1
      simpa using congr_arg σ.symm heq
    · simpa using hm₀_pos
  · have her_map : Finset.univ.erase i = (Finset.univ.erase (σ.symm i)).map σ.toEmbedding := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro hne
        exact ⟨σ.symm k, fun heq => hne (by simpa using congr_arg σ heq), by simp⟩
      · rintro ⟨m, hne, rfl⟩ heq
        exact hne (by simpa using congr_arg σ.symm heq)
    rw [her_map, Finset.sum_map]
    convert hc₀_sum using 1
    refine Finset.sum_congr rfl fun m _ => ?_
    simp

lemma gale_reorient_of_joint_genPos {d : ℕ} (hd : 2 ≤ d)
    {u v : Fin (2 * d + 1) → (Fin d → ℝ)}
    (hjoint : JointGenPos d (2 * d + 1) (2 * d + 1) u v)
    (hu : GaleReorientable d u) :
    GaleReorientable d v := by
  let hyb : ℕ → Fin (2 * d + 1) → (Fin d → ℝ) :=
    fun m k => if k.1 < m then v k else u k
  have hhyb_0 : hyb 0 = u := by
    ext k j; simp [hyb]
  have hhyb_end : hyb (2 * d + 1) = v := by
    ext k j; simp [hyb, k.2]
  have hchain : ∀ m : ℕ, m ≤ 2 * d + 1 → GaleReorientable d (hyb m) := by
    intro m
    induction m with
    | zero =>
      intro _
      rwa [hhyb_0]
    | succ m ih =>
      intro hm1
      have hm_lt : m < 2 * d + 1 := by omega
      have ih_m : GaleReorientable d (hyb m) := ih (by omega)
      let k₀ : Fin (2 * d + 1) := ⟨m, hm_lt⟩
      let σ : Fin (2 * d + 1) ≃ Fin (2 * d + 1) := Equiv.swap 0 k₀
      let rest : Fin (2 * d) → (Fin d → ℝ) := fun r => hyb m (σ r.succ)
      have hpath0 : galePath (u k₀) (v k₀) rest 0 = hyb m ∘ σ := by
        ext k j
        refine Fin.cases ?_ ?_ k
        · have hσ0 : σ 0 = k₀ := Equiv.swap_apply_left 0 k₀
          have hnotlt : ¬ k₀.1 < m := by dsimp [k₀]; omega
          simp [galePath, hσ0, hyb, hnotlt]
        · intro r
          simp [galePath, rest]
      have hpath1 : galePath (u k₀) (v k₀) rest 1 = hyb (m + 1) ∘ σ := by
        ext k j
        refine Fin.cases ?_ ?_ k
        · have hσ0 : σ 0 = k₀ := Equiv.swap_apply_left 0 k₀
          have hlt : k₀.1 < m + 1 := by dsimp [k₀]; omega
          dsimp only [galePath, Fin.cons_zero, Function.comp_apply, hyb]
          rw [hσ0, if_pos hlt]
          simp
        · intro r
          have hrs_ne0 : r.succ ≠ 0 := Fin.succ_ne_zero r
          have hσ_ne : σ r.succ ≠ k₀ := by
            intro heq
            have hσ0 : σ 0 = k₀ := Equiv.swap_apply_left 0 k₀
            exact hrs_ne0 (σ.injective (heq.trans hσ0.symm))
          have hval_ne : (σ r.succ).1 ≠ m := fun hv => hσ_ne (Fin.ext hv)
          have hlt_iff : (σ r.succ).1 < m + 1 ↔ (σ r.succ).1 < m := by omega
          simp only [galePath, Fin.cons_succ, rest, Function.comp_apply, hyb]
          by_cases hlt_m : (σ r.succ).1 < m
          · rw [if_pos hlt_m, if_pos (hlt_iff.2 hlt_m)]
          · rw [if_neg hlt_m, if_neg (fun h => hlt_m (hlt_iff.1 h))]
      have hall : GenPosVec d (2 * d + 2) (Fin.cons (u k₀) (Fin.cons (v k₀) rest)) := by
        intro D hD
        let emb : Fin (2 * d + 2) → Fin (2 * d + 1) ⊕ Fin (2 * d + 1) :=
          Fin.cases (Sum.inl k₀) (Fin.cases (Sum.inr k₀) (fun r =>
            if (σ r.succ).1 < m then Sum.inr (σ r.succ) else Sum.inl (σ r.succ)))
        let untag : Fin (2 * d + 1) ⊕ Fin (2 * d + 1) → Fin (2 * d + 1) :=
          fun z => match z with | Sum.inl a => a | Sum.inr b => b
        have huntag_succ : ∀ r : Fin (2 * d), untag (emb r.succ.succ) = σ r.succ := by
          intro r
          simp only [emb, Fin.cases_succ]
          split_ifs <;> rfl
        have hσ_succ_ne : ∀ r : Fin (2 * d), σ r.succ ≠ k₀ := by
          intro r heq
          have hσ0 : σ 0 = k₀ := Equiv.swap_apply_left 0 k₀
          exact Fin.succ_ne_zero r (σ.injective (heq.trans hσ0.symm))
        have hemb_inj : Function.Injective emb := by
          intro a b
          refine Fin.cases ?_ (fun a' => ?_) a
          · refine Fin.cases (fun _ => rfl) (fun b' => ?_) b
            refine Fin.cases ?_ (fun r₂ => ?_) b'
            · intro hab
              have : (Sum.inl k₀ : Fin (2 * d + 1) ⊕ Fin (2 * d + 1)) = Sum.inr k₀ := hab
              simp at this
            · intro hab
              have hu := congr_arg untag hab
              have hu0 : untag (emb 0) = k₀ := rfl
              rw [hu0, huntag_succ r₂] at hu
              exact (hσ_succ_ne r₂ hu.symm).elim
          · refine Fin.cases ?_ (fun r₁ => ?_) a'
            · refine Fin.cases ?_ (fun b' => ?_) b
              · intro hab
                have : (Sum.inr k₀ : Fin (2 * d + 1) ⊕ Fin (2 * d + 1)) = Sum.inl k₀ := hab
                simp at this
              · refine Fin.cases (fun _ => rfl) (fun r₂ => ?_) b'
                intro hab
                have hu := congr_arg untag hab
                have hu1 : untag (emb (0 : Fin (2 * d + 1)).succ) = k₀ := rfl
                rw [hu1, huntag_succ r₂] at hu
                exact (hσ_succ_ne r₂ hu.symm).elim
            · refine Fin.cases ?_ (fun b' => ?_) b
              · intro hab
                have hu := congr_arg untag hab
                have hu0 : untag (emb 0) = k₀ := rfl
                rw [huntag_succ r₁, hu0] at hu
                exact (hσ_succ_ne r₁ hu).elim
              · refine Fin.cases ?_ (fun r₂ => ?_) b'
                · intro hab
                  have hu := congr_arg untag hab
                  have hu1 : untag (emb (0 : Fin (2 * d + 1)).succ) = k₀ := rfl
                  rw [huntag_succ r₁, hu1] at hu
                  exact (hσ_succ_ne r₁ hu).elim
                · intro hab
                  have hu := congr_arg untag hab
                  rw [huntag_succ r₁, huntag_succ r₂] at hu
                  have hr : r₁ = r₂ := Fin.succ_injective _ (σ.injective hu)
                  rw [hr]
        let combined : Fin (2 * d + 2) → (Fin d → ℝ) :=
          Fin.cons (u k₀) (Fin.cons (v k₀) rest)
        have hemb_val : ∀ idx : Fin (2 * d + 2),
            Sum.elim u v (emb idx) = combined idx := by
          intro idx
          refine Fin.cases rfl (fun idx' => ?_) idx
          refine Fin.cases rfl (fun r => ?_) idx'
          simp only [emb, combined, Fin.cases_succ, Fin.cons_succ, rest, hyb]
          split_ifs <;> rfl
        let D' : Finset (Fin (2 * d + 1) ⊕ Fin (2 * d + 1)) := D.map ⟨emb, hemb_inj⟩
        have hD'_card : D'.card = d := by simpa [D'] using hD
        have hli := hjoint D' hD'_card
        have hcomp := hli.comp
          (fun x : D => ⟨emb x.1, Finset.mem_map.2 ⟨x.1, x.2, rfl⟩⟩)
          (fun a b hab => Subtype.ext (hemb_inj (Subtype.mk.inj hab)))
        convert hcomp using 1
        ext x j
        exact congr_fun (hemb_val x.1).symm j
      have h0_reorient : GaleReorientable d (galePath (u k₀) (v k₀) rest 0) := by
        rw [hpath0]
        refine gale_reorient_equiv σ.symm ?_
        have hcomp_id : (hyb m ∘ σ) ∘ σ.symm = hyb m := by
          ext k j; simp
        rwa [hcomp_id]
      have h1_reorient := gale_step hd (u k₀) (v k₀) rest hall h0_reorient
      rw [hpath1] at h1_reorient
      exact gale_reorient_equiv σ h1_reorient
  rw [← hhyb_end]
  exact hchain (2 * d + 1) (le_refl _)

lemma jointGenPos_symm {d n m : ℕ} {u : Fin n → (Fin d → ℝ)} {v : Fin m → (Fin d → ℝ)}
    (h : JointGenPos d n m u v) :
    JointGenPos d m n v u := by
  intro D hD
  let e : Fin m ⊕ Fin n ≃ Fin n ⊕ Fin m := Equiv.sumComm (Fin m) (Fin n)
  let D' : Finset (Fin n ⊕ Fin m) := D.map e.toEmbedding
  have hD'_card : D'.card = d := by simpa [D'] using hD
  have hli := h D' hD'_card
  have hcomp := hli.comp
    (fun x : D => ⟨e x.1, Finset.mem_map.2 ⟨x.1, x.2, rfl⟩⟩)
    (fun a b hab => Subtype.ext (e.injective (Subtype.mk.inj hab)))
  convert hcomp using 1
  ext x j
  rcases x with ⟨a | b, hx⟩ <;> rfl

lemma gale_reorient {d : ℕ} (hd : 2 ≤ d) (g : Fin (2 * d + 1) → (Fin d → ℝ))
    (hg : GenPosVec d (2 * d + 1) g) :
    GaleReorientable d g := by
  obtain ⟨h, hj_base, hj_g⟩ :=
    exists_intermediate_genPos hd (g_base d) g (g_base_genPos d) hg
  have hh_reorient : GaleReorientable d h :=
    gale_reorient_of_joint_genPos hd hj_base (g_base_reorientable hd)
  exact gale_reorient_of_joint_genPos hd (jointGenPos_symm hj_g) hh_reorient

end LarmanProof

theorem OMA.solution : OMA.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2.H1 := by
  intro d hd x hx
  exact LarmanProof.projToConvex_of_gale_reorient hd
    (fun g hg => LarmanProof.gale_reorient hd g hg) x hx
