import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4

namespace Scratch42120H1

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R1
open scoped Classical Finset
lemma min_degree_core {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    {δ : ℝ} (hδ : 0 < δ) (hAcard : δ * (S.card : ℝ) ^ 2 ≤ A.card) :
    ∃ S' ⊆ S, ∃ A' ⊆ A,
      (δ / 2) * (S.card : ℝ) ^ 2 ≤ A'.card ∧
      (∀ L ∈ A', S.filter (fun p => p ∈ L) ⊆ S') ∧
      (∀ p ∈ S', (δ / 2) * (S.card : ℝ) ≤ (A'.filter (fun L => p ∈ L)).card) := by
  let η : ℝ := δ / 2
  have hη : 0 < η := by grind
  let Aind (X : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) :=
    A.filter (fun L => S.filter (fun p => p ∈ L) ⊆ X)
  let valid (X : Finset ℝ²) : Prop :=
    η * (S.card : ℝ) ^ 2 ≤ (Aind X).card - η * (S.card : ℝ) * (X.card : ℝ)
  have hAindS : Aind S = A := by aesop
  have hvalidS : valid S := by grind
  let C := S.powerset.filter valid
  have hCne : C.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self S, hvalidS⟩⟩
  obtain ⟨S', hS'C, hS'min⟩ := Finset.exists_min_image C Finset.card hCne
  obtain ⟨hS'pow, hS'valid⟩ := Finset.mem_filter.mp hS'C
  have hS'sub : S' ⊆ S := Finset.mem_powerset.mp hS'pow
  refine ⟨S', hS'sub, Aind S', Finset.filter_subset _ A, ?_, ?_, ?_⟩
  · have hnn : 0 ≤ η * (S.card : ℝ) * (S'.card : ℝ) := by positivity
    dsimp [valid, η] at hS'valid hnn ⊢
    linarith
  · aesop
  · intro p hpS'
    by_contra hlt
    push Not at hlt
    let X := S'.erase p
    have hXsub : X ⊆ S := (Finset.erase_subset p S').trans hS'sub
    have hXcard_nat : X.card + 1 = S'.card := by
      have hpos : 0 < S'.card := Finset.card_pos.mpr ⟨p, hpS'⟩
      rw [Finset.card_erase_of_mem hpS']
      omega
    have hXcard_real : (X.card : ℝ) + 1 = (S'.card : ℝ) := by exact_mod_cast hXcard_nat
    have hsubA : Aind S' ⊆ Aind X ∪ (Aind S').filter (fun L => p ∈ L) := by
      intro L hL
      by_cases hpL : p ∈ L
      · aesop
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hL).1, ?_⟩)
        intro q hq
        have hqS' : q ∈ S' := (Finset.mem_filter.mp hL).2 hq
        have hqL : q ∈ L := (Finset.mem_filter.mp hq).2
        have hqp : q ≠ p := fun heq => hpL (heq ▸ hqL)
        exact Finset.mem_erase.mpr ⟨hqp, hqS'⟩
    have hcard_le : (Aind S').card ≤ (Aind X).card + ((Aind S').filter (fun L => p ∈ L)).card :=
      (Finset.card_le_card hsubA).trans (Finset.card_union_le _ _)
    have hcard_real : ((Aind S').card : ℝ) ≤
        ((Aind X).card : ℝ) + (((Aind S').filter (fun L => p ∈ L)).card : ℝ) := by
      exact_mod_cast hcard_le
    have hvalidX : valid X := by
      dsimp [valid, η] at hS'valid ⊢
      nlinarith
    have hXC : X ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hXsub, hvalidX⟩
    have hle : S'.card ≤ X.card := hS'min X hXC
    omega

lemma chebyshev_pairs {U : Finset ℝ²} {D : ℕ} (hD : 0 < D)
    {I : Finset (AffineSubspace ℝ ℝ²)}
    (pair : AffineSubspace ℝ ℝ² → Finset ℝ²)
    (hsub : ∀ L ∈ I, pair L ⊆ U)
    (hcard : ∀ L ∈ I, (pair L).card = 2)
    (hdisj : (I : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pair)
    (hM : 64 * D ^ 2 ≤ I.card) :
    let Ω := ↥U → Fin D
    let B (f : Ω) : Finset ℝ² := U.filter (fun u => ∃ h : u ∈ U, f ⟨u, h⟩ = ⟨0, hD⟩)
    32 * (Finset.univ.filter (fun f : Ω => (I.filter (fun L => pair L ⊆ B f)).card < 2)).card ≤
      Fintype.card Ω := by
  intro Ω B
  have hB_cnt : ∀ R : Finset ℝ², R ⊆ U →
      D ^ R.card * (Finset.univ.filter (fun f : Ω => R ⊆ B f)).card = Fintype.card Ω := by
    intro R hRU
    let ι : (↥(U \ R) → Fin D) → Ω := fun g x =>
      if hx : (x : ℝ²) ∈ R then ⟨0, hD⟩
      else g ⟨x, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
    have hinj : Function.Injective ι := by
      intro g₁ g₂ h
      funext y
      have hy := Finset.mem_sdiff.mp y.2
      have hx := congr_fun h ⟨y.1, hy.1⟩
      grind
    have himg : Finset.univ.image ι = Finset.univ.filter (fun f : Ω => R ⊆ B f) := by
      ext f
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨g, rfl⟩ u huR
        refine Finset.mem_filter.mpr ⟨hRU huR, hRU huR, ?_⟩
        simp only [ι, dif_pos huR]
      · intro hRB
        refine ⟨fun y => f ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩, ?_⟩
        funext x
        by_cases hxR : (x : ℝ²) ∈ R
        · simp only [ι, dif_pos hxR]
          have hmem := Finset.mem_filter.mp (hRB hxR)
          exact hmem.2.2.symm
        · simp only [ι, dif_neg hxR]
    have hcard_f : (Finset.univ.filter (fun f : Ω => R ⊆ B f)).card = D ^ (U \ R).card := by
      rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ]
      simp
    have hadd : R.card + (U \ R).card = U.card := by grind [add_comm, Finset.card_sdiff_add_card_eq_card]
    rw [hcard_f, ← pow_add, hadd]
    simp [Ω, Fintype.card_fin]
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hD2pos : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
  let ind (L : AffineSubspace ℝ ℝ²) (f : Ω) : ℝ := if pair L ⊆ B f then 1 else 0
  let X (f : Ω) : ℝ := ∑ L ∈ I, ind L f
  have hX_eq : ∀ f : Ω, X f = ((I.filter (fun L => pair L ⊆ B f)).card : ℝ) := by aesop
  have hsum_ind : ∀ L ∈ I, ∑ f : Ω, ind L f = (Fintype.card Ω : ℝ) / (D : ℝ) ^ 2 := by
    intro L hL
    have hc := hB_cnt (pair L) (hsub L hL)
    rw [hcard L hL] at hc
    have hcR : (D : ℝ) ^ 2 * ((Finset.univ.filter (fun f : Ω => pair L ⊆ B f)).card : ℝ) =
        (Fintype.card Ω : ℝ) := by exact_mod_cast hc
    simp only [ind, Finset.sum_boole]
    field_simp [hDpos.ne']
    linarith
  have hsum_pair : ∀ L₁ ∈ I, ∀ L₂ ∈ I, L₁ ≠ L₂ →
      ∑ f : Ω, ind L₁ f * ind L₂ f = (Fintype.card Ω : ℝ) / (D : ℝ) ^ 4 := by
    intro L₁ hL₁ L₂ hL₂ hne
    have hU12 : pair L₁ ∪ pair L₂ ⊆ U := Finset.union_subset (hsub L₁ hL₁) (hsub L₂ hL₂)
    have hd12 : Disjoint (pair L₁) (pair L₂) := hdisj hL₁ hL₂ hne
    have hc4 : (pair L₁ ∪ pair L₂).card = 4 := by aesop
    have hc := hB_cnt (pair L₁ ∪ pair L₂) hU12
    rw [hc4] at hc
    have hcR : (D : ℝ) ^ 4 * ((Finset.univ.filter (fun f : Ω => pair L₁ ∪ pair L₂ ⊆ B f)).card : ℝ) =
        (Fintype.card Ω : ℝ) := by exact_mod_cast hc
    have hprod_eq : ∀ f : Ω, ind L₁ f * ind L₂ f = if pair L₁ ∪ pair L₂ ⊆ B f then (1 : ℝ) else 0 := by grind
    simp_rw [hprod_eq]
    simp only [Finset.sum_boole]
    field_simp [hDpos.ne']
    linarith
  have hEX : ∑ f : Ω, X f = (I.card : ℝ) * ((Fintype.card Ω : ℝ) / (D : ℝ) ^ 2) := by
    dsimp only [X]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun L hL => hsum_ind L hL]
    simp
  have hEX2 : ∑ f : Ω, (X f) ^ 2 ≤
      (I.card : ℝ) * ((Fintype.card Ω : ℝ) / (D : ℝ) ^ 2) +
      (I.card : ℝ) ^ 2 * ((Fintype.card Ω : ℝ) / (D : ℝ) ^ 4) := by
    have hexpand : ∑ f : Ω, (X f) ^ 2 =
        ∑ L₁ ∈ I, ∑ L₂ ∈ I, ∑ f : Ω, ind L₁ f * ind L₂ f := by
      calc ∑ f : Ω, (X f) ^ 2
          = ∑ f : Ω, ∑ L₁ ∈ I, ∑ L₂ ∈ I, ind L₁ f * ind L₂ f := by
              refine Finset.sum_congr rfl fun f _ => ?_
              rw [sq, Finset.sum_mul_sum]
        _ = ∑ L₁ ∈ I, ∑ f : Ω, ∑ L₂ ∈ I, ind L₁ f * ind L₂ f := Finset.sum_comm
        _ = ∑ L₁ ∈ I, ∑ L₂ ∈ I, ∑ f : Ω, ind L₁ f * ind L₂ f :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hexpand]
    have hinner : ∀ L₁ ∈ I,
        ∑ L₂ ∈ I, ∑ f : Ω, ind L₁ f * ind L₂ f ≤
          (Fintype.card Ω : ℝ) / (D : ℝ) ^ 2 +
          (I.card : ℝ) * ((Fintype.card Ω : ℝ) / (D : ℝ) ^ 4) := by
      intro L₁ hL₁
      rw [← Finset.add_sum_erase _ _ hL₁]
      have hdiag : ∑ f : Ω, ind L₁ f * ind L₁ f = (Fintype.card Ω : ℝ) / (D : ℝ) ^ 2 := by
        have hsq : ∀ f : Ω, ind L₁ f * ind L₁ f = ind L₁ f := by grind
        simp_rw [hsq]
        exact hsum_ind L₁ hL₁
      have hoff : ∑ L₂ ∈ I.erase L₁, ∑ f : Ω, ind L₁ f * ind L₂ f =
          ((I.erase L₁).card : ℝ) * ((Fintype.card Ω : ℝ) / (D : ℝ) ^ 4) := by
        rw [Finset.sum_congr rfl fun L₂ hL₂ =>
          hsum_pair L₁ hL₁ L₂ (Finset.mem_of_mem_erase hL₂) (Finset.ne_of_mem_erase hL₂).symm]
        simp
      rw [hdiag, hoff]
      have hle_card : ((I.erase L₁).card : ℝ) ≤ (I.card : ℝ) := by simp_all
      have hnn : 0 ≤ (Fintype.card Ω : ℝ) / (D : ℝ) ^ 4 := by positivity
      nlinarith
    calc ∑ L₁ ∈ I, ∑ L₂ ∈ I, ∑ f : Ω, ind L₁ f * ind L₂ f
        ≤ ∑ _L₁ ∈ I, ((Fintype.card Ω : ℝ) / (D : ℝ) ^ 2 +
            (I.card : ℝ) * ((Fintype.card Ω : ℝ) / (D : ℝ) ^ 4)) :=
          Finset.sum_le_sum hinner
      _ = (I.card : ℝ) * ((Fintype.card Ω : ℝ) / (D : ℝ) ^ 2) +
          (I.card : ℝ) ^ 2 * ((Fintype.card Ω : ℝ) / (D : ℝ) ^ 4) := by
          simp; ring
  let μ : ℝ := (I.card : ℝ) / (D : ℝ) ^ 2
  have hμ64 : 64 ≤ μ := by
    have hMR : 64 * (D : ℝ) ^ 2 ≤ (I.card : ℝ) := by exact_mod_cast hM
    dsimp only [μ]
    rw [le_div_iff₀ hD2pos]
    omega
  have hvar : ∑ f : Ω, (X f - μ) ^ 2 ≤ (Fintype.card Ω : ℝ) * μ := by
    have hexp : ∑ f : Ω, (X f - μ) ^ 2 =
        (∑ f : Ω, (X f) ^ 2) - 2 * μ * (∑ f : Ω, X f) + (Fintype.card Ω : ℝ) * μ ^ 2 := by
      have h1 : ∀ f : Ω, (X f - μ) ^ 2 = (X f) ^ 2 - 2 * μ * X f + μ ^ 2 := fun f => by ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    rw [hexp, hEX]
    dsimp only [μ] at hEX2 ⊢
    have hcancel :
        (I.card : ℝ) * ((Fintype.card Ω : ℝ) / (D : ℝ) ^ 2) +
          (I.card : ℝ) ^ 2 * ((Fintype.card Ω : ℝ) / (D : ℝ) ^ 4) -
        2 * ((I.card : ℝ) / (D : ℝ) ^ 2) * ((I.card : ℝ) * ((Fintype.card Ω : ℝ) / (D : ℝ) ^ 2)) +
        (Fintype.card Ω : ℝ) * ((I.card : ℝ) / (D : ℝ) ^ 2) ^ 2 =
        (Fintype.card Ω : ℝ) * ((I.card : ℝ) / (D : ℝ) ^ 2) := by
      field_simp [hDpos.ne']
      ring
    linarith
  let Bad := Finset.univ.filter (fun f : Ω => (I.filter (fun L => pair L ⊆ B f)).card < 2)
  have hbad_sum : (Bad.card : ℝ) * (μ - 1) ^ 2 ≤ ∑ f : Ω, (X f - μ) ^ 2 := by
    calc (Bad.card : ℝ) * (μ - 1) ^ 2
        = ∑ _f ∈ Bad, (μ - 1) ^ 2 := by simp
      _ ≤ ∑ f ∈ Bad, (X f - μ) ^ 2 := by
          apply Finset.sum_le_sum
          intro f hf
          have hlt2 : (I.filter (fun L => pair L ⊆ B f)).card < 2 := (Finset.mem_filter.mp hf).2
          have hle1 : X f ≤ 1 := by simp_all
          nlinarith
      _ ≤ ∑ f : Ω, (X f - μ) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun f => sq_nonneg _
  have h32 : 32 * (Bad.card : ℝ) ≤ (Fintype.card Ω : ℝ) := by
    have hquad : 32 * μ ≤ (μ - 1) ^ 2 := by nlinarith
    nlinarith
  exact_mod_cast h32

lemma markov_sample_size {U : Finset ℝ²} {D n : ℕ} (hDpos : 0 < D) (hn_pos : 0 < n)
    (hUn : U.card ≤ n) :
    let Ω := ↥U → Fin D
    let B (f : Ω) : Finset ℝ² := U.filter (fun u => ∃ h : u ∈ U, f ⟨u, h⟩ = ⟨0, hDpos⟩)
    4 * (Finset.univ.filter (fun f : Ω => ¬ ((B f).card * D ≤ 4 * n))).card ≤ Fintype.card Ω := by
  intro Ω B
  have hB_sum : ∑ f : Ω, (B f).card * D = U.card * Fintype.card Ω := by
    have h1 : ∀ u ∈ U, D * (Finset.univ.filter (fun f : Ω => u ∈ B f)).card = Fintype.card Ω := by
      intro u huU
      let ι : (↥(U.erase u) → Fin D) → Ω := fun g x =>
        if hx : (x : ℝ²) = u then ⟨0, hDpos⟩
        else g ⟨x, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
      have hinj : Function.Injective ι := by
        intro g₁ g₂ h
        funext y
        have hy := Finset.mem_erase.mp y.2
        have hx := congr_fun h ⟨y.1, hy.2⟩
        grind
      have himg : Finset.univ.image ι = Finset.univ.filter (fun f : Ω => u ∈ B f) := by
        ext f
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · aesop
        · intro huB
          refine ⟨fun y => f ⟨y.1, (Finset.mem_erase.mp y.2).2⟩, ?_⟩
          funext x
          by_cases hxu : (x : ℝ²) = u
          · aesop
          · simp only [ι, dif_neg hxu]
      have hc : (Finset.univ.filter (fun f : Ω => u ∈ B f)).card = D ^ (U.erase u).card := by
        rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ]
        simp
      have hadd : 1 + (U.erase u).card = U.card := by
        have hpos : 0 < U.card := Finset.card_pos.mpr ⟨u, huU⟩
        rw [Finset.card_erase_of_mem huU]
        omega
      rw [hc, show D * D ^ (U.erase u).card = D ^ (1 + (U.erase u).card) by rw [pow_add, pow_one], hadd]
      simp [Ω]
    have hbip : (∑ u ∈ U, (Finset.univ.filter (fun f : Ω => u ∈ B f)).card) =
        ∑ f : Ω, (U.filter (fun u => u ∈ B f)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun u f => u ∈ B f)
    have hfltB : ∀ f : Ω, U.filter (fun u => u ∈ B f) = B f := fun f => by grind
    calc ∑ f : Ω, (B f).card * D
        = D * ∑ f : Ω, (B f).card := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = D * ∑ f : Ω, (U.filter (fun u => u ∈ B f)).card := by simp_rw [hfltB]
      _ = D * ∑ u ∈ U, (Finset.univ.filter (fun f : Ω => u ∈ B f)).card := by rw [hbip]
      _ = ∑ u ∈ U, D * (Finset.univ.filter (fun f : Ω => u ∈ B f)).card := Finset.mul_sum ..
      _ = ∑ _u ∈ U, Fintype.card Ω := Finset.sum_congr rfl h1
      _ = U.card * Fintype.card Ω := by simp
  let Big := Finset.univ.filter (fun f : Ω => ¬ ((B f).card * D ≤ 4 * n))
  have h1 : Big.card * (4 * n) ≤ ∑ f ∈ Big, (B f).card * D := by
    calc Big.card * (4 * n)
        = ∑ _f ∈ Big, (4 * n) := by simp
      _ ≤ ∑ f ∈ Big, (B f).card * D := by
          apply Finset.sum_le_sum
          intro f hf
          have hnot := (Finset.mem_filter.mp hf).2
          omega
  have h2 : ∑ f ∈ Big, (B f).card * D ≤ ∑ f : Ω, (B f).card * D :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have h3 : Big.card * (4 * n) ≤ n * Fintype.card Ω := by nlinarith
  have h4 : n * (4 * Big.card) ≤ n * Fintype.card Ω := by linarith
  exact Nat.le_of_mul_le_mul_left h4 hn_pos

lemma exists_good_sample {Ω : Type*} [Fintype Ω] (hΩpos : 0 < Fintype.card Ω)
    {A' : Finset (AffineSubspace ℝ ℝ²)} (hA'pos : 0 < A'.card)
    (Fgen : Ω → Finset (AffineSubspace ℝ ℝ²)) (hFsub : ∀ f, Fgen f ⊆ A')
    (Pgood : Ω → Prop)
    (hBig_le : 4 * (Finset.univ.filter (fun f : Ω => ¬ Pgood f)).card ≤ Fintype.card Ω)
    (hline_good : ∀ L ∈ A', 7 * Fintype.card Ω ≤ 8 * (Finset.univ.filter (fun f : Ω => L ∈ Fgen f)).card) :
    ∃ f : Ω, Pgood f ∧ A'.card ≤ 2 * (Fgen f).card := by
  let Good := Finset.univ.filter Pgood
  let Big := Finset.univ.filter (fun f : Ω => ¬ Pgood f)
  have hF_sum : 7 * A'.card * Fintype.card Ω ≤ 8 * ∑ f : Ω, (Fgen f).card := by
    have hbip : (∑ L ∈ A', (Finset.univ.filter (fun f : Ω => L ∈ Fgen f)).card) =
        ∑ f : Ω, (A'.filter (fun L => L ∈ Fgen f)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L f => L ∈ Fgen f)
    have hfltF : ∀ f : Ω, A'.filter (fun L => L ∈ Fgen f) = Fgen f := fun f => by aesop
    calc 7 * A'.card * Fintype.card Ω
        = ∑ _L ∈ A', 7 * Fintype.card Ω := by simp; ring
      _ ≤ ∑ L ∈ A', 8 * (Finset.univ.filter (fun f : Ω => L ∈ Fgen f)).card :=
          Finset.sum_le_sum hline_good
      _ = 8 * ∑ L ∈ A', (Finset.univ.filter (fun f : Ω => L ∈ Fgen f)).card := by rw [Finset.mul_sum]
      _ = 8 * ∑ f : Ω, (A'.filter (fun L => L ∈ Fgen f)).card := by rw [hbip]
      _ = 8 * ∑ f : Ω, (Fgen f).card := by simp_rw [hfltF]
  have hsum_split : ∑ f : Ω, (Fgen f).card =
      (∑ f ∈ Good, (Fgen f).card) + (∑ f ∈ Big, (Fgen f).card) := by
    simpa [Good, Big] using
      (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset Ω))
        (p := Pgood) (f := fun f : Ω => (Fgen f).card)).symm
  have hBig_F : ∑ f ∈ Big, (Fgen f).card ≤ Big.card * A'.card := by
    calc ∑ f ∈ Big, (Fgen f).card
        ≤ ∑ _f ∈ Big, A'.card := Finset.sum_le_sum fun f _ => Finset.card_le_card (hFsub f)
      _ = Big.card * A'.card := by simp
  by_contra h
  push Not at h
  have hle : 8 * ∑ f ∈ Good, (Fgen f).card ≤ 4 * Good.card * A'.card := by
    calc 8 * ∑ f ∈ Good, (Fgen f).card
        = 4 * ∑ f ∈ Good, (2 * (Fgen f).card) := by grind [Finset.mul_sum, Finset.sum_congr]
      _ ≤ 4 * ∑ _f ∈ Good, A'.card :=
          Nat.mul_le_mul_left 4 (Finset.sum_le_sum fun f hf => Nat.le_of_lt (h f (Finset.mem_filter.mp hf).2))
      _ = 4 * Good.card * A'.card := by simp; ring
  have hGood_le : Good.card ≤ Fintype.card Ω := by grind
  nlinarith

lemma marked_anchor_sampling :
    ∀ δ : ℝ, 0 < δ → ∃ t C N : ℕ, 0 < t ∧
      ∀ S U : Finset ℝ², N ≤ S.card → U ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), δ * (S.card : ℝ)^2 ≤ A.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          3 ≤ (U.filter (fun p => p ∈ L)).card) →
        ∃ T ⊆ S, ∃ B ⊆ T, B ⊆ U ∧ B.card ^ 2 ≤ C * S.card ∧
          (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
            a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
            p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) ∧
          ∃ F ⊆ A, S.card ^ 2 ≤ t * F.card ∧
            ∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
  intro δ hδ
  let t : ℕ := Nat.ceil (4 / δ) + 1
  let K : ℕ := Nat.ceil (128 / δ) + 1
  let C : ℕ := 256 * K ^ 2
  let N : ℕ := (2 * K) ^ 2
  refine ⟨t, C, N, Nat.succ_pos _, ?_⟩
  intro S U hSN hUS _ A hAcard hA
  let n : ℕ := S.card
  have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hK_sq : 128 ≤ δ * (K : ℝ) ^ 2 := by
    have h1 : 128 / δ ≤ (K : ℝ) := by
      have := Nat.le_ceil (128 / δ)
      grind
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have h2 : 128 ≤ (K : ℝ) * δ := (div_le_iff₀ hδ).mp h1
    nlinarith
  have hn_pos : 0 < n := by grind
  -- Step 1: Pass to minimum-degree core (S', A')
  obtain ⟨S', hS'S, A', hA'A, hA'card, hA'sub, hA'deg⟩ := min_degree_core hδ hAcard
  have hA'pos : 0 < A'.card := by
    have hposR : (0 : ℝ) < (A'.card : ℝ) := by
      have hnR : (0 : ℝ) < (n : ℝ) := by positivity
      nlinarith
    exact_mod_cast hposR
  -- Step 2: Set sampling parameter D = sqrt(n) / K
  let D : ℕ := Nat.sqrt n / K
  have hsqrt_ge : 2 * K ≤ Nat.sqrt n := (Nat.le_sqrt).mpr (by
    dsimp only [n, N] at hSN ⊢
    nlinarith)
  have hD_ge2 : 2 ≤ D := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  have hDpos : 0 < D := by omega
  have hKD_le : K * D ≤ Nat.sqrt n := Nat.mul_div_le (Nat.sqrt n) K
  have hD2_le : 64 * D ^ 2 ≤ (δ / 2) * (n : ℝ) := by
    have h1 : (K * D) ^ 2 ≤ n := by
      rw [sq]
      exact (Nat.le_sqrt).mp hKD_le
    have h1R : (K : ℝ) ^ 2 * (D : ℝ) ^ 2 ≤ (n : ℝ) := by
      have : ((K * D) ^ 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      grind
    nlinarith
  have hn_le_KD : n ≤ 16 * K ^ 2 * D ^ 2 := by
    have h1 : Nat.sqrt n < K * (D + 1) := by
      have hlt := Nat.lt_mul_div_succ (Nat.sqrt n) (by omega : 0 < K)
      omega
    have h2 : Nat.sqrt n ≤ 2 * K * D := by nlinarith
    have h3 : n < (Nat.sqrt n + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt n
      grind
    nlinarith
  -- Step 3: Product space Ω = (↥U → Fin D)
  let Ω := ↥U → Fin D
  let B (f : Ω) : Finset ℝ² := U.filter (fun u => ∃ h : u ∈ U, f ⟨u, h⟩ = ⟨0, hDpos⟩)
  let Tgen (f : Ω) : Finset ℝ² :=
    S.filter (fun p => p ∈ B f ∨ ∃ a ∈ B f, ∃ b ∈ B f, ∃ c ∈ B f, ∃ d ∈ B f,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
  let Fgen (f : Ω) : Finset (AffineSubspace ℝ ℝ²) :=
    A'.filter (fun L => L ∈ linesWithPointsFor 4 (Tgen f : Set ℝ²))
  have hΩpos : 0 < Fintype.card Ω := by
    simp only [Ω, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    grind
  -- Step 4: Every point p ∈ S' fails to lie in Tgen f for at most |Ω| / 32 colorings f
  have hpt_bad : ∀ p ∈ S',
      32 * (Finset.univ.filter (fun f : Ω => p ∉ Tgen f)).card ≤ Fintype.card Ω := by
    intro p hpS'
    let I := A'.filter (fun L => p ∈ L)
    have hIcard : 64 * D ^ 2 ≤ I.card := by
      have hd : (δ / 2) * (n : ℝ) ≤ (I.card : ℝ) := hA'deg p hpS'
      have h64 : (64 * D ^ 2 : ℝ) ≤ (I.card : ℝ) := by linarith
      exact_mod_cast h64
    have htwo : ∀ L ∈ I, 2 ≤ ((U.erase p).filter (fun q => q ∈ L)).card := by
      intro L hLI
      have hLA : L ∈ A := hA'A (Finset.mem_filter.mp hLI).1
      have h3 : 3 ≤ (U.filter (fun q => q ∈ L)).card := (hA L hLA).2
      have hflt : (U.erase p).filter (fun q => q ∈ L) = (U.filter (fun q => q ∈ L)).erase p := by grind
      rw [hflt]
      have hle := Finset.pred_card_le_card_erase (s := U.filter (fun q => q ∈ L)) (a := p)
      omega
    let pair (L : AffineSubspace ℝ ℝ²) : Finset ℝ² :=
      if h : L ∈ I then (Finset.exists_subset_card_eq (htwo L h)).choose else ∅
    have hpair_sub : ∀ L ∈ I, pair L ⊆ (U.erase p).filter (fun q => q ∈ L) := fun L hL => by
      simp only [pair, dif_pos hL]
      grind
    have hpair_card : ∀ L ∈ I, (pair L).card = 2 := fun L hL => by grind
    have hpair_U : ∀ L ∈ I, pair L ⊆ U := fun L hL =>
      (hpair_sub L hL).trans ((Finset.filter_subset _ _).trans (Finset.erase_subset p U))
    have hpair_disj : (I : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pair := by
      intro L₁ hL₁ L₂ hL₂ hne
      refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
      have hq1' := Finset.mem_filter.mp (hpair_sub L₁ hL₁ hq1)
      have hq2' := Finset.mem_filter.mp (hpair_sub L₂ hL₂ hq2)
      have hqp : q ≠ p := (Finset.mem_erase.mp hq1'.1).1
      have hL1p : p ∈ L₁ := (Finset.mem_filter.mp hL₁).2
      have hL2p : p ∈ L₂ := (Finset.mem_filter.mp hL₂).2
      have hL1A : L₁ ∈ A := hA'A (Finset.mem_filter.mp hL₁).1
      have hL2A : L₂ ∈ A := hA'A (Finset.mem_filter.mp hL₂).1
      have h1 : line[ℝ, p, q] = L₁ := line_through (hA L₁ hL1A).1 hL1p hq1'.2 hqp.symm
      have h2 : line[ℝ, p, q] = L₂ := line_through (hA L₂ hL2A).1 hL2p hq2'.2 hqp.symm
      grind
    have hcheb := chebyshev_pairs hDpos pair hpair_U hpair_card hpair_disj hIcard
    have hbad_sub : Finset.univ.filter (fun f : Ω => p ∉ Tgen f) ⊆
        Finset.univ.filter (fun f : Ω => (I.filter (fun L => pair L ⊆ B f)).card < 2) := by
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      by_contra hge
      push Not at hge
      apply hf
      obtain ⟨L₁, hL₁, L₂, hL₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (I.filter (fun L => pair L ⊆ B f)).card)
      obtain ⟨hL₁I, hP1B⟩ := Finset.mem_filter.mp hL₁
      obtain ⟨hL₂I, hP2B⟩ := Finset.mem_filter.mp hL₂
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by rw [hpair_card L₁ hL₁I]; omega)
      obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp (by rw [hpair_card L₂ hL₂I]; omega)
      have haL1 : a ∈ L₁ := (Finset.mem_filter.mp (hpair_sub L₁ hL₁I ha)).2
      have hbL1 : b ∈ L₁ := (Finset.mem_filter.mp (hpair_sub L₁ hL₁I hb)).2
      have hcL2 : c ∈ L₂ := (Finset.mem_filter.mp (hpair_sub L₂ hL₂I hc)).2
      have hdL2 : d ∈ L₂ := (Finset.mem_filter.mp (hpair_sub L₂ hL₂I hd)).2
      have hline1 : line[ℝ, a, b] = L₁ :=
        line_through (hA L₁ (hA'A (Finset.mem_filter.mp hL₁I).1)).1 haL1 hbL1 hab
      have hline2 : line[ℝ, c, d] = L₂ :=
        line_through (hA L₂ (hA'A (Finset.mem_filter.mp hL₂I).1)).1 hcL2 hdL2 hcd
      refine Finset.mem_filter.mpr ⟨hS'S hpS', Or.inr ⟨a, hP1B ha, b, hP1B hb, c, hP2B hc, d, hP2B hd,
        hab, hcd, ?_, ?_, ?_⟩⟩
      · simp_all
      · rw [hline1]; exact (Finset.mem_filter.mp hL₁I).2
      · rw [hline2]; exact (Finset.mem_filter.mp hL₂I).2
    exact (Nat.mul_le_mul_left 32 (Finset.card_le_card hbad_sub)).trans hcheb
  -- Step 5: Each line L ∈ A' survives in Fgen f for at least 7/8 of colorings f
  have hline_good : ∀ L ∈ A',
      7 * Fintype.card Ω ≤ 8 * (Finset.univ.filter (fun f : Ω => L ∈ Fgen f)).card := by
    intro L hLA'
    have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (hA L (hA'A hLA')).1
    have hPsub : S.filter (fun p => p ∈ L) ⊆ S' := hA'sub L hLA'
    have hbad_sub : Finset.univ.filter (fun f : Ω => L ∉ Fgen f) ⊆
        (S.filter (fun p => p ∈ L)).biUnion (fun p => Finset.univ.filter (fun f : Ω => p ∉ Tgen f)) := by
      intro f hf
      have hnotF : L ∉ Fgen f := (Finset.mem_filter.mp hf).2
      have hnotSub : ¬ S.filter (fun p => p ∈ L) ⊆ Tgen f := by
        intro hsubT
        apply hnotF
        exact Finset.mem_filter.mpr ⟨hLA', mem_after_restriction (Finset.filter_subset _ S) hL4 fun p hp hpL => hsubT (Finset.mem_filter.mpr ⟨hp, hpL⟩)⟩
      obtain ⟨p, hpL, hpNotT⟩ := Finset.not_subset.mp hnotSub
      exact Finset.mem_biUnion.mpr ⟨p, hpL, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpNotT⟩⟩
    have hbad_le : 8 * (Finset.univ.filter (fun f : Ω => L ∉ Fgen f)).card ≤ Fintype.card Ω := by
      have h1 : 32 * (Finset.univ.filter (fun f : Ω => L ∉ Fgen f)).card ≤
          ∑ p ∈ S.filter (fun p => p ∈ L), 32 * (Finset.univ.filter (fun f : Ω => p ∉ Tgen f)).card := by
        calc 32 * (Finset.univ.filter (fun f : Ω => L ∉ Fgen f)).card
            ≤ 32 * ∑ p ∈ S.filter (fun p => p ∈ L), (Finset.univ.filter (fun f : Ω => p ∉ Tgen f)).card :=
              Nat.mul_le_mul_left 32 ((Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le)
          _ = ∑ p ∈ S.filter (fun p => p ∈ L), 32 * (Finset.univ.filter (fun f : Ω => p ∉ Tgen f)).card :=
              Finset.mul_sum ..
      have h2 : ∑ p ∈ S.filter (fun p => p ∈ L), 32 * (Finset.univ.filter (fun f : Ω => p ∉ Tgen f)).card ≤
          4 * Fintype.card Ω := by
        calc ∑ p ∈ S.filter (fun p => p ∈ L), 32 * (Finset.univ.filter (fun f : Ω => p ∉ Tgen f)).card
            ≤ ∑ _p ∈ S.filter (fun p => p ∈ L), Fintype.card Ω :=
              Finset.sum_le_sum fun p hp => hpt_bad p (hPsub hp)
          _ = (S.filter (fun p => p ∈ L)).card * Fintype.card Ω := by simp
          _ = 4 * Fintype.card Ω := by rw [four_points hL4]
      omega
    have hsplit : (Finset.univ.filter (fun f : Ω => L ∈ Fgen f)).card +
        (Finset.univ.filter (fun f : Ω => L ∉ Fgen f)).card = Fintype.card Ω := by
      simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) (fun f => L ∈ Fgen f)
    omega
  -- Step 6 & 7: Combine Markov bound on |B f| and line survival expectation
  have hBig_le : 4 * (Finset.univ.filter (fun f : Ω => ¬ ((B f).card * D ≤ 4 * n))).card ≤ Fintype.card Ω :=
    markov_sample_size hDpos hn_pos (Finset.card_le_card hUS)
  obtain ⟨f, hfB, hfF⟩ := exists_good_sample hΩpos hA'pos Fgen
    (fun f => Finset.filter_subset _ A') (fun f => (B f).card * D ≤ 4 * n)
    (by convert hBig_le) hline_good
  have hBsubU : B f ⊆ U := Finset.filter_subset _ U
  have hBsubT : B f ⊆ Tgen f := fun p hp =>
    Finset.mem_filter.mpr ⟨hUS (hBsubU hp), Or.inl hp⟩
  refine ⟨Tgen f, Finset.filter_subset _ S, B f, hBsubT, hBsubU, ?_, ?_,
    Fgen f, (Finset.filter_subset _ A').trans hA'A, ?_, ?_⟩
  · have h1 : ((B f).card * D) ^ 2 ≤ (4 * n) ^ 2 := Nat.pow_le_pow_left hfB 2
    have h2 : (B f).card ^ 2 * D ^ 2 ≤ (C * n) * D ^ 2 := by
      calc (B f).card ^ 2 * D ^ 2
          = ((B f).card * D) ^ 2 := by ring
        _ ≤ 16 * n * n := by linarith
        _ ≤ 16 * (16 * K ^ 2 * D ^ 2) * n := by simp_all
        _ = (C * n) * D ^ 2 := by grind
    exact Nat.le_of_mul_le_mul_right h2 (by positivity)
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · have hF_real : (δ / 4) * (n : ℝ) ^ 2 ≤ ((Fgen f).card : ℝ) := by
      have hfFR : (A'.card : ℝ) ≤ 2 * ((Fgen f).card : ℝ) := by exact_mod_cast hfF
      linarith
    have ht_ge : 4 / δ ≤ (t : ℝ) := by
      have := Nat.le_ceil (4 / δ)
      dsimp only [t]
      push_cast
      linarith
    have hsqR : ((n : ℝ) ^ 2) ≤ (t : ℝ) * ((Fgen f).card : ℝ) := by
      have h1 : (n : ℝ) ^ 2 ≤ (4 / δ) * ((Fgen f).card : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hF_real (show 0 ≤ 4 / δ by positivity)
        have hsimp : (4 / δ) * ((δ / 4) * (n : ℝ) ^ 2) = (n : ℝ) ^ 2 := by field_simp [hδ.ne']
        linarith
      nlinarith
    exact_mod_cast hsqR
  · intro L hL
    exact (Finset.mem_filter.mp hL).2



end Scratch42120H1

open EuclideanGeometry Scratch42120H1 OMA.R_Erdos101_erdos_101_R1 in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R4.H1 := by
  intro δ hδ
  obtain ⟨t, C0, N, ht, hmain⟩ := marked_anchor_sampling δ hδ
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  refine ⟨1 / (t : ℝ), by positivity, C0 * t, N, ?_⟩
  intro S hSN hcap hnc
  let hfin := four_lines_finite S
  let A := hfin.toFinset
  have hnc_eq : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = A.card :=
    Set.ncard_eq_toFinset_card _ hfin
  have hAcard : δ * (S.card : ℝ) ^ 2 ≤ (A.card : ℝ) := by simp_all
  have hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ 3 ≤ (S.filter (fun p => p ∈ L)).card := by
    intro L hLA
    have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := hfin.mem_toFinset.mp hLA
    refine ⟨hL4, ?_⟩
    rw [four_points hL4]
    simp
  obtain ⟨T, hTS, B, hBT, _, hB2, hgen, F, _, hS2F, hFT⟩ :=
    hmain S S hSN (Finset.Subset.refl S) hcap A hAcard hA
  have hF_le_T2 : F.card ≤ T.card ^ 2 := by have := pair_bound hFT; have := Nat.sub_le T.card 1; nlinarith
  have hF_le_nc : F.card ≤ (linesWithPointsFor 4 (T : Set ℝ²)).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun L hL => hFT L hL) (four_lines_finite T)
  have hT_le_S : T.card ≤ S.card := Finset.card_le_card hTS
  have hS_le_tT : S.card ≤ t * T.card := by
    by_cases hS0 : S.card = 0
    · omega
    · have h1 : S.card * S.card ≤ t * (T.card * S.card) := by
        calc S.card * S.card
            = S.card ^ 2 := (sq _).symm
          _ ≤ t * F.card := hS2F
          _ ≤ t * (T.card ^ 2) := Nat.mul_le_mul_left t hF_le_T2
          _ = t * (T.card * T.card) := by rw [sq]
          _ ≤ t * (T.card * S.card) := Nat.mul_le_mul_left t (Nat.mul_le_mul_left T.card hT_le_S)
      have h2 : S.card * S.card ≤ (t * T.card) * S.card := by linarith
      exact Nat.le_of_mul_le_mul_right h2 (Nat.pos_of_ne_zero hS0)
  refine ⟨T, B, hTS, hBT, ?_, ?_, ?_, hgen⟩
  · have hR : (S.card : ℝ) ≤ (t : ℝ) * (T.card : ℝ) := by exact_mod_cast hS_le_tT
    rw [one_div, inv_mul_le_iff₀ htR]
    exact hR
  · have hB2' : B.card ^ 2 ≤ (C0 * t) * T.card := by
      calc B.card ^ 2
          ≤ C0 * S.card := hB2
        _ ≤ C0 * (t * T.card) := Nat.mul_le_mul_left C0 hS_le_tT
        _ = (C0 * t) * T.card := by ring
    exact_mod_cast hB2'
  · have h1 : T.card ^ 2 ≤ t * (linesWithPointsFor 4 (T : Set ℝ²)).ncard := by
      calc T.card ^ 2
          ≤ S.card ^ 2 := Nat.pow_le_pow_left hT_le_S 2
        _ ≤ t * F.card := hS2F
        _ ≤ t * (linesWithPointsFor 4 (T : Set ℝ²)).ncard := Nat.mul_le_mul_left t hF_le_nc
    have h1R : (T.card : ℝ) ^ 2 ≤ (t : ℝ) * ((linesWithPointsFor 4 (T : Set ℝ²)).ncard : ℝ) := by
      exact_mod_cast h1
    rw [one_div, inv_mul_le_iff₀ htR]
    exact h1R

