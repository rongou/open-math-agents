import OMAReductions.R_Erdos101_erdos_101_R8_H2_R1
open Finset

-- Step Erdos101.erdos_101.R8.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R8.H2.R1
-- Credit: @futurum-dev

/-! Colour coding and a minimum-degree core. Averaging over all 4-colourings of Sstar gives a colouring chi for
which at least |U| / 256 of the four-point circles are rainbow (for a fixed circle, overwriting a colouring on its
four points by a fixed bijection is an injection up to the 4^4 old values). Among the rainbow circles choose U'
maximizing |U'| - theta |V(U')| with theta = (eps / 512) |Sstar|: every point of V(U') lies on at least theta
circles of U' and |U'| >= (eps / 512) |Sstar|^2. W i is the colour class i inside V(U'). -/

namespace OMA101Rb

open scoped Classical

lemma rainbow {α ι : Type*} (S : Finset α) (U : Finset ι) (pts : ι → Finset α)
    (hpts : ∀ u ∈ U, pts u ⊆ S ∧ (pts u).card = 4) :
    ∃ χ : α → Fin 4, U.card ≤ 256 * (U.filter (fun u => Set.InjOn χ (pts u : Set α))).card := by
  let ext : ({x // x ∈ S} → Fin 4) → α → Fin 4 := fun χ x => if h : x ∈ S then χ ⟨x, h⟩ else 0
  have key : ∀ u ∈ U, Fintype.card ({x // x ∈ S} → Fin 4) ≤
      256 * ((univ : Finset ({x // x ∈ S} → Fin 4)).filter
        (fun χ => Set.InjOn (ext χ) (pts u : Set α))).card := by
    intro u hu
    obtain ⟨hsub, hcard⟩ := hpts u hu
    let eqv := equivFinOfCardEq hcard
    let b : α → Fin 4 := fun x => if h : x ∈ pts u then eqv ⟨x, h⟩ else 0
    have hb : Set.InjOn b (pts u : Set α) := by
      intro x hx y hy hxy
      have hx' : x ∈ pts u := hx
      have hy' : y ∈ pts u := hy
      simp only [b, dif_pos hx', dif_pos hy'] at hxy
      exact congrArg Subtype.val (eqv.injective hxy)
    let Ψ : ({x // x ∈ S} → Fin 4) → ({x // x ∈ S} → Fin 4) × ({x // x ∈ pts u} → Fin 4) :=
      fun χ => (fun x => if x.1 ∈ pts u then b x.1 else χ x, fun y => χ ⟨y.1, hsub y.2⟩)
    have hΨ : Function.Injective Ψ := by
      intro χ1 χ2 h
      funext x
      by_cases hx : x.1 ∈ pts u
      · exact congrFun (congrArg Prod.snd h) ⟨x.1, hx⟩
      · have h1 := congrFun (congrArg Prod.fst h) x
        simp only [Ψ, if_neg hx] at h1
        exact h1
    have hmaps : ∀ χ ∈ (univ : Finset ({x // x ∈ S} → Fin 4)), Ψ χ ∈
        ((univ : Finset ({x // x ∈ S} → Fin 4)).filter
          (fun χ => Set.InjOn (ext χ) (pts u : Set α))) ×ˢ
        (univ : Finset ({x // x ∈ pts u} → Fin 4)) := by
      intro χ _
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,
        mem_univ _⟩
      intro x hx y hy hxy
      have hx' : x ∈ pts u := hx
      have hy' : y ∈ pts u := hy
      simp only [ext, Ψ, dif_pos (hsub hx'), dif_pos (hsub hy'), Subtype.coe_mk, if_pos hx',
        if_pos hy'] at hxy
      exact hb hx hy hxy
    have hc := card_le_card_of_injOn Ψ hmaps hΨ.injOn
    have h256 : Fintype.card ({x // x ∈ pts u} → Fin 4) = 256 := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hcard]
      norm_num
    rw [card_product, card_univ, card_univ, h256] at hc
    omega
  have hdc : ∑ χ : {x // x ∈ S} → Fin 4,
        (U.filter (fun u => Set.InjOn (ext χ) (pts u : Set α))).card
      = ∑ u ∈ U, ((univ : Finset ({x // x ∈ S} → Fin 4)).filter
        (fun χ => Set.InjOn (ext χ) (pts u : Set α))).card := by
    simp only [card_filter]
    exact sum_comm
  have hsum : ∑ _χ : {x // x ∈ S} → Fin 4, U.card ≤ ∑ χ : {x // x ∈ S} → Fin 4,
      256 * (U.filter (fun u => Set.InjOn (ext χ) (pts u : Set α))).card := by
    rw [← mul_sum, hdc, mul_sum, sum_const, smul_eq_mul, card_univ]
    calc Fintype.card ({x // x ∈ S} → Fin 4) * U.card
        = ∑ _u ∈ U, Fintype.card ({x // x ∈ S} → Fin 4) := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum key
  obtain ⟨χ, -, hχ⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨ext χ, hχ⟩

lemma coreG {α β : Type*} (T : Finset α) (G : Finset β) (inc : α → β → Prop)
    [∀ p, DecidablePred (inc p)] (θ : ℝ) (hθ : 0 ≤ θ) :
    ∃ A' ⊆ G, (G.card : ℝ) ≤ (A'.card : ℝ) + θ * (T.card : ℝ) ∧
      ∀ p ∈ T, (∃ F ∈ A', inc p F) → θ ≤ ((A'.filter (fun F => inc p F)).card : ℝ) := by
  let V : Finset β → Finset α :=
    fun L' => T.filter (fun p => ∃ F ∈ L', inc p F)
  let f : Finset β → ℝ :=
    fun L' => (L'.card : ℝ) - θ * ((V L').card : ℝ)
  obtain ⟨Ls, hLs, hmax⟩ := exists_max_image G.powerset f
    ⟨G, mem_powerset.mpr (Subset.refl _)⟩
  rw [mem_powerset] at hLs
  refine ⟨Ls, hLs, ?_, ?_⟩
  · have h1 : (G.card : ℝ) - θ * ((V G).card : ℝ)
        ≤ (Ls.card : ℝ) - θ * ((V Ls).card : ℝ) :=
      hmax G (mem_powerset.mpr (Subset.refl _))
    have hV' : ((V G).card : ℝ) ≤ (T.card : ℝ) := by
      exact_mod_cast card_le_card (filter_subset _ _)
    have a : θ * ((V G).card : ℝ) ≤ θ * (T.card : ℝ) := mul_le_mul_of_nonneg_left hV' hθ
    have b : (0 : ℝ) ≤ θ * ((V Ls).card : ℝ) := mul_nonneg hθ (Nat.cast_nonneg _)
    linarith
  · intro p hpT hex
    have hpV : p ∈ V Ls := mem_filter.mpr ⟨hpT, hex⟩
    have h2 : ((Ls.filter (fun F => ¬ inc p F)).card : ℝ)
        - θ * ((V (Ls.filter (fun F => ¬ inc p F))).card : ℝ)
        ≤ (Ls.card : ℝ) - θ * ((V Ls).card : ℝ) :=
      hmax _ (mem_powerset.mpr ((filter_subset _ _).trans hLs))
    have hVsub : V (Ls.filter (fun F => ¬ inc p F)) ⊆ (V Ls).erase p := by
      intro q hq
      obtain ⟨hqT, F, hF, hqF⟩ := mem_filter.mp hq
      obtain ⟨hLs', hpF⟩ := mem_filter.mp hF
      refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨hqT, F, hLs', hqF⟩⟩
      rintro rfl
      exact hpF hqF
    have hVc : (V (Ls.filter (fun F => ¬ inc p F))).card + 1 ≤ (V Ls).card := by
      have h3 := card_le_card hVsub
      rw [card_erase_of_mem hpV] at h3
      have h4 : 0 < (V Ls).card := card_pos.mpr ⟨p, hpV⟩
      omega
    have hsplit : (Ls.filter (fun F => inc p F)).card + (Ls.filter (fun F => ¬ inc p F)).card
        = Ls.card := by
      rw [← card_union_of_disjoint (disjoint_filter.mpr (fun x _ h1 h2 => h2 h1))]
      congr 1
      ext F
      simp only [mem_union, mem_filter]
      tauto
    have hVc' : ((V (Ls.filter (fun F => ¬ inc p F))).card : ℝ) + 1 ≤ ((V Ls).card : ℝ) := by
      exact_mod_cast hVc
    have hsplit' : ((Ls.filter (fun F => inc p F)).card : ℝ)
        + ((Ls.filter (fun F => ¬ inc p F)).card : ℝ) = (Ls.card : ℝ) := by
      exact_mod_cast hsplit
    have hT : θ * (((V (Ls.filter (fun F => ¬ inc p F))).card : ℝ) + 1)
        ≤ θ * ((V Ls).card : ℝ) := mul_le_mul_of_nonneg_left hVc' hθ
    linarith

end OMA101Rb

open EuclideanGeometry OMA101Rb in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R8_H2_R1.H1 := by
  intro ε hε
  refine ⟨ε / 512, by positivity, ?_⟩
  intro Sstar U h0 hU hdense
  obtain ⟨χ, hχ⟩ := rainbow Sstar U
    (fun u => Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1))
    (fun u hu => ⟨filter_subset _ _, (hU u hu).2⟩)
  obtain ⟨U', hU'G, hsize, hdeg⟩ := coreG Sstar
    (U.filter (fun u => Set.InjOn χ (((Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)) : Finset ℝ²) : Set ℝ²)))
    (fun q u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) (ε / 512 * (Sstar.card : ℝ)) (by positivity)
  refine ⟨fun i => Sstar.filter (fun q => χ q = i ∧ ∃ u ∈ U', q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1),
    ?_, ?_, U', ?_, ?_, ?_, ?_⟩
  · intro i
    exact filter_subset _ _
  · intro i j hij
    rw [disjoint_left]
    intro q hq1 hq2
    exact hij ((mem_filter.mp hq1).2.1.symm.trans (mem_filter.mp hq2).2.1)
  · exact fun u hu => (mem_filter.mp (hU'G hu)).1
  · have hG : (U.card : ℝ) ≤ 256 * (((U.filter (fun u => Set.InjOn χ (((Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)) : Finset ℝ²) : Set ℝ²))).card : ℕ) : ℝ) := by
      exact_mod_cast hχ
    nlinarith
  · intro u hu i
    obtain ⟨huU, hinj⟩ := mem_filter.mp (hU'G hu)
    have hc4 := (hU u huU).2
    have himg : ((Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).image χ).card = 4 := by
      rw [card_image_of_injOn hinj, hc4]
    have huniv : (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).image χ = univ :=
      eq_univ_of_card _ (by rw [himg, Fintype.card_fin])
    have hi : i ∈ (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).image χ := by
      rw [huniv]
      exact mem_univ _
    obtain ⟨q, hq, hqi⟩ := mem_image.mp hi
    obtain ⟨hqS, hqe⟩ := mem_filter.mp hq
    exact ⟨q, mem_filter.mpr ⟨hqS, hqi, u, hu, hqe⟩, hqe⟩
  · intro i q hq
    obtain ⟨hqS, -, hex⟩ := mem_filter.mp hq
    convert hdeg q hqS hex
