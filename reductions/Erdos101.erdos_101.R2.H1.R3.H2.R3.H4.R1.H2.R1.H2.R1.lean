import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R1_H2_R1

/-!
# Reduction to distance ratios in two geometric regimes
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R1_H2_R1_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k N : ℕ, ∃ ρ : ℝ, 0 < ρ ∧
    ∀ (S : Finset ℝ²) (U : Finset (S × S × S)),
      let l : S → S → ℝ := fun x y => dist (x : ℝ²) (y : ℝ²)
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
      δ * (S.card : ℝ) ^ 2 ≤ U.card →
      (U : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ U,
        max (l e.1 e.2.1) (max (l e.1 e.2.2) (l e.2.1 e.2.2)) ≤
          3 * min (l e.1 e.2.1) (min (l e.1 e.2.2) (l e.2.1 e.2.2)) ∧
        e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        ∃ c : ℝ, (e.2.2 : ℝ²) - (e.1 : ℝ²) =
          c • ((e.2.1 : ℝ²) - (e.1 : ℝ²))) →
      ∃ T : Finset (S × S × S), T ⊆ U ∧ ρ * (S.card : ℝ) ^ 2 ≤ T.card ∧
        ∃ R : Finset ℝ, R.card ≤ k ∧
          ∀ x y z p q r : S, (x, y, p) ∈ T → (x, q, z) ∈ T → (r, y, z) ∈ T →
            (x, y, p) ≠ (x, q, z) → (x, y, p) ≠ (r, y, z) →
            (x, q, z) ≠ (r, y, z) →
            (l z q / l x q) * (l p x / l p y) / (l z r / l y r) ∈ R

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k N : ℕ, ∃ ρ : ℝ, 0 < ρ ∧
    ∀ (S : Finset ℝ²) (U : Finset (S × S × S)),
      let l : S → S → ℝ := fun x y => dist (x : ℝ²) (y : ℝ²)
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
      δ * (S.card : ℝ) ^ 2 ≤ U.card →
      (U : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ U,
        3 * min (l e.1 e.2.1) (min (l e.1 e.2.2) (l e.2.1 e.2.2)) <
          max (l e.1 e.2.1) (max (l e.1 e.2.2) (l e.2.1 e.2.2)) ∧
        e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        ∃ c : ℝ, (e.2.2 : ℝ²) - (e.1 : ℝ²) =
          c • ((e.2.1 : ℝ²) - (e.1 : ℝ²))) →
      ∃ T : Finset (S × S × S), T ⊆ U ∧ ρ * (S.card : ℝ) ^ 2 ≤ T.card ∧
        ∃ R : Finset ℝ, R.card ≤ k ∧
          ∀ x y z p q r : S, (x, y, p) ∈ T → (x, q, z) ∈ T → (r, y, z) ∈ T →
            (x, y, p) ≠ (x, q, z) → (x, y, p) ≠ (r, y, z) →
            (x, q, z) ≠ (r, y, z) →
            (l z q / l x q) * (l p x / l p y) / (l z r / l y r) ∈ R

theorem main : H1 → H2 →
    OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R1_H2_R1.H2 := by
  classical
  intro h₁ h₂
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R1_H2_R1.H2
  intro _ η₀ hη₀
  have hhalf : 0 < η₀ / 2 := by positivity
  obtain ⟨k₁, N₁, ρ₁, hρ₁, hshort⟩ := h₁ (η₀ / 2) hhalf
  obtain ⟨k₂, N₂, ρ₂, hρ₂, hlong⟩ := h₂ (η₀ / 2) hhalf
  refine ⟨k₁ + k₂ + (k₁ + k₂) + 1, min ρ₁ ρ₂,
    lt_min_iff.mpr ⟨hρ₁, hρ₂⟩, max N₁ N₂, ?_⟩
  intro S hN hnc hcount T₀ _ hdense hinj hgeom a b d haff hvec _ _ _

  let l : S → S → ℝ := fun x y => dist (x : ℝ²) (y : ℝ²)
  let Q : S × S × S → Prop := fun e =>
    max (l e.1 e.2.1) (max (l e.1 e.2.2) (l e.2.1 e.2.2)) ≤
      3 * min (l e.1 e.2.1) (min (l e.1 e.2.2) (l e.2.1 e.2.2))
  let U₁ := T₀.filter Q
  let U₂ := T₀.filter (fun e => ¬ Q e)
  have mem₁ (e : S × S × S) (he : e ∈ U₁) : e ∈ T₀ ∧ Q e :=
    Finset.mem_filter.mp he
  have mem₂ (e : S × S × S) (he : e ∈ U₂) : e ∈ T₀ ∧ ¬ Q e :=
    Finset.mem_filter.mp he
  have sub₁ : U₁ ⊆ T₀ := fun e he => (mem₁ e he).1
  have sub₂ : U₂ ⊆ T₀ := fun e he => (mem₂ e he).1
  have hdisj : Disjoint U₁ U₂ := by
    refine Finset.disjoint_left.mpr ?_
    intro e he₁ he₂
    exact (mem₂ e he₂).2 (mem₁ e he₁).2
  have hcover : U₁ ∪ U₂ = T₀ := by
    ext e
    rw [Finset.mem_union]
    constructor
    · rintro (he | he)
      · exact sub₁ he
      · exact sub₂ he
    · intro he
      by_cases hq : Q e
      · exact Or.inl (Finset.mem_filter.mpr ⟨he, hq⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨he, hq⟩)
  have hsum : (U₁.card : ℝ) + (U₂.card : ℝ) = (T₀.card : ℝ) := by
    have hn : U₁.card + U₂.card = T₀.card :=
      (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hcover)
    exact_mod_cast hn
  have restricted (U : Finset (S × S × S)) (hs : U ⊆ T₀) :
      (U : Set (S × S × S)).InjOn
        (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) := by
    intro u hu v hv huv
    exact hinj (hs hu) (hs hv) huv
  have geom (e : S × S × S) (he : e ∈ T₀) :
      e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∃ c : ℝ, (e.2.2 : ℝ²) - (e.1 : ℝ²) =
        c • ((e.2.1 : ℝ²) - (e.1 : ℝ²)) := by
    obtain ⟨hxy, hxz, hyz, hl⟩ := hgeom e he
    exact ⟨hxy, hxz, hyz, hl, (b e.2.1 e.2.2 : ℝ), (hvec e he).2.2⟩
  have hkeep :
      ∃ T : Finset (S × S × S), T ⊆ T₀ ∧ min ρ₁ ρ₂ * (S.card : ℝ) ^ 2 ≤ T.card ∧
        ∃ R : Finset ℝ, R.card ≤ k₁ + k₂ ∧
          ∀ x y z p q r : S, (x, y, p) ∈ T → (x, q, z) ∈ T → (r, y, z) ∈ T →
            (x, y, p) ≠ (x, q, z) → (x, y, p) ≠ (r, y, z) →
            (x, q, z) ≠ (r, y, z) →
            (l z q / l x q) * (l p x / l p y) / (l z r / l y r) ∈ R := by
    by_cases hu : η₀ / 2 * (S.card : ℝ) ^ 2 ≤ U₁.card
    · obtain ⟨T, hT, hden, R, hR, hratio⟩ :=
        hshort S U₁ ((le_max_left _ _).trans hN) hnc hcount hu (restricted U₁ sub₁)
          (fun e he => ⟨(mem₁ e he).2, geom e (sub₁ he)⟩)
      exact ⟨T, hT.trans sub₁,
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hden,
        R, by omega, hratio⟩
    · have hsplit : η₀ / 2 * (S.card : ℝ) ^ 2 + η₀ / 2 * (S.card : ℝ) ^ 2 =
          η₀ * (S.card : ℝ) ^ 2 := by ring
      have hu₂ : η₀ / 2 * (S.card : ℝ) ^ 2 ≤ U₂.card := by
        linarith only [hsum, hsplit, hdense, lt_of_not_ge hu]
      obtain ⟨T, hT, hden, R, hR, hratio⟩ :=
        hlong S U₂ ((le_max_right _ _).trans hN) hnc hcount hu₂ (restricted U₂ sub₂)
          (fun e he => ⟨lt_of_not_ge (mem₂ e he).2, geom e (sub₂ he)⟩)
      exact ⟨T, hT.trans sub₂,
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hden,
        R, by omega, hratio⟩
  obtain ⟨T, hT, hden, R, hR, hratio⟩ := hkeep

  have dist_smul (u v w : S) (c : ℝ)
      (hc : (u : ℝ²) - (v : ℝ²) = c • ((w : ℝ²) - (v : ℝ²))) :
      l u v = |c| * l w v := by
    simp only [l, dist_eq_norm, hc, norm_smul, Real.norm_eq_abs]
  have dist_ne (u v : S) (huv : u ≠ v) : l u v ≠ 0 :=
    ne_of_gt (dist_pos.mpr (fun h => huv (Subtype.ext h)))
  have lenA (e : S × S × S) (he : e ∈ T₀) :
      l e.2.2 e.2.1 = |(a e.1 e.2.2 : ℝ)| * l e.1 e.2.1 := by
    apply dist_smul
    have hs := (haff e he).1
    have hb : (b e.2.1 e.2.2 : ℝ) = 1 - (a e.1 e.2.2 : ℝ) := by
      linarith only [hs]
    rw [← (haff e he).2.1, hb, sub_smul, one_smul, smul_sub]
    abel
  have lenB (e : S × S × S) (he : e ∈ T₀) :
      l e.2.2 e.1 = |(b e.2.1 e.2.2 : ℝ)| * l e.2.1 e.1 :=
    dist_smul _ _ _ _ (hvec e he).2.2
  have ratioA (e : S × S × S) (he : e ∈ T₀) :
      l e.2.2 e.2.1 / l e.1 e.2.1 = |(a e.1 e.2.2 : ℝ)| := by
    have hl := dist_ne _ _ (hgeom e he).1
    rw [lenA e he]
    field_simp [hl] <;> ring
  have ratioB (e : S × S × S) (he : e ∈ T₀) :
      l e.2.2 e.1 / l e.2.1 e.1 = |(b e.2.1 e.2.2 : ℝ)| := by
    have hl := dist_ne _ _ (hgeom e he).1.symm
    rw [lenB e he]
    field_simp [hl] <;> ring
  have ratioD (e : S × S × S) (he : e ∈ T₀) :
      l e.2.2 e.1 / l e.2.2 e.2.1 = |(d e.1 e.2.1 : ℝ)| := by
    have hl := dist_ne _ _ (hgeom e he).1
    have hcomm : l e.2.1 e.1 = l e.1 e.2.1 := dist_comm _ _
    have ha₀ : |(a e.1 e.2.2 : ℝ)| ≠ 0 :=
      ne_of_gt (abs_pos.mpr (Units.ne_zero _))
    rw [lenB e he, lenA e he, hcomm, (haff e he).2.2,
      Units.val_div_eq_div_val, abs_div]
    field_simp [hl, ha₀] <;> ring

  let lift : ℝ → ℝˣ := fun t => if h : t = 0 then 1 else Units.mk0 t h
  have lift_val (u : ℝˣ) : lift (u : ℝ) = u := by
    apply Units.ext
    change (↑(if h : (u : ℝ) = 0 then (1 : ℝˣ) else Units.mk0 (u : ℝ) h) : ℝ) = _
    rw [dif_neg (Units.ne_zero u)] <;> rfl
  let J := R.image lift ∪ R.image (fun t => lift (-t))
  let K : Finset ℝˣ := insert 1 J
  have hK : K.card ≤ k₁ + k₂ + (k₁ + k₂) + 1 := by
    have hi : K.card ≤ J.card + 1 := Finset.card_insert_le _ _
    have hj : J.card ≤ (R.image lift).card + (R.image (fun t => lift (-t))).card :=
      Finset.card_union_le _ _
    have hp : (R.image lift).card ≤ R.card := Finset.card_image_le
    have hn : (R.image (fun t => lift (-t))).card ≤ R.card := Finset.card_image_le
    omega
  refine ⟨T, hT, hden, K, hK, ?_⟩
  intro x y z hx hy hz
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  obtain ⟨r, hr⟩ := hz
  by_cases hxyz : (x, y, z) ∈ T
  · have he : d x y = b y z / a x z := (haff (x, y, z) (hT hxyz)).2.2
    have hg : a x z * d x y / b y z = 1 := by
      rw [he, mul_comm (a x z) (b y z / a x z)]
      simp [div_eq_mul_inv, mul_assoc]
    rw [hg]
    exact Finset.mem_insert_self _ _
  · have hpq : (x, y, p) ≠ (x, q, z) := by
      intro he
      have hpz : p = z := congrArg (fun t : S × S × S => t.2.2) he
      apply hxyz
      simpa only [hpz] using hp
    have hpr : (x, y, p) ≠ (r, y, z) := by
      intro he
      have hpz : p = z := congrArg (fun t : S × S × S => t.2.2) he
      apply hxyz
      simpa only [hpz] using hp
    have hqr : (x, q, z) ≠ (r, y, z) := by
      intro he
      have hqy : q = y := congrArg (fun t : S × S × S => t.2.1) he
      apply hxyz
      simpa only [hqy] using hq
    let g : ℝˣ := a x z * d x y / b y z
    change g ∈ K
    have habs : |(g : ℝ)| ∈ R := by
      have h := hratio x y z p q r hp hq hr hpq hpr hqr
      have hA : l z q / l x q = |(a x z : ℝ)| := ratioA (x, q, z) (hT hq)
      have hD : l p x / l p y = |(d x y : ℝ)| := ratioD (x, y, p) (hT hp)
      have hB : l z r / l y r = |(b y z : ℝ)| := ratioB (r, y, z) (hT hr)
      rw [hA, hD, hB] at h
      simpa only [g, Units.val_div_eq_div_val, Units.val_mul, abs_div, abs_mul] using h
    by_cases hg : 0 ≤ (g : ℝ)
    · have hm : (g : ℝ) ∈ R := by
        simpa only [abs_of_nonneg hg] using habs
      have hi : g ∈ R.image lift := Finset.mem_image.mpr ⟨(g : ℝ), hm, lift_val g⟩
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hi)))
    · have hm : -(g : ℝ) ∈ R := by
        simpa only [abs_of_neg (lt_of_not_ge hg)] using habs
      have hi : g ∈ R.image (fun t => lift (-t)) := by
        refine Finset.mem_image.mpr ⟨-(g : ℝ), hm, ?_⟩
        simpa only [neg_neg] using lift_val g
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr hi)))

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R1_H2_R1_H2_R1
