import OMAStatements.S_mo_446704

-- Credit: @bigdegenenergy

namespace OMA.R_mo_446704_R1

open OMA.S_mo_446704 (area areas)

/-- The generic case: all points other than an anchor have algebraically independent
stereographic parameters over `ℚ`, measured in the frame determined by the anchor. -/
def H1 : Prop :=
  ∀ P : Finset (ℝ × ℝ), 3 ≤ P.card →
    (∀ p ∈ P, p.1 ^ 2 + p.2 ^ 2 = 1) →
    (∃ a ∈ P, ∃ f : Fin (P.card - 1) ↪ ℝ × ℝ, ∃ t : Fin (P.card - 1) → ℝ,
      AlgebraicIndependent ℚ t ∧ ∀ i,
        let u := (1 - (t i) ^ 2) / (1 + (t i) ^ 2)
        let v := 2 * t i / (1 + (t i) ^ 2)
        f i ∈ P ∧ f i ≠ a ∧ f i = (a.1 * u - a.2 * v, a.2 * u + a.1 * v)) →
    (1 / 9 : ℝ) * (P.card : ℝ) ^ 2 ≤ (areas P).ncard

/-- The remaining configurations admit no such chart, even after choosing the anchor.
This includes, for example, configurations invariant under the antipodal map. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ P : Finset (ℝ × ℝ), 3 ≤ P.card →
    (∀ p ∈ P, p.1 ^ 2 + p.2 ^ 2 = 1) →
    (¬ ∃ a ∈ P, ∃ f : Fin (P.card - 1) ↪ ℝ × ℝ, ∃ t : Fin (P.card - 1) → ℝ,
      AlgebraicIndependent ℚ t ∧ ∀ i,
        let u := (1 - (t i) ^ 2) / (1 + (t i) ^ 2)
        let v := 2 * t i / (1 + (t i) ^ 2)
        f i ∈ P ∧ f i ≠ a ∧ f i = (a.1 * u - a.2 * v, a.2 * u + a.1 * v)) →
    c * (P.card : ℝ) ^ 2 ≤ (areas P).ncard

lemma area_in_chart (a : ℝ × ℝ) (ha : a.1 ^ 2 + a.2 ^ 2 = 1) (s t : ℝ) :
    let u := fun r : ℝ => (1 - r ^ 2) / (1 + r ^ 2)
    let v := fun r : ℝ => 2 * r / (1 + r ^ 2)
    let p := fun r => (a.1 * u r - a.2 * v r, a.2 * u r + a.1 * v r)
    area a (p s) (p t) = 2 * |s * t * (t - s) / ((1 + s ^ 2) * (1 + t ^ 2))| := by
  dsimp [area]
  have hs : 1 + s ^ 2 ≠ 0 := by positivity
  have ht : 1 + t ^ 2 ≠ 0 := by positivity
  have e :
    (a.1 * ((1 - s ^ 2) / (1 + s ^ 2)) - a.2 * (2 * s / (1 + s ^ 2)) - a.1) *
      (a.2 * ((1 - t ^ 2) / (1 + t ^ 2)) + a.1 * (2 * t / (1 + t ^ 2)) - a.2) -
    (a.1 * ((1 - t ^ 2) / (1 + t ^ 2)) - a.2 * (2 * t / (1 + t ^ 2)) - a.1) *
      (a.2 * ((1 - s ^ 2) / (1 + s ^ 2)) + a.1 * (2 * s / (1 + s ^ 2)) - a.2) =
    4 * (s * t * (t - s) / ((1 + s ^ 2) * (1 + t ^ 2))) := by
    calc
      _ = (a.1 ^ 2 + a.2 ^ 2) *
        (4 * (s * t * (t - s) / ((1 + s ^ 2) * (1 + t ^ 2)))) := by
          field_simp [hs, ht]
          ring
      _ = _ := by rw [ha, one_mul]
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  ring

/-- Clear denominators and use algebraic independence to lift a collision to a
polynomial identity. A variable occurring on only one side can then be set to zero. -/
private lemma chart_collision {ι : Type} {t : ι → ℝ} (ht : AlgebraicIndependent ℚ t)
    {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l)
    (h : |t i * t j * (t j - t i) / ((1 + (t i) ^ 2) * (1 + (t j) ^ 2))| =
         |t k * t l * (t l - t k) / ((1 + (t k) ^ 2) * (1 + (t l) ^ 2))|) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  classical
  let N (a b : ι) : MvPolynomial ι ℚ :=
    MvPolynomial.X a * MvPolynomial.X b * (MvPolynomial.X b - MvPolynomial.X a)
  let D (a b : ι) : MvPolynomial ι ℚ :=
    (1 + MvPolynomial.X a ^ 2) * (1 + MvPolynomial.X b ^ 2)
  have h₁ : (((1 + (t i) ^ 2) * (1 + (t j) ^ 2)) ^ 2) ≠ 0 := by positivity
  have h₂ : (((1 + (t k) ^ 2) * (1 + (t l) ^ 2)) ^ 2) ≠ 0 := by positivity
  have hh := congrArg (fun x : ℝ => x ^ 2) h
  simp only [sq_abs, div_pow] at hh
  have hp : N i j ^ 2 * D k l ^ 2 = N k l ^ 2 * D i j ^ 2 := by
    apply (algebraicIndependent_iff_injective_aeval.mp ht)
    simpa only [N, D, map_pow, map_mul, map_sub, map_add, map_one, MvPolynomial.aeval_X]
      using (div_eq_div_iff h₁ h₂).mp hh
  have covered (r : ι) (hr : r = i ∨ r = j) : r = k ∨ r = l := by
    by_contra! hnot
    let v : ι → ℚ := fun x => if x = r then 0 else if x = k then 1 else 2
    have vr : v r = 0 := by simp [v]
    have vk : v k = 1 := by simp [v, Ne.symm hnot.1]
    have vl : v l = 2 := by simp [v, Ne.symm hnot.2, Ne.symm hkl]
    have hn : v i * v j * (v j - v i) = 0 := by
      rcases hr with rfl | rfl <;> simp [vr]
    have he := congrArg (MvPolynomial.eval v) hp
    simp only [N, D, map_pow, map_mul, map_sub, map_add, map_one, MvPolynomial.eval_X] at he
    have hpos : 0 < (v k * v l * (v l - v k)) ^ 2 := by rw [vk, vl]; norm_num
    have hdpos : 0 < ((1 + v i ^ 2) * (1 + v j ^ 2)) ^ 2 := by positivity
    have hright := mul_pos hpos hdpos
    rw [hn, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at he
    exact (ne_of_gt hright) he.symm
  have hi := covered i (Or.inl rfl)
  have hj := covered j (Or.inr rfl)
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> tauto

private lemma areas_finite (P : Finset (ℝ × ℝ)) : (areas P).Finite := by
  have hP := P.finite_toSet
  apply ((hP.prod (hP.prod hP)).image (fun q => area q.1 q.2.1 q.2.2)).subset
  rintro A ⟨x, hx, y, hy, z, hz, _, _, _, rfl⟩
  exact ⟨(x, y, z), ⟨hx, hy, hz⟩, rfl⟩

/-- In the generic case the anchored triangles have exactly one area per
unordered pair of non-anchor vertices, giving the constant `1/9`. -/
theorem generic_case : H1 := by
  classical
  intro P hP hunit hchart
  obtain ⟨a, ha, f, t, ht, hf⟩ := hchart
  let U := (Finset.univ : Finset (Fin (P.card - 1)))
  let F : Fin (P.card - 1) × Fin (P.card - 1) → ℝ := fun q => area a (f q.1) (f q.2)
  have hF (q : Fin (P.card - 1) × Fin (P.card - 1)) :=
    area_in_chart a (hunit a ha) (t q.1) (t q.2)
  have hform (q : Fin (P.card - 1) × Fin (P.card - 1)) :
      F q = 2 * |t q.1 * t q.2 * (t q.2 - t q.1) /
        ((1 + (t q.1) ^ 2) * (1 + (t q.2) ^ 2))| := by
    dsimp [F]
    rw [(hf q.1).2.2, (hf q.2).2.2]
    exact hF q
  have hc : U.offDiag.card ≤ 2 * (U.offDiag.image F).card := by
    apply Finset.card_le_mul_card_image
    intro A hA
    obtain ⟨q, hq, hqA⟩ := Finset.mem_image.mp hA
    have htwo : ({q, q.swap} : Finset _).card ≤ 2 := by
      simpa using (Finset.card_insert_le q {q.swap})
    apply le_trans (Finset.card_le_card (t := {q, q.swap}) ?_) htwo
    intro r hr
    obtain ⟨hr, hrA⟩ := Finset.mem_filter.mp hr
    have hnq := (Finset.mem_offDiag.mp hq).2.2
    have hnr := (Finset.mem_offDiag.mp hr).2.2
    rw [← hqA, hform r, hform q] at hrA
    have he := chart_collision ht hnr hnq (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hrA)
    rcases he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · exact Finset.mem_insert.mpr (Or.inl (Prod.ext e₁ e₂))
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Prod.ext e₁ e₂))
  have hsub : ((U.offDiag.image F : Finset ℝ) : Set ℝ) ⊆ areas P := by
    intro A hA
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
    exact ⟨a, ha, f q.1, (hf q.1).1, f q.2, (hf q.2).1, (hf q.1).2.1.symm,
      (hf q.2).2.1.symm, fun e => (Finset.mem_offDiag.mp hq).2.2 (f.injective e), rfl⟩
  have hb := Set.ncard_le_ncard hsub (areas_finite P)
  rw [Set.ncard_coe_finset] at hb
  have hcount : U.offDiag.card ≤ 2 * (areas P).ncard :=
    hc.trans (Nat.mul_le_mul_left 2 hb)
  have hreal : (U.offDiag.card : ℝ) ≤ 2 * ((areas P).ncard : ℝ) := by exact_mod_cast hcount
  have hcard : U.card = P.card - 1 := Finset.card_fin _
  have hprod : U.card ≤ U.card * U.card := Nat.le_mul_self _
  rw [Finset.offDiag_card, Nat.cast_sub hprod, Nat.cast_mul, hcard,
    Nat.cast_sub (by omega : 1 ≤ P.card)] at hreal
  push_cast at hreal
  have hn : (3 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hP
  nlinarith [sq_nonneg ((P.card : ℝ) - 3)]

/-- Take the smaller constant and split according to the existence of the chart. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_446704.main := by
  classical
  intro h₁ h₂
  obtain ⟨c, hc, hrem⟩ := h₂
  refine ⟨min (1 / 9 : ℝ) c, lt_min (by norm_num) hc, ?_⟩
  intro P hP hunit
  by_cases hchart : ∃ a ∈ P, ∃ f : Fin (P.card - 1) ↪ ℝ × ℝ,
      ∃ t : Fin (P.card - 1) → ℝ, AlgebraicIndependent ℚ t ∧ ∀ i,
        let u := (1 - (t i) ^ 2) / (1 + (t i) ^ 2)
        let v := 2 * t i / (1 + (t i) ^ 2)
        f i ∈ P ∧ f i ≠ a ∧ f i = (a.1 * u - a.2 * v, a.2 * u + a.1 * v)
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (h₁ P hP hunit hchart)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (hrem P hP hunit hchart)

end OMA.R_mo_446704_R1
