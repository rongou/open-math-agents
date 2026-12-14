import OMAReductions.R_mo_506044_R2

/-!
# Critical fourth moments on the subset incidence space

Credit: @gearashi

An extremizer exists on the unit sphere in the image of the pair-to-block
incidence map. Expanding the quartic along a tangent direction gives a cubic
stationarity identity and a necessary second-order inequality. Only critical
values exceeding the one-edge example need a two-class competitor. For
blocks omitting at most two vertices, explicit weights isolate one block
and attain the sharp constant one. The remaining hypotheses cover the two
sides of the middle slice.
-/

open scoped BigOperators
open Finset

namespace OMA.R_mo_506044_R2_H1_R1

section Variational
variable {ι : Type*} [Fintype ι]

private theorem continuous_powerSum (p : ℕ) : Continuous (fun (x : ι → ℝ) => ∑ i, x i ^ p) := by
  fun_prop

private theorem powerSum_smul (r : ℝ) (x : ι → ℝ) (p : ℕ) :
    (∑ i, (r • x) i ^ p) = r ^ p * (∑ i, x i ^ p) := by
  simp [Finset.mul_sum, mul_pow, Pi.smul_apply]

private theorem energy_nonneg (x : ι → ℝ) : 0 ≤ (∑ i, x i ^ 2) := by
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

private theorem eq_zero_of_energy_zero (x : ι → ℝ) (h : (∑ i, x i ^ 2) = 0) : x = 0 := by
  funext i
  have hi : x i ^ 2 ≤ (∑ i, x i ^ 2) :=
    Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  simp only [Pi.zero_apply]
  nlinarith

private theorem normalize {U : Submodule ℝ (ι → ℝ)} {x : ι → ℝ}
    (hx : x ∈ U) (hp : 0 < (∑ i, x i ^ 2)) :
    let r := (Real.sqrt ((∑ i, x i ^ 2)))⁻¹
    r • x ∈ U ∧ (∑ i, (r • x) i ^ 2) = 1 ∧
      (∑ i, x i ^ 4) = (∑ i, (r • x) i ^ 4) * (∑ i, x i ^ 2) ^ 2 := by
  dsimp only
  have hsq := Real.sq_sqrt hp.le
  have hn := (Real.sqrt_pos.2 hp).ne'
  refine ⟨U.smul_mem _ hx, ?_, ?_⟩
  · rw [powerSum_smul, inv_pow, hsq, inv_mul_cancel₀ hp.ne']
  · rw [powerSum_smul, inv_pow]
    field_simp
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hsq]

theorem attain (U : Submodule ℝ (ι → ℝ)) (nonzero : ∃ x ∈ U, 0 < (∑ i, x i ^ 2)) :
    ∃ x ∈ U, (∑ i, x i ^ 2) = 1 ∧
      ∀ y ∈ U, (∑ i, y i ^ 4) ≤ (∑ i, x i ^ 4) * (∑ i, y i ^ 2) ^ 2 := by
  classical
  let s := (U : Set (ι → ℝ)) ∩ {x | (∑ i, x i ^ 2) = 1}
  have closed : IsClosed s := U.closed_of_finiteDimensional.inter
    (isClosed_eq (continuous_powerSum 2) continuous_const)
  have sub : s ⊆ Set.Icc (fun _ => (-1:ℝ)) (fun _ => 1) := by
    intro x hx
    have he : (∑ i, x i ^ 2) = 1 := hx.2
    have bound (i : ι) : x i ^ 2 ≤ 1 := he ▸
      Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact ⟨fun i => by nlinarith [bound i], fun i => by nlinarith [bound i]⟩
  have s_nonempty : s.Nonempty := by
    obtain ⟨x,hx,hp⟩ := nonzero
    obtain ⟨hmem,he,_⟩ := normalize hx hp
    exact ⟨_,hmem,he⟩
  have compact : IsCompact s := isCompact_Icc.of_isClosed_subset closed sub
  obtain ⟨x,hx,hmax⟩ := compact.exists_isMaxOn s_nonempty (continuous_powerSum 4).continuousOn
  refine ⟨x,hx.1,hx.2,?_⟩
  intro y hy
  by_cases hp : 0 < (∑ i, y i ^ 2)
  · obtain ⟨hm,h1,h4⟩ := normalize hy hp
    rw [h4]
    exact mul_le_mul_of_nonneg_right (hmax ⟨hm,h1⟩) (sq_nonneg _)
  · have he := (energy_nonneg y).antisymm' (le_of_not_gt hp)
    have hz := eq_zero_of_energy_zero y he
    simp [hz]

private theorem nonneg_at_zero {f : ℝ → ℝ} (hc : Continuous f) (h : ∀ t > 0, 0 ≤ f t) :
    0 ≤ f 0 := by
  apply ge_of_tendsto (hc.continuousAt.continuousWithinAt (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h t ht

private theorem quartic_min {a b c d : ℝ}
    (h : ∀ t : ℝ, 0 ≤ a*t + b*t^2 + c*t^3 + d*t^4) : a = 0 ∧ 0 ≤ b := by
  have hi (t : ℝ) (ht : 0 < t) : 0 ≤ a + b*t + c*t^2 + d*t^3 := by
    apply nonneg_of_mul_nonneg_right (a := t) _ ht
    nlinarith only [h t]
  have lo (t : ℝ) (ht : 0 < t) : 0 ≤ -a + b*t - c*t^2 + d*t^3 := by
    apply nonneg_of_mul_nonneg_right (a := t) _ ht
    nlinarith only [h (-t)]
  have ha : 0 ≤ a := by simpa using nonneg_at_zero (by fun_prop) hi
  have hb : a ≤ 0 := by simpa using nonneg_at_zero (by fun_prop) lo
  obtain rfl : a = 0 := le_antisymm hb ha
  refine ⟨rfl, ?_⟩
  have both (t : ℝ) (ht : 0 < t) : 0 ≤ b + d*t^2 := by
    apply nonneg_of_mul_nonneg_right (a := t) _ ht
    linarith only [hi t ht, lo t ht]
  simpa using nonneg_at_zero (by fun_prop) both

private theorem energy_line (x y : ι → ℝ) (t : ℝ) :
    (∑ i, (x + t • y) i ^ 2) = (∑ i, x i ^ 2) + 2*t*(∑ i, x i*y i) + t^2*(∑ i, y i ^ 2) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem fourth_line (x y : ι → ℝ) (t : ℝ) :
    (∑ i, (x + t • y) i ^ 4) = (∑ i, x i ^ 4) + 4*t*(∑ i, x i^3*y i) +
      6*t^2*(∑ i, x i^2*y i^2) + 4*t^3*(∑ i, x i*y i^3) + t^4*(∑ i, y i ^ 4) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem stationary_of_max {U : Submodule ℝ (ι → ℝ)} {x : ι → ℝ}
    (hx : x ∈ U) (h1 : (∑ i, x i ^ 2) = 1)
    (hmax : ∀ z ∈ U, (∑ i, z i ^ 4) ≤ (∑ i, x i ^ 4) * (∑ i, z i ^ 2) ^ 2) :
    ∀ y ∈ U, (∑ i, x i * y i) = 0 →
    (∑ i, x i ^ 3 * y i) = 0 ∧
    3 * (∑ i, x i ^ 2 * y i ^ 2) ≤ (∑ i, x i ^ 4) * (∑ i, y i ^ 2) := by
  intro y hy ht
  have h (t : ℝ) := hmax (x + t • y) (U.add_mem hx (U.smul_mem t hy))
  simp only [energy_line, fourth_line, h1, ht, mul_zero, add_zero] at h
  have co := quartic_min (a := -4 * ∑ i, x i ^ 3 * y i)
    (b := 2*(∑ i, x i ^ 4)*(∑ i, y i ^ 2) - 6*(∑ i, x i^2*y i^2))
    (c := -4 * ∑ i, x i*y i^3) (d := (∑ i, x i ^ 4) * (∑ i, y i ^ 2) ^ 2 - (∑ i, y i ^ 4))
    (fun t => by nlinarith only [h t])
  constructor <;> linarith [co.1,co.2]

end Variational

open OMA.S_mo_506044

def H1 : Prop := ∀ v k : ℕ, 3 ≤ k → 2*k ≤ v →
    v - 2 < 4096 * (k-2) * (k.choose 2)^2 * (k.choose 2 + 1)^2 →
    let L : (Finset (Fin v) → ℝ) →ₗ[ℝ] (↥((Finset.univ : Finset (Fin v)).powersetCard k) → ℝ) :=
      LinearMap.pi fun T => ∑ e ∈ T.val.powersetCard 2, LinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin v) => ℝ) e
    ∀ x ∈ L.range, (∑ i, x i ^ 2) = 1 →
    (∀ y ∈ L.range, (∑ i, x i*y i) = 0 → (∑ i, x i^3*y i) = 0 ∧
      3*(∑ i, x i^2*y i^2) ≤ (∑ i, x i^4)*(∑ i, y i^2)) →
    1 < ((v-2).choose (k-2) : ℝ) * (∑ i, x i^4) →
    ∃ (A : Finset (Fin v)) (α β : ℝ), 0 < moment k 2 (twoClass A α β) ∧
      (∑ i, x i^4) * moment k 2 (twoClass A α β) ^ 2 ≤ moment k 4 (twoClass A α β)

def H2 : Prop := ∀ v k : ℕ, 3 ≤ k → k+2 < v → v < 2*k →
    v - 2 < 4096 * (k-2) * (k.choose 2)^2 * (k.choose 2 + 1)^2 →
    let L : (Finset (Fin v) → ℝ) →ₗ[ℝ] (↥((Finset.univ : Finset (Fin v)).powersetCard k) → ℝ) :=
      LinearMap.pi fun T => ∑ e ∈ T.val.powersetCard 2, LinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin v) => ℝ) e
    ∀ x ∈ L.range, (∑ i, x i ^ 2) = 1 →
    (∀ y ∈ L.range, (∑ i, x i*y i) = 0 → (∑ i, x i^3*y i) = 0 ∧
      3*(∑ i, x i^2*y i^2) ≤ (∑ i, x i^4)*(∑ i, y i^2)) →
    1 < ((v-2).choose (k-2) : ℝ) * (∑ i, x i^4) →
    ∃ (A : Finset (Fin v)) (α β : ℝ), 0 < moment k 2 (twoClass A α β) ∧
      (∑ i, x i^4) * moment k 2 (twoClass A α β) ^ 2 ≤ moment k 4 (twoClass A α β)

section Endpoints

private theorem quartic_le_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (∑ i, x i ^ 4) ≤ (∑ i, x i ^ 2) ^ 2 := by
  calc
    _ = ∑ i, x i ^ 2 * x i ^ 2 := by
      apply Finset.sum_congr rfl; intro _ _; ring
    _ ≤ ∑ i, (∑ i, x i ^ 2) * x i ^ 2 := by
      apply Finset.sum_le_sum; intro i _
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
        (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, sq]


private theorem class_score {v : ℕ} (T A : Finset (Fin v)) (a b : ℝ) :
    (∑ e ∈ T.powersetCard 2, twoClass A a b e) =
      a * T.card.choose 2 + (1-a) * (T ∩ A).card.choose 2 +
        (b-a) * (T \ A).card.choose 2 := by
  classical
  let E := T.powersetCard 2
  have inside : E.filter (· ⊆ A) = (T ∩ A).powersetCard 2 := by
    ext e; simp only [E, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]; tauto
  have outside : E.filter (fun e => Disjoint e A) = (T \ A).powersetCard 2 := by
    ext e; simp only [E, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff]; tauto
  have no_both (e : Finset (Fin v)) (he : e ∈ E) (hi : e ⊆ A) : ¬ Disjoint e A := by
    intro ho
    have empty : e = ∅ := disjoint_self.mp (ho.mono_right hi)
    have cnt := (Finset.mem_powersetCard.mp he).2
    simp [empty] at cnt
  change (∑ e ∈ E, _) = _
  calc
    _ = ∑ e ∈ E, (a + (if e ⊆ A then 1-a else 0) + (if Disjoint e A then b-a else 0)) := by
      apply Finset.sum_congr rfl; intro e he
      by_cases hi : e ⊆ A
      · simp [twoClass, hi, no_both e he hi]
      · by_cases ho : Disjoint e A <;> simp [twoClass,hi,ho]
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        inside, outside, Finset.card_powersetCard, E]
      ring

private theorem codim_score {v k : ℕ} (_hk : 2 ≤ k) (hv : v ≤ k+2)
    (A T : Finset (Fin v)) (ha : A.card = k) (ht : T.card = k) :
    (∑ e ∈ T.powersetCard 2, twoClass A (-((k:ℝ)-2)/2) (((k:ℝ)-1)*(k-2)/2) e) =
      if T = A then (k.choose 2 : ℝ) else 0 := by
  classical
  rw [class_score,ht]
  have hsum := Finset.card_sdiff_add_card_inter T A
  have hrange : (T \ A).card ≤ 2 := by
    have hs : T \ A ⊆ Finset.univ \ A := Finset.sdiff_subset_sdiff (Finset.subset_univ T) Finset.Subset.rfl
    have hc := Finset.card_le_card hs
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,ha] at hc
    omega
  by_cases heq : T = A
  · subst T; simp [ha]; ring
  rw [if_neg heq]
  have hpos : 0 < (T \ A).card := by
    by_contra! h
    have sub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega : (T \ A).card = 0))
    exact heq (Finset.eq_of_subset_of_card_le sub (by omega))
  have hs : ((T ∩ A).card : ℝ) = k - ((T \ A).card : ℝ) := by
    rw [← ht, eq_sub_iff_add_eq, add_comm]; exact_mod_cast hsum
  simp only [Nat.cast_choose_two, hs]
  rcases (by omega : (T \ A).card = 1 ∨ (T \ A).card = 2) with h | h <;> rw [h] <;> push_cast <;> ring

private theorem codim_candidate {v k : ℕ} (hk : 2 ≤ k) (hkv : k ≤ v) (hv : v ≤ k+2)
    {x : ↥((Finset.univ : Finset (Fin v)).powersetCard k) → ℝ} (hx : (∑ i, x i ^ 2) = 1) :
    ∃ (A : Finset (Fin v)) (α β : ℝ), 0 < moment k 2 (twoClass A α β) ∧
      (∑ i, x i ^ 4) * moment k 2 (twoClass A α β) ^ 2 ≤ moment k 4 (twoClass A α β) := by
  classical
  obtain ⟨A, _, ha⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin v)))
    (n := k) (by simpa using hkv)
  let a := -((k:ℝ)-2)/2
  let b := ((k:ℝ)-1)*(k-2)/2
  have ha' : A ∈ (Finset.univ : Finset (Fin v)).powersetCard k :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,ha⟩
  have m (p : ℕ) (hp : p ≠ 0) : moment k p (twoClass A a b) = (k.choose 2 : ℝ)^p := by
    unfold moment
    rw [Finset.sum_eq_single A]
    · rw [codim_score hk hv A A ha ha, if_pos rfl]
    · intro T hT hTA
      rw [codim_score hk hv A T ha (Finset.mem_powersetCard.mp hT).2, if_neg hTA, zero_pow hp]
    · exact fun h => (h ha').elim
  refine ⟨A,a,b,?_,?_⟩
  · rw [m 2 (by decide)]
    exact sq_pos_of_pos (by exact_mod_cast Nat.choose_pos hk)
  · rw [m 4 (by decide),m 2 (by decide)]
    have hu := quartic_le_sq x
    rw [hx,one_pow] at hu
    calc
      _ ≤ 1 * ((k.choose 2 : ℝ)^2)^2 := mul_le_mul_of_nonneg_right hu (sq_nonneg _)
      _ = _ := by ring

end Endpoints

theorem main : H1 → H2 → OMA.R_mo_506044_R2.H1 := by
  intro sparse dense v k hk hv hrange
  classical
  let L : (Finset (Fin v) → ℝ) →ₗ[ℝ] (↥((Finset.univ : Finset (Fin v)).powersetCard k) → ℝ) :=
      LinearMap.pi fun T => ∑ e ∈ T.val.powersetCard 2, LinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin v) => ℝ) e
  let U := L.range
  have moment_eq (p : ℕ) (w : Finset (Fin v) → ℝ) : (∑ t, L w t ^ p) = moment k p w := by
    unfold moment
    simp only [L,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.proj_apply]
    convert! Finset.sum_finset_coe (fun T : Finset (Fin v) => (∑ e ∈ T.powersetCard 2, w e)^p)
      ((Finset.univ : Finset (Fin v)).powersetCard k) using 1
  let D : ℝ := (v - 2).choose (k - 2)
  have hD : 0 < D := by
    dsimp [D]; exact_mod_cast Nat.choose_pos (show k-2 ≤ v-2 by omega)
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin v)))
    (n := 2) (by simpa using hk.trans hv)
  have star₂ : moment k 2 (twoClass A 0 0) = D := OMA.R_mo_506044_R2.single_moment A hA hk 2 (by decide)
  have star₄ : moment k 4 (twoClass A 0 0) = D := OMA.R_mo_506044_R2.single_moment A hA hk 4 (by decide)
  have nonzero : ∃ x ∈ U, 0 < (∑ i, x i ^ 2) :=
    ⟨L (twoClass A 0 0), ⟨_,rfl⟩, by rwa [moment_eq,star₂]⟩
  obtain ⟨x,hx,h1,hmax⟩ := attain U nonzero
  have bound (w : Finset (Fin v) → ℝ) :
      moment k 4 w ≤ (∑ i, x i ^ 4) * moment k 2 w ^ 2 := by
    simpa only [moment_eq] using hmax (L w) ⟨w,rfl⟩
  have reach : ∃ (A : Finset (Fin v)) (α β : ℝ), 0 < moment k 2 (twoClass A α β) ∧
      (∑ i, x i ^ 4) * moment k 2 (twoClass A α β) ^ 2 ≤ moment k 4 (twoClass A α β) := by
    by_cases near : v ≤ k+2
    · exact codim_candidate hk hv near h1
    by_cases beats : 1 < D * (∑ i, x i ^ 4)
    · have Dne : D ≠ 1 := by
        intro h; rw [h,one_mul] at beats
        have hu := quartic_le_sq x
        rw [h1,one_pow] at hu
        linarith
      have hk3 : 3 ≤ k := by
        by_contra! h; obtain rfl : k = 2 := by omega
        simp [D] at Dne
      have hsmall := hrange.resolve_left (by omega)
      have cmp : ∀ x ∈ L.range, (∑ i, x i ^ 2) = 1 →
    (∀ y ∈ L.range, (∑ i, x i*y i) = 0 → (∑ i, x i^3*y i) = 0 ∧
      3*(∑ i, x i^2*y i^2) ≤ (∑ i, x i^4)*(∑ i, y i^2)) →
    1 < ((v-2).choose (k-2) : ℝ) * (∑ i, x i^4) →
    ∃ (A : Finset (Fin v)) (α β : ℝ), 0 < moment k 2 (twoClass A α β) ∧
      (∑ i, x i^4) * moment k 2 (twoClass A α β) ^ 2 ≤ moment k 4 (twoClass A α β) := by
        by_cases hs : 2*k ≤ v
        · exact sparse v k hk3 hs hsmall
        · exact dense v k hk3 (by omega) (by omega) hsmall
      exact cmp x hx h1 (stationary_of_max hx h1 hmax) beats
    · refine ⟨A,0,0, by rwa [star₂], ?_⟩
      rw [star₂,star₄]
      have h := mul_le_mul_of_nonneg_right (le_of_not_gt beats) hD.le
      nlinarith only [h]
  obtain ⟨B,α,β,hpos,hatt⟩ := reach
  let w := twoClass B α β
  have rat : moment k 4 w / moment k 2 w ^ 2 = (∑ i, x i ^ 4) := by
    apply (div_eq_iff (sq_pos_of_pos hpos).ne').2
    exact le_antisymm (bound w) hatt
  refine ⟨B,α,β,hpos,?_,?_⟩
  · change moment k 4 w / moment k 2 w ^ 2 ∈ admissible v k
    rw [rat]
    exact bound
  · intro c hc
    exact (div_le_iff₀ (sq_pos_of_pos hpos)).2 (hc w)

end OMA.R_mo_506044_R2_H1_R1


