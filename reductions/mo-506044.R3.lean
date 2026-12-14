import OMAStatements.S_mo_506044
import Mathlib.Tactic

/-!
McKay's pair-score problem on complementary slices. For a single pair the
complement incidence function is 1 - 1_i - 1_j + 1_{ij}. On a fixed slice
of size at least two each of these four terms is itself a pair score.
This gives an exact transfer of all moments and of all admissible constants.
The complement approach was described in the problem notes by @bobjones523.
-/
namespace OMA.R_mo_506044_R3

open OMA.S_mo_506044

private lemma vertexCount {v k : ℕ} (s : Finset (Fin v)) (hs : s.card = k)
    (i : Fin v) : (∑ f ∈ s.powersetCard 2, if i ∈ f then (1 : ℝ) else 0) =
      if i ∈ s then ((k - 1 : ℕ) : ℝ) else 0 := by
  classical
  by_cases hi : i ∈ s
  · have h := Finset.card_filter_powersetCard_subset ({i} : Finset (Fin v)) s 2
        (Finset.singleton_subset_iff.mpr hi) (by simp)
    simp only [Finset.singleton_subset_iff, Finset.card_singleton, hs, Nat.reduceSub,
      Nat.choose_one_right] at h
    simp [hi, Finset.sum_boole, h]
  · have hf (f : Finset (Fin v)) (hm : f ∈ s.powersetCard 2) : i ∉ f :=
      fun h => hi ((Finset.mem_powersetCard.mp hm).1 h)
    simp [hi, Finset.sum_eq_zero (fun f hm => if_neg (hf f hm) :
      ∀ f ∈ s.powersetCard 2, (if i ∈ f then (1 : ℝ) else 0) = 0)]

private lemma kernelScore {v k : ℕ} (s e : Finset (Fin v)) (hs : s.card = k)
    (hk : 2 ≤ k) (he : e.card = 2) :
    (∑ f ∈ s.powersetCard 2, (1 / (k.choose 2 : ℝ) -
      (∑ i ∈ e, if i ∈ f then (1 : ℝ) else 0) / ((k - 1 : ℕ) : ℝ) +
      (if e = f then 1 else 0))) = if e ⊆ sᶜ then 1 else 0 := by
  classical
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp he
  have hc : (k.choose 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have hd : ((k - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show k - 1 ≠ 0 by omega)
  simp only [Finset.sum_pair hij, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hs,
    Finset.sum_ite_eq, Finset.mem_powersetCard, he, and_true, vertexCount s hs]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp [Finset.insert_subset_iff, hi, hj, hc, hd]
  all_goals field_simp
  all_goals ring

theorem complementScore {v k : ℕ} (hk : 2 ≤ k) (w : Finset (Fin v) → ℝ) :
    ∃ u : Finset (Fin v) → ℝ, ∀ s : Finset (Fin v), s.card = k →
      (∑ f ∈ s.powersetCard 2, u f) = ∑ e ∈ sᶜ.powersetCard 2, w e := by
  classical
  refine ⟨fun f => ∑ e ∈ (Finset.univ : Finset (Fin v)).powersetCard 2, w e * (1 / (k.choose 2 : ℝ) -
      (∑ i ∈ e, if i ∈ f then (1 : ℝ) else 0) / ((k - 1 : ℕ) : ℝ) +
      (if e = f then 1 else 0)), ?_⟩
  intro s hs
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    _ = ∑ e ∈ (Finset.univ : Finset (Fin v)).powersetCard 2,
          (if e ⊆ sᶜ then w e else 0) := by
        apply Finset.sum_congr rfl
        intro e he
        rw [kernelScore s e hs hk (Finset.mem_powersetCard.mp he).2]
        split <;> simp
    _ = _ := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext e
        simp [and_comm]

theorem complementMoment {v k : ℕ} (hk : 2 ≤ k) (hv : k ≤ v) (w : Finset (Fin v) → ℝ) :
    ∃ u : Finset (Fin v) → ℝ, ∀ p : ℕ, moment k p u = moment (v-k) p w := by
  classical
  obtain ⟨u, hu⟩ := complementScore hk w
  refine ⟨u, fun p => ?_⟩
  unfold moment
  apply Finset.sum_nbij' (fun s => sᶜ) (fun s => sᶜ)
  · intro s hs
    simp [Finset.card_compl, (Finset.mem_powersetCard.mp hs).2]
  · intro s hs
    simp [Finset.card_compl, (Finset.mem_powersetCard.mp hs).2, Nat.sub_sub_self hv]
  · simp
  · simp
  · intro s hs
    rw [hu s (Finset.mem_powersetCard.mp hs).2]

theorem admissible_complement {v k : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ v-k) :
    admissible v k = admissible v (v-k) := by
  have hv : k ≤ v := by omega
  ext C
  constructor
  · intro h w
    obtain ⟨u, hu⟩ := complementMoment hk hv w
    simpa only [hu] using h u
  · intro h w
    obtain ⟨u, hu⟩ := complementMoment hl (Nat.sub_le v k) w
    simpa only [hu, Nat.sub_sub_self hv] using h u

/-- The original optimizer question on the smaller slice, together with the
two endpoints whose complementary slice has fewer than two vertices. -/
def H1 : Prop := ∀ v k : ℕ, 2 ≤ k → k ≤ v → (k ≤ v-k ∨ v-k < 2) →
    ∃ (A : Finset (Fin v)) (α β : ℝ), 0 < moment k 2 (twoClass A α β) ∧
      IsLeast (admissible v k) (moment k 4 (twoClass A α β) / moment k 2 (twoClass A α β)^2)

/-- Compare only normalized two-class families on opposite slices. There is
no quantifier over arbitrary pair weightings or sharp constants. -/
def H2 : Prop := ∀ v k : ℕ, 2 ≤ v-k → v-k < k → k ≤ v →
    ∀ (A : Finset (Fin v)) (α β : ℝ), 0 < moment (v-k) 2 (twoClass A α β) →
    ∃ (B : Finset (Fin v)) (γ δ : ℝ), 0 < moment k 2 (twoClass B γ δ) ∧
      moment (v-k) 4 (twoClass A α β) / moment (v-k) 2 (twoClass A α β)^2 ≤
      moment k 4 (twoClass B γ δ) / moment k 2 (twoClass B γ δ)^2

theorem main : H1 → H2 → type_of% @OMA.S_mo_506044.main := by
  intro smaller transfer v k hk hv
  by_cases h : k ≤ v-k ∨ v-k < 2
  · exact smaller v k hk hv h
  have hl : 2 ≤ v-k := by omega
  have hlt : v-k < k := by omega
  obtain ⟨A, α, β, ha, hleast⟩ := smaller v (v-k) hl (Nat.sub_le ..) (Or.inl (by omega))
  obtain ⟨B, γ, δ, hb, hratio⟩ := transfer v k hl hlt hv A α β ha
  rw [← admissible_complement hk hl] at hleast
  have hbound := hleast.1 (twoClass B γ δ)
  have heq := le_antisymm ((div_le_iff₀ (sq_pos_of_pos hb)).2 hbound) hratio
  exact ⟨B, γ, δ, hb, heq.symm ▸ hleast⟩

end OMA.R_mo_506044_R3
