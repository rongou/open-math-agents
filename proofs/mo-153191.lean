import OMAStatements.S_mo_153191

/-!
In the Banach space of bounded sequences of triples, use the coordinatewise
order on the transformed blocks `(p, q, p + q + wₙ r)`, where `wₙ = 1/(n+1)`.
At level `n` the two net values are supported in block `n`, where their
transformed values are `(wₙ, 0, wₙ)` and `(0, wₙ, wₙ)`. Their coordinatewise
maximum in that block is the transform of `(wₙ, wₙ, -1)`.
-/

open Filter Topology
open scoped ENNReal

namespace OMA.Mo153191Proof

open OMA.S_mo_153191

private abbrev Block := ℝ × ℝ × ℝ
private abbrev V := lp (fun _ : ℕ => Block) ∞

private noncomputable def weight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

private theorem weight_le_one (n : ℕ) : weight n ≤ 1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact (div_le_one (by positivity)).2 (by linarith)

private theorem weight_tendsto : Tendsto weight atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem block_norm_le (z : V) (n : ℕ) : ‖z n‖ ≤ ‖z‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero z n

private def bounded (f : ℕ → Block) (C : ℝ) (hf : ∀ n, ‖f n‖ ≤ C) : V :=
  ⟨f, memℓp_infty ⟨C, by rintro _ ⟨n, rfl⟩; exact hf n⟩⟩

private noncomputable def read (n : ℕ) (z : V) : Block :=
  ((z n).1, (z n).2.1, (z n).1 + (z n).2.1 + weight n * (z n).2.2)

private theorem continuous_read (n : ℕ) : Continuous (read n) := by
  have h : Continuous (fun z : V => z n) := by
    let : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
    exact (lp.lipschitzWith_one_eval ∞ n).continuous
  exact h.fst.prodMk (h.snd.fst.prodMk
    ((h.fst.add h.snd.fst).add (continuous_const.mul h.snd.snd)))

private theorem read_zero (n : ℕ) : read n 0 = 0 := by
  simp [read]

private theorem read_add (n : ℕ) (x y : V) : read n (x + y) = read n x + read n y := by
  simp [read, mul_add]; ring

private theorem read_sub (n : ℕ) (x y : V) : read n (x - y) = read n x - read n y := by
  simp [read, mul_sub]; ring

private theorem read_neg (n : ℕ) (x : V) : read n (-x) = -read n x := by
  simp [read]; ring

private theorem read_smul (n : ℕ) (a : ℝ) (x : V) : read n (a • x) = a • read n x := by
  simp [read, lp.coeFn_smul, smul_eq_mul]; ring

private def K : Set V := {z | ∀ n, 0 ≤ read n z}

private theorem sub_mem_iff (x y : V) : x - y ∈ K ↔ ∀ n, read n y ≤ read n x := by
  change (∀ n, 0 ≤ read n (x - y)) ↔ _
  simp [read_sub, sub_nonneg]

private theorem closed_K : IsClosed K := by
  have hK : K = ⋂ n, {z : V | 0 ≤ read n z} := by
    ext z
    simp [K]
  rw [hK]
  exact isClosed_iInter fun n => isClosed_le continuous_const (continuous_read n)

private theorem add_mem_K (x : V) (hx : x ∈ K) (y : V) (hy : y ∈ K) : x + y ∈ K := by
  intro n
  rw [read_add]
  exact add_nonneg (hx n) (hy n)

private theorem smul_mem_K (a : ℝ) (ha : 0 ≤ a) (x : V) (hx : x ∈ K) : a • x ∈ K := by
  intro n
  rw [read_smul]
  exact smul_nonneg ha (hx n)

private theorem pointed_K (x : V) (hx : x ∈ K) (hnx : -x ∈ K) : x = 0 := by
  apply lp.ext
  funext n
  have hneg := hnx n
  rw [read_neg, neg_nonneg] at hneg
  have h := le_antisymm hneg (hx n)
  have h₁ : (x n).1 = 0 := congrArg Prod.fst h
  have h₂ : (x n).2.1 = 0 := congrArg (fun t : Block => t.2.1) h
  have h₃ : (x n).1 + (x n).2.1 + weight n * (x n).2.2 = 0 :=
    congrArg (fun t : Block => t.2.2) h
  rw [h₁, h₂, zero_add, zero_add] at h₃
  have hr := (mul_eq_zero.mp h₃).resolve_left (weight_pos n).ne'
  exact Prod.ext h₁ (Prod.ext h₂ hr)

private theorem solid_K : (interior K).Nonempty := by
  let e : V := bounded (fun _ => (1, 1, 0)) 1 (by
    intro n
    simp [Prod.norm_def])
  refine ⟨e, mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2 ⟨1 / 2, by norm_num, ?_⟩)⟩
  intro z hz n
  have hz' : ‖z - e‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have h := (block_norm_le (z - e) n).trans_lt hz'
  have h₁ := (norm_fst_le ((z - e) n)).trans_lt h
  have h₂ := (norm_fst_le ((z - e) n).2).trans_lt ((norm_snd_le ((z - e) n)).trans_lt h)
  have h₃ := (norm_snd_le ((z - e) n).2).trans_lt ((norm_snd_le ((z - e) n)).trans_lt h)
  change ‖(z n).1 - 1‖ < 1 / 2 at h₁
  change ‖(z n).2.1 - 1‖ < 1 / 2 at h₂
  change ‖(z n).2.2 - 0‖ < 1 / 2 at h₃
  simp only [Real.norm_eq_abs, sub_zero, abs_lt] at h₁ h₂ h₃
  have hb : -(1 / 2 : ℝ) ≤ weight n * (z n).2.2 := by
    calc
      -(1 / 2 : ℝ) ≤ weight n * -(1 / 2) := by linarith [weight_le_one n]
      _ ≤ weight n * (z n).2.2 := mul_le_mul_of_nonneg_left h₃.1.le (weight_pos n).le
  change 0 ≤ (z n).1 ∧ 0 ≤ (z n).2.1 ∧ 0 ≤ (z n).1 + (z n).2.1 + weight n * (z n).2.2
  exact ⟨by linarith [h₁.1], by linarith [h₂.1], by linarith [h₁.1, h₂.1]⟩

private noncomputable def spike (n : ℕ) (t : Block) : V :=
  bounded (fun j => if j = n then t else 0) ‖t‖ (by
    intro j
    split_ifs
    · exact le_rfl
    · simp)

private theorem spike_apply (n j : ℕ) (t : Block) :
    spike n t j = if j = n then t else 0 := rfl

private theorem norm_spike (n : ℕ) (t : Block) : ‖spike n t‖ = ‖t‖ := by
  apply le_antisymm
  · apply lp.norm_le_of_forall_le (norm_nonneg t)
    intro j
    rw [spike_apply]
    split_ifs <;> simp
  · simpa [spike_apply] using block_norm_le (spike n t) n

private structure Stage where
  level : ℕ
  side : Bool

private instance : Preorder Stage := Preorder.lift Stage.level

private instance : IsDirected Stage (· ≤ ·) :=
  ⟨fun a b => ⟨⟨max a.level b.level, false⟩,
    show a.level ≤ max a.level b.level from le_max_left _ _,
    show b.level ≤ max a.level b.level from le_max_right _ _⟩⟩

private instance : Nonempty Stage := ⟨⟨0, false⟩⟩

private noncomputable def sample (a : Stage) : V :=
  spike a.level (if a.side then (weight a.level, 0, 0) else (0, weight a.level, 0))

private theorem norm_sample (a : Stage) : ‖sample a‖ = weight a.level := by
  rw [sample, norm_spike]
  cases a.side <;> simp [Prod.norm_def, Real.norm_eq_abs, abs_of_pos (weight_pos a.level),
    (weight_pos a.level).le]

private theorem read_sample_same (a : Stage) :
    read a.level (sample a) =
      if a.side then (weight a.level, 0, weight a.level) else (0, weight a.level, weight a.level) := by
  cases a with
  | mk n b => cases b <;> simp [sample, read, spike_apply]

private theorem read_sample_ne (a : Stage) (j : ℕ) (hj : j ≠ a.level) :
    read j (sample a) = 0 := by
  simp [read, sample, spike_apply, hj]

private theorem read_sample_nonneg (a : Stage) (j : ℕ) : 0 ≤ read j (sample a) := by
  by_cases hj : j = a.level
  · subst j
    rw [read_sample_same]
    cases a.side <;> simp [Prod.le_def, (weight_pos a.level).le]
  · simp [read_sample_ne a j hj]

private theorem not_normal_K :
    ¬ ∃ C : ℝ, ∀ x y : V, x ∈ K → y - x ∈ K → ‖x‖ ≤ C * ‖y‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  let x := spike n (0, 0, 1)
  let a : Stage := ⟨n, true⟩
  have hread (j : ℕ) : read j x = if j = n then (0, 0, weight n) else 0 := by
    by_cases hj : j = n
    · subst j
      simp [x, read, spike_apply]
    · simp [x, read, spike_apply, hj]
  have hx : x ∈ K := by
    intro j
    rw [hread]
    split_ifs <;> simp [Prod.le_def, (weight_pos n).le]
  have hy : sample a - x ∈ K := (sub_mem_iff _ _).2 (by
    intro j
    rw [hread]
    by_cases hj : j = n
    · subst j
      rw [if_pos rfl]
      change (0, 0, weight n) ≤ read a.level (sample a)
      rw [read_sample_same]
      simp [a, Prod.le_def, (weight_pos n).le]
    · simp [hj, read_sample_nonneg])
  have h := hC x (sample a) hx hy
  rw [norm_sample] at h
  have hxnorm : ‖x‖ = 1 := by
    simp [x, norm_spike, Prod.norm_def]
  rw [hxnorm] at h
  change 1 ≤ C * weight n at h
  rw [weight, mul_one_div, le_div_iff₀ (by positivity)] at h
  linarith

private noncomputable def supremum (a : Stage) : V :=
  bounded (fun j => if a.level ≤ j then (weight j, weight j, -1) else 0) 1 (by
    intro j
    split_ifs <;> simp [Prod.norm_def, Real.norm_eq_abs, abs_of_pos (weight_pos j),
      weight_le_one j])

private theorem read_supremum (a : Stage) (j : ℕ) :
    read j (supremum a) = if a.level ≤ j then (weight j, weight j, weight j) else 0 := by
  unfold read
  have h : supremum a j = if a.level ≤ j then (weight j, weight j, -1) else 0 := rfl
  rw [h]
  split_ifs <;> simp

private theorem read_supremum_nonneg (a : Stage) (j : ℕ) : 0 ≤ read j (supremum a) := by
  rw [read_supremum]
  split_ifs <;> simp [Prod.le_def, (weight_pos j).le]

private theorem sample_tail_inf (a : Stage) :
    IsInfK K {v | ∃ b, a ≤ b ∧ sample b = v} 0 := by
  constructor
  · rintro _ ⟨b, _, rfl⟩
    exact (sub_mem_iff _ _).2 fun j => by simpa [read_zero] using read_sample_nonneg b j
  · intro u hu
    apply (sub_mem_iff _ _).2
    intro j
    let b : Stage := ⟨max a.level j + 1, false⟩
    have hab : a ≤ b := (le_max_left a.level j).trans (Nat.le_succ _)
    have hj : j ≠ b.level := ((le_max_right a.level j).trans_lt (Nat.lt_succ_self _)).ne
    have h := (sub_mem_iff _ _).1 (hu (sample b) ⟨b, hab, rfl⟩) j
    rwa [read_sample_ne b j hj, ← read_zero] at h

private theorem sample_tail_sup (a : Stage) :
    IsSupK K {v | ∃ b, a ≤ b ∧ sample b = v} (supremum a) := by
  constructor
  · rintro _ ⟨b, hab, rfl⟩
    apply (sub_mem_iff _ _).2
    intro j
    by_cases hj : j = b.level
    · subst j
      rw [read_supremum, if_pos (show a.level ≤ b.level from hab), read_sample_same]
      cases b.side <;> simp [Prod.le_def, (weight_pos b.level).le]
    · rw [read_sample_ne b j hj]
      exact read_supremum_nonneg a j
  · intro u hu
    apply (sub_mem_iff _ _).2
    intro j
    rw [read_supremum]
    by_cases hj : a.level ≤ j
    · let b₁ : Stage := ⟨j, true⟩
      let b₂ : Stage := ⟨j, false⟩
      have h₁ := (sub_mem_iff _ _).1 (hu (sample b₁) ⟨b₁, hj, rfl⟩) b₁.level
      have h₂ := (sub_mem_iff _ _).1 (hu (sample b₂) ⟨b₂, hj, rfl⟩) b₂.level
      rw [read_sample_same] at h₁ h₂
      rw [if_pos hj]
      exact ⟨h₁.1, h₂.2.1, h₁.2.2⟩
    · let b : Stage := ⟨a.level, true⟩
      have hab : a ≤ b := show a.level ≤ a.level from le_rfl
      have h := (sub_mem_iff _ _).1 (hu (sample b) ⟨b, hab, rfl⟩) j
      have hj' : j ≠ b.level := fun he => hj (show a.level ≤ j from he.ge)
      rw [read_sample_ne b j hj'] at h
      simpa [hj] using h

private theorem sample_tendsto : Tendsto sample atTop (𝓝 0) := by
  have hlevel : Tendsto Stage.level atTop atTop := by
    apply tendsto_atTop.2
    intro n
    exact eventually_atTop.2 ⟨⟨n, false⟩, fun _ h => h⟩
  apply tendsto_zero_iff_norm_tendsto_zero.2
  simpa only [Function.comp_def, norm_sample] using weight_tendsto.comp hlevel

private theorem supremum_not_tendsto : ¬ Tendsto supremum atTop (𝓝 0) := by
  intro ht
  have he := (tendsto_zero_iff_norm_tendsto_zero.1 ht).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨a, ha⟩ := he.exists
  have h := (norm_snd_le (supremum a a.level).2).trans
    ((norm_snd_le (supremum a a.level)).trans (block_norm_le (supremum a) a.level))
  have hs : supremum a a.level = (weight a.level, weight a.level, -1) := by
    change (if a.level ≤ a.level then _ else _) = _
    rw [if_pos le_rfl]
  rw [hs] at h
  simp at h
  exact (not_lt_of_ge h) ha

end OMA.Mo153191Proof

open OMA.Mo153191Proof in
theorem OMA.solution : type_of% @OMA.S_mo_153191.main := by
  refine ⟨V, inferInstance, inferInstance, inferInstance, K, closed_K, add_mem_K, smul_mem_K,
    pointed_K, solid_K, not_normal_K, Stage, inferInstance, inferInstance, inferInstance,
    sample, fun _ => 0, supremum, 0, sample_tendsto, sample_tail_inf, sample_tail_sup, ?_⟩
  exact fun h => supremum_not_tendsto h.2
