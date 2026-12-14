import OMAReductions.R_erdos_132_R1_H2_R1_H2_R2_H2_R1

-- Step erdos-132.R1.H2.R1.H2.R2.H2 of reduction erdos-132.R1.H2.R1.H2.R2.
-- The body below is the ACCEPTED step proof proofs/erdos-132.R1.H2.R1.H2.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> oma_step_erdos_132_R1_H2_R1_H2); all credit for that proof goes to its author(s).
-- The step is proved in the tail from that proof's own lemmas.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).

-- Step erdos-132.R1.H2.R1.H2: projection of the merged root proof proofs/erdos-132.R1.H2.lean,
-- copied verbatim below (credit to its authors as stated in its header), with its final
-- theorem renamed from OMA.solution to OMA.rootSolution_erdos_132_R1_H2.
-- Step erdos-132.R1.H2: hypothesis H2 of reduction erdos-132.R1
-- Credit: @factory-ahmet-demirbas
-- H2 := ∀ k : ℕ, ∃ N : ℕ, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ A.card →     (A.offDiag.image (fun p => dist p.1 p.2)).card + 2 ≤ A.card / 2 + k →     k ≤ (rareDistances A).card

/- Source. Lean text of the workstream, written from the workstream's written proof. That
proof takes its architecture from the written proof of an outside Lean project on this
problem, which has no licence. Measured against the Lean files of that project, each part
of this file has at most 2 percent of its text (the bytes of its tokens) in common runs
of 12 tokens.
The first step (Erdos132.FirstStep) is adapted from the desk file
reductions/erdos-132.R2.lean; more than half of its lines are lines of that file. -/
section
namespace LemmaO
open Finset
open scoped Pointwise
noncomputable def nxt (A : Finset ℝ) (x : ℝ) : ℝ :=
  if h : (A.filter (fun z => x < z)).Nonempty then (A.filter (fun z => x < z)).min' h else x
noncomputable def body (A : Finset ℝ) : Finset ℝ := A.filter (fun x => ∃ z ∈ A, x < z)
lemma body_subset (A : Finset ℝ) : body A ⊆ A := filter_subset _ _
lemma nxt_spec {A : Finset ℝ} {x : ℝ} (hx : x ∈ body A) :
    nxt A x ∈ A ∧ x < nxt A x ∧ ∀ z ∈ A, x < z → nxt A x ≤ z := by
  obtain ⟨z, hz, hxz⟩ := (mem_filter.mp hx).2
  have hne : (A.filter (fun z => x < z)).Nonempty := ⟨z, mem_filter.mpr ⟨hz, hxz⟩⟩
  have hm := Finset.min'_mem _ hne
  have he : nxt A x = (A.filter (fun z => x < z)).min' hne := by
    unfold nxt
    rw [dif_pos hne]
  rw [he]
  exact ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2,
    fun w hw hxw => Finset.min'_le _ _ (mem_filter.mpr ⟨hw, hxw⟩)⟩
lemma nxt_le_of_lt {A : Finset ℝ} {x x' : ℝ} (hx : x ∈ body A) (hx' : x' ∈ body A)
    (h : x < x') : nxt A x ≤ x' :=
  (nxt_spec hx).2.2 x' (body_subset A hx') h
lemma card_le_body_succ (A : Finset ℝ) : A.card ≤ (body A).card + 1 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · have hsub : A ⊆ insert (A.max' hA) (body A) := by
      intro x hx
      rcases (A.le_max' x hx).eq_or_lt with h | h
      · rw [h]
        exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hx, A.max' hA, A.max'_mem hA, h⟩)
    calc A.card ≤ (insert (A.max' hA) (body A)).card := card_le_card hsub
      _ ≤ (body A).card + 1 := card_insert_le _ _
lemma sum_rank_le (I : Finset ℝ) (lo hi : ℝ → ℝ) (hlt : ∀ x ∈ I, lo x < hi x)
    (hdisj : ∀ x ∈ I, ∀ x' ∈ I, x < x' → hi x ≤ lo x') (S : Finset ℝ)
    (hS : ∀ x ∈ I, ∀ z ∈ I, hi z - lo z ≤ hi x - lo x → lo x + (hi z - lo z) ∈ S) :
    ∑ x ∈ I, ((I.image (fun z => hi z - lo z)).filter (fun δ => δ ≤ hi x - lo x)).card
      ≤ S.card := by
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn (fun p : (Σ _ : ℝ, ℝ) => lo p.1 + p.2)
  · rintro ⟨x, δ⟩ hp
    obtain ⟨hx, hδ⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hδ1, hδ2⟩ := mem_filter.mp hδ
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hδ1
    exact hS x hx z hz hδ2
  · rintro ⟨x, δ⟩ hp ⟨x', δ'⟩ hp' heq
    obtain ⟨hx, hδ⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hδ1, hδ2⟩ := mem_filter.mp hδ
    obtain ⟨z, hz, hzδ⟩ := mem_image.mp hδ1
    obtain ⟨hx', hδ'⟩ := Finset.mem_sigma.mp hp'
    obtain ⟨hδ1', hδ2'⟩ := mem_filter.mp hδ'
    obtain ⟨z', hz', hzδ'⟩ := mem_image.mp hδ1'
    have hpos : 0 < δ := by have := hlt z hz; dsimp only at hzδ; linarith
    have hpos' : 0 < δ' := by have := hlt z' hz'; dsimp only at hzδ'; linarith
    dsimp only at heq hδ2 hδ2'
    have hxx : x = x' := by
      rcases lt_trichotomy x x' with h | h | h
      · have := hdisj x hx x' hx' h
        linarith
      · exact h
      · have := hdisj x' hx' x hx h
        linarith
    subst hxx
    have hδδ : δ = δ' := by linarith
    subst hδδ
    rfl
lemma card_rank_le (G : Finset ℝ) (u : ℝ) (hu : 0 ≤ u) :
    ((G.filter (fun δ => ((G.filter (fun δ' => δ' ≤ δ)).card : ℝ) ≤ u)).card : ℝ) ≤ u := by
  rcases (G.filter (fun δ => ((G.filter (fun δ' => δ' ≤ δ)).card : ℝ) ≤ u)).eq_empty_or_nonempty
    with h | h
  · rw [h]
    simpa using hu
  · have hm := Finset.max'_mem _ h
    have hm2 := (mem_filter.mp hm).2
    have hsub : G.filter (fun δ => ((G.filter (fun δ' => δ' ≤ δ)).card : ℝ) ≤ u) ⊆
        G.filter (fun δ' => δ' ≤
          (G.filter (fun δ => ((G.filter (fun δ' => δ' ≤ δ)).card : ℝ) ≤ u)).max' h) := by
      intro δ hδ
      exact mem_filter.mpr ⟨(mem_filter.mp hδ).1, Finset.le_max' _ δ hδ⟩
    have h1 : ((G.filter (fun δ => ((G.filter (fun δ' => δ' ≤ δ)).card : ℝ) ≤ u)).card : ℝ) ≤
        ((G.filter (fun δ' => δ' ≤
          (G.filter (fun δ => ((G.filter (fun δ' => δ' ≤ δ)).card : ℝ) ≤ u)).max' h)).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    exact le_trans h1 hm2
theorem lemmaS_real (A : Finset ℝ) (f : ℝ → ℝ)
    (hf : ∀ x ∈ A, ∀ x' ∈ A, x < x' → f x < f x') (μ : ℕ)
    (hμ : ∀ d e : ℝ,
      ((body A).filter (fun x => nxt A x - x = d ∧ f (nxt A x) - f x = e)).card ≤ μ)
    (SP SQ : Finset ℝ)
    (hSP : ∀ x ∈ body A, ∀ z ∈ body A, nxt A z - z ≤ nxt A x - x → x + (nxt A z - z) ∈ SP)
    (hSQ : ∀ x ∈ body A, ∀ z ∈ body A, f (nxt A z) - f z ≤ f (nxt A x) - f x →
      f x + (f (nxt A z) - f z) ∈ SQ)
    (hne : (body A).Nonempty) (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    ((body A).card : ℝ) < μ * u * v + SP.card / u + SQ.card / v := by
  classical
  let d : ℝ → ℝ := fun x => nxt A x - x
  let e : ℝ → ℝ := fun x => f (nxt A x) - f x
  let D : Finset ℝ := (body A).image d
  let E : Finset ℝ := (body A).image e
  let r : ℝ → ℕ := fun x => (D.filter (fun δ => δ ≤ d x)).card
  let s : ℝ → ℕ := fun x => (E.filter (fun δ => δ ≤ e x)).card
  have hsumr : ∑ x ∈ body A, r x ≤ SP.card :=
    sum_rank_le (body A) (fun x => x) (nxt A) (fun x hx => (nxt_spec hx).2.1)
      (fun x hx x' hx' h => nxt_le_of_lt hx hx' h) SP hSP
  have hsums : ∑ x ∈ body A, s x ≤ SQ.card :=
    sum_rank_le (body A) f (fun x => f (nxt A x))
      (fun x hx => hf x (body_subset A hx) _ (nxt_spec hx).1 (nxt_spec hx).2.1)
      (fun x hx x' hx' h => by
        rcases (nxt_le_of_lt hx hx' h).eq_or_lt with h1 | h1
        · rw [h1]
        · exact (hf _ (nxt_spec hx).1 _ (body_subset A hx') h1).le)
      SQ hSQ
  have hr1 : ∀ x ∈ body A, 1 ≤ r x := fun x hx =>
    Finset.card_pos.mpr ⟨d x, mem_filter.mpr ⟨mem_image_of_mem d hx, le_refl _⟩⟩
  have hNP : (body A).card ≤ SP.card := by
    calc (body A).card = ∑ _x ∈ body A, 1 := by simp
      _ ≤ ∑ x ∈ body A, r x := Finset.sum_le_sum hr1
      _ ≤ SP.card := hsumr
  have hP : (0 : ℝ) < SP.card := by
    have := hne.card_pos
    exact_mod_cast lt_of_lt_of_le this hNP
  let I₁ := (body A).filter (fun x => u < (r x : ℝ))
  let I₂ := (body A).filter (fun x => v < (s x : ℝ))
  let I₃ := (body A).filter (fun x => (r x : ℝ) ≤ u ∧ (s x : ℝ) ≤ v)
  have hcover : (body A).card ≤ I₃.card + I₁.card + I₂.card := by
    have hsub : body A ⊆ I₃ ∪ I₁ ∪ I₂ := by
      intro x hx
      by_cases h1 : (r x : ℝ) ≤ u
      · by_cases h2 : (s x : ℝ) ≤ v
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx, h1, h2⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨hx, not_le.mp h2⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx, not_le.mp h1⟩))
    have h1 := card_le_card hsub
    have h2 := card_union_le (I₃ ∪ I₁) I₂
    have h3 := card_union_le I₃ I₁
    omega
  have h1 : (I₁.card : ℝ) < SP.card / u := by
    rw [lt_div_iff₀ hu]
    rcases I₁.eq_empty_or_nonempty with h | h
    · rw [h]
      simpa using hP
    · calc (I₁.card : ℝ) * u = ∑ _x ∈ I₁, u := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ x ∈ I₁, (r x : ℝ) :=
          Finset.sum_lt_sum_of_nonempty h (fun x hx => (mem_filter.mp hx).2)
        _ ≤ ∑ x ∈ body A, (r x : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun x _ _ => Nat.cast_nonneg _)
        _ ≤ SP.card := by exact_mod_cast hsumr
  have h2 : (I₂.card : ℝ) ≤ SQ.card / v := by
    rw [le_div_iff₀ hv]
    calc (I₂.card : ℝ) * v = ∑ _x ∈ I₂, v := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ I₂, (s x : ℝ) := Finset.sum_le_sum (fun x hx => (mem_filter.mp hx).2.le)
      _ ≤ ∑ x ∈ body A, (s x : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun x _ _ => Nat.cast_nonneg _)
      _ ≤ SQ.card := by exact_mod_cast hsums
  have h3 : (I₃.card : ℝ) ≤ μ * u * v := by
    let Du := D.filter (fun δ => ((D.filter (fun δ' => δ' ≤ δ)).card : ℝ) ≤ u)
    let Ev := E.filter (fun δ => ((E.filter (fun δ' => δ' ≤ δ)).card : ℝ) ≤ v)
    have hDu : (Du.card : ℝ) ≤ u := card_rank_le D u hu.le
    have hEv : (Ev.card : ℝ) ≤ v := card_rank_le E v hv.le
    have himg : I₃.image (fun x => (d x, e x)) ⊆ Du ×ˢ Ev := by
      intro q hq
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
      obtain ⟨hxb, hxr, hxs⟩ := mem_filter.mp hx
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem d hxb, hxr⟩,
        mem_filter.mpr ⟨mem_image_of_mem e hxb, hxs⟩⟩
    have hfib : ∀ q ∈ I₃.image (fun x => (d x, e x)),
        (I₃.filter (fun x => (d x, e x) = q)).card ≤ μ := by
      intro q _
      refine le_trans (card_le_card ?_) (hμ q.1 q.2)
      intro x hx
      obtain ⟨hx3, hxq⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx3).1, congrArg Prod.fst hxq, congrArg Prod.snd hxq⟩
    have hc1 : I₃.card ≤ μ * (I₃.image (fun x => (d x, e x))).card :=
      Finset.card_le_mul_card_image I₃ μ hfib
    have hc2 : (I₃.image (fun x => (d x, e x))).card ≤ Du.card * Ev.card := by
      calc (I₃.image (fun x => (d x, e x))).card ≤ (Du ×ˢ Ev).card := card_le_card himg
        _ = Du.card * Ev.card := card_product _ _
    have hc3 : (I₃.card : ℝ) ≤ μ * ((Du.card : ℝ) * Ev.card) := by
      exact_mod_cast le_trans hc1 (Nat.mul_le_mul_left μ hc2)
    calc (I₃.card : ℝ) ≤ μ * ((Du.card : ℝ) * Ev.card) := hc3
      _ ≤ μ * (u * v) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hDu hEv (Nat.cast_nonneg _) hu.le)
          (Nat.cast_nonneg μ)
      _ = μ * u * v := by ring
  have hc : ((body A).card : ℝ) ≤ I₃.card + I₁.card + I₂.card := by exact_mod_cast hcover
  linarith
theorem lemmaS_cube (A : Finset ℝ) (f : ℝ → ℝ)
    (hf : ∀ x ∈ A, ∀ x' ∈ A, x < x' → f x < f x') (μ : ℕ)
    (hμ : ∀ d e : ℝ,
      ((body A).filter (fun x => nxt A x - x = d ∧ f (nxt A x) - f x = e)).card ≤ μ)
    (SP SQ : Finset ℝ)
    (hSP : ∀ x ∈ body A, ∀ z ∈ body A, nxt A z - z ≤ nxt A x - x → x + (nxt A z - z) ∈ SP)
    (hSQ : ∀ x ∈ body A, ∀ z ∈ body A, f (nxt A z) - f z ≤ f (nxt A x) - f x →
      f x + (f (nxt A z) - f z) ∈ SQ)
    (hne : (body A).Nonempty) :
    (body A).card ^ 3 < 27 * μ * SP.card * SQ.card := by
  obtain ⟨x0, hx0⟩ := hne
  have hμ1 : 1 ≤ μ := by
    refine le_trans ?_ (hμ (nxt A x0 - x0) (f (nxt A x0) - f x0))
    exact Finset.card_pos.mpr ⟨x0, mem_filter.mpr ⟨hx0, rfl, rfl⟩⟩
  have hP1 : 1 ≤ SP.card := Finset.card_pos.mpr ⟨_, hSP x0 hx0 x0 hx0 le_rfl⟩
  have hQ1 : 1 ≤ SQ.card := Finset.card_pos.mpr ⟨_, hSQ x0 hx0 x0 hx0 le_rfl⟩
  have hμR : (0 : ℝ) < μ := by exact_mod_cast hμ1
  have hPR : (0 : ℝ) < SP.card := by exact_mod_cast hP1
  have hQR : (0 : ℝ) < SQ.card := by exact_mod_cast hQ1
  have hc0 : 0 < (μ : ℝ) * SP.card * SQ.card := by positivity
  obtain ⟨l, hl0, hl3⟩ : ∃ l : ℝ, 0 < l ∧ l ^ 3 = (μ : ℝ) * SP.card * SQ.card := by
    refine ⟨((μ : ℝ) * SP.card * SQ.card) ^ ((1 : ℝ) / 3), Real.rpow_pos_of_pos hc0 _, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]
    norm_num
  have key := lemmaS_real A f hf μ hμ SP SQ hSP hSQ ⟨x0, hx0⟩ (SP.card / l) (SQ.card / l)
    (div_pos hPR hl0) (div_pos hQR hl0)
  have e1 : (SP.card : ℝ) / (SP.card / l) = l := by field_simp
  have e2 : (SQ.card : ℝ) / (SQ.card / l) = l := by field_simp
  have e3 : (μ : ℝ) * (SP.card / l) * (SQ.card / l) = l := by
    have hl2 : l ^ 2 ≠ 0 := by positivity
    have : (μ : ℝ) * (SP.card / l) * (SQ.card / l) = ((μ : ℝ) * SP.card * SQ.card) / l ^ 2 := by
      field_simp
    rw [this, ← hl3]
    field_simp
  rw [e1, e2, e3] at key
  have h4 : ((body A).card : ℝ) ^ 3 < (l + l + l) ^ 3 :=
    pow_lt_pow_left₀ key (Nat.cast_nonneg _) (by norm_num)
  have h5 : ((body A).card : ℝ) ^ 3 < 27 * μ * SP.card * SQ.card := by
    calc ((body A).card : ℝ) ^ 3 < (l + l + l) ^ 3 := h4
      _ = 27 * l ^ 3 := by ring
      _ = 27 * μ * SP.card * SQ.card := by rw [hl3]; ring
  exact_mod_cast h5
theorem lemmaS (A : Finset ℝ) (f : ℝ → ℝ)
    (hf : ∀ x ∈ A, ∀ x' ∈ A, x < x' → f x < f x') (μ : ℕ)
    (hμ : ∀ d e : ℝ,
      ((body A).filter (fun x => nxt A x - x = d ∧ f (nxt A x) - f x = e)).card ≤ μ)
    (SP SQ : Finset ℝ)
    (hSP : ∀ x ∈ body A, ∀ z ∈ body A, nxt A z - z ≤ nxt A x - x → x + (nxt A z - z) ∈ SP)
    (hSQ : ∀ x ∈ body A, ∀ z ∈ body A, f (nxt A z) - f z ≤ f (nxt A x) - f x →
      f x + (f (nxt A z) - f z) ∈ SQ) :
    (A.card - 1) ^ 3 ≤ 27 * μ * SP.card * SQ.card := by
  have h2 := card_le_body_succ A
  rcases (body A).eq_empty_or_nonempty with h | h
  · rw [h, card_empty] at h2
    have h0 : A.card - 1 = 0 := by omega
    rw [h0]
    positivity
  · have h1 := lemmaS_cube A f hf μ hμ SP SQ hSP hSQ h
    calc (A.card - 1) ^ 3 ≤ (body A).card ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ 27 * μ * SP.card * SQ.card := h1.le
lemma card_le_two_of_quadratic (α β γ : ℝ) (h : ¬(α = 0 ∧ β = 0 ∧ γ = 0)) (R : Finset ℝ)
    (hR : ∀ c ∈ R, α * c ^ 2 + β * c + γ = 0) : R.card ≤ 2 := by
  by_contra hcon
  have h3 : 2 < R.card := by omega
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp h3
  have h1 := hR x hx
  have h2 := hR y hy
  have h3 := hR z hz
  have e1 : α * (x + y) + β = 0 := by
    have : (x - y) * (α * (x + y) + β) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hxy
    · exact h
  have e2 : α * (x + z) + β = 0 := by
    have : (x - z) * (α * (x + z) + β) = 0 := by linear_combination h1 - h3
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hxz
    · exact h
  have hα : α = 0 := by
    have : α * (y - z) = 0 := by linear_combination e1 - e2
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) hyz
  have hβ : β = 0 := by
    rw [hα] at e1
    linarith
  have hγ : γ = 0 := by
    rw [hα, hβ] at h1
    linarith
  exact h ⟨hα, hβ, hγ⟩
lemma elim_identity_mid (a b X Y u v : ℝ)
    (h1 : Real.cos (Y - v) = a * Real.cos (X - u) + b)
    (h2 : Real.cos (Y + v) = a * Real.cos (X + u) + b) :
    a ^ 2 * (Real.cos u ^ 2 - Real.cos v ^ 2) * Real.cos X ^ 2
      + 2 * Real.sin v ^ 2 * a * b * Real.cos u * Real.cos X
      + (Real.cos v ^ 2 * a ^ 2 * Real.sin u ^ 2 + Real.sin v ^ 2 * b ^ 2
          - Real.sin v ^ 2 * Real.cos v ^ 2) = 0 := by
  rw [Real.cos_sub, Real.cos_sub] at h1
  rw [Real.cos_add, Real.cos_add] at h2
  have pX := Real.sin_sq_add_cos_sq X
  have pY := Real.sin_sq_add_cos_sq Y
  have pu := Real.sin_sq_add_cos_sq u
  have pv := Real.sin_sq_add_cos_sq v
  linear_combination
    ((-(Real.cos v ^ 2 * (Real.sin Y * Real.sin v + a * Real.sin X * Real.sin u))
        - Real.sin v ^ 2 * (Real.cos Y * Real.cos v + a * Real.cos X * Real.cos u + b)) / 2) * h1
    + ((Real.cos v ^ 2 * (Real.sin Y * Real.sin v + a * Real.sin X * Real.sin u)
        - Real.sin v ^ 2 * (Real.cos Y * Real.cos v + a * Real.cos X * Real.cos u + b)) / 2) * h2
    + (Real.sin v ^ 2 * Real.cos v ^ 2) * pY
    + (a ^ 2 * Real.cos X ^ 2 * Real.cos v ^ 2) * pu
    - (a ^ 2 * Real.cos X ^ 2 * Real.cos u ^ 2) * pv
    - (a ^ 2 * Real.cos v ^ 2 * Real.sin u ^ 2) * pX
lemma elim_identity (a b x y d e : ℝ)
    (h1 : Real.cos y = a * Real.cos x + b)
    (h2 : Real.cos (y + e) = a * Real.cos (x + d) + b) :
    a ^ 2 * (Real.cos (d / 2) ^ 2 - Real.cos (e / 2) ^ 2) * Real.cos (x + d / 2) ^ 2
      + 2 * Real.sin (e / 2) ^ 2 * a * b * Real.cos (d / 2) * Real.cos (x + d / 2)
      + (Real.cos (e / 2) ^ 2 * a ^ 2 * Real.sin (d / 2) ^ 2 + Real.sin (e / 2) ^ 2 * b ^ 2
          - Real.sin (e / 2) ^ 2 * Real.cos (e / 2) ^ 2) = 0 := by
  apply elim_identity_mid a b (x + d / 2) (y + e / 2) (d / 2) (e / 2)
  · rw [add_sub_cancel_right, add_sub_cancel_right]
    exact h1
  · have e1 : (y + e / 2) + e / 2 = y + e := by ring
    have e2 : (x + d / 2) + d / 2 = x + d := by ring
    rw [e1, e2]
    exact h2
lemma quad_nonzero (a b d e : ℝ) (ha : 0 < a) (hab : ¬(a = 1 ∧ b = 0))
    (hd0 : 0 < d) (hd1 : d < Real.pi) (he0 : 0 < e) (he1 : e < Real.pi) :
    ¬(a ^ 2 * (Real.cos (d / 2) ^ 2 - Real.cos (e / 2) ^ 2) = 0 ∧
      2 * Real.sin (e / 2) ^ 2 * a * b * Real.cos (d / 2) = 0 ∧
      Real.cos (e / 2) ^ 2 * a ^ 2 * Real.sin (d / 2) ^ 2 + Real.sin (e / 2) ^ 2 * b ^ 2
          - Real.sin (e / 2) ^ 2 * Real.cos (e / 2) ^ 2 = 0) := by
  rintro ⟨h1, h2, h3⟩
  have hs : 0 < Real.sin (d / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < Real.cos (d / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hS : 0 < Real.sin (e / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hC : 0 < Real.cos (e / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have pd := Real.sin_sq_add_cos_sq (d / 2)
  have pe := Real.sin_sq_add_cos_sq (e / 2)
  have hb : b = 0 := by
    have hne : 2 * Real.sin (e / 2) ^ 2 * a * Real.cos (d / 2) ≠ 0 := by positivity
    have h2' : (2 * Real.sin (e / 2) ^ 2 * a * Real.cos (d / 2)) * b = 0 := by
      linear_combination h2
    exact (mul_eq_zero.mp h2').resolve_left hne
  have hcc : Real.cos (d / 2) ^ 2 = Real.cos (e / 2) ^ 2 := by
    have hne : a ^ 2 ≠ 0 := by positivity
    have := (mul_eq_zero.mp h1).resolve_left hne
    linarith
  have hss : Real.sin (d / 2) ^ 2 = Real.sin (e / 2) ^ 2 := by linarith
  have ha1 : a = 1 := by
    rw [hb] at h3
    have h3' : (Real.cos (e / 2) ^ 2 * Real.sin (d / 2) ^ 2) * (a ^ 2 - 1) = 0 := by
      linear_combination h3 - Real.cos (e / 2) ^ 2 * hss
    have hne : Real.cos (e / 2) ^ 2 * Real.sin (d / 2) ^ 2 ≠ 0 := by positivity
    have h4 := (mul_eq_zero.mp h3').resolve_left hne
    have h5 : (a - 1) * (a + 1) = 0 := by linear_combination h4
    rcases mul_eq_zero.mp h5 with h | h
    · linarith
    · linarith
  exact hab ⟨ha1, hb⟩
theorem quadrant (a b : ℝ) (ha : 0 < a) (hab : ¬(a = 1 ∧ b = 0)) (A B : Finset ℝ)
    (hA : ∀ x ∈ A, 0 < x ∧ x < Real.pi) (hB : ∀ y ∈ B, 0 < y ∧ y < Real.pi) :
    (((A ×ˢ B).filter (fun p => Real.cos p.2 = a * Real.cos p.1 + b)).card - 1) ^ 3 ≤
      54 * ((A + A - A).filter (fun t => 0 < t ∧ t < Real.pi)).card
        * ((B + B - B).filter (fun t => 0 < t ∧ t < Real.pi)).card := by
  classical
  set T := (A ×ˢ B).filter (fun p => Real.cos p.2 = a * Real.cos p.1 + b) with hT
  let f : ℝ → ℝ := fun x => Real.arccos (a * Real.cos x + b)
  let A' := T.image Prod.fst
  have hTf : ∀ p ∈ T, f p.1 = p.2 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    obtain ⟨-, hpB⟩ := mem_product.mp hp1
    show Real.arccos (a * Real.cos p.1 + b) = p.2
    rw [← hp2]
    exact Real.arccos_cos (hB _ hpB).1.le (hB _ hpB).2.le
  have hcard : T.card = A'.card := by
    refine (card_image_of_injOn ?_).symm
    intro p hp q hq hpq
    have h2 : p.2 = q.2 := by
      rw [← hTf p hp, ← hTf q hq]
      exact congrArg f hpq
    exact Prod.ext hpq h2
  have hA'1 : ∀ x ∈ A', x ∈ A ∧ f x ∈ B ∧ Real.cos (f x) = a * Real.cos x + b := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    obtain ⟨hpA, hpB⟩ := mem_product.mp hp1
    rw [hTf p hp]
    exact ⟨hpA, hpB, hp2⟩
  have hmono : ∀ x ∈ A', ∀ x' ∈ A', x < x' → f x < f x' := by
    intro x hx x' hx' hlt
    obtain ⟨hxA, hfxB, hcx⟩ := hA'1 x hx
    obtain ⟨hxA', hfxB', hcx'⟩ := hA'1 x' hx'
    have h1 : Real.cos x' < Real.cos x :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (hA x hxA).1.le (hA x' hxA').2.le hlt
    have h2 : Real.cos (f x') < Real.cos (f x) := by
      rw [hcx, hcx']
      have := mul_lt_mul_of_pos_left h1 ha
      linarith
    by_contra hcon
    have h3 := Real.cos_le_cos_of_nonneg_of_le_pi (hB _ hfxB').1.le (hB _ hfxB).2.le
      (not_lt.mp hcon)
    linarith
  have hfib : ∀ d e : ℝ,
      ((body A').filter (fun x => nxt A' x - x = d ∧ f (nxt A' x) - f x = e)).card ≤ 2 := by
    intro d e
    rcases ((body A').filter
      (fun x => nxt A' x - x = d ∧ f (nxt A' x) - f x = e)).eq_empty_or_nonempty
      with h0 | ⟨x0, hx0⟩
    · rw [h0]
      simp
    · obtain ⟨hx0b, hx0d, hx0e⟩ := mem_filter.mp hx0
      have hx0s := nxt_spec hx0b
      have h0A := hA'1 x0 (body_subset _ hx0b)
      have h0N := hA'1 _ hx0s.1
      have hd0 : 0 < d := by linarith [hx0s.2.1]
      have hd1 : d < Real.pi := by linarith [(hA _ h0A.1).1, (hA _ h0N.1).2]
      have he0 : 0 < e := by
        have := hmono x0 (body_subset _ hx0b) _ hx0s.1 hx0s.2.1
        linarith
      have he1 : e < Real.pi := by linarith [(hB _ h0A.2.1).1, (hB _ h0N.2.1).2]
      have hq := quad_nonzero a b d e ha hab hd0 hd1 he0 he1
      have hinj : Set.InjOn (fun x => Real.cos (x + d / 2))
          ↑((body A').filter (fun x => nxt A' x - x = d ∧ f (nxt A' x) - f x = e)) := by
        intro x hx x' hx' hxx
        obtain ⟨hxb, hxd, -⟩ := mem_filter.mp (Finset.mem_coe.mp hx)
        obtain ⟨hxb', hxd', -⟩ := mem_filter.mp (Finset.mem_coe.mp hx')
        have hxA := (hA'1 x (body_subset _ hxb)).1
        have hxN := (hA'1 _ (nxt_spec hxb).1).1
        have hxA' := (hA'1 x' (body_subset _ hxb')).1
        have hxN' := (hA'1 _ (nxt_spec hxb').1).1
        have m1 : x + d / 2 ∈ Set.Icc 0 Real.pi :=
          ⟨by linarith [(hA _ hxA).1], by linarith [(hA _ hxN).2]⟩
        have m2 : x' + d / 2 ∈ Set.Icc 0 Real.pi :=
          ⟨by linarith [(hA _ hxA').1], by linarith [(hA _ hxN').2]⟩
        have := Real.injOn_cos m1 m2 hxx
        linarith
      rw [← card_image_of_injOn hinj]
      apply card_le_two_of_quadratic _ _ _ hq
      intro c hc
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
      obtain ⟨hxb, hxd, hxe⟩ := mem_filter.mp hx
      have hxs := nxt_spec hxb
      have hxA := hA'1 x (body_subset _ hxb)
      have hxN := hA'1 _ hxs.1
      have e2 : Real.cos (f x + e) = a * Real.cos (x + d) + b := by
        have t1 : f x + e = f (nxt A' x) := by linarith
        have t2 : x + d = nxt A' x := by linarith
        rw [t1, t2]
        exact hxN.2.2
      exact elim_identity a b x (f x) d e hxA.2.2 e2
  have hSP : ∀ x ∈ body A', ∀ z ∈ body A', nxt A' z - z ≤ nxt A' x - x →
      x + (nxt A' z - z) ∈ (A + A - A).filter (fun t => 0 < t ∧ t < Real.pi) := by
    intro x hx z hz hle
    have hx1 := nxt_spec hx
    have hz1 := nxt_spec hz
    have hxA := (hA'1 x (body_subset _ hx)).1
    have hzA := (hA'1 z (body_subset _ hz)).1
    have hnxA := (hA'1 _ hx1.1).1
    have hnzA := (hA'1 _ hz1.1).1
    refine mem_filter.mpr ⟨?_, ?_, ?_⟩
    · have : x + (nxt A' z - z) = x + nxt A' z - z := by ring
      rw [this]
      exact Finset.sub_mem_sub (Finset.add_mem_add hxA hnzA) hzA
    · linarith [(hA x hxA).1, hz1.2.1]
    · linarith [(hA _ hnxA).2]
  have hSQ : ∀ x ∈ body A', ∀ z ∈ body A', f (nxt A' z) - f z ≤ f (nxt A' x) - f x →
      f x + (f (nxt A' z) - f z) ∈ (B + B - B).filter (fun t => 0 < t ∧ t < Real.pi) := by
    intro x hx z hz hle
    have hx1 := nxt_spec hx
    have hz1 := nxt_spec hz
    have hxB := (hA'1 x (body_subset _ hx)).2.1
    have hzB := (hA'1 z (body_subset _ hz)).2.1
    have hnxB := (hA'1 _ hx1.1).2.1
    have hnzB := (hA'1 _ hz1.1).2.1
    have hpos := hmono z (body_subset _ hz) _ hz1.1 hz1.2.1
    refine mem_filter.mpr ⟨?_, ?_, ?_⟩
    · have : f x + (f (nxt A' z) - f z) = f x + f (nxt A' z) - f z := by ring
      rw [this]
      exact Finset.sub_mem_sub (Finset.add_mem_add hxB hnzB) hzB
    · linarith [(hB _ hxB).1]
    · linarith [(hB _ hnxB).2]
  have key := lemmaS A' f hmono 2 hfib _ _ hSP hSQ
  calc (T.card - 1) ^ 3 = (A'.card - 1) ^ 3 := by rw [hcard]
    _ ≤ 27 * 2 * ((A + A - A).filter (fun t => 0 < t ∧ t < Real.pi)).card
          * ((B + B - B).filter (fun t => 0 < t ∧ t < Real.pi)).card := key
    _ = 54 * ((A + A - A).filter (fun t => 0 < t ∧ t < Real.pi)).card
          * ((B + B - B).filter (fun t => 0 < t ∧ t < Real.pi)).card := by ring
lemma four_cubes (s₁ s₂ s₃ s₄ M : ℕ) (h₁ : s₁ ^ 3 ≤ M) (h₂ : s₂ ^ 3 ≤ M) (h₃ : s₃ ^ 3 ≤ M)
    (h₄ : s₄ ^ 3 ≤ M) : (s₁ + s₂ + s₃ + s₄) ^ 3 ≤ 64 * M := by
  have hmax : ∀ x y : ℕ, x ^ 3 ≤ M → y ^ 3 ≤ M → (max x y) ^ 3 ≤ M := by
    intro x y hx hy
    rcases le_total x y with h | h
    · rw [max_eq_right h]
      exact hy
    · rw [max_eq_left h]
      exact hx
  have hm := hmax _ _ (hmax _ _ h₁ h₂) (hmax _ _ h₃ h₄)
  have hle : s₁ + s₂ + s₃ + s₄ ≤ 4 * max (max s₁ s₂) (max s₃ s₄) := by
    have a1 := le_max_left s₁ s₂
    have a2 := le_max_right s₁ s₂
    have a3 := le_max_left s₃ s₄
    have a4 := le_max_right s₃ s₄
    have a5 := le_max_left (max s₁ s₂) (max s₃ s₄)
    have a6 := le_max_right (max s₁ s₂) (max s₃ s₄)
    omega
  calc (s₁ + s₂ + s₃ + s₄) ^ 3 ≤ (4 * max (max s₁ s₂) (max s₃ s₄)) ^ 3 :=
        Nat.pow_le_pow_left hle 3
    _ = 64 * (max (max s₁ s₂) (max s₃ s₄)) ^ 3 := by ring
    _ ≤ 64 * M := Nat.mul_le_mul_left 64 hm
lemma cos_sign_mul {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (x : ℝ) : Real.cos (ε * x) = Real.cos x := by
  rcases hε with rfl | rfl
  · rw [one_mul]
  · rw [neg_one_mul, Real.cos_neg]
lemma sign_ne_zero {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : ε ≠ 0 := by
  rcases hε with rfl | rfl <;> norm_num
lemma sign_mul_self {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : ε * ε = 1 := by
  rcases hε with rfl | rfl <;> norm_num
noncomputable def half (ε : ℝ) (X : Finset ℝ) : Finset ℝ :=
  (X.filter (fun x => 0 < ε * x ∧ ε * x < Real.pi)).image (fun x => ε * x)
lemma half_mem {ε : ℝ} {X : Finset ℝ} {t : ℝ} (ht : t ∈ half ε X) : 0 < t ∧ t < Real.pi := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
  exact (mem_filter.mp hx).2
lemma half_sumset {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (X : Finset ℝ) :
    ((half ε X + half ε X - half ε X).filter (fun t => 0 < t ∧ t < Real.pi)).card ≤
      ((X + X - X).filter (fun t => -Real.pi < t ∧ t ≤ Real.pi)).card := by
  have hε2 := sign_mul_self hε
  apply Finset.card_le_card_of_injOn (fun t => ε * t)
  · intro t ht
    obtain ⟨ht1, ht2, ht3⟩ := mem_filter.mp ht
    obtain ⟨s, hs, z, hz, rfl⟩ := Finset.mem_sub.mp ht1
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hs
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := mem_image.mp hy
    obtain ⟨z', hz', rfl⟩ := mem_image.mp hz
    have hval : ε * (ε * x' + ε * y' - ε * z') = x' + y' - z' := by
      linear_combination (x' + y' - z') * hε2
    refine mem_filter.mpr ⟨?_, ?_, ?_⟩
    · show ε * (ε * x' + ε * y' - ε * z') ∈ X + X - X
      rw [hval]
      exact Finset.sub_mem_sub
        (Finset.add_mem_add (mem_filter.mp hx').1 (mem_filter.mp hy').1) (mem_filter.mp hz').1
    · show -Real.pi < ε * (ε * x' + ε * y' - ε * z')
      rcases hε with rfl | rfl
      · linarith
      · linarith
    · show ε * (ε * x' + ε * y' - ε * z') ≤ Real.pi
      rcases hε with rfl | rfl
      · linarith
      · linarith
  · intro t _ t' _ h
    exact mul_left_cancel₀ (sign_ne_zero hε) h
lemma pairs_half (a b : ℝ) {ε δ : ℝ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    (X Y : Finset ℝ) :
    (((X ×ˢ Y).filter (fun p => Real.cos p.2 = a * Real.cos p.1 + b)).filter
        (fun p => (0 < ε * p.1 ∧ ε * p.1 < Real.pi) ∧ (0 < δ * p.2 ∧ δ * p.2 < Real.pi))).card ≤
      ((half ε X ×ˢ half δ Y).filter (fun p => Real.cos p.2 = a * Real.cos p.1 + b)).card := by
  apply Finset.card_le_card_of_injOn (fun p : ℝ × ℝ => (ε * p.1, δ * p.2))
  · intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := mem_filter.mp hp
    obtain ⟨hp4, hp5⟩ := mem_filter.mp hp1
    obtain ⟨hpX, hpY⟩ := mem_product.mp hp4
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact mem_image.mpr ⟨p.1, mem_filter.mpr ⟨hpX, hp2⟩, rfl⟩
    · exact mem_image.mpr ⟨p.2, mem_filter.mpr ⟨hpY, hp3⟩, rfl⟩
    · show Real.cos (δ * p.2) = a * Real.cos (ε * p.1) + b
      rw [cos_sign_mul hε, cos_sign_mul hδ]
      exact hp5
  · intro p _ q _ h
    have h1 : ε * p.1 = ε * q.1 := congrArg Prod.fst h
    have h2 : δ * p.2 = δ * q.2 := congrArg Prod.snd h
    exact Prod.ext (mul_left_cancel₀ (sign_ne_zero hε) h1)
      (mul_left_cancel₀ (sign_ne_zero hδ) h2)
lemma quadrant_signed (a b : ℝ) (ha : 0 < a) (hab : ¬(a = 1 ∧ b = 0)) {ε δ : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) (X Y : Finset ℝ) :
    ((((X ×ˢ Y).filter (fun p => Real.cos p.2 = a * Real.cos p.1 + b)).filter
        (fun p => (0 < ε * p.1 ∧ ε * p.1 < Real.pi) ∧ (0 < δ * p.2 ∧ δ * p.2 < Real.pi))).card
        - 1) ^ 3 ≤
      54 * ((X + X - X).filter (fun t => -Real.pi < t ∧ t ≤ Real.pi)).card
        * ((Y + Y - Y).filter (fun t => -Real.pi < t ∧ t ≤ Real.pi)).card := by
  have h1 := pairs_half a b hε hδ X Y
  have h2 := quadrant a b ha hab (half ε X) (half δ Y) (fun x hx => half_mem hx)
    (fun y hy => half_mem hy)
  have h3 := half_sumset hε X
  have h4 := half_sumset hδ Y
  refine le_trans (Nat.pow_le_pow_left (Nat.sub_le_sub_right h1 1) 3) (le_trans h2 ?_)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 54 h3) h4
lemma card_le_two_of_cos_eq (S : Finset ℝ) (c : ℝ)
    (hS : ∀ y ∈ S, (-Real.pi < y ∧ y ≤ Real.pi) ∧ Real.cos y = c) : S.card ≤ 2 := by
  have hsub : S ⊆ {Real.arccos c, -Real.arccos c} := by
    intro y hy
    obtain ⟨⟨h1, h2⟩, h3⟩ := hS y hy
    have h4 : Real.arccos c = |y| := by
      rw [← h3, ← Real.cos_abs y]
      exact Real.arccos_cos (abs_nonneg y) (abs_le.mpr ⟨h1.le, h2⟩)
    rw [mem_insert, mem_singleton, h4]
    rcases le_total 0 y with h | h
    · left
      exact (abs_of_nonneg h).symm
    · right
      rw [abs_of_nonpos h, neg_neg]
  exact le_trans (card_le_card hsub) Finset.card_le_two
lemma card_le_two_of_fst (T : Finset (ℝ × ℝ)) (c : ℝ)
    (h1 : ∀ p ∈ T, ∀ q ∈ T, p.1 = q.1)
    (h2 : ∀ p ∈ T, (-Real.pi < p.2 ∧ p.2 ≤ Real.pi) ∧ Real.cos p.2 = c) : T.card ≤ 2 := by
  have hinj : Set.InjOn Prod.snd (T : Set (ℝ × ℝ)) := by
    intro p hp q hq h
    exact Prod.ext (h1 p (Finset.mem_coe.mp hp) q (Finset.mem_coe.mp hq)) h
  rw [← card_image_of_injOn hinj]
  apply card_le_two_of_cos_eq _ c
  intro y hy
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
  exact h2 p hp
lemma card_le_two_of_snd (T : Finset (ℝ × ℝ)) (c : ℝ)
    (h1 : ∀ p ∈ T, ∀ q ∈ T, p.2 = q.2)
    (h2 : ∀ p ∈ T, (-Real.pi < p.1 ∧ p.1 ≤ Real.pi) ∧ Real.cos p.1 = c) : T.card ≤ 2 := by
  have hinj : Set.InjOn Prod.fst (T : Set (ℝ × ℝ)) := by
    intro p hp q hq h
    exact Prod.ext h (h1 p (Finset.mem_coe.mp hp) q (Finset.mem_coe.mp hq))
  rw [← card_image_of_injOn hinj]
  apply card_le_two_of_cos_eq _ c
  intro y hy
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
  exact h2 p hp
theorem lemmaO_real (a b : ℝ) (ha : 0 < a) (hab : ¬(a = 1 ∧ b = 0)) (X Y : Finset ℝ)
    (hX : ∀ x ∈ X, -Real.pi < x ∧ x ≤ Real.pi) (hY : ∀ y ∈ Y, -Real.pi < y ∧ y ≤ Real.pi) :
    (((X ×ˢ Y).filter (fun p => Real.cos p.2 = a * Real.cos p.1 + b)).card - 12) ^ 3 ≤
      3456 * ((X + X - X).filter (fun t => -Real.pi < t ∧ t ≤ Real.pi)).card
        * ((Y + Y - Y).filter (fun t => -Real.pi < t ∧ t ≤ Real.pi)).card := by
  set T := (X ×ˢ Y).filter (fun p => Real.cos p.2 = a * Real.cos p.1 + b) with hT
  set P := ((X + X - X).filter (fun t => -Real.pi < t ∧ t ≤ Real.pi)).card with hP
  set Q := ((Y + Y - Y).filter (fun t => -Real.pi < t ∧ t ≤ Real.pi)).card with hQ
  have hTX : ∀ p ∈ T, -Real.pi < p.1 ∧ p.1 ≤ Real.pi := fun p hp =>
    hX _ (mem_product.mp (mem_filter.mp hp).1).1
  have hTY : ∀ p ∈ T, -Real.pi < p.2 ∧ p.2 ≤ Real.pi := fun p hp =>
    hY _ (mem_product.mp (mem_filter.mp hp).1).2
  have hTc : ∀ p ∈ T, Real.cos p.2 = a * Real.cos p.1 + b := fun p hp => (mem_filter.mp hp).2
  let Q1 := T.filter (fun p => (0 < (1 : ℝ) * p.1 ∧ (1 : ℝ) * p.1 < Real.pi) ∧
    (0 < (1 : ℝ) * p.2 ∧ (1 : ℝ) * p.2 < Real.pi))
  let Q2 := T.filter (fun p => (0 < (1 : ℝ) * p.1 ∧ (1 : ℝ) * p.1 < Real.pi) ∧
    (0 < (-1 : ℝ) * p.2 ∧ (-1 : ℝ) * p.2 < Real.pi))
  let Q3 := T.filter (fun p => (0 < (-1 : ℝ) * p.1 ∧ (-1 : ℝ) * p.1 < Real.pi) ∧
    (0 < (1 : ℝ) * p.2 ∧ (1 : ℝ) * p.2 < Real.pi))
  let Q4 := T.filter (fun p => (0 < (-1 : ℝ) * p.1 ∧ (-1 : ℝ) * p.1 < Real.pi) ∧
    (0 < (-1 : ℝ) * p.2 ∧ (-1 : ℝ) * p.2 < Real.pi))
  let E1 := T.filter (fun p => p.1 = 0)
  let E2 := T.filter (fun p => p.1 = Real.pi)
  let E3 := T.filter (fun p => p.2 = 0)
  let E4 := T.filter (fun p => p.2 = Real.pi)
  have q1 : (Q1.card - 1) ^ 3 ≤ 54 * P * Q :=
    quadrant_signed a b ha hab (ε := 1) (δ := 1) (Or.inl rfl) (Or.inl rfl) X Y
  have q2 : (Q2.card - 1) ^ 3 ≤ 54 * P * Q :=
    quadrant_signed a b ha hab (ε := 1) (δ := -1) (Or.inl rfl) (Or.inr rfl) X Y
  have q3 : (Q3.card - 1) ^ 3 ≤ 54 * P * Q :=
    quadrant_signed a b ha hab (ε := -1) (δ := 1) (Or.inr rfl) (Or.inl rfl) X Y
  have q4 : (Q4.card - 1) ^ 3 ≤ 54 * P * Q :=
    quadrant_signed a b ha hab (ε := -1) (δ := -1) (Or.inr rfl) (Or.inr rfl) X Y
  have e1 : E1.card ≤ 2 := by
    apply card_le_two_of_fst _ (a * Real.cos 0 + b)
    · intro p hp q hq
      exact ((mem_filter.mp hp).2).trans ((mem_filter.mp hq).2).symm
    · intro p hp
      obtain ⟨hpT, hp0⟩ := mem_filter.mp hp
      have hc := hTc p hpT
      rw [hp0] at hc
      exact ⟨hTY p hpT, hc⟩
  have e2 : E2.card ≤ 2 := by
    apply card_le_two_of_fst _ (a * Real.cos Real.pi + b)
    · intro p hp q hq
      exact ((mem_filter.mp hp).2).trans ((mem_filter.mp hq).2).symm
    · intro p hp
      obtain ⟨hpT, hp0⟩ := mem_filter.mp hp
      have hc := hTc p hpT
      rw [hp0] at hc
      exact ⟨hTY p hpT, hc⟩
  have e3 : E3.card ≤ 2 := by
    apply card_le_two_of_snd _ ((Real.cos 0 - b) / a)
    · intro p hp q hq
      exact ((mem_filter.mp hp).2).trans ((mem_filter.mp hq).2).symm
    · intro p hp
      obtain ⟨hpT, hp0⟩ := mem_filter.mp hp
      have hc := hTc p hpT
      rw [hp0] at hc
      refine ⟨hTX p hpT, ?_⟩
      rw [eq_div_iff ha.ne']
      linarith
  have e4 : E4.card ≤ 2 := by
    apply card_le_two_of_snd _ ((Real.cos Real.pi - b) / a)
    · intro p hp q hq
      exact ((mem_filter.mp hp).2).trans ((mem_filter.mp hq).2).symm
    · intro p hp
      obtain ⟨hpT, hp0⟩ := mem_filter.mp hp
      have hc := hTc p hpT
      rw [hp0] at hc
      refine ⟨hTX p hpT, ?_⟩
      rw [eq_div_iff ha.ne']
      linarith
  have hcover : T ⊆ Q1 ∪ Q2 ∪ Q3 ∪ Q4 ∪ E1 ∪ E2 ∪ E3 ∪ E4 := by
    intro p hp
    obtain ⟨hx1, hx2⟩ := hTX p hp
    obtain ⟨hy1, hy2⟩ := hTY p hp
    simp only [mem_union]
    by_cases hx0 : p.1 = 0
    · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hp, hx0⟩))))
    by_cases hxp : p.1 = Real.pi
    · exact Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hp, hxp⟩)))
    by_cases hy0 : p.2 = 0
    · exact Or.inl (Or.inr (mem_filter.mpr ⟨hp, hy0⟩))
    by_cases hyp : p.2 = Real.pi
    · exact Or.inr (mem_filter.mpr ⟨hp, hyp⟩)
    have hx3 : p.1 < Real.pi := lt_of_le_of_ne hx2 hxp
    have hy3 : p.2 < Real.pi := lt_of_le_of_ne hy2 hyp
    rcases lt_or_gt_of_ne hx0 with hxn | hxpos
    · rcases lt_or_gt_of_ne hy0 with hyn | hypos
      · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          (mem_filter.mpr ⟨hp, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩))))) <;> linarith
      · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          (mem_filter.mpr ⟨hp, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩)))))) <;> linarith
    · rcases lt_or_gt_of_ne hy0 with hyn | hypos
      · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          (mem_filter.mpr ⟨hp, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩))))))) <;> linarith
      · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (mem_filter.mpr ⟨hp, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩))))))) <;> linarith
  have hcard : T.card ≤ Q1.card + Q2.card + Q3.card + Q4.card + 8 := by
    have c0 := card_le_card hcover
    have c1 := card_union_le (Q1 ∪ Q2 ∪ Q3 ∪ Q4 ∪ E1 ∪ E2 ∪ E3) E4
    have c2 := card_union_le (Q1 ∪ Q2 ∪ Q3 ∪ Q4 ∪ E1 ∪ E2) E3
    have c3 := card_union_le (Q1 ∪ Q2 ∪ Q3 ∪ Q4 ∪ E1) E2
    have c4 := card_union_le (Q1 ∪ Q2 ∪ Q3 ∪ Q4) E1
    have c5 := card_union_le (Q1 ∪ Q2 ∪ Q3) Q4
    have c6 := card_union_le (Q1 ∪ Q2) Q3
    have c7 := card_union_le Q1 Q2
    omega
  have hle : T.card - 12 ≤ (Q1.card - 1) + (Q2.card - 1) + (Q3.card - 1) + (Q4.card - 1) := by
    omega
  calc (T.card - 12) ^ 3
      ≤ ((Q1.card - 1) + (Q2.card - 1) + (Q3.card - 1) + (Q4.card - 1)) ^ 3 :=
        Nat.pow_le_pow_left hle 3
    _ ≤ 64 * (54 * P * Q) := four_cubes _ _ _ _ _ q1 q2 q3 q4
    _ = 3456 * P * Q := by ring
noncomputable def overlapCount (a b : ℝ) (U V : Finset Real.Angle) : ℕ :=
  ((U ×ˢ V).filter (fun p => Real.Angle.cos p.2 = a * Real.Angle.cos p.1 + b)).card
lemma overlapCount_le_real (a b : ℝ) (U V : Finset Real.Angle) :
    overlapCount a b U V ≤
      (((U.image Real.Angle.toReal) ×ˢ (V.image Real.Angle.toReal)).filter
        (fun p => Real.cos p.2 = a * Real.cos p.1 + b)).card := by
  unfold overlapCount
  apply Finset.card_le_card_of_injOn
    (fun p : Real.Angle × Real.Angle => (p.1.toReal, p.2.toReal))
  · intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    obtain ⟨hpU, hpV⟩ := mem_product.mp hp1
    refine mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_image_of_mem _ hpU, mem_image_of_mem _ hpV⟩, ?_⟩
    show Real.cos p.2.toReal = a * Real.cos p.1.toReal + b
    rw [Real.Angle.cos_toReal, Real.Angle.cos_toReal]
    exact hp2
  · intro p _ q _ h
    exact Prod.ext (Real.Angle.toReal_injective (congrArg Prod.fst h))
      (Real.Angle.toReal_injective (congrArg Prod.snd h))
lemma sumset_real_le [DecidableEq Real.Angle] (U : Finset Real.Angle) :
    ((U.image Real.Angle.toReal + U.image Real.Angle.toReal
        - U.image Real.Angle.toReal).filter
      (fun t => -Real.pi < t ∧ t ≤ Real.pi)).card ≤ (U + U - U).card := by
  apply Finset.card_le_card_of_injOn (fun t : ℝ => (t : Real.Angle))
  · intro t ht
    obtain ⟨ht1, -⟩ := mem_filter.mp ht
    obtain ⟨s, hs, z, hz, rfl⟩ := Finset.mem_sub.mp ht1
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hs
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    show ((u.toReal + v.toReal - w.toReal : ℝ) : Real.Angle) ∈ U + U - U
    rw [Real.Angle.coe_sub, Real.Angle.coe_add, Real.Angle.coe_toReal, Real.Angle.coe_toReal,
      Real.Angle.coe_toReal]
    exact Finset.sub_mem_sub (Finset.add_mem_add hu hv) hw
  · intro t ht t' ht' h
    have h1 := (mem_filter.mp (Finset.mem_coe.mp ht)).2
    have h2 := (mem_filter.mp (Finset.mem_coe.mp ht')).2
    have e1 := Real.Angle.toReal_coe_eq_self_iff.mpr h1
    have e2 := Real.Angle.toReal_coe_eq_self_iff.mpr h2
    have h' : (t : Real.Angle) = (t' : Real.Angle) := h
    calc t = (t : Real.Angle).toReal := e1.symm
      _ = (t' : Real.Angle).toReal := by rw [h']
      _ = t' := e2
theorem lemmaO_sharp [DecidableEq Real.Angle] (a b : ℝ) (ha : 0 < a) (hab : ¬(a = 1 ∧ b = 0))
    (U V : Finset Real.Angle) :
    (overlapCount a b U V - 12) ^ 3 ≤ 3456 * (U + U - U).card * (V + V - V).card := by
  have h1 := overlapCount_le_real a b U V
  have h2 := lemmaO_real a b ha hab (U.image Real.Angle.toReal) (V.image Real.Angle.toReal)
    (fun x hx => by
      obtain ⟨u, -, rfl⟩ := mem_image.mp hx
      exact ⟨Real.Angle.neg_pi_lt_toReal u, Real.Angle.toReal_le_pi u⟩)
    (fun y hy => by
      obtain ⟨v, -, rfl⟩ := mem_image.mp hy
      exact ⟨Real.Angle.neg_pi_lt_toReal v, Real.Angle.toReal_le_pi v⟩)
  refine le_trans (Nat.pow_le_pow_left (Nat.sub_le_sub_right h1 12) 3) (le_trans h2 ?_)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 3456 (sumset_real_le U)) (sumset_real_le V)
lemma cube_to_rpow (E P Q : ℕ) (h : (E - 12) ^ 3 ≤ 3456 * P * Q) :
    (E : ℝ) ≤ 60 * ((P : ℝ) * (Q : ℝ)) ^ ((1 : ℝ) / 3) + 40 := by
  have hPQ : (0 : ℝ) ≤ (P : ℝ) * (Q : ℝ) := by positivity
  have hr0 : 0 ≤ ((P : ℝ) * (Q : ℝ)) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hPQ _
  have hr3 : (((P : ℝ) * (Q : ℝ)) ^ ((1 : ℝ) / 3)) ^ 3 = (P : ℝ) * (Q : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hPQ]
    norm_num
  rcases le_or_gt E 12 with hE | hE
  · have : (E : ℝ) ≤ 12 := by exact_mod_cast hE
    linarith
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hE.le
    rw [Nat.add_sub_cancel_left] at h
    have hc : (k : ℝ) ^ 3 ≤ 3456 * (P : ℝ) * (Q : ℝ) := by exact_mod_cast h
    have hk : (k : ℝ) ≤ 60 * ((P : ℝ) * (Q : ℝ)) ^ ((1 : ℝ) / 3) := by
      by_contra hcon
      have h1 : 60 * ((P : ℝ) * (Q : ℝ)) ^ ((1 : ℝ) / 3) < (k : ℝ) := not_le.mp hcon
      have h2 : (60 * ((P : ℝ) * (Q : ℝ)) ^ ((1 : ℝ) / 3)) ^ 3 < (k : ℝ) ^ 3 :=
        pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
      have h3 : (60 * ((P : ℝ) * (Q : ℝ)) ^ ((1 : ℝ) / 3)) ^ 3
          = 216000 * ((P : ℝ) * (Q : ℝ)) := by
        rw [mul_pow, hr3]
        norm_num
      linarith
    push_cast
    linarith
lemma shift_pairs_le [DecidableEq Real.Angle] (a b : ℝ) (U V : Finset Real.Angle)
    (φ φ' : Real.Angle) :
    ((U ×ˢ V).filter (fun p =>
        Real.Angle.cos (p.2 - φ') = a * Real.Angle.cos (p.1 - φ) + b)).card ≤
      overlapCount a b (U.image (fun u => u - φ)) (V.image (fun v => v - φ')) := by
  unfold overlapCount
  apply Finset.card_le_card_of_injOn (fun p : Real.Angle × Real.Angle => (p.1 - φ, p.2 - φ'))
  · intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    obtain ⟨hpU, hpV⟩ := mem_product.mp hp1
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_image.mpr ⟨p.1, hpU, rfl⟩, mem_image.mpr ⟨p.2, hpV, rfl⟩⟩, hp2⟩
  · intro p _ q _ h
    have h1 : p.1 - φ = q.1 - φ := congrArg Prod.fst h
    have h2 : p.2 - φ' = q.2 - φ' := congrArg Prod.snd h
    exact Prod.ext (sub_left_inj.mp h1) (sub_left_inj.mp h2)
lemma shift_sumset_le [DecidableEq Real.Angle] (U : Finset Real.Angle) (φ : Real.Angle) :
    (U.image (fun u => u - φ) + U.image (fun u => u - φ) - U.image (fun u => u - φ)).card ≤
      (U + U - U).card := by
  apply Finset.card_le_card_of_injOn (fun t => t + φ)
  · intro t ht
    obtain ⟨s, hs, z, hz, rfl⟩ := Finset.mem_sub.mp ht
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hs
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    have e : (u - φ) + (v - φ) - (w - φ) + φ = u + v - w := by abel
    show (u - φ) + (v - φ) - (w - φ) + φ ∈ U + U - U
    rw [e]
    exact Finset.sub_mem_sub (Finset.add_mem_add hu hv) hw
  · intro t _ t' _ h
    exact add_right_cancel h
theorem lemmaO_shift_sharp [DecidableEq Real.Angle] (a b : ℝ) (ha : 0 < a)
    (hab : ¬(a = 1 ∧ b = 0)) (U V : Finset Real.Angle) (φ φ' : Real.Angle) :
    (((U ×ˢ V).filter (fun p =>
        Real.Angle.cos (p.2 - φ') = a * Real.Angle.cos (p.1 - φ) + b)).card - 12) ^ 3 ≤
      3456 * (U + U - U).card * (V + V - V).card := by
  have h1 := shift_pairs_le a b U V φ φ'
  have h2 := lemmaO_sharp a b ha hab (U.image (fun u => u - φ)) (V.image (fun v => v - φ'))
  refine le_trans (Nat.pow_le_pow_left (Nat.sub_le_sub_right h1 12) 3) (le_trans h2 ?_)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 3456 (shift_sumset_le U φ)) (shift_sumset_le V φ')
theorem lemmaO_shift [DecidableEq Real.Angle] (a b : ℝ) (ha : 0 < a) (hab : ¬(a = 1 ∧ b = 0))
    (U V : Finset Real.Angle) (φ φ' : Real.Angle) :
    ((((U ×ˢ V).filter (fun p =>
        Real.Angle.cos (p.2 - φ') = a * Real.Angle.cos (p.1 - φ) + b)).card : ℕ) : ℝ) ≤
      60 * (((U + U - U).card : ℝ) * ((V + V - V).card : ℝ)) ^ ((1 : ℝ) / 3) + 40 :=
  cube_to_rpow _ _ _ (lemmaO_shift_sharp a b ha hab U V φ φ')
section Tripling
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
theorem card_add_sub_mul_sq_le (A B : Finset G) :
    (B + B - B).card * A.card ^ 2 ≤ (A - B).card ^ 3 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · have h := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hA B 2 1
    rw [two_nsmul, one_nsmul] at h
    have hA0 : (0 : ℚ≥0) < (A.card : ℚ≥0) := by exact_mod_cast hA.card_pos
    have h2 : ((B + B - B).card : ℚ≥0) * (A.card : ℚ≥0) ^ 2 ≤ ((A - B).card : ℚ≥0) ^ 3 := by
      calc ((B + B - B).card : ℚ≥0) * (A.card : ℚ≥0) ^ 2
          ≤ ((((A - B).card : ℚ≥0) / A.card) ^ (2 + 1) * A.card) * (A.card : ℚ≥0) ^ 2 := by
            gcongr
        _ = ((((A - B).card : ℚ≥0) / A.card) * A.card) ^ 3 := by ring
        _ = ((A - B).card : ℚ≥0) ^ 3 := by rw [div_mul_cancel₀ _ hA0.ne']
    exact_mod_cast h2
theorem card_add_sub_le_of_card_sub_le (A B : Finset G) (hA : A.Nonempty) (K : ℕ)
    (h : (A - B).card ≤ K * A.card) : (B + B - B).card ≤ K ^ 3 * A.card := by
  have h1 := card_add_sub_mul_sq_le A B
  have h2 : (A - B).card ^ 3 ≤ (K * A.card) ^ 3 := Nat.pow_le_pow_left h 3
  have hpos : 0 < A.card ^ 2 := pow_pos hA.card_pos 2
  have h3 : (B + B - B).card * A.card ^ 2 ≤ (K ^ 3 * A.card) * A.card ^ 2 := by
    calc (B + B - B).card * A.card ^ 2 ≤ (A - B).card ^ 3 := h1
      _ ≤ (K * A.card) ^ 3 := h2
      _ = (K ^ 3 * A.card) * A.card ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right h3 hpos
end Tripling
lemma rpow_cube_mul_two_thirds (c x : ℝ) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    (c ^ 3 * x) ^ ((2 : ℝ) / 3) = c ^ 2 * x ^ ((2 : ℝ) / 3) := by
  rw [Real.mul_rpow (pow_nonneg hc 3) hx]
  congr 1
  rw [← Real.rpow_natCast c 3, ← Real.rpow_mul hc, ← Real.rpow_natCast c 2]
  norm_num
theorem overlap_le_of_tripling_le [DecidableEq Real.Angle] (a b : ℝ) (ha : 0 < a)
    (hab : ¬(a = 1 ∧ b = 0)) (U V : Finset Real.Angle) (φ φ' : Real.Angle) (R : ℝ)
    (hU : ((U + U - U).card : ℝ) ≤ R) (hV : ((V + V - V).card : ℝ) ≤ R) :
    ((((U ×ˢ V).filter (fun p =>
        Real.Angle.cos (p.2 - φ') = a * Real.Angle.cos (p.1 - φ) + b)).card : ℕ) : ℝ) ≤
      60 * R ^ ((2 : ℝ) / 3) + 40 := by
  have h := lemmaO_shift a b ha hab U V φ φ'
  have hR : 0 ≤ R := le_trans (Nat.cast_nonneg _) hU
  have h1 : (((U + U - U).card : ℝ) * ((V + V - V).card : ℝ)) ^ ((1 : ℝ) / 3) ≤
      (R * R) ^ ((1 : ℝ) / 3) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    exact mul_le_mul hU hV (Nat.cast_nonneg _) hR
  have h2 : (R * R) ^ ((1 : ℝ) / 3) = R ^ ((2 : ℝ) / 3) := by
    rw [← sq, ← Real.rpow_natCast R 2, ← Real.rpow_mul hR]
    norm_num
  rw [h2] at h1
  linarith
theorem circle_overlap_bound [DecidableEq Real.Angle] (a b : ℝ) (ha : 0 < a)
    (hab : ¬(a = 1 ∧ b = 0)) (Θ Ψ Ψ' : Finset Real.Angle) (hΘ : Θ.Nonempty) (K : ℕ)
    (h1 : (Θ - Ψ).card ≤ K * Θ.card) (h2 : (Θ - Ψ').card ≤ K * Θ.card)
    (φ φ' : Real.Angle) :
    ((((Ψ ×ˢ Ψ').filter (fun p =>
        Real.Angle.cos (p.2 - φ') = a * Real.Angle.cos (p.1 - φ) + b)).card : ℕ) : ℝ) ≤
      60 * (K : ℝ) ^ 2 * (Θ.card : ℝ) ^ ((2 : ℝ) / 3) + 40 := by
  have t1 : ((Ψ + Ψ - Ψ).card : ℝ) ≤ (K : ℝ) ^ 3 * Θ.card := by
    exact_mod_cast card_add_sub_le_of_card_sub_le Θ Ψ hΘ K h1
  have t2 : ((Ψ' + Ψ' - Ψ').card : ℝ) ≤ (K : ℝ) ^ 3 * Θ.card := by
    exact_mod_cast card_add_sub_le_of_card_sub_le Θ Ψ' hΘ K h2
  have h := overlap_le_of_tripling_le a b ha hab Ψ Ψ' φ φ' _ t1 t2
  rw [rpow_cube_mul_two_thirds _ _ (Nat.cast_nonneg K) (Nat.cast_nonneg _)] at h
  linarith
noncomputable def table (A α : ℝ) (φ : Real.Angle) (Φ : Finset Real.Angle) : Finset ℝ :=
  Φ.image (fun θ => A - 2 * α * Real.Angle.cos (θ - φ))
lemma table_pair_eq {A α B β : ℝ} (hβ : 0 < β) {x y : ℝ}
    (h : B - 2 * β * y = A - 2 * α * x) : y = α / β * x + (B - A) / (2 * β) := by
  have hβ' : β ≠ 0 := hβ.ne'
  field_simp
  linarith
lemma table_inter_card_le (A α B β : ℝ) (hβ : 0 < β) (φ φ' : Real.Angle)
    (Φ Ψ : Finset Real.Angle) :
    (table A α φ Φ ∩ table B β φ' Ψ).card ≤
      ((Φ ×ˢ Ψ).filter (fun p => Real.Angle.cos (p.2 - φ') =
        α / β * Real.Angle.cos (p.1 - φ) + (B - A) / (2 * β))).card := by
  have hsub : table A α φ Φ ∩ table B β φ' Ψ ⊆
      ((Φ ×ˢ Ψ).filter (fun p => Real.Angle.cos (p.2 - φ') =
        α / β * Real.Angle.cos (p.1 - φ) + (B - A) / (2 * β))).image
          (fun p => A - 2 * α * Real.Angle.cos (p.1 - φ)) := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := mem_inter.mp hv
    obtain ⟨θ, hθ, rfl⟩ := mem_image.mp hv1
    obtain ⟨ψ, hψ, hψv⟩ := mem_image.mp hv2
    exact mem_image.mpr ⟨(θ, ψ),
      mem_filter.mpr ⟨mem_product.mpr ⟨hθ, hψ⟩, table_pair_eq hβ hψv⟩, rfl⟩
  exact le_trans (card_le_card hsub) card_image_le
lemma table_hits_card_le (A α B β : ℝ) (hβ : 0 < β) (φ φ' : Real.Angle)
    (Φ Ψ : Finset Real.Angle) :
    (Ψ.filter (fun ψ => B - 2 * β * Real.Angle.cos (ψ - φ') ∈ table A α φ Φ)).card ≤
      ((Φ ×ˢ Ψ).filter (fun p => Real.Angle.cos (p.2 - φ') =
        α / β * Real.Angle.cos (p.1 - φ) + (B - A) / (2 * β))).card := by
  classical
  have hsub : Ψ.filter (fun ψ => B - 2 * β * Real.Angle.cos (ψ - φ') ∈ table A α φ Φ) ⊆
      ((Φ ×ˢ Ψ).filter (fun p => Real.Angle.cos (p.2 - φ') =
        α / β * Real.Angle.cos (p.1 - φ) + (B - A) / (2 * β))).image Prod.snd := by
    intro ψ hψ
    obtain ⟨hψ1, hψ2⟩ := mem_filter.mp hψ
    obtain ⟨θ, hθ, hθv⟩ := mem_image.mp hψ2
    have hrel : Real.Angle.cos (ψ - φ') =
        α / β * Real.Angle.cos (θ - φ) + (B - A) / (2 * β) := table_pair_eq hβ hθv.symm
    have hmem : (θ, ψ) ∈ (Φ ×ˢ Ψ).filter (fun p => Real.Angle.cos (p.2 - φ') =
        α / β * Real.Angle.cos (p.1 - φ) + (B - A) / (2 * β)) :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hθ, hψ1⟩, hrel⟩
    exact mem_image.mpr ⟨(θ, ψ), hmem, rfl⟩
  exact le_trans (card_le_card hsub) card_image_le
lemma table_param_ne {A α B β : ℝ} (hβ : 0 < β) (hne : ¬(A = B ∧ α = β)) :
    ¬(α / β = 1 ∧ (B - A) / (2 * β) = 0) := by
  rintro ⟨h1, h2⟩
  have e1 : α = β := (div_eq_one_iff_eq hβ.ne').mp h1
  have e2 : A = B := by
    rcases div_eq_zero_iff.mp h2 with h | h
    · linarith
    · linarith
  exact hne ⟨e2, e1⟩
lemma mul_rpow_two_thirds_le (c m : ℝ) (hc : 0 ≤ c) (hm : c ^ 3 ≤ m) :
    c * m ^ ((2 : ℝ) / 3) ≤ m := by
  have hm0 : 0 ≤ m := le_trans (pow_nonneg hc 3) hm
  have ht0 : 0 ≤ m ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hm0 _
  have ht3 : (m ^ ((1 : ℝ) / 3)) ^ 3 = m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0]
    norm_num
  have ht2 : m ^ ((2 : ℝ) / 3) = (m ^ ((1 : ℝ) / 3)) ^ 2 := by
    rw [← Real.rpow_natCast (m ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul hm0]
    norm_num
  have hct : c ≤ m ^ ((1 : ℝ) / 3) := by
    by_contra hcon
    have h1 : m ^ ((1 : ℝ) / 3) < c := not_le.mp hcon
    have h2 : (m ^ ((1 : ℝ) / 3)) ^ 3 < c ^ 3 := pow_lt_pow_left₀ h1 ht0 (by norm_num)
    linarith
  rw [ht2]
  calc c * (m ^ ((1 : ℝ) / 3)) ^ 2 ≤ m ^ ((1 : ℝ) / 3) * (m ^ ((1 : ℝ) / 3)) ^ 2 :=
        mul_le_mul_of_nonneg_right hct (sq_nonneg _)
    _ = (m ^ ((1 : ℝ) / 3)) ^ 3 := by ring
    _ = m := ht3
theorem circle_step2_arith (k m : ℝ) (hk : 1 ≤ k) (hm : 3840 ^ 3 * k ^ 9 ≤ m) :
    8 * k * (240 * k ^ 2 * m ^ ((2 : ℝ) / 3) + 40) + 2 ≤ m := by
  have hk0 : 0 ≤ k := by linarith
  have hc : (3840 * k ^ 3) ^ 3 ≤ m := by
    have e : (3840 * k ^ 3) ^ 3 = 3840 ^ 3 * k ^ 9 := by ring
    rw [e]
    exact hm
  have h1 := mul_rpow_two_thirds_le (3840 * k ^ 3) m
    (mul_nonneg (by norm_num) (pow_nonneg hk0 3)) hc
  have hk9 : k ≤ k ^ 9 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 9 := pow_le_pow_right₀ hk (by norm_num)
  linarith
noncomputable def ang (c p : EuclideanSpace ℝ (Fin 2)) : Real.Angle :=
  ((Complex.arg (Complex.mk (p 0 - c 0) (p 1 - c 1)) : ℝ) : Real.Angle)
lemma dist_sq_coord (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
lemma norm_mk_eq_dist (c p : EuclideanSpace ℝ (Fin 2)) :
    ‖Complex.mk (p 0 - c 0) (p 1 - c 1)‖ = dist p c := by
  have h1 : ‖Complex.mk (p 0 - c 0) (p 1 - c 1)‖ ^ 2 = dist p c ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, dist_sq_coord]
    show (p 0 - c 0) * (p 0 - c 0) + (p 1 - c 1) * (p 1 - c 1) = _
    ring
  calc ‖Complex.mk (p 0 - c 0) (p 1 - c 1)‖
      = Real.sqrt (‖Complex.mk (p 0 - c 0) (p 1 - c 1)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (dist p c ^ 2) := by rw [h1]
    _ = dist p c := Real.sqrt_sq dist_nonneg
lemma polar_fst (c p : EuclideanSpace ℝ (Fin 2)) :
    p 0 - c 0 = dist p c * Real.Angle.cos (ang c p) := by
  have h := Complex.norm_mul_cos_arg (Complex.mk (p 0 - c 0) (p 1 - c 1))
  rw [norm_mk_eq_dist] at h
  unfold ang
  rw [Real.Angle.cos_coe]
  exact h.symm
lemma polar_snd (c p : EuclideanSpace ℝ (Fin 2)) :
    p 1 - c 1 = dist p c * Real.Angle.sin (ang c p) := by
  have h := Complex.norm_mul_sin_arg (Complex.mk (p 0 - c 0) (p 1 - c 1))
  rw [norm_mk_eq_dist] at h
  unfold ang
  rw [Real.Angle.sin_coe]
  exact h.symm
lemma dist_sq_polar (c p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (dist p c ^ 2 + dist q c ^ 2)
      - 2 * (dist p c * dist q c) * Real.Angle.cos (ang c q - ang c p) := by
  have hp0 := polar_fst c p
  have hp1 := polar_snd c p
  have hq0 := polar_fst c q
  have hq1 := polar_snd c q
  have hcp := Real.Angle.cos_sq_add_sin_sq (ang c p)
  have hcq := Real.Angle.cos_sq_add_sin_sq (ang c q)
  have hcos : Real.Angle.cos (ang c q - ang c p) =
      Real.Angle.cos (ang c q) * Real.Angle.cos (ang c p)
        + Real.Angle.sin (ang c q) * Real.Angle.sin (ang c p) := by
    rw [sub_eq_add_neg, Real.Angle.cos_add, Real.Angle.cos_neg, Real.Angle.sin_neg]
    ring
  have e0 : p 0 - q 0 =
      dist p c * Real.Angle.cos (ang c p) - dist q c * Real.Angle.cos (ang c q) := by
    linarith
  have e1 : p 1 - q 1 =
      dist p c * Real.Angle.sin (ang c p) - dist q c * Real.Angle.sin (ang c q) := by
    linarith
  rw [dist_sq_coord p q, e0, e1, hcos]
  linear_combination (dist p c) ^ 2 * hcp + (dist q c) ^ 2 * hcq
lemma eq_of_polar_eq (c p q : EuclideanSpace ℝ (Fin 2)) (hd : dist p c = dist q c)
    (ha : ang c p = ang c q) : p = q := by
  have e0 := polar_fst c p
  have e1 := polar_snd c p
  have f0 := polar_fst c q
  have f1 := polar_snd c q
  rw [hd, ha] at e0 e1
  ext i
  fin_cases i
  · show p 0 = q 0
    linarith
  · show p 1 = q 1
    linarith
lemma angle_fiber_card_le_two (S : Finset Real.Angle) (φ : Real.Angle) (v : ℝ)
    (h : ∀ θ ∈ S, Real.Angle.cos (θ - φ) = v) : S.card ≤ 2 := by
  by_contra hcon
  have h3 : 2 < S.card := by omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h3
  have e1 : Real.Angle.cos (a - φ) = Real.Angle.cos (b - φ) := by rw [h a ha, h b hb]
  have e2 : Real.Angle.cos (a - φ) = Real.Angle.cos (c - φ) := by rw [h a ha, h c hc]
  rcases Real.Angle.cos_eq_iff_eq_or_eq_neg.mp e1 with h1 | h1
  · exact hab (sub_left_inj.mp h1)
  · rcases Real.Angle.cos_eq_iff_eq_or_eq_neg.mp e2 with h2 | h2
    · exact hac (sub_left_inj.mp h2)
    · have h4 : b - φ = c - φ := neg_injective (h1.symm.trans h2)
      exact hbc (sub_left_inj.mp h4)
lemma circle_fiber_card_le_two (c p : EuclideanSpace ℝ (Fin 2)) (hp : 0 < dist p c) (t : ℝ)
    (ht : 0 < t) (B : Finset (EuclideanSpace ℝ (Fin 2))) (hB : ∀ q ∈ B, dist q c = t)
    (v : ℝ) : (B.filter (fun q => dist p q ^ 2 = v)).card ≤ 2 := by
  classical
  have hinj : Set.InjOn (ang c) (B.filter (fun q => dist p q ^ 2 = v) : Set _) := by
    intro q hq q' hq' h
    have hq1 := hB q (mem_filter.mp (Finset.mem_coe.mp hq)).1
    have hq2 := hB q' (mem_filter.mp (Finset.mem_coe.mp hq')).1
    exact eq_of_polar_eq c q q' (hq1.trans hq2.symm) h
  rw [← Finset.card_image_of_injOn hinj]
  apply angle_fiber_card_le_two _ (ang c p) ((dist p c ^ 2 + t ^ 2 - v) / (2 * (dist p c * t)))
  intro θ hθ
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hθ
  obtain ⟨hqB, hqv⟩ := mem_filter.mp hq
  have h1 := dist_sq_polar c p q
  rw [hB q hqB, hqv] at h1
  have hne : (2 * (dist p c * t)) ≠ 0 := (mul_pos two_pos (mul_pos hp ht)).ne'
  rw [eq_div_iff hne]
  linarith
lemma image_dist_sq_eq_table [DecidableEq Real.Angle] (c p : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (B : Finset (EuclideanSpace ℝ (Fin 2))) (hB : ∀ q ∈ B, dist q c = t) :
    B.image (fun q => dist p q ^ 2) =
      table (dist p c ^ 2 + t ^ 2) (dist p c * t) (ang c p) (B.image (ang c)) := by
  unfold table
  rw [Finset.image_image]
  apply Finset.image_congr
  intro q hq
  show dist p q ^ 2 =
    (dist p c ^ 2 + t ^ 2) - 2 * (dist p c * t) * Real.Angle.cos (ang c q - ang c p)
  rw [dist_sq_polar c p q, hB q (Finset.mem_coe.mp hq)]
lemma card_angle_sub_le [DecidableEq Real.Angle] (c : EuclideanSpace ℝ (Fin 2)) (r t : ℝ)
    (hr : 0 < r) (ht : 0 < t) (X A B : Finset (EuclideanSpace ℝ (Fin 2)))
    (hAX : A ⊆ X) (hBX : B ⊆ X) (hA : ∀ a ∈ A, dist a c = r) (hB : ∀ q ∈ B, dist q c = t) :
    (A.image (ang c) - B.image (ang c)).card ≤
      2 * ((X ×ˢ X).image (fun x => dist x.1 x.2)).card := by
  classical
  have hne : (2 * (r * t)) ≠ 0 := (mul_pos two_pos (mul_pos hr ht)).ne'
  have hmaps : ∀ δ ∈ A.image (ang c) - B.image (ang c), Real.Angle.cos δ ∈
      ((X ×ˢ X).image (fun x => dist x.1 x.2)).image
        (fun d => (r ^ 2 + t ^ 2 - d ^ 2) / (2 * (r * t))) := by
    intro δ hδ
    obtain ⟨θ, hθ, ψ, hψ, rfl⟩ := Finset.mem_sub.mp hδ
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hθ
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hψ
    refine mem_image.mpr ⟨dist b a,
      mem_image.mpr ⟨(b, a), mem_product.mpr ⟨hBX hb, hAX ha⟩, rfl⟩, ?_⟩
    show (r ^ 2 + t ^ 2 - dist b a ^ 2) / (2 * (r * t)) = Real.Angle.cos (ang c a - ang c b)
    have h1 := dist_sq_polar c b a
    rw [hA a ha, hB b hb] at h1
    rw [div_eq_iff hne]
    linarith
  have hfib : ∀ v ∈ ((X ×ˢ X).image (fun x => dist x.1 x.2)).image
        (fun d => (r ^ 2 + t ^ 2 - d ^ 2) / (2 * (r * t))),
      ((A.image (ang c) - B.image (ang c)).filter (fun δ => Real.Angle.cos δ = v)).card ≤ 2 := by
    intro v _
    apply angle_fiber_card_le_two _ 0 v
    intro θ hθ
    rw [sub_zero]
    exact (mem_filter.mp hθ).2
  have h := Finset.card_le_mul_card_image_of_maps_to hmaps 2 hfib
  exact le_trans h (Nat.mul_le_mul_left 2 Finset.card_image_le)
theorem point_tables_bound (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r)
    (X A : Finset (EuclideanSpace ℝ (Fin 2))) (hAX : A ⊆ X) (hA : ∀ a ∈ A, dist a c = r)
    (hA0 : A.Nonempty) (K : ℕ)
    (hK : 2 * ((X ×ˢ X).image (fun x => dist x.1 x.2)).card ≤ K * A.card)
    (p p' : EuclideanSpace ℝ (Fin 2)) (hp : 0 < dist p c) (hp' : 0 < dist p' c)
    (t t' : ℝ) (ht : 0 < t) (ht' : 0 < t')
    (B B' : Finset (EuclideanSpace ℝ (Fin 2))) (hBX : B ⊆ X) (hBX' : B' ⊆ X)
    (hB : ∀ q ∈ B, dist q c = t) (hB' : ∀ q ∈ B', dist q c = t')
    (hne : ¬(dist p c ^ 2 + t ^ 2 = dist p' c ^ 2 + t' ^ 2 ∧
      dist p c * t = dist p' c * t')) :
    (((B.image (fun q => dist p q ^ 2) ∩ B'.image (fun q => dist p' q ^ 2)).card : ℝ) ≤
        60 * (K : ℝ) ^ 2 * (A.card : ℝ) ^ ((2 : ℝ) / 3) + 40) ∧
    (((B'.filter (fun q => dist p' q ^ 2 ∈ B.image (fun q => dist p q ^ 2))).card : ℝ) ≤
        60 * (K : ℝ) ^ 2 * (A.card : ℝ) ^ ((2 : ℝ) / 3) + 40) := by
  classical
  have hΘcard : (A.image (ang c)).card = A.card :=
    Finset.card_image_of_injOn (fun a ha a' ha' h =>
      eq_of_polar_eq c a a'
        ((hA a (Finset.mem_coe.mp ha)).trans (hA a' (Finset.mem_coe.mp ha')).symm) h)
  have hΘ : (A.image (ang c)).Nonempty := hA0.image _
  have h1 : (A.image (ang c) - B.image (ang c)).card ≤ K * (A.image (ang c)).card := by
    rw [hΘcard]
    exact le_trans (card_angle_sub_le c r t hr ht X A B hAX hBX hA hB) hK
  have h2 : (A.image (ang c) - B'.image (ang c)).card ≤ K * (A.image (ang c)).card := by
    rw [hΘcard]
    exact le_trans (card_angle_sub_le c r t' hr ht' X A B' hAX hBX' hA hB') hK
  have hα : 0 < dist p c * t := mul_pos hp ht
  have hβ : 0 < dist p' c * t' := mul_pos hp' ht'
  have hbound := circle_overlap_bound _ _ (div_pos hα hβ) (table_param_ne hβ hne)
    (A.image (ang c)) (B.image (ang c)) (B'.image (ang c)) hΘ K h1 h2 (ang c p) (ang c p')
  rw [hΘcard] at hbound
  have e1 := image_dist_sq_eq_table c p t B hB
  have e2 := image_dist_sq_eq_table c p' t' B' hB'
  constructor
  · rw [e1, e2]
    have h := table_inter_card_le (dist p c ^ 2 + t ^ 2) (dist p c * t)
      (dist p' c ^ 2 + t' ^ 2) (dist p' c * t') hβ (ang c p) (ang c p')
      (B.image (ang c)) (B'.image (ang c))
    exact le_trans (by exact_mod_cast h) hbound
  · rw [e1]
    have h := table_hits_card_le (dist p c ^ 2 + t ^ 2) (dist p c * t)
      (dist p' c ^ 2 + t' ^ 2) (dist p' c * t') hβ (ang c p) (ang c p')
      (B.image (ang c)) (B'.image (ang c))
    have hinj : (B'.filter (fun q => dist p' q ^ 2 ∈
          table (dist p c ^ 2 + t ^ 2) (dist p c * t) (ang c p) (B.image (ang c)))).card ≤
        ((B'.image (ang c)).filter (fun ψ =>
          (dist p' c ^ 2 + t' ^ 2) - 2 * (dist p' c * t') * Real.Angle.cos (ψ - ang c p') ∈
            table (dist p c ^ 2 + t ^ 2) (dist p c * t) (ang c p) (B.image (ang c)))).card := by
      apply Finset.card_le_card_of_injOn (ang c)
      · intro q hq
        obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
        refine mem_filter.mpr ⟨mem_image_of_mem _ hq1, ?_⟩
        show (dist p' c ^ 2 + t' ^ 2) - 2 * (dist p' c * t') *
          Real.Angle.cos (ang c q - ang c p') ∈ _
        have e := dist_sq_polar c p' q
        rw [hB' q hq1] at e
        rw [← e]
        exact hq2
      · intro q hq q' hq' h
        exact eq_of_polar_eq c q q'
          ((hB' q (mem_filter.mp (Finset.mem_coe.mp hq)).1).trans
            (hB' q' (mem_filter.mp (Finset.mem_coe.mp hq')).1).symm) h
    exact le_trans (by exact_mod_cast le_trans hinj h) hbound
lemma two_mul_card_dist_le_ex (X : Finset (EuclideanSpace ℝ (Fin 2))) (Ex : Finset ℝ)
    (hX : 1 ≤ X.card)
    (hmult : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → dist p q ∉ Ex →
      2 * X.card + 1 ≤ ((X ×ˢ X).filter (fun x => dist x.1 x.2 = dist p q)).card) :
    2 * ((X ×ˢ X).image (fun x => dist x.1 x.2)).card ≤ 2 * Ex.card + X.card + 1 := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : Finset ℝ, D = (X ×ˢ X).image (fun x => dist x.1 x.2) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Finset ℝ, N = D.filter (fun d => d ≠ 0 ∧ d ∉ Ex) := ⟨_, rfl⟩
  rw [← hD]
  have hcov : D ⊆ insert 0 (Ex ∪ N) := by
    intro d hd
    by_cases h0 : d = 0
    · exact mem_insert.mpr (Or.inl h0)
    · by_cases hr : d ∈ Ex
      · exact mem_insert_of_mem (mem_union_left _ hr)
      · refine mem_insert_of_mem (mem_union_right _ ?_)
        rw [hN]
        exact mem_filter.mpr ⟨hd, h0, hr⟩
  have hc1 := card_le_card hcov
  have hc2 := card_insert_le (0 : ℝ) (Ex ∪ N)
  have hc3 := card_union_le Ex N
  have hfib : ∀ d ∈ N, 2 * X.card + 1 ≤
      (((X ×ˢ X).filter (fun x => dist x.1 x.2 ∈ N)).filter
        (fun x => dist x.1 x.2 = d)).card := by
    intro d hd
    have hd' := hd
    rw [hN] at hd'
    obtain ⟨hdD, hd0, hdR⟩ := mem_filter.mp hd'
    rw [hD] at hdD
    obtain ⟨x, hx, hxd⟩ := mem_image.mp hdD
    obtain ⟨hx1, hx2⟩ := mem_product.mp hx
    have hxd' : dist x.1 x.2 = d := hxd
    have hne : x.1 ≠ x.2 := by
      intro h
      apply hd0
      rw [← hxd', h, dist_self]
    have hdR' : dist x.1 x.2 ∉ Ex := by
      rw [hxd']
      exact hdR
    have h := hmult x.1 hx1 x.2 hx2 hne hdR'
    refine le_trans h (card_le_card ?_)
    intro y hy
    obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
    have hy3 : dist y.1 y.2 = d := by rw [hy2, hxd']
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hy1, by rw [hy3]; exact hd⟩, hy3⟩
  have hmul := Finset.mul_card_image_le_card_of_maps_to
    (s := (X ×ˢ X).filter (fun x => dist x.1 x.2 ∈ N)) (t := N)
    (f := fun x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => dist x.1 x.2)
    (fun x hx => (mem_filter.mp hx).2) (2 * X.card + 1) hfib
  have hS : ((X ×ˢ X).filter (fun x => dist x.1 x.2 ∈ N)).card ≤
      X.card * X.card - X.card := by
    rw [← Finset.offDiag_card]
    apply card_le_card
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx1
    rw [hN] at hx2
    have hd0 := (mem_filter.mp hx2).2.1
    exact mem_offDiag.mpr ⟨h1, h2, fun h => hd0 (by rw [h, dist_self])⟩
  have hN2 : 2 * N.card + 1 ≤ X.card := by
    by_contra hcon
    have h1 : X.card ≤ 2 * N.card := by omega
    have h2 : (2 * X.card + 1) * X.card ≤ (2 * X.card + 1) * (2 * N.card) :=
      Nat.mul_le_mul_left _ h1
    have h3 : (2 * X.card + 1) * (2 * N.card) = 2 * ((2 * X.card + 1) * N.card) := by ring
    have h4 : (2 * X.card + 1) * X.card = 2 * (X.card * X.card) + X.card := by ring
    rw [h3, h4] at h2
    have h5 := le_trans hmul hS
    omega
  omega
lemma card_biUnion_bonferroni {ι β : Type*} [DecidableEq ι] [DecidableEq β] (I : Finset ι)
    (S : ι → Finset β) (L b : ℕ) (hL : ∀ i ∈ I, L ≤ (S i).card)
    (hb : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (S i ∩ S j).card ≤ b) :
    I.card * L ≤ (I.biUnion S).card + b * I.card.choose 2 := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    have ih' := ih (fun i hi => hL i (mem_insert_of_mem hi))
      (fun i hi j hj hij => hb i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem ha]
    have h1 := Finset.card_union_add_card_inter (S a) (I.biUnion S)
    have h2 : (S a ∩ I.biUnion S).card ≤ b * I.card := by
      rw [Finset.inter_biUnion]
      calc (I.biUnion (fun i => S a ∩ S i)).card
          ≤ ∑ i ∈ I, (S a ∩ S i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ I, b := Finset.sum_le_sum (fun i hi =>
            hb a (mem_insert_self a I) i (mem_insert_of_mem hi)
              (fun h => ha (by rw [h]; exact hi)))
        _ = b * I.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h3 := hL a (mem_insert_self a I)
    have h4 : (I.card + 1).choose 2 = I.card + I.card.choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
    have e1 : (I.card + 1) * L = I.card * L + L := by ring
    have e2 : b * (I.card + I.card.choose 2) = b * I.card + b * I.card.choose 2 := by ring
    rw [h4, e1, e2]
    omega
lemma card_filter_product_le {α β : Type*} (A : Finset α) (B : Finset β) (P : α × β → Prop)
    [DecidablePred P] (N : ℕ)
    (h : ∀ p ∈ A, (B.filter (fun q => P (p, q))).card ≤ N) :
    ((A ×ˢ B).filter P).card ≤ A.card * N := by
  classical
  have hmaps : ∀ x ∈ (A ×ˢ B).filter P, x.1 ∈ A :=
    fun x hx => (mem_product.mp (mem_filter.mp hx).1).1
  have hfib : ∀ p ∈ A, (((A ×ˢ B).filter P).filter (fun x => x.1 = p)).card ≤ N := by
    intro p hp
    refine le_trans ?_ (h p hp)
    apply Finset.card_le_card_of_injOn Prod.snd
    · rintro ⟨x1, x2⟩ hx
      obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
      obtain ⟨hx3, hx4⟩ := mem_filter.mp hx1
      have hx5 : x1 = p := hx2
      subst hx5
      exact mem_filter.mpr ⟨(mem_product.mp hx3).2, hx4⟩
    · intro x hx y hy hxy
      have hx2 : x.1 = p := (mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hy2 : y.1 = p := (mem_filter.mp (Finset.mem_coe.mp hy)).2
      exact Prod.ext (hx2.trans hy2.symm) hxy
  have h' := Finset.card_le_mul_card_image_of_maps_to hmaps N hfib
  rw [mul_comm]
  exact h'
lemma circle_setup_K_ex (k ρ : ℕ) (hk : 1 ≤ k) (X : Finset (EuclideanSpace ℝ (Fin 2)))
    (Ex : Finset ℝ) (hEx : Ex.card ≤ ρ)
    (hmult : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → dist p q ∉ Ex →
      2 * X.card + 1 ≤ ((X ×ˢ X).filter (fun x => dist x.1 x.2 = dist p q)).card)
    (hn : 3840 ^ 3 * k ^ 10 + 4 * k * ρ ≤ X.card)
    (A : Finset (EuclideanSpace ℝ (Fin 2))) (hm : X.card < k * A.card) :
    2 * ((X ×ˢ X).image (fun x => dist x.1 x.2)).card ≤ 2 * k * A.card := by
  have hpos : 0 < 3840 ^ 3 * k ^ 10 := Nat.mul_pos (by norm_num) (pow_pos hk 10)
  have hX : 1 ≤ X.card := le_trans hpos (le_trans (Nat.le_add_right _ _) hn)
  have h1 := two_mul_card_dist_le_ex X Ex hX hmult
  have h3 : 4 * k * ρ ≤ X.card := le_trans (Nat.le_add_left _ _) hn
  have h4 : 4 * ρ ≤ 4 * k * ρ := Nat.mul_le_mul_right ρ (by omega)
  have h5 : 2 * k * A.card = 2 * (k * A.card) := by ring
  rw [h5]
  omega
lemma circle_setup_m (k ρ : ℕ) (hk : 1 ≤ k) (n m : ℕ)
    (hn : 3840 ^ 3 * k ^ 10 + 4 * k * ρ ≤ n) (hm : n < k * m) :
    (3840 : ℝ) ^ 3 * (k : ℝ) ^ 9 + 4 * (ρ : ℝ) < (m : ℝ) := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : (3840 : ℝ) ^ 3 * (k : ℝ) ^ 10 + 4 * (k : ℝ) * (ρ : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hn
  have h2 : (n : ℝ) < (k : ℝ) * (m : ℝ) := by exact_mod_cast hm
  have h3 : (k : ℝ) * ((3840 : ℝ) ^ 3 * (k : ℝ) ^ 9 + 4 * (ρ : ℝ)) < (k : ℝ) * (m : ℝ) := by
    calc (k : ℝ) * ((3840 : ℝ) ^ 3 * (k : ℝ) ^ 9 + 4 * (ρ : ℝ))
        = (3840 : ℝ) ^ 3 * (k : ℝ) ^ 10 + 4 * (k : ℝ) * (ρ : ℝ) := by ring
      _ ≤ (n : ℝ) := h1
      _ < (k : ℝ) * (m : ℝ) := h2
  exact lt_of_mul_lt_mul_left h3 (by linarith)
theorem circle_step3_arith_two (k ρ m : ℝ) (hk : 1 ≤ k)
    (hm : 3840 ^ 3 * k ^ 9 + 4 * ρ < m) (hρ : 0 ≤ ρ) :
    2 * ((4 * k - 1) * (240 * k ^ 2 * m ^ ((2 : ℝ) / 3) + 40) + ρ + 2) < m := by
  have hk0 : 0 ≤ k := by linarith
  have hk9' : (0 : ℝ) ≤ k ^ 9 := pow_nonneg hk0 9
  have hm0 : 0 ≤ m := by linarith
  have hc : (3840 * k ^ 3) ^ 3 ≤ m := by
    have e : (3840 * k ^ 3) ^ 3 = 3840 ^ 3 * k ^ 9 := by ring
    rw [e]
    linarith
  have h1 := mul_rpow_two_thirds_le (3840 * k ^ 3) m
    (mul_nonneg (by norm_num) (pow_nonneg hk0 3)) hc
  have hk9 : k ≤ k ^ 9 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 9 := pow_le_pow_right₀ hk (by norm_num)
  have hX : 0 ≤ k ^ 2 * m ^ ((2 : ℝ) / 3) :=
    mul_nonneg (pow_nonneg hk0 2) (Real.rpow_nonneg hm0 _)
  nlinarith
theorem circle_radii_lt_of_K (k ρ : ℕ) (hk : 1 ≤ k) (X : Finset (EuclideanSpace ℝ (Fin 2)))
    (hn : 3840 ^ 3 * k ^ 10 + 4 * k * ρ ≤ X.card)
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r)
    (hm : X.card < k * (X.filter (fun p => dist p c = r)).card)
    (hK : 2 * ((X ×ˢ X).image (fun x => dist x.1 x.2)).card ≤
      2 * k * (X.filter (fun p => dist p c = r)).card) :
    ((X.image (fun p => dist p c)).filter (fun s => 0 < s)).card < 4 * k := by
  classical
  by_contra hcon
  have hcon' : 4 * k ≤ ((X.image (fun p => dist p c)).filter (fun s => 0 < s)).card :=
    not_lt.mp hcon
  obtain ⟨I, hI, hIcard⟩ := Finset.exists_subset_card_eq hcon'
  have hex : ∀ s ∈ I, ∃ p, p ∈ X ∧ dist p c = s ∧ 0 < s := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := mem_filter.mp (hI hs)
    obtain ⟨p, hp, hps⟩ := mem_image.mp hs1
    exact ⟨p, hp, hps, hs2⟩
  choose! g hg using hex
  obtain ⟨A, hAdef⟩ : ∃ A : Finset (EuclideanSpace ℝ (Fin 2)),
      A = X.filter (fun p => dist p c = r) := ⟨_, rfl⟩
  rw [← hAdef] at hm hK
  have hAX : A ⊆ X := by
    rw [hAdef]
    exact filter_subset _ _
  have hAr : ∀ a ∈ A, dist a c = r := by
    intro a ha
    rw [hAdef] at ha
    exact (mem_filter.mp ha).2
  have hmpos : 0 < A.card := by
    rcases Nat.eq_zero_or_pos A.card with h0 | h0
    · rw [h0] at hm
      omega
    · exact h0
  have hA0 : A.Nonempty := Finset.card_pos.mp hmpos
  have hmreal := circle_setup_m k ρ hk X.card A.card hn hm
  obtain ⟨β, hβ⟩ : ∃ β : ℝ,
      β = 240 * (k : ℝ) ^ 2 * (A.card : ℝ) ^ ((2 : ℝ) / 3) + 40 := ⟨_, rfl⟩
  have hβe : 60 * (((2 * k : ℕ) : ℝ)) ^ 2 * (A.card : ℝ) ^ ((2 : ℝ) / 3) + 40 = β := by
    rw [hβ]
    push_cast
    ring
  have hx0 : 0 ≤ (A.card : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hβ0 : 0 ≤ β := by
    rw [hβ]
    have hh := mul_nonneg (sq_nonneg (k : ℝ)) hx0
    linarith
  have hL : ∀ s ∈ I, (A.card + 1) / 2 ≤ (A.image (fun a => dist (g s) a ^ 2)).card := by
    intro s hs
    obtain ⟨hgX, hgs, hs0⟩ := hg s hs
    have hgpos : 0 < dist (g s) c := by
      rw [hgs]
      exact hs0
    have h := Finset.card_le_mul_card_image (f := fun a => dist (g s) a ^ 2) A 2
      (fun v _ => circle_fiber_card_le_two c (g s) hgpos r hr A hAr v)
    omega
  have hbb : ∀ s ∈ I, ∀ s' ∈ I, s ≠ s' →
      (A.image (fun a => dist (g s) a ^ 2) ∩ A.image (fun a => dist (g s') a ^ 2)).card ≤
        ⌊β⌋₊ := by
    intro s hs s' hs' hne
    obtain ⟨hgX, hgs, hs0⟩ := hg s hs
    obtain ⟨hgX', hgs', hs0'⟩ := hg s' hs'
    have hgpos : 0 < dist (g s) c := by
      rw [hgs]
      exact hs0
    have hgpos' : 0 < dist (g s') c := by
      rw [hgs']
      exact hs0'
    have hne' : ¬(dist (g s) c ^ 2 + r ^ 2 = dist (g s') c ^ 2 + r ^ 2 ∧
        dist (g s) c * r = dist (g s') c * r) := by
      rintro ⟨-, h2⟩
      rw [hgs, hgs'] at h2
      exact hne (mul_right_cancel₀ hr.ne' h2)
    have h := (point_tables_bound c r hr X A hAX hAr hA0 (2 * k) hK (g s) (g s') hgpos hgpos'
      r r hr hr A A hAX hAX hAr hAr hne').1
    rw [hβe] at h
    exact Nat.le_floor h
  have hbon := card_biUnion_bonferroni I (fun s => A.image (fun a => dist (g s) a ^ 2))
    ((A.card + 1) / 2) ⌊β⌋₊ hL hbb
  have hsub : I.biUnion (fun s => A.image (fun a => dist (g s) a ^ 2)) ⊆
      ((X ×ˢ X).image (fun x => dist x.1 x.2)).image (fun d => d ^ 2) := by
    intro v hv
    obtain ⟨s, hs, hvs⟩ := mem_biUnion.mp hv
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hvs
    exact mem_image.mpr ⟨dist (g s) a,
      mem_image.mpr ⟨(g s, a), mem_product.mpr ⟨(hg s hs).1, hAX ha⟩, rfl⟩, rfl⟩
  have hU : (I.biUnion (fun s => A.image (fun a => dist (g s) a ^ 2))).card ≤
      ((X ×ˢ X).image (fun x => dist x.1 x.2)).card :=
    le_trans (card_le_card hsub) card_image_le
  rw [hIcard] at hbon
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hρ0 : (0 : ℝ) ≤ (ρ : ℝ) := Nat.cast_nonneg _
  have h1 : (A.card : ℝ) ≤ 2 * (((A.card + 1) / 2 : ℕ) : ℝ) := by
    have hh : A.card ≤ 2 * ((A.card + 1) / 2) := by omega
    exact_mod_cast hh
  have h2 : 4 * (k : ℝ) * (((A.card + 1) / 2 : ℕ) : ℝ) ≤
      ((I.biUnion (fun s => A.image (fun a => dist (g s) a ^ 2))).card : ℝ)
        + (⌊β⌋₊ : ℝ) * (((4 * k).choose 2 : ℕ) : ℝ) := by
    exact_mod_cast hbon
  have hC : (((4 * k).choose 2 : ℕ) : ℝ) = 2 * (k : ℝ) * (4 * (k : ℝ) - 1) := by
    rw [Nat.cast_choose_two]
    push_cast
    ring
  have h3 : ((I.biUnion (fun s => A.image (fun a => dist (g s) a ^ 2))).card : ℝ) ≤
      (k : ℝ) * (A.card : ℝ) := by
    have h' : 2 * (I.biUnion (fun s => A.image (fun a => dist (g s) a ^ 2))).card ≤
        2 * k * A.card := le_trans (Nat.mul_le_mul_left 2 hU) hK
    have h'' : (2 : ℝ) *
        ((I.biUnion (fun s => A.image (fun a => dist (g s) a ^ 2))).card : ℝ) ≤
        2 * (k : ℝ) * (A.card : ℝ) := by exact_mod_cast h'
    linarith
  have h4 := circle_step2_arith (k : ℝ) (A.card : ℝ) hk' (by linarith)
  rw [← hβ] at h4
  have hbβ : (⌊β⌋₊ : ℝ) ≤ β := Nat.floor_le hβ0
  have h6 : (⌊β⌋₊ : ℝ) * (((4 * k).choose 2 : ℕ) : ℝ) ≤
      β * (2 * (k : ℝ) * (4 * (k : ℝ) - 1)) := by
    rw [hC]
    exact mul_le_mul_of_nonneg_right hbβ (mul_nonneg (by linarith) (by linarith))
  have h7 : (k : ℝ) * (8 * (k : ℝ) * β + 2) ≤ (k : ℝ) * (A.card : ℝ) :=
    mul_le_mul_of_nonneg_left h4 (by linarith)
  have h8 : 0 ≤ (k : ℝ) * β := mul_nonneg (by linarith) hβ0
  have h9 : 2 * (k : ℝ) * (A.card : ℝ) ≤ 4 * (k : ℝ) * (((A.card + 1) / 2 : ℕ) : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 * (k : ℝ))
    linarith
  nlinarith
theorem circle_statement_ex (k ρ : ℕ) (X : Finset (EuclideanSpace ℝ (Fin 2)))
    (Ex : Finset ℝ) (hEx : Ex.card ≤ ρ)
    (hmult : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → dist p q ∉ Ex →
      2 * X.card + 1 ≤ ((X ×ˢ X).filter (fun x => dist x.1 x.2 = dist p q)).card)
    (hn : 3840 ^ 3 * k ^ 10 + 4 * k * ρ ≤ X.card)
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r) :
    k * (X.filter (fun p => dist p c = r)).card ≤ X.card := by
  classical
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · subst hk0
    simp
  by_contra hcon
  have hm : X.card < k * (X.filter (fun p => dist p c = r)).card := not_le.mp hcon
  have hrad := circle_radii_lt_of_K k ρ hk X hn c r hr hm
    (circle_setup_K_ex k ρ hk X Ex hEx hmult hn _ hm)
  obtain ⟨A, hAdef⟩ : ∃ A : Finset (EuclideanSpace ℝ (Fin 2)),
      A = X.filter (fun p => dist p c = r) := ⟨_, rfl⟩
  rw [← hAdef] at hm
  have hAX : A ⊆ X := by
    rw [hAdef]
    exact filter_subset _ _
  have hAr : ∀ a ∈ A, dist a c = r := by
    intro a ha
    rw [hAdef] at ha
    exact (mem_filter.mp ha).2
  have hAmem : ∀ a ∈ X, dist a c = r → a ∈ A := by
    intro a ha h
    rw [hAdef]
    exact mem_filter.mpr ⟨ha, h⟩
  have hmpos : 0 < A.card := by
    rcases Nat.eq_zero_or_pos A.card with h0 | h0
    · rw [h0] at hm
      omega
    · exact h0
  have hA0 : A.Nonempty := Finset.card_pos.mp hmpos
  have hK := circle_setup_K_ex k ρ hk X Ex hEx hmult hn A hm
  have hmreal := circle_setup_m k ρ hk X.card A.card hn hm
  obtain ⟨β, hβ⟩ : ∃ β : ℝ,
      β = 240 * (k : ℝ) ^ 2 * (A.card : ℝ) ^ ((2 : ℝ) / 3) + 40 := ⟨_, rfl⟩
  have hβe : 60 * (((2 * k : ℕ) : ℝ)) ^ 2 * (A.card : ℝ) ^ ((2 : ℝ) / 3) + 40 = β := by
    rw [hβ]
    push_cast
    ring
  have hx0 : 0 ≤ (A.card : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hβ0 : 0 ≤ β := by
    rw [hβ]
    have hh := mul_nonneg (sq_nonneg (k : ℝ)) hx0
    linarith
  obtain ⟨z, hz⟩ : ∃ z, z ∈ A := id hA0
  have hzr : dist z c = r := hAr z hz
  have hzX : z ∈ X := hAX hz
  have hzpos : 0 < dist z c := by
    rw [hzr]
    exact hr
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : Finset ℝ, L₀ = A.image (fun a => dist z a ^ 2) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Finset ℝ, R = Ex := ⟨_, rfl⟩
  obtain ⟨L₁, hL₁⟩ : ∃ L₁ : Finset ℝ, L₁ = L₀.filter
      (fun v => v ≠ 0 ∧ v ≠ r ^ 2 ∧ v ∉ R.image (fun d => d ^ 2)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Finset (EuclideanSpace ℝ (Fin 2)),
      Y = X.filter (fun p => 0 < dist p c ∧ dist p c ≠ r) := ⟨_, rfl⟩
  have hL₀mem : ∀ v, v ∈ L₀ ↔ ∃ a ∈ A, dist z a ^ 2 = v := by
    intro v
    rw [hL₀]
    exact mem_image
  have hL₁mem : ∀ v, v ∈ L₁ ↔
      v ∈ L₀ ∧ (v ≠ 0 ∧ v ≠ r ^ 2 ∧ v ∉ R.image (fun d => d ^ 2)) := by
    intro v
    rw [hL₁]
    exact mem_filter
  have hYmem : ∀ p, p ∈ Y ↔ p ∈ X ∧ (0 < dist p c ∧ dist p c ≠ r) := by
    intro p
    rw [hY]
    exact mem_filter
  have hF1 : A.card ≤ 2 * L₀.card := by
    rw [hL₀]
    exact Finset.card_le_mul_card_image (f := fun a => dist z a ^ 2) A 2
      (fun v _ => circle_fiber_card_le_two c z hzpos r hr A hAr v)
  have hF2 : L₀.card ≤ L₁.card + (ρ + 2) := by
    have hcov : L₀ ⊆ L₁ ∪ insert 0 (insert (r ^ 2) (R.image (fun d => d ^ 2))) := by
      intro v hv
      by_cases h0 : v = 0
      · exact mem_union_right _ (mem_insert.mpr (Or.inl h0))
      · by_cases h1 : v = r ^ 2
        · exact mem_union_right _ (mem_insert_of_mem (mem_insert.mpr (Or.inl h1)))
        · by_cases h2 : v ∈ R.image (fun d => d ^ 2)
          · exact mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem h2))
          · exact mem_union_left _ ((hL₁mem v).mpr ⟨hv, h0, h1, h2⟩)
    have hc1 := card_le_card hcov
    have hc2 := card_union_le L₁ (insert 0 (insert (r ^ 2) (R.image (fun d => d ^ 2))))
    have hc3 := card_insert_le (0 : ℝ) (insert (r ^ 2) (R.image (fun d => d ^ 2)))
    have hc4 := card_insert_le (r ^ 2) (R.image (fun d => d ^ 2))
    have hc5 : (R.image (fun d : ℝ => d ^ 2)).card ≤ R.card := card_image_le
    have hc6 : R.card ≤ ρ := by
      rw [hR]
      exact hEx
    omega
  have hF6 : Y.card + A.card ≤ X.card := by
    have hdisj : Disjoint Y A := by
      rw [Finset.disjoint_left]
      intro p hpY hpA
      exact ((hYmem p).mp hpY).2.2 (hAr p hpA)
    have hsub : Y ∪ A ⊆ X := by
      intro p hp
      rcases mem_union.mp hp with h | h
      · exact ((hYmem p).mp h).1
      · exact hAX h
    have hh := card_le_card hsub
    rw [Finset.card_union_eq_card_add_card.mpr hdisj] at hh
    exact hh
  have hF3 : ∀ v ∈ L₁, X.card + 1 - A.card ≤
      (((Y ×ˢ X).filter (fun x => dist x.1 x.2 ^ 2 ∈ L₁)).filter
        (fun x => dist x.1 x.2 ^ 2 = v)).card := by
    intro v hv
    obtain ⟨hv0, hvne0, hvner, hvR⟩ := (hL₁mem v).mp hv
    obtain ⟨a, ha, hav⟩ := (hL₀mem v).mp hv0
    have hza : z ≠ a := by
      intro h
      apply hvne0
      rw [← hav, h, dist_self]
      norm_num
    have hd0 : 0 < dist z a := dist_pos.mpr hza
    have hdR : dist z a ∉ Ex := by
      intro h
      apply hvR
      rw [hR]
      exact mem_image.mpr ⟨dist z a, h, hav⟩
    have hpairs := hmult z hzX a (hAX ha) hza hdR
    have hAA : ((A ×ˢ A).filter (fun x => dist x.1 x.2 = dist z a)).card ≤ A.card * 2 := by
      apply card_filter_product_le
      intro p hp
      have hppos : 0 < dist p c := by
        rw [hAr p hp]
        exact hr
      refine le_trans (card_le_card ?_)
        (circle_fiber_card_le_two c p hppos r hr A hAr (dist z a ^ 2))
      intro q hq
      obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
      have hq3 : dist p q = dist z a := hq2
      exact mem_filter.mpr ⟨hq1, by rw [hq3]⟩
    have hswap : ((X ×ˢ Y).filter (fun x => dist x.1 x.2 ^ 2 = v)).card ≤
        ((Y ×ˢ X).filter (fun x => dist x.1 x.2 ^ 2 = v)).card := by
      apply Finset.card_le_card_of_injOn Prod.swap
      · intro x hx
        obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
        obtain ⟨hx3, hx4⟩ := mem_product.mp hx1
        refine mem_filter.mpr ⟨mem_product.mpr ⟨hx4, hx3⟩, ?_⟩
        show dist x.2 x.1 ^ 2 = v
        rw [dist_comm]
        exact hx2
      · intro x _ y _ h
        exact Prod.swap_injective h
    have hcov : (X ×ˢ X).filter (fun x => dist x.1 x.2 = dist z a) ⊆
        ((A ×ˢ A).filter (fun x => dist x.1 x.2 = dist z a) ∪
          (Y ×ˢ X).filter (fun x => dist x.1 x.2 ^ 2 = v)) ∪
          (X ×ˢ Y).filter (fun x => dist x.1 x.2 ^ 2 = v) := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
      obtain ⟨hx3, hx4⟩ := mem_product.mp hx1
      have hxv : dist x.1 x.2 ^ 2 = v := by rw [hx2, hav]
      by_cases hY1 : 0 < dist x.1 c ∧ dist x.1 c ≠ r
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨mem_product.mpr ⟨(hYmem x.1).mpr ⟨hx3, hY1⟩, hx4⟩, hxv⟩))
      · by_cases hY2 : 0 < dist x.2 c ∧ dist x.2 c ≠ r
        · exact mem_union_right _ (mem_filter.mpr
            ⟨mem_product.mpr ⟨hx3, (hYmem x.2).mpr ⟨hx4, hY2⟩⟩, hxv⟩)
        · have h1 : dist x.1 c = 0 ∨ dist x.1 c = r := by
            by_cases h : dist x.1 c = r
            · exact Or.inr h
            · left
              by_contra h0
              exact hY1 ⟨lt_of_le_of_ne dist_nonneg (Ne.symm h0), h⟩
          have h2 : dist x.2 c = 0 ∨ dist x.2 c = r := by
            by_cases h : dist x.2 c = r
            · exact Or.inr h
            · left
              by_contra h0
              exact hY2 ⟨lt_of_le_of_ne dist_nonneg (Ne.symm h0), h⟩
          rcases h1 with h1 | h1
          · exfalso
            have e1 : x.1 = c := dist_eq_zero.mp h1
            have e2 : dist x.2 c = dist z a := by rw [← hx2, e1, dist_comm]
            rcases h2 with h2 | h2
            · rw [h2] at e2
              linarith
            · apply hvner
              rw [← hav, ← e2, h2]
          · rcases h2 with h2 | h2
            · exfalso
              have e1 : x.2 = c := dist_eq_zero.mp h2
              have e2 : dist x.1 c = dist z a := by rw [← hx2, e1]
              apply hvner
              rw [← hav, ← e2, h1]
            · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
                ⟨mem_product.mpr ⟨hAmem x.1 hx3 h1, hAmem x.2 hx4 h2⟩, hx2⟩))
    have hc1 := card_le_card hcov
    have hc2 := card_union_le ((A ×ˢ A).filter (fun x => dist x.1 x.2 = dist z a) ∪
      (Y ×ˢ X).filter (fun x => dist x.1 x.2 ^ 2 = v))
      ((X ×ˢ Y).filter (fun x => dist x.1 x.2 ^ 2 = v))
    have hc3 := card_union_le ((A ×ˢ A).filter (fun x => dist x.1 x.2 = dist z a))
      ((Y ×ˢ X).filter (fun x => dist x.1 x.2 ^ 2 = v))
    have hfib : ((Y ×ˢ X).filter (fun x => dist x.1 x.2 ^ 2 = v)).card ≤
        (((Y ×ˢ X).filter (fun x => dist x.1 x.2 ^ 2 ∈ L₁)).filter
          (fun x => dist x.1 x.2 ^ 2 = v)).card := by
      apply card_le_card
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx1, by rw [hx2]; exact hv⟩, hx2⟩
    omega
  have hF4 : (X.card + 1 - A.card) * L₁.card ≤
      ((Y ×ˢ X).filter (fun x => dist x.1 x.2 ^ 2 ∈ L₀)).card := by
    have h := Finset.mul_card_image_le_card_of_maps_to
      (f := fun x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => dist x.1 x.2 ^ 2)
      (s := (Y ×ˢ X).filter (fun x => dist x.1 x.2 ^ 2 ∈ L₁)) (t := L₁)
      (fun x hx => (mem_filter.mp hx).2) (X.card + 1 - A.card) hF3
    refine le_trans h (card_le_card ?_)
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx1, ((hL₁mem _).mp hx2).1⟩
  have hF5 : ((Y ×ˢ X).filter (fun x => dist x.1 x.2 ^ 2 ∈ L₀)).card ≤
      Y.card * (1 + ⌊β⌋₊ * (4 * k - 1)) := by
    apply card_filter_product_le
    intro p hp
    show (X.filter (fun q => dist p q ^ 2 ∈ L₀)).card ≤ 1 + ⌊β⌋₊ * (4 * k - 1)
    obtain ⟨hpX, hppos, hpr⟩ := (hYmem p).mp hp
    have hQ0 : (X.filter (fun q => dist q c = 0)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro q hq q' hq'
      have e1 : q = c := dist_eq_zero.mp (mem_filter.mp hq).2
      have e2 : q' = c := dist_eq_zero.mp (mem_filter.mp hq').2
      rw [e1, e2]
    have hQp : ((X.filter (fun q => dist p q ^ 2 ∈ L₀)).filter
          (fun q => 0 < dist q c)).card ≤
        ⌊β⌋₊ * ((X.image (fun q => dist q c)).filter (fun s => 0 < s)).card := by
      apply Finset.card_le_mul_card_image_of_maps_to (f := fun q => dist q c)
      · intro q hq
        obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hq1).1, hq2⟩
      · intro t' ht'
        have ht'pos : 0 < t' := (mem_filter.mp ht').2
        have hB' : ∀ q ∈ X.filter (fun q => dist q c = t'), dist q c = t' :=
          fun q hq => (mem_filter.mp hq).2
        have hne' : ¬(dist z c ^ 2 + r ^ 2 = dist p c ^ 2 + t' ^ 2 ∧
            dist z c * r = dist p c * t') := by
          rintro ⟨e1, e2⟩
          rw [hzr] at e1 e2
          have e3 : (dist p c - t') ^ 2 = 0 := by nlinarith
          have e4 : dist p c = t' := by
            have e5 := pow_eq_zero_iff (two_ne_zero) |>.mp e3
            linarith
          rw [← e4] at e2
          apply hpr
          nlinarith
        have h := (point_tables_bound c r hr X A hAX hAr hA0 (2 * k) hK z p hzpos hppos
          r t' hr ht'pos A (X.filter (fun q => dist q c = t')) hAX (filter_subset _ _)
          hAr hB' hne').2
        rw [hβe] at h
        have h' := Nat.le_floor h
        refine le_trans (card_le_card ?_) h'
        intro q hq
        obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
        obtain ⟨hq3, hq4⟩ := mem_filter.mp hq1
        obtain ⟨hq5, hq6⟩ := mem_filter.mp hq3
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hq5, hq2⟩, ?_⟩
        rw [← hL₀]
        exact hq6
    have hcovQ : X.filter (fun q => dist p q ^ 2 ∈ L₀) ⊆
        X.filter (fun q => dist q c = 0) ∪
          (X.filter (fun q => dist p q ^ 2 ∈ L₀)).filter (fun q => 0 < dist q c) := by
      intro q hq
      by_cases h0 : dist q c = 0
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hq).1, h0⟩)
      · exact mem_union_right _
          (mem_filter.mpr ⟨hq, lt_of_le_of_ne dist_nonneg (Ne.symm h0)⟩)
    have hc1 := card_le_card hcovQ
    have hc2 := card_union_le (X.filter (fun q => dist q c = 0))
      ((X.filter (fun q => dist p q ^ 2 ∈ L₀)).filter (fun q => 0 < dist q c))
    have hc3 : ⌊β⌋₊ * ((X.image (fun q => dist q c)).filter (fun s => 0 < s)).card ≤
        ⌊β⌋₊ * (4 * k - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hT : L₁.card ≤ ⌊β⌋₊ * (4 * k - 1) := by
    by_contra hT
    have hT' : 1 + ⌊β⌋₊ * (4 * k - 1) ≤ L₁.card := by omega
    have hAle := card_le_card hAX
    have hq : X.card + 1 - A.card = (X.card - A.card) + 1 := by omega
    have hYle : Y.card ≤ X.card - A.card := by omega
    have h1 := le_trans hF4 hF5
    rw [hq] at h1
    have h2 : Y.card * (1 + ⌊β⌋₊ * (4 * k - 1)) ≤
        (X.card - A.card) * (1 + ⌊β⌋₊ * (4 * k - 1)) := Nat.mul_le_mul_right _ hYle
    have h3 : ((X.card - A.card) + 1) * (1 + ⌊β⌋₊ * (4 * k - 1)) ≤
        ((X.card - A.card) + 1) * L₁.card := Nat.mul_le_mul_left _ hT'
    have h4 : ((X.card - A.card) + 1) * (1 + ⌊β⌋₊ * (4 * k - 1)) =
        (X.card - A.card) * (1 + ⌊β⌋₊ * (4 * k - 1)) + (1 + ⌊β⌋₊ * (4 * k - 1)) := by ring
    omega
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hρ0 : (0 : ℝ) ≤ (ρ : ℝ) := Nat.cast_nonneg _
  have hfin := circle_step3_arith_two (k : ℝ) (ρ : ℝ) (A.card : ℝ) hk' hmreal hρ0
  rw [← hβ] at hfin
  have hbβ : (⌊β⌋₊ : ℝ) ≤ β := Nat.floor_le hβ0
  have hcast1 : (A.card : ℝ) ≤ 2 * (L₀.card : ℝ) := by exact_mod_cast hF1
  have hcast2 : (L₀.card : ℝ) ≤ (L₁.card : ℝ) + ((ρ : ℝ) + 2) := by exact_mod_cast hF2
  have h1k : 1 ≤ 4 * k := by omega
  have h4k : ((4 * k - 1 : ℕ) : ℝ) = 4 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub h1k]
    push_cast
    ring
  have hcast3 : (L₁.card : ℝ) ≤ (⌊β⌋₊ : ℝ) * (4 * (k : ℝ) - 1) := by
    have hh : (L₁.card : ℝ) ≤ (⌊β⌋₊ : ℝ) * ((4 * k - 1 : ℕ) : ℝ) := by exact_mod_cast hT
    rw [h4k] at hh
    exact hh
  have hcast4 : (⌊β⌋₊ : ℝ) * (4 * (k : ℝ) - 1) ≤ β * (4 * (k : ℝ) - 1) :=
    mul_le_mul_of_nonneg_right hbβ (by linarith)
  linarith
noncomputable def toPlane : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr
lemma toPlane_dist (z w : ℂ) : dist (toPlane z) (toPlane w) = dist z w :=
  toPlane.dist_map z w
lemma toPlane_injective : Function.Injective toPlane := toPlane.injective
theorem circle_bound_complex_unfolded (k ρ : ℕ) (X : Finset ℂ) (Ex : Finset ℝ)
    (hEx : Ex.card ≤ ρ)
    (hmult : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → dist p q ∉ Ex →
      2 * X.card < (X.offDiag.filter (fun x => dist x.1 x.2 = dist p q)).card)
    (hn : 3840 ^ 3 * k ^ 10 + 4 * k * ρ ≤ X.card) (o : ℂ) (R : ℝ) (hR : 0 < R) :
    k * (X.filter (fun p => dist p o = R)).card ≤ X.card := by
  classical
  have hcard : (X.image (fun z => toPlane z)).card = X.card :=
    Finset.card_image_of_injective X toPlane_injective
  have hmult' : ∀ p ∈ X.image (fun z => toPlane z), ∀ q ∈ X.image (fun z => toPlane z),
      p ≠ q → dist p q ∉ Ex →
      2 * (X.image (fun z => toPlane z)).card + 1 ≤
        ((X.image (fun z => toPlane z) ×ˢ X.image (fun z => toPlane z)).filter
          (fun x => dist x.1 x.2 = dist p q)).card := by
    intro p hp q hq hpq hd
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hq
    have hzw : z ≠ w := fun h => hpq (by rw [h])
    have hd' : dist z w ∉ Ex := by
      rw [← toPlane_dist z w]
      exact hd
    have h := hmult z hz w hw hzw hd'
    have hle : (X.offDiag.filter (fun x => dist x.1 x.2 = dist z w)).card ≤
        ((X.image (fun z => toPlane z) ×ˢ X.image (fun z => toPlane z)).filter
          (fun x => dist x.1 x.2 = dist (toPlane z) (toPlane w))).card := by
      apply Finset.card_le_card_of_injOn (fun x : ℂ × ℂ => (toPlane x.1, toPlane x.2))
      · intro x hx
        obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
        obtain ⟨h1, h2, -⟩ := mem_offDiag.mp hx1
        refine mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_image_of_mem _ h1, mem_image_of_mem _ h2⟩, ?_⟩
        show dist (toPlane x.1) (toPlane x.2) = dist (toPlane z) (toPlane w)
        rw [toPlane_dist x.1 x.2, toPlane_dist z w]
        exact hx2
      · intro x _ y _ h
        have h1 : toPlane x.1 = toPlane y.1 := congrArg Prod.fst h
        have h2 : toPlane x.2 = toPlane y.2 := congrArg Prod.snd h
        exact Prod.ext (toPlane_injective h1) (toPlane_injective h2)
    rw [hcard]
    exact le_trans (Nat.succ_le_of_lt h) hle
  have hn' : 3840 ^ 3 * k ^ 10 + 4 * k * ρ ≤ (X.image (fun z => toPlane z)).card := by
    rw [hcard]
    exact hn
  have hmain := circle_statement_ex k ρ (X.image (fun z => toPlane z)) Ex hEx hmult' hn'
    (toPlane o) R hR
  rw [hcard] at hmain
  refine le_trans (Nat.mul_le_mul_left k ?_) hmain
  apply Finset.card_le_card_of_injOn (fun z : ℂ => toPlane z)
  · intro z hz
    obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_image_of_mem _ hz1, ?_⟩
    show dist (toPlane z) (toPlane o) = R
    rw [toPlane_dist z o]
    exact hz2
  · intro z _ w _ h
    exact toPlane_injective h
end LemmaO
end
section
open Finset
open scoped ComplexConjugate
namespace E41
section Counting
variable {ι : Type*}
theorem set_system_bound {α : Type*} [DecidableEq α] (T : Finset α) (I M : ℕ) (V : ℕ → Finset α)
    (hsub : ∀ i < I, V i ⊆ T)
    (hint : ∀ i < I, ∀ j < I, i ≠ j → (V i ∩ V j).card ≤ M) :
    (∑ i ∈ range I, (V i).card) ^ 2 ≤ T.card * (∑ i ∈ range I, (V i).card + M * I ^ 2) := by
  classical
  have h1 : ∑ v ∈ T, ∑ i ∈ range I, (if v ∈ V i then (1 : ℕ) else 0)
      = ∑ i ∈ range I, (V i).card := by
    rw [sum_comm]
    refine sum_congr rfl (fun i hi => ?_)
    rw [← card_filter]
    congr 1
    ext v
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub i (mem_range.1 hi) h, h⟩⟩
  have h2 : ∑ v ∈ T, (∑ i ∈ range I, (if v ∈ V i then (1 : ℕ) else 0)) ^ 2
      = ∑ i ∈ range I, ∑ j ∈ range I, (V i ∩ V j).card := by
    have e : ∀ v, (∑ i ∈ range I, (if v ∈ V i then (1 : ℕ) else 0)) ^ 2
        = ∑ i ∈ range I, ∑ j ∈ range I, (if v ∈ V i ∩ V j then (1 : ℕ) else 0) := by
      intro v
      rw [sq, sum_mul_sum]
      refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
      by_cases h1 : v ∈ V i <;> by_cases h2 : v ∈ V j <;> simp [h1, h2]
    simp only [e]
    rw [sum_comm]
    refine sum_congr rfl (fun i hi => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun j _ => ?_)
    rw [← card_filter]
    congr 1
    ext v
    simp only [mem_filter, mem_inter]
    exact ⟨fun h => h.2, fun h => ⟨hsub i (mem_range.1 hi) h.1, h⟩⟩
  have h3 : ∑ i ∈ range I, ∑ j ∈ range I, (V i ∩ V j).card
      ≤ ∑ i ∈ range I, (V i).card + M * I ^ 2 := by
    calc ∑ i ∈ range I, ∑ j ∈ range I, (V i ∩ V j).card
        ≤ ∑ i ∈ range I, ∑ j ∈ range I, ((if i = j then (V i).card else 0) + M) := by
          refine sum_le_sum (fun i hi => sum_le_sum (fun j hj => ?_))
          by_cases hij : i = j
          · subst hij; simp
          · simp only [hij, if_false, zero_add]
            exact hint i (mem_range.1 hi) j (mem_range.1 hj) hij
      _ = ∑ i ∈ range I, ((V i).card + I * M) := by
          refine sum_congr rfl (fun i hi => ?_)
          simp only [sum_add_distrib, sum_ite_eq, hi, if_true, sum_const, card_range, smul_eq_mul]
      _ = ∑ i ∈ range I, (V i).card + M * I ^ 2 := by
          rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]; ring
  calc (∑ i ∈ range I, (V i).card) ^ 2
      = (∑ v ∈ T, ∑ i ∈ range I, (if v ∈ V i then (1 : ℕ) else 0)) ^ 2 := by rw [h1]
    _ ≤ T.card * ∑ v ∈ T, (∑ i ∈ range I, (if v ∈ V i then (1 : ℕ) else 0)) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = T.card * ∑ i ∈ range I, ∑ j ∈ range I, (V i ∩ V j).card := by rw [h2]
    _ ≤ T.card * (∑ i ∈ range I, (V i).card + M * I ^ 2) := Nat.mul_le_mul_left _ h3
def Good (r : ι → ℕ → ℕ) (K w1 : ℕ) (q : ι) (i : ℕ) : Prop :=
  ∀ l < w1, r q (i + l + 1) ≤ r q (i + l) + K ∧ r q (i + l) ≤ r q (i + l + 1) + K
instance (r : ι → ℕ → ℕ) (K w1 : ℕ) (q : ι) (i : ℕ) : Decidable (Good r K w1 q i) := by
  unfold Good; infer_instance
def code (r : ι → ℕ → ℕ) (K w1 : ℕ) (q : ι) (i : ℕ) : ℕ × (Fin w1 → ℕ) :=
  (r q i, fun l => r q (i + (l : ℕ) + 1) + K - r q (i + (l : ℕ)))
theorem window_eq_of_code_eq (r : ι → ℕ → ℕ) (K w1 : ℕ) {q q' : ι} {i j : ℕ}
    (hg : Good r K w1 q i) (hg' : Good r K w1 q' j) (hc : code r K w1 q i = code r K w1 q' j) :
    ∀ l, l < w1 + 1 → r q (i + l) = r q' (j + l) := by
  have h0 : r q i = r q' j := congrArg Prod.fst hc
  have hs : ∀ l : Fin w1, r q (i + (l : ℕ) + 1) + K - r q (i + (l : ℕ))
      = r q' (j + (l : ℕ) + 1) + K - r q' (j + (l : ℕ)) :=
    fun l => congrFun (congrArg Prod.snd hc) l
  intro l
  induction l with
  | zero => intro _; simpa using h0
  | succ l ih =>
    intro hl
    have hl' : l < w1 := by omega
    have ih' := ih (by omega)
    have e := hs ⟨l, hl'⟩
    have g1 := hg l hl'
    have g2 := hg' l hl'
    simp only at e
    show r q (i + l + 1) = r q' (j + l + 1)
    omega
theorem code_mem (r : ι → ℕ → ℕ) (K w1 δ : ℕ) {q : ι} {i : ℕ} (h0 : r q i < δ)
    (hg : Good r K w1 q i) :
    code r K w1 q i ∈ range δ ×ˢ Fintype.piFinset (fun _ : Fin w1 => range (2 * K + 1)) := by
  refine mem_product.2 ⟨mem_range.2 h0, Fintype.mem_piFinset.2 (fun l => mem_range.2 ?_)⟩
  have g := hg l l.2
  show r q (i + (l : ℕ) + 1) + K - r q (i + (l : ℕ)) < 2 * K + 1
  omega
theorem good_count (r : ι → ℕ → ℕ) (K w1 ρ δ I : ℕ) (q : ι) (hK : 0 < K)
    (hKI : 2 * w1 * ρ * δ ≤ K * I)
    (hV : ∑ k ∈ range (I + w1 - 1), ((r q (k + 1) : ℤ) - (r q k : ℤ)).natAbs ≤ ρ * δ) :
    I ≤ 2 * ((range I).filter (fun i => Good r K w1 q i)).card := by
  classical
  obtain ⟨Lset, hLdef⟩ : ∃ L : Finset ℕ, L = (range (I + w1 - 1)).filter
      (fun k => K < ((r q (k + 1) : ℤ) - (r q k : ℤ)).natAbs) := ⟨_, rfl⟩
  have hmem : ∀ k, k ∈ Lset ↔ k < I + w1 - 1 ∧ K < ((r q (k + 1) : ℤ) - (r q k : ℤ)).natAbs := by
    intro k; rw [hLdef, mem_filter, mem_range]
  have h1 : Lset.card * (K + 1) ≤ ρ * δ := by
    calc Lset.card * (K + 1) = ∑ _k ∈ Lset, (K + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ k ∈ Lset, ((r q (k + 1) : ℤ) - (r q k : ℤ)).natAbs :=
          sum_le_sum (fun k hk => by have := ((hmem k).1 hk).2; omega)
      _ ≤ ∑ k ∈ range (I + w1 - 1), ((r q (k + 1) : ℤ) - (r q k : ℤ)).natAbs :=
          sum_le_sum_of_subset (fun k hk => mem_range.2 ((hmem k).1 hk).1)
      _ ≤ ρ * δ := hV
  have h2 : 2 * (w1 * Lset.card) ≤ I := by
    have h : K * (2 * (w1 * Lset.card)) ≤ K * I := by
      calc K * (2 * (w1 * Lset.card)) = 2 * w1 * (Lset.card * K) := by ring
        _ ≤ 2 * w1 * (Lset.card * (K + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ K))
        _ ≤ 2 * w1 * (ρ * δ) := Nat.mul_le_mul_left _ h1
        _ = 2 * w1 * ρ * δ := by ring
        _ ≤ K * I := hKI
    exact Nat.le_of_mul_le_mul_left h hK
  have h3 : ((range I).filter (fun i => ¬ Good r K w1 q i)).card ≤ w1 * Lset.card := by
    have hsub : (range I).filter (fun i => ¬ Good r K w1 q i) ⊆
        (range w1).biUnion (fun l => (range I).filter (fun i => i + l ∈ Lset)) := by
      intro i hi
      obtain ⟨hiI, hbad⟩ := mem_filter.1 hi
      unfold Good at hbad
      push_neg at hbad
      obtain ⟨l, hl, hlbad⟩ := hbad
      have hiI' := mem_range.1 hiI
      refine mem_biUnion.2 ⟨l, mem_range.2 hl, mem_filter.2 ⟨hiI, (hmem (i + l)).2 ⟨by omega, ?_⟩⟩⟩
      by_cases hle : r q (i + l + 1) ≤ r q (i + l) + K
      · have := hlbad hle; omega
      · omega
    calc ((range I).filter (fun i => ¬ Good r K w1 q i)).card
        ≤ ((range w1).biUnion (fun l => (range I).filter (fun i => i + l ∈ Lset))).card :=
          card_le_card hsub
      _ ≤ ∑ l ∈ range w1, ((range I).filter (fun i => i + l ∈ Lset)).card := card_biUnion_le
      _ ≤ ∑ _l ∈ range w1, Lset.card := by
          refine sum_le_sum (fun l _ => ?_)
          refine card_le_card_of_injOn (fun i => i + l) ?_ ?_
          · intro i hi; exact (mem_filter.1 (mem_coe.1 hi)).2
          · intro a _ b _ hab; simpa using hab
      _ = w1 * Lset.card := by rw [sum_const, card_range, smul_eq_mul]
  have h4 := card_filter_add_card_filter_not (s := range I) (fun i => Good r K w1 q i)
  rw [card_range] at h4
  omega
theorem counting_lemma [DecidableEq ι] (B : Finset ι) (r : ι → ℕ → ℕ)
    (δ m w ρ M K : ℕ) (hw : 2 ≤ w) (hwm : w ≤ m) (hK : 0 < K)
    (hKI : 2 * (w - 1) * ρ * δ ≤ K * (m - w + 1))
    (hr : ∀ q ∈ B, ∀ i < m, r q i < δ)
    (hV : ∀ q ∈ B, ∑ i ∈ range (m - 1), ((r q (i + 1) : ℤ) - (r q i : ℤ)).natAbs ≤ ρ * δ)
    (hJ : ∀ i < m - w + 1, ∀ q ∈ B, ∀ q' ∈ B,
      (∀ l < w, r q (i + l) = r q' (i + l)) → q = q')
    (hC : ∀ i < m - w + 1, ∀ j < m - w + 1, i ≠ j → ∀ S : Finset (ι × ι), S ⊆ B ×ˢ B →
      (∀ p ∈ S, ∀ l < w, r p.1 (i + l) = r p.2 (j + l)) → S.card ≤ M) :
    ((B.card : ℝ) * ((m - w + 1 : ℕ) : ℝ)) / 2 ≤
      ((δ * (2 * K + 1) ^ (w - 1) : ℕ) : ℝ) +
        ((m - w + 1 : ℕ) : ℝ) * Real.sqrt ((M : ℝ) * ((δ * (2 * K + 1) ^ (w - 1) : ℕ) : ℝ)) := by
  classical
  obtain ⟨w1, rfl⟩ : ∃ w1, w = w1 + 1 := ⟨w - 1, by omega⟩
  obtain ⟨I, rfl⟩ : ∃ I, m = I + w1 := ⟨m - w1, by omega⟩
  have hI : I + w1 - (w1 + 1) + 1 = I := by omega
  have hw1 : w1 + 1 - 1 = w1 := by omega
  rw [hI] at hKI hJ hC ⊢
  rw [hw1] at hKI ⊢
  obtain ⟨T, hTdef⟩ : ∃ T : Finset (ℕ × (Fin w1 → ℕ)),
      T = range δ ×ˢ Fintype.piFinset (fun _ : Fin w1 => range (2 * K + 1)) := ⟨_, rfl⟩
  have hT : T.card = δ * (2 * K + 1) ^ w1 := by
    rw [hTdef, card_product, card_range, Fintype.card_piFinset]
    simp
  have hsub : ∀ i < I,
      (B.filter (fun q => Good r K w1 q i)).image (fun q => code r K w1 q i) ⊆ T := by
    intro i hi v hv
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hv
    obtain ⟨hqB, hg⟩ := mem_filter.1 hq
    rw [hTdef]
    exact code_mem r K w1 δ (hr q hqB i (by omega)) hg
  have hcard : ∀ i < I,
      ((B.filter (fun q => Good r K w1 q i)).image (fun q => code r K w1 q i)).card
        = (B.filter (fun q => Good r K w1 q i)).card := by
    intro i hi
    refine card_image_of_injOn ?_
    intro q hq q' hq' hqq'
    obtain ⟨hqB, hg⟩ := mem_filter.1 (mem_coe.1 hq)
    obtain ⟨hqB', hg'⟩ := mem_filter.1 (mem_coe.1 hq')
    exact hJ i hi q hqB q' hqB' (window_eq_of_code_eq r K w1 hg hg' hqq')
  have hint : ∀ i < I, ∀ j < I, i ≠ j →
      (((B.filter (fun q => Good r K w1 q i)).image (fun q => code r K w1 q i)) ∩
        ((B.filter (fun q => Good r K w1 q j)).image (fun q => code r K w1 q j))).card ≤ M := by
    intro i hi j hj hij
    obtain ⟨S, hSdef⟩ : ∃ S : Finset (ι × ι), S =
        ((B.filter (fun q => Good r K w1 q i)) ×ˢ (B.filter (fun q => Good r K w1 q j))).filter
          (fun p => code r K w1 p.1 i = code r K w1 p.2 j) := ⟨_, rfl⟩
    have hSM : S.card ≤ M := by
      refine hC i hi j hj hij S ?_ ?_
      · intro p hp
        rw [hSdef] at hp
        obtain ⟨hp1, _⟩ := mem_filter.1 hp
        obtain ⟨ha, hb⟩ := mem_product.1 hp1
        exact mem_product.2 ⟨(mem_filter.1 ha).1, (mem_filter.1 hb).1⟩
      · intro p hp
        rw [hSdef] at hp
        obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
        obtain ⟨ha, hb⟩ := mem_product.1 hp1
        exact window_eq_of_code_eq r K w1 (mem_filter.1 ha).2 (mem_filter.1 hb).2 hp2
    have hsubS : ((B.filter (fun q => Good r K w1 q i)).image (fun q => code r K w1 q i)) ∩
        ((B.filter (fun q => Good r K w1 q j)).image (fun q => code r K w1 q j))
          ⊆ S.image (fun p => code r K w1 p.1 i) := by
      intro v hv
      obtain ⟨hv1, hv2⟩ := mem_inter.1 hv
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hv1
      obtain ⟨q', hq', hqq'⟩ := mem_image.1 hv2
      refine mem_image.2 ⟨(q, q'), ?_, rfl⟩
      rw [hSdef]
      exact mem_filter.2 ⟨mem_product.2 ⟨hq, hq'⟩, hqq'.symm⟩
    exact (card_le_card hsubS).trans (card_image_le.trans hSM)
  have hE : B.card * I ≤ 2 * ∑ i ∈ range I, (B.filter (fun q => Good r K w1 q i)).card := by
    have hswap : ∑ i ∈ range I, (B.filter (fun q => Good r K w1 q i)).card
        = ∑ q ∈ B, ((range I).filter (fun i => Good r K w1 q i)).card := by
      simp only [card_filter]
      exact sum_comm
    rw [hswap, mul_sum]
    calc B.card * I = ∑ _q ∈ B, I := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ q ∈ B, 2 * ((range I).filter (fun i => Good r K w1 q i)).card :=
          sum_le_sum (fun q hq => good_count r K w1 ρ δ I q hK hKI (hV q hq))
  have hbound := set_system_bound T I M
    (fun i => (B.filter (fun q => Good r K w1 q i)).image (fun q => code r K w1 q i)) hsub hint
  have hsum : ∑ i ∈ range I,
      ((B.filter (fun q => Good r K w1 q i)).image (fun q => code r K w1 q i)).card
        = ∑ i ∈ range I, (B.filter (fun q => Good r K w1 q i)).card :=
    sum_congr rfl (fun i hi => hcard i (mem_range.1 hi))
  simp only [hsum, hT] at hbound
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ, E = ∑ i ∈ range I, (B.filter (fun q => Good r K w1 q i)).card :=
    ⟨_, rfl⟩
  rw [← hEdef] at hbound hE
  have hb : (E : ℝ) ^ 2 ≤ ((δ * (2 * K + 1) ^ w1 : ℕ) : ℝ) * ((E : ℝ) + (M : ℝ) * (I : ℝ) ^ 2) := by
    exact_mod_cast hbound
  have he : (B.card : ℝ) * (I : ℝ) ≤ 2 * (E : ℝ) := by exact_mod_cast hE
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ((δ * (2 * K + 1) ^ w1 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hSdef] at hb ⊢
  have hS0 : 0 ≤ S := by rw [hSdef]; exact Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg _
  obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = (I : ℝ) * Real.sqrt ((M : ℝ) * S) := ⟨_, rfl⟩
  rw [← hydef]
  have hy0 : 0 ≤ y := by rw [hydef]; exact mul_nonneg hI0 (Real.sqrt_nonneg _)
  have hy2 : y ^ 2 = (I : ℝ) ^ 2 * ((M : ℝ) * S) := by
    rw [hydef, mul_pow, Real.sq_sqrt (mul_nonneg hM0 hS0)]
  by_contra hcon
  push_neg at hcon
  have hEgt : S + y < (E : ℝ) := by linarith
  have hEpos : (0 : ℝ) < E := lt_of_le_of_lt (add_nonneg hS0 hy0) hEgt
  have hd : (0 : ℝ) < (E : ℝ) - (S + y) := sub_pos.2 hEgt
  nlinarith [mul_pos hEpos hd, mul_nonneg hy0 hd.le, mul_nonneg hS0 hy0]
theorem two_circles_arith (t I δ K : ℕ) (hI : t ≤ 8 * I) (hδ : I < 2 * δ)
    (hK2 : K * I < 6 * δ + I)
    (h : ((t : ℝ) * (I : ℝ)) / 2 ≤ ((δ * (2 * K + 1) ^ 1 : ℕ) : ℝ)
        + (I : ℝ) * Real.sqrt (((4 : ℕ) : ℝ) * ((δ * (2 * K + 1) ^ 1 : ℕ) : ℝ))) :
    t ^ 3 < 9216 * δ ^ 2 := by
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ((δ * (2 * K + 1) ^ 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hSdef] at h
  have hS : S = (δ : ℝ) * (2 * (K : ℝ) + 1) := by rw [hSdef]; push_cast; ring
  have hI' : (t : ℝ) ≤ 8 * (I : ℝ) := by exact_mod_cast hI
  have hδ' : (I : ℝ) < 2 * (δ : ℝ) := by exact_mod_cast hδ
  have hK2' : (K : ℝ) * (I : ℝ) < 6 * (δ : ℝ) + (I : ℝ) := by exact_mod_cast hK2
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg _
  have hδpos : (0 : ℝ) < δ := by linarith
  have hSI : S * (I : ℝ) < 18 * (δ : ℝ) ^ 2 := by
    rw [hS]
    nlinarith [mul_pos hδpos (show (0 : ℝ) < 18 * (δ : ℝ) - (2 * ((K : ℝ) * (I : ℝ)) + (I : ℝ)) by linarith)]
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = Real.sqrt (((4 : ℕ) : ℝ) * S) := ⟨_, rfl⟩
  rw [← hτ] at h
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hτ0 : 0 ≤ τ := by rw [hτ]; exact Real.sqrt_nonneg _
  have hτ2 : τ ^ 2 = 4 * S := by
    rw [hτ, Real.sq_sqrt (by positivity)]; norm_num
  have goal : (t : ℝ) ^ 3 < 9216 * (δ : ℝ) ^ 2 := by
    by_cases hc : (t : ℝ) * (I : ℝ) ≤ 4 * S
    · have h1 : (t : ℝ) * (I : ℝ) * (I : ℝ) ≤ 4 * S * (I : ℝ) := mul_le_mul_of_nonneg_right hc hI0
      have h2 : (t : ℝ) ^ 2 ≤ 64 * (I : ℝ) ^ 2 := by nlinarith
      have h3 : (t : ℝ) ^ 3 ≤ 64 * ((t : ℝ) * (I : ℝ) * (I : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_left h2 ht0]
      nlinarith [sq_nonneg (δ : ℝ)]
    · push_neg at hc
      have hτt : (t : ℝ) / 4 < τ := by
        by_contra hh
        push_neg at hh
        nlinarith [mul_le_mul_of_nonneg_left hh hI0]
      have h4 : (t : ℝ) ^ 2 < 64 * S := by
        nlinarith [mul_self_lt_mul_self (by positivity : (0 : ℝ) ≤ (t : ℝ) / 4) hτt]
      have h5 : (t : ℝ) ^ 2 * (I : ℝ) ≤ 64 * S * (I : ℝ) := mul_le_mul_of_nonneg_right h4.le hI0
      have h6 : (t : ℝ) ^ 3 ≤ (t : ℝ) ^ 2 * (8 * (I : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_left hI' (sq_nonneg (t : ℝ))]
      nlinarith
  exact_mod_cast goal
theorem ceil_div_spec (a I : ℕ) (hI : 0 < I) :
    a ≤ ((a + (I - 1)) / I) * I ∧ ((a + (I - 1)) / I) * I < a + I := by
  have h1 := Nat.div_add_mod (a + (I - 1)) I
  have h2 := Nat.mod_lt (a + (I - 1)) hI
  rw [Nat.mul_comm] at h1
  constructor <;> omega
theorem two_circles_abstract [DecidableEq ι] (B : Finset ι) (r : ι → ℕ → ℕ) (δ m : ℕ)
    (hm : 2 ≤ m) (hI : B.card ≤ 8 * (m - 1)) (hδ : m - 1 < 2 * δ)
    (hr : ∀ q ∈ B, ∀ i < m, r q i < δ)
    (hV : ∀ q ∈ B, ∑ i ∈ range (m - 1), ((r q (i + 1) : ℤ) - (r q i : ℤ)).natAbs ≤ 3 * (δ - 1))
    (hJ : ∀ i < m - 2 + 1, ∀ q ∈ B, ∀ q' ∈ B,
      (∀ l < 2, r q (i + l) = r q' (i + l)) → q = q')
    (hC : ∀ i < m - 2 + 1, ∀ j < m - 2 + 1, i ≠ j → ∀ S : Finset (ι × ι), S ⊆ B ×ˢ B →
      (∀ p ∈ S, ∀ l < 2, r p.1 (i + l) = r p.2 (j + l)) → S.card ≤ 4) :
    B.card ^ 3 < 96 ^ 2 * δ ^ 2 := by
  have hIpos : 0 < m - 2 + 1 := by omega
  obtain ⟨hK1, hK2⟩ := ceil_div_spec (6 * δ) (m - 2 + 1) hIpos
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = (6 * δ + (m - 2 + 1 - 1)) / (m - 2 + 1) := ⟨_, rfl⟩
  rw [← hKdef] at hK1 hK2
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · rw [h0] at hK1; omega
    · exact h0
  have hlem := counting_lemma B r δ m 2 3 4 K (le_refl 2) hm hKpos (by omega) hr
    (fun q hq => (hV q hq).trans (Nat.mul_le_mul_left 3 (Nat.sub_le δ 1))) hJ hC
  have hIeq : m - 2 + 1 = m - 1 := by omega
  rw [hIeq] at hlem hK2
  have h := two_circles_arith B.card (m - 1) δ K hI hδ hK2 hlem
  norm_num at h ⊢
  exact h
end Counting
noncomputable def lengths (A B : Finset ℂ) : Finset ℝ := (A ×ˢ B).image fun p => dist p.1 p.2
def sqd (p q : ℂ) : ℝ := (p.re - q.re)^2 + (p.im - q.im)^2
def crs (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re
noncomputable def rk (Δ : Finset ℝ) (x : ℝ) : ℕ := (Δ.filter (fun y => y < x)).card
theorem dist_sq (a b : ℂ) : dist a b ^ 2 = sqd a b := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, sqd]
  ring
theorem rk_lt_card (Δ : Finset ℝ) (x : ℝ) (hx : x ∈ Δ) : rk Δ x < Δ.card := by
  unfold rk
  refine card_lt_card ((Finset.ssubset_iff_of_subset (filter_subset _ _)).2
    ⟨x, hx, fun h => lt_irrefl x (mem_filter.1 h).2⟩)
theorem rk_mono (Δ : Finset ℝ) (x y : ℝ) (h : x ≤ y) : rk Δ x ≤ rk Δ y := by
  unfold rk
  refine card_le_card (fun z hz => ?_)
  obtain ⟨h1, h2⟩ := mem_filter.1 hz
  exact mem_filter.2 ⟨h1, lt_of_lt_of_le h2 h⟩
theorem rk_lt (Δ : Finset ℝ) (x y : ℝ) (hx : x ∈ Δ) (h : x < y) : rk Δ x < rk Δ y := by
  unfold rk
  refine card_lt_card ((Finset.ssubset_iff_of_subset ?_).2
    ⟨x, mem_filter.2 ⟨hx, h⟩, fun hx' => lt_irrefl x (mem_filter.1 hx').2⟩)
  intro z hz
  obtain ⟨h1, h2⟩ := mem_filter.1 hz
  exact mem_filter.2 ⟨h1, h2.trans h⟩
theorem rk_inj (Δ : Finset ℝ) (x y : ℝ) (hx : x ∈ Δ) (hy : y ∈ Δ) (h : rk Δ x = rk Δ y) :
    x = y := by
  rcases lt_trichotomy x y with h' | h' | h'
  · exact absurd h (rk_lt Δ x y hx h').ne
  · exact h'
  · exact absurd h (rk_lt Δ y x hy h').ne'
theorem var_bound (f : ℕ → ℤ) (n : ℕ)
    (hq : ∀ i j k, i < j → j < k → k ≤ n → min (f i) (f k) ≤ f j) (M : ℤ)
    (hM : ∀ i ≤ n, f i ≤ M) :
    (∑ i ∈ range n, |f (i + 1) - f i|) + f 0 + f n ≤ 2 * M := by
  induction n generalizing M with
  | zero =>
    have := hM 0 le_rfl
    simp only [range_zero, sum_empty, zero_add]
    linarith
  | succ n ih =>
    have hq' : ∀ i j k, i < j → j < k → k ≤ n → min (f i) (f k) ≤ f j :=
      fun i j k hij hjk hk => hq i j k hij hjk (by omega)
    rw [sum_range_succ]
    rcases le_or_gt (f (n + 1)) (f n) with h | h
    · have h1 := ih hq' M (fun i hi => hM i (by omega))
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hmax : ∀ i ≤ n, f i ≤ f n := by
        intro i hi
        rcases Nat.lt_or_eq_of_le hi with hlt | rfl
        · have h2 := hq i n (n + 1) hlt (by omega) le_rfl
          rcases min_le_iff.1 h2 with h' | h'
          · exact h'
          · linarith
        · exact le_rfl
      have h1 := ih hq' (f n) hmax
      rw [abs_of_pos (by linarith)]
      have h3 := hM (n + 1) le_rfl
      linarith
theorem exists_sorted_enum (A : Finset ℂ) (τ : ℂ → ℝ) (hinj : Set.InjOn τ (A : Set ℂ)) :
    ∃ a : ℕ → ℂ, (∀ i < A.card, a i ∈ A) ∧
      (∀ i j, i < j → j < A.card → τ (a i) < τ (a j)) := by
  classical
  have hX : (A.image τ).card = A.card := card_image_of_injOn hinj
  have hmem : ∀ i : Fin A.card, ∃ a ∈ A, τ a = (A.image τ).orderEmbOfFin hX i := fun i =>
    mem_image.1 ((A.image τ).orderEmbOfFin_mem hX i)
  choose g hgA hgτ using hmem
  refine ⟨fun i => if h : i < A.card then g ⟨i, h⟩ else 0, ?_, ?_⟩
  · intro i hi
    simp only [dif_pos hi]
    exact hgA _
  · intro i j hij hj
    have hi : i < A.card := lt_trans hij hj
    simp only [dif_pos hi, dif_pos hj]
    rw [hgτ, hgτ]
    exact ((A.image τ).orderEmbOfFin hX).strictMono (Fin.mk_lt_mk.2 hij)
theorem eq_of_two_sqd (a a' p q q' : ℂ) (hnc : crs (a - p) (a' - p) ≠ 0)
    (hT : sqd q p = sqd q' p) (h1 : sqd a q = sqd a q') (h2 : sqd a' q = sqd a' q') :
    q = q' := by
  simp only [sqd, crs, Complex.sub_re, Complex.sub_im] at hnc hT h1 h2
  have e1 : (a.re - p.re) * (q.re - q'.re) + (a.im - p.im) * (q.im - q'.im) = 0 := by
    linear_combination (-1/2) * h1 + (1/2) * hT
  have e2 : (a'.re - p.re) * (q.re - q'.re) + (a'.im - p.im) * (q.im - q'.im) = 0 := by
    linear_combination (-1/2) * h2 + (1/2) * hT
  have r1 : ((a.re - p.re) * (a'.im - p.im) - (a.im - p.im) * (a'.re - p.re))
      * (q.re - q'.re) = 0 := by
    linear_combination (a'.im - p.im) * e1 - (a.im - p.im) * e2
  have r2 : ((a.re - p.re) * (a'.im - p.im) - (a.im - p.im) * (a'.re - p.re))
      * (q.im - q'.im) = 0 := by
    linear_combination (a.re - p.re) * e2 - (a'.re - p.re) * e1
  have hre : q.re - q'.re = 0 := by
    rcases mul_eq_zero.1 r1 with h | h
    · exact absurd h hnc
    · exact h
  have him : q.im - q'.im = 0 := by
    rcases mul_eq_zero.1 r2 with h | h
    · exact absurd h hnc
    · exact h
  exact Complex.ext (by linarith) (by linarith)
theorem eq_of_same_side (a a' o q : ℂ) (hq : q ≠ o) (h1 : sqd a o = sqd a' o)
    (h2 : sqd a q = sqd a' q) (hs : 0 ≤ crs (q - o) (a - o) * crs (q - o) (a' - o)) :
    a = a' := by
  simp only [sqd, crs, Complex.sub_re, Complex.sub_im] at h1 h2 hs
  have e1 : (a.re - a'.re) * (q.re - o.re) + (a.im - a'.im) * (q.im - o.im) = 0 := by
    linear_combination (1/2) * h1 - (1/2) * h2
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (q.re - o.re) * (a.im - o.im) - (q.im - o.im) * (a.re - o.re) :=
    ⟨_, rfl⟩
  obtain ⟨Y', hY'⟩ : ∃ Y' : ℝ,
      Y' = (q.re - o.re) * (a'.im - o.im) - (q.im - o.im) * (a'.re - o.re) := ⟨_, rfl⟩
  rw [← hY, ← hY'] at hs
  have e2 : (Y - Y') * (Y + Y') = 0 := by
    rw [hY, hY']
    linear_combination ((q.re - o.re) ^ 2 + (q.im - o.im) ^ 2) * h1
      - ((a.re - o.re) * (q.re - o.re) + (a.im - o.im) * (q.im - o.im)
        + ((a'.re - o.re) * (q.re - o.re) + (a'.im - o.im) * (q.im - o.im))) * e1
  have e3 : Y = Y' := by
    rcases mul_eq_zero.1 e2 with h | h
    · linarith
    · have hYY : Y' = -Y := by linarith
      rw [hYY] at hs
      have h0 : Y ^ 2 ≤ 0 := by nlinarith
      have h00 : Y = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h0 (sq_nonneg Y))
      linarith
  rw [hY, hY'] at e3
  have hc : (q.re - o.re) ^ 2 + (q.im - o.im) ^ 2 ≠ 0 := by
    intro h
    apply hq
    have h1' : q.re - o.re = 0 := by nlinarith [sq_nonneg (q.re - o.re), sq_nonneg (q.im - o.im)]
    have h2' : q.im - o.im = 0 := by nlinarith [sq_nonneg (q.re - o.re), sq_nonneg (q.im - o.im)]
    exact Complex.ext (by linarith) (by linarith)
  have r1 : ((q.re - o.re) ^ 2 + (q.im - o.im) ^ 2) * (a.re - a'.re) = 0 := by
    linear_combination (q.re - o.re) * e1 - (q.im - o.im) * e3
  have r2 : ((q.re - o.re) ^ 2 + (q.im - o.im) ^ 2) * (a.im - a'.im) = 0 := by
    linear_combination (q.im - o.im) * e1 + (q.re - o.re) * e3
  have hre : a.re - a'.re = 0 := by
    rcases mul_eq_zero.1 r1 with h | h
    · exact absurd h hc
    · exact h
  have him : a.im - a'.im = 0 := by
    rcases mul_eq_zero.1 r2 with h | h
    · exact absurd h hc
    · exact h
  exact Complex.ext (by linarith) (by linarith)
theorem three_reals (x y z : ℝ) : 0 ≤ x * y ∨ 0 ≤ x * z ∨ 0 ≤ y * z := by
  by_contra h
  simp only [not_or, not_le] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h4 := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h1 h2) h3
  nlinarith [sq_nonneg (x * y * z)]
theorem card_le_two_mul_image (A' : Finset ℂ) (o q : ℂ) (hq : q ≠ o)
    (hA : ∀ a ∈ A', ∀ a' ∈ A', sqd a o = sqd a' o) :
    A'.card ≤ 2 * (A'.image (fun a => sqd a q)).card := by
  classical
  refine card_le_mul_card_image A' 2 (fun y _ => ?_)
  by_contra hcon
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.1 (lt_of_not_ge hcon)
  obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
  obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
  obtain ⟨hc1, hc2⟩ := mem_filter.1 hc
  rcases three_reals (crs (q - o) (a - o)) (crs (q - o) (b - o)) (crs (q - o) (c - o))
    with h | h | h
  · exact hab (eq_of_same_side a b o q hq (hA a ha1 b hb1) (ha2.trans hb2.symm) h)
  · exact hac (eq_of_same_side a c o q hq (hA a ha1 c hc1) (ha2.trans hc2.symm) h)
  · exact hbc (eq_of_same_side b c o q hq (hA b hb1 c hc1) (hb2.trans hc2.symm) h)
def dot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im
theorem class_real (x y x' y' c₁ c₂ : ℝ) (hw : (x - x') ^ 2 + (y - y') ^ 2 ≠ 0)
    (h1 : (x + c₁) ^ 2 + (y + c₂) ^ 2 = (x' + c₁) ^ 2 + (y' + c₂) ^ 2)
    (hX : x * y' - y * x' = 0) :
    (x ^ 2 + y ^ 2) * (x' ^ 2 + y' ^ 2)
      = (c₁ ^ 2 + c₂ ^ 2 - ((x + c₁) ^ 2 + (y + c₂) ^ 2)) ^ 2 := by
  have hg : (x * x' + y * y' - (c₁ ^ 2 + c₂ ^ 2 - ((x + c₁) ^ 2 + (y + c₂) ^ 2)))
      * ((x - x') ^ 2 + (y - y') ^ 2) = 0 := by
    linear_combination (x * (x - x') + y * (y - y')) * h1
      + (2 * (x * y' - y * x') - 2 * (c₁ * (y - y') - c₂ * (x - x'))) * hX
  have hg' : x * x' + y * y' = c₁ ^ 2 + c₂ ^ 2 - ((x + c₁) ^ 2 + (y + c₂) ^ 2) := by
    rcases mul_eq_zero.1 hg with h | h
    · linarith
    · exact absurd h hw
  have hL : (x ^ 2 + y ^ 2) * (x' ^ 2 + y' ^ 2)
      = (x * x' + y * y') ^ 2 + (x * y' - y * x') ^ 2 := by ring
  rw [hL, hX, hg']
  ring
theorem crs_ne_zero_of_class (a a' o p : ℂ) (haa : a ≠ a') (h1 : sqd a o = sqd a' o)
    (hτ : 0 < (sqd a p - |sqd p o - sqd a o|) * (sqd a' p - |sqd p o - sqd a o|)) :
    crs (a - p) (a' - p) ≠ 0 := by
  intro hX
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : ℝ, θ₀ = sqd p o - sqd a o := ⟨_, rfl⟩
  rw [← hθ₀] at hτ
  have hN : 0 ≤ sqd a p := by unfold sqd; positivity
  have hN' : 0 ≤ sqd a' p := by unfold sqd; positivity
  have hw : (a.re - p.re - (a'.re - p.re)) ^ 2 + (a.im - p.im - (a'.im - p.im)) ^ 2 ≠ 0 := by
    intro h
    apply haa
    have h1' : a.re - p.re - (a'.re - p.re) = 0 := by
      nlinarith [sq_nonneg (a.re - p.re - (a'.re - p.re)), sq_nonneg (a.im - p.im - (a'.im - p.im))]
    have h2' : a.im - p.im - (a'.im - p.im) = 0 := by
      nlinarith [sq_nonneg (a.re - p.re - (a'.re - p.re)), sq_nonneg (a.im - p.im - (a'.im - p.im))]
    exact Complex.ext (by linarith) (by linarith)
  have key : sqd a p * sqd a' p = θ₀ ^ 2 := by
    simp only [sqd, crs, Complex.sub_re, Complex.sub_im] at h1 hX hθ₀ ⊢
    have h := class_real (a.re - p.re) (a.im - p.im) (a'.re - p.re) (a'.im - p.im)
      (p.re - o.re) (p.im - o.im) hw (by linear_combination h1) hX
    rw [hθ₀]
    linear_combination h
  have hθ : |θ₀| ^ 2 = θ₀ ^ 2 := sq_abs θ₀
  have hθ0 : 0 ≤ |θ₀| := abs_nonneg _
  have h2 : 0 < |θ₀| * (2 * |θ₀| - sqd a p - sqd a' p) := by nlinarith
  have h3 : 0 < 2 * |θ₀| - sqd a p - sqd a' p := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos hθ0 (le_of_not_gt hc)
    linarith
  have h4 : (sqd a p + sqd a' p) ^ 2 < (2 * |θ₀|) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
  nlinarith [sq_nonneg (sqd a p - sqd a' p)]
theorem concave_key (X₁ X₂ X₃ Y₁ Y₂ Y₃ ρ : ℝ) (h₁ : X₁ ^ 2 + Y₁ ^ 2 = ρ) (h₂ : X₂ ^ 2 + Y₂ ^ 2 = ρ)
    (h₃ : X₃ ^ 2 + Y₃ ^ 2 = ρ) (h12 : X₂ < X₁) (h23 : X₃ < X₂) (hY₂ : 0 ≤ Y₂) :
    (X₂ - X₃) * Y₁ + (X₁ - X₂) * Y₃ ≤ (X₁ - X₃) * Y₂ := by
  have key : ((X₁ - X₃) * Y₂) ^ 2 - ((X₂ - X₃) * Y₁ + (X₁ - X₂) * Y₃) ^ 2
      = (X₂ - X₃) * (X₁ - X₂) * ((X₁ - X₃) ^ 2 + (Y₁ - Y₃) ^ 2) := by
    linear_combination (X₁ - X₃) ^ 2 * h₂ - (X₂ - X₃) * (X₁ - X₃) * h₁
      - (X₁ - X₂) * (X₁ - X₃) * h₃
  by_contra hcon
  have hcon' := lt_of_not_ge hcon
  have hL : 0 ≤ (X₁ - X₃) * Y₂ := mul_nonneg (by linarith) hY₂
  have hsq : ((X₁ - X₃) * Y₂) ^ 2 < ((X₂ - X₃) * Y₁ + (X₁ - X₂) * Y₃) ^ 2 :=
    pow_lt_pow_left₀ hcon' hL (by norm_num)
  have hpos : 0 ≤ (X₂ - X₃) * (X₁ - X₂) * ((X₁ - X₃) ^ 2 + (Y₁ - Y₃) ^ 2) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  linarith
theorem tri (X₁ X₂ X₃ Y₁ Y₂ Y₃ ρ α β : ℝ) (h₁ : X₁ ^ 2 + Y₁ ^ 2 = ρ) (h₂ : X₂ ^ 2 + Y₂ ^ 2 = ρ)
    (h₃ : X₃ ^ 2 + Y₃ ^ 2 = ρ) (h12 : X₂ < X₁) (h23 : X₃ < X₂) (hY₂ : 0 ≤ Y₂) (hβ : 0 ≤ β) :
    min (α * X₁ + β * Y₁) (α * X₃ + β * Y₃) ≤ α * X₂ + β * Y₂ := by
  have hW := concave_key X₁ X₂ X₃ Y₁ Y₂ Y₃ ρ h₁ h₂ h₃ h12 h23 hY₂
  by_contra hcon
  obtain ⟨c1, c3⟩ := lt_min_iff.1 (lt_of_not_ge hcon)
  nlinarith [mul_pos (sub_pos.2 h23) (sub_pos.2 c1), mul_pos (sub_pos.2 h12) (sub_pos.2 c3),
    mul_nonneg hβ (sub_nonneg.2 hW)]
theorem sqd_p_eq (a o p : ℂ) : sqd a p = sqd a o - 2 * dot (a - o) (p - o) + sqd p o := by
  simp only [sqd, dot, Complex.sub_re, Complex.sub_im]
  ring
theorem dot_crs_sq (a o p : ℂ) :
    dot (a - o) (p - o) ^ 2 + crs (p - o) (a - o) ^ 2 = sqd a o * sqd p o := by
  simp only [sqd, dot, crs, Complex.sub_re, Complex.sub_im]
  ring
theorem sqd_q_eq (a o p q : ℂ) : sqd p o * sqd a q = (sqd a o + sqd q o) * sqd p o
    - 2 * (dot (q - o) (p - o) * dot (a - o) (p - o)
      + crs (p - o) (q - o) * crs (p - o) (a - o)) := by
  simp only [sqd, dot, crs, Complex.sub_re, Complex.sub_im]
  ring
theorem sqd_pos (o p : ℂ) (hop : o ≠ p) : 0 < sqd p o := by
  have h0 : 0 ≤ sqd p o := by unfold sqd; positivity
  refine lt_of_le_of_ne h0 (fun h => hop ?_)
  unfold sqd at h
  have h1' : p.re - o.re = 0 := by nlinarith [sq_nonneg (p.re - o.re), sq_nonneg (p.im - o.im)]
  have h2' : p.im - o.im = 0 := by nlinarith [sq_nonneg (p.re - o.re), sq_nonneg (p.im - o.im)]
  exact Complex.ext (by linarith) (by linarith)
theorem quasi_of_arc (a₁ a₂ a₃ o p q : ℂ) (s s' : ℝ) (hs : s = 1 ∨ s = -1)
    (hop : o ≠ p) (h12 : sqd a₁ o = sqd a₂ o) (h23 : sqd a₂ o = sqd a₃ o)
    (hN12 : sqd a₁ p < sqd a₂ p) (hN23 : sqd a₂ p < sqd a₃ p)
    (hY₂ : 0 ≤ s * crs (p - o) (a₂ - o)) (hβ : 0 ≤ s' * crs (p - o) (q - o)) :
    s * s' * sqd a₂ q ≤ max (s * s' * sqd a₁ q) (s * s' * sqd a₃ q) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hd := sqd_pos o p hop
  have hX12 : dot (a₂ - o) (p - o) < dot (a₁ - o) (p - o) := by
    have e1 := sqd_p_eq a₁ o p
    have e2 := sqd_p_eq a₂ o p
    linarith
  have hX23 : dot (a₃ - o) (p - o) < dot (a₂ - o) (p - o) := by
    have e2 := sqd_p_eq a₂ o p
    have e3 := sqd_p_eq a₃ o p
    linarith
  have c1 : dot (a₁ - o) (p - o) ^ 2 + (s * crs (p - o) (a₁ - o)) ^ 2 = sqd a₁ o * sqd p o := by
    linear_combination dot_crs_sq a₁ o p + crs (p - o) (a₁ - o) ^ 2 * hs2
  have c2 : dot (a₂ - o) (p - o) ^ 2 + (s * crs (p - o) (a₂ - o)) ^ 2 = sqd a₁ o * sqd p o := by
    linear_combination dot_crs_sq a₂ o p + crs (p - o) (a₂ - o) ^ 2 * hs2 - sqd p o * h12
  have c3 : dot (a₃ - o) (p - o) ^ 2 + (s * crs (p - o) (a₃ - o)) ^ 2 = sqd a₁ o * sqd p o := by
    linear_combination dot_crs_sq a₃ o p + crs (p - o) (a₃ - o) ^ 2 * hs2 - sqd p o * h12
      - sqd p o * h23
  have ht := tri (dot (a₁ - o) (p - o)) (dot (a₂ - o) (p - o)) (dot (a₃ - o) (p - o))
    (s * crs (p - o) (a₁ - o)) (s * crs (p - o) (a₂ - o)) (s * crs (p - o) (a₃ - o))
    (sqd a₁ o * sqd p o) (s * s' * dot (q - o) (p - o)) (s' * crs (p - o) (q - o))
    c1 c2 c3 hX12 hX23 hY₂ hβ
  have e1 : sqd p o * (s * s' * sqd a₁ q) = s * s' * ((sqd a₁ o + sqd q o) * sqd p o)
      - 2 * (s * s' * dot (q - o) (p - o) * dot (a₁ - o) (p - o)
        + s' * crs (p - o) (q - o) * (s * crs (p - o) (a₁ - o))) := by
    linear_combination (s * s') * sqd_q_eq a₁ o p q
  have e2 : sqd p o * (s * s' * sqd a₂ q) = s * s' * ((sqd a₁ o + sqd q o) * sqd p o)
      - 2 * (s * s' * dot (q - o) (p - o) * dot (a₂ - o) (p - o)
        + s' * crs (p - o) (q - o) * (s * crs (p - o) (a₂ - o))) := by
    linear_combination (s * s') * sqd_q_eq a₂ o p q - (s * s' * sqd p o) * h12
  have e3 : sqd p o * (s * s' * sqd a₃ q) = s * s' * ((sqd a₁ o + sqd q o) * sqd p o)
      - 2 * (s * s' * dot (q - o) (p - o) * dot (a₃ - o) (p - o)
        + s' * crs (p - o) (q - o) * (s * crs (p - o) (a₃ - o))) := by
    linear_combination (s * s') * sqd_q_eq a₃ o p q - (s * s' * sqd p o) * h12
      - (s * s' * sqd p o) * h23
  rcases min_le_iff.1 ht with h | h
  · refine le_max_of_le_left (le_of_mul_le_mul_left ?_ hd)
    rw [e1, e2]
    linarith
  · refine le_max_of_le_right (le_of_mul_le_mul_left ?_ hd)
    rw [e3, e2]
    linarith
theorem quartic_zero (c₀ c₁ c₂ c₃ c₄ : ℂ) (Z : Finset ℂ)
    (hZ : ∀ z ∈ Z, c₄ * z^4 + c₃ * z^3 + c₂ * z^2 + c₁ * z + c₀ = 0) (hcard : 4 < Z.card) :
    c₄ = 0 ∧ c₃ = 0 ∧ c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  obtain ⟨P, hP⟩ : ∃ P : Polynomial ℂ, P = Polynomial.C c₄ * Polynomial.X ^ 4
      + Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2
      + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ := ⟨_, rfl⟩
  have hdeg : P.natDegree ≤ 4 := by
    rw [hP]
    compute_degree
  have hP0 : P = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P Z (fun z hz => ?_)
      (lt_of_le_of_lt hdeg hcard)
    rw [hP]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact hZ z hz
  have h4 : P.coeff 4 = c₄ := by
    rw [hP]
    simp
  have h3 : P.coeff 3 = c₃ := by
    rw [hP]
    simp
  have h2 : P.coeff 2 = c₂ := by
    rw [hP]
    simp
  have h1 : P.coeff 1 = c₁ := by
    rw [hP]
    simp [Polynomial.coeff_C]
  have h0 : P.coeff 0 = c₀ := by
    rw [hP]
    simp [Polynomial.coeff_X, Polynomial.coeff_C]
  rw [hP0, Polynomial.coeff_zero] at h4 h3 h2 h1 h0
  exact ⟨h4.symm, h3.symm, h2.symm, h1.symm, h0.symm⟩
theorem sqd_eq (x y : ℂ) : ((sqd x y : ℝ) : ℂ) = (x - y) * conj (x - y) := by
  rw [Complex.mul_conj]
  congr 1
  simp only [sqd, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring
theorem conj_cross (x y : ℂ) :
    y * conj x - x * conj y = ((2 * crs x y : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [crs] <;> ring
noncomputable def cD (β₁ β₂ : ℂ) : ℂ := β₂ * conj β₁ - β₁ * conj β₂
noncomputable def cL (α₁ α₂ β₁ β₂ : ℂ) : ℂ := β₂ * conj α₁ - β₁ * conj α₂
noncomputable def cM (α₁ α₂ β₁ β₂ : ℂ) : ℂ := β₂ * α₁ - β₁ * α₂
noncomputable def cV (α₁ α₂ β₁ β₂ : ℂ) : ℂ :=
  β₂ * (β₁ * conj β₁ - α₁ * conj α₁) - β₁ * (β₂ * conj β₂ - α₂ * conj α₂)
theorem pair_K (α₁ α₂ β₁ β₂ u u' t : ℂ) (H1 : u * conj u = t) (H2 : u' * conj u' = t)
    (H3 : (α₁ - u) * conj (α₁ - u) = (β₁ - u') * conj (β₁ - u'))
    (H4 : (α₂ - u) * conj (α₂ - u) = (β₂ - u') * conj (β₂ - u')) :
    cD β₁ β₂ * u' = cL α₁ α₂ β₁ β₂ * u + cM α₁ α₂ β₁ β₂ * conj u + cV α₁ α₂ β₁ β₂ := by
  simp only [map_sub] at H3 H4
  unfold cD cL cM cV
  linear_combination β₂ * (H3 - H1 + H2) - β₁ * (H4 - H1 + H2)
theorem pair_poly (α₁ α₂ β₁ β₂ u u' t : ℂ) (H1 : u * conj u = t) (H2 : u' * conj u' = t)
    (H3 : (α₁ - u) * conj (α₁ - u) = (β₁ - u') * conj (β₁ - u'))
    (H4 : (α₂ - u) * conj (α₂ - u) = (β₂ - u') * conj (β₂ - u')) :
    (cL α₁ α₂ β₁ β₂ * conj (cM α₁ α₂ β₁ β₂)) * u ^ 4
    + (cL α₁ α₂ β₁ β₂ * conj (cV α₁ α₂ β₁ β₂) + cV α₁ α₂ β₁ β₂ * conj (cM α₁ α₂ β₁ β₂)) * u ^ 3
    + (cL α₁ α₂ β₁ β₂ * conj (cL α₁ α₂ β₁ β₂) * t + cV α₁ α₂ β₁ β₂ * conj (cV α₁ α₂ β₁ β₂)
        + cM α₁ α₂ β₁ β₂ * conj (cM α₁ α₂ β₁ β₂) * t - cD β₁ β₂ * conj (cD β₁ β₂) * t) * u ^ 2
    + (cV α₁ α₂ β₁ β₂ * conj (cL α₁ α₂ β₁ β₂) * t
        + cM α₁ α₂ β₁ β₂ * t * conj (cV α₁ α₂ β₁ β₂)) * u
    + cM α₁ α₂ β₁ β₂ * conj (cL α₁ α₂ β₁ β₂) * t ^ 2 = 0 := by
  have K := pair_K α₁ α₂ β₁ β₂ u u' t H1 H2 H3 H4
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = cD β₁ β₂ := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℂ, L = cL α₁ α₂ β₁ β₂ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℂ, M = cM α₁ α₂ β₁ β₂ := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℂ, V = cV α₁ α₂ β₁ β₂ := ⟨_, rfl⟩
  rw [← hD, ← hL, ← hM, ← hV] at K
  rw [← hD, ← hL, ← hM, ← hV]
  have K' : conj D * conj u' = conj L * conj u + conj M * u + conj V := by
    have := congrArg conj K
    simpa [map_add, map_mul, Complex.conj_conj] using this
  have e1 : L * u ^ 2 + V * u + M * t = u * (D * u') := by
    rw [K]
    linear_combination (-M) * H1
  have e2 : conj M * u ^ 2 + conj V * u + conj L * t = u * (conj D * conj u') := by
    rw [K']
    linear_combination (-conj L) * H1
  calc (L * conj M) * u ^ 4 + (L * conj V + V * conj M) * u ^ 3
        + (L * conj L * t + V * conj V + M * conj M * t - D * conj D * t) * u ^ 2
        + (V * conj L * t + M * t * conj V) * u + M * conj L * t ^ 2
      = (L * u ^ 2 + V * u + M * t) * (conj M * u ^ 2 + conj V * u + conj L * t)
        - D * conj D * t * u ^ 2 := by ring
    _ = 0 := by
        rw [e1, e2]
        linear_combination (D * conj D * u ^ 2) * H2
theorem coincidences_le_four (a₁ a₂ b₁ b₂ p : ℂ) (τ : ℝ)
    (hnc₁ : crs (a₁ - p) (a₂ - p) ≠ 0) (hnc₂ : crs (b₁ - p) (b₂ - p) ≠ 0)
    (hne : sqd a₁ p ≠ sqd b₁ p) (S : Finset (ℂ × ℂ))
    (hS : ∀ x ∈ S, sqd x.1 p = τ ∧ sqd x.2 p = τ ∧ sqd a₁ x.1 = sqd b₁ x.2 ∧
      sqd a₂ x.1 = sqd b₂ x.2) :
    S.card ≤ 4 := by
  classical
  by_contra hcon
  have hcon' : 4 < S.card := lt_of_not_ge hcon
  have hH : ∀ x ∈ S,
      (x.1 - p) * conj (x.1 - p) = (τ : ℂ) ∧ (x.2 - p) * conj (x.2 - p) = (τ : ℂ) ∧
      ((a₁ - p) - (x.1 - p)) * conj ((a₁ - p) - (x.1 - p))
        = ((b₁ - p) - (x.2 - p)) * conj ((b₁ - p) - (x.2 - p)) ∧
      ((a₂ - p) - (x.1 - p)) * conj ((a₂ - p) - (x.1 - p))
        = ((b₂ - p) - (x.2 - p)) * conj ((b₂ - p) - (x.2 - p)) := by
    intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := hS x hx
    refine ⟨by rw [← sqd_eq, h1], by rw [← sqd_eq, h2], ?_, ?_⟩
    · have e1 : a₁ - p - (x.1 - p) = a₁ - x.1 := by ring
      have e2 : b₁ - p - (x.2 - p) = b₁ - x.2 := by ring
      rw [e1, e2, ← sqd_eq, ← sqd_eq, h3]
    · have e1 : a₂ - p - (x.1 - p) = a₂ - x.1 := by ring
      have e2 : b₂ - p - (x.2 - p) = b₂ - x.2 := by ring
      rw [e1, e2, ← sqd_eq, ← sqd_eq, h4]
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = cD (b₁ - p) (b₂ - p) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℂ, L = cL (a₁ - p) (a₂ - p) (b₁ - p) (b₂ - p) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℂ, M = cM (a₁ - p) (a₂ - p) (b₁ - p) (b₂ - p) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℂ, V = cV (a₁ - p) (a₂ - p) (b₁ - p) (b₂ - p) := ⟨_, rfl⟩
  have hD0 : D ≠ 0 := by
    rw [hD]
    unfold cD
    rw [conj_cross]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_ne_zero two_ne_zero hnc₂)) Complex.I_ne_zero
  have hK : ∀ x ∈ S, D * (x.2 - p) = L * (x.1 - p) + M * conj (x.1 - p) + V := by
    intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := hH x hx
    rw [hD, hL, hM, hV]
    exact pair_K _ _ _ _ _ _ _ h1 h2 h3 h4
  have hinj : Set.InjOn (fun x : ℂ × ℂ => x.1 - p) (S : Set (ℂ × ℂ)) := by
    intro x hx y hy hxy
    have hx' := mem_coe.1 hx
    have hy' := mem_coe.1 hy
    have hxy' : x.1 - p = y.1 - p := hxy
    have h1 : x.1 = y.1 := by linear_combination hxy'
    have kx := hK x hx'
    have ky := hK y hy'
    rw [hxy'] at kx
    have h3 : x.2 - p = y.2 - p := mul_left_cancel₀ hD0 (kx.trans ky.symm)
    exact Prod.ext h1 (by linear_combination h3)
  have hcardZ : (S.image (fun x : ℂ × ℂ => x.1 - p)).card = S.card := card_image_of_injOn hinj
  have hq := quartic_zero (M * conj L * (τ : ℂ) ^ 2)
    (V * conj L * (τ : ℂ) + M * (τ : ℂ) * conj V)
    (L * conj L * (τ : ℂ) + V * conj V + M * conj M * (τ : ℂ) - D * conj D * (τ : ℂ))
    (L * conj V + V * conj M) (L * conj M) (S.image (fun x : ℂ × ℂ => x.1 - p))
    (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      obtain ⟨h1, h2, h3, h4⟩ := hH x hx
      rw [hD, hL, hM, hV]
      exact pair_poly _ _ _ _ _ _ _ h1 h2 h3 h4)
    (by rw [hcardZ]; exact hcon')
  obtain ⟨h4, h3, -, -, -⟩ := hq
  have hLM : L * conj L - M * conj M
      = D * ((a₁ - p) * conj (a₂ - p) - (a₂ - p) * conj (a₁ - p)) := by
    rw [hD, hL, hM]
    unfold cL cM cD
    simp only [map_sub, map_mul, Complex.conj_conj]
    ring
  have hLM' : L * conj L - M * conj M ≠ 0 := by
    rw [hLM]
    refine mul_ne_zero hD0 ?_
    rw [conj_cross (a₂ - p) (a₁ - p)]
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_ne_zero two_ne_zero ?_)) Complex.I_ne_zero
    intro h
    apply hnc₁
    unfold crs at h ⊢
    linarith
  have hV0 : V = 0 := by
    rcases mul_eq_zero.1 h4 with hL0 | hM0
    · rw [hL0, zero_mul, zero_add] at h3
      rcases mul_eq_zero.1 h3 with h | h
      · exact h
      · exfalso
        apply hLM'
        have hM0 : M = 0 := by
          have := congrArg conj h
          simpa using this
        rw [hL0, hM0]
        simp
    · have hM0' : M = 0 := by
        have := congrArg conj hM0
        simpa using this
      rw [hM0, mul_zero, add_zero] at h3
      rcases mul_eq_zero.1 h3 with h | h
      · exfalso
        apply hLM'
        rw [h, hM0']
        simp
      · have := congrArg conj h
        simpa using this
  have hk1 : (b₁ - p) * conj (b₁ - p) - (a₁ - p) * conj (a₁ - p)
      = ((sqd b₁ p - sqd a₁ p : ℝ) : ℂ) := by
    push_cast
    rw [sqd_eq, sqd_eq]
  have hk2 : (b₂ - p) * conj (b₂ - p) - (a₂ - p) * conj (a₂ - p)
      = ((sqd b₂ p - sqd a₂ p : ℝ) : ℂ) := by
    push_cast
    rw [sqd_eq, sqd_eq]
  have hV' : (b₂ - p) * ((sqd b₁ p - sqd a₁ p : ℝ) : ℂ)
      - (b₁ - p) * ((sqd b₂ p - sqd a₂ p : ℝ) : ℂ) = 0 := by
    rw [← hk1, ← hk2, ← hV0, hV]
    rfl
  have hre := congrArg Complex.re hV'
  have him := congrArg Complex.im hV'
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, Complex.zero_im, mul_zero, sub_zero] at hre him
  have hfin : (sqd b₁ p - sqd a₁ p) * crs (b₁ - p) (b₂ - p) = 0 := by
    simp only [crs, Complex.sub_re, Complex.sub_im]
    linear_combination (b₁.re - p.re) * him - (b₁.im - p.im) * hre
  rcases mul_eq_zero.1 hfin with h | h
  · exact hne (by linarith)
  · exact hnc₂ h
theorem arc_bound (A' B : Finset ℂ) (o p : ℂ) (ρ τ : ℝ) (hop : o ≠ p)
    (hA : ∀ a ∈ A', sqd a o = ρ) (hB : ∀ b ∈ B, sqd b p = τ)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (hside : ∀ a ∈ A', 0 ≤ s * crs (p - o) (a - o))
    (hnc : ∀ a ∈ A', ∀ a' ∈ A', a ≠ a' → crs (a - p) (a' - p) ≠ 0)
    (hm : 2 ≤ A'.card) (hcard : B.card ≤ 8 * (A'.card - 1)) (hB2 : 2 ≤ B.card)
    (Δ : Finset ℝ) (hΔ : ∀ a ∈ A', ∀ b ∈ B, sqd a b ∈ Δ) :
    B.card ^ 3 < 96 ^ 2 * Δ.card ^ 2 := by
  classical
  have hinj : Set.InjOn (fun a => sqd a p) (A' : Set ℂ) := by
    intro a ha a' ha' h
    have ha := mem_coe.1 ha
    have ha' := mem_coe.1 ha'
    refine eq_of_same_side a a' o p (Ne.symm hop) ((hA a ha).trans (hA a' ha').symm) h ?_
    have h1 := hside a ha
    have h2 := hside a' ha'
    have h3 := mul_nonneg h1 h2
    rcases hs with rfl | rfl <;> nlinarith
  obtain ⟨a, haA, hlt⟩ := exists_sorted_enum A' (fun a => sqd a p) hinj
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = A'.card := ⟨_, rfl⟩
  rw [← hmdef] at haA hlt hm hcard
  obtain ⟨q₀, hq₀B, hq₀⟩ : ∃ q ∈ B, q ≠ o := Finset.exists_mem_ne (by omega) o
  have hδ : m - 1 < 2 * Δ.card := by
    have h9 := card_le_two_mul_image A' o q₀ hq₀
      (fun a ha a' ha' => (hA a ha).trans (hA a' ha').symm)
    have h10 : (A'.image (fun a => sqd a q₀)).card ≤ Δ.card := by
      refine card_le_card ?_
      intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
      exact hΔ a ha q₀ hq₀B
    omega
  have hne : ∀ i, i + 1 < m → a i ≠ a (i + 1) := by
    intro i hi e
    have := hlt i (i + 1) (by omega) hi
    rw [e] at this
    exact lt_irrefl _ this
  have hr : ∀ q ∈ B, ∀ i < m, rk Δ (sqd (a i) q) < Δ.card :=
    fun q hq i hi => rk_lt_card Δ _ (hΔ (a i) (haA i hi) q hq)
  refine two_circles_abstract B (fun q i => rk Δ (sqd (a i) q)) Δ.card m hm hcard hδ hr ?_ ?_ ?_
  ·
    intro q hq
    obtain ⟨s', hs', hβ⟩ : ∃ s' : ℝ, (s' = 1 ∨ s' = -1) ∧ 0 ≤ s' * crs (p - o) (q - o) := by
      rcases le_total 0 (crs (p - o) (q - o)) with h | h
      · exact ⟨1, Or.inl rfl, by linarith⟩
      · exact ⟨-1, Or.inr rfl, by linarith⟩
    have htri : ∀ i j k, i < j → j < k → k < m →
        s * s' * sqd (a j) q ≤ max (s * s' * sqd (a i) q) (s * s' * sqd (a k) q) := by
      intro i j k hij hjk hk
      exact quasi_of_arc (a i) (a j) (a k) o p q s s' hs hop
        ((hA _ (haA i (by omega))).trans (hA _ (haA j (by omega))).symm)
        ((hA _ (haA j (by omega))).trans (hA _ (haA k hk)).symm)
        (hlt i j hij (by omega)) (hlt j k hjk hk)
        (hside _ (haA j (by omega))) hβ
    have hss : s * s' = 1 ∨ s * s' = -1 := by
      rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> norm_num
    obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, g = fun i => rk Δ (sqd (a i) q) := ⟨_, rfl⟩
    have hgi : ∀ i, rk Δ (sqd (a i) q) = g i := fun i => by rw [hg]
    simp only [hgi]
    have hgle : ∀ i < m, g i < Δ.card := fun i hi => by rw [← hgi]; exact hr q hq i hi
    have hcast : ((∑ i ∈ range (m - 1), ((g (i + 1) : ℤ) - (g i : ℤ)).natAbs : ℕ) : ℤ)
        = ∑ i ∈ range (m - 1), |(g (i + 1) : ℤ) - (g i : ℤ)| := by
      push_cast
      rfl
    have h0 := hgle 0 (by omega)
    have hl := hgle (m - 1) (by omega)
    rcases hss with h1 | h1
    ·
      have hqv : ∀ i j k, i < j → j < k → k ≤ m - 1 →
          min (-(g i : ℤ)) (-(g k : ℤ)) ≤ -(g j : ℤ) := by
        intro i j k hij hjk hk
        have h := htri i j k hij hjk (by omega)
        rw [h1] at h
        simp only [one_mul] at h
        rcases le_max_iff.1 h with h' | h'
        · have := rk_mono Δ _ _ h'
          rw [hgi, hgi] at this
          exact min_le_of_left_le (by omega)
        · have := rk_mono Δ _ _ h'
          rw [hgi, hgi] at this
          exact min_le_of_right_le (by omega)
      have hv := var_bound (fun i => -(g i : ℤ)) (m - 1) hqv 0 (fun i _ => by simp)
      have habs : ∀ i, |(-(g (i + 1) : ℤ)) - (-(g i : ℤ))| = |(g (i + 1) : ℤ) - (g i : ℤ)| := by
        intro i
        rw [← abs_neg]
        congr 1
        ring
      simp only [habs] at hv
      rw [← hcast] at hv
      omega
    ·
      have hqv : ∀ i j k, i < j → j < k → k ≤ m - 1 →
          min (g i : ℤ) (g k : ℤ) ≤ (g j : ℤ) := by
        intro i j k hij hjk hk
        have h := htri i j k hij hjk (by omega)
        rw [h1] at h
        rcases le_max_iff.1 h with h' | h'
        · have h'' : sqd (a i) q ≤ sqd (a j) q := by linarith
          have := rk_mono Δ _ _ h''
          rw [hgi, hgi] at this
          exact min_le_of_left_le (by omega)
        · have h'' : sqd (a k) q ≤ sqd (a j) q := by linarith
          have := rk_mono Δ _ _ h''
          rw [hgi, hgi] at this
          exact min_le_of_right_le (by omega)
      have hv := var_bound (fun i => (g i : ℤ)) (m - 1) hqv ((Δ.card : ℤ) - 1)
        (fun i hi => by have := hgle i (by omega); omega)
      rw [← hcast] at hv
      omega
  ·
    intro i hi q hq q' hq' h
    have h0 := h 0 (by norm_num)
    have h1 := h 1 (by norm_num)
    simp only [add_zero] at h0
    have e0 : sqd (a i) q = sqd (a i) q' :=
      rk_inj Δ _ _ (hΔ _ (haA i (by omega)) q hq) (hΔ _ (haA i (by omega)) q' hq') h0
    have e1 : sqd (a (i + 1)) q = sqd (a (i + 1)) q' :=
      rk_inj Δ _ _ (hΔ _ (haA (i + 1) (by omega)) q hq) (hΔ _ (haA (i + 1) (by omega)) q' hq') h1
    exact eq_of_two_sqd (a i) (a (i + 1)) p q q'
      (hnc _ (haA i (by omega)) _ (haA (i + 1) (by omega)) (hne i (by omega)))
      ((hB q hq).trans (hB q' hq').symm) e0 e1
  ·
    intro i hi j hj hij S hS h
    have hN : sqd (a i) p ≠ sqd (a j) p := by
      rcases Nat.lt_or_gt_of_ne hij with h' | h'
      · exact (hlt i j h' (by omega)).ne
      · exact (hlt j i h' (by omega)).ne'
    refine coincidences_le_four (a i) (a (i + 1)) (a j) (a (j + 1)) p τ
      (hnc _ (haA i (by omega)) _ (haA (i + 1) (by omega)) (hne i (by omega)))
      (hnc _ (haA j (by omega)) _ (haA (j + 1) (by omega)) (hne j (by omega))) hN S ?_
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_product.1 (hS hx)
    have h0 := h x hx 0 (by norm_num)
    have h1 := h x hx 1 (by norm_num)
    simp only [add_zero] at h0
    exact ⟨hB _ hx1, hB _ hx2,
      rk_inj Δ _ _ (hΔ _ (haA i (by omega)) _ hx1) (hΔ _ (haA j (by omega)) _ hx2) h0,
      rk_inj Δ _ _ (hΔ _ (haA (i + 1) (by omega)) _ hx1) (hΔ _ (haA (j + 1) (by omega)) _ hx2) h1⟩
theorem two_circles_sq (A B : Finset ℂ) (o p : ℂ) (R T : ℝ) (hop : o ≠ p)
    (hcard : A.card = B.card) (hA : ∀ a ∈ A, dist a o = R)
    (hB : ∀ b ∈ B, dist b p = T) (ht : 16 ≤ A.card) :
    A.card ^ 3 < 96 ^ 2 * (lengths A B).card ^ 2 := by  classical
  have hA' : ∀ a ∈ A, sqd a o = R ^ 2 := fun a ha => by rw [← dist_sq, hA a ha]
  have hB' : ∀ b ∈ B, sqd b p = T ^ 2 := fun b hb => by rw [← dist_sq, hB b hb]
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : Finset ℝ, Δ = (lengths A B).image (fun x => x ^ 2) := ⟨_, rfl⟩
  have hΔcard : Δ.card ≤ (lengths A B).card := by rw [hΔdef]; exact card_image_le
  have hΔ : ∀ a ∈ A, ∀ b ∈ B, sqd a b ∈ Δ := by
    intro a ha b hb
    rw [hΔdef, ← dist_sq]
    refine mem_image_of_mem _ ?_
    unfold lengths
    exact mem_image.2 ⟨(a, b), mem_product.2 ⟨ha, hb⟩, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = |sqd p o - R ^ 2| := ⟨_, rfl⟩
  have key : ∀ A' : Finset ℂ, A' ⊆ A → ∀ s : ℝ, (s = 1 ∨ s = -1) →
      (∀ a ∈ A', 0 ≤ s * crs (p - o) (a - o)) →
      (∀ a ∈ A', ∀ a' ∈ A', 0 < (sqd a p - θ) * (sqd a' p - θ)) →
      A.card ≤ 4 * A'.card + 2 → A.card ^ 3 < 96 ^ 2 * (lengths A B).card ^ 2 := by
    intro A' hsub s hs hside hcls hbig
    have h := arc_bound A' B o p (R ^ 2) (T ^ 2) hop (fun a ha => hA' a (hsub ha)) hB' s hs hside
      ?_ (by omega) (by omega) (by omega) Δ (fun a ha b hb => hΔ a (hsub ha) b hb)
    · rw [hcard]
      exact lt_of_lt_of_le h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hΔcard 2))
    · intro a ha a' ha' hne
      refine crs_ne_zero_of_class a a' o p hne
        ((hA' a (hsub ha)).trans (hA' a' (hsub ha')).symm) ?_
      rw [hA' a (hsub ha), ← hθ]
      exact hcls a ha a' ha'
  obtain ⟨A1, hA1⟩ : ∃ A1 : Finset ℂ,
      A1 = A.filter (fun a => 0 ≤ crs (p - o) (a - o) ∧ θ < sqd a p) := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A2 : Finset ℂ,
      A2 = A.filter (fun a => 0 ≤ crs (p - o) (a - o) ∧ sqd a p < θ) := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ A3 : Finset ℂ,
      A3 = A.filter (fun a => crs (p - o) (a - o) < 0 ∧ θ < sqd a p) := ⟨_, rfl⟩
  obtain ⟨A4, hA4⟩ : ∃ A4 : Finset ℂ,
      A4 = A.filter (fun a => crs (p - o) (a - o) < 0 ∧ sqd a p < θ) := ⟨_, rfl⟩
  obtain ⟨E1, hE1⟩ : ∃ E1 : Finset ℂ,
      E1 = A.filter (fun a => 0 ≤ crs (p - o) (a - o) ∧ sqd a p = θ) := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E2 : Finset ℂ,
      E2 = A.filter (fun a => crs (p - o) (a - o) < 0 ∧ sqd a p = θ) := ⟨_, rfl⟩
  have hcover : A ⊆ A1 ∪ A2 ∪ A3 ∪ A4 ∪ E1 ∪ E2 := by
    intro a ha
    rw [hA1, hA2, hA3, hA4, hE1, hE2]
    simp only [mem_union, mem_filter]
    rcases lt_trichotomy (sqd a p) θ with h | h | h <;>
      rcases le_or_gt 0 (crs (p - o) (a - o)) with h' | h' <;> tauto
  have hE1c : E1.card ≤ 1 := by
    refine card_le_one.2 (fun a ha b hb => ?_)
    rw [hE1] at ha hb
    obtain ⟨haA, ha1, ha2⟩ := mem_filter.1 ha
    obtain ⟨hbA, hb1, hb2⟩ := mem_filter.1 hb
    exact eq_of_same_side a b o p (Ne.symm hop) ((hA' a haA).trans (hA' b hbA).symm)
      (ha2.trans hb2.symm) (mul_nonneg ha1 hb1)
  have hE2c : E2.card ≤ 1 := by
    refine card_le_one.2 (fun a ha b hb => ?_)
    rw [hE2] at ha hb
    obtain ⟨haA, ha1, ha2⟩ := mem_filter.1 ha
    obtain ⟨hbA, hb1, hb2⟩ := mem_filter.1 hb
    exact eq_of_same_side a b o p (Ne.symm hop) ((hA' a haA).trans (hA' b hbA).symm)
      (ha2.trans hb2.symm) (mul_pos_of_neg_of_neg ha1 hb1).le
  have hsum : A.card ≤ A1.card + A2.card + A3.card + A4.card + E1.card + E2.card := by
    refine (card_le_card hcover).trans ?_
    have u1 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4 ∪ E1) E2
    have u2 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4) E1
    have u3 := card_union_le (A1 ∪ A2 ∪ A3) A4
    have u4 := card_union_le (A1 ∪ A2) A3
    have u5 := card_union_le A1 A2
    omega
  by_cases c1 : A.card ≤ 4 * A1.card + 2
  · refine key A1 (by rw [hA1]; exact filter_subset _ _) 1 (Or.inl rfl) ?_ ?_ c1
    · intro a ha
      rw [hA1] at ha
      have := (mem_filter.1 ha).2.1
      linarith
    · intro a ha a' ha'
      rw [hA1] at ha ha'
      exact mul_pos (sub_pos.2 (mem_filter.1 ha).2.2) (sub_pos.2 (mem_filter.1 ha').2.2)
  by_cases c2 : A.card ≤ 4 * A2.card + 2
  · refine key A2 (by rw [hA2]; exact filter_subset _ _) 1 (Or.inl rfl) ?_ ?_ c2
    · intro a ha
      rw [hA2] at ha
      have := (mem_filter.1 ha).2.1
      linarith
    · intro a ha a' ha'
      rw [hA2] at ha ha'
      exact mul_pos_of_neg_of_neg (sub_neg.2 (mem_filter.1 ha).2.2)
        (sub_neg.2 (mem_filter.1 ha').2.2)
  by_cases c3 : A.card ≤ 4 * A3.card + 2
  · refine key A3 (by rw [hA3]; exact filter_subset _ _) (-1) (Or.inr rfl) ?_ ?_ c3
    · intro a ha
      rw [hA3] at ha
      have := (mem_filter.1 ha).2.1
      linarith
    · intro a ha a' ha'
      rw [hA3] at ha ha'
      exact mul_pos (sub_pos.2 (mem_filter.1 ha).2.2) (sub_pos.2 (mem_filter.1 ha').2.2)
  by_cases c4 : A.card ≤ 4 * A4.card + 2
  · refine key A4 (by rw [hA4]; exact filter_subset _ _) (-1) (Or.inr rfl) ?_ ?_ c4
    · intro a ha
      rw [hA4] at ha
      have := (mem_filter.1 ha).2.1
      linarith
    · intro a ha a' ha'
      rw [hA4] at ha ha'
      exact mul_pos_of_neg_of_neg (sub_neg.2 (mem_filter.1 ha).2.2)
        (sub_neg.2 (mem_filter.1 ha').2.2)
  exfalso
  omega
theorem final_arith (t l : ℕ) (h : t ^ 3 ≤ 96 ^ 2 * l ^ 2) : t ^ 4 ≤ 96 ^ 3 * l ^ 3 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  have h1 : (t ^ 3) ^ 3 ≤ (96 ^ 2 * l ^ 2) ^ 3 := Nat.pow_le_pow_left h 3
  have h2 : (t ^ 4) ^ 2 ≤ (t ^ 3) ^ 3 := by
    calc (t ^ 4) ^ 2 = t ^ 8 := by ring
      _ ≤ t ^ 9 := Nat.pow_le_pow_right ht (by norm_num)
      _ = (t ^ 3) ^ 3 := by ring
  have h3 : (t ^ 4) ^ 2 ≤ (96 ^ 3 * l ^ 3) ^ 2 := by
    calc (t ^ 4) ^ 2 ≤ (t ^ 3) ^ 3 := h2
      _ ≤ (96 ^ 2 * l ^ 2) ^ 3 := h1
      _ = (96 ^ 3 * l ^ 3) ^ 2 := by ring
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h3
theorem two_circles_sq_le (A B : Finset ℂ) (o p : ℂ) (R T : ℝ) (hop : o ≠ p)
    (hcard : A.card = B.card) (hA : ∀ a ∈ A, dist a o = R) (hB : ∀ b ∈ B, dist b p = T) :
    A.card ^ 3 ≤ 96 ^ 2 * (lengths A B).card ^ 2 := by
  rcases Nat.lt_or_ge A.card 16 with hsmall | hbig
  · rcases Nat.eq_zero_or_pos A.card with h0 | hpos
    · rw [h0]; simp
    · have hl : 1 ≤ (lengths A B).card := by
        have hA1 : A.Nonempty := card_pos.1 hpos
        have hB1 : B.Nonempty := card_pos.1 (hcard ▸ hpos)
        exact card_pos.2 ((hA1.product hB1).image _)
      calc A.card ^ 3 ≤ 15 ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ ≤ 96 ^ 2 * 1 := by norm_num
        _ ≤ 96 ^ 2 * (lengths A B).card ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hl)
  · exact (two_circles_sq A B o p R T hop hcard hA hB hbig).le
theorem two_circles_pow (A B : Finset ℂ) (o p : ℂ) (R T : ℝ) (hop : o ≠ p)
    (hcard : A.card = B.card) (hA : ∀ a ∈ A, dist a o = R) (hB : ∀ b ∈ B, dist b p = T) :
    A.card ^ 4 ≤ 96 ^ 3 * (lengths A B).card ^ 3 :=
  final_arith _ _ (two_circles_sq_le A B o p R T hop hcard hA hB)
theorem two_circles_pow_inst (inst : DecidableEq ℝ) (A B : Finset ℂ) (o p : ℂ) (R T : ℝ)
    (hop : o ≠ p) (hcard : A.card = B.card) (hA : ∀ a ∈ A, dist a o = R)
    (hB : ∀ b ∈ B, dist b p = T) :
    A.card ^ 4
      ≤ 96 ^ 3 * (@Finset.image _ _ inst (fun p : ℂ × ℂ => dist p.1 p.2) (A ×ˢ B)).card ^ 3 := by
  have h := two_circles_pow A B o p R T hop hcard hA hB
  unfold lengths at h
  convert h
end E41
end
section
open Finset
namespace E43
variable (f : Fin 6 → ℝ)
def sqd (p q : ℂ) : ℝ := (p.re - q.re)^2 + (p.im - q.im)^2
def cross (a b c : ℂ) : ℝ := (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)
def ev (p : ℂ) : ℝ := (f 0*p.re + f 1*p.im + f 3)*p.re + (f 2*p.im + f 4)*p.im + f 5
def Lin : Prop := ∃ x y c s : ℝ, (c ≠ 0 ∨ s ≠ 0) ∧ ∀ t : ℝ, ev f ⟨x + t*c, y + t*s⟩ = 0
def Cir : Prop := ∃ (o : ℂ) (r : ℝ), 0 < r ∧ ∀ p : ℂ, sqd p o = r → ev f p = 0
def gx (p : ℂ) : ℝ := 2*f 0*p.re + f 1*p.im + f 3
def gy (p : ℂ) : ℝ := f 1*p.re + 2*f 2*p.im + f 4
def gam (p : ℂ) : ℝ := gx f p^2 + gy f p^2
structure Aff where
  (a b c d u v : ℝ)
def Aff.app (T : Aff) (z : ℂ) : ℂ := ⟨T.a*z.re + T.b*z.im + T.u, T.c*z.re + T.d*z.im + T.v⟩
noncomputable def slope (p0 p : ℂ) : ℝ := (p.im - p0.im) / (p.re - p0.re)
noncomputable def rk (Δ : Finset ℝ) (x : ℝ) : ℕ := (Δ.filter (fun y => y < x)).card
theorem sqd_self (p : ℂ) : sqd p p = 0 := by
  simp [sqd]
theorem sqd_comm (p q : ℂ) : sqd p q = sqd q p := by
  simp only [sqd]
  ring
theorem sqd_eq_zero {p q : ℂ} (h : sqd p q = 0) : p = q := by
  simp only [sqd] at h
  have h1 : p.re - q.re = 0 := by
    nlinarith [sq_nonneg (p.re - q.re), sq_nonneg (p.im - q.im)]
  have h2 : p.im - q.im = 0 := by
    nlinarith [sq_nonneg (p.re - q.re), sq_nonneg (p.im - q.im)]
  apply Complex.ext
  · linarith
  · linarith
theorem sqd_eq_dist_sq (p q : ℂ) : sqd p q = dist p q ^ 2 := by
  rw [Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]
  rfl
theorem ne_coord {a b : ℂ} (h : a ≠ b) : b.re - a.re ≠ 0 ∨ b.im - a.im ≠ 0 := by
  by_contra h'
  rw [not_or, not_not, not_not] at h'
  exact h (Complex.ext (by linarith [h'.1]) (by linarith [h'.2]))
theorem taylor (p0 p : ℂ) :
    ev f p = ev f p0 + gx f p0 * (p.re - p0.re) + gy f p0 * (p.im - p0.im)
      + f 0 * (p.re - p0.re)^2 + f 1 * (p.re - p0.re) * (p.im - p0.im)
      + f 2 * (p.im - p0.im)^2 := by
  simp only [ev, gx, gy]
  ring
theorem line_of_dir (p0 : ℂ) (h0 : ev f p0 = 0) (c s : ℝ) (hcs : c ≠ 0 ∨ s ≠ 0)
    (hq : f 0*c^2 + f 1*c*s + f 2*s^2 = 0) (hl : gx f p0 * c + gy f p0 * s = 0) :
    Lin f := by
  refine ⟨p0.re, p0.im, c, s, hcs, fun t => ?_⟩
  rw [taylor f p0, h0]
  linear_combination t * hl + t^2 * hq
theorem lin_of_quadratic_part_zero (hA : f 0 = 0) (hB : f 1 = 0)
    (hC : f 2 = 0) (p0 : ℂ) (h0 : ev f p0 = 0) : Lin f := by
  by_cases hg : gx f p0 = 0 ∧ gy f p0 = 0
  · exact line_of_dir f p0 h0 1 0 (Or.inl one_ne_zero) (by rw [hA, hB, hC]; ring)
      (by rw [hg.1, hg.2]; ring)
  · apply line_of_dir f p0 h0 (-(gy f p0)) (gx f p0)
    · by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      exact hg ⟨hcon.2, by linarith [hcon.1]⟩
    · rw [hA, hB, hC]
      ring
    · ring
theorem coeff_eq (g : Fin 6 → ℝ) (lam : ℝ)
    (h : ∀ z : ℂ, ev g z = lam * ev f z) :
    g 0 = lam * f 0 ∧ g 1 = lam * f 1 ∧ g 2 = lam * f 2 ∧ g 3 = lam * f 3 ∧
      g 4 = lam * f 4 ∧ g 5 = lam * f 5 := by
  have e0 := h ⟨0, 0⟩
  have e1 := h ⟨1, 0⟩
  have e2 := h ⟨-1, 0⟩
  have e3 := h ⟨0, 1⟩
  have e4 := h ⟨0, -1⟩
  have e5 := h ⟨1, 1⟩
  simp only [ev] at e0 e1 e2 e3 e4 e5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
theorem lin_of_three_collinear (a b c : ℂ) (ha : ev f a = 0)
    (hb : ev f b = 0) (hc : ev f c = 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcol : cross a b c = 0) : Lin f := by
  have tb := taylor f a b
  have tc := taylor f a c
  rw [ha, hb] at tb
  rw [ha, hc] at tc
  have ht : ∃ t : ℝ, c.re - a.re = t * (b.re - a.re) ∧ c.im - a.im = t * (b.im - a.im) := by
    unfold cross at hcol
    by_cases hu : b.re - a.re = 0
    · have hv : b.im - a.im ≠ 0 := by
        intro hv
        exact hab (Complex.ext (by linarith) (by linarith))
      refine ⟨(c.im - a.im) / (b.im - a.im), ?_, ?_⟩
      · rw [hu, mul_zero]
        have h3 : (b.im - a.im) * (c.re - a.re) = 0 := by
          rw [hu] at hcol
          linarith
        exact (mul_eq_zero.mp h3).resolve_left hv
      · field_simp
    · refine ⟨(c.re - a.re) / (b.re - a.re), ?_, ?_⟩
      · field_simp
      · field_simp
        linarith
  obtain ⟨t, htu, htv⟩ := ht
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, zero_mul] at htu htv
    exact hac (Complex.ext (by linarith) (by linarith))
  have ht1 : t ≠ 1 := by
    intro h
    rw [h, one_mul] at htu htv
    exact hbc (Complex.ext (by linarith) (by linarith))
  rw [htu, htv] at tc
  have hκ : f 0 * (b.re - a.re)^2 + f 1 * (b.re - a.re) * (b.im - a.im)
      + f 2 * (b.im - a.im)^2 = 0 := by
    have h3 : t * (t - 1) * (f 0 * (b.re - a.re)^2 + f 1 * (b.re - a.re) * (b.im - a.im)
        + f 2 * (b.im - a.im)^2) = 0 := by
      linear_combination t * tb - tc
    rcases mul_eq_zero.mp h3 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h ht0
      · exact absurd (by linarith) ht1
    · exact h
  have hlam : gx f a * (b.re - a.re) + gy f a * (b.im - a.im) = 0 := by linarith
  exact line_of_dir f a ha _ _ (ne_coord hab) hκ hlam
theorem slope_eqn (p0 p : ℂ) (h0 : ev f p0 = 0) (hp : ev f p = 0)
    (hre : p.re ≠ p0.re) :
    (gx f p0 + gy f p0 * slope p0 p)
      + (p.re - p0.re) * (f 0 + f 1 * slope p0 p + f 2 * slope p0 p ^ 2) = 0 := by
  have hu : p.re - p0.re ≠ 0 := sub_ne_zero.mpr hre
  have hv : p.im - p0.im = slope p0 p * (p.re - p0.re) := by
    unfold slope
    field_simp
  have ht := taylor f p0 p
  rw [h0, hp, hv] at ht
  have key : (p.re - p0.re) * ((gx f p0 + gy f p0 * slope p0 p)
      + (p.re - p0.re) * (f 0 + f 1 * slope p0 p + f 2 * slope p0 p ^ 2)) = 0 := by
    linear_combination -ht
  exact (mul_eq_zero.mp key).resolve_left hu
theorem slope_inj (hL : ¬ Lin f) (p0 p p' : ℂ) (h0 : ev f p0 = 0)
    (hp : ev f p = 0) (hp' : ev f p' = 0) (hre : p.re ≠ p0.re) (hre' : p'.re ≠ p0.re)
    (hs : slope p0 p = slope p0 p') : p = p' := by
  have e := slope_eqn f p0 p h0 hp hre
  have e' := slope_eqn f p0 p' h0 hp' hre'
  rw [← hs] at e'
  by_cases hq : f 0 + f 1 * slope p0 p + f 2 * slope p0 p ^ 2 = 0
  · exfalso
    rw [hq, mul_zero, add_zero] at e
    exact hL (line_of_dir f p0 h0 1 (slope p0 p) (Or.inl one_ne_zero)
      (by linear_combination hq) (by linear_combination e))
  · have hu : p.re - p0.re = p'.re - p0.re := by
      have h3 : (p.re - p0.re - (p'.re - p0.re))
          * (f 0 + f 1 * slope p0 p + f 2 * slope p0 p ^ 2) = 0 := by
        linear_combination e - e'
      rcases mul_eq_zero.mp h3 with h | h
      · linarith
      · exact absurd h hq
    have hu0 : p.re - p0.re ≠ 0 := sub_ne_zero.mpr hre
    have hu0' : p'.re - p0.re ≠ 0 := sub_ne_zero.mpr hre'
    have hv : p.im - p0.im = slope p0 p * (p.re - p0.re) := by
      unfold slope
      field_simp
    have hv' : p'.im - p0.im = slope p0 p' * (p'.re - p0.re) := by
      unfold slope
      field_simp
    rw [← hs, ← hu] at hv'
    apply Complex.ext
    · linarith
    · linarith
def pc0 (A E g0 G1 a : ℝ) : ℝ := g0*A^2 - G1*E*A + a*E^2
def pc1 (A B E F g0 G1 G2 a b : ℝ) : ℝ :=
  2*g0*A*B - G1*(E*B + F*A) - G2*E*A + 2*a*E*F + b*E^2
def pc2 (A B C E F g0 G1 G2 a b c : ℝ) : ℝ :=
  g0*(B^2 + 2*A*C) - G1*(E*C + F*B) - G2*(E*B + F*A) + a*F^2 + 2*b*E*F + c*E^2
def pc3 (B C E F g0 G1 G2 b c : ℝ) : ℝ :=
  2*g0*B*C - G1*F*C - G2*(E*C + F*B) + b*F^2 + 2*c*E*F
def pc4 (C F g0 G2 c : ℝ) : ℝ := g0*C^2 - G2*F*C + c*F^2
noncomputable def paramPoly (A B C E F g0 G1 G2 a b c : ℝ) : Polynomial ℝ :=
  Polynomial.C (pc0 A E g0 G1 a)
    + Polynomial.C (pc1 A B E F g0 G1 G2 a b) * Polynomial.X
    + Polynomial.C (pc2 A B C E F g0 G1 G2 a b c) * Polynomial.X ^ 2
    + Polynomial.C (pc3 B C E F g0 G1 G2 b c) * Polynomial.X ^ 3
    + Polynomial.C (pc4 C F g0 G2 c) * Polynomial.X ^ 4
theorem paramPoly_natDegree (A B C E F g0 G1 G2 a b c : ℝ) :
    (paramPoly A B C E F g0 G1 G2 a b c).natDegree ≤ 4 := by
  unfold paramPoly
  compute_degree
theorem paramPoly_eval_coeff (A B C E F g0 G1 G2 a b c t : ℝ) :
    (paramPoly A B C E F g0 G1 G2 a b c).eval t
      = pc0 A E g0 G1 a + pc1 A B E F g0 G1 G2 a b * t
        + pc2 A B C E F g0 G1 G2 a b c * t ^ 2 + pc3 B C E F g0 G1 G2 b c * t ^ 3
        + pc4 C F g0 G2 c * t ^ 4 := by
  unfold paramPoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
theorem paramPoly_eval (A B C E F g0 G1 G2 a b c t : ℝ) :
    (paramPoly A B C E F g0 G1 G2 a b c).eval t
      = g0*(A + B*t + C*t^2)^2 - (G1 + G2*t)*(E + F*t)*(A + B*t + C*t^2)
        + (a + b*t + c*t^2)*(E + F*t)^2 := by
  rw [paramPoly_eval_coeff]
  simp only [pc0, pc1, pc2, pc3, pc4]
  ring
theorem param_alg (A B C E F g0 G1 G2 a b c : ℝ) (hEF : E ≠ 0 ∨ F ≠ 0)
    (hN : A*F^2 - B*E*F + C*E^2 ≠ 0)
    (H0 : pc0 A E g0 G1 a = 0) (H1 : pc1 A B E F g0 G1 G2 a b = 0)
    (H2 : pc2 A B C E F g0 G1 G2 a b c = 0) (H3 : pc3 B C E F g0 G1 G2 b c = 0)
    (H4 : pc4 C F g0 G2 c = 0) :
    g0 = 0 ∧ ∃ μ : ℝ, G1 = μ*E ∧ G2 = μ*F ∧ a = μ*A ∧ b = μ*B ∧ c = μ*C := by
  simp only [pc0] at H0
  simp only [pc1] at H1
  simp only [pc2] at H2
  simp only [pc3] at H3
  simp only [pc4] at H4
  have hN2 : g0 * (A*F^2 - B*E*F + C*E^2)^2 = 0 := by
    linear_combination F^4 * H0 - F^3*E * H1 + F^2*E^2 * H2 - F*E^3 * H3 + E^4 * H4
  have hg0 : g0 = 0 := by
    rcases mul_eq_zero.mp hN2 with h | h
    · exact h
    · exact absurd ((pow_eq_zero_iff two_ne_zero).mp h) hN
  have hr : (-G1*A + a*E = 0) ∧ (-G1*B - G2*A + a*F + b*E = 0)
      ∧ (-G1*C - G2*B + b*F + c*E = 0) ∧ (-G2*C + c*F = 0) := by
    by_cases hE : E = 0
    · have hF : F ≠ 0 := by
        rcases hEF with h | h
        · exact absurd hE h
        · exact h
      have r3 : -G2*C + c*F = 0 := by
        have h5 : F * (-G2*C + c*F) = 0 := by linear_combination H4 - C^2 * hg0
        exact (mul_eq_zero.mp h5).resolve_left hF
      have r2 : -G1*C - G2*B + b*F + c*E = 0 := by
        have h5 : F * (-G1*C - G2*B + b*F + c*E) = 0 := by
          linear_combination H3 - 2*B*C * hg0 - (-G2*C + c*F) * hE
        exact (mul_eq_zero.mp h5).resolve_left hF
      have r1 : -G1*B - G2*A + a*F + b*E = 0 := by
        have h5 : F * (-G1*B - G2*A + a*F + b*E) = 0 := by
          linear_combination H2 - (B^2 + 2*A*C) * hg0 - (-G1*C - G2*B + b*F + c*E) * hE
        exact (mul_eq_zero.mp h5).resolve_left hF
      have r0 : -G1*A + a*E = 0 := by
        have h5 : F * (-G1*A + a*E) = 0 := by
          linear_combination H1 - 2*A*B * hg0 - (-G1*B - G2*A + a*F + b*E) * hE
        exact (mul_eq_zero.mp h5).resolve_left hF
      exact ⟨r0, r1, r2, r3⟩
    · have r0 : -G1*A + a*E = 0 := by
        have h5 : E * (-G1*A + a*E) = 0 := by linear_combination H0 - A^2 * hg0
        exact (mul_eq_zero.mp h5).resolve_left hE
      have r1 : -G1*B - G2*A + a*F + b*E = 0 := by
        have h5 : E * (-G1*B - G2*A + a*F + b*E) = 0 := by
          linear_combination H1 - 2*A*B * hg0 - F * r0
        exact (mul_eq_zero.mp h5).resolve_left hE
      have r2 : -G1*C - G2*B + b*F + c*E = 0 := by
        have h5 : E * (-G1*C - G2*B + b*F + c*E) = 0 := by
          linear_combination H2 - (B^2 + 2*A*C) * hg0 - F * r1
        exact (mul_eq_zero.mp h5).resolve_left hE
      have r3 : -G2*C + c*F = 0 := by
        have h5 : E * (-G2*C + c*F) = 0 := by
          linear_combination H3 - 2*B*C * hg0 - F * r2
        exact (mul_eq_zero.mp h5).resolve_left hE
      exact ⟨r0, r1, r2, r3⟩
  obtain ⟨r0, r1, r2, r3⟩ := hr
  have hGF : G1*F - G2*E = 0 := by
    have h5 : (G1*F - G2*E) * (A*F^2 - B*E*F + C*E^2) = 0 := by
      linear_combination -F^3 * r0 + F^2*E * r1 - F*E^2 * r2 + E^3 * r3
    exact (mul_eq_zero.mp h5).resolve_right hN
  have hpos : E^2 + F^2 ≠ 0 := by
    rcases hEF with h | h
    · have h5 : 0 < E^2 := lt_of_le_of_ne (sq_nonneg E) (Ne.symm (pow_ne_zero 2 h))
      nlinarith [sq_nonneg F]
    · have h5 : 0 < F^2 := lt_of_le_of_ne (sq_nonneg F) (Ne.symm (pow_ne_zero 2 h))
      nlinarith [sq_nonneg E]
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ * (E^2 + F^2) = G1*E + G2*F :=
    ⟨(G1*E + G2*F) / (E^2 + F^2), by field_simp⟩
  have hG1 : G1 = μ*E := by
    have h5 : (G1 - μ*E) * (E^2 + F^2) = 0 := by linear_combination F * hGF - E * hμ
    have h6 := (mul_eq_zero.mp h5).resolve_right hpos
    linarith
  have hG2 : G2 = μ*F := by
    have h5 : (G2 - μ*F) * (E^2 + F^2) = 0 := by linear_combination -E * hGF - F * hμ
    have h6 := (mul_eq_zero.mp h5).resolve_right hpos
    linarith
  have d0 : E * (a - μ*A) = 0 := by linear_combination r0 + A * hG1
  have d1 : F * (a - μ*A) + E * (b - μ*B) = 0 := by linear_combination r1 + B * hG1 + A * hG2
  have d2 : F * (b - μ*B) + E * (c - μ*C) = 0 := by linear_combination r2 + C * hG1 + B * hG2
  have d3 : F * (c - μ*C) = 0 := by linear_combination r3 + C * hG2
  refine ⟨hg0, μ, hG1, hG2, ?_⟩
  by_cases hE : E = 0
  · have hF : F ≠ 0 := by
      rcases hEF with h | h
      · exact absurd hE h
      · exact h
    have x3 : c - μ*C = 0 := (mul_eq_zero.mp d3).resolve_left hF
    have x2 : b - μ*B = 0 := by
      have h5 : F * (b - μ*B) = 0 := by linear_combination d2 - E * x3
      exact (mul_eq_zero.mp h5).resolve_left hF
    have x1 : a - μ*A = 0 := by
      have h5 : F * (a - μ*A) = 0 := by linear_combination d1 - E * x2
      exact (mul_eq_zero.mp h5).resolve_left hF
    exact ⟨by linarith, by linarith, by linarith⟩
  · have x1 : a - μ*A = 0 := (mul_eq_zero.mp d0).resolve_left hE
    have x2 : b - μ*B = 0 := by
      have h5 : E * (b - μ*B) = 0 := by linear_combination d1 - F * x1
      exact (mul_eq_zero.mp h5).resolve_left hE
    have x3 : c - μ*C = 0 := by
      have h5 : E * (c - μ*C) = 0 := by linear_combination d2 - F * x2
      exact (mul_eq_zero.mp h5).resolve_left hE
    exact ⟨by linarith, by linarith, by linarith⟩
theorem param (hL : ¬ Lin f) (p0 p1 : ℂ) (h0 : ev f p0 = 0)
    (h1 : ev f p1 = 0) (h01 : p1 ≠ p0) (g : Fin 6 → ℝ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 4 ∧
      (∀ p : ℂ, ev f p = 0 → p.re ≠ p0.re →
        ∃ ω : ℝ, 0 < ω ∧ P.eval (slope p0 p) = ω * ev g p) ∧
      (P = 0 → ∃ μ : ℝ, ∀ z : ℂ, ev g z = μ * ev f z) := by
  refine ⟨paramPoly (f 0) (f 1) (f 2) (gx f p0) (gy f p0) (ev g p0) (gx g p0) (gy g p0)
    (g 0) (g 1) (g 2), paramPoly_natDegree _ _ _ _ _ _ _ _ _ _ _, ?_, ?_⟩
  · intro p hp hre
    have hu : p.re - p0.re ≠ 0 := sub_ne_zero.mpr hre
    have hv : p.im - p0.im = slope p0 p * (p.re - p0.re) := by
      unfold slope
      field_simp
    have e := slope_eqn f p0 p h0 hp hre
    have hq : f 0 + f 1 * slope p0 p + f 2 * slope p0 p ^ 2 ≠ 0 := by
      intro hq
      rw [hq, mul_zero, add_zero] at e
      exact hL (line_of_dir f p0 h0 1 (slope p0 p) (Or.inl one_ne_zero)
        (by linear_combination hq) (by linear_combination e))
    refine ⟨(f 0 + f 1 * slope p0 p + f 2 * slope p0 p ^ 2) ^ 2,
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hq)), ?_⟩
    rw [paramPoly_eval, taylor g p0 p, hv]
    linear_combination (-(gx g p0 + gy g p0 * slope p0 p)
        * (f 0 + f 1 * slope p0 p + f 2 * slope p0 p ^ 2)
      + (g 0 + g 1 * slope p0 p + g 2 * slope p0 p ^ 2)
        * ((gx f p0 + gy f p0 * slope p0 p)
          - (p.re - p0.re) * (f 0 + f 1 * slope p0 p + f 2 * slope p0 p ^ 2))) * e
  · intro hP
    have hev : ∀ t : ℝ, (paramPoly (f 0) (f 1) (f 2) (gx f p0) (gy f p0) (ev g p0) (gx g p0)
        (gy g p0) (g 0) (g 1) (g 2)).eval t = 0 := by
      intro t
      rw [hP, Polynomial.eval_zero]
    have e0 := hev 0
    have e1 := hev 1
    have e2 := hev (-1)
    have e3 := hev 2
    have e4 := hev (-2)
    rw [paramPoly_eval_coeff] at e0 e1 e2 e3 e4
    have H0 : pc0 (f 0) (gx f p0) (ev g p0) (gx g p0) (g 0) = 0 := by linarith
    have H1 : pc1 (f 0) (f 1) (gx f p0) (gy f p0) (ev g p0) (gx g p0) (gy g p0)
        (g 0) (g 1) = 0 := by linarith
    have H2 : pc2 (f 0) (f 1) (f 2) (gx f p0) (gy f p0) (ev g p0) (gx g p0) (gy g p0)
        (g 0) (g 1) (g 2) = 0 := by linarith
    have H3 : pc3 (f 1) (f 2) (gx f p0) (gy f p0) (ev g p0) (gx g p0) (gy g p0)
        (g 1) (g 2) = 0 := by linarith
    have H4 : pc4 (f 2) (gy f p0) (ev g p0) (gy g p0) (g 2) = 0 := by linarith
    have hEF : gx f p0 ≠ 0 ∨ gy f p0 ≠ 0 := by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      obtain ⟨hE, hF⟩ := hcon
      have t1 := taylor f p0 p1
      rw [h0, h1, hE, hF] at t1
      exact hL (line_of_dir f p0 h0 _ _ (ne_coord (Ne.symm h01)) (by linear_combination -t1)
        (by rw [hE, hF]; ring))
    have hN : f 0 * (gy f p0)^2 - f 1 * gx f p0 * gy f p0 + f 2 * (gx f p0)^2 ≠ 0 := by
      intro hN
      apply hL
      apply line_of_dir f p0 h0 (-(gy f p0)) (gx f p0)
      · rcases hEF with h | h
        · exact Or.inr h
        · exact Or.inl (neg_ne_zero.mpr h)
      · linear_combination hN
      · ring
    obtain ⟨hg0, μ, hG1, hG2, ha, hb, hc⟩ := param_alg (f 0) (f 1) (f 2) (gx f p0) (gy f p0)
      (ev g p0) (gx g p0) (gy g p0) (g 0) (g 1) (g 2) hEF hN H0 H1 H2 H3 H4
    refine ⟨μ, fun z => ?_⟩
    rw [taylor g p0 z, taylor f p0 z, h0]
    linear_combination hg0 + (z.re - p0.re) * hG1 + (z.im - p0.im) * hG2
      + (z.re - p0.re)^2 * ha + (z.re - p0.re)*(z.im - p0.im) * hb + (z.im - p0.im)^2 * hc
theorem circle_not_multiple (hC : ¬ Cir f) (p0 p1 : ℂ) (h0 : ev f p0 = 0)
    (h1 : ev f p1 = 0) (h01 : p1 ≠ p0) (q : ℂ) (y μ : ℝ)
    (h : ∀ z : ℂ, sqd z q - y = μ * ev f z) : False := by
  have e0 : sqd p0 q = y := by
    have h5 := h p0
    rw [h0, mul_zero] at h5
    linarith
  have e1 : sqd p1 q = y := by
    have h5 := h p1
    rw [h1, mul_zero] at h5
    linarith
  have hy : 0 < y := by
    rcases lt_or_ge 0 y with hpos | hle
    · exact hpos
    · exfalso
      have n0 : 0 ≤ sqd p0 q := by
        unfold sqd
        positivity
      have n1 : 0 ≤ sqd p1 q := by
        unfold sqd
        positivity
      have z0 : p0 = q := sqd_eq_zero (by linarith)
      have z1 : p1 = q := sqd_eq_zero (by linarith)
      exact h01 (z1.trans z0.symm)
  have hμ : μ ≠ 0 := by
    intro hμ
    have h5 := h q
    rw [hμ, zero_mul, sqd_self] at h5
    linarith
  refine hC ⟨q, y, hy, fun p hp => ?_⟩
  have h5 := h p
  rw [hp, sub_self] at h5
  exact (mul_eq_zero.mp h5.symm).resolve_left hμ
theorem rk_lt_of_lt (Δ : Finset ℝ) (x y : ℝ) (hx : x ∈ Δ) (hxy : x < y) : rk Δ x < rk Δ y := by
  unfold rk
  apply Finset.card_lt_card
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, lt_trans hz.2 hxy⟩
  · intro h
    have h5 : x ∈ Δ.filter (fun y => y < x) := h (Finset.mem_filter.mpr ⟨hx, hxy⟩)
    rw [Finset.mem_filter] at h5
    exact lt_irrefl _ h5.2
theorem rk_lt_card (Δ : Finset ℝ) (x : ℝ) (hx : x ∈ Δ) : rk Δ x < Δ.card := by
  unfold rk
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro h
  have h5 := h hx
  rw [Finset.mem_filter] at h5
  exact lt_irrefl _ h5.2
theorem rk_inj (Δ : Finset ℝ) (x y : ℝ) (hx : x ∈ Δ) (hy : y ∈ Δ) (h : rk Δ x = rk Δ y) :
    x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · have h5 := rk_lt_of_lt Δ x y hx hlt
    omega
  · exact heq
  · have h5 := rk_lt_of_lt Δ y x hy hgt
    omega
def circQ (q : ℂ) (y : ℝ) : Fin 6 → ℝ := ![1, 0, 1, -2*q.re, -2*q.im, q.re^2 + q.im^2 - y]
theorem circQ_ev (q : ℂ) (y : ℝ) (z : ℂ) : ev (circQ q y) z = sqd z q - y := by
  simp only [circQ, ev, sqd, Matrix.cons_val]
  ring
def gamQ (c : ℝ) : Fin 6 → ℝ :=
  ![4*f 0^2 + f 1^2, 4*f 0*f 1 + 4*f 1*f 2, f 1^2 + 4*f 2^2,
    4*f 0*f 3 + 2*f 1*f 4, 2*f 1*f 3 + 4*f 2*f 4, f 3^2 + f 4^2 - c]
theorem gamQ_ev (c : ℝ) (z : ℂ) : ev (gamQ f c) z = gam f z - c := by
  simp only [gamQ, ev, gam, gx, gy, Matrix.cons_val]
  ring
def comp (T : Aff) : Fin 6 → ℝ :=
  ![f 0*T.a^2 + f 1*T.a*T.c + f 2*T.c^2,
    2*f 0*T.a*T.b + f 1*(T.a*T.d + T.b*T.c) + 2*f 2*T.c*T.d,
    f 0*T.b^2 + f 1*T.b*T.d + f 2*T.d^2,
    2*f 0*T.a*T.u + f 1*(T.a*T.v + T.c*T.u) + 2*f 2*T.c*T.v + f 3*T.a + f 4*T.c,
    2*f 0*T.b*T.u + f 1*(T.b*T.v + T.d*T.u) + 2*f 2*T.d*T.v + f 3*T.b + f 4*T.d,
    f 0*T.u^2 + f 1*T.u*T.v + f 2*T.v^2 + f 3*T.u + f 4*T.v + f 5]
theorem comp_ev (T : Aff) (z : ℂ) : ev (comp f T) z = ev f (T.app z) := by
  simp only [comp, ev, Aff.app, Matrix.cons_val]
  ring
def psiQ (T : Aff) (b c : ℂ) : Fin 6 → ℝ :=
  ![1 - T.a^2 - T.c^2, -2*(T.a*T.b + T.c*T.d), 1 - T.b^2 - T.d^2,
    -2*b.re - 2*T.a*(T.u - c.re) - 2*T.c*(T.v - c.im),
    -2*b.im - 2*T.b*(T.u - c.re) - 2*T.d*(T.v - c.im),
    b.re^2 + b.im^2 - (T.u - c.re)^2 - (T.v - c.im)^2]
theorem psiQ_ev (T : Aff) (b c z : ℂ) : ev (psiQ T b c) z = sqd z b - sqd (T.app z) c := by
  simp only [psiQ, ev, sqd, Aff.app, Matrix.cons_val]
  ring
theorem eq_of_sqd_eq_three (b0 b1 b2 q q' : ℂ) (hb : cross b0 b1 b2 ≠ 0)
    (h0 : sqd q b0 = sqd q' b0) (h1 : sqd q b1 = sqd q' b1) (h2 : sqd q b2 = sqd q' b2) :
    q = q' := by
  simp only [sqd] at h0 h1 h2
  unfold cross at hb
  have e1 : (q.re - q'.re) * (b1.re - b0.re) + (q.im - q'.im) * (b1.im - b0.im) = 0 := by
    linear_combination (-1/2 : ℝ) * (h1 - h0)
  have e2 : (q.re - q'.re) * (b2.re - b0.re) + (q.im - q'.im) * (b2.im - b0.im) = 0 := by
    linear_combination (-1/2 : ℝ) * (h2 - h0)
  have hx : (q.re - q'.re)
      * ((b1.re - b0.re) * (b2.im - b0.im) - (b1.im - b0.im) * (b2.re - b0.re)) = 0 := by
    linear_combination (b2.im - b0.im) * e1 - (b1.im - b0.im) * e2
  have hy : (q.im - q'.im)
      * ((b1.re - b0.re) * (b2.im - b0.im) - (b1.im - b0.im) * (b2.re - b0.re)) = 0 := by
    linear_combination (b1.re - b0.re) * e2 - (b2.re - b0.re) * e1
  apply Complex.ext
  · have h5 := (mul_eq_zero.mp hx).resolve_right hb
    linarith
  · have h5 := (mul_eq_zero.mp hy).resolve_right hb
    linarith
theorem window_aff (b0 b1 b2 c0 c1 c2 : ℂ) (hc : cross c0 c1 c2 ≠ 0) :
    ∃ T : Aff,
      (∀ z : ℂ, sqd z b1 - sqd (T.app z) c1 = sqd z b0 - sqd (T.app z) c0) ∧
      (∀ z : ℂ, sqd z b2 - sqd (T.app z) c2 = sqd z b0 - sqd (T.app z) c0) ∧
      (∀ q q' : ℂ, sqd q b0 = sqd q' c0 → sqd q b1 = sqd q' c1 → sqd q b2 = sqd q' c2 →
        q' = T.app q) := by
  unfold cross at hc
  obtain ⟨κ1, hκ1⟩ : ∃ κ1 : ℝ, κ1 = (c1.re^2 + c1.im^2 - c0.re^2 - c0.im^2 - b1.re^2 - b1.im^2
      + b0.re^2 + b0.im^2) / 2 := ⟨_, rfl⟩
  obtain ⟨κ2, hκ2⟩ : ∃ κ2 : ℝ, κ2 = (c2.re^2 + c2.im^2 - c0.re^2 - c0.im^2 - b2.re^2 - b2.im^2
      + b0.re^2 + b0.im^2) / 2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ,
      d = (c1.re - c0.re) * (c2.im - c0.im) - (c1.im - c0.im) * (c2.re - c0.re) := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by
    rw [hd]
    exact hc
  obtain ⟨T, hTa, hTb, hTc, hTd, hTu, hTv⟩ : ∃ T : Aff,
      T.a * d = (b1.re - b0.re) * (c2.im - c0.im) - (b2.re - b0.re) * (c1.im - c0.im) ∧
      T.b * d = (b1.im - b0.im) * (c2.im - c0.im) - (b2.im - b0.im) * (c1.im - c0.im) ∧
      T.c * d = (c1.re - c0.re) * (b2.re - b0.re) - (c2.re - c0.re) * (b1.re - b0.re) ∧
      T.d * d = (c1.re - c0.re) * (b2.im - b0.im) - (c2.re - c0.re) * (b1.im - b0.im) ∧
      T.u * d = κ1 * (c2.im - c0.im) - κ2 * (c1.im - c0.im) ∧
      T.v * d = (c1.re - c0.re) * κ2 - (c2.re - c0.re) * κ1 :=
    ⟨⟨((b1.re - b0.re) * (c2.im - c0.im) - (b2.re - b0.re) * (c1.im - c0.im)) / d,
      ((b1.im - b0.im) * (c2.im - c0.im) - (b2.im - b0.im) * (c1.im - c0.im)) / d,
      ((c1.re - c0.re) * (b2.re - b0.re) - (c2.re - c0.re) * (b1.re - b0.re)) / d,
      ((c1.re - c0.re) * (b2.im - b0.im) - (c2.re - c0.re) * (b1.im - b0.im)) / d,
      (κ1 * (c2.im - c0.im) - κ2 * (c1.im - c0.im)) / d,
      ((c1.re - c0.re) * κ2 - (c2.re - c0.re) * κ1) / d⟩,
      div_mul_cancel₀ _ hd0, div_mul_cancel₀ _ hd0, div_mul_cancel₀ _ hd0,
      div_mul_cancel₀ _ hd0, div_mul_cancel₀ _ hd0, div_mul_cancel₀ _ hd0⟩
  have key1 : ∀ z : ℂ, (T.app z).re * (c1.re - c0.re) + (T.app z).im * (c1.im - c0.im)
      = z.re * (b1.re - b0.re) + z.im * (b1.im - b0.im) + κ1 := by
    intro z
    simp only [Aff.app]
    have h5 : ((T.a * z.re + T.b * z.im + T.u) * (c1.re - c0.re)
        + (T.c * z.re + T.d * z.im + T.v) * (c1.im - c0.im)
        - (z.re * (b1.re - b0.re) + z.im * (b1.im - b0.im) + κ1)) * d = 0 := by
      linear_combination z.re * (c1.re - c0.re) * hTa + z.im * (c1.re - c0.re) * hTb
        + (c1.re - c0.re) * hTu + z.re * (c1.im - c0.im) * hTc + z.im * (c1.im - c0.im) * hTd
        + (c1.im - c0.im) * hTv
        - (z.re * (b1.re - b0.re) + z.im * (b1.im - b0.im) + κ1) * hd
    have h6 := (mul_eq_zero.mp h5).resolve_right hd0
    linear_combination h6
  have key2 : ∀ z : ℂ, (T.app z).re * (c2.re - c0.re) + (T.app z).im * (c2.im - c0.im)
      = z.re * (b2.re - b0.re) + z.im * (b2.im - b0.im) + κ2 := by
    intro z
    simp only [Aff.app]
    have h5 : ((T.a * z.re + T.b * z.im + T.u) * (c2.re - c0.re)
        + (T.c * z.re + T.d * z.im + T.v) * (c2.im - c0.im)
        - (z.re * (b2.re - b0.re) + z.im * (b2.im - b0.im) + κ2)) * d = 0 := by
      linear_combination z.re * (c2.re - c0.re) * hTa + z.im * (c2.re - c0.re) * hTb
        + (c2.re - c0.re) * hTu + z.re * (c2.im - c0.im) * hTc + z.im * (c2.im - c0.im) * hTd
        + (c2.im - c0.im) * hTv
        - (z.re * (b2.re - b0.re) + z.im * (b2.im - b0.im) + κ2) * hd
    have h6 := (mul_eq_zero.mp h5).resolve_right hd0
    linear_combination h6
  refine ⟨T, ?_, ?_, ?_⟩
  · intro z
    have k := key1 z
    simp only [sqd]
    linear_combination 2 * k + 2 * hκ1
  · intro z
    have k := key2 z
    simp only [sqd]
    linear_combination 2 * k + 2 * hκ2
  · intro q q' s0 s1 s2
    have k1 := key1 q
    have k2 := key2 q
    simp only [sqd] at s0 s1 s2
    have m1 : (q'.re - (T.app q).re) * (c1.re - c0.re)
        + (q'.im - (T.app q).im) * (c1.im - c0.im) = 0 := by
      linear_combination (1/2 : ℝ) * (s1 - s0) - k1 - hκ1
    have m2 : (q'.re - (T.app q).re) * (c2.re - c0.re)
        + (q'.im - (T.app q).im) * (c2.im - c0.im) = 0 := by
      linear_combination (1/2 : ℝ) * (s2 - s0) - k2 - hκ2
    have hx : (q'.re - (T.app q).re) * d = 0 := by
      linear_combination (c2.im - c0.im) * m1 - (c1.im - c0.im) * m2
        + (q'.re - (T.app q).re) * hd
    have hy : (q'.im - (T.app q).im) * d = 0 := by
      linear_combination (c1.re - c0.re) * m2 - (c2.re - c0.re) * m1
        + (q'.im - (T.app q).im) * hd
    apply Complex.ext
    · have h5 := (mul_eq_zero.mp hx).resolve_right hd0
      linarith
    · have h5 := (mul_eq_zero.mp hy).resolve_right hd0
      linarith
theorem aff_orthogonal_of_three (T : Aff) (b0 b1 b2 : ℂ) (hb : cross b0 b1 b2 ≠ 0)
    (h01 : sqd (T.app b0) (T.app b1) = sqd b0 b1) (h02 : sqd (T.app b0) (T.app b2) = sqd b0 b2)
    (h12 : sqd (T.app b1) (T.app b2) = sqd b1 b2) :
    T.a^2 + T.c^2 = 1 ∧ T.b^2 + T.d^2 = 1 ∧ T.a*T.b + T.c*T.d = 0 := by
  simp only [sqd, Aff.app] at h01 h02 h12
  unfold cross at hb
  have q1 : (T.a^2 + T.c^2 - 1) * (b1.re - b0.re)^2
      + 2 * (T.a*T.b + T.c*T.d) * (b1.re - b0.re) * (b1.im - b0.im)
      + (T.b^2 + T.d^2 - 1) * (b1.im - b0.im)^2 = 0 := by
    linear_combination h01
  have q2 : (T.a^2 + T.c^2 - 1) * (b2.re - b0.re)^2
      + 2 * (T.a*T.b + T.c*T.d) * (b2.re - b0.re) * (b2.im - b0.im)
      + (T.b^2 + T.d^2 - 1) * (b2.im - b0.im)^2 = 0 := by
    linear_combination h02
  have q12 : (T.a^2 + T.c^2 - 1) * (b2.re - b1.re)^2
      + 2 * (T.a*T.b + T.c*T.d) * (b2.re - b1.re) * (b2.im - b1.im)
      + (T.b^2 + T.d^2 - 1) * (b2.im - b1.im)^2 = 0 := by
    linear_combination h12
  have q3 : (T.a^2 + T.c^2 - 1) * (b1.re - b0.re) * (b2.re - b0.re)
      + (T.a*T.b + T.c*T.d)
        * ((b1.re - b0.re) * (b2.im - b0.im) + (b2.re - b0.re) * (b1.im - b0.im))
      + (T.b^2 + T.d^2 - 1) * (b1.im - b0.im) * (b2.im - b0.im) = 0 := by
    linear_combination (1/2 : ℝ) * q1 + (1/2 : ℝ) * q2 - (1/2 : ℝ) * q12
  have hδ : ((b1.re - b0.re) * (b2.im - b0.im) - (b1.im - b0.im) * (b2.re - b0.re))^2 ≠ 0 :=
    pow_ne_zero 2 hb
  have g11 : (T.a^2 + T.c^2 - 1)
      * ((b1.re - b0.re) * (b2.im - b0.im) - (b1.im - b0.im) * (b2.re - b0.re))^2 = 0 := by
    linear_combination (b2.im - b0.im)^2 * q1 + (b1.im - b0.im)^2 * q2
      - 2 * (b1.im - b0.im) * (b2.im - b0.im) * q3
  have g22 : (T.b^2 + T.d^2 - 1)
      * ((b1.re - b0.re) * (b2.im - b0.im) - (b1.im - b0.im) * (b2.re - b0.re))^2 = 0 := by
    linear_combination (b2.re - b0.re)^2 * q1 + (b1.re - b0.re)^2 * q2
      - 2 * (b1.re - b0.re) * (b2.re - b0.re) * q3
  have g12 : (T.a*T.b + T.c*T.d)
      * ((b1.re - b0.re) * (b2.im - b0.im) - (b1.im - b0.im) * (b2.re - b0.re))^2 = 0 := by
    linear_combination -(b2.re - b0.re) * (b2.im - b0.im) * q1
      - (b1.re - b0.re) * (b1.im - b0.im) * q2
      + ((b1.re - b0.re) * (b2.im - b0.im) + (b2.re - b0.re) * (b1.im - b0.im)) * q3
  refine ⟨?_, ?_, ?_⟩
  · have h5 := (mul_eq_zero.mp g11).resolve_right hδ
    linarith
  · have h5 := (mul_eq_zero.mp g22).resolve_right hδ
    linarith
  · exact (mul_eq_zero.mp g12).resolve_right hδ
theorem gam_isometry (hL : ¬ Lin f) (p0 : ℂ) (h0 : ev f p0 = 0) (T : Aff)
    (h1 : T.a^2 + T.c^2 = 1) (h2 : T.b^2 + T.d^2 = 1) (h3 : T.a*T.b + T.c*T.d = 0) (lam : ℝ)
    (h : ∀ z : ℂ, ev f (T.app z) = lam * ev f z) (z : ℂ) :
    gam f (T.app z) = gam f z := by
  obtain ⟨eA, eB, eC, ex, ey, -⟩ := coeff_eq f (comp f T) lam
    (fun z => by rw [comp_ev]; exact h z)
  simp only [comp, Matrix.cons_val] at eA eB eC ex ey
  have hdet : (T.a*T.d - T.b*T.c)^2 = 1 := by
    linear_combination (T.b^2 + T.d^2) * h1 + h2 - (T.a*T.b + T.c*T.d) * h3
  have hd : T.d = T.a * (T.a*T.d - T.b*T.c) := by
    linear_combination (-T.d) * h1 + T.c * h3
  have hb : T.b = -T.c * (T.a*T.d - T.b*T.c) := by
    linear_combination (-T.b) * h1 + T.a * h3
  have R1 : T.a^2 + T.b^2 = 1 := by
    linear_combination h1 + T.c^2 * hdet + (T.b - T.c*(T.a*T.d - T.b*T.c)) * hb
  have R2 : T.c^2 + T.d^2 = 1 := by
    linear_combination h1 + T.a^2 * hdet + (T.d + T.a*(T.a*T.d - T.b*T.c)) * hd
  have R3 : T.a*T.c + T.b*T.d = 0 := by
    linear_combination T.d * hb - T.c*(T.a*T.d - T.b*T.c) * hd - T.a*T.c * hdet
  have t1 : (lam - 1) * (f 0 + f 2) = 0 := by
    linear_combination f 0 * R1 + f 1 * R3 + f 2 * R2 - eA - eC
  have t2 : (lam^2 - 1) * (4*f 0*f 2 - f 1^2) = 0 := by
    linear_combination (4*f 0*f 2 - f 1^2) * hdet
      - 4*(f 0*T.b^2 + f 1*T.b*T.d + f 2*T.d^2) * eA - 4*lam*f 0 * eC
      + ((2*f 0*T.a*T.b + f 1*(T.a*T.d + T.b*T.c) + 2*f 2*T.c*T.d) + lam*f 1) * eB
  have hlam : lam^2 = 1 := by
    by_contra hne
    have hne1 : lam - 1 ≠ 0 := by
      intro h5
      apply hne
      have h6 : lam = 1 := by linarith
      rw [h6]
      norm_num
    have hne2 : lam^2 - 1 ≠ 0 := fun h5 => hne (by linarith)
    have s1 : f 0 + f 2 = 0 := (mul_eq_zero.mp t1).resolve_left hne1
    have s2 : 4*f 0*f 2 - f 1^2 = 0 := (mul_eq_zero.mp t2).resolve_left hne2
    have hCA : f 2 = -f 0 := by linarith
    rw [hCA] at s2
    have hA2 : f 0^2 = 0 := by linarith only [s2, sq_nonneg (f 0), sq_nonneg (f 1)]
    have hB2 : f 1^2 = 0 := by linarith only [s2, sq_nonneg (f 0), sq_nonneg (f 1)]
    have hA : f 0 = 0 := (pow_eq_zero_iff two_ne_zero).mp hA2
    have hB : f 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp hB2
    have hC : f 2 = 0 := by linarith
    exact hL (lin_of_quadratic_part_zero f hA hB hC p0 h0)
  have c1 : T.a * gx f (T.app z) + T.c * gy f (T.app z) = lam * gx f z := by
    simp only [gx, gy, Aff.app]
    linear_combination 2*z.re * eA + z.im * eB + ex
  have c2 : T.b * gx f (T.app z) + T.d * gy f (T.app z) = lam * gy f z := by
    simp only [gx, gy, Aff.app]
    linear_combination z.re * eB + 2*z.im * eC + ey
  show (gx f (T.app z))^2 + (gy f (T.app z))^2 = (gx f z)^2 + (gy f z)^2
  linear_combination (T.a * gx f (T.app z) + T.c * gy f (T.app z) + lam * gx f z) * c1
    + (T.b * gx f (T.app z) + T.d * gy f (T.app z) + lam * gy f z) * c2
    + ((gx f z)^2 + (gy f z)^2) * hlam
    - (gx f (T.app z))^2 * R1 - 2 * gx f (T.app z) * gy f (T.app z) * R3
    - (gy f (T.app z))^2 * R2
theorem gam_not_multiple (hL : ¬ Lin f) (hC : ¬ Cir f) (p0 p1 : ℂ)
    (h0 : ev f p0 = 0) (h1 : ev f p1 = 0) (h01 : p1 ≠ p0) (c μ : ℝ)
    (h : ∀ z : ℂ, gam f z - c = μ * ev f z) : False := by
  obtain ⟨k1, k2, k3, k4, k5, -⟩ := coeff_eq f (gamQ f c) μ
    (fun z => by rw [gamQ_ev]; exact h z)
  simp only [gamQ, Matrix.cons_val] at k1 k2 k3 k4 k5
  by_cases hB : f 1 = 0
  · by_cases hA : f 0 = 0
    · by_cases hCC : f 2 = 0
      · exact hL (lin_of_quadratic_part_zero f hA hB hCC p0 h0)
      · have hμ : μ = 4 * f 2 := by
          have h5 : f 2 * (4*f 2 - μ) = 0 := by
            rw [hB] at k3
            linear_combination k3
          have h6 := (mul_eq_zero.mp h5).resolve_left hCC
          linarith
        have hx : f 3 = 0 := by
          have h5 : μ * f 3 = 0 := by
            rw [hA, hB] at k4
            linarith
          have hμ0 : μ ≠ 0 := by
            rw [hμ]
            exact mul_ne_zero (by norm_num) hCC
          exact (mul_eq_zero.mp h5).resolve_left hμ0
        apply hL
        apply line_of_dir f p0 h0 1 0 (Or.inl one_ne_zero)
        · rw [hA]
          ring
        · simp only [gx]
          rw [hA, hB, hx]
          ring
    · by_cases hCC : f 2 = 0
      · have hμ : μ = 4 * f 0 := by
          have h5 : f 0 * (4*f 0 - μ) = 0 := by
            rw [hB] at k1
            linear_combination k1
          have h6 := (mul_eq_zero.mp h5).resolve_left hA
          linarith
        have hy : f 4 = 0 := by
          have h5 : μ * f 4 = 0 := by
            rw [hCC, hB] at k5
            linarith
          have hμ0 : μ ≠ 0 := by
            rw [hμ]
            exact mul_ne_zero (by norm_num) hA
          exact (mul_eq_zero.mp h5).resolve_left hμ0
        apply hL
        apply line_of_dir f p0 h0 0 1 (Or.inr one_ne_zero)
        · rw [hCC]
          ring
        · simp only [gy]
          rw [hB, hCC, hy]
          ring
      · have hμA : μ = 4 * f 0 := by
          have h5 : f 0 * (4*f 0 - μ) = 0 := by
            rw [hB] at k1
            linear_combination k1
          have h6 := (mul_eq_zero.mp h5).resolve_left hA
          linarith
        have hμC : μ = 4 * f 2 := by
          have h5 : f 2 * (4*f 2 - μ) = 0 := by
            rw [hB] at k3
            linear_combination k3
          have h6 := (mul_eq_zero.mp h5).resolve_left hCC
          linarith
        have hCA : f 2 = f 0 := by linarith
        obtain ⟨ox, hox⟩ : ∃ ox : ℝ, 2 * f 0 * ox = -f 3 := ⟨-f 3 / (2 * f 0), by field_simp⟩
        obtain ⟨oy, hoy⟩ : ∃ oy : ℝ, 2 * f 0 * oy = -f 4 := ⟨-f 4 / (2 * f 0), by field_simp⟩
        have h0' := h0
        simp only [ev] at h0'
        rw [hB, hCA] at h0'
        have key : ∀ z : ℂ, ev f z = f 0 * (sqd z ⟨ox, oy⟩ - sqd p0 ⟨ox, oy⟩) := by
          intro z
          simp only [ev, sqd]
          rw [hB, hCA]
          linear_combination h0' + (z.re - p0.re) * hox + (z.im - p0.im) * hoy
        exact circle_not_multiple f hC p0 p1 h0 h1 h01 ⟨ox, oy⟩ (sqd p0 ⟨ox, oy⟩) (1 / f 0)
          (fun z => by rw [key z]; field_simp)
  · have hμ : μ = 4 * (f 0 + f 2) := by
      have h5 : f 1 * (4*(f 0 + f 2) - μ) = 0 := by linear_combination k2
      have h6 := (mul_eq_zero.mp h5).resolve_left hB
      linarith
    have hdisc : f 1^2 = 4 * f 0 * f 2 := by
      rw [hμ] at k1
      linear_combination k1
    have hBY : f 1 * f 4 = 2 * f 2 * f 3 := by
      rw [hμ] at k4
      linear_combination (1/2 : ℝ) * k4
    have hvw : f 1 * f 3 - 2 * f 0 * f 4 = 0 := by
      have h5 : f 1 * (f 1 * f 3 - 2 * f 0 * f 4) = 0 := by
        linear_combination f 3 * hdisc - 2 * f 0 * hBY
      exact (mul_eq_zero.mp h5).resolve_left hB
    apply hL
    apply line_of_dir f p0 h0 (f 1) (-2 * f 0) (Or.inl hB)
    · linear_combination (-f 0) * hdisc
    · simp only [gx, gy]
      linear_combination p0.im * hdisc + hvw
theorem poly_sign_changes_root (P : Polynomial ℝ) (a b : ℝ) (hab : a < b)
    (h : P.eval a * P.eval b < 0) : ∃ r : ℝ, a < r ∧ r < b ∧ P.IsRoot r := by
  have hc : ContinuousOn (fun x => P.eval x) (Set.Icc a b) := P.continuous.continuousOn
  rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo' hab.le hc ⟨h2, h1⟩
    exact ⟨r, hr.1, hr.2, hr0⟩
  · obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo hab.le hc ⟨h1, h2⟩
    exact ⟨r, hr.1, hr.2, hr0⟩
theorem poly_sign_changes (P : Polynomial ℝ) (hP : P.natDegree ≤ 4) (m : ℕ) (τ : ℕ → ℝ)
    (hτ : ∀ i j, i < j → j < m → τ i < τ j) :
    ((range (m - 1)).filter (fun i => P.eval (τ i) * P.eval (τ (i + 1)) < 0)).card ≤ 4 := by
  by_cases hP0 : P = 0
  · rw [Finset.filter_false_of_mem (fun i _ => by simp [hP0])]
    simp
  have hm : ∀ i ∈ (range (m - 1)).filter (fun i => P.eval (τ i) * P.eval (τ (i + 1)) < 0),
      i + 1 < m := by
    intro i hi
    have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    omega
  have key : ∀ i ∈ (range (m - 1)).filter (fun i => P.eval (τ i) * P.eval (τ (i + 1)) < 0),
      ∃ r : ℝ, τ i < r ∧ r < τ (i + 1) ∧ P.IsRoot r := fun i hi =>
    poly_sign_changes_root P _ _ (hτ i (i + 1) (Nat.lt_succ_self i) (hm i hi))
      (Finset.mem_filter.mp hi).2
  choose! r hr1 hr2 hr3 using key
  have hlt : ∀ i ∈ (range (m - 1)).filter (fun i => P.eval (τ i) * P.eval (τ (i + 1)) < 0),
      ∀ j ∈ (range (m - 1)).filter (fun i => P.eval (τ i) * P.eval (τ (i + 1)) < 0),
      i < j → r i < r j := by
    intro i hi j hj hij
    have h1 : τ (i + 1) ≤ τ j := by
      rcases (Nat.succ_le_of_lt hij).eq_or_lt with h | h
      · rw [← h]
      · exact (hτ _ _ h (by have := hm j hj; omega)).le
    linarith [hr2 i hi, hr1 j hj]
  have hinj : Set.InjOn r
      ((range (m - 1)).filter (fun i => P.eval (τ i) * P.eval (τ (i + 1)) < 0) : Set ℕ) := by
    intro i hi j hj hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hlt i hi j hj h).ne
    · exact h
    · exact absurd hij (hlt j hj i hi h).ne'
  calc ((range (m - 1)).filter (fun i => P.eval (τ i) * P.eval (τ (i + 1)) < 0)).card
      = (((range (m - 1)).filter
          (fun i => P.eval (τ i) * P.eval (τ (i + 1)) < 0)).image r).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ P.roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr (hr3 i hi))
    _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ 4 := hP
theorem rank_variation_rk_add (Δ : Finset ℝ) (a b : ℝ) (h : a ≤ b) :
    rk Δ b = rk Δ a + (Δ.filter (fun y => a ≤ y ∧ y < b)).card := by
  unfold rk
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hy, hyb⟩
      rcases lt_or_ge y a with h1 | h1
      · exact Or.inl ⟨hy, h1⟩
      · exact Or.inr ⟨hy, h1, hyb⟩
    · rintro (⟨hy, h1⟩ | ⟨hy, _, h2⟩)
      · exact ⟨hy, lt_of_lt_of_le h1 h⟩
      · exact ⟨hy, h2⟩
  · rw [Finset.disjoint_left]
    intro y h1 h2
    exact absurd (Finset.mem_filter.mp h1).2 (not_lt.mpr (Finset.mem_filter.mp h2).2.1)
theorem rank_variation_natAbs (Δ : Finset ℝ) (a b : ℝ) :
    ((rk Δ b : ℤ) - (rk Δ a : ℤ)).natAbs =
      (Δ.filter (fun y => min a b ≤ y ∧ y < max a b)).card := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h, rank_variation_rk_add Δ a b h]
    omega
  · rw [min_eq_right h, max_eq_left h, rank_variation_rk_add Δ b a h]
    omega
theorem rank_variation_steps (m ρ : ℕ) (s : ℕ → ℝ)
    (hcross : ∀ y : ℝ,
      ((range (m - 1)).filter (fun i => (s i - y) * (s (i + 1) - y) < 0)).card ≤ ρ) (y : ℝ) :
    ((range (m - 1)).filter
      (fun i => min (s i) (s (i + 1)) ≤ y ∧ y < max (s i) (s (i + 1)))).card ≤ ρ := by
  rcases ((range (m - 1)).filter
      (fun i => min (s i) (s (i + 1)) ≤ y ∧ y < max (s i) (s (i + 1)))).eq_empty_or_nonempty
    with h0 | hne
  · rw [h0]
    exact Nat.zero_le ρ
  · obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image _ (fun i => max (s i) (s (i + 1))) hne
    have hy0 : y < max (s i₀) (s (i₀ + 1)) := (Finset.mem_filter.mp hi₀).2.2
    refine le_trans (Finset.card_le_card ?_) (hcross ((y + max (s i₀) (s (i₀ + 1))) / 2))
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hi'.1, ?_⟩
    have h1 := hi'.2.1
    have h2 := hmin i hi
    rcases le_total (s i) (s (i + 1)) with h | h
    · rw [min_eq_left h] at h1
      rw [max_eq_right h] at h2
      apply mul_neg_of_neg_of_pos <;> linarith
    · rw [min_eq_right h] at h1
      rw [max_eq_left h] at h2
      apply mul_neg_of_pos_of_neg <;> linarith
theorem rank_variation (Δ : Finset ℝ) (m ρ : ℕ) (s : ℕ → ℝ) (hs : ∀ i < m, s i ∈ Δ)
    (hcross : ∀ y : ℝ,
      ((range (m - 1)).filter (fun i => (s i - y) * (s (i + 1) - y) < 0)).card ≤ ρ) :
    ∑ i ∈ range (m - 1), ((rk Δ (s (i + 1)) : ℤ) - (rk Δ (s i) : ℤ)).natAbs ≤ ρ * Δ.card := by
  have _ := hs
  calc ∑ i ∈ range (m - 1), ((rk Δ (s (i + 1)) : ℤ) - (rk Δ (s i) : ℤ)).natAbs
      = ∑ i ∈ range (m - 1),
          (Δ.filter (fun y => min (s i) (s (i + 1)) ≤ y ∧ y < max (s i) (s (i + 1)))).card :=
        Finset.sum_congr rfl (fun i _ => rank_variation_natAbs Δ (s i) (s (i + 1)))
    _ = ∑ y ∈ Δ, ((range (m - 1)).filter
          (fun i => min (s i) (s (i + 1)) ≤ y ∧ y < max (s i) (s (i + 1)))).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ ∑ _y ∈ Δ, ρ := Finset.sum_le_sum (fun y _ => rank_variation_steps m ρ s hcross y)
    _ = ρ * Δ.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
theorem exists_subset_injOn {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset α)
    (Φ : α → β) (k : ℕ) (hk : ∀ c : β, (S.filter (fun a => Φ a = c)).card ≤ k) :
    ∃ A : Finset α, A ⊆ S ∧ Set.InjOn Φ (A : Set α) ∧ S.card ≤ k * A.card := by
  obtain ⟨A, hAS, hinj, himg⟩ :=
    Finset.exists_subset_injOn_image_eq_of_surjOn (S : Set α) (S.image Φ)
      (by rw [Finset.coe_image]; exact Set.surjOn_image Φ (S : Set α))
  refine ⟨A, Finset.coe_subset.mp hAS, hinj, ?_⟩
  rw [← Finset.card_image_of_injOn hinj, himg]
  exact Finset.card_le_mul_card_image S k (fun c _ => hk c)
theorem exists_sorted_enum (A : Finset ℂ) (τ : ℂ → ℝ) (hinj : Set.InjOn τ (A : Set ℂ)) :
    ∃ a : ℕ → ℂ, (∀ i < A.card, a i ∈ A) ∧
      (∀ i j, i < j → j < A.card → τ (a i) < τ (a j)) := by
  have hcard : (A.image τ).card = A.card := Finset.card_image_of_injOn hinj
  have hex : ∀ i : Fin A.card, ∃ x ∈ A, τ x = (A.image τ).orderEmbOfFin hcard i := fun i =>
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem _ hcard i)
  choose g hgA hgτ using hex
  refine ⟨fun i => if h : i < A.card then g ⟨i, h⟩ else 0, ?_, ?_⟩
  · intro i hi
    simp only [dif_pos hi]
    exact hgA ⟨i, hi⟩
  · intro i j hij hj
    simp only [dif_pos (lt_trans hij hj), dif_pos hj, hgτ]
    exact ((A.image τ).orderEmbOfFin hcard).strictMono hij
namespace E24
variable {ι : Type*}
theorem conic_arith (N I δ K D : ℕ) (hI : N ≤ 8 * I) (hδ : I < 5 * δ)
    (hK2 : K * I < 44 * δ + I) (hδ2 : 2 ≤ δ) (hD : δ ≤ D + 1)
    (h : ((N : ℝ) * (I : ℝ)) / 2 ≤ ((δ * (2 * K + 1) ^ 2 : ℕ) : ℝ)
        + (I : ℝ) * Real.sqrt (((5 : ℕ) : ℝ) * ((δ * (2 * K + 1) ^ 2 : ℕ) : ℝ))) :
    N ^ 4 ≤ 758 ^ 3 * D ^ 3 := by
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ((δ * (2 * K + 1) ^ 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hSdef] at h
  have hS : S = (δ : ℝ) * (2 * (K : ℝ) + 1) ^ 2 := by rw [hSdef]; push_cast; ring
  have hI' : (N : ℝ) ≤ 8 * (I : ℝ) := by exact_mod_cast hI
  have hδ' : (I : ℝ) < 5 * (δ : ℝ) := by exact_mod_cast hδ
  have hK2' : (K : ℝ) * (I : ℝ) < 44 * (δ : ℝ) + (I : ℝ) := by exact_mod_cast hK2
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hδpos : (0 : ℝ) < δ := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (2 * (K : ℝ) + 1) * (I : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hu1 : u < 103 * (δ : ℝ) := by rw [hu]; nlinarith
  have hu2 : u ^ 2 < (103 * (δ : ℝ)) ^ 2 := by nlinarith
  have hSI : S * (I : ℝ) ^ 2 < 10609 * (δ : ℝ) ^ 3 := by
    have e : S * (I : ℝ) ^ 2 = (δ : ℝ) * u ^ 2 := by rw [hS, hu]; ring
    rw [e]
    nlinarith [mul_pos hδpos (sub_pos.2 hu2)]
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = Real.sqrt (((5 : ℕ) : ℝ) * S) := ⟨_, rfl⟩
  rw [← hτ] at h
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hτ0 : 0 ≤ τ := by rw [hτ]; exact Real.sqrt_nonneg _
  have hτ2 : τ ^ 2 = 5 * S := by
    rw [hτ, Real.sq_sqrt (by positivity)]; norm_num
  have key : (N : ℝ) ^ 4 < 54318080 * (δ : ℝ) ^ 3 := by
    by_cases hc : (N : ℝ) * (I : ℝ) ≤ 4 * S
    · have h1 : (N : ℝ) * (I : ℝ) * (I : ℝ) ^ 2 ≤ 4 * S * (I : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      have h2 : (N : ℝ) ^ 3 ≤ (8 * (I : ℝ)) ^ 3 := pow_le_pow_left₀ hN0 hI' 3
      have h3 : (N : ℝ) ^ 4 ≤ 512 * ((N : ℝ) * (I : ℝ) * (I : ℝ) ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left h2 hN0]
      nlinarith [pow_pos hδpos 3]
    · push Not at hc
      have hτt : (N : ℝ) / 4 < τ := by
        by_contra hh
        push Not at hh
        nlinarith [mul_le_mul_of_nonneg_left hh hI0]
      have h4 : (N : ℝ) ^ 2 < 80 * S := by
        nlinarith [mul_self_lt_mul_self (by positivity : (0 : ℝ) ≤ (N : ℝ) / 4) hτt]
      have h5 : (N : ℝ) ^ 2 * (I : ℝ) ^ 2 ≤ 80 * S * (I : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right h4.le (sq_nonneg _)
      have h6 : (N : ℝ) ^ 2 ≤ 64 * (I : ℝ) ^ 2 := by nlinarith
      have h7 : (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 2 * (64 * (I : ℝ) ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left h6 (sq_nonneg (N : ℝ))]
      nlinarith
  have hδD : (δ : ℝ) ≤ 2 * (D : ℝ) := by
    have : δ ≤ 2 * D := by omega
    exact_mod_cast this
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hδ3 : (δ : ℝ) ^ 3 ≤ (2 * (D : ℝ)) ^ 3 := pow_le_pow_left₀ hδpos.le hδD 3
  have goal : (N : ℝ) ^ 4 ≤ 758 ^ 3 * (D : ℝ) ^ 3 := by
    nlinarith [pow_nonneg hD0 3]
  exact_mod_cast goal
theorem conic_abstract [DecidableEq ι] (B : Finset ι) (r : ι → ℕ → ℕ) (δ m D : ℕ)
    (hm : 3 ≤ m) (hI : B.card ≤ 8 * (m - 2)) (hδ : m - 2 < 5 * δ) (hδ2 : 2 ≤ δ) (hD : δ ≤ D + 1)
    (hr : ∀ q ∈ B, ∀ i < m, r q i < δ)
    (hV : ∀ q ∈ B, ∑ i ∈ range (m - 1), ((r q (i + 1) : ℤ) - (r q i : ℤ)).natAbs ≤ 11 * (δ - 1))
    (hJ : ∀ i < m - 3 + 1, ∀ q ∈ B, ∀ q' ∈ B,
      (∀ l < 3, r q (i + l) = r q' (i + l)) → q = q')
    (hC : ∀ i < m - 3 + 1, ∀ j < m - 3 + 1, i ≠ j → ∀ S : Finset (ι × ι), S ⊆ B ×ˢ B →
      (∀ p ∈ S, ∀ l < 3, r p.1 (i + l) = r p.2 (j + l)) → S.card ≤ 5) :
    B.card ^ 4 ≤ 758 ^ 3 * D ^ 3 := by
  have hIpos : 0 < m - 3 + 1 := by omega
  obtain ⟨hK1, hK2⟩ := E41.ceil_div_spec (44 * δ) (m - 3 + 1) hIpos
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = (44 * δ + (m - 3 + 1 - 1)) / (m - 3 + 1) := ⟨_, rfl⟩
  rw [← hKdef] at hK1 hK2
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · rw [h0] at hK1; omega
    · exact h0
  have hlem := E41.counting_lemma B r δ m 3 11 5 K (by norm_num) hm hKpos (by omega) hr
    (fun q hq => (hV q hq).trans (Nat.mul_le_mul_left 11 (Nat.sub_le δ 1))) hJ hC
  have hIeq : m - 3 + 1 = m - 2 := by omega
  rw [hIeq] at hlem hK2
  exact conic_arith B.card (m - 2) δ K D hI hδ hK2 hδ2 hD hlem
end E24
theorem zeros_le_four (hL : ¬ Lin f) (p0 p1 : ℂ) (h0 : ev f p0 = 0)
    (h1 : ev f p1 = 0) (h01 : p1 ≠ p0) (g : Fin 6 → ℝ)
    (hg : ¬ ∃ μ : ℝ, ∀ z : ℂ, ev g z = μ * ev f z) (Y : Finset ℂ)
    (hY : ∀ p ∈ Y, ev f p = 0 ∧ p.re ≠ p0.re ∧ ev g p = 0) : Y.card ≤ 4 := by
  classical
  obtain ⟨P, hdeg, hev, hzero⟩ := param f hL p0 p1 h0 h1 h01 g
  have hP : P ≠ 0 := fun h => hg (hzero h)
  have c1 : Y.card ≤ P.roots.toFinset.card := by
    apply Finset.card_le_card_of_injOn (slope p0)
    · intro p hp
      obtain ⟨hf, hre, hgp⟩ := hY p (Finset.mem_coe.mp hp)
      obtain ⟨ω, -, e⟩ := hev p hf hre
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def, e,
        hgp, mul_zero]
    · intro p hp p' hp' h
      have hp := Finset.mem_coe.mp hp
      have hp' := Finset.mem_coe.mp hp'
      exact slope_inj f hL p0 p p' h0 (hY p hp).1 (hY p' hp').1 (hY p hp).2.1 (hY p' hp').2.1 h
  have c2 : P.roots.toFinset.card ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
  have c3 := Polynomial.card_roots' P
  omega
theorem gam_fibre (hL : ¬ Lin f) (hC : ¬ Cir f) (p0 p1 : ℂ)
    (h0 : ev f p0 = 0) (h1 : ev f p1 = 0) (h01 : p1 ≠ p0) (B : Finset ℂ)
    (hB : ∀ p ∈ B, ev f p = 0 ∧ p.re ≠ p0.re) (c : ℝ) :
    (B.filter (fun p => gam f p = c)).card ≤ 4 := by
  apply zeros_le_four f hL p0 p1 h0 h1 h01 (gamQ f c)
  · rintro ⟨μ, h⟩
    exact gam_not_multiple f hL hC p0 p1 h0 h1 h01 c μ
      (fun z => by rw [← gamQ_ev]; exact h z)
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact ⟨(hB p hp.1).1, (hB p hp.1).2, by rw [gamQ_ev, hp.2, sub_self]⟩
theorem level_fibre (hL : ¬ Lin f) (hC : ¬ Cir f) (p0 p1 : ℂ)
    (h0 : ev f p0 = 0) (h1 : ev f p1 = 0) (h01 : p1 ≠ p0) (q : ℂ) (y : ℝ)
    (Y : Finset ℂ) (hY : ∀ p ∈ Y, ev f p = 0 ∧ p.re ≠ p0.re ∧ sqd p q = y) :
    Y.card ≤ 4 := by
  apply zeros_le_four f hL p0 p1 h0 h1 h01 (circQ q y)
  · rintro ⟨μ, h⟩
    exact circle_not_multiple f hC p0 p1 h0 h1 h01 q y μ
      (fun z => by rw [← circQ_ev]; exact h z)
  · intro p hp
    obtain ⟨ha, hb, hc⟩ := hY p hp
    exact ⟨ha, hb, by rw [circQ_ev, hc, sub_self]⟩
theorem crossing_le_four (hL : ¬ Lin f) (p0 p1 : ℂ) (h0 : ev f p0 = 0)
    (h1 : ev f p1 = 0) (h01 : p1 ≠ p0) (q : ℂ) (y : ℝ) (m : ℕ) (a : ℕ → ℂ)
    (ha : ∀ i < m, ev f (a i) = 0 ∧ (a i).re ≠ p0.re)
    (hmono : ∀ i j, i < j → j < m → slope p0 (a i) < slope p0 (a j)) :
    ((range (m - 1)).filter
      (fun i => (sqd q (a i) - y) * (sqd q (a (i + 1)) - y) < 0)).card ≤ 4 := by
  obtain ⟨P, hdeg, hev, -⟩ := param f hL p0 p1 h0 h1 h01 (circQ q y)
  refine le_trans (Finset.card_le_card ?_)
    (poly_sign_changes P hdeg m (fun i => slope p0 (a i)) hmono)
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, ?_⟩
  have hi1 : i < m - 1 := Finset.mem_range.mp hi.1
  obtain ⟨ω, hω, e⟩ := hev (a i) (ha i (by omega)).1 (ha i (by omega)).2
  obtain ⟨ω', hω', e'⟩ := hev (a (i + 1)) (ha (i + 1) (by omega)).1 (ha (i + 1) (by omega)).2
  rw [circQ_ev, sqd_comm] at e e'
  show Polynomial.eval (slope p0 (a i)) P * Polynomial.eval (slope p0 (a (i + 1))) P < 0
  rw [e, e']
  have hpos : 0 < ω * ω' := mul_pos hω hω'
  have hneg := mul_neg_of_pos_of_neg hpos hi.2
  have hring : ω * (sqd q (a i) - y) * (ω' * (sqd q (a (i + 1)) - y))
      = ω * ω' * ((sqd q (a i) - y) * (sqd q (a (i + 1)) - y)) := by ring
  rw [hring]
  exact hneg
theorem conic_core (hL : ¬ Lin f) (hC : ¬ Cir f) (p0 p1 : ℂ)
    (h0 : ev f p0 = 0) (h1 : ev f p1 = 0) (h01 : p1 ≠ p0)
    (B : Finset ℂ) (hB : ∀ p ∈ B, ev f p = 0 ∧ p.re ≠ p0.re) (hcard : 13 ≤ B.card) (D : ℕ)
    (hD : ((B ×ˢ B).image (fun p : ℂ × ℂ => sqd p.1 p.2)).card ≤ D + 1) :
    B.card ^ 4 ≤ 758 ^ 3 * D ^ 3 := by
  classical
  obtain ⟨A, hAB, hAinj, hAcard⟩ := exists_subset_injOn B (fun p => gam f p) 4
    (fun c => gam_fibre f hL hC p0 p1 h0 h1 h01 B hB c)
  have hτinj : Set.InjOn (slope p0) (A : Set ℂ) := by
    intro p hp p' hp' h
    have hp := hAB (Finset.mem_coe.mp hp)
    have hp' := hAB (Finset.mem_coe.mp hp')
    exact slope_inj f hL p0 p p' h0 (hB p hp).1 (hB p' hp').1 (hB p hp).2 (hB p' hp').2 h
  obtain ⟨a, haA, hamono⟩ := exists_sorted_enum A (slope p0) hτinj
  have hm4 : 4 ≤ A.card := by omega
  have haB : ∀ i < A.card, a i ∈ B := fun i hi => hAB (haA i hi)
  have hainj : ∀ i < A.card, ∀ j < A.card, a i = a j → i = j := by
    intro i hi j hj h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := hamono i j hlt hj
      rw [h] at this
      exact lt_irrefl _ this
    · have := hamono j i hgt hi
      rw [h] at this
      exact lt_irrefl _ this
  have hcross : ∀ i j k, i < A.card → j < A.card → k < A.card → i ≠ j → i ≠ k → j ≠ k →
      cross (a i) (a j) (a k) ≠ 0 := by
    intro i j k hi hj hk hij hik hjk hc
    exact hL (lin_of_three_collinear f (a i) (a j) (a k) (hB _ (haB i hi)).1
      (hB _ (haB j hj)).1 (hB _ (haB k hk)).1 (fun h => hij (hainj i hi j hj h))
      (fun h => hik (hainj i hi k hk h)) (fun h => hjk (hainj j hj k hk h)) hc)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Finset ℝ, Δ = (B ×ˢ B).image (fun p : ℂ × ℂ => sqd p.1 p.2) :=
    ⟨_, rfl⟩
  rw [← hΔ] at hD
  have hmemΔ : ∀ q ∈ B, ∀ i < A.card, sqd q (a i) ∈ Δ := by
    intro q hq i hi
    rw [hΔ]
    exact Finset.mem_image.mpr ⟨(q, a i), Finset.mem_product.mpr ⟨hq, haB i hi⟩, rfl⟩
  have hδ2 : 2 ≤ Δ.card := by
    have h00 := hmemΔ (a 0) (haB 0 (by omega)) 0 (by omega)
    have h11 := hmemΔ (a 0) (haB 0 (by omega)) 1 (by omega)
    have hne : sqd (a 0) (a 0) ≠ sqd (a 0) (a 1) := by
      rw [sqd_self]
      intro h
      have := hainj 0 (by omega) 1 (by omega) (sqd_eq_zero h.symm)
      omega
    exact Finset.one_lt_card.mpr ⟨_, h00, _, h11, hne⟩
  have hm_le : A.card ≤ 4 * Δ.card := by
    have hq : a 0 ∈ B := haB 0 (by omega)
    have hsub : (range A.card).image (fun i => sqd (a 0) (a i)) ⊆ Δ := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact hmemΔ (a 0) hq i (Finset.mem_range.mp hi)
    have hc1 : (range A.card).card
        ≤ 4 * ((range A.card).image (fun i => sqd (a 0) (a i))).card := by
      apply Finset.card_le_mul_card_image
      intro y _
      have hinj : Set.InjOn a
          (((range A.card).filter (fun i => sqd (a 0) (a i) = y) : Finset ℕ) : Set ℕ) := by
        intro i hi j hj h
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
        exact hainj i hi.1 j hj.1 h
      rw [← Finset.card_image_of_injOn hinj]
      apply level_fibre f hL hC p0 p1 h0 h1 h01 (a 0) y
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      rw [Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨(hB _ (haB i hi.1)).1, (hB _ (haB i hi.1)).2, by rw [sqd_comm]; exact hi.2⟩
    rw [Finset.card_range] at hc1
    have hc2 := Finset.card_le_card hsub
    omega
  refine E24.conic_abstract B (fun q i => rk Δ (sqd q (a i))) Δ.card A.card D (by omega)
    (by omega) (by omega) hδ2 hD ?_ ?_ ?_ ?_
  · intro q hq i hi
    exact rk_lt_card Δ _ (hmemΔ q hq i hi)
  · intro q hq
    have hv := rank_variation Δ A.card 4 (fun i => sqd q (a i)) (fun i hi => hmemΔ q hq i hi)
      (fun y => crossing_le_four f hL p0 p1 h0 h1 h01 q y A.card a
        (fun i hi => hB _ (haB i hi)) hamono)
    refine le_trans hv ?_
    omega
  · intro i hi q hq q' hq' h
    have e : ∀ l < 3, sqd q (a (i + l)) = sqd q' (a (i + l)) := fun l hl =>
      rk_inj Δ _ _ (hmemΔ q hq (i + l) (by omega)) (hmemΔ q' hq' (i + l) (by omega)) (h l hl)
    exact eq_of_sqd_eq_three (a i) (a (i + 1)) (a (i + 2)) q q'
      (hcross i (i + 1) (i + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega))
      (e 0 (by norm_num)) (e 1 (by norm_num)) (e 2 (by norm_num))
  · intro i hi j hj hij S hS hSr
    have hi2 : i + 2 < A.card := by omega
    have hj2 : j + 2 < A.card := by omega
    obtain ⟨T, hT1, hT2, hT3⟩ := window_aff (a i) (a (i + 1)) (a (i + 2)) (a j) (a (j + 1))
      (a (j + 2))
      (hcross j (j + 1) (j + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega))
    have hSB : ∀ p ∈ S, p.1 ∈ B ∧ p.2 ∈ B := fun p hp => Finset.mem_product.mp (hS hp)
    have hSval : ∀ p ∈ S, ∀ l < 3, sqd p.1 (a (i + l)) = sqd p.2 (a (j + l)) :=
      fun p hp l hl => rk_inj Δ _ _ (hmemΔ p.1 (hSB p hp).1 (i + l) (by omega))
        (hmemΔ p.2 (hSB p hp).2 (j + l) (by omega)) (hSr p hp l hl)
    have hST : ∀ p ∈ S, p.2 = T.app p.1 := fun p hp =>
      hT3 p.1 p.2 (hSval p hp 0 (by norm_num)) (hSval p hp 1 (by norm_num))
        (hSval p hp 2 (by norm_num))
    have hinj : Set.InjOn Prod.fst (S : Set (ℂ × ℂ)) := by
      intro p hp p' hp' h
      have hp := Finset.mem_coe.mp hp
      have hp' := Finset.mem_coe.mp hp'
      apply Prod.ext h
      rw [hST p hp, hST p' hp', h]
    have hYcard : (S.image Prod.fst).card = S.card := Finset.card_image_of_injOn hinj
    have hY : ∀ z ∈ S.image Prod.fst, ev f z = 0 ∧ z.re ≠ p0.re ∧
        ev (comp f T) z = 0 ∧ ev (psiQ T (a i) (a j)) z = 0 := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      refine ⟨(hB _ (hSB p hp).1).1, (hB _ (hSB p hp).1).2, ?_, ?_⟩
      · rw [comp_ev, ← hST p hp]
        exact (hB _ (hSB p hp).2).1
      · rw [psiQ_ev, ← hST p hp]
        have h00 : sqd p.1 (a i) = sqd p.2 (a j) := hSval p hp 0 (by norm_num)
        linarith
    by_cases hg1 : ∃ μ : ℝ, ∀ z : ℂ, ev (comp f T) z = μ * ev f z
    · by_cases hg2 : ∃ μ : ℝ, ∀ z : ℂ, ev (psiQ T (a i) (a j)) z = μ * ev f z
      · exfalso
        obtain ⟨lam, hlam⟩ := hg1
        obtain ⟨μ, hμ⟩ := hg2
        have e0 : ∀ z, ev f z = 0 → sqd z (a i) = sqd (T.app z) (a j) := by
          intro z hz
          have h5 := hμ z
          rw [psiQ_ev, hz, mul_zero] at h5
          linarith
        have e1 : ∀ z, ev f z = 0 → sqd z (a (i + 1)) = sqd (T.app z) (a (j + 1)) := by
          intro z hz
          have h5 := hT1 z
          have h6 := e0 z hz
          linarith
        have e2 : ∀ z, ev f z = 0 → sqd z (a (i + 2)) = sqd (T.app z) (a (j + 2)) := by
          intro z hz
          have h5 := hT2 z
          have h6 := e0 z hz
          linarith
        have z0 := (hB _ (haB i (by omega))).1
        have z1 := (hB _ (haB (i + 1) (by omega))).1
        have z2 := (hB _ (haB (i + 2) (by omega))).1
        have t0 : T.app (a i) = a j :=
          sqd_eq_zero (by rw [← e0 (a i) z0]; exact sqd_self _)
        have t1 : T.app (a (i + 1)) = a (j + 1) :=
          sqd_eq_zero (by rw [← e1 (a (i + 1)) z1]; exact sqd_self _)
        have t2 : T.app (a (i + 2)) = a (j + 2) :=
          sqd_eq_zero (by rw [← e2 (a (i + 2)) z2]; exact sqd_self _)
        have s01 : sqd (T.app (a i)) (T.app (a (i + 1))) = sqd (a i) (a (i + 1)) := by
          rw [t1]
          exact (e1 (a i) z0).symm
        have s02 : sqd (T.app (a i)) (T.app (a (i + 2))) = sqd (a i) (a (i + 2)) := by
          rw [t2]
          exact (e2 (a i) z0).symm
        have s12 : sqd (T.app (a (i + 1))) (T.app (a (i + 2))) = sqd (a (i + 1)) (a (i + 2)) := by
          rw [t2]
          exact (e2 (a (i + 1)) z1).symm
        obtain ⟨o1, o2, o3⟩ := aff_orthogonal_of_three T (a i) (a (i + 1)) (a (i + 2))
          (hcross i (i + 1) (i + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)) s01 s02 s12
        have hgam := gam_isometry f hL p0 h0 T o1 o2 o3 lam
          (fun z => by rw [← comp_ev]; exact hlam z) (a i)
        rw [t0] at hgam
        have haj : a j = a i := hAinj (Finset.mem_coe.mpr (haA j (by omega)))
          (Finset.mem_coe.mpr (haA i (by omega))) hgam
        exact hij (hainj i (by omega) j (by omega) haj.symm)
      · have h4 := zeros_le_four f hL p0 p1 h0 h1 h01 (psiQ T (a i) (a j)) hg2
          (S.image Prod.fst) (fun z hz => ⟨(hY z hz).1, (hY z hz).2.1, (hY z hz).2.2.2⟩)
        omega
    · have h4 := zeros_le_four f hL p0 p1 h0 h1 h01 (comp f T) hg1 (S.image Prod.fst)
        (fun z hz => ⟨(hY z hz).1, (hY z hz).2.1, (hY z hz).2.2.1⟩)
      omega
theorem conic_main (hL : ¬ Lin f) (hC : ¬ Cir f) (X : Finset ℂ) (hX : 2 ≤ X.card)
    (hf : ∀ p ∈ X, ev f p = 0) (D : ℕ)
    (hD : ((X ×ˢ X).image (fun p : ℂ × ℂ => sqd p.1 p.2)).card ≤ D + 1) :
    X.card ^ 4 ≤ 16 * 758 ^ 3 * D ^ 3 := by
  classical
  obtain ⟨p0, hp0, p1, hp1, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
  have h01 : p1 ≠ p0 := fun h => hne h.symm
  have h0 := hf p0 hp0
  have h1 := hf p1 hp1
  have hDpos : 0 < D := by
    have h2 : 1 < ((X ×ˢ X).image (fun p : ℂ × ℂ => sqd p.1 p.2)).card :=
      Finset.one_lt_card.mpr ⟨sqd p0 p0,
        Finset.mem_image.mpr ⟨(p0, p0), Finset.mem_product.mpr ⟨hp0, hp0⟩, rfl⟩, sqd p1 p0,
        Finset.mem_image.mpr ⟨(p1, p0), Finset.mem_product.mpr ⟨hp1, hp0⟩, rfl⟩,
        fun h => h01 (sqd_eq_zero (by rw [← h, sqd_self]))⟩
    omega
  have hvert : (X.filter (fun p => ¬ p.re ≠ p0.re)).card ≤ 2 := by
    by_contra hcon
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (not_le.mp hcon)
    rw [Finset.mem_filter] at ha hb hc
    have ea : a.re = p0.re := not_not.mp ha.2
    have eb : b.re = p0.re := not_not.mp hb.2
    have ec : c.re = p0.re := not_not.mp hc.2
    apply hL
    refine lin_of_three_collinear f a b c (hf a ha.1) (hf b hb.1) (hf c hc.1) hab hac hbc ?_
    simp only [cross]
    rw [ea, eb, ec]
    ring
  have hsplit := Finset.card_filter_add_card_filter_not (s := X) (fun p : ℂ => p.re ≠ p0.re)
  obtain ⟨B, hBdef⟩ : ∃ B : Finset ℂ, B = X.filter (fun p => p.re ≠ p0.re) := ⟨_, rfl⟩
  rw [← hBdef] at hsplit
  have hBX : B ⊆ X := by
    rw [hBdef]
    exact Finset.filter_subset _ _
  have hB : ∀ p ∈ B, ev f p = 0 ∧ p.re ≠ p0.re := by
    intro p hp
    rw [hBdef, Finset.mem_filter] at hp
    exact ⟨hf p hp.1, hp.2⟩
  have hNB : X.card ≤ B.card + 2 := by omega
  have hDle : ((B ×ˢ B).image (fun p : ℂ × ℂ => sqd p.1 p.2)).card ≤ D + 1 :=
    le_trans (Finset.card_le_card (Finset.image_subset_image
      (Finset.product_subset_product hBX hBX))) hD
  rcases Nat.lt_or_ge B.card 13 with hsmall | hbig
  · have hN : X.card ≤ 14 := by omega
    calc X.card ^ 4 ≤ 14 ^ 4 := Nat.pow_le_pow_left hN 4
      _ ≤ 16 * 758 ^ 3 * 1 := by norm_num
      _ ≤ 16 * 758 ^ 3 * D ^ 3 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hDpos)
  · have core := conic_core f hL hC p0 p1 h0 h1 h01 B hB hbig D hDle
    have hN : X.card ≤ 2 * B.card := by omega
    calc X.card ^ 4 ≤ (2 * B.card) ^ 4 := Nat.pow_le_pow_left hN 4
      _ = 16 * B.card ^ 4 := by ring
      _ ≤ 16 * (758 ^ 3 * D ^ 3) := Nat.mul_le_mul_left _ core
      _ = 16 * 758 ^ 3 * D ^ 3 := by ring
theorem ev_vec (a b c d e k : ℝ) (p : ℂ) :
    ev ![a, b, c, d, e, k] p = a*p.re^2 + b*p.re*p.im + c*p.im^2 + d*p.re + e*p.im + k := by
  simp only [ev, Matrix.cons_val]
  ring
theorem conic_bound (a b c d e k : ℝ)
    (hL : ∀ p v : ℂ, v ≠ 0 → ¬ Set.range (fun t : ℝ => p + t • v) ⊆
      {z | a * z.re ^ 2 + b * z.re * z.im + c * z.im ^ 2 + d * z.re + e * z.im + k = 0})
    (hC : ∀ (p : ℂ) (r : ℝ), 0 < r → ¬ Metric.sphere p r ⊆
      {z | a * z.re ^ 2 + b * z.re * z.im + c * z.im ^ 2 + d * z.re + e * z.im + k = 0})
    (Y : Finset ℂ) (hY : (Y : Set ℂ) ⊆
      {z | a * z.re ^ 2 + b * z.re * z.im + c * z.im ^ 2 + d * z.re + e * z.im + k = 0})
    (h2 : 2 ≤ Y.card) :
    Y.card ^ 4 ≤ 16 * 758 ^ 3 * (Y.offDiag.image (fun p => dist p.1 p.2)).card ^ 3 := by
  have hev := ev_vec a b c d e k
  refine conic_main ![a, b, c, d, e, k] ?_ ?_ Y h2 (fun p hp => (hev p).trans (hY hp)) _ ?_
  · rintro ⟨x, y, u, s, hus, h⟩
    refine hL ⟨x, y⟩ ⟨u, s⟩ (fun hv => ?_) ?_
    · rcases hus with h1 | h1
      · exact h1 (congrArg Complex.re hv)
      · exact h1 (congrArg Complex.im hv)
    · rintro _ ⟨t, rfl⟩
      have e1 : (⟨x, y⟩ : ℂ) + t • (⟨u, s⟩ : ℂ) = ⟨x + t*u, y + t*s⟩ := by
        apply Complex.ext <;> simp
      have h3 := h t
      rw [← e1, hev] at h3
      exact h3
  · rintro ⟨o, r, hr, h⟩
    refine hC o (Real.sqrt r) (Real.sqrt_pos.mpr hr) (fun p hp => (hev p).symm.trans (h p ?_))
    rw [sqd_eq_dist_sq, Metric.mem_sphere.mp hp, Real.sq_sqrt hr.le]
  · have hs : (Y ×ˢ Y).image (fun p : ℂ × ℂ => sqd p.1 p.2)
        ⊆ insert 0 ((Y.offDiag.image fun p : ℂ × ℂ => dist p.1 p.2).image (fun x => x ^ 2)) := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_product] at hp
      by_cases hpq : p.1 = p.2
      · rw [hpq, sqd_self]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨dist p.1 p.2,
          Finset.mem_image.mpr ⟨p, Finset.mem_offDiag.mpr ⟨hp.1, hp.2, hpq⟩, rfl⟩,
          (sqd_eq_dist_sq _ _).symm⟩)
    exact (Finset.card_le_card hs).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right Finset.card_image_le 1))
end E43
end
section
namespace Erdos132W
open Finset
open scoped Pointwise
def LemmaOShift : Prop :=
  ∀ [DecidableEq Real.Angle] (a b : ℝ), 0 < a → ¬(a = 1 ∧ b = 0) →
    ∀ (U V : Finset Real.Angle) (φ φ' : Real.Angle),
      ((((U ×ˢ V).filter (fun p =>
          Real.Angle.cos (p.2 - φ') = a * Real.Angle.cos (p.1 - φ) + b)).card : ℕ) : ℝ) ≤
        60 * (((U + U - U).card : ℝ) * ((V + V - V).card : ℝ)) ^ ((1 : ℝ) / 3) + 40
end Erdos132W
namespace Erdos132
open Finset
noncomputable section
open Classical
def distances (X : Finset ℂ) : Finset ℝ :=
  X.offDiag.image (fun p => dist p.1 p.2)
def mult (X : Finset ℂ) (d : ℝ) : ℕ :=
  (X.offDiag.filter (fun p => dist p.1 p.2 = d)).card / 2
def layer (X : Finset ℂ) : Finset ℂ :=
  X.filter (fun p => p ∉ convexHull ℝ ((X.erase p : Finset ℂ) : Set ℂ))
def rare (X : Finset ℂ) : Finset ℝ :=
  (distances X).filter (fun d => mult X d ≤ X.card)
def peel (X : Finset ℂ) : ℕ → Finset ℂ
  | 0 => X
  | i + 1 => peel X i \ layer (peel X i)
end
def CircleBound (k ρ : ℕ) : Prop :=
  ∀ X : Finset ℂ, 3840 ^ 3 * k ^ 10 + 4 * k * ρ ≤ X.card → (rare X).card ≤ ρ →
    ∀ (o : ℂ) (r : ℝ), 0 < r → k * (X.filter (fun z => dist z o = r)).card ≤ X.card
def zeroSet (a b c d e f : ℝ) : Set ℂ :=
  {z | a * z.re ^ 2 + b * z.re * z.im + c * z.im ^ 2 + d * z.re + e * z.im + f = 0}
def ConicBound (C : ℕ) : Prop :=
  ∀ a b c d e f : ℝ,
    (∀ p v : ℂ, v ≠ 0 → ¬ Set.range (fun t : ℝ => p + t • v) ⊆ zeroSet a b c d e f) →
    (∀ (p : ℂ) (r : ℝ), 0 < r → ¬ Metric.sphere p r ⊆ zeroSet a b c d e f) →
    ∀ Y : Finset ℂ, (Y : Set ℂ) ⊆ zeroSet a b c d e f → 2 ≤ Y.card →
      Y.card ^ 4 ≤ C * (distances Y).card ^ 3
def TwoCirclesBound (C : ℕ) : Prop :=
  ∀ (o₁ o₂ : ℂ) (r₁ r₂ : ℝ), o₁ ≠ o₂ → 0 < r₁ → 0 < r₂ →
    ∀ A B : Finset ℂ, (A : Set ℂ) ⊆ Metric.sphere o₁ r₁ → (B : Set ℂ) ⊆ Metric.sphere o₂ r₂ →
      Disjoint A B → A.card = B.card →
      A.card ^ 4 ≤ C * (Finset.image₂ dist A B).card ^ 3
structure OutsideTwo : Prop where
  singleConic : ∃ C : ℕ, 0 < C ∧ ConicBound C
  twoCircles : ∃ C : ℕ, 0 < C ∧ TwoCirclesBound C
end Erdos132
end
section
namespace Erdos132
open Finset
open Classical in
theorem peel_subset (X : Finset ℂ) (i : ℕ) : peel X i ⊆ X := by
  induction i with
  | zero => exact Subset.rfl
  | succ i ih => exact (sdiff_subset : peel X i \ layer (peel X i) ⊆ peel X i).trans ih
theorem FirstStep.mem_zeroSet {a b c d e f : ℝ} {z : ℂ} :
    z ∈ zeroSet a b c d e f ↔
      a * z.re ^ 2 + b * z.re * z.im + c * z.im ^ 2 + d * z.re + e * z.im + f = 0 :=
  Iff.rfl
theorem FirstStep.mem_rare {X : Finset ℂ} {d : ℝ} :
    d ∈ rare X ↔ d ∈ distances X ∧ mult X d ≤ X.card := by
  unfold rare
  exact Finset.mem_filter
end Erdos132
namespace Erdos132.FirstStep
open scoped Classical
theorem dist_sq_coords (x y : ℂ) :
    dist x y ^ 2 = (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring
theorem card_circle_inter_le_two (S : Finset (ℂ))
    (p q : ℂ) (hpq : p ≠ q) (r₁ r₂ : ℝ) :
    (S.filter (fun x => dist x p = r₁ ∧ dist x q = r₂)).card ≤ 2 := by
  by_contra hgt
  have h2lt : 2 < (S.filter (fun x => dist x p = r₁ ∧ dist x q = r₂)).card := by omega
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp h2lt
  have hxp := (Finset.mem_filter.mp hx).2.1
  have hxq := (Finset.mem_filter.mp hx).2.2
  have hyp := (Finset.mem_filter.mp hy).2.1
  have hyq := (Finset.mem_filter.mp hy).2.2
  have hzp := (Finset.mem_filter.mp hz).2.1
  have hzq := (Finset.mem_filter.mp hz).2.2
  have hxp2 : (x.re - p.re) ^ 2 + (x.im - p.im) ^ 2 = r₁ ^ 2 := by
    rw [← dist_sq_coords, hxp]
  have hxq2 : (x.re - q.re) ^ 2 + (x.im - q.im) ^ 2 = r₂ ^ 2 := by
    rw [← dist_sq_coords, hxq]
  have hyp2 : (y.re - p.re) ^ 2 + (y.im - p.im) ^ 2 = r₁ ^ 2 := by
    rw [← dist_sq_coords, hyp]
  have hyq2 : (y.re - q.re) ^ 2 + (y.im - q.im) ^ 2 = r₂ ^ 2 := by
    rw [← dist_sq_coords, hyq]
  have hzp2 : (z.re - p.re) ^ 2 + (z.im - p.im) ^ 2 = r₁ ^ 2 := by
    rw [← dist_sq_coords, hzp]
  have hzq2 : (z.re - q.re) ^ 2 + (z.im - q.im) ^ 2 = r₂ ^ 2 := by
    rw [← dist_sq_coords, hzq]
  set dx := q.re - p.re with hset_dx
  set dy := q.im - p.im with hset_dy
  set a := y.re - x.re with hset_a
  set b := y.im - x.im with hset_b
  set c := z.re - x.re with hset_c
  set d := z.im - x.im with hset_d
  have hdpq : 0 < dx ^ 2 + dy ^ 2 := by
    have hne : dx ≠ 0 ∨ dy ≠ 0 := by
      by_contra h0
      push_neg at h0
      exact hpq (Complex.ext (by linarith only [h0.1, hset_dx]) (by linarith only [h0.2, hset_dy]))
    rcases hne with h0 | h1 <;> positivity
  have hab : 0 < a ^ 2 + b ^ 2 := by
    have hne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h0
      push_neg at h0
      exact hxy (Complex.ext (by linarith only [h0.1, hset_a]) (by linarith only [h0.2, hset_b]))
    rcases hne with h0 | h1 <;> positivity
  have hcd : 0 < c ^ 2 + d ^ 2 := by
    have hne : c ≠ 0 ∨ d ≠ 0 := by
      by_contra h0
      push_neg at h0
      exact hxz (Complex.ext (by linarith only [h0.1, hset_c]) (by linarith only [h0.2, hset_d]))
    rcases hne with h0 | h1 <;> positivity
  have horth1 : dx * a + dy * b = 0 := by
    linear_combination (hyp2 - hxp2 - hyq2 + hxq2) / 2
  have horth2 : dx * c + dy * d = 0 := by
    linear_combination (hzp2 - hxp2 - hzq2 + hxq2) / 2
  have hdet : a * d - b * c = 0 := by
    have h1 : dx * (a * d - b * c) = 0 := by linear_combination d * horth1 - b * horth2
    have h2 : dy * (a * d - b * c) = 0 := by linear_combination -c * horth1 + a * horth2
    have h3 : (dx ^ 2 + dy ^ 2) * (a * d - b * c) = 0 := by linear_combination dx * h1 + dy * h2
    exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt hdpq)
  have hcirc1 : a ^ 2 + b ^ 2 + 2 * (x.re - p.re) * a + 2 * (x.im - p.im) * b = 0 := by
    linear_combination hyp2 - hxp2
  have hcirc2 : c ^ 2 + d ^ 2 + 2 * (x.re - p.re) * c + 2 * (x.im - p.im) * d = 0 := by
    linear_combination hzp2 - hxp2
  have heqA : (a - c) * (a * c + b * d) = 0 := by
    linear_combination c * hcirc1 - a * hcirc2 +
      (2 * (x.im - p.im) + b + d) * hdet
  have heqB : (b - d) * (a * c + b * d) = 0 := by
    linear_combination d * hcirc1 - b * hcirc2 -
      (2 * (x.re - p.re) + a + c) * hdet
  have hdot_sq : (a * c + b * d) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    linear_combination -(a * d - b * c) * hdet
  have hdot_ne : a * c + b * d ≠ 0 := by
    intro h0
    have hpos : 0 < (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := mul_pos hab hcd
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hdot_sq
    linarith only [hdot_sq, hpos]
  have hac : a = c := sub_eq_zero.mp ((mul_eq_zero.mp heqA).resolve_right hdot_ne)
  have hbd : b = d := sub_eq_zero.mp ((mul_eq_zero.mp heqB).resolve_right hdot_ne)
  exact hyz (Complex.ext (by linarith only [hac, hset_a, hset_c]) (by linarith only [hbd, hset_b, hset_d]))
theorem three_neighbor_gt {v a₁ a₂ a₃ w : ℂ} {r : ℝ}
    (hr : 0 < r) (ha₁ : dist a₁ v = r) (ha₂ : dist a₂ v = r) (ha₃ : dist a₃ v = r)
    (hw : dist w a₂ = r) (hwv : w ≠ v)
    (hdet₁ : (a₂.re - v.re) * (a₁.im - v.im) -
      (a₂.im - v.im) * (a₁.re - v.re) < 0)
    (hdet₃ : 0 < (a₂.re - v.re) * (a₃.im - v.im) -
      (a₂.im - v.im) * (a₃.re - v.re)) :
    r < dist w a₁ ∨ r < dist w a₃ := by
  set e0 := a₂.re - v.re with hset_e0
  set e1 := a₂.im - v.im with hset_e1
  set z10 := a₁.re - v.re with hset_z10
  set z11 := a₁.im - v.im with hset_z11
  set z30 := a₃.re - v.re with hset_z30
  set z31 := a₃.im - v.im with hset_z31
  set u0 := w.re - a₂.re with hset_u0
  set u1 := w.im - a₂.im with hset_u1
  have he2 : e0 ^ 2 + e1 ^ 2 = r ^ 2 := by rw [← dist_sq_coords, ha₂]
  have hz12 : z10 ^ 2 + z11 ^ 2 = r ^ 2 := by rw [← dist_sq_coords, ha₁]
  have hz32 : z30 ^ 2 + z31 ^ 2 = r ^ 2 := by rw [← dist_sq_coords, ha₃]
  have hu2 : u0 ^ 2 + u1 ^ 2 = r ^ 2 := by rw [← dist_sq_coords, hw]
  have hwv_pos : 0 < (e0 + u0) ^ 2 + (e1 + u1) ^ 2 := by
    have h : (e0 + u0) ^ 2 + (e1 + u1) ^ 2 = dist w v ^ 2 := by
      rw [dist_sq_coords]; ring
    rw [h]
    exact sq_pos_of_pos (dist_pos.mpr hwv)
  have hru_pos : 0 < r ^ 2 + (e0 * u0 + e1 * u1) := by
    have hexp : (e0 + u0) ^ 2 + (e1 + u1) ^ 2 = 2 * (r ^ 2 + (e0 * u0 + e1 * u1)) := by
      linear_combination he2 + hu2
    linarith only [hwv_pos, hexp]
  have hz1_pos : 0 < r ^ 2 - (e0 * z10 + e1 * z11) := by
    have hexp : (e0 - z10) ^ 2 + (e1 - z11) ^ 2 = 2 * (r ^ 2 - (e0 * z10 + e1 * z11)) := by
      linear_combination he2 + hz12
    have hne : 0 < (e0 - z10) ^ 2 + (e1 - z11) ^ 2 := by
      have h0 : ¬ (e0 = z10 ∧ e1 = z11) := by
        rintro ⟨hx, hy⟩
        have hzero : e0 * z11 - e1 * z10 = 0 := by rw [hx, hy]; ring
        linarith only [hdet₁, hzero]
      by_cases hx : e0 = z10
      · have hy : e1 ≠ z11 := fun h => h0 ⟨hx, h⟩
        have hpos : 0 < (e1 - z11) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy)
        have hnn : 0 ≤ (e0 - z10) ^ 2 := sq_nonneg _
        linarith only [hpos, hnn]
      · have hpos : 0 < (e0 - z10) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
        have hnn : 0 ≤ (e1 - z11) ^ 2 := sq_nonneg _
        linarith only [hpos, hnn]
    linarith only [hne, hexp]
  have hz3_pos : 0 < r ^ 2 - (e0 * z30 + e1 * z31) := by
    have hexp : (e0 - z30) ^ 2 + (e1 - z31) ^ 2 = 2 * (r ^ 2 - (e0 * z30 + e1 * z31)) := by
      linear_combination he2 + hz32
    have hne : 0 < (e0 - z30) ^ 2 + (e1 - z31) ^ 2 := by
      have h0 : ¬ (e0 = z30 ∧ e1 = z31) := by
        rintro ⟨hx, hy⟩
        have hzero : e0 * z31 - e1 * z30 = 0 := by rw [hx, hy]; ring
        linarith only [hdet₃, hzero]
      by_cases hx : e0 = z30
      · have hy : e1 ≠ z31 := fun h => h0 ⟨hx, h⟩
        have hpos : 0 < (e1 - z31) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy)
        have hnn : 0 ≤ (e0 - z30) ^ 2 := sq_nonneg _
        linarith only [hpos, hnn]
      · have hpos : 0 < (e0 - z30) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
        have hnn : 0 ≤ (e1 - z31) ^ 2 := sq_nonneg _
        linarith only [hpos, hnn]
    linarith only [hne, hexp]
  have hid1 : r ^ 2 * (dist w a₁ ^ 2 - r ^ 2) =
      2 * (r ^ 2 + (e0 * u0 + e1 * u1)) * (r ^ 2 - (e0 * z10 + e1 * z11)) -
      2 * (e0 * z11 - e1 * z10) * (e0 * u1 - e1 * u0) := by
    have hdw1 : dist w a₁ ^ 2 = (e0 - z10 + u0) ^ 2 + (e1 - z11 + u1) ^ 2 := by
      rw [dist_sq_coords]; ring
    rw [hdw1]
    linear_combination
      (r ^ 2 + 2 * (z10 * u0 + z11 * u1)) * he2 + r ^ 2 * hz12 + r ^ 2 * hu2
  have hid3 : r ^ 2 * (dist w a₃ ^ 2 - r ^ 2) =
      2 * (r ^ 2 + (e0 * u0 + e1 * u1)) * (r ^ 2 - (e0 * z30 + e1 * z31)) -
      2 * (e0 * z31 - e1 * z30) * (e0 * u1 - e1 * u0) := by
    have hdw3 : dist w a₃ ^ 2 = (e0 - z30 + u0) ^ 2 + (e1 - z31 + u1) ^ 2 := by
      rw [dist_sq_coords]; ring
    rw [hdw3]
    linear_combination
      (r ^ 2 + 2 * (z30 * u0 + z31 * u1)) * he2 + r ^ 2 * hz32 + r ^ 2 * hu2
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  by_cases hsign : 0 ≤ e0 * u1 - e1 * u0
  · left
    have hgt : 0 < r ^ 2 * (dist w a₁ ^ 2 - r ^ 2) := by
      rw [hid1]
      have hterm1 : 0 < 2 * (r ^ 2 + (e0 * u0 + e1 * u1)) * (r ^ 2 - (e0 * z10 + e1 * z11)) := by
        positivity
      have hterm2 : 0 ≤ -(2 * (e0 * z11 - e1 * z10) * (e0 * u1 - e1 * u0)) := by
        nlinarith only [hdet₁, hsign]
      linarith only [hterm1, hterm2]
    have hsq : r ^ 2 < dist w a₁ ^ 2 := by nlinarith only [hr2, hgt]
    nlinarith only [hr, hsq, dist_nonneg (x := w) (y := a₁)]
  · right
    have hgt : 0 < r ^ 2 * (dist w a₃ ^ 2 - r ^ 2) := by
      rw [hid3]
      have hterm1 : 0 < 2 * (r ^ 2 + (e0 * u0 + e1 * u1)) * (r ^ 2 - (e0 * z30 + e1 * z31)) := by
        positivity
      have hterm2 : 0 ≤ -(2 * (e0 * z31 - e1 * z30) * (e0 * u1 - e1 * u0)) := by
        nlinarith only [hdet₃, hsign]
      linarith only [hterm1, hterm2]
    have hsq : r ^ 2 < dist w a₃ ^ 2 := by nlinarith only [hr2, hgt]
    nlinarith only [hr, hsq, dist_nonneg (x := w) (y := a₃)]
theorem det_pos_of_circle_order {c2 s2 c3 s3 R : ℝ}
    (hcs2 : c2 ^ 2 + s2 ^ 2 = R) (hcs3 : c3 ^ 2 + s3 ^ 2 = R)
    (hc3_lt : c3 < c2) (h2pos : 0 < s2) (h3pos : 0 < s3) :
    0 < c2 * s3 - s2 * c3 := by
  by_cases hc2 : 0 ≤ c2
  · by_cases hc3 : 0 ≤ c3
    · have hs_lt : s2 < s3 := by nlinarith
      nlinarith
    · nlinarith
  · have hs_lt : s3 < s2 := by nlinarith
    nlinarith
theorem exists_sandwich_of_three_on_circle {v : ℂ} {r : ℝ}
    (hr : 0 < r) (T : Finset (ℂ)) (hT : 3 ≤ T.card)
    (hdist : ∀ a ∈ T, dist a v = r) :
    ∃ a₁ ∈ T, ∃ a₂ ∈ T, ∃ a₃ ∈ T,
      (a₂.re - v.re) * (a₁.im - v.im) -
        (a₂.im - v.im) * (a₁.re - v.re) < 0 ∧
      0 < (a₂.re - v.re) * (a₃.im - v.im) -
        (a₂.im - v.im) * (a₃.re - v.re) := by
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₀, ha₀⟩ := hTne
  set e0 := a₀.re - v.re with hset_e0
  set e1 := a₀.im - v.im with hset_e1
  have he2 : e0 ^ 2 + e1 ^ 2 = r ^ 2 := by rw [← dist_sq_coords, hdist a₀ ha₀]
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hcol : ∀ x ∈ T,
      e0 * (x.im - v.im) - e1 * (x.re - v.re) = 0 →
      x = a₀ ∨ (x.re - v.re = -e0 ∧ x.im - v.im = -e1) := by
    intro x hx hdet
    have hx2 : (x.re - v.re) ^ 2 + (x.im - v.im) ^ 2 = r ^ 2 := by
      rw [← dist_sq_coords, hdist x hx]
    set x0 := x.re - v.re with hset_x0
    set x1 := x.im - v.im with hset_x1
    have hdot2 : (e0 * x0 + e1 * x1) ^ 2 = (r ^ 2) ^ 2 := by
      calc (e0 * x0 + e1 * x1) ^ 2
          = (e0 * x0 + e1 * x1) ^ 2 + (e0 * x1 - e1 * x0) ^ 2 := by rw [hdet]; ring
        _ = (e0 ^ 2 + e1 ^ 2) * (x0 ^ 2 + x1 ^ 2) := by ring
        _ = (r ^ 2) ^ 2 := by rw [he2, hx2]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdot2 with hpos | hneg
    · left
      have hsq : (x0 - e0) ^ 2 + (x1 - e1) ^ 2 = 0 := by
        linear_combination hx2 + he2 - 2 * hpos
      have h0 : x0 - e0 = 0 := by nlinarith only [hsq]
      have h1 : x1 - e1 = 0 := by nlinarith only [hsq]
      exact Complex.ext (by linarith only [h0, hset_x0, hset_e0]) (by linarith only [h1, hset_x1, hset_e1])
    · right
      have hsq : (x0 + e0) ^ 2 + (x1 + e1) ^ 2 = 0 := by
        linear_combination hx2 + he2 + 2 * hneg
      have h0 : x0 + e0 = 0 := by nlinarith only [hsq]
      have h1 : x1 + e1 = 0 := by nlinarith only [hsq]
      exact ⟨by linarith only [h0], by linarith only [h1]⟩
  by_cases hant : ∃ b ∈ T, b.re - v.re = -e0 ∧ b.im - v.im = -e1
  · obtain ⟨b, hb, hb0, hb1⟩ := hant
    have hba0 : b ≠ a₀ := by
      intro heq
      have h0 : e0 = -e0 := by rw [← hb0, heq]
      have h1 : e1 = -e1 := by rw [← hb1, heq]
      have he0z : e0 = 0 := by linarith only [h0]
      have he1z : e1 = 0 := by linarith only [h1]
      rw [he0z, he1z] at he2
      nlinarith only [he2, hr2]
    have hrem : ((T.erase a₀).erase b).Nonempty := by
      rw [← Finset.card_pos]
      have hb' : b ∈ T.erase a₀ := Finset.mem_erase.mpr ⟨hba0, hb⟩
      rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha₀]
      omega
    obtain ⟨a₂, ha₂'⟩ := hrem
    have ha₂b : a₂ ≠ b := (Finset.mem_erase.mp ha₂').1
    have ha₂0 : a₂ ≠ a₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha₂').2).1
    have ha₂ : a₂ ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp ha₂').2).2
    have hne : (a₂.re - v.re) * e1 - (a₂.im - v.im) * e0 ≠ 0 := by
      intro hz
      rcases hcol a₂ ha₂ (by linarith only [hz]) with rfl | ⟨h0, h1⟩
      · exact ha₂0 rfl
      · exact ha₂b (Complex.ext (by linarith only [h0, hb0]) (by linarith only [h1, hb1]))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨a₀, ha₀, a₂, ha₂, b, hb, hlt, ?_⟩
      rw [hb0, hb1]; linarith only [hlt]
    · refine ⟨b, hb, a₂, ha₂, a₀, ha₀, ?_, hgt⟩
      rw [hb0, hb1]; linarith only [hgt]
  · push_neg at hant
    let T' := T.erase a₀
    have hT'card : 2 ≤ T'.card := by
      rw [Finset.card_erase_of_mem ha₀]; omega
    have hdet_ne : ∀ x ∈ T', e0 * (x.im - v.im) - e1 * (x.re - v.re) ≠ 0 := by
      intro x hx hz
      have hxm := Finset.mem_erase.mp hx
      rcases hcol x hxm.2 hz with rfl | ⟨h0, h1⟩
      · exact hxm.1 rfl
      · exact hant x hxm.2 h0 h1
    by_cases hboth :
        (∃ a₁ ∈ T', e0 * (a₁.im - v.im) - e1 * (a₁.re - v.re) < 0) ∧
        (∃ a₃ ∈ T', 0 < e0 * (a₃.im - v.im) - e1 * (a₃.re - v.re))
    · obtain ⟨⟨a₁, ha₁, h1⟩, ⟨a₃, ha₃, h3⟩⟩ := hboth
      exact ⟨a₁, (Finset.mem_erase.mp ha₁).2, a₀, ha₀, a₃, (Finset.mem_erase.mp ha₃).2, h1, h3⟩
    · have hT'ne : T'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a₂, ha₂', hmax⟩ := Finset.exists_max_image T'
        (fun x => e0 * (x.re - v.re) + e1 * (x.im - v.im)) hT'ne
      have hrem : (T'.erase a₂).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ha₂']; omega
      obtain ⟨a₃, ha₃'⟩ := hrem
      have ha₃2 : a₃ ≠ a₂ := (Finset.mem_erase.mp ha₃').1
      have ha₃T' : a₃ ∈ T' := (Finset.mem_erase.mp ha₃').2
      have ha₂T : a₂ ∈ T := (Finset.mem_erase.mp ha₂').2
      have ha₃T : a₃ ∈ T := (Finset.mem_erase.mp ha₃T').2
      set c2 := e0 * (a₂.re - v.re) + e1 * (a₂.im - v.im) with hset_c2
      set s2 := e0 * (a₂.im - v.im) - e1 * (a₂.re - v.re) with hset_s2
      set c3 := e0 * (a₃.re - v.re) + e1 * (a₃.im - v.im) with hset_c3
      set s3 := e0 * (a₃.im - v.im) - e1 * (a₃.re - v.re) with hset_s3
      have hc3_le : c3 ≤ c2 := hmax a₃ ha₃T'
      have hcs2 : c2 ^ 2 + s2 ^ 2 = (r ^ 2) ^ 2 := by
        have h2 : (a₂.re - v.re) ^ 2 + (a₂.im - v.im) ^ 2 = r ^ 2 := by
          rw [← dist_sq_coords, hdist a₂ ha₂T]
        calc c2 ^ 2 + s2 ^ 2
            = (e0 ^ 2 + e1 ^ 2) *
              ((a₂.re - v.re) ^ 2 + (a₂.im - v.im) ^ 2) := by ring
          _ = (r ^ 2) ^ 2 := by rw [he2, h2]; ring
      have hcs3 : c3 ^ 2 + s3 ^ 2 = (r ^ 2) ^ 2 := by
        have h3 : (a₃.re - v.re) ^ 2 + (a₃.im - v.im) ^ 2 = r ^ 2 := by
          rw [← dist_sq_coords, hdist a₃ ha₃T]
        calc c3 ^ 2 + s3 ^ 2
            = (e0 ^ 2 + e1 ^ 2) *
              ((a₃.re - v.re) ^ 2 + (a₃.im - v.im) ^ 2) := by ring
          _ = (r ^ 2) ^ 2 := by rw [he2, h3]; ring
      have hdet23 : r ^ 2 * ((a₂.re - v.re) * (a₃.im - v.im) -
          (a₂.im - v.im) * (a₃.re - v.re)) = c2 * s3 - s2 * c3 := by
        rw [← he2]; ring
      have hsame_pos_or_neg : (0 < s2 ∧ 0 < s3) ∨ (s2 < 0 ∧ s3 < 0) := by
        have hs2ne := hdet_ne a₂ ha₂'
        have hs3ne := hdet_ne a₃ ha₃T'
        rcases lt_or_gt_of_ne hs2ne with h2neg | h2pos
        · rcases lt_or_gt_of_ne hs3ne with h3neg | h3pos
          · exact Or.inr ⟨h2neg, h3neg⟩
          · exact False.elim (hboth ⟨⟨a₂, ha₂', h2neg⟩, ⟨a₃, ha₃T', h3pos⟩⟩)
        · rcases lt_or_gt_of_ne hs3ne with h3neg | h3pos
          · exact False.elim (hboth ⟨⟨a₃, ha₃T', h3neg⟩, ⟨a₂, ha₂', h2pos⟩⟩)
          · exact Or.inl ⟨h2pos, h3pos⟩
      have hc3_lt : c3 < c2 := by
        refine lt_of_le_of_ne hc3_le fun heqc => ?_
        have hs_eq : s3 = s2 := by
          have hsq : s3 ^ 2 = s2 ^ 2 := by linear_combination hcs3 - hcs2 - (c3 + c2) * heqc
          rcases hsame_pos_or_neg with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> nlinarith only [hsq, h2, h3]
        have hd0 : e0 * (a₃.re - a₂.re) + e1 * (a₃.im - a₂.im) = 0 := by
          linear_combination heqc
        have hd1 : e0 * (a₃.im - a₂.im) - e1 * (a₃.re - a₂.re) = 0 := by
          linear_combination hs_eq
        have hsq0 : r ^ 2 * ((a₃.re - a₂.re) ^ 2 + (a₃.im - a₂.im) ^ 2) = 0 := by
          calc r ^ 2 * ((a₃.re - a₂.re) ^ 2 + (a₃.im - a₂.im) ^ 2)
              = (e0 ^ 2 + e1 ^ 2) *
                ((a₃.re - a₂.re) ^ 2 + (a₃.im - a₂.im) ^ 2) := by rw [he2]
            _ = (e0 * (a₃.re - a₂.re) + e1 * (a₃.im - a₂.im)) ^ 2 +
                (e0 * (a₃.im - a₂.im) - e1 * (a₃.re - a₂.re)) ^ 2 := by ring
            _ = 0 := by rw [hd0, hd1]; ring
        have hzero : (a₃.re - a₂.re) ^ 2 + (a₃.im - a₂.im) ^ 2 = 0 :=
          (mul_eq_zero.mp hsq0).resolve_left (ne_of_gt hr2)
        have h0 : a₃.re - a₂.re = 0 := by nlinarith only [hzero]
        have h1 : a₃.im - a₂.im = 0 := by nlinarith only [hzero]
        exact ha₃2 (Complex.ext (by linarith only [h0]) (by linarith only [h1]))
      rcases hsame_pos_or_neg with ⟨h2pos, h3pos⟩ | ⟨h2neg, h3neg⟩
      · have hcs_pos : 0 < c2 * s3 - s2 * c3 :=
          det_pos_of_circle_order hcs2 hcs3 hc3_lt h2pos h3pos
        refine ⟨a₀, ha₀, a₂, ha₂T, a₃, ha₃T, ?_, ?_⟩
        · change (a₂.re - v.re) * e1 - (a₂.im - v.im) * e0 < 0
          linarith only [h2pos, hset_s2]
        · exact pos_of_mul_pos_right (hdet23.symm ▸ hcs_pos) (le_of_lt hr2)
      · have hcs_pos' : 0 < c2 * (-s3) - (-s2) * c3 :=
          det_pos_of_circle_order (R := (r ^ 2) ^ 2)
            (by rw [neg_sq]; exact hcs2) (by rw [neg_sq]; exact hcs3)
            hc3_lt (neg_pos.mpr h2neg) (neg_pos.mpr h3neg)
        have hcs_neg : c2 * s3 - s2 * c3 < 0 := by linarith only [hcs_pos']
        refine ⟨a₃, ha₃T, a₂, ha₂T, a₀, ha₀, ?_, ?_⟩
        · have hneg' : 0 < r ^ 2 * (-((a₂.re - v.re) * (a₃.im - v.im) -
              (a₂.im - v.im) * (a₃.re - v.re))) := by
            linarith only [hdet23, hcs_neg]
          have hpos' := pos_of_mul_pos_right hneg' (le_of_lt hr2)
          linarith only [hpos']
        · change 0 < (a₂.re - v.re) * e1 - (a₂.im - v.im) * e0
          linarith only [h2neg, hset_s2]
theorem deg_le_of_sandwich {S : Finset (ℂ)}
    {d : ℝ} (hd : 0 < d) {m : ℕ}
    (hm : ((S.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card ≤ m)
    {v a₁ a₂ a₃ : ℂ}
    (hv : v ∈ S) (ha₁ : a₁ ∈ S) (_ha₂ : a₂ ∈ S) (ha₃ : a₃ ∈ S)
    (hd₁ : dist a₁ v = d) (hd₂ : dist a₂ v = d) (hd₃ : dist a₃ v = d)
    (hdet₁ : (a₂.re - v.re) * (a₁.im - v.im) -
      (a₂.im - v.im) * (a₁.re - v.re) < 0)
    (hdet₃ : 0 < (a₂.re - v.re) * (a₃.im - v.im) -
      (a₂.im - v.im) * (a₃.re - v.re)) :
    (S.filter (fun w => dist a₂ w = d)).card ≤ 4 * m + 1 := by
  let U := (S.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')
  have hUm : U.card ≤ m := hm
  let N := (S.filter (fun w => dist a₂ w = d)).erase v
  have ha₂₁ : a₂ ≠ a₁ := by
    intro h; rw [h] at hdet₁; linarith only [hdet₁]
  have ha₂₃ : a₂ ≠ a₃ := by
    intro h; rw [h] at hdet₃; linarith only [hdet₃]
  have hvmem : v ∈ S.filter (fun w => dist a₂ w = d) :=
    Finset.mem_filter.mpr ⟨hv, hd₂⟩
  have hsub : N ⊆ (S.filter (fun w => dist w a₂ = d ∧ dist w a₁ ∈ U)) ∪
      (S.filter (fun w => dist w a₂ = d ∧ dist w a₃ ∈ U)) := by
    intro w hw
    have hwm := Finset.mem_erase.mp hw
    have hwv : w ≠ v := hwm.1
    have hwf := Finset.mem_filter.mp hwm.2
    have hwa₂ : dist w a₂ = d := (dist_comm w a₂).trans hwf.2
    rcases three_neighbor_gt hd hd₁ hd₂ hd₃ hwa₂ hwv hdet₁ hdet₃ with hgt1 | hgt3
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwf.1, hwa₂, ?_⟩)
      have hne1 : w ≠ a₁ := dist_pos.mp (lt_trans hd hgt1)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(w, a₁), Finset.mem_offDiag.mpr ⟨hwf.1, ha₁, hne1⟩, rfl⟩, hgt1⟩
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwf.1, hwa₂, ?_⟩)
      have hne3 : w ≠ a₃ := dist_pos.mp (lt_trans hd hgt3)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(w, a₃), Finset.mem_offDiag.mpr ⟨hwf.1, ha₃, hne3⟩, rfl⟩, hgt3⟩
  have hbound : ∀ a ∈ S, a₂ ≠ a →
      (S.filter (fun w => dist w a₂ = d ∧ dist w a ∈ U)).card ≤ 2 * U.card := by
    intro a _ hne
    have hsplit : (S.filter (fun w => dist w a₂ = d ∧ dist w a ∈ U)).card =
        ∑ d' ∈ U, (S.filter (fun w => dist w a₂ = d ∧ dist w a = d')).card := by
      let S₀ := S.filter (fun w => dist w a₂ = d)
      have h1 : S.filter (fun w => dist w a₂ = d ∧ dist w a ∈ U) =
          S₀.filter (fun w => dist w a ∈ U) := by
        ext w; simp [S₀, and_assoc]
      rw [h1, ← Finset.sum_card_fiberwise_eq_card_filter]
      refine Finset.sum_congr rfl fun d' _ => ?_
      congr 1; ext w; simp [S₀, and_assoc]
    rw [hsplit]
    calc ∑ d' ∈ U, (S.filter (fun w => dist w a₂ = d ∧ dist w a = d')).card
        ≤ ∑ _d' ∈ U, 2 := Finset.sum_le_sum fun d' _ =>
          card_circle_inter_le_two S a₂ a hne d d'
      _ = 2 * U.card := by simp [mul_comm]
  have hN : N.card ≤ 4 * U.card := by
    calc N.card
        ≤ ((S.filter (fun w => dist w a₂ = d ∧ dist w a₁ ∈ U)) ∪
            (S.filter (fun w => dist w a₂ = d ∧ dist w a₃ ∈ U))).card :=
          Finset.card_le_card hsub
      _ ≤ (S.filter (fun w => dist w a₂ = d ∧ dist w a₁ ∈ U)).card +
          (S.filter (fun w => dist w a₂ = d ∧ dist w a₃ ∈ U)).card :=
          Finset.card_union_le _ _
      _ ≤ 2 * U.card + 2 * U.card :=
          Nat.add_le_add (hbound a₁ ha₁ ha₂₁) (hbound a₃ ha₃ ha₂₃)
      _ = 4 * U.card := by ring
  have hcard : (S.filter (fun w => dist a₂ w = d)).card = N.card + 1 :=
    (Finset.card_erase_add_one hvmem).symm
  omega
theorem offDiag_dist_card_le_of_upper_rank (n : ℕ) :
    ∀ (S : Finset (ℂ)) (d : ℝ) (m : ℕ),
      S.card = n → 0 < d →
      ((S.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card ≤ m →
      (S.offDiag.filter (fun p => dist p.1 p.2 = d)).card ≤ 2 * (4 * m + 1) * S.card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S d m hScard hd hm
    by_cases hdeg : ∀ v ∈ S, (S.filter (fun u => dist v u = d)).card ≤ 2
    · have hsum : (S.offDiag.filter (fun p => dist p.1 p.2 = d)).card =
          ∑ v ∈ S, (S.filter (fun u => dist v u = d)).card := by
        have hfilt : (S.offDiag.filter (fun p => dist p.1 p.2 = d)).filter
            (fun p => p.1 ∈ S) = S.offDiag.filter (fun p => dist p.1 p.2 = d) := by
          ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_offDiag]; tauto
        rw [← hfilt, ← Finset.sum_card_fiberwise_eq_card_filter
          (s := S.offDiag.filter (fun p => dist p.1 p.2 = d)) (t := S) (g := Prod.fst)]
        refine Finset.sum_congr rfl fun v hv => ?_
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro ⟨x, y⟩ hp
          have h1 := Finset.mem_filter.mp hp
          have h2 := Finset.mem_filter.mp h1.1
          have h3 := Finset.mem_offDiag.mp h2.1
          have hxv : x = v := h1.2
          rw [hxv] at h2
          exact Finset.mem_filter.mpr ⟨h3.2.1, h2.2⟩
        · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
          have hx₁ : x₁ = v := (Finset.mem_filter.mp hp₁).2
          have hx₂ : x₂ = v := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext (hx₁.trans hx₂.symm) hEq
        · intro u hu
          have huf := Finset.mem_filter.mp hu
          have hvu : v ≠ u := dist_pos.mp (huf.2.symm ▸ hd)
          exact ⟨(v, u), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hv, huf.1, hvu⟩, huf.2⟩, rfl⟩, rfl⟩
      rw [hsum]
      calc ∑ v ∈ S, (S.filter (fun u => dist v u = d)).card
          ≤ ∑ _v ∈ S, 2 := Finset.sum_le_sum fun v hv => hdeg v hv
        _ = 2 * S.card := by simp [mul_comm]
        _ ≤ 2 * (4 * m + 1) * S.card := by
            have : 2 ≤ 2 * (4 * m + 1) := by omega
            exact Nat.mul_le_mul_right S.card this
    · push_neg at hdeg
      obtain ⟨v, hv, hv3⟩ := hdeg
      let T := S.filter (fun u => dist u v = d)
      have hTcard : 3 ≤ T.card := by
        have hEq : T = S.filter (fun u => dist v u = d) := by
          ext u; simp [T, dist_comm]
        rw [hEq]; omega
      have hTdist : ∀ a ∈ T, dist a v = d := fun a ha => (Finset.mem_filter.mp ha).2
      obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, hdet₁, hdet₃⟩ :=
        exists_sandwich_of_three_on_circle hd T hTcard hTdist
      have ha₁S : a₁ ∈ S := (Finset.mem_filter.mp ha₁).1
      have ha₂S : a₂ ∈ S := (Finset.mem_filter.mp ha₂).1
      have ha₃S : a₃ ∈ S := (Finset.mem_filter.mp ha₃).1
      have hdeg2 : (S.filter (fun w => dist a₂ w = d)).card ≤ 4 * m + 1 :=
        deg_le_of_sandwich hd hm hv ha₁S ha₂S ha₃S (hTdist a₁ ha₁) (hTdist a₂ ha₂)
          (hTdist a₃ ha₃) hdet₁ hdet₃
      let S' := S.erase a₂
      have hS'card : S'.card < n := by
        rw [← hScard, Finset.card_erase_of_mem ha₂S]
        have : 1 ≤ S.card := Finset.one_le_card.mpr ⟨a₂, ha₂S⟩
        omega
      have hm' : ((S'.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card ≤ m := by
        refine (Finset.card_le_card ?_).trans hm
        intro x hx
        have hxm := Finset.mem_filter.mp hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxm.1
        have hpo := Finset.mem_offDiag.mp hp
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨p, Finset.mem_offDiag.mpr
            ⟨Finset.mem_of_mem_erase hpo.1, Finset.mem_of_mem_erase hpo.2.1, hpo.2.2⟩, rfl⟩,
          hxm.2⟩
      have hIH := ih S'.card hS'card S' d m rfl hd hm'
      let E := S.offDiag.filter (fun p => dist p.1 p.2 = d)
      let E' := S'.offDiag.filter (fun p => dist p.1 p.2 = d)
      let E1 := E.filter (fun p => p.1 = a₂)
      let E2 := E.filter (fun p => p.2 = a₂)
      have hE'le : E'.card ≤ 2 * (4 * m + 1) * S'.card := hIH
      have hEsub : E ⊆ E' ∪ (E1 ∪ E2) := by
        intro ⟨x, y⟩ hp
        have hpf := Finset.mem_filter.mp hp
        have hpo := Finset.mem_offDiag.mp hpf.1
        by_cases hx : x = a₂
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hp, hx⟩))
        · by_cases hy : y = a₂
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hp, hy⟩))
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_offDiag.mpr
                ⟨Finset.mem_erase.mpr ⟨hx, hpo.1⟩, Finset.mem_erase.mpr ⟨hy, hpo.2.1⟩, hpo.2.2⟩,
              hpf.2⟩)
      have hE1 : E1.card ≤ (S.filter (fun w => dist a₂ w = d)).card := by
        refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
        · intro ⟨x, y⟩ hp
          have h1 := Finset.mem_filter.mp hp
          have h2 := Finset.mem_filter.mp h1.1
          have h3 := Finset.mem_offDiag.mp h2.1
          have hx : x = a₂ := h1.2
          rw [hx] at h2
          exact Finset.mem_filter.mpr ⟨h3.2.1, h2.2⟩
        · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
          have hx₁ : x₁ = a₂ := (Finset.mem_filter.mp hp₁).2
          have hx₂ : x₂ = a₂ := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext (hx₁.trans hx₂.symm) hEq
      have hE2 : E2.card ≤ (S.filter (fun w => dist a₂ w = d)).card := by
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro ⟨x, y⟩ hp
          have h1 := Finset.mem_filter.mp hp
          have h2 := Finset.mem_filter.mp h1.1
          have h3 := Finset.mem_offDiag.mp h2.1
          have hy : y = a₂ := h1.2
          rw [hy] at h2
          exact Finset.mem_filter.mpr ⟨h3.1, (dist_comm a₂ x).trans h2.2⟩
        · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
          have hy₁ : y₁ = a₂ := (Finset.mem_filter.mp hp₁).2
          have hy₂ : y₂ = a₂ := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext hEq (hy₁.trans hy₂.symm)
      have hScard_eq : S'.card + 1 = S.card := Finset.card_erase_add_one ha₂S
      calc E.card
          ≤ (E' ∪ (E1 ∪ E2)).card := Finset.card_le_card hEsub
        _ ≤ E'.card + (E1 ∪ E2).card := Finset.card_union_le _ _
        _ ≤ E'.card + (E1.card + E2.card) :=
            Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ 2 * (4 * m + 1) * S'.card + ((4 * m + 1) + (4 * m + 1)) := by omega
        _ = 2 * (4 * m + 1) * (S'.card + 1) := by ring
        _ = 2 * (4 * m + 1) * S.card := by rw [hScard_eq]
theorem topK_card (D : Finset ℝ) {k : ℕ} (hk : k ≤ D.card) :
    (D.filter (fun d => (D.filter (fun d' => d < d')).card < k)).card = k := by
  let rank : ℝ → ℕ := fun d => (D.filter (fun d' => d < d')).card
  have hinj : Set.InjOn rank D := by
    intro a ha b hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hssub : D.filter (fun d' => b < d') ⊂ D.filter (fun d' => a < d') := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro x hx
          have hm := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hm.1, lt_trans hlt hm.2⟩
        · intro heq
          have hb_in : b ∈ D.filter (fun d' => a < d') := Finset.mem_filter.mpr ⟨hb, hlt⟩
          rw [← heq] at hb_in
          exact lt_irrefl b (Finset.mem_filter.mp hb_in).2
      have hcard_lt : rank b < rank a := Finset.card_lt_card hssub
      omega
    · have hssub : D.filter (fun d' => a < d') ⊂ D.filter (fun d' => b < d') := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro x hx
          have hm := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hm.1, lt_trans hgt hm.2⟩
        · intro heq
          have ha_in : a ∈ D.filter (fun d' => b < d') := Finset.mem_filter.mpr ⟨ha, hgt⟩
          rw [← heq] at ha_in
          exact lt_irrefl a (Finset.mem_filter.mp ha_in).2
      have hcard_lt : rank a < rank b := Finset.card_lt_card hssub
      omega
  have hmaps : D.image rank ⊆ Finset.range D.card := by
    intro r hr
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hr
    refine Finset.mem_range.mpr ?_
    have hssub : D.filter (fun d' => d < d') ⊂ D := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have hdin : d ∈ D.filter (fun d' => d < d') := heq.symm ▸ hd
      exact lt_irrefl d (Finset.mem_filter.mp hdin).2
    exact Finset.card_lt_card hssub
  have himg_eq : D.image rank = Finset.range D.card := by
    refine Finset.eq_of_subset_of_card_le hmaps ?_
    rw [Finset.card_range, Finset.card_image_of_injOn hinj]
  have hfilt_img : (D.filter (fun d => rank d < k)).image rank = Finset.range k := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨d, ⟨_, hlt⟩, rfl⟩; exact hlt
    · intro hrk
      have hmem : r ∈ D.image rank := by
        rw [himg_eq]; exact Finset.mem_range.mpr (lt_of_lt_of_le hrk hk)
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hmem
      exact ⟨d, ⟨hd, hrk⟩, rfl⟩
  have hinj' : Set.InjOn rank (D.filter (fun d => rank d < k)) :=
    hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  calc (D.filter (fun d => rank d < k)).card
      = ((D.filter (fun d => rank d < k)).image rank).card :=
        (Finset.card_image_of_injOn hinj').symm
    _ = (Finset.range k).card := by rw [hfilt_img]
    _ = k := Finset.card_range k
theorem exists_dist_gt_of_mem_convexHull_erase {S : Finset ℂ} {x y : ℂ}
    (hx : x ∈ convexHull ℝ ((S.erase x : Finset ℂ) : Set ℂ)) :
    ∃ u ∈ S.erase x, dist x y < dist u y := by
  let t := S.erase x
  rw [Finset.convexHull_eq] at hx
  obtain ⟨w, hw0, hwsum, hcm⟩ := hx
  rw [Finset.centerMass_eq_of_sum_1 t id hwsum] at hcm
  have hre : ∑ u ∈ t, w u * u.re = x.re := by
    have hi := congrArg Complex.re hcm
    simpa [Complex.re_sum, Complex.smul_re, smul_eq_mul] using hi
  have him : ∑ u ∈ t, w u * u.im = x.im := by
    have hi := congrArg Complex.im hcm
    simpa [Complex.im_sum, Complex.smul_im, smul_eq_mul] using hi
  have hdiff0 : ∑ u ∈ t, w u * (u.re - x.re) = 0 := by
    have : ∑ u ∈ t, w u * (u.re - x.re) =
        (∑ u ∈ t, w u * u.re) - (∑ u ∈ t, w u) * x.re := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [this, hre, hwsum, one_mul, sub_self]
  have hdiff1 : ∑ u ∈ t, w u * (u.im - x.im) = 0 := by
    have : ∑ u ∈ t, w u * (u.im - x.im) =
        (∑ u ∈ t, w u * u.im) - (∑ u ∈ t, w u) * x.im := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [this, him, hwsum, one_mul, sub_self]
  have hvar : ∑ u ∈ t, w u * dist u y ^ 2 =
      dist x y ^ 2 + ∑ u ∈ t, w u * dist u x ^ 2 := by
    have hpt : ∀ u ∈ t, w u * dist u y ^ 2 =
        w u * dist x y ^ 2 + w u * dist u x ^ 2 +
        2 * (x.re - y.re) * (w u * (u.re - x.re)) +
        2 * (x.im - y.im) * (w u * (u.im - x.im)) := by
      intro u _
      rw [dist_sq_coords u y, dist_sq_coords x y, dist_sq_coords u x]
      ring
    calc ∑ u ∈ t, w u * dist u y ^ 2
        = ∑ u ∈ t, (w u * dist x y ^ 2 + w u * dist u x ^ 2 +
            2 * (x.re - y.re) * (w u * (u.re - x.re)) +
            2 * (x.im - y.im) * (w u * (u.im - x.im))) :=
          Finset.sum_congr rfl hpt
      _ = (∑ u ∈ t, w u) * dist x y ^ 2 + (∑ u ∈ t, w u * dist u x ^ 2) +
          2 * (x.re - y.re) * (∑ u ∈ t, w u * (u.re - x.re)) +
          2 * (x.im - y.im) * (∑ u ∈ t, w u * (u.im - x.im)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      _ = dist x y ^ 2 + ∑ u ∈ t, w u * dist u x ^ 2 := by
          rw [hwsum, one_mul, hdiff0, hdiff1]; ring
  have hexpos : ∃ u₀ ∈ t, 0 < w u₀ := by
    by_contra hall
    push_neg at hall
    have hz : ∑ u ∈ t, w u = 0 :=
      Finset.sum_eq_zero fun u hu => le_antisymm (hall u hu) (hw0 u hu)
    linarith only [hwsum, hz]
  obtain ⟨u₀, hu₀, hwu₀⟩ := hexpos
  have hu₀_ne : u₀ ≠ x := (Finset.mem_erase.mp hu₀).1
  have hvar_pos : 0 < ∑ u ∈ t, w u * dist u x ^ 2 := by
    have hterm_pos : 0 < w u₀ * dist u₀ x ^ 2 :=
      mul_pos hwu₀ (sq_pos_of_pos (dist_pos.mpr hu₀_ne))
    have hle : w u₀ * dist u₀ x ^ 2 ≤ ∑ u ∈ t, w u * dist u x ^ 2 :=
      Finset.single_le_sum (f := fun u => w u * dist u x ^ 2)
        (fun u hu => mul_nonneg (hw0 u hu) (sq_nonneg _)) hu₀
    linarith only [hterm_pos, hle]
  have hstrict : dist x y ^ 2 < ∑ u ∈ t, w u * dist u y ^ 2 := by
    linarith only [hvar, hvar_pos]
  by_contra hnone
  push_neg at hnone
  have hle : ∑ u ∈ t, w u * dist u y ^ 2 ≤ dist x y ^ 2 := by
    calc ∑ u ∈ t, w u * dist u y ^ 2
        ≤ ∑ u ∈ t, w u * dist x y ^ 2 := by
          refine Finset.sum_le_sum fun u hu => ?_
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ dist_nonneg (hnone u hu) 2) (hw0 u hu)
      _ = (∑ u ∈ t, w u) * dist x y ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = dist x y ^ 2 := by rw [hwsum, one_mul]
  linarith only [hstrict, hle]
theorem mem_layer {Y : Finset ℂ} {x : ℂ} :
    x ∈ layer Y ↔ x ∈ Y ∧ x ∉ convexHull ℝ ((Y.erase x : Finset ℂ) : Set ℂ) :=
  Finset.mem_filter
theorem mem_convexHull_erase_of_not_mem_layer {Y : Finset ℂ} {x : ℂ} (hx : x ∈ Y)
    (hl : x ∉ layer Y) : x ∈ convexHull ℝ ((Y.erase x : Finset ℂ) : Set ℂ) := by
  by_contra h
  exact hl (mem_layer.mpr ⟨hx, h⟩)
theorem upper_rank_ge_of_mem_peel (X : Finset ℂ) :
    ∀ (k : ℕ) {x y : ℂ}, x ∈ peel X k → y ∈ X →
      k ≤ ((X.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => dist x y < d')).card := by
  intro k
  induction k with
  | zero => intro _ _ _ _; exact Nat.zero_le _
  | succ k ih =>
    intro x y hx hy
    have hx' : x ∈ peel X k \ layer (peel X k) := hx
    obtain ⟨hxR, hxl⟩ := Finset.mem_sdiff.mp hx'
    obtain ⟨u, hu, hgt⟩ := exists_dist_gt_of_mem_convexHull_erase (y := y)
      (mem_convexHull_erase_of_not_mem_layer hxR hxl)
    have huR : u ∈ peel X k := Finset.mem_of_mem_erase hu
    have huA : u ∈ X := peel_subset X k huR
    have hIH := ih huR hy
    let D := X.offDiag.image (fun p => dist p.1 p.2)
    have huy_ne : u ≠ y := dist_pos.mp (lt_of_le_of_lt dist_nonneg hgt)
    have hduy_mem : dist u y ∈ D :=
      Finset.mem_image.mpr ⟨(u, y), Finset.mem_offDiag.mpr ⟨huA, hy, huy_ne⟩, rfl⟩
    have hsub : insert (dist u y) (D.filter (fun d' => dist u y < d')) ⊆
        D.filter (fun d' => dist x y < d') := by
      intro d' hd'
      rcases Finset.mem_insert.mp hd' with rfl | hd''
      · exact Finset.mem_filter.mpr ⟨hduy_mem, hgt⟩
      · have hm := Finset.mem_filter.mp hd''
        exact Finset.mem_filter.mpr ⟨hm.1, lt_trans hgt hm.2⟩
    have hnotmem : dist u y ∉ D.filter (fun d' => dist u y < d') := by
      simp
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotmem] at hcard
    dsimp only [D] at hcard
    omega
theorem card_sdiff_peel_le (X : Finset ℂ) (k : ℕ) :
    (X \ peel X k).card ≤ ∑ i ∈ Finset.range k, (layer (peel X i)).card := by
  induction k with
  | zero => simp [peel]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsub : X \ peel X (k + 1) ⊆ (X \ peel X k) ∪ layer (peel X k) := by
      intro x hx
      obtain ⟨hxX, hxn⟩ := Finset.mem_sdiff.mp hx
      by_cases hxP : x ∈ peel X k
      · refine Finset.mem_union_right _ ?_
        by_contra hxl
        exact hxn (Finset.mem_sdiff.mpr ⟨hxP, hxl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxX, hxP⟩)
    calc (X \ peel X (k + 1)).card
        ≤ ((X \ peel X k) ∪ layer (peel X k)).card := Finset.card_le_card hsub
      _ ≤ (X \ peel X k).card + (layer (peel X k)).card := Finset.card_union_le _ _
      _ ≤ ∑ i ∈ Finset.range k, (layer (peel X i)).card + (layer (peel X k)).card :=
        Nat.add_le_add_right ih _
theorem mem_distances {X : Finset ℂ} {d : ℝ} :
    d ∈ distances X ↔ ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ dist a b = d := by
  unfold distances
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hp
    exact ⟨p.1, h1, p.2, h2, h3, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩
theorem distances_eq (X : Finset ℂ) :
    distances X = X.offDiag.image (fun p => dist p.1 p.2) := rfl
theorem card_ordered_eq_two_mul_card_unordered {α : Type*} (X : Finset α) (f : α → α → ℝ)
    (hf : ∀ a b, f a b = f b a) (hf0 : ∀ a, f a a = 0) {d : ℝ} (hd : d ≠ 0)
    (S : Finset (α × α)) (hS : ∀ p, p ∈ S ↔ p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 ≠ p.2 ∧ f p.1 p.2 = d)
    (T : Finset (Sym2 α)) (hT : ∀ a b, s(a, b) ∈ T ↔ a ∈ X ∧ b ∈ X ∧ f a b = d) :
    S.card = 2 * T.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : α × α => s(p.1, p.2)) (t := T),
    Finset.sum_const_nat (m := 2), mul_comm]
  · intro z hz
    revert hz
    refine Sym2.ind (fun a b => ?_) z
    intro hz
    have h := (hT a b).mp hz
    have hab : a ≠ b := by
      rintro rfl
      exact hd (h.2.2 ▸ hf0 a)
    have hcard2 : ∀ F : Finset (α × α), (∀ p, p ∈ F ↔ (p = (a, b) ∨ p = (b, a))) → F.card = 2 := by
      intro F hF
      have hF' : F = {(a, b), (b, a)} := by
        ext p
        rw [hF, Finset.mem_insert, Finset.mem_singleton]
      rw [hF', Finset.card_pair]
      exact fun h => hab (Prod.mk.inj h).1
    apply hcard2
    rintro ⟨x, y⟩
    simp only [Finset.mem_filter, hS, Sym2.eq_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨_, h'⟩
      exact h'
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨h.1, h.2.1, hab, h.2.2⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨h.2.1, h.1, hab.symm, (hf _ _).trans h.2.2⟩, Or.inr ⟨rfl, rfl⟩⟩
  · intro p hp
    obtain ⟨h1, h2, _, h4⟩ := (hS p).mp hp
    exact (hT p.1 p.2).mpr ⟨h1, h2, h4⟩
theorem card_offDiag_filter (X : Finset ℂ) {d : ℝ} (hd : d ≠ 0) :
    (X.offDiag.filter (fun p => dist p.1 p.2 = d)).card = 2 * mult X d := by
  unfold mult
  have h : (X.offDiag.filter (fun p => dist p.1 p.2 = d)).card =
      2 * ((X.offDiag.filter (fun p => dist p.1 p.2 = d)).image (fun p => s(p.1, p.2))).card := by
    apply card_ordered_eq_two_mul_card_unordered X dist dist_comm dist_self hd
    · intro p
      simp only [Finset.mem_filter, Finset.mem_offDiag, and_assoc]
    · intro a b
      constructor
      · intro hab
        obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp hab
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2, _⟩ := Finset.mem_offDiag.mp hp1
        rcases Sym2.eq_iff.mp hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h1, h2, hp2⟩
        · exact ⟨h2, h1, (dist_comm _ _).trans hp2⟩
      · rintro ⟨ha, hb, hab⟩
        refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr
          ⟨Finset.mem_offDiag.mpr ⟨ha, hb, ?_⟩, hab⟩, rfl⟩
        intro h
        have hab' : a = b := h
        subst hab'
        exact hd (by rw [← hab, dist_self])
  omega
theorem rare_ge_of_small_peel (X : Finset ℂ) {k : ℕ} (hk : 1 ≤ k)
    (hD : k ≤ (X.offDiag.image (fun p => dist p.1 p.2)).card)
    (hpeel : (4 * k - 3) * (X \ peel X k).card ≤ X.card) :
    k ≤ (rare X).card := by
  let P := peel X k
  let S := X \ P
  let D := X.offDiag.image (fun p => dist p.1 p.2)
  let TopK := D.filter (fun d => (D.filter (fun d' => d < d')).card < k)
  have hTopSub : TopK ⊆ rare X := by
    intro d hd
    have hdm := Finset.mem_filter.mp hd
    have hdD : d ∈ D := hdm.1
    have hrank : ((X.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card < k :=
      hdm.2
    have hposd : 0 < d := by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hdD
      exact dist_pos.mpr (Finset.mem_offDiag.mp hp).2.2
    have hpair_eq : X.offDiag.filter (fun p => dist p.1 p.2 = d) =
        S.offDiag.filter (fun p => dist p.1 p.2 = d) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, S, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hxA, hyA, hxy⟩, hdist⟩
        have hxnotP : x ∉ P := by
          intro hxP
          have hge := upper_rank_ge_of_mem_peel X k hxP hyA
          rw [hdist] at hge
          omega
        have hynotP : y ∉ P := by
          intro hyP
          have hge := upper_rank_ge_of_mem_peel X k hyP hxA
          rw [dist_comm, hdist] at hge
          omega
        exact ⟨⟨⟨hxA, hxnotP⟩, ⟨hyA, hynotP⟩, hxy⟩, hdist⟩
      · rintro ⟨⟨⟨hxA, _⟩, ⟨hyA, _⟩, hxy⟩, hdist⟩
        exact ⟨⟨hxA, hyA, hxy⟩, hdist⟩
    have hSsub : S ⊆ X := Finset.sdiff_subset
    have hmS : ((S.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d')).card ≤
        k - 1 := by
      have hsubD : (S.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d') ⊆
          (X.offDiag.image (fun p => dist p.1 p.2)).filter (fun d' => d < d') := by
        intro r hr
        have hrf := Finset.mem_filter.mp hr
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hrf.1
        have hpo := Finset.mem_offDiag.mp hp
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨p, Finset.mem_offDiag.mpr ⟨hSsub hpo.1, hSsub hpo.2.1, hpo.2.2⟩, rfl⟩,
          hrf.2⟩
      have hle := Finset.card_le_card hsubD
      omega
    have hdeg := offDiag_dist_card_le_of_upper_rank S.card S d (k - 1) rfl hposd hmS
    have h2 := card_offDiag_filter X hposd.ne'
    rw [hpair_eq] at h2
    have hcoef : 4 * (k - 1) + 1 = 4 * k - 3 := by omega
    rw [hcoef, h2, Nat.mul_assoc] at hdeg
    have hmult : mult X d ≤ (4 * k - 3) * S.card :=
      Nat.le_of_mul_le_mul_left hdeg (by norm_num)
    have hdmem : d ∈ distances X := by rw [distances_eq]; exact hdD
    unfold rare
    exact Finset.mem_filter.mpr ⟨hdmem, hmult.trans hpeel⟩
  calc k = TopK.card := (topK_card D hD).symm
    _ ≤ (rare X).card := Finset.card_le_card hTopSub
end Erdos132.FirstStep
namespace Erdos132
theorem first_step_explicit (k : ℕ) (X : Finset ℂ) (hD : k ≤ (distances X).card)
    (few : (rare X).card < k) :
    ∃ i < k, X.card < (k * (4 * k - 3) + 1) * (layer (peel X i)).card := by
  by_contra hno
  push_neg at hno
  have hk : 1 ≤ k := by omega
  have hsum : k * ((4 * k - 3) * (X \ peel X k).card) ≤ k * X.card := by
    calc k * ((4 * k - 3) * (X \ peel X k).card)
        = (k * (4 * k - 3)) * (X \ peel X k).card := (Nat.mul_assoc _ _ _).symm
      _ ≤ (k * (4 * k - 3)) * ∑ i ∈ Finset.range k, (layer (peel X i)).card :=
          Nat.mul_le_mul_left _ (FirstStep.card_sdiff_peel_le X k)
      _ = ∑ i ∈ Finset.range k, (k * (4 * k - 3)) * (layer (peel X i)).card := by
          rw [Finset.mul_sum]
      _ ≤ ∑ _i ∈ Finset.range k, X.card := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (hno i (Finset.mem_range.mp hi))
      _ = k * X.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hpeel : (4 * k - 3) * (X \ peel X k).card ≤ X.card :=
    Nat.le_of_mul_le_mul_left hsum (by omega)
  have hD' : k ≤ (X.offDiag.image (fun p => dist p.1 p.2)).card := by
    rw [← FirstStep.distances_eq]; exact hD
  have := FirstStep.rare_ge_of_small_peel X hk hD' hpeel
  omega
theorem first_step : ∀ k : ℕ, ∃ c : ℕ, 0 < c ∧ ∀ X : Finset ℂ, k ≤ (distances X).card →
    (rare X).card < k → ∃ i < k, X.card < c * (layer (peel X i)).card :=
  fun k => ⟨k * (4 * k - 3) + 1, Nat.succ_pos _, first_step_explicit k⟩
end Erdos132
end
section
open Finset
open scoped Pointwise
namespace E34
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
theorem card_add_add_sub_mul_le {A B : Finset G} (hA : A.Nonempty) :
    (B + B - B).card * A.card ^ 2 ≤ (A + B).card ^ 3 := by
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hA0 : (A.card : ℝ) ≠ 0 := hApos.ne'
  have h := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA B 2 1
  rw [two_nsmul, one_nsmul] at h
  have h2 := NNRat.cast_mono (K := ℝ) h
  push_cast at h2
  have h3 : ((B + B - B).card : ℝ) * (A.card : ℝ) ^ 2 ≤ ((A + B).card : ℝ) ^ 3 := by
    calc ((B + B - B).card : ℝ) * (A.card : ℝ) ^ 2
        ≤ ((((A + B).card : ℝ) / A.card) ^ 3 * A.card) * (A.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ((((A + B).card : ℝ) / A.card) * A.card) ^ 3 := by ring
      _ = ((A + B).card : ℝ) ^ 3 := by rw [div_mul_cancel₀ _ hA0]
  exact_mod_cast h3
theorem card_add_add_sub_mul_le_of_sub {Φ Ψ : Finset G} (hΨ : Ψ.Nonempty) :
    (Φ + Φ - Φ).card * Ψ.card ^ 2 ≤ (Φ - Ψ).card ^ 3 := by
  have h := card_add_add_sub_mul_le (A := Ψ) (B := -Φ) hΨ
  have e1 : -Φ + -Φ - -Φ = -(Φ + Φ - Φ) := by
    simp only [sub_eq_add_neg, neg_add, neg_neg]
  have e2 : Ψ + -Φ = -(Φ - Ψ) := by
    rw [neg_sub, sub_eq_add_neg]
  rw [e1, e2, card_neg, card_neg] at h
  exact h
theorem card_triple_sub_mul_le {Φ Ψ : Finset G} (hΦ : Φ.Nonempty) (hΨ : Ψ.Nonempty) :
    ((Φ - Ψ) + (Φ - Ψ) - (Φ - Ψ)).card * Ψ.card ^ 3 * Φ.card ^ 8 ≤ (Φ - Ψ).card ^ 12 := by
  have hΨpos : (0 : ℝ) < (Ψ.card : ℝ) := by exact_mod_cast hΨ.card_pos
  have hΦpos : (0 : ℝ) < (Φ.card : ℝ) := by exact_mod_cast hΦ.card_pos
  have hΨ0 : (Ψ.card : ℝ) ≠ 0 := hΨpos.ne'
  have hΦ0 : (Φ.card : ℝ) ≠ 0 := hΦpos.ne'
  have hBne : (-Ψ).Nonempty := hΨ.neg
  have hΦB : Φ + -Ψ = Φ - Ψ := (sub_eq_add_neg Φ Ψ).symm
  obtain ⟨F, -, hFcard, hcov⟩ :=
    Finset.ruzsa_covering_add (A := Φ) (B := -Ψ) (K := ((Φ - Ψ).card : ℝ) / Ψ.card) hBne
      (by rw [hΦB, card_neg, div_mul_cancel₀ _ hΨ0])
  set B : Finset G := -Ψ with hB
  have e5 : (5 : ℕ) • B = (B + B) + (B + B) + B := by
    rw [show (5 : ℕ) = 2 + 2 + 1 from rfl, add_nsmul, add_nsmul, two_nsmul, one_nsmul]
  have e4 : (4 : ℕ) • B = (B + B) + (B + B) := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, add_nsmul, two_nsmul]
  have hX : (B + B - B) + (B + B - B) - (B + B - B) = (5 : ℕ) • B - (4 : ℕ) • B := by
    rw [e5, e4, ← add_sub_add_comm, sub_sub_sub_eq]
  have hW : Φ - Ψ ⊆ F + (B + B - B) := by
    calc Φ - Ψ = Φ + B := hΦB.symm
      _ ⊆ F + (B - B) + B := add_subset_add_right hcov
      _ = F + (B + B - B) := by rw [add_assoc, sub_add_eq_add_sub]
  have hincl : (Φ - Ψ) + (Φ - Ψ) - (Φ - Ψ) ⊆ (F + F - F) + ((5 : ℕ) • B - (4 : ℕ) • B) := by
    calc (Φ - Ψ) + (Φ - Ψ) - (Φ - Ψ)
        ⊆ (F + (B + B - B)) + (F + (B + B - B)) - (F + (B + B - B)) :=
          sub_subset_sub (add_subset_add hW hW) hW
      _ = (F + F - F) + ((B + B - B) + (B + B - B) - (B + B - B)) := by
          rw [add_add_add_comm, add_sub_add_comm]
      _ = (F + F - F) + ((5 : ℕ) • B - (4 : ℕ) • B) := by rw [hX]
  have hPl : ((((5 : ℕ) • B - (4 : ℕ) • B)).card : ℝ) ≤
      (((Φ - Ψ).card : ℝ) / Φ.card) ^ 9 * Φ.card := by
    have h := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hΦ B 5 4
    rw [hΦB] at h
    have h2 := NNRat.cast_mono (K := ℝ) h
    push_cast at h2
    exact h2
  have hcardF : ((F + F - F).card : ℝ) ≤ (((Φ - Ψ).card : ℝ) / Ψ.card) ^ 3 := by
    have h1 : (F + F - F).card ≤ F.card * F.card * F.card :=
      card_sub_le.trans (Nat.mul_le_mul_right _ card_add_le)
    have h3 : ((F + F - F).card : ℝ) ≤ ((F.card * F.card * F.card : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h4 : ((F.card * F.card * F.card : ℕ) : ℝ) = (F.card : ℝ) ^ 3 := by
      push_cast; ring
    exact (h3.trans h4.le).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hFcard 3)
  have hfinal : (((Φ - Ψ) + (Φ - Ψ) - (Φ - Ψ)).card : ℝ) ≤
      (((Φ - Ψ).card : ℝ) / Ψ.card) ^ 3 * ((((Φ - Ψ).card : ℝ) / Φ.card) ^ 9 * Φ.card) := by
    have h1 : ((Φ - Ψ) + (Φ - Ψ) - (Φ - Ψ)).card ≤
        (F + F - F).card * ((5 : ℕ) • B - (4 : ℕ) • B).card :=
      (card_le_card hincl).trans card_add_le
    have h2 : (((Φ - Ψ) + (Φ - Ψ) - (Φ - Ψ)).card : ℝ) ≤
        ((F + F - F).card : ℝ) * (((5 : ℕ) • B - (4 : ℕ) • B).card : ℝ) := by
      exact_mod_cast h1
    exact h2.trans (mul_le_mul hcardF hPl (Nat.cast_nonneg _) (by positivity))
  have h3 : (((Φ - Ψ) + (Φ - Ψ) - (Φ - Ψ)).card : ℝ) * (Ψ.card : ℝ) ^ 3 * (Φ.card : ℝ) ^ 8 ≤
      ((Φ - Ψ).card : ℝ) ^ 12 := by
    calc (((Φ - Ψ) + (Φ - Ψ) - (Φ - Ψ)).card : ℝ) * (Ψ.card : ℝ) ^ 3 * (Φ.card : ℝ) ^ 8
        ≤ ((((Φ - Ψ).card : ℝ) / Ψ.card) ^ 3 * ((((Φ - Ψ).card : ℝ) / Φ.card) ^ 9 * Φ.card)) *
            (Ψ.card : ℝ) ^ 3 * (Φ.card : ℝ) ^ 8 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfinal (by positivity))
            (by positivity)
      _ = ((((Φ - Ψ).card : ℝ) / Ψ.card) * Ψ.card) ^ 3 *
            ((((Φ - Ψ).card : ℝ) / Φ.card) * Φ.card) ^ 9 := by ring
      _ = ((Φ - Ψ).card : ℝ) ^ 12 := by
          rw [div_mul_cancel₀ _ hΨ0, div_mul_cancel₀ _ hΦ0]; ring
  exact_mod_cast h3
end E34
end
section
namespace Erdos132.New
open Finset
def alphaInv (k : ℕ) : ℕ := 4 * k * (2 * k - 1)
def kappaNum (k : ℕ) : ℕ := 10 ^ 7 * alphaInv k ^ 2
def bigJ (k : ℕ) : ℕ := 2 * kappaNum k + 2
def bigQ (k : ℕ) : ℕ := (kappaNum k * bigJ k) ^ 2
def gInv (k : ℕ) : ℕ := 4 * bigQ k ^ 2 * bigJ k
def betaInv (k : ℕ) : ℕ := 6 * alphaInv k * gInv k
def bigK (k : ℕ) : ℕ := 10 ^ 6 * betaInv k
def bigM (k : ℕ) : ℕ := 1600 * bigK k ^ 2 + 1
def bigH (k : ℕ) : ℕ := 6000 ^ 3 * 2 ^ 68 * bigK k ^ 24 * bigM k ^ 34
def sBase (k C₂ : ℕ) : ℕ :=
  max (2 * bigJ k ^ 2) (max (4096 * bigQ k ^ 19 * bigJ k)
    (max (C₂ * kappaNum k ^ 3 * gInv k ^ 4) (100 * bigH k * betaInv k)))
def blockSize (k C₂ : ℕ) : ℕ := sBase k C₂ + 2 - sBase k C₂ % 2
def bigF (k C₂ : ℕ) : ℕ := 2 * blockSize k C₂ ^ 6
def xiInv (k C₂ : ℕ) : ℕ :=
  max (10 ^ 5 * alphaInv k * blockSize k C₂ * bigF k C₂) (8 * 10 ^ 8 * bigK k * betaInv k)
def tXi (k C₂ : ℕ) : ℕ := xiInv k C₂ + 1
def bigN (k C₁ C₂ : ℕ) : ℕ :=
  max (2 * (k - 1) ^ 2 + 3) (max (3840 ^ 3 * tXi k C₂ ^ 10 + 4 * tXi k C₂ * (k - 1))
    (max (C₁ * xiInv k C₂ ^ 4) (max (4 * xiInv k C₂ + 1)
      (3 * 10 ^ 6 * alphaInv k * blockSize k C₂ * bigF k C₂ ^ 4 + 1))))
noncomputable section
open Classical
open scoped Pointwise
structure Par where
  k : ℕ
  C₁ : ℕ
  C₂ : ℕ
namespace Par
variable (p : Par)
def Ok : Prop := 2 ≤ p.k ∧ 1 ≤ p.C₁ ∧ 1 ≤ p.C₂
def R : ℕ := p.k - 1
def α : ℝ := 1 / alphaInv p.k
def κ : ℕ := kappaNum p.k
def J : ℕ := bigJ p.k
def γ : ℝ := 1 / p.J
def Q : ℕ := bigQ p.k
def g : ℝ := 1 / gInv p.k
def β : ℝ := 1 / betaInv p.k
def K : ℕ := bigK p.k
def ε : ℝ := 1 / (100 * p.K)
def η : ℝ := 1 / (200 * p.K)
def M : ℕ := bigM p.k
def δ : ℝ := 1 / (4 * p.M)
def χ : ℝ := 8 * p.K * p.M
def H₀ : ℝ := bigH p.k
def s : ℕ := blockSize p.k p.C₂
def F : ℕ := bigF p.k p.C₂
def ξ : ℝ := 1 / xiInv p.k p.C₂
def t : ℕ := tXi p.k p.C₂
def N₀ : ℕ := bigN p.k p.C₁ p.C₂
def β₂ (S : ℕ) : ℝ := 60 * p.χ ^ 8 * (p.δ * S) ^ ((2 : ℝ) / 3) + 40
end Par
def Ch (w : ℕ → ℂ) (L : ℕ) : Prop :=
  (∀ i j, i < j → j < L → (w i).re < (w j).re ∧ (w i).im < (w j).im) ∧
    ∀ i j k, i < j → j < k → k < L →
      ((w j).im - (w i).im) * ((w k).re - (w j).re) <
        ((w k).im - (w j).im) * ((w j).re - (w i).re)
def SeqIn (X : Finset ℂ) (w : ℕ → ℂ) (L : ℕ) : Prop :=
  Ch w L ∧ ∀ i < L, w i ∈ X
def rot (j : ℕ) (X : Finset ℂ) : Finset ℂ := X.image fun z => Complex.I ^ j * z
def dst (w : ℕ → ℂ) (I I' : Finset ℕ) : Finset ℝ := (I ×ˢ I').image fun q => dist (w q.1) (w q.2)
section ranks
variable (X : Finset ℂ) (w : ℕ → ℂ)
def rk (d : ℝ) : ℕ := ((distances X).filter (· ≤ d)).card
def ρ (a b : ℕ) : ℕ := rk X (dist (w a) (w b))
def step (a b : ℕ) : ℕ := Nat.dist (ρ X w a b) (ρ X w a (b + 1))
def vr (L a : ℕ) : ℕ := ∑ b ∈ range (L - 1), step X w a b
def rg (a : ℕ) (I : Finset ℕ) : ℕ := (I ×ˢ I).sup fun q => ρ X w a q.1 - ρ X w a q.2
def charge (I I' : Finset ℕ) : ℕ := (∑ a ∈ I, rg X w a I') + ∑ b ∈ I', rg X w b I
end ranks
def IsZ (z : Set ℂ) : Prop :=
  ∃ a b c d e f : ℝ, (a, b, c, d, e, f) ≠ 0 ∧ z = zeroSet a b c d e f
structure Motion where
  l : ℂ
  e : ℂ
  h : ‖l‖ = 1
namespace Motion
def app (g : Motion) (y : ℂ) : ℂ := g.l * y + g.e
instance : CoeFun Motion fun _ => ℂ → ℂ := ⟨app⟩
theorem ext {g k : Motion} (hl : g.l = k.l) (he : g.e = k.e) : g = k := by
  cases g; cases k; simp_all
instance : Group Motion where
  mul g k := ⟨g.l * k.l, g.l * k.e + g.e, by rw [norm_mul, g.h, k.h, one_mul]⟩
  one := ⟨1, 0, norm_one⟩
  inv g := ⟨g.l⁻¹, -(g.l⁻¹ * g.e), by rw [norm_inv, g.h, inv_one]⟩
  mul_assoc a b c := ext (mul_assoc a.l b.l c.l) (by
    show a.l * b.l * c.e + (a.l * b.e + a.e) = a.l * (b.l * c.e + b.e) + a.e
    ring)
  one_mul a := ext (one_mul a.l) (by show (1 : ℂ) * a.e + 0 = a.e; ring)
  mul_one a := ext (mul_one a.l) (by show a.l * 0 + a.e = a.e; ring)
  inv_mul_cancel a := ext (inv_mul_cancel₀ fun h0 => by simpa [h0] using a.h) (by
    show a.l⁻¹ * a.e + -(a.l⁻¹ * a.e) = 0
    ring)
instance : DecidableEq Motion := Classical.decEq _
end Motion
section popular
variable {G : Type} [Group G] [DecidableEq G]
def rep (A : Finset G) (x : G) : ℕ := (A.filter fun a => a * x ∈ A).card
def pop (A : Finset G) (Q : ℝ) : Finset G :=
  (A⁻¹ * A).filter fun x => (A.card : ℝ) / (2 * Q) < rep A x
end popular
def blk (S j : ℕ) : Finset ℕ := Ico (j * S) ((j + 1) * S)
def col (o : ℂ) (w : ℕ → ℂ) (r : ℝ) (I : Finset ℕ) : Finset ℕ := I.filter fun i => dist (w i) o = r
end
end Erdos132.New
end
section
namespace Erdos132.New
open Finset
open scoped Pointwise
noncomputable section
open Classical
structure Kf (p : Par) : Prop where
  K1 : 10 ^ 7 / p.α ^ 2 ≤ p.κ ∧ 0 < p.κ
  K2 : p.J = 2 * p.κ + 2 ∧ 2 * p.J ^ 2 < p.s
  K3 : (p.Q : ℝ) = (p.κ / p.γ) ^ 2 ∧ p.Q = (p.κ * p.J) ^ 2 ∧ 0 < p.Q
  K4 : 4096 * p.Q ^ 19 < p.γ * p.s
  K5 : p.C₂ * p.κ ^ 3 < p.g ^ 4 * p.s ∧ 1 < p.g * p.s
  K6 : p.β = p.α * p.g / 6
  K7 : 10 ^ 6 / p.β ≤ p.K ∧ 0 < p.K
  K8 : p.ε = 1 / (100 * p.K) ∧ p.η = p.ε / 2 ∧ 8 * p.K / p.η < p.M ∧ p.δ ≤ p.η ∧
    p.δ ≤ 1 / (4 * p.M)
  K9 : 100 * p.H₀ / p.β < p.s ∧ 4000 * p.M ^ 4 ≤ p.H₀
  K10 : p.ξ ≤ p.α / (10 ^ 5 * p.s * p.F) ∧ p.ξ ≤ p.η * p.β / (4 * 10 ^ 6)
  K11 : Even p.s ∧ 4 ≤ p.s ∧ p.F = 2 * p.s ^ 6 ∧ p.s ^ 6 + 1 ≤ p.F
  K12 : 0 < p.t ∧ 1 / p.ξ < p.t ∧ ∀ n : ℕ, 0 < n → n / p.t < p.ξ * n
  T : p.γ = 1 / p.J ∧ p.g = p.γ / (4 * p.Q ^ 2) ∧ p.χ = 2 * p.K / p.δ ∧
    p.H₀ = 6000 ^ 3 * p.M ^ 12 * p.χ ^ 24 * p.δ ^ 2
  α : 0 < p.α ∧ p.α ≤ 1
  γ : 0 < p.γ ∧ p.γ ≤ 1
  g : 0 < p.g ∧ p.g ≤ 1
  β : 0 < p.β ∧ p.β ≤ 1
  ε : 0 < p.ε ∧ p.ε ≤ 1
  η : 0 < p.η ∧ p.η ≤ 1
  δ : 0 < p.δ ∧ p.δ ≤ 1
  ξ : 0 < p.ξ ∧ p.ξ ≤ 1
  χ : 1 ≤ p.χ
  ηε : p.η < p.ε
  N : 0 < p.J ∧ 0 < p.M ∧ 0 < p.s ∧ 0 < p.F
structure Sf (p : Par) (n : ℕ) : Prop where
  S1 : 2 * p.R ^ 2 + 3 ≤ n
  S2 : 3840 ^ 3 * p.t ^ 10 + 4 * p.t * p.R ≤ n
  S3 : p.C₁ / p.ξ ^ 4 ≤ n
  S4 : 4 / p.ξ < n
  S5 : 3 * 10 ^ 6 * p.s * p.F ^ 4 / p.α < n
def KF : Prop := ∀ p : Par, p.Ok → Kf p
def SF : Prop := ∀ (p : Par) (n : ℕ), p.Ok → p.N₀ ≤ n → Sf p n
structure Sit (p : Par) (X : Finset ℂ) : Prop where
  K : Kf p
  S : Sf p X.card
  H : (rare X).card ≤ p.R
  C : CircleBound p.t p.R
  conic : ConicBound p.C₁
  two : TwoCirclesBound p.C₂
def L103 : Prop := ∀ Y : Finset ℂ, ∃ (j : ℕ) (v : ℕ → ℂ) (l : ℕ),
  (∀ i < l, v i ∈ layer Y) ∧ (layer Y).card ≤ 4 * l ∧ Ch (fun i => Complex.I ^ j * v i) l
def D5 : Prop := ∀ (j : ℕ) (X : Finset ℂ), (rot j X).card = X.card ∧
  distances (rot j X) = distances X ∧ (∀ d, d ≠ 0 → mult (rot j X) d = mult X d) ∧
  rare (rot j X) = rare X
structure Cf (w : ℕ → ℂ) (L : ℕ) : Prop where
  C1 : ∀ a b c : ℝ, a ≠ 0 ∨ b ≠ 0 →
    ((range L).filter fun i => a * (w i).re + b * (w i).im + c = 0).card ≤ 2
  C2 : ∀ a b c, a ≤ b → b < c → c < L → dist (w a) (w b) < dist (w a) (w c)
  C2' : ∀ a b c, a < b → b ≤ c → c < L → dist (w c) (w b) < dist (w c) (w a)
  C3 : ∀ i j k, i < j → j < k → k < L → 0 < ((w j).re - (w i).re) * ((w k).im - (w i).im) -
    ((w j).im - (w i).im) * ((w k).re - (w i).re)
  C4 : ∀ i j k l, i < j → j ≤ k → k < l → l < L → ((w j).im - (w i).im) *
    ((w l).re - (w k).re) < ((w l).im - (w k).im) * ((w j).re - (w i).re)
def C14 : Prop := ∀ w L, Ch w L → Cf w L
def F3 : Prop := ∀ (X : Finset ℂ) (R : ℕ), (rare X).card ≤ R → 1 ≤ X.card → 2 * R ≤ X.card →
  (distances X).card < X.card
def R105 : Prop := ∀ X w L, SeqIn X w L → ∀ a < L, ρ X w a a = 0 ∧
  (∀ b c, a ≤ b → b < c → c < L → ρ X w a b < ρ X w a c) ∧
  (∀ b c, b < c → c ≤ a → ρ X w a c < ρ X w a b) ∧
  vr X w L a = ρ X w a 0 + ρ X w a (L - 1) ∧ vr X w L a ≤ 2 * (distances X).card ∧
  ∀ c d, d ≤ L → a < c ∨ d ≤ a → rg X w a (Ico c d) = ∑ b ∈ Ico c (d - 1), step X w a b
def L106 : Prop := ∀ X w L, SeqIn X w L → ∀ a b a' b' c d c' d' u : ℕ,
  b ≤ a' → b' ≤ L → a ≤ c → d + u ≤ b → a' ≤ c' → d' + u ≤ b' →
  u * ((dst w (Ico c d) (Ico c' d')).card - 1) ≤ charge X w (Ico a b) (Ico a' b')
def L107 : Prop := ∀ X w L, SeqIn X w L → ∀ (n : ℕ) (e f : ℕ → ℕ),
  (∀ j < n, e j ≤ f j ∧ f j ≤ L) → (∀ i j, i < j → j < n → f i ≤ e j) →
  ∑ q ∈ (range n ×ˢ range n).filter (fun q => q.1 < q.2),
    charge X w (Ico (e q.1) (f q.1)) (Ico (e q.2) (f q.2)) ≤
  2 * (distances X).card * ∑ j ∈ range n, (f j - e j)
def L108 : Prop := ∀ p X, Sit p X → ∀ (o : ℂ) (r : ℝ), 0 < r →
  ((X.filter fun x => dist x o = r).card : ℝ) < p.ξ * X.card
def L111 : Prop := ∀ p X, Sit p X → ∀ w L, SeqIn X w L → ∀ z, IsZ z →
  (((range L).filter fun i => w i ∈ z).card : ℝ) < p.ξ * X.card
def L112 : Prop := ∀ p X, Sit p X → ∀ w L, SeqIn X w L → ∀ Z : Finset (Set ℂ), Z.card ≤ p.F →
  (∀ z ∈ Z, IsZ z) →
  (((range L).filter fun i => ∃ z ∈ Z, w i ∈ z).card : ℝ) < p.F * (p.ξ * X.card)
def Match (w : ℕ → ℂ) (L : ℕ) (A : Finset ℕ) (Z : Finset (Set ℂ)) (G : Finset Motion) : Prop :=
  1 ∈ G ∧ ∀ i < L, ∀ j < L, ((∀ a ∈ A, i < a ∧ j < a) ∨ ∀ a ∈ A, a < i ∧ a < j) →
    3 ≤ (dst w {i} A ∩ dst w {j} A).card → (∀ z ∈ Z, w i ∉ z) → ∃ g ∈ G, w j = g (w i)
def L121 : Prop := ∀ p, Kf p → ∀ w L, Ch w L → ∀ A ⊆ range L, A.card = p.s →
  ∃ (Z : Finset (Set ℂ)) (G : Finset Motion), Z.card ≤ p.F ∧ (∀ z ∈ Z, IsZ z) ∧
    G.card ≤ p.F ∧ Match w L A Z G
def L122 : Prop := ∀ p, Kf p → ∀ w L, Ch w L → ∀ A ⊆ range L, A.card = p.s →
  ∀ Z G, Match w L A Z G → ∀ B ⊆ range L, B.card = p.s →
  ((∀ i ∈ B, ∀ a ∈ A, i < a) ∨ ∀ i ∈ B, ∀ a ∈ A, a < i) → (∀ i ∈ B, ∀ z ∈ Z, w i ∉ z) →
  (dst w B A).card ≤ p.κ * p.s →
  ∃ i ∈ B, p.γ * p.s ≤ (B.filter fun j => ∃ g ∈ G, w j = g (w i)).card
def P91 : Prop := ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G) (Q : ℝ),
  A.Nonempty → 1 ≤ Q → ((A * A⁻¹).card : ℝ) ≤ Q * A.card →
  (∀ x, x ∈ pop A Q ↔ (A.card : ℝ) / (2 * Q) < rep A x) ∧ (pop A Q)⁻¹ = pop A Q ∧
    (A.card : ℝ) / (2 * Q) ≤ (pop A Q).card ∧
    ∀ j, ((A * pop A Q ^ j * A⁻¹).card : ℝ) ≤ 2 ^ j * Q ^ (2 * j + 1) * A.card
def Mot : Prop := (∀ y, (1 : Motion) y = y) ∧ ∀ g k : Motion,
  (∀ y, (g * k) y = g (k y)) ∧ (g * k).l = g.l * k.l ∧ g⁻¹.l = g.l⁻¹ ∧
  (∀ x y, dist (g x) (g y) = dist x y) ∧
  (g.l = 1 → (∀ y, g y = y + g.e) ∧ ((∃ y, g y = y) → g = 1)) ∧
  (g.l ≠ 1 → ∀ y, g y = y ↔ y = g.e / (1 - g.l))
def L123 : Prop := ∀ p, Kf p → ∀ S T : Finset Motion, p.γ * p.s ≤ S.card → p.γ * p.s ≤ T.card →
  (∀ σ ∈ S, ∀ τ ∈ S, σ.l = τ.l → σ = τ) → (S⁻¹ * T).card ≤ p.κ * p.s →
  ∃ (o : ℂ) (a : Motion), ∃ S' ⊆ S, p.g * p.s < S'.card ∧
    ∀ σ ∈ S', ∀ y, dist (σ y) o = dist (a⁻¹ y) o
structure Cen (p : Par) (X : Finset ℂ) (o : ℂ) (w : ℕ → ℂ) (L : ℕ) : Prop where
  seq : SeqIn X w L
  len : p.β * X.card ≤ L
  pos : ∀ i < L, 0 < dist (w i) o
  chg : 2 * p.s * ((range (L - 1)).filter fun i => dist (w i) o ≠ dist (w (i + 1)) o).card ≤
    X.card
def P131 : Prop := ∀ p X, Sit p X → ∀ v l, SeqIn X v l → p.α * X.card < l →
  ∃ o w L, Cen p X o w L
structure Scale (p : Par) (o : ℂ) (w : ℕ → ℂ) (S b : ℕ) : Prop where
  ch : Ch w (S * b)
  pos : ∀ i < S * b, 0 < dist (w i) o
  two : 2 ≤ S
  H : p.H₀ < S
  e2 : 50 * p.M ^ 4 * p.β₂ S ≤ S
  P : b ≤ 2 * ((range b).filter fun j => ∃ r, p.η * S ≤ (col o w r (blk S j)).card).card
  Q : b < 2 * ((range b).filter fun j => ∀ r, ((col o w r (blk S j)).card : ℝ) < p.ε * S).card
  big : 2 * 10 ^ 6 < b
  e3 : 1000 * ((range b ×ˢ range b).filter fun q => q.1 < q.2 ∧
    p.K * S < (dst w (blk S q.1) (blk S q.2)).card).card < b ^ 2
def P142 : Prop := ∀ p X, Sit p X → ∀ o w L, Cen p X o w L → ∃ S b, Scale p o w S b
def P146 : Prop := ∀ p, Kf p → Erdos132W.LemmaOShift → ∀ o w S b, ¬ Scale p o w S b
end
end Erdos132.New
end
section
namespace Erdos132
open Finset
theorem card_le_labels (X : Finset ℂ) : X.card ≤ 2 + 2 * (distances X).card ^ 2 := by
  obtain h | h := Nat.lt_or_ge 1 X.card
  · obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 h
    have key : ((X.erase p).erase q).card ≤ 2 * (distances X ×ˢ distances X).card := by
      refine card_le_mul_card_image_of_maps_to (f := fun x => (dist x p, dist x q)) ?_ 2 ?_
      ·
        intro x hx
        rw [mem_erase, mem_erase] at hx
        exact mk_mem_product (FirstStep.mem_distances.2 ⟨x, hx.2.2, p, hp, hx.2.1, rfl⟩)
          (FirstStep.mem_distances.2 ⟨x, hx.2.2, q, hq, hx.1, rfl⟩)
      ·
        intro a _
        refine le_trans (card_le_card fun x hx => ?_)
          (FirstStep.card_circle_inter_le_two ((X.erase p).erase q) p q hpq a.1 a.2)
        rw [mem_filter] at hx ⊢
        exact ⟨hx.1, congrArg Prod.fst hx.2, congrArg Prod.snd hx.2⟩
    rw [card_erase_of_mem (mem_erase.2 ⟨hpq.symm, hq⟩), card_erase_of_mem hp, card_product,
      ← sq] at key
    omega
  · omega
end Erdos132
end
section
namespace Erdos132.New
open Finset
theorem chain_len {p : Par} {c n m l : ℕ} (hk : 2 ≤ p.k) (hc : c ≤ p.k) (hn : n < c * m)
    (hm : m ≤ 4 * l) : p.α * n < l := by
  have h2 : 4 * p.k * l ≤ alphaInv p.k * l :=
    Nat.mul_le_mul_right l (Nat.le_mul_of_pos_right _ (by omega))
  have h : n < alphaInv p.k * l := by linarith [Nat.mul_le_mul hc hm]
  have h0 : 0 < alphaInv p.k := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
  rw [Par.α, one_div, inv_mul_lt_iff₀ (by exact_mod_cast h0)]
  exact_mod_cast h
variable (hK : KF) (hS : SF) (h3 : L103) (h5 : D5) (h13 : P131) (h14 : P142) (hE : P146)
  (hC : ∀ k ρ : ℕ, CircleBound k ρ) (hO : Erdos132W.LemmaOShift)
include hK hS h3 h5 h13 h14 hE hC hO
theorem core_explicit {C₁ C₂ : ℕ} (h₁ : 0 < C₁) (hConic : ConicBound C₁) (h₂ : 0 < C₂)
    (hTwo : TwoCirclesBound C₂) (k : ℕ) {c : ℕ} (_hc : 0 < c) :
    ∀ X : Finset ℂ, bigN (max k (max c 2)) C₁ C₂ ≤ X.card →
      (∃ Y ⊆ X, X.card < c * (layer Y).card) → k ≤ (rare X).card := by
  intro X hN ⟨Y, hY, hl⟩
  by_contra hr
  have e : 2 ≤ max k (max c 2) ∧ c ≤ max k (max c 2) ∧
      (rare X).card ≤ max k (max c 2) - 1 := by omega
  let p : Par := ⟨max k (max c 2), C₁, C₂⟩
  have ok : p.Ok := ⟨e.1, h₁, h₂⟩
  obtain ⟨j, v, l, hv, h4, hch⟩ := h3 Y
  obtain ⟨hn, -, -, hrare⟩ := h5 j X
  have hX : Sit p (rot j X) :=
    ⟨hK p ok, hS p _ ok (hn ▸ hN), hrare ▸ e.2.2, hC _ _, hConic, hTwo⟩
  have hw : SeqIn (rot j X) (fun i => Complex.I ^ j * v i) l :=
    ⟨hch, fun i hi => mem_image_of_mem _ (hY (FirstStep.mem_layer.1 (hv i hi)).1)⟩
  obtain ⟨o, w, L, hcen⟩ := h13 p _ hX _ l hw (hn ▸ chain_len ok.1 e.2.1 hl h4)
  obtain ⟨S, b, hs⟩ := h14 p _ hX o w L hcen
  exact hE p hX.K hO o w S b hs
theorem core (O : OutsideTwo) (k : ℕ) {c : ℕ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ X : Finset ℂ, N ≤ X.card → (∃ Y ⊆ X, X.card < c * (layer Y).card) →
      k ≤ (rare X).card := by
  obtain ⟨C₁, h₁, hConic⟩ := O.singleConic
  obtain ⟨C₂, h₂, hTwo⟩ := O.twoCircles
  exact ⟨_, core_explicit hK hS h3 h5 h13 h14 hE hC hO h₁ hConic h₂ hTwo k hc⟩
end Erdos132.New
end
section
namespace Erdos132.New.Constants
theorem alphaInv_pos {k : ℕ} (hk : 2 ≤ k) : 0 < alphaInv k :=
  Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)
theorem kappaNum_pos {k : ℕ} (hk : 2 ≤ k) : 0 < kappaNum k := by
  have := alphaInv_pos hk
  unfold kappaNum; positivity
theorem bigJ_pos (k : ℕ) : 0 < bigJ k := by unfold bigJ; omega
theorem bigQ_pos {k : ℕ} (hk : 2 ≤ k) : 0 < bigQ k := by
  have := kappaNum_pos hk
  have := bigJ_pos k
  unfold bigQ; positivity
theorem gInv_pos {k : ℕ} (hk : 2 ≤ k) : 0 < gInv k := by
  have := bigQ_pos hk
  have := bigJ_pos k
  unfold gInv; positivity
theorem betaInv_pos {k : ℕ} (hk : 2 ≤ k) : 0 < betaInv k := by
  have := alphaInv_pos hk
  have := gInv_pos hk
  unfold betaInv; positivity
theorem bigK_pos {k : ℕ} (hk : 2 ≤ k) : 0 < bigK k := by
  have := betaInv_pos hk
  unfold bigK; positivity
theorem bigM_pos (k : ℕ) : 0 < bigM k := by unfold bigM; omega
theorem blockSize_gt (k C₂ : ℕ) :
    2 * bigJ k ^ 2 < blockSize k C₂ ∧ 4096 * bigQ k ^ 19 * bigJ k < blockSize k C₂ ∧
    C₂ * kappaNum k ^ 3 * gInv k ^ 4 < blockSize k C₂ ∧
    100 * bigH k * betaInv k < blockSize k C₂ := by
  have h : sBase k C₂ < blockSize k C₂ := by unfold blockSize; omega
  simpa only [sBase, max_lt_iff] using h
theorem blockSize_pos (k C₂ : ℕ) : 0 < blockSize k C₂ := by unfold blockSize; omega
theorem even_blockSize (k C₂ : ℕ) : Even (blockSize k C₂) := by
  unfold blockSize; rw [Nat.even_iff]; omega
theorem four_le_blockSize (k C₂ : ℕ) : 4 ≤ blockSize k C₂ := by
  have h1 := (blockSize_gt k C₂).1
  have h3 : 2 ≤ bigJ k := by unfold bigJ; omega
  have h4 : 2 ^ 2 ≤ bigJ k ^ 2 := Nat.pow_le_pow_left h3 2
  omega
theorem bigF_ge (k C₂ : ℕ) : blockSize k C₂ ^ 6 + 1 ≤ bigF k C₂ := by
  have := Nat.one_le_pow 6 _ (blockSize_pos k C₂)
  unfold bigF; omega
theorem bigF_pos (k C₂ : ℕ) : 0 < bigF k C₂ := lt_of_lt_of_le (Nat.succ_pos _) (bigF_ge k C₂)
theorem gInv_lt_blockSize {k C₂ : ℕ} (hk : 2 ≤ k) (hC : 1 ≤ C₂) : gInv k < blockSize k C₂ := by
  refine lt_of_le_of_lt ?_ (blockSize_gt k C₂).2.2.1
  calc gInv k = 1 * 1 * gInv k := by ring
    _ ≤ C₂ * kappaNum k ^ 3 * gInv k ^ 4 :=
      Nat.mul_le_mul (Nat.mul_le_mul hC (Nat.one_le_pow _ _ (kappaNum_pos hk)))
        (Nat.le_self_pow (by norm_num) _)
theorem bigH_ge {k : ℕ} (hk : 2 ≤ k) : 4000 * bigM k ^ 4 ≤ bigH k := by
  unfold bigH
  refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (bigM_pos k) (by norm_num))
  calc 4000 ≤ 6000 ^ 1 * 1 * 1 := by norm_num
    _ ≤ 6000 ^ 3 * 2 ^ 68 * bigK k ^ 24 := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by norm_num) (by norm_num)) Nat.one_le_two_pow)
      (Nat.one_le_pow _ _ (bigK_pos hk))
theorem bigK_le_bigM (k : ℕ) : 200 * bigK k ≤ 4 * bigM k := by
  unfold bigM
  nlinarith [sq_nonneg (bigK k), Nat.zero_le (bigK k)]
theorem xiInv_bounds (k C₂ : ℕ) :
    10 ^ 5 * alphaInv k * blockSize k C₂ * bigF k C₂ ≤ xiInv k C₂ ∧
    8 * 10 ^ 8 * bigK k * betaInv k ≤ xiInv k C₂ := by
  simp only [xiInv, le_max_iff, le_refl, true_or, or_true, and_self]
theorem xiInv_pos {k : ℕ} (hk : 2 ≤ k) (C₂ : ℕ) : 0 < xiInv k C₂ := by
  refine lt_of_lt_of_le ?_ (xiInv_bounds k C₂).2
  have := bigK_pos hk
  have := betaInv_pos hk
  positivity
theorem bigN_bounds {k C₁ C₂ n : ℕ} (h : bigN k C₁ C₂ ≤ n) :
    2 * (k - 1) ^ 2 + 3 ≤ n ∧ 3840 ^ 3 * tXi k C₂ ^ 10 + 4 * tXi k C₂ * (k - 1) ≤ n ∧
    C₁ * xiInv k C₂ ^ 4 ≤ n ∧ 4 * xiInv k C₂ < n ∧
    3 * 10 ^ 6 * alphaInv k * blockSize k C₂ * bigF k C₂ ^ 4 < n := by
  simpa only [bigN, max_le_iff, Nat.add_one_le_iff] using h
theorem inv_bounds {x : ℝ} (h : 1 ≤ x) : 0 < 1 / x ∧ 1 / x ≤ 1 :=
  ⟨one_div_pos.2 (one_pos.trans_le h), (div_le_one (one_pos.trans_le h)).2 h⟩
theorem inv_cast_bounds {m : ℕ} (h : 0 < m) : 0 < 1 / (m : ℝ) ∧ 1 / (m : ℝ) ≤ 1 :=
  inv_bounds (Nat.one_le_cast.2 h)
theorem cpos {m : ℕ} (h : 0 < m) : (0 : ℝ) < m := Nat.cast_pos.2 h
theorem xi_le_one {k : ℕ} (hk : 2 ≤ k) (C₂ : ℕ) : 1 / (xiInv k C₂ : ℝ) ≤
    1 / (alphaInv k : ℝ) / (10 ^ 5 * blockSize k C₂ * bigF k C₂) := by
  have h : ((10 ^ 5 * alphaInv k * blockSize k C₂ * bigF k C₂ : ℕ) : ℝ) ≤ xiInv k C₂ :=
    Nat.cast_le.2 (xiInv_bounds k C₂).1
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [div_div]
  refine one_div_le_one_div_of_le (mul_pos (cpos (alphaInv_pos hk)) (mul_pos (mul_pos
    (by norm_num) (cpos (blockSize_pos k C₂))) (cpos (bigF_pos k C₂)))) ?_
  linarith
theorem xi_le_two {k : ℕ} (hk : 2 ≤ k) (C₂ : ℕ) : 1 / (xiInv k C₂ : ℝ) ≤
    1 / (200 * (bigK k : ℝ)) * (1 / (betaInv k : ℝ)) / (4 * 10 ^ 6) := by
  have h : ((8 * 10 ^ 8 * bigK k * betaInv k : ℕ) : ℝ) ≤ xiInv k C₂ :=
    Nat.cast_le.2 (xiInv_bounds k C₂).2
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [one_div_mul_one_div, div_div]
  refine one_div_le_one_div_of_le (mul_pos (mul_pos (mul_pos (by norm_num)
    (cpos (bigK_pos hk))) (cpos (betaInv_pos hk))) (by norm_num)) ?_
  linarith
theorem kf : KF := fun p h =>
  have hk : 2 ≤ p.k := h.1
  have hK : (1 : ℝ) ≤ p.K := Nat.one_le_cast.2 (bigK_pos hk)
  have hM : (1 : ℝ) ≤ p.M := Nat.one_le_cast.2 (bigM_pos p.k)
  have ht : (xiInv p.k p.C₂ : ℝ) < p.t := Nat.cast_lt.2 (Nat.lt_succ_self _)
  { K1 := ⟨by
      rw [Par.α, one_div_pow, div_div_eq_mul_div, div_one, Par.κ, kappaNum]
      exact_mod_cast le_refl (10 ^ 7 * alphaInv p.k ^ 2), kappaNum_pos hk⟩
    K2 := ⟨rfl, (blockSize_gt p.k p.C₂).1⟩
    K3 := ⟨by
      rw [Par.γ, div_div_eq_mul_div, div_one, Par.Q, bigQ, Par.κ, Par.J, Nat.cast_pow,
        Nat.cast_mul], rfl, bigQ_pos hk⟩
    K4 := by
      rw [Par.γ, Par.J, one_div, inv_mul_eq_div, lt_div_iff₀ (cpos (bigJ_pos p.k))]
      exact_mod_cast (blockSize_gt p.k p.C₂).2.1
    K5 := ⟨by
      rw [Par.g, one_div_pow, one_div, inv_mul_eq_div,
        lt_div_iff₀ (pow_pos (cpos (gInv_pos hk)) 4)]
      exact_mod_cast (blockSize_gt p.k p.C₂).2.2.1, by
      rw [Par.g, one_div, inv_mul_eq_div, one_lt_div (cpos (gInv_pos hk))]
      exact_mod_cast gInv_lt_blockSize hk h.2.2⟩
    K6 := by
      rw [Par.β, Par.α, Par.g, betaInv]
      push_cast
      ring
    K7 := ⟨by
      rw [Par.β, div_div_eq_mul_div, div_one, Par.K, bigK]
      exact_mod_cast le_refl (10 ^ 6 * betaInv p.k), bigK_pos hk⟩
    K8 := ⟨rfl, by rw [Par.η, Par.ε]; ring, by
      rw [Par.η, div_div_eq_mul_div, div_one, Par.M, bigM, Par.K]
      push_cast
      linarith, by
      rw [Par.δ, Par.η]
      refine one_div_le_one_div_of_le (by linarith) ?_
      exact_mod_cast bigK_le_bigM p.k, le_rfl⟩
    K9 := ⟨by
      rw [Par.β, div_div_eq_mul_div, div_one, Par.H₀]
      exact_mod_cast (blockSize_gt p.k p.C₂).2.2.2, by
      rw [Par.H₀]
      exact_mod_cast bigH_ge hk⟩
    K10 := ⟨xi_le_one hk p.C₂, xi_le_two hk p.C₂⟩
    K11 := ⟨even_blockSize p.k p.C₂, four_le_blockSize p.k p.C₂, rfl, bigF_ge p.k p.C₂⟩
    K12 := ⟨Nat.succ_pos _, by rw [Par.ξ, one_div_one_div]; exact ht, fun n hn => by
      rw [Par.ξ, one_div, inv_mul_eq_div]
      exact div_lt_div_of_pos_left (Nat.cast_pos.2 hn) (cpos (xiInv_pos hk p.C₂)) ht⟩
    T := ⟨rfl, by
      rw [Par.g, Par.γ, Par.J, Par.Q, gInv]
      push_cast
      ring, by
      rw [Par.χ, Par.δ, div_div_eq_mul_div, div_one]
      ring, by
      have hM0 : (bigM p.k : ℝ) ≠ 0 := (cpos (bigM_pos p.k)).ne'
      rw [Par.H₀, Par.χ, Par.δ, Par.K, Par.M, bigH]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp
      ring⟩
    α := inv_cast_bounds (alphaInv_pos hk)
    γ := inv_cast_bounds (bigJ_pos p.k)
    g := inv_cast_bounds (gInv_pos hk)
    β := inv_cast_bounds (betaInv_pos hk)
    ε := inv_bounds (by linarith)
    η := inv_bounds (by linarith)
    δ := inv_bounds (by linarith)
    ξ := inv_cast_bounds (xiInv_pos hk p.C₂)
    χ := by rw [Par.χ]; linarith [one_le_mul_of_one_le_of_one_le hK hM]
    ηε := by
      rw [Par.η, Par.ε]
      exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
    N := ⟨bigJ_pos p.k, bigM_pos p.k, blockSize_pos p.k p.C₂, bigF_pos p.k p.C₂⟩ }
theorem sf : SF := fun p n _ hn => by
  obtain ⟨h1, h2, h3, h4, h5⟩ := bigN_bounds hn
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [Par.ξ, one_div_pow, div_div_eq_mul_div, div_one]
    exact_mod_cast h3
  · rw [Par.ξ, div_div_eq_mul_div, div_one]
    exact_mod_cast h4
  · have h : ((3 * 10 ^ 6 * alphaInv p.k * p.s * p.F ^ 4 : ℕ) : ℝ) < n := Nat.cast_lt.2 h5
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    rw [Par.α, div_div_eq_mul_div, div_one]
    linarith
end Erdos132.New.Constants
end
section
namespace Erdos132.New.Chain
open Finset Complex
theorem rot_inner (j : ℕ) (f y : ℂ) :
    (I ^ j * f).re * (I ^ j * y).re + (I ^ j * f).im * (I ^ j * y).im =
      f.re * y.re + f.im * y.im := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih, pow_succ', mul_assoc, mul_assoc]
    simp only [I_mul_re, I_mul_im]
    ring
theorem exists_quadrant (f : ℂ) : ∃ j ∈ range 4, 0 ≤ (I ^ j * f).re ∧ (I ^ j * f).im ≤ 0 := by
  have h2 : (I : ℂ) ^ 2 = -1 := I_sq
  have h3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, h2]; ring
  rcases le_total 0 f.re with h | h <;> rcases le_total 0 f.im with h' | h'
  · exact ⟨3, by simp, by rw [h3]; simpa using h', by rw [h3]; simpa using h⟩
  · exact ⟨0, by simp, by simpa using h, by simpa using h'⟩
  · exact ⟨2, by simp, by rw [h2]; simpa using h, by rw [h2]; simpa using h'⟩
  · exact ⟨1, by simp, by simpa using h', by simpa using h⟩
theorem exists_exposed {Y : Finset ℂ} {x : ℂ} (hx : x ∈ layer Y) :
    ∃ f : ℂ, ∀ y ∈ Y, y ≠ x → f.re * y.re + f.im * y.im < f.re * x.re + f.im * x.im := by
  obtain ⟨φ, u, hφ, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Y.erase x).finite_toSet).isClosed
    (FirstStep.mem_layer.1 hx).2
  have key : ∀ z : ℂ, φ z = φ 1 * z.re + φ I * z.im := fun z => by
    have hz : z = z.re • (1 : ℂ) + z.im • I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm z.im]
  refine ⟨⟨φ 1, φ I⟩, fun y hy hne => ?_⟩
  have h := (hφ y (subset_convexHull ℝ _ (mem_coe.2 (mem_erase.2 ⟨hne, hy⟩)))).trans hu
  rw [key y, key x] at h
  exact h
theorem exists_class (Y : Finset ℂ) :
    ∃ j : ℕ, ∃ T ⊆ layer Y, (layer Y).card ≤ 4 * T.card ∧
      ∀ x ∈ T, ∃ f : ℂ, 0 ≤ f.re ∧ f.im ≤ 0 ∧ ∀ y ∈ Y, y ≠ x →
        f.re * (I ^ j * y).re + f.im * (I ^ j * y).im <
          f.re * (I ^ j * x).re + f.im * (I ^ j * x).im := by
  choose! f hf using fun x (hx : x ∈ layer Y) => exists_exposed hx
  choose q hq4 hq using fun x => exists_quadrant (f x)
  obtain ⟨j, -, hj⟩ : ∃ j ∈ range 4,
      (layer Y).card ≤ 4 * ((layer Y).filter (fun x => q x = j)).card := by
    rcases Nat.eq_zero_or_pos (layer Y).card with h0 | h0
    · exact ⟨0, by simp, by omega⟩
    · obtain ⟨j, hj, hlt⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := layer Y)
        (t := range 4) (f := q) (n := ((layer Y).card - 1) / 4) (fun x _ => hq4 x)
        (by rw [card_range]; omega)
      exact ⟨j, hj, by omega⟩
  refine ⟨j, (layer Y).filter (fun x => q x = j), filter_subset _ _, hj, fun x hx => ?_⟩
  obtain ⟨hxL, rfl⟩ := mem_filter.1 hx
  refine ⟨I ^ q x * f x, (hq x).1, (hq x).2, fun y hy hne => ?_⟩
  rw [rot_inner, rot_inner]
  exact hf x hxL y hy hne
theorem step3 {f g p q : ℂ} (hf : 0 ≤ f.re) (hf' : f.im ≤ 0) (hg : 0 ≤ g.re) (hg' : g.im ≤ 0)
    (h1 : f.re * q.re + f.im * q.im < f.re * p.re + f.im * p.im)
    (h2 : g.re * p.re + g.im * p.im < g.re * q.re + g.im * q.im) :
    (p.re < q.re ∧ p.im < q.im) ∨ (q.re < p.re ∧ q.im < p.im) := by
  rcases lt_trichotomy p.re q.re with h | h | h
  · refine Or.inl ⟨h, lt_of_not_ge fun h3 => ?_⟩
    nlinarith [mul_nonneg hf (sub_nonneg.2 h.le),
      mul_nonneg_of_nonpos_of_nonpos hf' (sub_nonpos.2 h3)]
  · rw [h] at h1 h2
    rcases le_total p.im q.im with h3 | h3
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos hg' (sub_nonpos.2 h3)]
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos hf' (sub_nonpos.2 h3)]
  · refine Or.inr ⟨h, lt_of_not_ge fun h3 => ?_⟩
    nlinarith [mul_nonneg hg (sub_nonneg.2 h.le),
      mul_nonneg_of_nonpos_of_nonpos hg' (sub_nonpos.2 h3)]
theorem step4 {f p q r : ℂ} (hf : 0 ≤ f.re) (hf' : f.im ≤ 0)
    (hpq : p.re < q.re ∧ p.im < q.im) (hqr : q.re < r.re ∧ q.im < r.im)
    (h1 : f.re * p.re + f.im * p.im < f.re * q.re + f.im * q.im)
    (h2 : f.re * r.re + f.im * r.im < f.re * q.re + f.im * q.im) :
    (q.im - p.im) * (r.re - q.re) < (r.im - q.im) * (q.re - p.re) := by
  obtain ⟨hA1, hA2⟩ := hpq
  obtain ⟨hB1, hB2⟩ := hqr
  have ha : 0 < f.re := by
    by_contra h
    have h0 : f.re = 0 := le_antisymm (not_lt.1 h) hf
    rw [h0] at h1
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hf' (sub_nonpos.2 hA2.le)]
  have hb : f.im < 0 := by
    by_contra h
    have h0 : f.im = 0 := le_antisymm hf' (not_lt.1 h)
    rw [h0] at h2
    nlinarith [mul_nonneg hf (sub_nonneg.2 hB1.le)]
  by_contra hD
  nlinarith [mul_nonneg (mul_nonneg ha.le (neg_nonneg.2 hb.le)) (sub_nonneg.2 (not_lt.1 hD)),
    mul_pos (sub_pos.2 h1) (mul_pos (neg_pos.2 hb) (sub_pos.2 hB2)),
    mul_nonneg (mul_nonneg (neg_nonneg.2 hb.le) (sub_nonneg.2 hA2.le)) (sub_nonneg.2 h2.le),
    mul_pos ha (neg_pos.2 hb)]
theorem exists_enum (T : Finset ℂ) (g : ℂ → ℝ) (hg : Set.InjOn g (T : Set ℂ)) :
    ∃ v : ℕ → ℂ, (∀ i < T.card, v i ∈ T) ∧
      ∀ a b, a < b → b < T.card → g (v a) < g (v b) := by
  have hcard : (T.image g).card = T.card := card_image_of_injOn hg
  have hmem : ∀ i, ∃ p ∈ T, g p = (T.image g).orderEmbOfFin hcard i := fun i =>
    mem_image.1 (orderEmbOfFin_mem _ hcard i)
  choose v hv hgv using hmem
  refine ⟨fun i => if h : i < T.card then v ⟨i, h⟩ else 0, fun i hi => ?_,
    fun a b hab hb => ?_⟩
  · simp only [dif_pos hi]
    exact hv _
  · simp only [dif_pos hb, dif_pos (hab.trans hb), hgv]
    exact ((T.image g).orderEmbOfFin hcard).strictMono (Fin.mk_lt_mk.2 hab)
theorem exists_chain_set (Y : Finset ℂ) :
    ∃ j : ℕ, ∃ T ⊆ layer Y, (layer Y).card ≤ 4 * T.card ∧
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q →
        ((I ^ j * p).re < (I ^ j * q).re ∧ (I ^ j * p).im < (I ^ j * q).im) ∨
        ((I ^ j * q).re < (I ^ j * p).re ∧ (I ^ j * q).im < (I ^ j * p).im)) ∧
      ∀ p ∈ T, ∀ q ∈ T, ∀ r ∈ T, (I ^ j * p).re < (I ^ j * q).re →
        (I ^ j * q).re < (I ^ j * r).re →
        ((I ^ j * q).im - (I ^ j * p).im) * ((I ^ j * r).re - (I ^ j * q).re) <
          ((I ^ j * r).im - (I ^ j * q).im) * ((I ^ j * q).re - (I ^ j * p).re) := by
  obtain ⟨j, T, hT, hcard, hexp⟩ := exists_class Y
  have hY : ∀ x ∈ T, x ∈ Y := fun x hx => (FirstStep.mem_layer.1 (hT hx)).1
  have h3 : ∀ p ∈ T, ∀ q ∈ T, p ≠ q →
      ((I ^ j * p).re < (I ^ j * q).re ∧ (I ^ j * p).im < (I ^ j * q).im) ∨
      ((I ^ j * q).re < (I ^ j * p).re ∧ (I ^ j * q).im < (I ^ j * p).im) := by
    intro p hp q hq hne
    obtain ⟨f, hf, hf', h1⟩ := hexp p hp
    obtain ⟨g, hg, hg', h2⟩ := hexp q hq
    exact step3 hf hf' hg hg' (h1 q (hY q hq) hne.symm) (h2 p (hY p hp) hne)
  refine ⟨j, T, hT, hcard, h3, fun p hp q hq r hr hpq hqr => ?_⟩
  have hne1 : p ≠ q := fun h => hpq.ne (by rw [h])
  have hne2 : q ≠ r := fun h => hqr.ne (by rw [h])
  obtain ⟨f, hf, hf', h⟩ := hexp q hq
  refine step4 hf hf' ⟨hpq, ?_⟩ ⟨hqr, ?_⟩ (h p (hY p hp) hne1) (h r (hY r hr) hne2.symm)
  · exact ((h3 p hp q hq hne1).resolve_right fun h' => lt_asymm hpq h'.1).2
  · exact ((h3 q hq r hr hne2).resolve_right fun h' => lt_asymm hqr h'.1).2
theorem l103 : L103 := fun Y => by
  obtain ⟨j, T, hT, hcard, h3, h4⟩ := exists_chain_set Y
  obtain ⟨v, hv, hmono⟩ := exists_enum T (fun z => (I ^ j * z).re) (fun p hp q hq h => by
    by_contra hne
    rcases h3 p hp q hq hne with h' | h'
    · exact h'.1.ne h
    · exact h'.1.ne' h)
  refine ⟨j, v, T.card, fun i hi => hT (hv i hi), hcard,
    And.intro (fun a b hab hb => ?_) (fun a b c hab hbc hc => ?_)⟩
  · have hlt := hmono a b hab hb
    exact (h3 _ (hv a (hab.trans hb)) _ (hv b hb) fun h => hlt.ne (by rw [h])).resolve_right
      fun h' => lt_asymm hlt h'.1
  · have hb := hbc.trans hc
    exact h4 _ (hv a (hab.trans hb)) _ (hv b hb) _ (hv c hc) (hmono a b hab hb)
      (hmono b c hbc hc)
theorem dist_rot (j : ℕ) (a b : ℂ) : dist (I ^ j * a) (I ^ j * b) = dist a b := by
  rw [Complex.dist_eq, Complex.dist_eq, ← mul_sub, norm_mul, norm_pow, norm_I, one_pow, one_mul]
theorem inj_of_dist {g : ℂ → ℂ} (hg : ∀ a b, dist (g a) (g b) = dist a b) {a b : ℂ}
    (h : g a = g b) : a = b :=
  dist_eq_zero.1 (by rw [← hg, h, dist_self])
theorem card_image_of_dist {g : ℂ → ℂ} (hg : ∀ a b, dist (g a) (g b) = dist a b)
    (X : Finset ℂ) : (X.image g).card = X.card :=
  card_image_of_injective _ fun _ _ h => inj_of_dist hg h
theorem distances_image {g : ℂ → ℂ} (hg : ∀ a b, dist (g a) (g b) = dist a b)
    (X : Finset ℂ) : distances (X.image g) = distances X := by
  ext d
  rw [FirstStep.mem_distances, FirstStep.mem_distances]
  constructor
  · rintro ⟨a', ha', b', hb', hne, rfl⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.1 ha'
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hb'
    exact ⟨a, ha, b, hb, fun h => hne (by rw [h]), (hg a b).symm⟩
  · rintro ⟨a, ha, b, hb, hne, rfl⟩
    exact ⟨g a, mem_image_of_mem g ha, g b, mem_image_of_mem g hb,
      fun h => hne (inj_of_dist hg h), hg a b⟩
theorem mult_image {g : ℂ → ℂ} (hg : ∀ a b, dist (g a) (g b) = dist a b) (X : Finset ℂ)
    {d : ℝ} (hd : d ≠ 0) : mult (X.image g) d = mult X d := by
  refine Nat.eq_of_mul_eq_mul_left two_pos ?_
  rw [← FirstStep.card_offDiag_filter _ hd, ← FirstStep.card_offDiag_filter _ hd]
  symm
  refine card_bij (fun p _ => (g p.1, g p.2)) (fun p hp => ?_) (fun p _ q _ h => ?_)
    (fun p hp => ?_)
  · rw [mem_filter, mem_offDiag] at hp ⊢
    exact ⟨⟨mem_image_of_mem g hp.1.1, mem_image_of_mem g hp.1.2.1,
      fun h => hp.1.2.2 (inj_of_dist hg h)⟩, (hg _ _).trans hp.2⟩
  · exact Prod.ext (inj_of_dist hg (congrArg Prod.fst h)) (inj_of_dist hg (congrArg Prod.snd h))
  · rw [mem_filter, mem_offDiag] at hp
    obtain ⟨a, ha, h1⟩ := mem_image.1 hp.1.1
    obtain ⟨b, hb, h2⟩ := mem_image.1 hp.1.2.1
    refine ⟨(a, b), mem_filter.2 ⟨mem_offDiag.2 ⟨ha, hb, fun h => hp.1.2.2 ?_⟩, ?_⟩,
      Prod.ext h1 h2⟩
    · rw [← h1, ← h2]
      exact congrArg g h
    · rw [← hg, h1, h2]
      exact hp.2
theorem rare_image {g : ℂ → ℂ} (hg : ∀ a b, dist (g a) (g b) = dist a b) (X : Finset ℂ) :
    rare (X.image g) = rare X := by
  ext d
  rw [FirstStep.mem_rare, FirstStep.mem_rare, distances_image hg, card_image_of_dist hg]
  refine and_congr_right fun hd => ?_
  obtain ⟨a, -, b, -, hne, rfl⟩ := FirstStep.mem_distances.1 hd
  rw [mult_image hg X (dist_pos.2 hne).ne']
theorem d5 : D5 := fun j X =>
  ⟨card_image_of_dist (dist_rot j) X, distances_image (dist_rot j) X,
    fun _ hd => mult_image (dist_rot j) X hd, rare_image (dist_rot j) X⟩
theorem dist_lt_fwd {p q r : ℂ} (h1 : p.re ≤ q.re) (h2 : q.re < r.re) (h3 : p.im ≤ q.im)
    (h4 : q.im < r.im) : dist p q < dist p r := by
  refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
  rw [FirstStep.dist_sq_coords, FirstStep.dist_sq_coords]
  nlinarith
theorem dist_lt_bwd {p q r : ℂ} (h1 : q.re ≤ p.re) (h2 : r.re < q.re) (h3 : q.im ≤ p.im)
    (h4 : r.im < q.im) : dist p q < dist p r := by
  refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
  rw [FirstStep.dist_sq_coords, FirstStep.dist_sq_coords]
  nlinarith
theorem line_of_three {a b c : ℝ} {p q r : ℂ}
    (ht : (q.im - p.im) * (r.re - q.re) < (r.im - q.im) * (q.re - p.re))
    (hp : a * p.re + b * p.im + c = 0) (hq : a * q.re + b * q.im + c = 0)
    (hr : a * r.re + b * r.im + c = 0) : a = 0 ∧ b = 0 := by
  have hD := (sub_pos.2 ht).ne'
  constructor
  · refine (mul_eq_zero.1 ?_).resolve_right hD
    linear_combination (r.im - q.im) * (hq - hp) - (q.im - p.im) * (hr - hq)
  · refine (mul_eq_zero.1 ?_).resolve_right hD
    linear_combination (q.re - p.re) * (hr - hq) - (r.re - q.re) * (hq - hp)
theorem det_pos {p q r : ℂ}
    (ht : (q.im - p.im) * (r.re - q.re) < (r.im - q.im) * (q.re - p.re)) :
    0 < (q.re - p.re) * (r.im - p.im) - (q.im - p.im) * (r.re - p.re) := by
  linarith
theorem turn_trans {p q r s : ℂ} (hpq : p.re < q.re) (hqr : q.re < r.re) (hrs : r.re < s.re)
    (h1 : (q.im - p.im) * (r.re - q.re) < (r.im - q.im) * (q.re - p.re))
    (h2 : (r.im - q.im) * (s.re - r.re) < (s.im - r.im) * (r.re - q.re)) :
    (q.im - p.im) * (s.re - r.re) < (s.im - r.im) * (q.re - p.re) := by
  by_contra h
  nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 hrs), mul_pos (sub_pos.2 h2) (sub_pos.2 hpq),
    mul_nonneg (sub_nonneg.2 (not_lt.1 h)) (sub_pos.2 hqr).le]
theorem exists_three {α : Type*} [LinearOrder α] {s : Finset α} (h : 2 < s.card) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a < b ∧ b < c :=
  ⟨_, s.orderEmbOfFin_mem rfl ⟨0, by omega⟩, _, s.orderEmbOfFin_mem rfl ⟨1, by omega⟩, _,
    s.orderEmbOfFin_mem rfl ⟨2, h⟩, (s.orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def]),
    (s.orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def])⟩
theorem c14 : C14 := fun w L hw => by
  obtain ⟨h1, h2⟩ := hw
  have hle : ∀ a b, a ≤ b → b < L → (w a).re ≤ (w b).re ∧ (w a).im ≤ (w b).im :=
    fun a b hab hb => by
      rcases hab.eq_or_lt with rfl | h
      · exact ⟨le_rfl, le_rfl⟩
      · exact ⟨(h1 _ _ h hb).1.le, (h1 _ _ h hb).2.le⟩
  refine ⟨fun a b c hab => ?_, fun a b c hab hbc hc => ?_, fun a b c hab hbc hc => ?_,
    fun i j k hij hjk hk => det_pos (h2 i j k hij hjk hk), fun i j k l hij hjk hkl hl => ?_⟩
  · by_contra hcard
    obtain ⟨i, hi, j, hj, k, hk, hij, hjk⟩ := exists_three (not_le.1 hcard)
    rw [mem_filter, mem_range] at hi hj hk
    obtain ⟨ha, hb⟩ := line_of_three (h2 i j k hij hjk hk.1) hi.2 hj.2 hk.2
    exact hab.elim (fun h => h ha) (fun h => h hb)
  · have hb := hbc.trans hc
    exact dist_lt_fwd (hle a b hab hb).1 (h1 b c hbc hc).1 (hle a b hab hb).2 (h1 b c hbc hc).2
  · have hb := lt_of_le_of_lt hbc hc
    exact dist_lt_bwd (hle b c hbc hc).1 (h1 a b hab hb).1 (hle b c hbc hc).2 (h1 a b hab hb).2
  · have hk := hkl.trans hl
    rcases hjk.eq_or_lt with rfl | hjk
    · exact h2 i j l hij hkl hl
    · exact turn_trans (h1 i j hij (hjk.trans hk)).1 (h1 j k hjk hk).1 (h1 k l hkl hl).1
        (h2 i j k hij hjk hk) (h2 j k l hjk hkl hl)
end Erdos132.New.Chain
end
section
namespace Erdos132.New.Ranks
open Finset
theorem f3 : F3 := by
  intro X R hR h1 h2
  classical
  have hsum : ∑ d ∈ distances X, 2 * mult X d = X.card * X.card - X.card := by
    rw [← offDiag_card, FirstStep.distances_eq,
      card_eq_sum_card_image (fun p : ℂ × ℂ => dist p.1 p.2) X.offDiag]
    refine sum_congr rfl fun d hd => ?_
    rw [← FirstStep.distances_eq] at hd
    obtain ⟨a, -, b, -, hab, rfl⟩ := FirstStep.mem_distances.1 hd
    exact (FirstStep.card_offDiag_filter X (dist_pos.2 hab).ne').symm
  have hrare : rare X = (distances X).filter (fun d => mult X d ≤ X.card) := by
    ext d
    rw [FirstStep.mem_rare, mem_filter]
  have hsplit := card_filter_add_card_filter_not (s := distances X) (fun d => mult X d ≤ X.card)
  rw [← hrare] at hsplit
  have hfreq : ((distances X).filter fun d => ¬ mult X d ≤ X.card).card * (2 * (X.card + 1)) ≤
      X.card * X.card - X.card := by
    rw [← hsum, ← smul_eq_mul, ← sum_const]
    refine (sum_le_sum fun d hd => ?_).trans
      (sum_le_sum_of_subset (filter_subset _ (distances X)))
    have := (mem_filter.1 hd).2
    omega
  generalize ((distances X).filter fun d => ¬ mult X d ≤ X.card).card = f at hsplit hfreq
  have hsq : X.card ≤ X.card * X.card := Nat.le_mul_self _
  have h6 : f * (2 * (X.card + 1)) + X.card ≤ X.card * X.card := by omega
  have hf : 2 * f < X.card := by
    by_contra h
    nlinarith [Nat.mul_le_mul_right (X.card + 1) (not_lt.1 h)]
  omega
theorem sup_sub {I : Finset ℕ} {f : ℕ → ℕ} {x y : ℕ} (hx : x ∈ I) (hy : y ∈ I)
    (h : ∀ b ∈ I, f x ≤ f b ∧ f b ≤ f y) :
    ((I ×ˢ I).sup fun q => f q.1 - f q.2) = f y - f x :=
  le_antisymm (Finset.sup_le fun _ hq =>
      tsub_le_tsub (h _ (mem_product.1 hq).1).2 (h _ (mem_product.1 hq).2).1)
    (le_sup (f := fun q : ℕ × ℕ => f q.1 - f q.2) (mk_mem_product hy hx))
theorem mul_le_sum_add_sum {I I' A B : Finset ℕ} {r r' : ℕ → ℕ} {u c : ℕ}
    (hA : A ⊆ I) (hB : B ⊆ I') (huA : u ≤ A.card) (huB : u ≤ B.card)
    (h : ∀ a ∈ A, ∀ b ∈ B, c ≤ r a + r' b) :
    u * c ≤ ∑ a ∈ I, r a + ∑ b ∈ I', r' b := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp
  obtain ⟨a, ha, hamin⟩ := A.exists_min_image r (card_pos.1 (hu.trans_le huA))
  obtain ⟨b, hb, hbmin⟩ := B.exists_min_image r' (card_pos.1 (hu.trans_le huB))
  have key : ∀ {J K : Finset ℕ} {q : ℕ → ℕ} {x : ℕ}, K ⊆ J → u ≤ K.card →
      (∀ y ∈ K, q x ≤ q y) → u * q x ≤ ∑ y ∈ J, q y := fun hKJ hK hmin =>
    (Nat.mul_le_mul_right _ hK).trans ((card_nsmul_le_sum _ _ _ hmin).trans
      (sum_le_sum_of_subset hKJ))
  have h1 := key hA huA hamin
  have h2 := key hB huB hbmin
  have h3 := Nat.mul_le_mul_left u (h a ha b hb)
  rw [Nat.mul_add] at h3
  omega
theorem sum_pairs (n : ℕ) (G : ℕ → ℕ → ℕ) :
    ∑ q ∈ (range n ×ˢ range n).filter (fun q => q.1 < q.2), (G q.1 q.2 + G q.2 q.1) =
      ∑ j ∈ range n, ∑ i ∈ (range n).erase j, G j i := by
  rw [sum_add_distrib,
    sum_finset_product' (f := G) ((range n ×ˢ range n).filter fun q => q.1 < q.2) (range n)
      (fun j => (range n).filter (j < ·))
      (fun p => by simp only [mem_filter, mem_product, and_assoc]),
    sum_finset_product_right' (f := fun i j => G j i)
      ((range n ×ˢ range n).filter fun q => q.1 < q.2) (range n)
      (fun j => (range n).filter (· < j)) (fun p => by simp only [mem_filter, mem_product]; tauto),
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_union (disjoint_filter.2 fun i _ h => lt_asymm h)]
  congr 1
  ext i
  simp only [mem_union, mem_filter, mem_erase, mem_range]
  omega
theorem rk_lt (X : Finset ℂ) {d e : ℝ} (h : d < e) (he : e ∈ distances X) :
    rk X d < rk X e := by
  refine card_lt_card ((ssubset_iff_of_subset fun x hx => ?_).2
    ⟨e, mem_filter.2 ⟨he, le_rfl⟩, fun h' => absurd (mem_filter.1 h').2 (not_le.2 h)⟩)
  rw [mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.trans h.le⟩
section rows
variable {X : Finset ℂ} {w : ℕ → ℂ} {L : ℕ}
theorem dist_mem (hw : SeqIn X w L) {x y : ℕ} (hx : x < L) (hy : y < L) (hxy : x ≠ y) :
    dist (w x) (w y) ∈ distances X := by
  refine FirstStep.mem_distances.2 ⟨w x, hw.2 x hx, w y, hw.2 y hy, fun h => ?_, rfl⟩
  rcases lt_or_gt_of_ne hxy with h1 | h1
  · exact absurd (congrArg Complex.re h) (hw.1.1 x y h1 hy).1.ne
  · exact absurd (congrArg Complex.re h) (hw.1.1 y x h1 hx).1.ne'
theorem ρ_self (X : Finset ℂ) (w : ℕ → ℂ) (a : ℕ) : ρ X w a a = 0 := by
  rw [ρ, dist_self, rk, card_eq_zero, filter_eq_empty_iff]
  intro e he
  obtain ⟨x, -, y, -, hxy, rfl⟩ := FirstStep.mem_distances.1 he
  exact not_le.2 (dist_pos.2 hxy)
theorem ρ_comm (X : Finset ℂ) (w : ℕ → ℂ) (a b : ℕ) : ρ X w a b = ρ X w b a := by
  rw [ρ, ρ, dist_comm]
theorem ρ_le_card (X : Finset ℂ) (w : ℕ → ℂ) (a b : ℕ) : ρ X w a b ≤ (distances X).card :=
  card_filter_le _ _
theorem ρ_lt (hC : C14) (hw : SeqIn X w L) {a b c : ℕ} (ha : a < L) (hc : c < L)
    (h : (a ≤ b ∧ b < c) ∨ (c < b ∧ b ≤ a)) : ρ X w a b < ρ X w a c :=
  rk_lt X (h.elim (fun h => (hC w L hw.1).C2 a b c h.1 h.2 hc)
    fun h => (hC w L hw.1).C2' c b a h.1 h.2 ha) (dist_mem hw ha hc (by omega))
theorem ρ_le (hC : C14) (hw : SeqIn X w L) {a b c : ℕ} (ha : a < L) (hc : c < L)
    (h : (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)) : ρ X w a b ≤ ρ X w a c := by
  rcases eq_or_ne b c with rfl | hbc
  · exact le_rfl
  · exact (ρ_lt hC hw ha hc (by omega)).le
theorem sub_le_rg {a b b' : ℕ} {I : Finset ℕ} (hb : b ∈ I) (hb' : b' ∈ I) :
    ρ X w a b - ρ X w a b' ≤ rg X w a I :=
  le_sup (f := fun q : ℕ × ℕ => ρ X w a q.1 - ρ X w a q.2) (mk_mem_product hb hb')
theorem tel_up (hC : C14) (hw : SeqIn X w L) {a i j : ℕ} (ha : a < L) (hai : a ≤ i)
    (hij : i ≤ j) (hj : j < L) : ρ X w a i + ∑ b ∈ Ico i j, step X w a b = ρ X w a j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have h := ρ_le hC hw ha hj (Or.inl ⟨hai.trans hij, Nat.le_succ j⟩)
    rw [sum_Ico_succ_top hij, ← add_assoc, ih (Nat.lt_of_succ_lt hj), step,
      Nat.dist_eq_sub_of_le h]
    omega
theorem tel_down (hC : C14) (hw : SeqIn X w L) {a i j : ℕ} (ha : a < L) (hij : i ≤ j)
    (hja : j ≤ a) : ρ X w a j + ∑ b ∈ Ico i j, step X w a b = ρ X w a i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have h : ρ X w a (j + 1) ≤ ρ X w a j :=
      ρ_le hC hw ha (by omega) (Or.inr ⟨Nat.le_succ j, hja⟩)
    have := ih (Nat.le_of_succ_le hja)
    rw [sum_Ico_succ_top hij, step, Nat.dist_eq_sub_of_le_right h]
    omega
end rows
theorem r105 (hC : C14) : R105 := by
  intro X w L hw a ha
  have hup : ∀ b c, a ≤ b → b ≤ c → c < L → ρ X w a b ≤ ρ X w a c :=
    fun b c h1 h2 h3 => ρ_le hC hw ha h3 (Or.inl ⟨h1, h2⟩)
  have hdn : ∀ b c, b ≤ c → c ≤ a → ρ X w a c ≤ ρ X w a b :=
    fun b c h1 h2 => ρ_le hC hw ha (by omega) (Or.inr ⟨h1, h2⟩)
  have hvr : vr X w L a = ρ X w a 0 + ρ X w a (L - 1) := by
    have han : a ≤ L - 1 := Nat.le_sub_one_of_lt ha
    have h1 := tel_down hC hw ha (Nat.zero_le a) le_rfl
    have h2 := tel_up hC hw ha le_rfl han (by omega)
    rw [ρ_self] at h1 h2
    rw [vr, range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le a) han]
    omega
  refine ⟨ρ_self X w a, fun b c h1 h2 h3 => ρ_lt hC hw ha h3 (Or.inl ⟨h1, h2⟩),
    fun b c h1 h2 => ρ_lt hC hw ha (by omega) (Or.inr ⟨h1, h2⟩), hvr, ?_, fun c d hd hcd => ?_⟩
  · have h1 := ρ_le_card X w a 0
    have h2 := ρ_le_card X w a (L - 1)
    omega
  rcases Nat.lt_or_ge c d with h | h
  swap
  · rw [Ico_eq_empty_of_le h, Ico_eq_empty_of_le (by omega : d - 1 ≤ c)]
    simp [rg]
  have hc1 : c ≤ d - 1 := Nat.le_sub_one_of_lt h
  have hmc : c ∈ Ico c d := mem_Ico.2 ⟨le_rfl, h⟩
  have hmd : d - 1 ∈ Ico c d := mem_Ico.2 ⟨hc1, by omega⟩
  rcases hcd with hac | hda
  ·
    have h3 := tel_up hC hw ha hac.le hc1 (by omega)
    rw [rg, sup_sub hmc hmd fun b hb => ?_]
    · omega
    · rw [mem_Ico] at hb
      exact ⟨hup c b hac.le hb.1 (by omega), hup b (d - 1) (by omega) (by omega) (by omega)⟩
  ·
    have h3 := tel_down hC hw ha hc1 (by omega)
    rw [rg, sup_sub hmd hmc fun b hb => ?_]
    · omega
    · rw [mem_Ico] at hb
      exact ⟨hdn b (d - 1) (by omega) (by omega), hdn c b hb.1 (by omega)⟩
theorem l106 (hC : C14) : L106 := by
  intro X w L hw a b a' b' c d c' d' u hba hb' hac hdu hac' hdu'
  rcases (Ico c d ×ˢ Ico c' d').eq_empty_or_nonempty with he | ⟨⟨x₀, y₀⟩, hxy⟩
  · rw [dst, he]
    simp
  rw [mem_product, mem_Ico, mem_Ico] at hxy
  refine mul_le_sum_add_sum (A := Ico d b) (B := Ico d' b') (Ico_subset_Ico_left (by omega))
    (Ico_subset_Ico_left (by omega)) (by rw [Nat.card_Ico]; omega) (by rw [Nat.card_Ico]; omega)
    fun a₁ ha₁ b₂ hb₂ => ?_
  rw [mem_Ico] at ha₁ hb₂
  have key : ∀ r ∈ dst w (Ico c d) (Ico c' d'),
      r ∈ distances X ∧ rk X r ∈ Icc (ρ X w a₁ a') (ρ X w a b₂) := by
    intro r hr
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := mem_image.1 hr
    rw [mem_product, mem_Ico, mem_Ico] at hp
    refine ⟨dist_mem hw (by omega) (by omega) (by omega), mem_Icc.2 ⟨?_, ?_⟩⟩
    · calc ρ X w a₁ a' ≤ ρ X w a₁ y :=
            ρ_le hC hw (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩)
        _ = ρ X w y a₁ := ρ_comm _ _ _ _
        _ ≤ ρ X w y x := ρ_le hC hw (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩)
        _ = ρ X w x y := ρ_comm _ _ _ _
    · calc ρ X w x y ≤ ρ X w x b₂ :=
            ρ_le hC hw (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩)
        _ = ρ X w b₂ x := ρ_comm _ _ _ _
        _ ≤ ρ X w b₂ a := ρ_le hC hw (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩)
        _ = ρ X w a b₂ := ρ_comm _ _ _ _
  have h7 := card_le_card_of_injOn (rk X) (fun r hr => (key r hr).2) fun r hr r' hr' hrr => by
    rcases lt_trichotomy r r' with h | h | h
    · exact absurd hrr (rk_lt X h (key r' hr').1).ne
    · exact h
    · exact absurd hrr (rk_lt X h (key r hr).1).ne'
  rw [Nat.card_Icc] at h7
  have e1 : ρ X w a₁ b₂ - ρ X w a₁ a' ≤ rg X w a₁ (Ico a' b') :=
    sub_le_rg (mem_Ico.2 ⟨by omega, hb₂.2⟩) (mem_Ico.2 ⟨le_rfl, by omega⟩)
  have e2 : ρ X w b₂ a - ρ X w b₂ a₁ ≤ rg X w b₂ (Ico a b) :=
    sub_le_rg (mem_Ico.2 ⟨le_rfl, by omega⟩) (mem_Ico.2 ⟨by omega, ha₁.2⟩)
  rw [ρ_comm X w b₂ a, ρ_comm X w b₂ a₁] at e2
  omega
theorem sum_rg_le (hC : C14) {X : Finset ℂ} {w : ℕ → ℂ} {L : ℕ} (hw : SeqIn X w L) {n : ℕ}
    {e f : ℕ → ℕ} (hef : ∀ j < n, e j ≤ f j ∧ f j ≤ L) (hord : ∀ i j, i < j → j < n → f i ≤ e j)
    {a : ℕ} (ha : a < L) {T : Finset ℕ} (hT : ∀ i ∈ T, i < n ∧ (a < e i ∨ f i ≤ a)) :
    ∑ i ∈ T, rg X w a (Ico (e i) (f i)) ≤ 2 * (distances X).card := by
  have h := r105 hC X w L hw a ha
  have hdisj : (T : Set ℕ).PairwiseDisjoint fun i => Ico (e i) (f i - 1) := by
    intro i hi i' hi' hne
    refine disjoint_left.2 fun b hb hb' => ?_
    rw [mem_Ico] at hb hb'
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have := hord i i' h1 (hT i' hi').1
      omega
    · have := hord i' i h1 (hT i hi).1
      omega
  refine le_trans ?_ h.2.2.2.2.1
  rw [vr, sum_congr rfl fun i hi => h.2.2.2.2.2 _ _ (hef i (hT i hi).1).2 (hT i hi).2,
    ← sum_biUnion hdisj]
  refine sum_le_sum_of_subset fun b hb => ?_
  obtain ⟨i, hi, hb⟩ := mem_biUnion.1 hb
  have := (hef i (hT i hi).1).2
  rw [mem_Ico] at hb
  exact mem_range.2 (by omega)
theorem l107 (hC : C14) : L107 := by
  intro X w L hw n e f hef hord
  calc _ = ∑ j ∈ range n, ∑ i ∈ (range n).erase j,
        ∑ a ∈ Ico (e j) (f j), rg X w a (Ico (e i) (f i)) :=
        sum_pairs n fun j i => ∑ a ∈ Ico (e j) (f j), rg X w a (Ico (e i) (f i))
    _ ≤ ∑ j ∈ range n, ∑ a ∈ Ico (e j) (f j), 2 * (distances X).card := by
        refine sum_le_sum fun j hj => ?_
        rw [sum_comm]
        refine sum_le_sum fun a ha => ?_
        rw [mem_range] at hj
        rw [mem_Ico] at ha
        refine sum_rg_le hC hw hef hord (ha.2.trans_le (hef j hj).2) fun i hi => ?_
        rw [mem_erase, mem_range] at hi
        refine ⟨hi.2, ?_⟩
        rcases lt_or_gt_of_ne hi.1 with h | h
        · exact Or.inr ((hord i j h hj).trans ha.1)
        · exact Or.inl (ha.2.trans_le (hord j i h hi.2))
    _ = 2 * (distances X).card * ∑ j ∈ range n, (f j - e j) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by rw [sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]
end Erdos132.New.Ranks
end
section
namespace Erdos132.New.Curves
open Finset
theorem coeffs_eq_zero {a b c d e f : ℝ} (h : ∀ z : ℂ, z ∈ zeroSet a b c d e f) :
    (a, b, c, d, e, f) = 0 := by
  have key := fun x y : ℝ => FirstStep.mem_zeroSet.1 (h ⟨x, y⟩)
  have h1 := key 0 0
  have h2 := key 1 0
  have h3 := key (-1) 0
  have h4 := key 0 1
  have h5 := key 0 (-1)
  have h6 := key 1 1
  norm_num at h1 h2 h3 h4 h5 h6
  simp only [Prod.mk_eq_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
theorem line_factor {a b c d e f : ℝ} {p v : ℂ}
    (h : Set.range (fun t : ℝ => p + t • v) ⊆ zeroSet a b c d e f) :
    ∃ A B C : ℝ, ∀ z : ℂ, Complex.normSq v *
        (a * z.re ^ 2 + b * z.re * z.im + c * z.im ^ 2 + d * z.re + e * z.im + f) =
      (v.im * z.re + -v.re * z.im + (v.re * p.im - v.im * p.re)) *
        (A * z.re + B * z.im + C) := by
  have h0 := FirstStep.mem_zeroSet.1 (h ⟨0, rfl⟩)
  have h1 := FirstStep.mem_zeroSet.1 (h ⟨1, rfl⟩)
  have h2 := FirstStep.mem_zeroSet.1 (h ⟨-1, rfl⟩)
  simp at h0 h1 h2
  refine ⟨(a - c) * v.im - b * v.re, (a - c) * v.re + b * v.im,
    ((a + c) * p.re + d) * v.im - ((a + c) * p.im + e) * v.re, fun z => ?_⟩
  rw [Complex.normSq_apply]
  linear_combination
    (((z.re - p.re) ^ 2 + (z.im - p.im) ^ 2) / 2 +
        (v.re * (z.re - p.re) + v.im * (z.im - p.im)) / 2) * h1 +
      (((z.re - p.re) ^ 2 + (z.im - p.im) ^ 2) / 2 -
        (v.re * (z.re - p.re) + v.im * (z.im - p.im)) / 2) * h2 +
      (v.re * v.re + v.im * v.im - ((z.re - p.re) ^ 2 + (z.im - p.im) ^ 2)) * h0
theorem mem_sphere_of_sq {o z : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : (z.re - o.re) ^ 2 + (z.im - o.im) ^ 2 = r ^ 2) : z ∈ Metric.sphere o r := by
  rw [Metric.mem_sphere, ← sq_eq_sq₀ dist_nonneg hr, FirstStep.dist_sq_coords]
  exact h
theorem zeroSet_subset_sphere {a b c d e f : ℝ} {o : ℂ} {r : ℝ} (hr : 0 < r)
    (hne : (a, b, c, d, e, f) ≠ 0) (h : Metric.sphere o r ⊆ zeroSet a b c d e f) :
    zeroSet a b c d e f ⊆ Metric.sphere o r := by
  have key : ∀ x y : ℝ, x ^ 2 + y ^ 2 = r ^ 2 →
      a * (o.re + x) ^ 2 + b * (o.re + x) * (o.im + y) + c * (o.im + y) ^ 2 +
        d * (o.re + x) + e * (o.im + y) + f = 0 := by
    intro x y hxy
    have hz := FirstStep.mem_zeroSet.1
      (h (mem_sphere_of_sq (z := ⟨o.re + x, o.im + y⟩) hr.le (by simpa using hxy)))
    exact hz
  have h1 := key r 0 (by ring)
  have h2 := key (-r) 0 (by ring)
  have h3 := key 0 r (by ring)
  have h4 := key 0 (-r) (by ring)
  have h5 := key (3 / 5 * r) (4 / 5 * r) (by ring)
  have hid : ∀ z : ℂ,
      r ^ 2 * (a * z.re ^ 2 + b * z.re * z.im + c * z.im ^ 2 + d * z.re + e * z.im + f) =
        a * r ^ 2 * ((z.re - o.re) ^ 2 + (z.im - o.im) ^ 2 - r ^ 2) := by
    intro z
    linear_combination r ^ 2 * (h1 + h2) / 2 + r * (z.re - o.re) * (h1 - h2) / 2 +
      r * (z.im - o.im) * (h3 - h4) / 2 +
      (z.re - o.re) * (z.im - o.im) * (25 / 12) * (h5 - 3 / 10 * (h1 - h2) -
        2 / 5 * (h3 - h4) - 9 / 50 * (h1 + h2) - 8 / 25 * (h3 + h4)) +
      (z.im - o.im) ^ 2 * (h3 + h4 - h1 - h2) / 2
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have ha : a ≠ 0 := fun ha => hne (coeffs_eq_zero fun z => FirstStep.mem_zeroSet.2
    ((mul_eq_zero.1 ((hid z).trans (by rw [ha]; ring))).resolve_left hr2))
  intro z hz
  have hz' := hid z
  rw [FirstStep.mem_zeroSet.1 hz, mul_zero] at hz'
  exact mem_sphere_of_sq hr.le
    (sub_eq_zero.1 ((mul_eq_zero.1 hz'.symm).resolve_left (mul_ne_zero ha hr2)))
theorem card_distances_mono {Y X : Finset ℂ} (h : Y ⊆ X) :
    (distances Y).card ≤ (distances X).card := by
  refine card_le_card fun d hd => ?_
  obtain ⟨u, hu, w, hw, huw, rfl⟩ := FirstStep.mem_distances.1 hd
  exact FirstStep.mem_distances.2 ⟨u, h hu, w, h hw, huw, rfl⟩
theorem size_one {R n : ℕ} (h : 2 * R ^ 2 + 3 ≤ n) : 0 < n ∧ 2 * R ≤ n := by
  have := Nat.le_self_pow two_ne_zero R
  omega
theorem circle_count {t ν n : ℕ} {ξ : ℝ} (ht : 0 < t) (hK : (n : ℝ) / t < ξ * n)
    (h : t * ν ≤ n) : (ν : ℝ) < ξ * n :=
  lt_of_le_of_lt ((le_div_iff₀ (Nat.cast_pos.2 ht)).2 (by rw [mul_comm]; exact_mod_cast h)) hK
theorem conic_count {C ν D n : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (hS3 : C / ξ ^ 4 ≤ n) (hD : D < n)
    (hconic : ν ^ 4 ≤ C * D ^ 3) : (ν : ℝ) < ξ * n := by
  by_contra hcon
  have h1 := pow_le_pow_left₀ (mul_nonneg hξ.le n.cast_nonneg) (not_lt.1 hcon) 4
  have h2 : (ν : ℝ) ^ 4 ≤ C * (D : ℝ) ^ 3 := by exact_mod_cast hconic
  have h3 := mul_le_mul_of_nonneg_right ((div_le_iff₀ (pow_pos hξ 4)).1 hS3)
    (pow_nonneg D.cast_nonneg 3)
  have h4 := mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ ((Nat.cast_lt (α := ℝ)).2 hD) D.cast_nonneg three_ne_zero)
    (mul_pos (Nat.cast_pos.2 (Nat.zero_lt_of_lt hD)) (pow_pos hξ 4))
  linarith
theorem card_line_le_two {w : ℕ → ℂ} {L : ℕ} (hC : Cf w L) {A B C : ℝ}
    (h0 : ¬(A = 0 ∧ B = 0 ∧ C = 0)) {I : Finset ℕ}
    (hI : ∀ i ∈ I, i < L ∧ A * (w i).re + B * (w i).im + C = 0) : I.card ≤ 2 := by
  by_cases hAB : A ≠ 0 ∨ B ≠ 0
  · exact (card_le_card fun i hi => mem_filter.2 ⟨mem_range.2 (hI i hi).1, (hI i hi).2⟩).trans
      (hC.C1 A B C hAB)
  · have hA : A = 0 := not_not.1 fun h => hAB (Or.inl h)
    have hB : B = 0 := not_not.1 fun h => hAB (Or.inr h)
    rw [card_eq_zero.2 (eq_empty_of_forall_notMem fun i hi =>
      h0 ⟨hA, hB, by simpa [hA, hB] using (hI i hi).2⟩)]
    exact Nat.zero_le 2
theorem zeroSet_count {X : Finset ℂ} {C₁ : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (hconic : ConicBound C₁)
    (hcircle : ∀ (o : ℂ) (r : ℝ), 0 < r → ∀ Y ⊆ X, (∀ z ∈ Y, dist z o = r) →
      (Y.card : ℝ) < ξ * X.card)
    (hF3 : (distances X).card < X.card) (hS3 : C₁ / ξ ^ 4 ≤ X.card) (hS4 : 4 / ξ < X.card)
    {w : ℕ → ℂ} {L : ℕ} (hw : SeqIn X w L) (hC : Cf w L) {a b c d e f : ℝ}
    (hne : (a, b, c, d, e, f) ≠ 0) {I : Finset ℕ}
    (hI : ∀ i ∈ I, i < L ∧ w i ∈ zeroSet a b c d e f) : (I.card : ℝ) < ξ * X.card := by
  classical
  have hsmall : ∀ ν : ℕ, ν ≤ 4 → (ν : ℝ) < ξ * X.card := fun ν h =>
    lt_of_le_of_lt (b := (4 : ℝ)) (by exact_mod_cast h)
      (by rw [mul_comm]; exact (div_lt_iff₀ hξ).1 hS4)
  by_cases hl : ∃ p v : ℂ, v ≠ 0 ∧ Set.range (fun t : ℝ => p + t • v) ⊆ zeroSet a b c d e f
  ·
    obtain ⟨p, v, hv, hpv⟩ := hl
    obtain ⟨A, B, C, hfac⟩ := line_factor hpv
    have hN : Complex.normSq v ≠ 0 := fun h0 => hv (Complex.normSq_eq_zero.1 h0)
    have h1 := card_line_le_two hC (fun h => hv (Complex.ext (by simpa using h.2.1) h.1))
      (I := I.filter fun i =>
        v.im * (w i).re + -v.re * (w i).im + (v.re * p.im - v.im * p.re) = 0)
      fun i hi => ⟨(hI i (mem_filter.1 hi).1).1, (mem_filter.1 hi).2⟩
    have h2 := card_line_le_two hC (A := A) (B := B) (C := C)
      (fun h => hne (coeffs_eq_zero fun z => FirstStep.mem_zeroSet.2
        ((mul_eq_zero.1 ((hfac z).trans (by rw [h.1, h.2.1, h.2.2]; ring))).resolve_left hN)))
      (I := I.filter fun i =>
        ¬(v.im * (w i).re + -v.re * (w i).im + (v.re * p.im - v.im * p.re) = 0))
      fun i hi => by
        have hz0 := hfac (w i)
        rw [FirstStep.mem_zeroSet.1 (hI i (mem_filter.1 hi).1).2, mul_zero] at hz0
        exact ⟨(hI i (mem_filter.1 hi).1).1,
          (mul_eq_zero.1 hz0.symm).resolve_left (mem_filter.1 hi).2⟩
    have h3 := card_filter_add_card_filter_not (s := I)
      (fun i => v.im * (w i).re + -v.re * (w i).im + (v.re * p.im - v.im * p.re) = 0)
    exact hsmall _ (by omega)
  ·
    have hinj : Set.InjOn w I := fun i hi j hj hij => by
      by_contra hne'
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · exact (hw.1.1 i j h (hI j hj).1).1.ne (congrArg Complex.re hij)
      · exact (hw.1.1 j i h (hI i hi).1).1.ne (congrArg Complex.re hij.symm)
    rw [← card_image_of_injOn hinj]
    have hYX : I.image w ⊆ X := fun z hz => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
      exact hw.2 i (hI i hi).1
    have hYZ : (↑(I.image w) : Set ℂ) ⊆ zeroSet a b c d e f := fun z hz => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 hz)
      exact (hI i hi).2
    by_cases hc : ∃ (o : ℂ) (r : ℝ), 0 < r ∧ Metric.sphere o r ⊆ zeroSet a b c d e f
    ·
      obtain ⟨o, r, hr, hor⟩ := hc
      exact hcircle o r hr _ hYX fun z hz =>
        Metric.mem_sphere.1 (zeroSet_subset_sphere hr hne hor (hYZ (mem_coe.2 hz)))
    ·
      by_cases h2 : 2 ≤ (I.image w).card
      · exact conic_count hξ hS3 ((card_distances_mono hYX).trans_lt hF3)
          (hconic a b c d e f (fun p v hv hpv => hl ⟨p, v, hv, hpv⟩)
            (fun o r hr hor => hc ⟨o, r, hr, hor⟩) _ hYZ h2)
      · exact hsmall _ (by omega)
theorem union_count {ι β : Type*} [DecidableEq β] {T : Finset ι} {Yf : ι → Finset β} {B : ℝ}
    {F : ℕ} (hB : 0 < B) (hF : 0 < F) (hT : T.card ≤ F)
    (h : ∀ i ∈ T, ((Yf i).card : ℝ) < B) : ((T.biUnion Yf).card : ℝ) < F * B := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simpa using mul_pos (Nat.cast_pos.2 hF) hB
  · calc ((T.biUnion Yf).card : ℝ) ≤ ∑ i ∈ T, ((Yf i).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ < ∑ _i ∈ T, B := sum_lt_sum_of_nonempty hne h
      _ = T.card * B := by rw [sum_const, nsmul_eq_mul]
      _ ≤ F * B := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hT) hB.le
theorem l108 : L108 := fun _ X h o r hr =>
  circle_count h.K.K12.1 (h.K.K12.2.2 X.card (size_one h.S.S1).1) (h.C X h.S.S2 h.H o r hr)
theorem l111 (hC : C14) (hF : F3) : L111 := by
  rintro p X h w L hw z ⟨a, b, c, d, e, f, hne, rfl⟩
  classical
  exact zeroSet_count h.K.ξ.1 h.conic
    (fun o r hr Y hY hYr => lt_of_le_of_lt
      (Nat.cast_le.2 (card_le_card fun x hx => mem_filter.2 ⟨hY hx, hYr x hx⟩))
      (l108 p X h o r hr))
    (hF X p.R h.H (size_one h.S.S1).1 (size_one h.S.S1).2) h.S.S3 h.S.S4 hw (hC w L hw.1) hne
    fun i hi => ⟨mem_range.1 (mem_filter.1 hi).1, (mem_filter.1 hi).2⟩
theorem l112 (hC : C14) (hF : F3) : L112 := by
  intro p X h w L hw Z hZ hIsZ
  classical
  refine lt_of_le_of_lt (Nat.cast_le.2 (card_le_card
      (t := Z.biUnion fun z => (range L).filter fun i => w i ∈ z) fun i hi => ?_))
    (union_count (mul_pos h.K.ξ.1 (Nat.cast_pos.2 (size_one h.S.S1).1)) h.K.N.2.2.2 hZ
      fun z hz => l111 hC hF p X h w L hw z (hIsZ z hz))
  obtain ⟨z, hz, hiz⟩ := (mem_filter.1 hi).2
  exact mem_biUnion.2 ⟨z, hz, mem_filter.2 ⟨(mem_filter.1 hi).1, hiz⟩⟩
end Erdos132.New.Curves
end
section
namespace Erdos132.New.Matches
open Finset
noncomputable section
def dt (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im
def cr (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re
def sol (u₁ u₂ : ℂ) (x₁ x₂ : ℝ) : ℂ :=
  ⟨(x₁ * u₂.im - x₂ * u₁.im) / cr u₁ u₂, (u₁.re * x₂ - u₂.re * x₁) / cr u₁ u₂⟩
theorem sol_spec {u₁ u₂ z : ℂ} {x₁ x₂ : ℝ} (h : cr u₁ u₂ ≠ 0) (h₁ : dt u₁ z = x₁)
    (h₂ : dt u₂ z = x₂) : z = sol u₁ u₂ x₁ x₂ := by
  subst h₁ h₂
  refine Complex.ext ?_ ?_ <;>
    (show _ = _ / _; rw [eq_div_iff h]; simp only [cr, dt]; ring)
theorem sol_affine (u₁ u₂ : ℂ) (x₁ x₂ y₁ y₂ z₁ z₂ s t : ℝ) :
    sol u₁ u₂ (x₁ + s * y₁ + t * z₁) (x₂ + s * y₂ + t * z₂) =
      sol u₁ u₂ x₁ x₂ + s • sol u₁ u₂ y₁ y₂ + t • sol u₁ u₂ z₁ z₂ := by
  refine Complex.ext ?_ ?_ <;> simp [sol] <;> ring
theorem cr_sol (u₁ u₂ : ℂ) (x₁ x₂ y₁ y₂ : ℝ) (h : cr u₁ u₂ ≠ 0) :
    cr (sol u₁ u₂ x₁ x₂) (sol u₁ u₂ y₁ y₂) = (x₁ * y₂ - y₁ * x₂) / cr u₁ u₂ := by
  have hD : cr u₁ u₂ = u₁.re * u₂.im - u₁.im * u₂.re := rfl
  simp only [sol]
  generalize cr u₁ u₂ = D at h hD ⊢
  simp only [cr]
  field_simp
  rw [hD]
  ring
def rhs (a₀ a b₀ b y : ℂ) : ℝ :=
  dt (a - a₀) y + (dt b b - dt b₀ b₀ - dt a a + dt a₀ a₀) / 2
theorem lin_of_dist {p q a₀ a b₀ b : ℂ} (h₀ : dist p a₀ = dist q b₀) (h : dist p a = dist q b) :
    dt (b - b₀) q = rhs a₀ a b₀ b p := by
  have e₀ := congrArg (· ^ 2) h₀
  have e := congrArg (· ^ 2) h
  simp only [FirstStep.dist_sq_coords] at e₀ e
  simp only [rhs, dt, Complex.sub_re, Complex.sub_im]
  linear_combination (e - e₀) / 2
def gmap (σ : Fin 6 → ℂ) (y : ℂ) : ℂ :=
  sol (σ 4 - σ 3) (σ 5 - σ 3) (rhs (σ 0) (σ 1) (σ 3) (σ 4) y) (rhs (σ 0) (σ 2) (σ 3) (σ 5) y)
def col₁ (σ : Fin 6 → ℂ) : ℂ := sol (σ 4 - σ 3) (σ 5 - σ 3) (σ 1 - σ 0).re (σ 2 - σ 0).re
def col₂ (σ : Fin 6 → ℂ) : ℂ := sol (σ 4 - σ 3) (σ 5 - σ 3) (σ 1 - σ 0).im (σ 2 - σ 0).im
theorem gmap_eq (σ : Fin 6 → ℂ) (y : ℂ) :
    gmap σ y = gmap σ 0 + y.re • col₁ σ + y.im • col₂ σ := by
  rw [gmap, gmap, col₁, col₂, ← sol_affine]
  congr 1 <;> simp [rhs, dt] <;> ring
theorem match_eq {σ : Fin 6 → ℂ} {p q : ℂ} (hb : cr (σ 4 - σ 3) (σ 5 - σ 3) ≠ 0)
    (h₀ : dist p (σ 0) = dist q (σ 3)) (h₁ : dist p (σ 1) = dist q (σ 4))
    (h₂ : dist p (σ 2) = dist q (σ 5)) : q = gmap σ p :=
  sol_spec hb (lin_of_dist h₀ h₁) (lin_of_dist h₀ h₂)
def ev (c : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (y : ℂ) : ℝ :=
  c.1 * y.re ^ 2 + c.2.1 * y.re * y.im + c.2.2.1 * y.im ^ 2 + c.2.2.2.1 * y.re +
    c.2.2.2.2.1 * y.im + c.2.2.2.2.2
def zs (c : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : Set ℂ :=
  zeroSet c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2
theorem mem_zs {c : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ} {y : ℂ} : y ∈ zs c ↔ ev c y = 0 :=
  FirstStep.mem_zeroSet
def coef (σ : Fin 6 → ℂ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (dt (col₁ σ) (col₁ σ) - 1, 2 * dt (col₁ σ) (col₂ σ), dt (col₂ σ) (col₂ σ) - 1,
    2 * dt (col₁ σ) (gmap σ 0 - σ 3) + 2 * (σ 0).re,
    2 * dt (col₂ σ) (gmap σ 0 - σ 3) + 2 * (σ 0).im,
    dt (gmap σ 0 - σ 3) (gmap σ 0 - σ 3) - dt (σ 0) (σ 0))
theorem poly_eq (σ : Fin 6 → ℂ) (y : ℂ) :
    dist (gmap σ y) (σ 3) ^ 2 - dist y (σ 0) ^ 2 = ev (coef σ) y := by
  rw [gmap_eq]
  simp only [ev, coef, FirstStep.dist_sq_coords, dt, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring
theorem rot_of_orth {c₁ c₂ : ℂ} (h₁ : dt c₁ c₁ = 1) (h₁₂ : dt c₁ c₂ = 0) (h₂ : dt c₂ c₂ = 1)
    (hpos : 0 < cr c₁ c₂) : c₂ = Complex.I * c₁ ∧ ‖c₁‖ = 1 := by
  simp only [dt, cr] at h₁ h₁₂ h₂ hpos
  have hsq : (c₁.re * c₂.im - c₁.im * c₂.re) ^ 2 = 1 := by
    linear_combination (c₂.re * c₂.re + c₂.im * c₂.im) * h₁ + h₂ -
      (c₁.re * c₂.re + c₁.im * c₂.im) * h₁₂
  have hcr : c₁.re * c₂.im - c₁.im * c₂.re = 1 :=
    (pow_eq_one_iff_of_nonneg hpos.le two_ne_zero).1 hsq
  have h0 : (c₂.re + c₁.im) ^ 2 + (c₂.im - c₁.re) ^ 2 = 0 := by
    linear_combination h₁ + h₂ - 2 * hcr
  obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0
  refine ⟨Complex.ext ?_ ?_, ?_⟩
  · rw [Complex.I_mul_re]; linarith [pow_eq_zero_iff (two_ne_zero) |>.1 ha]
  · rw [Complex.I_mul_im]; linarith [pow_eq_zero_iff (two_ne_zero) |>.1 hb]
  · refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply]; exact h₁
theorem gmap_motion {σ : Fin 6 → ℂ} (h : coef σ = 0)
    (hpos : 0 < cr (σ 1 - σ 0) (σ 2 - σ 0) * cr (σ 4 - σ 3) (σ 5 - σ 3)) :
    ‖col₁ σ‖ = 1 ∧ ∀ y, gmap σ y = col₁ σ * y + gmap σ 0 := by
  simp only [coef, Prod.mk_eq_zero] at h
  obtain ⟨h0, h1, h2, -⟩ := h
  have hb : cr (σ 4 - σ 3) (σ 5 - σ 3) ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have hcr : 0 < cr (col₁ σ) (col₂ σ) := by
    rw [col₁, col₂, cr_sol _ _ _ _ _ _ hb]
    exact div_pos_iff.2 (pos_and_pos_or_neg_and_neg_of_mul_pos hpos)
  obtain ⟨e, hn⟩ := rot_of_orth (by linarith) (by linarith) (by linarith) hcr
  refine ⟨hn, fun y => ?_⟩
  rw [gmap_eq, e]
  refine Complex.ext ?_ ?_ <;> simp <;> ring
def gmot (σ : Fin 6 → ℂ) : Motion :=
  if h : coef σ = 0 ∧ 0 < cr (σ 1 - σ 0) (σ 2 - σ 0) * cr (σ 4 - σ 3) (σ 5 - σ 3) then
    ⟨col₁ σ, gmap σ 0, (gmap_motion h.1 h.2).1⟩
  else 1
theorem lists (A : Finset ℂ) : ∃ (Z : Finset (Set ℂ)) (G : Finset Motion),
    Z.card ≤ A.card ^ 6 ∧ G.card ≤ A.card ^ 6 + 1 ∧ (∀ z ∈ Z, IsZ z) ∧ 1 ∈ G ∧
    ∀ σ : Fin 6 → ℂ, (∀ t, σ t ∈ A) →
      0 < cr (σ 1 - σ 0) (σ 2 - σ 0) * cr (σ 4 - σ 3) (σ 5 - σ 3) →
      ∀ p q : ℂ, dist p (σ 0) = dist q (σ 3) → dist p (σ 1) = dist q (σ 4) →
        dist p (σ 2) = dist q (σ 5) → (∀ z ∈ Z, p ∉ z) → ∃ g ∈ G, q = g p := by
  classical
  have hS : (Fintype.piFinset fun _ : Fin 6 => A).card = A.card ^ 6 := by simp
  refine ⟨(((Fintype.piFinset fun _ : Fin 6 => A).image coef).erase 0).image zs,
    insert 1 ((Fintype.piFinset fun _ : Fin 6 => A).image gmot), ?_, ?_, ?_,
    mem_insert_self _ _, ?_⟩
  · exact card_image_le.trans (card_erase_le.trans (card_image_le.trans hS.le))
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans hS.le))
  · intro z hz
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hz
    exact ⟨_, _, _, _, _, _, (mem_erase.1 hc).1, rfl⟩
  · intro σ hσ hpos p q h₀ h₁ h₂ hZ
    have hσ' := Fintype.mem_piFinset.2 hσ
    have hq := match_eq (right_ne_zero_of_mul hpos.ne') h₀ h₁ h₂
    have hP := poly_eq σ p
    rw [← hq, h₀, sub_self] at hP
    by_cases hc : coef σ = 0
    · refine ⟨gmot σ, mem_insert_of_mem (mem_image_of_mem _ hσ'), ?_⟩
      rw [hq, gmot, dif_pos ⟨hc, hpos⟩]
      exact (gmap_motion hc hpos).2 p
    · exact absurd (mem_zs.2 hP.symm)
        (hZ _ (mem_image_of_mem _ (mem_erase.2 ⟨hc, mem_image_of_mem _ hσ'⟩)))
theorem exists_three_lt {T : Finset ℝ} (h : 3 ≤ T.card) :
    ∃ d₀ ∈ T, ∃ d₁ ∈ T, ∃ d₂ ∈ T, d₀ < d₁ ∧ d₁ < d₂ :=
  ⟨_, T.orderEmbOfFin_mem rfl ⟨0, by omega⟩, _, T.orderEmbOfFin_mem rfl ⟨1, by omega⟩, _,
    T.orderEmbOfFin_mem rfl ⟨2, by omega⟩,
    (T.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 (by norm_num)),
    (T.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 (by norm_num))⟩
theorem cr_swap (x y z : ℂ) : cr (x - z) (y - z) = -cr (x - y) (z - y) := by
  simp only [cr, Complex.sub_re, Complex.sub_im]; ring
theorem union_bound {ι : Type*} [DecidableEq ι] (D : ι → Finset ℝ) (s : ℕ) (I : Finset ι)
    (hD : ∀ p ∈ I, s ≤ (D p).card)
    (hI : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → (D p ∩ D q).card ≤ 2) :
    I.card * s ≤ (I.biUnion D).card + I.card ^ 2 := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert p I hp ih =>
    have ih' := ih (fun x hx => hD x (mem_insert_of_mem hx))
      (fun x hx y hy => hI x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
    have h1 : (D p ∩ I.biUnion D).card ≤ 2 * I.card := by
      rw [inter_biUnion, mul_comm]
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 fun q hq => ?_).trans (by simp))
      exact hI p (mem_insert_self _ _) q (mem_insert_of_mem hq) (ne_of_mem_of_not_mem hq hp).symm
    have h2 := card_union_add_card_inter (D p) (I.biUnion D)
    have h3 := hD p (mem_insert_self _ _)
    rw [card_insert_of_notMem hp, biUnion_insert]
    nlinarith
theorem exists_big_class {ι : Type*} [DecidableEq ι] (B : Finset ι) (D : ι → Finset ℝ)
    (U : Finset ℝ) {s κ J : ℕ} (hJ : J = 2 * κ + 2) (hs : 2 * J ^ 2 < s) (hB : B.card = s)
    (hD : ∀ p ∈ B, s ≤ (D p).card) (hU : ∀ p ∈ B, D p ⊆ U) (hκ : U.card ≤ κ * s) :
    ∃ p ∈ B, s ≤ J * (B.filter fun q => q = p ∨ 3 ≤ (D p ∩ D q).card).card := by
  subst hJ
  by_contra hcon
  push Not at hcon
  obtain ⟨I, hI, hmax⟩ := exists_max_image
    (B.powerset.filter fun I => ∀ p ∈ I, ∀ q ∈ I, p ≠ q → (D p ∩ D q).card ≤ 2) card
    ⟨∅, by simp⟩
  rw [mem_filter, mem_powerset] at hI
  have hlt : I.card < 2 * κ + 2 := by
    by_contra hge
    obtain ⟨I', hI', hc⟩ := exists_subset_card_eq (not_lt.1 hge)
    have h1 := union_bound D s I' (fun p hp => hD p (hI.1 (hI' hp)))
      (fun p hp q hq => hI.2 p (hI' hp) q (hI' hq))
    have h2 : (I'.biUnion D).card ≤ U.card :=
      card_le_card (biUnion_subset.2 fun p hp => hU p (hI.1 (hI' hp)))
    rw [hc] at h1
    nlinarith [Nat.zero_le (κ * s)]
  have hcov : ∀ q ∈ B, ∃ p ∈ I, q = p ∨ 3 ≤ (D p ∩ D q).card := by
    intro q hq
    by_contra hno
    push Not at hno
    have hqI : q ∉ I := fun h => (hno q h).1 rfl
    have hins : ∀ x ∈ insert q I, ∀ y ∈ insert q I, x ≠ y → (D x ∩ D y).card ≤ 2 := by
      intro x hx y hy hxy
      rcases mem_insert.1 hx with rfl | hx' <;> rcases mem_insert.1 hy with rfl | hy'
      · exact absurd rfl hxy
      · rw [inter_comm]; exact Nat.le_of_lt_succ (hno y hy').2
      · exact Nat.le_of_lt_succ (hno x hx').2
      · exact hI.2 x hx' y hy' hxy
    have := hmax _ (mem_filter.2 ⟨mem_powerset.2 (insert_subset hq hI.1), hins⟩)
    rw [card_insert_of_notMem hqI] at this
    omega
  have h1 := (card_le_card fun q hq => (hcov q hq).elim fun p hp =>
    mem_biUnion.2 ⟨p, hp.1, mem_filter.2 ⟨hq, hp.2⟩⟩).trans
      (card_biUnion_le (t := fun p => B.filter fun q => q = p ∨ 3 ≤ (D p ∩ D q).card))
  rw [hB] at h1
  have h2 : ∑ p ∈ I, ((2 * κ + 2) *
      (B.filter fun q => q = p ∨ 3 ≤ (D p ∩ D q).card).card + 1) ≤ I.card * s :=
    (sum_le_card_nsmul _ _ s fun p hp => hcon p (hI.1 hp)).trans (by simp)
  rw [sum_add_distrib, ← mul_sum] at h2
  simp only [sum_const, smul_eq_mul, mul_one] at h2
  nlinarith [Nat.mul_le_mul_left (2 * κ + 2) h1, Nat.mul_le_mul_right s (Nat.succ_le_of_lt hlt)]
theorem gamma_le {γ : ℝ} {s J c : ℕ} (hγ : γ = 1 / J) (hJ : 0 < J) (h : s ≤ J * c) :
    γ * s ≤ c := by
  rw [hγ, one_div, inv_mul_le_iff₀ (Nat.cast_pos.2 hJ)]
  exact_mod_cast h
variable {w : ℕ → ℂ} {L : ℕ}
theorem dst_one (w : ℕ → ℂ) (i : ℕ) (A : Finset ℕ) :
    dst w {i} A = A.image fun a => dist (w i) (w a) := by
  ext d; simp [dst]
theorem mono_before (h : Cf w L) {A : Finset ℕ} (hA : A ⊆ range L) {i : ℕ}
    (hi : ∀ a ∈ A, i < a) : StrictMonoOn (fun a => dist (w i) (w a)) (A : Set ℕ) :=
  fun a ha a' ha' hlt => h.C2 i a a' (hi a ha).le hlt (mem_range.1 (hA ha'))
theorem anti_after (h : Cf w L) {A : Finset ℕ} {i : ℕ} (hL : i < L) (hi : ∀ a ∈ A, a < i) :
    StrictAntiOn (fun a => dist (w i) (w a)) (A : Set ℕ) :=
  fun a _ a' ha' hlt => h.C2' a a' i hlt (hi a' ha').le hL
theorem l121 (hC : C14) : L121 := by
  intro p hK w L hw A hA hAs
  have h := hC w L hw
  obtain ⟨Z, G, hZ, hG, hIsZ, h1, H⟩ := lists (A.image w)
  have hc : (A.image w).card ^ 6 ≤ p.s ^ 6 := by
    rw [← hAs]; exact Nat.pow_le_pow_left card_image_le 6
  refine ⟨Z, G, hZ.trans (hc.trans (Nat.le_of_succ_le hK.K11.2.2.2)), hIsZ,
    hG.trans ((Nat.succ_le_succ hc).trans hK.K11.2.2.2), h1, fun i hi j hj hij h3 hz => ?_⟩
  obtain ⟨d₀, hd₀, d₁, hd₁, d₂, hd₂, h01, h12⟩ := exists_three_lt h3
  simp only [dst_one, mem_inter, mem_image] at hd₀ hd₁ hd₂
  obtain ⟨⟨a₀, ha₀, rfl⟩, b₀, hb₀, e₀⟩ := hd₀
  obtain ⟨⟨a₁, ha₁, rfl⟩, b₁, hb₁, e₁⟩ := hd₁
  obtain ⟨⟨a₂, ha₂, rfl⟩, b₂, hb₂, e₂⟩ := hd₂
  have h01' : dist (w j) (w b₀) < dist (w j) (w b₁) := by rw [e₀, e₁]; exact h01
  have h12' : dist (w j) (w b₁) < dist (w j) (w b₂) := by rw [e₁, e₂]; exact h12
  have hpos : 0 < cr (w a₁ - w a₀) (w a₂ - w a₀) * cr (w b₁ - w b₀) (w b₂ - w b₀) := by
    have hL : ∀ {a}, a ∈ A → a < L := fun ha => mem_range.1 (hA ha)
    rcases hij with hb | hb
    · have mi := mono_before h hA fun a ha => (hb a ha).1
      have mj := mono_before h hA fun a ha => (hb a ha).2
      exact mul_pos
        (h.C3 _ _ _ ((mi.lt_iff_lt ha₀ ha₁).1 h01) ((mi.lt_iff_lt ha₁ ha₂).1 h12) (hL ha₂))
        (h.C3 _ _ _ ((mj.lt_iff_lt hb₀ hb₁).1 h01') ((mj.lt_iff_lt hb₁ hb₂).1 h12') (hL hb₂))
    · have mi := anti_after h hi fun a ha => (hb a ha).1
      have mj := anti_after h hj fun a ha => (hb a ha).2
      rw [cr_swap, cr_swap (w b₁)]
      exact mul_pos_of_neg_of_neg
        (neg_neg_of_pos (h.C3 _ _ _ ((mi.lt_iff_gt ha₁ ha₂).1 h12)
          ((mi.lt_iff_gt ha₀ ha₁).1 h01) (hL ha₀)))
        (neg_neg_of_pos (h.C3 _ _ _ ((mj.lt_iff_gt hb₁ hb₂).1 h12')
          ((mj.lt_iff_gt hb₀ hb₁).1 h01') (hL hb₀)))
  exact H (fun t => w (![a₀, a₁, a₂, b₀, b₁, b₂] t))
    (fun t => mem_image_of_mem w (by fin_cases t <;> assumption)) hpos (w i) (w j)
    e₀.symm e₁.symm e₂.symm hz
theorem l122 (hC : C14) (hM : Mot) : L122 := by
  intro p hK w L hw A hA hAs Z G hG B hB hBs hBA hBZ hκ
  have h := hC w L hw
  obtain ⟨i, hi, hle⟩ := exists_big_class B (fun i => dst w {i} A) (dst w B A) hK.K2.1
    hK.K2.2 hBs
    (fun i hi => by
      rw [dst_one, ← hAs, card_image_of_injOn]
      exact hBA.elim (fun hb => (mono_before h hA (hb i hi)).injOn)
        fun hb => (anti_after h (mem_range.1 (hB hi)) (hb i hi)).injOn)
    (fun i hi => image_subset_image (product_subset_product_left (singleton_subset_iff.2 hi)))
    hκ
  refine ⟨i, hi, gamma_le hK.T.1 hK.N.1
    (hle.trans (Nat.mul_le_mul_left _ (card_le_card fun j hj => ?_)))⟩
  obtain ⟨hj, hl⟩ := mem_filter.1 hj
  refine mem_filter.2 ⟨hj, hl.elim (fun e => ⟨1, hG.1, by rw [e, hM.1]⟩) fun h3 => ?_⟩
  exact hG.2 i (mem_range.1 (hB hi)) j (mem_range.1 (hB hj))
    (hBA.imp (fun hb a ha => ⟨hb i hi a ha, hb j hj a ha⟩)
      fun hb a ha => ⟨hb i hi a ha, hb j hj a ha⟩) h3 (hBZ i hi)
end
end Erdos132.New.Matches
end
section
namespace Erdos132.New.PopularSet
open Finset
open scoped Pointwise
section
variable {G : Type} [Group G] [DecidableEq G]
theorem rep_le (A : Finset G) (x : G) : rep A x ≤ A.card := card_filter_le _ _
theorem mem_of_rep_ne_zero {A : Finset G} {x : G} (h : rep A x ≠ 0) : x ∈ A⁻¹ * A := by
  obtain ⟨a, ha⟩ := card_ne_zero.1 h
  rw [mem_filter] at ha
  simpa using mul_mem_mul (inv_mem_inv ha.1) ha.2
theorem rep_inv (A : Finset G) (x : G) : rep A x⁻¹ = rep A x := by
  refine card_nbij' (· * x⁻¹) (· * x) ?_ ?_ ?_ ?_ <;> intro a ha <;>
    simp only [mem_coe, mem_filter] at ha <;> simp [ha]
theorem card_fiber (A : Finset G) (x : G) :
    ((A⁻¹ ×ˢ A).filter fun p => p.1 * p.2 = x).card = rep A x := by
  refine card_nbij' (fun p => p.1⁻¹) (fun a => (a⁻¹, a * x)) ?_ ?_ ?_ ?_ <;> intro p hp <;>
    simp only [mem_coe, mem_filter, mem_product, mem_inv'] at hp ⊢
  · obtain ⟨⟨hc, hb⟩, rfl⟩ := hp
    simpa [hc] using hb
  · simpa using hp
  · simp [← hp.2]
  · simp
theorem sum_rep (A : Finset G) : ∑ x ∈ A⁻¹ * A, rep A x = A.card ^ 2 := by
  have h := card_eq_sum_card_fiberwise (f := fun p : G × G => p.1 * p.2) (s := A⁻¹ ×ˢ A)
    (t := A⁻¹ * A) fun p hp => mul_mem_mul (mem_product.1 hp).1 (mem_product.1 hp).2
  simp only [card_fiber] at h
  rw [← h, card_product, card_inv, sq]
theorem card_pow_four_le (A : Finset G) :
    A.card ^ 4 ≤ (A * A⁻¹).card * ∑ x ∈ A⁻¹ * A, rep A x ^ 2 := by
  have h := le_card_mul_mul_mulEnergy A A⁻¹
  rw [card_inv, ← pow_add] at h
  have hs : A.mulEnergy A⁻¹ ≤ A⁻¹.mulEnergy A := by
    refine card_le_card_of_injOn (fun q => ((q.1.2⁻¹, q.2.2), (q.1.1, q.2.1⁻¹))) ?_ ?_
    · rintro ⟨⟨a, a'⟩, c, c'⟩ h
      simp only [mem_coe, mem_filter, mem_product, mem_inv', inv_inv] at h ⊢
      refine ⟨⟨⟨h.1.1.2, h.1.2.2⟩, h.1.1.1, h.1.2.1⟩, ?_⟩
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
      exact h.2
    · rintro ⟨⟨a, a'⟩, c, c'⟩ - ⟨⟨b, b'⟩, d, d'⟩ - h
      simp only [Prod.mk.injEq, inv_inj] at h ⊢
      tauto
  refine h.trans (Nat.mul_le_mul_left _ (hs.trans_eq ?_))
  rw [mulEnergy_eq_sum_sq']
  simp only [card_fiber]
theorem mem_pop {A : Finset G} {Q : ℝ} (hQ : 0 < Q) {x : G} :
    x ∈ pop A Q ↔ (A.card : ℝ) / (2 * Q) < rep A x := by
  rw [pop, mem_filter, and_iff_right_iff_imp]
  intro h
  refine mem_of_rep_ne_zero fun h0 => ?_
  rw [h0, Nat.cast_zero] at h
  exact h.not_ge (by positivity)
theorem pop_inv (A : Finset G) {Q : ℝ} (hQ : 0 < Q) : (pop A Q)⁻¹ = pop A Q := by
  ext x
  rw [mem_inv', mem_pop hQ, mem_pop hQ, rep_inv]
theorem card_le_pop {A : Finset G} {Q : ℝ} (hA : A.Nonempty) (hQ : 0 < Q)
    (h : ((A * A⁻¹).card : ℝ) ≤ Q * A.card) : (A.card : ℝ) / (2 * Q) ≤ (pop A Q).card := by
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have key : ∑ x ∈ A⁻¹ * A, (rep A x : ℝ) ^ 2 ≤ ∑ x ∈ A⁻¹ * A,
      ((if (A.card : ℝ) / (2 * Q) < rep A x then 1 else 0) * (A.card : ℝ) ^ 2
        + (A.card : ℝ) / (2 * Q) * rep A x) := by
    refine sum_le_sum fun x _ => ?_
    have h1 : (rep A x : ℝ) ≤ A.card := by exact_mod_cast rep_le A x
    have h0 : (0 : ℝ) ≤ rep A x := Nat.cast_nonneg _
    have hθ : (0 : ℝ) ≤ (A.card : ℝ) / (2 * Q) := by positivity
    split_ifs with hx
    · nlinarith [mul_nonneg hθ h0]
    · nlinarith [not_lt.1 hx]
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_boole, ← Nat.cast_sum, sum_rep,
    Nat.cast_pow] at key
  have h4 : (A.card : ℝ) ^ 4 ≤ (A * A⁻¹).card * ∑ x ∈ A⁻¹ * A, (rep A x : ℝ) ^ 2 := by
    exact_mod_cast card_pow_four_le A
  have h5 := h4.trans (mul_le_mul h key (by positivity) (by positivity))
  have e : Q * ((A.card : ℝ) / (2 * Q)) * (A.card : ℝ) ^ 3 = (A.card : ℝ) ^ 4 / 2 := by
    field_simp
  rw [pop, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left (a := (A.card : ℝ) ^ 3) ?_ (by positivity)
  linarith
theorem card_mul_mul_le {A U : Finset G} {θ : ℝ} (hU : ∀ u ∈ U, θ < rep A u) (Y : Finset G) :
    ((Y * U * A⁻¹).card : ℝ) * θ ≤ (Y * A⁻¹).card * (A * A⁻¹).card := by
  have hfib : ∀ z ∈ Y * U * A⁻¹,
      θ ≤ ((((Y * A⁻¹) ×ˢ (A * A⁻¹)).filter fun p => p.1 * p.2 = z).card : ℝ) := by
    intro z hz
    obtain ⟨yu, hyu, c, hc, rfl⟩ := mem_mul.1 hz
    obtain ⟨y, hy, u, hu, rfl⟩ := mem_mul.1 hyu
    refine (hU u hu).le.trans (Nat.cast_le.2
      (card_le_card_of_injOn (fun a => (y * a⁻¹, a * u * c)) ?_ ?_))
    · intro a ha
      have ha' := mem_filter.1 ha
      refine mem_filter.2 ⟨mem_product.2
        ⟨mul_mem_mul hy (inv_mem_inv ha'.1), mul_mem_mul ha'.2 hc⟩, ?_⟩
      simp [mul_assoc]
    · intro a _ b _ hab
      simpa using congrArg Prod.fst hab
  have h1 := sum_le_sum hfib
  rw [sum_const, nsmul_eq_mul, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter] at h1
  refine h1.trans ?_
  rw [← Nat.cast_mul, ← card_product]
  exact Nat.cast_le.2 (card_filter_le _ _)
theorem card_mul_pow_mul_le {A : Finset G} {Q : ℝ} (hA : A.Nonempty) (hQ : 0 < Q)
    (h : ((A * A⁻¹).card : ℝ) ≤ Q * A.card) (j : ℕ) :
    ((A * pop A Q ^ j * A⁻¹).card : ℝ) ≤ 2 ^ j * Q ^ (2 * j + 1) * A.card := by
  have hn : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have h3 := card_mul_mul_le (θ := (A.card : ℝ) / (2 * Q)) (fun u hu => (mem_pop hQ).1 hu)
      (A * pop A Q ^ j)
    have h5 := h3.trans (mul_le_mul ih h (by positivity) (by positivity))
    rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h5
    rw [pow_succ, ← mul_assoc A]
    refine le_of_mul_le_mul_right (h5.trans_eq ?_) hn
    ring
end
theorem p91 : P91 := by
  intro G _ _ A Q hA hQ h
  have hQ0 : 0 < Q := one_pos.trans_le hQ
  exact ⟨fun _ => mem_pop hQ0, pop_inv A hQ0, card_le_pop hA hQ0 h, card_mul_pow_mul_le hA hQ0 h⟩
end Erdos132.New.PopularSet
end
section
namespace Erdos132.New.Motions
open Finset
open scoped Pointwise
theorem mot : Mot := by
  refine ⟨fun y => ?_, fun g k => ⟨fun y => ?_, rfl, rfl, fun x y => ?_,
    fun h1 => ⟨fun y => ?_, fun hy => Motion.ext h1 ?_⟩, fun hne y => ?_⟩⟩
  · show (1 : ℂ) * y + 0 = y
    ring
  · show g.l * k.l * y + (g.l * k.e + g.e) = g.l * (k.l * y + k.e) + g.e
    ring
  · show dist (g.l * x + g.e) (g.l * y + g.e) = dist x y
    rw [dist_add_right, dist_eq_norm, ← mul_sub, norm_mul, g.h, one_mul, dist_eq_norm]
  · show g.l * y + g.e = y + g.e
    rw [h1, one_mul]
  · obtain ⟨y, hy⟩ := hy
    have h : g.l * y + g.e = y := hy
    show g.e = 0
    linear_combination h - y * h1
  · have h : 1 - g.l ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    rw [eq_div_iff h]
    show g.l * y + g.e = y ↔ y * (1 - g.l) = g.e
    exact ⟨fun h' => by linear_combination -h', fun h' => by linear_combination -h'⟩
variable {G L X : Type*} [Group G] [CommGroup L] [Dist X]
def MotionLike (lin : G →* L) (app : G → X → X) : Prop :=
  (∀ g h y, app (g * h) y = app g (app h y)) ∧ (∀ y, app 1 y = y) ∧
  (∀ g y z, dist (app g y) (app g z) = dist y z) ∧
  (∀ g, lin g = 1 → g ≠ 1 → ∀ y, app g y ≠ y) ∧
  ∀ g, lin g ≠ 1 → ∃ o, app g o = o ∧ ∀ y, app g y = y → y = o
variable {lin : G →* L} {app : G → X → X}
theorem lin_eq_of_conj_eq (M : MotionLike lin app) {τ w v : G} (h1 : lin τ = 1) (hτ : τ ≠ 1)
    (h : w * τ * w⁻¹ = v * τ * v⁻¹) : lin w = lin v := by
  obtain ⟨hmul, -, -, htr, hfix⟩ := M
  by_contra hne
  obtain ⟨o, ho, huniq⟩ := hfix (v⁻¹ * w) (by
    rw [map_mul, map_inv, Ne, inv_mul_eq_one]
    exact fun h' => hne h'.symm)
  have hc : v⁻¹ * w * τ = τ * (v⁻¹ * w) := by
    simpa [mul_assoc] using congrArg (fun x => v⁻¹ * x * w) h
  exact htr τ h1 hτ o (huniq _ (by rw [← hmul, hc, hmul, ho]))
variable [DecidableEq G]
theorem commute_of_card_pow_lt (M : MotionLike lin app) {U W : Finset G} (hU : U⁻¹ = U)
    (hWU : W ⊆ U) (hW : Set.InjOn lin W) (hlt : (U ^ 7).card < W.card ^ 2) {u v : G}
    (hu : u ∈ U) (hv : v ∈ U) : u * v = v * u := by
  by_contra hne
  have hτ : u * v * u⁻¹ * v⁻¹ ≠ 1 := fun h =>
    hne (mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h))
  have hl : lin (u * v * u⁻¹ * v⁻¹) = 1 := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_right_comm (lin u), mul_inv_cancel,
      one_mul, mul_inv_cancel]
  have hinv : ∀ {x}, x ∈ U → x⁻¹ ∈ U := fun hx => hU ▸ inv_mem_inv hx
  refine absurd (card_le_card_of_injOn (s := W ×ˢ W) (t := U ^ 7)
    (fun p => p.1 * (u * v * u⁻¹ * v⁻¹) * p.1⁻¹ * p.2) ?_ ?_) ?_
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hp)
    simp only [← mul_assoc, pow_succ, pow_zero, one_mul, mem_coe]
    exact mul_mem_mul (mul_mem_mul (mul_mem_mul (mul_mem_mul (mul_mem_mul (mul_mem_mul
      (hWU h1) hu) hv) (hinv hu)) (hinv hv)) (hinv (hWU h1))) (hWU h2)
  · rintro ⟨p1, p2⟩ hp ⟨q1, q2⟩ hq h
    obtain ⟨hp1, hp2⟩ := mem_product.1 (mem_coe.1 hp)
    obtain ⟨hq1, hq2⟩ := mem_product.1 (mem_coe.1 hq)
    dsimp only at h
    obtain rfl : p2 = q2 := hW hp2 hq2 (by simpa [hl] using congrArg lin h)
    exact Prod.ext (hW hp1 hq1 (lin_eq_of_conj_eq M hl hτ (mul_right_cancel h))) rfl
  · rw [card_product, ← sq]
    exact not_le.2 hlt
theorem exists_fixed (M : MotionLike lin app) {A U : Finset G} {Q : ℝ} (hQ : 1 ≤ Q)
    (hA : Set.InjOn lin A) (hbig : 4096 * Q ^ 19 < A.card) (hU1 : U⁻¹ = U)
    (hU2 : (A.card : ℝ) ≤ U.card * (2 * Q))
    (hU3 : ∀ u ∈ U, (A.card : ℝ) < (A.filter (fun a => a * u ∈ A)).card * (2 * Q))
    (hU4 : ((A * U ^ 7 * A⁻¹).card : ℝ) ≤ 2 ^ 7 * Q ^ 15 * A.card) :
    ∃ (o : X) (a : G) (W : Finset G), (∀ w ∈ W, a * w ∈ A ∧ app w o = o) ∧
      (A.card : ℝ) < W.card * (4 * Q ^ 2) := by
  have hQ0 : 0 < Q := one_pos.trans_le hQ
  have hA0 : (0 : ℝ) < A.card := lt_trans (by positivity) hbig
  have hU0 : U.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [card_empty, Nat.cast_zero, zero_mul] at hU2
    linarith
  obtain ⟨a, ha, W, hWU, hWA, hlt⟩ : ∃ a ∈ A, ∃ W ⊆ U, (∀ w ∈ W, a * w ∈ A) ∧
      (U.card : ℝ) < W.card * (2 * Q) := by
    by_contra h
    have h1 := sum_lt_sum_of_nonempty hU0 hU3
    have h2 := sum_le_sum fun a ha => not_lt.1 fun hlt =>
      h ⟨a, ha, U.filter (fun u => a * u ∈ A), filter_subset _ _,
        fun w hw => (mem_filter.1 hw).2, hlt⟩
    simp only [← sum_mul, card_filter, sum_const, nsmul_eq_mul, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero] at h1 h2
    rw [sum_comm] at h1
    nlinarith
  have hW : Set.InjOn lin W := fun w hw w' hw' h =>
    mul_left_cancel (hA (hWA w hw) (hWA w' hw') (by simp [h]))
  have h3 : (A.card : ℝ) < W.card * (4 * Q ^ 2) := by
    nlinarith [mul_lt_mul_of_pos_right hlt (by positivity : (0 : ℝ) < 2 * Q)]
  have hcomm : ∀ u ∈ W, ∀ v ∈ W, u * v = v * u := by
    refine fun u hu v hv => commute_of_card_pow_lt M hU1 hWU hW ?_ (hWU hu) (hWU hv)
    by_contra hle
    have h7 := (card_le_card_mul_left (t := U ^ 7) ⟨a, ha⟩).trans
      (card_le_card_mul_right (t := A⁻¹) ⟨a⁻¹, inv_mem_inv ha⟩)
    have h5 : (W.card : ℝ) ^ 2 ≤ 2 ^ 7 * Q ^ 15 * A.card :=
      le_trans (by exact_mod_cast (not_lt.1 hle).trans h7) hU4
    nlinarith [mul_lt_mul'' h3 h3 hA0.le hA0.le, mul_lt_mul_of_pos_right hbig hA0,
      mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 16 * Q ^ 4)]
  have h2 : 1 < W.card := by
    by_contra h
    have hW1 : (W.card : ℝ) ≤ 1 := by exact_mod_cast not_lt.1 h
    linarith [mul_le_mul_of_nonneg_right hW1 (by positivity : (0 : ℝ) ≤ 4 * Q ^ 2),
      pow_le_pow_right₀ hQ (by norm_num : 2 ≤ 19), pow_pos hQ0 19]
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 h2
  obtain ⟨u₀, hu₀, hne⟩ : ∃ u₀ ∈ W, lin u₀ ≠ 1 := by
    by_cases h : lin u = 1
    · exact ⟨v, hv, fun h' => huv (hW hu hv (h.trans h'.symm))⟩
    · exact ⟨u, hu, h⟩
  obtain ⟨o, ho, huniq⟩ := M.2.2.2.2 _ hne
  exact ⟨o, a, W, fun w hw => ⟨hWA w hw,
    huniq _ (by rw [← M.1, hcomm u₀ hu₀ w hw, M.1, ho])⟩, h3⟩
theorem card_mul_inv_le {A T : Finset G} {κ J s : ℝ} (hJ : 0 < J) (hs : 0 < s)
    (hA : s ≤ J * A.card) (hT : s ≤ J * T.card) (hAT : ((A * T).card : ℝ) ≤ κ * s) :
    ((A * A⁻¹).card : ℝ) ≤ (κ * J) ^ 2 * A.card := by
  have hr : ((A * A⁻¹).card : ℝ) * T.card ≤ (κ * s) ^ 2 :=
    calc ((A * A⁻¹).card : ℝ) * T.card ≤ (A * T).card * (A * T).card := by
          exact_mod_cast ruzsa_triangle_inequality_mulInv_mul_mul A T A
      _ ≤ κ * s * (κ * s) :=
          mul_le_mul hAT hAT (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hAT)
      _ = _ := by ring
  have h2 : ((A * A⁻¹).card : ℝ) * s ≤ J * κ ^ 2 * s * s :=
    calc ((A * A⁻¹).card : ℝ) * s ≤ (A * A⁻¹).card * (J * T.card) :=
          mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
      _ = J * ((A * A⁻¹).card * T.card) := by ring
      _ ≤ J * (κ * s) ^ 2 := mul_le_mul_of_nonneg_left hr hJ.le
      _ = _ := by ring
  calc ((A * A⁻¹).card : ℝ) ≤ J * κ ^ 2 * s := le_of_mul_le_mul_right h2 hs
    _ ≤ J * κ ^ 2 * (J * A.card) :=
        mul_le_mul_of_nonneg_left hA (mul_nonneg hJ.le (sq_nonneg κ))
    _ = _ := by ring
theorem small_products (M : MotionLike lin app) {κ J Q s : ℕ} {γ g : ℝ} (hγ : γ = 1 / J)
    (hg : g = γ / (4 * Q ^ 2)) (hJ : 0 < J) (hQ0 : 0 < Q) (hQ : Q = (κ * J) ^ 2)
    (hK4 : 4096 * (Q : ℝ) ^ 19 < γ * s)
    (h9 : ∀ A : Finset G, A.Nonempty → ((A * A⁻¹).card : ℝ) ≤ Q * A.card →
      ∃ U : Finset G, U⁻¹ = U ∧ (A.card : ℝ) / (2 * Q) ≤ U.card ∧
        (∀ u ∈ U, (A.card : ℝ) / (2 * Q) < (A.filter fun a => a * u ∈ A).card) ∧
        ((A * U ^ 7 * A⁻¹).card : ℝ) ≤ 2 ^ 7 * Q ^ (2 * 7 + 1) * A.card)
    {S T : Finset G} (hS : γ * s ≤ S.card) (hT : γ * s ≤ T.card)
    (hlin : Set.InjOn lin S) (hST : (S⁻¹ * T).card ≤ κ * s) :
    ∃ (o : X) (a : G), ∃ S' ⊆ S, g * s < S'.card ∧
      ∀ σ ∈ S', ∀ y, dist (app σ y) o = dist (app a⁻¹ y) o := by
  subst hγ hg
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.2 hJ
  have hQ1 : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 hQ0
  have h2Q : (0 : ℝ) < 2 * Q := by linarith
  have hQ' : (Q : ℝ) = (κ * J) ^ 2 := by exact_mod_cast hQ
  have hST' : ((S⁻¹ * T).card : ℝ) ≤ κ * s := by exact_mod_cast hST
  rw [one_div, inv_mul_eq_div] at hS hT hK4
  rw [div_le_iff₀' hJ'] at hS hT
  rw [lt_div_iff₀ hJ'] at hK4
  have hs : (0 : ℝ) < s := lt_trans (by positivity) hK4
  have hA : Set.InjOn lin (S⁻¹ : Finset G) := by
    intro x hx y hy h
    rw [mem_coe, mem_inv'] at hx hy
    exact inv_injective (hlin hx hy (by simpa using h))
  have hcard : 4096 * (Q : ℝ) ^ 19 < ((S⁻¹).card : ℝ) := by
    rw [card_inv]
    exact lt_of_mul_lt_mul_right (by linarith [mul_comm (J : ℝ) (S.card : ℝ)]) hJ'.le
  have h1 := card_mul_inv_le hJ' hs (A := S⁻¹) (by rwa [card_inv]) hT hST'
  rw [← hQ'] at h1
  obtain ⟨U, hU1, hU2, hU3, hU4⟩ :=
    h9 S⁻¹ (card_pos.1 ((Nat.cast_pos (α := ℝ)).1 (lt_trans (by positivity) hcard))) h1
  obtain ⟨o, a, W, hW, hWc⟩ := exists_fixed M hQ1 hA hcard hU1 ((div_le_iff₀ h2Q).1 hU2)
    (fun u hu => (div_lt_iff₀ h2Q).1 (hU3 u hu)) hU4
  refine ⟨o, a, W.image (fun w => (a * w)⁻¹), fun σ hσ => ?_, ?_, fun σ hσ y => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := mem_image.1 hσ
    exact mem_inv'.1 (hW w hw).1
  · rw [card_image_of_injective _ fun x y h => mul_left_cancel (inv_injective h), div_div,
      one_div, inv_mul_eq_div, div_lt_iff₀' (by positivity)]
    rw [card_inv] at hWc
    nlinarith [mul_lt_mul_of_pos_left hWc hJ']
  · obtain ⟨w, hw, rfl⟩ := mem_image.1 hσ
    rw [mul_inv_rev, M.1, ← M.2.2.1 w, ← M.1, mul_inv_cancel, M.2.1, (hW w hw).2]
noncomputable def linHom : Motion →* ℂˣ :=
  MonoidHom.toHomUnits ⟨⟨Motion.l, rfl⟩, fun _ _ => rfl⟩
theorem motionLike : MotionLike linHom Motion.app := by
  obtain ⟨h1, h⟩ := mot
  refine ⟨fun g k => (h g k).1, h1, fun g => (h g g).2.2.2.1, fun g hl hg y hy =>
    hg (((h g g).2.2.2.2.1 (Units.ext_iff.1 hl)).2 ⟨y, hy⟩), fun g hl => ?_⟩
  have hf := (h g g).2.2.2.2.2 fun h' => hl (Units.ext h')
  exact ⟨_, (hf _).2 rfl, fun y => (hf y).1⟩
theorem l123 (hP : P91) : L123 := fun p hk _ _ hS hT hlin hST =>
  small_products motionLike hk.T.1 hk.T.2.1 hk.N.1 hk.K3.2.2 hk.K3.2.1 hk.K4
    (fun A hA hAA =>
      have h := hP Motion A p.Q hA (Nat.one_le_cast.2 hk.K3.2.2) hAA
      ⟨pop A p.Q, h.2.1, h.2.2.1, fun u hu => (h.1 u).1 hu, h.2.2.2 7⟩)
    hS hT (fun σ hσ τ hτ h => hlin σ hσ τ hτ (Units.ext_iff.1 h)) hST
end Erdos132.New.Motions
end
section
namespace Erdos132.New.Centre
open Finset Pointwise
def cen (s i : ℕ) : Finset ℕ := Ico (2 * s * i + s / 2) (2 * s * i + s / 2 + s)
noncomputable def cpt (v : ℕ → ℂ) (s i : ℕ) : Finset ℂ := (cen s i).image v
noncomputable def hh (v : ℕ → ℂ) (s i j : ℕ) : ℕ := (image₂ dist (cpt v s i) (cpt v s j)).card
noncomputable def bp (v : ℕ → ℂ) (s κ b i : ℕ) : Finset ℕ := {j ∈ range b | j ≠ i ∧ κ * s < hh v s j i}
theorem hh_comm (v : ℕ → ℂ) (s i j : ℕ) : hh v s i j = hh v s j i :=
  congrArg card (image₂_comm dist_comm)
theorem card_cen (s i : ℕ) : (cen s i).card = s := by
  rw [cen, Nat.card_Ico, Nat.add_sub_cancel_left]
theorem cen_div {s i a : ℕ} (ha : a ∈ cen s i) : a / (2 * s) = i := by
  obtain ⟨h1, h2⟩ := mem_Ico.1 ha
  have h3 := Nat.div_le_self s 2
  have h4 : (i + 1) * (2 * s) = 2 * s * i + 2 * s := by ring
  exact Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by omega)
theorem cen_lt {s i b a : ℕ} (ha : a ∈ cen s i) (hi : i < b) : a < 2 * s * b := by
  have h2 := (mem_Ico.1 ha).2
  have h3 := Nat.div_le_self s 2
  have h4 := Nat.mul_le_mul_left (2 * s) (Nat.succ_le_of_lt hi)
  linarith
theorem cen_lt_cen {s i j x y : ℕ} (hx : x ∈ cen s i) (hy : y ∈ cen s j) (hij : i < j) :
    x < y := by
  by_contra h
  have h1 := Nat.div_le_div_right (c := 2 * s) (not_lt.1 h)
  rw [cen_div hy, cen_div hx] at h1
  omega
theorem cpt_disjoint {v : ℕ → ℂ} {ℓ s b i j : ℕ} (hv : ∀ a < ℓ, ∀ c < ℓ, v a = v c → a = c)
    (hbℓ : 2 * s * b ≤ ℓ) (hi : i < b) (hj : j < b) (hij : i ≠ j) :
    Disjoint (cpt v s i) (cpt v s j) := by
  refine disjoint_left.2 (fun z hz hz' => hij ?_)
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hz
  obtain ⟨c, hc, hac⟩ := mem_image.1 hz'
  rw [← cen_div ha, ← cen_div hc,
    hv c ((cen_lt hc hj).trans_le hbℓ) a ((cen_lt ha hi).trans_le hbℓ) hac]
theorem dst_eq (v : ℕ → ℂ) (I I' : Finset ℕ) :
    dst v I I' = image₂ dist (I.image v) (I'.image v) := by
  rw [image₂_image_left, image₂_image_right]
  rfl
theorem ch_inj {v : ℕ → ℂ} {l : ℕ} (h : Ch v l) : ∀ a < l, ∀ c < l, v a = v c → a = c := by
  intro a ha c hc e
  by_contra hac
  rcases Nat.lt_or_gt_of_ne hac with h1 | h1
  · exact (h.1 a c h1 hc).1.ne (congrArg Complex.re e)
  · exact (h.1 c a h1 ha).1.ne' (congrArg Complex.re e)
theorem len_le {X : Finset ℂ} {v : ℕ → ℂ} {l : ℕ} (hv : SeqIn X v l) : l ≤ X.card := by
  have h := card_le_card_of_injOn v (s := range l) (t := X)
    (fun i hi => mem_coe.2 (hv.2 i (mem_range.1 (mem_coe.1 hi))))
    (fun i hi j hj e => ch_inj hv.1 i (mem_range.1 (mem_coe.1 hi)) j (mem_range.1 (mem_coe.1 hj)) e)
  rwa [card_range] at h
theorem f3_use (hF : F3) {X : Finset ℂ} {R : ℕ} (hH : (rare X).card ≤ R)
    (h1 : 2 * R ^ 2 + 3 ≤ X.card) : (distances X).card < X.card := by
  have h2 := Nat.le_self_pow two_ne_zero R
  exact hF X R hH (by omega) (by omega)
theorem card_le_of_exists {α : Type*} (D : Finset ℕ) (P : Finset α) (r : α → ℕ → Prop)
    (hD : ∀ i ∈ D, ∃ q ∈ P, r q i)
    (h : ∀ q ∈ P, ∀ i ∈ D, ∀ j ∈ D, r q i → r q j → i = j) : D.card ≤ P.card := by
  choose f hf hr using hD
  rw [← card_attach]
  exact card_le_card_of_injOn (fun i => f i.1 i.2) (fun i _ => hf i.1 i.2)
    (fun i _ j _ e => Subtype.ext (h _ (hf i.1 i.2) i.1 i.2 j.1 j.2 (hr i.1 i.2)
      (by rw [show f i.1 i.2 = f j.1 j.2 from e]; exact hr j.1 j.2)))
theorem card_inv_mul_le {G : Type*} [Group G] [DecidableEq G] (act : G → ℂ → ℂ)
    (hone : ∀ y, act 1 y = y) (hmul : ∀ g h y, act (g * h) y = act g (act h y))
    (hiso : ∀ g x y, dist (act g x) (act g y) = dist x y)
    {S T : Finset G} {p q : ℂ} {A B : Finset ℂ}
    (hS : ∀ g ∈ S, act g p ∈ A) (hT : ∀ g ∈ T, act g q ∈ B)
    (hne : ∀ f ∈ S⁻¹ * T, ∀ f' ∈ S⁻¹ * T, dist p (act f q) = dist p (act f' q) → f = f') :
    (S⁻¹ * T).card ≤ (image₂ dist A B).card := by
  refine card_le_card_of_injOn (fun f => dist p (act f q)) (fun f hf => ?_)
    (fun f hf f' hf' h => hne f hf f' hf' h)
  obtain ⟨g, hg, g', hg', rfl⟩ := mem_mul.1 (mem_coe.1 hf)
  obtain ⟨σ, hσ, rfl⟩ := mem_inv.1 hg
  refine mem_coe.2 (mem_image₂.2 ⟨act σ p, hS σ hσ, act g' q, hT g' hg', ?_⟩)
  rw [← hiso σ⁻¹, ← hmul, ← hmul, inv_mul_cancel, hone]
theorem bad_of_centres {C₂ κ s : ℕ} {g₀ : ℝ} (hTC : TwoCirclesBound C₂)
    (hK5 : (C₂ : ℝ) * κ ^ 3 < g₀ ^ 4 * s) (hg : 0 < g₀) {o o' : ℂ} {r r' : ℝ} (hoo : o ≠ o')
    (hr : 0 < r) (hr' : 0 < r') {E E' A B : Finset ℂ} (hE : ∀ z ∈ E, dist z o = r)
    (hE' : ∀ z ∈ E', dist z o' = r') (hd : Disjoint E E') (hc : g₀ * s < E.card)
    (hc' : g₀ * s < E'.card) (hEA : E ⊆ A) (hEB : E' ⊆ B) :
    κ * s < (image₂ dist A B).card := by
  have h0 : 0 ≤ g₀ * s := mul_nonneg hg.le (Nat.cast_nonneg s)
  have hle : ∀ {c : ℕ}, g₀ * s < c → ⌊g₀ * s⌋₊ + 1 ≤ c := fun h =>
    Nat.succ_le_of_lt ((Nat.floor_lt h0).2 h)
  obtain ⟨E₁, hE₁, hc₁⟩ := exists_subset_card_eq (hle hc)
  obtain ⟨E₂, hE₂, hc₂⟩ := exists_subset_card_eq (hle hc')
  have h := hTC o o' r r' hoo hr hr' E₁ E₂ (fun z hz => hE z (hE₁ hz))
    (fun z hz => hE' z (hE₂ hz))
    (disjoint_of_subset_left hE₁ (disjoint_of_subset_right hE₂ hd)) (hc₁.trans hc₂.symm)
  by_contra hcon
  rw [hc₁] at h
  have h1 := h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((card_le_card
    (image₂_subset (hE₁.trans hEA) (hE₂.trans hEB))).trans (not_lt.1 hcon)) 3))
  have h2 : ((⌊g₀ * s⌋₊ : ℝ) + 1) ^ 4 ≤ C₂ * (κ * s) ^ 3 := by exact_mod_cast h1
  have h3 : (g₀ * s) ^ 4 < ((⌊g₀ * s⌋₊ : ℝ) + 1) ^ 4 :=
    pow_lt_pow_left₀ (Nat.lt_floor_add_one _) h0 (by norm_num)
  have h4 := mul_le_mul_of_nonneg_right hK5.le (pow_nonneg (Nat.cast_nonneg s) 3)
  nlinarith
theorem card_changes_le {L b : ℕ} (c : ℕ → ℕ) (hmono : ∀ i j, i ≤ j → j < L → c i ≤ c j)
    (hb : ∀ i < L, c i < b) :
    {i ∈ range (L - 1) | c i ≠ c (i + 1)}.card ≤ b - 1 := by
  rw [← card_range (b - 1)]
  refine card_le_card_of_injOn c (fun i hi => ?_) (StrictMonoOn.injOn (fun i hi j hj hij => ?_))
  · obtain ⟨h0, h3⟩ := mem_filter.1 (mem_coe.1 hi)
    have h0 := mem_range.1 h0
    have h1 := hmono i (i + 1) (by omega) (by omega)
    have h2 := hb (i + 1) (by omega)
    exact mem_coe.2 (mem_range.2 (by omega))
  · obtain ⟨h0, h3⟩ := mem_filter.1 (mem_coe.1 hi)
    have h0' := mem_range.1 (mem_filter.1 (mem_coe.1 hj)).1
    have h4 := hmono (i + 1) j (by omega) (by omega)
    have h5 := hmono i (i + 1) (by omega) (by omega)
    omega
theorem exists_seq {v : ℕ → ℂ} {o : ℂ} {W : Finset ℕ} {ρ : ℕ → ℝ} {s b : ℕ}
    (hW : ∀ a ∈ W, a < 2 * s * b)
    (hρ : ∀ a ∈ W, dist (v a) o = ρ (a / (2 * s)) ∧ 0 < ρ (a / (2 * s))) :
    ∃ ι : ℕ → ℕ, (∀ i j, i < j → j < W.card → ι i < ι j) ∧
      (∀ i < W.card, ι i < 2 * s * b ∧ 0 < dist (v (ι i)) o) ∧
      {i ∈ range (W.card - 1) | dist (v (ι i)) o ≠ dist (v (ι (i + 1))) o}.card ≤ b - 1 := by
  set e := W.orderEmbOfFin rfl
  set ι : ℕ → ℕ := fun i => if h : i < W.card then e ⟨i, h⟩ else 0
  have hι : ∀ i (h : i < W.card), ι i = e ⟨i, h⟩ := fun i h => dif_pos h
  have hm : ∀ i < W.card, ι i ∈ W := fun i h => by
    rw [hι i h]
    exact W.orderEmbOfFin_mem rfl _
  have hmono : ∀ i j, i < j → j < W.card → ι i < ι j := fun i j hij hj => by
    rw [hι i (hij.trans hj), hι j hj]
    exact e.strictMono hij
  refine ⟨ι, hmono, fun i hi => ⟨hW _ (hm i hi), ?_⟩, ?_⟩
  · rw [(hρ _ (hm i hi)).1]
    exact (hρ _ (hm i hi)).2
  · refine (card_le_card (fun i hi => ?_)).trans (card_changes_le (L := W.card)
      (fun i => ι i / (2 * s)) (fun i j hij hj => ?_) (fun i hi => ?_))
    · obtain ⟨h0, h1⟩ := mem_filter.1 hi
      have h0' := mem_range.1 h0
      refine mem_filter.2 ⟨h0, fun h => h1 ?_⟩
      rw [(hρ _ (hm i (by omega))).1, (hρ _ (hm (i + 1) (by omega))).1, h]
    · rcases Nat.eq_or_lt_of_le hij with rfl | h
      · exact le_rfl
      · exact Nat.div_le_div_right (hmono i j h hj).le
    · exact Nat.div_lt_of_lt_mul (hW _ (hm i hi))
theorem sum_card_symm_le (b : ℕ) (P : ℕ → ℕ → Prop) [∀ i j, Decidable (P i j)]
    (hP : ∀ i j, P i j → P j i) :
    ∑ i ∈ range b, {j ∈ range b | j ≠ i ∧ P j i}.card ≤
      2 * ∑ i ∈ range b, {j ∈ range i | P j i}.card := by
  have h1 : ∀ i ∈ range b, {j ∈ range b | j ≠ i ∧ P j i}.card ≤
      {j ∈ range i | P j i}.card + {j ∈ range b | i < j ∧ P i j}.card := by
    intro i hi
    refine (card_le_card (fun j hj => ?_)).trans (card_union_le _ _)
    obtain ⟨hjb, hji, hp⟩ := mem_filter.1 hj
    rcases Nat.lt_or_gt_of_ne hji with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨mem_range.2 h, hp⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hjb, h, hP _ _ hp⟩)
  have h2 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := range b) (t := range b)
    (r := fun i j => i < j ∧ P i j)
  simp only [bipartiteAbove, bipartiteBelow] at h2
  have h3 : ∀ j ∈ range b, {i ∈ range b | i < j ∧ P i j}.card = {i ∈ range j | P i j}.card := by
    intro j hj
    congr 1
    ext i
    simp only [mem_filter, mem_range]
    exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨h.1.trans (mem_range.1 hj), h.1, h.2⟩⟩
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  rw [sum_add_distrib, h2, sum_congr rfl h3, two_mul]
theorem bisector_line {u w z : ℂ} (h : dist z u = dist z w) :
    2 * (w.re - u.re) * z.re + 2 * (w.im - u.im) * z.im =
      w.re ^ 2 + w.im ^ 2 - u.re ^ 2 - u.im ^ 2 := by
  have h1 := FirstStep.dist_sq_coords z u
  have h2 := FirstStep.dist_sq_coords z w
  rw [h] at h1
  nlinarith
theorem bis {v : ℕ → ℂ} {l : ℕ} (h : Cf v l) (u w : ℂ) (huw : u ≠ w) :
    {a ∈ range l | dist (v a) u = dist (v a) w}.card ≤ 2 := by
  refine (card_le_card (fun a ha => ?_)).trans (h.C1 (2 * (w.re - u.re)) (2 * (w.im - u.im))
    (-(w.re ^ 2 + w.im ^ 2 - u.re ^ 2 - u.im ^ 2)) ?_)
  · obtain ⟨h1, h2⟩ := mem_filter.1 ha
    exact mem_filter.2 ⟨h1, by linarith [bisector_line h2]⟩
  · by_contra hc
    rw [not_or, not_not, not_not] at hc
    exact huw (Complex.ext (by linarith [hc.1]) (by linarith [hc.2]))
theorem par_aux {v : ℕ → ℂ} {l s i j a a' c c' : ℕ} (h : Cf v l) (haa : a ≠ a') (hcc : c ≠ c')
    (ha : a ∈ cen s i) (ha' : a' ∈ cen s i) (hc : c ∈ cen s j) (hc' : c' ∈ cen s j) (hij : i < j)
    (hl : ∀ x ∈ cen s j, x < l) : v a - v a' ≠ v c - v c' := by
  intro e
  have key : ∀ p q r t, p < q → q ≤ r → r < t → t < l → ∀ D : ℂ,
      (v q - v p = D ∨ v q - v p = -D) → (v t - v r = D ∨ v t - v r = -D) → False := by
    intro p q r t hpq hqr hrt ht D h1 h2
    have h4 : (v q - v p).im * (v t - v r).re < (v t - v r).im * (v q - v p).re :=
      h.C4 p q r t hpq hqr hrt ht
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at h4 <;>
      (try simp only [Complex.neg_im, Complex.neg_re] at h4) <;> linarith
  have h1 := cen_lt_cen ha hc hij
  have h2 := cen_lt_cen ha hc' hij
  have h3 := cen_lt_cen ha' hc hij
  have h4 := cen_lt_cen ha' hc' hij
  rcases Nat.lt_or_gt_of_ne haa with h' | h' <;> rcases Nat.lt_or_gt_of_ne hcc with h'' | h''
  · exact key a a' c c' h' h3.le h'' (hl c' hc') (v a - v a') (Or.inr (neg_sub _ _).symm)
      (Or.inr (by rw [e, neg_sub]))
  · exact key a a' c' c h' h4.le h'' (hl c hc) (v a - v a') (Or.inr (neg_sub _ _).symm)
      (Or.inl e.symm)
  · exact key a' a c c' h' h1.le h'' (hl c' hc') (v a - v a') (Or.inl rfl)
      (Or.inr (by rw [e, neg_sub]))
  · exact key a' a c' c h' h2.le h'' (hl c hc) (v a - v a') (Or.inl rfl) (Or.inl e.symm)
theorem par {v : ℕ → ℂ} {l s b : ℕ} (h : Cf v l) (hv : ∀ a < l, ∀ c < l, v a = v c → a = c)
    (hbl : 2 * s * b ≤ l) : ∀ i < b, ∀ j < b, i ≠ j → ∀ a ∈ cen s i, ∀ a' ∈ cen s i,
      ∀ c ∈ cen s j, ∀ c' ∈ cen s j, a ≠ a' → v a - v a' ≠ v c - v c' := by
  intro i hi j hj hij a ha a' ha' c hc c' hc' haa e
  have hl : ∀ k < b, ∀ x ∈ cen s k, x < l := fun k hk x hx => (cen_lt hx hk).trans_le hbl
  have hcc : c ≠ c' := fun hcc => haa (hv a (hl i hi a ha) a' (hl i hi a' ha')
    (sub_eq_zero.1 (by rw [e, hcc, sub_self])))
  rcases Nat.lt_or_gt_of_ne hij with h' | h'
  · exact par_aux h haa hcc ha ha' hc hc' h' (hl j hj) e
  · exact par_aux h hcc haa hc hc' ha ha' h' (hl i hi) e.symm
theorem bad_arith {α κ B t n m b : ℝ} (hα : 0 < α) (hn0 : 0 ≤ n) (hB : 0 ≤ B) (hm : m ≤ n)
    (h1 : t * (κ * (2 * t) * B) ≤ 2 * m * n) (hn : α * n < 3 * b * (2 * t))
    (hκ : 10 ^ 7 ≤ κ * α ^ 2) : 10 ^ 4 * B < b ^ 2 := by
  have h3 : κ * t ^ 2 * B ≤ n * n := by linarith [mul_le_mul_of_nonneg_right hm hn0]
  have h4 := mul_le_mul_of_nonneg_right hκ (mul_nonneg hB (sq_nonneg t))
  have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg α)
  have h6 := pow_lt_pow_left₀ hn (mul_nonneg hα.le hn0) two_ne_zero
  have h7 : 10 ^ 7 * B * t ^ 2 < 36 * b ^ 2 * t ^ 2 := by linarith
  linarith [lt_of_mul_lt_mul_right h7 (sq_nonneg t), sq_nonneg b]
theorem bad_few {b s κ n m : ℕ} {α : ℝ} (H c : ℕ → ℕ → ℕ)
    (hc : ∀ i < b, ∀ j < i, s / 2 * (H j i - 1) ≤ c j i)
    (hsum : ∑ i ∈ range b, ∑ j ∈ range i, c j i ≤ 2 * m * n)
    (hm : m < n) (hα : 0 < α) (hn : α * n < 3 * b * s) (hs : 2 ∣ s)
    (hκ : 10 ^ 7 ≤ κ * α ^ 2) :
    10 ^ 4 * ∑ i ∈ range b, {j ∈ range i | κ * s < H j i}.card < b ^ 2 := by
  set B := ∑ i ∈ range b, {j ∈ range i | κ * s < H j i}.card with hB
  have h1 : s / 2 * (κ * s * B) ≤ 2 * m * n := by
    refine le_trans ?_ hsum
    rw [hB, mul_sum, mul_sum]
    refine sum_le_sum (fun i hi => ?_)
    calc s / 2 * (κ * s * {j ∈ range i | κ * s < H j i}.card)
        = ∑ j ∈ {j ∈ range i | κ * s < H j i}, s / 2 * (κ * s) := by
          rw [sum_const, smul_eq_mul]; ring
      _ ≤ ∑ j ∈ {j ∈ range i | κ * s < H j i}, c j i := sum_le_sum (fun j hj =>
          (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (mem_filter.1 hj).2)).trans
            (hc i (mem_range.1 hi) j (mem_range.1 (mem_filter.1 hj).1)))
      _ ≤ ∑ j ∈ range i, c j i := sum_le_sum_of_subset (filter_subset _ _)
  obtain ⟨t, rfl⟩ := hs
  rw [Nat.mul_div_cancel_left t (by norm_num)] at h1
  push_cast at hn
  have h2 : (t : ℝ) * (κ * (2 * t) * B) ≤ 2 * m * n := by exact_mod_cast h1
  exact_mod_cast bad_arith hα (Nat.cast_nonneg n) (Nat.cast_nonneg B) (Nat.cast_le.2 hm.le) h2
    hn hκ
theorem step12 (h6 : L106) (h7 : L107) {X : Finset ℂ} {v : ℕ → ℂ} {l s κ b : ℕ} {α : ℝ}
    (hv : SeqIn X v l) (hbl : 2 * s * b ≤ l) (hm : (distances X).card < X.card)
    (hln : l ≤ X.card) (hα : 0 < α) (hn : α * X.card < 3 * b * s) (hs : 2 ∣ s)
    (hκ : 10 ^ 7 ≤ κ * α ^ 2) : 10 ^ 4 * ∑ i ∈ range b, (bp v s κ b i).card < 2 * b ^ 2 := by
  have hb : ∀ i j, i < j → 2 * s * i + 2 * s ≤ 2 * s * j := fun i j h =>
    (Nat.mul_succ _ _).symm.trans_le (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h))
  have h5 := h7 X v l hv b (fun j => 2 * s * j) (fun j => 2 * s * j + 2 * s)
    (fun j hj => ⟨Nat.le_add_right _ _, (hb j b hj).trans hbl⟩) (fun i j hij _ => hb i j hij)
  have h8 : ∑ j ∈ range b, (2 * s * j + 2 * s - 2 * s * j) ≤ X.card := by
    simp only [Nat.add_sub_cancel_left, sum_const, card_range, smul_eq_mul]
    exact (Nat.mul_comm _ _).trans_le (hbl.trans hln)
  have h9 := sum_finset_product_right' ((range b ×ˢ range b).filter fun q => q.1 < q.2)
    (range b) (fun i => range i)
    (fun q => by simp only [mem_filter, mem_product, mem_range]; omega)
    (f := fun j i => charge X v (Ico (2 * s * j) (2 * s * j + 2 * s))
      (Ico (2 * s * i) (2 * s * i + 2 * s)))
  have h2 := bad_few (hh v s) _ (fun i hi j hj => by
      have h2 := h6 X v l hv (2 * s * j) (2 * s * j + 2 * s) (2 * s * i) (2 * s * i + 2 * s)
        (2 * s * j + s / 2) (2 * s * j + s / 2 + s) (2 * s * i + s / 2) (2 * s * i + s / 2 + s)
        (s / 2) (hb j i hj) ((hb i b hi).trans hbl) (Nat.le_add_right _ _) (by omega)
        (Nat.le_add_right _ _) (by omega)
      rw [dst_eq] at h2
      exact h2) (h9.symm.trans_le (h5.trans (Nat.mul_le_mul_left _ h8))) hm hα hn hs hκ
  have h3 : ∑ i ∈ range b, (bp v s κ b i).card ≤
      2 * ∑ i ∈ range b, {j ∈ range i | κ * s < hh v s j i}.card :=
    sum_card_symm_le b (fun j i => κ * s < hh v s j i) (fun i j h => h.trans_eq (hh_comm v s i j))
  omega
theorem blocks {α : ℝ} {s F n ℓ : ℕ} (hs : 0 < s) (hF : 0 < F) (hα : 0 < α)
    (h5 : 3 * 10 ^ 6 * s * F ^ 4 / α < n) (hl : α * n < ℓ) :
    10 ^ 6 * F ^ 4 < ℓ / (2 * s) ∧ α * n < 3 * (ℓ / (2 * s) : ℕ) * s := by
  have h := (div_lt_iff₀ hα).1 h5
  have h0 : 3 * 10 ^ 6 * s * F ^ 4 < ℓ := by
    exact_mod_cast (show (3 * 10 ^ 6 * s * F ^ 4 : ℝ) < ℓ by linarith)
  have h1 := Nat.lt_mul_div_succ ℓ (show 0 < 2 * s by omega)
  have h2 : 3 * 10 ^ 6 * F ^ 4 * s < (2 * (ℓ / (2 * s) + 1)) * s := by
    calc _ = 3 * 10 ^ 6 * s * F ^ 4 := by ring
      _ < ℓ := h0
      _ < _ := by rw [show 2 * (ℓ / (2 * s) + 1) * s = 2 * s * (ℓ / (2 * s) + 1) by ring]; exact h1
  have h3 := lt_of_mul_lt_mul_right h2 (Nat.zero_le _)
  have h6 := pow_pos hF 4
  have h7 : 10 ^ 6 * F ^ 4 < ℓ / (2 * s) := by omega
  have h8 : ℓ ≤ 3 * (ℓ / (2 * s)) * s := by
    nlinarith [Nat.mul_le_mul_left s (show 2 ≤ ℓ / (2 * s) by omega)]
  exact ⟨h7, hl.trans_le (by exact_mod_cast h8)⟩
theorem z_few {α ξ : ℝ} {s F n b c : ℕ} (hs : 0 < s) (hξ : ξ ≤ α / (10 ^ 5 * s * F))
    (hF : 0 < F) (hn : α * n < 3 * b * s) (hc : (c : ℝ) < F * (ξ * n)) :
    10 ^ 5 * c < 3 * b := by
  have hs' : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have hF' : (0 : ℝ) < F := Nat.cast_pos.2 hF
  have h1 := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).1 hξ) (Nat.cast_nonneg n)
  have h2 := mul_lt_mul_of_pos_left hc (mul_pos (by norm_num : (0 : ℝ) < 10 ^ 5) hs')
  have h3 : (10 ^ 5 * c : ℝ) * s < 3 * b * s := by linarith
  exact_mod_cast lt_of_mul_lt_mul_right h3 hs'.le
theorem len_ok {α g₀ β : ℝ} {n b s w : ℕ} (h6 : β = α * g₀ / 6) (hg : 0 < g₀)
    (hn : α * n < 3 * b * s) (hw : g₀ * (b * s) ≤ 2 * w) : β * n ≤ w := by
  have h := mul_lt_mul_of_pos_left hn hg
  rw [h6]
  linarith
theorem mot_lin (g g' : Motion) (h : g.l = g'.l) (x y : ℂ) : g x - g' x = g y - g' y := by
  show g.l * x + g.e - (g'.l * x + g'.e) = g.l * y + g.e - (g'.l * y + g'.e)
  rw [h]
  ring
theorem mot_fix (f f' : Motion) (hne : f ≠ f') (x y : ℂ) (hx : f x = f' x) (hy : f y = f' y) :
    x = y := by
  by_contra hxy
  have hx' : f.l * x + f.e = f'.l * x + f'.e := hx
  have hy' : f.l * y + f.e = f'.l * y + f'.e := hy
  have hl : f.l = f'.l := sub_eq_zero.1 ((mul_eq_zero.1
    (by linear_combination hx' - hy' : (f.l - f'.l) * (x - y) = 0)).resolve_right
    (sub_ne_zero.2 hxy))
  exact hne (Motion.ext hl (by rw [hl] at hx'; exact add_left_cancel hx'))
theorem centre_core {G : Type*} [Group G] [DecidableEq G] (act : G → ℂ → ℂ) (lin : G → ℂ)
    (hone : ∀ y, act 1 y = y) (hmul : ∀ g h y, act (g * h) y = act g (act h y))
    (hiso : ∀ g x y, dist (act g x) (act g y) = dist x y)
    (hlin : ∀ g g', lin g = lin g' → ∀ x y, act g x - act g' x = act g y - act g' y)
    (hfix : ∀ f f', f ≠ f' → ∀ x y, act f x = act f' x → act f y = act f' y → x = y)
    {ℓ s b F κ C₂ : ℕ} {γ g₀ : ℝ} (v : ℕ → ℂ) (hv : ∀ a < ℓ, ∀ c < ℓ, v a = v c → a = c)
    (hbℓ : 2 * s * b ≤ ℓ)
    (hbis : ∀ u w : ℂ, u ≠ w → {a ∈ range ℓ | dist (v a) u = dist (v a) w}.card ≤ 2)
    (hpar : ∀ i < b, ∀ j < b, i ≠ j → ∀ a ∈ cen s i, ∀ a' ∈ cen s i, ∀ c ∈ cen s j,
      ∀ c' ∈ cen s j, a ≠ a' → v a - v a' ≠ v c - v c')
    (h132 : 10 ^ 4 * ∑ i ∈ range b, (bp v s κ b i).card < 2 * b ^ 2)
    (h12 : ∀ i₀ < b, ∃ (M : Finset G) (Z : Finset ℕ), M.card ≤ F ∧ 10 ^ 5 * Z.card < 3 * b ∧
      ∀ i < b, i ≠ i₀ → (∀ a ∈ cen s i, a ∉ Z) → hh v s i i₀ ≤ κ * s →
        ∃ p ∈ cpt v s i, γ * s ≤ {q ∈ cpt v s i | ∃ g ∈ M, act g p = q}.card)
    (h123 : ∀ S T : Finset G, γ * s ≤ S.card → γ * s ≤ T.card →
      (∀ σ ∈ S, ∀ τ ∈ S, lin σ = lin τ → σ = τ) → (S⁻¹ * T).card ≤ κ * s →
      ∃ (o : ℂ) (a : G), ∃ S' ⊆ S, g₀ * s < S'.card ∧
        ∀ σ ∈ S', ∀ y, dist (act σ y) o = dist (act a⁻¹ y) o)
    (hTC : TwoCirclesBound C₂) (hK5 : (C₂ : ℝ) * κ ^ 3 < g₀ ^ 4 * s) (hgs : 1 < g₀ * s)
    (hg : 0 < g₀) (hF : 0 < F) (hb1 : 10 ^ 6 * F ^ 4 < b) :
    ∃ (o : ℂ) (W : Finset ℕ) (ρ : ℕ → ℝ), (∀ a ∈ W, a < 2 * s * b) ∧
      g₀ * (b * s) ≤ 2 * W.card ∧
      ∀ a ∈ W, dist (v a) o = ρ (a / (2 * s)) ∧ 0 < ρ (a / (2 * s)) := by
  classical
  have hl : ∀ i < b, ∀ a ∈ cen s i, a < ℓ := fun i hi a ha => (cen_lt ha hi).trans_le hbℓ
  obtain ⟨i₀, hi₀, hB⟩ : ∃ i₀ ∈ range b, 10 ^ 4 * (bp v s κ b i₀).card < 2 * b := by
    apply exists_lt_of_sum_lt
    rw [← mul_sum, sum_const, card_range, smul_eq_mul]
    linarith [h132, sq b]
  obtain ⟨M, Z, hMF, hZ, h122⟩ := h12 i₀ (mem_range.1 hi₀)
  have h1 := le_card_sdiff (Z.image (· / (2 * s))) ((range b).erase i₀ \ bp v s κ b i₀)
  have h2 := le_card_sdiff (bp v s κ b i₀) ((range b).erase i₀)
  have h3 := card_image_le (s := Z) (f := (· / (2 * s)))
  rw [card_erase_of_mem hi₀, card_range] at h2
  set U := ((range b).erase i₀ \ bp v s κ b i₀) \ Z.image (· / (2 * s))
  have hUb : ∀ i ∈ U, i < b := fun i hi =>
    mem_range.1 (mem_erase.1 (mem_sdiff.1 (mem_sdiff.1 hi).1).1).2
  have key : ∀ i ∈ U, ∃ (a : ℕ) (S : Finset G), a ∈ cen s i ∧ S ⊆ M ∧
      Set.InjOn (fun g => act g (v a)) S ∧ (∀ g ∈ S, act g (v a) ∈ cpt v s i) ∧
      γ * s ≤ S.card := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_sdiff.1 hi
    obtain ⟨hi3, hi4⟩ := mem_sdiff.1 hi1
    obtain ⟨hi5, hi6⟩ := mem_erase.1 hi3
    obtain ⟨p, hp, hN⟩ := h122 i (mem_range.1 hi6) hi5
      (fun a ha haZ => hi2 (mem_image.2 ⟨a, haZ, cen_div ha⟩))
      (not_lt.1 (fun h => hi4 (mem_filter.2 ⟨hi6, hi5, h⟩)))
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hp
    obtain ⟨S, hSM, hSi, hSe⟩ := exists_subset_injOn_image_eq_of_surjOn
      (f := fun g => act g (v a)) (M : Set G) {q ∈ cpt v s i | ∃ g ∈ M, act g (v a) = q}
      (fun q hq => (mem_filter.1 hq).2)
    refine ⟨a, S, ha, coe_subset.1 hSM, hSi, fun g hg => ?_, by
      rwa [← card_image_of_injOn hSi, hSe]⟩
    have h4 : act g (v a) ∈ S.image (fun g => act g (v a)) := mem_image_of_mem _ hg
    rw [hSe] at h4
    exact (mem_filter.1 h4).1
  choose! ap S hap hSM hSi hSc hSJ using key
  have hapi : Set.InjOn ap U := fun i hi j hj h => by
    rw [← cen_div (hap i hi), ← cen_div (hap j hj), h]
  have hapl : ∀ i ∈ U, ap i < ℓ := fun i hi => hl i (hUb i hi) _ (hap i hi)
  set D₁ := {i ∈ U | ∃ q ∈ M.offDiag, q.1 ∈ S i ∧ q.2 ∈ S i ∧ lin q.1 = lin q.2}
  have hD₁ := card_le_of_exists D₁ M.offDiag
    (fun q i => q.1 ∈ S i ∧ q.2 ∈ S i ∧ lin q.1 = lin q.2) (fun i hi => (mem_filter.1 hi).2)
    (fun q hq i hi j hj hqi hqj => by
      by_contra hij
      have hiU := (mem_filter.1 hi).1
      have hjU := (mem_filter.1 hj).1
      obtain ⟨a, ha, hea⟩ := mem_image.1 (hSc i hiU _ hqi.1)
      obtain ⟨a', ha', hea'⟩ := mem_image.1 (hSc i hiU _ hqi.2.1)
      obtain ⟨c, hc, hec⟩ := mem_image.1 (hSc j hjU _ hqj.1)
      obtain ⟨c', hc', hec'⟩ := mem_image.1 (hSc j hjU _ hqj.2.1)
      refine hpar i (hUb i hiU) j (hUb j hjU) hij a ha a' ha' c hc c' hc'
        (fun h => (mem_offDiag.1 hq).2.2 (hSi i hiU hqi.1 hqi.2.1 ?_)) ?_
      · show act q.1 (v (ap i)) = act q.2 (v (ap i))
        rw [← hea, ← hea', h]
      · rw [hea, hea', hec, hec']
        exact hlin _ _ hqi.2.2 _ _)
  set D₂ := {i ∈ U | ∃ q ∈ (M⁻¹ * M).offDiag, act q.1 (v (ap i)) = act q.2 (v (ap i))}
  have hD₂ := card_le_of_exists D₂ (M⁻¹ * M).offDiag
    (fun q i => act q.1 (v (ap i)) = act q.2 (v (ap i))) (fun i hi => (mem_filter.1 hi).2)
    (fun q hq i hi j hj hqi hqj => hapi (mem_filter.1 hi).1 (mem_filter.1 hj).1
      (hv _ (hapl i (mem_filter.1 hi).1) _ (hapl j (mem_filter.1 hj).1)
        (hfix _ _ (mem_offDiag.1 hq).2.2 _ _ hqi hqj)))
  have hX : ∀ T : Finset G, T.card ≤ F ^ 2 → T.offDiag.card ≤ F ^ 4 := fun T h => by
    rw [offDiag_card]
    exact (Nat.sub_le _ _).trans ((Nat.mul_le_mul h h).trans (pow_add F 2 2).symm.le)
  have hX₁ := hX M (hMF.trans (Nat.le_self_pow (by norm_num) F))
  have hX₂ := hX (M⁻¹ * M)
    (card_mul_le.trans (by rw [card_inv, sq]; exact Nat.mul_le_mul hMF hMF))
  have h4 := le_card_sdiff (D₁ ∪ D₂) U
  have h5 := card_union_le D₁ D₂
  set R := U \ (D₁ ∪ D₂)
  have hRU : ∀ i ∈ R, i ∈ U := fun i hi => (mem_sdiff.1 hi).1
  have hR₁ : ∀ i ∈ R, ∀ g ∈ S i, ∀ g' ∈ S i, lin g = lin g' → g = g' :=
    fun i hi g hg g' hg' hgl => Classical.by_contradiction (fun hne => (mem_sdiff.1 hi).2
      (mem_union_left _ (mem_filter.2 ⟨hRU i hi, (g, g'), mem_offDiag.2
        ⟨hSM i (hRU i hi) hg, hSM i (hRU i hi) hg', hne⟩, hg, hg', hgl⟩)))
  have hR₂ : ∀ i ∈ R, ∀ q ∈ (M⁻¹ * M).offDiag, act q.1 (v (ap i)) ≠ act q.2 (v (ap i)) :=
    fun i hi q hq h => (mem_sdiff.1 hi).2 (mem_union_right _ (mem_filter.2 ⟨hRU i hi, q, hq, h⟩))
  have hline : ∀ u w : ℂ, u ≠ w → {j ∈ R | dist (v (ap j)) u = dist (v (ap j)) w}.card ≤ 2 :=
    fun u w huw => (card_le_card_of_injOn ap (fun j hj => mem_filter.2
      ⟨mem_range.2 (hapl j (hRU j (mem_filter.1 hj).1)), (mem_filter.1 hj).2⟩)
      (hapi.mono (fun j hj => hRU j (mem_filter.1 hj).1))).trans (hbis u w huw)
  set exc : ℕ → ℕ → Prop := fun i j => ∃ q ∈ (M⁻¹ * M).offDiag,
    dist (v (ap j)) (act q.1 (v (ap i))) = dist (v (ap j)) (act q.2 (v (ap i)))
  have hexc : ∀ i ∈ R, {j ∈ R | exc i j}.card ≤ 2 * F ^ 4 := fun i hi =>
    ((card_le_card (fun j hj => mem_biUnion.2 (by
      obtain ⟨hjR, q, hq, he⟩ := mem_filter.1 hj
      exact ⟨q, hq, mem_filter.2 ⟨hjR, he⟩⟩))).trans
    (card_biUnion_le_card_mul _ (fun q => {j ∈ R | dist (v (ap j)) (act q.1 (v (ap i))) =
      dist (v (ap j)) (act q.2 (v (ap i)))}) 2 (fun q hq => hline _ _ (hR₂ i hi q hq)))).trans
    (by omega)
  have hF4 := pow_pos hF 4
  have hRb : 9 * b ≤ 10 * R.card := by omega
  set N := {i ∈ range b | b ≤ 10 * (bp v s κ b i).card}
  have hN := (card_nsmul_le_sum N (fun i => 10 * (bp v s κ b i).card) b
    (fun i hi => (mem_filter.1 hi).2)).trans (sum_le_sum_of_subset (filter_subset _ _))
  rw [smul_eq_mul, ← mul_sum] at hN
  have hN' : 10 ^ 3 * N.card < 2 * b :=
    lt_of_mul_lt_mul_right (a := b) (by linarith [hN, h132, sq b]) (Nat.zero_le _)
  have h6 := le_card_sdiff N R
  set As := R \ N
  have hAR : ∀ i ∈ As, i ∈ R := fun i hi => (mem_sdiff.1 hi).1
  have hAU : ∀ i ∈ As, i ∈ U := fun i hi => hRU i (hAR i hi)
  have hAN : ∀ i ∈ As, 10 * (bp v s κ b i).card < b := fun i hi => not_le.1 (fun h =>
    (mem_sdiff.1 hi).2 (mem_filter.2 ⟨mem_range.2 (hUb i (hAU i hi)), h⟩))
  have hpart : ∀ i ∈ As, ∃ j ∈ R, j ≠ i ∧ hh v s j i ≤ κ * s ∧ ¬ exc i j := by
    intro i hi
    by_contra hno
    have h7 : R.card - 1 ≤ (bp v s κ b i).card + {j ∈ R | exc i j}.card := by
      rw [← card_erase_of_mem (hAR i hi)]
      refine (card_le_card (fun j hj => ?_)).trans (card_union_le _ _)
      obtain ⟨hji, hjR⟩ := mem_erase.1 hj
      by_cases hb' : κ * s < hh v s j i
      · exact mem_union_left _ (mem_filter.2 ⟨mem_range.2 (hUb j (hRU j hjR)), hji, hb'⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hjR, Classical.by_contradiction
          (fun he => hno ⟨j, hjR, hji, not_lt.1 hb', he⟩)⟩)
    have h8 := hexc i (hAR i hi)
    have h9 := hAN i hi
    omega
  have key2 : ∀ i ∈ As, ∃ (o : ℂ) (r : ℝ) (E : Finset ℂ), 0 < r ∧ E ⊆ cpt v s i ∧
      g₀ * s < E.card ∧ ∀ z ∈ E, dist z o = r := by
    intro i hi
    obtain ⟨j, hjR, hji, hgood, hnex⟩ := hpart i hi
    have hiR := hAR i hi
    have hiU := hRU i hiR
    have hjU := hRU j hjR
    have hsub : ∀ f ∈ (S j)⁻¹ * S i, f ∈ M⁻¹ * M := fun f hf =>
      mul_subset_mul (inv_subset_inv (hSM j hjU)) (hSM i hiU) hf
    obtain ⟨o, a, S', hS', hc, hd⟩ := h123 (S i) (S j) (hSJ i hiU) (hSJ j hjU) (hR₁ i hiR) (by
      rw [← card_inv, mul_inv_rev, inv_inv]
      exact (card_inv_mul_le act hone hmul hiso (hSc j hjU) (hSc i hiU)
        (fun f hf f' hf' he => Classical.by_contradiction (fun hne => hnex
          ⟨(f, f'), mem_offDiag.2 ⟨hsub f hf, hsub f' hf', hne⟩, he⟩))).trans hgood)
    have hinj : Set.InjOn (fun g => act g (v (ap i))) (S' : Set G) :=
      (hSi i hiU).mono (coe_subset.2 hS')
    refine ⟨o, dist (act a⁻¹ (v (ap i))) o, S'.image (fun g => act g (v (ap i))), ?_, ?_,
      by rwa [card_image_of_injOn hinj], ?_⟩
    · by_contra hr
      have hr0 : dist (act a⁻¹ (v (ap i))) o = 0 := le_antisymm (not_lt.1 hr) dist_nonneg
      have h6 : S'.card ≤ 1 := card_le_one.2 (fun g hg g' hg' => hinj hg hg' (by
        have h7 := hd g hg (v (ap i))
        have h8 := hd g' hg' (v (ap i))
        rw [hr0, dist_eq_zero] at h7 h8
        show act g (v (ap i)) = act g' (v (ap i))
        rw [h7, h8]))
      exact absurd (hgs.trans (hc.trans_le (Nat.cast_le_one.2 h6))) (lt_irrefl _)
    · intro z hz
      obtain ⟨g, hg, rfl⟩ := mem_image.1 hz
      exact hSc i hiU g (hS' hg)
    · intro z hz
      obtain ⟨g, hg, rfl⟩ := mem_image.1 hz
      exact hd g hg _
  choose! oc rad E hrad hEs hEc hEd using key2
  obtain ⟨i₁, hi₁⟩ := card_pos.1 (by omega : 0 < As.card)
  have h10 : {j ∈ As | oc j ≠ oc i₁}.card ≤ (bp v s κ b i₁).card := card_le_card (fun j hj => by
    obtain ⟨hjA, hne⟩ := mem_filter.1 hj
    have hib := hUb i₁ (hAU i₁ hi₁)
    have hjb := hUb j (hAU j hjA)
    exact mem_filter.2 ⟨mem_range.2 hjb, fun h => hne (by rw [h]),
      bad_of_centres hTC hK5 hg hne (hrad j hjA) (hrad i₁ hi₁) (hEd j hjA) (hEd i₁ hi₁)
        (disjoint_of_subset_left (hEs j hjA) (disjoint_of_subset_right (hEs i₁ hi₁)
          (cpt_disjoint hv hbℓ hjb hib (fun h => hne (by rw [h])))))
        (hEc j hjA) (hEc i₁ hi₁) (hEs j hjA) (hEs i₁ hi₁)⟩)
  have h11 : {j ∈ As | oc j = oc i₁}.card + {j ∈ As | oc j ≠ oc i₁}.card = As.card :=
    card_filter_add_card_filter_not _
  have h13 := hAN i₁ hi₁
  have hbig : b ≤ 2 * {j ∈ As | oc j = oc i₁}.card := by omega
  refine ⟨oc i₁, {j ∈ As | oc j = oc i₁}.biUnion (fun i => {a ∈ cen s i | v a ∈ E i}), rad,
    ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hi, hai⟩ := mem_biUnion.1 ha
    exact cen_lt (mem_filter.1 hai).1 (hUb i (hAU i (mem_filter.1 hi).1))
  · rw [card_biUnion (fun i hi j hj hij => disjoint_left.2 (fun a ha ha' =>
      hij ((cen_div (mem_filter.1 ha).1).symm.trans (cen_div (mem_filter.1 ha').1)))),
      Nat.cast_sum]
    have h6 : ∀ i ∈ {j ∈ As | oc j = oc i₁},
        g₀ * s ≤ ({a ∈ cen s i | v a ∈ E i}.card : ℝ) := by
      intro i hi
      have hiA := (mem_filter.1 hi).1
      have hib := hUb i (hAU i hiA)
      have h7 : {a ∈ cen s i | v a ∈ E i}.image v = E i := by
        ext z
        constructor
        · intro hz
          obtain ⟨a, ha, rfl⟩ := mem_image.1 hz
          exact (mem_filter.1 ha).2
        · intro hz
          obtain ⟨a, ha, rfl⟩ := mem_image.1 (hEs i hiA hz)
          exact mem_image.2 ⟨a, mem_filter.2 ⟨ha, hz⟩, rfl⟩
      rw [← card_image_of_injOn (f := v) (fun a ha c hc h =>
        hv a (hl i hib a (mem_filter.1 (mem_coe.1 ha)).1) c
          (hl i hib c (mem_filter.1 (mem_coe.1 hc)).1) h), h7]
      exact (hEc i hiA).le
    have h8 := card_nsmul_le_sum _ _ _ h6
    rw [nsmul_eq_mul] at h8
    have h9 : (b : ℝ) ≤ 2 * ({j ∈ As | oc j = oc i₁}.card : ℝ) := by exact_mod_cast hbig
    linarith [mul_nonneg (sub_nonneg.2 h9) (mul_nonneg hg.le (Nat.cast_nonneg s))]
  · intro a ha
    obtain ⟨i, hi, hai⟩ := mem_biUnion.1 ha
    obtain ⟨hiA, hio⟩ := mem_filter.1 hi
    obtain ⟨hac, haE⟩ := mem_filter.1 hai
    rw [cen_div hac, ← hio]
    exact ⟨hEd i hiA _ haE, hrad i hiA⟩
theorem p131 (hC : C14) (hF : F3) (h6 : L106) (h7 : L107) (h11 : L112) (h1 : L121) (h2 : L122)
    (hM : Mot) (h3 : L123) : P131 := by
  classical
  intro p X hS v l hv hl
  have hK := hS.K
  have hs := hK.N.2.2.1
  have hF0 := hK.N.2.2.2
  have hinj := ch_inj hv.1
  have hCf := hC v l hv.1
  obtain ⟨hb1, hαn⟩ := blocks hs hF0 hK.α.1 hS.S.S5 hl
  have hbl := Nat.mul_div_le l (2 * p.s)
  have hln := len_le hv
  have hsub : ∀ i < l / (2 * p.s), cen p.s i ⊆ range l := fun i hi a ha =>
    mem_range.2 ((cen_lt ha hi).trans_le hbl)
  refine Exists.elim (centre_core Motion.app Motion.l hM.1 (fun g k => (hM.2 g k).1)
    (fun g => (hM.2 g g).2.2.2.1) mot_lin mot_fix v hinj hbl (bis hCf) (par hCf hinj hbl)
    (step12 h6 h7 hv hbl (f3_use hF hS.H hS.S.S1) hln hK.α.1 hαn hK.K11.1.two_dvd
      ((div_le_iff₀ (pow_pos hK.α.1 2)).1 hK.K1.1))
    ?_ (h3 p hK) hS.two hK.K5.1 hK.K5.2 hK.g.1 hF0 hb1) ?_
  · intro i₀ hi₀
    obtain ⟨Z, G, hZc, hZz, hGc, hMt⟩ :=
      h1 p hK v l hv.1 (cen p.s i₀) (hsub i₀ hi₀) (card_cen p.s i₀)
    refine ⟨G, _, hGc, z_few hs hK.K10.1 hF0 hαn (h11 p X hS v l hv Z hZc hZz),
      fun i hi hne hZi hgood => ?_⟩
    obtain ⟨x, hx, hx2⟩ := h2 p hK v l hv.1 (cen p.s i₀) (hsub i₀ hi₀) (card_cen p.s i₀) Z G hMt
      (cen p.s i) (hsub i hi) (card_cen p.s i)
      ((Nat.lt_or_gt_of_ne hne).imp (fun h x hx a ha => cen_lt_cen hx ha h)
        (fun h x hx a ha => cen_lt_cen ha hx h))
      (fun x hx z hz hxz => hZi x hx (mem_filter.2 ⟨hsub i hi hx, z, hz, hxz⟩))
      (by rw [dst_eq]; exact hgood)
    exact ⟨v x, mem_image_of_mem v hx, hx2.trans (Nat.cast_le.2 (card_le_card_of_injOn v
      (fun j hj => mem_coe.2 (mem_filter.2 ⟨mem_image_of_mem v (mem_filter.1 (mem_coe.1 hj)).1,
        (mem_filter.1 (mem_coe.1 hj)).2.imp fun g hg => ⟨hg.1, hg.2.symm⟩⟩))
      (fun j hj j' hj' e => hinj j (mem_range.1 (hsub i hi (mem_filter.1 (mem_coe.1 hj)).1)) j'
        (mem_range.1 (hsub i hi (mem_filter.1 (mem_coe.1 hj')).1)) e)))⟩
  · rintro o ⟨W, ρ, hW, hWc, hρ⟩
    obtain ⟨ι, hι1, hι2, hι3⟩ := exists_seq hW hρ
    have hιl : ∀ i < W.card, ι i < l := fun i hi => (hι2 i hi).1.trans_le hbl
    exact ⟨o, fun i => v (ι i), W.card, ⟨⟨fun i j hij hj =>
      hv.1.1 _ _ (hι1 i j hij hj) (hιl j hj), fun i j k hij hjk hk =>
      hv.1.2 _ _ _ (hι1 i j hij (hjk.trans hk)) (hι1 j k hjk hk) (hιl k hk)⟩,
      fun i hi => hv.2 _ (hιl i hi)⟩, len_ok hK.K6 hK.g.1 hαn hWc, fun i hi => (hι2 i hi).2,
      (Nat.mul_le_mul_left _ (hι3.trans (Nat.sub_le _ _))).trans (hbl.trans hln)⟩
end Erdos132.New.Centre
end
section
namespace Erdos132.New.ScaleOne
open Finset
open Classical
theorem N_gt {β : ℝ} {n L : ℕ} (hβ : 0 < β) (hn : 0 < n) (hL : β * n ≤ L) :
    2 ^ Nat.log 2 L ≤ L ∧ β * n < 2 * ((2 ^ Nat.log 2 L : ℕ) : ℝ) := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) L
  rw [Nat.pow_succ, mul_comm] at h
  have h2 : (L : ℝ) < 2 * ((2 ^ Nat.log 2 L : ℕ) : ℝ) := by exact_mod_cast h
  refine ⟨Nat.pow_log_le_self 2 fun h0 => ?_, by linarith⟩
  rw [h0, Nat.cast_zero] at hL
  exact absurd hL (not_le.2 (mul_pos hβ (Nat.cast_pos.2 hn)))
theorem scale_ineq {M χ δ H S : ℝ} (hδ : 0 < δ) (hT : H = 6000 ^ 3 * M ^ 12 * χ ^ 24 * δ ^ 2)
    (h9 : 4000 * M ^ 4 ≤ H) (hH : H < S) :
    50 * M ^ 4 * (60 * χ ^ 8 * (δ * S) ^ ((2 : ℝ) / 3) + 40) ≤ S := by
  have hM : 0 ≤ M ^ 4 := by positivity
  have hS : 0 ≤ S := by linarith
  have h1 : 6000 ^ 3 * M ^ 12 * χ ^ 24 * δ ^ 2 ≤ S := hT ▸ hH.le
  have hδS : 0 ≤ δ * S := mul_nonneg hδ.le hS
  have ha0 : 0 ≤ (δ * S) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hδS _
  have ha3 : ((δ * S) ^ ((2 : ℝ) / 3)) ^ 3 = (δ * S) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδS]
    norm_num
  generalize (δ * S) ^ ((2 : ℝ) / 3) = a at ha0 ha3 ⊢
  have key : 6000 * M ^ 4 * χ ^ 8 * a ≤ S := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hS ?_
    calc (6000 * M ^ 4 * χ ^ 8 * a) ^ 3 = 6000 ^ 3 * M ^ 12 * χ ^ 24 * δ ^ 2 * S ^ 2 := by
          rw [mul_pow, ha3]; ring
      _ ≤ S * S ^ 2 := by gcongr
      _ = S ^ 3 := by ring
  linarith
theorem one_le_H {H : ℝ} {M : ℕ} (hM : 0 < M) (h : 4000 * (M : ℝ) ^ 4 ≤ H) : 1 ≤ H := by
  have := one_le_pow₀ (Nat.one_le_cast.2 hM : (1 : ℝ) ≤ M) (n := 4)
  linarith
theorem top_ineq {β η ε ξ n N c : ℝ} (hη : 0 < η) (hηε : η < ε)
    (hK : ξ ≤ η * β / (4 * 10 ^ 6)) (hn : 0 ≤ n) (hN0 : 0 ≤ N) (hN : β * n < 2 * N)
    (hc : c < ξ * n) : c < ε * N := by
  have h0 : ξ * (4 * 10 ^ 6) ≤ η * β := (le_div_iff₀ (by norm_num)).1 hK
  have h1 := mul_le_mul_of_nonneg_right h0 hn
  have h2 := mul_lt_mul_of_pos_left hN hη
  have h3 := mul_le_mul_of_nonneg_right hηε.le hN0
  have h4 := mul_nonneg hη.le hN0
  linarith
theorem changes_ineq {β H : ℝ} {n s N S b c ch : ℕ} (hβ : 0 < β) (hS0 : 0 < S)
    (hN : b * S = N) (hβN : β * n < 2 * (N : ℝ)) (hch : 2 * s * ch ≤ n)
    (hK9 : 100 * H / β < s) (hS : (S : ℝ) ≤ H) (hc : c ≤ ch) : 2 * c ≤ b := by
  subst hN
  push_cast at hβN
  have h0 : 100 * H < s * β := (div_lt_iff₀ hβ).1 hK9
  have h1 : (2 : ℝ) * s * ch ≤ n := by exact_mod_cast hch
  have hS' : (0 : ℝ) < S := Nat.cast_pos.2 hS0
  have h2 : (100 : ℝ) * S * ch ≤ s * β * ch :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg ch)
  have h3 : β * (2 * s * ch) ≤ β * n := mul_le_mul_of_nonneg_left h1 hβ.le
  have h5 : (200 : ℝ) * ch * S < 2 * b * S := by linarith
  have h6 : (200 : ℝ) * ch < 2 * b := lt_of_mul_lt_mul_right h5 hS'.le
  have h7 : 200 * ch < 2 * b := by exact_mod_cast h6
  omega
theorem b_gt {β η ξ : ℝ} {n N S b : ℕ} {s : Finset ℕ} (hξ : 0 < ξ) (hβ : 0 < β) (hS0 : 0 < S)
    (hK : ξ ≤ η * β / (4 * 10 ^ 6)) (hN : b * S = N) (hβN : β * n < 2 * (N : ℝ))
    (hb0 : 0 < b) (hP : b ≤ 2 * s.card)
    (hs : ∀ t ∈ s, ∃ c : ℕ, η * S ≤ c ∧ (c : ℝ) < ξ * n) : 2 * 10 ^ 6 < b := by
  subst hN
  push_cast at hβN
  obtain ⟨t, ht⟩ := card_pos.1 (show 0 < s.card by omega)
  obtain ⟨c, h1, h2⟩ := hs t ht
  have hS' : (0 : ℝ) < S := Nat.cast_pos.2 hS0
  have h3 : ξ * (4 * 10 ^ 6) ≤ η * β := (le_div_iff₀ (by norm_num)).1 hK
  have h5 : (4 * 10 ^ 6 : ℝ) * (ξ * S) < 2 * b * (ξ * S) := by
    calc (4 * 10 ^ 6 : ℝ) * (ξ * S) = ξ * (4 * 10 ^ 6) * S := by ring
      _ ≤ η * β * S := mul_le_mul_of_nonneg_right h3 hS'.le
      _ = β * (η * S) := by ring
      _ < β * (ξ * n) := mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 h2) hβ
      _ = ξ * (β * n) := by ring
      _ < ξ * (2 * (b * S)) := mul_lt_mul_of_pos_left hβN hξ
      _ = 2 * b * (ξ * S) := by ring
  have h6 : (4 * 10 ^ 6 : ℝ) < 2 * b := lt_of_mul_lt_mul_right h5 (mul_pos hξ hS').le
  have h7 : 4 * 10 ^ 6 < 2 * b := by exact_mod_cast h6
  omega
theorem final_count {b S m n K N c x y : ℕ} {β : ℝ} (hβ : 0 < β) (hS : 0 < S)
    (hb : 2 * 10 ^ 6 < b) (hK : 10 ^ 6 / β ≤ K) (hm : m < n) (hN : b * S = N)
    (hβN : β * n < 2 * (N : ℝ)) (hc : c = x + y) (hx : x ≤ 2 * b)
    (hy : y * (K * S ^ 2) ≤ 16 * (b * S) * m) : 1000 * c < b ^ 2 := by
  subst hN hc
  push_cast at hβN
  have hb0 : 0 < b := by omega
  have hK' : (10 : ℝ) ^ 6 ≤ K * β := (div_le_iff₀ hβ).1 hK
  have hy' : (y : ℝ) * (K * (S : ℝ) ^ 2) ≤ 16 * (b * S) * m := by exact_mod_cast hy
  have hm' : (m : ℝ) < n := Nat.cast_lt.2 hm
  have hbS : (0 : ℝ) < b * S := by positivity
  have h1 : (y : ℝ) * 10 ^ 6 * (S : ℝ) ^ 2 < 32 * (b : ℝ) ^ 2 * (S : ℝ) ^ 2 := by
    calc (y : ℝ) * 10 ^ 6 * (S : ℝ) ^ 2 ≤ y * (K * β) * (S : ℝ) ^ 2 := by gcongr
      _ = β * (y * (K * (S : ℝ) ^ 2)) := by ring
      _ ≤ β * (16 * (b * S) * m) := by gcongr
      _ = 16 * (b * S) * (β * m) := by ring
      _ < 16 * (b * S) * (β * n) := by gcongr
      _ ≤ 16 * (b * S) * (2 * (b * S)) := by gcongr
      _ = 32 * (b : ℝ) ^ 2 * (S : ℝ) ^ 2 := by ring
  have h2 : y * 10 ^ 6 < 32 * b ^ 2 := by
    have h3 : (y : ℝ) * 10 ^ 6 < 32 * (b : ℝ) ^ 2 := lt_of_mul_lt_mul_right h1 (by positivity)
    exact_mod_cast h3
  nlinarith [Nat.mul_le_mul_right b hb.le]
theorem halves {Q P : ℕ → Prop} {b : ℕ} (h : ∀ u, ¬ Q u → P (u / 2))
    (hQ : 2 * ((range (2 * b)).filter Q).card ≤ 2 * b) : b ≤ 2 * ((range b).filter P).card := by
  have h1 := card_filter_add_card_filter_not (s := range (2 * b)) Q
  rw [card_range] at h1
  have h2 : ((range (2 * b)).filter fun u => ¬ Q u).card ≤ 2 * ((range b).filter P).card := by
    refine card_le_mul_card_image_of_maps_to (f := fun u => u / 2) (fun u hu => ?_) 2 fun t _ => ?_
    · obtain ⟨h3, h4⟩ := mem_filter.1 hu
      exact mem_filter.2 ⟨mem_range.2 (by have := mem_range.1 h3; omega), h u h4⟩
    · refine (card_le_card (t := {2 * t, 2 * t + 1}) fun u hu => ?_).trans card_le_two
      have h3 := (mem_filter.1 hu).2
      rw [mem_insert, mem_singleton]
      omega
  omega
theorem width (Q P : ℕ → ℕ → Prop) {J : ℕ} {H : ℝ} (h1 : 1 ≤ H) (htop : Q (2 ^ J) 0)
    (hlow : ∀ S b : ℕ, 0 < S → b * S = 2 ^ J → (S : ℝ) ≤ H →
      2 * ((range b).filter fun t => Q S t).card ≤ b)
    (hhalf : ∀ S u, ¬ Q S u → P (2 * S) (u / 2)) :
    ∃ S b : ℕ, 0 < b ∧ b * S = 2 ^ J ∧ H < (S : ℝ) ∧
      b < 2 * ((range b).filter fun t => Q S t).card ∧
      b ≤ 2 * ((range b).filter fun t => P S t).card := by
  have hJ : 2 ^ (J - J) < 2 * ((range (2 ^ (J - J))).filter fun t => Q (2 ^ J) t).card := by
    rw [Nat.sub_self, pow_zero, range_one, filter_singleton, if_pos htop, card_singleton]
    norm_num
  have hex : ∃ j, 2 ^ (J - j) <
      2 * ((range (2 ^ (J - j))).filter fun t => Q (2 ^ j) t).card := ⟨J, hJ⟩
  have hj := Nat.find_spec hex
  have hjJ := Nat.find_min' hex hJ
  have hmin := fun i => Nat.find_min hex (m := i)
  generalize Nat.find hex = j at hj hjJ hmin
  have hbS : 2 ^ (J - j) * 2 ^ j = 2 ^ J := by rw [← pow_add, Nat.sub_add_cancel hjJ]
  have hH : H < ((2 ^ j : ℕ) : ℝ) := lt_of_not_ge fun hc =>
    absurd hj (not_lt.2 (hlow _ _ (Nat.two_pow_pos j) hbS hc))
  refine ⟨2 ^ j, 2 ^ (J - j), Nat.two_pow_pos _, hbS, hH, hj, ?_⟩
  have hj1 : j ≠ 0 := Nat.one_lt_two_pow_iff.1 (Nat.one_lt_cast.1 (h1.trans_lt hH))
  have h3 := hmin (j - 1) (by omega)
  rw [show J - (j - 1) = J - j + 1 by omega, pow_succ', not_lt] at h3
  rw [show 2 ^ j = 2 * 2 ^ (j - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
  exact halves (hhalf (2 ^ (j - 1))) h3
theorem pad_sum (A : ℕ → Finset ℕ) (B : Finset ℕ) (f : ℕ → ℕ) (k S : ℕ)
    (hA : ∀ t < k, ∀ j ∈ A t, j ∈ B ∧ t * S ≤ j ∧ j < (t + 2) * S) :
    ∑ t ∈ range k, ∑ j ∈ A t, f j ≤ 2 * ∑ j ∈ B, f j := by
  rw [sum_comm' (s' := fun j => (range k).filter fun t => j ∈ A t) (t' := B) fun t j => by
    rw [mem_filter, mem_range]
    exact ⟨fun h => ⟨h, (hA t h.1 j h.2).1⟩, fun h => h.1⟩, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _
    ((card_le_card (t := {j / S - 1, j / S}) fun t ht => ?_).trans card_le_two)
  obtain ⟨h1, h2⟩ := mem_filter.1 ht
  obtain ⟨-, h3, h4⟩ := hA t (mem_range.1 h1) j h2
  have hS : 0 < S := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.mul_zero] at h4
    exact absurd h4 (Nat.not_lt_zero _)
  have h5 : t ≤ j / S := (Nat.le_div_iff_mul_le hS).2 h3
  have h6 : j / S < t + 2 := (Nat.div_lt_iff_lt_mul hS).2 h4
  rw [mem_insert, mem_singleton]
  omega
def pb (f : ℕ → ℕ → ℕ) (S t t' : ℕ) : ℕ :=
  ∑ a ∈ Ico (t * S) ((t + 2) * S), ∑ j ∈ Ico (t' * S) ((t' + 2) * S - 1), f a j
theorem pb_sum (f : ℕ → ℕ → ℕ) {b S m L : ℕ} (hL : b * S ≤ L)
    (hvar : ∀ a < L, ∑ j ∈ range (L - 1), f a j ≤ 2 * m) :
    ∑ t ∈ range (b - 1), ∑ t' ∈ range (b - 1), pb f S t t' ≤ 8 * (b * S) * m := by
  have hP : ∀ t < b - 1, ∀ a ∈ Ico (t * S) ((t + 2) * S),
      a < b * S ∧ t * S ≤ a ∧ a < (t + 2) * S := fun t ht a ha => by
    have := Nat.mul_le_mul_right S (show t + 2 ≤ b by omega)
    have := mem_Ico.1 ha
    omega
  calc ∑ t ∈ range (b - 1), ∑ t' ∈ range (b - 1), pb f S t t'
      = ∑ t ∈ range (b - 1), ∑ a ∈ Ico (t * S) ((t + 2) * S), ∑ t' ∈ range (b - 1),
          ∑ j ∈ Ico (t' * S) ((t' + 2) * S - 1), f a j := sum_congr rfl fun t _ => sum_comm
    _ ≤ ∑ t ∈ range (b - 1), ∑ a ∈ Ico (t * S) ((t + 2) * S), 4 * m :=
        sum_le_sum fun t ht => sum_le_sum fun a ha => by
          have h1 := hvar a ((hP t (mem_range.1 ht) a ha).1.trans_le hL)
          refine (pad_sum (fun t' => Ico (t' * S) ((t' + 2) * S - 1)) (range (L - 1)) (f a)
            (b - 1) S fun t' ht' j hj => ?_).trans (by omega)
          have := Nat.mul_le_mul_right S (show t' + 2 ≤ b by omega)
          have := mem_Ico.1 hj
          rw [mem_range]
          omega
    _ ≤ 2 * ∑ a ∈ range (b * S), 4 * m :=
        pad_sum _ _ _ _ S fun t ht a ha => by rw [mem_range]; exact hP t ht a ha
    _ = 8 * (b * S) * m := by rw [sum_const, card_range, smul_eq_mul]; ring
theorem card_ne (b : ℕ) (T : Finset (ℕ × ℕ)) (hT : ∀ q ∈ T, q.1 < b) :
    (T.filter fun q => q.2 = q.1 + 1 ∨ q.2 + 1 = b).card ≤ 2 * b := by
  refine (card_le_card (t := (range b).image (fun x => (x, x + 1)) ∪
    (range b).image fun x => (x, b - 1)) fun q hq => ?_).trans ((card_union_le _ _).trans ?_)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hq
    have h3 := mem_range.2 (hT q h1)
    rcases h2 with h2 | h2
    · exact mem_union_left _ (mem_image.2 ⟨q.1, h3, Prod.ext rfl h2.symm⟩)
    · exact mem_union_right _
        (mem_image.2 ⟨q.1, h3, Prod.ext rfl (Nat.sub_eq_of_eq_add h2.symm)⟩)
  · have h1 := card_image_le (s := range b) (f := fun x => (x, x + 1))
    have h2 := card_image_le (s := range b) (f := fun x => (x, b - 1))
    rw [card_range] at h1 h2
    omega
theorem card_mul_le {E T : Finset (ℕ × ℕ)} {g : ℕ × ℕ → ℕ} {c : ℕ}
    (hE : ∀ q ∈ E, q ∈ T ∧ c ≤ g q) : E.card * c ≤ ∑ q ∈ T, g q :=
  calc E.card * c = ∑ _q ∈ E, c := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ q ∈ E, g q := sum_le_sum fun q hq => (hE q hq).2
    _ ≤ ∑ q ∈ T, g q := sum_le_sum_of_subset fun q hq => (hE q hq).1
theorem pairs (h : ℕ × ℕ → ℕ) (f : ℕ → ℕ → ℕ) {b S m L K : ℕ} (hL : b * S ≤ L)
    (hch : ∀ q : ℕ × ℕ, q.1 + 2 ≤ q.2 → q.2 + 2 ≤ b →
      S * (h q - 1) ≤ pb f S q.1 q.2 + pb f S q.2 q.1)
    (hvar : ∀ a < L, ∑ j ∈ range (L - 1), f a j ≤ 2 * m) :
    ∃ x y, ((range b ×ˢ range b).filter fun q => q.1 < q.2 ∧ K * S < h q).card = x + y ∧
      x ≤ 2 * b ∧ y * (K * S ^ 2) ≤ 16 * (b * S) * m := by
  refine ⟨_, _, (card_filter_add_card_filter_not
    (fun q : ℕ × ℕ => q.2 = q.1 + 1 ∨ q.2 + 1 = b)).symm,
    card_ne b _ fun q hq => mem_range.1 (mem_product.1 (mem_filter.1 hq).1).1, ?_⟩
  refine (card_mul_le (T := range (b - 1) ×ˢ range (b - 1))
    (g := fun q => pb f S q.1 q.2 + pb f S q.2 q.1) fun q hq => ?_).trans ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hq
    obtain ⟨h3, h4, h5⟩ := mem_filter.1 h1
    obtain ⟨h6, h7⟩ := mem_product.1 h3
    rw [mem_range] at h6 h7
    refine ⟨mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (by omega)⟩,
      le_trans ?_ (hch q (by omega) (by omega))⟩
    calc K * S ^ 2 = S * (K * S) := by ring
      _ ≤ S * (h q - 1) := Nat.mul_le_mul_left S (by omega)
  · rw [sum_add_distrib, sum_product' _ _ (pb f S), sum_product' _ _ fun t t' => pb f S t' t]
    have key := pb_sum f hL hvar
    exact (Nat.add_le_add key (sum_comm.trans_le key)).trans (le_of_eq (by ring))
theorem ch_inj {w : ℕ → ℂ} {L i j : ℕ} (h : Ch w L) (hi : i < L) (hj : j < L)
    (e : w i = w j) : i = j := by
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd (h.1 i j h1 hj).1 (by rw [e]; exact lt_irrefl _)
  · exact h1
  · exact absurd (h.1 j i h1 hi).1 (by rw [e]; exact lt_irrefl _)
theorem ch_mono {w : ℕ → ℂ} {L L' : ℕ} (h : Ch w L) (hL : L' ≤ L) : Ch w L' :=
  ⟨fun i j hij hj => h.1 i j hij (hj.trans_le hL),
    fun i j k hij hjk hk => h.2 i j k hij hjk (hk.trans_le hL)⟩
theorem col_lt {X : Finset ℂ} {w : ℕ → ℂ} {L : ℕ} {o : ℂ} {ξ : ℝ} (hw : SeqIn X w L)
    (hpos : ∀ i < L, 0 < dist (w i) o) (hξ : 0 < ξ) (hn : 0 < X.card)
    (hcirc : ∀ r, 0 < r → ((X.filter fun x => dist x o = r).card : ℝ) < ξ * X.card)
    (r : ℝ) {I : Finset ℕ} (hI : ∀ i ∈ I, i < L) : ((col o w r I).card : ℝ) < ξ * X.card := by
  rcases (col o w r I).eq_empty_or_nonempty with h0 | ⟨i, hi⟩
  · rw [h0, card_empty, Nat.cast_zero]
    exact mul_pos hξ (Nat.cast_pos.2 hn)
  · obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
    refine lt_of_le_of_lt (Nat.cast_le.2 (card_le_card_of_injOn w (fun j hj => ?_)
      fun j hj k hk e => ?_)) (hcirc r (lt_of_lt_of_eq (hpos i (hI i hi1)) hi2))
    · obtain ⟨hj1, hj2⟩ := mem_filter.1 (mem_coe.1 hj)
      exact mem_coe.2 (mem_filter.2 ⟨hw.2 j (hI j hj1), hj2⟩)
    · exact ch_inj hw.1 (hI j (mem_filter.1 (mem_coe.1 hj)).1)
        (hI k (mem_filter.1 (mem_coe.1 hk)).1) e
theorem const_run (c : ℕ → ℝ) {a b : ℕ} (h : ∀ i, a ≤ i → i + 1 < b → c i = c (i + 1)) (i : ℕ)
    (hi : a ≤ i) : i < b → c i = c a := by
  induction i, hi using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ i hi ih => exact fun hb => (h i hi hb).symm.trans (ih (by omega))
theorem blk_card (S t : ℕ) : (blk S t).card = S := by
  rw [blk, Nat.card_Ico, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
theorem not_rich_le {o : ℂ} {w : ℕ → ℂ} {ε : ℝ} {S b L : ℕ} (hε : ε ≤ 1) (hL : b * S ≤ L) :
    ((range b).filter fun t => ∀ r, ((col o w r (blk S t)).card : ℝ) < ε * S).card ≤
      ((range (L - 1)).filter fun i => dist (w i) o ≠ dist (w (i + 1)) o).card := by
  refine (card_le_card fun t ht => ?_).trans (card_image_le (f := fun i => i / S))
  obtain ⟨h1, h2⟩ := mem_filter.1 ht
  have h3 := Nat.mul_le_mul_right S (show t + 1 ≤ b by have := mem_range.1 h1; omega)
  by_contra h4
  have h5 : ∀ i, t * S ≤ i → i + 1 < (t + 1) * S → dist (w i) o = dist (w (i + 1)) o :=
    fun i hi hi' => by
      by_contra h6
      exact h4 (mem_image.2 ⟨i, mem_filter.2 ⟨mem_range.2 (by omega), h6⟩,
        Nat.div_eq_of_lt_le hi (by omega)⟩)
  have h7 := h2 (dist (w (t * S)) o)
  rw [show col o w (dist (w (t * S)) o) (blk S t) = blk S t from
    filter_true_of_mem fun i hi => const_run (fun i => dist (w i) o) h5 i (mem_Ico.1 hi).1
      (mem_Ico.1 hi).2, blk_card] at h7
  exact absurd h7 (not_lt.2 (mul_le_of_le_one_left (Nat.cast_nonneg S) hε))
theorem half_block {o : ℂ} {w : ℕ → ℂ} {ε η : ℝ} (hη : η = ε / 2) (S u : ℕ)
    (h : ¬ ∀ r, ((col o w r (blk S u)).card : ℝ) < ε * S) :
    ∃ r, η * ((2 * S : ℕ) : ℝ) ≤ (col o w r (blk (2 * S) (u / 2))).card := by
  obtain ⟨r, hr⟩ := not_forall.1 h
  refine ⟨r, le_trans (le_of_eq ?_) ((not_lt.1 hr).trans (Nat.cast_le.2 (card_le_card
    (filter_subset_filter _ (Ico_subset_Ico ?_ ?_)))))⟩
  · rw [hη]
    push_cast
    ring
  · rw [← mul_assoc]
    exact Nat.mul_le_mul_right S (Nat.div_mul_le_self u 2)
  · rw [← mul_assoc]
    exact Nat.mul_le_mul_right S (by omega)
theorem charge_le (hR : R105) (h6 : L106) {X : Finset ℂ} {w : ℕ → ℂ} {L S b : ℕ}
    (hw : SeqIn X w L) (hL : b * S ≤ L) (q : ℕ × ℕ) (h1 : q.1 + 2 ≤ q.2) (h2 : q.2 + 2 ≤ b) :
    S * ((dst w (blk S q.1) (blk S q.2)).card - 1) ≤
      pb (step X w) S q.1 q.2 + pb (step X w) S q.2 q.1 := by
  have e1 := Nat.mul_le_mul_right S h1
  have e2 := (Nat.mul_le_mul_right S h2).trans hL
  have e3 := Nat.mul_le_mul_right S (Nat.le_add_right q.2 2)
  refine (h6 X w L hw (q.1 * S) ((q.1 + 2) * S) (q.2 * S) ((q.2 + 2) * S) (q.1 * S)
    ((q.1 + 1) * S) (q.2 * S) ((q.2 + 1) * S) S e1 e2 le_rfl (le_of_eq (by ring)) le_rfl
    (le_of_eq (by ring))).trans (Nat.add_le_add (le_of_eq (sum_congr rfl fun a ha => ?_))
      (le_of_eq (sum_congr rfl fun a ha => ?_)))
  · have := mem_Ico.1 ha
    exact (hR X w L hw a (by omega)).2.2.2.2.2 _ _ e2 (Or.inl (by omega))
  · have := mem_Ico.1 ha
    exact (hR X w L hw a (by omega)).2.2.2.2.2 _ _ (e1.trans (e3.trans e2)) (Or.inr (by omega))
theorem mid (hR : R105) (h6 : L106) {X : Finset ℂ} {w : ℕ → ℂ} {L : ℕ} {o : ℂ}
    {β ε η ξ δ χ H : ℝ} {K M s : ℕ} (hw : SeqIn X w L)
    (hm : (distances X).card < X.card) (hn : 0 < X.card) (hβ : 0 < β) (hε : ε ≤ 1)
    (hη : 0 < η) (hηε : η < ε) (hη2 : η = ε / 2) (hξ : 0 < ξ) (hδ : 0 < δ) (hM : 0 < M)
    (hK7 : 10 ^ 6 / β ≤ K) (hK9 : 100 * H / β < s) (h9 : 4000 * (M : ℝ) ^ 4 ≤ H)
    (hK10 : ξ ≤ η * β / (4 * 10 ^ 6)) (hT : H = 6000 ^ 3 * (M : ℝ) ^ 12 * χ ^ 24 * δ ^ 2)
    (hlen : β * X.card ≤ L) (hpos : ∀ i < L, 0 < dist (w i) o)
    (hchg : 2 * s * ((range (L - 1)).filter fun i => dist (w i) o ≠ dist (w (i + 1)) o).card ≤
      X.card)
    (hcirc : ∀ r, 0 < r → ((X.filter fun x => dist x o = r).card : ℝ) < ξ * X.card) :
    ∃ S b : ℕ, Ch w (S * b) ∧ (∀ i < S * b, 0 < dist (w i) o) ∧ 2 ≤ S ∧ H < S ∧
      50 * (M : ℝ) ^ 4 * (60 * χ ^ 8 * (δ * S) ^ ((2 : ℝ) / 3) + 40) ≤ S ∧
      b ≤ 2 * ((range b).filter fun j => ∃ r, η * S ≤ (col o w r (blk S j)).card).card ∧
      b < 2 * ((range b).filter fun j => ∀ r, ((col o w r (blk S j)).card : ℝ) < ε * S).card ∧
      2 * 10 ^ 6 < b ∧
      1000 * ((range b ×ˢ range b).filter fun q => q.1 < q.2 ∧
        K * S < (dst w (blk S q.1) (blk S q.2)).card).card < b ^ 2 := by
  obtain ⟨hNL, hβN⟩ := N_gt hβ hn hlen
  have h1H := one_le_H hM h9
  have hcol := fun (r : ℝ) (I : Finset ℕ) => col_lt hw hpos hξ hn hcirc r (I := I)
  obtain ⟨S, b, hb0, hN, hH, hQ, hP⟩ := width (J := Nat.log 2 L)
    (fun S t => ∀ r, ((col o w r (blk S t)).card : ℝ) < ε * S)
    (fun S t => ∃ r, η * S ≤ (col o w r (blk S t)).card) h1H
    (fun r => top_ineq hη hηε hK10 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hβN
      (hcol r _ fun i hi => by have := (mem_Ico.1 hi).2; omega))
    (fun S b hS hN hSH => changes_ineq hβ hS hN hβN hchg hK9 hSH
      (not_rich_le hε (hN.trans_le hNL)))
    (fun S u => half_block hη2 S u)
  have hS1 : 1 < S := Nat.one_lt_cast.1 (lt_of_le_of_lt h1H hH)
  have hS0 : 0 < S := by omega
  have hL : b * S ≤ L := hN.trans_le hNL
  have hL' : S * b ≤ L := by rw [mul_comm]; exact hL
  have hbig : 2 * 10 ^ 6 < b := b_gt hξ hβ hS0 hK10 hN hβN hb0 hP fun t ht => by
    obtain ⟨h1, r, hr⟩ := mem_filter.1 ht
    refine ⟨_, hr, hcol r _ fun i hi => ?_⟩
    have := Nat.mul_le_mul_right S (show t + 1 ≤ b by have := mem_range.1 h1; omega)
    have := (mem_Ico.1 hi).2
    omega
  obtain ⟨x, y, hc, hx, hy⟩ := pairs (fun q => (dst w (blk S q.1) (blk S q.2)).card)
    (step X w) (K := K) hL (fun q => charge_le hR h6 hw hL q)
    fun a ha => (hR X w L hw a ha).2.2.2.2.1
  exact ⟨S, b, ch_mono hw.1 hL', fun i hi => hpos i (hi.trans_le hL'), hS1, hH,
    scale_ineq hδ hT h9 hH, hP, hQ, hbig, final_count hβ hS0 hbig hK7 hm hN hβN hc hx hy⟩
theorem n_facts {R n : ℕ} (h : 2 * R ^ 2 + 3 ≤ n) : 0 < n ∧ 2 * R ≤ n := by
  have := Nat.le_self_pow (n := 2) (by norm_num) R
  omega
theorem p142 (hF : F3) (hR : R105) (h6 : L106) (h8 : L108) : P142 := fun p X h o w L hc => by
  obtain ⟨h1, h2⟩ := n_facts h.S.S1
  have hK := h.K
  obtain ⟨S, b, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := mid hR h6 hc.seq (hF X p.R h.H h1 h2) h1
    hK.β.1 hK.ε.2 hK.η.1 hK.ηε hK.K8.2.1 hK.ξ.1 hK.δ.1 hK.N.2.1 hK.K7.1 hK.K9.1 hK.K9.2
    hK.K10.2 hK.T.2.2.2 hc.len hc.pos hc.chg (h8 p X h o)
  exact ⟨S, b, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
end Erdos132.New.ScaleOne
end
section
namespace Erdos132.New.ScaleTwo
open Finset
open scoped Pointwise
variable {o q : ℂ} {I I' E E' : Finset ℂ} {K S ε η δ χ r r' c t : ℝ} {M : ℕ}
noncomputable def ang (o p : ℂ) : Real.Angle := ((p - o).arg : Real.Angle)
theorem dist_sq_polar (o p q : ℂ) : dist p q ^ 2 = dist p o ^ 2 + dist q o ^ 2 -
    2 * (dist p o * dist q o) * Real.Angle.cos (ang o p - ang o q) := by
  unfold ang
  rw [← Real.Angle.coe_sub, Real.Angle.cos_coe, Real.cos_sub, FirstStep.dist_sq_coords,
    Complex.dist_eq, Complex.dist_eq]
  have h1 := Complex.norm_mul_cos_arg (p - o)
  have h2 := Complex.norm_mul_sin_arg (p - o)
  have h3 := Complex.norm_mul_cos_arg (q - o)
  have h4 := Complex.norm_mul_sin_arg (q - o)
  have h5 := Real.sin_sq_add_cos_sq (p - o).arg
  have h6 := Real.sin_sq_add_cos_sq (q - o).arg
  simp only [Complex.sub_re, Complex.sub_im] at h1 h2 h3 h4
  have e1 : p.re - q.re = ‖p - o‖ * Real.cos (p - o).arg - ‖q - o‖ * Real.cos (q - o).arg := by
    linarith
  have e2 : p.im - q.im = ‖p - o‖ * Real.sin (p - o).arg - ‖q - o‖ * Real.sin (q - o).arg := by
    linarith
  rw [e1, e2]
  linear_combination ‖p - o‖ ^ 2 * h5 + ‖q - o‖ ^ 2 * h6
theorem ang_injOn (hE : ∀ p ∈ E, dist p o = r) : Set.InjOn (ang o) E := by
  intro p hp p' hp' h
  have h1 : p - o = p' - o :=
    Complex.ext_norm_arg (by rw [← Complex.dist_eq, ← Complex.dist_eq, hE p hp, hE p' hp'])
      (Complex.arg_coe_angle_eq_iff.mp h)
  exact sub_left_injective h1
theorem card_le_dist (hq : q ≠ o) (hE : ∀ p ∈ E, dist p o = r) :
    E.card ≤ 2 * (E.image fun p => dist p q ^ 2).card := by
  refine card_le_mul_card_image E 2 fun b hb => ?_
  obtain ⟨a, -, rfl⟩ := mem_image.mp hb
  refine (card_le_card fun p hp => ?_).trans
    (FirstStep.card_circle_inter_le_two E q o hq (dist a q) r)
  obtain ⟨h1, h2⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨h1, (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h2, hE p h1⟩
theorem le_of_mul_pow_le {X n P : ℝ} (j : ℕ) (hX : 0 ≤ X) (hc : 0 < c) (hP : c ^ j ≤ P)
    (hn0 : 0 ≤ n) (hn : n ≤ χ * c) (h : X * P ≤ n ^ (j + 1)) : X ≤ χ ^ (j + 1) * c := by
  have h1 : X * c ^ j ≤ χ ^ (j + 1) * c * c ^ j := by
    calc X * c ^ j ≤ X * P := mul_le_mul_of_nonneg_left hP hX
      _ ≤ n ^ (j + 1) := h
      _ ≤ (χ * c) ^ (j + 1) := pow_le_pow_left₀ hn0 hn _
      _ = χ ^ (j + 1) * c * c ^ j := by ring
  exact le_of_mul_le_mul_right h1 (pow_pos hc j)
theorem sum_le_union {ι α : Type*} [DecidableEq ι] [DecidableEq α] (T : Finset ι)
    (L : ι → Finset α) (β : ℝ) (hβ : 0 ≤ β)
    (h : ∀ i ∈ T, ∀ l ∈ T, i ≠ l → ((L i ∩ L l).card : ℝ) ≤ β) :
    (∑ i ∈ T, ((L i).card : ℝ)) ≤ (T.biUnion L).card + β * (T.card : ℝ) ^ 2 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [sum_insert ha, biUnion_insert, card_insert_of_notMem ha]
    have h1 : ((L a).card : ℝ) + (T.biUnion L).card =
        (L a ∪ T.biUnion L).card + (L a ∩ T.biUnion L).card := by
      exact_mod_cast (card_union_add_card_inter (L a) (T.biUnion L)).symm
    have h2 : ((L a ∩ T.biUnion L).card : ℝ) ≤ β * T.card := by
      rw [inter_biUnion]
      calc ((T.biUnion fun i => L a ∩ L i).card : ℝ)
          ≤ ∑ i ∈ T, ((L a ∩ L i).card : ℝ) := by exact_mod_cast card_biUnion_le
        _ ≤ ∑ _i ∈ T, β := sum_le_sum fun i hi => h a (mem_insert_self _ _) i
            (mem_insert_of_mem hi) (by rintro rfl; exact ha hi)
        _ = β * T.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
    have h3 := ih fun i hi l hl => h i (mem_insert_of_mem hi) l (mem_insert_of_mem hl)
    have h4 : 0 ≤ β * T.card := mul_nonneg hβ (Nat.cast_nonneg _)
    push_cast
    nlinarith
theorem card_lt_of_no_good {ι : Type*} [DecidableEq ι] {A C : Finset ι} {D : Finset (ι × ι)}
    {b : ℝ} (h : ∀ i ∈ A, ∀ j ∈ C, i ≠ j → (i, j) ∈ D) (hD : 500 * (D.card : ℝ) < b ^ 2)
    (hb : 100 ≤ b) (hC : 49 / 100 * b ≤ C.card) : (A.card : ℝ) < b / 100 := by
  have h1 : (A ×ˢ C) \ A.diag ⊆ D := fun p hp => by
    obtain ⟨h2, h3⟩ := mem_sdiff.mp hp
    obtain ⟨h4, h5⟩ := mem_product.mp h2
    exact h _ h4 _ h5 fun e => h3 (mem_diag.mpr ⟨h4, e⟩)
  have h2 := le_card_sdiff A.diag (A ×ˢ C)
  rw [card_product, diag_card] at h2
  have h3 : A.card * C.card ≤ D.card + A.card := by
    have := card_le_card h1
    omega
  have h4 : (A.card : ℝ) * C.card ≤ D.card + A.card := by exact_mod_cast h3
  by_contra hx
  nlinarith [mul_le_mul (not_lt.mp hx) (sub_le_sub_right hC 1) (by linarith) (by linarith),
    mul_le_mul_of_nonneg_right hb (by linarith : (0 : ℝ) ≤ b)]
noncomputable def cols (o : ℂ) (I : Finset ℂ) : Finset ℝ := I.image fun p => dist p o
noncomputable def cls (o : ℂ) (I : Finset ℂ) (r : ℝ) : Finset ℂ := I.filter fun p => dist p o = r
theorem retained_mass (hfew : (cols o I).card ≤ M) (ht : 0 ≤ t) :
    (I.card : ℝ) - M * t ≤
      ∑ r ∈ (cols o I).filter (fun r => t ≤ (cls o I r).card), ((cls o I r).card : ℝ) := by
  have h1 : (I.card : ℝ) = ∑ r ∈ cols o I, ((cls o I r).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_image (fun p => dist p o) I
  rw [h1, ← sum_filter_add_sum_filter_not (cols o I) (fun r => t ≤ (cls o I r).card)]
  have h2 : ∑ r ∈ (cols o I).filter (fun r => ¬ t ≤ (cls o I r).card),
      ((cls o I r).card : ℝ) ≤ M * t := by
    refine (sum_le_card_nsmul _ _ t fun r hr => (not_le.mp (mem_filter.mp hr).2).le).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_filter_le _ _).trans hfew)) ht
  linarith
theorem cls_col : ∀ p ∈ cls o I r, dist p o = r := fun _ hp => (mem_filter.mp hp).2
theorem cls_pos (ho : o ∉ I) (ht : 0 < t) (h : t ≤ (cls o I r).card) : 0 < r := by
  obtain ⟨p, hp⟩ := card_pos.mp (by exact_mod_cast ht.trans_le h : 0 < (cls o I r).card)
  obtain ⟨h1, h2⟩ := mem_filter.mp hp
  rw [← h2]
  exact dist_pos.mpr fun e => ho (e ▸ h1)
noncomputable def dsq (E E' : Finset ℂ) : Finset ℝ := image₂ (fun p p' => dist p p' ^ 2) E E'
theorem card_dsq_le (hg : ((image₂ dist I I').card : ℝ) ≤ c) : ((dsq I I').card : ℝ) ≤ c := by
  refine le_trans (Nat.cast_le.mpr ?_) hg
  rw [dsq, ← image_image₂ dist fun d => d ^ 2]
  exact card_image_le
theorem eq_or_swap {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h1 : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) (h2 : a * b = c * d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hs : a + b = c + d :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp (by linear_combination h1 + 2 * h2)
  have h3 : (a - c) * (a - d) = 0 := by linear_combination a * hs - h2
  rcases mul_eq_zero.mp h3 with h | h
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩
noncomputable def tab (A a : ℝ) (θ : Real.Angle) (U : Finset Real.Angle) : Finset ℝ :=
  U.image fun φ => A - 2 * a * Real.Angle.cos (φ - θ)
noncomputable def bd (c : ℝ) : ℝ := 60 * (c * c) ^ ((1 : ℝ) / 3) + 40
theorem bd_nonneg (c : ℝ) : 0 ≤ bd c := by
  have := Real.rpow_nonneg (mul_self_nonneg c) (1 / 3)
  rw [bd]
  linarith
section
variable [DecidableEq Real.Angle]
theorem two_tables (hO : Erdos132W.LemmaOShift) {A a A' a' : ℝ} (ha : 0 < a) (ha' : 0 < a')
    (hne : ¬(A = A' ∧ a = a')) (U V : Finset Real.Angle) (θ θ' : Real.Angle) :
    ((tab A a θ U ∩ tab A' a' θ' V).card : ℝ) ≤
      60 * (((U + U - U).card : ℝ) * ((V + V - V).card : ℝ)) ^ ((1 : ℝ) / 3) + 40 := by
  refine le_trans ?_ (hO (a / a') ((A' - A) / (2 * a')) (div_pos ha ha') ?_ U V θ θ')
  · refine Nat.cast_le.mpr ((card_le_card ?_).trans (card_image_le
      (f := fun p : Real.Angle × Real.Angle => A - 2 * a * Real.Angle.cos (p.1 - θ))))
    intro v hv
    obtain ⟨h1, h2⟩ := mem_inter.mp hv
    obtain ⟨φ, hφ, rfl⟩ := mem_image.mp h1
    obtain ⟨φ', hφ', h3⟩ := mem_image.mp h2
    refine mem_image.mpr ⟨(φ, φ'), mem_filter.mpr ⟨mem_product.mpr ⟨hφ, hφ'⟩, ?_⟩, rfl⟩
    field_simp
    linarith
  · rintro ⟨h1, h2⟩
    refine hne ⟨?_, (div_eq_one_iff_eq ha'.ne').mp h1⟩
    rcases div_eq_zero_iff.mp h2 with h | h <;> linarith
theorem card_le_cos (W : Finset Real.Angle) : W.card ≤ 2 * (W.image Real.Angle.cos).card := by
  refine card_le_mul_card_image W 2 fun b hb => ?_
  obtain ⟨ψ, -, rfl⟩ := mem_image.mp hb
  refine (card_le_card (t := {ψ, -ψ}) fun θ hθ => ?_).trans card_le_two
  rcases Real.Angle.cos_eq_iff_eq_or_eq_neg.mp (mem_filter.mp hθ).2 with h | h <;> simp [h]
noncomputable def angs (o : ℂ) (E : Finset ℂ) : Finset Real.Angle := E.image (ang o)
theorem card_angs (hE : ∀ p ∈ E, dist p o = r) : (angs o E).card = E.card :=
  card_image_of_injOn (ang_injOn hE)
theorem card_sub_le (hr : r ≠ 0) (hr' : r' ≠ 0) (hE : ∀ p ∈ E, dist p o = r)
    (hE' : ∀ p ∈ E', dist p o = r') :
    (angs o E - angs o E').card ≤ 2 * (image₂ dist E E').card := by
  refine (card_le_cos _).trans (Nat.mul_le_mul_left 2 ?_)
  refine (card_le_card (t := (image₂ dist E E').image
    fun d => (r ^ 2 + r' ^ 2 - d ^ 2) / (2 * (r * r'))) fun x hx => ?_).trans card_image_le
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
  obtain ⟨φ, hφ, φ', hφ', rfl⟩ := mem_sub.mp hw
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hφ
  obtain ⟨p', hp', rfl⟩ := mem_image.mp hφ'
  refine mem_image.mpr ⟨dist p p', mem_image₂_of_mem hp hp', ?_⟩
  rw [dist_sq_polar o p p', hE p hp, hE' p' hp']
  field_simp
  ring
def SB (U V : Finset Real.Angle) (χ c : ℝ) : Prop :=
  ((U + U - U).card : ℝ) ≤ χ ^ 3 * c ∧ (((U - V) + (U - V) - (U - V)).card : ℝ) ≤ χ ^ 12 * c
theorem sumset_bounds {U V : Finset Real.Angle} (hc : 0 < c) (hU : c ≤ U.card)
    (hV : c ≤ V.card) (hW : ((U - V).card : ℝ) ≤ χ * c) : SB U V χ c := by
  have hU' : U.Nonempty := card_pos.mp (by exact_mod_cast hc.trans_le hU)
  have hV' : V.Nonempty := card_pos.mp (by exact_mod_cast hc.trans_le hV)
  refine ⟨?_, ?_⟩
  · refine le_of_mul_pow_le 2 (Nat.cast_nonneg _) hc (pow_le_pow_left₀ hc.le hV 2)
      (Nat.cast_nonneg _) hW ?_
    exact_mod_cast E34.card_add_add_sub_mul_le_of_sub (Φ := U) hV'
  · refine le_of_mul_pow_le 11 (Nat.cast_nonneg _) hc
      (P := (V.card : ℝ) ^ 3 * (U.card : ℝ) ^ 8) ?_ (Nat.cast_nonneg _) hW ?_
    · calc c ^ 11 = c ^ 3 * c ^ 8 := by ring
        _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hc.le hV 3) (pow_le_pow_left₀ hc.le hU 8)
          (by positivity) (by positivity)
    · rw [← mul_assoc]
      exact_mod_cast E34.card_triple_sub_mul_le hU' hV'
theorem sum_tables_le (hO : Erdos132W.LemmaOShift) {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (U : ι → Finset Real.Angle) (A a : ι → ℝ) (θ : ι → Real.Angle)
    (D : Finset ℝ) (ha : ∀ i ∈ T, 0 < a i)
    (hU : ∀ i ∈ T, ((U i + U i - U i).card : ℝ) ≤ c)
    (hne : ∀ i ∈ T, ∀ l ∈ T, i ≠ l → ¬(A i = A l ∧ a i = a l))
    (hD : ∀ i ∈ T, tab (A i) (a i) (θ i) (U i) ⊆ D) :
    (∑ i ∈ T, ((tab (A i) (a i) (θ i) (U i)).card : ℝ)) ≤ D.card + bd c * (T.card : ℝ) ^ 2 := by
  refine (sum_le_union T _ (bd c) (bd_nonneg c)
    fun i hi l hl hil => (two_tables hO (ha i hi) (ha l hl) (hne i hi l hl hil) (U i) (U l)
      (θ i) (θ l)).trans ?_).trans ?_
  · have hc := (Nat.cast_nonneg _).trans (hU i hi)
    rw [bd]
    gcongr
    exacts [hU i hi, hU l hl]
  · gcongr
    exact biUnion_subset.mpr hD
theorem image_sq_eq (hE : ∀ p ∈ E, dist p o = r) : (E.image fun p => dist p q ^ 2) =
    tab (r ^ 2 + dist q o ^ 2) (r * dist q o) (ang o q) (angs o E) := by
  rw [tab, angs, image_image]
  exact image_congr fun p hp => by
    simp only [Function.comp_apply, dist_sq_polar o p q, hE p hp]
theorem dsq_eq (hE : ∀ p ∈ E, dist p o = r) (hE' : ∀ p ∈ E', dist p o = r') :
    dsq E E' = tab (r ^ 2 + r' ^ 2) (r * r') 0 (angs o E - angs o E') := by
  have h : angs o E - angs o E' =
      image₂ (fun x y => x - y) (E.image (ang o)) (E'.image (ang o)) := rfl
  rw [dsq, tab, h, image_image₂, image₂_image_left, image₂_image_right]
  exact image₂_congr fun p hp p' hp' => by
    simp only [sub_zero, dist_sq_polar o p p', hE p hp, hE' p' hp']
theorem few_colours (hO : Erdos132W.LemmaOShift) (hI : o ∉ I) (hE : ∀ p ∈ E, dist p o = r')
    (hEI : E ⊆ I') (hr' : 0 < r')
    (hU : ((angs o E + angs o E - angs o E).card : ℝ) ≤ c) (hEc : η * S ≤ E.card)
    (hgood : ((image₂ dist I I').card : ℝ) ≤ K * S)
    (hnum : K * S + bd c * (M : ℝ) ^ 2 < M * (η * S / 2)) :
    (cols o I).card < M := by
  by_contra hcon
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (not_lt.mp hcon)
  obtain ⟨Q, hQ, hinj, hQT⟩ := exists_subset_injOn_image_eq_of_surjOn (I : Set ℂ) T
    (f := fun p => dist p o) fun t ht => by simpa [cols] using hT ht
  have hQc : Q.card = M := by rw [← hTc, ← hQT, card_image_of_injOn hinj]
  have hQo : ∀ q ∈ Q, q ≠ o := fun q hq e => hI (e ▸ hQ hq)
  have key := sum_tables_le hO Q (fun _ => angs o E) (fun q => r' ^ 2 + dist q o ^ 2)
    (fun q => r' * dist q o) (ang o) (dsq I I')
    (fun q hq => mul_pos hr' (dist_pos.mpr (hQo q hq))) (fun _ _ => hU)
    (fun q hq q' hq' hne h => hne (hinj hq hq' (mul_left_cancel₀ hr'.ne' h.2)))
    (fun q hq => by
      rw [← image_sq_eq hE]
      intro x hx
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      exact mem_image₂.mpr ⟨q, hQ hq, p, hEI hp, by rw [dist_comm]⟩)
  have h1 : ∀ q ∈ Q, η * S / 2 ≤ ((tab (r' ^ 2 + dist q o ^ 2) (r' * dist q o) (ang o q)
      (angs o E)).card : ℝ) := fun q hq => by
    rw [← image_sq_eq hE]
    have h : (E.card : ℝ) ≤ 2 * (E.image fun p => dist p q ^ 2).card := by
      exact_mod_cast card_le_dist (hQo q hq) hE
    linarith
  have h2 := card_nsmul_le_sum Q _ _ h1
  have h3 := card_dsq_le hgood
  rw [nsmul_eq_mul, hQc] at h2
  rw [hQc] at key
  linarith
theorem cls_bounds (ho : o ∉ I) (ho' : o ∉ I') (hgood : ((image₂ dist I I').card : ℝ) ≤ K * S)
    (hχ : χ * δ = 2 * K) (hδS : 0 < δ * S) (hr : δ * S ≤ (cls o I r).card)
    (hr' : δ * S ≤ (cls o I' r').card) :
    SB (angs o (cls o I r)) (angs o (cls o I' r')) χ (δ * S) := by
  refine sumset_bounds hδS (by rw [card_angs cls_col]; exact hr)
    (by rw [card_angs cls_col]; exact hr') ?_
  have h := card_sub_le (cls_pos ho hδS hr).ne' (cls_pos ho' hδS hr').ne'
    (cls_col (o := o) (I := I)) (cls_col (o := o) (I := I'))
  have h' := card_le_card (image₂_subset (f := dist)
    (filter_subset (fun p => dist p o = r) I) (filter_subset (fun p => dist p o = r') I'))
  calc ((angs o (cls o I r) - angs o (cls o I' r')).card : ℝ)
      ≤ 2 * ((image₂ dist I I').card : ℝ) := by
        exact_mod_cast h.trans (Nat.mul_le_mul_left 2 h')
    _ ≤ χ * (δ * S) := by rw [← mul_assoc, hχ]; linarith
theorem no_good_pair (hO : Erdos132W.LemmaOShift) (ho : o ∉ I) (ho' : o ∉ I')
    (hc : S ≤ I.card) (hc' : S ≤ I'.card) (hgood : ((image₂ dist I I').card : ℝ) ≤ K * S)
    (hfew : (cols o I).card ≤ M) (hfew' : (cols o I').card ≤ M)
    (hpoor : ∀ r, ((cls o I' r).card : ℝ) ≤ ε * S)
    (hK : 1 ≤ K) (hS : 0 < S) (hδ : 0 < δ) (hMδ : 4 * M * δ ≤ 1) (hε : ε * (100 * K) = 1)
    (hχ : χ * δ = 2 * K)
    (hβ : 50 * (M : ℝ) ^ 4 * bd (χ ^ 12 * (δ * S)) ≤ S) : False := by
  have hδS : 0 < δ * S := mul_pos hδ hS
  have hm : M * (δ * S) ≤ S / 4 := by nlinarith
  have m := retained_mass hfew hδS.le
  have m' := retained_mass hfew' hδS.le
  set R := (cols o I).filter fun r => δ * S ≤ (cls o I r).card
  set R' := (cols o I').filter fun r => δ * S ≤ (cls o I' r).card
  have mem : ∀ r ∈ R, 0 < r ∧ δ * S ≤ (cls o I r).card := fun r hr =>
    ⟨cls_pos ho hδS (mem_filter.mp hr).2, (mem_filter.mp hr).2⟩
  have mem' : ∀ r ∈ R', 0 < r ∧ δ * S ≤ (cls o I' r).card := fun r hr =>
    ⟨cls_pos ho' hδS (mem_filter.mp hr).2, (mem_filter.mp hr).2⟩
  have hR : R.card ≤ M := (card_filter_le _ _).trans hfew
  have hR' : R'.card ≤ M := (card_filter_le _ _).trans hfew'
  have e : ∀ x : ℝ × ℝ, dsq (cls o I x.1) (cls o I' x.2) = tab (x.1 ^ 2 + x.2 ^ 2)
      (x.1 * x.2) 0 (angs o (cls o I x.1) - angs o (cls o I' x.2)) :=
    fun x => dsq_eq cls_col cls_col
  have up : ∀ T ⊆ R ×ˢ R', (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬(x.1 = y.2 ∧ x.2 = y.1)) →
      ∑ x ∈ T, ((dsq (cls o I x.1) (cls o I' x.2)).card : ℝ) ≤ K * S + S / 50 := by
    intro T hT htw
    have hmem : ∀ x ∈ T, x.1 ∈ R ∧ x.2 ∈ R' := fun x hx => mem_product.mp (hT hx)
    simp only [e]
    refine (sum_tables_le hO T (fun x => angs o (cls o I x.1) - angs o (cls o I' x.2))
      (fun x => x.1 ^ 2 + x.2 ^ 2) (fun x => x.1 * x.2) (fun _ => 0) (dsq I I')
      (c := χ ^ 12 * (δ * S))
      (fun x hx => mul_pos (mem _ (hmem x hx).1).1 (mem' _ (hmem x hx).2).1)
      (fun x hx => ?_) (fun x hx y hy hxy h => ?_) (fun x hx => ?_)).trans ?_
    · exact (cls_bounds ho ho' hgood hχ hδS (mem _ (hmem x hx).1).2 (mem' _ (hmem x hx).2).2).2
    · rcases eq_or_swap (mem _ (hmem x hx).1).1 (mem' _ (hmem x hx).2).1
        (mem _ (hmem y hy).1).1 (mem' _ (hmem y hy).2).1 h.1 h.2 with h' | h'
      · exact hxy (Prod.ext h'.1 h'.2)
      · exact htw x hx y hy hxy h'
    · exact (e x).symm.subset.trans (image₂_subset (filter_subset _ _) (filter_subset _ _))
    · have h1 := card_dsq_le hgood
      have h2 : T.card ≤ M * M := (card_le_card hT).trans
        ((card_product _ _).le.trans (Nat.mul_le_mul hR hR'))
      have h3 : (T.card : ℝ) ^ 2 ≤ M ^ 4 := by
        exact_mod_cast (Nat.pow_le_pow_left h2 2).trans_eq (by ring : (M * M) ^ 2 = M ^ 4)
      have h4 := mul_le_mul_of_nonneg_left h3 (bd_nonneg (χ ^ 12 * (δ * S)))
      linarith
  have low : (R'.card : ℝ) * (3 * S / 8) ≤
      ∑ x ∈ R ×ˢ R', ((dsq (cls o I x.1) (cls o I' x.2)).card : ℝ) := by
    rw [sum_product]
    have d1 : ∀ r ∈ R, ∀ r' ∈ R', ((cls o I r).card : ℝ) / 2 ≤
        ((dsq (cls o I r) (cls o I' r')).card : ℝ) := by
      intro r hr r' hr'
      obtain ⟨p', hp'⟩ := card_pos.mp
        (by exact_mod_cast hδS.trans_le (mem' r' hr').2 : 0 < (cls o I' r').card)
      have h1 := card_le_dist (q := p') (fun e : p' = o => ho' (e ▸ (mem_filter.mp hp').1))
        (cls_col (o := o) (I := I) (r := r))
      have h2 := card_le_card (image_subset_image₂_left hp'
        (f := fun p p' => dist p p' ^ 2) (s := cls o I r))
      have h3 : ((cls o I r).card : ℝ) ≤ 2 * (dsq (cls o I r) (cls o I' r')).card := by
        exact_mod_cast h1.trans (Nat.mul_le_mul_left 2 h2)
      linarith
    calc (R'.card : ℝ) * (3 * S / 8)
        ≤ ∑ r ∈ R, (R'.card : ℝ) * (((cls o I r).card : ℝ) / 2) := by
          rw [← mul_sum, ← sum_div]
          exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ _ := sum_le_sum fun r hr => by
          rw [← nsmul_eq_mul]
          exact card_nsmul_le_sum _ _ _ fun r' hr' => d1 r hr r' hr'
  have hr2 : 75 * K * S ≤ R'.card * S := by
    have h := sum_le_card_nsmul R' _ (ε * S) fun r _ => hpoor r
    rw [nsmul_eq_mul] at h
    calc 75 * K * S = (3 * S / 4) * (100 * K) := by ring
      _ ≤ (R'.card * (ε * S)) * (100 * K) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = R'.card * S * (ε * (100 * K)) := by ring
      _ = R'.card * S := by rw [hε, mul_one]
  have h1 := up _ (filter_subset (fun x => x.1 ≤ x.2) _) fun x hx y hy hxy h => by
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    exact hxy (Prod.ext (by linarith [h.1, h.2]) (by linarith [h.1, h.2]))
  have h2 := up _ (filter_subset (fun x => ¬ x.1 ≤ x.2) _) fun x hx y hy _ h =>
    (mem_filter.mp hy).2 (by
      rw [← h.2, ← h.1]
      exact (not_le.mp (mem_filter.mp hx).2).le)
  have h3 := sum_filter_add_sum_filter_not (R ×ˢ R') (fun x => x.1 ≤ x.2) fun x =>
    ((dsq (cls o I x.1) (cls o I' x.2)).card : ℝ)
  have h4 : 1 * S ≤ K * S := mul_le_mul_of_nonneg_right hK hS.le
  linarith
end
theorem scale_core (hO : Erdos132W.LemmaOShift) {ι : Type*} [DecidableEq ι] {B P Q : Finset ι}
    {D : Finset (ι × ι)} {blk : ι → Finset ℂ} {G : ι → ι → Prop} {b : ℝ} (hPB : P ⊆ B)
    (hQB : Q ⊆ B) (ho : ∀ i ∈ B, o ∉ blk i) (hcard : ∀ i ∈ B, S ≤ ((blk i).card : ℝ))
    (hG : ∀ i ∈ B, ∀ j ∈ B, G i j → ((image₂ dist (blk i) (blk j)).card : ℝ) ≤ K * S)
    (hD : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ¬ G i j → (i, j) ∈ D)
    (hP : ∀ i ∈ P, ∃ r, η * S ≤ (cls o (blk i) r).card)
    (hQ : ∀ i ∈ Q, ∀ r, ((cls o (blk i) r).card : ℝ) ≤ ε * S)
    (hbad : 500 * (D.card : ℝ) < b ^ 2) (hb : 100 ≤ b) (hcP : b ≤ 2 * P.card)
    (hcQ : b ≤ 2 * Q.card) (hK : 1 ≤ K) (hM : (1 : ℝ) ≤ M) (hS : 0 < S) (hδ : 0 < δ)
    (hδη : δ ≤ η)
    (hMδ : 4 * M * δ ≤ 1) (hMη : 8 * K < M * η) (hε : ε * (100 * K) = 1) (hχ : χ * δ = 2 * K)
    (hβ : 50 * (M : ℝ) ^ 4 * bd (χ ^ 12 * (δ * S)) ≤ S) : False := by
  classical
  have hδS : 0 < δ * S := mul_pos hδ hS
  have hχ1 : 1 ≤ χ := by
    by_contra h
    nlinarith [not_le.mp h]
  have hηS : δ * S ≤ η * S := mul_le_mul_of_nonneg_right hδη hS.le
  have few : ∀ i ∈ B, ∀ j ∈ P, ∀ l ∈ P, G i j → G j l → (cols o (blk i)).card < M := by
    intro i hi j hj l hl hij hjl
    obtain ⟨r, hr⟩ := hP j hj
    obtain ⟨r', hr'⟩ := hP l hl
    have hb3 := (cls_bounds (ho j (hPB hj)) (ho l (hPB hl)) (hG j (hPB hj) l (hPB hl) hjl)
      hχ hδS (hηS.trans hr) (hηS.trans hr')).1
    refine few_colours hO (ho i hi) cls_col (filter_subset _ _)
      (cls_pos (ho j (hPB hj)) hδS (hηS.trans hr)) (c := χ ^ 12 * (δ * S))
      (hb3.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hχ1 (by norm_num)) hδS.le)) hr
      (hG i hi j (hPB hj) hij) ?_
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (by norm_num : 2 ≤ 4))
      (bd_nonneg (χ ^ 12 * (δ * S)))
    have h2 := mul_lt_mul_of_pos_right hMη hS
    have h3 : 1 * S ≤ K * S := mul_le_mul_of_nonneg_right hK hS.le
    linarith
  have key : ∀ A ⊆ B, ∀ C ⊆ B, 49 / 100 * b ≤ C.card →
      (A.card : ℝ) < (A.filter fun i => ∃ j ∈ C, G i j).card + b / 100 := by
    intro A hA C hC hc
    have h1 := card_lt_of_no_good (A := A.filter fun i => ¬ ∃ j ∈ C, G i j) (C := C)
      (fun i hi j hj hij => hD i (hA (mem_filter.mp hi).1) j (hC hj) hij
        fun hg => (mem_filter.mp hi).2 ⟨j, hj, hg⟩) hbad hb hc
    have h2 : ((A.filter fun i => ∃ j ∈ C, G i j).card : ℝ) +
        (A.filter fun i => ¬ ∃ j ∈ C, G i j).card = A.card := by
      exact_mod_cast card_filter_add_card_filter_not _
    linarith
  have s1 := key P hPB P hPB (by linarith)
  set P' := P.filter fun i => ∃ j ∈ P, G i j
  have s2 := key Q hQB P' ((filter_subset _ _).trans hPB) (by linarith)
  set Q' := Q.filter fun i => ∃ j ∈ P', G i j
  have hQ' : Q' ⊆ B := (filter_subset _ _).trans hQB
  have s3 := key Q' hQ' Q' hQ' (by linarith)
  obtain ⟨i, hi⟩ : (Q'.filter fun i => ∃ j ∈ Q', G i j).Nonempty :=
    card_pos.mp ((Nat.cast_pos (α := ℝ)).mp (by linarith))
  obtain ⟨hi, j, hj, hg⟩ := mem_filter.mp hi
  have fewQ : ∀ i ∈ Q', (cols o (blk i)).card ≤ M := fun i hi => by
    obtain ⟨hiQ, j, hj, hg⟩ := mem_filter.mp hi
    obtain ⟨hjP, l, hl, hg'⟩ := mem_filter.mp hj
    exact (few i (hQB hiQ) j hjP l hl hg hg').le
  have hiQ := hQB (mem_filter.mp hi).1
  have hjQ := (mem_filter.mp hj).1
  exact no_good_pair hO (ho i hiQ) (ho j (hQB hjQ)) (hcard i hiQ) (hcard j (hQB hjQ))
    (hG i hiQ j (hQB hjQ) hg) (fewQ i hi) (fewQ j hj) (hQ j hjQ) hK hS hδ hMδ hε hχ hβ
theorem beta_form {χ c : ℝ} (hc : 0 ≤ c) :
    (χ ^ 12 * c * (χ ^ 12 * c)) ^ ((1 : ℝ) / 3) = χ ^ 8 * c ^ ((2 : ℝ) / 3) := by
  have h : χ ^ 12 * c * (χ ^ 12 * c) = (χ ^ 8) ^ (3 : ℕ) * c ^ (2 : ℕ) := by ring
  rw [h, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (χ ^ 8) 3,
    ← Real.rpow_mul (by positivity), ← Real.rpow_natCast c 2, ← Real.rpow_mul hc]
  norm_num
theorem card_cls_image {w : ℕ → ℂ} {J : Finset ℕ} (hw : Set.InjOn w J) (o : ℂ) (r : ℝ) :
    (cls o (J.image w) r).card = (col o w r J).card := by
  rw [cls, filter_image, card_image_of_injOn (hw.mono (coe_subset.mpr (filter_subset _ _)))]
  rfl
theorem dst_eq (w : ℕ → ℂ) (J J' : Finset ℕ) :
    image₂ dist (J.image w) (J'.image w) = dst w J J' := by
  rw [image₂_image_left, image₂_image_right]
  rfl
theorem dst_comm (w : ℕ → ℂ) (J J' : Finset ℕ) : dst w J J' = dst w J' J :=
  image₂_comm (f := fun a b => dist (w a) (w b)) (g := fun a b => dist (w a) (w b))
    fun _ _ => dist_comm _ _
theorem scale_false (hO : Erdos132W.LemmaOShift) {o : ℂ} {w : ℕ → ℂ} {S b K M : ℕ}
    {ε η δ χ : ℝ} {P Q : Finset ℕ} {D : Finset (ℕ × ℕ)} (ch : Ch w (S * b))
    (pos : ∀ i < S * b, 0 < dist (w i) o) (two : 2 ≤ S) (cP : b ≤ 2 * P.card)
    (cQ : b < 2 * Q.card) (big : 2 * 10 ^ 6 < b) (cD : 1000 * D.card < b ^ 2)
    (hP : ∀ j ∈ P, j ∈ range b ∧ ∃ r, η * S ≤ (col o w r (blk S j)).card)
    (hQ : ∀ j ∈ Q, j ∈ range b ∧ ∀ r, ((col o w r (blk S j)).card : ℝ) < ε * S)
    (hD : ∀ q ∈ range b ×ˢ range b,
      q.1 < q.2 ∧ K * S < (dst w (blk S q.1) (blk S q.2)).card → q ∈ D)
    (hK : 0 < K) (hM : 0 < M) (hη : 0 < η) (hδ : 0 < δ) (hε : ε = 1 / (100 * K))
    (hMη : 8 * K / η < M) (hδη : δ ≤ η) (hMδ : δ ≤ 1 / (4 * M)) (hχ : χ = 2 * K / δ)
    (hβ : 50 * (M : ℝ) ^ 4 * (60 * χ ^ 8 * (δ * S) ^ ((2 : ℝ) / 3) + 40) ≤ S) : False := by
  have lt : ∀ j ∈ range b, ∀ a ∈ blk S j, a < S * b := fun j hj a ha => by
    have h1 := (mem_Ico.mp ha).2
    have h2 : (j + 1) * S ≤ b * S := Nat.mul_le_mul_right S (mem_range.mp hj)
    rw [Nat.mul_comm S b]
    omega
  have inj : ∀ j ∈ range b, Set.InjOn w (blk S j) := fun j hj a ha a' ha' e => by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact (ch.1 _ _ h (lt j hj _ ha')).1.ne (congrArg Complex.re e)
    · exact (ch.1 _ _ h (lt j hj _ ha)).1.ne' (congrArg Complex.re e)
  have hS : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have hDc := card_union_le D (D.image Prod.swap)
  have hDi := card_image_le (s := D) (f := Prod.swap)
  refine scale_core hO (B := range b) (D := D ∪ D.image Prod.swap)
    (blk := fun j => (blk S j).image w) (G := fun i j => (dst w (blk S i) (blk S j)).card ≤ K * S)
    (b := b) (ε := ε) (χ := χ) (o := o) (fun j hj => (hP j hj).1) (fun j hj => (hQ j hj).1)
    ?_ ?_ ?_ ?_ ?_ ?_
    (by exact_mod_cast (by omega : 500 * (D ∪ D.image Prod.swap).card < b ^ 2))
    (by exact_mod_cast (by omega : 100 ≤ b)) (by exact_mod_cast cP) (by exact_mod_cast cQ.le)
    (by exact_mod_cast hK) (by exact_mod_cast hM) hS hδ hδη ?_ ((div_lt_iff₀ hη).mp hMη)
    ?_ ?_ ?_
  · intro i hi ho
    obtain ⟨a, ha, e⟩ := mem_image.mp ho
    have h := pos a (lt i hi a ha)
    rw [e, dist_self] at h
    exact lt_irrefl _ h
  · intro i hi
    rw [card_image_of_injOn (inj i hi), blk, Nat.card_Ico, add_one_mul,
      Nat.add_sub_cancel_left]
  · intro i _ j _ h
    rw [dst_eq]
    exact_mod_cast h
  · intro i hi j hj hne h
    have h' := not_le.mp h
    rcases Nat.lt_or_gt_of_ne hne with hij | hij
    · exact mem_union_left _ (hD (i, j) (mem_product.mpr ⟨hi, hj⟩) ⟨hij, h'⟩)
    · rw [dst_comm] at h'
      exact mem_union_right _ (mem_image.mpr
        ⟨(j, i), hD (j, i) (mem_product.mpr ⟨hj, hi⟩) ⟨hij, h'⟩, rfl⟩)
  · intro i hi
    obtain ⟨hib, r, hr⟩ := hP i hi
    exact ⟨r, by rwa [card_cls_image (inj i hib)]⟩
  · intro i hi r
    rw [card_cls_image (inj i (hQ i hi).1)]
    exact ((hQ i hi).2 r).le
  · rw [le_div_iff₀ (by positivity)] at hMδ
    linarith
  · rw [hε]
    field_simp
  · rw [hχ]
    exact div_mul_cancel₀ _ hδ.ne'
  · rw [bd, beta_form (mul_nonneg hδ.le hS.le), ← mul_assoc]
    exact hβ
theorem p146 : P146 := by
  classical
  exact fun p hK hO o w S b h => scale_false hO h.ch h.pos h.two h.P h.Q h.big h.e3
    (fun _ => mem_filter.mp) (fun _ => mem_filter.mp) (fun _ hq hq' => mem_filter.mpr ⟨hq, hq'⟩)
    hK.K7.2 hK.N.2.1 hK.η.1 hK.δ.1 hK.K8.1 hK.K8.2.2.1 hK.K8.2.2.2.1 hK.K8.2.2.2.2 hK.T.2.2.1
    h.e2
end Erdos132.New.ScaleTwo
end
section
namespace Erdos132.New
open Finset Chain Ranks Curves Matches Motions
theorem centre : P131 := Centre.p131 c14 f3 (l106 c14) (l107 c14) (l112 c14 f3) (l121 c14)
  (l122 c14 mot) mot (l123 PopularSet.p91)
theorem scale : P142 := ScaleOne.p142 f3 (r105 c14) (l106 c14) l108
end Erdos132.New
namespace Erdos132
open Finset New
theorem level_of_layer (hC : ∀ k ρ : ℕ, CircleBound k ρ) (hO : Erdos132W.LemmaOShift)
    (O : OutsideTwo) (k : ℕ) {c : ℕ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ X : Finset ℂ, N ≤ X.card → (∃ Y ⊆ X, X.card < c * (layer Y).card) →
      k ≤ (rare X).card :=
  core Constants.kf Constants.sf Chain.l103 Chain.d5 centre scale ScaleTwo.p146 hC hO O k hc
end Erdos132
end
section
namespace Erdos132
open Finset
theorem labels_of_card {X : Finset ℂ} {k : ℕ} (large : 3+2*k^2≤X.card) :
    k≤(distances X).card := by
  have bound := card_le_labels X
  by_contra lt
  have strict : (distances X).card^2<k^2 := Nat.pow_lt_pow_left (by omega) two_ne_zero
  omega
theorem large_n_two_of (hC : ∀ k ρ : ℕ, CircleBound k ρ) (hO : Erdos132W.LemmaOShift)
    (O : OutsideTwo) (k : ℕ) :
    ∃ N : ℕ, ∀ X : Finset ℂ, N≤X.card → k≤(rare X).card := by
  obtain ⟨c,hc,first⟩ := first_step k
  obtain ⟨M,layerCase⟩ := level_of_layer hC hO O k hc
  refine ⟨M+(3+2*k^2),?_⟩
  intro X large
  by_contra bad
  obtain ⟨i,_,size⟩ := first X (labels_of_card (by omega)) (Nat.lt_of_not_le bad)
  exact bad (layerCase X (by omega) ⟨peel X i,peel_subset X i,size⟩)
end Erdos132
end
section
namespace Erdos132.TwoBridge
open Finset
open scoped Classical
theorem mem_distances {X : Finset ℂ} {d : ℝ} :
    d ∈ distances X ↔ ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ dist a b = d :=
  FirstStep.mem_distances
theorem pos_of_mem_distances {X : Finset ℂ} {d : ℝ} (h : d ∈ distances X) : 0 < d := by
  obtain ⟨a, _, b, _, hab, rfl⟩ := mem_distances.mp h
  exact dist_pos.mpr hab
theorem card_offDiag_filter (X : Finset ℂ) {d : ℝ} (hd : d ≠ 0) :
    (X.offDiag.filter (fun p => dist p.1 p.2 = d)).card = 2 * mult X d :=
  FirstStep.card_offDiag_filter X hd
theorem one_le_mult_of_mem_distances {X : Finset ℂ} {d : ℝ} (h : d ∈ distances X) :
    1 ≤ mult X d := by
  obtain ⟨a, ha, b, hb, hne, hab⟩ := mem_distances.mp h
  have h2 := card_offDiag_filter X (pos_of_mem_distances h).ne'
  have hpos : 0 < (X.offDiag.filter (fun p => dist p.1 p.2 = d)).card :=
    Finset.card_pos.mpr
      ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ha, hb, hne⟩, hab⟩⟩
  omega
noncomputable def toC : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm
theorem dist_toC (a b : EuclideanSpace ℝ (Fin 2)) : dist (toC a) (toC b) = dist a b :=
  toC.dist_map a b
noncomputable def toComplex (A : Finset (EuclideanSpace ℝ (Fin 2))) : Finset ℂ :=
  A.map toC.toEquiv.toEmbedding
theorem card_toComplex (A : Finset (EuclideanSpace ℝ (Fin 2))) : (toComplex A).card = A.card :=
  Finset.card_map _
theorem mem_toComplex {A : Finset (EuclideanSpace ℝ (Fin 2))} {z : ℂ} :
    z ∈ toComplex A ↔ ∃ a ∈ A, toC a = z := by
  unfold toComplex
  rw [Finset.mem_map]
  rfl
theorem exists_eq_toComplex (X : Finset ℂ) :
    ∃ A : Finset (EuclideanSpace ℝ (Fin 2)), toComplex A = X := by
  refine ⟨X.map toC.symm.toEquiv.toEmbedding, ?_⟩
  ext z
  rw [mem_toComplex]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    show toC (toC.symm x) ∈ X
    rw [toC.apply_symm_apply]
    exact hx
  · intro hz
    exact ⟨toC.symm z, Finset.mem_map.mpr ⟨z, hz, rfl⟩, toC.apply_symm_apply z⟩
theorem card_ordered_toComplex (A : Finset (EuclideanSpace ℝ (Fin 2))) (d : ℝ)
    (S : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    (hS : ∀ p, p ∈ S ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2 ∧ dist p.1 p.2 = d) :
    S.card = ((toComplex A).offDiag.filter (fun p => dist p.1 p.2 = d)).card := by
  apply Finset.card_bij (fun p _ => (toC p.1, toC p.2))
  · intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := (hS p).mp hp
    simp only [Finset.mem_filter, Finset.mem_offDiag]
    exact ⟨⟨mem_toComplex.mpr ⟨_, h1, rfl⟩, mem_toComplex.mpr ⟨_, h2, rfl⟩,
      fun h => h3 (toC.injective h)⟩, by rw [dist_toC]; exact h4⟩
  · intro p _ q _ h
    exact Prod.ext (toC.injective (Prod.mk.inj h).1) (toC.injective (Prod.mk.inj h).2)
  · rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter, Finset.mem_offDiag] at hxy
    obtain ⟨⟨hx, hy, hne⟩, hd⟩ := hxy
    obtain ⟨a, ha, rfl⟩ := mem_toComplex.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_toComplex.mp hy
    exact ⟨(a, b), (hS _).mpr ⟨ha, hb, fun h => hne (by rw [show a = b from h]),
      by rw [← dist_toC]; exact hd⟩, rfl⟩
theorem pairMultiplicity_eq_mult (A : Finset (EuclideanSpace ℝ (Fin 2))) {d : ℝ} (hd : d ≠ 0) :
    OMA.S_erdos_132.pairMultiplicity A d = mult (toComplex A) d := by
  unfold OMA.S_erdos_132.pairMultiplicity
  apply Nat.div_eq_of_eq_mul_right (by norm_num : 0 < 2)
  rw [← card_offDiag_filter _ hd]
  apply card_ordered_toComplex
  intro p
  simp only [Finset.mem_filter, Finset.mem_offDiag, and_assoc]
theorem mem_rareDistances_iff (A : Finset (EuclideanSpace ℝ (Fin 2))) (d : ℝ) :
    d ∈ OMA.S_erdos_132.rareDistances A ↔
      d ∈ distances (toComplex A) ∧ mult (toComplex A) d ≤ (toComplex A).card := by
  unfold OMA.S_erdos_132.rareDistances
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_offDiag]
  rw [card_toComplex]
  constructor
  · rintro ⟨⟨p, ⟨h1, h2, h3⟩, rfl⟩, _, hle⟩
    have hd0 : dist p.1 p.2 ≠ 0 := fun h => h3 (dist_eq_zero.mp h)
    rw [pairMultiplicity_eq_mult A hd0] at hle
    refine ⟨mem_distances.mpr ⟨toC p.1, mem_toComplex.mpr ⟨_, h1, rfl⟩, toC p.2,
      mem_toComplex.mpr ⟨_, h2, rfl⟩, fun h => h3 (toC.injective h), dist_toC _ _⟩, hle⟩
  · rintro ⟨hd, hle⟩
    have hd0 : d ≠ 0 := (pos_of_mem_distances hd).ne'
    obtain ⟨x, hx, y, hy, hxy, hdist⟩ := mem_distances.mp hd
    obtain ⟨a, ha, rfl⟩ := mem_toComplex.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_toComplex.mp hy
    rw [pairMultiplicity_eq_mult A hd0]
    exact ⟨⟨(a, b), ⟨ha, hb, fun h => hxy (by rw [show a = b from h])⟩,
      by rw [← dist_toC]; exact hdist⟩,
      one_le_mult_of_mem_distances hd, hle⟩
theorem rare_toComplex (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    rare (toComplex A) = OMA.S_erdos_132.rareDistances A := by
  ext d
  rw [mem_rareDistances_iff]
  unfold rare
  rw [Finset.mem_filter]
theorem level_statement_iff (k N : ℕ) :
    (∀ X : Finset ℂ, N ≤ X.card → k ≤ (rare X).card) ↔
      (∀ A : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ A.card →
        k ≤ (OMA.S_erdos_132.rareDistances A).card) := by
  constructor
  · intro h A hA
    rw [← rare_toComplex]
    exact h (toComplex A) (by rw [card_toComplex]; exact hA)
  · intro h X hX
    obtain ⟨A, rfl⟩ := exists_eq_toComplex X
    rw [rare_toComplex]
    exact h A (by rw [← card_toComplex]; exact hX)
theorem lemmaO_shift : Erdos132W.LemmaOShift := by
  intro inst a b ha hab U V φ φ'
  exact @LemmaO.lemmaO_shift inst a b ha hab U V φ φ'
theorem large_n_two (hC : ∀ k ρ : ℕ, Erdos132.CircleBound k ρ) (O : Erdos132.OutsideTwo)
    (k : ℕ) : ∃ N : ℕ, ∀ X : Finset ℂ, N ≤ X.card → k ≤ (rare X).card :=
  Erdos132.large_n_two_of hC lemmaO_shift O k
theorem level_target_two (hC : ∀ k ρ : ℕ, Erdos132.CircleBound k ρ) (O : Erdos132.OutsideTwo)
    (k : ℕ) :
    ∃ N : ℕ, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ A.card →
      k ≤ (OMA.S_erdos_132.rareDistances A).card := by
  obtain ⟨N, h⟩ := large_n_two hC O k
  exact ⟨N, (level_statement_iff k N).mp h⟩
theorem circleBound (k ρ : ℕ) : Erdos132.CircleBound k ρ := by
  intro X hn hρ o r hr
  refine LemmaO.circle_bound_complex_unfolded k ρ X (rare X) hρ ?_ hn o r hr
  intro p hp q hq hpq hnot
  have hd : dist p q ∈ distances X := mem_distances.mpr ⟨p, hp, q, hq, hpq, rfl⟩
  have hgt : X.card < mult X (dist p q) := by
    by_contra hle
    apply hnot
    unfold rare
    exact Finset.mem_filter.mpr ⟨hd, not_lt.mp hle⟩
  have h2 := card_offDiag_filter X (d := dist p q) (dist_pos.mpr hpq).ne'
  have h3 : 2 * X.card < 2 * mult X (dist p q) := by omega
  exact lt_of_lt_of_eq h3 (by convert h2.symm)
theorem level_target_curves (O : Erdos132.OutsideTwo) (k : ℕ) :
    ∃ N : ℕ, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ A.card →
      k ≤ (OMA.S_erdos_132.rareDistances A).card :=
  level_target_two circleBound O k
end Erdos132.TwoBridge
end
section
namespace Erdos132
theorem twoCirclesBound : TwoCirclesBound (96 ^ 3) := by
  intro o₁ o₂ r₁ r₂ hne _ _ A B hA hB _ hcard
  exact E41.two_circles_pow_inst _ A B o₁ o₂ r₁ r₂ hne hcard
    (fun z hz => hA (Finset.mem_coe.mpr hz)) (fun z hz => hB (Finset.mem_coe.mpr hz))
theorem conicBound : ConicBound (16 * 758 ^ 3) := E43.conic_bound
theorem outsideTwo : OutsideTwo :=
  ⟨⟨16 * 758 ^ 3, by norm_num, conicBound⟩, 96 ^ 3, by norm_num, twoCirclesBound⟩
end Erdos132
end
section
namespace Erdos132.TwoBridge
end Erdos132.TwoBridge
end
section
namespace Erdos132.TwoBridge
theorem desk_step_H2_curves (O : Erdos132.OutsideTwo) : OMA.R_erdos_132_R1.H2 := by
  intro k
  obtain ⟨N, hN⟩ := level_target_curves O k
  exact ⟨N, fun A hA _ => hN A hA⟩
theorem desk_step_H2 : OMA.R_erdos_132_R1.H2 :=
  desk_step_H2_curves Erdos132.outsideTwo
end Erdos132.TwoBridge
end
theorem OMA.rootSolution_erdos_132_R1_H2 : OMA.R_erdos_132_R1.H2 := Erdos132.TwoBridge.desk_step_H2

theorem oma_step_erdos_132_R1_H2_R1_H2 : OMA.R_erdos_132_R1_H2_R1.H2 :=
  by
  intro k
  obtain ⟨N, hN⟩ := OMA.rootSolution_erdos_132_R1_H2 k
  exact ⟨N, fun A h1 h2 _ _ => hN A h1 h2⟩

/-- `H2` is the accepted `erdos-132.R1.H2.R1.H2` (the residual large-configuration bound `k ≤ #rareDistances A`)
with one extra hypothesis, which is unused; this reduction's own `main` feeds the parent's hypotheses straight
into `H2`, so the hypothesis terms are interchangeable. -/
theorem vendoredParent_erdos_132_R1_H2_R1_H2_R2_H2 : OMA.R_erdos_132_R1_H2_R1_H2_R2.H2 := by
  intro k
  obtain ⟨N, hN⟩ := oma_step_erdos_132_R1_H2_R1_H2 k
  exact ⟨N, fun A large few nongrid dense _ => hN A large few nongrid dense⟩

/-- The merged parent proof already establishes the residual case before the
incidence split is introduced.  Reuse its witness and ignore the split hypotheses. -/
theorem OMA.solution : OMA.R_erdos_132_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro k
  obtain ⟨N, hN⟩ := vendoredParent_erdos_132_R1_H2_R1_H2_R2_H2 k
  refine ⟨N, ?_⟩
  intro A large few nongrid dense noncircle D g E B U Q total narrow each most
  exact hN A large few nongrid dense noncircle
