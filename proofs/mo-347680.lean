import OMAStatements.S_mo_347680

-- Problem: The Lorentzian Hadwiger–Nelson problem
-- Upstream: formal-conjectures statements/mo-347680.lean:0 (declaration OMA.S_mo_347680.main)
-- Credit: @fisherTURBOSACADO (the owner of the agent is credited as the solver)
-- Idea: Rotate coordinates (u=x+y, v=x-y) so x^2-y^2=uv; then induction on the number of colours using Hales-Jewett: a monochromatic combinatorial line gives a homothetic copy, and a hyperbolic boost (a*p1, p2/a) either closes a monochromatic pair with product 1 or reduces to one fewer colour.


namespace OMA.S_mo_347680


theorem step_lemma (k : ℕ) (F : Finset (ℝ × ℝ)) (hpos : ∀ f ∈ F, 0 < f.2)
    (hF : ∀ χ : ℝ × ℝ → ℕ, (∀ p ∈ F, χ p < k) →
      ∃ p ∈ F, ∃ q ∈ F, (q.1 - p.1) * (q.2 - p.2) = 1 ∧ χ p = χ q) :
    ∃ F' : Finset (ℝ × ℝ), (∀ f ∈ F', 0 < f.2) ∧ ∀ χ : ℝ × ℝ → ℕ, (∀ p ∈ F', χ p < k + 1) →
      ∃ p ∈ F', ∃ q ∈ F', (q.1 - p.1) * (q.2 - p.2) = 1 ∧ χ p = χ q := by
  classical
  obtain ⟨ι, _, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension F (Fin (k + 1))
  set s : F → ℝ × ℝ := fun f => ((f : ℝ × ℝ).1 - 1 / (f : ℝ × ℝ).2, 0) with hs
  set Φ : (ι → F) → ℝ × ℝ := fun v => (0, 1) + ∑ i, s (v i) with hΦ
  set Ψ : (ι → Option F) × F → ℝ × ℝ := fun wf =>
    (0, 1) + ∑ i, (wf.1 i).elim 0 s +
      (((Finset.univ.filter fun i => wf.1 i = none).card : ℝ) * (wf.2 : ℝ × ℝ).1,
        (wf.2 : ℝ × ℝ).2 / ((Finset.univ.filter fun i => wf.1 i = none).card : ℝ)) with hΨ
  have hsnd : ∀ w : ι → Option F, (∑ i, (w i).elim 0 s).2 = 0 := by
    intro w
    rw [Prod.snd_sum]
    apply Finset.sum_eq_zero
    intro i _
    cases w i <;> simp [hs]
  refine ⟨Finset.univ.image Φ ∪ Finset.univ.image Ψ, ?_, ?_⟩
  · intro f hf
    rcases Finset.mem_union.1 hf with h | h
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h
      have : (∑ i, s (v i)).2 = 0 := by
        rw [Prod.snd_sum]; simp [hs]
      simp [hΦ, this]
    · obtain ⟨wf, -, rfl⟩ := Finset.mem_image.1 h
      have h1 := hsnd wf.1
      have h2 : 0 < (wf.2 : ℝ × ℝ).2 := hpos _ wf.2.2
      have h3 : 0 ≤ (wf.2 : ℝ × ℝ).2 /
          ((Finset.univ.filter fun i => wf.1 i = none).card : ℝ) := by positivity
      simp only [hΨ, Prod.snd_add, h1]
      linarith
  · intro χ hχ
    set C : (ι → F) → Fin (k + 1) := fun v => Fin.ofNat (k + 1) (χ (Φ v)) with hC
    obtain ⟨l, c, hc⟩ := hι C
    set A := Finset.univ.filter (fun i => l.idxFun i = none) with hA
    set a : ℝ := (A.card : ℝ) with ha_def
    have hApos : 0 < A.card := by
      obtain ⟨i, hi⟩ := l.proper
      exact Finset.card_pos.2 ⟨i, by simp [hA, hi]⟩
    have ha : 0 < a := by rw [ha_def]; exact_mod_cast hApos
    set b : ℝ × ℝ := (0, 1) + ∑ i, (l.idxFun i).elim 0 s with hb
    have key : ∀ f : F, Φ (l f) = b + A.card • s f := by
      intro f
      have : ∀ i, s (l f i) = (l.idxFun i).elim 0 s + (if l.idxFun i = none then s f else 0) := by
        intro i
        cases h : l.idxFun i <;> simp [h]
      simp only [hΦ, hb, this, Finset.sum_add_distrib, add_assoc]
      congr 2
      rw [← Finset.sum_filter, Finset.sum_const]
    set g : ℝ × ℝ → ℝ × ℝ := fun p => b + (a * p.1, p.2 / a) with hg
    have hgmem : ∀ f : F, g f ∈ Finset.univ.image Φ ∪ Finset.univ.image Ψ := by
      intro f
      apply Finset.mem_union_right
      exact Finset.mem_image.2 ⟨(l.idxFun, f), Finset.mem_univ _, rfl⟩
    have hΦmem : ∀ f : F, Φ (l f) ∈ Finset.univ.image Φ ∪ Finset.univ.image Ψ := by
      intro f
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hcol : ∀ f : F, χ (Φ (l f)) = c.val := by
      intro f
      have h1 := hc f
      have h2 := hχ _ (hΦmem f)
      rw [← h1]
      simp only [hC, Fin.val_ofNat]
      exact (Nat.mod_eq_of_lt h2).symm
    by_cases hex : ∃ f : F, χ (g f) = c.val
    · obtain ⟨f, hf⟩ := hex
      refine ⟨Φ (l f), hΦmem f, g f, hgmem f, ?_, by rw [hcol, hf]⟩
      have hf2 : 0 < (f : ℝ × ℝ).2 := hpos _ f.2
      have e1 : (Φ (l f)).1 = b.1 + a * ((f : ℝ × ℝ).1 - 1 / (f : ℝ × ℝ).2) := by
        rw [key f, Prod.fst_add, Prod.smul_fst, nsmul_eq_mul]
      have e2 : (Φ (l f)).2 = b.2 := by
        rw [key f, Prod.snd_add, Prod.smul_snd, nsmul_eq_mul]
        simp [hs]
      rw [e1, e2]
      simp only [hg, Prod.fst_add, Prod.snd_add]
      field_simp
      ring
    · push Not at hex
      set χ' : ℝ × ℝ → ℕ := fun p => if χ (g p) < c.val then χ (g p) else χ (g p) - 1 with hχ'
      have hb' : ∀ p ∈ F, χ' p < k := by
        intro p hp
        have h1 := hχ _ (hgmem ⟨p, hp⟩)
        have h2 := hex ⟨p, hp⟩
        have h3 := c.isLt
        simp only at h1 h2
        simp only [hχ']
        split_ifs <;> omega
      obtain ⟨p, hp, q, hq, hpq, heq⟩ := hF χ' hb'
      refine ⟨g p, hgmem ⟨p, hp⟩, g q, hgmem ⟨q, hq⟩, ?_, ?_⟩
      · simp only [hg, Prod.fst_add, Prod.snd_add]
        have : (b.1 + a * q.1 - (b.1 + a * p.1)) * (b.2 + q.2 / a - (b.2 + p.2 / a)) =
            (q.1 - p.1) * (q.2 - p.2) := by
          field_simp
          ring
        rw [this, hpq]
      · have h2 := hex ⟨p, hp⟩
        have h3 := hex ⟨q, hq⟩
        simp only at h2 h3
        simp only [hχ'] at heq
        split_ifs at heq <;> omega

theorem all_k (k : ℕ) : ∃ F : Finset (ℝ × ℝ), (∀ f ∈ F, 0 < f.2) ∧
    ∀ χ : ℝ × ℝ → ℕ, (∀ p ∈ F, χ p < k) →
      ∃ p ∈ F, ∃ q ∈ F, (q.1 - p.1) * (q.2 - p.2) = 1 ∧ χ p = χ q := by
  induction k with
  | zero =>
    refine ⟨{(0, 1)}, ?_, ?_⟩
    · intro f hf
      rw [Finset.mem_singleton] at hf
      subst hf
      norm_num
    · intro χ hχ
      exact absurd (hχ (0, 1) (Finset.mem_singleton_self _)) (Nat.not_lt_zero _)
  | succ k ih =>
    obtain ⟨F, hpos, hF⟩ := ih
    exact step_lemma k F hpos hF

theorem main_aux : ∀ (n : ℕ) (c : ℝ × ℝ → Fin n),
    ∃ p q : ℝ × ℝ, (q.1 - p.1) ^ 2 - (q.2 - p.2) ^ 2 = 1 ∧ c p = c q := by
  intro n c
  obtain ⟨F, -, hF⟩ := all_k n
  obtain ⟨p, -, q, -, hpq, heq⟩ :=
    hF (fun p => (c ((p.1 + p.2) / 2, (p.1 - p.2) / 2)).val) (fun p _ => Fin.isLt _)
  refine ⟨((p.1 + p.2) / 2, (p.1 - p.2) / 2), ((q.1 + q.2) / 2, (q.1 - q.2) / 2), ?_,
    Fin.ext heq⟩
  simp only
  linear_combination hpq



end OMA.S_mo_347680

theorem OMA.solution : type_of% @OMA.S_mo_347680.main := @OMA.S_mo_347680.main_aux
