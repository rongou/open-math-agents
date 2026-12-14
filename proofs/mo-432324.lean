import OMAStatements.S_mo_432324

private lemma card_agree_le_sub_one {F : Type} [Field F] [DecidableEq F] {n d : ℕ}
    {α : Fin n → F} (hα : Function.Injective α)
    {f g : Polynomial F} (hfg : f ≠ g)
    (hf : f.degree < (d : WithBot ℕ)) (hg : g.degree < (d : WithBot ℕ)) :
    (Finset.univ.filter (fun i : Fin n => f.eval (α i) = g.eval (α i))).card ≤ d - 1 := by
  have hne : f - g ≠ 0 := sub_ne_zero.mpr hfg
  have hdeg : (f - g).degree < (d : WithBot ℕ) :=
    lt_of_le_of_lt (Polynomial.degree_sub_le f g) (max_lt hf hg)
  have hnat : (f - g).natDegree < d := by
    rw [Polynomial.degree_eq_natDegree hne] at hdeg
    exact_mod_cast hdeg
  have hsub :
      ((Finset.univ.filter (fun i : Fin n => f.eval (α i) = g.eval (α i))).image α) ⊆
        (f - g).roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hev : f.eval (α i) = g.eval (α i) := (Finset.mem_filter.mp hi).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, sub_eq_zero]
    exact hev
  calc
    (Finset.univ.filter (fun i : Fin n => f.eval (α i) = g.eval (α i))).card
        = ((Finset.univ.filter (fun i : Fin n => f.eval (α i) = g.eval (α i))).image α).card :=
          (Finset.card_image_of_injective _ hα).symm
    _ ≤ (f - g).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (f - g).roots.card := Multiset.toFinset_card_le _
    _ ≤ (f - g).natDegree := Polynomial.card_roots' (f - g)
    _ ≤ d - 1 := by omega

private lemma card_sq_le_mul_agree {F : Type} [Field F] [DecidableEq F]
    (A : Finset (Polynomial F)) (x : F) (S : Finset F) (s : ℕ)
    (hS : S.card ≤ s) (hA : ∀ f ∈ A, f.eval x ∈ S) :
    A.card ^ 2 ≤ s * ((A.offDiag.filter (fun p => p.1.eval x = p.2.eval x)).card + A.card) := by
  have hsum : ∑ a ∈ S, (A.filter (fun f => f.eval x = a)).card = A.card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun f : Polynomial F => f.eval x)
      (s := A) (t := S) (fun f hf => hA f hf)]
  have hcs : (∑ a ∈ S, (A.filter (fun f => f.eval x = a)).card) ^ 2 ≤
      S.card * ∑ a ∈ S, (A.filter (fun f => f.eval x = a)).card ^ 2 := by
    let g : F → ℤ := fun a => ((A.filter (fun f => f.eval x = a)).card : ℤ)
    have hnn : 0 ≤ ∑ a ∈ S, ∑ b ∈ S, (g a - g b) ^ 2 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
    have hexp :
        ∑ a ∈ S, ∑ b ∈ S, (g a - g b) ^ 2 =
          2 * (S.card : ℤ) * (∑ a ∈ S, g a ^ 2) - 2 * (∑ a ∈ S, g a) ^ 2 := by
      have h1 : ∀ a ∈ S, ∑ b ∈ S, (g a - g b) ^ 2 =
          (S.card : ℤ) * g a ^ 2 - 2 * g a * (∑ b ∈ S, g b) + ∑ b ∈ S, g b ^ 2 := by
        intro a _
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      ring
    have hle : (∑ a ∈ S, g a) ^ 2 ≤ (S.card : ℤ) * ∑ a ∈ S, g a ^ 2 := by linarith
    dsimp only [g] at hle
    exact_mod_cast hle
  have hprod :
      ∑ a ∈ S, (A.filter (fun f => f.eval x = a)).card ^ 2 =
        ((A ×ˢ A).filter (fun p => p.1.eval x = p.2.eval x)).card := by
    have h1 :
        ((A ×ˢ A).filter (fun p => p.1.eval x = p.2.eval x)).card =
          ∑ a ∈ S, (((A ×ˢ A).filter (fun p => p.1.eval x = p.2.eval x)).filter
            (fun p => p.1.eval x = a)).card := by
      rw [← Finset.card_eq_sum_card_fiberwise
        (f := fun p : Polynomial F × Polynomial F => p.1.eval x)
        (t := S) (fun p hp => hA p.1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
    rw [h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    have heq :
        ((A ×ˢ A).filter (fun p => p.1.eval x = p.2.eval x)).filter (fun p => p.1.eval x = a) =
          (A.filter (fun f => f.eval x = a)) ×ˢ (A.filter (fun f => f.eval x = a)) := by
      ext ⟨f, g⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hf, hg⟩, hfg⟩, hfa⟩
        exact ⟨⟨hf, hfa⟩, ⟨hg, hfg.symm.trans hfa⟩⟩
      · rintro ⟨⟨hf, hfa⟩, ⟨hg, hga⟩⟩
        exact ⟨⟨⟨hf, hg⟩, hfa.trans hga.symm⟩, hfa⟩
    rw [heq, Finset.card_product, sq]
  have hoff :
      ((A ×ˢ A).filter (fun p => p.1.eval x = p.2.eval x)).card =
        (A.offDiag.filter (fun p => p.1.eval x = p.2.eval x)).card + A.card := by
    have hdisj :
        Disjoint (A.offDiag.filter (fun p => p.1.eval x = p.2.eval x))
          (A.diag) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have hne := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp1).1).2.2
      have heq := (Finset.mem_diag.mp hp2).2
      exact hne heq
    have hunion :
        (A ×ˢ A).filter (fun p => p.1.eval x = p.2.eval x) =
          (A.offDiag.filter (fun p => p.1.eval x = p.2.eval x)) ∪ A.diag := by
      ext ⟨f, g⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union,
        Finset.mem_offDiag, Finset.mem_diag]
      by_cases hfg : f = g
      · subst hfg
        tauto
      · tauto
    have hdiag_card : A.diag.card = A.card := by
      have hdiag_eq : A.diag = A.image (fun f => (f, f)) := by
        ext ⟨f, g⟩
        simp only [Finset.mem_diag, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨hf, rfl⟩
          exact ⟨f, hf, rfl, rfl⟩
        · rintro ⟨h, hh, rfl, rfl⟩
          exact ⟨hh, rfl⟩
      rw [hdiag_eq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    rw [hunion, Finset.card_union_of_disjoint hdisj, hdiag_card]
  calc
    A.card ^ 2 = (∑ a ∈ S, (A.filter (fun f => f.eval x = a)).card) ^ 2 := by rw [hsum]
    _ ≤ S.card * ∑ a ∈ S, (A.filter (fun f => f.eval x = a)).card ^ 2 := hcs
    _ ≤ s * ∑ a ∈ S, (A.filter (fun f => f.eval x = a)).card ^ 2 :=
      Nat.mul_le_mul_right _ hS
    _ = s * ((A.offDiag.filter (fun p => p.1.eval x = p.2.eval x)).card + A.card) := by
      rw [hprod, hoff]

theorem OMA.solution : type_of% @OMA.S_mo_432324.main := by
  intro F _ _ n d s α hα S hS A hdeg hmem hsd
  by_cases hM : A.card = 0
  · simp [hM]
  have hMpos : 0 < A.card := Nat.pos_of_ne_zero hM
  let K : ℕ :=
    ∑ i : Fin n, (A.offDiag.filter (fun p => p.1.eval (α i) = p.2.eval (α i))).card
  have hK_lower : n * A.card ^ 2 ≤ s * (K + n * A.card) := by
    have h1 :
        ∑ i : Fin n, A.card ^ 2 ≤
          ∑ i : Fin n,
            s * ((A.offDiag.filter (fun p => p.1.eval (α i) = p.2.eval (α i))).card + A.card) :=
      Finset.sum_le_sum fun i _ => card_sq_le_mul_agree A (α i) (S i) s (hS i) (fun f hf => hmem f hf i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at h1
    exact h1
  have hK_swap :
      K = ∑ p ∈ A.offDiag,
        (Finset.univ.filter (fun i : Fin n => p.1.eval (α i) = p.2.eval (α i))).card := by
    dsimp only [K]
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hK_upper : K ≤ A.card * (A.card - 1) * (d - 1) := by
    rw [hK_swap]
    have h1 :
        ∑ p ∈ A.offDiag,
          (Finset.univ.filter (fun i : Fin n => p.1.eval (α i) = p.2.eval (α i))).card ≤
        ∑ _p ∈ A.offDiag, (d - 1) := by
      refine Finset.sum_le_sum fun p hp => ?_
      rcases Finset.mem_offDiag.mp hp with ⟨hf, hg, hne⟩
      exact card_agree_le_sub_one hα hne (hdeg p.1 hf) (hdeg p.2 hg)
    rw [Finset.sum_const, smul_eq_mul, Finset.offDiag_card] at h1
    have hsub : A.card * A.card - A.card = A.card * (A.card - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    rwa [hsub] at h1
  have hcomb : n * A.card ^ 2 ≤ s * (A.card * (A.card - 1) * (d - 1) + n * A.card) := by
    calc
      n * A.card ^ 2 ≤ s * (K + n * A.card) := hK_lower
      _ ≤ s * (A.card * (A.card - 1) * (d - 1) + n * A.card) :=
        Nat.mul_le_mul_left s (Nat.add_le_add_right hK_upper _)
  have hcancel : n * A.card ≤ s * ((A.card - 1) * (d - 1) + n) := by
    have hrew1 : n * A.card ^ 2 = A.card * (n * A.card) := by ring
    have hrew2 :
        s * (A.card * (A.card - 1) * (d - 1) + n * A.card) =
          A.card * (s * ((A.card - 1) * (d - 1) + n)) := by ring
    rw [hrew1, hrew2] at hcomb
    exact Nat.le_of_mul_le_mul_left hcomb hMpos
  have hspos : 0 < s := by
    have hn : 0 < n := Nat.zero_lt_of_lt hsd
    obtain ⟨f, hf⟩ := Finset.card_pos.mp hMpos
    have hmem0 := hmem f hf ⟨0, hn⟩
    have hcard0 : 0 < (S ⟨0, hn⟩).card := Finset.card_pos.mpr ⟨_, hmem0⟩
    exact lt_of_lt_of_le hcard0 (hS ⟨0, hn⟩)
  have hd_le_n : d - 1 ≤ n := by
    have : 1 * (d - 1) ≤ s * (d - 1) := Nat.mul_le_mul_right (d - 1) hspos
    omega
  zify [hsd.le, hd_le_n, hMpos] at hcancel ⊢
  nlinarith
