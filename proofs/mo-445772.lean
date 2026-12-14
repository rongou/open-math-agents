import OMAStatements.S_mo_445772
import Mathlib

-- Problem: mo-445772
-- Upstream: https://mathoverflow.net/questions/445772
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_445772.main := by
  have swp : ∀ (s : Finset ℤ) (h : ℤ × ℤ → ℂ),
      ∑ p ∈ s ×ˢ s, h p.swap = ∑ p ∈ s ×ˢ s, h p := fun s h =>
    Finset.sum_equiv (Equiv.prodComm ℤ ℤ) (fun p => by simp [Finset.mem_product, and_comm])
      (fun p _ => rfl)
  have key1 : ∀ (X Y : ℤ → ℤ → ℂ) (m : ℕ), (∀ i j : ℤ, (m : ℤ) < |i - j| → X i j = 0) →
      ∀ (D1 D2 : ℤ → ℂ) (k : ℤ),
      (∑ᶠ p : ℤ × ℤ, if p.1 ≤ k ∧ k < p.2 then
          X p.1 p.2 * Y p.2 p.1 - Y p.1 p.2 * X p.2 p.1 else 0) -
        (∑ᶠ p : ℤ × ℤ, if p.1 ≤ k - 1 ∧ k - 1 < p.2 then
          X p.1 p.2 * Y p.2 p.1 - Y p.1 p.2 * X p.2 p.1 else 0) =
      ∑ᶠ j : ℤ, ((if k = j then D1 k else X k j) * (if j = k then D2 j else Y j k) -
        (if k = j then D2 k else Y k j) * (if j = k then D1 j else X j k)) := by
    intro X Y m hm D1 D2 k
    have band : ∀ i j : ℤ, ((m : ℤ) < i - j ∨ (m : ℤ) < j - i) → X i j = 0 :=
      fun i j h => hm i j (by rw [lt_abs]; omega)
    obtain ⟨s, hs⟩ : ∃ s : Finset ℤ, s = Finset.Icc (k - m - 1) (k + m + 1) := ⟨_, rfl⟩
    have hks : k ∈ s := by rw [hs, Finset.mem_Icc]; omega
    rw [finsum_eq_sum_of_support_subset (s := s ×ˢ s),
      finsum_eq_sum_of_support_subset (s := s ×ˢ s),
      finsum_eq_sum_of_support_subset (s := s)]
    · have hpt : ∀ p : ℤ × ℤ, ((if p.1 ≤ k ∧ k < p.2 then
            X p.1 p.2 * Y p.2 p.1 - Y p.1 p.2 * X p.2 p.1 else 0) -
          (if p.1 ≤ k - 1 ∧ k - 1 < p.2 then
            X p.1 p.2 * Y p.2 p.1 - Y p.1 p.2 * X p.2 p.1 else 0)) =
          (if p.1 = k then X p.1 p.2 * Y p.2 p.1 - Y p.1 p.2 * X p.2 p.1 else 0) +
          ((if p.2 = k ∧ p.1 < k then X p.2 p.1 * Y p.1 p.2 - Y p.2 p.1 * X p.1 p.2 else 0) -
            (if p.1 = k ∧ p.2 < k then X p.1 p.2 * Y p.2 p.1 - Y p.1 p.2 * X p.2 p.1 else 0)) := by
        rintro ⟨a, b⟩
        dsimp only
        split_ifs <;> first | ring1 | omega | ((obtain rfl : b = a := by omega); ring1)
      have hsw : ∑ p ∈ s ×ˢ s,
          (if p.2 = k ∧ p.1 < k then X p.2 p.1 * Y p.1 p.2 - Y p.2 p.1 * X p.1 p.2 else 0) =
          ∑ p ∈ s ×ˢ s,
          (if p.1 = k ∧ p.2 < k then X p.1 p.2 * Y p.2 p.1 - Y p.1 p.2 * X p.2 p.1 else 0) :=
        swp s (fun q => if q.1 = k ∧ q.2 < k then
          X q.1 q.2 * Y q.2 q.1 - Y q.1 q.2 * X q.2 q.1 else 0)
      have hrow : ∑ p ∈ s ×ˢ s,
          (if p.1 = k then X p.1 p.2 * Y p.2 p.1 - Y p.1 p.2 * X p.2 p.1 else 0) =
          ∑ j ∈ s, (X k j * Y j k - Y k j * X j k) := by
        rw [Finset.sum_product, Finset.sum_eq_single k]
        · apply Finset.sum_congr rfl
          intro j _
          dsimp only
          rw [if_pos rfl]
        · intro a _ ha
          apply Finset.sum_eq_zero
          intro b _
          dsimp only
          rw [if_neg ha]
        · intro hk
          exact absurd hks hk
      have hM : ∑ j ∈ s, ((if k = j then D1 k else X k j) * (if j = k then D2 j else Y j k) -
          (if k = j then D2 k else Y k j) * (if j = k then D1 j else X j k)) =
          ∑ j ∈ s, (X k j * Y j k - Y k j * X j k) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : k = j
        · subst h
          simp only [↓reduceIte]
          ring
        · simp only [if_neg h, if_neg (Ne.symm h)]
      rw [hM, ← hrow, ← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun p _ => hpt p),
        Finset.sum_add_distrib, Finset.sum_sub_distrib, hsw, sub_self, add_zero]
    all_goals rw [Function.support_subset_iff']
    all_goals first
      | (rintro ⟨a, b⟩ hp
         simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, hs, Finset.mem_Icc] at hp
         dsimp only
         split_ifs with hc
         · rw [band a b (by omega), band b a (by omega)]
           ring
         · rfl)
      | (intro j hj
         simp only [Finset.mem_coe, hs, Finset.mem_Icc] at hj
         by_cases h : k = j
         · subst h
           simp only [↓reduceIte]
           ring
         · simp only [if_neg h, if_neg (Ne.symm h)]
           rw [band k j (by omega), band j k (by omega)]
           ring)
  have key2 : ∀ (X Y : ℤ → ℤ → ℂ) (m : ℕ), (∀ i j : ℤ, (m : ℤ) < |i - j| → X i j = 0) →
      ∀ (D1 D2 : ℤ → ℂ),
      (∑ᶠ p : ℤ × ℤ, if p.1 ≤ 0 ∧ 0 < p.2 then
          X p.1 p.2 * Y p.2 p.1 - Y p.1 p.2 * X p.2 p.1 else 0) =
      ∑ᶠ p : ℤ × ℤ, (S_mo_445772.cutoff p.1 - S_mo_445772.cutoff p.2) *
        (if p.1 = p.2 then D1 p.1 else X p.1 p.2) * (if p.2 = p.1 then D2 p.2 else Y p.2 p.1) := by
    intro X Y m hm D1 D2
    have band : ∀ i j : ℤ, ((m : ℤ) < i - j ∨ (m : ℤ) < j - i) → X i j = 0 :=
      fun i j h => hm i j (by rw [lt_abs]; omega)
    obtain ⟨s, hs⟩ : ∃ s : Finset ℤ, s = Finset.Icc (-(m : ℤ) - 1) (m + 1) := ⟨_, rfl⟩
    rw [finsum_eq_sum_of_support_subset (s := s ×ˢ s),
      finsum_eq_sum_of_support_subset (s := s ×ˢ s)]
    · have hpt2 : ∀ p : ℤ × ℤ, (S_mo_445772.cutoff p.1 - S_mo_445772.cutoff p.2) *
          (if p.1 = p.2 then D1 p.1 else X p.1 p.2) * (if p.2 = p.1 then D2 p.2 else Y p.2 p.1) =
          (if p.1 ≤ 0 ∧ 0 < p.2 then X p.1 p.2 * Y p.2 p.1 - Y p.1 p.2 * X p.2 p.1 else 0) +
          ((if p.1 ≤ 0 ∧ 0 < p.2 then Y p.1 p.2 * X p.2 p.1 else 0) -
            (if p.2 ≤ 0 ∧ 0 < p.1 then Y p.2 p.1 * X p.1 p.2 else 0)) := by
        rintro ⟨a, b⟩
        dsimp only
        simp only [S_mo_445772.cutoff]
        split_ifs <;> first | ring1 | omega | ((obtain rfl : b = a := by omega); ring1)
      have hsw2 : ∑ p ∈ s ×ˢ s, (if p.2 ≤ 0 ∧ 0 < p.1 then Y p.2 p.1 * X p.1 p.2 else 0) =
          ∑ p ∈ s ×ˢ s, (if p.1 ≤ 0 ∧ 0 < p.2 then Y p.1 p.2 * X p.2 p.1 else 0) :=
        swp s (fun q => if q.1 ≤ 0 ∧ 0 < q.2 then Y q.1 q.2 * X q.2 q.1 else 0)
      rw [Finset.sum_congr rfl (fun p _ => hpt2 p), Finset.sum_add_distrib,
        Finset.sum_sub_distrib, hsw2, sub_self, add_zero]
    all_goals rw [Function.support_subset_iff']
    all_goals
      rintro ⟨a, b⟩ hp
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, hs, Finset.mem_Icc] at hp
      dsimp only
      try simp only [S_mo_445772.cutoff]
      split_ifs <;> first | rfl | ring1 | omega | (rw [band a b (by omega), band b a (by omega)]; ring1) | (rw [band a b (by omega)]; ring1)
  let L : S_mo_445772.CompletedKacMoody →ₗ[ℂ] S_mo_445772.AInfinity :=
    { toFun := fun x => (S_mo_445772.rootAndCartanMatrix x, x.2 0)
      map_add' := by
        intro x y
        refine Prod.ext (Subtype.ext (funext fun i => funext fun j => ?_)) rfl
        show (if i = j then (x.2 i + y.2 i) - (x.2 (i - 1) + y.2 (i - 1))
            else x.1.val.val i j + y.1.val.val i j) =
          (if i = j then x.2 i - x.2 (i - 1) else x.1.val.val i j) +
          (if i = j then y.2 i - y.2 (i - 1) else y.1.val.val i j)
        split_ifs <;> ring
      map_smul' := by
        intro c x
        refine Prod.ext (Subtype.ext (funext fun i => funext fun j => ?_)) rfl
        show (if i = j then c * x.2 i - c * x.2 (i - 1) else c * x.1.val.val i j) =
          c * (if i = j then x.2 i - x.2 (i - 1) else x.1.val.val i j)
        split_ifs <;> ring }
  have inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : x.2 0 = 0 := congrArg Prod.snd hx
    have hd : ∀ i, x.2 i - x.2 (i - 1) = 0 := by
      intro i
      have h : (if i = i then x.2 i - x.2 (i - 1) else x.1.val.val i i) = 0 :=
        congrArg (fun z : S_mo_445772.AInfinity => z.1.val i i) hx
      rwa [if_pos rfl] at h
    have hoff : ∀ i j, x.1.val.val i j = 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        exact x.1.property i
      · have h : (if i = j then x.2 i - x.2 (i - 1) else x.1.val.val i j) = 0 :=
          congrArg (fun z : S_mo_445772.AInfinity => z.1.val i j) hx
        rwa [if_neg hij] at h
    have h2 : ∀ k, x.2 k = 0 := by
      intro k
      induction k using Int.induction_on with
      | zero => exact h0
      | succ i ih =>
        have := hd ((i : ℤ) + 1)
        rw [add_sub_cancel_right, ih] at this
        simpa using this
      | pred i ih =>
        have := hd (-(i : ℤ))
        rw [ih] at this
        simpa using this
    exact Prod.ext (Subtype.ext (Subtype.ext (funext fun i => funext fun j => hoff i j)))
      (funext h2)
  have surj : Function.Surjective L := by
    rintro ⟨M, z⟩
    let d : ℤ → ℂ := fun i => M.val i i
    let c : ℤ → ℂ := fun k => z + ∑ i ∈ Finset.range k.toNat, d ((i : ℤ) + 1) -
      ∑ i ∈ Finset.range (-k).toNat, d (-(i : ℤ))
    have hc : ∀ k, c k - c (k - 1) = d k := by
      intro k
      rcases le_or_gt k 0 with hk | hk
      · have h1 : k.toNat = 0 := by omega
        have h2 : (k - 1).toNat = 0 := by omega
        have h3 : (-(k - 1)).toNat = (-k).toNat + 1 := by omega
        have h4 : (-(((-k).toNat : ℕ) : ℤ)) = k := by omega
        simp only [c, h1, h2, h3, Finset.sum_range_succ, h4]
        ring
      · have h1 : k.toNat = (k - 1).toNat + 1 := by omega
        have h2 : (-k).toNat = 0 := by omega
        have h3 : (-(k - 1)).toNat = 0 := by omega
        have h4 : (((k - 1).toNat : ℕ) : ℤ) + 1 = k := by omega
        simp only [c, h1, h2, h3, Finset.sum_range_succ, h4]
        ring
    refine ⟨(S_mo_445772.offDiagonalPart M, c), ?_⟩
    refine Prod.ext (Subtype.ext (funext fun i => funext fun j => ?_)) ?_
    · show (if i = j then c i - c (i - 1) else (S_mo_445772.offDiagonalPart M).val.val i j) =
        M.val i j
      by_cases h : i = j
      · subst h
        rw [if_pos rfl]
        exact hc i
      · rw [if_neg h]
        show (if i = j then (0 : ℂ) else M.val i j) = M.val i j
        rw [if_neg h]
    · show c 0 = z
      simp [c]
  refine ⟨LinearEquiv.ofBijective L ⟨inj, surj⟩, fun x y => ?_⟩
  obtain ⟨m, hm⟩ := x.1.val.property
  show (S_mo_445772.rootAndCartanMatrix (S_mo_445772.completedBracket x y),
      (S_mo_445772.completedBracket x y).2 0) =
    (S_mo_445772.matrixBracket (S_mo_445772.rootAndCartanMatrix x)
      (S_mo_445772.rootAndCartanMatrix y),
      S_mo_445772.kacCocycle (S_mo_445772.rootAndCartanMatrix x)
        (S_mo_445772.rootAndCartanMatrix y))
  refine Prod.ext (Subtype.ext (funext fun i => funext fun j => ?_)) ?_
  · by_cases hij : i = j
    · subst hij
      show (if i = i then (S_mo_445772.completedBracket x y).2 i -
          (S_mo_445772.completedBracket x y).2 (i - 1)
          else (S_mo_445772.completedBracket x y).1.val.val i i) = _
      rw [if_pos rfl]
      exact key1 x.1.val.val y.1.val.val m hm (fun i => x.2 i - x.2 (i - 1))
        (fun i => y.2 i - y.2 (i - 1)) i
    · show (if i = j then (S_mo_445772.completedBracket x y).2 i -
          (S_mo_445772.completedBracket x y).2 (i - 1)
          else (S_mo_445772.completedBracket x y).1.val.val i j) =
        (S_mo_445772.matrixBracket (S_mo_445772.rootAndCartanMatrix x)
          (S_mo_445772.rootAndCartanMatrix y)).val i j
      rw [if_neg hij]
      show (if i = j then (0 : ℂ) else (S_mo_445772.matrixBracket
          (S_mo_445772.rootAndCartanMatrix x) (S_mo_445772.rootAndCartanMatrix y)).val i j) = _
      rw [if_neg hij]
  · exact key2 x.1.val.val y.1.val.val m hm (fun i => x.2 i - x.2 (i - 1))
      (fun i => y.2 i - y.2 (i - 1))
