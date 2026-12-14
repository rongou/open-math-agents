import OMAReductions.R_erdos_528_R2
import Mathlib.Data.Set.Card

-- Proof of step erdos-528.R2.H1 of Erdős Problem 528
-- Credit: @bigdegenenergy

/-!
# Proof of `erdos-528.R2.H1`

We prove the three elementary combinatorial properties of self-avoiding walks in `ℤ^k` for `k ≥ 1`:
1. Submultiplicativity `f (m + n) k ≤ f m k * f n k`, by splitting an `(m + n)`-step walk at
   step `m` into its `m`-step prefix and translated `n`-step suffix.
2. Monotone positive walk lower bound `k ^ n ≤ f n k`, by mapping each choice of `n` coordinate
   directions `Fin n → Fin k` to the corresponding strictly monotone walk.
3. Non-backtracking upper bound `f (n + 1) k ≤ 2 * k * (2 * k - 1) ^ n`, by mapping each
   self-avoiding walk to its non-backtracking step sequence.
-/

namespace OMA.P_erdos_528_R2_H1

open OMA.S_erdos_528 OMA.R_erdos_528_R2

private def unitStep (k : ℕ) (p : Fin k × Bool) : Fin k → ℤ :=
  fun j => if j = p.1 then (if p.2 then 1 else -1) else 0

private lemma unitStep_injective (k : ℕ) : Function.Injective (unitStep k) := by
  intro p₁ p₂ h
  have hj := congrFun h p₁.1
  simp only [unitStep, ↓reduceIte] at hj
  have h1 : p₁.1 = p₂.1 := by
    by_contra hne
    simp [hne] at hj
    cases hp1 : p₁.2 <;> simp [hp1] at hj
  have h2 : p₁.2 = p₂.2 := by
    rw [h1] at hj
    simp only [↓reduceIte] at hj
    cases hp1 : p₁.2 <;> cases hp2 : p₂.2 <;> simp [hp1, hp2] at hj ⊢
  exact Prod.ext h1 h2

private lemma sum_abs_unitStep (k : ℕ) (p : Fin k × Bool) :
    ∑ j : Fin k, |unitStep k p j| = 1 := by
  have hterm : ∀ j : Fin k, |unitStep k p j| = if j = p.1 then (1 : ℤ) else 0 := by
    intro j
    unfold unitStep
    split_ifs <;> simp
  simp_rw [hterm]
  simp

private lemma exists_unitStep_of_sum_abs_eq_one {k : ℕ} {v : Fin k → ℤ}
    (hv : ∑ j : Fin k, |v j| = 1) : ∃ p : Fin k × Bool, unitStep k p = v := by
  have hne : ∃ j₀ : Fin k, v j₀ ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_ne_iff] at hall
    simp [hall] at hv
  obtain ⟨j₀, hj₀⟩ := hne
  have hle : |v j₀| ≤ ∑ j : Fin k, |v j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ j₀)
  rw [hv] at hle
  have h1 : 1 ≤ |v j₀| := Int.one_le_abs hj₀
  have habs : |v j₀| = 1 := by omega
  have hsum_erase : |v j₀| + ∑ j ∈ Finset.univ.erase j₀, |v j| = 1 := by
    rw [Finset.add_sum_erase Finset.univ (fun j => |v j|) (Finset.mem_univ j₀)]
    exact hv
  have hzero_sum : ∑ j ∈ Finset.univ.erase j₀, |v j| = 0 := by omega
  have hzero : ∀ j : Fin k, j ≠ j₀ → v j = 0 := by
    intro j hj
    have hmem : j ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (v i))).mp hzero_sum j hmem
    exact abs_eq_zero.mp this
  refine ⟨(j₀, decide (v j₀ = 1)), ?_⟩
  funext j
  unfold unitStep
  by_cases hj : j = j₀
  · subst hj
    simp only [↓reduceIte]
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp habs with hpos | hneg
    · simp [hpos]
    · simp [hneg]
  · simp [hj, hzero j hj]

private def StepSet (k : ℕ) : Set (Fin k → ℤ) :=
  {v | ∑ j : Fin k, |v j| = 1}

private noncomputable def stepEquiv (k : ℕ) : Fin k × Bool ≃ StepSet k :=
  Equiv.ofBijective (fun p => ⟨unitStep k p, sum_abs_unitStep k p⟩)
    ⟨fun _ _ h => unitStep_injective k (Subtype.ext_iff.mp h),
     fun v => let ⟨p, hp⟩ := exists_unitStep_of_sum_abs_eq_one v.2; ⟨p, Subtype.ext hp⟩⟩

private noncomputable instance (k : ℕ) : Fintype (StepSet k) :=
  Fintype.ofEquiv (Fin k × Bool) (stepEquiv k)

private lemma card_stepSet (k : ℕ) : Fintype.card (StepSet k) = 2 * k := by
  rw [Fintype.card_congr (stepEquiv k).symm, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, mul_comm]

private lemma walk_eq_of_steps_eq {n k : ℕ} {w₁ w₂ : Fin (n + 1) → (Fin k → ℤ)}
    (h0₁ : w₁ 0 = 0) (h0₂ : w₂ 0 = 0)
    (hs : ∀ i : Fin n, (fun j => w₁ i.succ j - w₁ i.castSucc j) =
      (fun j => w₂ i.succ j - w₂ i.castSucc j)) : w₁ = w₂ := by
  have hind : ∀ t : ℕ, (ht : t < n + 1) → w₁ ⟨t, ht⟩ = w₂ ⟨t, ht⟩ := by
    intro t
    induction t with
    | zero =>
      intro ht
      exact h0₁.trans h0₂.symm
    | succ t ih =>
      intro ht
      let i : Fin n := ⟨t, by omega⟩
      have hi_cast : i.castSucc = ⟨t, by omega⟩ := rfl
      have hi_succ : i.succ = ⟨t + 1, ht⟩ := rfl
      have ih_t := ih (by omega)
      have hsi := hs i
      funext j
      have h1 := congrFun hsi j
      have h2 := congrFun ih_t j
      rw [hi_succ, hi_cast] at h1
      change w₁ ⟨t + 1, ht⟩ j - w₁ ⟨t, _⟩ j = w₂ ⟨t + 1, ht⟩ j - w₂ ⟨t, _⟩ j at h1
      linarith
  funext i
  exact hind i.1 i.2

private lemma saw_finite (n k : ℕ) :
    ({w : Fin (n + 1) → (Fin k → ℤ) | IsSelfAvoidingWalk n k w}).Finite := by
  let g : (Fin (n + 1) → (Fin k → ℤ)) → (Fin n → (Fin k → ℤ)) :=
    fun w i j => w i.succ j - w i.castSucc j
  have hmaps : Set.MapsTo g {w | IsSelfAvoidingWalk n k w}
      {s : Fin n → (Fin k → ℤ) | ∀ i, s i ∈ StepSet k} := by
    intro w hw i
    exact hw.2.1 i
  have hfin_target : ({s : Fin n → (Fin k → ℤ) | ∀ i, s i ∈ StepSet k}).Finite := by
    let φ : (Fin n → StepSet k) → (Fin n → (Fin k → ℤ)) := fun s i => (s i).1
    have hsub : {s : Fin n → (Fin k → ℤ) | ∀ i, s i ∈ StepSet k} ⊆ Set.range φ := by
      intro s hs
      exact ⟨fun i => ⟨s i, hs i⟩, rfl⟩
    exact (Set.finite_range φ).subset hsub
  have hinj : Set.InjOn g {w | IsSelfAvoidingWalk n k w} := by
    intro w₁ hw₁ w₂ hw₂ h
    exact walk_eq_of_steps_eq hw₁.1 hw₂.1 (fun i => congrFun h i)
  exact (hfin_target.subset (Set.image_subset_iff.mpr hmaps)).of_finite_image hinj

private lemma f_submul (m n k : ℕ) : f (m + n) k ≤ f m k * f n k := by
  let S (r : ℕ) := {w : Fin (r + 1) → (Fin k → ℤ) | IsSelfAvoidingWalk r k w}
  let split : (Fin (m + n + 1) → (Fin k → ℤ)) →
      (Fin (m + 1) → (Fin k → ℤ)) × (Fin (n + 1) → (Fin k → ℤ)) :=
    fun w => (fun i => w ⟨i.1, by omega⟩, fun i j => w ⟨m + i.1, by omega⟩ j - w ⟨m, by omega⟩ j)
  have hmaps : Set.MapsTo split (S (m + n)) (S m ×ˢ S n) := by
    intro w hw
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · exact hw.1
    · intro i
      exact hw.2.1 ⟨i.1, by omega⟩
    · intro i₁ i₂ h
      have := hw.2.2 h
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · funext j
      simp [split]
    · intro i
      have hi := hw.2.1 ⟨m + i.1, by omega⟩
      have hidx1 : (⟨m + i.1, by omega⟩ : Fin (m + n)).succ = ⟨m + i.succ.1, by omega⟩ := rfl
      have hidx2 : (⟨m + i.1, by omega⟩ : Fin (m + n)).castSucc = ⟨m + i.castSucc.1, by omega⟩ := rfl
      dsimp [split]
      simpa [hidx1, hidx2, sub_sub_sub_cancel_right] using hi
    · intro i₁ i₂ h
      have h' : w ⟨m + i₁.1, by omega⟩ = w ⟨m + i₂.1, by omega⟩ := by
        funext j
        have := congrFun h j
        dsimp [split] at this
        linarith
      have heq := congrArg Fin.val (hw.2.2 h')
      change m + i₁.1 = m + i₂.1 at heq
      exact Fin.ext (by omega)
  have hinj : Set.InjOn split (S (m + n)) := by
    intro w₁ _ w₂ _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    funext t
    by_cases ht : t.1 ≤ m
    · have := congrFun h1 ⟨t.1, by omega⟩
      simpa [split] using this
    · have hm1 := congrFun h1 ⟨m, by omega⟩
      have hm2 := congrFun h2 ⟨t.1 - m, by omega⟩
      funext j
      have a1 := congrFun hm1 j
      have a2 := congrFun hm2 j
      dsimp [split] at a1 a2
      have hidx : m + (t.1 - m) = t.1 := by omega
      simp only [hidx] at a2
      linarith
  have hfin : (S m ×ˢ S n).Finite := (saw_finite m k).prod (saw_finite n k)
  calc f (m + n) k
      = (S (m + n)).ncard := rfl
    _ ≤ (S m ×ˢ S n).ncard := Set.ncard_le_ncard_of_injOn split hmaps hinj hfin
    _ = (S m).ncard * (S n).ncard := Set.ncard_prod
    _ = f m k * f n k := rfl

private lemma f_pow_le (n k : ℕ) : k ^ n ≤ f n k := by
  let S := {w : Fin (n + 1) → (Fin k → ℤ) | IsSelfAvoidingWalk n k w}
  let mkWalk : (Fin n → Fin k) → (Fin (n + 1) → (Fin k → ℤ)) :=
    fun c i j => ((Finset.univ.filter (fun t : Fin n => t.1 < i.1 ∧ c t = j)).card : ℤ)
  have hstep : ∀ c i j,
      mkWalk c i.succ j - mkWalk c i.castSucc j = if c i = j then (1 : ℤ) else 0 := by
    intro c i j
    dsimp [mkWalk]
    have hsub : (Finset.univ.filter (fun t : Fin n => t.1 < i.1 + 1 ∧ c t = j)) =
        if c i = j then insert i (Finset.univ.filter (fun t : Fin n => t.1 < i.1 ∧ c t = j))
        else Finset.univ.filter (fun t : Fin n => t.1 < i.1 ∧ c t = j) := by
      split_ifs with hci
      · ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨ht1, ht2⟩
          by_cases hti : t = i
          · exact Or.inl hti
          · right
            exact ⟨by have : t.1 ≠ i.1 := fun he => hti (Fin.ext he); omega, ht2⟩
        · rintro (rfl | ⟨ht1, ht2⟩)
          · exact ⟨by omega, hci⟩
          · exact ⟨by omega, ht2⟩
      · ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨ht1, ht2⟩
          have hti : t ≠ i := fun h => hci (h ▸ ht2)
          exact ⟨by have : t.1 ≠ i.1 := fun he => hti (Fin.ext he); omega, ht2⟩
        · rintro ⟨ht1, ht2⟩
          exact ⟨by omega, ht2⟩
    have hnotmem : i ∉ Finset.univ.filter (fun t : Fin n => t.1 < i.1 ∧ c t = j) := by
      simp
    rw [hsub]
    split_ifs with hci
    · rw [Finset.card_insert_of_notMem hnotmem, Nat.cast_add, Nat.cast_one]
      ring
    · ring
  have hmaps : Set.MapsTo mkWalk Set.univ S := by
    intro c _
    refine ⟨?_, ?_, ?_⟩
    · funext j
      simp [mkWalk]
    · intro i
      have h1 : ∀ j : Fin k, |mkWalk c i.succ j - mkWalk c i.castSucc j| =
          if j = c i then (1 : ℤ) else 0 := by
        intro j
        rw [hstep c i j]
        by_cases h : c i = j
        · simp [h]
        · simp [h, Ne.symm h]
      simp_rw [h1]
      simp
    · intro i₁ i₂ heq
      have hsum : ∀ i : Fin (n + 1), ∑ j : Fin k, mkWalk c i j = (i.1 : ℤ) := by
        intro i
        dsimp [mkWalk]
        norm_cast
        have hpart : ∑ j : Fin k, (Finset.univ.filter (fun t : Fin n => t.1 < i.1 ∧ c t = j)).card =
            (Finset.univ.filter (fun t : Fin n => t.1 < i.1)).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext t
            simp
          · intro j₁ _ j₂ _ hj
            dsimp [Function.onFun]
            rw [Finset.disjoint_left]
            intro t ht₁ ht₂
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
            exact hj (ht₁.2.symm.trans ht₂.2)
        rw [hpart]
        let f' : Fin i.1 → Fin n := fun t => ⟨t.1, by omega⟩
        have hf' : Finset.univ.filter (fun t : Fin n => t.1 < i.1) = Finset.univ.image f' := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro ht
            exact ⟨⟨t.1, ht⟩, rfl⟩
          · rintro ⟨⟨a, ha⟩, rfl⟩
            exact ha
        rw [hf', Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa [f'] using h)),
          Finset.card_fin]
      have hs1 := hsum i₁
      have hs2 := hsum i₂
      rw [heq] at hs1
      have hval : (i₁.1 : ℤ) = (i₂.1 : ℤ) := hs1.symm.trans hs2
      exact Fin.ext (by omega)
  have hinj : Set.InjOn mkWalk Set.univ := by
    intro c₁ _ c₂ _ heq
    funext i
    have h1 := congrFun (congrFun heq i.succ) (c₁ i)
    have h2 := congrFun (congrFun heq i.castSucc) (c₁ i)
    have hs1 := hstep c₁ i (c₁ i)
    have hs2 := hstep c₂ i (c₁ i)
    rw [h1, h2] at hs1
    rw [hs1] at hs2
    simp only [↓reduceIte] at hs2
    by_contra hne
    simp [Ne.symm hne] at hs2
  calc k ^ n
      = Fintype.card (Fin n → Fin k) := by simp
    _ = Nat.card (Fin n → Fin k) := Nat.card_eq_fintype_card.symm
    _ = (Set.univ : Set (Fin n → Fin k)).ncard := (Set.ncard_univ _).symm
    _ ≤ S.ncard := Set.ncard_le_ncard_of_injOn mkWalk hmaps hinj (saw_finite n k)
    _ = f n k := rfl

private abbrev NBSteps (n k : ℕ) : Type :=
  {s : Fin (n + 1) → StepSet k // ∀ i : Fin n, (s i.succ : Fin k → ℤ) ≠ - (s i.castSucc : Fin k → ℤ)}

private lemma card_nbSteps_le (n k : ℕ) :
    Fintype.card (NBSteps n k) ≤ 2 * k * (2 * k - 1) ^ n := by
  induction n with
  | zero =>
    have hinj : Function.Injective (fun s : NBSteps 0 k => s.1 0) := by
      intro s₁ s₂ h
      apply Subtype.ext
      funext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      exact h
    calc Fintype.card (NBSteps 0 k)
        ≤ Fintype.card (StepSet k) := Fintype.card_le_of_injective _ hinj
      _ = 2 * k := card_stepSet k
      _ = 2 * k * (2 * k - 1) ^ 0 := by simp
  | succ n ih =>
    let tailPred (v : StepSet k) := {u : StepSet k // (u : Fin k → ℤ) ≠ - (v : Fin k → ℤ)}
    let g : NBSteps (n + 1) k → Σ s' : NBSteps n k, tailPred (s'.1 (Fin.last n)) :=
      fun s => ⟨⟨fun i => s.1 i.castSucc, fun i => s.2 i.castSucc⟩,
        ⟨s.1 (Fin.last (n + 1)), by simpa [Fin.succ_last] using s.2 (Fin.last n)⟩⟩
    have hinj : Function.Injective g := by
      intro s₁ s₂ h
      have h1 : (g s₁).1 = (g s₂).1 := congrArg Sigma.fst h
      have h2 : ((g s₁).2 : Fin k → ℤ) = ((g s₂).2 : Fin k → ℤ) :=
        congrArg (fun x : Σ s' : NBSteps n k, tailPred (s'.1 (Fin.last n)) => (x.2 : Fin k → ℤ)) h
      apply Subtype.ext
      funext i
      by_cases hi : i.1 < n + 1
      · let i' : Fin (n + 1) := ⟨i.1, hi⟩
        exact congrArg (fun x : NBSteps n k => x.1 i') h1
      · have hil : i = Fin.last (n + 1) := Fin.ext (by have := i.2; simp [Fin.last]; omega)
        subst hil
        exact Subtype.ext h2
    have hcard_tail : ∀ v : StepSet k, Fintype.card (tailPred v) = 2 * k - 1 := by
      intro v
      let negv : StepSet k := ⟨- (v : Fin k → ℤ), by
        have hv := v.2
        change ∑ j : Fin k, |- (v : Fin k → ℤ) j| = 1
        simp_rw [abs_neg]
        exact hv⟩
      have heq1 : Fintype.card (tailPred v) = Fintype.card {u : StepSet k // u ≠ negv} := by
        refine Fintype.card_congr ?_
        exact Equiv.subtypeEquivRight (fun u => by simp [negv, Subtype.ext_iff])
      have hcompl : Fintype.card {u : StepSet k // ¬ (u = negv)} =
          Fintype.card (StepSet k) - Fintype.card {u : StepSet k // u = negv} :=
        Fintype.card_subtype_compl (fun u : StepSet k => u = negv)
      have heq2 : Fintype.card {u : StepSet k // u = negv} = 1 :=
        Fintype.card_unique
      rw [heq1]
      change Fintype.card {u : StepSet k // ¬ (u = negv)} = 2 * k - 1
      rw [hcompl, heq2, card_stepSet k]
    calc Fintype.card (NBSteps (n + 1) k)
        ≤ Fintype.card (Σ s' : NBSteps n k, tailPred (s'.1 (Fin.last n))) :=
          Fintype.card_le_of_injective g hinj
      _ = ∑ s' : NBSteps n k, Fintype.card (tailPred (s'.1 (Fin.last n))) :=
          Fintype.card_sigma
      _ = ∑ _s' : NBSteps n k, (2 * k - 1) := by
          congr 1; ext s'; exact hcard_tail _
      _ = Fintype.card (NBSteps n k) * (2 * k - 1) := by
          simp
      _ ≤ 2 * k * (2 * k - 1) ^ n * (2 * k - 1) :=
          Nat.mul_le_mul_right (2 * k - 1) ih
      _ = 2 * k * (2 * k - 1) ^ (n + 1) := by
          rw [pow_succ, mul_assoc]

private lemma f_succ_le (n k : ℕ) : f (n + 1) k ≤ 2 * k * (2 * k - 1) ^ n := by
  let S := {w : Fin (n + 2) → (Fin k → ℤ) | IsSelfAvoidingWalk (n + 1) k w}
  let toNB : (Fin (n + 2) → (Fin k → ℤ)) → (Fin (n + 1) → (Fin k → ℤ)) :=
    fun w i => w i.succ - w i.castSucc
  let fromNB : NBSteps n k → (Fin (n + 1) → (Fin k → ℤ)) :=
    fun s i => (s.1 i : Fin k → ℤ)
  have hfromNB_inj : Function.Injective fromNB := by
    intro s₁ s₂ h
    apply Subtype.ext
    funext i
    exact Subtype.ext (congrFun h i)
  have hmaps : Set.MapsTo toNB S (Set.range fromNB) := by
    intro w hw
    have hstep : ∀ i : Fin (n + 1), toNB w i ∈ StepSet k := fun i => hw.2.1 i
    have hnb : ∀ i : Fin n, toNB w i.succ ≠ - toNB w i.castSucc := by
      intro i heq
      have hsame : w i.succ.succ = w i.castSucc.castSucc := by
        funext j
        have h := congrFun heq j
        dsimp [toNB] at h
        linarith
      have hinj := hw.2.2 hsame
      have hval := congrArg Fin.val hinj
      simp [Fin.succ, Fin.castSucc] at hval
      omega
    exact ⟨⟨fun i => ⟨toNB w i, hstep i⟩, hnb⟩, rfl⟩
  have hinj : Set.InjOn toNB S := by
    intro w₁ hw₁ w₂ hw₂ h
    exact walk_eq_of_steps_eq hw₁.1 hw₂.1 (fun i => congrFun h i)
  have hfin : (Set.range fromNB).Finite := Set.finite_range _
  calc f (n + 1) k
      = S.ncard := rfl
    _ ≤ (Set.range fromNB).ncard := Set.ncard_le_ncard_of_injOn toNB hmaps hinj hfin
    _ = Nat.card (NBSteps n k) := Set.ncard_range_of_injective hfromNB_inj
    _ = Fintype.card (NBSteps n k) := Nat.card_eq_fintype_card
    _ ≤ 2 * k * (2 * k - 1) ^ n := card_nbSteps_le n k

end OMA.P_erdos_528_R2_H1

theorem OMA.solution : OMA.R_erdos_528_R2.H1 := by
  intro k _hk
  exact ⟨fun m n => OMA.P_erdos_528_R2_H1.f_submul m n k,
         fun n => OMA.P_erdos_528_R2_H1.f_pow_le n k,
         fun n => OMA.P_erdos_528_R2_H1.f_succ_le n k⟩
