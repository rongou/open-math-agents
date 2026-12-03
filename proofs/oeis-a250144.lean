import OMAStatements.S_oeis_a250144

/-!
# oeis-a250144

Shortened from the previously accepted proof by removing declarations it does not use.
-/

namespace OMA.S_oeis_a250144

open PowerSeries

section Patterns

variable {k : ℕ} (P : (Fin k → ℕ) → Prop) [DecidablePred P]

/-- The number of surjective patterns g : Fin k → Fin j with the property. -/
def pc (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun g : Fin k → Fin j => Function.Surjective g ∧ P (fun i => (g i : ℕ)))).card

variable {P}

/-- The arrays with image S correspond to the surjective patterns onto Fin S.card. -/
theorem fiber_card (hP : ∀ (m : ℕ) (e₁ e₂ : Fin m ↪o ℕ) (g : Fin k → Fin m),
      P (fun i => e₁ (g i)) ↔ P (fun i => e₂ (g i)))
    {n : ℕ} (S : Finset (Fin (n + 1))) :
    ((Finset.univ.filter (fun x : Fin k → Fin (n + 1) => P (fun i => (x i : ℕ)))).filter
      (fun x => Finset.univ.image x = S)).card = pc P S.card := by
  symm
  unfold pc
  apply Finset.card_bij (fun g _ => fun i => S.orderEmbOfFin rfl (g i))
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    obtain ⟨hs, hp⟩ := hg
    refine ⟨?_, ?_⟩
    · have h := hP S.card ((S.orderEmbOfFin rfl).trans (Fin.valOrderEmb (n + 1)))
        (Fin.valOrderEmb S.card) g
      simp only [RelEmbedding.trans_apply, Fin.valOrderEmb_apply] at h
      exact h.2 hp
    · ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact Finset.orderEmbOfFin_mem S rfl (g i)
      · intro hy
        have hy' : y ∈ Set.range (S.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact hy
        obtain ⟨j, hj⟩ := hy'
        obtain ⟨i, hi⟩ := hs j
        exact ⟨i, by rw [hi, hj]⟩
  · intro g₁ _ g₂ _ h
    funext i
    exact (S.orderEmbOfFin rfl).injective (congrFun h i)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hp, himg⟩ := hx
    have hmem : ∀ i, x i ∈ S := fun i => by
      rw [← himg]
      exact Finset.mem_image_of_mem x (Finset.mem_univ i)
    have hx_eq : ∀ i, S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨x i, hmem i⟩) = x i := by
      intro i
      rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    refine ⟨fun i => (S.orderIsoOfFin rfl).symm ⟨x i, hmem i⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro j
        have hj : S.orderEmbOfFin rfl j ∈ Finset.univ.image x := by
          rw [himg]
          exact Finset.orderEmbOfFin_mem S rfl j
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hj
        obtain ⟨i, hi⟩ := hj
        refine ⟨i, ?_⟩
        apply (S.orderEmbOfFin rfl).injective
        show S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨x i, hmem i⟩) = S.orderEmbOfFin rfl j
        rw [hx_eq]
        exact hi
      · have h := hP S.card ((S.orderEmbOfFin rfl).trans (Fin.valOrderEmb (n + 1)))
          (Fin.valOrderEmb S.card) (fun i => (S.orderIsoOfFin rfl).symm ⟨x i, hmem i⟩)
        simp only [RelEmbedding.trans_apply, Fin.valOrderEmb_apply, hx_eq] at h
        exact h.1 hp
    · funext i
      exact hx_eq i

/-- The count of arrays as a sum over pattern sizes. -/
theorem count_eq (hP : ∀ (m : ℕ) (e₁ e₂ : Fin m ↪o ℕ) (g : Fin k → Fin m),
      P (fun i => e₁ (g i)) ↔ P (fun i => e₂ (g i))) (n : ℕ) :
    (Finset.univ.filter (fun x : Fin k → Fin (n + 1) => P (fun i => (x i : ℕ)))).card =
      ∑ j ∈ Finset.range (k + 1), (n + 1).choose j * pc P j := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin k → Fin (n + 1) => Finset.univ.image x)
    (t := Finset.univ) (by intro x _; simp)]
  refine (Finset.sum_congr rfl (fun S _ => fiber_card hP S)).trans ?_
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card (f := pc P)]
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hz : ∀ j, k < j → pc P j = 0 := by
    intro j hj
    unfold pc
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro g - ⟨hs, -⟩
    have := Fintype.card_le_of_surjective g hs
    simp only [Fintype.card_fin] at this
    omega
  have e1 : ∑ m ∈ Finset.range (n + 1 + 1), (n + 1).choose m * pc P m =
      ∑ m ∈ Finset.range (n + k + 2), (n + 1).choose m * pc P m := by
    apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
    intro m _ hm
    simp only [Finset.mem_range, not_lt] at hm
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  have e2 : ∑ m ∈ Finset.range (k + 1), (n + 1).choose m * pc P m =
      ∑ m ∈ Finset.range (n + k + 2), (n + 1).choose m * pc P m := by
    apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
    intro m _ hm
    simp only [Finset.mem_range, not_lt] at hm
    rw [hz m (by omega), mul_zero]
  rw [e1, e2]

end Patterns

section Head

variable {k : ℕ} (P : (Fin (k + 1) → ℕ) → Prop) [DecidablePred P]

/-- Splitting a count of functions on Fin (k + 1) by the value at 0. -/
theorem card_by_head {j : ℕ} (Q : (Fin (k + 1) → Fin j) → Prop) [DecidablePred Q] :
    (Finset.univ.filter Q).card =
      ∑ v : Fin j, (Finset.univ.filter (fun h : Fin k → Fin j => Q (Fin.cons v h))).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g : Fin (k + 1) → Fin j => g 0) (t := Finset.univ)
    (by intro x _; simp)]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  symm
  apply Finset.card_bij (fun h _ => (Fin.cons v h : Fin (k + 1) → Fin j))
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    exact ⟨hh, by simp⟩
  · intro h₁ _ h₂ _ e
    simpa using congrArg Fin.tail e
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    obtain ⟨hq, h0⟩ := hg
    refine ⟨Fin.tail g, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← h0, Fin.cons_self_tail]
      exact hq
    · show Fin.cons v (Fin.tail g) = g
      rw [← h0, Fin.cons_self_tail]

end Head

lemma ch2 (n : ℕ) : ((n + 1).choose 2 : ℚ) = (n + 1) * n / 2 := by
  induction n with
  | zero => simp [Nat.choose]
  | succ m ih =>
    have h : (m + 1 + 1).choose 2 = (m + 1).choose 1 + (m + 1).choose 2 :=
      Nat.choose_succ_succ' (m + 1) 1
    rw [h, Nat.cast_add, ih, Nat.choose_one_right]
    push_cast
    ring

lemma ch3 (n : ℕ) : ((n + 1).choose 3 : ℚ) = (n + 1) * n * (n - 1) / 6 := by
  induction n with
  | zero => simp [Nat.choose]
  | succ m ih =>
    have h : (m + 1 + 1).choose 3 = (m + 1).choose 2 + (m + 1).choose 3 :=
      Nat.choose_succ_succ' (m + 1) 2
    rw [h, Nat.cast_add, ih, ch2]
    push_cast
    ring

lemma ch4 (n : ℕ) : ((n + 1).choose 4 : ℚ) = (n + 1) * n * (n - 1) * (n - 2) / 24 := by
  induction n with
  | zero => simp [Nat.choose]
  | succ m ih =>
    have h : (m + 1 + 1).choose 4 = (m + 1).choose 3 + (m + 1).choose 4 :=
      Nat.choose_succ_succ' (m + 1) 3
    rw [h, Nat.cast_add, ih, ch3]
    push_cast
    ring

lemma ch5 (n : ℕ) : ((n + 1).choose 5 : ℚ) = (n + 1) * n * (n - 1) * (n - 2) * (n - 3) / 120 := by
  induction n with
  | zero => simp [Nat.choose]
  | succ m ih =>
    have h : (m + 1 + 1).choose 5 = (m + 1).choose 4 + (m + 1).choose 5 :=
      Nat.choose_succ_succ' (m + 1) 4
    rw [h, Nat.cast_add, ih, ch4]
    push_cast
    ring

lemma ch6 (n : ℕ) : ((n + 1).choose 6 : ℚ) = (n + 1) * n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 720 := by
  induction n with
  | zero => simp [Nat.choose]
  | succ m ih =>
    have h : (m + 1 + 1).choose 6 = (m + 1).choose 5 + (m + 1).choose 6 :=
      Nat.choose_succ_succ' (m + 1) 5
    rw [h, Nat.cast_add, ih, ch5]
    push_cast
    ring

lemma ch7 (n : ℕ) : ((n + 1).choose 7 : ℚ) = (n + 1) * n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) / 5040 := by
  induction n with
  | zero => simp [Nat.choose]
  | succ m ih =>
    have h : (m + 1 + 1).choose 7 = (m + 1).choose 6 + (m + 1).choose 7 :=
      Nat.choose_succ_succ' (m + 1) 6
    rw [h, Nat.cast_add, ih, ch6]
    push_cast
    ring

lemma hP : ∀ (m : ℕ) (e₁ e₂ : Fin m ↪o ℕ) (g : Fin 7 → Fin m),
    good (fun i => e₁ (g i)) ↔ good (fun i => e₂ (g i)) := by
  intro m e₁ e₂ g
  simp only [good, med, ← e₁.monotone.map_max, ← e₁.monotone.map_min, ← e₂.monotone.map_max,
    ← e₂.monotone.map_min, OrderEmbedding.le_iff_le]

section DPCount

/-- Windows of four. -/
def wins4 (WN : ℕ → ℕ → ℕ → ℕ → Bool) : List ℕ → Bool
  | a :: b :: c :: d :: t => WN a b c d && wins4 WN (b :: c :: d :: t)
  | _ => true

def chain4 {N : ℕ} (WN : ℕ → ℕ → ℕ → ℕ → Bool) : (L : ℕ) → ℕ → ℕ → ℕ → (Fin L → Fin N) → Bool
  | 0, _, _, _, _ => true
  | L + 1, a, b, c, h => WN a b c (h 0) && chain4 WN L b c (h 0) (Fin.tail h)

lemma chain4_wins {N : ℕ} (WN : ℕ → ℕ → ℕ → ℕ → Bool) :
    ∀ (L : ℕ) (a b c : ℕ) (h : Fin L → Fin N),
    chain4 WN L a b c h = wins4 WN (a :: b :: c :: List.ofFn (fun i => (h i : ℕ)))
  | 0, a, b, c, h => by simp [chain4, wins4]
  | L + 1, a, b, c, h => by
    rw [chain4, chain4_wins WN L, List.ofFn_succ, wins4]
    rfl

def dp4 (WN : ℕ → ℕ → ℕ → ℕ → Bool) (N : ℕ) : (L : ℕ) → Fin N → Fin N → Fin N → ℕ
  | 0, _, _, _ => 1
  | L + 1, a, b, c => ∑ v : Fin N, if WN a b c v = true then dp4 WN N L b c v else 0

theorem dp4_eq (WN : ℕ → ℕ → ℕ → ℕ → Bool) (N : ℕ) : ∀ (L : ℕ) (a b c : Fin N),
    dp4 WN N L a b c =
      (Finset.univ.filter (fun h : Fin L → Fin N => chain4 WN L a b c h = true)).card
  | 0, a, b, c => by
    rw [dp4]
    have hu : (Finset.univ : Finset (Fin 0 → Fin N)) = {Fin.elim0} := by
      ext g
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i
      exact i.elim0
    rw [hu, Finset.filter_singleton]
    simp [chain4]
  | L + 1, a, b, c => by
    rw [dp4, card_by_head]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs with hW
    · rw [dp4_eq WN N L b c v]
      congr 1
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, chain4, Fin.cons_zero, Fin.tail_cons,
        hW, Bool.true_and]
    · symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro h - hc
      simp only [chain4, Fin.cons_zero, Bool.and_eq_true] at hc
      exact hW hc.1

/-- The arrays counted by a window property of four, through dp4, split by the first three
entries. -/
theorem count_eq_dp4 {k : ℕ} (P : (Fin (k + 3) → ℕ) → Prop) [DecidablePred P]
    (WN : ℕ → ℕ → ℕ → ℕ → Bool) (hP : ∀ x, P x ↔ wins4 WN (List.ofFn x) = true) (n : ℕ) :
    (Finset.univ.filter (fun x : Fin (k + 3) → Fin (n + 1) => P (fun i => (x i : ℕ)))).card =
      ∑ v : Fin (n + 1), ∑ w : Fin (n + 1), ∑ u : Fin (n + 1), dp4 WN (n + 1) k v w u := by
  rw [card_by_head]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [card_by_head]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [card_by_head]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [dp4_eq]
  congr 1
  ext h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hP, chain4_wins, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

end DPCount

/-- The test of `good` on four consecutive entries. -/
def WN (a b c d : ℕ) : Bool := Nat.ble (med a b c) (med b c d)

lemma hW (x : Fin 7 → ℕ) : good x ↔ wins4 WN (List.ofFn x) = true := by
  rw [show List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6] from rfl]
  simp [good, wins4, WN, Nat.ble_eq, and_assoc]

lemma av0 : a 0 = 1 := by
  unfold a
  rw [count_eq_dp4 good WN hW 0]
  decide +kernel

lemma av1 : a 1 = 68 := by
  unfold a
  rw [count_eq_dp4 good WN hW 1]
  decide +kernel

lemma av2 : a 2 = 900 := by
  unfold a
  rw [count_eq_dp4 good WN hW 2]
  decide +kernel

lemma av3 : a 3 = 5696 := by
  unfold a
  rw [count_eq_dp4 good WN hW 3]
  decide +kernel

lemma av4 : a 4 = 24125 := by
  unfold a
  rw [count_eq_dp4 good WN hW 4]
  decide +kernel

lemma av5 : a 5 = 79200 := by
  unfold a
  rw [count_eq_dp4 good WN hW 5]
  decide +kernel

lemma av6 : a 6 = 217856 := by
  unfold a
  rw [count_eq_dp4 good WN hW 6]
  decide +kernel

lemma pc0 : pc good 0 = 0 := by
  decide +kernel

/-- Solving count_eq at n = 0..k-1 for the pattern counts, with the counts as variables. -/
lemma lin (p : ℕ → ℕ) (h0 : p 0 = 0) (e0 : 1 = ∑ j ∈ Finset.range (7 + 1), (0 + 1).choose j * p j)
    (e1 : 68 = ∑ j ∈ Finset.range (7 + 1), (1 + 1).choose j * p j) (e2 : 900 = ∑ j ∈ Finset.range
    (7 + 1), (2 + 1).choose j * p j) (e3 : 5696 = ∑ j ∈ Finset.range (7 + 1), (3 + 1).choose j * p
    j) (e4 : 24125 = ∑ j ∈ Finset.range (7 + 1), (4 + 1).choose j * p j) (e5 : 79200 = ∑ j ∈
    Finset.range (7 + 1), (5 + 1).choose j * p j) (e6 : 217856 = ∑ j ∈ Finset.range (7 + 1), (6 +
    1).choose j * p j) : p 0 = 0 ∧ p 1 = 1 ∧ p 2 = 66 ∧ p 3 = 699 ∧ p 4 = 2500 ∧ p 5 = 3970 ∧ p 6 =
    2904 ∧ p 7 = 800 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at e0 e1 e2 e3 e4 e5 e6
  norm_num [Nat.choose] at e0 e1 e2 e3 e4 e5 e6
  omega

lemma pcv : pc good 0 = 0 ∧ pc good 1 = 1 ∧ pc good 2 = 66 ∧ pc good 3 = 699 ∧ pc good 4 = 2500 ∧ pc
    good 5 = 3970 ∧ pc good 6 = 2904 ∧ pc good 7 = 800 :=
  lin (pc good) pc0 (av0.symm.trans (count_eq hP 0)) (av1.symm.trans (count_eq hP 1))
    (av2.symm.trans (count_eq hP 2)) (av3.symm.trans (count_eq hP 3)) (av4.symm.trans (count_eq hP
    4)) (av5.symm.trans (count_eq hP 5)) (av6.symm.trans (count_eq hP 6))

/-- The closed form a(n) = Sum_j c_j binomial(n+1, j). -/
lemma a_eq (n : ℕ) : (a n : ℚ) =
    1 * (n + 1) + 66 * ((n + 1) * n / 2) + 699 * ((n + 1) * n * (n - 1) / 6) + 2500 * ((n + 1) * n * (n - 1) * (n - 2) / 24) + 3970 * ((n + 1) * n * (n - 1) * (n - 2) * (n - 3) / 120) + 2904 * ((n + 1) * n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 720) + 800 * ((n + 1) * n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) / 5040) := by
  have h := count_eq hP n
  unfold a
  rw [h]
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩ := pcv
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, p0, p1, p2, p3, p4, p5, p6, p7]
  push_cast
  simp only [ch2, ch3, ch4, ch5, ch6, ch7]
  simp
  ring

lemma values : a 1 = 68 ∧ a 2 = 900 ∧ a 3 = 5696 ∧ a 4 = 24125 ∧ a 5 = 79200 ∧ a 6 = 217856 ∧ a 7 = 526032 ∧ a 8 = 1149057 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [← Nat.cast_inj (R := ℚ), a_eq]
    norm_num

/-- Barker's recurrence, for n > 8. -/
theorem recurrence (n : ℕ) (hn : 8 < n) :
    (a n : ℤ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8) := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 9 := ⟨n - 9, by omega⟩
  simp only [show q + 9 - 1 = q + 8 by omega, show q + 9 - 2 = q + 7 by omega, show q + 9 - 3 = q +
    6 by omega, show q + 9 - 4 = q + 5 by omega, show q + 9 - 5 = q + 4 by omega, show q + 9 - 6 =
    q + 3 by omega, show q + 9 - 7 = q + 2 by omega, show q + 9 - 8 = q + 1 by omega]
  have h : (a (q + 9) : ℚ) = 8 * a (q + 8) - 28 * a (q + 7) + 56 * a (q + 6) - 70 * a (q + 5) + 56 * a (q + 4) - 28 * a (q + 3) + 8 * a (q + 2) - a (q + 1) := by
    rw [a_eq, a_eq, a_eq, a_eq, a_eq, a_eq, a_eq, a_eq, a_eq]
    push_cast
    ring
  exact_mod_cast h

/-- Barker's g.f., as A(x) (1 - x)^8 = N(x) in Z[[x]]. -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 8 =
    X * (68 + 356 * X + 400 * X ^ 2 - 51 * X ^ 3 + 48 * X ^ 4 - 28 * X ^ 5 + 8 * X ^ 6 - X ^ 7) := by
  set A : ℤ⟦X⟧ := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) with hA
  have e1 : A * (1 - X) ^ 8 =
      A - C 8 * (A * X ^ 1) + C 28 * (A * X ^ 2) - C 56 * (A * X ^ 3) + C 70 * (A * X ^ 4) - C 56 *
        (A * X ^ 5) + C 28 * (A * X ^ 6) - C 8 * (A * X ^ 7) + A * X ^ 8 := by
    simp only [map_ofNat]; ring
  have e2 : (X * (68 + 356 * X + 400 * X ^ 2 - 51 * X ^ 3 + 48 * X ^ 4 - 28 * X ^ 5 + 8 * X ^ 6 - X ^ 7) : ℤ⟦X⟧) =
      X ^ 1 * C 68 + X ^ 2 * C 356 + X ^ 3 * C 400 - X ^ 4 * C 51 + X ^ 5 * C 48 - X ^ 6 * C 28 + X
        ^ 7 * C 8 - X ^ 8 := by
    simp only [map_ofNat]; ring
  rw [e1, e2]
  ext n
  have hc : ∀ k, coeff k A = if k = 0 then (0 : ℤ) else a k := fun k => by rw [hA, coeff_mk]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  have v := values
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n <;> simp_all
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 9 := ⟨n - 9, by omega⟩
    have h := recurrence (q + 9) (by omega)
    simp only [show q + 9 - 1 = q + 8 by omega, show q + 9 - 2 = q + 7 by omega, show q + 9 - 3 =
      q + 6 by omega, show q + 9 - 4 = q + 5 by omega, show q + 9 - 5 = q + 4 by omega, show q + 9 -
      6 = q + 3 by omega, show q + 9 - 7 = q + 2 by omega, show q + 9 - 8 = q + 1 by omega] at h ⊢
    simp only [show ¬ q + 9 = 0 by omega, show ¬ q + 8 = 0 by omega, show ¬ q + 7 = 0 by omega, show
      ¬ q + 6 = 0 by omega, show ¬ q + 5 = 0 by omega, show ¬ q + 4 = 0 by omega, show ¬ q + 3 = 0
      by omega, show ¬ q + 2 = 0 by omega, show ¬ q + 1 = 0 by omega, show 1 ≤ q + 9 by omega, show
      2 ≤ q + 9 by omega, show 3 ≤ q + 9 by omega, show 4 ≤ q + 9 by omega, show 5 ≤ q + 9 by omega,
      show 6 ≤ q + 9 by omega, show 7 ≤ q + 9 by omega, show 8 ≤ q + 9 by omega, show ¬ q + 9 = 1 by
      omega, show ¬ q + 9 = 2 by omega, show ¬ q + 9 = 3 by omega, show ¬ q + 9 = 4 by omega, show ¬
      q + 9 = 5 by omega, show ¬ q + 9 = 6 by omega, show ¬ q + 9 = 7 by omega, show ¬ q + 9 = 8 by
      omega, if_true, if_false]
    rw [h]
    ring

/-- Both of Barker's conjectures. -/
theorem conjecture :
    (∀ n : ℕ, 8 < n →
      (a n : ℤ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 8 =
      X * (68 + 356 * X + 400 * X ^ 2 - 51 * X ^ 3 + 48 * X ^ 4 - 28 * X ^ 5 + 8 * X ^ 6 - X ^ 7) :=
  ⟨recurrence, gf⟩

end OMA.S_oeis_a250144

theorem OMA.solution : type_of% @OMA.S_oeis_a250144.main :=
  OMA.S_oeis_a250144.conjecture
