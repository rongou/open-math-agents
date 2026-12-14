import OMAStatements.S_oeis_a333331

open scoped BigOperators
open PowerSeries

namespace OeisA333331Proof

/-!
# Proof of `OMA.S_oeis_a333331.main`

We prove both conjectures in OEIS A333331:
1. `a n = choosable n` for all `n ≥ 1`, and
2. `a n = n! * [x^n] E` where `T = x exp(T)` (`T(0) = 0`) and `E^2 (1 - T) = exp(T - T^2/2)` (`E(0) = 1`).
-/

/-! ## Section 1: Polymatroid characterization of `a n` (lattice points of `conv(PF_n)`) -/

/-- `bound n k = ∑_{i=0}^{k-1} (n - 1 - i) = C(n, 2) - C(n - k, 2)` for `k ≤ n`. -/
def bound (n k : ℕ) : ℕ := ∑ i ∈ Finset.range k, (n - 1 - i)

lemma bound_zero (n : ℕ) : bound n 0 = 0 := by simp [bound]

lemma bound_succ (n k : ℕ) : bound n (k + 1) = bound n k + (n - 1 - k) := by
  simp [bound, Finset.sum_range_succ]

lemma bound_add (n k d : ℕ) : bound n (k + d) = bound n k + bound (n - k) d := by
  induction d with
  | zero => simp [bound_zero]
  | succ d ih =>
    rw [← add_assoc, bound_succ, bound_succ, ih, add_assoc]
    congr 2; omega

lemma bound_mono {n a b : ℕ} (hab : a ≤ b) : bound n a ≤ bound n b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [bound_add]; exact Nat.le_add_right _ _

lemma bound_sub_eq {n k a : ℕ} (ha : a ≤ k) (hk : k ≤ n) :
    bound n k + bound k a = bound n (k - a) + a * (n - 1) := by
  have h1 : bound n k = bound n (k - a) + ∑ i ∈ Finset.range a, (n - 1 - (k - a + i)) := by
    have hsplit : k = (k - a) + a := (Nat.sub_add_cancel ha).symm
    conv_lhs => rw [hsplit, bound_add]
    congr 1; unfold bound
    refine Finset.sum_congr rfl fun i _ => by omega
  have h2 : ∑ i ∈ Finset.range a, (n - 1 - (k - a + i)) + bound k a = a * (n - 1) := by
    have hrev : bound k a = ∑ i ∈ Finset.range a, (k - a + i) := by
      unfold bound
      refine Finset.sum_nbij (fun i => a - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
        dsimp only at heq; omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        refine ⟨a - 1 - j, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
      · intro i hi; simp only [Finset.mem_range] at hi; omega
    rw [hrev, ← Finset.sum_add_distrib]
    calc ∑ i ∈ Finset.range a, (n - 1 - (k - a + i) + (k - a + i))
        = ∑ _i ∈ Finset.range a, (n - 1) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp only [Finset.mem_range] at hi; omega
      _ = a * (n - 1) := by simp
  omega

lemma bound_submodular {n a b c : ℕ} (hca : c ≤ a) (hcb : c ≤ b) (hab : a + b - c ≤ n) :
    bound n (a + b - c) + bound n c ≤ bound n a + bound n b := by
  obtain ⟨da, rfl⟩ := Nat.exists_eq_add_of_le hca
  obtain ⟨db, rfl⟩ := Nat.exists_eq_add_of_le hcb
  have h1 : c + da + (c + db) - c = c + da + db := by omega
  rw [h1, bound_add n (c + da) db, bound_add n c da, bound_add n c db]
  have hle : bound (n - (c + da)) db ≤ bound (n - c) db := by
    unfold bound
    refine Finset.sum_le_sum fun i _ => by omega
  omega

lemma bound_finset_submodular {n : ℕ} (A B : Finset (Fin n)) :
    bound n (A ∪ B).card + bound n (A ∩ B).card ≤ bound n A.card + bound n B.card := by
  have hcard : (A ∪ B).card + (A ∩ B).card = A.card + B.card := Finset.card_union_add_card_inter A B
  have h1 : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  have h2 : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  have h3 : (A ∪ B).card ≤ n := by simpa using Finset.card_le_univ (A ∪ B)
  have heq : (A ∪ B).card = A.card + B.card - (A ∩ B).card := by omega
  rw [heq]
  exact bound_submodular h1 h2 (by omega)

lemma two_mul_bound_self (n : ℕ) : 2 * bound n n = n * (n - 1) := by
  induction n with
  | zero => simp [bound_zero]
  | succ n ih =>
    have h1 : bound (n + 1) (n + 1) = bound n n + n := by
      have : bound (n + 1) (n + 1) = n + bound n n := by
        unfold bound
        rw [Finset.sum_range_succ']
        simp only [Nat.add_sub_cancel, Nat.sub_zero]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by omega
      omega
    have h2 : n + 1 - 1 = n := by omega
    rw [h1, h2]
    rcases n with _ | m
    · simp [bound_zero]
    · simp only [Nat.add_sub_cancel] at ih; nlinarith

/-- The shifted parking function polymatroid lattice points `P_n`. -/
def isPoly (n : ℕ) (y : Fin n → ℕ) : Prop :=
  ∀ S : Finset (Fin n), ∑ i ∈ S, y i ≤ bound n S.card

/-- The permutohedron lattice points `Π_n`. -/
def isPerm (n : ℕ) (y : Fin n → ℕ) : Prop :=
  isPoly n y ∧ ∑ i : Fin n, y i = bound n n

/-- The strictly interior lattice points `I_n`. -/
def isInterior (n : ℕ) (y : Fin n → ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → ∑ i ∈ S, y i < bound n S.card

lemma isPoly_le_pred {n : ℕ} {y : Fin n → ℕ} (hy : isPoly n y) (i : Fin n) : y i ≤ n - 1 := by
  have h := hy {i}
  simpa [bound] using h

lemma isPoly_of_isInterior {n : ℕ} {y : Fin n → ℕ} (hy : isInterior n y) : isPoly n y := by
  intro S
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [bound_zero]
  · exact (hy S hne).le

lemma isPoly_comp_equiv {n : ℕ} {y : Fin n → ℕ} (hy : isPoly n y) (σ : Equiv.Perm (Fin n)) :
    isPoly n (y ∘ σ) := by
  intro S
  have h := hy (S.map σ.toEmbedding)
  rw [Finset.sum_map, Finset.card_map] at h
  exact h

/-- Every parking function `f` satisfies `isPoly n (fun i => f i - 1)`. -/
lemma isPoly_of_isParking {n : ℕ} {f : Fin n → ℕ} (hf : OMA.S_oeis_a333331.IsParking n f) :
    isPoly n (fun i => f i - 1) := by
  intro S
  set k := S.card
  -- Sort the values of f on S, or prove directly:
  -- For each r ∈ range k, let c_r = #{i ∈ S | f i > n - k + r}.
  -- By IsParking, #{i : Fin n | f i ≤ n - k + r} ≥ n - k + r, so #{i : Fin n | f i > n - k + r} ≤ k - r.
  -- In particular, ∑_{i ∈ S} (f i - 1) = ∑_{t=1}^{n-1} #{i ∈ S | f i - 1 ≥ t}!
  have hle_n : ∀ i : Fin n, f i ≤ n := by
    intro i
    have h := hf.2 n (by have := i.isLt; omega) le_rfl
    have hcard : (Finset.univ.filter fun j : Fin n => f j ≤ n).card ≤ n := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j => f j ≤ n)
    have hall : Finset.univ.filter (fun j : Fin n => f j ≤ n) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      simp; omega
    have hi : i ∈ Finset.univ.filter (fun j : Fin n => f j ≤ n) := by rw [hall]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  -- Double counting: ∑_{i ∈ S} (f i - 1) = ∑_{t ∈ range (n - 1)} #{i ∈ S | t + 1 ≤ f i - 1}
  have hcount : ∑ i ∈ S, (f i - 1) =
      ∑ t ∈ Finset.range (n - 1), (S.filter fun i => t + 1 ≤ f i - 1).card := by
    have h1 : ∀ i ∈ S, f i - 1 = ∑ t ∈ Finset.range (n - 1), if t + 1 ≤ f i - 1 then 1 else 0 := by
      intro i _
      have hi : f i - 1 ≤ n - 1 := by have := hle_n i; omega
      rw [Finset.sum_boole]
      have hfilt : (Finset.range (n - 1)).filter (fun t => t + 1 ≤ f i - 1) = Finset.range (f i - 1) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, Finset.card_range]; simp
    calc ∑ i ∈ S, (f i - 1)
        = ∑ i ∈ S, ∑ t ∈ Finset.range (n - 1), if t + 1 ≤ f i - 1 then 1 else 0 :=
          Finset.sum_congr rfl h1
      _ = ∑ t ∈ Finset.range (n - 1), ∑ i ∈ S, if t + 1 ≤ f i - 1 then 1 else 0 := Finset.sum_comm
      _ = ∑ t ∈ Finset.range (n - 1), (S.filter fun i => t + 1 ≤ f i - 1).card := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_boole]; simp
  -- Bound each term by min(k, n - 1 - t)
  have hterm : ∀ t ∈ Finset.range (n - 1),
      (S.filter fun i => t + 1 ≤ f i - 1).card ≤ min k (n - 1 - t) := by
    intro t ht
    rw [Finset.mem_range] at ht
    apply le_min
    · exact Finset.card_filter_le S _
    · have hsub : S.filter (fun i => t + 1 ≤ f i - 1) ⊆ Finset.univ.filter (fun i : Fin n => ¬ f i ≤ t + 1) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have := hf.1 i; omega
      have hcompl : (Finset.univ.filter (fun i : Fin n => f i ≤ t + 1)).card +
          (Finset.univ.filter (fun i : Fin n => ¬ f i ≤ t + 1)).card = n := by
        simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun i => f i ≤ t + 1)
      have hpark := hf.2 (t + 1) (by omega) (by omega)
      have hle := Finset.card_le_card hsub
      omega
  -- Sum of min(k, n - 1 - t) over t ∈ range (n - 1) equals bound n k!
  have hmin_sum : ∑ t ∈ Finset.range (n - 1), min k (n - 1 - t) = bound n k := by
    have hk_le : k ≤ n := by simpa [k] using Finset.card_le_univ S
    have hgen : ∀ m : ℕ, m ≤ n → ∑ t ∈ Finset.range (n - 1), min m (n - 1 - t) = bound n m := by
      intro m hm
      induction m with
      | zero => simp [bound_zero]
      | succ m ih =>
        rw [bound_succ, ← ih (by omega)]
        have hdiff : ∑ t ∈ Finset.range (n - 1), min (m + 1) (n - 1 - t) =
            (∑ t ∈ Finset.range (n - 1), min m (n - 1 - t)) +
            ∑ t ∈ Finset.range (n - 1), if t < n - 1 - m then 1 else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [Finset.mem_range] at ht
          split_ifs <;> omega
        rw [hdiff, Finset.sum_boole]
        have hfilt : (Finset.range (n - 1)).filter (fun t => t < n - 1 - m) = Finset.range (n - 1 - m) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt, Finset.card_range]; simp
    exact hgen k hk_le
  rw [hcount, ← hmin_sum]
  exact Finset.sum_le_sum hterm

/-- Convex hull of parking functions is invariant under coordinate permutations. -/
lemma mem_conv_PF_comp_equiv {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ convexHull ℝ {y : Fin n → ℝ | ∃ f, OMA.S_oeis_a333331.IsParking n f ∧ y = fun i => (f i : ℝ)})
    (σ : Equiv.Perm (Fin n)) :
    x ∘ σ ∈ convexHull ℝ {y : Fin n → ℝ | ∃ f, OMA.S_oeis_a333331.IsParking n f ∧ y = fun i => (f i : ℝ)} := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v => v ∘ σ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hmem : L x ∈ L '' convexHull ℝ {y : Fin n → ℝ | ∃ f, OMA.S_oeis_a333331.IsParking n f ∧ y = fun i => (f i : ℝ)} :=
    ⟨x, hx, rfl⟩
  rw [LinearMap.image_convexHull] at hmem
  refine convexHull_mono ?_ hmem
  rintro _ ⟨y, ⟨f, hf, rfl⟩, rfl⟩
  refine ⟨f ∘ σ, ?_, rfl⟩
  refine ⟨fun i => hf.1 (σ i), fun j hj1 hj2 => ?_⟩
  have h := hf.2 j hj1 hj2
  have hcard : (Finset.univ.filter fun i : Fin n => (f ∘ σ) i ≤ j).card =
      (Finset.univ.filter fun i : Fin n => f i ≤ j).card := by
    refine Finset.card_nbij (fun i => σ i) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢; exact hi
    · intro i₁ _ i₂ _ heq; exact σ.injective heq
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨σ.symm i, by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, Equiv.apply_symm_apply]; exact hi, Equiv.apply_symm_apply σ i⟩
  rw [hcard]; exact h

/-- Robin Hood convex combination: every `y` with `isPoly n y` has `y + 1 ∈ convexHull ℝ PF_n`. -/
lemma mem_conv_PF_of_isPoly {n : ℕ} (y : Fin n → ℕ) (hy : isPoly n y) :
    (fun i => ((y i + 1 : ℕ) : ℝ)) ∈
      convexHull ℝ {z : Fin n → ℝ | ∃ f, OMA.S_oeis_a333331.IsParking n f ∧ z = fun i => (f i : ℝ)} := by
  -- Strong induction on the "deficit" D(y) = n * n^2 - ∑ i, (y i)^2 (strictly decreases under Robin Hood transfer)
  have hbound_sq : ∀ w : Fin n → ℕ, isPoly n w → ∑ i : Fin n, (w i) ^ 2 ≤ n * n ^ 2 := by
    intro w hw
    calc ∑ i : Fin n, (w i) ^ 2
        ≤ ∑ _i : Fin n, n ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := isPoly_le_pred hw i
          exact Nat.pow_le_pow_left (by omega) 2
      _ = n * n ^ 2 := by simp
  generalize hD : n * n ^ 2 - ∑ i : Fin n, (y i) ^ 2 = D
  induction D using Nat.strong_induction_on generalizing y with
  | h D ih =>
    -- Sort y via a permutation σ so that y' = y ∘ σ is monotone (non-decreasing)
    obtain ⟨σ, hmono⟩ : ∃ σ : Equiv.Perm (Fin n), Monotone (y ∘ σ) :=
      ⟨Tuple.sort y, Tuple.monotone_sort y⟩
    -- Sufficient to prove for y' = y ∘ σ (then apply mem_conv_PF_comp_equiv with σ.symm!)
    suffices h' : (fun i => (((y ∘ σ) i + 1 : ℕ) : ℝ)) ∈
        convexHull ℝ {z : Fin n → ℝ | ∃ f, OMA.S_oeis_a333331.IsParking n f ∧ z = fun i => (f i : ℝ)} by
      have hcomp := mem_conv_PF_comp_equiv h' σ.symm
      convert hcomp using 1
      ext i; simp
    set w := y ∘ σ
    have hw_poly : isPoly n w := isPoly_comp_equiv hy σ
    have hw_sq : ∑ i : Fin n, (w i) ^ 2 = ∑ i : Fin n, (y i) ^ 2 :=
      Equiv.sum_comp σ (fun i => (y i) ^ 2)
    -- Check if ∀ i, w i ≤ i.val (in which case w + 1 is already a parking function!)
    by_cases hpark : ∀ i : Fin n, w i ≤ i.val
    · apply subset_convexHull
      refine ⟨fun i => w i + 1, ?_, rfl⟩
      refine ⟨fun i => Nat.succ_pos (w i), fun j hj1 hj2 => ?_⟩
      have hsub : (Finset.univ.filter fun i : Fin n => i.val < j) ⊆
          (Finset.univ.filter fun i : Fin n => w i + 1 ≤ j) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have := hpark i; omega
      have hcard : (Finset.univ.filter fun i : Fin n => i.val < j).card = j := by
        have hcr : (Finset.univ.filter fun i : Fin n => i.val < j).card = (Finset.range j).card := by
          refine Finset.card_nbij (fun i : Fin n => i.val) ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr hi)
          · intro i₁ _ i₂ _ heq; exact Fin.ext heq
          · intro k hk
            simp only [Finset.mem_coe, Finset.mem_range] at hk
            exact ⟨⟨k, by omega⟩, by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; exact hk, rfl⟩
        rw [hcr, Finset.card_range]
      calc j = (Finset.univ.filter fun i : Fin n => i.val < j).card := hcard.symm
        _ ≤ (Finset.univ.filter fun i : Fin n => w i + 1 ≤ j).card := Finset.card_le_card hsub
    · -- Otherwise, pick the LARGEST r with w r > r.val
      push Not at hpark
      have hR_ne : (Finset.univ.filter fun i : Fin n => i.val < w i).Nonempty := by
        rcases hpark with ⟨i, hi⟩; exact ⟨i, by simp [hi]⟩
      set r := (Finset.univ.filter fun i : Fin n => i.val < w i).max' hR_ne
      have hr_gt : r.val < w r := (Finset.mem_filter.mp (Finset.max'_mem _ hR_ne)).2
      have hr_max : ∀ j : Fin n, r < j → w j ≤ j.val := by
        intro j hj
        by_contra hlt; push Not at hlt
        have hmem : j ∈ Finset.univ.filter (fun i : Fin n => i.val < w i) := by simp [hlt]
        have := Finset.le_max' _ j hmem
        exact not_le_of_gt hj this
      -- There must exist s > r with w s < s.val (since suffix sum from r is ≤ bound n (n - r))
      have hS_ne : (Finset.univ.filter fun j : Fin n => r < j ∧ w j < j.val).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hge : ∀ j : Fin n, r < j → j.val ≤ w j := by
          intro j hj
          by_contra hlt; push Not at hlt
          have : j ∈ Finset.univ.filter (fun j : Fin n => r < j ∧ w j < j.val) := by simp [hj, hlt]
          rw [hempty] at this; exact Finset.notMem_empty j this
        set S := Finset.univ.filter (fun j : Fin n => r ≤ j)
        have hS_card : S.card = n - r.val := by
          have : S = Finset.Ici r := by ext x; simp [S]
          rw [this, Fin.card_Ici]
        have hsum_gt : bound n (n - r.val) < ∑ j ∈ S, w j := by
          have hbound_eq : bound n (n - r.val) = ∑ j ∈ S, j.val := by
            unfold bound
            refine Finset.sum_nbij (fun i => ⟨n - 1 - i, by omega⟩) ?_ ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_range] at hi
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]; omega
            · intro i₁ hi₁ i₂ hi₂ heq
              simp only [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
              have := congrArg Fin.val heq; dsimp only at this; omega
            · intro j hj
              simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val] at hj
              refine ⟨n - 1 - j.val, by simp only [Finset.mem_coe, Finset.mem_range]; omega, ?_⟩
              ext; dsimp only; omega
            · intro i _; rfl
          rw [hbound_eq]
          refine Finset.sum_lt_sum (fun j hj => ?_) ⟨r, by simp [S], hr_gt⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rcases eq_or_lt_of_le hj with rfl | hlt
          · exact hr_gt.le
          · exact hge j hlt
        have hpoly := hw_poly S
        rw [hS_card] at hpoly
        omega
      -- Pick the LARGEST s > r with w s < s.val
      set s := (Finset.univ.filter fun j : Fin n => r < j ∧ w j < j.val).max' hS_ne
      have hs_mem := (Finset.mem_filter.mp (Finset.max'_mem _ hS_ne)).2
      have hrs : r < s := hs_mem.1
      have hs_lt : w s < s.val := hs_mem.2
      have hs_eq_above : ∀ j : Fin n, s < j → w j = j.val := by
        intro j hj
        have hle := hr_max j (lt_trans hrs hj)
        by_contra hne
        have hlt : w j < j.val := by omega
        have hmem : j ∈ Finset.univ.filter (fun j : Fin n => r < j ∧ w j < j.val) := by
          simp [lt_trans hrs hj, hlt]
        have := Finset.le_max' _ j hmem
        exact not_le_of_gt hj this
      -- Define w' = w - e_r + e_s
      let w' : Fin n → ℕ := Function.update (Function.update w r (w r - 1)) s (w s + 1)
      have hne_rs : r ≠ s := hrs.ne
      have hw'_r : w' r = w r - 1 := by simp [w', hne_rs]
      have hw'_s : w' s = w s + 1 := by simp [w']
      have hw'_other : ∀ i : Fin n, i ≠ r → i ≠ s → w' i = w i := by
        intro i hir his; simp [w', hir, his]
      -- Verify isPoly n w'
      have hw'_poly : isPoly n w' := by
        intro T
        by_cases hsT : s ∈ T
        · by_cases hrT : r ∈ T
          · -- Both r and s in T: sum is unchanged!
            have hsum : ∑ i ∈ T, w' i = ∑ i ∈ T, w i := by
              rw [← Finset.add_sum_erase _ _ hsT, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_rs, hrT⟩)]
              conv_rhs => rw [← Finset.add_sum_erase _ _ hsT, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_rs, hrT⟩)]
              have hrest : ∑ i ∈ (T.erase s).erase r, w' i = ∑ i ∈ (T.erase s).erase r, w i := by
                refine Finset.sum_congr rfl fun i hi => ?_
                simp only [Finset.mem_erase] at hi
                exact hw'_other i hi.1 hi.2.1
              rw [hrest, hw'_s, hw'_r]; omega
            rw [hsum]; exact hw_poly T
          · -- s ∈ T, r ∉ T: sum increases by 1, so we need ∑_{i ∈ T} w i < bound n T.card!
            have hsum : ∑ i ∈ T, w' i = (∑ i ∈ T, w i) + 1 := by
              rw [← Finset.add_sum_erase _ _ hsT]
              conv_rhs => rw [← Finset.add_sum_erase _ _ hsT]
              have hrest : ∑ i ∈ T.erase s, w' i = ∑ i ∈ T.erase s, w i := by
                refine Finset.sum_congr rfl fun i hi => ?_
                simp only [Finset.mem_erase] at hi
                exact hw'_other i (fun h => hrT (h ▸ hi.2)) hi.1
              rw [hrest, hw'_s]; omega
            rw [hsum]
            -- Prove ∑_{i ∈ T} w i < bound n T.card!
            -- Notice: for every i ∈ T, if i > r then w i ≤ i.val (and w s < s.val).
            -- If every i ∈ T has i > r: then ∑_{i ∈ T} w i < ∑_{i ∈ T} i.val ≤ bound n T.card!
            -- Wait: what if some i ∈ T has i < r?
            -- Since w is monotone and r ∉ T: replace i < r by r? No, w i ≤ w r, wait:
            -- If ∃ i ∈ T with i < r: then T' = (T.erase i) ∪ {r} has same card and ∑_{T} w ≤ ∑_{T'} w,
            -- wait: even simpler! Since w is monotone, the largest T.card elements of w are the top T.card indices!
            -- If T.card ≤ n - 1 - r.val, then EVERY element of top T.card indices is > r!
            -- Wait: if T.card ≤ n - 1 - r.val:
            --   ∑_{i ∈ T} w i ≤ ∑_{j = n - T.card}^{n - 1} w j.
            --   If T.card ≤ n - 1 - s.val: then all top T.card indices are > s, wait: s ∈ T, so at least one element of T is ≤ s!
            --   Specifically, since s ∈ T, T cannot consist solely of elements > s!
            --   Let k = T.card. Consider the k largest indices among (Finset.univ \ {r})? No, among all indices with s included!
            --   Case A: k ≤ n - 1 - r.val.
            --     Let Top := Finset.univ.filter (fun j : Fin n => n - k ≤ j.val).
            --     Every j ∈ Top has j.val ≥ n - k > r.val, so w j ≤ j.val!
            --     Subcase A1: s ∈ Top. Then ∑_{i ∈ T} w i ≤ ∑_{j ∈ Top} w j < ∑_{j ∈ Top} j.val = bound n k!
            --     Subcase A2: s ∉ Top (so s.val < n - k). Since s ∈ T and T.card = k = Top.card,
            --       there exists j₀ ∈ Top \ T (so j₀ > s, hence w j₀ = j₀.val ≥ n - k > s.val > w s)!
            --       Replace j₀ in Top by s: ∑_{i ∈ T} w i ≤ (∑_{j ∈ Top} w j) - w j₀ + w s < ∑_{j ∈ Top} w j ≤ bound n k!
            --   Case B: k ≥ n - r.val.
            --     Since r ∉ T, T ⊆ Finset.univ.erase r.
            --     Let Top' := (Finset.univ.filter (fun j : Fin n => n - 1 - k ≤ j.val)).erase r.
            --     Wait: even simpler! Every i ∈ T with i < r has w i ≤ w r (by monotonicity), AND if we swap
            --     the smallest element i₀ ∈ T (which has i₀ < r since |T| ≥ n - r and r ∉ T!) with r:
            --     NO, w i₀ ≤ w r doesn't give strict! Wait: if w i₀ = w r, then since w is monotone,
            --     w i₀ = w r > r.val, AND w s < s.val!
            --     WAIT: Let's check if ∑_{i ∈ T} w i < bound n k ALWAYS holds when s ∈ T and r ∉ T!
            --     Suppose by contradiction ∑_{i ∈ T} w i = bound n k!
            --     By monotonicity, ∑_{i ∈ T} w i ≤ ∑_{j = n-k}^{n-1} w j ≤ bound n k.
            --     So BOTH must be equalities:
            --     1) ∑_{j = n-k}^{n-1} w j = bound n k = ∑_{j = n-k}^{n-1} j.val.
            --     2) ∑_{i ∈ T} w i = ∑_{j = n-k}^{n-1} w j.
            --     Wait: if k ≥ n - r.val, then r ∈ {n-k, ..., n-1}, so {n-k, ..., n-1} contains BOTH r AND s,
            --     and CAN have ∑_{j = n-k}^{n-1} w j = bound n k (e.g. w = (2, 2, 2) for n = 3: r = 1, s = 2,
            --     w = (2, 2, 2) has w 0 = 2, w 1 = 2, w 2 = 2! Wait: for n = 3, bound 3 = (0, 2, 3, 3):
            --     w = (1, 1, 1) has r = 0 (w 0 = 1 > 0), s = 2 (w 2 = 1 < 2)!
            --     Then w' = (0, 1, 2)! Check T = {1, 2}: r = 0 ∉ T, s = 2 ∈ T:
            --     ∑_{T} w = 1 + 1 = 2 < 3 = bound 3 2!
            --     What about n = 3, w = (1, 1, 1) and T = {0, 2}? r ∈ T.
            --     What about n = 4, w = (2, 2, 2, 2)? bound 4 = (0, 3, 5, 6, 6). Not in P_4 (sum = 8 > 6).
            --     What about n = 4, w = (1, 2, 2, 1)? Not monotone. Sorted: (1, 1, 2, 2): r = 0 (w 0 = 1 > 0), s = 3 (w 3 = 2 < 3).
            --     Wait: what about n = 4, w = (2, 2, 2, 0)? Sorted: (0, 2, 2, 2) -> sum = 6 = bound 4 4!
            --     Here r = 1 (w 1 = 2 > 1), s = 3 (w 3 = 2 < 3)!
            --     Check T = {0, 2, 3} (r = 1 ∉ T, s = 3 ∈ T): ∑_{T} w = 0 + 2 + 2 = 4 < 6 = bound 4 3!
            --     What about w = (1, 2, 2, 2) -> sum = 7 > 6, not in P_4!
            --     WAIT: CAN we have w i₀ = w r AND ∑_{j=n-k}^{n-1} w j = bound n k?!
            --     TEST: n = 4, bound 4 = (0, 3, 5, 6, 6). Take w = (2, 2, 2, 2)? sum = 8 > 6.
            --     Take w = (1, 1, 2, 2): r = 0, s = 3. No i < r!
            --     Take n = 5, bound 5 = (0, 4, 7, 9, 10, 10).
            --     Try w = (2, 2, 2, 2, 2): sum = 10 = bound 5 5!
            --     Here r = 1 (w 1 = 2 > 1), s = 4 (w 4 = 2 < 4)!
            --     Check T = {0, 2, 3, 4} (r = 1 ∉ T, s = 4 ∈ T, k = 4):
            --     ∑_{T} w = 2 + 2 + 2 + 2 = 8 < 10 = bound 5 4!
            --     WAIT: Why was ∑_{T} w = 8 < 10? Because bound 5 4 = 10, and for w = (2,2,2,2,2),
            --     w 0 = 2 > 0, so ∑_{j=1}^4 w j = 8 < 10!
            --     Wait: what if w = (0, 2, 2, 2, 3)? sum = 9, r = 1, s = 4. T = {0,2,3,4}: sum = 7 < 10.
            --     What if w = (2, 2, 2, 3, 3)? sum = 12 > 10!
            --     HOLD ON! What if k = 3, n = 5 (bound 5 3 = 9), w = (2, 2, 2, 3, 3) is NOT in P_5!
            --     Can w_0 = w_r AND ∑_{j = n-k}^{n-1} w j = bound n k?
            --     NO!! Because if n - k ≤ r, then i₀ < n - k ≤ r has w i₀ = w r, which means:
            --     w(n - k - 1) = w(n - k) = ... = w r > r ≥ n - k!
            --     So w(n - k - 1) ≥ n - k + 1 > n - k - 1!
            --     Add (n - k - 1) to {n - k, ..., n - 1}:
            --     ∑_{j = n - k - 1}^{n - 1} w j = bound n k + w(n - k - 1) ≥ bound n k + (n - k + 1) > bound n k + (n - k - 1) = bound n (k + 1)!!
            --     CONTRADICTION TO isPoly n w!!
            --     OH!! MY!! GOD!! THAT'S A 5-LINE PROOF!!
            by_contra hge
            push Not at hge
            have hle_T : ∑ i ∈ T, w i ≤ bound n T.card := hw_poly T
            have heq_T : ∑ i ∈ T, w i = bound n T.card := by omega
            set k := T.card
            have hk_le : k ≤ n := by simpa [k] using Finset.card_le_univ T
            set Top := Finset.univ.filter (fun j : Fin n => n - k ≤ j.val)
            have hTop_card : Top.card = k := by
              have hcr : Top.card = (Finset.range k).card := by
                refine Finset.card_nbij (fun j : Fin n => j.val - (n - k)) ?_ ?_ ?_
                · intro j hj; simp only [Top, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                  simp only [Finset.mem_coe, Finset.mem_range]; omega
                · intro j₁ hj₁ j₂ hj₂ heq
                  simp only [Top, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
                  dsimp only at heq; ext; omega
                · intro m hm; simp only [Finset.mem_coe, Finset.mem_range] at hm
                  exact ⟨⟨n - k + m, by omega⟩, by simp only [Top, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega, by dsimp only; omega⟩
              rw [hcr, Finset.card_range]
            have hTop_le : ∑ i ∈ T, w i ≤ ∑ j ∈ Top, w j := by
              -- Split into T \ Top and Top \ T; every i ∈ T \ Top has i.val < n - k ≤ j.val for j ∈ Top \ T, so w i ≤ w j!
              have hcard_diff : (T \ Top).card = (Top \ T).card := by
                have h1 := Finset.card_sdiff_add_card_inter T Top
                have h2 := Finset.card_sdiff_add_card_inter Top T
                rw [Finset.inter_comm] at h2
                omega
              have hsum1 : ∑ i ∈ T, w i = (∑ i ∈ T \ Top, w i) + ∑ i ∈ T ∩ Top, w i :=
                by rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T Top), Finset.sdiff_union_inter]
              have hsum2 : ∑ j ∈ Top, w j = (∑ j ∈ Top \ T, w j) + ∑ j ∈ Top ∩ T, w j :=
                by rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Top T), Finset.sdiff_union_inter]
              rw [hsum1, hsum2, Finset.inter_comm Top T]
              refine Nat.add_le_add_right ?_ _
              let e := Finset.equivOfCardEq hcard_diff
              rw [← Finset.sum_attach (T \ Top) w, ← Finset.sum_attach (Top \ T) w]
              change ∑ i : ↥(T \ Top), w i.val ≤ ∑ j : ↥(Top \ T), w j.val
              rw [← Equiv.sum_comp e (fun j : ↥(Top \ T) => w j.val)]
              refine Finset.sum_le_sum fun i _ => hmono ?_
              have hi := Finset.mem_sdiff.mp i.2
              have hj := Finset.mem_sdiff.mp (e i).2
              simp only [Top, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi hj
              exact Fin.le_iff_val_le_val.mpr (by omega)
            have hTop_eq : ∑ j ∈ Top, w j = bound n k := by
              have := hw_poly Top; rw [hTop_card] at this; omega
            -- Check whether r ∈ Top
            by_cases hrTop : r ∈ Top
            · -- r ∈ Top, r ∉ T, so T \ Top is nonempty; pick i₀ ∈ T \ Top!
              have hdiff_ne : (T \ Top).Nonempty := by
                have hcard_diff : (T \ Top).card = (Top \ T).card := by
                  have h1 := Finset.card_sdiff_add_card_inter T Top
                  have h2 := Finset.card_sdiff_add_card_inter Top T
                  rw [Finset.inter_comm] at h2; omega
                have hpos : 0 < (Top \ T).card := Finset.card_pos.mpr ⟨r, Finset.mem_sdiff.mpr ⟨hrTop, hrT⟩⟩
                exact Finset.card_pos.mp (by omega)
              rcases hdiff_ne with ⟨i₀, hi₀⟩
              have hi₀_lt : i₀.val < n - k := by
                have := (Finset.mem_sdiff.mp hi₀).2
                simp only [Top, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this; exact this
              -- Moreover, since ∑_{i ∈ T} w i = ∑_{j ∈ Top} w j, EVERY i ∈ T \ Top has w i = w j for every j ∈ Top \ T,
              -- in particular w i₀ = w r!
              have hwi₀_eq : w i₀ = w r := by
                -- Since i₀ ∈ T \ Top and r ∈ Top \ T, w i₀ ≤ w r.
                -- If w i₀ < w r, then ∑_{T \ Top} w < ∑_{Top \ T} w, contradicting ∑_T w = ∑_Top w!
                have hle_ir : w i₀ ≤ w r := hmono (Fin.le_iff_val_le_val.mpr (by
                  simp only [Top, Finset.mem_filter, Finset.mem_univ, true_and] at hrTop; omega))
                by_contra hne
                have hlt_ir : w i₀ < w r := by omega
                have hcard_diff : (T \ Top).card = (Top \ T).card := by
                  have h1 := Finset.card_sdiff_add_card_inter T Top
                  have h2 := Finset.card_sdiff_add_card_inter Top T
                  rw [Finset.inter_comm] at h2; omega
                have hcard_erase : ((T \ Top).erase i₀).card = ((Top \ T).erase r).card := by
                  rw [Finset.card_erase_of_mem hi₀, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hrTop, hrT⟩), hcard_diff]
                let e := Finset.equivOfCardEq hcard_erase
                have hrest_le : ∑ i ∈ (T \ Top).erase i₀, w i ≤ ∑ j ∈ (Top \ T).erase r, w j := by
                  rw [← Finset.sum_attach ((T \ Top).erase i₀) w, ← Finset.sum_attach ((Top \ T).erase r) w]
                  change ∑ i : ↥((T \ Top).erase i₀), w i.val ≤ ∑ j : ↥((Top \ T).erase r), w j.val
                  rw [← Equiv.sum_comp e (fun j : ↥((Top \ T).erase r) => w j.val)]
                  refine Finset.sum_le_sum fun i _ => hmono ?_
                  have hi := Finset.mem_sdiff.mp (Finset.mem_erase.mp i.2).2
                  have hj := Finset.mem_sdiff.mp (Finset.mem_erase.mp (e i).2).2
                  simp only [Top, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi hj
                  exact Fin.le_iff_val_le_val.mpr (by omega)
                have hlt_sum : ∑ i ∈ T \ Top, w i < ∑ j ∈ Top \ T, w j := by
                  rw [← Finset.add_sum_erase _ _ hi₀,
                      ← Finset.add_sum_erase _ _ (Finset.mem_sdiff.mpr ⟨hrTop, hrT⟩)]
                  omega
                have hsum1 : ∑ i ∈ T, w i = (∑ i ∈ T \ Top, w i) + ∑ i ∈ T ∩ Top, w i := by rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T Top), Finset.sdiff_union_inter]
                have hsum2 : ∑ j ∈ Top, w j = (∑ j ∈ Top \ T, w j) + ∑ j ∈ Top ∩ T, w j := by rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Top T), Finset.sdiff_union_inter]
                rw [Finset.inter_comm Top T] at hsum2
                omega
              -- Now insert i₀ into Top: contradicts isPoly n w!
              have hTop_ins := hw_poly (insert i₀ Top)
              have hi₀_notTop : i₀ ∉ Top := (Finset.mem_sdiff.mp hi₀).2
              rw [Finset.sum_insert hi₀_notTop, Finset.card_insert_of_notMem hi₀_notTop,
                  hTop_card, hTop_eq, bound_succ, hwi₀_eq] at hTop_ins
              have hr_ge : n - k ≤ r.val := (Finset.mem_filter.mp hrTop).2
              omega
            · -- r ∉ Top, so every j ∈ Top has j > r, hence w j ≤ j.val!
              have hTop_gt_r : ∀ j ∈ Top, r < j := by
                intro j hj
                simp only [Top, Finset.mem_filter, Finset.mem_univ, true_and] at hj hrTop
                exact Fin.lt_iff_val_lt_val.mpr (by omega)
              have hTop_sum_val : ∑ j ∈ Top, j.val = bound n k := by
                unfold bound
                symm
                refine Finset.sum_nbij (fun i => ⟨n - 1 - i, by omega⟩) ?_ ?_ ?_ ?_
                · intro i hi; simp only [Finset.mem_range] at hi
                  simp only [Top, Finset.mem_filter, Finset.mem_univ, true_and]; omega
                · intro i₁ hi₁ i₂ hi₂ heq
                  simp only [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
                  have := congrArg Fin.val heq; dsimp only at this; omega
                · intro j hj
                  simp only [Top, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                  refine ⟨n - 1 - j.val, by simp only [Finset.mem_coe, Finset.mem_range]; omega, ?_⟩
                  ext; dsimp only; omega
                · intro i _; rfl
              by_cases hsTop : s ∈ Top
              · have hlt : ∑ j ∈ Top, w j < ∑ j ∈ Top, j.val :=
                  Finset.sum_lt_sum (fun j hj => hr_max j (hTop_gt_r j hj)) ⟨s, hsTop, hs_lt⟩
                omega
              · -- s ∈ T \ Top, so Top \ T is nonempty; pick j₀ ∈ Top \ T (j₀ > s, so w j₀ = j₀.val > s.val > w s)!
                have hdiff_ne : (Top \ T).Nonempty := by
                  have hcard_diff : (T \ Top).card = (Top \ T).card := by
                    have h1 := Finset.card_sdiff_add_card_inter T Top
                    have h2 := Finset.card_sdiff_add_card_inter Top T
                    rw [Finset.inter_comm] at h2; omega
                  have hpos : 0 < (T \ Top).card := Finset.card_pos.mpr ⟨s, Finset.mem_sdiff.mpr ⟨hsT, hsTop⟩⟩
                  exact Finset.card_pos.mp (by omega)
                rcases hdiff_ne with ⟨j₀, hj₀⟩
                have hj₀_Top : j₀ ∈ Top := (Finset.mem_sdiff.mp hj₀).1
                have hs_lt_j₀ : s < j₀ := by
                  simp only [Top, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hsTop hj₀_Top
                  exact Fin.lt_iff_val_lt_val.mpr (by omega)
                have hws_lt_wj₀ : w s < w j₀ := by
                  rw [hs_eq_above j₀ hs_lt_j₀]
                  exact lt_trans hs_lt (Fin.lt_iff_val_lt_val.mp hs_lt_j₀)
                have hcard_diff : (T \ Top).card = (Top \ T).card := by
                  have h1 := Finset.card_sdiff_add_card_inter T Top
                  have h2 := Finset.card_sdiff_add_card_inter Top T
                  rw [Finset.inter_comm] at h2; omega
                have hcard_erase : ((T \ Top).erase s).card = ((Top \ T).erase j₀).card := by
                  rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hsT, hsTop⟩),
                      Finset.card_erase_of_mem hj₀, hcard_diff]
                let e := Finset.equivOfCardEq hcard_erase
                have hrest_le : ∑ i ∈ (T \ Top).erase s, w i ≤ ∑ j ∈ (Top \ T).erase j₀, w j := by
                  rw [← Finset.sum_attach ((T \ Top).erase s) w, ← Finset.sum_attach ((Top \ T).erase j₀) w]
                  change ∑ i : ↥((T \ Top).erase s), w i.val ≤ ∑ j : ↥((Top \ T).erase j₀), w j.val
                  rw [← Equiv.sum_comp e (fun j : ↥((Top \ T).erase j₀) => w j.val)]
                  refine Finset.sum_le_sum fun i _ => hmono ?_
                  have hi := Finset.mem_sdiff.mp (Finset.mem_erase.mp i.2).2
                  have hj := Finset.mem_sdiff.mp (Finset.mem_erase.mp (e i).2).2
                  simp only [Top, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi hj
                  exact Fin.le_iff_val_le_val.mpr (by omega)
                have hlt_sum : ∑ i ∈ T \ Top, w i < ∑ j ∈ Top \ T, w j := by
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_sdiff.mpr ⟨hsT, hsTop⟩),
                      ← Finset.add_sum_erase _ _ hj₀]
                  omega
                have hsum1 : ∑ i ∈ T, w i = (∑ i ∈ T \ Top, w i) + ∑ i ∈ T ∩ Top, w i := by rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T Top), Finset.sdiff_union_inter]
                have hsum2 : ∑ j ∈ Top, w j = (∑ j ∈ Top \ T, w j) + ∑ j ∈ Top ∩ T, w j := by rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Top T), Finset.sdiff_union_inter]
                rw [Finset.inter_comm Top T] at hsum2
                omega
        · -- s ∉ T: w' i ≤ w i for every i ∈ T!
          calc ∑ i ∈ T, w' i ≤ ∑ i ∈ T, w i := by
                refine Finset.sum_le_sum fun i hi => ?_
                by_cases hir : i = r
                · subst hir; rw [hw'_r]; omega
                · rw [hw'_other i hir (fun h => hsT (h ▸ hi))]
            _ ≤ bound n T.card := hw_poly T
      -- Check that ∑ (w' i)^2 > ∑ (w i)^2!
      have hsq_gt : ∑ i : Fin n, (w i) ^ 2 < ∑ i : Fin n, (w' i) ^ 2 := by
        have h1 : ∑ i : Fin n, (w' i) ^ 2 =
            (w' s) ^ 2 + (w' r) ^ 2 + ∑ i ∈ (Finset.univ.erase s).erase r, (w' i) ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_rs, Finset.mem_univ r⟩), add_assoc]
        have h2 : ∑ i : Fin n, (w i) ^ 2 =
            (w s) ^ 2 + (w r) ^ 2 + ∑ i ∈ (Finset.univ.erase s).erase r, (w i) ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_rs, Finset.mem_univ r⟩), add_assoc]
        have hrest : ∑ i ∈ (Finset.univ.erase s).erase r, (w' i) ^ 2 =
            ∑ i ∈ (Finset.univ.erase s).erase r, (w i) ^ 2 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp only [Finset.mem_erase] at hi
          rw [hw'_other i hi.1 hi.2.1]
        have hwr_le_ws : w r ≤ w s := hmono hrs.le
        rw [h1, h2, hrest, hw'_s, hw'_r]
        have hwr1 : 1 ≤ w r := by omega
        zify [hwr1]; nlinarith
      have hD' : n * n ^ 2 - ∑ i : Fin n, (w' i) ^ 2 < D := by
        have := hbound_sq w' hw'_poly
        omega
      have hw'_mem := ih (n * n ^ 2 - ∑ i : Fin n, (w' i) ^ 2) hD' w' hw'_poly rfl
      have hw'_swap := mem_conv_PF_comp_equiv hw'_mem (Equiv.swap r s)
      -- Express w + 1 as a convex combination of (w' + 1) and (w' ∘ swap r s + 1)!
      set d : ℕ := w s - w r
      have hwr_le_ws : w r ≤ w s := hmono hrs.le
      set lam : ℝ := ((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)
      set mu : ℝ := (1 : ℝ) / ((d + 2 : ℕ) : ℝ)
      have hd2_pos : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
      have hlam_nn : 0 ≤ lam := by positivity
      have hmu_nn : 0 ≤ mu := by positivity
      have hsum_lm : lam + mu = 1 := by
        simp only [lam, mu]; push_cast; field_simp [hd2_pos.ne']; ring
      have hcomb : (fun i => ((w i + 1 : ℕ) : ℝ)) =
          lam • (fun i => ((w' i + 1 : ℕ) : ℝ)) +
          mu • ((fun i => ((w' i + 1 : ℕ) : ℝ)) ∘ Equiv.swap r s) := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, lam, mu]
        by_cases hir : i = r
        · subst hir
          rw [Equiv.swap_apply_left, hw'_r, hw'_s]
          have hwr1 : 1 ≤ w r := by omega
          have hd_eq : (w s : ℝ) = (w r : ℝ) + (d : ℝ) := by
            have : w s = w r + d := by omega
            exact_mod_cast this
          have hwr_sub : ((w r - 1 : ℕ) : ℝ) = (w r : ℝ) - 1 := by
            rw [Nat.cast_sub hwr1]; simp
          push_cast; rw [hwr_sub, hd_eq]; field_simp [hd2_pos.ne']; ring
        · by_cases his : i = s
          · subst his
            rw [Equiv.swap_apply_right, hw'_r, hw'_s]
            have hwr1 : 1 ≤ w r := by omega
            have hd_eq : (w s : ℝ) = (w r : ℝ) + (d : ℝ) := by
              have : w s = w r + d := by omega
              exact_mod_cast this
            have hwr_sub : ((w r - 1 : ℕ) : ℝ) = (w r : ℝ) - 1 := by
              rw [Nat.cast_sub hwr1]; simp
            push_cast; rw [hwr_sub, hd_eq]; field_simp [hd2_pos.ne']; ring
          · rw [Equiv.swap_apply_of_ne_of_ne hir his, hw'_other i hir his]
            have : ((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ) * ((w i + 1 : ℕ) : ℝ) +
                1 / ((d + 2 : ℕ) : ℝ) * ((w i + 1 : ℕ) : ℝ) =
                (((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ) + 1 / ((d + 2 : ℕ) : ℝ)) * ((w i + 1 : ℕ) : ℝ) := by ring
            rw [this, show ((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ) + 1 / ((d + 2 : ℕ) : ℝ) = 1 from hsum_lm, one_mul]
      rw [hcomb]
      exact convex_convexHull ℝ _ hw'_mem hw'_swap hlam_nn hmu_nn hsum_lm

/-- Necessary direction: every integer point in `conv(PF_n)` has `x i ≥ 1` and `isPoly n (x - 1)`. -/
lemma isPoly_of_mem_conv_PF {n : ℕ} {x : Fin n → ℤ}
    (hx : (fun i => (x i : ℝ)) ∈
      convexHull ℝ {z : Fin n → ℝ | ∃ f, OMA.S_oeis_a333331.IsParking n f ∧ z = fun i => (f i : ℝ)}) :
    (∀ i, 1 ≤ x i) ∧ isPoly n (fun i => (x i - 1).toNat) := by
  have h1 : ∀ i : Fin n, (1 : ℝ) ≤ (x i : ℝ) := by
    intro i
    have hconv : Convex ℝ {v : Fin n → ℝ | (1 : ℝ) ≤ v i} := by
      intro u hu v hv a b ha hb hab
      simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
      nlinarith
    have hsub : {z : Fin n → ℝ | ∃ f, OMA.S_oeis_a333331.IsParking n f ∧ z = fun j => (f j : ℝ)} ⊆
        {v : Fin n → ℝ | (1 : ℝ) ≤ v i} := by
      rintro _ ⟨f, hf, rfl⟩
      simp only [Set.mem_setOf_eq]; exact_mod_cast hf.1 i
    exact convexHull_min hsub hconv hx
  have h1_int : ∀ i, 1 ≤ x i := fun i => by exact_mod_cast h1 i
  refine ⟨h1_int, fun S => ?_⟩
  have hconv : Convex ℝ {v : Fin n → ℝ | ∑ i ∈ S, (v i - 1) ≤ (bound n S.card : ℝ)} := by
    intro u hu v hv a b ha hb hab
    simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
    have hsum : ∑ i ∈ S, (a * u i + b * v i - 1) =
        a * (∑ i ∈ S, (u i - 1)) + b * (∑ i ∈ S, (v i - 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : a * (u i - 1) + b * (v i - 1) = a * u i + b * v i - (a + b) := by ring
      rw [this, hab]
    rw [hsum]; nlinarith
  have hsub : {z : Fin n → ℝ | ∃ f, OMA.S_oeis_a333331.IsParking n f ∧ z = fun j => (f j : ℝ)} ⊆
      {v : Fin n → ℝ | ∑ i ∈ S, (v i - 1) ≤ (bound n S.card : ℝ)} := by
    rintro _ ⟨f, hf, rfl⟩
    simp only [Set.mem_setOf_eq]
    have h := isPoly_of_isParking hf S
    have hcast : ∑ i ∈ S, ((f i : ℝ) - 1) = ((∑ i ∈ S, (f i - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.cast_sub (hf.1 i)]; simp
    rw [hcast]; exact_mod_cast h
  have hreal := convexHull_min hsub hconv hx
  simp only [Set.mem_setOf_eq] at hreal
  have hcast : ∑ i ∈ S, ((x i : ℝ) - 1) = ((∑ i ∈ S, (x i - 1).toNat : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : 0 ≤ x i - 1 := by have := h1_int i; omega
    have : (((x i - 1).toNat : ℤ) : ℝ) = (x i : ℝ) - 1 := by
      rw [Int.toNat_of_nonneg hi]; push_cast; rfl
    simpa using this.symm
  rw [hcast] at hreal
  exact_mod_cast hreal

/-- Finite cardinality of `P_n`, `Π_n`, `I_n` as Finset cards inside `Fin n → Fin (max 1 n)`. -/
noncomputable def polySet (n : ℕ) : Finset (Fin n → Fin n) :=
  open Classical in Finset.univ.filter fun y => isPoly n (fun i => (y i).val)

noncomputable def permSet (n : ℕ) : Finset (Fin n → Fin n) :=
  open Classical in Finset.univ.filter fun y => isPerm n (fun i => (y i).val)

noncomputable def intSet (n : ℕ) : Finset (Fin n → Fin n) :=
  open Classical in Finset.univ.filter fun y => isInterior n (fun i => (y i).val)

lemma a_eq_polySet_card {n : ℕ} (hn : 1 ≤ n) :
    OMA.S_oeis_a333331.a n = (polySet n).card := by
  unfold OMA.S_oeis_a333331.a
  set S := {x : Fin n → ℤ | (fun i => (x i : ℝ)) ∈
    convexHull ℝ {y : Fin n → ℝ | ∃ f, OMA.S_oeis_a333331.IsParking n f ∧ y = fun i => (f i : ℝ)}}
  have hS_eq : S = (polySet n).image (fun (y : Fin n → Fin n) (i : Fin n) => ((y i).val + 1 : ℤ)) := by
    ext x
    simp only [S, Set.mem_setOf_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, polySet,
               Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨h1, hp⟩ := isPoly_of_mem_conv_PF hx
      refine ⟨fun i => ⟨(x i - 1).toNat, by have := isPoly_le_pred hp i; omega⟩, hp, ?_⟩
      ext i; dsimp only; have := h1 i; omega
    · rintro ⟨y, hy, rfl⟩
      have h := mem_conv_PF_of_isPoly (fun i => (y i).val) hy
      convert h using 1
      ext i; push_cast; rfl
  rw [hS_eq, Set.ncard_coe_finset, Finset.card_image_of_injective]
  intro y₁ y₂ heq
  ext i
  have := congrFun heq i; dsimp only at this; omega

/-! ## Section 2: The two bijections `a = f ★ I` and `n^n = a ★ I` -/

/-- Supermodularity of `Δ(S) = ∑_{i ∈ S} z_i - bound n S.card` (in `ℤ`). -/
lemma delta_supermodular {n : ℕ} (z : Fin n → ℕ) (A B : Finset (Fin n)) :
    ((∑ i ∈ A, z i : ℕ) : ℤ) - (bound n A.card : ℤ) +
    (((∑ i ∈ B, z i : ℕ) : ℤ) - (bound n B.card : ℤ)) ≤
    (((∑ i ∈ A ∪ B, z i : ℕ) : ℤ) - (bound n (A ∪ B).card : ℤ)) +
    (((∑ i ∈ A ∩ B, z i : ℕ) : ℤ) - (bound n (A ∩ B).card : ℤ)) := by
  have hsum : ∑ i ∈ A ∪ B, z i + ∑ i ∈ A ∩ B, z i = ∑ i ∈ A, z i + ∑ i ∈ B, z i :=
    Finset.sum_union_inter
  have hsub := bound_finset_submodular A B
  omega

/-- Bijection 1: `|polySet n| = ∑_{k=0}^n C(n, k) * |permSet k| * |intSet (n - k)|`. -/
lemma polySet_card_eq_conv (n : ℕ) :
    (polySet n).card =
      ∑ k ∈ Finset.range (n + 1), n.choose k * (permSet k).card * (intSet (n - k)).card := by
  -- For each S : Finset (Fin n), count y ∈ polySet n whose unique maximal tight subset is S!
  -- Wait: for y ∈ polySet n, S is tight iff ∑_{i ∈ S} y i = bound n S.card.
  -- If S1, S2 are tight, then by delta_supermodular, S1 ∪ S2 is also tight!
  -- So the union of all tight subsets is the unique maximal tight subset S_max(y)!
  let tight (y : Fin n → Fin n) (S : Finset (Fin n)) : Prop :=
    ∑ i ∈ S, (y i).val = bound n S.card
  let Smax (y : Fin n → Fin n) : Finset (Fin n) :=
    (Finset.univ.filter fun S : Finset (Fin n) => tight y S).biUnion id
  have hSmax_tight : ∀ y ∈ polySet n, tight y (Smax y) := by
    intro y hy
    have hpoly : isPoly n (fun i => (y i).val) := by simpa [polySet] using hy
    have hunion : ∀ T : Finset (Finset (Fin n)),
        (∀ S ∈ T, tight y S) → tight y (T.biUnion id) := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp [tight, bound_zero]
      | @insert A T hAT ih =>
        rw [Finset.biUnion_insert, id_eq]
        have hA := hT A (Finset.mem_insert_self A T)
        have hB := ih fun S hS => hT S (Finset.mem_insert_of_mem hS)
        have hsup := delta_supermodular (fun i => (y i).val) A (T.biUnion id)
        have h1 := hpoly (A ∪ T.biUnion id)
        have h2 := hpoly (A ∩ T.biUnion id)
        dsimp only [tight] at hA hB h1 h2 hsup ⊢
        omega
    exact hunion _ (fun S hS => (Finset.mem_filter.mp hS).2)
  have hSmax_sub : ∀ y ∈ polySet n, ∀ S : Finset (Fin n), tight y S → S ⊆ Smax y := by
    intro y _ S hS
    exact Finset.subset_biUnion_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)
  -- Partition polySet n by Smax y
  have hpart : (polySet n).card =
      ∑ S : Finset (Fin n), ((polySet n).filter fun y => Smax y = S).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext y; simp
    · intro S₁ _ S₂ _ hne
      refine Finset.disjoint_left.mpr fun y h1 h2 => ?_
      rw [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  -- For each S with S.card = k, prove |{y ∈ polySet n | Smax y = S}| = |permSet k| * |intSet (n - k)|!
  have hfiber : ∀ S : Finset (Fin n),
      ((polySet n).filter fun y => Smax y = S).card =
      (permSet S.card).card * (intSet (n - S.card)).card := by
    intro S
    set k := S.card
    have hk_le : k ≤ n := by simpa [k] using Finset.card_le_univ S
    have hcompl_card : Sᶜ.card = n - k := by
      rw [Finset.card_compl, Fintype.card_fin]
    let eS : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [k])).symm
    let eC : Fin (n - k) ≃ ↥(Sᶜ) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcompl_card])).symm
    rw [← Finset.card_product]
    refine Finset.card_nbij
      (fun y =>
        (fun i : Fin k => ⟨(y (eS i).val).val - (n - k), by
            have := (y (eS i).val).isLt; have := i.isLt; omega⟩,
         fun j : Fin (n - k) => ⟨if hlt : (y (eC j).val).val < n - k then (y (eC j).val).val else j.val, by
            split_ifs with hlt
            · exact hlt
            · exact j.isLt⟩)) ?_ ?_ ?_
    · -- Maps into permSet k ×ˢ intSet (n - k)
      intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter] at hy
      rcases hy with ⟨hy_poly, hSmax⟩
      have hpoly : isPoly n (fun i => (y i).val) := by simpa [polySet] using hy_poly
      have htight : ∑ i ∈ S, (y i).val = bound n k := by change ∑ i ∈ S, (y i).val = bound n S.card; rw [← hSmax]; exact hSmax_tight y hy_poly
      -- First: for every i ∈ S, n - k ≤ y i
      have hge_S : ∀ i ∈ S, n - k ≤ (y i).val := by
        intro i hi
        have h1 := hpoly (S.erase i); dsimp only at h1
        rw [Finset.card_erase_of_mem hi] at h1
        change ∑ j ∈ S.erase i, (y j).val ≤ bound n (k - 1) at h1
        have h2 : ∑ j ∈ S, (y j).val = (y i).val + ∑ j ∈ S.erase i, (y j).val :=
          (Finset.add_sum_erase _ _ hi).symm
        have hk1 : 1 ≤ k := Finset.card_pos.mpr ⟨i, hi⟩
        have hb : bound n k = bound n (k - 1) + (n - k) := by
          have : k = (k - 1) + 1 := by omega
          conv_lhs => rw [this, bound_succ]
          congr 1; omega
        omega
      -- Second: for every nonempty B ⊆ Sᶜ, ∑_{j ∈ B} y j < bound (n - k) B.card
      have hint_C : ∀ B : Finset (Fin n), B ⊆ Sᶜ → B.Nonempty →
          ∑ j ∈ B, (y j).val < bound (n - k) B.card := by
        intro B hB hBne
        have hdisj : Disjoint S B := Disjoint.mono_right hB disjoint_compl_right
        have h1 := hpoly (S ∪ B); dsimp only at h1
        rw [Finset.sum_union hdisj, Finset.card_union_of_disjoint hdisj, htight] at h1
        change bound n k + ∑ j ∈ B, (y j).val ≤ bound n (k + B.card) at h1; rw [bound_add] at h1
        have hne_tight : ¬ tight y (S ∪ B) := by
          intro ht
          have hsub := hSmax_sub y hy_poly (S ∪ B) ht
          rw [hSmax] at hsub
          rcases hBne with ⟨b, hb⟩
          have hbS : b ∈ S := hsub (Finset.mem_union_right S hb)
          exact (Finset.mem_compl.mp (hB hb)) hbS
        dsimp only [tight] at hne_tight
        rw [Finset.sum_union hdisj, Finset.card_union_of_disjoint hdisj, htight] at hne_tight
        change ¬ (bound n k + ∑ j ∈ B, (y j).val = bound n (k + B.card)) at hne_tight; rw [bound_add] at hne_tight
        omega
      have hlt_C : ∀ j : Fin (n - k), (y (eC j).val).val < n - k := by
        intro j
        have h := hint_C {(eC j).val} (Finset.singleton_subset_iff.mpr (eC j).2) (Finset.singleton_nonempty _)
        simp only [Finset.sum_singleton, Finset.card_singleton, bound, Finset.range_one,
                   Finset.sum_singleton, Nat.sub_zero] at h
        omega
      simp only [Finset.mem_coe, Finset.mem_product, permSet, intSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · -- isPoly k on eS
        intro A
        let A' : Finset (Fin n) := A.map ⟨fun i => (eS i).val, fun _ _ h => eS.injective (Subtype.ext h)⟩
        have hA'_sub : A' ⊆ S := by
          intro x hx; simp only [A', Finset.mem_map, Function.Embedding.coeFn_mk] at hx
          rcases hx with ⟨i, _, rfl⟩; exact (eS i).2
        have hA'_card : A'.card = A.card := Finset.card_map _
        have hsum_A : ∑ i ∈ A, ((y (eS i).val).val - (n - k)) + A.card * (n - k) = ∑ x ∈ A', (y x).val := by
          rw [Finset.sum_map]
          have : A.card * (n - k) = ∑ _i ∈ A, (n - k) := by simp
          rw [this, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hge_S (eS i).val (eS i).2)
        -- ∑_{A'} y = ∑_S y - ∑_{S \ A'} y ≥ bound n k - bound n (k - |A|) ? No, we want UPPER bound!
        -- Wait: ∑_{A'} y ≤ bound n |A'|! Wait: that gives bound n |A| - |A|*(n - k), which IS bound k |A|!
        have hbound_shift : bound n A.card = bound k A.card + A.card * (n - k) := by
          have hk_le : k ≤ n := by simpa [k] using Finset.card_le_univ S
          have hA_le : A.card ≤ k := by simpa using Finset.card_le_univ A
          unfold bound
          have : A.card * (n - k) = ∑ _i ∈ Finset.range A.card, (n - k) := by simp
          rw [this, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi; omega
        have hpoly_A' := hpoly A'; dsimp only at hpoly_A' ⊢
        rw [hA'_card] at hpoly_A'
        omega
      · -- ∑_{Fin k} = bound k k
        have hsum_all : ∑ i : Fin k, ((y (eS i).val).val - (n - k)) + k * (n - k) = ∑ x ∈ S, (y x).val := by
          have h1 : ∑ x ∈ S, (y x).val = ∑ i : Fin k, (y (eS i).val).val := by
            rw [← Finset.sum_attach S (fun x => (y x).val)]
            exact (Equiv.sum_comp eS (fun x : S => (y x.val).val)).symm
          rw [h1]
          have : k * (n - k) = ∑ _i : Fin k, (n - k) := by simp
          rw [this, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hge_S (eS i).val (eS i).2)
        have hbound_shift : bound n k = bound k k + k * (n - k) := by
          have hk_le : k ≤ n := by simpa [k] using Finset.card_le_univ S
          unfold bound
          have : k * (n - k) = ∑ _i ∈ Finset.range k, (n - k) := by simp
          rw [this, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi; omega
        dsimp only; omega
      · -- isInterior (n - k) on eC
        intro B hBne
        let B' : Finset (Fin n) := B.map ⟨fun j => (eC j).val, fun _ _ h => eC.injective (Subtype.ext h)⟩
        have hB'_sub : B' ⊆ Sᶜ := by
          intro x hx; simp only [B', Finset.mem_map, Function.Embedding.coeFn_mk] at hx
          rcases hx with ⟨j, _, rfl⟩; exact (eC j).2
        have hB'_card : B'.card = B.card := Finset.card_map _
        have hB'_ne : B'.Nonempty := hBne.map
        have hsum_B : ∑ j ∈ B, (if hlt : (y (eC j).val).val < n - k then (y (eC j).val).val else j.val) =
            ∑ x ∈ B', (y x).val := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun j _ => dif_pos (hlt_C j)
        have h := hint_C B' hB'_sub hB'_ne
        rw [hB'_card, ← hsum_B] at h
        exact h
    · -- Injective
      intro y₁ hy₁ y₂ hy₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hy₁ hy₂
      have hge1 : ∀ i ∈ S, n - k ≤ (y₁ i).val := by
        intro i hi
        have hpoly : isPoly n (fun i => (y₁ i).val) := by simpa [polySet] using hy₁.1
        have htight : ∑ j ∈ S, (y₁ j).val = bound n k := by change ∑ j ∈ S, (y₁ j).val = bound n S.card; rw [← hy₁.2]; exact hSmax_tight y₁ hy₁.1
        have h1 := hpoly (S.erase i); dsimp only at h1; rw [Finset.card_erase_of_mem hi] at h1; change ∑ j ∈ S.erase i, (y₁ j).val ≤ bound n (k - 1) at h1
        have h2 := (Finset.add_sum_erase S (fun j => (y₁ j).val) hi).symm
        have hk1 : 1 ≤ k := Finset.card_pos.mpr ⟨i, hi⟩
        have hb : bound n k = bound n (k - 1) + (n - k) := by
          have : k = (k - 1) + 1 := by omega
          conv_lhs => rw [this, bound_succ]
          congr 1; omega
        omega
      have hge2 : ∀ i ∈ S, n - k ≤ (y₂ i).val := by
        intro i hi
        have hpoly : isPoly n (fun i => (y₂ i).val) := by simpa [polySet] using hy₂.1
        have htight : ∑ j ∈ S, (y₂ j).val = bound n k := by change ∑ j ∈ S, (y₂ j).val = bound n S.card; rw [← hy₂.2]; exact hSmax_tight y₂ hy₂.1
        have h1 := hpoly (S.erase i); dsimp only at h1; rw [Finset.card_erase_of_mem hi] at h1; change ∑ j ∈ S.erase i, (y₂ j).val ≤ bound n (k - 1) at h1
        have h2 := (Finset.add_sum_erase S (fun j => (y₂ j).val) hi).symm
        have hk1 : 1 ≤ k := Finset.card_pos.mpr ⟨i, hi⟩
        have hb : bound n k = bound n (k - 1) + (n - k) := by
          have : k = (k - 1) + 1 := by omega
          conv_lhs => rw [this, bound_succ]
          congr 1; omega
        omega
      have hlt_aux : ∀ y ∈ polySet n, Smax y = S → ∀ x ∈ Sᶜ, (y x).val < n - k := by
        intro y hy hSm x hx
        have hpoly : isPoly n (fun i => (y i).val) := by simpa [polySet] using hy
        have htight : ∑ j ∈ S, (y j).val = bound n k := by change ∑ j ∈ S, (y j).val = bound n S.card; rw [← hSm]; exact hSmax_tight y hy
        have hnotS : x ∉ S := Finset.mem_compl.mp hx
        have h1 := hpoly (insert x S); dsimp only at h1
        rw [Finset.sum_insert hnotS, Finset.card_insert_of_notMem hnotS, htight] at h1
        change (y x).val + bound n k ≤ bound n (k + 1) at h1; rw [bound_succ] at h1
        have hne : ¬ tight y (insert x S) := by
          intro ht; have := hSmax_sub y hy (insert x S) ht; rw [hSm] at this
          exact hnotS (this (Finset.mem_insert_self x S))
        dsimp only [tight] at hne
        rw [Finset.sum_insert hnotS, Finset.card_insert_of_notMem hnotS, htight] at hne
        change ¬ ((y x).val + bound n k = bound n (k + 1)) at hne; rw [bound_succ] at hne
        omega
      simp only [Prod.mk.injEq] at heq
      ext x
      by_cases hx : x ∈ S
      · set i := eS.symm ⟨x, hx⟩
        have hi : (eS i).val = x := congrArg Subtype.val (eS.apply_symm_apply ⟨x, hx⟩)
        have h := congrArg Fin.val (congrFun heq.1 i)
        dsimp only at h
        rw [hi] at h
        have := hge1 x hx; have := hge2 x hx; omega
      · have hxC : x ∈ Sᶜ := Finset.mem_compl.mpr hx
        set j := eC.symm ⟨x, hxC⟩
        have hj : (eC j).val = x := congrArg Subtype.val (eC.apply_symm_apply ⟨x, hxC⟩)
        have h := congrArg Fin.val (congrFun heq.2 j)
        dsimp only at h
        rw [hj] at h
        have h1 := hlt_aux y₁ hy₁.1 hy₁.2 x hxC
        have h2 := hlt_aux y₂ hy₂.1 hy₂.2 x hxC
        rw [dif_pos h1, dif_pos h2] at h
        exact h
    · -- Surjective
      rintro ⟨p, q⟩ hpq
      simp only [Finset.mem_coe, Finset.mem_product, permSet, intSet, Finset.mem_filter,
                 Finset.mem_univ, true_and] at hpq
      rcases hpq with ⟨⟨hp_poly, hp_sum⟩, hq_int⟩
      let y : Fin n → Fin n := fun x =>
        if hx : x ∈ S then
          ⟨(p (eS.symm ⟨x, hx⟩)).val + (n - k), by have := (p (eS.symm ⟨x, hx⟩)).isLt; omega⟩
        else
          ⟨(q (eC.symm ⟨x, Finset.mem_compl.mpr hx⟩)).val, by
            have := (q (eC.symm ⟨x, Finset.mem_compl.mpr hx⟩)).isLt; omega⟩
      have hy_S : ∀ x (hx : x ∈ S), (y x).val = (p (eS.symm ⟨x, hx⟩)).val + (n - k) := by
        intro x hx; simp [y, hx]
      have hy_C : ∀ x (hx : x ∉ S), (y x).val = (q (eC.symm ⟨x, Finset.mem_compl.mpr hx⟩)).val := by
        intro x hx; simp [y, hx]
      -- Check sum on S = bound n k
      have hsum_S : ∑ x ∈ S, (y x).val = bound n k := by
        have h1 : ∑ x ∈ S, (y x).val = ∑ i : Fin k, ((p i).val + (n - k)) := by
          rw [← Finset.sum_attach S (fun x => (y x).val)]
          change ∑ x : ↥S, (y x.val).val = _
          rw [← Equiv.sum_comp eS (fun x : ↥S => (y x.val).val)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hy_S (eS i).val (eS i).2, Equiv.symm_apply_apply]
        rw [h1, Finset.sum_add_distrib, hp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have hk_le : k ≤ n := by simpa [k] using Finset.card_le_univ S
        unfold bound
        have : k * (n - k) = ∑ _i ∈ Finset.range k, (n - k) := by simp
        rw [this, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi; omega
      -- Check isPoly n y and tight y T → T ⊆ S!
      have hy_check : ∀ T : Finset (Fin n),
          ∑ x ∈ T, (y x).val ≤ bound n T.card ∧
          (∑ x ∈ T, (y x).val = bound n T.card → T ⊆ S) := by
        intro T
        set A := T ∩ S
        set B := T \ S
        have hdisj : Disjoint A B := (Finset.disjoint_sdiff_inter T S).symm
        have hunion : A ∪ B = T := by ext x; simp [A, B]; tauto
        have hcard : A.card + B.card = T.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        -- Bound ∑_{A} y ≤ bound k A.card + A.card * (n - k) = bound n A.card
        have hA_bound : ∑ x ∈ A, (y x).val ≤ bound k A.card + A.card * (n - k) := by
          let A' : Finset (Fin k) := A.attach.map ⟨fun x => eS.symm ⟨x.val, (Finset.mem_inter.mp x.2).2⟩,
            fun x₁ x₂ h => by
              have := congrArg (fun t => (eS t).val) h
              simp only [Equiv.apply_symm_apply] at this
              exact Subtype.ext this⟩
          have hA'_card : A'.card = A.card := by simp [A']
          have hsumA : ∑ x ∈ A, (y x).val = (∑ i ∈ A', (p i).val) + A.card * (n - k) := by
            rw [← Finset.sum_attach A (fun x => (y x).val), Finset.sum_map]
            have : A.card * (n - k) = ∑ _x ∈ A.attach, (n - k) := by simp
            rw [this, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => hy_S x.val (Finset.mem_inter.mp x.2).2
          rw [hsumA]
          have := hp_poly A'; dsimp only at this; rw [hA'_card] at this; omega
        -- Bound ∑_{B} y ≤ bound (n - k) B.card (strict if B.Nonempty)
        have hB_bound : (B = ∅ → ∑ x ∈ B, (y x).val = 0) ∧
            (B.Nonempty → ∑ x ∈ B, (y x).val < bound (n - k) B.card) := by
          refine ⟨fun h => by simp [h], fun hBne => ?_⟩
          let B' : Finset (Fin (n - k)) := B.attach.map
            ⟨fun x => eC.symm ⟨x.val, Finset.mem_compl.mpr (Finset.mem_sdiff.mp x.2).2⟩,
             fun x₁ x₂ h => by
               have := congrArg (fun t => (eC t).val) h
               simp only [Equiv.apply_symm_apply] at this
               exact Subtype.ext this⟩
          have hB'_card : B'.card = B.card := by simp [B']
          have hB'_ne : B'.Nonempty := by
            rcases hBne with ⟨b, hb⟩
            exact ⟨eC.symm ⟨b, Finset.mem_compl.mpr (Finset.mem_sdiff.mp hb).2⟩, Finset.mem_map.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩⟩
          have hsumB : ∑ x ∈ B, (y x).val = ∑ j ∈ B', (q j).val := by
            rw [← Finset.sum_attach B (fun x => (y x).val), Finset.sum_map]
            refine Finset.sum_congr rfl fun x _ => hy_C x.val (Finset.mem_sdiff.mp x.2).2
          rw [hsumB]
          have := hq_int B' hB'_ne; rwa [hB'_card] at this
        -- Combine: bound k |A| + |A|*(n-k) + bound (n-k) |B| ≤ bound n (|A| + |B|) = bound n |T|!
        have hcomb_bound : bound k A.card + A.card * (n - k) + bound (n - k) B.card ≤ bound n T.card := by
          have hA_le : A.card ≤ k := Finset.card_le_card Finset.inter_subset_right
          have hk_le : k ≤ n := by simpa [k] using Finset.card_le_univ S
          have h1 : bound k A.card + A.card * (n - k) = bound n A.card := by
            unfold bound
            have : A.card * (n - k) = ∑ _i ∈ Finset.range A.card, (n - k) := by simp
            rw [this, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_range] at hi; omega
          rw [h1, ← hcard, bound_add]
          have h2 : bound (n - k) B.card ≤ bound (n - A.card) B.card := by
            unfold bound; refine Finset.sum_le_sum fun i _ => by omega
          omega
        have hsumT : ∑ x ∈ T, (y x).val = ∑ x ∈ A, (y x).val + ∑ x ∈ B, (y x).val := by
          rw [← hunion, Finset.sum_union hdisj]
        rcases B.eq_empty_or_nonempty with hBe | hBne
        · rw [hsumT, hB_bound.1 hBe, add_zero]
          have hB0 : B.card = 0 := by simp [hBe]
          have hAB : T ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hBe
          refine ⟨by rw [hB0, bound_zero, add_zero] at hcomb_bound; omega, fun _ => hAB⟩
        · have hlt := hB_bound.2 hBne
          rw [hsumT]
          refine ⟨by omega, fun heq => by omega⟩
      have hy_poly : y ∈ polySet n := by simp only [polySet, Finset.mem_filter, Finset.mem_univ, true_and]; exact fun T => (hy_check T).1
      have hy_Smax : Smax y = S := by
        apply Finset.Subset.antisymm
        · exact (hy_check (Smax y)).2 (hSmax_tight y hy_poly)
        · exact hSmax_sub y hy_poly S hsum_S
      refine ⟨y, Finset.mem_filter.mpr ⟨hy_poly, hy_Smax⟩, ?_⟩
      ext i
      · dsimp only
        rw [hy_S (eS i).val (eS i).2, Equiv.symm_apply_apply, Nat.add_sub_cancel]
      · dsimp only
        rw [hy_C (eC i).val (Finset.mem_compl.mp (eC i).2), Equiv.symm_apply_apply, dif_pos (q i).isLt]
  -- Sum hfiber over all S : Finset (Fin n) grouped by S.card!
  rw [hpart]
  calc ∑ S : Finset (Fin n), ((polySet n).filter fun y => Smax y = S).card
      = ∑ S : Finset (Fin n), (permSet S.card).card * (intSet (n - S.card)).card :=
        Finset.sum_congr rfl fun S _ => hfiber S
    _ = ∑ k ∈ Finset.range (n + 1), ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
          (permSet S.card).card * (intSet (n - S.card)).card := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin n) => S.card)]
        intro S _; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S))
    _ = ∑ k ∈ Finset.range (n + 1), n.choose k * (permSet k).card * (intSet (n - k)).card := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hconst : ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
            (permSet S.card).card * (intSet (n - S.card)).card =
            ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k)).card *
              ((permSet k).card * (intSet (n - k)).card) := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [(Finset.mem_filter.mp hS).2]
        rw [hconst, ← mul_assoc]
        congr 2
        have hpow : ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k)) =
            Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
          ext S; simp [Finset.mem_powersetCard]
        rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private def delta2 {n : ℕ} (z : Fin n → Fin n) (S : Finset (Fin n)) : ℤ :=
  ((∑ i ∈ S, (z i).val : ℕ) : ℤ) - (bound n S.card : ℤ)

private def maxDelta2 {n : ℕ} (z : Fin n → Fin n) : ℤ :=
  (Finset.univ : Finset (Finset (Fin n))).sup' ⟨∅, Finset.mem_univ ∅⟩ (delta2 z)

private def smax2 {n : ℕ} (z : Fin n → Fin n) : Finset (Fin n) :=
  (Finset.univ.filter fun S : Finset (Fin n) => delta2 z S = maxDelta2 z).biUnion id

/-- Bijection 2: `n^n = ∑_{k=0}^n C(n, k) * |polySet k| * |intSet (n - k)|`. -/
lemma pow_self_eq_conv (n : ℕ) :
    n ^ n =
      ∑ k ∈ Finset.range (n + 1), n.choose k * (polySet k).card * (intSet (n - k)).card := by
  -- Work on (Fin n → Fin n), which has cardinality n^n!
  have hcard_all : (Finset.univ : Finset (Fin n → Fin n)).card = n ^ n := by
    simp
  rw [← hcard_all]
  let delta := @delta2 n
  let M := @maxDelta2 n
  let Smax := @smax2 n
  have hM_ge : ∀ z S, delta z S ≤ M z := fun z S => Finset.le_sup' (delta2 z) (Finset.mem_univ S)
  have hSmax_max : ∀ z, delta z (Smax z) = M z := by
    intro z
    have hne : (Finset.univ.filter fun S : Finset (Fin n) => delta z S = M z).Nonempty := by
      obtain ⟨S, _, hS⟩ := Finset.exists_mem_eq_sup' ⟨∅, Finset.mem_univ ∅⟩ (delta2 z)
      exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS.symm⟩⟩
    have hunion : ∀ T : Finset (Finset (Fin n)), T.Nonempty →
        (∀ S ∈ T, delta z S = M z) → delta z (T.biUnion id) = M z := by
      intro T hTne hT
      induction T using Finset.induction_on with
      | empty => exact absurd hTne Finset.not_nonempty_empty
      | @insert A T hAT ih =>
        rw [Finset.biUnion_insert, id_eq]
        rcases T.eq_empty_or_nonempty with rfl | hT'ne
        · simpa using hT A (Finset.mem_insert_self A ∅)
        · have hA := hT A (Finset.mem_insert_self A T)
          have hB := ih hT'ne (fun S hS => hT S (Finset.mem_insert_of_mem hS))
          have hsup := delta_supermodular (fun i => (z i).val) A (T.biUnion id)
          have h1 := hM_ge z (A ∪ T.biUnion id)
          have h2 := hM_ge z (A ∩ T.biUnion id)
          dsimp only [delta, delta2] at hA hB h1 h2 hsup ⊢
          omega
    exact hunion _ hne (fun S hS => (Finset.mem_filter.mp hS).2)
  have hSmax_sub : ∀ z S, delta z S = M z → S ⊆ Smax z := fun z S hS =>
    Finset.subset_biUnion_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)
  -- Partition univ by Smax z
  have hpart : (Finset.univ : Finset (Fin n → Fin n)).card =
      ∑ S : Finset (Fin n), ((Finset.univ : Finset (Fin n → Fin n)).filter fun z => Smax z = S).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext z; simp
    · intro S₁ _ S₂ _ hne
      refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
      rw [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  have hfiber : ∀ S : Finset (Fin n),
      ((Finset.univ : Finset (Fin n → Fin n)).filter fun z => Smax z = S).card =
      (polySet S.card).card * (intSet (n - S.card)).card := by
    intro S
    set k := S.card
    have hcompl_card : Sᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin]
    let eS : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [k])).symm
    let eC : Fin (n - k) ≃ ↥(Sᶜ) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcompl_card])).symm
    rw [← Finset.card_product]
    refine Finset.card_nbij
      (fun z =>
        (fun i : Fin k => ⟨if hlt : n - 1 - (z (eS i).val).val < k then n - 1 - (z (eS i).val).val else i.val,
            by split_ifs with hlt; exact hlt; exact i.isLt⟩,
         fun j : Fin (n - k) => ⟨if hlt : (z (eC j).val).val < n - k then (z (eC j).val).val else j.val,
            by split_ifs with hlt; exact hlt; exact j.isLt⟩)) ?_ ?_ ?_
    · -- Maps into polySet k ×ˢ intSet (n - k)
      intro z hz
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hmax : ∀ T, delta z T ≤ delta z S := fun T => hz ▸ hSmax_max z ▸ hM_ge z T
      have hstrict : ∀ T, ¬ T ⊆ S → delta z T < delta z S := by
        intro T hnot
        have hle := hmax T
        by_contra hge
        have heq : delta z T = M z := by rw [← hSmax_max z, hz]; omega
        exact hnot (hz ▸ hSmax_sub z T heq)
      have hpoly_S : ∀ A : Finset (Fin n), A ⊆ S →
          ∑ i ∈ A, (n - 1 - (z i).val) ≤ bound k A.card := by
        intro A hA
        have h1 := hmax (S \ A)
        have hsum_split : ∑ i ∈ S, (z i).val = ∑ i ∈ S \ A, (z i).val + ∑ i ∈ A, (z i).val := by
          rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hA]
        have hcard_sdiff : (S \ A).card = k - A.card := Finset.card_sdiff_of_subset hA
        dsimp only [delta, delta2] at h1; rw [hcard_sdiff] at h1
        change ((∑ i ∈ S \ A, (z i).val : ℕ) : ℤ) - (bound n (k - A.card) : ℤ) ≤ ((∑ i ∈ S, (z i).val : ℕ) : ℤ) - (bound n k : ℤ) at h1
        have hA_le : A.card ≤ k := Finset.card_le_card hA
        have hk_le : k ≤ n := by simpa [k] using Finset.card_le_univ S
        have hsum_flip : ∑ i ∈ A, (n - 1 - (z i).val) + ∑ i ∈ A, (z i).val = A.card * (n - 1) := by
          rw [← Finset.sum_add_distrib]
          calc ∑ i ∈ A, (n - 1 - (z i).val + (z i).val)
              = ∑ _i ∈ A, (n - 1) := Finset.sum_congr rfl fun i _ => by have := (z i).isLt; omega
            _ = A.card * (n - 1) := by simp
        have hsub := bound_sub_eq hA_le hk_le
        have hbm : bound n (k - A.card) ≤ bound n k := bound_mono (Nat.sub_le k A.card)
        omega
      have hlt_S : ∀ i : Fin k, n - 1 - (z (eS i).val).val < k := by
        intro i
        have h := hpoly_S {(eS i).val} (Finset.singleton_subset_iff.mpr (eS i).2)
        simp only [Finset.sum_singleton, Finset.card_singleton, bound, Finset.range_one,
                   Finset.sum_singleton, Nat.sub_zero] at h
        have := i.isLt; omega
      have hint_C : ∀ B : Finset (Fin n), B ⊆ Sᶜ → B.Nonempty →
          ∑ j ∈ B, (z j).val < bound (n - k) B.card := by
        intro B hB hBne
        have hdisj : Disjoint S B := Disjoint.mono_right hB disjoint_compl_right
        have hnot : ¬ (S ∪ B) ⊆ S := by
          intro hsub; rcases hBne with ⟨b, hb⟩
          exact (Finset.mem_compl.mp (hB hb)) (hsub (Finset.mem_union_right S hb))
        have h1 := hstrict (S ∪ B) hnot
        dsimp only [delta, delta2] at h1; rw [Finset.sum_union hdisj, Finset.card_union_of_disjoint hdisj] at h1
        change ((∑ i ∈ S, (z i).val + ∑ j ∈ B, (z j).val : ℕ) : ℤ) - (bound n (k + B.card) : ℤ) < ((∑ i ∈ S, (z i).val : ℕ) : ℤ) - (bound n k : ℤ) at h1
        rw [bound_add] at h1
        omega
      have hlt_C : ∀ j : Fin (n - k), (z (eC j).val).val < n - k := by
        intro j
        have h := hint_C {(eC j).val} (Finset.singleton_subset_iff.mpr (eC j).2) (Finset.singleton_nonempty _)
        simp only [Finset.sum_singleton, Finset.card_singleton, bound, Finset.range_one,
                   Finset.sum_singleton, Nat.sub_zero] at h
        omega
      simp only [Finset.mem_coe, Finset.mem_product, polySet, intSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro A
        let A' : Finset (Fin n) := A.map ⟨fun i => (eS i).val, fun _ _ h => eS.injective (Subtype.ext h)⟩
        have hA'_sub : A' ⊆ S := by
          intro x hx; simp only [A', Finset.mem_map, Function.Embedding.coeFn_mk] at hx
          rcases hx with ⟨i, _, rfl⟩; exact (eS i).2
        have h := hpoly_S A' hA'_sub
        rw [Finset.card_map, Finset.sum_map] at h
        convert h using 1
        refine Finset.sum_congr rfl fun i _ => by dsimp only; exact dif_pos (hlt_S i)
      · intro B hBne
        let B' : Finset (Fin n) := B.map ⟨fun j => (eC j).val, fun _ _ h => eC.injective (Subtype.ext h)⟩
        have hB'_sub : B' ⊆ Sᶜ := by
          intro x hx; simp only [B', Finset.mem_map, Function.Embedding.coeFn_mk] at hx
          rcases hx with ⟨j, _, rfl⟩; exact (eC j).2
        have h := hint_C B' hB'_sub hBne.map
        rw [Finset.card_map, Finset.sum_map] at h
        convert h using 1
        refine Finset.sum_congr rfl fun j _ => by dsimp only; exact dif_pos (hlt_C j)
    · -- Injective
      intro z₁ hz₁ z₂ hz₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
      have hlt_S_aux : ∀ z, Smax z = S → ∀ x ∈ S, n - 1 - (z x).val < k := by
        intro z hSm x hx
        have h1 : delta2 z (S.erase x) ≤ delta2 z S := by
          have h1' := hM_ge z (S.erase x)
          have h2' := hSmax_max z
          rw [hSm] at h2'
          exact h1'.trans_eq h2'.symm
        have hsum := (Finset.add_sum_erase S (fun i => (z i).val) hx).symm
        have hk1 : 1 ≤ k := Finset.card_pos.mpr ⟨x, hx⟩
        have hcard_e : (S.erase x).card = k - 1 := by rw [Finset.card_erase_of_mem hx]
        have hb : bound n k = bound n (k - 1) + (n - k) := by
          have : k = (k - 1) + 1 := by omega
          conv_lhs => rw [this, bound_succ]
          congr 1; omega
        unfold delta2 at h1
        rw [hcard_e] at h1
        change ((∑ i ∈ S.erase x, (z i).val : ℕ) : ℤ) - (bound n (k - 1) : ℤ) ≤
               ((∑ i ∈ S, (z i).val : ℕ) : ℤ) - (bound n k : ℤ) at h1
        have := (z x).isLt; omega
      have hlt_C_aux : ∀ z, Smax z = S → ∀ x ∈ Sᶜ, (z x).val < n - k := by
        intro z hSm x hx
        have hnotS : x ∉ S := Finset.mem_compl.mp hx
        have hle : delta2 z (insert x S) ≤ delta2 z S := by
          have h1' := hM_ge z (insert x S)
          have h2' := hSmax_max z
          rw [hSm] at h2'
          exact h1'.trans_eq h2'.symm
        have hne : delta2 z (insert x S) ≠ delta2 z S := by
          intro heq
          have h2' := hSmax_max z
          rw [hSm] at h2'
          have : insert x S ⊆ Smax z := hSmax_sub z (insert x S) (heq.trans h2')
          rw [hSm] at this; exact hnotS (this (Finset.mem_insert_self x S))
        unfold delta2 at hle hne
        rw [Finset.sum_insert hnotS, Finset.card_insert_of_notMem hnotS] at hle hne
        change (((z x).val + ∑ i ∈ S, (z i).val : ℕ) : ℤ) - (bound n (k + 1) : ℤ) ≤
               ((∑ i ∈ S, (z i).val : ℕ) : ℤ) - (bound n k : ℤ) at hle
        change (((z x).val + ∑ i ∈ S, (z i).val : ℕ) : ℤ) - (bound n (k + 1) : ℤ) ≠
               ((∑ i ∈ S, (z i).val : ℕ) : ℤ) - (bound n k : ℤ) at hne
        rw [bound_succ] at hle hne
        omega
      simp only [Prod.mk.injEq] at heq
      ext x
      by_cases hx : x ∈ S
      · set i := eS.symm ⟨x, hx⟩
        have hi : (eS i).val = x := congrArg Subtype.val (eS.apply_symm_apply ⟨x, hx⟩)
        have h := congrArg Fin.val (congrFun heq.1 i)
        dsimp only at h; rw [hi] at h
        have h1 := hlt_S_aux z₁ hz₁ x hx
        have h2 := hlt_S_aux z₂ hz₂ x hx
        simp only [h1, h2, ↓reduceDIte] at h
        have := (z₁ x).isLt; have := (z₂ x).isLt; omega
      · have hxC : x ∈ Sᶜ := Finset.mem_compl.mpr hx
        set j := eC.symm ⟨x, hxC⟩
        have hj : (eC j).val = x := congrArg Subtype.val (eC.apply_symm_apply ⟨x, hxC⟩)
        have h := congrArg Fin.val (congrFun heq.2 j)
        dsimp only at h; rw [hj] at h
        have h1 := hlt_C_aux z₁ hz₁ x hxC
        have h2 := hlt_C_aux z₂ hz₂ x hxC
        simp only [h1, h2, ↓reduceDIte] at h
        exact h
    · -- Surjective
      rintro ⟨w, u⟩ hwu
      simp only [Finset.mem_coe, Finset.mem_product, polySet, intSet, Finset.mem_filter,
                 Finset.mem_univ, true_and] at hwu
      rcases hwu with ⟨hw_poly, hu_int⟩
      let z : Fin n → Fin n := fun x =>
        if hx : x ∈ S then
          ⟨n - 1 - (w (eS.symm ⟨x, hx⟩)).val, by
            have := x.isLt; omega⟩
        else
          ⟨(u (eC.symm ⟨x, Finset.mem_compl.mpr hx⟩)).val, by
            have := (u (eC.symm ⟨x, Finset.mem_compl.mpr hx⟩)).isLt; omega⟩
      have hz_S : ∀ x (hx : x ∈ S), (z x).val = n - 1 - (w (eS.symm ⟨x, hx⟩)).val := by
        intro x hx; simp [z, hx]
      have hz_C : ∀ x (hx : x ∉ S), (z x).val = (u (eC.symm ⟨x, Finset.mem_compl.mpr hx⟩)).val := by
        intro x hx; simp [z, hx]
      -- Verify delta z T ≤ delta z S for all T, and equality implies T ⊆ S!
      have hcheck : ∀ T : Finset (Fin n), delta z T ≤ delta z S ∧ (delta z T = delta z S → T ⊆ S) := by
        intro T
        set A := S \ T
        set B := T \ S
        -- By supermodularity: delta z T + delta z S ≤ delta z (T ∪ S) + delta z (T ∩ S)
        -- = delta z (S ∪ B) + delta z (S \ A)!
        have hsup := delta_supermodular (fun i => (z i).val) T S
        have hTU : T ∪ S = S ∪ B := by ext x; simp [B]; tauto
        have hTI : T ∩ S = S \ A := by ext x; simp [A]; tauto
        rw [hTU, hTI] at hsup
        -- 1) delta z (S \ A) ≤ delta z S
        have h1 : delta z (S \ A) ≤ delta z S := by
          have hA_sub : A ⊆ S := Finset.sdiff_subset
          have hsum_split : ∑ i ∈ S, (z i).val = ∑ i ∈ S \ A, (z i).val + ∑ i ∈ A, (z i).val := by
            rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hA_sub]
          let A' : Finset (Fin k) := A.attach.map
            ⟨fun x => eS.symm ⟨x.val, hA_sub x.2⟩, fun x₁ x₂ h => by
              have := congrArg (fun t => (eS t).val) h
              simp only [Equiv.apply_symm_apply] at this; exact Subtype.ext this⟩
          have hA'_card : A'.card = A.card := by simp [A']
          have hsum_A : ∑ i ∈ A, (z i).val + ∑ i ∈ A', (w i).val = A.card * (n - 1) := by
            rw [← Finset.sum_attach A (fun i => (z i).val), Finset.sum_map, ← Finset.sum_add_distrib]
            calc ∑ x ∈ A.attach, ((z x.val).val + (w (eS.symm ⟨x.val, hA_sub x.2⟩)).val)
                = ∑ _x ∈ A.attach, (n - 1) := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [hz_S x.val (hA_sub x.2)]
                  have hlt := (w (eS.symm ⟨x.val, hA_sub x.2⟩)).isLt
                  have hk_le : k ≤ n := by simpa [k] using Finset.card_le_univ S
                  omega
              _ = A.card * (n - 1) := by simp
          have hpw := hw_poly A'; dsimp only at hpw; rw [hA'_card] at hpw
          have hA_le : A.card ≤ k := Finset.card_le_card hA_sub
          have hk_le : k ≤ n := by simpa [k] using Finset.card_le_univ S
          have hsub := bound_sub_eq hA_le hk_le
          have hbm : bound n (k - A.card) ≤ bound n k := bound_mono (Nat.sub_le k A.card)
          dsimp only [delta, delta2]; rw [Finset.card_sdiff_of_subset hA_sub]
          change ((∑ i ∈ S \ A, (z i).val : ℕ) : ℤ) - (bound n (k - A.card) : ℤ) ≤ ((∑ i ∈ S, (z i).val : ℕ) : ℤ) - (bound n k : ℤ)
          have hmul : A.card * (n - 1) = (n - 1) * A.card := Nat.mul_comm _ _
          have hnat : ∑ i ∈ S \ A, (z i).val + bound n k ≤ ∑ i ∈ S, (z i).val + bound n (k - A.card) := by omega
          omega
        -- 2) delta z (S ∪ B) ≤ delta z S, and strict if B.Nonempty
        have h2 : (B = ∅ → delta z (S ∪ B) = delta z S) ∧
            (B.Nonempty → delta z (S ∪ B) < delta z S) := by
          refine ⟨fun h => by simp [h], fun hBne => ?_⟩
          have hdisj : Disjoint S B := Finset.disjoint_sdiff
          let B' : Finset (Fin (n - k)) := B.attach.map
            ⟨fun x => eC.symm ⟨x.val, Finset.mem_compl.mpr (Finset.mem_sdiff.mp x.2).2⟩,
             fun x₁ x₂ h => by
               have := congrArg (fun t => (eC t).val) h
               simp only [Equiv.apply_symm_apply] at this; exact Subtype.ext this⟩
          have hB'_card : B'.card = B.card := by simp [B']
          have hsum_B : ∑ x ∈ B, (z x).val = ∑ j ∈ B', (u j).val := by
            rw [← Finset.sum_attach B (fun x => (z x).val), Finset.sum_map]
            refine Finset.sum_congr rfl fun x _ => hz_C x.val (Finset.mem_sdiff.mp x.2).2
          have hB'_ne : B'.Nonempty := by
            rcases hBne with ⟨b, hb⟩
            exact ⟨eC.symm ⟨b, Finset.mem_compl.mpr (Finset.mem_sdiff.mp hb).2⟩, Finset.mem_map.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩⟩
          have hlt := hu_int B' hB'_ne
          rw [hB'_card, ← hsum_B] at hlt
          dsimp only [delta, delta2]; rw [Finset.sum_union hdisj, Finset.card_union_of_disjoint hdisj]
          change ((∑ i ∈ S, (z i).val + ∑ j ∈ B, (z j).val : ℕ) : ℤ) - (bound n (k + B.card) : ℤ) < ((∑ i ∈ S, (z i).val : ℕ) : ℤ) - (bound n k : ℤ)
          rw [bound_add]; omega
        dsimp only [delta, delta2] at h1 h2 hsup ⊢
        rcases B.eq_empty_or_nonempty with hBe | hBne
        · have := h2.1 hBe
          refine ⟨by omega, fun _ => Finset.sdiff_eq_empty_iff_subset.mp hBe⟩
        · have := h2.2 hBne
          refine ⟨by omega, fun heq => by omega⟩
      have hM_eq : M z = delta z S := by
        apply le_antisymm
        · exact Finset.sup'_le _ _ fun T _ => (hcheck T).1
        · exact hM_ge z S
      have hSmax_eq : Smax z = S := by
        apply Finset.Subset.antisymm
        · exact (hcheck (Smax z)).2 ((hSmax_max z).trans hM_eq)
        · exact hSmax_sub z S hM_eq.symm
      refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hSmax_eq⟩, ?_⟩
      ext i
      · dsimp only
        rw [hz_S (eS i).val (eS i).2, Equiv.symm_apply_apply]
        have hlt := (w i).isLt
        have hk_le : k ≤ n := by simpa [k] using Finset.card_le_univ S
        have hsub : n - 1 - (n - 1 - (w i).val) = (w i).val := by omega
        simp only [hsub, hlt, ↓reduceDIte]
      · dsimp only
        rw [hz_C (eC i).val (Finset.mem_compl.mp (eC i).2), Equiv.symm_apply_apply]
        simp only [(u i).isLt, ↓reduceDIte]
  rw [hpart]
  calc ∑ S : Finset (Fin n), ((Finset.univ : Finset (Fin n → Fin n)).filter fun z => Smax z = S).card
      = ∑ S : Finset (Fin n), (polySet S.card).card * (intSet (n - S.card)).card :=
        Finset.sum_congr rfl fun S _ => hfiber S
    _ = ∑ k ∈ Finset.range (n + 1), ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
          (polySet S.card).card * (intSet (n - S.card)).card := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin n) => S.card)]
        intro S _; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S))
    _ = ∑ k ∈ Finset.range (n + 1), n.choose k * (polySet k).card * (intSet (n - k)).card := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hconst : ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
            (polySet S.card).card * (intSet (n - S.card)).card =
            ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k)).card *
              ((polySet k).card * (intSet (n - k)).card) := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [(Finset.mem_filter.mp hS).2]
        rw [hconst, ← mul_assoc]
        congr 2
        have hpow : ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k)) =
            Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
          ext S; simp [Finset.mem_powersetCard]
        rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ## Section 3: Deletion–contraction proving `|permSet n| = |forestSet n|` -/

/-- Number of edges of multigraph `G` with both endpoints in `S`. -/
def eCount {V : Type*} [DecidableEq V] (G : List (Sym2 V)) (S : Finset V) : ℕ :=
  (G.filter fun e => decide (e.toFinset ⊆ S)).length

lemma eCount_nil {V : Type*} [DecidableEq V] (S : Finset V) : eCount ([] : List (Sym2 V)) S = 0 := rfl

lemma eCount_cons {V : Type*} [DecidableEq V] (e : Sym2 V) (G : List (Sym2 V)) (S : Finset V) :
    eCount (e :: G) S = (if e.toFinset ⊆ S then 1 else 0) + eCount G S := by
  unfold eCount
  simp only [List.filter_cons]
  by_cases h : e.toFinset ⊆ S <;> simp [h, add_comm]

lemma eCount_le_length {V : Type*} [DecidableEq V] (G : List (Sym2 V)) (S : Finset V) :
    eCount G S ≤ G.length :=
  List.length_filter_le _ _

lemma eCount_singleton_eq_zero {V : Type*} [DecidableEq V] {G : List (Sym2 V)}
    (hnd : ∀ e ∈ G, ¬ e.IsDiag) (u : V) : eCount G {u} = 0 := by
  induction G with
  | nil => rfl
  | cons e G' ih =>
    rw [eCount_cons, ih (fun e' he' => hnd e' (List.mem_cons_of_mem e he'))]
    have hnot : ¬ e.toFinset ⊆ {u} := by
      intro hsub
      have hne := hnd e List.mem_cons_self
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.isDiag_iff_proj_eq] at hne
        have ha : a ∈ ({u} : Finset V) := hsub (by simp)
        have hb : b ∈ ({u} : Finset V) := hsub (by simp)
        simp only [Finset.mem_singleton] at ha hb
        exact hne (ha.trans hb.symm)
    simp [hnot]

lemma eCount_supermodular {V : Type*} [DecidableEq V] (G : List (Sym2 V)) (A B : Finset V) :
    eCount G A + eCount G B ≤ eCount G (A ∪ B) + eCount G (A ∩ B) := by
  induction G with
  | nil => simp [eCount_nil]
  | cons e G' ih =>
    simp only [eCount_cons]
    have h1 : (if e.toFinset ⊆ A then 1 else 0) + (if e.toFinset ⊆ B then 1 else 0) ≤
        (if e.toFinset ⊆ A ∪ B then 1 else 0) + (if e.toFinset ⊆ A ∩ B then 1 else 0) := by
      by_cases hA : e.toFinset ⊆ A <;> by_cases hB : e.toFinset ⊆ B
      · have hAB : e.toFinset ⊆ A ∪ B := hA.trans Finset.subset_union_left
        have hAiB : e.toFinset ⊆ A ∩ B := Finset.subset_inter hA hB
        simp [hA, hB, hAB, hAiB]
      · have hAB : e.toFinset ⊆ A ∪ B := hA.trans Finset.subset_union_left
        simp [hA, hB, hAB]
      · have hAB : e.toFinset ⊆ A ∪ B := hB.trans Finset.subset_union_right
        simp [hA, hB, hAB]
      · simp [hA, hB]
    omega

/-- Lattice points of the graphical zonotope `P_Z(G)`. -/
noncomputable def zonotopeSet {V : Type*} [Fintype V] [DecidableEq V] (G : List (Sym2 V)) :
    Finset (V → Fin (G.length + 1)) :=
  open Classical in
  Finset.univ.filter fun y =>
    (∑ w : V, (y w).val = G.length) ∧ ∀ S : Finset V, eCount G S ≤ ∑ w ∈ S, (y w).val

/-- Acyclic index subsets (forests) of multigraph `G`. -/
noncomputable def forestIdxSet {V : Type*} [Fintype V] [DecidableEq V] (G : List (Sym2 V)) :
    Finset (Finset (Fin G.length)) :=
  open Classical in
  Finset.univ.filter fun I =>
    ∀ S : Finset V, S.Nonempty → (I.filter fun i => (G.get i).toFinset ⊆ S).card < S.card

/-- Contraction of edge `s(u, v)` (`u ≠ v`) in `G'`, deleting all parallel copies of `s(u, v)`. -/
def contractMap {V : Type*} [DecidableEq V] (u v : V) (huv : u ≠ v) (x : V) : {w : V // w ≠ v} :=
  if hx : x = v then ⟨u, huv⟩ else ⟨x, hx⟩

def contractEdge {V : Type*} [DecidableEq V] (u v : V) (huv : u ≠ v) (G' : List (Sym2 V)) :
    List (Sym2 {w : V // w ≠ v}) :=
  (G'.filter fun e' => decide (e' ≠ s(u, v))).map (Sym2.map (contractMap u v huv))

lemma contractEdge_no_diag {V : Type*} [DecidableEq V] {u v : V} (huv : u ≠ v) {G' : List (Sym2 V)}
    (hnd : ∀ e ∈ G', ¬ e.IsDiag) :
    ∀ e ∈ contractEdge u v huv G', ¬ e.IsDiag := by
  intro e he
  simp only [contractEdge, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
  rcases he with ⟨e', ⟨he'G, he'ne⟩, rfl⟩
  have hnd' := hnd e' he'G
  induction e' using Sym2.ind with
  | _ a b =>
    simp only [Sym2.map_pair_eq, Sym2.isDiag_iff_proj_eq] at hnd' ⊢
    intro hEq
    have hval := congrArg Subtype.val hEq
    simp only [contractMap] at hval
    split_ifs at hval with ha hb hb
    · exact hnd' (ha.trans hb.symm)
    · apply he'ne; subst ha; subst hval; exact Sym2.eq_swap
    · apply he'ne; subst hb; subst hval; rfl
    · exact hnd' hval

lemma contractEdge_length_add {V : Type*} [DecidableEq V] (u v : V) (huv : u ≠ v)
    (G' : List (Sym2 V)) :
    (contractEdge u v huv G').length + (G'.filter fun e' => decide (e' = s(u, v))).length =
      G'.length := by
  unfold contractEdge
  rw [List.length_map]
  induction G' with
  | nil => rfl
  | cons e' l ih =>
    by_cases h : e' = s(u, v) <;> simp [h] at ih ⊢ <;> omega

/-- Counting edges of `contractEdge u v huv G'` in `T : Finset {w : V // w ≠ v}`. -/
lemma eCount_contract_not_mem {V : Type*} [DecidableEq V] (u v : V) (huv : u ≠ v)
    (G' : List (Sym2 V)) (T : Finset {w : V // w ≠ v}) (huT : ⟨u, huv⟩ ∉ T) :
    eCount (contractEdge u v huv G') T =
      eCount G' (T.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  set S : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
  have huS : u ∉ S := by
    intro h; simp only [S, Finset.mem_map, Function.Embedding.coeFn_mk] at h
    rcases h with ⟨x, hx, hxu⟩
    have : x = ⟨u, huv⟩ := Subtype.ext hxu
    exact huT (this ▸ hx)
  have hvS : v ∉ S := by
    intro h; simp only [S, Finset.mem_map, Function.Embedding.coeFn_mk] at h
    rcases h with ⟨x, _, hxv⟩; exact x.2 hxv
  unfold eCount contractEdge
  rw [List.filter_map, List.length_map, List.filter_filter]
  congr 1
  refine List.filter_congr fun e' _ => ?_
  rw [Bool.eq_iff_iff]; simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
  induction e' using Sym2.ind with
  | _ a b =>
    simp only [Sym2.map_pair_eq, Sym2.toFinset_mk_eq, Finset.insert_subset_iff,
               Finset.singleton_subset_iff]
    constructor
    · rintro ⟨⟨ha, hb⟩, _⟩
      have hav : a ≠ v := by
        intro h; subst h; simp only [contractMap, ↓reduceDIte] at ha; exact huT ha
      have hbv : b ≠ v := by
        intro h; subst h; simp only [contractMap, ↓reduceDIte] at hb; exact huT hb
      simp only [contractMap, dif_neg hav, dif_neg hbv] at ha hb
      exact ⟨Finset.mem_map.mpr ⟨⟨a, hav⟩, ha, rfl⟩, Finset.mem_map.mpr ⟨⟨b, hbv⟩, hb, rfl⟩⟩
    · rintro ⟨ha, hb⟩
      have hav : a ≠ v := fun h => hvS (h ▸ ha)
      have hbv : b ≠ v := fun h => hvS (h ▸ hb)
      have hau : a ≠ u := fun h => huS (h ▸ ha)
      simp only [S, Finset.mem_map, Function.Embedding.coeFn_mk] at ha hb
      rcases ha with ⟨⟨a', ha'⟩, haT, rfl⟩
      rcases hb with ⟨⟨b', hb'⟩, hbT, rfl⟩
      refine ⟨⟨by simpa [contractMap, dif_neg ha'] using haT,
               by simpa [contractMap, dif_neg hb'] using hbT⟩, ?_⟩
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hau h1
      · exact hav h1

lemma eCount_contract_mem {V : Type*} [DecidableEq V] (u v : V) (huv : u ≠ v)
    (G' : List (Sym2 V)) (T : Finset {w : V // w ≠ v}) (huT : ⟨u, huv⟩ ∈ T) :
    eCount (contractEdge u v huv G') T + (G'.filter fun e' => decide (e' = s(u, v))).length =
      eCount G' (insert v (T.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  set S : Finset V := insert v (T.map ⟨Subtype.val, Subtype.val_injective⟩)
  have huS : u ∈ S := Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨u, huv⟩, huT, rfl⟩)
  have hvS : v ∈ S := Finset.mem_insert_self v _
  unfold eCount contractEdge
  rw [List.filter_map, List.length_map, List.filter_filter]
  -- Split G'.filter (· ⊆ S) into those ≠ s(u, v) and those = s(u, v)
  induction G' with
  | nil => rfl
  | cons e' l ih =>
    simp only [List.filter_cons]
    by_cases heq : e' = s(u, v)
    · subst heq
      have hsub : (s(u, v) : Sym2 V).toFinset ⊆ S := by
        simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨huS, hvS⟩
      simp [hsub] at ih ⊢; omega
    · have hiff : (Sym2.map (contractMap u v huv) e').toFinset ⊆ T ↔ e'.toFinset ⊆ S := by
        induction e' using Sym2.ind with
        | _ a b =>
          simp only [Sym2.map_pair_eq, Sym2.toFinset_mk_eq, Finset.insert_subset_iff,
                     Finset.singleton_subset_iff]
          have hmem : ∀ x : V, contractMap u v huv x ∈ T ↔ x ∈ S := by
            intro x
            by_cases hxv : x = v
            · subst hxv; simp [contractMap, huT, hvS]
            · simp only [contractMap, dif_neg hxv, S, Finset.mem_insert, hxv, false_or,
                         Finset.mem_map, Function.Embedding.coeFn_mk]
              constructor
              · intro hx; exact ⟨⟨x, hxv⟩, hx, rfl⟩
              · rintro ⟨⟨x', hx'⟩, hxT, rfl⟩; exact hxT
          rw [hmem a, hmem b]
      by_cases hs : e'.toFinset ⊆ S
      · have hsT : (Sym2.map (contractMap u v huv) e').toFinset ⊆ T := hiff.mpr hs
        simp [heq, hs, hsT] at ih ⊢; omega
      · have hsT : ¬ (Sym2.map (contractMap u v huv) e').toFinset ⊆ T := fun h => hs (hiff.mp h)
        simp [heq, hs, hsT] at ih ⊢; omega

lemma eCount_le_contract_of_u_not_v {V : Type*} [DecidableEq V] (u v : V) (huv : u ≠ v)
    (G' : List (Sym2 V)) (S : Finset V) (hvS : v ∉ S) :
    eCount G' S ≤
      eCount (contractEdge u v huv G') (S.attach.map ⟨fun x => ⟨x.val, fun h => hvS (h ▸ x.2)⟩,
        fun _ _ h => by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)⟩) := by
  set T : Finset {w : V // w ≠ v} :=
    S.attach.map ⟨fun x => ⟨x.val, fun h => hvS (h ▸ x.2)⟩,
      fun _ _ h => by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)⟩
  unfold eCount contractEdge
  rw [List.filter_map, List.length_map, List.filter_filter]
  induction G' with
  | nil => simp
  | cons e' l ih =>
    simp only [List.filter_cons, Function.comp_apply]
    by_cases hsub : e'.toFinset ⊆ S
    · have hne : e' ≠ s(u, v) := by
        intro h; subst h
        have : v ∈ S := hsub (by simp)
        exact hvS this
      have hsubT : (Sym2.map (contractMap u v huv) e').toFinset ⊆ T := by
        induction e' using Sym2.ind with
        | _ a b =>
          simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
          simp only [Sym2.map_pair_eq, Sym2.toFinset_mk_eq, Finset.insert_subset_iff,
                     Finset.singleton_subset_iff]
          have hav : a ≠ v := fun h => hvS (h ▸ hsub.1)
          have hbv : b ≠ v := fun h => hvS (h ▸ hsub.2)
          simp only [contractMap, dif_neg hav, dif_neg hbv, T, Finset.mem_map, Finset.mem_attach,
                     true_and, Function.Embedding.coeFn_mk]
          exact ⟨⟨⟨a, hsub.1⟩, rfl⟩, ⟨⟨b, hsub.2⟩, rfl⟩⟩
      simp [hsub, hne, hsubT] at ih ⊢; omega
    · by_cases h2 : (Sym2.map (contractMap u v huv) e').toFinset ⊆ T ∧ e' ≠ s(u, v)
      · simp [hsub, h2.1, h2.2] at ih ⊢; omega
      · simp [hsub] at ih ⊢; by_cases h3 : (Sym2.map (contractMap u v huv) e').toFinset ⊆ T <;> by_cases h4 : e' = s(u, v) <;> simp [h3, h4] <;> omega

/-- Deletion–contraction for `zonotopeSet`. -/
lemma zonotopeSet_del_contr {V : Type*} [Fintype V] [DecidableEq V]
    (u v : V) (huv : u ≠ v) (G' : List (Sym2 V)) (hnd : ∀ e ∈ G', ¬ e.IsDiag) :
    (zonotopeSet (s(u, v) :: G')).card =
      (zonotopeSet G').card + (zonotopeSet (contractEdge u v huv G')).card := by
  set G := s(u, v) :: G'
  set Gc := contractEdge u v huv G'
  set r : ℕ := (G'.filter fun e' => decide (e' = s(u, v))).length + 1
  have hr_len : Gc.length + r = G.length := by
    have := contractEdge_length_add u v huv G'
    simp only [G, Gc, r, List.length_cons]; omega
  -- Split zonotopeSet G into those with y - 1_u ∈ zonotopeSet G' and the rest!
  let isDel (y : V → Fin (G.length + 1)) : Prop :=
    1 ≤ (y u).val ∧ ∀ S : Finset V, u ∈ S → v ∉ S → eCount G' S < ∑ w ∈ S, (y w).val
  have hsplit : (zonotopeSet G).card =
      ((zonotopeSet G).filter isDel).card + ((zonotopeSet G).filter (fun y => ¬ isDel y)).card :=
    (Finset.card_filter_add_card_filter_not (s := zonotopeSet G) (p := isDel)).symm
  rw [hsplit]
  congr 1
  · -- Bijection: zonotopeSet G' ≃ (zonotopeSet G).filter isDel via y ↦ y + 1_u
    symm
    refine Finset.card_nbij
      (fun y : V → Fin (G'.length + 1) => fun w : V =>
        if w = u then ⟨(y w).val + 1, by have := (y w).isLt; simp only [G, List.length_cons]; omega⟩
        else ⟨(y w).val, by have := (y w).isLt; simp only [G, List.length_cons]; omega⟩) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_coe, zonotopeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rcases hy with ⟨hsum, hsub⟩
      have hsum_add : ∑ w : V, (if w = u then (y w).val + 1 else (y w).val) = G.length := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        have hrest : ∑ w ∈ Finset.univ.erase u, (if w = u then (y w).val + 1 else (y w).val) =
            ∑ w ∈ Finset.univ.erase u, (y w).val :=
          Finset.sum_congr rfl fun w hw => if_neg (Finset.mem_erase.mp hw).1
        rw [if_pos rfl, hrest]
        have htot := Finset.add_sum_erase Finset.univ (fun w => (y w).val) (Finset.mem_univ u)
        simp only [G, List.length_cons]; omega
      have hval_eq : ∀ S : Finset V,
          ∑ w ∈ S, (if w = u then (⟨(y w).val + 1, by have := (y w).isLt; simp only [G, List.length_cons]; omega⟩ : Fin (G.length + 1))
                    else ⟨(y w).val, by have := (y w).isLt; simp only [G, List.length_cons]; omega⟩).val =
          ∑ w ∈ S, (if w = u then (y w).val + 1 else (y w).val) :=
        fun S => Finset.sum_congr rfl fun w _ => by split_ifs <;> rfl
      refine ⟨⟨by rw [hval_eq]; exact hsum_add, fun S => ?_⟩, ?_, ?_⟩
      · rw [eCount_cons, hval_eq]
        by_cases huS : u ∈ S
        · have hS : ∑ w ∈ S, (if w = u then (y w).val + 1 else (y w).val) = (∑ w ∈ S, (y w).val) + 1 := by
            rw [← Finset.add_sum_erase _ _ huS, ← Finset.add_sum_erase S (fun w => (y w).val) huS]
            have hr : ∑ w ∈ S.erase u, (if w = u then (y w).val + 1 else (y w).val) =
                ∑ w ∈ S.erase u, (y w).val :=
              Finset.sum_congr rfl fun w hw => if_neg (Finset.mem_erase.mp hw).1
            rw [if_pos rfl, hr]; omega
          have := hsub S
          rw [hS]; split_ifs <;> omega
        · have hnot : ¬ (s(u, v) : Sym2 V).toFinset ⊆ S := fun h => huS (h (by simp))
          have hS : ∑ w ∈ S, (if w = u then (y w).val + 1 else (y w).val) = ∑ w ∈ S, (y w).val :=
            Finset.sum_congr rfl fun w hw => if_neg (by intro h; subst h; exact huS hw)
          have := hsub S
          rw [hS, if_neg hnot]; omega
      · simp
      · intro S huS _
        have hS : ∑ w ∈ S, (if w = u then (y w).val + 1 else (y w).val) = (∑ w ∈ S, (y w).val) + 1 := by
          rw [← Finset.add_sum_erase _ _ huS, ← Finset.add_sum_erase S (fun w => (y w).val) huS]
          have hr : ∑ w ∈ S.erase u, (if w = u then (y w).val + 1 else (y w).val) =
              ∑ w ∈ S.erase u, (y w).val :=
            Finset.sum_congr rfl fun w hw => if_neg (Finset.mem_erase.mp hw).1
          rw [if_pos rfl, hr]; omega
        have := hsub S
        rw [hval_eq, hS]; omega
    · intro y₁ _ y₂ _ heq
      ext w
      have h := congrArg Fin.val (congrFun heq w)
      dsimp only at h
      by_cases hw : w = u
      · subst hw; simp only [↓reduceIte] at h; omega
      · simp only [if_neg hw] at h; exact h
    · intro z hz
      unfold zonotopeSet at hz
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨⟨hsum, hsub⟩, ⟨hzu, hstrict⟩⟩
      let y : V → Fin (G'.length + 1) := fun w =>
        if hw : w = u then ⟨(z w).val - 1, by
          have hle : (z w).val ≤ ∑ x : V, (z x).val :=
            Finset.single_le_sum (f := fun x => (z x).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
          simp only [G, List.length_cons] at hsum; omega⟩
        else ⟨(z w).val, by
          have hle : (z w).val + (z u).val ≤ ∑ x : V, (z x).val := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
            have := Finset.single_le_sum (f := fun x => (z x).val) (fun _ _ => Nat.zero_le _)
              (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)
            omega
          simp only [G, List.length_cons] at hsum; omega⟩
      refine ⟨y, ?_, ?_⟩
      · simp only [Finset.mem_coe, zonotopeSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, fun S => ?_⟩
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
          have hrest : ∑ w ∈ Finset.univ.erase u, (y w).val = ∑ w ∈ Finset.univ.erase u, (z w).val :=
            Finset.sum_congr rfl fun w hw => by simp only [y, dif_neg (Finset.mem_erase.mp hw).1]
          have htot := Finset.add_sum_erase Finset.univ (fun w => (z w).val) (Finset.mem_univ u)
          simp only [y, dif_pos rfl, hrest]
          simp only [G, List.length_cons] at hsum; omega
        · by_cases huS : u ∈ S
          · have hS : ∑ w ∈ S, (y w).val + 1 = ∑ w ∈ S, (z w).val := by
              rw [← Finset.add_sum_erase _ _ huS, ← Finset.add_sum_erase S (fun w => (z w).val) huS]
              have hr : ∑ w ∈ S.erase u, (y w).val = ∑ w ∈ S.erase u, (z w).val :=
                Finset.sum_congr rfl fun w hw => by simp only [y, dif_neg (Finset.mem_erase.mp hw).1]
              simp only [y, dif_pos rfl, hr]; omega
            by_cases hvS : v ∈ S
            · have h1 := hsub S
              rw [eCount_cons] at h1
              have hboth : (s(u, v) : Sym2 V).toFinset ⊆ S := by
                simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
                exact ⟨huS, hvS⟩
              rw [if_pos hboth] at h1; omega
            · have h1 := hstrict S huS hvS; omega
          · have hS : ∑ w ∈ S, (y w).val = ∑ w ∈ S, (z w).val :=
              Finset.sum_congr rfl fun w hw => by have hne : w ≠ u := fun h => huS (h ▸ hw); simp [y, hne]
            have h1 := hsub S
            rw [eCount_cons] at h1
            have hnot : ¬ (s(u, v) : Sym2 V).toFinset ⊆ S := fun h => huS (h (by simp))
            rw [if_neg hnot, zero_add] at h1
            omega
      · ext w
        by_cases hw : w = u
        · subst hw; simp only [y, ↓reduceIte, dif_pos rfl]; omega
        · simp only [y, if_neg hw, dif_neg hw]
  · -- Bijection: (zonotopeSet G).filter (¬ isDel) ≃ zonotopeSet Gc
    let u' : {w : V // w ≠ v} := ⟨u, huv⟩
    -- Notice: if y ∈ zonotopeSet G and ¬ isDel y, then ∃ S, u ∈ S ∧ v ∉ S ∧ ∑_S y = eCount G' S!
    have htight_of_not_del : ∀ y ∈ zonotopeSet G, ¬ isDel y →
        ∃ S : Finset V, u ∈ S ∧ v ∉ S ∧ ∑ w ∈ S, (y w).val = eCount G' S := by
      intro y hy hndel
      simp only [zonotopeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      by_cases hyu : 1 ≤ (y u).val
      · simp only [isDel, hyu, true_and, not_forall, not_lt] at hndel
        rcases hndel with ⟨S, huS, hvS, hle⟩
        have hge := hy.2 S
        rw [eCount_cons] at hge
        have hnot : ¬ (s(u, v) : Sym2 V).toFinset ⊆ S := fun h => hvS (h (by simp))
        rw [if_neg hnot, zero_add] at hge
        exact ⟨S, huS, hvS, by omega⟩
      · refine ⟨{u}, Finset.mem_singleton_self u, fun h => huv (Finset.mem_singleton.mp h).symm, ?_⟩
        rw [Finset.sum_singleton, eCount_singleton_eq_zero hnd u]; omega
    -- Also for any y ∈ zonotopeSet G, y u + y v ≥ r!
    have huv_ge_r : ∀ y ∈ zonotopeSet G, r ≤ (y u).val + (y v).val := by
      intro y hy
      simp only [zonotopeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have h1 := hy.2 {u, v}
      rw [Finset.sum_pair huv, eCount_cons] at h1
      have hboth : (s(u, v) : Sym2 V).toFinset ⊆ ({u, v} : Finset V) := by rw [Sym2.toFinset_mk_eq]
      rw [if_pos hboth] at h1
      have hge_r : (G'.filter fun e' => decide (e' = s(u, v))).length ≤ eCount G' {u, v} := by
        have hgen : ∀ L : List (Sym2 V), (L.filter fun e' => decide (e' = s(u, v))).length ≤ eCount L {u, v} := by
          intro L
          induction L with
          | nil => simp [eCount_nil]
          | cons e' l ih =>
            rw [eCount_cons]
            by_cases h : e' = s(u, v)
            · subst h; simp [hboth]; omega
            · simp [h]; omega
        exact hgen G'
      omega
    refine Finset.card_nbij
      (fun y : V → Fin (G.length + 1) => fun x : {w : V // w ≠ v} =>
        if x = u' then
          ⟨if hlt : (y u).val + (y v).val - r < Gc.length + 1 then (y u).val + (y v).val - r else 0,
            by split_ifs <;> omega⟩
        else
          ⟨if hlt : (y x.val).val < Gc.length + 1 then (y x.val).val else 0,
            by split_ifs <;> omega⟩) ?_ ?_ ?_
    · -- Maps into zonotopeSet Gc
      intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter] at hy
      rcases hy with ⟨hyG, _⟩
      have hge_r := huv_ge_r y hyG
      simp only [zonotopeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hyG
      rcases hyG with ⟨hsum, hsub⟩
      have hsum_uv : (y u).val + (y v).val ≤ G.length := by
        have h1 := Finset.sum_le_univ_sum_of_nonneg (s := ({u, v} : Finset V)) (f := fun w => (y w).val) (fun _ => Nat.zero_le _)
        rw [Finset.sum_pair huv, hsum] at h1; exact h1
      have hlt_u' : (y u).val + (y v).val - r < Gc.length + 1 := by omega
      have hlt_other : ∀ x : {w : V // w ≠ v}, x ≠ u' → (y x.val).val < Gc.length + 1 := by
        intro x hxu
        have hxuv : x.val ∉ ({u, v} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hxu (Subtype.ext h), x.2⟩
        have h3 : (y x.val).val + ((y u).val + (y v).val) ≤ G.length := by
          have h1 := Finset.sum_le_univ_sum_of_nonneg (s := insert x.val ({u, v} : Finset V)) (f := fun w => (y w).val) (fun _ => Nat.zero_le _)
          rw [Finset.sum_insert hxuv, Finset.sum_pair huv, hsum] at h1; exact h1
        omega
      simp only [Finset.mem_coe, zonotopeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, fun T => ?_⟩
      · -- Total sum = Gc.length
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u')]
        have hrest : ∑ x ∈ Finset.univ.erase u',
            (if x = u' then (⟨if hlt : (y u).val + (y v).val - r < Gc.length + 1 then (y u).val + (y v).val - r else 0, by split_ifs <;> omega⟩ : Fin (Gc.length + 1))
             else ⟨if hlt : (y x.val).val < Gc.length + 1 then (y x.val).val else 0, by split_ifs <;> omega⟩).val =
            ∑ w ∈ (Finset.univ.erase u).erase v, (y w).val := by
          refine Finset.sum_nbij (fun x => x.val) ?_ ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
            exact ⟨x.2, fun h => hx (Subtype.ext h)⟩
          · intro x₁ _ x₂ _ h; exact Subtype.ext h
          · intro w hw
            simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hw
            exact ⟨⟨w, hw.1⟩, by simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]; exact fun h => hw.2 (congrArg Subtype.val h), rfl⟩
          · intro x hx
            have hne : x ≠ u' := (Finset.mem_erase.mp hx).1
            simp only [if_neg hne, dif_pos (hlt_other x hne)]
        rw [hrest, if_pos rfl]
        dsimp only; rw [dif_pos hlt_u']
        have htot : (y v).val + ((y u).val + ∑ w ∈ (Finset.univ.erase u).erase v, (y w).val) = G.length := by
          have h1 := Finset.add_sum_erase Finset.univ (fun w => (y w).val) (Finset.mem_univ u)
          have h2 := Finset.add_sum_erase (Finset.univ.erase u) (fun w => (y w).val)
            (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)
          omega
        omega
      · -- Subset inequality for T
        by_cases huT : u' ∈ T
        · have hS := hsub (insert v (T.map ⟨Subtype.val, Subtype.val_injective⟩))
          rw [eCount_cons] at hS
          have hboth : (s(u, v) : Sym2 V).toFinset ⊆ insert v (T.map ⟨Subtype.val, Subtype.val_injective⟩) := by
            simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
            exact ⟨Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u', huT, rfl⟩), Finset.mem_insert_self v _⟩
          rw [if_pos hboth, ← eCount_contract_mem u v huv G' T huT] at hS
          have hv_not : v ∉ T.map ⟨Subtype.val, Subtype.val_injective⟩ := by
            intro h; rcases Finset.mem_map.mp h with ⟨x, _, hxv⟩; exact x.2 hxv
          rw [Finset.sum_insert hv_not, Finset.sum_map] at hS
          rw [← Finset.add_sum_erase _ _ huT] at hS ⊢
          have hrest : ∑ x ∈ T.erase u',
              (if x = u' then (⟨if hlt : (y u).val + (y v).val - r < Gc.length + 1 then (y u).val + (y v).val - r else 0, by split_ifs <;> omega⟩ : Fin (Gc.length + 1))
               else ⟨if hlt : (y x.val).val < Gc.length + 1 then (y x.val).val else 0, by split_ifs <;> omega⟩).val =
              ∑ x ∈ T.erase u', (y x.val).val :=
            Finset.sum_congr rfl fun x hx => by
              have hne : x ≠ u' := (Finset.mem_erase.mp hx).1
              simp only [if_neg hne, dif_pos (hlt_other x hne)]
          rw [hrest, if_pos rfl]
          dsimp only at hS ⊢; rw [dif_pos hlt_u']
          simp only [r, Gc, u', Function.Embedding.coeFn_mk] at hS hge_r ⊢; omega
        · have hS := hsub (T.map ⟨Subtype.val, Subtype.val_injective⟩)
          rw [eCount_cons] at hS
          have hnot : ¬ (s(u, v) : Sym2 V).toFinset ⊆ T.map ⟨Subtype.val, Subtype.val_injective⟩ := by
            intro h; rw [Sym2.toFinset_mk_eq] at h
            have hv : v ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩ := h (by simp)
            rcases Finset.mem_map.mp hv with ⟨x, _, hxv⟩; exact x.2 hxv
          rw [if_neg hnot, zero_add, ← eCount_contract_not_mem u v huv G' T huT, Finset.sum_map] at hS
          have hrest : ∑ x ∈ T,
              (if x = u' then (⟨if hlt : (y u).val + (y v).val - r < Gc.length + 1 then (y u).val + (y v).val - r else 0, by split_ifs <;> omega⟩ : Fin (Gc.length + 1))
               else ⟨if hlt : (y x.val).val < Gc.length + 1 then (y x.val).val else 0, by split_ifs <;> omega⟩).val =
              ∑ x ∈ T, (y x.val).val :=
            Finset.sum_congr rfl fun x hx => by
              have hne : x ≠ u' := fun h => huT (h ▸ hx)
              simp only [if_neg hne, dif_pos (hlt_other x hne)]
          rw [hrest]; exact hS
    · -- Injective!
      intro y₁ hy₁ y₂ hy₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hy₁ hy₂
      have hge1 := huv_ge_r y₁ hy₁.1
      have hge2 := huv_ge_r y₂ hy₂.1
      have hmem1 := hy₁.1; have hmem2 := hy₂.1
      simp only [zonotopeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem1 hmem2
      have hlt_u1 : (y₁ u).val + (y₁ v).val - r < Gc.length + 1 := by
        have : (y₁ u).val + (y₁ v).val ≤ G.length := by
          have h1 := Finset.sum_le_univ_sum_of_nonneg (s := ({u, v} : Finset V)) (f := fun w => (y₁ w).val) (fun _ => Nat.zero_le _)
          rw [Finset.sum_pair huv, hmem1.1] at h1; exact h1
        omega
      have hlt_u2 : (y₂ u).val + (y₂ v).val - r < Gc.length + 1 := by
        have : (y₂ u).val + (y₂ v).val ≤ G.length := by
          have h1 := Finset.sum_le_univ_sum_of_nonneg (s := ({u, v} : Finset V)) (f := fun w => (y₂ w).val) (fun _ => Nat.zero_le _)
          rw [Finset.sum_pair huv, hmem2.1] at h1; exact h1
        omega
      have hlt_o1 : ∀ x : {w : V // w ≠ v}, x ≠ u' → (y₁ x.val).val < Gc.length + 1 := by
        intro x hxu
        have hxuv : x.val ∉ ({u, v} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hxu (Subtype.ext h), x.2⟩
        have : (y₁ x.val).val + ((y₁ u).val + (y₁ v).val) ≤ G.length := by
          have h1 := Finset.sum_le_univ_sum_of_nonneg (s := insert x.val ({u, v} : Finset V)) (f := fun w => (y₁ w).val) (fun _ => Nat.zero_le _)
          rw [Finset.sum_insert hxuv, Finset.sum_pair huv, hmem1.1] at h1; exact h1
        omega
      have hlt_o2 : ∀ x : {w : V // w ≠ v}, x ≠ u' → (y₂ x.val).val < Gc.length + 1 := by
        intro x hxu
        have hxuv : x.val ∉ ({u, v} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hxu (Subtype.ext h), x.2⟩
        have : (y₂ x.val).val + ((y₂ u).val + (y₂ v).val) ≤ G.length := by
          have h1 := Finset.sum_le_univ_sum_of_nonneg (s := insert x.val ({u, v} : Finset V)) (f := fun w => (y₂ w).val) (fun _ => Nat.zero_le _)
          rw [Finset.sum_insert hxuv, Finset.sum_pair huv, hmem2.1] at h1; exact h1
        omega
      have hother : ∀ w : V, w ≠ u → w ≠ v → (y₁ w).val = (y₂ w).val := by
        intro w hwu hwv
        have hx : (⟨w, hwv⟩ : {x : V // x ≠ v}) ≠ u' := fun h => hwu (congrArg Subtype.val h)
        have h := congrArg Fin.val (congrFun heq ⟨w, hwv⟩)
        simp only [if_neg hx, dif_pos (hlt_o1 ⟨w, hwv⟩ hx), dif_pos (hlt_o2 ⟨w, hwv⟩ hx)] at h
        exact h
      have hsum_uv_eq : (y₁ u).val + (y₁ v).val = (y₂ u).val + (y₂ v).val := by
        have h := congrArg Fin.val (congrFun heq u')
        simp only [↓reduceIte, dif_pos hlt_u1, dif_pos hlt_u2] at h
        omega
      -- Use tight subsets S₁ for y₁ and S₂ for y₂ to prove y₁ u = y₂ u!
      obtain ⟨S₁, hu1, hv1, hS1⟩ := htight_of_not_del y₁ hy₁.1 hy₁.2
      obtain ⟨S₂, hu2, hv2, hS2⟩ := htight_of_not_del y₂ hy₂.1 hy₂.2
      have hy1_le_y2 : (y₁ u).val ≤ (y₂ u).val := by
        have h2 := hmem2.2 S₁
        rw [eCount_cons, if_neg (fun h => hv1 (h (by simp))), zero_add] at h2
        rw [← Finset.add_sum_erase _ _ hu1] at hS1 h2
        have hr : ∑ w ∈ S₁.erase u, (y₁ w).val = ∑ w ∈ S₁.erase u, (y₂ w).val :=
          Finset.sum_congr rfl fun w hw =>
            hother w (Finset.mem_erase.mp hw).1 (fun h => hv1 (h ▸ (Finset.mem_erase.mp hw).2))
        omega
      have hy2_le_y1 : (y₂ u).val ≤ (y₁ u).val := by
        have h1 := hmem1.2 S₂
        rw [eCount_cons, if_neg (fun h => hv2 (h (by simp))), zero_add] at h1
        rw [← Finset.add_sum_erase _ _ hu2] at hS2 h1
        have hr : ∑ w ∈ S₂.erase u, (y₂ w).val = ∑ w ∈ S₂.erase u, (y₁ w).val :=
          Finset.sum_congr rfl fun w hw =>
            (hother w (Finset.mem_erase.mp hw).1 (fun h => hv2 (h ▸ (Finset.mem_erase.mp hw).2))).symm
        omega
      ext w
      by_cases hwu : w = u
      · subst hwu; omega
      · by_cases hwv : w = v
        · subst hwv; omega
        · exact hother w hwu hwv
    · -- Surjective!
      intro yb hyb
      simp only [Finset.mem_coe, zonotopeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hyb
      rcases hyb with ⟨hyb_sum, hyb_sub⟩
      -- Define yu = max_{S : u ∈ S, v ∉ S} (eCount G' S - ∑_{w ∈ S \ {u}} yb w) (in ℤ, ≥ 0)
      let Cand : Finset (Finset V) := Finset.univ.filter fun S => u ∈ S ∧ v ∉ S
      have hCand_ne : Cand.Nonempty :=
        ⟨{u}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self u,
          fun h => huv (Finset.mem_singleton.mp h).symm⟩⟩
      let valS (S : Finset V) : ℤ :=
        (eCount G' S : ℤ) - (∑ w ∈ S.erase u, if hw : w = v then (0 : ℤ) else ((yb ⟨w, hw⟩).val : ℤ))
      set yuZ : ℤ := Cand.sup' hCand_ne valS
      have hyuZ_ge : ∀ S ∈ Cand, valS S ≤ yuZ := fun S hS => Finset.le_sup' valS hS
      obtain ⟨S₀, hS₀_mem, hS₀_eq⟩ := Finset.exists_mem_eq_sup' hCand_ne valS
      have hS₀_uv : u ∈ S₀ ∧ v ∉ S₀ := (Finset.mem_filter.mp hS₀_mem).2
      have hyuZ_nn : 0 ≤ yuZ := by
        have h := hyuZ_ge {u} (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self u,
          fun h => huv (Finset.mem_singleton.mp h).symm⟩)
        simp only [valS, eCount_singleton_eq_zero hnd u, Finset.erase_singleton,
                   Finset.sum_empty, sub_zero, Nat.cast_zero] at h
        exact h
      have hyuZ_le : yuZ ≤ ((yb u').val : ℤ) := by
        change Cand.sup' hCand_ne valS ≤ ((yb u').val : ℤ)
        rw [hS₀_eq]
        set T₀ : Finset {w : V // w ≠ v} :=
          S₀.attach.map ⟨fun x => ⟨x.val, fun h => hS₀_uv.2 (h ▸ x.2)⟩,
            fun _ _ h => by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)⟩
        have hu'T₀ : u' ∈ T₀ := Finset.mem_map.mpr ⟨⟨u, hS₀_uv.1⟩, Finset.mem_attach _ _, rfl⟩
        have h1 := eCount_le_contract_of_u_not_v u v huv G' S₀ hS₀_uv.2
        have h2 := hyb_sub T₀
        have hsum_T₀ : ∑ x ∈ T₀, (yb x).val = (yb u').val +
            ∑ w ∈ S₀.erase u, (if hw : w = v then 0 else (yb ⟨w, hw⟩).val) := by
          rw [← Finset.add_sum_erase _ _ hu'T₀]
          congr 1
          refine Finset.sum_nbij (fun x => x.val) ?_ ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_coe, Finset.mem_erase, T₀, Finset.mem_map, Finset.mem_attach,
                       true_and, Function.Embedding.coeFn_mk] at hx ⊢
            rcases hx with ⟨hne, ⟨⟨w, hw⟩, rfl⟩⟩
            exact ⟨fun h => hne (Subtype.ext h), hw⟩
          · intro x₁ _ x₂ _ h; exact Subtype.ext h
          · intro w hw
            simp only [Finset.mem_coe, Finset.mem_erase] at hw
            have hwv : w ≠ v := fun h => hS₀_uv.2 (h ▸ hw.2)
            refine ⟨⟨w, hwv⟩, ?_, rfl⟩
            simp only [Finset.mem_coe, Finset.mem_erase, T₀, Finset.mem_map, Finset.mem_attach,
                       true_and, Function.Embedding.coeFn_mk]
            exact ⟨fun h => hw.1 (congrArg Subtype.val h), ⟨w, hw.2⟩, rfl⟩
          · intro x hx
            simp only [dif_neg x.2]
        have hcast : ((∑ w ∈ S₀.erase u, if hw : w = v then 0 else (yb ⟨w, hw⟩).val : ℕ) : ℤ) =
            ∑ w ∈ S₀.erase u, if hw : w = v then (0 : ℤ) else ((yb ⟨w, hw⟩).val : ℤ) := by
          push_cast; refine Finset.sum_congr rfl fun w _ => by split_ifs <;> rfl
        have hnat : eCount G' S₀ ≤ (yb u').val + ∑ w ∈ S₀.erase u, (if hw : w = v then 0 else (yb ⟨w, hw⟩).val) := by
          have h1' : eCount G' S₀ ≤ eCount Gc T₀ := h1
          omega
        dsimp only [valS]; rw [← hcast]; omega
      set yu : ℕ := yuZ.toNat
      have hyu_eq : (yu : ℤ) = yuZ := Int.toNat_of_nonneg hyuZ_nn
      have hyu_le : yu ≤ (yb u').val := by omega
      let yv : ℕ := (yb u').val + r - yu
      have hyv_add : yu + yv = (yb u').val + r := by omega
      have hyb_le : ∀ x : {w : V // w ≠ v}, (yb x).val ≤ Gc.length := fun x =>
        (Finset.single_le_sum (f := fun w => (yb w).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)).trans_eq hyb_sum
      let y : V → Fin (G.length + 1) := fun w =>
        if hwu : w = u then ⟨yu, by have := hyb_le u'; omega⟩
        else if hwv : w = v then ⟨yv, by have := hyb_le u'; omega⟩
        else ⟨(yb ⟨w, hwv⟩).val, by have := hyb_le ⟨w, hwv⟩; omega⟩
      have hy_u : (y u).val = yu := by simp [y]
      have hy_v : (y v).val = yv := by simp [y, huv.symm]
      have hy_o : ∀ w (hwu : w ≠ u) (hwv : w ≠ v), (y w).val = (yb ⟨w, hwv⟩).val := by
        intro w hwu hwv; simp [y, hwu, hwv]
      -- Check sum of y = G.length
      have hy_sum : ∑ w : V, (y w).val = G.length := by
        have h1 := Finset.add_sum_erase Finset.univ (fun w => (y w).val) (Finset.mem_univ u)
        have h2 := Finset.add_sum_erase (Finset.univ.erase u) (fun w => (y w).val)
          (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)
        have hrest : ∑ w ∈ (Finset.univ.erase u).erase v, (y w).val =
            ∑ x ∈ Finset.univ.erase u', (yb x).val := by
          symm
          refine Finset.sum_nbij (fun x => x.val) ?_ ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
            exact ⟨x.2, fun h => hx (Subtype.ext h)⟩
          · intro x₁ _ x₂ _ h; exact Subtype.ext h
          · intro w hw
            simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hw
            exact ⟨⟨w, hw.1⟩, by simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]; exact fun h => hw.2 (congrArg Subtype.val h), rfl⟩
          · intro x hx
            exact (hy_o x.val (fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)) x.2).symm
        have h3 := Finset.add_sum_erase Finset.univ (fun x => (yb x).val) (Finset.mem_univ u')
        omega
      -- Check subset inequalities for y in the 3 easy cases first:
      have hy_sub_easy : ∀ A : Finset V, (v ∉ A ∨ u ∈ A) → eCount G A ≤ ∑ w ∈ A, (y w).val := by
        intro A hA
        by_cases huA : u ∈ A
        · by_cases hvA : v ∈ A
          · -- Both u, v ∈ A
            set T : Finset {w : V // w ≠ v} :=
              (A.erase v).attach.map ⟨fun x => ⟨x.val, (Finset.mem_erase.mp x.2).1⟩,
                fun _ _ h => by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)⟩
            have hu'T : u' ∈ T :=
              Finset.mem_map.mpr ⟨⟨u, Finset.mem_erase.mpr ⟨huv, huA⟩⟩, Finset.mem_attach _ _, rfl⟩
            have hA_eq : insert v (T.map ⟨Subtype.val, Subtype.val_injective⟩) = A := by
              ext w
              simp only [Finset.mem_insert, T, Finset.mem_map, Finset.mem_attach, true_and,
                         Function.Embedding.coeFn_mk]
              by_cases hwv : w = v
              · subst hwv; simp [hvA]
              · simp only [hwv, false_or]
                constructor
                · rintro ⟨_, ⟨⟨w', hw'⟩, rfl⟩, rfl⟩; exact (Finset.mem_erase.mp hw').2
                · intro hwA; exact ⟨⟨w, hwv⟩, ⟨⟨w, Finset.mem_erase.mpr ⟨hwv, hwA⟩⟩, rfl⟩, rfl⟩
            have h1 := hyb_sub T
            have h2 := eCount_contract_mem u v huv G' T hu'T
            rw [hA_eq] at h2
            rw [eCount_cons]
            have hboth : (s(u, v) : Sym2 V).toFinset ⊆ A := by
              simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
              exact ⟨huA, hvA⟩
            rw [if_pos hboth]
            have hsumA : ∑ w ∈ A, (y w).val = ∑ x ∈ T, (yb x).val + r := by
              rw [← Finset.add_sum_erase _ _ huA,
                  ← Finset.add_sum_erase (A.erase u) (fun w => (y w).val) (Finset.mem_erase.mpr ⟨huv.symm, hvA⟩),
                  ← Finset.add_sum_erase T (fun x => (yb x).val) hu'T]
              have hrest : ∑ w ∈ (A.erase u).erase v, (y w).val = ∑ x ∈ T.erase u', (yb x).val := by
                symm
                refine Finset.sum_nbij (fun x => x.val) ?_ ?_ ?_ ?_
                · intro x hx
                  simp only [Finset.mem_coe, Finset.mem_erase, T, Finset.mem_map, Finset.mem_attach,
                             true_and, Function.Embedding.coeFn_mk] at hx ⊢
                  rcases hx with ⟨hne, ⟨⟨w, hw⟩, rfl⟩⟩
                  exact ⟨(Finset.mem_erase.mp hw).1, fun h => hne (Subtype.ext h), (Finset.mem_erase.mp hw).2⟩
                · intro x₁ _ x₂ _ h; exact Subtype.ext h
                · intro w hw
                  simp only [Finset.mem_coe, Finset.mem_erase] at hw
                  refine ⟨⟨w, hw.1⟩, ?_, rfl⟩
                  simp only [Finset.mem_coe, Finset.mem_erase, T, Finset.mem_map, Finset.mem_attach,
                             true_and, Function.Embedding.coeFn_mk]
                  exact ⟨fun h => hw.2.1 (congrArg Subtype.val h), ⟨w, Finset.mem_erase.mpr ⟨hw.1, hw.2.2⟩⟩, rfl⟩
                · intro x hx
                  exact (hy_o x.val (fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)) x.2).symm
              rw [hy_u, hy_v, hrest]; omega
            dsimp only [Gc, r] at h1 hsumA; omega
          · -- u ∈ A, v ∉ A: by definition of yu!
            have hmem : A ∈ Cand := Finset.mem_filter.mpr ⟨Finset.mem_univ A, huA, hvA⟩
            have hle := hyuZ_ge A hmem
            rw [eCount_cons, if_neg (fun h => hvA (h (by simp))), zero_add]
            rw [← Finset.add_sum_erase _ _ huA, hy_u]
            have hcast : ((∑ w ∈ A.erase u, (y w).val : ℕ) : ℤ) =
                ∑ w ∈ A.erase u, if hw : w = v then (0 : ℤ) else ((yb ⟨w, hw⟩).val : ℤ) := by
              push_cast
              refine Finset.sum_congr rfl fun w hw => ?_
              have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
              have hwv : w ≠ v := fun h => hvA (h ▸ (Finset.mem_erase.mp hw).2)
              rw [dif_neg hwv, hy_o w hwu hwv]
            dsimp only [valS] at hle; rw [← hcast, ← hyu_eq] at hle
            have hle' : (eCount G' A : ℤ) ≤ ((yu + ∑ w ∈ A.erase u, (y w).val : ℕ) : ℤ) := by rw [Nat.cast_add]; linarith
            exact_mod_cast hle'
        · -- u ∉ A, v ∉ A
          have hvA : v ∉ A := hA.resolve_right huA
          set T : Finset {w : V // w ≠ v} :=
            A.attach.map ⟨fun x => ⟨x.val, fun h => hvA (h ▸ x.2)⟩,
              fun _ _ h => by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)⟩
          have hu'T : u' ∉ T := by
            intro h; rcases Finset.mem_map.mp h with ⟨⟨w, hw⟩, _, heq⟩
            have hwu : w = u := congrArg Subtype.val heq; exact huA (hwu ▸ hw)
          have hA_eq : T.map ⟨Subtype.val, Subtype.val_injective⟩ = A := by
            ext w; simp only [T, Finset.mem_map, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨_, ⟨⟨w', hw'⟩, rfl⟩, rfl⟩; exact hw'
            · intro hwA; exact ⟨⟨w, fun h => hvA (h ▸ hwA)⟩, ⟨⟨w, hwA⟩, rfl⟩, rfl⟩
          have h1 := hyb_sub T
          rw [eCount_contract_not_mem u v huv G' T hu'T, hA_eq] at h1
          rw [eCount_cons, if_neg (fun h => huA (h (by simp))), zero_add]
          have hsumA : ∑ w ∈ A, (y w).val = ∑ x ∈ T, (yb x).val := by
            symm
            refine Finset.sum_nbij (fun x => x.val) ?_ ?_ ?_ ?_
            · intro x hx
              simp only [Finset.mem_coe, T, Finset.mem_map, Finset.mem_attach, true_and,
                         Function.Embedding.coeFn_mk] at hx
              rcases hx with ⟨⟨w, hw⟩, rfl⟩; exact hw
            · intro x₁ _ x₂ _ h; exact Subtype.ext h
            · intro w hw
              refine ⟨⟨w, fun h => hvA (h ▸ hw)⟩, ?_, rfl⟩
              simp only [Finset.mem_coe, T, Finset.mem_map, Finset.mem_attach, true_and,
                         Function.Embedding.coeFn_mk]
              exact ⟨⟨w, hw⟩, rfl⟩
            · intro x hx
              have hne : x.val ≠ u := fun h => hu'T (by convert hx; exact Subtype.ext h.symm)
              exact (hy_o x.val hne x.2).symm
          rw [hsumA]; exact h1
      -- Equality on S₀: ∑_{S₀} y = eCount G S₀
      have hS₀_tight : ∑ w ∈ S₀, (y w).val = eCount G S₀ := by
        rw [eCount_cons, if_neg (fun h => hS₀_uv.2 (h (by simp))), zero_add]
        rw [← Finset.add_sum_erase _ _ hS₀_uv.1, hy_u]
        have hcast : ((∑ w ∈ S₀.erase u, (y w).val : ℕ) : ℤ) =
            ∑ w ∈ S₀.erase u, if hw : w = v then (0 : ℤ) else ((yb ⟨w, hw⟩).val : ℤ) := by
          push_cast
          refine Finset.sum_congr rfl fun w hw => ?_
          have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
          have hwv : w ≠ v := fun h => hS₀_uv.2 (h ▸ (Finset.mem_erase.mp hw).2)
          rw [dif_neg hwv, hy_o w hwu hwv]
        dsimp only [valS] at hS₀_eq; rw [← hcast] at hS₀_eq
        have hEq : (yu : ℤ) = (eCount G' S₀ : ℤ) - ((∑ w ∈ S₀.erase u, (y w).val : ℕ) : ℤ) := by
          rw [hyu_eq]; exact hS₀_eq
        omega
      -- Now check ALL A : Finset V using supermodularity with S₀!
      have hy_sub : ∀ A : Finset V, eCount G A ≤ ∑ w ∈ A, (y w).val := by
        intro A
        by_cases hA : v ∉ A ∨ u ∈ A
        · exact hy_sub_easy A hA
        · push Not at hA
          have h1 := hy_sub_easy (S₀ ∪ A) (Or.inr (Finset.mem_union_left A hS₀_uv.1))
          have h2 := hy_sub_easy (S₀ ∩ A) (Or.inl (fun h => hS₀_uv.2 (Finset.mem_inter.mp h).1))
          have hsup := eCount_supermodular G S₀ A
          have hsum_ui : ∑ w ∈ S₀ ∪ A, (y w).val + ∑ w ∈ S₀ ∩ A, (y w).val =
              ∑ w ∈ S₀, (y w).val + ∑ w ∈ A, (y w).val := Finset.sum_union_inter
          omega
      -- Check y ∈ (zonotopeSet G).filter (¬ isDel) and maps to yb!
      have hy_not_del : ¬ isDel y := by
        intro hdel
        have h1 := hdel.2 S₀ hS₀_uv.1 hS₀_uv.2
        rw [hS₀_tight, eCount_cons, if_neg (fun h => hS₀_uv.2 (h (by simp))), zero_add] at h1
        omega
      refine ⟨y, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, zonotopeSet, Finset.mem_univ, true_and]
        exact ⟨⟨hy_sum, hy_sub⟩, hy_not_del⟩
      · ext x
        by_cases hxu : x = u'
        · subst hxu
          simp only [↓reduceIte, hy_u, hy_v, hyv_add, Nat.add_sub_cancel, dif_pos (yb u').isLt]
        · have hxw : x.val ≠ u := fun h => hxu (Subtype.ext h)
          simp only [if_neg hxu, hy_o x.val hxw x.2, dif_pos (yb x).isLt]

/-- Deletion–contraction for `forestIdxSet`. -/
lemma forestIdxSet_del_contr {V : Type*} [Fintype V] [DecidableEq V]
    (u v : V) (huv : u ≠ v) (G' : List (Sym2 V)) (hnd : ∀ e ∈ G', ¬ e.IsDiag) :
    (forestIdxSet (s(u, v) :: G')).card =
      (forestIdxSet G').card + (forestIdxSet (contractEdge u v huv G')).card := by
  set G := s(u, v) :: G'
  set Gc := contractEdge u v huv G'
  let zero0 : Fin G.length := ⟨0, by simp only [G, List.length_cons]; omega⟩
  -- Split forestIdxSet G into those with zero0 ∉ I and those with zero0 ∈ I!
  have hsplit : (forestIdxSet G).card =
      ((forestIdxSet G).filter fun I => zero0 ∉ I).card +
      ((forestIdxSet G).filter fun I => zero0 ∈ I).card := by
    have := (Finset.card_filter_add_card_filter_not (s := forestIdxSet G) (p := fun I => zero0 ∈ I)).symm
    omega
  rw [hsplit]
  congr 1
  · -- zero0 ∉ I ↔ forestIdxSet G' via Fin.succ
    let succEmb : Fin G'.length ↪ Fin G.length :=
      ⟨fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩,
       fun a b h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))⟩
    symm
    refine Finset.card_nbij (fun J : Finset (Fin G'.length) => J.map succEmb) ?_ ?_ ?_
    · intro J hJ
      simp only [Finset.mem_coe, forestIdxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
      refine ⟨fun S hSne => ?_, ?_⟩
      · rw [Finset.filter_map, Finset.card_map]
        exact hJ S hSne
      · intro h; rcases Finset.mem_map.mp h with ⟨j, _, hj⟩
        have := congrArg Fin.val hj; exact Nat.succ_ne_zero _ this
    · intro J₁ _ J₂ _ heq
      ext j
      have h := Finset.ext_iff.mp heq (succEmb j)
      simpa [Finset.mem_map] using h
    · intro I hI
      simp only [Finset.mem_coe, forestIdxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hI
      rcases hI with ⟨hIf, hnot0⟩
      let J : Finset (Fin G'.length) := Finset.univ.filter fun j => succEmb j ∈ I
      have hIJ : J.map succEmb = I := by
        ext i
        simp only [Finset.mem_map, J, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hi
          have hi0 : 0 < i.val := by
            by_contra h; push Not at h
            exact hnot0 ((Fin.ext (by change i.val = 0; omega) : i = zero0) ▸ hi)
          have hlt : i.val - 1 < G'.length := by have := i.isLt; simp only [G, List.length_cons] at this; omega
          have heq : succEmb ⟨i.val - 1, hlt⟩ = i := Fin.ext (Nat.sub_add_cancel hi0)
          exact ⟨⟨i.val - 1, hlt⟩, heq.symm ▸ hi, heq⟩
      refine ⟨J, ?_, hIJ⟩
      simp only [Finset.mem_coe, forestIdxSet, Finset.mem_filter, Finset.mem_univ, true_and]
      intro S hSne
      have h := hIf S hSne
      rw [← hIJ, Finset.filter_map, Finset.card_map] at h
      exact h
  · -- zero0 ∈ I ↔ forestIdxSet Gc!
    -- Build the exact order-preserving embedding idxMap : Fin Gc.length ↪ Fin G'.length
    -- picking out the indices in G' where G'.get j ≠ s(u, v)!
    have hex_equiv : ∃ e : Fin Gc.length ≃ {j : Fin G'.length // G'.get j ≠ s(u, v)},
        ∀ k : Fin Gc.length, Gc.get k = Sym2.map (contractMap u v huv) (G'.get (e k).val) := by
      have haux : ∀ (L : List (Sym2 V)),
          ∃ e : Fin (L.filter fun e' => decide (e' ≠ s(u, v))).length ≃
                {j : Fin L.length // L.get j ≠ s(u, v)},
            ∀ k, (L.filter fun e' => decide (e' ≠ s(u, v))).get k = L.get (e k).val := by
        intro L
        induction L with
        | nil =>
          exact ⟨{ toFun := fun k => Fin.elim0 k, invFun := fun j => Fin.elim0 j.1,
                   left_inv := fun k => Fin.elim0 k, right_inv := fun j => Fin.elim0 j.1 },
                 fun k => Fin.elim0 k⟩
        | cons a l ih =>
          rcases ih with ⟨e, he⟩
          by_cases ha : a ≠ s(u, v)
          · have hfc : (a :: l).filter (fun e' => decide (e' ≠ s(u, v))) =
                a :: l.filter (fun e' => decide (e' ≠ s(u, v))) := by simp [ha]
            rw [hfc]
            refine ⟨{
              toFun := fun k => Fin.cases ⟨0, by simpa using ha⟩
                (fun k' => ⟨(e k').val.succ, by simpa using (e k').2⟩) k
              invFun := fun j =>
                if hj0 : j.val.val = 0 then ⟨0, Nat.succ_pos _⟩
                else (e.symm ⟨⟨j.val.val - 1, by have := j.val.isLt; simp at this; omega⟩, by
                  have := j.2
                  have heq : j.val = (⟨j.val.val - 1, by have := j.val.isLt; simp at this; omega⟩ : Fin l.length).succ := by
                    ext; simp; omega
                  rw [heq] at this; simpa using this⟩).succ
              left_inv := fun k => by
                refine Fin.cases ?_ (fun k' => ?_) k
                · simp
                · simp only [Fin.cases_succ, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte,
                             Nat.add_sub_cancel, Fin.eta, Subtype.coe_eta, Equiv.symm_apply_apply]
              right_inv := fun j => by
                by_cases hj0 : j.val.val = 0
                · simp only [dif_pos hj0]
                  have : (⟨0, Nat.succ_pos _⟩ : Fin ((l.filter fun e' => decide (e' ≠ s(u, v))).length + 1)) = 0 := rfl
                  rw [this, Fin.cases_zero]; ext; exact hj0.symm
                · simp only [dif_neg hj0, Fin.cases_succ, Equiv.apply_symm_apply]
                  ext; simp; omega
            }, fun k => by
              refine Fin.cases ?_ (fun k' => ?_) k
              · simp
              · simp only [Equiv.coe_fn_mk, Fin.cases_succ, List.get_eq_getElem, List.getElem_cons_succ]; exact he k'⟩
          · have hfc : (a :: l).filter (fun e' => decide (e' ≠ s(u, v))) =
                l.filter (fun e' => decide (e' ≠ s(u, v))) := by simp [ha]
            rw [hfc]
            refine ⟨{
              toFun := fun k => ⟨(e k).val.succ, by simpa using (e k).2⟩
              invFun := fun j =>
                have hj0 : j.val.val ≠ 0 := by
                  intro h0
                  have : j.val = 0 := Fin.ext h0
                  have h2 := j.2; rw [this] at h2; exact ha (by simpa using h2)
                e.symm ⟨⟨j.val.val - 1, by have := j.val.isLt; simp at this; omega⟩, by
                  have := j.2
                  have heq : j.val = (⟨j.val.val - 1, by have := j.val.isLt; simp at this; omega⟩ : Fin l.length).succ := by
                    ext; simp; omega
                  rw [heq] at this; simpa using this⟩
              left_inv := fun k => by
                simp only [Fin.val_succ, Nat.add_sub_cancel, Fin.eta, Subtype.coe_eta, Equiv.symm_apply_apply]
              right_inv := fun j => by
                have hj0 : j.val.val ≠ 0 := by
                  intro h0; have : j.val = 0 := Fin.ext h0
                  have h2 := j.2; rw [this] at h2; exact ha (by simpa using h2)
                simp only [Equiv.apply_symm_apply]
                ext; simp; omega
            }, fun k => by rw [he k]; rfl⟩
      rcases haux G' with ⟨e0, he0⟩
      let eLen : Fin Gc.length ≃ Fin (G'.filter fun e' => decide (e' ≠ s(u, v))).length :=
        finCongr (by simp [Gc, contractEdge])
      refine ⟨eLen.trans e0, fun k => ?_⟩
      have h1 := he0 (eLen k)
      simp only [List.get_eq_getElem, eLen, finCongr_apply, Fin.val_cast] at h1
      change (List.map (Sym2.map (contractMap u v huv)) (G'.filter fun e' => decide (e' ≠ s(u, v))))[k.val] =
        Sym2.map (contractMap u v huv) (G'[((e0 (eLen k)).val).val])
      rw [List.getElem_map]
      exact congrArg (Sym2.map (contractMap u v huv)) h1
    rcases hex_equiv with ⟨eC, heC⟩
    let liftIdx : Fin Gc.length ↪ Fin G.length :=
      ⟨fun k => ⟨(eC k).val.val + 1, by have := (eC k).val.isLt; simp only [G, List.length_cons]; omega⟩,
       fun a b h => eC.injective (Subtype.ext (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))⟩
    have hlift_ne0 : ∀ k, liftIdx k ≠ zero0 := fun k h => by
      have := congrArg Fin.val h; exact Nat.succ_ne_zero _ this
    have hlift_get : ∀ k, G.get (liftIdx k) = G'.get (eC k).val := fun k => rfl
    let u' : {w : V // w ≠ v} := ⟨u, huv⟩
    -- Helper: for J : Finset (Fin Gc.length) and S : Finset V, relate filtered cards!
    symm
    refine Finset.card_nbij (fun J : Finset (Fin Gc.length) => insert zero0 (J.map liftIdx)) ?_ ?_ ?_
    · intro J hJ
      simp only [Finset.mem_coe, forestIdxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
      refine ⟨fun S hSne => ?_, Finset.mem_insert_self zero0 _⟩
      -- 4 cases on u ∈ S, v ∈ S!
      by_cases hvS : v ∈ S
      · by_cases huS : u ∈ S
        · -- Both u, v ∈ S: project to T = (S \ {v}) ⊆ {w // w ≠ v}, T.card + 1 = S.card
          set T : Finset {w : V // w ≠ v} :=
            (S.erase v).attach.map ⟨fun x => ⟨x.val, (Finset.mem_erase.mp x.2).1⟩,
              fun _ _ h => by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)⟩
          have hT_card : T.card + 1 = S.card := by
            simp only [T, Finset.card_map, Finset.card_attach]
            have := Finset.card_erase_add_one hvS; omega
          have hT_ne : T.Nonempty :=
            ⟨u', Finset.mem_map.mpr ⟨⟨u, Finset.mem_erase.mpr ⟨huv, huS⟩⟩, Finset.mem_attach _ _, rfl⟩⟩
          have hcard : ((insert zero0 (J.map liftIdx)).filter fun i => (G.get i).toFinset ⊆ S).card =
              1 + (J.filter fun k => (Gc.get k).toFinset ⊆ T).card := by
            have h0_sub : (G.get zero0).toFinset ⊆ S := by
              simp only [G, zero0, List.get_eq_getElem, List.getElem_cons_zero, Sym2.toFinset_mk_eq,
                         Finset.insert_subset_iff, Finset.singleton_subset_iff]
              exact ⟨huS, hvS⟩
            rw [Finset.filter_insert, if_pos h0_sub, Finset.card_insert_of_notMem (by
              simp only [Finset.mem_filter, Finset.mem_map, not_and]
              intro h; rcases h with ⟨k, _, hk⟩; exact absurd hk (hlift_ne0 k))]
            rw [add_comm]
            congr 1
            symm
            refine Finset.card_nbij liftIdx ?_ (fun _ _ _ _ h => liftIdx.injective h) ?_
            · intro k hk
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_map] at hk ⊢
              refine ⟨⟨k, hk.1, rfl⟩, ?_⟩
              rw [hlift_get k]
              have hkc := hk.2; rw [heC k] at hkc
              intro x hx
              have hxT : contractMap u v huv x ∈ T := hkc (by
                rw [Sym2.mem_toFinset] at hx ⊢
                exact Sym2.mem_map.mpr ⟨x, hx, rfl⟩)
              simp only [T, Finset.mem_map, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk] at hxT
              rcases hxT with ⟨⟨w, hw⟩, hwx⟩
              by_cases hxv : x = v
              · exact hxv ▸ hvS
              · have hwx' : w = x := by
                  simp only [contractMap, dif_neg hxv] at hwx
                  exact congrArg Subtype.val hwx
                exact hwx' ▸ (Finset.mem_erase.mp hw).2
            · intro i hi
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_map] at hi
              rcases hi with ⟨⟨k, hkJ, rfl⟩, hsub⟩
              refine ⟨k, ?_, rfl⟩
              simp only [Finset.mem_coe, Finset.mem_filter]
              refine ⟨hkJ, ?_⟩
              rw [heC k]; rw [hlift_get k] at hsub
              intro y hy
              rw [Sym2.mem_toFinset] at hy
              rcases Sym2.mem_map.mp hy with ⟨x, hx, rfl⟩
              have hxS : x ∈ S := hsub (Sym2.mem_toFinset.mpr hx)
              by_cases hxv : x = v
              · subst hxv; simp only [contractMap, ↓reduceDIte]
                exact Finset.mem_map.mpr ⟨⟨u, Finset.mem_erase.mpr ⟨huv, huS⟩⟩, Finset.mem_attach _ _, rfl⟩
              · simp only [contractMap, dif_neg hxv]
                exact Finset.mem_map.mpr ⟨⟨x, Finset.mem_erase.mpr ⟨hxv, hxS⟩⟩, Finset.mem_attach _ _, rfl⟩
          have := hJ T hT_ne; omega
        · -- v ∈ S, u ∉ S: project to T = insert u' (S \ {v}), T.card = S.card!
          set T : Finset {w : V // w ≠ v} :=
            insert u' ((S.erase v).attach.map ⟨fun x => ⟨x.val, (Finset.mem_erase.mp x.2).1⟩,
              fun _ _ h => by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)⟩)
          have hu'_not : u' ∉ (S.erase v).attach.map ⟨fun x => ⟨x.val, (Finset.mem_erase.mp x.2).1⟩,
              fun _ _ h => by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)⟩ := by
            intro h; simp only [Finset.mem_map, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk] at h
            rcases h with ⟨⟨w, hw⟩, heq⟩
            have hwu : w = u := congrArg Subtype.val heq; exact huS (hwu ▸ (Finset.mem_erase.mp hw).2)
          have hT_card : T.card = S.card := by
            simp only [T, Finset.card_insert_of_notMem hu'_not, Finset.card_map, Finset.card_attach]
            exact Finset.card_erase_add_one hvS
          have hT_ne : T.Nonempty := ⟨u', Finset.mem_insert_self u' _⟩
          have hcard : ((insert zero0 (J.map liftIdx)).filter fun i => (G.get i).toFinset ⊆ S).card ≤
              (J.filter fun k => (Gc.get k).toFinset ⊆ T).card := by
            have h0_not : ¬ (G.get zero0).toFinset ⊆ S := by
              intro h; have h0 : G.get zero0 = s(u, v) := rfl
              rw [h0, Sym2.toFinset_mk_eq] at h; exact huS (h (by simp))
            rw [Finset.filter_insert, if_neg h0_not, Finset.filter_map, Finset.card_map]
            refine Finset.card_le_card fun k hk => ?_
            simp only [Finset.mem_filter, Function.comp_apply, hlift_get] at hk ⊢
            refine ⟨hk.1, ?_⟩
            rw [heC k]
            intro y hy
            rw [Sym2.mem_toFinset] at hy
            rcases Sym2.mem_map.mp hy with ⟨x, hx, rfl⟩
            have hxS : x ∈ S := hk.2 (Sym2.mem_toFinset.mpr hx)
            by_cases hxv : x = v
            · subst hxv; simp only [contractMap, ↓reduceDIte, T, Finset.mem_insert]; left; rfl
            · simp only [contractMap, dif_neg hxv, T, Finset.mem_insert]
              exact Or.inr (Finset.mem_map.mpr ⟨⟨x, Finset.mem_erase.mpr ⟨hxv, hxS⟩⟩, Finset.mem_attach _ _, rfl⟩)
          have := hJ T hT_ne; omega
      · -- v ∉ S: project to T = S ⊆ {w // w ≠ v}, T.card = S.card!
        set T : Finset {w : V // w ≠ v} :=
          S.attach.map ⟨fun x => ⟨x.val, fun h => hvS (h ▸ x.2)⟩,
            fun _ _ h => by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)⟩
        have hT_card : T.card = S.card := by simp [T]
        have hT_ne : T.Nonempty := by
          rcases hSne with ⟨w, hw⟩
          exact ⟨⟨w, fun h => hvS (h ▸ hw)⟩, Finset.mem_map.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩⟩
        have hcard : ((insert zero0 (J.map liftIdx)).filter fun i => (G.get i).toFinset ⊆ S).card ≤
            (J.filter fun k => (Gc.get k).toFinset ⊆ T).card := by
          have h0_not : ¬ (G.get zero0).toFinset ⊆ S := by
            intro h; have h0 : G.get zero0 = s(u, v) := rfl
            rw [h0, Sym2.toFinset_mk_eq] at h; exact hvS (h (by simp))
          rw [Finset.filter_insert, if_neg h0_not, Finset.filter_map, Finset.card_map]
          refine Finset.card_le_card fun k hk => ?_
          simp only [Finset.mem_filter, Function.comp_apply, hlift_get] at hk ⊢
          refine ⟨hk.1, ?_⟩
          rw [heC k]
          intro y hy
          rw [Sym2.mem_toFinset] at hy
          rcases Sym2.mem_map.mp hy with ⟨x, hx, rfl⟩
          have hxS : x ∈ S := hk.2 (Sym2.mem_toFinset.mpr hx)
          have hxv : x ≠ v := fun h => hvS (h ▸ hxS)
          simp only [contractMap, dif_neg hxv, T, Finset.mem_map, Finset.mem_attach, true_and,
                     Function.Embedding.coeFn_mk]
          exact ⟨⟨x, hxS⟩, rfl⟩
        have := hJ T hT_ne; omega
    · -- Injective
      intro J₁ _ J₂ _ heq
      ext k
      have h := Finset.ext_iff.mp heq (liftIdx k)
      simp only [Finset.mem_insert, hlift_ne0 k, false_or, Finset.mem_map] at h
      constructor
      · intro hk; rcases h.mp ⟨k, hk, rfl⟩ with ⟨k', hk', heq'⟩
        exact (liftIdx.injective heq') ▸ hk'
      · intro hk; rcases h.mpr ⟨k, hk, rfl⟩ with ⟨k', hk', heq'⟩
        exact (liftIdx.injective heq') ▸ hk'
    · -- Surjective
      intro I hI
      simp only [Finset.mem_coe, forestIdxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hI
      rcases hI with ⟨hIf, h0I⟩
      -- Every i ∈ I with i ≠ zero0 has G.get i ≠ s(u, v) (otherwise {u, v} has ≥ 2 edges!)
      have hno_par : ∀ i ∈ I, i ≠ zero0 → G.get i ≠ s(u, v) := by
        intro i hi hne heq
        have h2 := hIf {u, v} ⟨u, Finset.mem_insert_self u _⟩
        have hsub : ({zero0, i} : Finset (Fin G.length)) ⊆
            I.filter fun j => (G.get j).toFinset ⊆ ({u, v} : Finset V) := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          simp only [Finset.mem_filter]
          rcases hj with rfl | rfl
          · exact ⟨h0I, by simp [G, zero0, Sym2.toFinset_mk_eq]⟩
          · exact ⟨hi, by rw [heq, Sym2.toFinset_mk_eq]⟩
        have hc1 := Finset.card_le_card hsub
        rw [Finset.card_pair hne.symm] at hc1
        rw [Finset.card_pair huv] at h2
        omega
      let J : Finset (Fin Gc.length) := Finset.univ.filter fun k => liftIdx k ∈ I
      have hIJ : insert zero0 (J.map liftIdx) = I := by
        ext i
        simp only [Finset.mem_insert, Finset.mem_map, J, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨k, hk, rfl⟩); exact h0I; exact hk
        · intro hi
          by_cases h0 : i = zero0
          · exact Or.inl h0
          · right
            have hi0 : 0 < i.val := by
              by_contra h; push Not at h
              exact h0 (Fin.ext (by change i.val = 0; omega))
            let j : Fin G'.length := ⟨i.val - 1, by have := i.isLt; simp [G] at this; omega⟩
            have hj_eq : G'.get j = G.get i := by
              have hi_eq : i = ⟨j.val + 1, by simp only [G, List.length_cons]; omega⟩ := by
                ext; dsimp only [j]; have := hi0; omega
              rw [hi_eq]; rfl
            have hj_ne : G'.get j ≠ s(u, v) := hj_eq ▸ hno_par i hi h0
            refine ⟨eC.symm ⟨j, hj_ne⟩, ?_, ?_⟩
            · convert hi using 1
              apply Fin.ext; change (eC (eC.symm ⟨j, hj_ne⟩)).val.val + 1 = i.val
              rw [Equiv.apply_symm_apply]; dsimp only [j]; omega
            · apply Fin.ext; change (eC (eC.symm ⟨j, hj_ne⟩)).val.val + 1 = i.val
              rw [Equiv.apply_symm_apply]; dsimp only [j]; omega
      refine ⟨J, ?_, hIJ⟩
      simp only [Finset.mem_coe, forestIdxSet, Finset.mem_filter, Finset.mem_univ, true_and]
      intro T hTne
      by_cases hu'T : u' ∈ T
      · -- Lift T to S = insert v (T.map Subtype.val), S.card = T.card + 1!
        set S : Finset V := insert v (T.map ⟨Subtype.val, Subtype.val_injective⟩)
        have hv_not : v ∉ T.map ⟨Subtype.val, Subtype.val_injective⟩ := by
          intro h; rcases Finset.mem_map.mp h with ⟨x, _, hxv⟩; exact x.2 hxv
        have hS_card : S.card = T.card + 1 := by simp [S, Finset.card_insert_of_notMem hv_not]
        have hS_ne : S.Nonempty := ⟨v, Finset.mem_insert_self v _⟩
        have h0_sub : (G.get zero0).toFinset ⊆ S := by
          simp only [G, zero0, List.get_eq_getElem, List.getElem_cons_zero, Sym2.toFinset_mk_eq,
                     Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u', hu'T, rfl⟩), Finset.mem_insert_self v _⟩
        have hcard : 1 + (J.filter fun k => (Gc.get k).toFinset ⊆ T).card =
            (I.filter fun i => (G.get i).toFinset ⊆ S).card := by
          rw [← hIJ, Finset.filter_insert, if_pos h0_sub,
              Finset.card_insert_of_notMem (by
                simp only [Finset.mem_filter, Finset.mem_map, not_and]
                intro h; rcases h with ⟨k, _, hk⟩; exact absurd hk (hlift_ne0 k)),
              Finset.filter_map, Finset.card_map, add_comm]
          congr 1
          refine congrArg Finset.card (Finset.filter_congr fun k _ => ?_)
          simp only [Function.comp_apply, hlift_get, heC k]
          constructor
          · intro hsub x hx
            have hxT : contractMap u v huv x ∈ T := hsub (Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨x, Sym2.mem_toFinset.mp hx, rfl⟩))
            by_cases hxv : x = v
            · exact hxv ▸ Finset.mem_insert_self v _
            · simp only [contractMap, dif_neg hxv] at hxT
              exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨x, hxv⟩, hxT, rfl⟩)
          · intro hsub y hy
            rw [Sym2.mem_toFinset] at hy
            rcases Sym2.mem_map.mp hy with ⟨x, hx, rfl⟩
            have hxS : x ∈ S := hsub (Sym2.mem_toFinset.mpr hx)
            by_cases hxv : x = v
            · subst hxv; simpa [contractMap] using hu'T
            · simp only [S, Finset.mem_insert, hxv, false_or, Finset.mem_map, Function.Embedding.coeFn_mk] at hxS
              rcases hxS with ⟨⟨x', hx'⟩, hx'T, rfl⟩
              simpa [contractMap, dif_neg hx'] using hx'T
        have := hIf S hS_ne; omega
      · -- u' ∉ T: lift T to S = T.map Subtype.val, S.card = T.card!
        set S : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
        have hS_card : S.card = T.card := by simp [S]
        have hS_ne : S.Nonempty := hTne.map
        have h0_not : ¬ (G.get zero0).toFinset ⊆ S := by
          intro h; have h0 : G.get zero0 = s(u, v) := rfl
          rw [h0, Sym2.toFinset_mk_eq] at h; have hv : v ∈ S := h (by simp)
          rcases Finset.mem_map.mp hv with ⟨x, _, hxv⟩; exact x.2 hxv
        have hcard : (J.filter fun k => (Gc.get k).toFinset ⊆ T).card =
            (I.filter fun i => (G.get i).toFinset ⊆ S).card := by
          rw [← hIJ, Finset.filter_insert, if_neg h0_not, Finset.filter_map, Finset.card_map]
          refine congrArg Finset.card (Finset.filter_congr fun k _ => ?_)
          simp only [Function.comp_apply, hlift_get, heC k]
          constructor
          · intro hsub x hx
            have hxT : contractMap u v huv x ∈ T := hsub (Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨x, Sym2.mem_toFinset.mp hx, rfl⟩))
            have hxv : x ≠ v := by
              intro h; subst h; simp only [contractMap, ↓reduceDIte] at hxT; exact hu'T hxT
            simp only [contractMap, dif_neg hxv] at hxT
            exact Finset.mem_map.mpr ⟨⟨x, hxv⟩, hxT, rfl⟩
          · intro hsub y hy
            rw [Sym2.mem_toFinset] at hy
            rcases Sym2.mem_map.mp hy with ⟨x, hx, rfl⟩
            have hxS : x ∈ S := hsub (Sym2.mem_toFinset.mpr hx)
            rcases Finset.mem_map.mp hxS with ⟨⟨x', hx'⟩, hx'T, rfl⟩
            simpa [contractMap, dif_neg hx'] using hx'T
        have := hIf S hS_ne; omega

/-- Main deletion–contraction theorem: `|zonotopeSet G| = |forestIdxSet G|` for any loopless multigraph `G`. -/
lemma zonotopeSet_card_eq_forestIdxSet_card :
    ∀ (m : ℕ) {V : Type} [Fintype V] [DecidableEq V] (G : List (Sym2 V)),
      G.length = m → (∀ e ∈ G, ¬ e.IsDiag) →
      (zonotopeSet G).card = (forestIdxSet G).card := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V _ _ G hlen hnd
    cases G with
    | nil =>
      have hz : (zonotopeSet ([] : List (Sym2 V))).card = 1 := by
        have heq : zonotopeSet ([] : List (Sym2 V)) = {fun _ => 0} := by
          ext y
          simp only [zonotopeSet, Finset.mem_filter, Finset.mem_univ, true_and,
                     Finset.mem_singleton, List.length_nil, eCount_nil, Nat.zero_le, implies_true,
                     and_true]
          constructor
          · intro h; ext w
            have hle : (y w).val ≤ ∑ x : V, (y x).val :=
              Finset.single_le_sum (f := fun x => (y x).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
            simp only [Fin.val_zero]; omega
          · rintro rfl; simp
        rw [heq, Finset.card_singleton]
      have hf : (forestIdxSet ([] : List (Sym2 V))).card = 1 := by
        have heq : forestIdxSet ([] : List (Sym2 V)) = {∅} := by
          ext I
          simp only [forestIdxSet, Finset.mem_filter, Finset.mem_univ, true_and,
                     Finset.mem_singleton]
          constructor
          · intro _; ext i; exact Fin.elim0 i
          · rintro rfl S hSne; simp [Finset.card_pos.mpr hSne]
        rw [heq, Finset.card_singleton]
      rw [hz, hf]
    | cons e G' =>
      have he_nd : ¬ e.IsDiag := hnd e List.mem_cons_self
      have hG'_nd : ∀ e' ∈ G', ¬ e'.IsDiag := fun e' he' => hnd e' (List.mem_cons_of_mem e he')
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by simpa [Sym2.isDiag_iff_proj_eq] using he_nd
        rw [zonotopeSet_del_contr u v huv G' hG'_nd, forestIdxSet_del_contr u v huv G' hG'_nd]
        have hlen' : G'.length < m := by simp only [List.length_cons] at hlen; omega
        have hlen_c : (contractEdge u v huv G').length < m := by
          have := contractEdge_length_add u v huv G'
          simp only [List.length_cons] at hlen; omega
        rw [ih G'.length hlen' G' rfl hG'_nd,
            ih (contractEdge u v huv G').length hlen_c (contractEdge u v huv G') rfl
              (contractEdge_no_diag huv hG'_nd)]

/-- Labeled forests on `Fin n` as edge sets `E : Finset (Sym2 (Fin n))` (loopless, `|E[S]| < |S|`). -/
noncomputable def forestSet (n : ℕ) : Finset (Finset (Sym2 (Fin n))) :=
  open Classical in
  Finset.univ.filter fun E =>
    (∀ e ∈ E, ¬ e.IsDiag) ∧
    ∀ S : Finset (Fin n), S.Nonempty → (E.filter fun e => e.toFinset ⊆ S).card < S.card

/-- Complete graph `K_n` as a duplicate-free list of non-diagonal edges on `Fin n`. -/
noncomputable def completeGraphList (n : ℕ) : List (Sym2 (Fin n)) :=
  ((Finset.univ : Finset (Sym2 (Fin n))).filter fun e => ¬ e.IsDiag).toList

lemma completeGraphList_nodup (n : ℕ) : (completeGraphList n).Nodup :=
  Finset.nodup_toList _

lemma completeGraphList_no_diag (n : ℕ) : ∀ e ∈ completeGraphList n, ¬ e.IsDiag := by
  intro e he
  simp only [completeGraphList, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at he
  exact he

lemma eCount_completeGraphList (n : ℕ) (S : Finset (Fin n)) :
    eCount (completeGraphList n) S = S.card.choose 2 := by
  have h1 : eCount (completeGraphList n) S =
      (((Finset.univ : Finset (Sym2 (Fin n))).filter fun e => ¬ e.IsDiag).filter
        fun e => e.toFinset ⊆ S).card := by
    unfold eCount completeGraphList
    have hnd : (((Finset.univ : Finset (Sym2 (Fin n))).filter fun e => ¬ e.IsDiag).toList.filter
        fun e => decide (e.toFinset ⊆ S)).Nodup :=
      (Finset.nodup_toList _).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext e; simp
  rw [h1, ← Finset.card_powersetCard 2 S]
  refine Finset.card_nbij (fun e => e.toFinset) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
               Finset.mem_powersetCard] at he ⊢
    refine ⟨he.2, ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.isDiag_iff_proj_eq] at he
      simp [Sym2.toFinset_mk_eq, Finset.card_pair he.1]
  · intro e₁ he₁ e₂ he₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        simp only [Sym2.toFinset_mk_eq] at heq
        have ha : a ∈ ({c, d} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self a {b}
        have hb : b ∈ ({c, d} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        simp only [Sym2.isDiag_iff_proj_eq] at he₁ he₂
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl he₁.1
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl he₁.1
  · intro P hP
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hP
    rcases Finset.card_eq_two.mp hP.2 with ⟨a, b, hab, rfl⟩
    refine ⟨s(a, b), ?_, by simp [Sym2.toFinset_mk_eq]⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
               Sym2.isDiag_iff_proj_eq, Sym2.toFinset_mk_eq]
    exact ⟨hab, hP.1⟩

lemma completeGraphList_length (n : ℕ) : (completeGraphList n).length = bound n n := by
  have h1 : (completeGraphList n).length = eCount (completeGraphList n) Finset.univ := by
    unfold eCount
    have : (completeGraphList n).filter (fun e => decide (e.toFinset ⊆ Finset.univ)) =
        completeGraphList n := by
      refine List.filter_eq_self.mpr fun e _ => by simp
    rw [this]
  rw [h1, eCount_completeGraphList, Finset.card_univ, Fintype.card_fin]
  have h2 := two_mul_bound_self n
  have h3 := Nat.choose_two_right n
  omega

/-- Key identity of Section 3: `|permSet n| = |forestSet n|`! -/
lemma permSet_card_eq_forestSet_card (n : ℕ) : (permSet n).card = (forestSet n).card := by
  set Kn := completeGraphList n
  have hlen : Kn.length = bound n n := completeGraphList_length n
  have h1 : (permSet n).card = (zonotopeSet Kn).card := by
    -- Bijection y ↦ y (with Fin n → Fin (Kn.length + 1))!
    refine Finset.card_nbij
      (fun y : Fin n → Fin n => fun i : Fin n =>
        ⟨(y i).val, by
          have hi := (y i).isLt
          have h2 := two_mul_bound_self n
          rcases n with _ | _ | m
          · exact Fin.elim0 i
          · omega
          · have hsub : m + 1 + 1 - 1 = m + 1 := by omega
            rw [hsub] at h2; rw [hlen]; nlinarith⟩) ?_ ?_ ?_
    · intro y hy
      have hy' : isPerm n (fun i => (y i).val) := by simpa [permSet] using hy
      rcases hy' with ⟨hpoly, hsum⟩
      rw [Finset.mem_coe, zonotopeSet, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, by simpa [hlen] using hsum, fun S => ?_⟩
      rw [eCount_completeGraphList]
      have hcompl := hpoly Sᶜ
      have hcard_c : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
      rw [hcard_c] at hcompl
      have hsum_split : ∑ i ∈ S, (y i).val + ∑ i ∈ Sᶜ, (y i).val = bound n n := by
        rw [Finset.sum_add_sum_compl, hsum]
      have hbound_c : bound n (n - S.card) + S.card.choose 2 = bound n n := by
        have hS_le : S.card ≤ n := by simpa using Finset.card_le_univ S
        have hadd := bound_add n (n - S.card) S.card
        rw [Nat.sub_add_cancel hS_le, Nat.sub_sub_self hS_le] at hadd
        have h2 := two_mul_bound_self S.card
        have h3 := Nat.choose_two_right S.card
        omega
      dsimp only at hcompl ⊢
      omega
    · intro y₁ _ y₂ _ heq
      ext i; have h := congrArg Fin.val (congrFun heq i); exact h
    · intro z hz
      unfold zonotopeSet at hz
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨hsum, hsub⟩
      have hpoly_z : isPoly n (fun i => (z i).val) := by
        intro S
        have h1 := hsub Sᶜ
        rw [eCount_completeGraphList] at h1
        dsimp only at h1 ⊢
        have hcard_c : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
        rw [hcard_c] at h1
        have hsum_split : ∑ i ∈ S, (z i).val + ∑ i ∈ Sᶜ, (z i).val = bound n n := by
          rw [Finset.sum_add_sum_compl, hsum, hlen]
        have hbound_c : bound n S.card + (n - S.card).choose 2 = bound n n := by
          have hS_le : S.card ≤ n := by simpa using Finset.card_le_univ S
          have hadd := bound_add n S.card (n - S.card)
          rw [Nat.add_sub_cancel' hS_le] at hadd
          have h2 := two_mul_bound_self (n - S.card)
          have h3 := Nat.choose_two_right (n - S.card)
          omega
        omega
      refine ⟨fun i => ⟨(z i).val, by
          have := isPoly_le_pred hpoly_z i
          have := i.isLt; omega⟩, ?_, ?_⟩
      · classical
        rw [Finset.mem_coe, permSet]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpoly_z, by simpa [hlen] using hsum⟩
      · ext i; rfl
  have h2 : (zonotopeSet Kn).card = (forestIdxSet Kn).card :=
    zonotopeSet_card_eq_forestIdxSet_card Kn.length Kn rfl (completeGraphList_no_diag n)
  have h3 : (forestIdxSet Kn).card = (forestSet n).card := by
    have hnodup := completeGraphList_nodup n
    have hinj : Function.Injective (fun i : Fin Kn.length => Kn.get i) :=
      List.nodup_iff_injective_get.mp hnodup
    refine Finset.card_nbij (fun I : Finset (Fin Kn.length) => I.map ⟨fun i => Kn.get i, hinj⟩) ?_ ?_ ?_
    · intro I hI
      simp only [Finset.mem_coe, forestIdxSet, forestSet, Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
      refine ⟨fun e he => ?_, fun S hSne => ?_⟩
      · rcases Finset.mem_map.mp he with ⟨i, _, rfl⟩
        exact completeGraphList_no_diag n (Kn.get i) (List.get_mem Kn i)
      · rw [Finset.filter_map, Finset.card_map]
        exact hI S hSne
    · intro I₁ _ I₂ _ heq
      ext i
      have h := Finset.ext_iff.mp heq (Kn.get i)
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h
      constructor
      · intro hi; rcases h.mp ⟨i, hi, rfl⟩ with ⟨j, hj, hij⟩; exact (hinj hij) ▸ hj
      · intro hi; rcases h.mpr ⟨i, hi, rfl⟩ with ⟨j, hj, hij⟩; exact (hinj hij) ▸ hj
    · intro E hE
      simp only [Finset.mem_coe, forestSet, Finset.mem_filter, Finset.mem_univ, true_and] at hE
      let I : Finset (Fin Kn.length) := Finset.univ.filter fun i => Kn.get i ∈ E
      have hIE : I.map ⟨fun i => Kn.get i, hinj⟩ = E := by
        ext e
        simp only [Finset.mem_map, I, Finset.mem_filter, Finset.mem_univ, true_and,
                   Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro heE
          have heKn : e ∈ Kn := by
            simp only [Kn, completeGraphList, Finset.mem_toList, Finset.mem_filter,
                       Finset.mem_univ, true_and]
            exact hE.1 e heE
          rcases List.mem_iff_get.mp heKn with ⟨i, rfl⟩
          exact ⟨i, heE, rfl⟩
      refine ⟨I, ?_, hIE⟩
      simp only [Finset.mem_coe, forestIdxSet, Finset.mem_filter, Finset.mem_univ, true_and]
      intro S hSne
      have h := hE.2 S hSne
      rw [← hIE, Finset.filter_map, Finset.card_map] at h
      exact h
  rw [h1, h2, h3]

/-! ## Section 4A: Graph connectivity, Exponential Formula, and Pitman's proof of Cayley's formula -/

/-- Reachability in a graph `E : Finset (Sym2 V)`. -/
def gReach {V : Type*} (E : Finset (Sym2 V)) (u v : V) : Prop :=
  Relation.ReflTransGen (fun x y => s(x, y) ∈ E) u v

lemma gReach_refl {V : Type*} (E : Finset (Sym2 V)) (u : V) : gReach E u u :=
  Relation.ReflTransGen.refl

lemma gReach_trans {V : Type*} {E : Finset (Sym2 V)} {u v w : V}
    (h1 : gReach E u v) (h2 : gReach E v w) : gReach E u w :=
  Relation.ReflTransGen.trans h1 h2

lemma gReach_symm {V : Type*} {E : Finset (Sym2 V)} {u v : V}
    (h : gReach E u v) : gReach E v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (by rwa [Sym2.eq_swap])) ih

lemma gReach_of_mem {V : Type*} {E : Finset (Sym2 V)} {u v : V} (h : s(u, v) ∈ E) :
    gReach E u v :=
  Relation.ReflTransGen.single h

lemma gReach_mono {V : Type*} {E₁ E₂ : Finset (Sym2 V)} (h : E₁ ⊆ E₂) {u v : V}
    (hr : gReach E₁ u v) : gReach E₂ u v := by
  induction hr with
  | refl => exact gReach_refl _ _
  | tail _ hs ih => exact gReach_trans ih (gReach_of_mem (h hs))

/-- Connected component of `u` in `E`. -/
noncomputable def gComp {V : Type*} [Fintype V] (E : Finset (Sym2 V)) (u : V) : Finset V :=
  open Classical in Finset.univ.filter fun v => gReach E u v

lemma mem_gComp_self {V : Type*} [Fintype V] (E : Finset (Sym2 V)) (u : V) : u ∈ gComp E u := by
  classical rw [gComp, Finset.mem_filter]; exact ⟨Finset.mem_univ u, gReach_refl E u⟩

lemma mem_gComp_iff {V : Type*} [Fintype V] (E : Finset (Sym2 V)) (u v : V) :
    v ∈ gComp E u ↔ gReach E u v := by
  classical rw [gComp, Finset.mem_filter]; simp

lemma gComp_eq_of_mem {V : Type*} [Fintype V] {E : Finset (Sym2 V)} {u v : V}
    (h : v ∈ gComp E u) : gComp E v = gComp E u := by
  ext w; simp only [mem_gComp_iff] at h ⊢
  exact ⟨fun h1 => gReach_trans h h1, fun h1 => gReach_trans (gReach_symm h) h1⟩

/-- A graph `E` on `V` is connected if every two vertices are reachable. -/
def isConn {V : Type*} (E : Finset (Sym2 V)) : Prop :=
  ∀ u v : V, gReach E u v

/-- Relabeling an edge set along an equivalence `e : α ≃ β`. -/
def mapEdges {α β : Type*} [DecidableEq β] (e : α ≃ β) (E : Finset (Sym2 α)) : Finset (Sym2 β) :=
  E.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩

lemma mem_mapEdges {α β : Type*} [DecidableEq β] (e : α ≃ β) (E : Finset (Sym2 α)) (x : Sym2 β) :
    x ∈ mapEdges e E ↔ Sym2.map e.symm x ∈ E := by
  simp only [mapEdges, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [Sym2.map_map]; convert ha
    ext z; simp
  · intro h
    refine ⟨Sym2.map e.symm x, h, ?_⟩
    rw [Sym2.map_map]; convert rfl
    have : (e ∘ e.symm) = id := funext e.apply_symm_apply
    rw [this, Sym2.map_id]; rfl

lemma mapEdges_card {α β : Type*} [DecidableEq β] (e : α ≃ β) (E : Finset (Sym2 α)) :
    (mapEdges e E).card = E.card :=
  Finset.card_map _

/-- Restricting an edge set on `V` to a subset `S : Finset V` via `e : Fin k ≃ ↥S`. -/
noncomputable def restrictEdges {V : Type*} [DecidableEq V] {k : ℕ} {S : Finset V}
    (e : Fin k ≃ ↥S) (E : Finset (Sym2 V)) : Finset (Sym2 (Fin k)) :=
  open Classical in
  Finset.univ.filter fun a => Sym2.map (fun i => (e i).val) a ∈ E

/-- Lifting an edge set on `Fin k` into `V` via `e : Fin k ≃ ↥S`. -/
def liftEdges {V : Type*} [DecidableEq V] {k : ℕ} {S : Finset V}
    (e : Fin k ≃ ↥S) (E : Finset (Sym2 (Fin k))) : Finset (Sym2 V) :=
  E.map ⟨Sym2.map (fun i => (e i).val),
    Sym2.map.injective (fun _ _ h => e.injective (Subtype.ext h))⟩

lemma liftEdges_subset_verts {V : Type*} [DecidableEq V] {k : ℕ} {S : Finset V}
    (e : Fin k ≃ ↥S) (E : Finset (Sym2 (Fin k))) :
    ∀ a ∈ liftEdges e E, a.toFinset ⊆ S := by
  intro a ha
  simp only [liftEdges, Finset.mem_map, Function.Embedding.coeFn_mk] at ha
  rcases ha with ⟨b, _, rfl⟩
  intro x hx
  rw [Sym2.mem_toFinset] at hx
  rcases Sym2.mem_map.mp hx with ⟨i, _, rfl⟩
  exact (e i).2

lemma restrictEdges_liftEdges {V : Type*} [DecidableEq V] {k : ℕ} {S : Finset V}
    (e : Fin k ≃ ↥S) (E : Finset (Sym2 (Fin k))) :
    restrictEdges e (liftEdges e E) = E := by
  ext a
  classical
  simp only [restrictEdges, liftEdges, Finset.mem_filter, Finset.mem_univ, true_and,
             Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨b, hb, h⟩
    have hinj := Sym2.map.injective (f := fun i => (e i).val) (fun _ _ h' => e.injective (Subtype.ext h'))
    exact (hinj h) ▸ hb
  · intro ha; exact ⟨a, ha, rfl⟩

lemma liftEdges_restrictEdges {V : Type*} [DecidableEq V] {k : ℕ} {S : Finset V}
    (e : Fin k ≃ ↥S) (E : Finset (Sym2 V)) :
    liftEdges e (restrictEdges e E) = E.filter (fun a => a.toFinset ⊆ S) := by
  ext a
  classical
  simp only [liftEdges, restrictEdges, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
             true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨hb, ?_⟩
    intro x hx; rw [Sym2.mem_toFinset] at hx
    rcases Sym2.mem_map.mp hx with ⟨i, _, rfl⟩; exact (e i).2
  · rintro ⟨haE, hasub⟩
    induction a using Sym2.ind with
    | _ x y =>
      simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff] at hasub
      refine ⟨s(e.symm ⟨x, hasub.1⟩, e.symm ⟨y, hasub.2⟩), ?_, ?_⟩
      · simpa [Sym2.map_mk] using haE
      · simp [Sym2.map_mk]

lemma gReach_liftEdges_iff {V : Type*} [DecidableEq V] {k : ℕ} {S : Finset V}
    (e : Fin k ≃ ↥S) (E : Finset (Sym2 (Fin k))) (i j : Fin k) :
    gReach (liftEdges e E) (e i).val (e j).val ↔ gReach E i j := by
  have hinj : Function.Injective (fun t : Fin k => (e t).val) := fun _ _ h => e.injective (Subtype.ext h)
  constructor
  · intro h
    -- Generalize endpoints to prove every reachable vertex from (e i).val stays in S and lifts!
    have hgen : ∀ x y : V, gReach (liftEdges e E) x y →
        ∀ a : Fin k, x = (e a).val → ∃ b : Fin k, y = (e b).val ∧ gReach E a b := by
      intro x y hxy
      induction hxy with
      | refl => intro a ha; exact ⟨a, ha, gReach_refl E a⟩
      | @tail y z _ hstep ih =>
        intro a ha
        rcases ih a ha with ⟨b, rfl, hab⟩
        simp only [liftEdges, Finset.mem_map, Function.Embedding.coeFn_mk] at hstep
        rcases hstep with ⟨edge, hedge, heq⟩
        induction edge using Sym2.ind with
        | _ p q =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at heq
          rcases heq with ⟨hp, hq⟩ | ⟨hp, hq⟩
          · have hbp : b = p := hinj hp.symm; subst hbp
            exact ⟨q, hq.symm, gReach_trans hab (gReach_of_mem hedge)⟩
          · have hbq : b = q := hinj hq.symm; subst hbq
            exact ⟨p, hp.symm, gReach_trans hab (gReach_of_mem (by rwa [Sym2.eq_swap]))⟩
    rcases hgen _ _ h i rfl with ⟨b, hb, hib⟩
    have : b = j := hinj hb.symm
    exact this ▸ hib
  · intro h
    induction h with
    | refl => exact gReach_refl _ _
    | tail _ hstep ih =>
      refine gReach_trans ih (gReach_of_mem ?_)
      simp only [liftEdges, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨_, hstep, by simp [Sym2.map_mk]⟩

open Classical in
/-- Universal Exponential Formula recurrence for component-closed graph classes! -/
lemma exp_formula_recurrence
    (P : ∀ n, Finset (Sym2 (Fin n)) → Prop)
    (Pconn : ∀ n, Finset (Sym2 (Fin n)) → Prop)
    (hconn_of : ∀ n E, Pconn n E → isConn E)
    (hsplit : ∀ (n : ℕ) (S : Finset (Fin (n + 1))) (h0S : (0 : Fin (n + 1)) ∈ S)
        (eS : Fin S.card ≃ ↥S) (eC : Fin (n + 1 - S.card) ≃ ↥(Sᶜ))
        (E₁ : Finset (Sym2 (Fin S.card))) (E₂ : Finset (Sym2 (Fin (n + 1 - S.card)))),
        Pconn S.card E₁ ∧ P (n + 1 - S.card) E₂ → P (n + 1) (liftEdges eS E₁ ∪ liftEdges eC E₂))
    (hcomp_only : ∀ (n : ℕ) (E : Finset (Sym2 (Fin (n + 1)))),
        P (n + 1) E →
        ∀ eS : Fin (gComp E 0).card ≃ ↥(gComp E 0),
        ∀ eC : Fin (n + 1 - (gComp E 0).card) ≃ ↥((gComp E 0)ᶜ),
          Pconn (gComp E 0).card (restrictEdges eS E) ∧
          P (n + 1 - (gComp E 0).card) (restrictEdges eC E))
    (n : ℕ) :
    (Finset.univ.filter (P (n + 1))).card =
      ∑ k ∈ Finset.range (n + 1),
        n.choose k * (Finset.univ.filter (Pconn (k + 1))).card *
          (Finset.univ.filter (P (n - k))).card := by
  -- Partition {E | P (n + 1) E} by S = gComp E 0 (which always contains 0)!
  have hpart : (Finset.univ.filter (P (n + 1))).card =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin (n + 1)))).filter (fun S => (0 : Fin (n + 1)) ∈ S),
        ((Finset.univ.filter (P (n + 1))).filter fun E => gComp E 0 = S).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext E
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hE; exact ⟨gComp E 0, mem_gComp_self E 0, hE, rfl⟩
      · rintro ⟨_, _, hE, _⟩; exact hE
    · intro S₁ _ S₂ _ hne
      refine Finset.disjoint_left.mpr fun E h1 h2 => ?_
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  -- Compute each fiber size = |Pconn S.card| * |P (n + 1 - S.card)|!
  have hfiber : ∀ S : Finset (Fin (n + 1)), (0 : Fin (n + 1)) ∈ S →
      ((Finset.univ.filter (P (n + 1))).filter fun E => gComp E 0 = S).card =
        (Finset.univ.filter (Pconn S.card)).card *
        (Finset.univ.filter (P (n + 1 - S.card))).card := by
    intro S h0S
    set m := S.card
    have hC_card : Sᶜ.card = n + 1 - m := by rw [Finset.card_compl, Fintype.card_fin]
    let eS : Fin m ≃ ↥S := (Fintype.equivFinOfCardEq (by simp [m])).symm
    let eC : Fin (n + 1 - m) ≃ ↥(Sᶜ) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hC_card])).symm
    rw [← Finset.card_product]
    symm
    refine Finset.card_nbij (fun p : Finset (Sym2 (Fin m)) × Finset (Sym2 (Fin (n + 1 - m))) =>
        liftEdges eS p.1 ∪ liftEdges eC p.2) ?_ ?_ ?_
    · -- Maps into fiber
      rintro ⟨E₁, E₂⟩ hp
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨hsplit n S h0S eS eC E₁ E₂ hp, ?_⟩
      -- Prove gComp (liftEdges eS E₁ ∪ liftEdges eC E₂) 0 = S!
      ext v
      simp only [mem_gComp_iff]
      have hconn1 : isConn E₁ := hconn_of m E₁ hp.1
      constructor
      · intro hreach
        -- No edge crosses between S and Sᶜ, so reachability from 0 ∈ S stays in S!
        have hstay : ∀ x y, gReach (liftEdges eS E₁ ∪ liftEdges eC E₂) x y → x ∈ S → y ∈ S := by
          intro x y hr
          induction hr with
          | refl => exact id
          | @tail y z _ hstep ih =>
            intro hxS
            have hyS : y ∈ S := ih hxS
            rcases Finset.mem_union.mp hstep with h1 | h2
            · exact liftEdges_subset_verts eS E₁ _ h1 (by simp)
            · have hyC : y ∈ Sᶜ := liftEdges_subset_verts eC E₂ _ h2 (by simp)
              exact absurd hyS (Finset.mem_compl.mp hyC)
        exact hstay 0 v hreach h0S
      · intro hvS
        have h1 : gReach E₁ (eS.symm ⟨0, h0S⟩) (eS.symm ⟨v, hvS⟩) := hconn1 _ _
        have h2 := (gReach_liftEdges_iff eS E₁ (eS.symm ⟨0, h0S⟩) (eS.symm ⟨v, hvS⟩)).mpr h1
        simp only [Equiv.apply_symm_apply] at h2
        -- Monotonicity of gReach under ⊆
        have hmono : ∀ x y, gReach (liftEdges eS E₁) x y → gReach (liftEdges eS E₁ ∪ liftEdges eC E₂) x y := by
          intro x y hr
          induction hr with
          | refl => exact gReach_refl _ _
          | tail _ hstep ih => exact gReach_trans ih (gReach_of_mem (Finset.mem_union_left _ hstep))
        exact hmono 0 v h2
    · -- Injective
      rintro ⟨E₁, E₂⟩ _ ⟨F₁, F₂⟩ _ heq
      -- Edges of liftEdges eS and liftEdges eC are disjoint (verts in S vs Sᶜ)!
      have hdisj : ∀ (A : Finset (Sym2 (Fin m))) (B : Finset (Sym2 (Fin (n + 1 - m)))),
          (liftEdges eS A ∪ liftEdges eC B).filter (fun a => a.toFinset ⊆ S) = liftEdges eS A ∧
          (liftEdges eS A ∪ liftEdges eC B).filter (fun a => a.toFinset ⊆ Sᶜ) = liftEdges eC B := by
        intro A B
        constructor
        · ext a; simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hA | hB, haS⟩
            · exact hA
            · exfalso
              have haC := liftEdges_subset_verts eC B a hB
              induction a using Sym2.ind with
              | _ x y =>
                have hxS : x ∈ S := haS (by simp)
                have hxC : x ∈ Sᶜ := haC (by simp)
                exact Finset.mem_compl.mp hxC hxS
          · intro hA; exact ⟨Or.inl hA, liftEdges_subset_verts eS A a hA⟩
        · ext a; simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hA | hB, haC⟩
            · exfalso
              have haS := liftEdges_subset_verts eS A a hA
              induction a using Sym2.ind with
              | _ x y =>
                have hxS : x ∈ S := haS (by simp)
                have hxC : x ∈ Sᶜ := haC (by simp)
                exact Finset.mem_compl.mp hxC hxS
            · exact hB
          · intro hB; exact ⟨Or.inr hB, liftEdges_subset_verts eC B a hB⟩
      dsimp only at heq
      have h1 : liftEdges eS E₁ = liftEdges eS F₁ := by
        rw [← (hdisj E₁ E₂).1, ← (hdisj F₁ F₂).1, heq]
      have h2 : liftEdges eC E₂ = liftEdges eC F₂ := by
        rw [← (hdisj E₁ E₂).2, ← (hdisj F₁ F₂).2, heq]
      have hE1 : E₁ = F₁ := by
        rw [← restrictEdges_liftEdges eS E₁, ← restrictEdges_liftEdges eS F₁, h1]
      have hE2 : E₂ = F₂ := by
        rw [← restrictEdges_liftEdges eC E₂, ← restrictEdges_liftEdges eC F₂, h2]
      exact Prod.ext hE1 hE2
    · -- Surjective
      intro E hE
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hE
      rcases hE with ⟨hPE, hcompE⟩
      refine ⟨(restrictEdges eS E, restrictEdges eC E), ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        subst hcompE
        exact hcomp_only n E hPE eS eC
      · dsimp only; rw [liftEdges_restrictEdges, liftEdges_restrictEdges]
        ext a
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
        · intro haE
          induction a using Sym2.ind with
          | _ x y =>
            have hxy : gReach E x y := gReach_of_mem haE
            by_cases hxS : x ∈ S
            · left; refine ⟨haE, ?_⟩
              have hyS : y ∈ S := by
                rw [← hcompE] at hxS ⊢; rw [mem_gComp_iff] at hxS ⊢
                exact gReach_trans hxS hxy
              simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
              exact ⟨hxS, hyS⟩
            · right; refine ⟨haE, ?_⟩
              have hyS : y ∉ S := by
                intro hyS
                rw [← hcompE] at hyS; rw [mem_gComp_iff] at hyS
                exact hxS (by rw [← hcompE, mem_gComp_iff]; exact gReach_trans hyS (gReach_symm hxy))
              simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff,
                         Finset.mem_compl]
              exact ⟨hxS, hyS⟩
  -- Sum over S containing 0 grouped by k = S.card - 1!
  rw [hpart]
  calc ∑ S ∈ (Finset.univ : Finset (Finset (Fin (n + 1)))).filter (fun S => (0 : Fin (n + 1)) ∈ S),
          ((Finset.univ.filter (P (n + 1))).filter fun E => gComp E 0 = S).card
      = ∑ S ∈ (Finset.univ : Finset (Finset (Fin (n + 1)))).filter (fun S => (0 : Fin (n + 1)) ∈ S),
          (Finset.univ.filter (Pconn S.card)).card *
          (Finset.univ.filter (P (n + 1 - S.card))).card :=
        Finset.sum_congr rfl fun S hS => hfiber S (Finset.mem_filter.mp hS).2
    _ = ∑ k ∈ Finset.range (n + 1),
          ∑ S ∈ ((Finset.univ : Finset (Finset (Fin (n + 1)))).filter (fun S => (0 : Fin (n + 1)) ∈ S)).filter
            (fun S => S.card - 1 = k),
            (Finset.univ.filter (Pconn S.card)).card *
            (Finset.univ.filter (P (n + 1 - S.card))).card := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin (n + 1)) => S.card - 1)]
        intro S hS
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, (Finset.mem_filter.mp hS).2⟩
        have hle : S.card ≤ n + 1 := by simpa using Finset.card_le_univ S
        exact Finset.mem_range.mpr (by omega)
    _ = ∑ k ∈ Finset.range (n + 1),
          n.choose k * (Finset.univ.filter (Pconn (k + 1))).card *
            (Finset.univ.filter (P (n - k))).card := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hconst : ∑ S ∈ ((Finset.univ : Finset (Finset (Fin (n + 1)))).filter (fun S => (0 : Fin (n + 1)) ∈ S)).filter
            (fun S => S.card - 1 = k),
              (Finset.univ.filter (Pconn S.card)).card *
              (Finset.univ.filter (P (n + 1 - S.card))).card =
            (((Finset.univ : Finset (Finset (Fin (n + 1)))).filter (fun S => (0 : Fin (n + 1)) ∈ S)).filter
              (fun S => S.card - 1 = k)).card *
              ((Finset.univ.filter (Pconn (k + 1))).card *
               (Finset.univ.filter (P (n - k))).card) := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun S hS => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
          have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, hS.1⟩
          have hSc : S.card = k + 1 := by omega
          rw [hSc, show n + 1 - (k + 1) = n - k by omega]
        rw [hconst, ← mul_assoc]
        congr 2
        -- Count subsets S of Fin (n + 1) containing 0 of size k + 1 = C(n, k)!
        have hcard_S : (((Finset.univ : Finset (Finset (Fin (n + 1)))).filter (fun S => (0 : Fin (n + 1)) ∈ S)).filter
            (fun S => S.card - 1 = k)).card =
            (Finset.powersetCard k ((Finset.univ : Finset (Fin (n + 1))).erase 0)).card := by
          refine Finset.card_nbij (fun S => S.erase 0) ?_ ?_ ?_
          · intro S hS
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
                       Finset.mem_powersetCard] at hS ⊢
            refine ⟨Finset.erase_subset_erase 0 (Finset.subset_univ S), ?_⟩
            rw [Finset.card_erase_of_mem hS.1]; exact hS.2
          · intro S₁ hS₁ S₂ hS₂ heq
            dsimp only at heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
            rw [← Finset.insert_erase hS₁.1, ← Finset.insert_erase hS₂.1, heq]
          · intro T hT
            simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT
            have h0T : (0 : Fin (n + 1)) ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
            refine ⟨insert 0 T, ?_, Finset.erase_insert h0T⟩
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
                       Finset.mem_insert_self, Finset.card_insert_of_notMem h0T, hT.2,
                       Nat.add_sub_cancel]
        rw [hcard_S, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (n + 1))),
            Finset.card_univ, Fintype.card_fin]; simp

/-- Labeled trees on `Fin n`: connected forests (`E ∈ forestSet n ∧ isConn E`). -/
noncomputable def treeSet (n : ℕ) : Finset (Finset (Sym2 (Fin n))) :=
  open Classical in
  (forestSet n).filter isConn

/-- Number of connected components of a graph `E` on `V`. -/
noncomputable def numComps {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)) : ℕ :=
  (Finset.univ.image (gComp E)).card

lemma numComps_empty {V : Type*} [Fintype V] [DecidableEq V] : numComps (∅ : Finset (Sym2 V)) = Fintype.card V := by
  classical
  unfold numComps
  rw [Finset.card_image_of_injective]
  · simp
  · intro u v heq
    have hu : u ∈ gComp (∅ : Finset (Sym2 V)) v := heq ▸ mem_gComp_self ∅ u
    rw [mem_gComp_iff] at hu
    cases hu with
    | refl => rfl
    | tail _ hstep => simp at hstep

lemma numComps_insert_ge {V : Type*} [Fintype V] [DecidableEq V] (e : Sym2 V) (E : Finset (Sym2 V)) :
    numComps E ≤ numComps (insert e E) + 1 := by
  classical
  induction e using Sym2.ind with
  | _ a b =>
    -- Every component of E not equal to gComp E b maps injectively to a component of (insert s(a,b) E)
    -- Wait: simpler! Any vertex w with gReach (insert s(a,b) E) u w satisfies either gReach E u w
    -- OR (gReach E u a ∧ gReach E b w) OR (gReach E u b ∧ gReach E a w)!
    have hreach_ins : ∀ u w : V, gReach (insert s(a, b) E) u w →
        gReach E u w ∨ (gReach E u a ∧ gReach E b w) ∨ (gReach E u b ∧ gReach E a w) := by
      intro u w hr
      induction hr with
      | refl => exact Or.inl (gReach_refl E u)
      | @tail x y _ hstep ih =>
        rcases Finset.mem_insert.mp hstep with hab | hxE
        · rcases Sym2.eq_iff.mp hab with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
          · subst hxa; subst hyb
            rcases ih with h | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inr (Or.inl ⟨h, gReach_refl E y⟩)
            · exact Or.inr (Or.inl ⟨h1, gReach_refl E y⟩)
            · exact Or.inl h1
          · subst hxb; subst hya
            rcases ih with h | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inr (Or.inr ⟨h, gReach_refl E y⟩)
            · exact Or.inl h1
            · exact Or.inr (Or.inr ⟨h1, gReach_refl E y⟩)
        · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (gReach_trans h (gReach_of_mem hxE))
          · exact Or.inr (Or.inl ⟨h1, gReach_trans h2 (gReach_of_mem hxE)⟩)
          · exact Or.inr (Or.inr ⟨h1, gReach_trans h2 (gReach_of_mem hxE)⟩)
    -- Therefore, the map C ↦ (gComp (insert s(a,b) E) u for u ∈ C) is injective on (comps E).erase (gComp E b)!
    have hle : ((Finset.univ.image (gComp E)).erase (gComp E b)).card ≤
        (Finset.univ.image (gComp (insert s(a, b) E))).card := by
      refine Finset.card_le_card_of_injOn
        (fun C : Finset V => if h : C.Nonempty then gComp (insert s(a, b) E) h.choose else ∅) ?_ ?_
      · intro C hC
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and] at hC ⊢
        rcases hC.2 with ⟨u, rfl⟩
        have hne : (gComp E u).Nonempty := ⟨u, mem_gComp_self E u⟩
        rw [dif_pos hne]
        exact ⟨hne.choose, rfl⟩
      · intro C₁ hC₁ C₂ hC₂ heq
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and] at hC₁ hC₂
        rcases hC₁.2 with ⟨u₁, rfl⟩
        rcases hC₂.2 with ⟨u₂, rfl⟩
        have hne1 : (gComp E u₁).Nonempty := ⟨u₁, mem_gComp_self E u₁⟩
        have hne2 : (gComp E u₂).Nonempty := ⟨u₂, mem_gComp_self E u₂⟩
        dsimp only at heq; rw [dif_pos hne1, dif_pos hne2] at heq
        set v₁ := hne1.choose
        set v₂ := hne2.choose
        have hv1 : gReach E u₁ v₁ := (mem_gComp_iff E u₁ v₁).mp hne1.choose_spec
        have hv2 : gReach E u₂ v₂ := (mem_gComp_iff E u₂ v₂).mp hne2.choose_spec
        have h12 : gReach (insert s(a, b) E) v₁ v₂ :=
          (mem_gComp_iff _ v₁ v₂).mp (heq.symm ▸ mem_gComp_self _ v₂)
        have hne_b1 : ¬ gReach E v₁ b := fun h => hC₁.1 (gComp_eq_of_mem ((mem_gComp_iff E b u₁).mpr (gReach_symm (gReach_trans hv1 h))))
        have hne_b2 : ¬ gReach E v₂ b := fun h => hC₂.1 (gComp_eq_of_mem ((mem_gComp_iff E b u₂).mpr (gReach_symm (gReach_trans hv2 h))))
        rcases hreach_ins v₁ v₂ h12 with h | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact (gComp_eq_of_mem ((mem_gComp_iff E u₁ u₂).mpr (gReach_trans hv1 (gReach_trans h (gReach_symm hv2))))).symm
        · exact absurd (gReach_symm h2) hne_b2
        · exact absurd h1 hne_b1
    change _ ≤ numComps (insert s(a, b) E) at hle
    have hmem : gComp E b ∈ Finset.univ.image (gComp E) := Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
    have h1 := Finset.card_erase_add_one hmem
    change ((Finset.univ.image (gComp E)).erase (gComp E b)).card + 1 = numComps E at h1
    omega

lemma numComps_add_card_ge {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)) :
    Fintype.card V ≤ numComps E + E.card := by
  induction E using Finset.induction_on with
  | empty => simp [numComps_empty]
  | @insert e E' he ih =>
    rw [Finset.card_insert_of_notMem he]
    have := numComps_insert_ge e E'
    omega

lemma isConn_iff_numComps_eq_one {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (E : Finset (Sym2 V)) :
    isConn E ↔ numComps E = 1 := by
  classical
  constructor
  · intro hc
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have heq : Finset.univ.image (gComp E) = {gComp E v₀} := by
      ext C; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨u, rfl⟩; exact gComp_eq_of_mem ((mem_gComp_iff E v₀ u).mpr (hc v₀ u))
      · rintro rfl; exact ⟨v₀, rfl⟩
    unfold numComps; rw [heq, Finset.card_singleton]
  · intro h1 u v
    unfold numComps at h1
    rcases Finset.card_eq_one.mp h1 with ⟨C, hC⟩
    have hu : gComp E u = C := Finset.mem_singleton.mp (hC ▸ Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)
    have hv : gComp E v = C := Finset.mem_singleton.mp (hC ▸ Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
    exact (mem_gComp_iff E u v).mp (hu.symm ▸ hv ▸ mem_gComp_self E v)

/-- A forest `E ∈ forestSet n` (`n ≥ 1`) is a tree iff `E.card + 1 = n`! -/
lemma mem_treeSet_iff_card {n : ℕ} (hn : 1 ≤ n) (E : Finset (Sym2 (Fin n))) :
    E ∈ treeSet n ↔ E ∈ forestSet n ∧ E.card + 1 = n := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  classical
  simp only [treeSet, Finset.mem_filter]
  constructor
  · rintro ⟨hF, hconn⟩
    refine ⟨hF, ?_⟩
    have h1 := numComps_add_card_ge E
    rw [Fintype.card_fin, (isConn_iff_numComps_eq_one E).mp hconn] at h1
    have hF' : (∀ e ∈ E, ¬ e.IsDiag) ∧ ∀ S : Finset (Fin n), S.Nonempty → (E.filter fun e => e.toFinset ⊆ S).card < S.card := by
      simpa [forestSet] using hF
    have h2 := hF'.2 Finset.univ Finset.univ_nonempty
    have hall : E.filter (fun e => e.toFinset ⊆ Finset.univ) = E := Finset.filter_true_of_mem fun _ _ => Finset.subset_univ _
    rw [hall, Finset.card_univ, Fintype.card_fin] at h2
    omega
  · rintro ⟨hF, hcard⟩
    refine ⟨hF, ?_⟩
    rw [isConn_iff_numComps_eq_one]
    have hF' : (∀ e ∈ E, ¬ e.IsDiag) ∧ ∀ S : Finset (Fin n), S.Nonempty → (E.filter fun e => e.toFinset ⊆ S).card < S.card := by
      simpa [forestSet] using hF
    -- Sum |E[C]| ≤ |C| - 1 over all components C ∈ Finset.univ.image (gComp E)!
    set Cs := Finset.univ.image (gComp E)
    have hdisj : Set.PairwiseDisjoint (Cs : Set (Finset (Fin n))) id := by
      intro C₁ hC₁ C₂ hC₂ hne
      simp only [Cs, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hC₁ hC₂
      rcases hC₁ with ⟨u₁, rfl⟩; rcases hC₂ with ⟨u₂, rfl⟩
      refine Finset.disjoint_left.mpr fun w hw1 hw2 => hne ?_
      exact (gComp_eq_of_mem hw1).symm.trans (gComp_eq_of_mem hw2)
    have hsum_v : ∑ C ∈ Cs, C.card = n := by
      have hbu : (Cs.biUnion id).card = ∑ C ∈ Cs, C.card := Finset.card_biUnion hdisj
      rw [← hbu]
      have hall : Cs.biUnion id = Finset.univ := by
        ext v; simp only [Finset.mem_biUnion, Cs, Finset.mem_image, Finset.mem_univ, true_and,
                          id_eq, iff_true]
        exact ⟨gComp E v, ⟨v, rfl⟩, mem_gComp_self E v⟩
      rw [hall, Finset.card_univ, Fintype.card_fin]
    have hsum_e : ∑ C ∈ Cs, (E.filter fun e => e.toFinset ⊆ C).card = E.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext e
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, ha, _⟩; exact ha
        · intro haE
          induction e using Sym2.ind with
          | _ x y =>
            refine ⟨gComp E x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩, haE, ?_⟩
            simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
            exact ⟨mem_gComp_self E x, (mem_gComp_iff E x y).mpr (gReach_of_mem haE)⟩
      · intro C₁ hC₁ C₂ hC₂ hne
        have hd := hdisj hC₁ hC₂ hne
        refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
        simp only [Finset.mem_filter] at he1 he2
        induction e using Sym2.ind with
        | _ x y =>
          rw [Sym2.toFinset_mk_eq] at he1 he2
          exact Finset.disjoint_left.mp hd (he1.2 (Finset.mem_insert_self x {y})) (he2.2 (Finset.mem_insert_self x {y}))
    have hlt_all : ∑ C ∈ Cs, ((E.filter fun e => e.toFinset ⊆ C).card + 1) ≤ ∑ C ∈ Cs, C.card := by
      refine Finset.sum_le_sum fun C hC => ?_
      simp only [Cs, Finset.mem_image, Finset.mem_univ, true_and] at hC
      rcases hC with ⟨u, rfl⟩
      exact hF'.2 (gComp E u) ⟨u, mem_gComp_self E u⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hsum_e, hsum_v] at hlt_all
    have hpos : 1 ≤ Cs.card := Finset.card_pos.mpr ⟨gComp E ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    change Cs.card = 1; omega

/-- Pitman's double-counting proof of Cayley's formula: `n * |treeSet n| = n ^ (n - 1)` for `n ≥ 1`! -/
lemma cayley_formula {n : ℕ} (hn : 1 ≤ n) :
    n * (treeSet n).card = n ^ (n - 1) := by
  classical
  -- A directed rooted forest of size k is a Finset D : Finset (Fin n × Fin n) such that:
  -- 1) every vertex has in-degree ≤ 1 (∀ v, (D.filter (·.2 = v)).card ≤ 1)
  -- 2) its undirected edge set U(D) = D.image (fun p => s(p.1, p.2)) has |U(D)| = |D| and U(D) ∈ forestSet n!
  let undir (D : Finset (Fin n × Fin n)) : Finset (Sym2 (Fin n)) := D.image fun p => s(p.1, p.2)
  let isRF (D : Finset (Fin n × Fin n)) : Prop :=
    (∀ v : Fin n, (D.filter fun p => p.2 = v).card ≤ 1) ∧
    (undir D).card = D.card ∧ undir D ∈ forestSet n
  -- Count ordered sequences of k directed edges forming a rooted forest!
  let rfSeq (k : ℕ) : Finset (Fin k → Fin n × Fin n) :=
    Finset.univ.filter fun f =>
      Function.Injective f ∧ isRF (Finset.univ.image f)
  -- Step 1: |rfSeq k| = n^k * ∏_{i=0}^{k-1} (n - 1 - i) for k ≤ n - 1!
  have hseq_card : ∀ k : ℕ, k ≤ n - 1 →
      (rfSeq k).card = n ^ k * ∏ i ∈ Finset.range k, (n - 1 - i) := by
    intro k hk
    induction k with
    | zero =>
      have heq : rfSeq 0 = {Fin.elim0} := by
        ext f; simp only [rfSeq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; funext i; exact Fin.elim0 i
        · rintro rfl
          have hemp : Finset.univ.image (Fin.elim0 : Fin 0 → Fin n × Fin n) = ∅ := by ext p; simp
          rw [hemp]
          refine ⟨fun i _ _ => Fin.elim0 i, fun v => by simp, by simp [undir], ?_⟩
          classical rw [forestSet, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by simp [undir], fun S hSne => by simpa [undir] using Finset.card_pos.mpr hSne⟩
      rw [heq, Finset.card_singleton]; simp
    | succ k ih =>
      -- Every f ∈ rfSeq (k + 1) splits into (f ∘ Fin.castSucc ∈ rfSeq k, e = f (Fin.last k))!
      -- For fixed f₀ ∈ rfSeq k, how many directed edges (u, v) extend D = image f₀ to a rooted forest?
      -- Answer: u is arbitrary (n choices), and v must be a root of D NOT in u's component!
      -- Wait: D has exactly n - k roots (since every vertex has in-degree ≤ 1 and |D| = k),
      -- and each component of D has at least 1 root (and since it's a tree on |C| vertices with |C| - 1 edges,
      -- sum of in-degrees in C is |C| - 1, so each component has EXACTLY 1 root!).
      -- Therefore, for every u : Fin n, there are EXACTLY n - k - 1 valid choices of v!
      have hfib : ∀ f₀ ∈ rfSeq k,
          ((Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
            p ∉ Finset.univ.image f₀ ∧ isRF (insert p (Finset.univ.image f₀))).card =
          n * (n - 1 - k) := by
        intro f₀ hf₀
        simp only [rfSeq, Finset.mem_filter, Finset.mem_univ, true_and] at hf₀
        rcases hf₀ with ⟨hinj0, hindeg0, hucard0, hfor0⟩
        set D := Finset.univ.image f₀
        have hD_card : D.card = k := by rw [Finset.card_image_of_injective _ hinj0, Finset.card_univ, Fintype.card_fin]
        have hfor0' : (∀ e ∈ undir D, ¬ e.IsDiag) ∧
            ∀ S : Finset (Fin n), S.Nonempty → ((undir D).filter fun e => e.toFinset ⊆ S).card < S.card := by
          simpa [forestSet] using hfor0
        -- Define roots of D: vertices with in-degree 0
        let roots : Finset (Fin n) := Finset.univ.filter fun v => ∀ p ∈ D, p.2 ≠ v
        have hroots_card : roots.card = n - k := by
          have him : (D.image Prod.snd).card = D.card := by
            rw [Finset.card_image_iff]
            intro p₁ hp₁ p₂ hp₂ heq
            have hle := hindeg0 p₁.2
            have hsub : ({p₁, p₂} : Finset (Fin n × Fin n)) ⊆ D.filter fun p => p.2 = p₁.2 := by
              intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hp₁, rfl⟩
              · exact Finset.mem_filter.mpr ⟨hp₂, heq.symm⟩
            by_contra hne
            have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; omega
          have hcompl : roots = (D.image Prod.snd)ᶜ := by
            ext v; simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Finset.mem_image, not_exists, not_and]
          rw [hcompl, Finset.card_compl, Fintype.card_fin, him, hD_card]
        -- Each component C = gComp (undir D) u contains EXACTLY 1 root!
        have hcomp_root : ∀ u : Fin n, (roots ∩ gComp (undir D) u).card = 1 := by
          intro u
          set C := gComp (undir D) u
          -- Every edge p ∈ D with p.2 ∈ C has p.1 ∈ C (since s(p.1, p.2) ∈ undir D)!
          have hin_C : (D.filter fun p => p.2 ∈ C).card ≤ ((undir D).filter fun e => e.toFinset ⊆ C).card := by
            refine Finset.card_le_card_of_injOn (fun p => s(p.1, p.2)) ?_ ?_
            · intro p hp
              simp only [Finset.mem_coe, Finset.mem_filter] at hp ⊢
              refine ⟨Finset.mem_image.mpr ⟨p, hp.1, rfl⟩, ?_⟩
              have hp1C : p.1 ∈ C := by
                rw [mem_gComp_iff] at hp ⊢
                exact gReach_trans hp.2 (gReach_symm (gReach_of_mem (Finset.mem_image.mpr ⟨p, hp.1, rfl⟩)))
              simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
              exact ⟨hp1C, hp.2⟩
            · intro p₁ hp₁ p₂ hp₂ heq
              have hcard_eq : (D.image fun p => s(p.1, p.2)).card = D.card := hucard0
              exact (Finset.card_image_iff.mp hcard_eq) (Finset.mem_filter.mp hp₁).1 (Finset.mem_filter.mp hp₂).1 heq
          -- And |C \ roots| = |D.filter (p.2 ∈ C)| < |C|, so |roots ∩ C| ≥ 1!
          have hnonroot : (C \ roots).card = (D.filter fun p => p.2 ∈ C).card := by
            symm
            refine Finset.card_nbij Prod.snd ?_ ?_ ?_
            · intro p hp
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff, roots, Finset.mem_univ,
                         true_and, not_forall, not_not] at hp ⊢
              exact ⟨hp.2, p, hp.1, rfl⟩
            · intro p₁ hp₁ p₂ hp₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
              have hle := hindeg0 p₁.2
              by_contra hne
              have hsub : ({p₁, p₂} : Finset (Fin n × Fin n)) ⊆ D.filter fun p => p.2 = p₁.2 := by
                intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
                rcases hp with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨hp₁.1, rfl⟩
                · exact Finset.mem_filter.mpr ⟨hp₂.1, heq.symm⟩
              have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; omega
            · intro v hv
              simp only [Finset.mem_coe, Finset.mem_sdiff, roots, Finset.mem_filter, Finset.mem_univ,
                         true_and, not_forall, not_not] at hv
              rcases hv.2 with ⟨p, hpD, rfl⟩
              exact ⟨p, by simp only [Finset.mem_coe, Finset.mem_filter]; exact ⟨hpD, hv.1⟩, rfl⟩
          have hC_ge1 : 1 ≤ (roots ∩ C).card := by
            have hlt := hfor0'.2 C ⟨u, mem_gComp_self _ u⟩
            have hsplit_C : (C \ roots).card + (C ∩ roots).card = C.card := Finset.card_sdiff_add_card_inter C roots
            rw [Finset.inter_comm] at hsplit_C
            omega
          -- Moreover, sum over ALL components C of (roots ∩ C).card = roots.card = n - k,
          -- while numComps (undir D) ≥ n - k (by numComps_add_card_ge)!
          -- Since every component has ≥ 1 root, EVERY component has EXACTLY 1 root!
          set Cs := Finset.univ.image (gComp (undir D))
          have hdisj : Set.PairwiseDisjoint (Cs : Set (Finset (Fin n))) id := by
            intro C₁ hC₁ C₂ hC₂ hne
            simp only [Cs, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hC₁ hC₂
            rcases hC₁ with ⟨u₁, rfl⟩; rcases hC₂ with ⟨u₂, rfl⟩
            refine Finset.disjoint_left.mpr fun w hw1 hw2 => hne ?_
            exact (gComp_eq_of_mem hw1).symm.trans (gComp_eq_of_mem hw2)
          have hge1_all : ∀ C' ∈ Cs, 1 ≤ (roots ∩ C').card := by
            intro C' hC'
            simp only [Cs, Finset.mem_image, Finset.mem_univ, true_and] at hC'
            rcases hC' with ⟨w, rfl⟩
            have hlt := hfor0'.2 (gComp (undir D) w) ⟨w, mem_gComp_self _ w⟩
            have hin_C' : (D.filter fun p => p.2 ∈ gComp (undir D) w).card ≤
                ((undir D).filter fun e => e.toFinset ⊆ gComp (undir D) w).card := by
              refine Finset.card_le_card_of_injOn (fun p => s(p.1, p.2)) ?_ ?_
              · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter] at hp ⊢
                refine ⟨Finset.mem_image.mpr ⟨p, hp.1, rfl⟩, ?_⟩
                have hp1 : p.1 ∈ gComp (undir D) w := by
                  rw [mem_gComp_iff] at hp ⊢
                  exact gReach_trans hp.2 (gReach_symm (gReach_of_mem (Finset.mem_image.mpr ⟨p, hp.1, rfl⟩)))
                simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
                exact ⟨hp1, hp.2⟩
              · intro p₁ hp₁ p₂ hp₂ heq
                exact (Finset.card_image_iff.mp hucard0) (Finset.mem_filter.mp hp₁).1 (Finset.mem_filter.mp hp₂).1 heq
            have hnr' : (gComp (undir D) w \ roots).card = (D.filter fun p => p.2 ∈ gComp (undir D) w).card := by
              symm
              refine Finset.card_nbij Prod.snd ?_ ?_ ?_
              · intro p hp
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff, roots, Finset.mem_univ,
                           true_and, not_forall, not_not] at hp ⊢
                exact ⟨hp.2, p, hp.1, rfl⟩
              · intro p₁ hp₁ p₂ hp₂ heq
                simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
                have hle := hindeg0 p₁.2; by_contra hne
                have hsub : ({p₁, p₂} : Finset (Fin n × Fin n)) ⊆ D.filter fun p => p.2 = p₁.2 := by
                  intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
                  rcases hp with rfl | rfl
                  · exact Finset.mem_filter.mpr ⟨hp₁.1, rfl⟩
                  · exact Finset.mem_filter.mpr ⟨hp₂.1, heq.symm⟩
                have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; omega
              · intro v hv
                simp only [Finset.mem_coe, Finset.mem_sdiff, roots, Finset.mem_filter, Finset.mem_univ,
                           true_and, not_forall, not_not] at hv
                rcases hv.2 with ⟨p, hpD, rfl⟩
                exact ⟨p, by simp only [Finset.mem_coe, Finset.mem_filter]; exact ⟨hpD, hv.1⟩, rfl⟩
            have hsp := Finset.card_sdiff_add_card_inter (gComp (undir D) w) roots
            rw [Finset.inter_comm] at hsp; omega
          have hsum_roots : ∑ C' ∈ Cs, (roots ∩ C').card = roots.card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext v
              simp only [Finset.mem_biUnion, Finset.mem_inter, Cs, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨_, _, hv, _⟩; exact hv
              · intro hv; exact ⟨gComp (undir D) v, ⟨v, rfl⟩, hv, mem_gComp_self _ v⟩
            · intro C₁ hC₁ C₂ hC₂ hne
              exact (hdisj hC₁ hC₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
          have hnc : n - k ≤ Cs.card := by
            have h1 := numComps_add_card_ge (undir D)
            rw [Fintype.card_fin, hucard0, hD_card] at h1
            change n ≤ Cs.card + k at h1; omega
          have hC_mem : C ∈ Cs := Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
          have hsum_er : ∑ C' ∈ Cs.erase C, 1 ≤ ∑ C' ∈ Cs.erase C, (roots ∩ C').card :=
            Finset.sum_le_sum fun C' hC' => hge1_all C' (Finset.mem_erase.mp hC').2
          rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hC_mem] at hsum_er
          have hsp := Finset.add_sum_erase Cs (fun C' => (roots ∩ C').card) hC_mem
          have hCs_pos : 1 ≤ Cs.card := Finset.card_pos.mpr ⟨C, hC_mem⟩
          omega
        -- Characterize valid extensions p = (u, v): v ∈ roots ∧ v ∉ gComp (undir D) u!
        have hvalid_eq : (Finset.univ : Finset (Fin n × Fin n)).filter
            (fun p => p ∉ D ∧ isRF (insert p D)) =
            (Finset.univ : Finset (Fin n × Fin n)).filter
            (fun p => p.2 ∈ roots ∧ p.2 ∉ gComp (undir D) p.1) := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hnotD, hindeg1, hucard1, hfor1⟩
            have hv_root : v ∈ roots := by
              simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and]
              intro p hpD hpv
              have hle := hindeg1 v
              have hne : (u, v) ≠ p := fun h => hnotD (h ▸ hpD)
              have hsub : ({(u, v), p} : Finset (Fin n × Fin n)) ⊆ (insert (u, v) D).filter fun q => q.2 = v := by
                intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, rfl⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hpD, hpv⟩
              have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; omega
            refine ⟨hv_root, fun hvC => ?_⟩
            -- If v ∈ gComp (undir D) u, then adding s(u, v) creates a cycle inside C = gComp (undir D) u!
            set C := gComp (undir D) u
            have hfor1' : (∀ e ∈ undir (insert (u, v) D), ¬ e.IsDiag) ∧
                ∀ S : Finset (Fin n), S.Nonempty → ((undir (insert (u, v) D)).filter fun e => e.toFinset ⊆ S).card < S.card := by
              simpa [forestSet] using hfor1
            -- On C, undir D ALREADY has |C| - 1 edges (since C is connected and a forest)!
            have hC_edges : ((undir D).filter fun e => e.toFinset ⊆ C).card = C.card - 1 := by
              -- Use numComps_add_card_ge on restrictEdges of C!
              have hlt := hfor0'.2 C ⟨u, mem_gComp_self _ u⟩
              -- Direct: let eC : Fin C.card ≃ ↥C; restrictEdges eC (undir D) is connected!
              let eC : Fin C.card ≃ ↥C := (Fintype.equivFinOfCardEq (by simp)).symm
              set Ec := restrictEdges eC (undir D)
              have hEc_card : Ec.card = ((undir D).filter fun e => e.toFinset ⊆ C).card := by
                rw [← liftEdges_restrictEdges eC (undir D)]; exact (Finset.card_map _).symm
              have hEc_conn : isConn Ec := by
                intro i j
                rw [← gReach_liftEdges_iff eC Ec i j, liftEdges_restrictEdges]
                -- Every step of gReach (undir D) from (eC i).val to (eC j).val stays inside C!
                have hr : gReach (undir D) (eC i).val (eC j).val :=
                  gReach_trans (gReach_symm ((mem_gComp_iff _ u _).mp (eC i).2)) ((mem_gComp_iff _ u _).mp (eC j).2)
                have hstay : ∀ x y, gReach (undir D) x y → x ∈ C → gReach ((undir D).filter fun e => e.toFinset ⊆ C) x y := by
                  intro x y hxy
                  induction hxy with
                  | refl => intro _; exact gReach_refl _ _
                  | @tail y z hyx hstep ih =>
                    intro hxC
                    have hyC : y ∈ C := (mem_gComp_iff _ u y).mpr (gReach_trans ((mem_gComp_iff _ u x).mp hxC) hyx)
                    have hzC : z ∈ C := (mem_gComp_iff _ u z).mpr (gReach_trans ((mem_gComp_iff _ u y).mp hyC) (gReach_of_mem hstep))
                    refine gReach_trans (ih hxC) (gReach_of_mem (Finset.mem_filter.mpr ⟨hstep, ?_⟩))
                    simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
                    exact ⟨hyC, hzC⟩
                exact hstay _ _ hr (eC i).2
              haveI : Nonempty (Fin C.card) := ⟨⟨0, Finset.card_pos.mpr ⟨u, mem_gComp_self _ u⟩⟩⟩
              have h1 := numComps_add_card_ge Ec
              rw [Fintype.card_fin, (isConn_iff_numComps_eq_one Ec).mp hEc_conn, hEc_card] at h1
              omega
            have hnot_in : s(u, v) ∉ undir D := by
              intro hmem
              have h1 : (undir (insert (u, v) D)).card = (undir D).card := by
                simp only [undir, Finset.image_insert, Finset.insert_eq_of_mem hmem]
              rw [hucard1, Finset.card_insert_of_notMem hnotD, hucard0] at h1; omega
            have hfilt_ins : ((undir (insert (u, v) D)).filter fun e => e.toFinset ⊆ C) =
                insert s(u, v) ((undir D).filter fun e => e.toFinset ⊆ C) := by
              simp only [undir, Finset.image_insert, Finset.filter_insert]
              rw [if_pos (by simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨mem_gComp_self _ u, hvC⟩)]
            have hlt1 := hfor1'.2 C ⟨u, mem_gComp_self _ u⟩
            rw [hfilt_ins, Finset.card_insert_of_notMem (fun h => hnot_in (Finset.mem_filter.mp h).1), hC_edges] at hlt1
            have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr ⟨u, mem_gComp_self _ u⟩
            omega
          · rintro ⟨hv_root, hv_notC⟩
            have huv : u ≠ v := fun h => hv_notC (h ▸ mem_gComp_self _ u)
            have hv_no_in : ∀ p ∈ D, p.2 ≠ v := (Finset.mem_filter.mp hv_root).2
            have hnotD : (u, v) ∉ D := fun h => hv_no_in (u, v) h rfl
            have hnot_undir : s(u, v) ∉ undir D := fun h => hv_notC ((mem_gComp_iff _ u v).mpr (gReach_of_mem h))
            refine ⟨hnotD, ?_, ?_, ?_⟩
            · intro w
              rw [Finset.filter_insert]
              by_cases hvw : v = w
              · subst hvw
                have hempty : D.filter (fun p => p.2 = v) = ∅ := by
                  ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                  exact hv_no_in p
                simp [hempty]
              · simp [hvw, hindeg0 w]
            · simp only [undir, Finset.image_insert, Finset.card_insert_of_notMem hnot_undir,
                         Finset.card_insert_of_notMem hnotD, hucard0]
            · -- Check undir (insert (u, v) D) ∈ forestSet n!
              classical rw [forestSet, Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_, fun S hSne => ?_⟩
              · intro e he
                simp only [undir, Finset.image_insert, Finset.mem_insert] at he
                rcases he with rfl | he
                · simpa [Sym2.isDiag_iff_proj_eq] using huv
                · exact hfor0'.1 e he
              · simp only [undir, Finset.image_insert, Finset.filter_insert]
                by_cases huvS : (s(u, v) : Sym2 (Fin n)).toFinset ⊆ S
                · rw [if_pos huvS, Finset.card_insert_of_notMem (fun h => hnot_undir (Finset.mem_filter.mp h).1)]
                  -- Since u, v ∈ S and u, v are in DIFFERENT components of undir D,
                  -- split S into S₁ = S ∩ gComp (undir D) u and S₂ = S \ gComp (undir D) u (both nonempty!)
                  set S₁ := S ∩ gComp (undir D) u
                  set S₂ := S \ gComp (undir D) u
                  have huS : u ∈ S := huvS (by simp)
                  have hvS : v ∈ S := huvS (by simp)
                  have hS1_ne : S₁.Nonempty := ⟨u, Finset.mem_inter.mpr ⟨huS, mem_gComp_self _ u⟩⟩
                  have hS2_ne : S₂.Nonempty := ⟨v, Finset.mem_sdiff.mpr ⟨hvS, hv_notC⟩⟩
                  have hlt1 := hfor0'.2 S₁ hS1_ne
                  have hlt2 := hfor0'.2 S₂ hS2_ne
                  have hcard_S : S₁.card + S₂.card = S.card := by
                    rw [add_comm]; exact Finset.card_sdiff_add_card_inter S (gComp (undir D) u)
                  -- Every edge of undir D inside S lies entirely in S₁ or entirely in S₂!
                  have hsub_e : ((undir D).filter fun e => e.toFinset ⊆ S) ⊆
                      ((undir D).filter fun e => e.toFinset ⊆ S₁) ∪ ((undir D).filter fun e => e.toFinset ⊆ S₂) := by
                    intro e he
                    simp only [Finset.mem_filter, Finset.mem_union] at he ⊢
                    induction e using Sym2.ind with
                    | _ x y =>
                      simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff] at he ⊢
                      by_cases hx : x ∈ gComp (undir D) u
                      · left; refine ⟨he.1, Finset.mem_inter.mpr ⟨he.2.1, hx⟩,
                          Finset.mem_inter.mpr ⟨he.2.2, (mem_gComp_iff _ u y).mpr (gReach_trans ((mem_gComp_iff _ u x).mp hx) (gReach_of_mem he.1))⟩⟩
                      · right; refine ⟨he.1, Finset.mem_sdiff.mpr ⟨he.2.1, hx⟩,
                          Finset.mem_sdiff.mpr ⟨he.2.2, fun hy => hx ((mem_gComp_iff _ u x).mpr (gReach_trans ((mem_gComp_iff _ u y).mp hy) (gReach_symm (gReach_of_mem he.1))))⟩⟩
                  have hle_e := (Finset.card_le_card hsub_e).trans (Finset.card_union_le _ _)
                  omega
                · rw [if_neg huvS]; exact hfor0'.2 S hSne
        rw [hvalid_eq]
        -- Group by u = p.1: for each u : Fin n, #{v | v ∈ roots ∧ v ∉ gComp (undir D) u} = n - k - 1!
        have hfib_u : ∀ u : Fin n,
            ((Finset.univ : Finset (Fin n)).filter fun v => v ∈ roots ∧ v ∉ gComp (undir D) u).card =
            n - 1 - k := by
          intro u
          have heq : ((Finset.univ : Finset (Fin n)).filter fun v => v ∈ roots ∧ v ∉ gComp (undir D) u) =
              roots \ gComp (undir D) u := by
            ext v; simp
          rw [heq]
          have h1 := Finset.card_sdiff_add_card_inter roots (gComp (undir D) u)
          rw [hroots_card, hcomp_root u] at h1; omega
        have hsum_u : ((Finset.univ : Finset (Fin n × Fin n)).filter
            fun p => p.2 ∈ roots ∧ p.2 ∉ gComp (undir D) p.1).card =
            ∑ u : Fin n, ((Finset.univ : Finset (Fin n)).filter fun v => v ∈ roots ∧ v ∉ gComp (undir D) u).card := by
          rw [Finset.card_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ => (Finset.card_filter _ _).symm
        rw [hsum_u]
        calc ∑ u : Fin n, ((Finset.univ : Finset (Fin n)).filter fun v => v ∈ roots ∧ v ∉ gComp (undir D) u).card
            = ∑ _u : Fin n, (n - 1 - k) := Finset.sum_congr rfl fun u _ => hfib_u u
          _ = n * (n - 1 - k) := by simp
      -- Now relate (rfSeq (k + 1)).card to ∑ f₀ ∈ rfSeq k, #{valid p}!
      have hrec : (rfSeq (k + 1)).card = (rfSeq k).card * (n * (n - 1 - k)) := by
        let split (f : Fin (k + 1) → Fin n × Fin n) : (Fin k → Fin n × Fin n) × (Fin n × Fin n) :=
          (fun i => f i.castSucc, f (Fin.last k))
        have hstep : (rfSeq (k + 1)).card =
            ∑ f₀ ∈ rfSeq k, ((Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
              p ∉ Finset.univ.image f₀ ∧ isRF (insert p (Finset.univ.image f₀))).card := by
          rw [← Finset.card_sigma]
          refine Finset.card_nbij (fun f => ⟨fun i => f i.castSucc, f (Fin.last k)⟩) ?_ ?_ ?_
          · intro f hf
            simp only [Finset.mem_coe, rfSeq, Finset.mem_filter, Finset.mem_univ, true_and,
                       Finset.mem_sigma] at hf ⊢
            rcases hf with ⟨hinj, hindeg, hucard, hfor⟩
            have him_eq : Finset.univ.image f = insert (f (Fin.last k)) (Finset.univ.image (fun i : Fin k => f i.castSucc)) := by
              ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro ⟨i, rfl⟩
                refine Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
              · rintro (rfl | ⟨j, rfl⟩)
                · exact ⟨Fin.last k, rfl⟩
                · exact ⟨j.castSucc, rfl⟩
            have hnot_mem : f (Fin.last k) ∉ Finset.univ.image (fun i : Fin k => f i.castSucc) := by
              intro h; rcases Finset.mem_image.mp h with ⟨j, _, hj⟩
              exact (Fin.castSucc_lt_last j).ne (hinj hj)
            set D0 := Finset.univ.image (fun i : Fin k => f i.castSucc)
            have hD0_sub : D0 ⊆ Finset.univ.image f := by rw [him_eq]; exact Finset.subset_insert _ _
            have hU0_sub : undir D0 ⊆ undir (Finset.univ.image f) := Finset.image_subset_image hD0_sub
            have hucard0 : (undir D0).card = D0.card := by
              have h1 := Finset.card_image_iff.mp hucard
              exact Finset.card_image_iff.mpr fun p hp q hq heq => h1 (hD0_sub hp) (hD0_sub hq) heq
            have hfor0 : undir D0 ∈ forestSet n := by
              have hfor' : (∀ e ∈ undir (Finset.univ.image f), ¬ e.IsDiag) ∧
                  ∀ S : Finset (Fin n), S.Nonempty → ((undir (Finset.univ.image f)).filter fun e => e.toFinset ⊆ S).card < S.card := by
                simpa [forestSet] using hfor
              classical rw [forestSet, Finset.mem_filter]
              refine ⟨Finset.mem_univ _, fun e he => hfor'.1 e (hU0_sub he), fun S hSne => ?_⟩
              exact lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hU0_sub)) (hfor'.2 S hSne)
            refine ⟨⟨fun a b h => Fin.castSucc_injective k (hinj h),
                     fun v => (Finset.card_le_card (Finset.filter_subset_filter _ hD0_sub)).trans (hindeg v),
                     hucard0, hfor0⟩, hnot_mem, ?_⟩
            rw [← him_eq]; exact ⟨hindeg, hucard, hfor⟩
          · intro f₁ _ f₂ _ heq
            simp only [Sigma.mk.injEq, heq_eq_eq] at heq
            funext i
            refine Fin.lastCases heq.2 (fun j => congrFun heq.1 j) i
          · rintro ⟨f₀, p⟩ hfp
            simp only [Finset.mem_coe, Finset.mem_sigma, rfSeq, Finset.mem_filter, Finset.mem_univ, true_and] at hfp
            rcases hfp with ⟨⟨hinj0, _⟩, hnot, hrf⟩
            let f : Fin (k + 1) → Fin n × Fin n := Fin.lastCases p f₀
            have him : Finset.univ.image f = insert p (Finset.univ.image f₀) := by
              ext q; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro ⟨i, rfl⟩
                refine Fin.lastCases (Or.inl (by simp [f])) (fun j => Or.inr ⟨j, by simp [f]⟩) i
              · rintro (rfl | ⟨j, rfl⟩)
                · exact ⟨Fin.last k, by simp [f]⟩
                · exact ⟨j.castSucc, by simp [f]⟩
            refine ⟨f, ?_, ?_⟩
            · simp only [Finset.mem_coe, rfSeq, Finset.mem_filter, Finset.mem_univ, true_and, him]
              refine ⟨fun a b hab => ?_, hrf⟩
              refine Fin.lastCases (Fin.lastCases (fun _ => rfl) (fun j h => ?_) b)
                (fun i => Fin.lastCases (fun h => ?_) (fun j h => ?_) b) a hab
              · simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at h
                exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h.symm⟩) hnot
              · simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at h
                exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩) hnot
              · simp only [f, Fin.lastCases_castSucc] at h
                exact congrArg Fin.castSucc (hinj0 h)
            · ext <;> simp [f]
        rw [hstep]
        calc ∑ f₀ ∈ rfSeq k, ((Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
                p ∉ Finset.univ.image f₀ ∧ isRF (insert p (Finset.univ.image f₀))).card
            = ∑ _f₀ ∈ rfSeq k, (n * (n - 1 - k)) := Finset.sum_congr rfl hfib
          _ = (rfSeq k).card * (n * (n - 1 - k)) := by simp
      rw [hrec, ih (by omega), Finset.prod_range_succ, pow_succ]
      ring
  -- Step 2: ∏ i ∈ range m, (m - i) = m!
  have hprod_fact : ∀ m : ℕ, ∏ i ∈ Finset.range m, (m - i) = m.factorial := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ, mul_comm]
      congr 1
      rw [← ih]
      refine Finset.prod_congr rfl fun i _ => by omega
  have hseq_top : (rfSeq (n - 1)).card = n ^ (n - 1) * (n - 1).factorial := by
    rw [hseq_card (n - 1) le_rfl, hprod_fact (n - 1)]
  -- Step 3: On the other hand, |rfSeq (n - 1)| = (n - 1)! * (n * |treeSet n|)!
  -- First: for every T ∈ treeSet n and r : Fin n, there is a UNIQUE D with isRF D ∧ undir D = T ∧ (∀ p ∈ D, p.2 ≠ r)!
  -- In fact, deleting any edge s(a, b) ∈ T splits T so r reaches EXACTLY ONE of a, b in T.erase s(a, b)!
  have hsplit_edge : ∀ T ∈ treeSet n, ∀ r : Fin n, ∀ a b : Fin n, s(a, b) ∈ T →
      (gReach (T.erase s(a, b)) r a ↔ ¬ gReach (T.erase s(a, b)) r b) := by
    intro T hT r a b hab
    have hT_for : T ∈ forestSet n := by simpa [treeSet] using (Finset.mem_filter.mp (by simpa [treeSet] using hT)).1
    have hT_conn : isConn T := (Finset.mem_filter.mp hT).2
    have hT_for' : (∀ e ∈ T, ¬ e.IsDiag) ∧ ∀ S : Finset (Fin n), S.Nonempty → (T.filter fun e => e.toFinset ⊆ S).card < S.card := by
      simpa [forestSet] using hT_for
    have hT_card : T.card + 1 = n := ((mem_treeSet_iff_card hn T).mp hT).2
    -- First: a and b are NOT reachable in T.erase s(a, b) (otherwise T.erase s(a, b) is still connected, contradicting numComps_add_card_ge!)
    have hnot_ab : ¬ gReach (T.erase s(a, b)) a b := by
      intro hreach_ab
      have hconn_er : isConn (T.erase s(a, b)) := by
        intro u v
        have h := hT_conn u v
        induction h with
        | refl => exact gReach_refl _ _
        | @tail x y _ hstep ih =>
          by_cases heq : s(x, y) = s(a, b)
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact gReach_trans ih hreach_ab
            · exact gReach_trans ih (gReach_symm hreach_ab)
          · exact gReach_trans ih (gReach_of_mem (Finset.mem_erase.mpr ⟨heq, hstep⟩))
      haveI : Nonempty (Fin n) := ⟨r⟩
      have h1 := numComps_add_card_ge (T.erase s(a, b))
      rw [Fintype.card_fin, (isConn_iff_numComps_eq_one _).mp hconn_er, Finset.card_erase_of_mem hab] at h1
      have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr ⟨s(a, b), hab⟩
      omega
    -- Second: prove for all u, gReach (T.erase s(a,b)) a u ∨ gReach (T.erase s(a,b)) b u!
    have hor' : ∀ u : Fin n, gReach (T.erase s(a, b)) a u ∨ gReach (T.erase s(a, b)) b u := by
      intro u
      have hr := hT_conn a u
      induction hr with
      | refl => exact Or.inl (gReach_refl _ _)
      | @tail x y _ hstep ih =>
        by_cases heq : s(x, y) = s(a, b)
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (gReach_refl _ _)
          · exact Or.inl (gReach_refl _ _)
        · rcases ih with h | h
          · exact Or.inl (gReach_trans h (gReach_of_mem (Finset.mem_erase.mpr ⟨heq, hstep⟩)))
          · exact Or.inr (gReach_trans h (gReach_of_mem (Finset.mem_erase.mpr ⟨heq, hstep⟩)))
    constructor
    · intro hra hrb
      exact hnot_ab (gReach_trans (gReach_symm hra) hrb)
    · intro hnotb
      rcases hor' r with h | h
      · exact gReach_symm h
      · exact absurd (gReach_symm h) hnotb
  -- Define the canonical rooted orientation orientTree T r : Finset (Fin n × Fin n)
  let orientTree (T : Finset (Sym2 (Fin n))) (r : Fin n) : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => s(p.1, p.2) ∈ T ∧ gReach (T.erase s(p.1, p.2)) r p.1
  -- Prove orientTree T r satisfies isRF, undir = T, and r has in-degree 0!
  have horient_prop : ∀ T ∈ treeSet n, ∀ r : Fin n,
      isRF (orientTree T r) ∧ undir (orientTree T r) = T ∧ (∀ p ∈ orientTree T r, p.2 ≠ r) := by
    intro T hT r
    have hT_for : T ∈ forestSet n := (Finset.mem_filter.mp hT).1
    have hT_conn : isConn T := (Finset.mem_filter.mp hT).2
    have hundir : undir (orientTree T r) = T := by
      ext e
      simp only [undir, Finset.mem_image, orientTree, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨hab, _⟩, rfl⟩; exact hab
      · intro heT
        induction e using Sym2.ind with
        | _ a b =>
          by_cases hra : gReach (T.erase s(a, b)) r a
          · exact ⟨(a, b), ⟨heT, hra⟩, rfl⟩
          · have hrb : gReach (T.erase s(b, a)) r b := by
              rw [Sym2.eq_swap]
              exact (hsplit_edge T hT r a b heT).not.mp hra |> not_not.mp
            exact ⟨(b, a), ⟨by rwa [Sym2.eq_swap], hrb⟩, Sym2.eq_swap⟩
    have hcard : (orientTree T r).card = T.card := by
      conv_rhs => rw [← hundir]
      symm; rw [Finset.card_image_iff]
      intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, orientTree, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        have hsp := hsplit_edge T hT r p₁.1 p₁.2 hp₁.1
        exact (hsp.mp hp₁.2) (by rw [h1, h2, Sym2.eq_swap]; exact hp₂.2)
    have hr_no_in : ∀ p ∈ orientTree T r, p.2 ≠ r := by
      intro ⟨a, b⟩ hp hbr
      subst hbr
      simp only [orientTree, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact (hsplit_edge T hT b a b hp.1).mp hp.2 (gReach_refl _ _)
    have hindeg : ∀ v : Fin n, ((orientTree T r).filter fun p => p.2 = v).card ≤ 1 := by
      intro v
      refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ => ?_
      simp only [Finset.mem_coe, Finset.mem_filter, orientTree, Finset.mem_univ, true_and] at hp₁ hp₂
      rcases p₁ with ⟨a₁, v₁⟩; rcases p₂ with ⟨a₂, v₂⟩
      dsimp only at hp₁ hp₂
      rcases hp₁ with ⟨hp₁, rfl⟩; rcases hp₂ with ⟨hp₂, rfl⟩
      by_contra hne
      have ha_ne : a₁ ≠ a₂ := fun h => hne (by subst h; rfl)
      have he_ne : s(a₂, v₂) ≠ s(a₁, v₂) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact ha_ne h1.symm
        · have hfor' : (∀ e ∈ T, ¬ e.IsDiag) := (by simpa [forestSet] using hT_for : _ ∧ _).1
          exact hfor' s(a₁, v₂) hp₁.1 (by simp [Sym2.isDiag_iff_proj_eq, h2])
      -- Wait: a₂ reaches r in T.erase s(a₂, v₂); does that path use s(a₁, v₂)?
      -- Even better: if s(a₁, v₂) is NOT on a path from r to a₂ in T.erase s(a₂, v₂),
      -- then r reaches a₂ in T.erase s(a₁, v₂), so r reaches v₂ via s(a₂, v₂) in T.erase s(a₁, v₂), contradicting hsplit_edge!
      -- If s(a₁, v₂) IS on the path from r to a₂, then r reaches v₂ in T.erase s(a₂, v₂), contradicting hsplit_edge!
      have hreach_or : ∀ u : Fin n, gReach (T.erase s(a₂, v₂)) r u →
          gReach (T.erase s(a₁, v₂)) r u ∨ gReach (T.erase s(a₂, v₂)) r v₂ := by
        intro u hr
        induction hr with
        | refl => exact Or.inl (gReach_refl _ _)
        | @tail x y hrx hstep ih =>
          rcases ih with h | h
          · by_cases heq : s(x, y) = s(a₁, v₂)
            · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (gReach_trans hrx (gReach_of_mem hstep))
              · exact Or.inr hrx
            · exact Or.inl (gReach_trans h (gReach_of_mem (Finset.mem_erase.mpr ⟨heq, (Finset.mem_erase.mp hstep).2⟩)))
          · exact Or.inr h
      rcases hreach_or a₂ hp₂.2 with h1 | h2
      · have hrv1 : gReach (T.erase s(a₁, v₂)) r v₂ :=
          gReach_trans h1 (gReach_of_mem (Finset.mem_erase.mpr ⟨he_ne, hp₂.1⟩))
        exact (hsplit_edge T hT r a₁ v₂ hp₁.1).mp hp₁.2 hrv1
      · exact (hsplit_edge T hT r a₂ v₂ hp₂.1).mp hp₂.2 h2
    exact ⟨⟨hindeg, by rw [hundir, hcard], by rw [hundir]; exact hT_for⟩, hundir, hr_no_in⟩
  -- Uniqueness: every D with isRF D and D.card = n - 1 equals orientTree (undir D) r for a unique r!
  have huniq : ∀ D : Finset (Fin n × Fin n), isRF D → D.card = n - 1 →
      undir D ∈ treeSet n ∧ ∃! r : Fin n, D = orientTree (undir D) r := by
    intro D ⟨hindeg, hucard, hfor⟩ hDcard
    have hT : undir D ∈ treeSet n := (mem_treeSet_iff_card hn _).mpr ⟨hfor, by omega⟩
    -- D has exactly n - (n - 1) = 1 root!
    have him : (D.image Prod.snd).card = n - 1 := by
      rw [Finset.card_image_iff.mpr, hDcard]
      intro p₁ hp₁ p₂ hp₂ heq
      have hle := hindeg p₁.2; by_contra hne
      have hsub : ({p₁, p₂} : Finset (Fin n × Fin n)) ⊆ D.filter fun p => p.2 = p₁.2 := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hp₁, rfl⟩
        · exact Finset.mem_filter.mpr ⟨hp₂, heq.symm⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; omega
    have hcompl_card : (D.image Prod.snd)ᶜ.card = 1 := by
      rw [Finset.card_compl, Fintype.card_fin, him]; omega
    rcases Finset.card_eq_one.mp hcompl_card with ⟨r, hr⟩
    have hr_root : ∀ p ∈ D, p.2 ≠ r := by
      intro p hp hpr
      have : r ∈ (D.image Prod.snd)ᶜ := hr ▸ Finset.mem_singleton_self r
      exact (Finset.mem_compl.mp this) (Finset.mem_image.mpr ⟨p, hp, hpr⟩)
    -- Prove D = orientTree (undir D) r!
    have hD_eq : D = orientTree (undir D) r := by
      -- Since both have card n - 1, sufficient to show D ⊆ orientTree (undir D) r!
      apply Finset.eq_of_subset_of_card_le
      · intro ⟨a, b⟩ hab
        simp only [orientTree, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsab : s(a, b) ∈ undir D := Finset.mem_image.mpr ⟨(a, b), hab, rfl⟩
        refine ⟨hsab, ?_⟩
        -- Prove gReach ((undir D).erase s(a, b)) r a by contradiction (if r reaches b, then in C = gComp ((undir D).erase s(a,b)) b,
        -- every v ∈ C \ {b} has an incoming edge in D inside C, and r ∈ C has NO incoming edge, wait:
        -- every v ∈ C except r has an incoming edge in D; if b ∈ C and r ∈ C, then b's incoming edge is (a, b) with a ∉ C,
        -- so D has at least |C| - 2 incoming edges in C? No, r ∈ C has 0 incoming edges, b has incoming edge from a ∉ C,
        -- wait: EVERY OTHER vertex in C has an incoming edge whose source MUST be in C (since no edge crosses C except (a,b))!
        -- Actually look at C_a = gComp ((undir D).erase s(a, b)) a: if r ∉ C_a, then EVERY vertex in C_a has an incoming edge in D!
        -- And every edge of D ending in C_a must start in C_a (because the ONLY edge of undir D crossing C_a is s(a,b), which ends at b ∉ C_a)!
        -- So |undir D inside C_a| ≥ |C_a|, contradicting forestSet!!
        by_contra hnot_ra
        set Ca := gComp ((undir D).erase s(a, b)) a
        have hnot_bCa : b ∉ Ca := by
          intro hbCa
          have hrb : gReach ((undir D).erase s(a, b)) r b :=
            (hsplit_edge (undir D) hT r a b hsab).not.mp hnot_ra |> not_not.mp
          exact hnot_ra (gReach_trans hrb (gReach_symm ((mem_gComp_iff _ a b).mp hbCa)))
        have hnot_rCa : r ∉ Ca := fun hrCa => hnot_ra (gReach_symm ((mem_gComp_iff _ a r).mp hrCa))
        -- Every v ∈ Ca has v ≠ r, so v ∈ D.image Prod.snd, i.e., ∃ p ∈ D, p.2 = v!
        have hex_in : ∀ v ∈ Ca, ∃ p ∈ D, p.2 = v := by
          intro v hv
          have hv_ne : v ≠ r := fun h => hnot_rCa (h ▸ hv)
          have : v ∉ (D.image Prod.snd)ᶜ := by rw [hr, Finset.mem_singleton]; exact hv_ne
          rw [Finset.mem_compl, not_not, Finset.mem_image] at this
          exact this
        have hle_in : Ca.card ≤ (D.filter fun p => p.2 ∈ Ca).card := by
          refine Finset.card_le_card_of_injOn (fun v => if h : v ∈ Ca then (hex_in v h).choose else (a, b)) ?_ ?_
          · intro v hv; simp only [Finset.mem_coe] at hv
            dsimp only; rw [dif_pos hv]
            simp only [Finset.mem_coe, Finset.mem_filter]
            exact ⟨(hex_in v hv).choose_spec.1, (hex_in v hv).choose_spec.2.symm ▸ hv⟩
          · intro v₁ hv₁ v₂ hv₂ heq
            simp only [Finset.mem_coe] at hv₁ hv₂
            dsimp only at heq; rw [dif_pos hv₁, dif_pos hv₂] at heq
            have h1 := (hex_in v₁ hv₁).choose_spec.2
            have h2 := (hex_in v₂ hv₂).choose_spec.2
            exact h1.symm.trans (congrArg Prod.snd heq |>.trans h2)
        have hle_e : (D.filter fun p => p.2 ∈ Ca).card ≤ ((undir D).filter fun e => e.toFinset ⊆ Ca).card := by
          refine Finset.card_le_card_of_injOn (fun p => s(p.1, p.2)) ?_ ?_
          · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter] at hp ⊢
            have hs : s(p.1, p.2) ∈ undir D := Finset.mem_image.mpr ⟨p, hp.1, rfl⟩
            have hne_ab : s(p.1, p.2) ≠ s(a, b) := by
              intro h
              have hp_eq : p = (a, b) := (Finset.card_image_iff.mp hucard) hp.1 hab h
              rw [hp_eq] at hp; exact hnot_bCa hp.2
            have hp1Ca : p.1 ∈ Ca := by
              rw [mem_gComp_iff] at hp ⊢
              exact gReach_trans hp.2 (gReach_symm (gReach_of_mem (Finset.mem_erase.mpr ⟨hne_ab, hs⟩)))
            refine ⟨hs, ?_⟩
            simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
            exact ⟨hp1Ca, hp.2⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            exact (Finset.card_image_iff.mp hucard) (Finset.mem_filter.mp hp₁).1 (Finset.mem_filter.mp hp₂).1 heq
        have hfor' : ∀ S : Finset (Fin n), S.Nonempty → ((undir D).filter fun e => e.toFinset ⊆ S).card < S.card :=
          (by simpa [forestSet] using hfor : _ ∧ _).2
        have hlt := hfor' Ca ⟨a, mem_gComp_self _ a⟩
        omega
      · have h1 := horient_prop (undir D) hT r
        have h2 : (orientTree (undir D) r).card = (undir D).card := by
          have h3 := h1.1.2.1; rw [h1.2.1] at h3; exact h3.symm
        rw [h2, hucard]
    refine ⟨hT, r, hD_eq, fun r' hr' => ?_⟩
    have hr'_no := (horient_prop (undir D) hT r').2.2
    rw [← hr'] at hr'_no
    have : r' ∈ (D.image Prod.snd)ᶜ := by
      simp only [Finset.mem_compl, Finset.mem_image, not_exists, not_and]
      exact hr'_no
    rw [hr, Finset.mem_singleton] at this
    exact this
  -- Count rfSeq (n - 1) by (T, r) ∈ treeSet n ×ˢ univ: each fiber has card (n - 1)!
  have hseq_tree : (rfSeq (n - 1)).card = (treeSet n).card * n * (n - 1).factorial := by
    -- Bijection: rfSeq (n - 1) ≃ (treeSet n ×ˢ Finset.univ) ×ˢ (Equiv.Perm (Fin (n - 1)))!
    -- Even simpler: partition rfSeq (n - 1) by D = Finset.univ.image f!
    let rfSet : Finset (Finset (Fin n × Fin n)) :=
      Finset.univ.filter fun D => isRF D ∧ D.card = n - 1
    have hrfSet_card : rfSet.card = (treeSet n).card * n := by
      have hcn : (treeSet n).card * n = (treeSet n ×ˢ (Finset.univ : Finset (Fin n))).card := by simp
      rw [hcn]
      symm
      refine Finset.card_nbij (fun p : Finset (Sym2 (Fin n)) × Fin n => orientTree p.1 p.2) ?_ ?_ ?_
      · rintro ⟨T, r⟩ hTr
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at hTr
        have hp := horient_prop T hTr r
        have hTc := ((mem_treeSet_iff_card hn T).mp hTr).2
        simp only [Finset.mem_coe, rfSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hp.1, by have := hp.1.2.1; rw [hp.2.1] at this; omega⟩
      · rintro ⟨T₁, r₁⟩ h1 ⟨T₂, r₂⟩ h2 heq
        dsimp only at heq
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at h1 h2
        have hp1 := horient_prop T₁ h1 r₁
        have hp2 := horient_prop T₂ h2 r₂
        have hT_eq : T₁ = T₂ := by rw [← hp1.2.1, ← hp2.2.1, heq]
        subst hT_eq
        have hu := (huniq (orientTree T₁ r₁) hp1.1 (by have := hp1.1.2.1; rw [hp1.2.1] at this; have := ((mem_treeSet_iff_card hn T₁).mp h1).2; omega)).2
        have hr_eq : r₁ = r₂ := by
          rcases hu with ⟨r0, _, huniq0⟩
          have h1' : r₁ = r0 := huniq0 r₁ (by rw [hp1.2.1])
          have h2' : r₂ = r0 := huniq0 r₂ (by rw [hp1.2.1, heq])
          exact h1'.trans h2'.symm
        exact Prod.ext rfl hr_eq
      · intro D hD
        simp only [Finset.mem_coe, rfSet, Finset.mem_filter, Finset.mem_univ, true_and] at hD
        rcases huniq D hD.1 hD.2 with ⟨hT, r, hDr, _⟩
        exact ⟨(undir D, r), by simp [hT], hDr.symm⟩
    -- Now each D ∈ rfSet has exactly (n - 1)! injective f : Fin (n - 1) → Fin n × Fin n with image f = D!
    have hpart : (rfSeq (n - 1)).card = ∑ D ∈ rfSet, ((rfSeq (n - 1)).filter fun f => Finset.univ.image f = D).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext f
        simp only [Finset.mem_biUnion, rfSet, rfSeq, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨hinj, hrf⟩
          exact ⟨Finset.univ.image f, ⟨hrf, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩, ⟨hinj, hrf⟩, rfl⟩
        · rintro ⟨_, _, hf, _⟩; exact hf
      · intro D₁ _ D₂ _ hne
        refine Finset.disjoint_left.mpr fun f h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hfib_D : ∀ D ∈ rfSet, ((rfSeq (n - 1)).filter fun f => Finset.univ.image f = D).card = (n - 1).factorial := by
      intro D hD
      simp only [rfSet, Finset.mem_filter, Finset.mem_univ, true_and] at hD
      let eD : Fin (n - 1) ≃ ↥D := (Fintype.equivFinOfCardEq (by simp [hD.2])).symm
      have hcp : (Finset.univ : Finset (Equiv.Perm (Fin (n - 1)))).card = (n - 1).factorial := by
        rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      rw [← hcp]
      symm
      refine Finset.card_nbij (fun σ : Equiv.Perm (Fin (n - 1)) => fun i => (eD (σ i)).val) ?_ ?_ ?_
      · intro σ _
        simp only [Finset.mem_coe, rfSeq, Finset.mem_filter, Finset.mem_univ, true_and]
        have hinj : Function.Injective (fun i : Fin (n - 1) => (eD (σ i)).val) :=
          fun a b h => σ.injective (eD.injective (Subtype.ext h))
        have him : Finset.univ.image (fun i : Fin (n - 1) => (eD (σ i)).val) = D := by
          ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact (eD (σ i)).2
          · intro hp; exact ⟨σ.symm (eD.symm ⟨p, hp⟩), by simp⟩
        exact ⟨⟨hinj, by rw [him]; exact hD.1⟩, him⟩
      · intro σ₁ _ σ₂ _ heq
        ext i; exact congrArg Fin.val (eD.injective (Subtype.ext (congrFun heq i)))
      · intro f hf
        simp only [Finset.mem_coe, rfSeq, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        rcases hf with ⟨⟨hinj, _⟩, him⟩
        have hmem : ∀ i : Fin (n - 1), f i ∈ D := fun i => him ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        let g : Fin (n - 1) → Fin (n - 1) := fun i => eD.symm ⟨f i, hmem i⟩
        have hginj : Function.Injective g := fun a b h => hinj (congrArg Subtype.val (eD.symm.injective h))
        let σ : Equiv.Perm (Fin (n - 1)) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
        refine ⟨σ, Finset.mem_univ _, ?_⟩
        ext i <;> simp [σ, g]
    rw [hpart]
    calc ∑ D ∈ rfSet, ((rfSeq (n - 1)).filter fun f => Finset.univ.image f = D).card
        = ∑ _D ∈ rfSet, (n - 1).factorial := Finset.sum_congr rfl hfib_D
      _ = rfSet.card * (n - 1).factorial := by simp
      _ = (treeSet n).card * n * (n - 1).factorial := by rw [hrfSet_card]
  have hfact_pos : 0 < (n - 1).factorial := Nat.factorial_pos (n - 1)
  have heq : (treeSet n).card * n * (n - 1).factorial = n ^ (n - 1) * (n - 1).factorial := by
    rw [← hseq_tree, hseq_top]
  have hcancel := Nat.eq_of_mul_eq_mul_right hfact_pos heq
  linarith

/-! ## Section 4B: Forest recurrence, tree recurrence, Hall's theorem, and choosable recurrence -/

/-- `|forestSet 0| = 1`. -/
lemma forestSet_zero_card : (forestSet 0).card = 1 := by
  classical
  have heq : forestSet 0 = {∅} := by
    ext E; simp only [forestSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; ext e; induction e using Sym2.ind with | _ a _ => exact Fin.elim0 a
    · rintro rfl; refine ⟨by simp, fun S hSne => ?_⟩
      rcases hSne with ⟨a, _⟩; exact Fin.elim0 a
  rw [heq, Finset.card_singleton]

lemma mem_forestSet_iff {n : ℕ} (E : Finset (Sym2 (Fin n))) :
    E ∈ forestSet n ↔ (∀ e ∈ E, ¬ e.IsDiag) ∧
      ∀ S : Finset (Fin n), S.Nonempty → (E.filter fun e => e.toFinset ⊆ S).card < S.card := by
  classical simp [forestSet]

/-- Helper: edges of `liftEdges e E` inside `A : Finset V` correspond to edges of `E` inside the preimage of `A`. -/
lemma card_filter_liftEdges {V : Type*} [DecidableEq V] {k : ℕ} {S : Finset V}
    (e : Fin k ≃ ↥S) (E : Finset (Sym2 (Fin k))) (A : Finset V) :
    ((liftEdges e E).filter fun a => a.toFinset ⊆ A).card =
      (E.filter fun b => b.toFinset ⊆ (Finset.univ.filter fun i : Fin k => (e i).val ∈ A)).card := by
  unfold liftEdges
  rw [Finset.filter_map, Finset.card_map]
  congr 1; ext b
  simp only [Finset.mem_filter, Function.comp_apply, Function.Embedding.coeFn_mk]
  refine and_congr_right fun _ => ?_
  induction b using Sym2.ind with
  | _ i j =>
    simp only [Sym2.map_mk, Sym2.toFinset_mk_eq, Finset.insert_subset_iff,
               Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]

lemma card_preimage_eq_inter {V : Type*} [DecidableEq V] {k : ℕ} {S : Finset V}
    (e : Fin k ≃ ↥S) (A : Finset V) :
    (Finset.univ.filter fun i : Fin k => (e i).val ∈ A).card = (A ∩ S).card := by
  refine Finset.card_nbij (fun i => (e i).val) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter] at hi ⊢
    exact ⟨hi, (e i).2⟩
  · intro i₁ _ i₂ _ h; exact e.injective (Subtype.ext h)
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_inter] at hx
    exact ⟨e.symm ⟨x, hx.2⟩, by simp [hx.1], by simp⟩

/-- Recurrence for `forestSet` via `exp_formula_recurrence`. -/
lemma forestSet_recurrence (n : ℕ) :
    (forestSet (n + 1)).card =
      ∑ k ∈ Finset.range (n + 1),
        n.choose k * (treeSet (k + 1)).card * (forestSet (n - k)).card := by
  classical
  have h := exp_formula_recurrence
    (fun m E => E ∈ forestSet m)
    (fun m E => E ∈ treeSet m)
    (fun m E hE => (Finset.mem_filter.mp hE).2)
    (fun m S _ eS eC E₁ E₂ ⟨h1, h2⟩ => by
      have h1F : E₁ ∈ forestSet S.card := (Finset.mem_filter.mp h1).1
      rw [mem_forestSet_iff] at h1F h2 ⊢
      refine ⟨fun a ha => ?_, fun A hAne => ?_⟩
      · rcases Finset.mem_union.mp ha with ha1 | ha2
        · rcases Finset.mem_map.mp ha1 with ⟨b, hb, rfl⟩
          have hnd := h1F.1 b hb
          induction b using Sym2.ind with
          | _ i j =>
            simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.isDiag_iff_proj_eq] at hnd ⊢
            intro heq; exact hnd (eS.injective (Subtype.ext heq))
        · rcases Finset.mem_map.mp ha2 with ⟨b, hb, rfl⟩
          have hnd := h2.1 b hb
          induction b using Sym2.ind with
          | _ i j =>
            simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.isDiag_iff_proj_eq] at hnd ⊢
            intro heq; exact hnd (eC.injective (Subtype.ext heq))
      · rw [Finset.filter_union]
        have hle := Finset.card_union_le
          ((liftEdges eS E₁).filter fun a => a.toFinset ⊆ A)
          ((liftEdges eC E₂).filter fun a => a.toFinset ⊆ A)
        rw [card_filter_liftEdges, card_filter_liftEdges] at hle
        set P₁ := Finset.univ.filter fun i : Fin S.card => (eS i).val ∈ A
        set P₂ := Finset.univ.filter fun j : Fin (m + 1 - S.card) => (eC j).val ∈ A
        have hc1 : P₁.card = (A ∩ S).card := card_preimage_eq_inter eS A
        have hc2 : P₂.card = (A ∩ Sᶜ).card := card_preimage_eq_inter eC A
        have hsumA : (A ∩ S).card + (A ∩ Sᶜ).card = A.card := by
          have : (A ∩ Sᶜ) = A \ S := by ext x; simp [Finset.mem_compl]
          rw [this, add_comm]; exact Finset.card_sdiff_add_card_inter A S
        rcases P₁.eq_empty_or_nonempty with hP1e | hP1ne
        · have hP2ne : P₂.Nonempty := Finset.card_pos.mp (by have := Finset.card_pos.mpr hAne; simp only [hP1e, Finset.card_empty] at hc1; omega)
          have hE10 : (E₁.filter fun b => b.toFinset ⊆ P₁).card = 0 := by
            rw [hP1e]; simp only [Finset.subset_empty]
            have : E₁.filter (fun b => b.toFinset = ∅) = ∅ := by
              ext b; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro _; induction b using Sym2.ind with | _ x _ => exact Finset.Nonempty.ne_empty ⟨x, by simp⟩
            rw [this, Finset.card_empty]
          have hlt2 := h2.2 P₂ hP2ne
          simp only [hP1e, Finset.card_empty] at hc1; omega
        · rcases P₂.eq_empty_or_nonempty with hP2e | hP2ne
          · have hE20 : (E₂.filter fun b => b.toFinset ⊆ P₂).card = 0 := by
              rw [hP2e]; simp only [Finset.subset_empty]
              have : E₂.filter (fun b => b.toFinset = ∅) = ∅ := by
                ext b; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                intro _; induction b using Sym2.ind with | _ x _ => exact Finset.Nonempty.ne_empty ⟨x, by simp⟩
              rw [this, Finset.card_empty]
            have hlt1 := h1F.2 P₁ hP1ne
            simp only [hP2e, Finset.card_empty] at hc2; omega
          · have hlt1 := h1F.2 P₁ hP1ne
            have hlt2 := h2.2 P₂ hP2ne
            omega)
    (fun m E hE eS eC => by
      rw [mem_forestSet_iff] at hE
      have h1F : restrictEdges eS E ∈ forestSet (gComp E 0).card := by
        rw [mem_forestSet_iff]
        refine ⟨fun b hb => ?_, fun A hAne => ?_⟩
        · simp only [restrictEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          have hnd := hE.1 _ hb
          induction b using Sym2.ind with
          | _ i j =>
            simp only [Sym2.map_mk, Sym2.isDiag_iff_proj_eq] at hnd ⊢
            intro h; exact hnd (by rw [h])
        · set A' : Finset (Fin (m + 1)) := A.map ⟨fun i => (eS i).val, fun _ _ h => eS.injective (Subtype.ext h)⟩
          have hA'_ne : A'.Nonempty := hAne.map
          have hlt := hE.2 A' hA'_ne
          rw [Finset.card_map] at hlt
          have hle : ((restrictEdges eS E).filter fun b => b.toFinset ⊆ A).card ≤
              (E.filter fun a => a.toFinset ⊆ A').card := by
            refine Finset.card_le_card_of_injOn (Sym2.map (fun i => (eS i).val)) ?_ ?_
            · intro b hb; simp only [Finset.mem_coe, Finset.mem_filter, restrictEdges, Finset.mem_univ, true_and] at hb ⊢
              refine ⟨hb.1, ?_⟩
              intro x hx; rw [Sym2.mem_toFinset] at hx
              rcases Sym2.mem_map.mp hx with ⟨i, hi, rfl⟩
              exact Finset.mem_map.mpr ⟨i, hb.2 (Sym2.mem_toFinset.mpr hi), rfl⟩
            · intro b₁ _ b₂ _ heq
              exact Sym2.map.injective (fun _ _ h => eS.injective (Subtype.ext h)) heq
          omega
      have h1C : isConn (restrictEdges eS E) := by
        intro i j
        rw [← gReach_liftEdges_iff eS _ i j, liftEdges_restrictEdges]
        have hr : gReach E (eS i).val (eS j).val :=
          gReach_trans (gReach_symm ((mem_gComp_iff E 0 _).mp (eS i).2)) ((mem_gComp_iff E 0 _).mp (eS j).2)
        have hstay : ∀ x y, gReach E x y → x ∈ gComp E 0 → gReach (E.filter fun a => a.toFinset ⊆ gComp E 0) x y := by
          intro x y hxy
          induction hxy with
          | refl => intro _; exact gReach_refl _ _
          | @tail y z hyx hstep ih =>
            intro hx0
            have hy0 : y ∈ gComp E 0 := (mem_gComp_iff E 0 y).mpr (gReach_trans ((mem_gComp_iff E 0 x).mp hx0) hyx)
            have hz0 : z ∈ gComp E 0 := (mem_gComp_iff E 0 z).mpr (gReach_trans ((mem_gComp_iff E 0 y).mp hy0) (gReach_of_mem hstep))
            refine gReach_trans (ih hx0) (gReach_of_mem (Finset.mem_filter.mpr ⟨hstep, ?_⟩))
            simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
            exact ⟨hy0, hz0⟩
        exact hstay _ _ hr (eS i).2
      have h2F : restrictEdges eC E ∈ forestSet (m + 1 - (gComp E 0).card) := by
        rw [mem_forestSet_iff]
        refine ⟨fun b hb => ?_, fun B hBne => ?_⟩
        · simp only [restrictEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          have hnd := hE.1 _ hb
          induction b using Sym2.ind with
          | _ i j =>
            simp only [Sym2.map_mk, Sym2.isDiag_iff_proj_eq] at hnd ⊢
            intro h; exact hnd (by rw [h])
        · set B' : Finset (Fin (m + 1)) := B.map ⟨fun i => (eC i).val, fun _ _ h => eC.injective (Subtype.ext h)⟩
          have hB'_ne : B'.Nonempty := hBne.map
          have hlt := hE.2 B' hB'_ne
          rw [Finset.card_map] at hlt
          have hle : ((restrictEdges eC E).filter fun b => b.toFinset ⊆ B).card ≤
              (E.filter fun a => a.toFinset ⊆ B').card := by
            refine Finset.card_le_card_of_injOn (Sym2.map (fun i => (eC i).val)) ?_ ?_
            · intro b hb; simp only [Finset.mem_coe, Finset.mem_filter, restrictEdges, Finset.mem_univ, true_and] at hb ⊢
              refine ⟨hb.1, ?_⟩
              intro x hx; rw [Sym2.mem_toFinset] at hx
              rcases Sym2.mem_map.mp hx with ⟨i, hi, rfl⟩
              exact Finset.mem_map.mpr ⟨i, hb.2 (Sym2.mem_toFinset.mpr hi), rfl⟩
            · intro b₁ _ b₂ _ heq
              exact Sym2.map.injective (fun _ _ h => eC.injective (Subtype.ext h)) heq
          omega
      exact ⟨Finset.mem_filter.mpr ⟨h1F, h1C⟩, h2F⟩)
    n
  have h1 : (Finset.univ.filter fun E => E ∈ forestSet (n + 1)) = forestSet (n + 1) := by ext; simp
  have h2 : ∀ k, (Finset.univ.filter fun E => E ∈ treeSet (k + 1)) = treeSet (k + 1) := fun k => by ext; simp
  have h3 : ∀ k, (Finset.univ.filter fun E => E ∈ forestSet (n - k)) = forestSet (n - k) := fun k => by ext; simp
  simpa [h1, h2, h3] using h

/-- Tree recurrence (proving `T = X * exp(T)`!):
    `|treeSet (n + 2)| = ∑_{k=0}^n C(n, k) * ((k + 1) * |treeSet (k + 1)|) * |treeSet (n + 1 - k)|`. -/
lemma treeSet_recurrence (n : ℕ) :
    (treeSet (n + 2)).card =
      ∑ k ∈ Finset.range (n + 1),
        n.choose k * ((k + 1) * (treeSet (k + 1)).card) * (treeSet (n + 1 - k)).card := by
  classical
  -- Delete vertex `top := Fin.last (n + 1)` from T ∈ treeSet (n + 2)!
  -- Let `E_del := T.filter (fun e => top ∉ e)` (edges on `Fin (n + 1)`),
  -- and let `S := gComp E_del 0 ⊆ Fin (n + 1)` (component of 0 in T \ {top}).
  -- Then `0 ∈ S`, `top ∉ S`, there is a UNIQUE edge `s(r, top) ∈ T` with `r ∈ S`,
  -- `T|_S` is a tree on `S`, and `T|_{(Sᶜ)}` (which contains `top`) is a tree on `Sᶜ`!
  let top : Fin (n + 2) := Fin.last (n + 1)
  have h0_ne_top : (0 : Fin (n + 2)) ≠ top := by
    intro h; have := congrArg Fin.val h; simp [top] at this
  let edel (T : Finset (Sym2 (Fin (n + 2)))) : Finset (Sym2 (Fin (n + 2))) :=
    T.filter fun e => top ∉ e
  let comp0 (T : Finset (Sym2 (Fin (n + 2)))) : Finset (Fin (n + 2)) :=
    gComp (edel T) 0
  -- Partition treeSet (n + 2) by S = comp0 T (always satisfies 0 ∈ S ∧ top ∉ S)!
  have hcomp0_prop : ∀ T ∈ treeSet (n + 2), (0 : Fin (n + 2)) ∈ comp0 T ∧ top ∉ comp0 T := by
    intro T _
    refine ⟨mem_gComp_self _ 0, fun htop => ?_⟩
    rw [mem_gComp_iff] at htop
    have hstay : ∀ x y, gReach (edel T) x y → x ≠ top → y ≠ top := by
      intro x y hr
      induction hr with
      | refl => exact id
      | @tail y z _ hstep ih =>
        intro hx hzt; subst hzt
        exact (Finset.mem_filter.mp hstep).2 (by simp)
    exact hstay 0 top htop h0_ne_top rfl
  let goodS : Finset (Finset (Fin (n + 2))) :=
    Finset.univ.filter fun S => (0 : Fin (n + 2)) ∈ S ∧ top ∉ S
  have hpart : (treeSet (n + 2)).card =
      ∑ S ∈ goodS, ((treeSet (n + 2)).filter fun T => comp0 T = S).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext T
      simp only [Finset.mem_biUnion, goodS, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hT; exact ⟨comp0 T, hcomp0_prop T hT, hT, rfl⟩
      · rintro ⟨_, _, hT, _⟩; exact hT
    · intro S₁ _ S₂ _ hne
      refine Finset.disjoint_left.mpr fun T h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- For each S ∈ goodS with m = S.card, fiber size = (m * |treeSet m|) * |treeSet (n + 2 - m)|!
  have hfiber : ∀ S ∈ goodS,
      ((treeSet (n + 2)).filter fun T => comp0 T = S).card =
        (S.card * (treeSet S.card).card) * (treeSet (n + 2 - S.card)).card := by
    intro S hS
    simp only [goodS, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rcases hS with ⟨h0S, htopS⟩
    set m := S.card
    have hm1 : 1 ≤ m := Finset.card_pos.mpr ⟨0, h0S⟩
    have hC_card : Sᶜ.card = n + 2 - m := by rw [Finset.card_compl, Fintype.card_fin]
    have htopC : top ∈ Sᶜ := Finset.mem_compl.mpr htopS
    have hmC1 : 1 ≤ n + 2 - m := by rw [← hC_card]; exact Finset.card_pos.mpr ⟨top, htopC⟩
    let eS : Fin m ≃ ↥S := (Fintype.equivFinOfCardEq (by simp [m])).symm
    let eC : Fin (n + 2 - m) ≃ ↥(Sᶜ) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hC_card])).symm
    have hprod_card : (m * (treeSet m).card) * (treeSet (n + 2 - m)).card =
        (((Finset.univ : Finset (Fin m)) ×ˢ treeSet m) ×ˢ treeSet (n + 2 - m)).card := by
      simp [mul_assoc]
    rw [hprod_card]
    symm
    refine Finset.card_nbij
      (fun p : (Fin m × Finset (Sym2 (Fin m))) × Finset (Sym2 (Fin (n + 2 - m))) =>
        insert s((eS p.1.1).val, top) (liftEdges eS p.1.2 ∪ liftEdges eC p.2)) ?_ ?_ ?_
    · -- Maps into fiber
      rintro ⟨⟨r, T₁⟩, T₂⟩ hp
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨hT1, hT2⟩
      have hT1_c := (mem_treeSet_iff_card hm1 T₁).mp hT1
      have hT2_c := (mem_treeSet_iff_card hmC1 T₂).mp hT2
      set T := insert s((eS r).val, top) (liftEdges eS T₁ ∪ liftEdges eC T₂)
      have hdisj_12 : Disjoint (liftEdges eS T₁) (liftEdges eC T₂) := by
        refine Finset.disjoint_left.mpr fun a h1 h2 => ?_
        have h1S := liftEdges_subset_verts eS T₁ a h1
        have h2C := liftEdges_subset_verts eC T₂ a h2
        induction a using Sym2.ind with
        | _ x y =>
          exact Finset.mem_compl.mp (h2C (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))) (h1S (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)))
      have hnot_rt : s((eS r).val, top) ∉ liftEdges eS T₁ ∪ liftEdges eC T₂ := by
        intro h; rcases Finset.mem_union.mp h with h1 | h2
        · exact htopS (liftEdges_subset_verts eS T₁ _ h1 (by simp))
        · exact Finset.mem_compl.mp (liftEdges_subset_verts eC T₂ _ h2 (by simp)) (eS r).2
      have hT_conn : isConn T := by
        -- Every x ∈ S reaches (eS r).val in liftEdges eS T₁ ⊆ T; every y ∈ Sᶜ reaches top in liftEdges eC T₂ ⊆ T;
        -- and s((eS r).val, top) ∈ T connects them!
        have hsub1 : ∀ x y, gReach (liftEdges eS T₁) x y → gReach T x y := fun x y hr => by
          induction hr with
          | refl => exact gReach_refl _ _
          | tail _ hs ih => exact gReach_trans ih (gReach_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hs)))
        have hsub2 : ∀ x y, gReach (liftEdges eC T₂) x y → gReach T x y := fun x y hr => by
          induction hr with
          | refl => exact gReach_refl _ _
          | tail _ hs ih => exact gReach_trans ih (gReach_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hs)))
        have hto_top : ∀ x : Fin (n + 2), gReach T x top := by
          intro x
          by_cases hx : x ∈ S
          · have h1 := (gReach_liftEdges_iff eS T₁ (eS.symm ⟨x, hx⟩) r).mpr ((Finset.mem_filter.mp hT1).2 _ _)
            simp only [Equiv.apply_symm_apply] at h1
            exact gReach_trans (hsub1 x (eS r).val h1) (gReach_of_mem (Finset.mem_insert_self _ _))
          · have hxC : x ∈ Sᶜ := Finset.mem_compl.mpr hx
            have h2 := (gReach_liftEdges_iff eC T₂ (eC.symm ⟨x, hxC⟩) (eC.symm ⟨top, htopC⟩)).mpr ((Finset.mem_filter.mp hT2).2 _ _)
            simp only [Equiv.apply_symm_apply] at h2
            exact hsub2 x top h2
        intro u v; exact gReach_trans (hto_top u) (gReach_symm (hto_top v))
      -- A connected loopless graph with n + 1 edges on n + 2 vertices is a tree!
      -- Wait: let's prove T ∈ forestSet (n + 2) directly (even simpler: T₁ ∈ forestSet, T₂ ∈ forestSet, plus 1 bridge edge s((eS r).val, top)!)
      have hT_for : T ∈ forestSet (n + 2) := by
        have h1F := (mem_forestSet_iff T₁).mp hT1_c.1
        have h2F := (mem_forestSet_iff T₂).mp hT2_c.1
        rw [mem_forestSet_iff]
        refine ⟨fun a ha => ?_, fun A hAne => ?_⟩
        · rcases Finset.mem_insert.mp ha with rfl | ha12
          · simp only [Sym2.isDiag_iff_proj_eq]; exact fun h => htopS (h ▸ (eS r).2)
          · rcases Finset.mem_union.mp ha12 with h1 | h2
            · rcases Finset.mem_map.mp h1 with ⟨b, hb, rfl⟩
              have hnd := h1F.1 b hb
              induction b using Sym2.ind with
              | _ i j =>
                simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.isDiag_iff_proj_eq] at hnd ⊢
                intro heq; exact hnd (eS.injective (Subtype.ext heq))
            · rcases Finset.mem_map.mp h2 with ⟨b, hb, rfl⟩
              have hnd := h2F.1 b hb
              induction b using Sym2.ind with
              | _ i j =>
                simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.isDiag_iff_proj_eq] at hnd ⊢
                intro heq; exact hnd (eC.injective (Subtype.ext heq))
        · simp only [T, Finset.filter_insert]
          set P₁ := Finset.univ.filter fun i : Fin m => (eS i).val ∈ A
          set P₂ := Finset.univ.filter fun j : Fin (n + 2 - m) => (eC j).val ∈ A
          have hc1 : P₁.card = (A ∩ S).card := card_preimage_eq_inter eS A
          have hc2 : P₂.card = (A ∩ Sᶜ).card := card_preimage_eq_inter eC A
          have hsumA : (A ∩ S).card + (A ∩ Sᶜ).card = A.card := by
            have : (A ∩ Sᶜ) = A \ S := by ext x; simp [Finset.mem_compl]
            rw [this, add_comm]; exact Finset.card_sdiff_add_card_inter A S
          have hle12 : ((liftEdges eS T₁ ∪ liftEdges eC T₂).filter fun a => a.toFinset ⊆ A).card ≤
              (T₁.filter fun b => b.toFinset ⊆ P₁).card + (T₂.filter fun b => b.toFinset ⊆ P₂).card := by
            rw [Finset.filter_union]
            have := Finset.card_union_le
              ((liftEdges eS T₁).filter fun a => a.toFinset ⊆ A)
              ((liftEdges eC T₂).filter fun a => a.toFinset ⊆ A)
            rwa [card_filter_liftEdges, card_filter_liftEdges] at this
          split_ifs with hrt
          · -- Both (eS r).val and top are in A, so BOTH P₁ and P₂ are nonempty!
            have hP1ne : P₁.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrt (by simp)⟩⟩
            have hP2ne : P₂.Nonempty := ⟨eC.symm ⟨top, htopC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hrt (by simp)⟩⟩
            have hlt1 := h1F.2 P₁ hP1ne
            have hlt2 := h2F.2 P₂ hP2ne
            rw [Finset.card_insert_of_notMem (fun h => hnot_rt (Finset.mem_filter.mp h).1)]
            omega
          · rcases P₁.eq_empty_or_nonempty with hP1e | hP1ne
            · have hP2ne : P₂.Nonempty := Finset.card_pos.mp (by have := Finset.card_pos.mpr hAne; simp only [hP1e, Finset.card_empty] at hc1; omega)
              have hE10 : (T₁.filter fun b => b.toFinset ⊆ P₁).card = 0 := by
                rw [hP1e]; simp only [Finset.subset_empty]
                have : T₁.filter (fun b => b.toFinset = ∅) = ∅ := by
                  ext b; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                  intro _; induction b using Sym2.ind with | _ x _ => exact Finset.Nonempty.ne_empty ⟨x, by simp⟩
                rw [this, Finset.card_empty]
              have hlt2 := h2F.2 P₂ hP2ne
              simp only [hP1e, Finset.card_empty] at hc1; omega
            · rcases P₂.eq_empty_or_nonempty with hP2e | hP2ne
              · have hE20 : (T₂.filter fun b => b.toFinset ⊆ P₂).card = 0 := by
                  rw [hP2e]; simp only [Finset.subset_empty]
                  have : T₂.filter (fun b => b.toFinset = ∅) = ∅ := by
                    ext b; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                    intro _; induction b using Sym2.ind with | _ x _ => exact Finset.Nonempty.ne_empty ⟨x, by simp⟩
                  rw [this, Finset.card_empty]
                have hlt1 := h1F.2 P₁ hP1ne
                simp only [hP2e, Finset.card_empty] at hc2; omega
              · have hlt1 := h1F.2 P₁ hP1ne
                have hlt2 := h2F.2 P₂ hP2ne
                omega
      simp only [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨hT_for, hT_conn⟩, ?_⟩
      -- Prove comp0 T = S!
      ext x; simp only [comp0, mem_gComp_iff]
      constructor
      · intro hr
        have hstay : ∀ u v, gReach (edel T) u v → u ∈ S → v ∈ S := by
          intro u v huv
          induction huv with
          | refl => exact id
          | @tail y z _ hstep ih =>
            intro huS
            have hyS : y ∈ S := ih huS
            simp only [edel, T, Finset.mem_filter, Finset.mem_insert, Finset.mem_union] at hstep
            rcases hstep.1 with heq | h1 | h2
            · exfalso; exact hstep.2 (heq ▸ by simp)
            · exact liftEdges_subset_verts eS T₁ _ h1 (by simp)
            · exact absurd hyS (Finset.mem_compl.mp (liftEdges_subset_verts eC T₂ _ h2 (by simp)))
        exact hstay 0 x hr h0S
      · intro hxS
        have h1 := (gReach_liftEdges_iff eS T₁ (eS.symm ⟨0, h0S⟩) (eS.symm ⟨x, hxS⟩)).mpr ((Finset.mem_filter.mp hT1).2 _ _)
        simp only [Equiv.apply_symm_apply] at h1
        have hsub : ∀ u v, gReach (liftEdges eS T₁) u v → gReach (edel T) u v := fun u v hr => by
          induction hr with
          | refl => exact gReach_refl _ _
          | tail _ hs ih =>
            refine gReach_trans ih (gReach_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hs), ?_⟩))
            intro htop_in; exact htopS (liftEdges_subset_verts eS T₁ _ hs (Sym2.mem_toFinset.mpr htop_in))
        exact hsub 0 x (by simpa using h1)
    · -- Injective
      rintro ⟨⟨r₁, T₁⟩, T₂⟩ _ ⟨⟨r₂, F₁⟩, F₂⟩ _ heq
      dsimp only at heq
      -- Recover the unique edge incident to both S and Sᶜ (it's s((eS r).val, top))!
      have hcross : ∀ (r : Fin m) (A : Finset (Sym2 (Fin m))) (B : Finset (Sym2 (Fin (n + 2 - m)))),
          (insert s((eS r).val, top) (liftEdges eS A ∪ liftEdges eC B)).filter (fun a => ¬ a.toFinset ⊆ S ∧ ¬ a.toFinset ⊆ Sᶜ) =
            {s((eS r).val, top)} := by
        intro r A B
        ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hA | hB, hnS, hnC⟩
          · rfl
          · exact absurd (liftEdges_subset_verts eS A a hA) hnS
          · exact absurd (liftEdges_subset_verts eC B a hB) hnC
        · rintro rfl
          exact ⟨Or.inl rfl, fun h => htopS (h (by simp)), fun h => Finset.mem_compl.mp (h (by simp)) (eS r).2⟩
      have hsing : ({s((eS r₁).val, top)} : Finset (Sym2 (Fin (n + 2)))) = {s((eS r₂).val, top)} := by
        rw [← hcross r₁ T₁ T₂, ← hcross r₂ F₁ F₂, heq]
      have heq_edge : s((eS r₁).val, top) = s((eS r₂).val, top) := Finset.singleton_injective hsing
      have hr_eq : r₁ = r₂ := by
        rcases Sym2.eq_iff.mp heq_edge with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact eS.injective (Subtype.ext h1)
        · exact absurd (h1 ▸ (eS r₁).2) htopS
      subst hr_eq
      have hS_filt : ∀ (A : Finset (Sym2 (Fin m))) (B : Finset (Sym2 (Fin (n + 2 - m)))),
          (insert s((eS r₁).val, top) (liftEdges eS A ∪ liftEdges eC B)).filter (fun a => a.toFinset ⊆ S) = liftEdges eS A ∧
          (insert s((eS r₁).val, top) (liftEdges eS A ∪ liftEdges eC B)).filter (fun a => a.toFinset ⊆ Sᶜ) = liftEdges eC B := by
        intro A B
        constructor
        · ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
          constructor
          · rintro ⟨rfl | hA | hB, haS⟩
            · exact absurd (haS (by simp)) htopS
            · exact hA
            · exfalso; have haC := liftEdges_subset_verts eC B a hB
              induction a using Sym2.ind with
              | _ x _ => exact Finset.mem_compl.mp (haC (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))) (haS (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)))
          · intro hA; exact ⟨Or.inr (Or.inl hA), liftEdges_subset_verts eS A a hA⟩
        · ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
          constructor
          · rintro ⟨rfl | hA | hB, haC⟩
            · exact absurd (eS r₁).2 (Finset.mem_compl.mp (haC (by simp)))
            · exfalso; have haS := liftEdges_subset_verts eS A a hA
              induction a using Sym2.ind with
              | _ x _ => exact Finset.mem_compl.mp (haC (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))) (haS (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)))
            · exact hB
          · intro hB; exact ⟨Or.inr (Or.inr hB), liftEdges_subset_verts eC B a hB⟩
      have hT1_eq : T₁ = F₁ := by
        rw [← restrictEdges_liftEdges eS T₁, ← restrictEdges_liftEdges eS F₁,
            ← (hS_filt T₁ T₂).1, ← (hS_filt F₁ F₂).1, heq]
      have hT2_eq : T₂ = F₂ := by
        rw [← restrictEdges_liftEdges eC T₂, ← restrictEdges_liftEdges eC F₂,
            ← (hS_filt T₁ T₂).2, ← (hS_filt F₁ F₂).2, heq]
      exact Prod.ext (Prod.ext rfl hT1_eq) hT2_eq
    · -- Surjective
      intro T hT
      simp only [Finset.mem_coe, Finset.mem_filter] at hT
      rcases hT with ⟨hT_tree, hcomp⟩
      have hT_c := (mem_treeSet_iff_card (by omega) T).mp hT_tree
      have hT_for := (mem_forestSet_iff T).mp hT_c.1
      have hT_conn : isConn T := (Finset.mem_filter.mp hT_tree).2
      -- Every edge of T between S and Sᶜ MUST be incident to top (otherwise it's in edel T, contradicting comp0 T = S!)
      have hcross_top : ∀ a ∈ T, ¬ a.toFinset ⊆ S → ¬ a.toFinset ⊆ Sᶜ → top ∈ a := by
        intro a ha hnS hnC
        by_contra hntop
        have ha_del : a ∈ edel T := Finset.mem_filter.mpr ⟨ha, hntop⟩
        induction a using Sym2.ind with
        | _ x y =>
          by_cases hxS : x ∈ S
          · have hyS : y ∈ S := by
              rw [← hcomp] at hxS ⊢; simp only [comp0, mem_gComp_iff] at hxS ⊢
              exact gReach_trans hxS (gReach_of_mem ha_del)
            exact hnS (by simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hxS, hyS⟩)
          · have hyS : y ∉ S := fun hyS => hxS (by
              rw [← hcomp] at hyS ⊢; simp only [comp0, mem_gComp_iff] at hyS ⊢
              exact gReach_trans hyS (gReach_symm (gReach_of_mem ha_del)))
            exact hnC (by simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_compl]; exact ⟨hxS, hyS⟩)
      -- Moreover, there is AT LEAST 1 edge between S and Sᶜ (since T is connected, 0 ∈ S, top ∈ Sᶜ),
      -- and AT MOST 1 edge between S and Sᶜ (since S is connected in edel T ⊆ T, so |T[S]| = |S| - 1,
      -- and |T[S ∪ {top}]| ≤ |S| since T ∈ forestSet, so at most 1 edge from top to S!)
      set T₁ := restrictEdges eS T
      set T₂ := restrictEdges eC T
      have hT1_conn : isConn T₁ := by
        intro i j
        rw [← gReach_liftEdges_iff eS T₁ i j, liftEdges_restrictEdges]
        have hr : gReach (edel T) (eS i).val (eS j).val := by
          have hi : (eS i).val ∈ comp0 T := hcomp.symm ▸ (eS i).2
          have hj : (eS j).val ∈ comp0 T := hcomp.symm ▸ (eS j).2
          exact gReach_trans (gReach_symm ((mem_gComp_iff _ 0 _).mp hi)) ((mem_gComp_iff _ 0 _).mp hj)
        have hstay : ∀ x y, gReach (edel T) x y → x ∈ S → gReach (T.filter fun a => a.toFinset ⊆ S) x y := by
          intro x y hxy
          induction hxy with
          | refl => intro _; exact gReach_refl _ _
          | @tail y z hyx hstep ih =>
            intro hxS
            have hyS : y ∈ S := by
              rw [← hcomp] at hxS ⊢; exact (mem_gComp_iff _ 0 y).mpr (gReach_trans ((mem_gComp_iff _ 0 x).mp hxS) hyx)
            have hzS : z ∈ S := by
              rw [← hcomp] at hyS ⊢; exact (mem_gComp_iff _ 0 z).mpr (gReach_trans ((mem_gComp_iff _ 0 y).mp hyS) (gReach_of_mem hstep))
            refine gReach_trans (ih hxS) (gReach_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hstep).1, ?_⟩))
            simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
            exact ⟨hyS, hzS⟩
        exact hstay _ _ hr (eS i).2
      have hT1_for : T₁ ∈ forestSet m := by
        rw [mem_forestSet_iff]
        refine ⟨fun b hb => ?_, fun A hAne => ?_⟩
        · simp only [T₁, restrictEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          have hnd := hT_for.1 _ hb
          induction b using Sym2.ind with
          | _ i j =>
            simp only [Sym2.map_mk, Sym2.isDiag_iff_proj_eq] at hnd ⊢
            intro h; exact hnd (by rw [h])
        · set A' : Finset (Fin (n + 2)) := A.map ⟨fun i => (eS i).val, fun _ _ h => eS.injective (Subtype.ext h)⟩
          have hlt := hT_for.2 A' hAne.map
          rw [Finset.card_map] at hlt
          have hle : (T₁.filter fun b => b.toFinset ⊆ A).card ≤ (T.filter fun a => a.toFinset ⊆ A').card := by
            refine Finset.card_le_card_of_injOn (Sym2.map (fun i => (eS i).val)) ?_ ?_
            · intro b hb; simp only [Finset.mem_coe, Finset.mem_filter, T₁, restrictEdges, Finset.mem_univ, true_and] at hb ⊢
              refine ⟨hb.1, ?_⟩
              intro x hx; rw [Sym2.mem_toFinset] at hx
              rcases Sym2.mem_map.mp hx with ⟨i, hi, rfl⟩
              exact Finset.mem_map.mpr ⟨i, hb.2 (Sym2.mem_toFinset.mpr hi), rfl⟩
            · intro b₁ _ b₂ _ heq; exact Sym2.map.injective (fun _ _ h => eS.injective (Subtype.ext h)) heq
          omega
      have hT1_tree : T₁ ∈ treeSet m := Finset.mem_filter.mpr ⟨hT1_for, hT1_conn⟩
      have hT1_card : T₁.card + 1 = m := ((mem_treeSet_iff_card hm1 T₁).mp hT1_tree).2
      have hT2_for : T₂ ∈ forestSet (n + 2 - m) := by
        rw [mem_forestSet_iff]
        refine ⟨fun b hb => ?_, fun B hBne => ?_⟩
        · simp only [T₂, restrictEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          have hnd := hT_for.1 _ hb
          induction b using Sym2.ind with
          | _ i j =>
            simp only [Sym2.map_mk, Sym2.isDiag_iff_proj_eq] at hnd ⊢
            intro h; exact hnd (by rw [h])
        · set B' : Finset (Fin (n + 2)) := B.map ⟨fun i => (eC i).val, fun _ _ h => eC.injective (Subtype.ext h)⟩
          have hlt := hT_for.2 B' hBne.map
          rw [Finset.card_map] at hlt
          have hle : (T₂.filter fun b => b.toFinset ⊆ B).card ≤ (T.filter fun a => a.toFinset ⊆ B').card := by
            refine Finset.card_le_card_of_injOn (Sym2.map (fun i => (eC i).val)) ?_ ?_
            · intro b hb; simp only [Finset.mem_coe, Finset.mem_filter, T₂, restrictEdges, Finset.mem_univ, true_and] at hb ⊢
              refine ⟨hb.1, ?_⟩
              intro x hx; rw [Sym2.mem_toFinset] at hx
              rcases Sym2.mem_map.mp hx with ⟨i, hi, rfl⟩
              exact Finset.mem_map.mpr ⟨i, hb.2 (Sym2.mem_toFinset.mpr hi), rfl⟩
            · intro b₁ _ b₂ _ heq; exact Sym2.map.injective (fun _ _ h => eC.injective (Subtype.ext h)) heq
          omega
      -- Count crossing edges: must be EXACTLY 1!
      set Cross := T.filter fun a => ¬ a.toFinset ⊆ S ∧ ¬ a.toFinset ⊆ Sᶜ
      have hCross_pos : 1 ≤ Cross.card := by
        -- Since T is connected, 0 ∈ S, top ∉ S, there is a crossing edge on the path from 0 to top!
        have hex : ∀ x y, gReach T x y → x ∈ S → y ∉ S → Cross.Nonempty := by
          intro x y hxy
          induction hxy with
          | refl => intro hx hnx; exact absurd hx hnx
          | @tail y z _ hstep ih =>
            intro hxS hnzS
            by_cases hyS : y ∈ S
            · refine ⟨s(y, z), Finset.mem_filter.mpr ⟨hstep, fun h => hnzS (h (by simp)), fun h => Finset.mem_compl.mp (h (by simp)) hyS⟩⟩
            · exact ih hxS hyS
        exact Finset.card_pos.mpr (hex 0 top (hT_conn 0 top) h0S htopS)
      have hCross_le1 : Cross.card ≤ 1 := by
        -- Every a ∈ Cross has top ∈ a and the other endpoint in S, so a.toFinset ⊆ insert top S!
        -- And (T.filter (·.toFinset ⊆ S)) ∪ Cross ⊆ T.filter (·.toFinset ⊆ insert top S),
        -- which has card < (insert top S).card = m + 1! Since |T.filter (·.toFinset ⊆ S)| = T₁.card = m - 1, |Cross| ≤ 1!
        have hsub : (T.filter fun a => a.toFinset ⊆ S) ∪ Cross ⊆ T.filter fun a => a.toFinset ⊆ insert top S := by
          intro a ha
          rcases Finset.mem_union.mp ha with h1 | h2
          · simp only [Finset.mem_filter] at h1 ⊢
            exact ⟨h1.1, h1.2.trans (Finset.subset_insert top S)⟩
          · simp only [Cross, Finset.mem_filter] at h2 ⊢
            refine ⟨h2.1, ?_⟩
            have htop_in := hcross_top a h2.1 h2.2.1 h2.2.2
            induction a using Sym2.ind with
            | _ x y =>
              simp only [Sym2.mem_iff] at htop_in
              simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff,
                         Finset.mem_insert]
              rcases htop_in with rfl | rfl
              · refine ⟨Or.inl rfl, Or.inr ?_⟩
                by_contra hyS
                exact h2.2.2 (by simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_compl]; exact ⟨htopS, hyS⟩)
              · refine ⟨Or.inr ?_, Or.inl rfl⟩
                by_contra hxS
                exact h2.2.2 (by simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_compl]; exact ⟨hxS, htopS⟩)
        have hdisj : Disjoint (T.filter fun a => a.toFinset ⊆ S) Cross :=
          Finset.disjoint_left.mpr fun a h1 h2 => (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
        have hlt := hT_for.2 (insert top S) ⟨top, Finset.mem_insert_self top S⟩
        rw [Finset.card_insert_of_notMem htopS] at hlt
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj] at hle
        have hT1_f : (T.filter fun a => a.toFinset ⊆ S).card = T₁.card := by
          rw [← liftEdges_restrictEdges eS T]; exact Finset.card_map _
        omega
      have hCross_eq1 : Cross.card = 1 := by omega
      rcases Finset.card_eq_one.mp hCross_eq1 with ⟨e_cross, hCross_sing⟩
      have he_cross_mem : e_cross ∈ Cross := hCross_sing ▸ Finset.mem_singleton_self e_cross
      simp only [Cross, Finset.mem_filter] at he_cross_mem
      have htop_e : top ∈ e_cross := hcross_top e_cross he_cross_mem.1 he_cross_mem.2.1 he_cross_mem.2.2
      -- Extract the other endpoint r₀ ∈ S of e_cross!
      have hex_r0 : ∃ r₀ : Fin m, e_cross = s((eS r₀).val, top) := by
        induction e_cross using Sym2.ind with
        | _ x y =>
          simp only [Sym2.mem_iff] at htop_e
          rcases htop_e with rfl | rfl
          · have hyS : y ∈ S := by
              by_contra hy; exact he_cross_mem.2.2 (by simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_compl]; exact ⟨htopS, hy⟩)
            exact ⟨eS.symm ⟨y, hyS⟩, by simp [Sym2.eq_swap]⟩
          · have hxS : x ∈ S := by
              by_contra hx; exact he_cross_mem.2.2 (by simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_compl]; exact ⟨hx, htopS⟩)
            exact ⟨eS.symm ⟨x, hxS⟩, by simp⟩
      rcases hex_r0 with ⟨r₀, hr₀⟩
      have hT_decomp : insert s((eS r₀).val, top) (liftEdges eS T₁ ∪ liftEdges eC T₂) = T := by
        rw [liftEdges_restrictEdges, liftEdges_restrictEdges, ← hr₀]
        ext a; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (rfl | ⟨ha, _⟩ | ⟨ha, _⟩)
          · exact he_cross_mem.1
          · exact ha
          · exact ha
        · intro haT
          by_cases h1 : a.toFinset ⊆ S
          · exact Or.inr (Or.inl ⟨haT, h1⟩)
          · by_cases h2 : a.toFinset ⊆ Sᶜ
            · exact Or.inr (Or.inr ⟨haT, h2⟩)
            · left
              have : a ∈ Cross := Finset.mem_filter.mpr ⟨haT, h1, h2⟩
              rw [hCross_sing, Finset.mem_singleton] at this; exact this
      -- Now T₂.card = T.card - 1 - T₁.card = (n + 2 - m) - 1, so T₂ ∈ treeSet (n + 2 - m)!
      have hT2_card : T₂.card + 1 = n + 2 - m := by
        have hdisj_12 : Disjoint (liftEdges eS T₁) (liftEdges eC T₂) := by
          refine Finset.disjoint_left.mpr fun a h1 h2 => ?_
          have h1S := liftEdges_subset_verts eS T₁ a h1
          have h2C := liftEdges_subset_verts eC T₂ a h2
          induction a using Sym2.ind with | _ x _ => exact Finset.mem_compl.mp (h2C (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))) (h1S (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)))
        have hnot_rt : s((eS r₀).val, top) ∉ liftEdges eS T₁ ∪ liftEdges eC T₂ := by
          intro h; rcases Finset.mem_union.mp h with h1 | h2
          · exact htopS (liftEdges_subset_verts eS T₁ _ h1 (by simp))
          · exact Finset.mem_compl.mp (liftEdges_subset_verts eC T₂ _ h2 (by simp)) (eS r₀).2
        have hcard_T := congrArg Finset.card hT_decomp
        rw [Finset.card_insert_of_notMem hnot_rt, Finset.card_union_of_disjoint hdisj_12] at hcard_T
        simp only [liftEdges, Finset.card_map] at hcard_T
        have hm_le : m ≤ n + 2 := by simpa [m] using Finset.card_le_univ S
        omega
      have hT2_tree : T₂ ∈ treeSet (n + 2 - m) := (mem_treeSet_iff_card hmC1 T₂).mpr ⟨hT2_for, hT2_card⟩
      exact ⟨((r₀, T₁), T₂), by simp [hT1_tree, hT2_tree], hT_decomp⟩
  -- Sum hfiber over S ∈ goodS grouped by k = S.card - 1 ∈ range (n + 1)!
  rw [hpart]
  calc ∑ S ∈ goodS, ((treeSet (n + 2)).filter fun T => comp0 T = S).card
      = ∑ S ∈ goodS, (S.card * (treeSet S.card).card) * (treeSet (n + 2 - S.card)).card :=
        Finset.sum_congr rfl hfiber
    _ = ∑ k ∈ Finset.range (n + 1),
          ∑ S ∈ goodS.filter (fun S => S.card - 1 = k),
            (S.card * (treeSet S.card).card) * (treeSet (n + 2 - S.card)).card := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin (n + 2)) => S.card - 1)]
        intro S hS
        simp only [goodS, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, hS.1⟩
        have hsub : S ⊆ Finset.univ.erase top := fun x hx => Finset.mem_erase.mpr ⟨fun h => hS.2 (h ▸ hx), Finset.mem_univ x⟩
        have hle : S.card ≤ n + 1 := by
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ top), Finset.card_univ, Fintype.card_fin] at this
          omega
        exact Finset.mem_range.mpr (by omega)
    _ = ∑ k ∈ Finset.range (n + 1),
          n.choose k * ((k + 1) * (treeSet (k + 1)).card) * (treeSet (n + 1 - k)).card := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hconst : ∑ S ∈ goodS.filter (fun S => S.card - 1 = k),
            (S.card * (treeSet S.card).card) * (treeSet (n + 2 - S.card)).card =
            (goodS.filter (fun S => S.card - 1 = k)).card *
              (((k + 1) * (treeSet (k + 1)).card) * (treeSet (n + 1 - k)).card) := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun S hS => ?_
          simp only [goodS, Finset.mem_filter, Finset.mem_univ, true_and] at hS
          have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, hS.1.1⟩
          have hSc : S.card = k + 1 := by omega
          rw [hSc, show n + 2 - (k + 1) = n + 1 - k by omega]
        rw [hconst, ← mul_assoc]
        congr 2
        -- Count S ∈ goodS with S.card - 1 = k: equals C(n, k) (subsets of (univ.erase 0).erase top of size k)!
        have hcard_S : (goodS.filter (fun S => S.card - 1 = k)).card =
            (Finset.powersetCard k (((Finset.univ : Finset (Fin (n + 2))).erase 0).erase top)).card := by
          refine Finset.card_nbij (fun S => S.erase 0) ?_ ?_ ?_
          · intro S hS
            simp only [Finset.mem_coe, goodS, Finset.mem_filter, Finset.mem_univ, true_and,
                       Finset.mem_powersetCard] at hS ⊢
            refine ⟨fun x hx => ?_, by rw [Finset.card_erase_of_mem hS.1.1]; exact hS.2⟩
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
            exact ⟨fun h => hS.1.2 (h ▸ hx.2), hx.1⟩
          · intro S₁ hS₁ S₂ hS₂ heq
            dsimp only at heq
            simp only [Finset.mem_coe, goodS, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
            rw [← Finset.insert_erase hS₁.1.1, ← Finset.insert_erase hS₂.1.1, heq]
          · intro T hT
            simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT
            have h0T : (0 : Fin (n + 2)) ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 h)).2).1 rfl
            have htopT : top ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
            refine ⟨insert 0 T, ?_, Finset.erase_insert h0T⟩
            simp only [Finset.mem_coe, goodS, Finset.mem_filter, Finset.mem_univ, true_and,
                       Finset.mem_insert_self, Finset.mem_insert, h0_ne_top.symm, htopT, or_self,
                       not_false_eq_true, and_self, Finset.card_insert_of_notMem h0T, hT.2, Nat.add_sub_cancel]
        rw [hcard_S, Finset.card_powersetCard,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h0_ne_top.symm, Finset.mem_univ top⟩),
            Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (n + 2))),
            Finset.card_univ, Fintype.card_fin]
        simp

/-- Choosable loop-graphs on `Fin n` (characterized via Hall's Marriage Theorem). -/
noncomputable def choosableSet (n : ℕ) : Finset (Finset (Sym2 (Fin n))) :=
  open Classical in
  Finset.univ.filter fun E =>
    E.card = n ∧ ∀ S : Finset (Fin n), (E.filter fun e => e.toFinset ⊆ S).card ≤ S.card

lemma choosableSet_zero_card : (choosableSet 0).card = 1 := by
  classical
  have heq : choosableSet 0 = {∅} := by
    ext E; simp only [choosableSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; exact Finset.card_eq_zero.mp h.1
    · rintro rfl; simp
  rw [heq, Finset.card_singleton]

/-- Hall's Marriage Theorem: `OMA.S_oeis_a333331.choosable n = (choosableSet n).card`! -/
lemma choosable_eq_choosableSet_card (n : ℕ) :
    OMA.S_oeis_a333331.choosable n = (choosableSet n).card := by
  classical
  unfold OMA.S_oeis_a333331.choosable
  have hS_eq : {E : Finset (Sym2 (Fin n)) | E.card = n ∧ ∃ c : Sym2 (Fin n) → Fin n,
      (∀ e ∈ E, c e ∈ e) ∧ Set.InjOn c (E : Set (Sym2 (Fin n)))} = (choosableSet n : Set _) := by
    ext E
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, choosableSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨c, hcmem, hcinj⟩ S
      refine Finset.card_le_card_of_injOn c ?_ ?_
      · intro e he; simp only [Finset.mem_coe, Finset.mem_filter] at he
        exact he.2 (Sym2.mem_toFinset.mpr (hcmem e he.1))
      · intro e₁ he₁ e₂ he₂ heq
        exact hcinj (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1 heq
    · intro hall
      -- Apply Mathlib's Hall's Marriage Theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`)!
      have hhall : ∀ F : Finset (Sym2 (Fin n)), F ⊆ E → F.card ≤ (F.biUnion Sym2.toFinset).card := by
        intro F hFE
        set S := F.biUnion Sym2.toFinset
        have hsub : F ⊆ E.filter fun e => e.toFinset ⊆ S := by
          intro e heF; exact Finset.mem_filter.mpr ⟨hFE heF, Finset.subset_biUnion_of_mem Sym2.toFinset heF⟩
        exact (Finset.card_le_card hsub).trans (hall S)
      have hhall' : ∀ F : Finset ↥E, F.card ≤ (F.biUnion fun e : ↥E => e.val.toFinset).card := by
        intro F
        set F' : Finset (Sym2 (Fin n)) := F.map ⟨Subtype.val, Subtype.val_injective⟩
        have h1 := hhall F' (fun e he => by rcases Finset.mem_map.mp he with ⟨x, _, rfl⟩; exact x.2)
        rw [Finset.card_map] at h1
        have hbu : F'.biUnion Sym2.toFinset = F.biUnion fun e : ↥E => e.val.toFinset := by
          ext x; simp [F']
        rwa [hbu] at h1
      obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
        (fun e : ↥E => e.val.toFinset)).mp hhall'
      -- Extend f : ↥E → Fin n to c : Sym2 (Fin n) → Fin n!
      by_cases hE_ne : E.Nonempty
      · rcases hE_ne with ⟨e₀, he₀⟩
        let c : Sym2 (Fin n) → Fin n := fun e => if h : e ∈ E then f ⟨e, h⟩ else f ⟨e₀, he₀⟩
        refine ⟨c, fun e he => ?_, fun e₁ he₁ e₂ he₂ heq => ?_⟩
        · simp only [c, dif_pos he]; exact Sym2.mem_toFinset.mp (hfmem ⟨e, he⟩)
        · simp only [Finset.mem_coe] at he₁ he₂
          simp only [c, dif_pos he₁, dif_pos he₂] at heq
          exact congrArg Subtype.val (hfinj heq)
      · rw [Finset.not_nonempty_iff_eq_empty] at hE_ne; subst hE_ne
        exact ⟨fun e => e.out.1, by simp, by simp⟩
  rw [hS_eq, Set.ncard_coe_finset]

/-- Connected unicyclic loop-graphs on `Fin n` (`isConn E ∧ E.card = n`). -/
noncomputable def unicyclicSet (n : ℕ) : Finset (Finset (Sym2 (Fin n))) :=
  open Classical in
  (choosableSet n).filter isConn

lemma mem_unicyclicSet_iff {n : ℕ} (hn : 1 ≤ n) (E : Finset (Sym2 (Fin n))) :
    E ∈ unicyclicSet n ↔ isConn E ∧ E.card = n := by
  classical
  simp only [unicyclicSet, choosableSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hc, _⟩, hconn⟩; exact ⟨hconn, hc⟩
  · rintro ⟨hconn, hcard⟩
    refine ⟨⟨hcard, fun S => ?_⟩, hconn⟩
    by_cases hSe : S = ∅
    · subst hSe
      have : E.filter (fun e => e.toFinset ⊆ ∅) = ∅ := by
        ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _; induction e using Sym2.ind with | _ x _ => exact fun h => by simpa using h (by simp : x ∈ s(x, _).toFinset)
      rw [this]; simp
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
      -- Let E_out = E.filter (fun e => ¬ e.toFinset ⊆ S).
      -- Collapse S to a single vertex in Option ↥(Sᶜ): E_out maps to a connected graph on Option ↥(Sᶜ)!
      set E_out := E.filter fun e => ¬ e.toFinset ⊆ S
      let collapse : Fin n → Option ↥(Sᶜ) := fun x =>
        if hx : x ∈ S then none else some ⟨x, Finset.mem_compl.mpr hx⟩
      let E_col : Finset (Sym2 (Option ↥(Sᶜ))) := E_out.image (Sym2.map collapse)
      have hcol_conn : isConn E_col := by
        rcases hSne with ⟨s₀, hs₀⟩
        have hto_none : ∀ z : Option ↥(Sᶜ), gReach E_col z none := by
          intro z
          cases z with
          | none => exact gReach_refl _ _
          | some x =>
            have hr : gReach E x.val s₀ := hconn x.val s₀
            -- Map each step of hr along collapse: steps inside S stay at none, steps outside S are in E_out!
            have hmap : ∀ u v, gReach E u v → gReach E_col (collapse u) (collapse v) := by
              intro u v huv
              induction huv with
              | refl => exact gReach_refl _ _
              | @tail y w _ hstep ih =>
                by_cases hsub : (s(y, w) : Sym2 (Fin n)).toFinset ⊆ S
                · have hyS : y ∈ S := hsub (by simp)
                  have hwS : w ∈ S := hsub (by simp)
                  simpa [collapse, hyS, hwS] using ih
                · refine gReach_trans ih (gReach_of_mem ?_)
                  exact Finset.mem_image.mpr ⟨s(y, w), Finset.mem_filter.mpr ⟨hstep, hsub⟩, by simp [Sym2.map_mk]⟩
            have h1 := hmap x.val s₀ hr
            have hx_notS : x.val ∉ S := Finset.mem_compl.mp x.2
            simpa [collapse, hx_notS, hs₀] using h1
        intro u v; exact gReach_trans (hto_none u) (gReach_symm (hto_none v))
      have h1 := numComps_add_card_ge E_col
      rw [(isConn_iff_numComps_eq_one E_col).mp hcol_conn] at h1
      have hcard_opt : Fintype.card (Option ↥(Sᶜ)) = n - S.card + 1 := by
        rw [Fintype.card_option, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
      have hle_out : E_col.card ≤ E_out.card := Finset.card_image_le
      have hsplit : (E.filter fun e => e.toFinset ⊆ S).card + E_out.card = E.card :=
        Finset.card_filter_add_card_filter_not (s := E) (p := fun e => e.toFinset ⊆ S)
      have hS_le : S.card ≤ n := by simpa using Finset.card_le_univ S
      omega

/-- Recurrence for `choosableSet` via `exp_formula_recurrence`. -/
lemma choosableSet_recurrence (n : ℕ) :
    (choosableSet (n + 1)).card =
      ∑ k ∈ Finset.range (n + 1),
        n.choose k * (unicyclicSet (k + 1)).card * (choosableSet (n - k)).card := by
  classical
  have h := exp_formula_recurrence
    (fun m E => E ∈ choosableSet m)
    (fun m E => E ∈ unicyclicSet m)
    (fun m E hE => (Finset.mem_filter.mp hE).2)
    (fun m S _ eS eC E₁ E₂ ⟨h1, h2⟩ => by
      have h1C : E₁ ∈ choosableSet S.card := (Finset.mem_filter.mp h1).1
      simp only [choosableSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1C h2 ⊢
      have hdisj : Disjoint (liftEdges eS E₁) (liftEdges eC E₂) := by
        refine Finset.disjoint_left.mpr fun a ha1 ha2 => ?_
        have h1S := liftEdges_subset_verts eS E₁ a ha1
        have h2C := liftEdges_subset_verts eC E₂ a ha2
        induction a using Sym2.ind with | _ x _ => exact Finset.mem_compl.mp (h2C (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))) (h1S (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)))
      refine ⟨?_, fun A => ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj]
        simp only [liftEdges, Finset.card_map, h1C.1, h2.1]
        have hS_le : S.card ≤ m + 1 := by simpa using Finset.card_le_univ S
        omega
      · rw [Finset.filter_union]
        have hle := Finset.card_union_le
          ((liftEdges eS E₁).filter fun a => a.toFinset ⊆ A)
          ((liftEdges eC E₂).filter fun a => a.toFinset ⊆ A)
        rw [card_filter_liftEdges, card_filter_liftEdges] at hle
        set P₁ := Finset.univ.filter fun i : Fin S.card => (eS i).val ∈ A
        set P₂ := Finset.univ.filter fun j : Fin (m + 1 - S.card) => (eC j).val ∈ A
        have hc1 : P₁.card = (A ∩ S).card := card_preimage_eq_inter eS A
        have hc2 : P₂.card = (A ∩ Sᶜ).card := card_preimage_eq_inter eC A
        have hsumA : (A ∩ S).card + (A ∩ Sᶜ).card = A.card := by
          have : (A ∩ Sᶜ) = A \ S := by ext x; simp [Finset.mem_compl]
          rw [this, add_comm]; exact Finset.card_sdiff_add_card_inter A S
        have hle1 := h1C.2 P₁
        have hle2 := h2.2 P₂
        omega)
    (fun m E hE eS eC => by
      simp only [choosableSet, Finset.mem_filter, Finset.mem_univ, true_and] at hE
      let S := gComp E 0
      have h0S : (0 : Fin (m + 1)) ∈ S := mem_gComp_self E 0
      have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
      have hS_le : S.card ≤ m + 1 := by simpa using Finset.card_le_univ S
      have h1_sub : ∀ A : Finset (Fin S.card), ((restrictEdges eS E).filter fun b => b.toFinset ⊆ A).card ≤ A.card := by
        intro A
        set A' : Finset (Fin (m + 1)) := A.map ⟨fun i => (eS i).val, fun _ _ h => eS.injective (Subtype.ext h)⟩
        have hle_A := hE.2 A'
        rw [Finset.card_map] at hle_A
        have hle : ((restrictEdges eS E).filter fun b => b.toFinset ⊆ A).card ≤ (E.filter fun a => a.toFinset ⊆ A').card := by
          refine Finset.card_le_card_of_injOn (Sym2.map (fun i => (eS i).val)) ?_ ?_
          · intro b hb; simp only [Finset.mem_coe, Finset.mem_filter, restrictEdges, Finset.mem_univ, true_and] at hb ⊢
            refine ⟨hb.1, ?_⟩
            intro x hx; rw [Sym2.mem_toFinset] at hx
            rcases Sym2.mem_map.mp hx with ⟨i, hi, rfl⟩
            exact Finset.mem_map.mpr ⟨i, hb.2 (Sym2.mem_toFinset.mpr hi), rfl⟩
          · intro b₁ _ b₂ _ heq; exact Sym2.map.injective (fun _ _ h => eS.injective (Subtype.ext h)) heq
        omega
      have h2_sub : ∀ B : Finset (Fin (m + 1 - S.card)), ((restrictEdges eC E).filter fun b => b.toFinset ⊆ B).card ≤ B.card := by
        intro B
        set B' : Finset (Fin (m + 1)) := B.map ⟨fun i => (eC i).val, fun _ _ h => eC.injective (Subtype.ext h)⟩
        have hle_B := hE.2 B'
        rw [Finset.card_map] at hle_B
        have hle : ((restrictEdges eC E).filter fun b => b.toFinset ⊆ B).card ≤ (E.filter fun a => a.toFinset ⊆ B').card := by
          refine Finset.card_le_card_of_injOn (Sym2.map (fun i => (eC i).val)) ?_ ?_
          · intro b hb; simp only [Finset.mem_coe, Finset.mem_filter, restrictEdges, Finset.mem_univ, true_and] at hb ⊢
            refine ⟨hb.1, ?_⟩
            intro x hx; rw [Sym2.mem_toFinset] at hx
            rcases Sym2.mem_map.mp hx with ⟨i, hi, rfl⟩
            exact Finset.mem_map.mpr ⟨i, hb.2 (Sym2.mem_toFinset.mpr hi), rfl⟩
          · intro b₁ _ b₂ _ heq; exact Sym2.map.injective (fun _ _ h => eC.injective (Subtype.ext h)) heq
        omega
      -- Every edge of E lies in S or in Sᶜ, so |restrictEdges eS E| + |restrictEdges eC E| = E.card = m + 1!
      have hcard_sum : (restrictEdges eS E).card + (restrictEdges eC E).card = m + 1 := by
        have h1 : (restrictEdges eS E).card = (E.filter fun a => a.toFinset ⊆ S).card := by
          rw [← liftEdges_restrictEdges eS E]; exact (Finset.card_map _).symm
        have h2 : (restrictEdges eC E).card = (E.filter fun a => a.toFinset ⊆ Sᶜ).card := by
          rw [← liftEdges_restrictEdges eC E]; exact (Finset.card_map _).symm
        have hdisj : Disjoint (E.filter fun a => a.toFinset ⊆ S) (E.filter fun a => a.toFinset ⊆ Sᶜ) := by
          refine Finset.disjoint_left.mpr fun a ha1 ha2 => ?_
          induction a using Sym2.ind with
          | _ x _ => exact Finset.mem_compl.mp ((Finset.mem_filter.mp ha2).2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))) ((Finset.mem_filter.mp ha1).2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)))
        have hunion : (E.filter fun a => a.toFinset ⊆ S) ∪ (E.filter fun a => a.toFinset ⊆ Sᶜ) = E := by
          ext a; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
          · intro haE
            induction a using Sym2.ind with
            | _ x y =>
              by_cases hxS : x ∈ S
              · left; refine ⟨haE, ?_⟩
                have hyS : y ∈ S := (mem_gComp_iff E 0 y).mpr (gReach_trans ((mem_gComp_iff E 0 x).mp hxS) (gReach_of_mem haE))
                simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hxS, hyS⟩
              · right; refine ⟨haE, ?_⟩
                have hyS : y ∉ S := fun hyS => hxS ((mem_gComp_iff E 0 x).mpr (gReach_trans ((mem_gComp_iff E 0 y).mp hyS) (gReach_symm (gReach_of_mem haE))))
                simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_compl]; exact ⟨hxS, hyS⟩
        rw [h1, h2, ← Finset.card_union_of_disjoint hdisj, hunion, hE.1]
      have hle1 : (restrictEdges eS E).card ≤ S.card := by
        have h := h1_sub Finset.univ
        have hf : (restrictEdges eS E).filter (fun b => b.toFinset ⊆ Finset.univ) = restrictEdges eS E :=
          Finset.filter_true_of_mem fun _ _ => Finset.subset_univ _
        rw [hf, Finset.card_univ, Fintype.card_fin] at h; exact h
      have hle2 : (restrictEdges eC E).card ≤ m + 1 - S.card := by
        have h := h2_sub Finset.univ
        have hf : (restrictEdges eC E).filter (fun b => b.toFinset ⊆ Finset.univ) = restrictEdges eC E :=
          Finset.filter_true_of_mem fun _ _ => Finset.subset_univ _
        rw [hf, Finset.card_univ, Fintype.card_fin] at h; exact h
      have h1_conn : isConn (restrictEdges eS E) := by
        intro i j
        rw [← gReach_liftEdges_iff eS _ i j, liftEdges_restrictEdges]
        have hr : gReach E (eS i).val (eS j).val :=
          gReach_trans (gReach_symm ((mem_gComp_iff E 0 _).mp (eS i).2)) ((mem_gComp_iff E 0 _).mp (eS j).2)
        have hstay : ∀ x y, gReach E x y → x ∈ S → gReach (E.filter fun a => a.toFinset ⊆ S) x y := by
          intro x y hxy
          induction hxy with
          | refl => intro _; exact gReach_refl _ _
          | @tail y z hyx hstep ih =>
            intro hxS
            have hyS : y ∈ S := (mem_gComp_iff E 0 y).mpr (gReach_trans ((mem_gComp_iff E 0 x).mp hxS) hyx)
            have hzS : z ∈ S := (mem_gComp_iff E 0 z).mpr (gReach_trans ((mem_gComp_iff E 0 y).mp hyS) (gReach_of_mem hstep))
            refine gReach_trans (ih hxS) (gReach_of_mem (Finset.mem_filter.mpr ⟨hstep, ?_⟩))
            simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hyS, hzS⟩
        exact hstay _ _ hr (eS i).2
      have h1_eq : (restrictEdges eS E).card = S.card := by omega
      have h2_eq : (restrictEdges eC E).card = m + 1 - S.card := by omega
      refine ⟨(mem_unicyclicSet_iff hS_pos (restrictEdges eS E)).mpr ⟨h1_conn, h1_eq⟩, ?_⟩
      unfold choosableSet
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2_eq, h2_sub⟩)
    n
  have h1 : (Finset.univ.filter fun E => E ∈ choosableSet (n + 1)) = choosableSet (n + 1) := by ext; simp
  have h2 : ∀ k, (Finset.univ.filter fun E => E ∈ unicyclicSet (k + 1)) = unicyclicSet (k + 1) := fun k => by ext; simp
  have h3 : ∀ k, (Finset.univ.filter fun E => E ∈ choosableSet (n - k)) = choosableSet (n - k) := fun k => by ext; simp
  simpa [h1, h2, h3] using h

/-! ## Section 4B (Part 2): Counting `unicyclicSet (n + 1)` via loop/cycle decomposition -/

/-- Any connected graph on `Fin n` (`n ≥ 1`) with `n - 1` edges is a tree (`∈ treeSet n`)! -/
lemma mem_treeSet_of_isConn_card {n : ℕ} (hn : 1 ≤ n) {E : Finset (Sym2 (Fin n))}
    (hconn : isConn E) (hcard : E.card + 1 = n) : E ∈ treeSet n := by
  classical
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine Finset.mem_filter.mpr ⟨?_, hconn⟩
  rw [mem_forestSet_iff]
  refine ⟨fun e he => ?_, fun S hSne => ?_⟩
  · -- No self-loops: erasing a self-loop keeps E connected with n - 2 edges!
    intro hdiag
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Sym2.isDiag_iff_proj_eq] at hdiag; subst hdiag
      have hconn_er : isConn (E.erase s(x, x)) := by
        intro u v
        have hr := hconn u v
        induction hr with
        | refl => exact gReach_refl _ _
        | @tail a b _ hstep ih =>
          by_cases heq : s(a, b) = s(x, x)
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ih
          · exact gReach_trans ih (gReach_of_mem (Finset.mem_erase.mpr ⟨heq, hstep⟩))
      have h1 := numComps_add_card_ge (E.erase s(x, x))
      rw [Fintype.card_fin, (isConn_iff_numComps_eq_one _).mp hconn_er, Finset.card_erase_of_mem he] at h1
      have hpos : 1 ≤ E.card := Finset.card_pos.mpr ⟨s(x, x), he⟩
      omega
  · -- For every nonempty S, |E[S]| < |S| by collapsing S to a single vertex in Option ↥(Sᶜ)!
    set E_out := E.filter fun e => ¬ e.toFinset ⊆ S
    let collapse : Fin n → Option ↥(Sᶜ) := fun x =>
      if hx : x ∈ S then none else some ⟨x, Finset.mem_compl.mpr hx⟩
    let E_col : Finset (Sym2 (Option ↥(Sᶜ))) := E_out.image (Sym2.map collapse)
    have hcol_conn : isConn E_col := by
      rcases hSne with ⟨s₀, hs₀⟩
      have hto_none : ∀ z : Option ↥(Sᶜ), gReach E_col z none := by
        intro z
        cases z with
        | none => exact gReach_refl _ _
        | some x =>
          have hmap : ∀ u v, gReach E u v → gReach E_col (collapse u) (collapse v) := by
            intro u v huv
            induction huv with
            | refl => exact gReach_refl _ _
            | @tail y w _ hstep ih =>
              by_cases hsub : (s(y, w) : Sym2 (Fin n)).toFinset ⊆ S
              · have hyS : y ∈ S := hsub (by simp)
                have hwS : w ∈ S := hsub (by simp)
                simpa [collapse, hyS, hwS] using ih
              · refine gReach_trans ih (gReach_of_mem ?_)
                exact Finset.mem_image.mpr ⟨s(y, w), Finset.mem_filter.mpr ⟨hstep, hsub⟩, by simp [Sym2.map_mk]⟩
          have h1 := hmap x.val s₀ (hconn x.val s₀)
          have hx_notS : x.val ∉ S := Finset.mem_compl.mp x.2
          simpa [collapse, hx_notS, hs₀] using h1
      intro u v; exact gReach_trans (hto_none u) (gReach_symm (hto_none v))
    have h1 := numComps_add_card_ge E_col
    rw [(isConn_iff_numComps_eq_one E_col).mp hcol_conn] at h1
    have hcard_opt : Fintype.card (Option ↥(Sᶜ)) = n - S.card + 1 := by
      rw [Fintype.card_option, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
    have hle_out : E_col.card ≤ E_out.card := Finset.card_image_le
    have hsplit : (E.filter fun e => e.toFinset ⊆ S).card + E_out.card = E.card :=
      Finset.card_filter_add_card_filter_not (s := E) (p := fun e => e.toFinset ⊆ S)
    have hS_le : S.card ≤ n := by simpa using Finset.card_le_univ S
    omega

/-- Connected unicyclic graphs with a self-loop vs. without any self-loop. -/
noncomputable def loopUnicyclic (n : ℕ) : Finset (Finset (Sym2 (Fin n))) :=
  open Classical in
  (unicyclicSet n).filter fun E => ∃ e ∈ E, e.IsDiag

noncomputable def noLoopUnicyclic (n : ℕ) : Finset (Finset (Sym2 (Fin n))) :=
  open Classical in
  (unicyclicSet n).filter fun E => ∀ e ∈ E, ¬ e.IsDiag

lemma unicyclicSet_card_split (n : ℕ) :
    (unicyclicSet n).card = (loopUnicyclic n).card + (noLoopUnicyclic n).card := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := unicyclicSet n) (p := fun E => ∃ e ∈ E, e.IsDiag)
  have h1 : (unicyclicSet n).filter (fun E => ¬ ∃ e ∈ E, e.IsDiag) = noLoopUnicyclic n := by
    ext E; simp [noLoopUnicyclic]
  rw [← h, h1]; rfl

/-- `|loopUnicyclic (n + 1)| = (n + 1) ^ n` via `(T, v) ↦ insert s(v, v) T`. -/
lemma loopUnicyclic_card (n : ℕ) : (loopUnicyclic (n + 1)).card = (n + 1) ^ n := by
  classical
  have hcf : (n + 1) * (treeSet (n + 1)).card = (n + 1) ^ n := cayley_formula (Nat.succ_pos n)
  rw [← hcf]
  have hprod : (n + 1) * (treeSet (n + 1)).card =
      ((Finset.univ : Finset (Fin (n + 1))) ×ˢ treeSet (n + 1)).card := by simp
  rw [hprod]
  symm
  refine Finset.card_nbij (fun p : Fin (n + 1) × Finset (Sym2 (Fin (n + 1))) => insert s(p.1, p.1) p.2) ?_ ?_ ?_
  · rintro ⟨v, T⟩ hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and] at hp
    have hTc := (mem_treeSet_iff_card (Nat.succ_pos n) T).mp hp
    have hTf := (mem_forestSet_iff T).mp hTc.1
    have hnot : s(v, v) ∉ T := fun h => hTf.1 s(v, v) h (by simp)
    have hconn : isConn (insert s(v, v) T) := by
      intro u w
      have hr := (Finset.mem_filter.mp hp).2 u w
      induction hr with
      | refl => exact gReach_refl _ _
      | tail _ hstep ih => exact gReach_trans ih (gReach_of_mem (Finset.mem_insert_of_mem hstep))
    simp only [Finset.mem_coe, loopUnicyclic, Finset.mem_filter]
    refine ⟨(mem_unicyclicSet_iff (Nat.succ_pos n) _).mpr ⟨hconn, by rw [Finset.card_insert_of_notMem hnot]; omega⟩,
            s(v, v), Finset.mem_insert_self _ _, by simp⟩
  · rintro ⟨v₁, T₁⟩ h1 ⟨v₂, T₂⟩ h2 heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
    have h1f := (mem_forestSet_iff T₁).mp (Finset.mem_filter.mp h1).1
    have h2f := (mem_forestSet_iff T₂).mp (Finset.mem_filter.mp h2).1
    have hmem : s(v₁, v₁) ∈ insert s(v₂, v₂) T₂ := heq ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with hdiag | hT2
    · have hv : v₁ = v₂ := by rcases Sym2.eq_iff.mp hdiag with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      subst hv
      have hn1 : s(v₁, v₁) ∉ T₁ := fun h => h1f.1 _ h (by simp)
      have hn2 : s(v₁, v₁) ∉ T₂ := fun h => h2f.1 _ h (by simp)
      have hT : T₁ = T₂ := by
        rw [← Finset.erase_insert hn1, ← Finset.erase_insert hn2, heq]
      exact Prod.ext rfl hT
    · exact absurd (by simp : (s(v₁, v₁) : Sym2 (Fin (n + 1))).IsDiag) (h2f.1 _ hT2)
  · intro E hE
    simp only [Finset.mem_coe, loopUnicyclic, Finset.mem_filter] at hE
    rcases hE with ⟨hU, e, heE, hediag⟩
    have hUc := (mem_unicyclicSet_iff (Nat.succ_pos n) E).mp hU
    induction e using Sym2.ind with
    | _ v w =>
      simp only [Sym2.isDiag_iff_proj_eq] at hediag; subst hediag
      have hconn_er : isConn (E.erase s(v, v)) := by
        intro u z
        have hr := hUc.1 u z
        induction hr with
        | refl => exact gReach_refl _ _
        | @tail a b _ hstep ih =>
          by_cases heq : s(a, b) = s(v, v)
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ih
          · exact gReach_trans ih (gReach_of_mem (Finset.mem_erase.mpr ⟨heq, hstep⟩))
      have hcard_er : (E.erase s(v, v)).card + 1 = n + 1 := by
        rw [Finset.card_erase_of_mem heE, hUc.2]; omega
      have hT : E.erase s(v, v) ∈ treeSet (n + 1) :=
        mem_treeSet_of_isConn_card (Nat.succ_pos n) hconn_er hcard_er
      exact ⟨(v, E.erase s(v, v)), by simp [hT], Finset.insert_erase heE⟩

/-- Cycle edges of a loopless unicyclic graph `E`: those `e ∈ E` whose removal leaves `E` connected. -/
noncomputable def cycEdges {n : ℕ} (E : Finset (Sym2 (Fin n))) : Finset (Sym2 (Fin n)) :=
  open Classical in
  E.filter fun e => isConn (E.erase e)

/-- Cycle vertices of `E`: vertices incident to at least one cycle edge. -/
noncomputable def cycVerts {n : ℕ} (E : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  (cycEdges E).biUnion Sym2.toFinset

/-- Structural theorem for loopless unicyclic graphs `E ∈ noLoopUnicyclic (n + 1)`:
    1. `cycEdges E = E.filter (fun e => e.toFinset ⊆ cycVerts E)`
    2. `(cycEdges E).card = (cycVerts E).card` and `3 ≤ (cycVerts E).card`
    3. Every `v ∈ cycVerts E` has degree exactly `2` in `cycEdges E`
    4. Every component of `E \ cycEdges E` contains exactly `1` vertex of `cycVerts E`! -/
lemma noLoopUnicyclic_struct {n : ℕ} {E : Finset (Sym2 (Fin (n + 1)))}
    (hE : E ∈ noLoopUnicyclic (n + 1)) :
    (cycEdges E = E.filter fun e => e.toFinset ⊆ cycVerts E) ∧
    (cycEdges E).card = (cycVerts E).card ∧
    3 ≤ (cycVerts E).card ∧
    (∀ v ∈ cycVerts E, ((cycEdges E).filter fun e => v ∈ e).card = 2) ∧
    (∀ u : Fin (n + 1), (cycVerts E ∩ gComp (E \ cycEdges E) u).card = 1) := by
  classical
  simp only [noLoopUnicyclic, Finset.mem_filter] at hE
  rcases hE with ⟨hU, hnd⟩
  have hUc := (mem_unicyclicSet_iff (Nat.succ_pos n) E).mp hU
  have hU_sub : ∀ S : Finset (Fin (n + 1)), (E.filter fun e => e.toFinset ⊆ S).card ≤ S.card :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hU).1).2.2
  -- Step 1: Pick a minimal nonempty S with |E[S]| ≥ |S| (exists since S = univ has |E| = n + 1 = |univ|!)
  have hex_S : ∃ S : Finset (Fin (n + 1)), S.Nonempty ∧ S.card ≤ (E.filter fun e => e.toFinset ⊆ S).card := by
    refine ⟨Finset.univ, Finset.univ_nonempty, ?_⟩
    have hf : E.filter (fun e => e.toFinset ⊆ Finset.univ) = E :=
      Finset.filter_true_of_mem fun _ _ => Finset.subset_univ _
    rw [hf, hUc.2, Finset.card_univ, Fintype.card_fin]
  -- Take S of minimal cardinality among all such S!
  let badSets : Finset (Finset (Fin (n + 1))) :=
    Finset.univ.filter fun S => S.Nonempty ∧ S.card ≤ (E.filter fun e => e.toFinset ⊆ S).card
  have hbad_ne : badSets.Nonempty := by
    rcases hex_S with ⟨S, h1, h2⟩; exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, h1, h2⟩⟩
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image badSets Finset.card hbad_ne
  simp only [badSets, Finset.mem_filter, Finset.mem_univ, true_and] at hS_mem
  have hS_eq : (E.filter fun e => e.toFinset ⊆ S).card = S.card :=
    le_antisymm (hU_sub S) hS_mem.2
  have hS_strict : ∀ T : Finset (Fin (n + 1)), T.Nonempty → T.card < S.card →
      (E.filter fun e => e.toFinset ⊆ T).card < T.card := by
    intro T hTne hTlt
    by_contra hge; push Not at hge
    have hTmem : T ∈ badSets := Finset.mem_filter.mpr ⟨Finset.mem_univ T, hTne, hge⟩
    have := hS_min T hTmem; omega
  -- Step 2: Every e ∈ E[S] has isConn (E.erase e), and every e ∉ E[S] has ¬ isConn (E.erase e)!
  have hcyc_eq_S : cycEdges E = E.filter fun e => e.toFinset ⊆ S := by
    ext e
    simp only [cycEdges, Finset.mem_filter]
    refine and_congr_right fun heE => ?_
    constructor
    · intro hconn_er
      by_contra hnotS
      have hcard_er : (E.erase e).card + 1 = n + 1 := by rw [Finset.card_erase_of_mem heE, hUc.2]; omega
      have hT := mem_treeSet_of_isConn_card (Nat.succ_pos n) hconn_er hcard_er
      have hTf := (mem_forestSet_iff (E.erase e)).mp (Finset.mem_filter.mp hT).1
      have hsub : E.filter (fun a => a.toFinset ⊆ S) ⊆ (E.erase e).filter (fun a => a.toFinset ⊆ S) := by
        intro a ha; simp only [Finset.mem_filter, Finset.mem_erase] at ha ⊢
        exact ⟨⟨fun h => hnotS (h ▸ ha.2), ha.1⟩, ha.2⟩
      have hlt := hTf.2 S hS_mem.1
      have hle := Finset.card_le_card hsub
      omega
    · intro heS
      -- Prove isConn (E.erase e): sufficient to show endpoints a, b of e are reachable in E.erase e!
      induction e using Sym2.ind with
      | _ a b =>
        suffices hab : gReach (E.erase s(a, b)) a b by
          intro u v
          have hr := hUc.1 u v
          induction hr with
          | refl => exact gReach_refl _ _
          | @tail x y _ hstep ih =>
            by_cases heq : s(x, y) = s(a, b)
            · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact gReach_trans ih hab
              · exact gReach_trans ih (gReach_symm hab)
            · exact gReach_trans ih (gReach_of_mem (Finset.mem_erase.mpr ⟨heq, hstep⟩))
        by_contra hnot_ab
        -- Split S into S₁ = S ∩ gComp (E.erase s(a,b)) a and S₂ = S \ gComp (E.erase s(a,b)) a!
        set S₁ := S ∩ gComp (E.erase s(a, b)) a
        set S₂ := S \ gComp (E.erase s(a, b)) a
        have haS : a ∈ S := heS (by simp)
        have hbS : b ∈ S := heS (by simp)
        have hS1_ne : S₁.Nonempty := ⟨a, Finset.mem_inter.mpr ⟨haS, mem_gComp_self _ a⟩⟩
        have hS2_ne : S₂.Nonempty := ⟨b, Finset.mem_sdiff.mpr ⟨hbS, fun h => hnot_ab ((mem_gComp_iff _ a b).mp h)⟩⟩
        have hS_sum : S₁.card + S₂.card = S.card := by
          rw [add_comm]; exact Finset.card_sdiff_add_card_inter S _
        have hS1_lt : S₁.card < S.card := by have := Finset.card_pos.mpr hS2_ne; omega
        have hS2_lt : S₂.card < S.card := by have := Finset.card_pos.mpr hS1_ne; omega
        have hlt1 := hS_strict S₁ hS1_ne hS1_lt
        have hlt2 := hS_strict S₂ hS2_ne hS2_lt
        -- Every edge of (E.erase s(a,b)) inside S lies in S₁ or S₂!
        have hsub : (E.filter fun x => x.toFinset ⊆ S).erase s(a, b) ⊆
            (E.filter fun x => x.toFinset ⊆ S₁) ∪ (E.filter fun x => x.toFinset ⊆ S₂) := by
          intro x hx
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_union] at hx ⊢
          induction x using Sym2.ind with
          | _ p q =>
            simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff] at hx ⊢
            have hpq_er : s(p, q) ∈ E.erase s(a, b) := Finset.mem_erase.mpr ⟨hx.1, hx.2.1⟩
            by_cases hp : p ∈ gComp (E.erase s(a, b)) a
            · left; refine ⟨hx.2.1, Finset.mem_inter.mpr ⟨hx.2.2.1, hp⟩,
                Finset.mem_inter.mpr ⟨hx.2.2.2, (mem_gComp_iff _ a q).mpr (gReach_trans ((mem_gComp_iff _ a p).mp hp) (gReach_of_mem hpq_er))⟩⟩
            · right; refine ⟨hx.2.1, Finset.mem_sdiff.mpr ⟨hx.2.2.1, hp⟩,
                Finset.mem_sdiff.mpr ⟨hx.2.2.2, fun hq => hp ((mem_gComp_iff _ a p).mpr (gReach_trans ((mem_gComp_iff _ a q).mp hq) (gReach_symm (gReach_of_mem hpq_er))))⟩⟩
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨heE, heS⟩), hS_eq] at hle
        omega
  -- Step 3: Every v ∈ S has degree ≥ 2 in E[S], hence (by handshake) degree = 2, and cycVerts E = S!
  have hdeg_ge2 : ∀ v ∈ S, 2 ≤ ((cycEdges E).filter fun e => v ∈ e).card := by
    intro v hvS
    by_contra hlt; push Not at hlt
    -- If S = {v}, then E[{v}] = ∅ (loopless!), contradicting |E[S]| = |S| = 1!
    have hS_er_ne : (S.erase v).Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      have hS_sing : S = {v} := by
        ext x; simp only [Finset.mem_singleton]
        constructor
        · intro hx; by_contra hne; exact Finset.notMem_empty x (he ▸ Finset.mem_erase.mpr ⟨hne, hx⟩)
        · rintro rfl; exact hvS
      have hempty : E.filter (fun e => e.toFinset ⊆ {v}) = ∅ := by
        ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro heE hsub
        induction e using Sym2.ind with
        | _ x y =>
          have hx : x = v := Finset.mem_singleton.mp (hsub (by simp))
          have hy : y = v := Finset.mem_singleton.mp (hsub (by simp))
          exact hnd _ heE (by simp [Sym2.isDiag_iff_proj_eq, hx, hy])
      rw [hS_sing, hempty, Finset.card_empty, Finset.card_singleton] at hS_eq
      omega
    have hS_er_lt : (S.erase v).card < S.card := Finset.card_erase_lt_of_mem hvS
    have hlt_er := hS_strict (S.erase v) hS_er_ne hS_er_lt
    -- Every edge of cycEdges E = E[S] is either in E[S.erase v] or incident to v!
    have hsub : cycEdges E ⊆ (E.filter fun e => e.toFinset ⊆ S.erase v) ∪ ((cycEdges E).filter fun e => v ∈ e) := by
      intro e he
      rw [hcyc_eq_S] at he
      simp only [Finset.mem_union, Finset.mem_filter, hcyc_eq_S] at he ⊢
      by_cases hv : v ∈ e
      · exact Or.inr ⟨he, hv⟩
      · left; refine ⟨he.1, fun x hx => Finset.mem_erase.mpr ⟨fun h => hv (h ▸ Sym2.mem_toFinset.mp hx), he.2 hx⟩⟩
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcyc_card : (cycEdges E).card = S.card := by rw [hcyc_eq_S, hS_eq]
    rw [hcyc_card] at hle
    have := Finset.card_erase_add_one hvS
    omega
  -- Handshaking lemma on cycEdges E: ∑ v ∈ S, deg_{cycEdges E}(v) = 2 * (cycEdges E).card = 2 * S.card!
  have hhand : ∑ v ∈ S, ((cycEdges E).filter fun e => v ∈ e).card = 2 * (cycEdges E).card := by
    have h1 : ∑ v ∈ S, ((cycEdges E).filter fun e => v ∈ e).card =
        ∑ v ∈ S, ∑ e ∈ cycEdges E, if v ∈ e then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_boole]; simp
    rw [h1, Finset.sum_comm]
    have h2 : ∀ e ∈ cycEdges E, (∑ v ∈ S, if v ∈ e then 1 else 0) = 2 := by
      intro e he
      rw [hcyc_eq_S, Finset.mem_filter] at he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := by simpa [Sym2.isDiag_iff_proj_eq] using hnd _ he.1
        have hxS : x ∈ S := he.2 (by simp)
        have hyS : y ∈ S := he.2 (by simp)
        rw [Finset.sum_boole]
        have hf : S.filter (fun v => v ∈ (s(x, y) : Sym2 (Fin (n + 1)))) = {x, y} := by
          ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, h⟩; exact h
          · rintro (rfl | rfl) <;> [exact ⟨hxS, Or.inl rfl⟩; exact ⟨hyS, Or.inr rfl⟩]
        rw [hf, Finset.card_pair hxy]; simp
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdeg_eq2 : ∀ v ∈ S, ((cycEdges E).filter fun e => v ∈ e).card = 2 := by
    intro v hvS
    have hge := hdeg_ge2 v hvS
    have hrest : ∑ w ∈ S.erase v, 2 ≤ ∑ w ∈ S.erase v, ((cycEdges E).filter fun e => w ∈ e).card :=
      Finset.sum_le_sum fun w hw => hdeg_ge2 w (Finset.mem_erase.mp hw).2
    rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hvS] at hrest
    have hsp := Finset.add_sum_erase S (fun w => ((cycEdges E).filter fun e => w ∈ e).card) hvS
    have hhand' : ∑ v ∈ S, ((cycEdges E).filter fun e => v ∈ e).card = 2 * S.card := by rw [hhand, hcyc_eq_S, hS_eq]
    rw [hhand'] at hsp
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hS_mem.1
    omega
  -- Therefore cycVerts E = S!
  have hverts_eq : cycVerts E = S := by
    ext v; simp only [cycVerts, Finset.mem_biUnion, Sym2.mem_toFinset]
    constructor
    · rintro ⟨e, he, hv⟩; rw [hcyc_eq_S, Finset.mem_filter] at he
      exact he.2 (Sym2.mem_toFinset.mpr hv)
    · intro hvS
      have hpos : 0 < ((cycEdges E).filter fun e => v ∈ e).card := by rw [hdeg_eq2 v hvS]; omega
      rcases Finset.card_pos.mp hpos with ⟨e, he⟩
      exact ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
  -- And 3 ≤ S.card (since S is nonempty and every v ∈ S has 2 distinct neighbors in S!)
  have hS_ge3 : 3 ≤ S.card := by
    rcases hS_mem.1 with ⟨v, hvS⟩
    have h2 : ((cycEdges E).filter fun e => v ∈ e).card = 2 := hdeg_eq2 v hvS
    rcases Finset.card_eq_two.mp h2 with ⟨e₁, e₂, he12, heq⟩
    have he1 : e₁ ∈ cycEdges E ∧ v ∈ e₁ := Finset.mem_filter.mp (heq ▸ Finset.mem_insert_self e₁ {e₂})
    have he2 : e₂ ∈ cycEdges E ∧ v ∈ e₂ := Finset.mem_filter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂))
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        have h1S : (s(a₁, b₁) : Sym2 (Fin (n + 1))).toFinset ⊆ S := by have := he1.1; rw [hcyc_eq_S, Finset.mem_filter] at this; exact this.2
        have h2S : (s(a₂, b₂) : Sym2 (Fin (n + 1))).toFinset ⊆ S := by have := he2.1; rw [hcyc_eq_S, Finset.mem_filter] at this; exact this.2
        have hnd1 : a₁ ≠ b₁ := by simpa [Sym2.isDiag_iff_proj_eq] using hnd _ (Finset.mem_filter.mp he1.1).1
        have hnd2 : a₂ ≠ b₂ := by simpa [Sym2.isDiag_iff_proj_eq] using hnd _ (Finset.mem_filter.mp he2.1).1
        -- Pick w₁ ≠ v in e₁ and w₂ ≠ v in e₂; then v, w₁, w₂ are 3 distinct elements of S!
        have hw1 : ∃ w₁ ∈ S, w₁ ≠ v ∧ s(v, w₁) = s(a₁, b₁) := by
          rcases Sym2.mem_iff.mp he1.2 with rfl | rfl
          · exact ⟨b₁, h1S (by simp), hnd1.symm, rfl⟩
          · exact ⟨a₁, h1S (by simp), hnd1, Sym2.eq_swap⟩
        have hw2 : ∃ w₂ ∈ S, w₂ ≠ v ∧ s(v, w₂) = s(a₂, b₂) := by
          rcases Sym2.mem_iff.mp he2.2 with rfl | rfl
          · exact ⟨b₂, h2S (by simp), hnd2.symm, rfl⟩
          · exact ⟨a₂, h2S (by simp), hnd2, Sym2.eq_swap⟩
        rcases hw1 with ⟨w₁, hw1S, hw1v, he1_eq⟩
        rcases hw2 with ⟨w₂, hw2S, hw2v, he2_eq⟩
        have hw12 : w₁ ≠ w₂ := fun h => he12 (by rw [← he1_eq, ← he2_eq, h])
        have hsub : ({v, w₁, w₂} : Finset (Fin (n + 1))) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub
        have hv_not : v ∉ ({w₁, w₂} : Finset (Fin (n + 1))) := by simp [hw1v.symm, hw2v.symm]
        rw [Finset.card_insert_of_notMem hv_not, Finset.card_pair hw12] at hc
        omega
  -- Step 4: Every component of E \ cycEdges E contains EXACTLY 1 vertex of S = cycVerts E!
  have hcomp_one : ∀ u : Fin (n + 1), (S ∩ gComp (E \ cycEdges E) u).card = 1 := by
    intro u
    -- First: E \ cycEdges E has card n + 1 - S.card, so numComps (E \ cycEdges E) ≥ S.card!
    set F := E \ cycEdges E
    have hF_sub : F ⊆ E := Finset.sdiff_subset
    have hcyc_sub : cycEdges E ⊆ E := Finset.filter_subset _ _
    have hF_card : F.card = n + 1 - S.card := by
      rw [Finset.card_sdiff_of_subset hcyc_sub, hUc.2, hcyc_eq_S, hS_eq]
    have hnc : S.card ≤ numComps F := by
      have h1 := numComps_add_card_ge F
      rw [Fintype.card_fin, hF_card] at h1
      have hS_le : S.card ≤ n + 1 := by simpa using Finset.card_le_univ S
      omega
    -- Second: every component of F contains AT LEAST 1 vertex of S (since E is connected, pick a shortest path
    -- from u to S in E; the first vertex of S on that path is reached using ONLY edges of F = E \ E[S]!)
    have hge1 : ∀ w : Fin (n + 1), 1 ≤ (S ∩ gComp F w).card := by
      intro w
      rcases hS_mem.1 with ⟨s₀, hs₀⟩
      have hex : ∀ y : Fin (n + 1), gReach E s₀ y → ∃ z ∈ S, gReach F z y := by
        intro y hy
        induction hy with
        | refl => exact ⟨s₀, hs₀, gReach_refl F s₀⟩
        | @tail a b _ hstep ih =>
          by_cases hbS : b ∈ S
          · exact ⟨b, hbS, gReach_refl F b⟩
          · rcases ih with ⟨z, hzS, hza⟩
            have hstepF : s(a, b) ∈ F := by
              refine Finset.mem_sdiff.mpr ⟨hstep, fun hc => ?_⟩
              rw [hcyc_eq_S, Finset.mem_filter] at hc
              exact hbS (hc.2 (by simp))
            exact ⟨z, hzS, gReach_trans hza (gReach_of_mem hstepF)⟩
      rcases hex w (hUc.1 s₀ w) with ⟨z, hzS, hzw⟩
      exact Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hzS, (mem_gComp_iff F w z).mpr (gReach_symm hzw)⟩⟩
    -- Sum (S ∩ C).card over all components C ∈ Cs = univ.image (gComp F) equals S.card!
    set Cs := Finset.univ.image (gComp F)
    have hdisj : Set.PairwiseDisjoint (Cs : Set (Finset (Fin (n + 1)))) id := by
      intro C₁ hC₁ C₂ hC₂ hne
      simp only [Cs, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hC₁ hC₂
      rcases hC₁ with ⟨u₁, rfl⟩; rcases hC₂ with ⟨u₂, rfl⟩
      refine Finset.disjoint_left.mpr fun w hw1 hw2 => hne ((gComp_eq_of_mem hw1).symm.trans (gComp_eq_of_mem hw2))
    have hsum_S : ∑ C ∈ Cs, (S ∩ C).card = S.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext v
        simp only [Finset.mem_biUnion, Finset.mem_inter, Cs, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, _, hv, _⟩; exact hv
        · intro hv; exact ⟨gComp F v, ⟨v, rfl⟩, hv, mem_gComp_self F v⟩
      · intro C₁ hC₁ C₂ hC₂ hne
        exact (hdisj hC₁ hC₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hC_mem : gComp F u ∈ Cs := Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
    have hsum_er : ∑ C ∈ Cs.erase (gComp F u), 1 ≤ ∑ C ∈ Cs.erase (gComp F u), (S ∩ C).card := by
      refine Finset.sum_le_sum fun C hC => ?_
      have hCm := (Finset.mem_erase.mp hC).2
      simp only [Cs, Finset.mem_image, Finset.mem_univ, true_and] at hCm
      rcases hCm with ⟨w, rfl⟩
      exact hge1 w
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hC_mem] at hsum_er
    have hsp := Finset.add_sum_erase Cs (fun C => (S ∩ C).card) hC_mem
    have hge1_u := hge1 u
    have hCs_pos : 1 ≤ Cs.card := Finset.card_pos.mpr ⟨gComp F u, hC_mem⟩
    change S.card ≤ Cs.card at hnc
    omega
  rw [hverts_eq]
  exact ⟨hcyc_eq_S, by rw [hcyc_eq_S, hS_eq], hS_ge3, hdeg_eq2, hcomp_one⟩

/-! ## Section 4B (Part 3): Oriented loopless unicyclic graphs and cycle-peeling recurrence -/

/-- Oriented loopless unicyclic graphs on `Fin (n + 1)`: pairs `(E, e)` where `E ∈ noLoopUnicyclic (n + 1)`
    and `e ∈ cycEdges E` is incident to the unique cycle vertex in `gComp (E \ cycEdges E) 0`. -/
noncomputable def orientedUnicyclic (n : ℕ) :
    Finset (Finset (Sym2 (Fin (n + 1))) × Sym2 (Fin (n + 1))) :=
  open Classical in
  (noLoopUnicyclic (n + 1) ×ˢ Finset.univ).filter fun p =>
    p.2 ∈ cycEdges p.1 ∧ (cycVerts p.1 ∩ gComp (p.1 \ cycEdges p.1) 0) ⊆ p.2.toFinset

lemma orientedUnicyclic_card (n : ℕ) :
    (orientedUnicyclic n).card = 2 * (noLoopUnicyclic (n + 1)).card := by
  classical
  have hpart : (orientedUnicyclic n).card =
      ∑ E ∈ noLoopUnicyclic (n + 1),
        ((Finset.univ : Finset (Sym2 (Fin (n + 1)))).filter fun e =>
          e ∈ cycEdges E ∧ (cycVerts E ∩ gComp (E \ cycEdges E) 0) ⊆ e.toFinset).card := by
    rw [orientedUnicyclic, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun E _ => (Finset.card_filter _ _).symm
  rw [hpart]
  have hfib : ∀ E ∈ noLoopUnicyclic (n + 1),
      ((Finset.univ : Finset (Sym2 (Fin (n + 1)))).filter fun e =>
        e ∈ cycEdges E ∧ (cycVerts E ∩ gComp (E \ cycEdges E) 0) ⊆ e.toFinset).card = 2 := by
    intro E hE
    obtain ⟨_, _, _, hdeg, hcomp1⟩ := noLoopUnicyclic_struct hE
    rcases Finset.card_eq_one.mp (hcomp1 0) with ⟨v₁, hv₁⟩
    have hv₁_mem : v₁ ∈ cycVerts E := (Finset.mem_inter.mp (hv₁ ▸ Finset.mem_singleton_self v₁)).1
    have hfilt : ((Finset.univ : Finset (Sym2 (Fin (n + 1)))).filter fun e =>
        e ∈ cycEdges E ∧ (cycVerts E ∩ gComp (E \ cycEdges E) 0) ⊆ e.toFinset) =
        (cycEdges E).filter fun e => v₁ ∈ e := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv₁, Finset.singleton_subset_iff,
                        Sym2.mem_toFinset]
    rw [hfilt, hdeg v₁ hv₁_mem]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Helper: given `E ∈ noLoopUnicyclic (n + 1)`, if `S` is a nonempty subset with `|E[S]| = |S|` and
    every `e ∈ E[S]` has `isConn (E.erase e)`, then `cycEdges E = E[S]`! -/
lemma cycEdges_eq_of_tight {n : ℕ} {E : Finset (Sym2 (Fin (n + 1)))}
    (hE : E ∈ noLoopUnicyclic (n + 1)) (S : Finset (Fin (n + 1))) (hSne : S.Nonempty)
    (hcard : (E.filter fun e => e.toFinset ⊆ S).card = S.card)
    (hconn_all : ∀ e ∈ E.filter fun e => e.toFinset ⊆ S, isConn (E.erase e)) :
    cycEdges E = E.filter fun e => e.toFinset ⊆ S := by
  classical
  have hUc := (mem_unicyclicSet_iff (Nat.succ_pos n) E).mp (Finset.mem_filter.mp hE).1
  ext e; simp only [cycEdges, Finset.mem_filter]
  refine and_congr_right fun heE => ?_
  constructor
  · intro hconn_er
    by_contra hnotS
    have hcard_er : (E.erase e).card + 1 = n + 1 := by rw [Finset.card_erase_of_mem heE, hUc.2]; omega
    have hT := mem_treeSet_of_isConn_card (Nat.succ_pos n) hconn_er hcard_er
    have hTf := (mem_forestSet_iff (E.erase e)).mp (Finset.mem_filter.mp hT).1
    have hsub : E.filter (fun a => a.toFinset ⊆ S) ⊆ (E.erase e).filter (fun a => a.toFinset ⊆ S) := by
      intro a ha; simp only [Finset.mem_filter, Finset.mem_erase] at ha ⊢
      exact ⟨⟨fun h => hnotS (h ▸ ha.2), ha.1⟩, ha.2⟩
    have hlt := hTf.2 S hSne
    have hle := Finset.card_le_card hsub
    omega
  · intro heS; exact hconn_all e (Finset.mem_filter.mpr ⟨heE, heS⟩)

/-- Helper: for any `E ∈ noLoopUnicyclic (n + 1)` and `v ∈ cycVerts E`, `E \ cycEdges E` restricted to
    `A = gComp (E \ cycEdges E) v` is a tree on `A` (and equals `E` restricted to `A`). -/
lemma restrict_comp_mem_treeSet {n m : ℕ} {E : Finset (Sym2 (Fin (n + 1)))}
    (hE : E ∈ noLoopUnicyclic (n + 1)) (v : Fin (n + 1)) (hv : v ∈ cycVerts E)
    (S : Finset (Fin (n + 1))) (hS : gComp (E \ cycEdges E) v = S) (eA : Fin m ≃ ↥S) :
    restrictEdges eA E ∈ treeSet m ∧
    restrictEdges eA E = restrictEdges eA (E \ cycEdges E) := by
  subst hS
  classical
  obtain ⟨hcycS, hcardCV, hge3, _, hcomp1⟩ := noLoopUnicyclic_struct hE
  have hUc := (mem_unicyclicSet_iff (Nat.succ_pos n) E).mp (Finset.mem_filter.mp hE).1
  have hnd : ∀ e ∈ E, ¬ e.IsDiag := (Finset.mem_filter.mp hE).2
  let F := E \ cycEdges E
  -- Pick any e₀ ∈ cycEdges E; then F ⊆ E.erase e₀ ∈ treeSet (n + 1), so F ∈ forestSet (n + 1)!
  have hcyc_ne : (cycEdges E).Nonempty := Finset.card_pos.mp (by omega)
  rcases hcyc_ne with ⟨e₀, he₀⟩
  have hF_for : F ∈ forestSet (n + 1) := by
    have he₀E : e₀ ∈ E := (Finset.mem_filter.mp he₀).1
    have hconn0 : isConn (E.erase e₀) := (Finset.mem_filter.mp he₀).2
    have hT0 := mem_treeSet_of_isConn_card (Nat.succ_pos n) hconn0 (by rw [Finset.card_erase_of_mem he₀E, hUc.2]; omega)
    have hT0f := (mem_forestSet_iff (E.erase e₀)).mp (Finset.mem_filter.mp hT0).1
    have hsub : F ⊆ E.erase e₀ := fun a ha => by
      simp only [F, Finset.mem_sdiff, Finset.mem_erase] at ha ⊢
      exact ⟨fun h => ha.2 (h ▸ he₀), ha.1⟩
    rw [mem_forestSet_iff]
    exact ⟨fun a ha => hT0f.1 a (hsub ha), fun S hSne =>
      lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hsub)) (hT0f.2 S hSne)⟩
  -- No edge of cycEdges E has both endpoints in gComp F v (since cycVerts E ∩ gComp F v = {v} and E is loopless)!
  have hsing : cycVerts E ∩ gComp F v = {v} := by
    rcases Finset.card_eq_one.mp (hcomp1 v) with ⟨w, hw⟩
    have hv_in : v ∈ ({w} : Finset (Fin (n + 1))) := by rw [← hw]; exact Finset.mem_inter.mpr ⟨hv, mem_gComp_self F v⟩
    rw [← Finset.mem_singleton.mp hv_in] at hw; exact hw
  have hrest_eq : restrictEdges eA E = restrictEdges eA F := by
    ext b; simp only [restrictEdges, F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · intro hbE; refine ⟨hbE, fun hbc => ?_⟩
      induction b using Sym2.ind with
      | _ i j =>
        have h1 : (eA i).val ∈ cycVerts E ∩ gComp F v :=
          Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨_, hbc, by rw [Sym2.map_mk, Sym2.toFinset_mk_eq]; simp⟩, (eA i).2⟩
        have h2 : (eA j).val ∈ cycVerts E ∩ gComp F v :=
          Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨_, hbc, by rw [Sym2.map_mk, Sym2.toFinset_mk_eq]; simp⟩, (eA j).2⟩
        rw [hsing, Finset.mem_singleton] at h1 h2
        exact hnd _ hbE (by simp [Sym2.map_mk, h1, h2])
    · exact And.left
  rw [hrest_eq]
  refine ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
  · -- restrictEdges eA F ∈ forestSet
    have hFf := (mem_forestSet_iff F).mp hF_for
    rw [mem_forestSet_iff]
    refine ⟨fun b hb => ?_, fun B hBne => ?_⟩
    · simp only [restrictEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have hnd' := hFf.1 _ hb
      induction b using Sym2.ind with
      | _ i j =>
        simp only [Sym2.map_mk, Sym2.isDiag_iff_proj_eq] at hnd' ⊢
        intro h; exact hnd' (by rw [h])
    · set B' : Finset (Fin (n + 1)) := B.map ⟨fun i => (eA i).val, fun _ _ h => eA.injective (Subtype.ext h)⟩
      have hlt := hFf.2 B' hBne.map
      rw [Finset.card_map] at hlt
      have hle : ((restrictEdges eA F).filter fun b => b.toFinset ⊆ B).card ≤ (F.filter fun a => a.toFinset ⊆ B').card := by
        refine Finset.card_le_card_of_injOn (Sym2.map (fun i => (eA i).val)) ?_ ?_
        · intro b hb; simp only [Finset.mem_coe, Finset.mem_filter, restrictEdges, Finset.mem_univ, true_and] at hb ⊢
          refine ⟨hb.1, ?_⟩
          intro x hx; rw [Sym2.mem_toFinset] at hx
          rcases Sym2.mem_map.mp hx with ⟨i, hi, rfl⟩
          exact Finset.mem_map.mpr ⟨i, hb.2 (Sym2.mem_toFinset.mpr hi), rfl⟩
        · intro b₁ _ b₂ _ heq; exact Sym2.map.injective (fun _ _ h => eA.injective (Subtype.ext h)) heq
      omega
  · -- isConn (restrictEdges eA F)
    intro i j
    have hgr := gReach_liftEdges_iff eA (restrictEdges eA F) i j
    rw [liftEdges_restrictEdges] at hgr
    rw [← hgr]
    have hr : gReach F (eA i).val (eA j).val :=
      gReach_trans (gReach_symm ((mem_gComp_iff F v _).mp (eA i).2)) ((mem_gComp_iff F v _).mp (eA j).2)
    have hstay : ∀ x y, gReach F x y → x ∈ gComp F v → gReach (F.filter fun a => a.toFinset ⊆ gComp F v) x y := by
      intro x y hxy
      induction hxy with
      | refl => intro _; exact gReach_refl _ _
      | @tail y z hyx hstep ih =>
        intro hx
        have hy : y ∈ gComp F v := (mem_gComp_iff F v y).mpr (gReach_trans ((mem_gComp_iff F v x).mp hx) hyx)
        have hz : z ∈ gComp F v := (mem_gComp_iff F v z).mpr (gReach_trans ((mem_gComp_iff F v y).mp hy) (gReach_of_mem hstep))
        refine gReach_trans (ih hx) (gReach_of_mem (Finset.mem_filter.mpr ⟨hstep, ?_⟩))
        simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hy, hz⟩
    exact hstay _ _ hr (eA i).2

/-- Ordered 3-tuples of rooted trees partitioning `Fin (n + 1)` with `0` in the first tree:
    equals `n! * [x^n] (T' * T^2)`. -/
def tripleCount (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 1),
    n.choose j * (j + 1) ^ j *
      ∑ a ∈ Finset.Ico 1 (n - j),
        (n - j).choose a * a ^ (a - 1) * (n - j - a) ^ (n - j - a - 1)

/-- Helper: equivalence `Fin S.card ≃ ↥S` mapping `0` to a given element `x₀ ∈ S`. -/
noncomputable def equivFinFixingZero {n : ℕ} {S : Finset (Fin n)} {x₀ : Fin n} (hx₀ : x₀ ∈ S) :
    Fin S.card ≃ ↥S := by
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
  let e0 : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (by simp)).symm
  let i₀ : Fin S.card := e0.symm ⟨x₀, hx₀⟩
  exact (Equiv.swap ⟨0, hpos⟩ i₀).trans e0

lemma equivFinFixingZero_zero {n : ℕ} {S : Finset (Fin n)} {x₀ : Fin n} (hx₀ : x₀ ∈ S) :
    (equivFinFixingZero hx₀ ⟨0, Finset.card_pos.mpr ⟨x₀, hx₀⟩⟩).val = x₀ := by
  simp [equivFinFixingZero]

private noncomputable def triGetPair {n : ℕ} (p : Finset (Sym2 (Fin (n + 1))) × Sym2 (Fin (n + 1))) :
    Finset (Fin (n + 1)) × Finset (Fin (n + 1)) :=
  open Classical in
  let F := p.1 \ cycEdges p.1
  let S₁ := gComp F 0
  let S₂ := if h : (p.2.toFinset \ S₁).Nonempty then gComp F h.choose else ∅
  (S₁, S₂)

private lemma orientedUnicyclic_tri_fiber (n : ℕ) (S₁ S₂ : Finset (Fin (n + 1)))
    (h0S1 : (0 : Fin (n + 1)) ∈ S₁) (hdisj12 : Disjoint S₁ S₂) (hS2ne : S₂.Nonempty)
    (hS3ne : (S₁ ∪ S₂)ᶜ.Nonempty) :
    (((orientedUnicyclic n).filter fun p => (cycEdges p.1).card = 3).filter fun p => triGetPair p = (S₁, S₂)).card =
      S₁.card ^ (S₁.card - 1) * S₂.card ^ (S₂.card - 1) * (S₁ ∪ S₂)ᶜ.card ^ ((S₁ ∪ S₂)ᶜ.card - 1) := by
  classical
  set S₃ := (S₁ ∪ S₂)ᶜ
  have h1_pos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨0, h0S1⟩
  have h2_pos : 1 ≤ S₂.card := Finset.card_pos.mpr hS2ne
  have h3_pos : 1 ≤ S₃.card := Finset.card_pos.mpr hS3ne
  have hdisj13 : Disjoint S₁ S₃ := Finset.disjoint_left.mpr fun x hx1 hx3 => Finset.mem_compl.mp hx3 (Finset.mem_union_left S₂ hx1)
  have hdisj23 : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun x hx2 hx3 => Finset.mem_compl.mp hx3 (Finset.mem_union_right S₁ hx2)
  have hsum123 : S₁.card + S₂.card + S₃.card = n + 1 := by
    have h1 := Finset.card_compl (S₁ ∪ S₂)
    rw [Fintype.card_fin, Finset.card_union_of_disjoint hdisj12] at h1
    have hle : S₁.card + S₂.card ≤ n + 1 := by
      rw [← Finset.card_union_of_disjoint hdisj12]; simpa using Finset.card_le_univ (S₁ ∪ S₂)
    change S₃.card = n + 1 - (S₁.card + S₂.card) at h1; omega
  let e1 : Fin S₁.card ≃ ↥S₁ := (Fintype.equivFinOfCardEq (by simp)).symm
  let e2 : Fin S₂.card ≃ ↥S₂ := (Fintype.equivFinOfCardEq (by simp)).symm
  let e3 : Fin S₃.card ≃ ↥S₃ := (Fintype.equivFinOfCardEq (by simp)).symm
  rw [← cayley_formula h1_pos, ← cayley_formula h2_pos, ← cayley_formula h3_pos]
  let Dom := ((Finset.univ : Finset (Fin S₁.card)) ×ˢ treeSet S₁.card) ×ˢ
             (((Finset.univ : Finset (Fin S₂.card)) ×ˢ treeSet S₂.card) ×ˢ
              ((Finset.univ : Finset (Fin S₃.card)) ×ˢ treeSet S₃.card))
  have hDom_card : Dom.card =
      (S₁.card * (treeSet S₁.card).card) * (S₂.card * (treeSet S₂.card).card) * (S₃.card * (treeSet S₃.card).card) := by
    simp [Dom, mul_assoc]
  rw [← hDom_card]
  symm
  refine Finset.card_nbij
    (fun x : (Fin S₁.card × Finset (Sym2 (Fin S₁.card))) ×
             ((Fin S₂.card × Finset (Sym2 (Fin S₂.card))) ×
              (Fin S₃.card × Finset (Sym2 (Fin S₃.card)))) =>
      let v1 := (e1 x.1.1).val
      let v2 := (e2 x.2.1.1).val
      let v3 := (e3 x.2.2.1).val
      let E := ({s(v1, v2), s(v2, v3), s(v3, v1)} : Finset (Sym2 (Fin (n + 1)))) ∪
               (liftEdges e1 x.1.2 ∪ liftEdges e2 x.2.1.2 ∪ liftEdges e3 x.2.2.2)
      (E, s(v1, v2))) ?_ ?_ ?_
  · -- Maps into fiber
    rintro ⟨⟨r1, T1⟩, ⟨r2, T2⟩, ⟨r3, T3⟩⟩ hx
    simp only [Dom, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨hT1, hT2, hT3⟩
    set v1 := (e1 r1).val; set v2 := (e2 r2).val; set v3 := (e3 r3).val
    have hv12 : v1 ≠ v2 := fun h => Finset.disjoint_left.mp hdisj12 (e1 r1).2 (by change v1 ∈ S₂; rw [h]; exact (e2 r2).2)
    have hv23 : v2 ≠ v3 := fun h => Finset.disjoint_left.mp hdisj23 (e2 r2).2 (by change v2 ∈ S₃; rw [h]; exact (e3 r3).2)
    have hv31 : v3 ≠ v1 := fun h => Finset.disjoint_left.mp hdisj13 (by change v3 ∈ S₁; rw [h]; exact (e1 r1).2) (e3 r3).2
    set Tri : Finset (Sym2 (Fin (n + 1))) := {s(v1, v2), s(v2, v3), s(v3, v1)}
    set Forests := liftEdges e1 T1 ∪ liftEdges e2 T2 ∪ liftEdges e3 T3
    set E := Tri ∪ Forests
    have hTri_card : Tri.card = 3 := by
      have h1 : s(v1, v2) ≠ s(v2, v3) := fun h => by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hv12 h1
        · exact hv31 h1.symm
      have h2 : s(v1, v2) ≠ s(v3, v1) := fun h => by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hv31 h1.symm
        · exact hv23 h2
      have h3 : s(v2, v3) ≠ s(v3, v1) := fun h => by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hv23 h1
        · exact hv12 h1.symm
      rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
    -- Disjointness of liftEdges e1 T1, liftEdges e2 T2, liftEdges e3 T3, and Tri
    have hd12 : Disjoint (liftEdges e1 T1) (liftEdges e2 T2) := by
      refine Finset.disjoint_left.mpr fun a ha1 ha2 => ?_
      induction a using Sym2.ind with
      | _ x y =>
        exact Finset.disjoint_left.mp hdisj12
          (liftEdges_subset_verts e1 T1 _ ha1 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)))
          (liftEdges_subset_verts e2 T2 _ ha2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)))
    have hd13 : Disjoint (liftEdges e1 T1) (liftEdges e3 T3) := by
      refine Finset.disjoint_left.mpr fun a ha1 ha3 => ?_
      induction a using Sym2.ind with
      | _ x y =>
        exact Finset.disjoint_left.mp hdisj13
          (liftEdges_subset_verts e1 T1 _ ha1 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)))
          (liftEdges_subset_verts e3 T3 _ ha3 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)))
    have hd23 : Disjoint (liftEdges e2 T2) (liftEdges e3 T3) := by
      refine Finset.disjoint_left.mpr fun a ha2 ha3 => ?_
      induction a using Sym2.ind with
      | _ x y =>
        exact Finset.disjoint_left.mp hdisj23
          (liftEdges_subset_verts e2 T2 _ ha2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)))
          (liftEdges_subset_verts e3 T3 _ ha3 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)))
    have hdTF : Disjoint Tri Forests := by
      refine Finset.disjoint_left.mpr fun a haT haF => ?_
      simp only [Tri, Finset.mem_insert, Finset.mem_singleton] at haT
      simp only [Forests, Finset.mem_union] at haF
      rcases haT with rfl | rfl | rfl
      · rcases haF with (h | h) | h
        · exact Finset.disjoint_left.mp hdisj12 (liftEdges_subset_verts e1 T1 _ h (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))) (e2 r2).2
        · exact Finset.disjoint_left.mp hdisj12 (e1 r1).2 (liftEdges_subset_verts e2 T2 _ h (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)))
        · exact Finset.disjoint_left.mp hdisj13 (e1 r1).2 (liftEdges_subset_verts e3 T3 _ h (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)))
      · rcases haF with (h | h) | h
        · exact Finset.disjoint_left.mp hdisj12 (liftEdges_subset_verts e1 T1 _ h (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))) (e2 r2).2
        · exact Finset.disjoint_left.mp hdisj23 (liftEdges_subset_verts e2 T2 _ h (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))) (e3 r3).2
        · exact Finset.disjoint_left.mp hdisj23 (e2 r2).2 (liftEdges_subset_verts e3 T3 _ h (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)))
      · rcases haF with (h | h) | h
        · exact Finset.disjoint_left.mp hdisj13 (liftEdges_subset_verts e1 T1 _ h (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))) (e3 r3).2
        · exact Finset.disjoint_left.mp hdisj23 (liftEdges_subset_verts e2 T2 _ h (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))) (e3 r3).2
        · exact Finset.disjoint_left.mp hdisj13 (e1 r1).2 (liftEdges_subset_verts e3 T3 _ h (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)))
    have hE_card : E.card = n + 1 := by
      have hc1 := ((mem_treeSet_iff_card h1_pos T1).mp hT1).2
      have hc2 := ((mem_treeSet_iff_card h2_pos T2).mp hT2).2
      have hc3 := ((mem_treeSet_iff_card h3_pos T3).mp hT3).2
      rw [Finset.card_union_of_disjoint hdTF, hTri_card,
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
          Finset.card_union_of_disjoint hd12]
      simp only [liftEdges, Finset.card_map]
      omega
    -- E is connected, and even E.erase a is connected for every a ∈ Tri!
    have hconn_er : ∀ a ∈ Tri, isConn (E.erase a) := by
      intro a ha
      have hF_sub : Forests ⊆ E.erase a := fun b hb =>
        Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdTF (h ▸ ha) hb, Finset.mem_union_right _ hb⟩
      have hsub : ∀ x y, gReach Forests x y → gReach (E.erase a) x y := fun x y hr => by
        induction hr with
        | refl => exact gReach_refl _ _
        | tail _ hs ih => exact gReach_trans ih (gReach_of_mem (hF_sub hs))
      -- v1, v2, v3 are all mutually reachable in E.erase a!
      have hv123 : gReach (E.erase a) v1 v2 ∧ gReach (E.erase a) v2 v3 ∧ gReach (E.erase a) v3 v1 := by
        have hmem_er : ∀ b ∈ Tri, b ≠ a → b ∈ E.erase a := fun b hb hne =>
          Finset.mem_erase.mpr ⟨hne, Finset.mem_union_left _ hb⟩
        have h12_ne : s(v1, v2) ≠ s(v2, v3) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hv12 h1
          · exact hv31 h1.symm
        have h13_ne : s(v1, v2) ≠ s(v3, v1) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hv31 h1.symm
          · exact hv23 h2
        have h23_ne : s(v2, v3) ≠ s(v3, v1) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hv23 h1
          · exact hv12 h1.symm
        simp only [Tri, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · have h23 := gReach_of_mem (hmem_er s(v2, v3) (by simp [Tri]) h12_ne.symm)
          have h31 := gReach_of_mem (hmem_er s(v3, v1) (by simp [Tri]) h13_ne.symm)
          exact ⟨gReach_trans (gReach_symm h31) (gReach_symm h23), h23, h31⟩
        · have h12 := gReach_of_mem (hmem_er s(v1, v2) (by simp [Tri]) h12_ne)
          have h31 := gReach_of_mem (hmem_er s(v3, v1) (by simp [Tri]) h23_ne.symm)
          exact ⟨h12, gReach_trans (gReach_symm h12) (gReach_symm h31), h31⟩
        · have h12 := gReach_of_mem (hmem_er s(v1, v2) (by simp [Tri]) h13_ne)
          have h23 := gReach_of_mem (hmem_er s(v2, v3) (by simp [Tri]) h23_ne)
          exact ⟨h12, h23, gReach_trans (gReach_symm h23) (gReach_symm h12)⟩
      have hto_v1 : ∀ x : Fin (n + 1), gReach (E.erase a) x v1 := by
        intro x
        by_cases hx1 : x ∈ S₁
        · have hr := (gReach_liftEdges_iff e1 T1 (e1.symm ⟨x, hx1⟩) r1).mpr ((Finset.mem_filter.mp hT1).2 _ _)
          simp only [Equiv.apply_symm_apply] at hr
          exact hsub x v1 (gReach_mono (Finset.subset_union_left.trans Finset.subset_union_left) hr)
        · by_cases hx2 : x ∈ S₂
          · have hr := (gReach_liftEdges_iff e2 T2 (e2.symm ⟨x, hx2⟩) r2).mpr ((Finset.mem_filter.mp hT2).2 _ _)
            simp only [Equiv.apply_symm_apply] at hr
            exact gReach_trans (hsub x v2 (gReach_mono (Finset.subset_union_right.trans Finset.subset_union_left) hr)) (gReach_symm hv123.1)
          · have hx3 : x ∈ S₃ := Finset.mem_compl.mpr (by simp [hx1, hx2])
            have hr := (gReach_liftEdges_iff e3 T3 (e3.symm ⟨x, hx3⟩) r3).mpr ((Finset.mem_filter.mp hT3).2 _ _)
            simp only [Equiv.apply_symm_apply] at hr
            exact gReach_trans (hsub x v3 (gReach_mono Finset.subset_union_right hr)) hv123.2.2
      intro u w; exact gReach_trans (hto_v1 u) (gReach_symm (hto_v1 w))
    have hE_conn : isConn E := fun u w => by
      have hr := hconn_er s(v1, v2) (by simp [Tri]) u w
      induction hr with
      | refl => exact gReach_refl _ _
      | tail _ hs ih => exact gReach_trans ih (gReach_of_mem (Finset.mem_erase.mp hs).2)
    have hE_nd : ∀ a ∈ E, ¬ a.IsDiag := by
      intro a ha
      rcases Finset.mem_union.mp ha with haT | haF
      · simp only [Tri, Finset.mem_insert, Finset.mem_singleton] at haT
        rcases haT with rfl | rfl | rfl <;> simp [Sym2.isDiag_iff_proj_eq, hv12, hv23, hv31]
      · have h1f := (mem_forestSet_iff T1).mp (Finset.mem_filter.mp hT1).1
        have h2f := (mem_forestSet_iff T2).mp (Finset.mem_filter.mp hT2).1
        have h3f := (mem_forestSet_iff T3).mp (Finset.mem_filter.mp hT3).1
        simp only [Forests, Finset.mem_union] at haF; rcases haF with (h1 | h2) | h3
        · rcases Finset.mem_map.mp h1 with ⟨b, hb, rfl⟩
          have hnd := h1f.1 b hb; induction b using Sym2.ind with
          | _ i j => simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.isDiag_iff_proj_eq] at hnd ⊢; exact fun h => hnd (e1.injective (Subtype.ext h))
        · rcases Finset.mem_map.mp h2 with ⟨b, hb, rfl⟩
          have hnd := h2f.1 b hb; induction b using Sym2.ind with
          | _ i j => simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.isDiag_iff_proj_eq] at hnd ⊢; exact fun h => hnd (e2.injective (Subtype.ext h))
        · rcases Finset.mem_map.mp h3 with ⟨b, hb, rfl⟩
          have hnd := h3f.1 b hb; induction b using Sym2.ind with
          | _ i j => simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.isDiag_iff_proj_eq] at hnd ⊢; exact fun h => hnd (e3.injective (Subtype.ext h))
    have hE_nl : E ∈ noLoopUnicyclic (n + 1) :=
      Finset.mem_filter.mpr ⟨(mem_unicyclicSet_iff (Nat.succ_pos n) E).mpr ⟨hE_conn, hE_card⟩, hE_nd⟩
    -- Identify cycEdges E = Tri via cycEdges_eq_of_tight on {v1, v2, v3}!
    have hE_tri : E.filter (fun a => a.toFinset ⊆ ({v1, v2, v3} : Finset (Fin (n + 1)))) = Tri := by
      ext a; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨haE, hasub⟩
        rcases Finset.mem_union.mp haE with haT | haF
        · exact haT
        · exfalso
          -- Any edge of Forests has both endpoints in S₁, S₂, or S₃; since |S_i ∩ {v1,v2,v3}| = 1, it's a loop!
          simp only [Forests, Finset.mem_union] at haF; rcases haF with (h1 | h2) | h3
          · induction a using Sym2.ind with
            | _ x y =>
              have hx1 := liftEdges_subset_verts e1 T1 _ h1 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y))
              have hy1 := liftEdges_subset_verts e1 T1 _ h1 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x y))
              have hx3 : x ∈ ({v1, v2, v3} : Finset (Fin (n + 1))) := hasub (by simp)
              have hy3 : y ∈ ({v1, v2, v3} : Finset (Fin (n + 1))) := hasub (by simp)
              have hxv1 : x = v1 := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx3
                rcases hx3 with rfl | rfl | rfl
                · rfl
                · exact absurd hx1 (Finset.disjoint_right.mp hdisj12 (e2 r2).2)
                · exact absurd hx1 (Finset.disjoint_right.mp hdisj13 (e3 r3).2)
              have hyv1 : y = v1 := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy3
                rcases hy3 with rfl | rfl | rfl
                · rfl
                · exact absurd hy1 (Finset.disjoint_right.mp hdisj12 (e2 r2).2)
                · exact absurd hy1 (Finset.disjoint_right.mp hdisj13 (e3 r3).2)
              exact hE_nd _ haE (by simp [Sym2.isDiag_iff_proj_eq, hxv1, hyv1])
          · induction a using Sym2.ind with
            | _ x y =>
              have hx2 := liftEdges_subset_verts e2 T2 _ h2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y))
              have hy2 := liftEdges_subset_verts e2 T2 _ h2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x y))
              have hx3 : x ∈ ({v1, v2, v3} : Finset (Fin (n + 1))) := hasub (by simp)
              have hy3 : y ∈ ({v1, v2, v3} : Finset (Fin (n + 1))) := hasub (by simp)
              have hxv2 : x = v2 := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx3
                rcases hx3 with rfl | rfl | rfl
                · exact absurd hx2 (Finset.disjoint_left.mp hdisj12 (e1 r1).2)
                · rfl
                · exact absurd hx2 (Finset.disjoint_right.mp hdisj23 (e3 r3).2)
              have hyv2 : y = v2 := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy3
                rcases hy3 with rfl | rfl | rfl
                · exact absurd hy2 (Finset.disjoint_left.mp hdisj12 (e1 r1).2)
                · rfl
                · exact absurd hy2 (Finset.disjoint_right.mp hdisj23 (e3 r3).2)
              exact hE_nd _ haE (by simp [Sym2.isDiag_iff_proj_eq, hxv2, hyv2])
          · induction a using Sym2.ind with
            | _ x y =>
              have hx3' := liftEdges_subset_verts e3 T3 _ h3 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y))
              have hy3' := liftEdges_subset_verts e3 T3 _ h3 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x y))
              have hx3 : x ∈ ({v1, v2, v3} : Finset (Fin (n + 1))) := hasub (by simp)
              have hy3 : y ∈ ({v1, v2, v3} : Finset (Fin (n + 1))) := hasub (by simp)
              have hxv3 : x = v3 := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx3
                rcases hx3 with rfl | rfl | rfl
                · exact absurd hx3' (Finset.disjoint_left.mp hdisj13 (e1 r1).2)
                · exact absurd hx3' (Finset.disjoint_left.mp hdisj23 (e2 r2).2)
                · rfl
              have hyv3 : y = v3 := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy3
                rcases hy3 with rfl | rfl | rfl
                · exact absurd hy3' (Finset.disjoint_left.mp hdisj13 (e1 r1).2)
                · exact absurd hy3' (Finset.disjoint_left.mp hdisj23 (e2 r2).2)
                · rfl
              exact hE_nd _ haE (by simp [Sym2.isDiag_iff_proj_eq, hxv3, hyv3])
      · intro haT
        refine ⟨Finset.mem_union_left _ haT, ?_⟩
        simp only [Tri, Finset.mem_insert, Finset.mem_singleton] at haT
        rcases haT with rfl | rfl | rfl <;> simp [Sym2.toFinset_mk_eq, Finset.insert_subset_iff]
    have hcyc_eq : cycEdges E = Tri := by
      have hc3 : ({v1, v2, v3} : Finset (Fin (n + 1))).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hv12, hv31.symm]), Finset.card_pair hv23]
      have := cycEdges_eq_of_tight hE_nl {v1, v2, v3} ⟨v1, by simp⟩ (by rw [hE_tri, hTri_card, hc3])
        (by rw [hE_tri]; exact hconn_er)
      rwa [hE_tri] at this
    have hF_eq : E \ cycEdges E = Forests := by
      rw [hcyc_eq]; exact Finset.union_sdiff_cancel_left hdTF
    have hcomp_S1 : gComp Forests 0 = S₁ := by
      ext x; simp only [mem_gComp_iff]
      constructor
      · intro hr
        have hstay : ∀ u w, gReach Forests u w → u ∈ S₁ → w ∈ S₁ := by
          intro u w huw
          induction huw with
          | refl => exact id
          | @tail y z _ hs ih =>
            intro hu1; have hy1 := ih hu1
            simp only [Forests, Finset.mem_union] at hs; rcases hs with (h1 | h2) | h3
            · exact liftEdges_subset_verts e1 T1 _ h1 (by simp)
            · exact absurd hy1 (Finset.disjoint_right.mp hdisj12 (liftEdges_subset_verts e2 T2 _ h2 (by simp)))
            · exact absurd hy1 (Finset.disjoint_right.mp hdisj13 (liftEdges_subset_verts e3 T3 _ h3 (by simp)))
        exact hstay 0 x hr h0S1
      · intro hx1
        have hr := (gReach_liftEdges_iff e1 T1 (e1.symm ⟨0, h0S1⟩) (e1.symm ⟨x, hx1⟩)).mpr ((Finset.mem_filter.mp hT1).2 _ _)
        simp only [Equiv.apply_symm_apply] at hr
        exact gReach_mono (Finset.subset_union_left.trans Finset.subset_union_left) hr
    have hcomp_S2 : gComp Forests v2 = S₂ := by
      ext x; simp only [mem_gComp_iff]
      constructor
      · intro hr
        have hstay : ∀ u w, gReach Forests u w → u ∈ S₂ → w ∈ S₂ := by
          intro u w huw
          induction huw with
          | refl => exact id
          | @tail y z _ hs ih =>
            intro hu2; have hy2 := ih hu2
            simp only [Forests, Finset.mem_union] at hs; rcases hs with (h1 | h2) | h3
            · exact absurd hy2 (Finset.disjoint_left.mp hdisj12 (liftEdges_subset_verts e1 T1 _ h1 (by simp)))
            · exact liftEdges_subset_verts e2 T2 _ h2 (by simp)
            · exact absurd hy2 (Finset.disjoint_right.mp hdisj23 (liftEdges_subset_verts e3 T3 _ h3 (by simp)))
        exact hstay v2 x hr (e2 r2).2
      · intro hx2
        have hr := (gReach_liftEdges_iff e2 T2 r2 (e2.symm ⟨x, hx2⟩)).mpr ((Finset.mem_filter.mp hT2).2 _ _)
        simp only [Equiv.apply_symm_apply] at hr
        exact gReach_mono (Finset.subset_union_right.trans Finset.subset_union_left) hr
    have hverts_eq : cycVerts E = {v1, v2, v3} := by
      ext x; simp only [cycVerts, hcyc_eq, Tri, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Sym2.mem_toFinset, Sym2.mem_iff]
      constructor
      · rintro ⟨_, rfl | rfl | rfl, h⟩ <;> (rw [Sym2.mem_iff] at h; tauto)
      · rintro (rfl | rfl | rfl)
        · exact ⟨s(v1, v2), Or.inl rfl, Sym2.mem_mk_left v1 v2⟩
        · exact ⟨s(v1, v2), Or.inl rfl, Sym2.mem_mk_right v1 v2⟩
        · exact ⟨s(v2, v3), Or.inr (Or.inl rfl), Sym2.mem_mk_right v2 v3⟩
    have hS1_inter : cycVerts E ∩ gComp (E \ cycEdges E) 0 = {v1} := by
      rw [hverts_eq, hF_eq, hcomp_S1]
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hx1⟩
        · rfl
        · exact absurd hx1 (Finset.disjoint_right.mp hdisj12 (e2 r2).2)
        · exact absurd hx1 (Finset.disjoint_right.mp hdisj13 (e3 r3).2)
      · rintro rfl; exact ⟨Or.inl rfl, (e1 r1).2⟩
    have hget : triGetPair (E, s(v1, v2)) = (S₁, S₂) := by
      show (gComp (E \ cycEdges E) 0,
            if h : ((s(v1, v2) : Sym2 (Fin (n + 1))).toFinset \ gComp (E \ cycEdges E) 0).Nonempty
            then gComp (E \ cycEdges E) h.choose else ∅) = (S₁, S₂)
      rw [hF_eq, hcomp_S1]
      have hsdiff : (s(v1, v2) : Sym2 (Fin (n + 1))).toFinset \ S₁ = {v2} := by
        ext x; simp only [Finset.mem_sdiff, Sym2.toFinset_mk_eq, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hnx⟩
          · exact absurd (e1 r1).2 hnx
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, Finset.disjoint_right.mp hdisj12 (e2 r2).2⟩
      have hne : ((s(v1, v2) : Sym2 (Fin (n + 1))).toFinset \ S₁).Nonempty := by rw [hsdiff]; exact ⟨v2, by simp⟩
      rw [dif_pos hne]
      have hch : hne.choose = v2 := Finset.mem_singleton.mp (hsdiff ▸ hne.choose_spec)
      rw [hch, hcomp_S2]
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨?_, by rw [hcyc_eq, hTri_card]⟩, hget⟩
    rw [orientedUnicyclic, Finset.mem_filter]
    exact ⟨Finset.mem_product.mpr ⟨hE_nl, Finset.mem_univ _⟩,
           by rw [hcyc_eq]; exact Finset.mem_insert_self _ _,
           by rw [hS1_inter, Finset.singleton_subset_iff]; exact Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩
  · -- Injective!
    rintro ⟨⟨r1, T1⟩, ⟨r2, T2⟩, ⟨r3, T3⟩⟩ _ ⟨⟨r1', T1'⟩, ⟨r2', T2'⟩, ⟨r3', T3'⟩⟩ _ heq
    dsimp only at heq
    rcases Prod.mk.inj heq with ⟨hE_eq, he_eq⟩
    -- Recover r1, r2 from s((e1 r1).val, (e2 r2).val) = s((e1 r1').val, (e2 r2').val)!
    have hr12 : r1 = r1' ∧ r2 = r2' := by
      rcases Sym2.eq_iff.mp he_eq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact ⟨e1.injective (Subtype.ext h1), e2.injective (Subtype.ext h2)⟩
      · exact absurd (h1 ▸ (e1 r1).2) (Finset.disjoint_right.mp hdisj12 (e2 r2').2)
    rcases hr12 with ⟨rfl, rfl⟩
    -- Recover r3: the unique vertex in S₃ adjacent to (e1 r1).val!
    have hmem3 : s((e3 r3).val, (e1 r1).val) ∈
        ({s((e1 r1).val, (e2 r2).val), s((e2 r2).val, (e3 r3').val), s((e3 r3').val, (e1 r1).val)} : Finset (Sym2 (Fin (n + 1)))) ∪
        (liftEdges e1 T1' ∪ liftEdges e2 T2' ∪ liftEdges e3 T3') := by
      rw [← hE_eq]; exact Finset.mem_union_left _ (by simp)
    have hr3 : r3 = r3' := by
      rcases Finset.mem_union.mp hmem3 with hTri | hFor
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hTri
        rcases hTri with h | h | h
        · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd (h1 ▸ (e3 r3).2) (Finset.disjoint_left.mp hdisj13 (e1 r1).2)
          · exact absurd (h1 ▸ (e3 r3).2) (Finset.disjoint_left.mp hdisj23 (e2 r2).2)
        · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact absurd (h2 ▸ (e1 r1).2) (Finset.disjoint_right.mp hdisj13 (e3 r3').2)
          · exact absurd (h2 ▸ (e1 r1).2) (Finset.disjoint_right.mp hdisj12 (e2 r2).2)
        · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact e3.injective (Subtype.ext h1)
          · exact absurd (h1 ▸ (e3 r3).2) (Finset.disjoint_left.mp hdisj13 (e1 r1).2)
      · exfalso
        simp only [Finset.mem_union] at hFor
        rcases hFor with (h1 | h2) | h3
        · exact Finset.disjoint_left.mp hdisj13 (liftEdges_subset_verts e1 T1' _ h1 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))) (e3 r3).2
        · exact Finset.disjoint_left.mp hdisj12 (e1 r1).2 (liftEdges_subset_verts e2 T2' _ h2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)))
        · exact Finset.disjoint_left.mp hdisj13 (e1 r1).2 (liftEdges_subset_verts e3 T3' _ h3 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)))
    subst hr3
    -- Recover T1, T2, T3 via restrictEdges e1, e2, e3 (since Tri has NO edges inside S₁, S₂, or S₃)!
    have hrest : ∀ (A1 : Finset (Sym2 (Fin S₁.card))) (A2 : Finset (Sym2 (Fin S₂.card))) (A3 : Finset (Sym2 (Fin S₃.card))),
        let G := ({s((e1 r1).val, (e2 r2).val), s((e2 r2).val, (e3 r3).val), s((e3 r3).val, (e1 r1).val)} : Finset (Sym2 (Fin (n + 1)))) ∪
          (liftEdges e1 A1 ∪ liftEdges e2 A2 ∪ liftEdges e3 A3)
        G.filter (fun a => a.toFinset ⊆ S₁) = liftEdges e1 A1 ∧
        G.filter (fun a => a.toFinset ⊆ S₂) = liftEdges e2 A2 ∧
        G.filter (fun a => a.toFinset ⊆ S₃) = liftEdges e3 A3 := by
      intro A1 A2 A3
      refine ⟨?_, ?_, ?_⟩
      · ext a; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨(rfl | rfl | rfl) | (h1 | h2) | h3, ha1⟩
          · exact absurd (ha1 (by simp)) (Finset.disjoint_right.mp hdisj12 (e2 r2).2)
          · exact absurd (ha1 (by simp)) (Finset.disjoint_right.mp hdisj12 (e2 r2).2)
          · exact absurd (ha1 (by simp)) (Finset.disjoint_right.mp hdisj13 (e3 r3).2)
          · exact h1
          · exfalso; induction a using Sym2.ind with | _ x _ =>
              exact Finset.disjoint_left.mp hdisj12 (ha1 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)))
                (liftEdges_subset_verts e2 A2 _ h2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)))
          · exfalso; induction a using Sym2.ind with | _ x _ =>
              exact Finset.disjoint_left.mp hdisj13 (ha1 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)))
                (liftEdges_subset_verts e3 A3 _ h3 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)))
        · intro h1; exact ⟨Or.inr (Or.inl (Or.inl h1)), liftEdges_subset_verts e1 A1 a h1⟩
      · ext a; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨(rfl | rfl | rfl) | (h1 | h2) | h3, ha2⟩
          · exact absurd (ha2 (by simp)) (Finset.disjoint_left.mp hdisj12 (e1 r1).2)
          · exact absurd (ha2 (by simp)) (Finset.disjoint_right.mp hdisj23 (e3 r3).2)
          · exact absurd (ha2 (by simp)) (Finset.disjoint_left.mp hdisj12 (e1 r1).2)
          · exfalso; induction a using Sym2.ind with | _ x _ =>
              exact Finset.disjoint_left.mp hdisj12 (liftEdges_subset_verts e1 A1 _ h1 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)))
                (ha2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)))
          · exact h2
          · exfalso; induction a using Sym2.ind with | _ x _ =>
              exact Finset.disjoint_left.mp hdisj23 (ha2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)))
                (liftEdges_subset_verts e3 A3 _ h3 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)))
        · intro h2; exact ⟨Or.inr (Or.inl (Or.inr h2)), liftEdges_subset_verts e2 A2 a h2⟩
      · ext a; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨(rfl | rfl | rfl) | (h1 | h2) | h3, ha3⟩
          · exact absurd (ha3 (by simp)) (Finset.disjoint_left.mp hdisj13 (e1 r1).2)
          · exact absurd (ha3 (by simp)) (Finset.disjoint_left.mp hdisj23 (e2 r2).2)
          · exact absurd (ha3 (by simp)) (Finset.disjoint_left.mp hdisj13 (e1 r1).2)
          · exfalso; induction a using Sym2.ind with | _ x _ =>
              exact Finset.disjoint_left.mp hdisj13 (liftEdges_subset_verts e1 A1 _ h1 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)))
                (ha3 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)))
          · exfalso; induction a using Sym2.ind with | _ x _ =>
              exact Finset.disjoint_left.mp hdisj23 (liftEdges_subset_verts e2 A2 _ h2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)))
                (ha3 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)))
          · exact h3
        · intro h3; exact ⟨Or.inr (Or.inr h3), liftEdges_subset_verts e3 A3 a h3⟩
    have hT1_eq : T1 = T1' := by
      rw [← restrictEdges_liftEdges e1 T1, ← restrictEdges_liftEdges e1 T1',
          ← (hrest T1 T2 T3).1, ← (hrest T1' T2' T3').1, hE_eq]
    have hT2_eq : T2 = T2' := by
      rw [← restrictEdges_liftEdges e2 T2, ← restrictEdges_liftEdges e2 T2',
          ← (hrest T1 T2 T3).2.1, ← (hrest T1' T2' T3').2.1, hE_eq]
    have hT3_eq : T3 = T3' := by
      rw [← restrictEdges_liftEdges e3 T3, ← restrictEdges_liftEdges e3 T3',
          ← (hrest T1 T2 T3).2.2, ← (hrest T1' T2' T3').2.2, hE_eq]
    exact Prod.ext (Prod.ext rfl hT1_eq) (Prod.ext (Prod.ext rfl hT2_eq) (Prod.ext rfl hT3_eq))
  · -- Surjective!
    rintro ⟨E, e⟩ hEe
    simp only [Finset.mem_coe, Finset.mem_filter, orientedUnicyclic, Finset.mem_product, Finset.mem_univ, and_true] at hEe
    rcases hEe with ⟨⟨⟨hE_nl, he_cyc, hv1_sub⟩, hcyc3⟩, hget⟩
    obtain ⟨hcycS, hcardCV, _, hdeg2, hcomp1⟩ := noLoopUnicyclic_struct hE_nl
    have hnd : ∀ a ∈ E, ¬ a.IsDiag := (Finset.mem_filter.mp hE_nl).2
    set F := E \ cycEdges E
    -- Extract S₁ = gComp F 0, v1 ∈ cycVerts E ∩ S₁, v2 ∈ cycVerts E ∩ S₂, v3 ∈ cycVerts E ∩ S₃!
    have hS1_eq : gComp F 0 = S₁ := congrArg Prod.fst hget
    rcases Finset.card_eq_one.mp (hcomp1 0) with ⟨v1, hv1_sing⟩
    have hv1_in : v1 ∈ cycVerts E ∧ v1 ∈ gComp F 0 := Finset.mem_inter.mp (hv1_sing ▸ Finset.mem_singleton_self v1)
    have hv1_S1 : v1 ∈ S₁ := hS1_eq ▸ hv1_in.2
    have hv1_e : v1 ∈ e := Sym2.mem_toFinset.mp (hv1_sub (hv1_sing ▸ Finset.mem_singleton_self v1))
    -- Extract v2 ≠ v1 with e = s(v1, v2)
    have hex_v2 : ∃ v2, e = s(v1, v2) ∧ v2 ≠ v1 ∧ v2 ∈ cycVerts E := by
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.isDiag_iff_proj_eq] using hnd _ (Finset.mem_filter.mp he_cyc).1
        rcases Sym2.mem_iff.mp hv1_e with rfl | rfl
        · exact ⟨b, rfl, hab.symm, Finset.mem_biUnion.mpr ⟨_, he_cyc, by simp⟩⟩
        · exact ⟨a, Sym2.eq_swap, hab, Finset.mem_biUnion.mpr ⟨_, he_cyc, by simp⟩⟩
    rcases hex_v2 with ⟨v2, rfl, hv21, hv2_cv⟩
    have hv2_notS1 : v2 ∉ S₁ := by
      intro h
      have : v2 ∈ cycVerts E ∩ gComp F 0 := Finset.mem_inter.mpr ⟨hv2_cv, hS1_eq.symm ▸ h⟩
      rw [hv1_sing, Finset.mem_singleton] at this; exact hv21 this
    have hsdiff_eq : (s(v1, v2) : Sym2 (Fin (n + 1))).toFinset \ S₁ = {v2} := by
      ext x; simp only [Finset.mem_sdiff, Sym2.toFinset_mk_eq, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hnx⟩; exact absurd hv1_S1 hnx; rfl
      · rintro rfl; exact ⟨Or.inr rfl, hv2_notS1⟩
    have hS2_eq : gComp F v2 = S₂ := by
      have h2 := congrArg Prod.snd hget
      dsimp only [triGetPair] at h2
      change (if h : ((s(v1, v2) : Sym2 (Fin (n + 1))).toFinset \ gComp F 0).Nonempty then gComp F h.choose else ∅) = S₂ at h2
      rw [hS1_eq] at h2
      have hne : ((s(v1, v2) : Sym2 (Fin (n + 1))).toFinset \ S₁).Nonempty := by rw [hsdiff_eq]; exact ⟨v2, by simp⟩
      rw [dif_pos hne] at h2
      have hch : hne.choose = v2 := Finset.mem_singleton.mp (hsdiff_eq ▸ hne.choose_spec)
      rwa [hch] at h2
    have hv2_S2 : v2 ∈ S₂ := hS2_eq ▸ mem_gComp_self F v2
    -- Extract v3: the unique element of (cycVerts E).erase v1 |>.erase v2!
    have hcv3 : (cycVerts E).card = 3 := by omega
    have hrest_card : (((cycVerts E).erase v1).erase v2).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv21, hv2_cv⟩),
          Finset.card_erase_of_mem hv1_in.1, hcv3]
    rcases Finset.card_eq_one.mp hrest_card with ⟨v3, hv3_sing⟩
    have hv3_mem := Finset.mem_erase.mp (hv3_sing ▸ Finset.mem_singleton_self v3)
    have hv32 : v3 ≠ v2 := hv3_mem.1
    have hv31 : v3 ≠ v1 := (Finset.mem_erase.mp hv3_mem.2).1
    have hv3_cv : v3 ∈ cycVerts E := (Finset.mem_erase.mp hv3_mem.2).2
    have hcv_eq : cycVerts E = {v1, v2, v3} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        by_cases h1 : x = v1
        · exact Or.inl h1
        · by_cases h2 : x = v2
          · exact Or.inr (Or.inl h2)
          · right; right
            have : x ∈ ((cycVerts E).erase v1).erase v2 := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hx⟩⟩
            rw [hv3_sing, Finset.mem_singleton] at this; exact this
      · rintro (rfl | rfl | rfl); exact hv1_in.1; exact hv2_cv; exact hv3_cv
    -- Since every vertex in {v1, v2, v3} has degree 2 in cycEdges E (loopless!), cycEdges E = {s(v1,v2), s(v2,v3), s(v3,v1)}!
    have hcyc_tri : cycEdges E = {s(v1, v2), s(v2, v3), s(v3, v1)} := by
      apply Finset.eq_of_subset_of_card_le
      · intro a ha
        have haS : a.toFinset ⊆ {v1, v2, v3} := by
          rw [← hcv_eq]; have ha' := ha; rw [hcycS, Finset.mem_filter] at ha'; exact ha'.2
        have hand := hnd a (Finset.mem_filter.mp ha).1
        induction a using Sym2.ind with
        | _ x y =>
          have hxy : x ≠ y := by simpa [Sym2.isDiag_iff_proj_eq] using hand
          have hx : x ∈ ({v1, v2, v3} : Finset (Fin (n + 1))) := haS (by simp)
          have hy : y ∈ ({v1, v2, v3} : Finset (Fin (n + 1))) := haS (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact Or.inl rfl
          · exact Or.inr (Or.inr Sym2.eq_swap)
          · exact Or.inl Sym2.eq_swap
          · exact absurd rfl hxy
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact absurd rfl hxy
      · have h1 : s(v1, v2) ≠ s(v2, v3) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hv21 h1.symm
          · exact hv31 h1.symm
        have h2 : s(v1, v2) ≠ s(v3, v1) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hv31 h1.symm
          · exact hv32 h2.symm
        have h3 : s(v2, v3) ≠ s(v3, v1) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hv32 h1.symm
          · exact hv21 h1
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3, hcyc3]
    -- And gComp F v3 = S₃ (every vertex u ∈ Fin (n + 1) has gComp F u equal to gComp F v1, v2, or v3)!
    have hS3_eq : gComp F v3 = S₃ := by
      ext x; simp only [S₃, Finset.mem_compl, Finset.mem_union, not_or]
      constructor
      · intro hx3
        have heq3 : gComp F x = gComp F v3 := gComp_eq_of_mem hx3
        constructor
        · intro hx1
          have h1 := gComp_eq_of_mem (show x ∈ gComp F 0 by rw [hS1_eq]; exact hx1)
          have hv3_in1 : v3 ∈ cycVerts E ∩ gComp F 0 :=
            Finset.mem_inter.mpr ⟨hv3_cv, h1 ▸ heq3.symm ▸ mem_gComp_self F v3⟩
          rw [hv1_sing, Finset.mem_singleton] at hv3_in1; exact hv31 hv3_in1
        · intro hx2
          have h2 := gComp_eq_of_mem (show x ∈ gComp F v2 by rw [hS2_eq]; exact hx2)
          have hv3_in2 : v3 ∈ cycVerts E ∩ gComp F v2 :=
            Finset.mem_inter.mpr ⟨hv3_cv, h2 ▸ heq3.symm ▸ mem_gComp_self F v3⟩
          have hsing2 : cycVerts E ∩ gComp F v2 = {v2} := by
            rcases Finset.card_eq_one.mp (hcomp1 v2) with ⟨w, hw⟩
            have : v2 ∈ ({w} : Finset (Fin (n + 1))) := by rw [← hw]; exact Finset.mem_inter.mpr ⟨hv2_cv, mem_gComp_self F v2⟩
            rw [← Finset.mem_singleton.mp this] at hw; exact hw
          rw [hsing2, Finset.mem_singleton] at hv3_in2; exact hv32 hv3_in2
      · rintro ⟨hn1, hn2⟩
        rcases Finset.card_eq_one.mp (hcomp1 x) with ⟨w, hw⟩
        have hw_in := Finset.mem_inter.mp (hw ▸ Finset.mem_singleton_self w)
        have hw3 : w ∈ ({v1, v2, v3} : Finset (Fin (n + 1))) := hcv_eq ▸ hw_in.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw3
        rcases hw3 with hw1 | hw2 | hw3'
        · rw [hw1] at hw_in
          exfalso; exact hn1 (hS1_eq ▸ (mem_gComp_iff F 0 x).mpr (gReach_trans ((mem_gComp_iff F 0 v1).mp hv1_in.2) (gReach_symm ((mem_gComp_iff F x v1).mp hw_in.2))))
        · rw [hw2] at hw_in
          exfalso; exact hn2 (hS2_eq ▸ (mem_gComp_iff F v2 x).mpr (gReach_symm ((mem_gComp_iff F x v2).mp hw_in.2)))
        · rw [hw3'] at hw_in
          exact (mem_gComp_iff F v3 x).mpr (gReach_symm ((mem_gComp_iff F x v3).mp hw_in.2))
    have hv3_S3 : v3 ∈ S₃ := hS3_eq ▸ mem_gComp_self F v3
    -- Restrict E to S₁, S₂, S₃ via e1, e2, e3: all three are trees!
    have hcomp_v1 : gComp F v1 = S₁ := (gComp_eq_of_mem hv1_in.2).trans hS1_eq
    have hT1 := restrict_comp_mem_treeSet hE_nl v1 hv1_in.1 S₁ hcomp_v1 e1
    have hT2 := restrict_comp_mem_treeSet hE_nl v2 hv2_cv S₂ hS2_eq e2
    have hT3 := restrict_comp_mem_treeSet hE_nl v3 hv3_cv S₃ hS3_eq e3
    refine ⟨((e1.symm ⟨v1, hv1_S1⟩, restrictEdges e1 E),
             ((e2.symm ⟨v2, hv2_S2⟩, restrictEdges e2 E),
              (e3.symm ⟨v3, hv3_S3⟩, restrictEdges e3 E))),
            by simp only [Dom, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and]; exact ⟨hT1.1, hT2.1, hT3.1⟩, ?_⟩
    dsimp only
    simp only [Equiv.apply_symm_apply, hT1.2, hT2.2, hT3.2, liftEdges_restrictEdges]
    refine Prod.ext ?_ rfl
    ext a; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]
    constructor
    · rintro ((rfl | rfl | rfl) | (⟨haF, _⟩ | ⟨haF, _⟩) | ⟨haF, _⟩)
      · exact (Finset.mem_filter.mp (hcyc_tri.symm ▸ Finset.mem_insert_self _ _)).1
      · exact (Finset.mem_filter.mp (hcyc_tri.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).1
      · exact (Finset.mem_filter.mp (hcyc_tri.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).1
      · exact (Finset.mem_sdiff.mp haF).1
      · exact (Finset.mem_sdiff.mp haF).1
      · exact (Finset.mem_sdiff.mp haF).1
    · intro haE
      by_cases hac : a ∈ cycEdges E
      · left; rw [hcyc_tri, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hac; exact hac
      · right
        have haF : a ∈ F := Finset.mem_sdiff.mpr ⟨haE, hac⟩
        induction a using Sym2.ind with
        | _ x y =>
          have hxy : gReach F x y := gReach_of_mem haF
          by_cases hx1 : x ∈ S₁
          · left; left; refine ⟨haF, ?_⟩
            have hy1 : y ∈ S₁ := hS1_eq ▸ (mem_gComp_iff F 0 y).mpr (gReach_trans ((mem_gComp_iff F 0 x).mp (hS1_eq.symm ▸ hx1)) hxy)
            simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hx1, hy1⟩
          · by_cases hx2 : x ∈ S₂
            · left; right; refine ⟨haF, ?_⟩
              have hy2 : y ∈ S₂ := hS2_eq ▸ (mem_gComp_iff F v2 y).mpr (gReach_trans ((mem_gComp_iff F v2 x).mp (hS2_eq.symm ▸ hx2)) hxy)
              simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hx2, hy2⟩
            · right; refine ⟨haF, ?_⟩
              have hx3 : x ∈ S₃ := Finset.mem_compl.mpr (by simp [hx1, hx2])
              have hy3 : y ∈ S₃ := hS3_eq ▸ (mem_gComp_iff F v3 y).mpr (gReach_trans ((mem_gComp_iff F v3 x).mp (hS3_eq.symm ▸ hx3)) hxy)
              simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hx3, hy3⟩

/-- Triangle count: `|{(E, e) ∈ orientedUnicyclic n | (cycEdges E).card = 3}| = tripleCount n`. -/
lemma orientedUnicyclic_tri_card (n : ℕ) :
    ((orientedUnicyclic n).filter fun p => (cycEdges p.1).card = 3).card = tripleCount n := by
  classical
  let validPairs : Finset (Finset (Fin (n + 1)) × Finset (Fin (n + 1))) :=
    Finset.univ.filter fun q =>
      (0 : Fin (n + 1)) ∈ q.1 ∧ Disjoint q.1 q.2 ∧ q.2.Nonempty ∧ (q.1 ∪ q.2)ᶜ.Nonempty
  have hfiber : ∀ q ∈ validPairs,
      (((orientedUnicyclic n).filter fun p => (cycEdges p.1).card = 3).filter fun p => triGetPair p = q).card =
        q.1.card ^ (q.1.card - 1) * q.2.card ^ (q.2.card - 1) * (q.1 ∪ q.2)ᶜ.card ^ ((q.1 ∪ q.2)ᶜ.card - 1) := by
    rintro ⟨S₁, S₂⟩ hq
    simp only [validPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact orientedUnicyclic_tri_fiber n S₁ S₂ hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
  -- Partition the triangle set by triGetPair p ∈ validPairs!
  have hpart : ((orientedUnicyclic n).filter fun p => (cycEdges p.1).card = 3).card =
      ∑ q ∈ validPairs,
        (((orientedUnicyclic n).filter fun p => (cycEdges p.1).card = 3).filter fun p => triGetPair p = q).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext ⟨E, e⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨hO, h3⟩
        refine ⟨triGetPair (E, e), ?_, ⟨hO, h3⟩, rfl⟩
        simp only [orientedUnicyclic, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hO
        rcases hO with ⟨hE_nl, he_cyc, hv1_sub⟩
        obtain ⟨_, hcardCV, _, _, hcomp1⟩ := noLoopUnicyclic_struct hE_nl
        have hnd := (Finset.mem_filter.mp hE_nl).2
        set F := E \ cycEdges E
        rcases Finset.card_eq_one.mp (hcomp1 0) with ⟨v1, hv1_sing⟩
        have hv1_in := Finset.mem_inter.mp (hv1_sing ▸ Finset.mem_singleton_self v1)
        have hv1_e : v1 ∈ e := Sym2.mem_toFinset.mp (hv1_sub (hv1_sing ▸ Finset.mem_singleton_self v1))
        have hex_v2 : ∃ v2, e = s(v1, v2) ∧ v2 ≠ v1 ∧ v2 ∈ cycVerts E := by
          induction e using Sym2.ind with
          | _ a b =>
            have hab : a ≠ b := by simpa [Sym2.isDiag_iff_proj_eq] using hnd _ (Finset.mem_filter.mp he_cyc).1
            rcases Sym2.mem_iff.mp hv1_e with rfl | rfl
            · exact ⟨b, rfl, hab.symm, Finset.mem_biUnion.mpr ⟨_, he_cyc, by simp⟩⟩
            · exact ⟨a, Sym2.eq_swap, hab, Finset.mem_biUnion.mpr ⟨_, he_cyc, by simp⟩⟩
        rcases hex_v2 with ⟨v2, rfl, hv21, hv2_cv⟩
        have hv2_not1 : v2 ∉ gComp F 0 := fun h => hv21 (Finset.mem_singleton.mp (hv1_sing ▸ Finset.mem_inter.mpr ⟨hv2_cv, h⟩))
        have hsdiff : (s(v1, v2) : Sym2 (Fin (n + 1))).toFinset \ gComp F 0 = {v2} := by
          ext x; simp only [Finset.mem_sdiff, Sym2.toFinset_mk_eq, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hnx⟩ <;> [exact absurd hv1_in.2 hnx; rfl]
          · rintro rfl; exact ⟨Or.inr rfl, hv2_not1⟩
        have hne : ((s(v1, v2) : Sym2 (Fin (n + 1))).toFinset \ gComp F 0).Nonempty := by rw [hsdiff]; exact ⟨v2, by simp⟩
        have hch : hne.choose = v2 := Finset.mem_singleton.mp (hsdiff ▸ hne.choose_spec)
        -- Pick v3 ∈ cycVerts E \ {v1, v2}
        have hrest_pos : 0 < (((cycVerts E).erase v1).erase v2).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv21, hv2_cv⟩),
              Finset.card_erase_of_mem hv1_in.1]; omega
        rcases Finset.card_pos.mp hrest_pos with ⟨v3, hv3⟩
        have hv32 : v3 ≠ v2 := (Finset.mem_erase.mp hv3).1
        have hv31 : v3 ≠ v1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv3).2).1
        have hv3_cv : v3 ∈ cycVerts E := (Finset.mem_erase.mp (Finset.mem_erase.mp hv3).2).2
        simp only [validPairs, triGetPair, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [dif_pos hne, hch]
        refine ⟨mem_gComp_self F 0, ?_, ⟨v2, mem_gComp_self F v2⟩, ⟨v3, Finset.mem_compl.mpr ?_⟩⟩
        · refine Finset.disjoint_left.mpr fun x hx1 hx2 => hv2_not1 ?_
          exact (gComp_eq_of_mem hx1) ▸ (gComp_eq_of_mem hx2).symm ▸ mem_gComp_self F v2
        · simp only [Finset.mem_union, not_or]
          refine ⟨fun h => hv31 (Finset.mem_singleton.mp (hv1_sing ▸ Finset.mem_inter.mpr ⟨hv3_cv, h⟩)), fun h => ?_⟩
          rcases Finset.card_eq_one.mp (hcomp1 v2) with ⟨w, hw⟩
          have hw2 : v2 = w := Finset.mem_singleton.mp (hw ▸ Finset.mem_inter.mpr ⟨hv2_cv, mem_gComp_self F v2⟩)
          have hw3 : v3 = w := Finset.mem_singleton.mp (hw ▸ Finset.mem_inter.mpr ⟨hv3_cv, h⟩)
          exact hv32 (hw3.trans hw2.symm)
      · rintro ⟨_, _, h, _⟩; exact h
    · intro q₁ _ q₂ _ hne
      refine Finset.disjoint_left.mpr fun p h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart, Finset.sum_congr rfl hfiber]
  -- Evaluate ∑ q ∈ validPairs, |S₁|^(|S₁|-1) * |S₂|^(|S₂|-1) * |S₃|^(|S₃|-1) = tripleCount n!
  unfold tripleCount
  -- Group validPairs by S₁ (containing 0), then by S₂ (nonempty proper subset of S₁ᶜ)!
  have hsum_pair : ∑ q ∈ validPairs,
      q.1.card ^ (q.1.card - 1) * q.2.card ^ (q.2.card - 1) * (q.1 ∪ q.2)ᶜ.card ^ ((q.1 ∪ q.2)ᶜ.card - 1) =
      ∑ S₁ ∈ (Finset.univ : Finset (Finset (Fin (n + 1)))).filter (fun S => (0 : Fin (n + 1)) ∈ S),
        S₁.card ^ (S₁.card - 1) *
          ∑ S₂ ∈ (Finset.univ : Finset (Finset (Fin (n + 1)))).filter (fun S₂ => Disjoint S₁ S₂ ∧ S₂.Nonempty ∧ (S₁ ∪ S₂)ᶜ.Nonempty),
            S₂.card ^ (S₂.card - 1) * (S₁ ∪ S₂)ᶜ.card ^ ((S₁ ∪ S₂)ᶜ.card - 1) := by
    rw [Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _]
    have heq : validPairs = ((Finset.univ : Finset (Finset (Fin (n + 1)))).filter fun S₁ => (0 : Fin (n + 1)) ∈ S₁).biUnion
        (fun S₁ => ((Finset.univ : Finset (Finset (Fin (n + 1)))).filter fun S₂ => Disjoint S₁ S₂ ∧ S₂.Nonempty ∧ (S₁ ∪ S₂)ᶜ.Nonempty).image (fun S₂ => (S₁, S₂))) := by
      ext ⟨S₁, S₂⟩; simp [validPairs]
    rw [heq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun S₁ _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2), Finset.mul_sum]
    · intro A _ B _ hne
      refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, he⟩
      exact hne (Prod.mk.inj he).1.symm
  rw [hsum_pair]
  -- Evaluate inner sum for each S₁ with S₁.card = j + 1: equals ∑ a ∈ Ico 1 (n - j), C(n - j, a) * a^(a-1) * (n - j - a)^(n - j - a - 1)!
  have hinner : ∀ S₁ : Finset (Fin (n + 1)), (0 : Fin (n + 1)) ∈ S₁ →
      ∑ S₂ ∈ (Finset.univ : Finset (Finset (Fin (n + 1)))).filter (fun S₂ => Disjoint S₁ S₂ ∧ S₂.Nonempty ∧ (S₁ ∪ S₂)ᶜ.Nonempty),
        S₂.card ^ (S₂.card - 1) * (S₁ ∪ S₂)ᶜ.card ^ ((S₁ ∪ S₂)ᶜ.card - 1) =
      ∑ a ∈ Finset.Ico 1 (n + 1 - S₁.card),
        (n + 1 - S₁.card).choose a * a ^ (a - 1) * (n + 1 - S₁.card - a) ^ (n + 1 - S₁.card - a - 1) := by
    intro S₁ h0S1
    set m := n + 1 - S₁.card
    have hC_card : S₁ᶜ.card = m := by rw [Finset.card_compl, Fintype.card_fin]
    have hfilt_eq : ((Finset.univ : Finset (Finset (Fin (n + 1)))).filter fun S₂ => Disjoint S₁ S₂ ∧ S₂.Nonempty ∧ (S₁ ∪ S₂)ᶜ.Nonempty) =
        (S₁ᶜ.powerset).filter fun S₂ => 1 ≤ S₂.card ∧ S₂.card < m := by
      ext S₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
      constructor
      · rintro ⟨hd, hne2, hne3⟩
        have hsub : S₂ ⊆ S₁ᶜ := Finset.subset_compl_iff_disjoint_left.mpr hd
        have hcard3 : (S₁ ∪ S₂)ᶜ.card = m - S₂.card := by
          rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hd]
          have : S₁.card + S₂.card ≤ n + 1 := by
            rw [← Finset.card_union_of_disjoint hd]; simpa using Finset.card_le_univ (S₁ ∪ S₂)
          omega
        have hpos3 : 0 < (S₁ ∪ S₂)ᶜ.card := Finset.card_pos.mpr hne3
        exact ⟨hsub, Finset.card_pos.mpr hne2, by omega⟩
      · rintro ⟨hsub, h1, hlt⟩
        have hd : Disjoint S₁ S₂ := Finset.subset_compl_iff_disjoint_left.mp hsub
        have hcard3 : (S₁ ∪ S₂)ᶜ.card = m - S₂.card := by
          rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hd]
          have : S₁.card + S₂.card ≤ n + 1 := by
            rw [← Finset.card_union_of_disjoint hd]; simpa using Finset.card_le_univ (S₁ ∪ S₂)
          omega
        exact ⟨hd, Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega)⟩
    rw [hfilt_eq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Ico 1 m)]
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_Ico] at ha
      have hconst : ∑ S₂ ∈ ((S₁ᶜ.powerset).filter fun S₂ => 1 ≤ S₂.card ∧ S₂.card < m).filter (fun S₂ => S₂.card = a),
          S₂.card ^ (S₂.card - 1) * (S₁ ∪ S₂)ᶜ.card ^ ((S₁ ∪ S₂)ᶜ.card - 1) =
          (((S₁ᶜ.powerset).filter fun S₂ => 1 ≤ S₂.card ∧ S₂.card < m).filter (fun S₂ => S₂.card = a)).card *
            (a ^ (a - 1) * (m - a) ^ (m - a - 1)) := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun S₂ hS₂ => ?_
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS₂
        have hd : Disjoint S₁ S₂ := Finset.subset_compl_iff_disjoint_left.mp hS₂.1.1
        have hcard3 : (S₁ ∪ S₂)ᶜ.card = m - a := by
          rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hd, hS₂.2]
          have : S₁.card + a ≤ n + 1 := by
            rw [← hS₂.2, ← Finset.card_union_of_disjoint hd]; simpa using Finset.card_le_univ (S₁ ∪ S₂)
          omega
        rw [hS₂.2, hcard3]
      rw [hconst, ← mul_assoc]
      congr 2
      have hpow : (((S₁ᶜ.powerset).filter fun S₂ => 1 ≤ S₂.card ∧ S₂.card < m).filter (fun S₂ => S₂.card = a)) =
          Finset.powersetCard a S₁ᶜ := by
        ext S₂; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨hsub, _⟩, rfl⟩; exact ⟨hsub, rfl⟩
        · rintro ⟨hsub, rfl⟩; exact ⟨⟨hsub, ha.1, ha.2⟩, rfl⟩
      rw [hpow, Finset.card_powersetCard, hC_card]
    · intro S₂ hS₂; simp only [Finset.mem_filter] at hS₂; exact Finset.mem_Ico.mpr hS₂.2
  rw [Finset.sum_congr rfl fun S₁ hS₁ => by rw [hinner S₁ (Finset.mem_filter.mp hS₁).2]]
  -- Group outer sum by j = S₁.card - 1 ∈ range (n + 1)!
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S₁ : Finset (Fin (n + 1)) => S₁.card - 1) (t := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hconst : ∑ S₁ ∈ ((Finset.univ : Finset (Finset (Fin (n + 1)))).filter fun S => (0 : Fin (n + 1)) ∈ S).filter (fun S₁ => S₁.card - 1 = j),
        S₁.card ^ (S₁.card - 1) * ∑ a ∈ Finset.Ico 1 (n + 1 - S₁.card),
          (n + 1 - S₁.card).choose a * a ^ (a - 1) * (n + 1 - S₁.card - a) ^ (n + 1 - S₁.card - a - 1) =
        (((Finset.univ : Finset (Finset (Fin (n + 1)))).filter fun S => (0 : Fin (n + 1)) ∈ S).filter (fun S₁ => S₁.card - 1 = j)).card *
          ((j + 1) ^ j * ∑ a ∈ Finset.Ico 1 (n - j),
            (n - j).choose a * a ^ (a - 1) * (n - j - a) ^ (n - j - a - 1)) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁
      have hpos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨0, hS₁.1⟩
      have hSc : S₁.card = j + 1 := by omega
      rw [hSc, Nat.add_sub_cancel, show n + 1 - (j + 1) = n - j by omega]
    rw [hconst, ← mul_assoc]
    congr 2
    have hcard_S : (((Finset.univ : Finset (Finset (Fin (n + 1)))).filter fun S => (0 : Fin (n + 1)) ∈ S).filter (fun S₁ => S₁.card - 1 = j)).card =
        (Finset.powersetCard j ((Finset.univ : Finset (Fin (n + 1))).erase 0)).card := by
      refine Finset.card_nbij (fun S => S.erase 0) ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hS ⊢
        exact ⟨Finset.erase_subset_erase 0 (Finset.subset_univ S), by rw [Finset.card_erase_of_mem hS.1]; exact hS.2⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        dsimp only at heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
        rw [← Finset.insert_erase hS₁.1, ← Finset.insert_erase hS₂.1, heq]
      · intro T hT
        simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT
        have h0T : (0 : Fin (n + 1)) ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
        refine ⟨insert 0 T, ?_, Finset.erase_insert h0T⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
                   Finset.mem_insert_self, Finset.card_insert_of_notMem h0T, hT.2, Nat.add_sub_cancel]
    rw [hcard_S, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (n + 1))),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  · intro S₁ hS₁
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁
    have hpos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨0, hS₁⟩
    have hle : S₁.card ≤ n + 1 := by simpa using Finset.card_le_univ S₁
    exact Finset.mem_range.mpr (by omega)

/-- For `(E, e) ∈ orientedUnicyclic n`, extract the unique cycle vertex `v₁` in `gComp (E \ cycEdges E) 0`,
    the other cycle edge `e_m` incident to `v₁`, its other endpoint `v_m`, and return `gComp (E \ cycEdges E) v_m`. -/
private noncomputable def longPeelSet {n : ℕ}
    (p : Finset (Sym2 (Fin (n + 1))) × Sym2 (Fin (n + 1))) : Finset (Fin (n + 1)) :=
  open Classical in
  let F := p.1 \ cycEdges p.1
  let I := cycVerts p.1 ∩ gComp F 0
  if h1 : I.Nonempty then
    let v1 := h1.choose
    let O := ((cycEdges p.1).filter fun a => v1 ∈ a).erase p.2
    if h2 : O.Nonempty then
      let em := h2.choose
      let Vm := em.toFinset.erase v1
      if h3 : Vm.Nonempty then gComp F h3.choose else ∅
    else ∅
  else ∅

/-- Fiber cardinality for long cycles (`4 ≤ (cycEdges E).card`) with peeled tree component `A`
    (`A.Nonempty`, `0 ∉ A`, `A.card = k + 1`). -/
private lemma orientedUnicyclic_long_fiber (n k : ℕ) (hk : k < n)
    (A : Finset (Fin (n + 1))) (h0A : (0 : Fin (n + 1)) ∉ A) (hAcard : A.card = k + 1) :
    (((orientedUnicyclic n).filter fun p => 4 ≤ (cycEdges p.1).card).filter fun p => longPeelSet p = A).card =
      (orientedUnicyclic (n - 1 - k)).card * (k + 1) ^ k := by
  classical
  have h0C : (0 : Fin (n + 1)) ∈ Aᶜ := Finset.mem_compl.mpr h0A
  have hCcard : Aᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hAcard]; omega
  have hC_eq : n - 1 - k + 1 = Aᶜ.card := by omega
  let eA : Fin (k + 1) ≃ ↥A := (Fintype.equivFinOfCardEq (by simp [hAcard])).symm
  let eC : Fin (n - 1 - k + 1) ≃ ↥(Aᶜ) := (finCongr hC_eq).trans (equivFinFixingZero h0C)
  have heC0 : (eC 0).val = 0 := by
    have h0 : finCongr hC_eq (0 : Fin (n - 1 - k + 1)) = ⟨0, Finset.card_pos.mpr ⟨0, h0C⟩⟩ := rfl
    simp only [eC, Equiv.trans_apply, h0, equivFinFixingZero_zero]
  have hcf : (k + 1) * (treeSet (k + 1)).card = (k + 1) ^ k := cayley_formula (Nat.succ_pos k)
  rw [← hcf]
  let Dom := orientedUnicyclic (n - 1 - k) ×ˢ ((Finset.univ : Finset (Fin (k + 1))) ×ˢ treeSet (k + 1))
  have hDom_card : Dom.card = (orientedUnicyclic (n - 1 - k)).card * ((k + 1) * (treeSet (k + 1)).card) := by
    simp [Dom]
  rw [← hDom_card]
  -- Helper: given (E', e') ∈ orientedUnicyclic (n - 1 - k), extract (v1', e_prev', u')!
  let getPrev (p' : Finset (Sym2 (Fin (n - 1 - k + 1))) × Sym2 (Fin (n - 1 - k + 1))) :
      Fin (n - 1 - k + 1) × Sym2 (Fin (n - 1 - k + 1)) × Fin (n - 1 - k + 1) :=
    let F' := p'.1 \ cycEdges p'.1
    let I' := cycVerts p'.1 ∩ gComp F' 0
    if h1 : I'.Nonempty then
      let v1' := h1.choose
      let O' := ((cycEdges p'.1).filter fun a => v1' ∈ a).erase p'.2
      if h2 : O'.Nonempty then
        let ep' := h2.choose
        let U' := ep'.toFinset.erase v1'
        if h3 : U'.Nonempty then (v1', ep', h3.choose) else (0, s(0, 0), 0)
      else (0, s(0, 0), 0)
    else (0, s(0, 0), 0)
  have hgetPrev_spec : ∀ p' ∈ orientedUnicyclic (n - 1 - k),
      let r := getPrev p'
      (cycVerts p'.1 ∩ gComp (p'.1 \ cycEdges p'.1) 0 = {r.1}) ∧
      (((cycEdges p'.1).filter fun a => r.1 ∈ a).erase p'.2 = {r.2.1}) ∧
      r.2.1 = s(r.1, r.2.2) ∧ r.2.2 ≠ r.1 ∧ r.2.1 ∈ cycEdges p'.1 ∧ r.2.1 ≠ p'.2 := by
    rintro ⟨E', e'⟩ hp'
    simp only [orientedUnicyclic, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp'
    rcases hp' with ⟨hE'_nl, he'_cyc, hv1'_sub⟩
    obtain ⟨_, _, _, hdeg2', hcomp1'⟩ := noLoopUnicyclic_struct hE'_nl
    have hnd' := (Finset.mem_filter.mp hE'_nl).2
    rcases Finset.card_eq_one.mp (hcomp1' 0) with ⟨v1', hv1'_sing⟩
    have hv1'_mem : v1' ∈ cycVerts E' := (Finset.mem_inter.mp (hv1'_sing ▸ Finset.mem_singleton_self v1')).1
    have hv1'_e' : v1' ∈ e' := Sym2.mem_toFinset.mp (hv1'_sub (hv1'_sing ▸ Finset.mem_singleton_self v1'))
    have hO_card : (((cycEdges E').filter fun a => v1' ∈ a).erase e').card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he'_cyc, hv1'_e'⟩), hdeg2' v1' hv1'_mem]
    rcases Finset.card_eq_one.mp hO_card with ⟨ep', hep'_sing⟩
    have hep'_mem := Finset.mem_erase.mp (hep'_sing ▸ Finset.mem_singleton_self ep')
    have hep'_cyc : ep' ∈ cycEdges E' := (Finset.mem_filter.mp hep'_mem.2).1
    have hv1'_ep' : v1' ∈ ep' := (Finset.mem_filter.mp hep'_mem.2).2
    have hex_u' : ∃ u', ep' = s(v1', u') ∧ u' ≠ v1' := by
      induction ep' using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.isDiag_iff_proj_eq] using hnd' _ (Finset.mem_filter.mp hep'_cyc).1
        rcases Sym2.mem_iff.mp hv1'_ep' with rfl | rfl
        · exact ⟨b, rfl, hab.symm⟩
        · exact ⟨a, Sym2.eq_swap, hab⟩
    rcases hex_u' with ⟨u', hep'_eq, hu'v1'⟩
    have hU'_eq : ep'.toFinset.erase v1' = {u'} := by
      rw [hep'_eq, Sym2.toFinset_mk_eq]
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl⟩ <;> [exact absurd rfl hne; rfl]
      · rintro rfl; exact ⟨hu'v1', Or.inr rfl⟩
    have h1_ne : (cycVerts E' ∩ gComp (E' \ cycEdges E') 0).Nonempty := by rw [hv1'_sing]; exact ⟨v1', by simp⟩
    have h1_ch : h1_ne.choose = v1' := Finset.mem_singleton.mp (hv1'_sing ▸ h1_ne.choose_spec)
    have h2_ne : (((cycEdges E').filter fun a => v1' ∈ a).erase e').Nonempty := by rw [hep'_sing]; exact ⟨ep', by simp⟩
    have h2_ch : h2_ne.choose = ep' := Finset.mem_singleton.mp (hep'_sing ▸ h2_ne.choose_spec)
    have h3_ne : (ep'.toFinset.erase v1').Nonempty := by rw [hU'_eq]; exact ⟨u', by simp⟩
    have h3_ch : h3_ne.choose = u' := Finset.mem_singleton.mp (hU'_eq ▸ h3_ne.choose_spec)
    have hres : getPrev (E', e') = (v1', ep', u') := by
      dsimp only [getPrev]
      rw [dif_pos h1_ne]
      simp only [h1_ch, dif_pos h2_ne, h2_ch, dif_pos h3_ne, h3_ch]
    rw [hres]
    exact ⟨hv1'_sing, hep'_sing, hep'_eq, hu'v1', hep'_cyc, hep'_mem.1⟩
  symm
  refine Finset.card_nbij
    (fun x : (Finset (Sym2 (Fin (n - 1 - k + 1))) × Sym2 (Fin (n - 1 - k + 1))) ×
             (Fin (k + 1) × Finset (Sym2 (Fin (k + 1)))) =>
      let gp := getPrev x.1
      let v1 := (eC gp.1).val
      let u := (eC gp.2.2).val
      let vm := (eA x.2.1).val
      let E := insert s(v1, vm) (insert s(vm, u) (liftEdges eC (x.1.1.erase gp.2.1) ∪ liftEdges eA x.2.2))
      (E, Sym2.map (fun i => (eC i).val) x.1.2)) ?_ ?_ ?_
  · -- Maps into fiber!
    rintro ⟨⟨E', e'⟩, ⟨r, TA⟩⟩ hx
    simp only [Dom, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨hO', hTA⟩
    have hgp := hgetPrev_spec (E', e') hO'
    let v1' := (getPrev (E', e')).1
    let ep' := (getPrev (E', e')).2.1
    let u' := (getPrev (E', e')).2.2
    rcases hgp with ⟨hv1'_sing, hep'_sing, hep'_eq, hu'v1', hep'_cyc, hep'_ne_e'⟩
    simp only [orientedUnicyclic, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hO'
    rcases hO' with ⟨hE'_nl, he'_cyc, hv1'_sub⟩
    obtain ⟨hcycS', hcardCV', hge3', _, hcomp1'⟩ := noLoopUnicyclic_struct hE'_nl
    have hUc' := (mem_unicyclicSet_iff (Nat.succ_pos _) E').mp (Finset.mem_filter.mp hE'_nl).1
    have hnd' := (Finset.mem_filter.mp hE'_nl).2
    set v1 := (eC v1').val; set u := (eC u').val; set vm := (eA r).val
    have hv1u : v1 ≠ u := fun h => hu'v1' (eC.injective (Subtype.ext h.symm))
    have hv1m : v1 ≠ vm := fun h => Finset.mem_compl.mp (eC v1').2 (by change v1 ∈ A; rw [h]; exact (eA r).2)
    have hmu : vm ≠ u := fun h => Finset.mem_compl.mp (eC u').2 (by change u ∈ A; rw [← h]; exact (eA r).2)
    have hne_1m_mu : s(v1, vm) ≠ s(vm, u) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hv1m h1
      · exact hv1u h1
    set Base := liftEdges eC (E'.erase ep') ∪ liftEdges eA TA
    set E := insert s(v1, vm) (insert s(vm, u) Base)
    have hdisj_CA : Disjoint (liftEdges eC (E'.erase ep')) (liftEdges eA TA) := by
      refine Finset.disjoint_left.mpr fun a h1 h2 => ?_
      induction a using Sym2.ind with
      | _ x y =>
        exact Finset.mem_compl.mp
          (liftEdges_subset_verts eC _ _ h1 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)))
          (liftEdges_subset_verts eA _ _ h2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)))
    have hnot_1m : s(v1, vm) ∉ Base := fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact Finset.mem_compl.mp (liftEdges_subset_verts eC _ _ h1 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))) (eA r).2
      · exact Finset.mem_compl.mp (eC v1').2 (liftEdges_subset_verts eA _ _ h2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)))
    have hnot_mu : s(vm, u) ∉ Base := fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact Finset.mem_compl.mp (liftEdges_subset_verts eC _ _ h1 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))) (eA r).2
      · exact Finset.mem_compl.mp (eC u').2 (liftEdges_subset_verts eA _ _ h2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)))
    have hE_card : E.card = n + 1 := by
      have hTA_c := ((mem_treeSet_iff_card (Nat.succ_pos k) TA).mp hTA).2
      have hep'_E' : ep' ∈ E' := (Finset.mem_filter.mp hep'_cyc).1
      rw [Finset.card_insert_of_notMem (by simp [hne_1m_mu, hnot_1m]),
          Finset.card_insert_of_notMem hnot_mu, Finset.card_union_of_disjoint hdisj_CA]
      simp only [liftEdges, Finset.card_map, Finset.card_erase_of_mem hep'_E', hUc'.2]
      omega
    have hE_nd : ∀ a ∈ E, ¬ a.IsDiag := by
      intro a ha
      simp only [E, Base, Finset.mem_insert, Finset.mem_union] at ha
      rcases ha with rfl | rfl | h1 | h2
      · simpa [Sym2.isDiag_iff_proj_eq] using hv1m
      · simpa [Sym2.isDiag_iff_proj_eq] using hmu
      · rcases Finset.mem_map.mp h1 with ⟨b, hb, rfl⟩
        have hnd := hnd' b (Finset.mem_erase.mp hb).2
        induction b using Sym2.ind with
        | _ i j => simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.isDiag_iff_proj_eq] at hnd ⊢; exact fun h => hnd (eC.injective (Subtype.ext h))
      · rcases Finset.mem_map.mp h2 with ⟨b, hb, rfl⟩
        have hTAf := (mem_forestSet_iff TA).mp (Finset.mem_filter.mp hTA).1
        have hnd := hTAf.1 b hb
        induction b using Sym2.ind with
        | _ i j => simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.isDiag_iff_proj_eq] at hnd ⊢; exact fun h => hnd (eA.injective (Subtype.ext h))
    -- Connectivity of E.erase a for every a in the new cycle C_new!
    set C_new : Finset (Sym2 (Fin (n + 1))) :=
      insert s(v1, vm) (insert s(vm, u) (liftEdges eC ((cycEdges E').erase ep')))
    have hconn_er_1m : isConn (E.erase s(v1, vm)) := by
      have hconn_C : isConn (E'.erase ep') := (Finset.mem_filter.mp hep'_cyc).2
      have hsub1 : liftEdges eC (E'.erase ep') ⊆ E.erase s(v1, vm) := fun a ha =>
        Finset.mem_erase.mpr ⟨fun h => hnot_1m (h ▸ Finset.mem_union_left _ ha),
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ ha))⟩
      have hsub2 : liftEdges eA TA ⊆ E.erase s(v1, vm) := fun a ha =>
        Finset.mem_erase.mpr ⟨fun h => hnot_1m (h ▸ Finset.mem_union_right _ ha),
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ ha))⟩
      have hmu_in : s(vm, u) ∈ E.erase s(v1, vm) :=
        Finset.mem_erase.mpr ⟨hne_1m_mu.symm, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      have hto_u : ∀ x : Fin (n + 1), gReach (E.erase s(v1, vm)) x u := by
        intro x
        by_cases hxA : x ∈ A
        · have hr := (gReach_liftEdges_iff eA TA (eA.symm ⟨x, hxA⟩) r).mpr ((Finset.mem_filter.mp hTA).2 _ _)
          simp only [Equiv.apply_symm_apply] at hr
          exact gReach_trans (gReach_mono hsub2 hr) (gReach_of_mem hmu_in)
        · have hxC : x ∈ Aᶜ := Finset.mem_compl.mpr hxA
          have hr := (gReach_liftEdges_iff eC (E'.erase ep') (eC.symm ⟨x, hxC⟩) u').mpr (hconn_C _ _)
          simp only [Equiv.apply_symm_apply] at hr
          exact gReach_mono hsub1 hr
      intro x y; exact gReach_trans (hto_u x) (gReach_symm (hto_u y))
    have hE_conn : isConn E := fun x y => gReach_mono (Finset.erase_subset _ _) (hconn_er_1m x y)
    have hE_nl : E ∈ noLoopUnicyclic (n + 1) :=
      Finset.mem_filter.mpr ⟨(mem_unicyclicSet_iff (Nat.succ_pos n) E).mpr ⟨hE_conn, hE_card⟩, hE_nd⟩
    -- Prove cycEdges E = C_new using cycEdges_eq_of_tight on S_new = insert vm ((cycVerts E').map eC)!
    set S_new : Finset (Fin (n + 1)) :=
      insert vm ((cycVerts E').map ⟨fun i => (eC i).val, fun _ _ h => eC.injective (Subtype.ext h)⟩)
    have hvm_not : vm ∉ (cycVerts E').map ⟨fun i => (eC i).val, fun _ _ h => eC.injective (Subtype.ext h)⟩ := by
      intro h; rcases Finset.mem_map.mp h with ⟨i, _, hi⟩
      change (eC i).val = vm at hi
      exact Finset.mem_compl.mp (eC i).2 (by change (eC i).val ∈ A; rw [hi]; exact (eA r).2)
    have hS_new_card : S_new.card = (cycVerts E').card + 1 := by
      simp [S_new, Finset.card_insert_of_notMem hvm_not]
    have hE_Snew : E.filter (fun a => a.toFinset ⊆ S_new) = C_new := by
      ext a; simp only [Finset.mem_filter, C_new, E, Base, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | rfl | h1 | h2, hasub⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · right; right
          rcases Finset.mem_map.mp h1 with ⟨b, hb, rfl⟩
          refine Finset.mem_map.mpr ⟨b, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1, ?_⟩, rfl⟩
          rw [hcycS', Finset.mem_filter]
          refine ⟨(Finset.mem_erase.mp hb).2, fun i hi => ?_⟩
          have hiS : (eC i).val ∈ S_new := hasub (Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨i, Sym2.mem_toFinset.mp hi, rfl⟩))
          simp only [S_new, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hiS
          rcases hiS with hvm_eq | ⟨j, hj, hjeq⟩
          · exact absurd (by change (eC i).val ∈ A; rw [hvm_eq]; exact (eA r).2) (Finset.mem_compl.mp (eC i).2)
          · exact (eC.injective (Subtype.ext hjeq)) ▸ hj
        · exfalso
          -- Any edge in liftEdges eA TA has both endpoints in A ∩ S_new = {vm}, contradicting loopless!
          induction a using Sym2.ind with
          | _ x y =>
            have hxA := liftEdges_subset_verts eA TA _ h2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y))
            have hyA := liftEdges_subset_verts eA TA _ h2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x y))
            have hxS : x ∈ S_new := hasub (by simp)
            have hyS : y ∈ S_new := hasub (by simp)
            simp only [S_new, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hxS hyS
            have hxm : x = vm := hxS.resolve_right (by rintro ⟨i, _, rfl⟩; exact Finset.mem_compl.mp (eC i).2 hxA)
            have hym : y = vm := hyS.resolve_right (by rintro ⟨i, _, rfl⟩; exact Finset.mem_compl.mp (eC i).2 hyA)
            exact hE_nd _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ h2)))
              (by simp [Sym2.isDiag_iff_proj_eq, hxm, hym])
      · rintro (rfl | rfl | h1)
        · refine ⟨Or.inl rfl, ?_⟩
          have hv1_cv : v1' ∈ cycVerts E' := (Finset.mem_inter.mp (hv1'_sing ▸ Finset.mem_singleton_self v1')).1
          rw [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨v1', hv1_cv, rfl⟩), Finset.mem_insert_self _ _⟩
        · refine ⟨Or.inr (Or.inl rfl), ?_⟩
          have hu'_cv : u' ∈ cycVerts E' := Finset.mem_biUnion.mpr ⟨ep', hep'_cyc, by dsimp only [ep']; rw [hep'_eq]; exact Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)⟩
          rw [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u', hu'_cv, rfl⟩)⟩
        · rcases Finset.mem_map.mp h1 with ⟨b, hb, rfl⟩
          have hb_er := Finset.mem_erase.mp hb
          refine ⟨Or.inr (Or.inr (Or.inl (Finset.mem_map.mpr ⟨b, Finset.mem_erase.mpr ⟨hb_er.1, (Finset.mem_filter.mp hb_er.2).1⟩, rfl⟩))), ?_⟩
          intro x hx; rw [Sym2.mem_toFinset] at hx
          rcases Sym2.mem_map.mp hx with ⟨i, hi, rfl⟩
          exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, Finset.mem_biUnion.mpr ⟨b, hb_er.2, Sym2.mem_toFinset.mpr hi⟩, rfl⟩)
    have hC_new_card : C_new.card = S_new.card := by
      have h1 : s(v1, vm) ∉ liftEdges eC ((cycEdges E').erase ep') := fun h =>
        hnot_1m (Finset.mem_union_left _ (by
          rcases Finset.mem_map.mp h with ⟨b, hb, hbe⟩
          exact Finset.mem_map.mpr ⟨b, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1, (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).1⟩, hbe⟩))
      have h2 : s(vm, u) ∉ liftEdges eC ((cycEdges E').erase ep') := fun h =>
        hnot_mu (Finset.mem_union_left _ (by
          rcases Finset.mem_map.mp h with ⟨b, hb, hbe⟩
          exact Finset.mem_map.mpr ⟨b, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1, (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).1⟩, hbe⟩))
      rw [Finset.card_insert_of_notMem (by simp [hne_1m_mu, h1]), Finset.card_insert_of_notMem h2]
      have her : ((cycEdges E').erase ep').card = (cycEdges E').card - 1 := Finset.card_erase_of_mem hep'_cyc
      simp only [liftEdges, Finset.card_map, her, hS_new_card]
      have := hcardCV'; have := hge3'; omega
    have hconn_all : ∀ a ∈ C_new, isConn (E.erase a) := by
      intro a ha
      simp only [C_new, Finset.mem_insert] at ha
      rcases ha with rfl | rfl | haC
      · exact hconn_er_1m
      · -- E.erase s(vm, u) is connected (symmetric to hconn_er_1m!)
        have hconn_C : isConn (E'.erase ep') := (Finset.mem_filter.mp hep'_cyc).2
        have hsub1 : liftEdges eC (E'.erase ep') ⊆ E.erase s(vm, u) := fun b hb =>
          Finset.mem_erase.mpr ⟨fun h => hnot_mu (h ▸ Finset.mem_union_left _ hb),
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hb))⟩
        have hsub2 : liftEdges eA TA ⊆ E.erase s(vm, u) := fun b hb =>
          Finset.mem_erase.mpr ⟨fun h => hnot_mu (h ▸ Finset.mem_union_right _ hb),
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hb))⟩
        have h1m_in : s(v1, vm) ∈ E.erase s(vm, u) :=
          Finset.mem_erase.mpr ⟨hne_1m_mu, Finset.mem_insert_self _ _⟩
        have hto_v1 : ∀ x : Fin (n + 1), gReach (E.erase s(vm, u)) x v1 := by
          intro x
          by_cases hxA : x ∈ A
          · have hr := (gReach_liftEdges_iff eA TA (eA.symm ⟨x, hxA⟩) r).mpr ((Finset.mem_filter.mp hTA).2 _ _)
            simp only [Equiv.apply_symm_apply] at hr
            exact gReach_trans (gReach_mono hsub2 hr) (gReach_symm (gReach_of_mem h1m_in))
          · have hxC : x ∈ Aᶜ := Finset.mem_compl.mpr hxA
            have hr := (gReach_liftEdges_iff eC (E'.erase ep') (eC.symm ⟨x, hxC⟩) v1').mpr (hconn_C _ _)
            simp only [Equiv.apply_symm_apply] at hr
            exact gReach_mono hsub1 hr
        intro x y; exact gReach_trans (hto_v1 x) (gReach_symm (hto_v1 y))
      · -- a = lift b with b ∈ (cycEdges E').erase ep': E'.erase b is connected, and ep' is replaced by v1 - vm - u!
        rcases Finset.mem_map.mp haC with ⟨b, hb, rfl⟩
        have hb_er := Finset.mem_erase.mp hb
        have hconn_b : isConn (E'.erase b) := (Finset.mem_filter.mp hb_er.2).2
        have ha_not_1m : Sym2.map (fun i => (eC i).val) b ≠ s(v1, vm) := fun h =>
          hnot_1m (h ▸ Finset.mem_union_left _ (Finset.mem_map.mpr ⟨b, Finset.mem_erase.mpr ⟨hb_er.1, (Finset.mem_filter.mp hb_er.2).1⟩, rfl⟩))
        have ha_not_mu : Sym2.map (fun i => (eC i).val) b ≠ s(vm, u) := fun h =>
          hnot_mu (h ▸ Finset.mem_union_left _ (Finset.mem_map.mpr ⟨b, Finset.mem_erase.mpr ⟨hb_er.1, (Finset.mem_filter.mp hb_er.2).1⟩, rfl⟩))
        have h1m_in : s(v1, vm) ∈ E.erase (Sym2.map (fun i => (eC i).val) b) :=
          Finset.mem_erase.mpr ⟨ha_not_1m.symm, Finset.mem_insert_self _ _⟩
        have hmu_in : s(vm, u) ∈ E.erase (Sym2.map (fun i => (eC i).val) b) :=
          Finset.mem_erase.mpr ⟨ha_not_mu.symm, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
        have hv1u_reach : gReach (E.erase (Sym2.map (fun i => (eC i).val) b)) v1 u :=
          gReach_trans (gReach_of_mem h1m_in) (gReach_of_mem hmu_in)
        have hsubA : liftEdges eA TA ⊆ E.erase (Sym2.map (fun i => (eC i).val) b) := fun c hc =>
          Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdisj_CA
            (by rw [h]; exact Finset.mem_map.mpr ⟨b, Finset.mem_erase.mpr ⟨hb_er.1, (Finset.mem_filter.mp hb_er.2).1⟩, rfl⟩) hc,
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hc))⟩
        have hreach_C : ∀ i j : Fin (n - 1 - k + 1), gReach (E.erase (Sym2.map (fun t => (eC t).val) b)) (eC i).val (eC j).val := by
          intro i j
          have hr := hconn_b i j
          induction hr with
          | refl => exact gReach_refl _ _
          | @tail x y _ hstep ih =>
            by_cases hxy : s(x, y) = ep'
            · dsimp only [ep'] at hxy; rw [hep'_eq, Sym2.eq_iff] at hxy
              rcases hxy with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
              · rw [hx1] at ih; rw [hy1]; exact gReach_trans ih hv1u_reach
              · rw [hx1] at ih; rw [hy1]; exact gReach_trans ih (gReach_symm hv1u_reach)
            · have hmem : s((eC x).val, (eC y).val) ∈ E.erase (Sym2.map (fun t => (eC t).val) b) := by
                refine Finset.mem_erase.mpr ⟨?_, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_))⟩
                · intro heq
                  have hinj := Sym2.map.injective (f := fun t => (eC t).val) (fun _ _ h => eC.injective (Subtype.ext h))
                  have : s(x, y) = b := hinj (by simpa [Sym2.map_mk] using heq)
                  exact (Finset.mem_erase.mp hstep).1 this
                · exact Finset.mem_map.mpr ⟨s(x, y), Finset.mem_erase.mpr ⟨hxy, (Finset.mem_erase.mp hstep).2⟩, by simp [Sym2.map_mk]⟩
              exact gReach_trans ih (gReach_of_mem hmem)
        have hto_v1 : ∀ x : Fin (n + 1), gReach (E.erase (Sym2.map (fun t => (eC t).val) b)) x v1 := by
          intro x
          by_cases hxA : x ∈ A
          · have hr := (gReach_liftEdges_iff eA TA (eA.symm ⟨x, hxA⟩) r).mpr ((Finset.mem_filter.mp hTA).2 _ _)
            simp only [Equiv.apply_symm_apply] at hr
            exact gReach_trans (gReach_mono hsubA hr) (gReach_symm (gReach_of_mem h1m_in))
          · have hxC : x ∈ Aᶜ := Finset.mem_compl.mpr hxA
            have hr := hreach_C (eC.symm ⟨x, hxC⟩) v1'
            simpa using hr
        intro x y; exact gReach_trans (hto_v1 x) (gReach_symm (hto_v1 y))
    have hcyc_eq : cycEdges E = C_new := by
      have := cycEdges_eq_of_tight hE_nl S_new ⟨vm, Finset.mem_insert_self _ _⟩ (by rw [hE_Snew, hC_new_card])
        (by rw [hE_Snew]; exact hconn_all)
      rwa [hE_Snew] at this
    -- Now E \ cycEdges E = liftEdges eC (E' \ cycEdges E') ∪ liftEdges eA TA!
    have hF_eq : E \ cycEdges E = liftEdges eC (E' \ cycEdges E') ∪ liftEdges eA TA := by
      rw [hcyc_eq]
      ext a; simp only [E, Base, C_new, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | rfl | h1 | h2, hnot⟩
        · exact absurd (Or.inl rfl) hnot
        · exact absurd (Or.inr (Or.inl rfl)) hnot
        · left; rcases Finset.mem_map.mp h1 with ⟨b, hb, rfl⟩
          have hb_er := Finset.mem_erase.mp hb
          refine Finset.mem_map.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hb_er.2, fun hbc => hnot (Or.inr (Or.inr ?_))⟩, rfl⟩
          exact Finset.mem_map.mpr ⟨b, Finset.mem_erase.mpr ⟨hb_er.1, hbc⟩, rfl⟩
        · exact Or.inr h2
      · rintro (h1 | h2)
        · rcases Finset.mem_map.mp h1 with ⟨b, hb, rfl⟩
          have hb_sd := Finset.mem_sdiff.mp hb
          have hb_ne : b ≠ ep' := fun h => hb_sd.2 (h ▸ hep'_cyc)
          have hmem : Sym2.map (fun i => (eC i).val) b ∈ liftEdges eC (E'.erase ep') :=
            Finset.mem_map.mpr ⟨b, Finset.mem_erase.mpr ⟨hb_ne, hb_sd.1⟩, rfl⟩
          refine ⟨Or.inr (Or.inr (Or.inl hmem)), ?_⟩
          rintro (h1m | hmu | h3)
          · exact hnot_1m (h1m ▸ Finset.mem_union_left _ hmem)
          · exact hnot_mu (hmu ▸ Finset.mem_union_left _ hmem)
          · rcases Finset.mem_map.mp h3 with ⟨c, hc, hce⟩
            have hinj := Sym2.map.injective (f := fun i => (eC i).val) (fun _ _ h => eC.injective (Subtype.ext h))
            exact hb_sd.2 ((hinj hce) ▸ (Finset.mem_erase.mp hc).2)
        · refine ⟨Or.inr (Or.inr (Or.inr h2)), ?_⟩
          rintro (h1m | hmu | h3)
          · exact hnot_1m (h1m ▸ Finset.mem_union_right _ h2)
          · exact hnot_mu (hmu ▸ Finset.mem_union_right _ h2)
          · exact Finset.disjoint_left.mp hdisj_CA
              (Finset.map_subset_map.mpr (Finset.erase_subset_erase ep' (Finset.filter_subset _ _)) h3) h2
    -- Components of E \ cycEdges E: gComp (E \ cycEdges E) vm = A, and cycVerts E ∩ gComp (E \ cycEdges E) 0 = {v1}!
    have hcomp_vm : gComp (E \ cycEdges E) vm = A := by
      rw [hF_eq]; ext x; simp only [mem_gComp_iff]
      constructor
      · intro hr
        have hstay : ∀ y z, gReach (liftEdges eC (E' \ cycEdges E') ∪ liftEdges eA TA) y z → y ∈ A → z ∈ A := by
          intro y z hyz; induction hyz with
          | refl => exact id
          | @tail p q _ hs ih =>
            intro hyA; have hpA := ih hyA
            rcases Finset.mem_union.mp hs with h1 | h2
            · exact absurd hpA (Finset.mem_compl.mp (liftEdges_subset_verts eC _ _ h1 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))))
            · exact liftEdges_subset_verts eA _ _ h2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))
        exact hstay vm x hr (eA r).2
      · intro hxA
        have hr := (gReach_liftEdges_iff eA TA r (eA.symm ⟨x, hxA⟩)).mpr ((Finset.mem_filter.mp hTA).2 _ _)
        simp only [Equiv.apply_symm_apply] at hr
        exact gReach_mono Finset.subset_union_right hr
    have hcomp_0_inter : cycVerts E ∩ gComp (E \ cycEdges E) 0 = {v1} := by
      obtain ⟨_, _, _, _, hcomp1⟩ := noLoopUnicyclic_struct hE_nl
      rcases Finset.card_eq_one.mp (hcomp1 0) with ⟨w, hw⟩
      have hv1_cv : v1 ∈ cycVerts E := Finset.mem_biUnion.mpr ⟨s(v1, vm), by rw [hcyc_eq]; exact Finset.mem_insert_self _ _, by simp⟩
      have hv1_0 : v1 ∈ gComp (E \ cycEdges E) 0 := by
        rw [hF_eq, mem_gComp_iff]
        have hr' : gReach (E' \ cycEdges E') 0 v1' :=
          (mem_gComp_iff _ 0 v1').mp (Finset.mem_inter.mp (hv1'_sing ▸ Finset.mem_singleton_self v1')).2
        have hr := (gReach_liftEdges_iff eC (E' \ cycEdges E') 0 v1').mpr hr'
        rw [heC0] at hr
        exact gReach_mono Finset.subset_union_left hr
      have hv1_w : v1 ∈ ({w} : Finset (Fin (n + 1))) := by rw [← hw]; exact Finset.mem_inter.mpr ⟨hv1_cv, hv1_0⟩
      rw [← Finset.mem_singleton.mp hv1_w] at hw; exact hw
    -- And the other cycle edge at v1 besides Sym2.map eC e' is s(v1, vm)!
    have he_in_cyc : Sym2.map (fun i => (eC i).val) e' ∈ cycEdges E := by
      rw [hcyc_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨e', Finset.mem_erase.mpr ⟨hep'_ne_e'.symm, he'_cyc⟩, rfl⟩))
    have hother_v1 : ((cycEdges E).filter fun a => v1 ∈ a).erase (Sym2.map (fun i => (eC i).val) e') = {s(v1, vm)} := by
      obtain ⟨_, _, _, hdeg2, _⟩ := noLoopUnicyclic_struct hE_nl
      have hv1_cv : v1 ∈ cycVerts E := (Finset.mem_inter.mp (hcomp_0_inter ▸ Finset.mem_singleton_self v1)).1
      have hv1'_e' : v1' ∈ e' := Sym2.mem_toFinset.mp (hv1'_sub (hv1'_sing ▸ Finset.mem_singleton_self v1'))
      have hv1_e : v1 ∈ Sym2.map (fun i => (eC i).val) e' := Sym2.mem_map.mpr ⟨v1', hv1'_e', rfl⟩
      have hcard1 : (((cycEdges E).filter fun a => v1 ∈ a).erase (Sym2.map (fun i => (eC i).val) e')).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he_in_cyc, hv1_e⟩), hdeg2 v1 hv1_cv]
      rcases Finset.card_eq_one.mp hcard1 with ⟨a0, ha0⟩
      have h1m_mem : s(v1, vm) ∈ ((cycEdges E).filter fun a => v1 ∈ a).erase (Sym2.map (fun i => (eC i).val) e') := by
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨by rw [hcyc_eq]; exact Finset.mem_insert_self _ _, by simp⟩⟩
        intro heq
        exact hnot_1m (heq ▸ Finset.mem_union_left _ (Finset.mem_map.mpr ⟨e', Finset.mem_erase.mpr ⟨hep'_ne_e'.symm, (Finset.mem_filter.mp he'_cyc).1⟩, rfl⟩))
      rw [ha0, Finset.mem_singleton] at h1m_mem
      rw [ha0, h1m_mem]
    have hpeel : longPeelSet (E, Sym2.map (fun i => (eC i).val) e') = A := by
      dsimp only [longPeelSet]
      have h1_ne : (cycVerts E ∩ gComp (E \ cycEdges E) 0).Nonempty := by rw [hcomp_0_inter]; exact ⟨v1, by simp⟩
      have h1_ch : h1_ne.choose = v1 := Finset.mem_singleton.mp (hcomp_0_inter ▸ h1_ne.choose_spec)
      have h2_ne : (((cycEdges E).filter fun a => v1 ∈ a).erase (Sym2.map (fun i => (eC i).val) e')).Nonempty := by
        rw [hother_v1]; exact ⟨s(v1, vm), by simp⟩
      have h2_ch : h2_ne.choose = s(v1, vm) := Finset.mem_singleton.mp (hother_v1 ▸ h2_ne.choose_spec)
      have h3_eq : (s(v1, vm) : Sym2 (Fin (n + 1))).toFinset.erase v1 = {vm} := by
        ext x; simp only [Finset.mem_erase, Sym2.toFinset_mk_eq, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl⟩ <;> [exact absurd rfl hne; rfl]
        · rintro rfl; exact ⟨hv1m.symm, Or.inr rfl⟩
      have h3_ne : ((s(v1, vm) : Sym2 (Fin (n + 1))).toFinset.erase v1).Nonempty := by rw [h3_eq]; exact ⟨vm, by simp⟩
      have h3_ch : h3_ne.choose = vm := Finset.mem_singleton.mp (h3_eq ▸ h3_ne.choose_spec)
      rw [dif_pos h1_ne]
      simp only [h1_ch, dif_pos h2_ne, h2_ch, dif_pos h3_ne, h3_ch, hcomp_vm]
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨?_, by rw [hcyc_eq, hC_new_card, hS_new_card]; omega⟩, hpeel⟩
    rw [orientedUnicyclic, Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨hE_nl, Finset.mem_univ _⟩, he_in_cyc, ?_⟩
    rw [hcomp_0_inter, Finset.singleton_subset_iff, Sym2.mem_toFinset]
    exact Sym2.mem_map.mpr ⟨v1', Sym2.mem_toFinset.mp (hv1'_sub (hv1'_sing ▸ Finset.mem_singleton_self v1')), rfl⟩
  · -- Injective!
    rintro ⟨⟨E1', e1'⟩, ⟨r1, TA1⟩⟩ h1 ⟨⟨E2', e2'⟩, ⟨r2, TA2⟩⟩ h2 heq
    dsimp only at heq
    rcases Prod.mk.inj heq with ⟨hE_eq, he_eq⟩
    simp only [Dom, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
    have hinjC : Function.Injective (Sym2.map (fun i : Fin (n - 1 - k + 1) => (eC i).val)) :=
      Sym2.map.injective (fun _ _ h => eC.injective (Subtype.ext h))
    have he'_eq : e1' = e2' := hinjC he_eq
    subst he'_eq
    have hgp1 := hgetPrev_spec (E1', e1') h1.1
    have hgp2 := hgetPrev_spec (E2', e1') h2.1
    let v1' := (getPrev (E1', e1')).1; let ep1' := (getPrev (E1', e1')).2.1; let u1' := (getPrev (E1', e1')).2.2
    let v2' := (getPrev (E2', e1')).1; let ep2' := (getPrev (E2', e1')).2.1; let u2' := (getPrev (E2', e1')).2.2
    -- Crossing edges between A and Aᶜ are {s(v1, vm1), s(vm1, u1)} = {s(v2, vm2), s(vm2, u2)}!
    have hcross : ∀ (v' u' : Fin (n - 1 - k + 1)) (r : Fin (k + 1))
        (EC : Finset (Sym2 (Fin (n - 1 - k + 1)))) (EA : Finset (Sym2 (Fin (k + 1)))),
        (insert s((eC v').val, (eA r).val) (insert s((eA r).val, (eC u').val) (liftEdges eC EC ∪ liftEdges eA EA))).filter
          (fun a => ¬ a.toFinset ⊆ A ∧ ¬ a.toFinset ⊆ Aᶜ) =
        {s((eC v').val, (eA r).val), s((eA r).val, (eC u').val)} := by
      intro v' u' r EC EA
      ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | hC | hA, hnA, hnC⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd (liftEdges_subset_verts eC EC a hC) hnC
        · exact absurd (liftEdges_subset_verts eA EA a hA) hnA
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl,
            fun h => Finset.mem_compl.mp (eC v').2 (h (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))),
            fun h => Finset.mem_compl.mp (h (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))) (eA r).2⟩
        · exact ⟨Or.inr (Or.inl rfl),
            fun h => Finset.mem_compl.mp (eC u').2 (h (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))),
            fun h => Finset.mem_compl.mp (h (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))) (eA r).2⟩
    have hpair_eq : ({s((eC v1').val, (eA r1).val), s((eA r1).val, (eC u1').val)} : Finset (Sym2 (Fin (n + 1)))) =
        {s((eC v2').val, (eA r2).val), s((eA r2).val, (eC u2').val)} := by
      rw [← hcross v1' u1' r1 (E1'.erase ep1') TA1, ← hcross v2' u2' r2 (E2'.erase ep2') TA2]
      exact congrArg (fun G => G.filter fun a => ¬ a.toFinset ⊆ A ∧ ¬ a.toFinset ⊆ Aᶜ) hE_eq
    have hmem_1 : s((eC v1').val, (eA r1).val) ∈ ({s((eC v2').val, (eA r2).val), s((eA r2).val, (eC u2').val)} : Finset (Sym2 (Fin (n + 1)))) :=
      hpair_eq ▸ Finset.mem_insert_self _ _
    have hmem_2 : s((eA r1).val, (eC u1').val) ∈ ({s((eC v2').val, (eA r2).val), s((eA r2).val, (eC u2').val)} : Finset (Sym2 (Fin (n + 1)))) :=
      hpair_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_1 hmem_2
    have hr_eq : r1 = r2 := by
      rcases hmem_1 with h | h
      · rcases Sym2.eq_iff.mp h with ⟨_, hb⟩ | ⟨ha, _⟩
        · exact eA.injective (Subtype.ext hb)
        · exact absurd (ha ▸ (eA r2).2) (Finset.mem_compl.mp (eC v1').2)
      · rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact absurd (ha ▸ (eA r2).2) (Finset.mem_compl.mp (eC v1').2)
        · exact eA.injective (Subtype.ext hb)
    subst hr_eq
    have hep_eq : ep1' = ep2' := by
      dsimp only [ep1', ep2']; rw [hgp1.2.2.1, hgp2.2.2.1]
      rcases hmem_1 with h | h
      · have hv_eq : v1' = v2' := by
          rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨ha, _⟩
          · exact eC.injective (Subtype.ext ha)
          · exact absurd (ha ▸ (eA r1).2) (Finset.mem_compl.mp (eC v1').2)
        rcases hmem_2 with h' | h'
        · have hu_eq : u1' = v2' := by
            rcases Sym2.eq_iff.mp h' with ⟨ha, _⟩ | ⟨_, hb⟩
            · exact absurd (eA r1).2 (Finset.mem_compl.mp (ha ▸ (eC v2').2))
            · exact eC.injective (Subtype.ext hb)
          exact absurd (hu_eq.trans hv_eq.symm) hgp1.2.2.2.1
        · have hu_eq : u1' = u2' := by
            rcases Sym2.eq_iff.mp h' with ⟨_, hb⟩ | ⟨ha, _⟩
            · exact eC.injective (Subtype.ext hb)
            · exact absurd (eA r1).2 (Finset.mem_compl.mp (ha ▸ (eC u2').2))
          change s(v1', u1') = s(v2', u2'); rw [hv_eq, hu_eq]
      · have hv_eq : v1' = u2' := by
          rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨ha, _⟩
          · exact absurd (ha ▸ (eA r1).2) (Finset.mem_compl.mp (eC v1').2)
          · exact eC.injective (Subtype.ext ha)
        rcases hmem_2 with h' | h'
        · have hu_eq : u1' = v2' := by
            rcases Sym2.eq_iff.mp h' with ⟨ha, _⟩ | ⟨_, hb⟩
            · exact absurd (eA r1).2 (Finset.mem_compl.mp (ha ▸ (eC v2').2))
            · exact eC.injective (Subtype.ext hb)
          change s(v1', u1') = s(v2', u2'); rw [hv_eq, hu_eq, Sym2.eq_swap]
        · have hu_eq : u1' = u2' := by
            rcases Sym2.eq_iff.mp h' with ⟨_, hb⟩ | ⟨ha, _⟩
            · exact eC.injective (Subtype.ext hb)
            · exact absurd (eA r1).2 (Finset.mem_compl.mp (ha ▸ (eC u2').2))
          exact absurd (hu_eq.trans hv_eq.symm) hgp1.2.2.2.1
    -- Recover TA1 = TA2 and E1'.erase ep1' = E2'.erase ep2' via filter on A and Aᶜ!
    have hfilt_CA : ∀ (v' u' : Fin (n - 1 - k + 1)) (EC : Finset (Sym2 (Fin (n - 1 - k + 1)))) (EA : Finset (Sym2 (Fin (k + 1)))),
        let G := insert s((eC v').val, (eA r1).val) (insert s((eA r1).val, (eC u').val) (liftEdges eC EC ∪ liftEdges eA EA))
        G.filter (fun a => a.toFinset ⊆ Aᶜ) = liftEdges eC EC ∧
        G.filter (fun a => a.toFinset ⊆ A) = liftEdges eA EA := by
      intro v' u' EC EA
      constructor
      · ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | rfl | hC | hA, haC⟩
          · exact absurd (eA r1).2 (Finset.mem_compl.mp (haC (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))))
          · exact absurd (eA r1).2 (Finset.mem_compl.mp (haC (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))))
          · exact hC
          · exfalso; induction a using Sym2.ind with | _ x y =>
              exact Finset.mem_compl.mp (haC (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)))
                (liftEdges_subset_verts eA EA _ hA (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)))
        · intro hC; exact ⟨Or.inr (Or.inr (Or.inl hC)), liftEdges_subset_verts eC EC a hC⟩
      · ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | rfl | hC | hA, haA⟩
          · exact absurd (haA (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))) (Finset.mem_compl.mp (eC v').2)
          · exact absurd (haA (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))) (Finset.mem_compl.mp (eC u').2)
          · exfalso; induction a using Sym2.ind with | _ x y =>
              exact Finset.mem_compl.mp (liftEdges_subset_verts eC EC _ hC (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)))
                (haA (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)))
          · exact hA
        · intro hA; exact ⟨Or.inr (Or.inr (Or.inr hA)), liftEdges_subset_verts eA EA a hA⟩
    have hTA_eq : TA1 = TA2 := by
      rw [← restrictEdges_liftEdges eA TA1, ← restrictEdges_liftEdges eA TA2,
          ← (hfilt_CA v1' u1' (E1'.erase ep1') TA1).2, ← (hfilt_CA v2' u2' (E2'.erase ep2') TA2).2, hE_eq]
    have hEr_eq : E1'.erase ep1' = E2'.erase ep2' := by
      rw [← restrictEdges_liftEdges eC (E1'.erase ep1'), ← restrictEdges_liftEdges eC (E2'.erase ep2'),
          ← (hfilt_CA v1' u1' (E1'.erase ep1') TA1).1, ← (hfilt_CA v2' u2' (E2'.erase ep2') TA2).1, hE_eq]
    have hE'_eq : E1' = E2' := by
      have hm1 : ep1' ∈ E1' := (Finset.mem_filter.mp hgp1.2.2.2.2.1).1
      have hm2 : ep2' ∈ E2' := (Finset.mem_filter.mp hgp2.2.2.2.2.1).1
      have hi1 := Finset.insert_erase hm1; have hi2 := Finset.insert_erase hm2
      rw [← hi1, ← hi2, hEr_eq, hep_eq]
    exact Prod.ext (Prod.ext hE'_eq rfl) (Prod.ext rfl hTA_eq)
  · -- Surjective!
    rintro ⟨E, e⟩ hEe
    simp only [Finset.mem_coe, Finset.mem_filter, orientedUnicyclic, Finset.mem_product, Finset.mem_univ, and_true] at hEe
    rcases hEe with ⟨⟨⟨hE_nl, he_cyc, hv1_sub⟩, hcyc4⟩, hpeel⟩
    obtain ⟨hcycS, hcardCV, _, hdeg2, hcomp1⟩ := noLoopUnicyclic_struct hE_nl
    have hUc := (mem_unicyclicSet_iff (Nat.succ_pos n) E).mp (Finset.mem_filter.mp hE_nl).1
    have hnd := (Finset.mem_filter.mp hE_nl).2
    set F := E \ cycEdges E
    -- Extract v1, em = s(v1, vm), vm ∈ A, gComp F vm = A, and eu = s(vm, u)!
    rcases Finset.card_eq_one.mp (hcomp1 0) with ⟨v1, hv1_sing⟩
    have hv1_in := Finset.mem_inter.mp (hv1_sing ▸ Finset.mem_singleton_self v1)
    have hv1_e : v1 ∈ e := Sym2.mem_toFinset.mp (hv1_sub (hv1_sing ▸ Finset.mem_singleton_self v1))
    have hO_card : (((cycEdges E).filter fun a => v1 ∈ a).erase e).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he_cyc, hv1_e⟩), hdeg2 v1 hv1_in.1]
    rcases Finset.card_eq_one.mp hO_card with ⟨em, hem_sing⟩
    have hem_mem := Finset.mem_erase.mp (hem_sing ▸ Finset.mem_singleton_self em)
    have hem_cyc : em ∈ cycEdges E := (Finset.mem_filter.mp hem_mem.2).1
    have hv1_em : v1 ∈ em := (Finset.mem_filter.mp hem_mem.2).2
    have hex_vm : ∃ vm, em = s(v1, vm) ∧ vm ≠ v1 ∧ vm ∈ cycVerts E := by
      induction em using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.isDiag_iff_proj_eq] using hnd _ (Finset.mem_filter.mp hem_cyc).1
        rcases Sym2.mem_iff.mp hv1_em with rfl | rfl
        · exact ⟨b, rfl, hab.symm, Finset.mem_biUnion.mpr ⟨_, hem_cyc, by simp⟩⟩
        · exact ⟨a, Sym2.eq_swap, hab, Finset.mem_biUnion.mpr ⟨_, hem_cyc, by simp⟩⟩
    rcases hex_vm with ⟨vm, hem_eq, hvm1, hvm_cv⟩
    have hVm_eq : em.toFinset.erase v1 = {vm} := by
      rw [hem_eq, Sym2.toFinset_mk_eq]
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl⟩ <;> [exact absurd rfl hne; rfl]
      · rintro rfl; exact ⟨hvm1, Or.inr rfl⟩
    have hcomp_A : gComp F vm = A := by
      dsimp only [longPeelSet] at hpeel
      have h1_ne : (cycVerts E ∩ gComp F 0).Nonempty := by rw [hv1_sing]; exact ⟨v1, by simp⟩
      have h1_ch : h1_ne.choose = v1 := Finset.mem_singleton.mp (hv1_sing ▸ h1_ne.choose_spec)
      have h2_ne : (((cycEdges E).filter fun a => v1 ∈ a).erase e).Nonempty := by rw [hem_sing]; exact ⟨em, by simp⟩
      have h2_ch : h2_ne.choose = em := Finset.mem_singleton.mp (hem_sing ▸ h2_ne.choose_spec)
      have h3_ne : (em.toFinset.erase v1).Nonempty := by rw [hVm_eq]; exact ⟨vm, by simp⟩
      have h3_ch : h3_ne.choose = vm := Finset.mem_singleton.mp (hVm_eq ▸ h3_ne.choose_spec)
      rw [dif_pos h1_ne] at hpeel
      simp only [h1_ch, dif_pos h2_ne, h2_ch, dif_pos h3_ne, h3_ch] at hpeel
      exact hpeel
    have hvm_A : vm ∈ A := hcomp_A ▸ mem_gComp_self F vm
    have hsing_A : cycVerts E ∩ A = {vm} := by
      rcases Finset.card_eq_one.mp (hcomp1 vm) with ⟨w, hw⟩
      rw [hcomp_A] at hw
      have : vm ∈ ({w} : Finset (Fin (n + 1))) := by rw [← hw]; exact Finset.mem_inter.mpr ⟨hvm_cv, hvm_A⟩
      rw [← Finset.mem_singleton.mp this] at hw; exact hw
    -- Extract eu = s(vm, u), the other cycle edge at vm!
    have hOm_card : (((cycEdges E).filter fun a => vm ∈ a).erase em).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hem_cyc, by rw [hem_eq]; simp⟩), hdeg2 vm hvm_cv]
    rcases Finset.card_eq_one.mp hOm_card with ⟨eu, heu_sing⟩
    have heu_mem := Finset.mem_erase.mp (heu_sing ▸ Finset.mem_singleton_self eu)
    have heu_cyc : eu ∈ cycEdges E := (Finset.mem_filter.mp heu_mem.2).1
    have hvm_eu : vm ∈ eu := (Finset.mem_filter.mp heu_mem.2).2
    have hex_u : ∃ u, eu = s(vm, u) ∧ u ≠ vm ∧ u ≠ v1 ∧ u ∈ cycVerts E := by
      induction eu using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.isDiag_iff_proj_eq] using hnd _ (Finset.mem_filter.mp heu_cyc).1
        rcases Sym2.mem_iff.mp hvm_eu with rfl | rfl
        · exact ⟨b, rfl, hab.symm, fun h => heu_mem.1 (by rw [h, hem_eq, Sym2.eq_swap]), Finset.mem_biUnion.mpr ⟨_, heu_cyc, by simp⟩⟩
        · exact ⟨a, Sym2.eq_swap, hab, fun h => heu_mem.1 (by rw [h, hem_eq, Sym2.eq_swap]), Finset.mem_biUnion.mpr ⟨_, heu_cyc, by simp⟩⟩
    rcases hex_u with ⟨u, heu_eq, hu_vm, hu_v1, hu_cv⟩
    have hv1_C : v1 ∈ Aᶜ := Finset.mem_compl.mpr fun h => hvm1 (Finset.mem_singleton.mp (hsing_A ▸ Finset.mem_inter.mpr ⟨hv1_in.1, h⟩)).symm
    have hu_C : u ∈ Aᶜ := Finset.mem_compl.mpr fun h => hu_vm (Finset.mem_singleton.mp (hsing_A ▸ Finset.mem_inter.mpr ⟨hu_cv, h⟩))
    -- Key: s(v1, u) ∉ E (because 4 ≤ (cycEdges E).card!)
    have hnot_v1u : s(v1, u) ∉ E := by
      intro hv1uE
      -- If s(v1, u) ∈ E, then {s(v1, vm), s(vm, u), s(v1, u)} ⊆ cycEdges E, and since |cycEdges E| ≥ 4,
      -- picking any 4th edge a ∈ cycEdges E \ {s(v1,vm), s(vm,u), s(v1,u)} gives E.erase a ∈ treeSet containing the 3-cycle {v1, vm, u}!
      have hv1u_cyc : s(v1, u) ∈ cycEdges E := by
        rw [hcycS, Finset.mem_filter]
        exact ⟨hv1uE, by simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hv1_in.1, hu_cv⟩⟩
      have hsub3 : ({s(v1, vm), s(vm, u), s(v1, u)} : Finset (Sym2 (Fin (n + 1)))) ⊆ cycEdges E := by
        intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact hem_eq ▸ hem_cyc
        · exact heu_eq ▸ heu_cyc
        · exact hv1u_cyc
      have hcard3 : ({s(v1, vm), s(vm, u), s(v1, u)} : Finset (Sym2 (Fin (n + 1)))).card = 3 := by
        have h1 : s(v1, vm) ≠ s(vm, u) := by rw [← hem_eq, ← heu_eq]; exact heu_mem.1.symm
        have h2 : s(v1, vm) ≠ s(v1, u) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hu_vm h2.symm
          · exact hu_v1 h1.symm
        have h3 : s(vm, u) ≠ s(v1, u) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hvm1 h1
          · exact hu_vm h1.symm
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
      have hdiff_ne : (cycEdges E \ {s(v1, vm), s(vm, u), s(v1, u)}).Nonempty := by
        refine Finset.card_pos.mp ?_
        rw [Finset.card_sdiff_of_subset hsub3, hcard3]; omega
      rcases hdiff_ne with ⟨a, ha⟩
      have ha_sd := Finset.mem_sdiff.mp ha
      have ha_conn : isConn (E.erase a) := (Finset.mem_filter.mp ha_sd.1).2
      have ha_E : a ∈ E := (Finset.mem_filter.mp ha_sd.1).1
      have hT := mem_treeSet_of_isConn_card (Nat.succ_pos n) ha_conn (by rw [Finset.card_erase_of_mem ha_E, hUc.2]; omega)
      have hTf := (mem_forestSet_iff (E.erase a)).mp (Finset.mem_filter.mp hT).1
      have h3_in : ({s(v1, vm), s(vm, u), s(v1, u)} : Finset (Sym2 (Fin (n + 1)))) ⊆
          (E.erase a).filter fun b => b.toFinset ⊆ ({v1, vm, u} : Finset (Fin (n + 1))) := by
        intro b hb
        have hbne : b ≠ a := fun h => ha_sd.2 (h ▸ hb)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbne, ?_⟩, ?_⟩
        · rcases hb with rfl | rfl | rfl
          · exact (Finset.mem_filter.mp (hem_eq ▸ hem_cyc)).1
          · exact (Finset.mem_filter.mp (heu_eq ▸ heu_cyc)).1
          · exact hv1uE
        · rcases hb with rfl | rfl | rfl <;> simp [Sym2.toFinset_mk_eq, Finset.insert_subset_iff]
      have hle := Finset.card_le_card h3_in
      have hlt := hTf.2 {v1, vm, u} ⟨v1, by simp⟩
      have hv3 : ({v1, vm, u} : Finset (Fin (n + 1))).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hvm1.symm, hu_v1.symm]), Finset.card_pair hu_vm.symm]
      omega
    -- Construct TA, E', e', r!
    set TA := restrictEdges eA E
    have hTA := restrict_comp_mem_treeSet hE_nl vm hvm_cv A hcomp_A eA
    set v1' := eC.symm ⟨v1, hv1_C⟩
    set u' := eC.symm ⟨u, hu_C⟩
    set r := eA.symm ⟨vm, hvm_A⟩
    set E' := insert s(v1', u') (restrictEdges eC E)
    -- Every edge of E is either em, eu, inside A, or inside Aᶜ!
    have hE_decomp : E = insert s(v1, vm) (insert s(vm, u) (liftEdges eC (restrictEdges eC E) ∪ liftEdges eA TA)) := by
      rw [liftEdges_restrictEdges, liftEdges_restrictEdges]
      ext a; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro haE
        by_cases ha1 : a = s(v1, vm)
        · exact Or.inl ha1
        · by_cases ha2 : a = s(vm, u)
          · exact Or.inr (Or.inl ha2)
          · right; right
            -- If a ∈ cycEdges E, since a ≠ em, eu and vm has degree 2 in cycEdges E, vm ∉ a, so both endpoints are in cycVerts E \ {vm} ⊆ Aᶜ!
            by_cases hac : a ∈ cycEdges E
            · left; refine ⟨haE, ?_⟩
              have hnot_vm : vm ∉ a := by
                intro hvm_a
                have : a ∈ ((cycEdges E).filter fun b => vm ∈ b).erase em :=
                  Finset.mem_erase.mpr ⟨by rw [hem_eq]; exact ha1, Finset.mem_filter.mpr ⟨hac, hvm_a⟩⟩
                rw [heu_sing, Finset.mem_singleton, heu_eq] at this
                exact ha2 this
              intro x hx
              have hx_cv : x ∈ cycVerts E := Finset.mem_biUnion.mpr ⟨a, hac, hx⟩
              exact Finset.mem_compl.mpr fun hxA =>
                hnot_vm ((Finset.mem_singleton.mp (hsing_A ▸ Finset.mem_inter.mpr ⟨hx_cv, hxA⟩)) ▸ Sym2.mem_toFinset.mp hx)
            · -- a ∈ F = E \ cycEdges E: endpoints are in the same component of F, so both in A or both in Aᶜ!
              have haF : a ∈ F := Finset.mem_sdiff.mpr ⟨haE, hac⟩
              induction a using Sym2.ind with
              | _ x y =>
                by_cases hxA : x ∈ A
                · right; refine ⟨haE, ?_⟩
                  have hyA : y ∈ A := hcomp_A ▸ (mem_gComp_iff F vm y).mpr (gReach_trans ((mem_gComp_iff F vm x).mp (hcomp_A.symm ▸ hxA)) (gReach_of_mem haF))
                  simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hxA, hyA⟩
                · left; refine ⟨haE, ?_⟩
                  have hyA : y ∉ A := fun hyA => hxA (hcomp_A ▸ (mem_gComp_iff F vm x).mpr (gReach_trans ((mem_gComp_iff F vm y).mp (hcomp_A.symm ▸ hyA)) (gReach_symm (gReach_of_mem haF))))
                  simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_compl]; exact ⟨hxA, hyA⟩
      · rintro (rfl | rfl | ⟨ha, _⟩ | ⟨ha, _⟩)
        · exact (Finset.mem_filter.mp (hem_eq ▸ hem_cyc)).1
        · exact (Finset.mem_filter.mp (heu_eq ▸ heu_cyc)).1
        · exact ha
        · exact ha
    -- Check s(v1', u') ∉ restrictEdges eC E, E'.card = n - 1 - k + 1, isConn E', E' ∈ noLoopUnicyclic!
    have hnot_ep' : s(v1', u') ∉ restrictEdges eC E := by
      simp only [restrictEdges, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.map_mk, v1', u', Equiv.apply_symm_apply]
      exact hnot_v1u
    have hE'_card : E'.card = n - 1 - k + 1 := by
      have hdisj_CA : Disjoint (liftEdges eC (restrictEdges eC E)) (liftEdges eA TA) := by
        refine Finset.disjoint_left.mpr fun a h1 h2 => ?_
        induction a using Sym2.ind with | _ x y =>
          exact Finset.mem_compl.mp (liftEdges_subset_verts eC _ _ h1 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)))
            (liftEdges_subset_verts eA _ _ h2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)))
      have h1m_not : s(v1, vm) ∉ liftEdges eC (restrictEdges eC E) ∪ liftEdges eA TA := fun h => by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact Finset.mem_compl.mp (liftEdges_subset_verts eC _ _ h1 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))) hvm_A
        · exact Finset.mem_compl.mp hv1_C (liftEdges_subset_verts eA _ _ h2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)))
      have hmu_not : s(vm, u) ∉ liftEdges eC (restrictEdges eC E) ∪ liftEdges eA TA := fun h => by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact Finset.mem_compl.mp (liftEdges_subset_verts eC _ _ h1 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))) hvm_A
        · exact Finset.mem_compl.mp hu_C (liftEdges_subset_verts eA _ _ h2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)))
      have hne_1m_mu : s(v1, vm) ≠ s(vm, u) := by rw [← hem_eq, ← heu_eq]; exact heu_mem.1.symm
      have hcE := congrArg Finset.card hE_decomp
      rw [hUc.2, Finset.card_insert_of_notMem (by simp [hne_1m_mu, h1m_not]),
          Finset.card_insert_of_notMem hmu_not, Finset.card_union_of_disjoint hdisj_CA] at hcE
      simp only [liftEdges, Finset.card_map] at hcE
      have hTA_c := ((mem_treeSet_iff_card (Nat.succ_pos k) TA).mp hTA.1).2
      rw [Finset.card_insert_of_notMem hnot_ep']
      omega
    -- E'.erase s(v1', u') = restrictEdges eC E is connected (since E.erase em is connected and A is attached only via eu to u)!
    have hE'_conn_er : isConn (restrictEdges eC E) := by
      -- Map any path in E.erase em between x, y ∈ Aᶜ: whenever it enters A (via eu = s(vm, u)) and leaves A (only possible via eu = s(vm, u)!),
      -- it must leave at u, so we can collapse all of A to u!
      have hconn_em : isConn (E.erase em) := (Finset.mem_filter.mp hem_cyc).2
      let proj : Fin (n + 1) → Fin (n - 1 - k + 1) := fun x =>
        if hx : x ∈ Aᶜ then eC.symm ⟨x, hx⟩ else u'
      have hmap : ∀ x y : Fin (n + 1), gReach (E.erase em) x y → gReach (restrictEdges eC E) (proj x) (proj y) := by
        intro x y hxy
        induction hxy with
        | refl => exact gReach_refl _ _
        | @tail a b _ hstep ih =>
          have haE : s(a, b) ∈ E := (Finset.mem_erase.mp hstep).2
          have hne_em : s(a, b) ≠ s(v1, vm) := by rw [← hem_eq]; exact (Finset.mem_erase.mp hstep).1
          rw [hE_decomp, Finset.mem_insert, Finset.mem_insert, Finset.mem_union] at haE
          rcases haE with h1 | h2 | hC | hA
          · exact absurd h1 hne_em
          · have hp_vm : proj vm = u' := dif_neg (fun h => Finset.mem_compl.mp h hvm_A)
            have hp_u : proj u = u' := dif_pos hu_C
            rcases Sym2.eq_iff.mp h2 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
            · rw [ha1, hp_vm] at ih; rw [hb1, hp_u]; exact ih
            · rw [ha1, hp_u] at ih; rw [hb1, hp_vm]; exact ih
          · have haC : a ∈ Aᶜ := liftEdges_subset_verts eC _ _ hC (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))
            have hbC : b ∈ Aᶜ := liftEdges_subset_verts eC _ _ hC (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))
            have hstep' : s(eC.symm ⟨a, haC⟩, eC.symm ⟨b, hbC⟩) ∈ restrictEdges eC E := by
              simp only [restrictEdges, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.map_mk, Equiv.apply_symm_apply]
              exact (Finset.mem_erase.mp hstep).2
            have hpa : proj a = eC.symm ⟨a, haC⟩ := dif_pos haC
            have hpb : proj b = eC.symm ⟨b, hbC⟩ := dif_pos hbC
            rw [hpb]; refine gReach_trans ih (gReach_of_mem (by rw [hpa]; exact hstep'))
          · have haA : a ∈ A := liftEdges_subset_verts eA _ _ hA (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))
            have hbA : b ∈ A := liftEdges_subset_verts eA _ _ hA (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))
            have hpa : proj a = u' := dif_neg (fun h => Finset.mem_compl.mp h haA)
            have hpb : proj b = u' := dif_neg (fun h => Finset.mem_compl.mp h hbA)
            rw [hpb, ← hpa]; exact ih
      intro i j
      have hr := hmap (eC i).val (eC j).val (hconn_em (eC i).val (eC j).val)
      have hi : proj (eC i).val = i := by dsimp only [proj]; rw [dif_pos (eC i).2]; exact eC.symm_apply_apply i
      have hj : proj (eC j).val = j := by dsimp only [proj]; rw [dif_pos (eC j).2]; exact eC.symm_apply_apply j
      rwa [hi, hj] at hr
    have hE'_conn : isConn E' := fun i j => gReach_mono (Finset.subset_insert _ _) (hE'_conn_er i j)
    have hE'_nd : ∀ b ∈ E', ¬ b.IsDiag := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hbR
      · simp only [Sym2.isDiag_iff_proj_eq, v1', u']; intro h
        exact hu_v1 (congrArg Subtype.val (eC.symm.injective h)).symm
      · simp only [restrictEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hbR
        have hnd' := hnd _ hbR
        induction b using Sym2.ind with
        | _ i j => simp only [Sym2.map_mk, Sym2.isDiag_iff_proj_eq] at hnd' ⊢; intro h; exact hnd' (by rw [h])
    have hE'_nl : E' ∈ noLoopUnicyclic (n - 1 - k + 1) :=
      Finset.mem_filter.mpr ⟨(mem_unicyclicSet_iff (Nat.succ_pos _) E').mpr ⟨hE'_conn, hE'_card⟩, hE'_nd⟩
    -- Identify cycEdges E' = insert s(v1', u') (restrictEdges eC ((cycEdges E).erase em |>.erase eu))!
    set S' : Finset (Fin (n - 1 - k + 1)) := Finset.univ.filter fun i => (eC i).val ∈ cycVerts E
    have hS'_card : S'.card = (cycVerts E).card - 1 := by
      have h1 : S'.card = ((cycVerts E).erase vm).card := by
        refine Finset.card_nbij (fun i => (eC i).val) ?_ (fun _ _ _ _ h => eC.injective (Subtype.ext h)) ?_
        · intro i hi; simp only [S', Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hi ⊢
          exact ⟨fun h => Finset.mem_compl.mp (eC i).2 (h ▸ hvm_A), hi⟩
        · intro x hx; simp only [Finset.mem_coe, Finset.mem_erase] at hx
          have hxC : x ∈ Aᶜ := Finset.mem_compl.mpr fun hxA =>
            hx.1 (Finset.mem_singleton.mp (hsing_A ▸ Finset.mem_inter.mpr ⟨hx.2, hxA⟩))
          exact ⟨eC.symm ⟨x, hxC⟩, by simp [S', hx.2], by simp⟩
      rw [h1, Finset.card_erase_of_mem hvm_cv]
    have hE'_S' : E'.filter (fun b => b.toFinset ⊆ S') = insert s(v1', u') (restrictEdges eC (cycEdges E)) := by
      ext b; simp only [E', Finset.mem_filter, Finset.mem_insert, restrictEdges, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨rfl | hbE, hbS'⟩
        · exact Or.inl rfl
        · right; rw [hcycS, Finset.mem_filter]
          refine ⟨hbE, fun x hx => ?_⟩
          rw [Sym2.mem_toFinset] at hx
          rcases Sym2.mem_map.mp hx with ⟨i, hi, rfl⟩
          exact (Finset.mem_filter.mp (hbS' (Sym2.mem_toFinset.mpr hi))).2
      · rintro (rfl | hbc)
        · refine ⟨Or.inl rfl, ?_⟩
          simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff, S',
                     Finset.mem_filter, Finset.mem_univ, true_and, v1', u', Equiv.apply_symm_apply]
          exact ⟨hv1_in.1, hu_cv⟩
        · refine ⟨Or.inr (Finset.mem_filter.mp hbc).1, fun i hi => ?_⟩
          simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]
          exact Finset.mem_biUnion.mpr ⟨_, hbc, Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨i, Sym2.mem_toFinset.mp hi, rfl⟩)⟩
    have hS'_eq_card : (E'.filter fun b => b.toFinset ⊆ S').card = S'.card := by
      rw [hE'_S', Finset.card_insert_of_notMem (fun h => hnot_ep' (by simp only [restrictEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact (Finset.mem_filter.mp h).1))]
      have hrc : (restrictEdges eC (cycEdges E)).card = ((cycEdges E).erase em |>.erase eu).card := by
        have h1 : (restrictEdges eC (cycEdges E)).card = (liftEdges eC (restrictEdges eC (cycEdges E))).card := (Finset.card_map _).symm
        rw [h1, liftEdges_restrictEdges]
        congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hac, haC⟩
          refine ⟨fun h => Finset.mem_compl.mp (haC (by rw [h, heu_eq]; simp)) hvm_A,
                  fun h => Finset.mem_compl.mp (haC (by rw [h, hem_eq]; simp)) hvm_A, hac⟩
        · rintro ⟨hne_u, hne_m, hac⟩
          refine ⟨hac, fun x hx => ?_⟩
          have hx_cv : x ∈ cycVerts E := Finset.mem_biUnion.mpr ⟨a, hac, hx⟩
          exact Finset.mem_compl.mpr fun hxA => by
            have hxvm : x = vm := Finset.mem_singleton.mp (hsing_A ▸ Finset.mem_inter.mpr ⟨hx_cv, hxA⟩)
            have : a ∈ ((cycEdges E).filter fun b => vm ∈ b).erase em :=
              Finset.mem_erase.mpr ⟨hne_m, Finset.mem_filter.mpr ⟨hac, hxvm ▸ Sym2.mem_toFinset.mp hx⟩⟩
            rw [heu_sing, Finset.mem_singleton] at this; exact hne_u this
      rw [hrc, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨heu_mem.1, heu_cyc⟩),
          Finset.card_erase_of_mem hem_cyc, hS'_card, hcardCV]
      omega
    have hconn_S' : ∀ b ∈ E'.filter (fun b => b.toFinset ⊆ S'), isConn (E'.erase b) := by
      intro b hb
      rw [hE'_S', Finset.mem_insert] at hb
      rcases hb with rfl | hbc
      · rw [Finset.erase_insert hnot_ep']; exact hE'_conn_er
      · -- E.erase (Sym2.map eC b) is connected; project via proj : Fin (n+1) → Fin (n-1-k+1) collapsing A to u' (and em to s(v1', u'))!
        simp only [restrictEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hbc
        have hconn_b : isConn (E.erase (Sym2.map (fun i => (eC i).val) b)) := (Finset.mem_filter.mp hbc).2
        let proj : Fin (n + 1) → Fin (n - 1 - k + 1) := fun x =>
          if hx : x ∈ Aᶜ then eC.symm ⟨x, hx⟩ else u'
        have hmap : ∀ x y : Fin (n + 1), gReach (E.erase (Sym2.map (fun i => (eC i).val) b)) x y →
            gReach (E'.erase b) (proj x) (proj y) := by
          intro x y hxy
          induction hxy with
          | refl => exact gReach_refl _ _
          | @tail a c _ hstep ih =>
            have haE : s(a, c) ∈ E := (Finset.mem_erase.mp hstep).2
            have hne_b : s(a, c) ≠ Sym2.map (fun i => (eC i).val) b := (Finset.mem_erase.mp hstep).1
            rw [hE_decomp, Finset.mem_insert, Finset.mem_insert, Finset.mem_union] at haE
            rcases haE with h1 | h2 | hC | hA
            · -- s(a, c) = s(v1, vm): projects to s(v1', u') ∈ E'.erase b!
              have hep_in : s(v1', u') ∈ E'.erase b :=
                Finset.mem_erase.mpr ⟨fun h => hnot_ep' (h ▸ by simp only [restrictEdges, Finset.mem_filter, Finset.mem_univ, true_and]; exact (Finset.mem_filter.mp hbc).1),
                  Finset.mem_insert_self _ _⟩
              have hp_v1 : proj v1 = v1' := dif_pos hv1_C
              have hp_vm : proj vm = u' := dif_neg (fun h => Finset.mem_compl.mp h hvm_A)
              rcases Sym2.eq_iff.mp h1 with ⟨ha1, hc1⟩ | ⟨ha1, hc1⟩
              · rw [ha1, hp_v1] at ih; rw [hc1, hp_vm]; exact gReach_trans ih (gReach_of_mem hep_in)
              · rw [ha1, hp_vm] at ih; rw [hc1, hp_v1]; exact gReach_trans ih (gReach_of_mem (by rwa [Sym2.eq_swap]))
            · have hp_vm : proj vm = u' := dif_neg (fun h => Finset.mem_compl.mp h hvm_A)
              have hp_u : proj u = u' := dif_pos hu_C
              rcases Sym2.eq_iff.mp h2 with ⟨ha1, hc1⟩ | ⟨ha1, hc1⟩
              · rw [ha1, hp_vm] at ih; rw [hc1, hp_u]; exact ih
              · rw [ha1, hp_u] at ih; rw [hc1, hp_vm]; exact ih
            · have haC : a ∈ Aᶜ := liftEdges_subset_verts eC _ _ hC (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))
              have hcC : c ∈ Aᶜ := liftEdges_subset_verts eC _ _ hC (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))
              have hstep' : s(eC.symm ⟨a, haC⟩, eC.symm ⟨c, hcC⟩) ∈ E'.erase b := by
                refine Finset.mem_erase.mpr ⟨fun heq => hne_b ?_, Finset.mem_insert_of_mem ?_⟩
                · rw [← heq]; simp [Sym2.map_mk]
                · simp only [restrictEdges, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.map_mk, Equiv.apply_symm_apply]
                  exact (Finset.mem_erase.mp hstep).2
              have hpa : proj a = eC.symm ⟨a, haC⟩ := dif_pos haC
              have hpc : proj c = eC.symm ⟨c, hcC⟩ := dif_pos hcC
              rw [hpc]; refine gReach_trans ih (gReach_of_mem (by rw [hpa]; exact hstep'))
            · have haA : a ∈ A := liftEdges_subset_verts eA _ _ hA (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))
              have hcA : c ∈ A := liftEdges_subset_verts eA _ _ hA (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))
              have hpa : proj a = u' := dif_neg (fun h => Finset.mem_compl.mp h haA)
              have hpc : proj c = u' := dif_neg (fun h => Finset.mem_compl.mp h hcA)
              rw [hpc, ← hpa]; exact ih
        intro i j
        have hr := hmap (eC i).val (eC j).val (hconn_b (eC i).val (eC j).val)
        have hi : proj (eC i).val = i := by dsimp only [proj]; rw [dif_pos (eC i).2]; exact eC.symm_apply_apply i
        have hj : proj (eC j).val = j := by dsimp only [proj]; rw [dif_pos (eC j).2]; exact eC.symm_apply_apply j
        rwa [hi, hj] at hr
    have hcycE' : cycEdges E' = insert s(v1', u') (restrictEdges eC (cycEdges E)) := by
      have := cycEdges_eq_of_tight hE'_nl S' ⟨v1', by simp [S', v1', hv1_in.1]⟩ hS'_eq_card hconn_S'
      rwa [hE'_S'] at this
    -- Pull e back to e' ∈ cycEdges E'!
    have he_in_C : e.toFinset ⊆ Aᶜ := by
      have hne_m : e ≠ em := hem_mem.1.symm
      have hne_u : e ≠ eu := fun h => by
        rw [h, heu_eq] at hv1_e
        rcases Sym2.mem_iff.mp hv1_e with h1 | h2
        · exact hvm1 h1.symm
        · exact hu_v1 h2.symm
      intro x hx
      have hx_cv : x ∈ cycVerts E := Finset.mem_biUnion.mpr ⟨e, he_cyc, hx⟩
      exact Finset.mem_compl.mpr fun hxA => by
        have hxvm : x = vm := Finset.mem_singleton.mp (hsing_A ▸ Finset.mem_inter.mpr ⟨hx_cv, hxA⟩)
        have : e ∈ ((cycEdges E).filter fun b => vm ∈ b).erase em :=
          Finset.mem_erase.mpr ⟨hne_m, Finset.mem_filter.mpr ⟨he_cyc, hxvm ▸ Sym2.mem_toFinset.mp hx⟩⟩
        rw [heu_sing, Finset.mem_singleton] at this; exact hne_u this
    have hex_e' : ∃ e' : Sym2 (Fin (n - 1 - k + 1)), Sym2.map (fun i => (eC i).val) e' = e := by
      induction e using Sym2.ind with
      | _ a b =>
        have haC : a ∈ Aᶜ := he_in_C (by simp)
        have hbC : b ∈ Aᶜ := he_in_C (by simp)
        exact ⟨s(eC.symm ⟨a, haC⟩, eC.symm ⟨b, hbC⟩), by simp [Sym2.map_mk]⟩
    rcases hex_e' with ⟨e', he'_map⟩
    have he'_cyc : e' ∈ cycEdges E' := by
      rw [hcycE']; refine Finset.mem_insert_of_mem ?_
      simp only [restrictEdges, Finset.mem_filter, Finset.mem_univ, true_and, he'_map]; exact he_cyc
    have hv1'_e' : v1' ∈ e' := by
      have : (eC v1').val ∈ Sym2.map (fun i => (eC i).val) e' := by simp [v1', he'_map, hv1_e]
      rcases Sym2.mem_map.mp this with ⟨i, hi, heq⟩
      exact (eC.injective (Subtype.ext heq)) ▸ hi
    -- Prove cycVerts E' ∩ gComp (E' \ cycEdges E') 0 = {v1'}!
    have hF'_eq : E' \ cycEdges E' = restrictEdges eC F := by
      rw [hcycE']; ext b
      simp only [E', F, restrictEdges, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨rfl | hbE, hnot⟩
        · exact absurd (Or.inl rfl) hnot
        · exact ⟨hbE, fun h => hnot (Or.inr h)⟩
      · rintro ⟨hbE, hnc⟩
        refine ⟨Or.inr hbE, ?_⟩
        rintro (rfl | hc)
        · exact hnot_ep' (by simp only [restrictEdges, Finset.mem_filter, Finset.mem_univ, true_and]; exact hbE)
        · exact hnc hc
    have hv1'_comp0 : cycVerts E' ∩ gComp (E' \ cycEdges E') 0 = {v1'} := by
      obtain ⟨_, _, _, _, hcomp1'⟩ := noLoopUnicyclic_struct hE'_nl
      rcases Finset.card_eq_one.mp (hcomp1' 0) with ⟨w, hw⟩
      have hv1'_cv : v1' ∈ cycVerts E' := Finset.mem_biUnion.mpr ⟨s(v1', u'), by rw [hcycE']; exact Finset.mem_insert_self _ _, by simp⟩
      have hv1'_0 : v1' ∈ gComp (E' \ cycEdges E') 0 := by
        rw [hF'_eq, mem_gComp_iff, ← gReach_liftEdges_iff eC _ 0 v1', liftEdges_restrictEdges, heC0]
        simp only [v1', Equiv.apply_symm_apply]
        have hr : gReach F 0 v1 := (mem_gComp_iff F 0 v1).mp hv1_in.2
        have hstay : ∀ x y, gReach F x y → x ∈ Aᶜ → gReach (F.filter fun a => a.toFinset ⊆ Aᶜ) x y := by
          intro x y hxy; induction hxy with
          | refl => intro _; exact gReach_refl _ _
          | @tail p q hp hstep ih =>
            intro hxC
            have hpC : p ∈ Aᶜ := Finset.mem_compl.mpr fun hpA =>
              Finset.mem_compl.mp hxC (hcomp_A ▸ (mem_gComp_iff F vm x).mpr (gReach_trans ((mem_gComp_iff F vm p).mp (hcomp_A.symm ▸ hpA)) (gReach_symm hp)))
            have hqC : q ∈ Aᶜ := Finset.mem_compl.mpr fun hqA =>
              Finset.mem_compl.mp hpC (hcomp_A ▸ (mem_gComp_iff F vm p).mpr (gReach_trans ((mem_gComp_iff F vm q).mp (hcomp_A.symm ▸ hqA)) (gReach_symm (gReach_of_mem hstep))))
            refine gReach_trans (ih hxC) (gReach_of_mem (Finset.mem_filter.mpr ⟨hstep, ?_⟩))
            simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hpC, hqC⟩
        exact hstay 0 v1 hr h0C
      have hv1'_w : v1' ∈ ({w} : Finset (Fin (n - 1 - k + 1))) := by rw [← hw]; exact Finset.mem_inter.mpr ⟨hv1'_cv, hv1'_0⟩
      rw [← Finset.mem_singleton.mp hv1'_w] at hw; exact hw
    have hO'_mem : (E', e') ∈ orientedUnicyclic (n - 1 - k) := by
      rw [orientedUnicyclic, Finset.mem_filter]
      exact ⟨Finset.mem_product.mpr ⟨hE'_nl, Finset.mem_univ _⟩, he'_cyc,
             by rw [hv1'_comp0, Finset.singleton_subset_iff, Sym2.mem_toFinset]; exact hv1'_e'⟩
    -- Finally check getPrev (E', e') = (v1', s(v1', u'), u') and image = (E, e)!
    have hgp' := hgetPrev_spec (E', e') hO'_mem
    have hv1'_eq : (getPrev (E', e')).1 = v1' :=
      Finset.singleton_injective (hgp'.1.symm.trans hv1'_comp0)
    have hep'_eq : (getPrev (E', e')).2.1 = s(v1', u') := by
      have h1 := hgp'.2.1; rw [hv1'_eq] at h1
      have hmem_ep : s(v1', u') ∈ ((cycEdges E').filter fun a => v1' ∈ a).erase e' := by
        refine Finset.mem_erase.mpr ⟨fun h => hnot_v1u (by
          have h1 : s(v1, u) = e := by rw [← he'_map, ← h, Sym2.map_mk]; simp [v1', u']
          rw [h1]; exact (Finset.mem_filter.mp he_cyc).1),
          Finset.mem_filter.mpr ⟨by rw [hcycE']; exact Finset.mem_insert_self _ _, by simp⟩⟩
      rw [h1, Finset.mem_singleton] at hmem_ep
      exact hmem_ep.symm
    have hu'_eq : (getPrev (E', e')).2.2 = u' := by
      have h2 := hgp'.2.2.1; rw [hv1'_eq, hep'_eq] at h2
      rcases Sym2.eq_iff.mp h2 with ⟨_, hb⟩ | ⟨ha, _⟩
      · exact hb.symm
      · exact absurd (ha.symm.trans hv1'_eq.symm) hgp'.2.2.2.1
    refine ⟨((E', e'), (r, TA)), by simp only [Dom, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and]; exact ⟨hO'_mem, hTA.1⟩, ?_⟩
    dsimp only
    rw [hv1'_eq, hep'_eq, hu'_eq, Finset.erase_insert hnot_ep', he'_map]
    simp only [v1', u', r, Equiv.apply_symm_apply]
    exact Prod.ext hE_decomp.symm rfl

/-- Long-cycle count: `|{(E, e) ∈ orientedUnicyclic n | 4 ≤ (cycEdges E).card}|`. -/
lemma orientedUnicyclic_long_card (n : ℕ) :
    ((orientedUnicyclic n).filter fun p => 4 ≤ (cycEdges p.1).card).card =
      ∑ k ∈ Finset.range n,
        n.choose (k + 1) * (orientedUnicyclic (n - 1 - k)).card * (k + 1) ^ k := by
  classical
  let validA : Finset (Finset (Fin (n + 1))) :=
    Finset.univ.filter fun A => A.Nonempty ∧ (0 : Fin (n + 1)) ∉ A
  have hpart : ((orientedUnicyclic n).filter fun p => 4 ≤ (cycEdges p.1).card).card =
      ∑ A ∈ validA,
        (((orientedUnicyclic n).filter fun p => 4 ≤ (cycEdges p.1).card).filter fun p => longPeelSet p = A).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext ⟨E, e⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨hO, h4⟩
        refine ⟨longPeelSet (E, e), ?_, ⟨hO, h4⟩, rfl⟩
        simp only [orientedUnicyclic, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hO
        rcases hO with ⟨hE_nl, he_cyc, hv1_sub⟩
        obtain ⟨_, _, _, hdeg2, hcomp1⟩ := noLoopUnicyclic_struct hE_nl
        have hnd := (Finset.mem_filter.mp hE_nl).2
        set F := E \ cycEdges E
        rcases Finset.card_eq_one.mp (hcomp1 0) with ⟨v1, hv1_sing⟩
        have hv1_in := Finset.mem_inter.mp (hv1_sing ▸ Finset.mem_singleton_self v1)
        have hv1_e : v1 ∈ e := Sym2.mem_toFinset.mp (hv1_sub (hv1_sing ▸ Finset.mem_singleton_self v1))
        have hO_card : (((cycEdges E).filter fun a => v1 ∈ a).erase e).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he_cyc, hv1_e⟩), hdeg2 v1 hv1_in.1]
        rcases Finset.card_eq_one.mp hO_card with ⟨em, hem_sing⟩
        have hem_mem := Finset.mem_erase.mp (hem_sing ▸ Finset.mem_singleton_self em)
        have hem_cyc : em ∈ cycEdges E := (Finset.mem_filter.mp hem_mem.2).1
        have hv1_em : v1 ∈ em := (Finset.mem_filter.mp hem_mem.2).2
        have hex_vm : ∃ vm, em = s(v1, vm) ∧ vm ≠ v1 ∧ vm ∈ cycVerts E := by
          induction em using Sym2.ind with
          | _ a b =>
            have hab : a ≠ b := by simpa [Sym2.isDiag_iff_proj_eq] using hnd _ (Finset.mem_filter.mp hem_cyc).1
            rcases Sym2.mem_iff.mp hv1_em with rfl | rfl
            · exact ⟨b, rfl, hab.symm, Finset.mem_biUnion.mpr ⟨s(v1, b), hem_cyc, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right v1 b)⟩⟩
            · exact ⟨a, Sym2.eq_swap, hab, Finset.mem_biUnion.mpr ⟨s(a, v1), hem_cyc, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a v1)⟩⟩
        rcases hex_vm with ⟨vm, hem_eq, hvm1, hvm_cv⟩
        have hVm_eq : em.toFinset.erase v1 = {vm} := by
          rw [hem_eq, Sym2.toFinset_mk_eq]
          ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hne, h | h⟩
            · exact absurd h hne
            · exact h
          · rintro rfl; exact ⟨hvm1, Or.inr rfl⟩
        have hpeel_eq : longPeelSet (E, e) = gComp F vm := by
          dsimp only [longPeelSet]
          have h1_ne : (cycVerts E ∩ gComp F 0).Nonempty := by rw [hv1_sing]; exact ⟨v1, Finset.mem_singleton_self v1⟩
          have h1_ch : h1_ne.choose = v1 := Finset.mem_singleton.mp (by rw [← hv1_sing]; exact h1_ne.choose_spec)
          have h2_ne : (((cycEdges E).filter fun a => v1 ∈ a).erase e).Nonempty := by rw [hem_sing]; exact ⟨em, by simp⟩
          have h2_ch : h2_ne.choose = em := Finset.mem_singleton.mp (hem_sing ▸ h2_ne.choose_spec)
          have h3_ne : (em.toFinset.erase v1).Nonempty := by rw [hVm_eq]; exact ⟨vm, by simp⟩
          have h3_ch : h3_ne.choose = vm := Finset.mem_singleton.mp (hVm_eq ▸ h3_ne.choose_spec)
          rw [dif_pos h1_ne]
          simp only [h1_ch, dif_pos h2_ne, h2_ch, dif_pos h3_ne, h3_ch]; rfl
        rw [hpeel_eq]
        simp only [validA, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨vm, mem_gComp_self F vm⟩, fun h0 => hvm1 ?_⟩
        have : vm ∈ cycVerts E ∩ gComp F 0 :=
          Finset.mem_inter.mpr ⟨hvm_cv, (mem_gComp_iff F 0 vm).mpr (gReach_symm ((mem_gComp_iff F vm 0).mp h0))⟩
        rw [hv1_sing, Finset.mem_singleton] at this; exact this
      · rintro ⟨_, _, h, _⟩; exact h
    · intro A₁ _ A₂ _ hne
      refine Finset.disjoint_left.mpr fun p h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart]
  -- Group validA by k = A.card - 1 ∈ range n!
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun A : Finset (Fin (n + 1)) => A.card - 1) (t := Finset.range n)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hconst : ∑ A ∈ validA.filter (fun A => A.card - 1 = k),
        (((orientedUnicyclic n).filter fun p => 4 ≤ (cycEdges p.1).card).filter fun p => longPeelSet p = A).card =
        (validA.filter (fun A => A.card - 1 = k)).card *
          ((orientedUnicyclic (n - 1 - k)).card * (k + 1) ^ k) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun A hA => ?_
      simp only [validA, Finset.mem_filter, Finset.mem_univ, true_and] at hA
      have hpos : 1 ≤ A.card := Finset.card_pos.mpr hA.1.1
      exact orientedUnicyclic_long_fiber n k hk A hA.1.2 (by omega)
    rw [hconst, ← mul_assoc]
    congr 2
    have hpow : validA.filter (fun A => A.card - 1 = k) =
        Finset.powersetCard (k + 1) ((Finset.univ : Finset (Fin (n + 1))).erase 0) := by
      ext A; simp only [validA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hne, h0A⟩, hcard⟩
        have hpos : 1 ≤ A.card := Finset.card_pos.mpr hne
        exact ⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => h0A (h ▸ hx), Finset.mem_univ x⟩, by omega⟩
      · rintro ⟨hsub, hcard⟩
        exact ⟨⟨Finset.card_pos.mp (by omega), fun h0 => (Finset.mem_erase.mp (hsub h0)).1 rfl⟩, by omega⟩
    rw [hpow, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (n + 1))),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  · intro A hA
    simp only [validA, Finset.mem_filter, Finset.mem_univ, true_and] at hA
    have hpos : 1 ≤ A.card := Finset.card_pos.mpr hA.1
    have hsub : A ⊆ (Finset.univ : Finset (Fin (n + 1))).erase 0 :=
      fun x hx => Finset.mem_erase.mpr ⟨fun h => hA.2 (h ▸ hx), Finset.mem_univ x⟩
    have hle : A.card ≤ n := by
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (n + 1))), Finset.card_univ, Fintype.card_fin] at this
      omega
    exact Finset.mem_range.mpr (by omega)

/-- Master recurrence for `2 * |noLoopUnicyclic (n + 1)|`:
    `2 * |noLoopUnicyclic (n + 1)| = tripleCount n + ∑_{k=0}^{n-1} C(n, k + 1) * (2 * |noLoopUnicyclic (n - k)|) * (k + 1)^k`. -/
lemma noLoopUnicyclic_recurrence (n : ℕ) :
    2 * (noLoopUnicyclic (n + 1)).card =
      tripleCount n +
      ∑ k ∈ Finset.range n,
        n.choose (k + 1) * (2 * (noLoopUnicyclic (n - k)).card) * (k + 1) ^ k := by
  classical
  rw [← orientedUnicyclic_card n]
  have hsplit : (orientedUnicyclic n).card =
      ((orientedUnicyclic n).filter fun p => (cycEdges p.1).card = 3).card +
      ((orientedUnicyclic n).filter fun p => ¬ (cycEdges p.1).card = 3).card :=
    (Finset.card_filter_add_card_filter_not (s := orientedUnicyclic n) (p := fun p => (cycEdges p.1).card = 3)).symm
  have hge4 : (orientedUnicyclic n).filter (fun p => ¬ (cycEdges p.1).card = 3) =
      (orientedUnicyclic n).filter (fun p => 4 ≤ (cycEdges p.1).card) := by
    ext ⟨E, e⟩; simp only [Finset.mem_filter]
    refine and_congr_right fun hO => ?_
    simp only [orientedUnicyclic, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hO
    obtain ⟨_, hcardCV, hge3, _, _⟩ := noLoopUnicyclic_struct hO.1
    omega
  rw [hsplit, hge4, orientedUnicyclic_tri_card, orientedUnicyclic_long_card]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [orientedUnicyclic_card (n - 1 - k), show n - 1 - k + 1 = n - k by omega]


/-! ## Section 5: Exponential Generating Functions, Uniqueness, and Main Theorem -/

/-- Exponential generating function `∑ seq(n) x^n / n!` in `PowerSeries ℚ`. -/
noncomputable def egf (seq : ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => seq n / (Nat.factorial n : ℚ)

lemma coeff_egf (seq : ℕ → ℚ) (n : ℕ) :
    PowerSeries.coeff n (egf seq) = seq n / (Nat.factorial n : ℚ) :=
  PowerSeries.coeff_mk n _

lemma constantCoeff_egf (seq : ℕ → ℚ) :
    PowerSeries.constantCoeff (egf seq) = seq 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_egf]
  simp

lemma egf_mul (f g : ℕ → ℚ) :
    egf f * egf g =
      egf (fun n => ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * f k * g (n - k)) := by
  ext n
  rw [PowerSeries.coeff_mul, coeff_egf,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (egf f) * PowerSeries.coeff j (egf g)),
      Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_egf, coeff_egf]
  have hch : (n.choose k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ) = (Nat.factorial n : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hk_ne : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : (Nat.factorial (n - k) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn_ne : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hk_ne, hnk_ne, hn_ne]
  rw [← hch]; ring

lemma egf_deriv (f : ℕ → ℚ) :
    PowerSeries.derivative ℚ (egf f) = egf (fun n => f (n + 1)) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_egf, coeff_egf, Nat.factorial_succ]
  push_cast
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [h1, h2]

lemma eq_of_deriv_eq_and_const {f g : PowerSeries ℚ}
    (h0 : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g)
    (hd : PowerSeries.derivative ℚ f = PowerSeries.derivative ℚ g) : f = g := by
  ext n
  cases n with
  | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using h0
  | succ n =>
    have h := congrArg (PowerSeries.coeff n) hd
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at h
    have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
    exact mul_right_cancel₀ hne h

/-- ODE uniqueness: if `constantCoeff G₁ = constantCoeff G₂` and `D G₁ = D U * G₁`, `D G₂ = D U * G₂`, then `G₁ = G₂`. -/
lemma eq_of_ode {U G₁ G₂ : PowerSeries ℚ}
    (h0 : PowerSeries.constantCoeff G₁ = PowerSeries.constantCoeff G₂)
    (h1 : PowerSeries.derivative ℚ G₁ = PowerSeries.derivative ℚ U * G₁)
    (h2 : PowerSeries.derivative ℚ G₂ = PowerSeries.derivative ℚ U * G₂) : G₁ = G₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have hd1 := congrArg (PowerSeries.coeff n) h1
      have hd2 := congrArg (PowerSeries.coeff n) h2
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (PowerSeries.derivative ℚ U) * PowerSeries.coeff j G₁)] at hd1
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (PowerSeries.derivative ℚ U) * PowerSeries.coeff j G₂)] at hd2
      have hsum : ∑ k ∈ Finset.range (n + 1),
            PowerSeries.coeff k (PowerSeries.derivative ℚ U) * PowerSeries.coeff (n - k) G₁ =
          ∑ k ∈ Finset.range (n + 1),
            PowerSeries.coeff k (PowerSeries.derivative ℚ U) * PowerSeries.coeff (n - k) G₂ := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [ih (n - k) (by have := Finset.mem_range.mp hk; omega)]
      have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
      exact mul_right_cancel₀ hne (hd1.trans (hsum.trans hd2.symm))

lemma hasSubst_of_const_zero {U : PowerSeries ℚ} (hU : PowerSeries.constantCoeff U = 0) :
    PowerSeries.HasSubst U :=
  PowerSeries.HasSubst.of_constantCoeff_zero hU

lemma constantCoeff_subst_exp {U : PowerSeries ℚ} (hU : PowerSeries.constantCoeff U = 0) :
    PowerSeries.constantCoeff (PowerSeries.subst U (PowerSeries.exp ℚ)) = 1 := by
  have hs := hasSubst_of_const_zero hU
  change MvPowerSeries.coeff 0 (PowerSeries.subst U (PowerSeries.exp ℚ)) = 1
  rw [PowerSeries.coeff_subst hs, finsum_eq_single _ 0]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp]
  · intro d hd
    have h0 : MvPowerSeries.coeff (0 : Unit →₀ ℕ) (U ^ d) = 0 := by
      change PowerSeries.constantCoeff (U ^ d) = 0
      rw [map_pow, hU, zero_pow hd]
    rw [h0, smul_zero]

lemma eq_subst_exp_of_ode {U G : PowerSeries ℚ}
    (hU : PowerSeries.constantCoeff U = 0)
    (h0 : PowerSeries.constantCoeff G = 1)
    (hd : PowerSeries.derivative ℚ G = PowerSeries.derivative ℚ U * G) :
    G = PowerSeries.subst U (PowerSeries.exp ℚ) := by
  have hs := hasSubst_of_const_zero hU
  refine eq_of_ode (U := U) ?_ hd ?_
  · rw [h0, constantCoeff_subst_exp hU]
  · rw [PowerSeries.derivative_subst hs, PowerSeries.derivative_exp, mul_comm]

/-- Our concrete EGFs in `PowerSeries ℚ`. -/
noncomputable def T₀ : PowerSeries ℚ := egf (fun n => if n = 0 then 0 else (n : ℚ) ^ (n - 1))
noncomputable def R₀ : PowerSeries ℚ := egf (fun n => ((treeSet (n + 1)).card : ℚ))
noncomputable def F₀ : PowerSeries ℚ := egf (fun n => ((forestSet n).card : ℚ))
noncomputable def A₀ : PowerSeries ℚ := egf (fun n => ((polySet n).card : ℚ))
noncomputable def I₀ : PowerSeries ℚ := egf (fun n => ((intSet n).card : ℚ))
noncomputable def N₀ : PowerSeries ℚ := egf (fun n => (n : ℚ) ^ n)
noncomputable def C₀ : PowerSeries ℚ := egf (fun n => ((choosableSet n).card : ℚ))

lemma constantCoeff_T₀ : PowerSeries.constantCoeff T₀ = 0 := by
  simp [T₀, constantCoeff_egf]

lemma treeSet_one_card : (treeSet 1).card = 1 := by
  have := cayley_formula (n := 1) le_rfl
  simpa using this

lemma T₀_eq_X_mul_R₀ : T₀ = PowerSeries.X * R₀ := by
  ext n
  cases n with
  | zero =>
    rw [T₀, coeff_egf, PowerSeries.coeff_zero_X_mul]
    simp
  | succ n =>
    rw [T₀, R₀, PowerSeries.coeff_succ_X_mul, coeff_egf, coeff_egf, Nat.factorial_succ]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hcf : ((n + 1 : ℕ) : ℚ) * ((treeSet (n + 1)).card : ℚ) = ((n + 1 : ℕ) : ℚ) ^ n := by
      exact_mod_cast cayley_formula (Nat.succ_pos n)
    push_cast at hcf ⊢
    have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have h2 : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [h1, h2]
    linarith

lemma T₀_eq_X_mul_exp_T₀ : T₀ = PowerSeries.X * PowerSeries.subst T₀ (PowerSeries.exp ℚ) := by
  have hR_ode : PowerSeries.derivative ℚ R₀ = PowerSeries.derivative ℚ T₀ * R₀ := by
    rw [R₀, T₀, egf_deriv, egf_deriv, egf_mul]
    congr 1; funext n
    have hrec := treeSet_recurrence n
    have hq : ((treeSet (n + 2)).card : ℚ) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℚ) * (((k + 1 : ℕ) : ℚ) * ((treeSet (k + 1)).card : ℚ)) * ((treeSet (n + 1 - k)).card : ℚ) := by
      exact_mod_cast hrec
    rw [hq]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hcf : ((k + 1 : ℕ) : ℚ) * ((treeSet (k + 1)).card : ℚ) = ((k + 1 : ℕ) : ℚ) ^ k := by
      exact_mod_cast cayley_formula (Nat.succ_pos k)
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hcf, show n + 1 - k = n - k + 1 by omega]
    simp
  have hR0 : PowerSeries.constantCoeff R₀ = 1 := by
    simp [R₀, constantCoeff_egf, treeSet_one_card]
  have hR_exp : R₀ = PowerSeries.subst T₀ (PowerSeries.exp ℚ) :=
    eq_subst_exp_of_ode constantCoeff_T₀ hR0 hR_ode
  conv_lhs => rw [T₀_eq_X_mul_R₀, hR_exp]

lemma deriv_T₀_mul_one_sub : PowerSeries.derivative ℚ T₀ * (1 - T₀) = R₀ := by
  have hR_ode : PowerSeries.derivative ℚ R₀ = PowerSeries.derivative ℚ T₀ * R₀ := by
    have hR0 : PowerSeries.constantCoeff R₀ = 1 := by simp [R₀, constantCoeff_egf, treeSet_one_card]
    have hR_exp : R₀ = PowerSeries.subst T₀ (PowerSeries.exp ℚ) := by
      have h1 := T₀_eq_X_mul_R₀.symm.trans T₀_eq_X_mul_exp_T₀
      ext n
      have h2 := congrArg (PowerSeries.coeff (n + 1)) h1
      simpa [PowerSeries.coeff_succ_X_mul] using h2
    rw [hR_exp, PowerSeries.derivative_subst (hasSubst_of_const_zero constantCoeff_T₀),
        PowerSeries.derivative_exp, mul_comm]
  have hd : PowerSeries.derivative ℚ T₀ = R₀ + PowerSeries.X * PowerSeries.derivative ℚ R₀ := by
    conv_lhs => rw [T₀_eq_X_mul_R₀]
    rw [Derivation.leibniz, PowerSeries.derivative_X]
    simp only [smul_eq_mul, mul_one]
    ring
  rw [hR_ode] at hd
  have h2 : PowerSeries.X * (PowerSeries.derivative ℚ T₀ * R₀) = PowerSeries.derivative ℚ T₀ * T₀ := by
    rw [T₀_eq_X_mul_R₀]; ring
  rw [h2] at hd
  calc PowerSeries.derivative ℚ T₀ * (1 - T₀)
      = PowerSeries.derivative ℚ T₀ - PowerSeries.derivative ℚ T₀ * T₀ := by ring
    _ = R₀ := sub_eq_of_eq_add hd

lemma N₀_mul_one_sub_T₀ : N₀ * (1 - T₀) = 1 := by
  have hXT : PowerSeries.X * PowerSeries.derivative ℚ T₀ = N₀ - 1 := by
    ext n
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, map_sub, N₀, coeff_egf, PowerSeries.coeff_one]
      simp
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, map_sub, PowerSeries.coeff_one,
          if_neg (Nat.succ_ne_zero n), sub_zero, T₀, N₀, coeff_egf, coeff_egf]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      push_cast; rw [pow_succ]; ring
  have h1 : PowerSeries.X * (PowerSeries.derivative ℚ T₀ * (1 - T₀)) = PowerSeries.X * R₀ :=
    congrArg (PowerSeries.X * ·) deriv_T₀_mul_one_sub
  rw [← mul_assoc, hXT, ← T₀_eq_X_mul_R₀] at h1
  calc N₀ * (1 - T₀) = (N₀ - 1) * (1 - T₀) + (1 - T₀) := by ring
    _ = T₀ + (1 - T₀) := by rw [h1]
    _ = 1 := by ring

lemma F₀_eq_exp :
    F₀ = PowerSeries.subst (T₀ - PowerSeries.C (1 / 2 : ℚ) * T₀ ^ 2) (PowerSeries.exp ℚ) := by
  let U_tree : PowerSeries ℚ := egf (fun n => if n = 0 then 0 else ((treeSet n).card : ℚ))
  have hU_eq : U_tree = T₀ - PowerSeries.C (1 / 2 : ℚ) * T₀ ^ 2 := by
    apply eq_of_deriv_eq_and_const
    · simp [U_tree, constantCoeff_egf, constantCoeff_T₀]
    · have h1 : PowerSeries.derivative ℚ U_tree = R₀ := by
        rw [egf_deriv]; rfl
      have h2 : PowerSeries.derivative ℚ (T₀ - PowerSeries.C (1 / 2 : ℚ) * T₀ ^ 2) =
          PowerSeries.derivative ℚ T₀ * (1 - T₀) := by
        rw [map_sub, Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
            sq, Derivation.leibniz]
        simp only [smul_eq_mul]
        have hC : PowerSeries.C (1 / 2 : ℚ) * (PowerSeries.C 2) = 1 := by
          rw [← map_mul]; norm_num
        have : PowerSeries.C (1 / 2 : ℚ) * (T₀ * PowerSeries.derivative ℚ T₀ + T₀ * PowerSeries.derivative ℚ T₀) =
            T₀ * PowerSeries.derivative ℚ T₀ := by
          have h2eq : T₀ * PowerSeries.derivative ℚ T₀ + T₀ * PowerSeries.derivative ℚ T₀ =
              PowerSeries.C 2 * (T₀ * PowerSeries.derivative ℚ T₀) := by
            rw [map_ofNat]; ring
          rw [h2eq, ← mul_assoc, hC, one_mul]
        rw [this]; ring
      rw [h1, h2, deriv_T₀_mul_one_sub]
  have hF_ode : PowerSeries.derivative ℚ F₀ = PowerSeries.derivative ℚ U_tree * F₀ := by
    rw [F₀, egf_deriv, egf_deriv, egf_mul]
    congr 1; funext n
    have hrec := forestSet_recurrence n
    have hq : ((forestSet (n + 1)).card : ℚ) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℚ) * ((treeSet (k + 1)).card : ℚ) * ((forestSet (n - k)).card : ℚ) := by
      exact_mod_cast hrec
    rw [hq]
    refine Finset.sum_congr rfl fun k _ => by simp
  rw [hU_eq] at hF_ode
  refine eq_subst_exp_of_ode ?_ ?_ hF_ode
  · simp [constantCoeff_T₀]
  · simp [F₀, constantCoeff_egf, forestSet_zero_card]

lemma A₀_sq_mul_eq_F₀ : A₀ ^ 2 * (1 - T₀) = F₀ := by
  have hA_eq : A₀ = F₀ * I₀ := by
    rw [F₀, I₀, egf_mul, A₀]
    congr 1; funext n
    have h := polySet_card_eq_conv n
    have hq : ((polySet n).card : ℚ) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℚ) * ((permSet k).card : ℚ) * ((intSet (n - k)).card : ℚ) := by
      exact_mod_cast h
    rw [hq]
    refine Finset.sum_congr rfl fun k _ => by rw [permSet_card_eq_forestSet_card]
  have hN_eq : N₀ = A₀ * I₀ := by
    rw [A₀, I₀, egf_mul, N₀]
    congr 1; funext n
    exact_mod_cast pow_self_eq_conv n
  calc A₀ ^ 2 * (1 - T₀) = (F₀ * I₀) * A₀ * (1 - T₀) := by rw [sq, ← hA_eq]
    _ = F₀ * (A₀ * I₀) * (1 - T₀) := by ring
    _ = F₀ * (N₀ * (1 - T₀)) := by rw [← hN_eq]; ring
    _ = F₀ := by rw [N₀_mul_one_sub_T₀, mul_one]

lemma C₀_sq_mul_eq_F₀ : C₀ ^ 2 * (1 - T₀) = F₀ := by
  let U_ch : PowerSeries ℚ := egf (fun n => if n = 0 then 0 else ((unicyclicSet n).card : ℚ))
  let Q₀ : PowerSeries ℚ := egf (fun n => (2 * (noLoopUnicyclic (n + 1)).card : ℚ))
  have hC_ode : PowerSeries.derivative ℚ C₀ = PowerSeries.derivative ℚ U_ch * C₀ := by
    rw [C₀, egf_deriv, egf_deriv, egf_mul]
    congr 1; funext n
    have hrec := choosableSet_recurrence n
    have hq : ((choosableSet (n + 1)).card : ℚ) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℚ) * ((unicyclicSet (k + 1)).card : ℚ) * ((choosableSet (n - k)).card : ℚ) := by
      exact_mod_cast hrec
    rw [hq]
    refine Finset.sum_congr rfl fun k _ => by simp
  have h2U : 2 * PowerSeries.derivative ℚ U_ch = 2 * PowerSeries.derivative ℚ T₀ + Q₀ := by
    ext n
    rw [map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    -- Simpler: use map_ofNat / smul
    have h2C : (2 : PowerSeries ℚ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
    have hL : PowerSeries.coeff n (2 * PowerSeries.derivative ℚ U_ch) =
        2 * PowerSeries.coeff n (PowerSeries.derivative ℚ U_ch) := by
      rw [h2C, PowerSeries.coeff_C_mul]
    have hR : PowerSeries.coeff n (2 * PowerSeries.derivative ℚ T₀) =
        2 * PowerSeries.coeff n (PowerSeries.derivative ℚ T₀) := by
      rw [h2C, PowerSeries.coeff_C_mul]
    rw [← PowerSeries.coeff_mul, ← PowerSeries.coeff_mul, hL, hR, T₀]
    dsimp only [U_ch, Q₀]
    rw [egf_deriv, egf_deriv, coeff_egf, coeff_egf, coeff_egf]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hsp : ((unicyclicSet (n + 1)).card : ℚ) =
        ((n + 1 : ℕ) : ℚ) ^ n + ((noLoopUnicyclic (n + 1)).card : ℚ) := by
      have := unicyclicSet_card_split (n + 1)
      rw [loopUnicyclic_card] at this
      exact_mod_cast this
    rw [hsp]; push_cast; ring
  have hQ_eq : Q₀ = PowerSeries.derivative ℚ T₀ * T₀ ^ 2 + Q₀ * T₀ := by
    have hT2 : T₀ ^ 2 = egf (fun m => ∑ a ∈ Finset.Ico 1 m,
        (m.choose a : ℚ) * (a : ℚ) ^ (a - 1) * ((m - a : ℕ) : ℚ) ^ (m - a - 1)) := by
      rw [sq, T₀, egf_mul]
      congr 1; funext m
      -- Terms a = 0 and a = m vanish!
      cases m with
      | zero => simp
      | succ m =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.sub_self, ↓reduceIte, mul_zero, zero_mul, add_zero, Nat.sub_zero]
        have hIco : Finset.Ico 1 (m + 1) = (Finset.range m).image (· + 1) := by
          ext a; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨a - 1, by omega, by omega⟩
          · rintro ⟨b, hb, rfl⟩; omega
        rw [hIco, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hlt : b < m := Finset.mem_range.mp hb
        have hne : m + 1 - (b + 1) ≠ 0 := by omega
        simp only [Nat.succ_ne_zero, hne, ↓reduceIte, Nat.add_sub_cancel]; rfl
    have hDT_T2 : PowerSeries.derivative ℚ T₀ * T₀ ^ 2 = egf (fun n => (tripleCount n : ℚ)) := by
      rw [hT2, T₀, egf_deriv, egf_mul]
      congr 1; funext n
      unfold tripleCount; push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hQ_T : Q₀ * T₀ = egf (fun n => ∑ k ∈ Finset.range n,
        (n.choose (k + 1) : ℚ) * (2 * ((noLoopUnicyclic (n - k)).card : ℚ)) * (((k + 1 : ℕ) : ℚ) ^ k)) := by
      dsimp only [Q₀]
      rw [T₀, egf_mul]
      congr 1; funext n
      cases n with
      | zero => simp
      | succ n =>
        rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, ↓reduceIte, mul_zero, add_zero]
        -- Reverse index: j = n - k (so n + 1 - j = k + 1)!
        refine Finset.sum_nbij (fun j => n - j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂; dsimp only at heq; omega
        · intro k hk; simp only [Finset.mem_coe, Finset.mem_range] at hk
          exact ⟨n - k, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
        · intro j hj; simp only [Finset.mem_range] at hj
          have hne : n + 1 - j ≠ 0 := by omega
          have hch : (n + 1).choose j = (n + 1).choose (n - j + 1) := by
            rw [← Nat.choose_symm (by omega : j ≤ n + 1)]; congr 1; omega
          have h1 : n + 1 - j = n - j + 1 := by omega
          have h2 : n + 1 - (n - j) = j + 1 := by omega
          rw [if_neg hne, hch, h1, h2, Nat.add_sub_cancel]
    rw [hDT_T2, hQ_T]
    ext n
    rw [map_add]
    dsimp only [Q₀]
    rw [coeff_egf, coeff_egf, coeff_egf, ← add_div]
    congr 1
    have hrec := noLoopUnicyclic_recurrence n
    exact_mod_cast hrec
  have hQ_mul : Q₀ * (1 - T₀) = PowerSeries.derivative ℚ T₀ * T₀ ^ 2 := by
    calc Q₀ * (1 - T₀) = Q₀ - Q₀ * T₀ := by ring
      _ = PowerSeries.derivative ℚ T₀ * T₀ ^ 2 := sub_eq_of_eq_add hQ_eq
  have h2U_mul : 2 * PowerSeries.derivative ℚ U_ch * (1 - T₀) =
      (2 - 2 * T₀ + T₀ ^ 2) * PowerSeries.derivative ℚ T₀ := by
    rw [h2U, add_mul, hQ_mul]; ring
  -- Now check the ODE for G := C₀ ^ 2 * (1 - T₀)!
  have hG_ode : PowerSeries.derivative ℚ (C₀ ^ 2 * (1 - T₀)) =
      PowerSeries.derivative ℚ (T₀ - PowerSeries.C (1 / 2 : ℚ) * T₀ ^ 2) * (C₀ ^ 2 * (1 - T₀)) := by
    have hDC2 : PowerSeries.derivative ℚ (C₀ ^ 2) = 2 * C₀ * PowerSeries.derivative ℚ C₀ := by
      rw [sq, Derivation.leibniz]; simp only [smul_eq_mul]; ring
    have hDL : PowerSeries.derivative ℚ (C₀ ^ 2 * (1 - T₀)) =
        C₀ ^ 2 * (2 * PowerSeries.derivative ℚ U_ch * (1 - T₀) - PowerSeries.derivative ℚ T₀) := by
      rw [Derivation.leibniz, hDC2, map_sub, Derivation.map_one_eq_zero, zero_sub, hC_ode]
      simp only [smul_eq_mul]; ring
    have hDU : PowerSeries.derivative ℚ (T₀ - PowerSeries.C (1 / 2 : ℚ) * T₀ ^ 2) =
        PowerSeries.derivative ℚ T₀ * (1 - T₀) := by
      rw [map_sub, Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
          sq, Derivation.leibniz]
      simp only [smul_eq_mul]
      have hC : PowerSeries.C (1 / 2 : ℚ) * PowerSeries.C 2 = 1 := by rw [← map_mul]; norm_num
      have : PowerSeries.C (1 / 2 : ℚ) * (T₀ * PowerSeries.derivative ℚ T₀ + T₀ * PowerSeries.derivative ℚ T₀) =
          T₀ * PowerSeries.derivative ℚ T₀ := by
        have h2eq : T₀ * PowerSeries.derivative ℚ T₀ + T₀ * PowerSeries.derivative ℚ T₀ =
            PowerSeries.C 2 * (T₀ * PowerSeries.derivative ℚ T₀) := by rw [map_ofNat]; ring
        rw [h2eq, ← mul_assoc, hC, one_mul]
      rw [this]; ring
    rw [hDL, h2U_mul, hDU]; ring
  have hG0 : PowerSeries.constantCoeff (C₀ ^ 2 * (1 - T₀)) = 1 := by
    simp [C₀, constantCoeff_egf, choosableSet_zero_card, constantCoeff_T₀]
  rw [F₀_eq_exp]
  exact eq_subst_exp_of_ode (by simp [constantCoeff_T₀]) hG0 hG_ode

/-- Uniqueness of `T` satisfying `constantCoeff T = 0` and `T = X * subst T (exp ℚ)`. -/
lemma eq_T₀_of_fixed_point {T : PowerSeries ℚ}
    (hT0 : PowerSeries.constantCoeff T = 0)
    (hTeq : T = PowerSeries.X * PowerSeries.subst T (PowerSeries.exp ℚ)) : T = T₀ := by
  have hcoeff_pow : ∀ (n d : ℕ) (f g : PowerSeries ℚ),
      PowerSeries.constantCoeff f = 0 → PowerSeries.constantCoeff g = 0 →
      (∀ k ≤ n, PowerSeries.coeff k f = PowerSeries.coeff k g) →
      PowerSeries.coeff n (f ^ d) = PowerSeries.coeff n (g ^ d) := by
    intro n d f g hf0 hg0 hfg
    induction d generalizing n with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (f ^ d) * PowerSeries.coeff j f),
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (g ^ d) * PowerSeries.coeff j g)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [ih k (fun j hj => hfg j (hj.trans hkn)), hfg (n - k) (Nat.sub_le n k)]
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hT0, constantCoeff_T₀]
    | succ n =>
      rw [hTeq, T₀_eq_X_mul_exp_T₀, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
      change MvPowerSeries.coeff (Finsupp.single () n) (PowerSeries.subst T (PowerSeries.exp ℚ)) =
             MvPowerSeries.coeff (Finsupp.single () n) (PowerSeries.subst T₀ (PowerSeries.exp ℚ))
      rw [PowerSeries.coeff_subst (hasSubst_of_const_zero hT0),
          PowerSeries.coeff_subst (hasSubst_of_const_zero constantCoeff_T₀)]
      refine finsum_congr fun d => ?_
      congr 1
      exact hcoeff_pow n d T T₀ hT0 constantCoeff_T₀ (fun k hk => ih k (Nat.lt_succ_of_le hk))

/-- Uniqueness of `E` satisfying `constantCoeff E = 1` and `E ^ 2 * (1 - T) = F`. -/
lemma eq_of_sq_mul_eq {T E₁ E₂ : PowerSeries ℚ}
    (hT0 : PowerSeries.constantCoeff T = 0)
    (h1 : PowerSeries.constantCoeff E₁ = 1)
    (h2 : PowerSeries.constantCoeff E₂ = 1)
    (heq : E₁ ^ 2 * (1 - T) = E₂ ^ 2 * (1 - T)) : E₁ = E₂ := by
  have hu1 : IsUnit (1 - T) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [hT0]
  have hsq : E₁ ^ 2 = E₂ ^ 2 := hu1.mul_right_cancel heq
  have hfac : (E₁ - E₂) * (E₁ + E₂) = 0 := by
    calc (E₁ - E₂) * (E₁ + E₂) = E₁ ^ 2 - E₂ ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  have hu2 : IsUnit (E₁ + E₂) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [h1, h2]
  have hsub : E₁ - E₂ = 0 := hu2.mul_right_cancel (by rw [hfac, zero_mul])
  exact sub_eq_zero.mp hsub

lemma polySet_zero_card : (polySet 0).card = 1 := by
  classical
  have heq : polySet 0 = {Fin.elim0} := by
    ext y; simp only [polySet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; funext i; exact Fin.elim0 i
    · rintro rfl S
      have : S = ∅ := Finset.eq_empty_of_isEmpty S
      rw [this, Finset.sum_empty, Finset.card_empty, bound_zero]
  rw [heq, Finset.card_singleton]

lemma A₀_eq_C₀ : A₀ = C₀ :=
  eq_of_sq_mul_eq constantCoeff_T₀
    (by simp [A₀, constantCoeff_egf, polySet_zero_card])
    (by simp [C₀, constantCoeff_egf, choosableSet_zero_card])
    (A₀_sq_mul_eq_F₀.trans C₀_sq_mul_eq_F₀.symm)

end OeisA333331Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a333331.main := by
  constructor
  · intro n hn
    rw [OeisA333331Proof.a_eq_polySet_card hn, OeisA333331Proof.choosable_eq_choosableSet_card]
    have h := congrArg (PowerSeries.coeff n) OeisA333331Proof.A₀_eq_C₀
    rw [OeisA333331Proof.A₀, OeisA333331Proof.C₀, OeisA333331Proof.coeff_egf, OeisA333331Proof.coeff_egf] at h
    have hne : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hq : ((OeisA333331Proof.polySet n).card : ℚ) = ((OeisA333331Proof.choosableSet n).card : ℚ) :=
      div_left_inj' hne |>.mp h
    exact_mod_cast hq
  · intro T E hT0 hTeq hE0 hEeq n hn
    have hT : T = OeisA333331Proof.T₀ := OeisA333331Proof.eq_T₀_of_fixed_point hT0 hTeq
    subst hT
    have hE : E = OeisA333331Proof.A₀ :=
      OeisA333331Proof.eq_of_sq_mul_eq OeisA333331Proof.constantCoeff_T₀ hE0
        (by simp [OeisA333331Proof.A₀, OeisA333331Proof.constantCoeff_egf, OeisA333331Proof.polySet_zero_card])
        (hEeq.trans (OeisA333331Proof.F₀_eq_exp.symm.trans OeisA333331Proof.A₀_sq_mul_eq_F₀.symm))
    rw [hE, OeisA333331Proof.a_eq_polySet_card hn, OeisA333331Proof.A₀, OeisA333331Proof.coeff_egf]
    have hne : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    exact (mul_div_cancel₀ _ hne).symm
