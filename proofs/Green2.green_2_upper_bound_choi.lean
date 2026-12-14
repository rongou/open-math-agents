import FormalConjectures.GreensOpenProblems.«2»

/-!
Ruzsa-type construction, restructured. Points (i, x) with layer i < R and x in [0, M)^d, encoded
injectively in Z via `finFunctionFinEquiv` applied to the base-B digit vector 2^i * (1, x).
Weight i + 4|x|^2; A is the code image of a weight-down-closed set of n light points (built by
upward induction). A restricted-sum-avoiding K meets each class (layer, parities of x) at most
once: two distinct points of one class sum to the code of the midpoint on layer i+1, which is
strictly lighter, hence in A. So M(A) <= R * 2^d. Parameters d = sqrt(log2 n) + 1, M = 2^d,
R = 4 * 2^(3d) give M(A) <= 2^(4d+2) <= n^(2/5), with o = 0.
Reused from the incumbent: the overall construction (layers 2^i, midpoint on the next layer,
parity classes, weight with squared norm, down-closed n-subset, digit encoding, choice o = 0).
-/

open Filter Finset Real

theorem OMA.solution : type_of% @Green2.green_2_upper_bound_choi := by
  classical
  have hfin {n d M R : ℕ} (hM : 0 < M) (hn : n ≤ M ^ d) (hR : 4 * d * M ^ 2 < R) :
      ∃ A : Finset ℤ, A.card = n ∧ Green2.maxRestrictedSumAvoidingSubsetSize A ≤ R * 2 ^ d := by
    let L := Fin R × (Fin d → Fin M)
    let wt (p : L) : ℕ := p.1 + 4 * ∑ l, (p.2 l : ℕ) ^ 2
    let row (p : L) (j : Fin (d + 1)) : Fin (2 ^ R * (M + 2)) :=
      ⟨2 ^ p.1.1 * Matrix.vecCons 1 (fun l => (p.2 l : ℕ)) j,
        Nat.mul_lt_mul'' (Nat.pow_lt_pow_right one_lt_two p.1.2) (by cases j using Fin.cases <;> simp; omega)⟩
    let code (p : L) : ℤ := (finFunctionFinEquiv (row p) : ℕ)
    have hcinj : Function.Injective code := fun p q h => by
      have h j := congrArg Fin.val (congrFun (finFunctionFinEquiv.injective (Fin.ext (Nat.cast_inj.1 h))) j)
      have h0 : p.1 = q.1 := Fin.ext (by simpa [row] using h 0)
      exact Prod.ext h0 (funext fun j => Fin.ext (by simpa [row, h0] using h j.succ))
    let s := univ.filter fun p : L => wt p < R
    have hseg : ∀ m ≤ s.card, ∃ t ⊆ s, t.card = m ∧ ∀ p ∈ t, ∀ q ∈ s, wt q < wt p → q ∈ t := by
      intro m; induction m with
      | zero => exact fun _ => ⟨∅, by simp⟩
      | succ m ih =>
        intro hm; obtain ⟨t, hts, rfl, hd⟩ := ih (by omega)
        obtain ⟨w, hw, hmin⟩ := exists_min_image (s \ t) wt (sdiff_nonempty.2 fun h => by have := card_le_card h; omega)
        rw [Finset.mem_sdiff] at hw
        refine ⟨insert w t, insert_subset hw.1 hts, card_insert_of_notMem hw.2, fun p hp q hq h => mem_insert_of_mem (by_contra fun hqt => ?_)⟩
        rcases mem_insert.1 hp with rfl | hp
        · exact not_lt.2 (hmin q (Finset.mem_sdiff.2 ⟨hq, hqt⟩)) h
        · exact hqt (hd p hp q hq h)
    obtain ⟨t, ht, htn, hdown⟩ := hseg n (hn.trans (by
      simpa using card_le_card_of_injOn (s := univ) (t := s) (fun x : Fin d → Fin M => ((⟨0, (Nat.zero_le _).trans_lt hR⟩ : Fin R), x))
        (fun x _ => by
          have := sum_le_sum fun l (_ : l ∈ univ) => Nat.pow_le_pow_left (x l).2.le 2
          simp at this; simp [s, wt]; linarith)
        fun _ _ _ _ h => congrArg Prod.snd h))
    refine ⟨t.image code, (card_image_of_injective _ hcinj).trans htn, Finset.sup_le fun K hK => ?_⟩
    obtain ⟨hKA, hdis⟩ := mem_filter.1 hK
    have : Nonempty L := ⟨(⟨0, (Nat.zero_le _).trans_lt hR⟩, fun _ => ⟨0, hM⟩)⟩
    refine (card_le_card_of_injOn (fun b => (fun p : L => (p.1, fun j => Even (p.2 j).1)) (Function.invFun code b))
      (fun _ _ => mem_univ _) ?_).trans (by simp)
    intro a ha b hb heq
    obtain ⟨⟨i, x⟩, hpt, rfl⟩ := mem_image.1 (mem_powerset.1 hKA ha)
    obtain ⟨⟨i', y⟩, hqt, rfl⟩ := mem_image.1 (mem_powerset.1 hKA hb)
    simp only [Function.leftInverse_invFun hcinj _, Prod.mk.injEq] at heq
    obtain ⟨rfl, hpar⟩ := heq
    by_contra hne
    have hz (l) : 2 * ((x l + y l : ℕ) / 2) = x l + y l := by
      have := congrFun hpar l; simp [Nat.even_iff] at this; omega
    obtain ⟨j, hj⟩ := Function.ne_iff.1 fun h : x = y => hne (by rw [h])
    have hS := sum_lt_sum (s := univ) (f := fun l => 2 * ((x l + y l : ℕ) / 2) ^ 2) (g := fun l => (x l : ℕ) ^ 2 + (y l : ℕ) ^ 2)
      (fun l _ => by nlinarith [hz l, sq_nonneg ((x l : ℤ) - y l)])
      ⟨j, mem_univ _, by rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with h | h <;> nlinarith [hz j]⟩
    rw [← mul_sum, sum_add_distrib] at hS
    have := (mem_filter.1 (ht hpt)).2
    have := (mem_filter.1 (ht hqt)).2
    simp only [wt] at *
    let r : L := (⟨i + 1, by omega⟩, fun l => ⟨(x l + y l) / 2, by omega⟩)
    have hw : wt r < wt (i, x) ∨ wt r < wt (i, y) := by simp only [wt, r]; omega
    have hrs : r ∈ s := mem_filter.2 ⟨mem_univ _, by simp only [wt] at hw ⊢; omega⟩
    have hrt : r ∈ t := by rcases hw with h | h; exacts [hdown _ hpt r hrs h, hdown _ hqt r hrs h]
    have hrc : code r = code (i, x) + code (i, y) := by
      have e (j) : (row r j : ℕ) = row (i, x) j + row (i, y) j := by
        cases j using Fin.cases
        · simp [row, r, pow_succ, mul_two]
        · simp [row, r, pow_succ, mul_assoc, hz, mul_add]
      simp [code, e, add_mul, sum_add_distrib]
    exact disjoint_left.1 hdis (hrc ▸ mem_image.2 ⟨(code (i, x), code (i, y)), mem_offDiag.2 ⟨ha, hb, hne⟩, rfl⟩) (mem_image_of_mem code hrt)
  refine ⟨fun _ => 0, tendsto_const_nhds, ?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ 400)] with n hn
  have h2 := Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.1 (Nat.one_le_two_pow.trans hn))
  have h3 := Nat.lt_pow_succ_log_self one_lt_two n
  have hk := Nat.le_log_of_pow_le one_lt_two hn
  generalize Nat.log 2 n = k at *
  have h4 := Nat.lt_succ_sqrt k
  have := Nat.sqrt_le' k
  have := Nat.le_sqrt.2 (by omega : 20 * 20 ≤ k)
  generalize Nat.sqrt k = s at *
  obtain ⟨A, hA, hb⟩ := hfin (d := s + 1) (by positivity) (M := 2 ^ (s + 1)) (R := 4 * 2 ^ (3 * (s + 1)))
    (h3.le.trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos h4))
    (calc 4 * (s + 1) * (2 ^ (s + 1)) ^ 2 < 4 * 2 ^ (s + 1) * (2 ^ (s + 1)) ^ 2 := by gcongr; exact Nat.lt_two_pow_self
      _ = _ := by ring)
  refine ⟨A, hA, ?_⟩
  simp only [hA, add_zero]
  have h7 : ((5 * (4 * (s + 1) + 2) : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 5 * (4 * (s + 1) + 2) ≤ 2 * k)
  push_cast at h7
  calc (Green2.maxRestrictedSumAvoidingSubsetSize A : ℝ) ≤ (2 : ℝ) ^ ((4 * (s + 1) + 2 : ℕ) : ℝ) := by
        rw [rpow_natCast]; exact_mod_cast hb.trans (le_of_eq (by ring))
    _ ≤ (2 : ℝ) ^ ((2 / 5 : ℝ) * k) := rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
    _ = ((2 : ℝ) ^ k) ^ (2 / 5 : ℝ) := by rw [mul_comm, rpow_mul (by norm_num), rpow_natCast]
    _ ≤ (n : ℝ) ^ (2 / 5 : ℝ) := rpow_le_rpow (by positivity) (by exact_mod_cast h2) (by norm_num)
