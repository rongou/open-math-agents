import OMAStatements.S_mo_230583

open OMA.S_mo_230583

private lemma partialSum_zero (r : ℕ) (s : Fin r → ℤ) :
    partialSum r s ⟨0, Nat.zero_lt_succ r⟩ = 0 := by
  unfold partialSum
  have h : Finset.univ.filter (fun i : Fin r => i.1 < 0) = ∅ := by
    ext i
    simp
  rw [h, Finset.sum_empty]

private lemma partialSum_last (r : ℕ) (s : Fin r → ℤ) :
    partialSum r s ⟨r, Nat.lt_succ_self r⟩ = ∑ i : Fin r, s i := by
  unfold partialSum
  have h : Finset.univ.filter (fun i : Fin r => i.1 < r) = Finset.univ := by
    ext i
    simp
  rw [h]

private lemma partialSum_step (r : ℕ) (s : Fin r → ℤ) (k : ℕ) (hk : k < r) :
    partialSum r s ⟨k + 1, Nat.succ_lt_succ hk⟩ =
      partialSum r s ⟨k, Nat.lt_succ_of_lt hk⟩ + s ⟨k, hk⟩ := by
  unfold partialSum
  have hset : Finset.univ.filter (fun i : Fin r => i.1 < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin r => i.1 < k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert]
  · ring
  · simp

private lemma partialSum_diff_bound (r : ℕ) (s : Fin r → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    ∀ (d a : ℕ) (hb : a + d ≤ r),
      -((d : ℤ)) ≤ partialSum r s ⟨a + d, Nat.lt_succ_of_le hb⟩ -
        partialSum r s ⟨a, Nat.lt_succ_of_le (by omega)⟩ ∧
      partialSum r s ⟨a + d, Nat.lt_succ_of_le hb⟩ -
        partialSum r s ⟨a, Nat.lt_succ_of_le (by omega)⟩ ≤ (d : ℤ) := by
  intro d
  induction d with
  | zero =>
    intro a hb
    simp
  | succ d ih =>
    intro a hb
    have hstep := partialSum_step r s (a + d) (by omega)
    have hih := ih a (by omega)
    have hval := hs ⟨a + d, by omega⟩
    have hcast : ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 := by omega
    have heq : (⟨a + (d + 1), Nat.lt_succ_of_le hb⟩ : Fin (r + 1)) =
        ⟨(a + d) + 1, Nat.succ_lt_succ (by omega)⟩ := by
      ext; dsimp; omega
    rw [heq, hstep, hcast]
    rcases hval with h1 | h1 <;> omega

private lemma partialSum_pair_bound (r : ℕ) (s : Fin r → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hsum : (∑ i : Fin r, s i) = 0)
    (x y : Fin (r + 1)) :
    2 * (partialSum r s x - partialSum r s y) ≤ (r : ℤ) := by
  have h0 : partialSum r s ⟨0, Nat.zero_lt_succ r⟩ = 0 := partialSum_zero r s
  have hr : partialSum r s ⟨r, Nat.lt_succ_self r⟩ = 0 := by
    rw [partialSum_last, hsum]
  rcases le_total x.1 y.1 with hxy | hyx
  · have h1 := partialSum_diff_bound r s hs (y.1 - x.1) x.1 (by omega)
    have h2 := partialSum_diff_bound r s hs x.1 0 (by omega)
    have h3 := partialSum_diff_bound r s hs (r - y.1) y.1 (by omega)
    have hx_self : (⟨x.1, Nat.lt_succ_of_le (by omega)⟩ : Fin (r + 1)) = x := by ext; rfl
    have hy_self : (⟨y.1, Nat.lt_succ_of_le (by omega)⟩ : Fin (r + 1)) = y := by ext; rfl
    have hx_eq : (⟨0 + x.1, Nat.lt_succ_of_le (by omega)⟩ : Fin (r + 1)) = x := by
      ext; dsimp; omega
    have hy_eq : (⟨x.1 + (y.1 - x.1), Nat.lt_succ_of_le (by omega)⟩ : Fin (r + 1)) = y := by
      ext; dsimp; omega
    have hr_eq : (⟨y.1 + (r - y.1), Nat.lt_succ_of_le (by omega)⟩ : Fin (r + 1)) =
        ⟨r, Nat.lt_succ_self r⟩ := by
      ext; dsimp; omega
    rw [hy_eq, hx_self] at h1
    rw [hx_eq, h0] at h2
    rw [hr_eq, hr, hy_self] at h3
    omega
  · have h1 := partialSum_diff_bound r s hs (x.1 - y.1) y.1 (by omega)
    have h2 := partialSum_diff_bound r s hs y.1 0 (by omega)
    have h3 := partialSum_diff_bound r s hs (r - x.1) x.1 (by omega)
    have hx_self : (⟨x.1, Nat.lt_succ_of_le (by omega)⟩ : Fin (r + 1)) = x := by ext; rfl
    have hy_self : (⟨y.1, Nat.lt_succ_of_le (by omega)⟩ : Fin (r + 1)) = y := by ext; rfl
    have hy_eq : (⟨0 + y.1, Nat.lt_succ_of_le (by omega)⟩ : Fin (r + 1)) = y := by
      ext; dsimp; omega
    have hx_eq : (⟨y.1 + (x.1 - y.1), Nat.lt_succ_of_le (by omega)⟩ : Fin (r + 1)) = x := by
      ext; dsimp; omega
    have hr_eq : (⟨x.1 + (r - x.1), Nat.lt_succ_of_le (by omega)⟩ : Fin (r + 1)) =
        ⟨r, Nat.lt_succ_self r⟩ := by
      ext; dsimp; omega
    rw [hx_eq, hy_self] at h1
    rw [hy_eq, h0] at h2
    rw [hr_eq, hr, hx_self] at h3
    omega

private lemma partialSum_alt (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ 2 * m),
      partialSum (2 * m) (fun i : Fin (2 * m) => if i.1 % 2 = 0 then (1 : ℤ) else -1)
        ⟨k, Nat.lt_succ_of_le hk⟩ = if k % 2 = 0 then 0 else 1 := by
  intro k
  induction k with
  | zero =>
    intro hk
    simpa using partialSum_zero (2 * m)
      (fun i : Fin (2 * m) => if i.1 % 2 = 0 then (1 : ℤ) else -1)
  | succ k ih =>
    intro hk
    rw [partialSum_step (2 * m) _ k (by omega), ih (by omega)]
    dsimp only
    split_ifs <;> omega

private lemma partialSum_blk (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ 2 * m),
      partialSum (2 * m) (fun i : Fin (2 * m) => if i.1 < m then (1 : ℤ) else -1)
        ⟨k, Nat.lt_succ_of_le hk⟩ = if k ≤ m then (k : ℤ) else (2 * m - k : ℤ) := by
  intro k
  induction k with
  | zero =>
    intro hk
    simpa using partialSum_zero (2 * m)
      (fun i : Fin (2 * m) => if i.1 < m then (1 : ℤ) else -1)
  | succ k ih =>
    intro hk
    rw [partialSum_step (2 * m) _ k (by omega), ih (by omega)]
    dsimp only
    split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_230583.main := by
  refine ⟨?_, ?_⟩
  · intro r s hs hsum
    unfold amplitude
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (partialSum r s)
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (partialSum r s)
    rw [hx, hy]
    exact partialSum_pair_bound r s hs hsum x y
  · intro m hm
    refine ⟨?_, ?_⟩
    · refine ⟨fun i => if i.1 % 2 = 0 then 1 else -1, ?_, ?_, ?_⟩
      · intro i; dsimp only; split_ifs <;> simp
      · rw [← partialSum_last]
        have h := partialSum_alt m (2 * m) le_rfl
        simpa using h
      · unfold amplitude
        have hsup : Finset.univ.sup' Finset.univ_nonempty
            (partialSum (2 * m) (fun i : Fin (2 * m) => if i.1 % 2 = 0 then 1 else -1)) = 1 := by
          apply le_antisymm
          · refine Finset.sup'_le _ _ (fun k _ => ?_)
            have h := partialSum_alt m k.1 (Nat.lt_succ_iff.mp k.2)
            rw [show (⟨k.1, Nat.lt_succ_of_le (Nat.lt_succ_iff.mp k.2)⟩ : Fin (2 * m + 1)) = k from rfl] at h
            rw [h]; split_ifs <;> omega
          · have h1 : (⟨1, by omega⟩ : Fin (2 * m + 1)) ∈ Finset.univ := Finset.mem_univ _
            have hle := Finset.le_sup'
              (partialSum (2 * m) (fun i : Fin (2 * m) => if i.1 % 2 = 0 then 1 else -1)) h1
            have h := partialSum_alt m 1 (by omega)
            rw [h] at hle
            exact hle
        have hinf : Finset.univ.inf' Finset.univ_nonempty
            (partialSum (2 * m) (fun i : Fin (2 * m) => if i.1 % 2 = 0 then 1 else -1)) = 0 := by
          apply le_antisymm
          · have h0 : (⟨0, Nat.zero_lt_succ (2 * m)⟩ : Fin (2 * m + 1)) ∈ Finset.univ := Finset.mem_univ _
            have hle := Finset.inf'_le
              (partialSum (2 * m) (fun i : Fin (2 * m) => if i.1 % 2 = 0 then 1 else -1)) h0
            rw [partialSum_zero] at hle
            exact hle
          · refine Finset.le_inf' _ _ (fun k _ => ?_)
            have h := partialSum_alt m k.1 (Nat.lt_succ_iff.mp k.2)
            rw [show (⟨k.1, Nat.lt_succ_of_le (Nat.lt_succ_iff.mp k.2)⟩ : Fin (2 * m + 1)) = k from rfl] at h
            rw [h]; split_ifs <;> omega
        rw [hsup, hinf]
        omega
    · refine ⟨fun i => if i.1 < m then 1 else -1, ?_, ?_, ?_⟩
      · intro i; dsimp only; split_ifs <;> simp
      · rw [← partialSum_last]
        have h := partialSum_blk m (2 * m) le_rfl
        rw [h]
        split_ifs <;> omega
      · unfold amplitude
        have hsup : Finset.univ.sup' Finset.univ_nonempty
            (partialSum (2 * m) (fun i : Fin (2 * m) => if i.1 < m then 1 else -1)) = (m : ℤ) := by
          apply le_antisymm
          · refine Finset.sup'_le _ _ (fun k _ => ?_)
            have h := partialSum_blk m k.1 (Nat.lt_succ_iff.mp k.2)
            rw [show (⟨k.1, Nat.lt_succ_of_le (Nat.lt_succ_iff.mp k.2)⟩ : Fin (2 * m + 1)) = k from rfl] at h
            rw [h]; split_ifs <;> omega
          · have hm_mem : (⟨m, by omega⟩ : Fin (2 * m + 1)) ∈ Finset.univ := Finset.mem_univ _
            have hle := Finset.le_sup'
              (partialSum (2 * m) (fun i : Fin (2 * m) => if i.1 < m then 1 else -1)) hm_mem
            have h := partialSum_blk m m (by omega)
            rw [h] at hle
            simp only [le_refl, ↓reduceIte] at hle
            exact hle
        have hinf : Finset.univ.inf' Finset.univ_nonempty
            (partialSum (2 * m) (fun i : Fin (2 * m) => if i.1 < m then 1 else -1)) = 0 := by
          apply le_antisymm
          · have h0 : (⟨0, Nat.zero_lt_succ (2 * m)⟩ : Fin (2 * m + 1)) ∈ Finset.univ := Finset.mem_univ _
            have hle := Finset.inf'_le
              (partialSum (2 * m) (fun i : Fin (2 * m) => if i.1 < m then 1 else -1)) h0
            rw [partialSum_zero] at hle
            exact hle
          · refine Finset.le_inf' _ _ (fun k _ => ?_)
            have h := partialSum_blk m k.1 (Nat.lt_succ_iff.mp k.2)
            rw [show (⟨k.1, Nat.lt_succ_of_le (Nat.lt_succ_iff.mp k.2)⟩ : Fin (2 * m + 1)) = k from rfl] at h
            rw [h]; split_ifs <;> omega
        rw [hsup, hinf]
        omega
