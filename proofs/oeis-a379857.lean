import OMAStatements.S_oeis_a379857

/-!
For every eligible size k, start with k - 9 small squares, add a square of the
required parity, and fill the remainder with four pairs of squares. The pairs
are centered at well-separated points. Adjusting the centers modulo eight
ensures all four Lagrange offsets are positive. This realizes every size up
to a constant below the cube-root upper bound.
-/

-- Credit: @sashaMSU
-- The previous proof by @CydeWeys was accepted in PR 70428.

open Finset Filter Asymptotics

/-- Shift a center down by at most seven to prescribe its residue modulo eight. -/
private def center (d r : ℕ) : ℕ := d - (d - r) % 8

private theorem center_bounds {d r : ℕ} (hr : r ≤ d) :
    center d r ≤ d ∧ d ≤ center d r + 7 ∧ center d r ≡ r [MOD 8] := by
  change d - (d - r) % 8 ≤ d ∧ d ≤ d - (d - r) % 8 + 7 ∧
    (d - (d - r) % 8) % 8 = r % 8
  omega

private theorem square_center_le {c d : ℕ} (hc : c ≤ d) (hd : d ≤ c + 7) :
    d ^ 2 ≤ c ^ 2 + 14 * d := by
  have h := Nat.mul_le_mul (show d - c ≤ 7 by omega) (show d + c ≤ 2 * d by omega)
  have he : d ^ 2 = c ^ 2 + (d - c) * (d + c) := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hc
    rw [Nat.add_sub_cancel_left]
    ring
  rw [he]
  omega

private theorem symmetric_sq {c x : ℕ} (h : x ≤ c) :
    (c - x) ^ 2 + (c + x) ^ 2 = 2 * c ^ 2 + 2 * x ^ 2 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  ring

private theorem positive_roots {u x₁ x₂ x₃ x₄ : ℕ} (hu : u % 8 = 7)
    (h : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 = u) :
    0 < x₁ ∧ 0 < x₂ ∧ 0 < x₃ ∧ 0 < x₄ := by
  have table : ∀ a b c d : Fin 8,
      (a.val ^ 2 + b.val ^ 2 + c.val ^ 2 + d.val ^ 2) % 8 = 7 →
      0 < a.val ∧ 0 < b.val ∧ 0 < c.val ∧ 0 < d.val := by decide
  let res (x : ℕ) : Fin 8 := ⟨x % 8, Nat.mod_lt _ (by decide)⟩
  have hmod := ((((Nat.mod_modEq x₁ 8).pow 2).add ((Nat.mod_modEq x₂ 8).pow 2)).add
    ((Nat.mod_modEq x₃ 8).pow 2)).add ((Nat.mod_modEq x₄ 8).pow 2)
  rw [Nat.ModEq, h, hu] at hmod
  have hpos := table (res x₁) (res x₂) (res x₃) (res x₄) hmod
  dsimp [res] at hpos
  omega

/-- A sufficiently large even number admits eight distinct square roots above the cutoff. -/
private theorem represent_even (M B : ℕ) (hM : 30 * (2 * B + 10000) ^ 2 ≤ M) :
    ∃ s : Finset ℕ, s.card = 8 ∧ (∀ x ∈ s, B < x) ∧ ∑ x ∈ s, x ^ 2 = 2 * M := by
  let t := (M / 30).sqrt
  have ht : 2 * B + 10000 ≤ t := Nat.le_sqrt'.mpr (by omega)
  have htlo : 30 * t ^ 2 ≤ M := by
    have h := Nat.sqrt_le' (M / 30)
    change t ^ 2 ≤ M / 30 at h
    omega
  have hthi : M < 30 * (t + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt' (M / 30)
    change M / 30 < (t + 1) ^ 2 at h
    omega
  obtain ⟨r₁, r₂, r₃, r₄, hr⟩ := Nat.sum_four_squares ((M + 1) % 8)
  have hsmall_res (r : ℕ) (h : r ^ 2 ≤ (M + 1) % 8) : r ≤ t := by
    have h' := Nat.le_self_pow (by decide : 2 ≠ 0) r
    omega
  let c₁ := center t r₁
  let c₂ := center (2 * t) r₂
  let c₃ := center (3 * t) r₃
  let c₄ := center (4 * t) r₄
  have ⟨hc₁, hd₁, hr₁⟩ := center_bounds (hsmall_res r₁ (by omega))
  have ⟨hc₂, hd₂, hr₂⟩ := center_bounds (show r₂ ≤ 2 * t by have := hsmall_res r₂ (by omega); omega)
  have ⟨hc₃, hd₃, hr₃⟩ := center_bounds (show r₃ ≤ 3 * t by have := hsmall_res r₃ (by omega); omega)
  have ⟨hc₄, hd₄, hr₄⟩ := center_bounds (show r₄ ≤ 4 * t by have := hsmall_res r₄ (by omega); omega)
  change c₁ ≤ t at hc₁
  change c₂ ≤ 2 * t at hc₂
  change c₃ ≤ 3 * t at hc₃
  change c₄ ≤ 4 * t at hc₄
  change t ≤ c₁ + 7 at hd₁
  change 2 * t ≤ c₂ + 7 at hd₂
  change 3 * t ≤ c₃ + 7 at hd₃
  change 4 * t ≤ c₄ + 7 at hd₄
  let S := c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 + c₄ ^ 2
  have hSupper : S ≤ 30 * t ^ 2 := by
    calc
      _ ≤ t ^ 2 + (2 * t) ^ 2 + (3 * t) ^ 2 + (4 * t) ^ 2 := by
        dsimp only [S]
        exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_left hc₁ 2)
          (Nat.pow_le_pow_left hc₂ 2)) (Nat.pow_le_pow_left hc₃ 2)) (Nat.pow_le_pow_left hc₄ 2)
      _ = _ := by ring
  have hSlower : 30 * t ^ 2 ≤ S + 140 * t := by
    calc
      _ = t ^ 2 + (2 * t) ^ 2 + (3 * t) ^ 2 + (4 * t) ^ 2 := by ring
      _ ≤ _ := by
        dsimp only [S]
        have h₁ := square_center_le hc₁ hd₁
        have h₂ := square_center_le hc₂ hd₂
        have h₃ := square_center_le hc₃ hd₃
        have h₄ := square_center_le hc₄ hd₄
        omega
  have hSM : S ≤ M := hSupper.trans htlo
  let u := M - S
  have hu : u % 8 = 7 := by
    have hmod : S ≡ M + 1 [MOD 8] := by
      have h := (((hr₁.pow 2).add (hr₂.pow 2)).add (hr₃.pow 2)).add (hr₄.pow 2)
      change S ≡ r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₄ ^ 2 [MOD 8] at h
      rw [hr] at h
      exact h.trans (Nat.mod_modEq _ _)
    change S % 8 = (M + 1) % 8 at hmod
    dsimp only [u]
    omega
  have hub : u ≤ 200 * t + 30 := by
    have hpoly : 30 * (t + 1) ^ 2 = 30 * t ^ 2 + 60 * t + 30 := by ring
    rw [hpoly] at hthi
    dsimp only [u]
    omega
  obtain ⟨x₁, x₂, x₃, x₄, hx⟩ := Nat.sum_four_squares u
  obtain ⟨hx₁, hx₂, hx₃, hx₄⟩ := positive_roots hu hx
  have pert (x : ℕ) (h : x ^ 2 ≤ u) : 4 * x < t := by
    by_contra! hlarge
    have hp := Nat.pow_le_pow_left hlarge 2
    rw [mul_pow] at hp
    norm_num only [Nat.reducePow] at hp
    have htbig := Nat.mul_le_mul_right t (show 10000 ≤ t by omega)
    rw [← pow_two] at htbig
    omega
  have hp₁ := pert x₁ (by omega)
  have hp₂ := pert x₂ (by omega)
  have hp₃ := pert x₃ (by omega)
  have hp₄ := pert x₄ (by omega)
  let f : Fin 8 → ℕ := ![c₁ - x₁, c₁ + x₁, c₂ - x₂, c₂ + x₂,
    c₃ - x₃, c₃ + x₃, c₄ - x₄, c₄ + x₄]
  have hf : StrictMono f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;> omega
  let e : Fin 8 ↪ ℕ := ⟨f, hf.injective⟩
  let s := univ.map e
  refine ⟨s, by simp [s], ?_, ?_⟩
  · intro x hx'
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx'
    change B < f i
    fin_cases i <;> simp [f] <;> omega
  · have hs : (∑ i : Fin 8, f i ^ 2) =
        ((c₁ - x₁) ^ 2 + (c₁ + x₁) ^ 2) + ((c₂ - x₂) ^ 2 + (c₂ + x₂) ^ 2) +
        ((c₃ - x₃) ^ 2 + (c₃ + x₃) ^ 2) + ((c₄ - x₄) ^ 2 + (c₄ + x₄) ^ 2) := by
      simp [Fin.sum_univ_succ, f]
      ring
    change (∑ x ∈ univ.map e, x ^ 2) = 2 * M
    rw [sum_map]
    change ∑ i : Fin 8, f i ^ 2 = 2 * M
    rw [hs, symmetric_sq (show x₁ ≤ c₁ by omega), symmetric_sq (show x₂ ≤ c₂ by omega),
      symmetric_sq (show x₃ ≤ c₃ by omega), symmetric_sq (show x₄ ≤ c₄ by omega)]
    dsimp only [u] at hx
    dsimp only [S] at hx hSM ⊢
    omega

private theorem sum_range_squares_le_cube (k : ℕ) : 3 * ∑ i ∈ range k, i ^ 2 ≤ k ^ 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.mul_add]
    have h : (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + (3 * k + 1) := by ring
    rw [h]
    omega

private theorem square_parity (b : ℕ) : b ^ 2 % 2 = b % 2 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt b (by decide : 0 < 2)
  interval_cases b % 2 <;> decide

/-- Realize any size at least nine whose cube is sufficiently below the target. -/
private theorem represent_size (n k : ℕ) (hk : 9 ≤ k) (h : (k + 30000) ^ 3 ≤ 3 * n) :
    ∃ s : Finset ℕ, s.card = k ∧ (∀ x ∈ s, 0 < x) ∧ ∑ x ∈ s, x ^ 2 = n := by
  let base := Icc 1 (k - 9)
  let T := ∑ x ∈ base, x ^ 2
  have hbase_card : base.card = k - 9 := by simp [base]
  have hbase_sum : 3 * T ≤ k ^ 3 := by
    have hsub : base ⊆ range k := by
      intro x hx
      have hx' := (mem_Icc.mp hx).2
      exact mem_range.mpr (by omega)
    have hs : T ≤ ∑ x ∈ range k, x ^ 2 := sum_le_sum_of_subset hsub
    exact (Nat.mul_le_mul_left 3 hs).trans (sum_range_squares_le_cube k)
  let b := if (k - 8) % 2 = (n - T) % 2 then k - 8 else k - 7
  have hb₁ : k - 9 < b := by dsimp [b]; split <;> omega
  have hb₂ : b ≤ k := by dsimp [b]; split <;> omega
  have hbParity : b ^ 2 % 2 = (n - T) % 2 := by
    rw [square_parity]
    dsimp only [b]
    split <;> omega
  have hbSq := Nat.pow_le_pow_left hb₂ 2
  have hbudget : k ^ 3 + 3 * k ^ 2 + 180 * (2 * k + 10000) ^ 2 ≤ (k + 30000) ^ 3 := by
    nlinarith
  have hroom : T + b ^ 2 + 60 * (2 * k + 10000) ^ 2 ≤ n := by omega
  let R := n - T - b ^ 2
  have hEven : 2 * (R / 2) = R := by dsimp [R]; omega
  have hbig : 30 * (2 * k + 10000) ^ 2 ≤ R / 2 := by dsimp [R]; omega
  obtain ⟨tail, hcard, htail, hsum⟩ := represent_even (R / 2) k hbig
  have hbBase : b ∉ base := fun hb => (not_le_of_gt hb₁) (mem_Icc.mp hb).2
  have hle (x : ℕ) (hx : x ∈ insert b base) : x ≤ k := by
    rcases mem_insert.mp hx with rfl | hx
    · exact hb₂
    · exact (mem_Icc.mp hx).2.trans (Nat.sub_le _ _)
  have hdisj : Disjoint (insert b base) tail :=
    disjoint_left.mpr fun x hx hy => (not_le_of_gt (htail x hy)) (hle x hx)
  refine ⟨insert b base ∪ tail, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint hdisj, card_insert_of_notMem hbBase, hbase_card, hcard]
    omega
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · rcases mem_insert.mp hx with rfl | hx
      · omega
      · exact (mem_Icc.mp hx).1
    · exact (Nat.zero_le k).trans_lt (htail _ hx)
  · rw [sum_union hdisj, sum_insert hbBase, hsum, hEven]
    change b ^ 2 + T + R = n
    dsimp [R]
    omega

open OMA.S_oeis_a379857

private theorem count_lower (n k : ℕ) (h : (k + 30000) ^ 3 ≤ 3 * n) : k ≤ a n + 8 := by
  let sizes := (((Icc 1 n).powerset.filter (fun s => ∑ x ∈ s, x ^ 2 = n)).image card)
  have incl : Icc 9 k ⊆ sizes := by
    intro j hj
    obtain ⟨hjlo, hjhi⟩ := mem_Icc.mp hj
    have hjBound := (Nat.pow_le_pow_left (Nat.add_le_add_right hjhi 30000) 3).trans h
    obtain ⟨s, hcard, hpos, hsum⟩ := represent_size n j hjlo hjBound
    refine mem_image.mpr ⟨s, mem_filter.mpr ⟨mem_powerset.mpr ?_, hsum⟩, hcard⟩
    intro x hx
    have hxSq : x ^ 2 ≤ n := hsum ▸ single_le_sum (f := fun x => x ^ 2) (fun _ _ => Nat.zero_le _) hx
    exact mem_Icc.mpr ⟨hpos _ hx, (Nat.le_self_pow (by decide) _).trans hxSq⟩
  have hcard := card_le_card incl
  rw [Nat.card_Icc] at hcard
  change k + 1 - 9 ≤ a n at hcard
  omega

private theorem cube_bound (s : Finset ℕ) (hpos : ∀ x ∈ s, 0 < x) :
    s.card ^ 3 + s.card ≤ 3 * ∑ x ∈ s, x ^ 2 := by
  refine s.strongInductionOn (p := fun t => (∀ x ∈ t, 0 < x) →
    t.card ^ 3 + t.card ≤ 3 * ∑ x ∈ t, x ^ 2) ?_ hpos
  intro t ih ht
  by_cases hne : t.Nonempty
  · let m := t.max' hne
    have hm : m ∈ t := max'_mem _ _
    have hsub : t ⊆ Icc 1 m := by
      intro x hx
      exact mem_Icc.mpr ⟨ht x hx, le_max' t x hx⟩
    have hc : t.card ≤ m := by simpa using card_le_card hsub
    let u := t.erase m
    have hu : u ⊂ t := erase_ssubset hm
    have huc : t.card = u.card + 1 := by
      have h := card_erase_of_mem hm
      have hp := card_pos.mpr hne
      change u.card = t.card - 1 at h
      omega
    have hsum : (∑ x ∈ u, x ^ 2) + m ^ 2 = ∑ x ∈ t, x ^ 2 :=
      sum_erase_add t (fun x => x ^ 2) hm
    have huBound := ih u hu (fun x hx => ht x (erase_subset _ _ hx))
    have hp : t.card ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hc 2
    have hpoly : (u.card + 1) ^ 3 + (u.card + 1) + (3 * u.card + 1) =
        u.card ^ 3 + u.card + 3 * (u.card + 1) ^ 2 := by ring
    rw [huc] at hp ⊢
    omega
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp

private theorem count_upper (n : ℕ) (hn : 0 < n) :
    (a n : ℝ) < (3 * (n : ℝ)) ^ ((1 : ℝ) / 3) := by
  let kset := (((Icc 1 n).powerset.filter (fun s => ∑ x ∈ s, x ^ 2 = n)).image card)
  have hj (j : ℕ) (hj : j ∈ kset) : 1 ≤ j ∧ j ^ 3 < 3 * n := by
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hj
    obtain ⟨hsub, hsum⟩ := mem_filter.mp hs
    have hpos (x : ℕ) (hx : x ∈ s) : 0 < x := (mem_Icc.mp (mem_powerset.mp hsub hx)).1
    have hspos : 0 < s.card := by
      by_contra! h
      have hzero : s.card = 0 := by omega
      rw [card_eq_zero.mp hzero] at hsum
      simp at hsum
      omega
    have h := cube_bound s hpos
    omega
  have hcube : kset.card ^ 3 < 3 * n := by
    by_cases hne : kset.Nonempty
    · let m := kset.max' hne
      have hm := (hj m (max'_mem _ _)).2
      have hsub : kset ⊆ Icc 1 m := fun j hj' =>
        mem_Icc.mpr ⟨(hj j hj').1, le_max' kset j hj'⟩
      have hcard : kset.card ≤ m := by simpa using card_le_card hsub
      exact (Nat.pow_le_pow_left hcard 3).trans_lt hm
    · rw [not_nonempty_iff_eq_empty.mp hne]
      simp
      omega
  change (kset.card : ℝ) < (3 * (n : ℝ)) ^ ((1 : ℝ) / 3)
  apply (Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 3)).mp
  rw [← Real.rpow_mul (by positivity : 0 ≤ 3 * (n : ℝ)),
    show (1 : ℝ) / 3 * 3 = 1 by norm_num, Real.rpow_one, ← Nat.cast_ofNat (R := ℝ) (n := 3),
    Real.rpow_natCast]
  exact_mod_cast hcube

private noncomputable def scale (n : ℕ) : ℝ := (3 * (n : ℝ)) ^ ((1 : ℝ) / 3)

private theorem scale_nonneg (n : ℕ) : 0 ≤ scale n := by unfold scale; positivity

private theorem scale_cube (n : ℕ) : (scale n) ^ 3 = 3 * (n : ℝ) := by
  unfold scale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 3 * (n : ℝ)),
    show (1 : ℝ) / 3 * (3 : ℕ) = 1 by norm_num, Real.rpow_one]

/-- Every size from nine to `floor (scale n - 30000)` is realized. -/
private theorem count_lower_at_scale (n : ℕ) (hn : 30000 ≤ scale n) : scale n - 30009 ≤ (a n : ℝ) := by
  let v := scale n - 30000
  let k := ⌊v⌋₊
  have hv : 0 ≤ v := sub_nonneg.mpr hn
  have hfloor : (k : ℝ) ≤ v := Nat.floor_le hv
  have hceil : v < (k : ℝ) + 1 := Nat.lt_floor_add_one v
  have hkle : (k : ℝ) + 30000 ≤ scale n := by dsimp [v] at hfloor; linarith
  have hbudget : ((k : ℝ) + 30000) ^ 3 ≤ 3 * (n : ℝ) := by
    rw [← scale_cube n]
    gcongr
  have hbudgetNat : (k + 30000) ^ 3 ≤ 3 * n := by exact_mod_cast hbudget
  have hk := count_lower n k hbudgetNat
  have hkReal : (k : ℝ) ≤ (a n : ℝ) + 8 := by exact_mod_cast hk
  dsimp [v] at hceil
  linarith

/-- The error from the cube-root upper bound is bounded by a constant. -/
theorem OMA.A379857.lower_bound (n : ℕ) (hn : 9000000000000 ≤ n) :
    (3 * (n : ℝ)) ^ ((1 : ℝ) / 3) - 30009 ≤ (a n : ℝ) := by
  apply count_lower_at_scale
  apply (Real.rpow_le_rpow_iff (by norm_num : 0 ≤ (30000 : ℝ)) (scale_nonneg n)
    (by norm_num : 0 < (3 : ℝ))).mp
  rw [← Nat.cast_ofNat (R := ℝ) (n := 3), Real.rpow_natCast, Real.rpow_natCast, scale_cube]
  have hnReal : (9000000000000 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

private theorem count_asymptotic :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => scale n) := by
  have hscale : Tendsto scale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 3)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : 0 < (3 : ℝ)))
  change (fun n => (a n : ℝ) - scale n) =o[atTop] scale
  refine (IsBigO.of_bound (g := fun _ : ℕ => (1 : ℝ)) 30009 ?_).trans_isLittleO ?_
  · filter_upwards [eventually_ge_atTop (9000000000000 : ℕ)] with n hn
    have hlo := OMA.A379857.lower_bound n hn
    have hupper : (a n : ℝ) ≤ scale n := (count_upper n (by omega)).le
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hupper), norm_one, mul_one]
    change scale n - 30009 ≤ (a n : ℝ) at hlo
    linarith
  · apply (isLittleO_const_left_of_ne (by norm_num : (1 : ℝ) ≠ 0)).mpr
    simpa only [Real.norm_eq_abs, abs_of_nonneg (scale_nonneg _)] using hscale

theorem OMA.solution : type_of% @OMA.S_oeis_a379857.main := by
  exact ⟨count_upper, count_asymptotic⟩
