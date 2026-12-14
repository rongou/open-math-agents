import OMAStatements.S_mo_328751
import Mathlib

-- Problem: mo-328751
-- Upstream: https://mathoverflow.net/questions/328751
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_328751

open OMA.S_mo_328751
open scoped BigOperators

private theorem rad_zero (b : ℕ) : radicalInverse b 0 = 0 := by
  rw [radicalInverse]
  split <;> simp

private theorem rad_step {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    radicalInverse b n = ((n % b : ℕ) + radicalInverse b (n / b)) / (b : ℝ) := by
  by_cases hn : n = 0
  · subst n
    simp [rad_zero]
  · rw [radicalInverse, dif_pos hb, if_neg hn, add_div]

private theorem rad_range {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    0 ≤ radicalInverse b n ∧ radicalInverse b n < 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, rad_zero]
    have hb' : (0 : ℝ) < b := by positivity
    have hh := ih (n / b) (Nat.div_lt_self (by omega) (by omega))
    have hm : ((n % b : ℕ) : ℝ) + 1 ≤ b := by
      exact_mod_cast Nat.mod_lt n (by omega : 0 < b)
    rw [rad_step hb]
    exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hh.1) hb'.le, (div_lt_iff₀ hb').2 (by linarith [hh.2])⟩

private def reverseDigits (b : ℕ) : (k : ℕ) → Fin (b ^ k) ≃ Fin (b ^ k)
  | 0 => Equiv.refl _
  | k + 1 =>
    (finCongr (pow_succ b k)).trans
      (finProdFinEquiv.symm.trans
        (((reverseDigits b k).prodCongr (Equiv.refl (Fin b))).trans
          ((Equiv.prodComm _ _).trans
            (finProdFinEquiv.trans (finCongr (pow_succ' b k).symm)))))

private theorem rad_block {b : ℕ} (hb : 2 ≤ b) (k t : ℕ) (j : Fin (b ^ k)) :
    radicalInverse b (j.val + b ^ k * t) =
      ((reverseDigits b k j).val + radicalInverse b t) / ((b ^ k : ℕ) : ℝ) := by
  induction k with
  | zero =>
    have hj : j.val = 0 := by simpa using j.isLt
    simp [reverseDigits, hj]
  | succ k ih =>
    let q : Fin (b ^ k) := ((finProdFinEquiv : Fin (b ^ k) × Fin b ≃ Fin (b ^ k * b)).symm
      (finCongr (pow_succ b k) j)).1
    have hq : q.val = j.val / b := rfl
    have hrev : (reverseDigits b (k + 1) j).val =
        (reverseDigits b k q).val + b ^ k * (j.val % b) := rfl
    have hidx : j.val + b ^ (k + 1) * t = j.val + b * (b ^ k * t) := by
      simp only [pow_succ', mul_assoc]
    rw [rad_step hb, hidx, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega),
      ← hq, ih q, hrev]
    simp only [pow_succ, Nat.cast_add, Nat.cast_mul]
    have hb' : (b : ℝ) ≠ 0 := by positivity
    have hp : ((b ^ k : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hp
    field_simp
    ring

private theorem rad_injective {b : ℕ} (hb : 2 ≤ b) : Function.Injective (radicalInverse b) := by
  intro n m h
  let k := max n m
  have hk : k < b ^ k := Nat.lt_pow_self (by omega)
  let i : Fin (b ^ k) := ⟨n, lt_of_le_of_lt (le_max_left _ _) hk⟩
  let j : Fin (b ^ k) := ⟨m, lt_of_le_of_lt (le_max_right _ _) hk⟩
  have hi := rad_block hb k 0 i
  have hj := rad_block hb k 0 j
  simp only [mul_zero, add_zero, rad_zero] at hi hj
  change radicalInverse b i.val = radicalInverse b j.val at h
  rw [hi, hj] at h
  have hp : ((b ^ k : ℕ) : ℝ) ≠ 0 := by positivity
  have he : (reverseDigits b k i).val = (reverseDigits b k j).val := by
    exact_mod_cast (div_left_inj' hp).mp h
  exact congrArg Fin.val ((reverseDigits b k).injective (Fin.ext he))

private theorem halton_properties (s : ℕ) (bases : Fin s → ℕ) (hs : 1 ≤ s)
    (hb : ∀ i, 2 ≤ bases i) :
    (∀ n i, 0 ≤ haltonSeq s bases n i ∧ haltonSeq s bases n i < 1) ∧
    Function.Injective (haltonSeq s bases) := by
  refine ⟨fun n i => rad_range (hb i) n, ?_⟩
  intro n m h
  let i : Fin s := ⟨0, hs⟩
  exact rad_injective (hb i) (congrFun h i)

private theorem discrepancy_perm (s N : ℕ) (pts : Fin N → Fin s → ℝ)
    (σ : Equiv.Perm (Fin N)) : starDiscrepancy (pts ∘ σ) = starDiscrepancy pts := by
  classical
  have hc (u : Fin s → ℝ) : boxCount (pts ∘ σ) u = boxCount pts u := by
    simp only [boxCount, Finset.card_filter, Function.comp_apply]
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    by_cases h : ∀ j, pts (σ i) j < u j <;> simp [h]
  simp only [starDiscrepancy, hc]

private theorem digit_zero (b : ℕ) : digitSum b 0 = 0 := by
  rw [digitSum]
  split <;> simp

private theorem digit_step {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    digitSum b n = n % b + digitSum b (n / b) := by
  by_cases hn : n = 0
  · subst n
    simp [digit_zero]
  · rw [digitSum, dif_pos hb, if_neg hn]

private theorem digit_bound {b : ℕ} (hb : 2 ≤ b) (m n : ℕ) (hn : n < b ^ m) :
    digitSum b n ≤ (b - 1) * m := by
  induction m generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, digit_zero]
  | succ m ih =>
    have hq : n / b < b ^ m := (Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa [pow_succ] using hn)
    have hm := Nat.mod_lt n (by omega : 0 < b)
    rw [digit_step hb, Nat.mul_succ]
    have := ih (n / b) hq
    omega

private noncomputable def indicator (x u : ℝ) : ℝ :=
  if x < u then 1 else 0

private noncomputable def prefixCount (x : ℕ → ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, indicator (x j) u

private theorem grid_count {P : ℕ} (hP : 0 < P) {δ u : ℝ} (hδ : 0 ≤ δ)
    (hu : u ≤ 1) :
    prefixCount (fun j => ((j : ℝ) + δ) / (P : ℝ)) P u =
      (⌈(P : ℝ) * u - δ⌉₊ : ℝ) := by
  classical
  have hp : (0 : ℝ) < P := by exact_mod_cast hP
  let C := ⌈(P : ℝ) * u - δ⌉₊
  have hC : C ≤ P := Nat.ceil_le.mpr (by nlinarith)
  have hiff (j : ℕ) : ((j : ℝ) + δ) / (P : ℝ) < u ↔ j < C := by
    rw [div_lt_iff₀ hp, Nat.lt_ceil]
    constructor <;> intro h <;> nlinarith
  have hfilter : (Finset.range P).filter (fun j => j < C) = Finset.range C := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [prefixCount, indicator, hiff, Finset.sum_ite, hfilter, Finset.sum_const_zero,
    add_zero, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range, C]

private theorem grid_bound {P : ℕ} (hP : 0 < P) {δ u : ℝ} (hδ : 0 ≤ δ)
    (hδ' : δ < 1) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    |prefixCount (fun j => ((j : ℝ) + δ) / (P : ℝ)) P u - (P : ℝ) * u| ≤ 1 := by
  rw [grid_count hP hδ hu', abs_le]
  have hprod : 0 ≤ (P : ℝ) * u := by positivity
  have hl := Nat.le_ceil ((P : ℝ) * u - δ)
  refine ⟨by linarith, ?_⟩
  by_cases h : 0 ≤ (P : ℝ) * u - δ
  · have := Nat.ceil_lt_add_one h
    linarith
  · have hz : ⌈(P : ℝ) * u - δ⌉₊ = 0 := Nat.eq_zero_of_le_zero (Nat.ceil_le.mpr (by simpa using le_of_not_ge h))
    simp [hz]
    linarith

private theorem block_count {b : ℕ} (hb : 2 ≤ b) (k t : ℕ) (u : ℝ) :
    prefixCount (fun j => radicalInverse b (j + b ^ k * t)) (b ^ k) u =
      prefixCount (fun j => ((j : ℝ) + radicalInverse b t) / ((b ^ k : ℕ) : ℝ)) (b ^ k) u := by
  simp only [prefixCount, Finset.sum_range]
  refine Fintype.sum_equiv (reverseDigits b k) _ _ fun j => ?_
  rw [rad_block hb]

private theorem blocks_bound {b : ℕ} (hb : 2 ≤ b) (k t r : ℕ) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    |prefixCount (fun j => radicalInverse b (j + b ^ k * t)) (r * b ^ k) u -
      ((r * b ^ k : ℕ) : ℝ) * u| ≤ (r : ℝ) := by
  induction r with
  | zero => simp [prefixCount]
  | succ r ih =>
    have hblock : |prefixCount (fun j => radicalInverse b (j + b ^ k * (r + t))) (b ^ k) u -
        ((b ^ k : ℕ) : ℝ) * u| ≤ 1 := by
      rw [block_count hb]
      exact grid_bound (by positivity) (rad_range hb _).1 (rad_range hb _).2 hu hu'
    have hc : prefixCount (fun j => radicalInverse b (j + b ^ k * t)) ((r + 1) * b ^ k) u =
        prefixCount (fun j => radicalInverse b (j + b ^ k * t)) (r * b ^ k) u +
        prefixCount (fun j => radicalInverse b (j + b ^ k * (r + t))) (b ^ k) u := by
      rw [Nat.succ_mul, prefixCount, Finset.sum_range_add]
      congr 1
      unfold prefixCount
      apply Finset.sum_congr rfl
      intro j _
      congr 2
      ring
    rw [hc, Nat.succ_mul, Nat.cast_add, add_mul, add_sub_add_comm, Nat.cast_succ]
    exact (abs_add_le ..).trans (add_le_add ih hblock)

private theorem prefix_bound {b : ℕ} (hb : 2 ≤ b) (N k : ℕ) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    |prefixCount (radicalInverse b) (N * b ^ k) u - ((N * b ^ k : ℕ) : ℝ) * u| ≤
      (digitSum b N : ℝ) := by
  induction N using Nat.strong_induction_on generalizing k with
  | h N ih =>
    by_cases hN : N = 0
    · simp [hN, digit_zero, prefixCount]
    let q := N / b
    let r := N % b
    have hq : q < N := Nat.div_lt_self (by omega) (by omega)
    have hsplit : N * b ^ k = q * b ^ (k + 1) + r * b ^ k := by
      calc
        N * b ^ k = (b * q + r) * b ^ k := congrArg (· * b ^ k) (Nat.div_add_mod N b).symm
        _ = _ := by rw [pow_succ]; ring
    have hc : prefixCount (radicalInverse b) (N * b ^ k) u =
        prefixCount (radicalInverse b) (q * b ^ (k + 1)) u +
        prefixCount (fun j => radicalInverse b (j + b ^ k * (b * q))) (r * b ^ k) u := by
      simp only [hsplit, prefixCount, Finset.sum_range_add]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      congr 2
      rw [pow_succ]
      ring
    have h₁ := ih q hq (k + 1)
    have h₂ := blocks_bound hb k (b * q) r hu hu'
    rw [hc, hsplit, Nat.cast_add, add_mul, add_sub_add_comm, digit_step hb, Nat.cast_add, add_comm (r : ℝ)]
    exact (abs_add_le ..).trans (add_le_add h₁ h₂)

private theorem one_dim_error (x : ℕ → ℝ) (N : ℕ) (hN : 0 < N) (u : Fin 1 → ℝ) :
    |(boxCount (fun n : Fin N => fun _ : Fin 1 => x n.val) u : ℝ) / (N : ℝ) -
        ∏ i : Fin 1, u i| =
      |prefixCount x N (u 0) - (N : ℝ) * u 0| / (N : ℝ) := by
  classical
  have hc : (boxCount (fun n : Fin N => fun _ : Fin 1 => x n.val) u : ℝ) =
      prefixCount x N (u 0) := by
    simp only [boxCount, Finset.card_filter, Fin.forall_fin_one, Nat.cast_sum, prefixCount,
      Finset.sum_range]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : x j.val < u 0 <;> simp [h, indicator]
  rw [hc, Fin.prod_univ_one]
  calc
    _ = |(prefixCount x N (u 0) - (N : ℝ) * u 0) / (N : ℝ)| := by
      congr 1
      have hn : (N : ℝ) ≠ 0 := by positivity
      field_simp
    _ = _ := by rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N)]

private theorem discrepancy_upper (x : ℕ → ℝ) {N : ℕ} (hN : 0 < N) {B : ℝ}
    (h : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      |prefixCount x N u - (N : ℝ) * u| ≤ B) :
    starDiscrepancy (fun n : Fin N => fun _ : Fin 1 => x n.val) ≤ B / (N : ℝ) := by
  apply csSup_le
  · exact ⟨_, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, rfl⟩
  · rintro d ⟨u, hu, rfl⟩
    rw [one_dim_error x N hN]
    exact div_le_div_of_nonneg_right (h _ (hu 0).1 (hu 0).2) (Nat.cast_nonneg N)

private theorem discrepancy_grid (x : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    (hx : ∀ u, prefixCount x N u = prefixCount (fun j => (j : ℝ) / (N : ℝ)) N u) :
    starDiscrepancy (fun n : Fin N => fun _ : Fin 1 => x n.val) = 1 / (N : ℝ) := by
  have hbound (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
      |prefixCount x N u - (N : ℝ) * u| ≤ 1 := by
    rw [hx]
    simpa only [add_zero] using grid_bound hN (δ := 0) le_rfl zero_lt_one hu hu'
  refine le_antisymm (discrepancy_upper x hN hbound) ?_
  have hn : (0 : ℝ) < N := by positivity
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  apply le_of_forall_pos_le_add
  intro ε hε
  let v : ℝ := min (1 / (N : ℝ)) ε
  have hv : 0 < v := lt_min (by positivity) hε
  have hvN : v ≤ 1 / (N : ℝ) := min_le_left _ _
  have hv₁ : v ≤ 1 := hvN.trans ((div_le_iff₀ hn).2 (by simpa using hn₁))
  have hvε : v ≤ ε := min_le_right _ _
  have hxv : prefixCount x N v = 1 := by
    rw [hx]
    have hc := grid_count hN (δ := 0) le_rfl hv₁
    simp only [add_zero, sub_zero] at hc
    rw [hc]
    have hv_mul : (N : ℝ) * v ≤ 1 := by
      have := (le_div_iff₀ hn).mp hvN
      linarith
    have hceil₁ : ⌈(N : ℝ) * v⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hv_mul)
    have hceil₀ : 0 < ⌈(N : ℝ) * v⌉₊ := Nat.ceil_pos.mpr (mul_pos hn hv)
    have hceil : ⌈(N : ℝ) * v⌉₊ = 1 := by omega
    simp [hceil]
  let pts : Fin N → Fin 1 → ℝ := fun n _ => x n.val
  have hbdd : BddAbove {d : ℝ | ∃ u : Fin 1 → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      d = |(boxCount pts u : ℝ) / (N : ℝ) - ∏ i : Fin 1, u i|} := by
    refine ⟨1 / (N : ℝ), ?_⟩
    rintro d ⟨u, hu, rfl⟩
    dsimp only [pts]
    rw [one_dim_error x N hN]
    exact div_le_div_of_nonneg_right (hbound _ (hu 0).1 (hu 0).2) hn.le
  have hsup : |(boxCount pts (fun _ => v) : ℝ) / (N : ℝ) - ∏ _i : Fin 1, v| ≤
      starDiscrepancy pts := le_csSup hbdd ⟨fun _ => v, fun _ => ⟨hv.le, hv₁⟩, rfl⟩
  dsimp only [pts] at hsup
  rw [one_dim_error x N hN, hxv] at hsup
  have hl := div_le_div_of_nonneg_right (le_abs_self (1 - (N : ℝ) * v)) hn.le
  rw [sub_div, mul_div_cancel_left₀ v hn.ne'] at hl
  linarith

private theorem halton_power_discrepancy {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    starDiscrepancy (fun n : Fin (b ^ k) => haltonSeq 1 (fun _ => b) n.val) =
      1 / ((b ^ k : ℕ) : ℝ) := by
  apply discrepancy_grid (radicalInverse b) (by positivity)
  intro u
  simpa only [mul_zero, add_zero, rad_zero] using block_count hb k 0 u

private theorem grid_cell {P j c : ℕ} (hP : 0 < P) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) :
    (c : ℝ) / (P : ℝ) ≤ ((j : ℝ) + δ) / (P : ℝ) ∧
      ((j : ℝ) + δ) / (P : ℝ) < ((c + 1 : ℕ) : ℝ) / (P : ℝ) ↔ j = c := by
  have hp : (0 : ℝ) < P := by positivity
  rw [div_le_div_iff_of_pos_right hp, div_lt_div_iff_of_pos_right hp, Nat.cast_add, Nat.cast_one]
  constructor
  · intro ⟨hl, hh⟩
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · have h' : (j : ℝ) + 1 ≤ c := by exact_mod_cast h
      linarith
    · have h' : (c : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
  · rintro rfl
    constructor <;> linarith

private theorem hammersley_net {b k r a c : ℕ} (hb : 2 ≤ b) (hr : r ≤ k)
    (ha : a < b ^ r) (hc : c < b ^ (k - r)) :
    ∃! n : Fin (b ^ k),
      (a : ℝ) / ((b ^ r : ℕ) : ℝ) ≤ hammersley2D b (b ^ k) n 0 ∧
      hammersley2D b (b ^ k) n 0 < ((a + 1 : ℕ) : ℝ) / ((b ^ r : ℕ) : ℝ) ∧
      (c : ℝ) / ((b ^ (k - r) : ℕ) : ℝ) ≤ hammersley2D b (b ^ k) n 1 ∧
      hammersley2D b (b ^ k) n 1 < ((c + 1 : ℕ) : ℝ) / ((b ^ (k - r) : ℕ) : ℝ) := by
  let A := b ^ r
  let P := b ^ (k - r)
  have hpow : b ^ k = A * P := by
    change b ^ k = b ^ r * b ^ (k - r)
    rw [← pow_add, Nat.add_sub_of_le hr]
  let e : Fin (b ^ k) ≃ Fin A × Fin P := (finCongr hpow).trans finProdFinEquiv.symm
  have ha₀ : 0 < A := by dsimp [A]; positivity
  have hp₀ : 0 < P := by dsimp [P]; positivity
  let a' : Fin A := ⟨a, ha⟩
  let c' : Fin P := ⟨c, hc⟩
  let f := reverseDigits b (k - r)
  have hrect (n : Fin (b ^ k)) :
      ((a : ℝ) / ((b ^ r : ℕ) : ℝ) ≤ hammersley2D b (b ^ k) n 0 ∧
      hammersley2D b (b ^ k) n 0 < ((a + 1 : ℕ) : ℝ) / ((b ^ r : ℕ) : ℝ) ∧
      (c : ℝ) / ((b ^ (k - r) : ℕ) : ℝ) ≤ hammersley2D b (b ^ k) n 1 ∧
      hammersley2D b (b ^ k) n 1 < ((c + 1 : ℕ) : ℝ) / ((b ^ (k - r) : ℕ) : ℝ)) ↔
      e n = (a', f.symm c') := by
    let q := (e n).1
    let j := (e n).2
    have hn : n.val = j.val + P * q.val := by
      have h := congrArg Fin.val (e.symm_apply_apply n)
      exact h.symm
    have hx : hammersley2D b (b ^ k) n 0 =
        ((q.val : ℝ) + (j.val : ℝ) / (P : ℝ)) / (A : ℝ) := by
      simp only [hammersley2D, if_true]
      have hden : ((b ^ k : ℕ) : ℝ) = (A : ℝ) * (P : ℝ) := by exact_mod_cast hpow
      rw [hn, hden, Nat.cast_add, Nat.cast_mul]
      have ha' : (A : ℝ) ≠ 0 := by positivity
      have hp' : (P : ℝ) ≠ 0 := by positivity
      field_simp; ring
    have hy : hammersley2D b (b ^ k) n 1 =
        ((f j).val + radicalInverse b q.val) / (P : ℝ) := by
      have h : (1 : Fin 2) ≠ 0 := by decide
      simp only [hammersley2D, if_neg h]
      rw [hn]
      exact rad_block hb (k - r) q.val j
    have hj₀ : (0 : ℝ) ≤ (j.val : ℝ) / (P : ℝ) := by positivity
    have hj₁ : (j.val : ℝ) / (P : ℝ) < 1 := by
      have hp' : (0 : ℝ) < P := by positivity
      exact (div_lt_one hp').2 (by exact_mod_cast j.isLt)
    have hxcell := grid_cell (j := q.val) (c := a) ha₀ hj₀ hj₁
    have hycell := grid_cell (j := (f j).val) (c := c) hp₀
      (rad_range hb q.val).1 (rad_range hb q.val).2
    rw [hx, hy, ← and_assoc]
    change (((a : ℝ) / (A : ℝ) ≤ _) ∧ (_ < ((a + 1 : ℕ) : ℝ) / (A : ℝ))) ∧ _ ↔ _
    rw [hxcell, hycell]
    constructor
    · rintro ⟨hq, hj⟩
      exact Prod.ext (Fin.ext hq) (f.injective ((Fin.ext hj).trans (f.apply_symm_apply c').symm))
    · intro he
      have hq : q = a' := congrArg Prod.fst he
      have hj : j = f.symm c' := congrArg Prod.snd he
      exact ⟨congrArg Fin.val hq, congrArg Fin.val ((congrArg f hj).trans (f.apply_symm_apply c'))⟩
  refine ⟨e.symm (a', f.symm c'), (hrect _).2 (e.apply_symm_apply _), ?_⟩
  intro n hn
  exact e.injective (((hrect n).1 hn).trans (e.apply_symm_apply _).symm)

end OMA.Aux_mo_328751

theorem OMA.solution : type_of% @OMA.S_mo_328751.main := by
  open OMA.S_mo_328751 OMA.Aux_mo_328751 in
  refine ⟨halton_properties, discrepancy_perm, ?_, ?_, ?_, ?_⟩
  · intro b N hb hN
    refine ⟨discrepancy_upper (radicalInverse b) hN ?_, fun m => digit_bound hb m N⟩
    intro u hu hu'
    simpa only [pow_zero, mul_one] using prefix_bound hb N 0 hu hu'
  · intro b k hb
    exact halton_power_discrepancy hb k
  · intro N hN
    exact discrepancy_grid (fun j => (j : ℝ) / (N : ℝ)) hN (fun _ => rfl)
  · intro b k r a c hb hr ha hc
    exact hammersley_net hb hr ha hc
