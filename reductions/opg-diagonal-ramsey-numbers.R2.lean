import OMAStatements.S_opg_diagonal_ramsey_numbers

/-!
# A two-scale sufficient condition for the diagonal Ramsey limit

Only upper estimates at factors two and three are required, with an
additive error of order sqrt(n) on the logarithm. Both estimates remain
open. Neither convergence along a subsequence nor any bound for other
multipliers is assumed.

Adding a suitable multiple of sqrt(n) absorbs both errors. For the
corrected count, the rate cannot increase under multiplication by any
product of twos and threes. Compactness gives distinct such products
a < b with arbitrarily small relative gap. Above a threshold, between
a^p and a^(p+1) we can round up along a^(p-j) b^j with the same relative
precision. Monotonicity then propagates any near-infimal rate to the tail.

The general analytic lemma two_scales uses no Ramsey estimates.
-/

namespace OMA.R_opg_diagonal_ramsey_numbers_R2
open Filter Topology OMA.S_opg_diagonal_ramsey_numbers

private theorem close_pair (D : ℕ → Prop) (h1 : D 1) (h2 : D 2) (h3 : D 3)
    (mul : ∀ a b, D a → D b → D (a * b)) (ε : ℝ) (he : 0 < ε) :
    ∃ a b : ℕ, D a ∧ D b ∧ 1 < a ∧ a < b ∧ (b : ℝ) ≤ (1 + ε) * a := by
  have pw {m : ℕ} (hm : D m) (n : ℕ) : D (m ^ n) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ]; exact mul _ _ ih hm
  choose k hk using fun i : ℕ =>
    exists_nat_pow_near (one_le_pow₀ (show (1 : ℝ) ≤ 3 by norm_num) (n := i))
      (show (1 : ℝ) < 2 by norm_num)
  let f (i : ℕ) : ℝ := 3 ^ i / 2 ^ k i
  have hf (i) : f i ∈ Set.Icc (1 : ℝ) 2 := by
    have hu := (hk i).2
    rw [pow_succ] at hu
    exact ⟨(one_le_div (by positivity)).mpr (hk i).1,
      (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  obtain ⟨_, _, u, mono, conv⟩ := isCompact_Icc.tendsto_subseq hf
  obtain ⟨N, hn⟩ := Metric.cauchySeq_iff.mp conv.cauchySeq ε he
  let i := u (N + 1)
  let j := u (N + 2)
  have ij : i < j := mono (by omega : N + 1 < N + 2)
  have ip : 0 < i := lt_of_le_of_lt (Nat.zero_le (u N)) (mono (Nat.lt_succ_self N))
  have dist : |f i - f j| < ε := by
    rw [← Real.dist_eq]
    exact hn _ (by omega : N ≤ N + 1) _ (by omega : N ≤ N + 2)
  let A := 3 ^ i * 2 ^ k j
  let B := 3 ^ j * 2 ^ k i
  have ha : D A := mul _ _ (pw h3 _) (pw h2 _)
  have hb : D B := mul _ _ (pw h3 _) (pw h2 _)
  have ap : 1 < A := lt_of_lt_of_le (one_lt_pow₀ (by decide : 1 < (3 : ℕ)) ip.ne')
    (Nat.le_mul_of_pos_right _ (by positivity))
  have bp : 1 < B := lt_of_lt_of_le (one_lt_pow₀ (by decide : 1 < (3 : ℕ)) (ip.trans ij).ne')
    (Nat.le_mul_of_pos_right _ (by positivity))
  have ne : A ≠ B := by
    intro eq
    have d : 3 ^ j ∣ 3 ^ i * 2 ^ k j := ⟨2 ^ k i, eq⟩
    have cop : Nat.Coprime (3 ^ j) (2 ^ k j) :=
      Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)
    have h := Nat.le_of_dvd (by positivity : 0 < 3 ^ i) (cop.dvd_of_dvd_mul_right d)
    exact (Nat.pow_lt_pow_right (by decide : 1 < (3 : ℕ)) ij).not_ge h
  have step (x y : ℕ) (h : f x - f y < ε) :
      ((3 ^ x * 2 ^ k y : ℕ) : ℝ) ≤ (1 + ε) * ((3 ^ y * 2 ^ k x : ℕ) : ℝ) := by
    have z : f x ≤ (1 + ε) * f y := by nlinarith [(hf y).1]
    unfold f at z
    push_cast
    field_simp at z
    linarith
  rcases ne.lt_or_gt with h | h
  · exact ⟨A, B, ha, hb, ap, h, step j i (by linarith [(abs_lt.mp dist).1])⟩
  · exact ⟨B, A, hb, ha, bp, h, step i j (abs_lt.mp dist).2⟩

private theorem mesh (D : ℕ → Prop) (h1 : D 1) (h2 : D 2) (h3 : D 3)
    (mul : ∀ a b, D a → D b → D (a * b)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ t : ℕ, D t ∧ x ≤ t ∧ (t : ℝ) ≤ (1 + ε) * x := by
  obtain ⟨a, b, da, db, ha, hab, hba⟩ := close_pair D h1 h2 h3 mul ε he
  have pw {m : ℕ} (hm : D m) (n : ℕ) : D (m ^ n) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ]; exact mul _ _ ih hm
  have ra : 1 < (a : ℝ) := by exact_mod_cast ha
  have ap : 0 < (a : ℝ) := by linarith
  let q := (b : ℝ) / a
  have hq : 1 < q := (one_lt_div ap).mpr (by exact_mod_cast hab)
  have qe : q ≤ 1 + ε := (div_le_iff₀ ap).mpr hba
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (a : ℝ) hq
  filter_upwards [eventually_ge_atTop ((a : ℝ) ^ K)] with x hx
  have x1 := (one_le_pow₀ ra.le).trans hx
  obtain ⟨p, lp, up⟩ := exists_nat_pow_near x1 ra
  have kp : K ≤ p := by
    by_contra! h
    exact up.not_ge ((pow_le_pow_right₀ ra.le h).trans hx)
  obtain ⟨j, lj, uj⟩ := exists_nat_pow_near ((one_le_div (by positivity)).mpr lp) hq
  have small : x / (a : ℝ) ^ p < a := by
    rw [div_lt_iff₀ (by positivity), mul_comm, ← pow_succ]
    exact up
  have jp : j + 1 ≤ p := by
    by_contra! h
    exact (small.trans hK).not_ge ((pow_le_pow_right₀ hq.le (by omega : K ≤ j)).trans lj)
  let t := b ^ (j + 1) * a ^ (p - (j + 1))
  have eq : (t : ℝ) = q ^ (j + 1) * (a : ℝ) ^ p := by
    unfold t q
    push_cast
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (by positivity)]
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel jp]
  refine ⟨t, mul _ _ (pw db _) (pw da _), ?_, ?_⟩
  · rw [eq]
    exact ((div_lt_iff₀ (by positivity)).mp uj).le
  · rw [eq, pow_succ, mul_comm (q ^ j), mul_assoc]
    exact mul_le_mul qe ((le_div_iff₀ (by positivity)).mp lj)
      (by have : 0 < q := by linarith
          positivity) (by linarith)

private theorem two_scales (g : ℕ → ℝ) (hg : Monotone g) (hn : ∀ i, 0 ≤ g i)
    (N : ℕ) (hN : 0 < N)
    (d : ∀ i ≥ N, g (2 * i) ≤ 2 * g i)
    (t : ∀ i ≥ N, g (3 * i) ≤ 3 * g i) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => g n / n) atTop (𝓝 L) := by
  let D (a : ℕ) := 0 < a ∧ ∀ i ≥ N, g (a * i) ≤ a * g i
  have d1 : D 1 := ⟨by decide, by simp⟩
  have d2 : D 2 := ⟨by decide, by simpa using d⟩
  have d3 : D 3 := ⟨by decide, by simpa using t⟩
  have mul (a b) (ha : D a) (hb : D b) : D (a * b) := by
    refine ⟨Nat.mul_pos ha.1 hb.1, fun i hi => ?_⟩
    rw [mul_assoc, Nat.cast_mul, mul_assoc]
    exact (ha.2 _ (hi.trans (Nat.le_mul_of_pos_left i hb.1))).trans
      (mul_le_mul_of_nonneg_left (hb.2 _ hi) (by positivity))
  let S : Set ℝ := {x | ∃ n : ℕ, N ≤ n ∧ g n / n = x}
  have sn : S.Nonempty := ⟨_, N, le_rfl, rfl⟩
  have sb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, _, rfl⟩
    exact div_nonneg (hn _) (by positivity)
  refine ⟨sInf S, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro l hl
    filter_upwards [eventually_ge_atTop N] with n hn'
    exact hl.trans_le (csInf_le sb ⟨n, hn', rfl⟩)
  intro u hu
  obtain ⟨_, ⟨m, hm, rfl⟩, hmu⟩ := exists_lt_of_csInf_lt sn hu
  have mp : 0 < (m : ℝ) := by exact_mod_cast hN.trans_le hm
  let z := g m / m
  have hz : 0 ≤ z := div_nonneg (hn _) mp.le
  let ε := (u - z) / (z + 1)
  have he : 0 < ε := div_pos (sub_pos.mpr hmu) (by linarith)
  have hz' : (1 + ε) * z < u := by
    have e : ε * (z + 1) = u - z := div_mul_cancel₀ _ (by linarith)
    linarith
  have ht : Tendsto (fun n : ℕ => (n : ℝ) / m) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const mp
  filter_upwards [ht.eventually (mesh D d1 d2 d3 mul ε he), eventually_ge_atTop N] with n h hn'
  obtain ⟨a, ha, lo, hi⟩ := h
  have np : 0 < (n : ℝ) := by exact_mod_cast hN.trans_le hn'
  have low : n ≤ a * m := by exact_mod_cast (div_le_iff₀ mp).mp lo
  have high : (a : ℝ) * m ≤ (1 + ε) * n := by
    rw [← le_div_iff₀ mp, mul_div_assoc]
    exact hi
  refine lt_of_le_of_lt ((div_le_iff₀ np).mpr ?_) hz'
  calc
    g n ≤ g (a * m) := hg low
    _ ≤ a * g m := ha.2 _ hm
    _ = z * ((a : ℝ) * m) := by unfold z; field_simp
    _ ≤ z * ((1 + ε) * n) := mul_le_mul_of_nonneg_left high hz
    _ = (1 + ε) * z * n := by ring

-- The empty-infimum observation and complete-graph embedding follow the
-- merged R1.H1 proof by @Orion258. The zero case is only a convention of sInf.
private theorem ramsey_compare {a b : ℕ} (hab : a ≤ b) (hb : diagonalRamsey b ≠ 0) :
    diagonalRamsey a ≤ diagonalRamsey b ∧ (0 < a → diagonalRamsey a ≠ 0) := by
  let S (k : ℕ) := {n : ℕ | ∀ G : SimpleGraph (Fin n),
    (⊤ : SimpleGraph (Fin k)).IsContained G ∨ (⊤ : SimpleGraph (Fin k)).IsContained Gᶜ}
  have sb : (S b).Nonempty := by
    by_contra h
    apply hb
    change sInf (S b) = 0
    rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty]
  have sub : S b ⊆ S a := by
    have e : (⊤ : SimpleGraph (Fin a)).IsContained (⊤ : SimpleGraph (Fin b)) :=
      (SimpleGraph.Embedding.completeGraph (Fin.castLEEmb hab)).isContained
    exact fun _ h G => (h G).imp e.trans e.trans
  refine ⟨Nat.sInf_le (sub (Nat.sInf_mem sb)), ?_⟩
  intro ha hz
  have hm : diagonalRamsey a ∈ S a := Nat.sInf_mem (sb.mono sub)
  rw [hz] at hm
  rcases hm (⊥ : SimpleGraph (Fin 0)) with h | h <;>
    obtain ⟨f⟩ := h <;> exact Fin.elim0 (f ⟨0, ha⟩)

private theorem correct (g : ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (k n : ℕ) (hk : 2 ≤ k)
    (h : g (k * n) ≤ k * g n + C * Real.sqrt n) :
    g (k * n) + (2 * C) * Real.sqrt (↑(k * n) : ℝ) ≤
      k * (g n + (2 * C) * Real.sqrt n) := by
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : Real.sqrt k ≤ (k : ℝ) - 1 / 2 := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg k)]
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg k)]
  nlinarith [mul_le_mul_of_nonneg_right hs
    (mul_nonneg hc (Real.sqrt_nonneg (n : ℝ)))]

private theorem vanish (C : ℝ) :
    Tendsto (fun n : ℕ => C * Real.sqrt n / n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine (tendsto_const_nhds.div_atTop h (a := C)).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  exact (div_eq_div_iff (by positivity) hp.ne').mpr (by
    rw [mul_assoc, ← sq, Real.sq_sqrt hp.le])

def H1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    Real.log (diagonalRamsey (2 * n) : ℝ) ≤
      2 * Real.log (diagonalRamsey n : ℝ) + C * Real.sqrt n

def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    Real.log (diagonalRamsey (3 * n) : ℝ) ≤
      3 * Real.log (diagonalRamsey n : ℝ) + C * Real.sqrt n

theorem main : H1 → H2 → type_of% @OMA.S_opg_diagonal_ramsey_numbers.main := by
  rintro ⟨A, ha, da⟩ ⟨B, hb, tb⟩
  by_cases hz : ∃ n : ℕ, 0 < n ∧ diagonalRamsey n = 0
  · obtain ⟨n, hn, zn⟩ := hz
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop n] with k hk
    have zk : diagonalRamsey k = 0 := by
      by_contra h
      exact (ramsey_compare hk h).2 hn zn
    have kp : (0 : ℝ) < k := by exact_mod_cast hn.trans_le hk
    change 0 = (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))
    rw [zk, Nat.cast_zero, Real.zero_rpow (one_div_ne_zero kp.ne')]
  have nz (n : ℕ) (hn : 0 < n) : diagonalRamsey n ≠ 0 := fun h => hz ⟨n, hn, h⟩
  let g (n : ℕ) := Real.log (diagonalRamsey n : ℝ)
  let C := A + B
  have hc : 0 ≤ C := add_nonneg ha hb
  let f (n : ℕ) := g n + 2 * C * Real.sqrt n
  have gm : Monotone g := by
    intro i j hij
    by_cases h : diagonalRamsey i = 0
    · simpa [g, h] using Real.log_natCast_nonneg (diagonalRamsey j)
    by_cases jp : 0 < j
    · have hle := (ramsey_compare hij (nz j jp)).1
      exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h) (by exact_mod_cast hle)
    · rw [show i = j by omega]
  have fm : Monotone f := by
    intro i j hij
    exact add_le_add (gm hij) (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr hij)) (by positivity))
  have fn (n : ℕ) : 0 ≤ f n :=
    add_nonneg (Real.log_natCast_nonneg _) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((da.and tb).and (eventually_ge_atTop 1))
  have hp := (hN N le_rfl).2
  have d (i : ℕ) (hi : N ≤ i) : f (2 * i) ≤ 2 * f i := by
    have h : g (2 * i) ≤ (↑(2 : ℕ) : ℝ) * g i + C * Real.sqrt i := by
      push_cast
      exact (hN i hi).1.1.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (Real.sqrt_nonneg _)))
    simpa only [Nat.cast_ofNat] using correct g C hc 2 i le_rfl h
  have t (i : ℕ) (hi : N ≤ i) : f (3 * i) ≤ 3 * f i := by
    have h : g (3 * i) ≤ (↑(3 : ℕ) : ℝ) * g i + C * Real.sqrt i := by
      push_cast
      exact (hN i hi).1.2.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) (Real.sqrt_nonneg _)))
    simpa only [Nat.cast_ofNat] using correct g C hc 3 i (by decide) h
  obtain ⟨L, hL⟩ := two_scales f fm fn N hp d t
  have rate : Tendsto (fun n : ℕ => g n / n) atTop (𝓝 L) := by
    simpa only [f, add_div, add_sub_cancel_right, sub_zero] using hL.sub (vanish (2 * C))
  refine ⟨Real.exp L, (Real.continuous_exp.continuousAt.tendsto.comp rate).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have pos : (0 : ℝ) < diagonalRamsey k := by exact_mod_cast Nat.pos_of_ne_zero (nz k hk)
  simp only [Function.comp_apply, g, Real.rpow_def_of_pos pos, div_eq_mul_inv, one_mul]

end OMA.R_opg_diagonal_ramsey_numbers_R2
