import OMAStatements.S_opg_diagonal_ramsey_numbers

-- Reduction opg-diagonal-ramsey-numbers.R3 of opg-diagonal-ramsey-numbers

/-!
# Near-supermultiplicativity of diagonal Ramsey numbers implies the growth constant exists

Write `g k = log R(k,k)`. The limit of `R(k,k) ^ (1 / k)` exists as soon as two facts hold.

* `H1` (open): approximate supermultiplicativity with a loss that is subexponential in the
  *smaller* clique size. For every `ε > 0` there is `M` such that
  `R(m) R(n) ≤ e^{ε m} R(m + n)` whenever `M ≤ m ≤ n`. A loss polynomial in the smaller size `m`
  (as for `R(k) ≈ c^k k^β`, where the loss is about `(m n / (m + n))^β ≤ m^β`) or of order
  `e^{C √m}` is allowed. This is a regularity condition that convergence alone does not give:
  convergence of `g k / k` only controls `g m + g n - g (m + n)` up to `o(n)`, while `H1` asks for
  `o(m)` even when `n` is much larger than `m`.
* `H2` (classical): the Erdős–Szekeres bound `R(k + 1, k + 1) ≤ C(2k, k)`, giving `g k ≤ k log 4`.

The proof is a Fekete-type argument with errors. Iterating `H1` along multiples of a fixed `m`
gives `g (q m) ≥ q (g m - ε m)`. Monotonicity of `R` (by inclusion of the defining sets) fills
the gap between `q m` and `n < (q + 1) m`, which yields
`g n / n ≥ g m / m - ε - (log 4) m / n` for all `n ≥ m ≥ M`. Taking `m` with `g m / m` near the
supremum of the tail shows that `g k / k` is a Cauchy sequence, and `R(k) ^ (1 / k) = exp (g k / k)`.
If some defining set is empty, `R` vanishes from that point on and the limit is `0`; this case
split is the observation of the merged proof of `opg-diagonal-ramsey-numbers.R1.H1`.
-/

open Filter Topology OMA.S_opg_diagonal_ramsey_numbers

namespace OMA.R_opg_diagonal_ramsey_numbers_R3

/-- A zero infimum at a positive clique size forces the defining sets at larger sizes to be empty
(as in the merged proof of `opg-diagonal-ramsey-numbers.R1.H1`). -/
private theorem diagonalRamsey_zero_of_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hz : diagonalRamsey a = 0) : diagonalRamsey b = 0 := by
  unfold diagonalRamsey at hz ⊢
  rw [Nat.sInf_eq_zero] at hz ⊢
  have hempty := hz.resolve_left (by
    intro h
    rcases h (⊥ : SimpleGraph (Fin 0)) with hcopy | hcopy <;>
      obtain ⟨f⟩ := hcopy <;> exact Fin.elim0 (f ⟨0, ha⟩))
  right
  rw [Set.eq_empty_iff_forall_notMem] at hempty ⊢
  intro n hn
  have hcopy : (⊤ : SimpleGraph (Fin a)).IsContained (⊤ : SimpleGraph (Fin b)) :=
    (SimpleGraph.Embedding.completeGraph (Fin.castLEEmb hab)).isContained
  exact hempty n (fun G => (hn G).imp hcopy.trans hcopy.trans)

/-- Monotonicity: if the defining set at `b` is nonempty, then `R(a) ≤ R(b)` for `a ≤ b`. -/
private theorem diagonalRamsey_mono {a b : ℕ} (hab : a ≤ b) (hb : diagonalRamsey b ≠ 0) :
    diagonalRamsey a ≤ diagonalRamsey b := by
  have hne : {N : ℕ | ∀ C : SimpleGraph (Fin N),
      (⊤ : SimpleGraph (Fin b)).IsContained C ∨
        (⊤ : SimpleGraph (Fin b)).IsContained Cᶜ}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    apply hb
    unfold diagonalRamsey
    rw [h, Nat.sInf_empty]
  have hmem := Nat.sInf_mem hne
  have hcopy : (⊤ : SimpleGraph (Fin a)).IsContained (⊤ : SimpleGraph (Fin b)) :=
    (SimpleGraph.Embedding.completeGraph (Fin.castLEEmb hab)).isContained
  unfold diagonalRamsey
  apply Nat.sInf_le
  intro C
  exact (hmem C).imp hcopy.trans hcopy.trans

/-- Iterating near-superadditivity along the multiples of a fixed `m`. -/
private theorem iterate_multiples (g : ℕ → ℝ) (ε : ℝ) (M : ℕ)
    (hsuper : ∀ m n : ℕ, M ≤ m → m ≤ n → g m + g n ≤ g (m + n) + ε * m)
    {m : ℕ} (hm : M ≤ m) (q : ℕ) :
    ((q : ℝ) + 1) * g m ≤ g ((q + 1) * m) + (q : ℝ) * ε * m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := hsuper m ((q + 1) * m) hm (Nat.le_mul_of_pos_left m (Nat.succ_pos q))
    have e : m + (q + 1) * m = (q + 1 + 1) * m := by ring
    rw [e] at h
    push_cast
    linarith

/-- The key one-sided estimate `n (g m - ε m) ≤ m g n + B m ^ 2` for `M ≤ m ≤ n`, that is,
`g n / n ≥ g m / m - ε - B m / n`. -/
private theorem lower_estimate (g : ℕ → ℝ) (B ε : ℝ) (hB : 0 ≤ B) (hε : 0 < ε) (M : ℕ)
    (hnonneg : ∀ n, 0 ≤ g n)
    (hupper : ∀ n, 0 < n → g n ≤ B * n)
    (hmono : ∀ m n, 0 < m → m ≤ n → g m ≤ g n)
    (hsuper : ∀ m n : ℕ, M ≤ m → m ≤ n → g m + g n ≤ g (m + n) + ε * m)
    {m n : ℕ} (hMm : M ≤ m) (hm0 : 0 < m) (hmn : m ≤ n) :
    (n : ℝ) * (g m - ε * m) ≤ m * g n + B * (m : ℝ) ^ 2 := by
  obtain ⟨q, hq⟩ : ∃ q, n / m = q + 1 :=
    ⟨n / m - 1, by have := Nat.div_pos hmn hm0; omega⟩
  have hlow : (q + 1) * m ≤ n := by rw [← hq]; exact Nat.div_mul_le_self n m
  have hhigh : n < (q + 1 + 1) * m := by
    rw [← hq, add_mul, one_mul]; exact Nat.lt_div_mul_add hm0
  have hiter := iterate_multiples g ε M hsuper hMm q
  have hmon := hmono ((q + 1) * m) n (Nat.mul_pos (Nat.succ_pos q) hm0) hlow
  have hhighR : (n : ℝ) < ((q : ℝ) + 1 + 1) * m := by exact_mod_cast hhigh
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hgm := hupper m hm0
  have hgn := hnonneg n
  have hεm : 0 ≤ ε * (m : ℝ) := by positivity
  by_cases hx : 0 ≤ g m - ε * m
  · have h1 : (n : ℝ) * (g m - ε * m) ≤ ((q : ℝ) + 1 + 1) * m * (g m - ε * m) :=
      mul_le_mul_of_nonneg_right hhighR.le hx
    have h2 : ((q : ℝ) + 1) * (g m - ε * m) ≤ g n := by
      have e : ((q : ℝ) + 1) * (g m - ε * m) = ((q : ℝ) + 1) * g m - (q : ℝ) * ε * m - ε * m := by
        ring
      rw [e]
      linarith
    have h3 : (m : ℝ) * (((q : ℝ) + 1) * (g m - ε * m)) ≤ m * g n :=
      mul_le_mul_of_nonneg_left h2 hmR.le
    have h4 : (m : ℝ) * (g m - ε * m) ≤ m * (B * m) :=
      mul_le_mul_of_nonneg_left (by linarith) hmR.le
    have e : ((q : ℝ) + 1 + 1) * m * (g m - ε * m) =
        (m : ℝ) * (((q : ℝ) + 1) * (g m - ε * m)) + (m : ℝ) * (g m - ε * m) := by ring
    have e' : (m : ℝ) * (B * m) = B * (m : ℝ) ^ 2 := by ring
    linarith
  · replace hx := not_le.mp hx
    have h1 : (n : ℝ) * (g m - ε * m) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hx.le
    have h2 : 0 ≤ (m : ℝ) * g n := mul_nonneg hmR.le hgn
    have h3 : 0 ≤ B * (m : ℝ) ^ 2 := by positivity
    linarith

/-- Fekete-type lemma with errors in the smaller summand: a nonnegative sequence that is
monotone on the positive integers, at most linear, and near-superadditive in the sense of `H1`
has a Cauchy sequence of averages `g n / n`. -/
private theorem cauchySeq_of_near_superadditive (g : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hnonneg : ∀ n, 0 ≤ g n)
    (hupper : ∀ n, 0 < n → g n ≤ B * n)
    (hmono : ∀ m n, 0 < m → m ≤ n → g m ≤ g n)
    (hsuper : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n →
      g m + g n ≤ g (m + n) + ε * m) :
    CauchySeq (fun n : ℕ => g n / n) := by
  rw [Metric.cauchySeq_iff']
  intro δ hδ
  have hε : 0 < δ / 4 := by positivity
  obtain ⟨M, hM⟩ := hsuper (δ / 4) hε
  have hT : ((fun n : ℕ => g n / n) '' Set.Ici (max M 1)).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (Set.mem_Ici.mpr le_rfl)⟩
  have hTbdd : BddAbove ((fun n : ℕ => g n / n) '' Set.Ici (max M 1)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    have hn0 : 0 < n := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right M 1) hn)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [div_le_iff₀ hnR]
    exact hupper n hn0
  obtain ⟨_, ⟨m, hm, rfl⟩, hmS⟩ := exists_lt_of_lt_csSup hT
    (show sSup ((fun n : ℕ => g n / n) '' Set.Ici (max M 1)) - δ / 4 <
      sSup ((fun n : ℕ => g n / n) '' Set.Ici (max M 1)) by linarith)
  have hm1 : 1 ≤ m := le_trans (le_max_right M 1) hm
  have hMm : M ≤ m := le_trans (le_max_left M 1) hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  obtain ⟨K, hK⟩ := exists_nat_ge (B * m / (δ / 4))
  have key : ∀ n : ℕ, max m K ≤ n →
      sSup ((fun n : ℕ => g n / n) '' Set.Ici (max M 1)) - 3 * (δ / 4) ≤ g n / n ∧
        g n / n ≤ sSup ((fun n : ℕ => g n / n) '' Set.Ici (max M 1)) := by
    intro n hn
    have hmn : m ≤ n := le_trans (le_max_left _ _) hn
    have hKn : K ≤ n := le_trans (le_max_right _ _) hn
    have hn0 : 0 < n := lt_of_lt_of_le hm1 hmn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    constructor
    · have hlb := lower_estimate g B (δ / 4) hB hε M hnonneg hupper hmono hM hMm hm1 hmn
      have hKR : B * m / (δ / 4) ≤ n := le_trans hK (by exact_mod_cast hKn)
      have hBm : B * m ≤ n * (δ / 4) := (div_le_iff₀ hε).mp hKR
      have h1 : (m : ℝ) * (B * m) ≤ m * (n * (δ / 4)) := mul_le_mul_of_nonneg_left hBm hmR.le
      have h2 : g m / m - 2 * (δ / 4) ≤ g n / n := by
        have e : g m / m - 2 * (δ / 4) = (g m - 2 * (δ / 4) * m) / m := by
          field_simp
        rw [e, div_le_div_iff₀ hmR hnR]
        have e1 : (m : ℝ) * (B * m) = B * (m : ℝ) ^ 2 := by ring
        nlinarith
      linarith
    · exact le_csSup hTbdd ⟨n, show max M 1 ≤ n from le_trans hm hmn, rfl⟩
  refine ⟨max m K, fun n hn => ?_⟩
  have hn' := key n hn
  have hN := key (max m K) le_rfl
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [hn'.1, hn'.2, hN.1, hN.2]

/-- Approximate supermultiplicativity of the diagonal Ramsey numbers, with a loss `e^{o(m)}` in the
smaller clique size `m`: `R(m) R(n) ≤ e^{ε m} R(m + n)` for `M(ε) ≤ m ≤ n`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n →
    Real.log (diagonalRamsey m : ℝ) + Real.log (diagonalRamsey n : ℝ) ≤
      Real.log (diagonalRamsey (m + n) : ℝ) + ε * (m : ℝ)

/-- The Erdős–Szekeres upper bound `R(k + 1, k + 1) ≤ C(2k, k)`. -/
def H2 : Prop :=
  ∀ k : ℕ, diagonalRamsey (k + 1) ≤ (2 * k).choose k

theorem main : H1 → H2 → type_of% @OMA.S_opg_diagonal_ramsey_numbers.main := by
  intro h1 h2
  by_cases hzero : ∃ a : ℕ, 0 < a ∧ diagonalRamsey a = 0
  · obtain ⟨a, ha, hz⟩ := hzero
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop a] with k hk
    have hk' : (k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (ha.trans_le hk))
    change 0 = (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))
    rw [diagonalRamsey_zero_of_le ha hk hz, Nat.cast_zero, Real.zero_rpow (one_div_ne_zero hk')]
  · have hpos : ∀ k : ℕ, 0 < k → (0 : ℝ) < diagonalRamsey k := fun k hk =>
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun hz => hzero ⟨k, hk, hz⟩)
    have hupper : ∀ n : ℕ, 0 < n → Real.log (diagonalRamsey n : ℝ) ≤ Real.log 4 * n := by
      intro n hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hb : diagonalRamsey (k + 1) ≤ 4 ^ (k + 1) :=
        calc diagonalRamsey (k + 1) ≤ (2 * k).choose k := h2 k
          _ ≤ 2 ^ (2 * k) := Nat.choose_le_two_pow _ _
          _ = 4 ^ k := by rw [pow_mul]; norm_num
          _ ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
      calc Real.log (diagonalRamsey (k + 1) : ℝ) ≤ Real.log ((4 : ℝ) ^ (k + 1)) :=
            Real.log_le_log (hpos _ (Nat.succ_pos k)) (by exact_mod_cast hb)
        _ = Real.log 4 * ((k + 1 : ℕ) : ℝ) := by rw [Real.log_pow]; ring
    have hmono : ∀ m n : ℕ, 0 < m → m ≤ n →
        Real.log (diagonalRamsey m : ℝ) ≤ Real.log (diagonalRamsey n : ℝ) := by
      intro m n hm hmn
      have hn : diagonalRamsey n ≠ 0 := fun hz => hzero ⟨n, lt_of_lt_of_le hm hmn, hz⟩
      exact Real.log_le_log (hpos m hm) (by exact_mod_cast diagonalRamsey_mono hmn hn)
    let u (k : ℕ) : ℝ := Real.log (diagonalRamsey k : ℝ) / (k : ℝ)
    have hc : CauchySeq u :=
      cauchySeq_of_near_superadditive (fun n => Real.log (diagonalRamsey n : ℝ)) (Real.log 4)
        (Real.log_nonneg (by norm_num)) (fun n => Real.log_natCast_nonneg _) hupper hmono h1
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨Real.exp l, (Real.continuous_exp.continuousAt.tendsto.comp hl).congr' ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hbase : 0 < (diagonalRamsey k : ℝ) := hpos k hk
    change Real.exp (u k) = (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))
    rw [Real.rpow_def_of_pos hbase, mul_one_div]

end OMA.R_opg_diagonal_ramsey_numbers_R3
