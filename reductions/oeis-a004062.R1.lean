import OMAStatements.S_oeis_a004062

/- Base-six repunits, an exponent-side reduction by @science-prince.
   The informal inverse-law interpretation is also discussed by @ckpxgfnksd-max:
   https://github.com/lefttosolve2/open-math-agents/pull/102797#issuecomment-7606369815
   H1 isolates infinitude; H2 asks only for the growth of the indices at hits.
   The proof passes from the sparse exponent scale to every integer cutoff
   on the repunit-value scale, including the open gaps between hits. -/
namespace OMA.R_oeis_a004062_R1
open Filter
open scoped Topology

/-- A hit at index k costs at most one base-six log unit of approximation
    when we replace its double-log of value by its single-log of index. -/
lemma lower {k x : ℕ} (hk : 2 ≤ k) (hx : (6^k - 1) / 5 ≤ x) :
    Real.log k / Real.log 6 - 1 ≤ Real.log (Real.log x / Real.log 6) / Real.log 6 := by
  have h6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have a : (6 : ℕ)^(k-1) ≤ x := by
    apply le_trans _ hx
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ]
    have : 0 < (6 : ℕ)^m := by positivity
    simp only [Nat.succ_sub_one]
    omega
  have b := Real.log_le_log (by positivity : 0 < (6 : ℝ)^(k-1))
    (show (6 : ℝ)^(k-1) ≤ x by exact_mod_cast a)
  rw [Real.log_pow] at b
  have c : (k : ℝ) / 6 ≤ Real.log x / Real.log 6 := by
    refine le_trans ?_ ((le_div_iff₀ h6).mpr b)
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
  have d := Real.log_le_log (by positivity) c
  rw [Real.log_div (by positivity) (by norm_num)] at d
  rw [div_sub_one h6.ne']
  exact div_le_div_of_nonneg_right d h6.le

/-- Before the next hit, its index gives an upper envelope for the double log. -/
lemma upper {k x : ℕ} (hx : 2 ≤ x) (h : x < (6^k - 1) / 5) :
    Real.log (Real.log x / Real.log 6) / Real.log 6 ≤ Real.log k / Real.log 6 := by
  have h6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have x1 : (1 : ℝ) < x := by exact_mod_cast (show 1 < x from hx)
  have a : (x : ℝ) ≤ 6^k := by exact_mod_cast (show x ≤ 6^k by omega)
  have b := Real.log_le_log (by positivity) a
  rw [Real.log_pow] at b
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos (Real.log_pos x1) h6) ((div_le_iff₀ h6).mpr b)) h6.le

/-- Infinitely many exponents produce a prime repunit. -/
def H1 : Prop := Set.Infinite {k : ℕ | Nat.Prime ((6^k - 1) / 5)}

/-- On the successful exponents alone, the single base-six logarithm of the
    exponent divided by its one-based rank tends to exp(-γ). -/
def H2 : Prop :=
  Tendsto (fun k : ℕ => (Real.log k / Real.log 6) /
    (Nat.count (fun j => Nat.Prime ((6^j - 1) / 5)) (k+1) : ℝ))
    (atTop ⊓ 𝓟 {k : ℕ | Nat.Prime ((6^k - 1) / 5)})
    (𝓝 (Real.exp (-Real.eulerMascheroniConstant)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a004062.main := by
  intro infinite law
  let R (k : ℕ) : ℕ := (6^k - 1) / 5
  let P (k : ℕ) := (R k).Prime
  change (Set.ofPred P).Infinite at infinite
  let p := Nat.nth P
  let r n := R (p n)
  have hR : StrictMono R := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    dsimp only [R]
    rw [pow_succ]
    have : 0 < (6 : ℕ)^n := by positivity
    omega
  have hp : StrictMono p := Nat.nth_strictMono infinite
  have hr : StrictMono r := hR.comp hp
  have hit (n : ℕ) : P (p n) := Nat.nth_mem_of_infinite infinite n
  have two (n : ℕ) : 2 ≤ p n := by
    by_contra! h
    have b := hR.monotone (show p n ≤ 1 by omega)
    have a : 2 ≤ R (p n) := Nat.Prime.two_le (hit n)
    have : R 1 = 1 := by decide
    omega
  let C (x : ℕ) := ((Finset.range (x+1)).filter fun k => P k ∧ R k ≤ x).card
  have existsNext (x : ℕ) : ∃ n, x < r n := ⟨x+1, hr.id_le _⟩
  let N (x : ℕ) := Nat.find (existsNext x)
  have next (x : ℕ) : x < r (N x) := Nat.find_spec (existsNext x)
  have prev {x n : ℕ} (hn : n < N x) : r n ≤ x :=
    le_of_not_gt (Nat.find_min (existsNext x) hn)
  have count (x : ℕ) : C x = N x := by
    have eq : ((Finset.range (x+1)).filter fun k => P k ∧ R k ≤ x) =
        (Finset.range (N x)).image p := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨_, hk, hx⟩
        obtain ⟨n, rfl⟩ : k ∈ Set.range p := by
          rw [show Set.range p = Set.ofPred P from Nat.range_nth_of_infinite infinite]
          exact hk
        exact ⟨n, hr.lt_iff_lt.mp (lt_of_le_of_lt hx (next x)), rfl⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨Nat.lt_succ_of_le ((hR.id_le _).trans (prev hn)), hit n, prev hn⟩
    unfold C
    rw [eq, Finset.card_image_of_injective _ hp.injective, Finset.card_range]
  have hN : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (r b)] with x hx
    exact (hr.lt_iff_lt.mp (hx.trans_lt (next x))).le

  let L (x : ℕ) := Real.log (Real.log x / Real.log 6) / Real.log 6
  let F (n : ℕ) := Real.log (p n) / Real.log 6
  let a := Real.exp (-Real.eulerMascheroniConstant)
  have hp' : Tendsto p atTop (atTop ⊓ 𝓟 (Set.ofPred P)) :=
    tendsto_inf.2 ⟨hp.tendsto_atTop, tendsto_principal.2 (Eventually.of_forall hit)⟩
  have slope : Tendsto (fun n => F n / ((n : ℝ) + 1)) atTop (𝓝 a) := by
    unfold H2 at law
    refine (law.comp hp').congr' (Eventually.of_forall fun n => ?_)
    change F n / (Nat.count P (p n + 1) : ℝ) = _
    rw [show Nat.count P (p n + 1) = n + 1 from Nat.count_nth_succ_of_infinite infinite n]
    simp
  have err : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have lo : Tendsto (fun n : ℕ => (F (n-1) - 1) / n) atTop (𝓝 a) := by
    have h := (slope.comp (tendsto_sub_atTop_nat 1)).sub err
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    change F (n-1) / ((↑(n-1 : ℕ) : ℝ) + 1) - 1 / n = _
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hn, sub_div]
  have hi : Tendsto (fun n : ℕ => F n / n) atTop (𝓝 a) := by
    have h := slope.mul ((tendsto_const_nhds (x := (1 : ℝ))).add err)
    rw [add_zero, mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [one_add_div (by positivity), div_mul_div_cancel₀ (by positivity)]
  have invLaw : Tendsto (fun x => L x / N x) atTop (𝓝 a) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lo.comp hN) (hi.comp hN) ?_ ?_
    · filter_upwards [hN.eventually (eventually_gt_atTop 0)] with x hx
      have hpos : 0 < N x := hx
      exact div_le_div_of_nonneg_right
        (lower (two (N x - 1)) (prev (show N x - 1 < N x by omega))) (by positivity)
    · filter_upwards [eventually_ge_atTop 2] with x hx
      exact div_le_div_of_nonneg_right (upper hx (next x)) (by positivity)
  change Tendsto (fun x => (C x : ℝ) / L x) atTop (𝓝 (Real.exp Real.eulerMascheroniConstant))
  simp_rw [count]
  simpa only [a, inv_div, ← Real.exp_neg, neg_neg] using invLaw.inv₀ (Real.exp_pos _).ne'

end OMA.R_oeis_a004062_R1
