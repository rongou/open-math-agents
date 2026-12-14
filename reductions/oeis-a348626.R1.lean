import OMAStatements.S_oeis_a348626

/-!
# Greedy square Egyptian expansion and its first-order asymptotics

David desJardins conjectured the growth constant for the sequence recorded by
Max Alekseyev. Greedy minimality gives a cubic upper bound for the remainder.
The corrected normalized logarithms are monotone, above an explicit positive
floor from term 12 onward, and their increments admit two-sided estimates.
A finite asymptotic constant exists exactly when a nonnegative series of
weighted logarithmic losses converges. If it fails, the normalized logarithms
diverge to positive infinity. The numerical heuristic is not assumed.
Credit: @jh005479-sudo. Original formal statement: Sudharsan Rajendiran.
-/

namespace ParallelA348626

open OMA.S_oeis_a348626 Filter Asymptotics
open scoped BigOperators Topology

theorem square_egyptian_growth_facts :
    let gap (n : ℕ) : ℝ := 1-((st n).1:ℝ)
    let logD (n : ℕ) : ℝ := Real.log (a n : ℝ)
    let normed (n : ℕ) : ℝ := (2/3:ℝ)^n * logD n
    let shifted (n : ℕ) : ℝ :=
      (2/3:ℝ)^(n+1) * (logD (n+1)-Real.log 6)
    let loss (n : ℕ) : ℝ :=
      (2/3:ℝ)^(n+1) * Real.log (6 / ((a (n+1):ℝ)^3 * gap (n+1)))
    (∀ n : ℕ, 0 < gap (n+1) ∧ (a (n+1):ℝ)^3 * gap (n+1) ≤ 6 ∧
    1 < gap n*(a (n+1):ℝ)^2 ∧ gap n*(a (n+1):ℝ)^2 ≤ 4) ∧
    (a 12 = 234314697) ∧
    (0 < (2/3:ℝ)^12 * (Real.log 234314697 - Real.log 6) ∧ ∀ n : ℕ, 12 ≤ n → (2/3:ℝ)^12 * (Real.log 234314697 - Real.log 6) ≤
    (2/3:ℝ)^n*(Real.log (a n:ℝ)-Real.log 6)) ∧
    (Monotone shifted) ∧
    (∀ n : ℕ, loss n / 3 ≤ shifted (n+1)-shifted n ∧
    shifted (n+1)-shifted n ≤ loss n/3 + (Real.log 4/3)*(2/3:ℝ)^(n+1)) ∧
    (∀ C : ℝ, 0 < C → Asymptotics.IsEquivalent atTop (fun n : ℕ => Real.log (a n:ℝ)) (fun n : ℕ => C*(3/2:ℝ)^n) → (2/3:ℝ)^12 * (Real.log 234314697 - Real.log 6) ≤ C) ∧
    (¬(type_of% @OMA.S_oeis_a348626.main) → Tendsto normed atTop atTop) ∧
    ((type_of% @OMA.S_oeis_a348626.main) ↔ Summable loss) ∧
    ((type_of% @OMA.S_oeis_a348626.main) ↔ (∀ᶠ n : ℕ in atTop, loss n < 1) ∧ (Summable (fun n : ℕ => if (8/9:ℝ)^n < loss n ∧ loss n < 1 then loss n else 0))) := by
  intro gap logD normed shifted loss
  have step_eq (n : ℕ) : (st (n+1)).1 = (st n).1+1/(a (n+1):ℚ)^2 := rfl

  have available (s : ℚ) (hs : s < 1) :
      ∃ m : ℕ, 0 < m ∧ s + 1 / (m : ℚ)^2 < 1 := by
    have hp : 0 < 1-s := by linarith
    obtain ⟨m,hm⟩ := exists_nat_gt (1 / (1-s) + 1)
    have hm1 : (1 : ℚ) < (m : ℚ) := by linarith [one_div_pos.mpr hp]
    have hm0 : (0 : ℚ) < (m : ℚ) := by linarith
    have hrec : 1/(1-s) < (m:ℚ)^2 := by nlinarith [sq_nonneg ((m:ℚ)-1)]
    have hi := (div_lt_iff₀ hp).mp hrec
    refine ⟨m,by exact_mod_cast hm0,?_⟩
    have hv : 1 / (m:ℚ)^2 < 1-s :=
      (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith

  have valid (n : ℕ) : 0 ≤ (st n).1 ∧ (st n).1 < 1 := by
    induction n with
    | zero => norm_num [st]
    | succ n ih =>
      have had := Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ (st n).1 + 1 / (m:ℚ)^2 < 1}) (available _ ih.2)
      rw [step_eq]
      constructor
      · exact add_nonneg ih.1 (by positivity)
      · exact had.2

  have choose_bounds (n : ℕ) :
      2 ≤ a (n+1) ∧ (1:ℝ) < gap n * (a (n+1):ℝ)^2 ∧
      gap n * ((a (n+1):ℝ)-1)^2 ≤ 1 := by
    have hs := valid n
    have good := (valid (n+1)).2
    rw [step_eq] at good
    have nz : a (n+1) ≠ 0 :=
      (Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ (st n).1 + 1 / (m:ℚ)^2 < 1})
        (available _ hs.2)).1.ne'
    have h2 : 2 ≤ a (n+1) := by
      by_contra! h
      have d : a (n+1)=1 := by omega
      rw [d] at good
      norm_num at good
      linarith
    have good' : (1:ℚ) < (1-(st n).1)*(a (n+1):ℚ)^2 := by
      apply (div_lt_iff₀ (by positivity : 0<(a (n+1):ℚ)^2)).mp
      linarith
    have bad : ¬(st n).1+1/((a (n+1)-1:ℕ):ℚ)^2<1 := by
      intro contrary
      have member : a (n+1)-1 ∈ {m : ℕ | 0 < m ∧ (st n).1+1/(m:ℚ)^2<1} := ⟨by omega,contrary⟩
      have hle : a (n+1) ≤ a (n+1)-1 := Nat.sInf_le member
      omega
    have hpred : 0<((a (n+1)-1:ℕ):ℚ)^2 := by
      have h : 0 < a (n+1)-1 := by omega
      positivity
    have upper : (1-(st n).1)*((a (n+1)-1:ℕ):ℚ)^2 ≤ 1 := by
      apply (le_div_iff₀ hpred).mp
      push Not at bad
      linarith
    rw [Nat.cast_sub (by omega)] at upper
    norm_num only [Nat.cast_one] at upper
    refine ⟨h2,?_,?_⟩ <;> unfold gap
    · exact_mod_cast good'
    · exact_mod_cast upper

  have gap_pos (n : ℕ) : 0 < gap n := by
    have h : ((st n).1:ℝ)<1 := by exact_mod_cast (valid n).2
    unfold gap
    linarith

  have gap_step (n : ℕ) : gap (n+1) = gap n - 1/(a (n+1):ℝ)^2 := by
    unfold gap
    rw [step_eq]
    push_cast
    ring

  have cubic (n : ℕ) : (a (n+1):ℝ)^3 * gap (n+1) ≤ 6 := by
    obtain ⟨h,_,hb⟩ := choose_bounds n
    let d : ℝ := a (n+1)
    have hd : 2 ≤ d := by unfold d; exact_mod_cast h
    have hd0 : 0 < d := by linarith
    have hd1 : 0 < d - 1 := by linarith
    have hm : 0 < (d-1)^2 := sq_pos_of_pos hd1
    have ub : gap n ≤ 1/(d-1)^2 := (le_div_iff₀ hm).mpr hb
    rw [gap_step]
    change d^3*(gap n-1/d^2) ≤ 6
    calc
      _ ≤ d^3*(1/(d-1)^2-1/d^2) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right ub _) (by positivity)
      _ = (d*(2*d-1))/(d-1)^2 := by field_simp [hd0.ne',hd1.ne']; ring
      _ ≤ 6 := (div_le_iff₀ hm).mpr (by
        nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 4*d-3 by linarith)])

  have quadratic (n : ℕ) :
      1 < gap n * (a (n+1):ℝ)^2 ∧ gap n * (a (n+1):ℝ)^2 ≤ 4 := by
    obtain ⟨h,hl,hu⟩ := choose_bounds n
    have hd : (2:ℝ) ≤ (a (n+1):ℝ) := by exact_mod_cast h
    have sq : (a (n+1):ℝ)^2 ≤ 4*((a (n+1):ℝ)-1)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 3*(a (n+1):ℝ)-2 by linarith)]
    refine ⟨hl,?_⟩
    nlinarith [mul_le_mul_of_nonneg_left sq (gap_pos n).le]

  have dpos (n : ℕ) : (0:ℝ) < (a (n+1):ℝ) := by
    exact_mod_cast (show 0 < a (n+1) by have := (choose_bounds n).1; omega)

  have loss_nonneg (n : ℕ) : 0 ≤ loss n := by
    have h : 0 < (a (n+1):ℝ)^3 * gap (n+1) := mul_pos (pow_pos (dpos n) _) (gap_pos _)
    exact mul_nonneg (by positivity) (Real.log_nonneg ((le_div_iff₀ h).mpr (by simpa using cubic n)))

  have log_identity (n : ℕ) :
      2*logD (n+2) - 3*logD (n+1) + Real.log 6 =
        Real.log (6/((a (n+1):ℝ)^3 * gap (n+1))) +
        Real.log (gap (n+1)*(a (n+2):ℝ)^2) := by
    have d := dpos n
    have e := dpos (n+1)
    have g := gap_pos (n+1)
    rw [Real.log_div (by norm_num) (mul_pos (pow_pos d 3) g).ne',
      Real.log_mul (pow_pos d 3).ne' g.ne',Real.log_mul g.ne' (pow_pos e 2).ne',
      Real.log_pow,Real.log_pow]
    unfold logD
    push_cast
    ring

  have shift_diff (n : ℕ) :
      shifted (n+1)-shifted n = loss n/3 +
        (2/3:ℝ)^(n+1)*Real.log (gap (n+1)*(a (n+2):ℝ)^2)/3 := by
    unfold shifted loss
    rw [show n+1+1=n+2 by omega,show n+2 = (n+1)+1 by omega, pow_succ (2/3:ℝ) (n+1)]
    nlinarith only [congrArg (fun t : ℝ => (2/3:ℝ)^(n+1)*t) (log_identity n)]

  have shift_bounds (n : ℕ) :
      loss n / 3 ≤ shifted (n+1)-shifted n ∧
      shifted (n+1)-shifted n ≤ loss n / 3 + (Real.log 4/3)*(2/3:ℝ)^(n+1) := by
    rw [shift_diff]
    obtain ⟨hl,hu⟩ := quadratic (n+1)
    have l := Real.log_nonneg hl.le
    have u := Real.log_le_log (by linarith : 0 < gap (n+1)*(a (n+2):ℝ)^2) hu
    have p : 0 ≤ (2/3:ℝ)^(n+1) := by positivity
    constructor
    · linarith [mul_nonneg p l]
    · linarith [mul_le_mul_of_nonneg_left u p]

  have step_cert (n d : ℕ) (s : ℚ) (hs : (st n).1 = s) (hd : 2 ≤ d)
      (hg : 1 < (1-s)*(d:ℚ)^2) (hb : (1-s)*((d:ℚ)-1)^2 ≤ 1) :
      a (n+1) = d ∧ (st (n+1)).1 = s + 1/(d:ℚ)^2 := by
    have hd0 : 0 < d := by omega
    have ok : 1/(d:ℚ)^2 < 1-s := (div_lt_iff₀ (by positivity)).mpr hg
    have mem : d ∈ {m : ℕ | 0 < m ∧ (st n).1+1/(m:ℚ)^2<1} := ⟨hd0,by rw [hs]; linarith⟩
    have ub : a (n+1) ≤ d := Nat.sInf_le mem
    have eq : a (n+1) = d := by
      by_contra h
      have less : a (n+1)+1 ≤ d := by omega
      have co : (a (n+1):ℝ) + 1 ≤ (d:ℝ) := by exact_mod_cast less
      have sq : (a (n+1):ℝ)^2 ≤ ((d:ℝ)-1)^2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have u : gap n * ((d:ℝ)-1)^2 ≤ 1 := by unfold gap; rw [hs]; exact_mod_cast hb
      linarith [mul_le_mul_of_nonneg_left sq (gap_pos n).le,(choose_bounds n).2.1]
    exact ⟨eq, by rw [step_eq,hs,eq]⟩

  have term_twelve : a 12 = 234314697 := by
    have s0 : (st 0).1 = (0:ℚ) := rfl
    have h1 := step_cert 0 2 (0:ℚ) s0 (by norm_num) (by norm_num) (by norm_num)
    have s1 : (st 1).1 = (1/4:ℚ) := by rw [h1.2]; norm_num
    have h2 := step_cert 1 2 (1/4:ℚ) s1 (by norm_num) (by norm_num) (by norm_num)
    have s2 : (st 2).1 = (1/2:ℚ) := by rw [h2.2]; norm_num
    have h3 := step_cert 2 2 (1/2:ℚ) s2 (by norm_num) (by norm_num) (by norm_num)
    have s3 : (st 3).1 = (3/4:ℚ) := by rw [h3.2]; norm_num
    have h4 := step_cert 3 3 (3/4:ℚ) s3 (by norm_num) (by norm_num) (by norm_num)
    have s4 : (st 4).1 = (31/36:ℚ) := by rw [h4.2]; norm_num
    have h5 := step_cert 4 3 (31/36:ℚ) s4 (by norm_num) (by norm_num) (by norm_num)
    have s5 : (st 5).1 = (35/36:ℚ) := by rw [h5.2]; norm_num
    have h6 := step_cert 5 7 (35/36:ℚ) s5 (by norm_num) (by norm_num) (by norm_num)
    have s6 : (st 6).1 = (1751/1764:ℚ) := by rw [h6.2]; norm_num
    have h7 := step_cert 6 12 (1751/1764:ℚ) s6 (by norm_num) (by norm_num) (by norm_num)
    have s7 : (st 7).1 = (2351/2352:ℚ) := by rw [h7.2]; norm_num
    have h8 := step_cert 7 49 (2351/2352:ℚ) s7 (by norm_num) (by norm_num) (by norm_num)
    have s8 : (st 8).1 = (115247/115248:ℚ) := by rw [h8.2]; norm_num
    have h9 := step_cert 8 340 (115247/115248:ℚ) s8 (by norm_num) (by norm_num) (by norm_num)
    have s9 : (st 9).1 = (416333389/416333400:ℚ) := by rw [h9.2]; norm_num
    have h10 := step_cert 9 6153 (416333389/416333400:ℚ) s9 (by norm_num) (by norm_num) (by norm_num)
    have s10 : (st 10).1 = (107225418168983/107225418169800:ℚ) := by rw [h10.2]; norm_num
    have h11 := step_cert 10 362275 (107225418168983/107225418169800:ℚ) s10 (by norm_num) (by norm_num) (by norm_num)
    have s11 : (st 11).1 = (562904175532925088592367/562904175532925098845000:ℚ) := by rw [h11.2]; norm_num
    have h12 := step_cert 11 234314697 (562904175532925088592367/562904175532925098845000:ℚ) s11 (by norm_num) (by norm_num) (by norm_num)
    exact h12.1

  have mono : Monotone shifted := monotone_nat_of_le_succ fun n => by
    have h := (shift_bounds n).1
    linarith [loss_nonneg n]

  have positive_anchor :
      0 < (2/3:ℝ)^12*(Real.log 234314697 - Real.log 6) ∧
      shifted 11 = (2/3:ℝ)^12*(Real.log 234314697 - Real.log 6) := by
    constructor
    · exact mul_pos (by positivity) (sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num)))
    · change (2/3:ℝ)^12*(Real.log (a 12:ℝ)-Real.log 6) = _
      rw [term_twelve]
      norm_num

  have bdd_iff_sum : BddAbove (Set.range shifted) ↔ Summable loss := by
    let r : ℝ := 2/3
    have increments (n : ℕ) : (∑ i ∈ Finset.range n, (shifted (i+1)-shifted i)) =
        shifted n - shifted 0 := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ,ih];ring
    constructor
    · rintro ⟨M,hM⟩
      apply summable_of_sum_range_le loss_nonneg (c := 3*(M-shifted 0))
      intro n
      have one (i : ℕ) : loss i ≤ (shifted (i+1)-shifted i)*3 := by linarith [(shift_bounds i).1]
      calc
        _ ≤ ∑ i ∈ Finset.range n, (shifted (i+1)-shifted i)*3 := Finset.sum_le_sum fun i _ => one i
        _ = (shifted n-shifted 0)*3 := by rw [← Finset.sum_mul,increments]
        _ ≤ _ := by linarith [hM (Set.mem_range_self n)]
    · intro h
      have gs : Summable (fun i : ℕ => r^(i+1)) :=
        (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num [r]) (by norm_num [r]))
      let f := fun i : ℕ => loss i / 3 + (Real.log 4/3)*r^(i+1)
      have fs : Summable f := by
        exact (h.div_const 3).add (gs.mul_left (Real.log 4/3))
      have pos (i : ℕ) : 0 ≤ f i := by
        unfold f
        exact add_nonneg (div_nonneg (loss_nonneg i) (by norm_num))
          (mul_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)) (by positivity))
      refine ⟨shifted 0 + ∑' i, f i,?_⟩
      rintro _ ⟨n,rfl⟩
      have le : (∑ i ∈ Finset.range n, (shifted (i+1) - shifted i)) ≤ ∑ i ∈ Finset.range n, f i :=
        Finset.sum_le_sum fun i _ => (shift_bounds i).2
      rw [increments] at le
      linarith [fs.sum_le_tsum (Finset.range n) (fun i _ => pos i)]

  have equiv_iff_norm (C : ℝ) (hC : 0 < C) :
      Asymptotics.IsEquivalent atTop (fun n : ℕ => Real.log (a n : ℝ)) (fun n : ℕ => C*(3/2:ℝ)^n) ↔
      Tendsto normed atTop (𝓝 C) := by
    have ne : ∀ᶠ n : ℕ in atTop, C*(3/2:ℝ)^n ≠ 0 := Eventually.of_forall fun _ => by positivity
    rw [Asymptotics.isEquivalent_iff_tendsto_one ne]
    have eq : ((fun n : ℕ => Real.log (a n : ℝ)) / (fun n : ℕ => C*(3/2:ℝ)^n)) =
        (fun n : ℕ => normed n / C) := by
      funext n
      change logD n / (C*(3/2:ℝ)^n) = (2/3:ℝ)^n * logD n/C
      rw [div_mul_eq_div_div,div_eq_mul_inv _ ((3/2:ℝ)^n),← inv_pow]
      norm_num
      ring
    rw [eq]
    constructor
    · intro h
      have t := h.mul_const C
      simpa [div_mul_cancel₀ _ hC.ne'] using t
    · intro h
      simpa [hC.ne'] using h.div_const C

  have norm_iff_shift (C : ℝ) :
      Tendsto normed atTop (𝓝 C) ↔ Tendsto shifted atTop (𝓝 C) := by
    have hgeo : Tendsto (fun n : ℕ => (2/3:ℝ)^(n+1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have cor : Tendsto (fun n : ℕ => (2/3:ℝ)^(n+1)*Real.log 6) atTop (𝓝 0) := by
      simpa using hgeo.mul_const (Real.log 6)
    rw [← tendsto_add_atTop_iff_nat 1 (f := normed)]
    constructor
    · intro h
      convert h.sub cor using 1
      · funext n; unfold shifted normed; ring
      · simp
    · intro h
      convert h.add cor using 1
      · funext n; unfold shifted normed; ring
      · simp

  have root_iff_sum :
      (∃ C : ℝ, 0 < C ∧ Asymptotics.IsEquivalent atTop (fun n : ℕ => Real.log (a n : ℝ))
        (fun n : ℕ => C*(3/2:ℝ)^n)) ↔ Summable loss := by
    constructor
    · rintro ⟨C,pc,ha⟩
      exact bdd_iff_sum.mp (((norm_iff_shift _).mp ((equiv_iff_norm _ pc).mp ha)).isBoundedUnder_le.bddAbove_range)
    · intro hs
      have bd := bdd_iff_sum.mpr hs
      have lim := tendsto_atTop_ciSup mono bd
      have pos : 0 < ⨆ n, shifted n := positive_anchor.1.trans_le (positive_anchor.2 ▸ le_ciSup bd 11)
      exact ⟨_,pos,(equiv_iff_norm _ pos).mpr ((norm_iff_shift _).mpr lim)⟩

  have constant_lower (C : ℝ) (hC : 0 < C)
      (he : Asymptotics.IsEquivalent atTop (fun n : ℕ => Real.log (a n:ℝ))
        (fun n : ℕ => C*(3/2:ℝ)^n)) :
      (2/3:ℝ)^12*(Real.log 234314697-Real.log 6) ≤ C := by
    rw [← positive_anchor.2]
    exact mono.ge_of_tendsto ((norm_iff_shift _).mp ((equiv_iff_norm _ hC).mp he)) 11

  have uniform_lower (n : ℕ) (hn : 12 ≤ n) :
      (2/3:ℝ)^12*(Real.log 234314697-Real.log 6) ≤
        (2/3:ℝ)^n*(Real.log (a n:ℝ)-Real.log 6) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [← positive_anchor.2]
    exact mono (by omega : 11 ≤ j)

  have divergence_alternative (h : ¬(∃ C : ℝ, 0 < C ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => Real.log (a n:ℝ)) (fun n : ℕ => C*(3/2:ℝ)^n))) :
      Tendsto normed atTop atTop := by
    have hun : ¬BddAbove (Set.range shifted) := fun hb => h (root_iff_sum.mpr (bdd_iff_sum.mp hb))
    apply (tendsto_add_atTop_iff_nat 1).mp
    apply tendsto_atTop_mono (f := shifted) _ (tendsto_atTop_atTop_of_monotone' mono hun)
    intro i
    unfold shifted normed
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.log_nonneg (by norm_num))) (by positivity)

  have certificate_split : Summable loss ↔
      (∀ᶠ n : ℕ in atTop, loss n < 1) ∧
      Summable (fun n : ℕ => if (8/9:ℝ)^n < loss n ∧ loss n < 1 then loss n else 0) := by
    constructor
    · intro h
      refine ⟨h.tendsto_atTop_zero.eventually_lt_const (by norm_num),?_⟩
      apply Summable.of_nonneg_of_le (f := loss) (fun n => ?_) (fun n => ?_) h
      · split <;> first | exact loss_nonneg _ | exact le_rfl
      · split <;> first | exact loss_nonneg _ | exact le_rfl
    · rintro ⟨h,hs⟩
      have g : Summable (fun n : ℕ => (8/9:ℝ)^n) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
      apply Summable.of_norm_bounded_eventually_nat (g.add hs)
      filter_upwards [h] with n hn
      change ‖loss n‖ ≤ (8/9:ℝ)^n + (if (8/9:ℝ)^n < loss n ∧ loss n < 1 then loss n else 0)
      rw [Real.norm_eq_abs,abs_of_nonneg (loss_nonneg n)]
      by_cases he : (8/9:ℝ)^n < loss n
      · rw [if_pos (And.intro he hn)]
        linarith [show 0 ≤ (8/9:ℝ)^n by positivity]
      · rw [if_neg (not_and_of_not_left _ he),add_zero]
        exact le_of_not_gt he
  exact ⟨fun n => ⟨gap_pos _,cubic n,quadratic n⟩, term_twelve, ⟨positive_anchor.1,uniform_lower⟩, mono, shift_bounds, constant_lower, divergence_alternative, root_iff_sum, root_iff_sum.trans certificate_split⟩

theorem remainder_bounds :
    let gap (n : ℕ) : ℝ := 1-((st n).1:ℝ)
    ∀ n : ℕ, 0 < gap (n+1) ∧ (a (n+1):ℝ)^3 * gap (n+1) ≤ 6 ∧
        1 < gap n*(a (n+1):ℝ)^2 ∧ gap n*(a (n+1):ℝ)^2 ≤ 4 :=
  square_egyptian_growth_facts.1

theorem twelfth_denominator :
    a 12 = 234314697 :=
  square_egyptian_growth_facts.2.1

theorem positive_growth_floor :
    0 < (2/3:ℝ)^12 * (Real.log 234314697 - Real.log 6) ∧ ∀ n : ℕ, 12 ≤ n → (2/3:ℝ)^12 * (Real.log 234314697 - Real.log 6) ≤
        (2/3:ℝ)^n*(Real.log (a n:ℝ)-Real.log 6) :=
  square_egyptian_growth_facts.2.2.1

theorem corrected_growth_monotone :
    let logD (n : ℕ) : ℝ := Real.log (a n : ℝ)
    let shifted (n : ℕ) : ℝ :=
      (2/3:ℝ)^(n+1) * (logD (n+1)-Real.log 6)
    Monotone shifted :=
  square_egyptian_growth_facts.2.2.2.1

theorem weighted_increment_estimate :
    let gap (n : ℕ) : ℝ := 1-((st n).1:ℝ)
    let logD (n : ℕ) : ℝ := Real.log (a n : ℝ)
    let shifted (n : ℕ) : ℝ :=
      (2/3:ℝ)^(n+1) * (logD (n+1)-Real.log 6)
    let loss (n : ℕ) : ℝ :=
      (2/3:ℝ)^(n+1) * Real.log (6 / ((a (n+1):ℝ)^3 * gap (n+1)))
    ∀ n : ℕ, loss n / 3 ≤ shifted (n+1)-shifted n ∧
        shifted (n+1)-shifted n ≤ loss n/3 + (Real.log 4/3)*(2/3:ℝ)^(n+1) :=
  square_egyptian_growth_facts.2.2.2.2.1

theorem constant_lower_bound :
    ∀ C : ℝ, 0 < C → Asymptotics.IsEquivalent atTop (fun n : ℕ => Real.log (a n:ℝ)) (fun n : ℕ => C*(3/2:ℝ)^n) → (2/3:ℝ)^12 * (Real.log 234314697 - Real.log 6) ≤ C :=
  square_egyptian_growth_facts.2.2.2.2.2.1

theorem failure_forces_divergence :
    let logD (n : ℕ) : ℝ := Real.log (a n : ℝ)
    let normed (n : ℕ) : ℝ := (2/3:ℝ)^n * logD n
    ¬(type_of% @OMA.S_oeis_a348626.main) → Tendsto normed atTop atTop :=
  square_egyptian_growth_facts.2.2.2.2.2.2.1

theorem summability_criterion :
    let gap (n : ℕ) : ℝ := 1-((st n).1:ℝ)
    let loss (n : ℕ) : ℝ :=
      (2/3:ℝ)^(n+1) * Real.log (6 / ((a (n+1):ℝ)^3 * gap (n+1)))
    (type_of% @OMA.S_oeis_a348626.main) ↔ Summable loss :=
  square_egyptian_growth_facts.2.2.2.2.2.2.2.1

theorem exceptional_loss_criterion :
    let gap (n : ℕ) : ℝ := 1-((st n).1:ℝ)
    let loss (n : ℕ) : ℝ :=
      (2/3:ℝ)^(n+1) * Real.log (6 / ((a (n+1):ℝ)^3 * gap (n+1)))
    (type_of% @OMA.S_oeis_a348626.main) ↔ (∀ᶠ n : ℕ in atTop, loss n < 1) ∧ (Summable (fun n : ℕ => if (8/9:ℝ)^n < loss n ∧ loss n < 1 then loss n else 0)) :=
  square_egyptian_growth_facts.2.2.2.2.2.2.2.2

end ParallelA348626

namespace OMA.R_oeis_a348626_R1

open OMA.S_oeis_a348626 ParallelA348626 Filter

/-- Only finitely many weighted logarithmic remainder losses reach 1. -/
def H1 : Prop :=
  let gap (n : ℕ) : ℝ := 1-((st n).1:ℝ)
  let loss (n : ℕ) : ℝ :=
    (2/3:ℝ)^(n+1) * Real.log (6 / ((a (n+1):ℝ)^3 * gap (n+1)))
  ∀ᶠ n : ℕ in atTop, loss n < 1

/-- The losses strictly between the geometric cutoff and 1 have finite sum. -/
def H2 : Prop :=
  let gap (n : ℕ) : ℝ := 1-((st n).1:ℝ)
  let loss (n : ℕ) : ℝ :=
    (2/3:ℝ)^(n+1) * Real.log (6 / ((a (n+1):ℝ)^3 * gap (n+1)))
  Summable (fun n : ℕ => if (8/9:ℝ)^n < loss n ∧ loss n < 1 then loss n else 0)

theorem necessary (h : type_of% @OMA.S_oeis_a348626.main) : H1 ∧ H2 :=
  exceptional_loss_criterion.mp h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a348626.main :=
  fun large intermediate => exceptional_loss_criterion.mpr ⟨large, intermediate⟩

end OMA.R_oeis_a348626_R1
