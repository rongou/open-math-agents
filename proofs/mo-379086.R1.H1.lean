import OMAReductions.R_mo_379086_R1

namespace OMA.P_mo_379086_R1_H1

open OMA.S_mo_379086
open DieStopped DieStream DieAnswer DieFinite DieExtinction MeasureTheory Filter
open scoped ENNReal Topology

/-! ## Part 1: Exponential supermartingale and finite opposite-sign tail -/

private lemma exp_le_quad {u : ℝ} (hu : |u| ≤ 1 / 4) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have h1 : -(1 / 4) ≤ u ∧ u ≤ 1 / 4 := abs_le.mp hu
  have hpos : 0 < 1 - u / 2 := by linarith
  have hlow : 1 - u / 2 ≤ Real.exp (-u / 2) := by
    have h := Real.add_one_le_exp (-u / 2)
    linarith
  have hhalf : Real.exp (u / 2) ≤ 1 / (1 - u / 2) := by
    rw [le_div_iff₀ hpos]
    calc Real.exp (u / 2) * (1 - u / 2)
        ≤ Real.exp (u / 2) * Real.exp (-u / 2) :=
          mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
      _ = Real.exp (u / 2 + (-u / 2)) := (Real.exp_add _ _).symm
      _ = 1 := by ring_nf; exact Real.exp_zero
  have hsq : Real.exp u ≤ 1 / (1 - u / 2) ^ 2 := by
    calc Real.exp u = Real.exp (u / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
      _ ≤ (1 / (1 - u / 2)) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hhalf 2
      _ = 1 / (1 - u / 2) ^ 2 := by rw [div_pow, one_pow]
  refine hsq.trans ?_
  rw [div_le_iff₀ (sq_pos_of_pos hpos)]
  have hpoly : 1 ≤ (1 + u + u ^ 2) * (1 - u / 2) ^ 2 := by
    have hdiff : (1 + u + u ^ 2) * (1 - u / 2) ^ 2 - 1 = u ^ 2 / 4 * (1 - 3 * u + u ^ 2) := by
      ring
    have hfac : 0 ≤ 1 - 3 * u + u ^ 2 := by nlinarith
    have hsq_nn : 0 ≤ u ^ 2 / 4 := by positivity
    nlinarith
  exact hpoly

private lemma sum_gain_eq {n k : ℕ} (hk : k ≤ n) :
    (∑ x : Fin n, gain k (x.val + 1)) = (n : ℝ) * drift n k := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hfg := OMA.R_mo_379086_R1.face_gain n k hk
    unfold drift
    have h2n : (2 : ℝ) * (n : ℝ) ≠ 0 := by positivity
    field_simp [h2n]
    linarith

private lemma abs_gain_le {n : ℕ} (k : ℕ) (x : Fin n) :
    |gain k (x.val + 1)| ≤ (n : ℝ) := by
  have hx : ((x.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt x.isLt
  have hnn : (0 : ℝ) ≤ ((x.val + 1 : ℕ) : ℝ) := by positivity
  unfold gain
  split_ifs
  · rw [abs_of_nonneg hnn]; exact hx
  · rw [abs_neg, abs_of_nonneg hnn]; exact hx

private lemma exists_exp_tilt {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (sgn : ℝ) (hpos : 0 < sgn * drift n k) :
    ∃ lam : ℝ, 0 < lam ∧
      (∑ x : Fin n, Real.exp (-lam * sgn * gain k (x.val + 1))) ≤ (n : ℝ) := by
  let μ : ℝ := sgn * drift n k
  have hμ : 0 < μ := hpos
  let B : ℝ := |sgn| * (n : ℝ) + 1
  have hB : 0 < B := by dsimp only [B]; positivity
  let lam : ℝ := min (1 / (4 * B)) (μ / (2 * B ^ 2))
  have hlam : 0 < lam := lt_min (by positivity) (by positivity)
  have hlam_1 : lam ≤ 1 / (4 * B) := min_le_left _ _
  have hlam_2 : lam ≤ μ / (2 * B ^ 2) := min_le_right _ _
  refine ⟨lam, hlam, ?_⟩
  have hterm (x : Fin n) :
      Real.exp (-lam * sgn * gain k (x.val + 1)) ≤
        1 - lam * (sgn * gain k (x.val + 1)) + lam ^ 2 * B ^ 2 := by
    let X : ℝ := sgn * gain k (x.val + 1)
    have hX : |X| ≤ B := by
      dsimp only [X, B]
      rw [abs_mul]
      have hg := abs_gain_le k x
      nlinarith [abs_nonneg sgn]
    have hu : |-lam * X| ≤ 1 / 4 := by
      rw [abs_mul, abs_neg, abs_of_pos hlam]
      have h1 : lam * |X| ≤ (1 / (4 * B)) * B :=
        mul_le_mul hlam_1 hX (abs_nonneg X) (by positivity)
      have h2 : (1 / (4 * B)) * B = 1 / 4 := by field_simp [hB.ne']
      linarith
    have hexp := exp_le_quad hu
    have hsq : (-lam * X) ^ 2 ≤ lam ^ 2 * B ^ 2 := by
      have h1 : (-lam * X) ^ 2 = (lam * |X|) ^ 2 := by
        calc (-lam * X) ^ 2 = lam ^ 2 * X ^ 2 := by ring
          _ = lam ^ 2 * |X| ^ 2 := by rw [sq_abs]
          _ = (lam * |X|) ^ 2 := by ring
      rw [h1, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hX hlam.le) 2
    have hrew : -lam * sgn * gain k (x.val + 1) = -lam * X := by dsimp only [X]; ring
    rw [hrew]
    linarith
  calc ∑ x : Fin n, Real.exp (-lam * sgn * gain k (x.val + 1))
      ≤ ∑ x : Fin n, (1 - lam * (sgn * gain k (x.val + 1)) + lam ^ 2 * B ^ 2) :=
        Finset.sum_le_sum fun x _ => hterm x
    _ = (n : ℝ) - lam * ((n : ℝ) * μ) + (n : ℝ) * (lam ^ 2 * B ^ 2) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
          sum_gain_eq hk]
        dsimp only [μ]
        ring
    _ ≤ (n : ℝ) := by
        have hB2 : lam * B ^ 2 ≤ μ / 2 := by
          have h1 : lam * B ^ 2 ≤ (μ / (2 * B ^ 2)) * B ^ 2 :=
            mul_le_mul_of_nonneg_right hlam_2 (by positivity)
          have h2 : (μ / (2 * B ^ 2)) * B ^ 2 = μ / 2 := by field_simp [hB.ne']
          linarith
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hdiff_nn : 0 ≤ μ - lam * B ^ 2 := by linarith
        have hprod_nn : 0 ≤ (n : ℝ) * lam * (μ - lam * B ^ 2) := by positivity
        have hident : (n : ℝ) - lam * ((n : ℝ) * μ) + (n : ℝ) * (lam ^ 2 * B ^ 2) =
            (n : ℝ) - (n : ℝ) * lam * (μ - lam * B ^ 2) := by ring
        linarith

private lemma sum_exp_pathPay_le {n k : ℕ} (lam sgn : ℝ)
    (hstep : (∑ x : Fin n, Real.exp (-lam * sgn * gain k (x.val + 1))) ≤ (n : ℝ))
    (N s : ℕ) :
    (∑ w : Word n N, Real.exp (-lam * sgn * pathPay k (gain k) N s w)) ≤ (n : ℝ) ^ N := by
  classical
  induction N generalizing s with
  | zero =>
    simp [pathPay]
  | succ N ih =>
    let e := Fin.consEquiv (fun _ : Fin (N + 1) => Fin n)
    have htail (x : Fin n) (w : Word n N) : Fin.tail (e (x, w)) = w := Fin.tail_cons _ _
    rw [← e.sum_comp, Fintype.sum_prod_type]
    cases s with
    | zero =>
      have hz (x : Fin n) (w : Word n N) :
          pathPay k (gain k) (N + 1) 0 (e (x, w)) = 0 :=
        OMA.R_mo_379086_R1.empty_pay k (gain k) (N + 1) (e (x, w))
      simp_rw [hz, mul_zero, Real.exp_zero]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_pi,
        Finset.prod_const, nsmul_eq_mul, Nat.cast_pow, pow_succ', mul_one, le_rfl]
    | succ s =>
      have hexp_split (x : Fin n) (w : Word n N) :
          Real.exp (-lam * sgn * pathPay k (gain k) (N + 1) (s + 1) (e (x, w))) =
            Real.exp (-lam * sgn * gain k (x.val + 1)) *
              Real.exp (-lam * sgn *
                pathPay k (gain k) N (move k (s + 1) (x.val + 1)) w) := by
        simp only [e, Fin.consEquiv_apply, pathPay, Fin.cons_zero, htail, alive,
          Nat.succ_ne_zero, if_false, one_mul]
        rw [← Real.exp_add]
        ring_nf
      simp_rw [hexp_split, ← Finset.mul_sum]
      calc ∑ x : Fin n,
            Real.exp (-lam * sgn * gain k (x.val + 1)) *
              (∑ w : Word n N,
                Real.exp (-lam * sgn *
                  pathPay k (gain k) N (move k (s + 1) (x.val + 1)) w))
          ≤ ∑ x : Fin n, Real.exp (-lam * sgn * gain k (x.val + 1)) * (n : ℝ) ^ N :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (ih _) (Real.exp_pos _).le
        _ = (∑ x : Fin n, Real.exp (-lam * sgn * gain k (x.val + 1))) * (n : ℝ) ^ N :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (n : ℝ) * (n : ℝ) ^ N :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
        _ = (n : ℝ) ^ (N + 1) := by ring

private lemma pay_append {n : ℕ} (k : ℕ) (f : ℕ → ℝ) (N M s : ℕ) (ω : ℕ → Fin n) :
    pay k f (N + M) s ω =
      pay k f N s ω +
      pay k f M (remaining k N s (initialWord N ω)) (fun j => ω (N + j)) := by
  induction N generalizing s ω with
  | zero =>
    rw [Nat.zero_add]
    simp [pay, remaining, pathPay]
  | succ N ih =>
    rw [Nat.succ_add]
    let v := fun j : ℕ => ω (j + 1)
    change alive s * f ((ω 0).val + 1) + pay k f (N + M) (move k s ((ω 0).val + 1)) v =
      (alive s * f ((ω 0).val + 1) + pay k f N (move k s ((ω 0).val + 1)) v) +
      pay k f M (remaining k N (move k s ((ω 0).val + 1)) (initialWord N v))
        (fun j => ω ((N + 1) + j))
    rw [ih]
    simp only [v, Nat.add_right_comm N 1, add_assoc]

private lemma pay_eq_cash_of_emptyAt {n : ℕ} (k N : ℕ) {ω : ℕ → Fin n}
    (hN : ω ∈ emptyAt k N 1) :
    pay k (gain k) N 1 ω = cash k ω := by
  have hrem : remaining k N 1 (initialWord N ω) = 0 := hN
  obtain ⟨m, hm, _⟩ := OMA.R_mo_379086_R1.terminal_word k N 1 ω hrem
  have hl : lifetime k 1 ω = m := by
    apply le_antisymm
    · apply iSup_le
      intro i
      rw [hm]
      simpa only [ENNReal.ofReal_natCast] using
        (Nat.cast_le.mpr (min_le_right i m) : ((min i m : ℕ) : ℝ≥0∞) ≤ m)
    · have he := le_iSup (fun i => ENNReal.ofReal (pay k (fun _ => 1) i 1 ω)) m
      simpa only [hm m, min_self, ENNReal.ofReal_natCast, lifetime] using he
  have hhit : firstHit k 1 ω = m := by simp [firstHit, hl]
  have hm_le_N : m ≤ N := by
    have h1 : (min (N + m) m : ℝ) = (min N m : ℝ) := by
      have hp := pay_append k (fun _ => 1) N m 1 ω
      rw [hrem] at hp
      have hz : pay k (fun _ => 1) m 0 (fun j => ω (N + j)) = 0 :=
        OMA.R_mo_379086_R1.empty_pay k (fun _ => 1) m _
      rw [hz, add_zero, hm (N + m), hm N] at hp
      exact_mod_cast hp
    have h2 : min (N + m) m = min N m := by exact_mod_cast h1
    rw [min_eq_right (Nat.le_add_left m N)] at h2
    exact h2 ▸ min_le_left N m
  rw [cash, hhit]
  have hrem_m : remaining k m 1 (initialWord m ω) = 0 := by
    by_contra hne
    have hpos : 1 ≤ remaining k m 1 (initialWord m ω) := Nat.pos_of_ne_zero hne
    have hg := OMA.R_mo_379086_R1.guaranteed k 1
      (remaining k m 1 (initialWord m ω)) (initialWord 1 (fun j => ω (m + j)))
    rw [min_eq_left hpos] at hg
    have hp := pay_append k (fun _ => 1) m 1 1 ω
    rw [hm (m + 1), hm m, min_eq_right (Nat.le_succ m), min_self] at hp
    change ((m : ℕ) : ℝ) = ((m : ℕ) : ℝ) + pay k (fun _ => 1) 1
      (remaining k m 1 (initialWord m ω)) (fun j => ω (m + j)) at hp
    push_cast at hg
    change (1 : ℝ) ≤ pay k (fun _ => 1) 1
      (remaining k m 1 (initialWord m ω)) (fun j => ω (m + j)) at hg
    linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm_le_N
  rw [pay_append k (gain k) m d 1 ω, hrem_m]
  have hz : pay k (gain k) d 0 (fun j => ω (m + j)) = 0 :=
    OMA.R_mo_379086_R1.empty_pay k (gain k) d _
  rw [hz, add_zero]

private lemma measurableSet_emptyAt {n : ℕ} (k N s : ℕ) :
    MeasurableSet (emptyAt (n := n) k N s) := by
  have hm : Measurable (@initialWord n N) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  exact ((measurable_of_finite (remaining k N s (n := n))).comp hm) (measurableSet_singleton 0)

private lemma measurableSet_terminates {n : ℕ} (k s : ℕ) :
    MeasurableSet (terminates (n := n) k s) :=
  MeasurableSet.iUnion fun N => measurableSet_emptyAt k N s

private lemma opposite_tail_lt_top {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (sgn : ℝ) (hpos : 0 < sgn * drift n k) :
    (∫⁻ ω, terminalPart (n := n) k (-sgn) 0 ω ∂law n) < ⊤ := by
  classical
  obtain ⟨lam, hlam, hstep⟩ := exists_exp_tilt hn hk sgn hpos
  let f : ℕ → (ℕ → Fin n) → ℝ≥0∞ := fun N ω =>
    if ω ∈ emptyAt k N 1 then ENNReal.ofReal (-sgn * pay k (gain k) N 1 ω) else 0
  have hf_meas (N : ℕ) : Measurable (f N) := by
    have hp : Measurable (fun ω : ℕ → Fin n =>
        ENNReal.ofReal (-sgn * pay k (gain k) N 1 ω)) := by
      have hw : Measurable (@initialWord n N) :=
        measurable_pi_lambda _ fun _ => measurable_pi_apply _
      have hpay : Measurable (pay (n := n) k (gain k) N 1) :=
        (measurable_of_finite (pathPay k (gain k) N 1 (n := n))).comp hw
      exact (measurable_const.mul hpay).ennreal_ofReal
    exact Measurable.ite (measurableSet_emptyAt k N 1) hp measurable_const
  have hf_eq (N : ℕ) (ω : ℕ → Fin n) :
      f N ω = if ω ∈ emptyAt k N 1 then
        ENNReal.ofReal (-sgn * DieDriftLaw.partialSum (score k) (firstHit k 1 ω) ω) else 0 := by
    dsimp only [f]
    by_cases h : ω ∈ emptyAt k N 1
    · have ht : ω ∈ terminates k 1 := Set.mem_iUnion.mpr ⟨N, h⟩
      rw [if_pos h, if_pos h, pay_eq_cash_of_emptyAt k N h,
        OMA.R_mo_379086_R1.terminal_score k ω ht]
    · rw [if_neg h, if_neg h]
  have hf_mono : Monotone f := by
    intro N₁ N₂ hle ω
    rw [hf_eq N₁ ω, hf_eq N₂ ω]
    by_cases h1 : ω ∈ emptyAt k N₁ 1
    · have h2 : ω ∈ emptyAt k N₂ 1 := OMA.R_mo_379086_R1.empty_increasing k 1 hle h1
      rw [if_pos h1, if_pos h2]
    · rw [if_neg h1]; exact zero_le
  have hf_sup (ω : ℕ → Fin n) : (⨆ N, f N ω) = terminalPart k (-sgn) 0 ω := by
    by_cases ht : ω ∈ terminates k 1
    · have hterm : terminalPart k (-sgn) 0 ω =
          ENNReal.ofReal (-sgn * DieDriftLaw.partialSum (score k) (firstHit k 1 ω) ω) := by
        simp [terminalPart, DieDriftLaw.onInfinite, ht]
      rw [hterm]
      apply le_antisymm
      · refine iSup_le fun N => ?_
        rw [hf_eq N ω]
        split_ifs
        · exact le_rfl
        · exact zero_le
      · obtain ⟨N₀, hN₀⟩ := Set.mem_iUnion.mp ht
        refine le_trans ?_ (le_iSup (fun N => f N ω) N₀)
        rw [hf_eq N₀ ω, if_pos hN₀]
    · have hterm : terminalPart k (-sgn) 0 ω = 0 := by
        simp [terminalPart, DieDriftLaw.onInfinite, ht]
      rw [hterm]
      refine le_antisymm (iSup_le fun N => ?_) zero_le
      have hnot : ω ∉ emptyAt k N 1 := fun hN => ht (Set.mem_iUnion.mpr ⟨N, hN⟩)
      rw [hf_eq N ω, if_neg hnot]
  have hbound_N (N : ℕ) : (∫⁻ ω, f N ω ∂law n) ≤ ENNReal.ofReal (1 / lam) := by
    let g : Word n N → ℝ := fun w => (1 / lam) * Real.exp (-lam * sgn * pathPay k (gain k) N 1 w)
    have hg_nn (ω : ℕ → Fin n) : 0 ≤ g (initialWord N ω) := by
      dsimp only [g]; positivity
    have hpw (ω : ℕ → Fin n) : f N ω ≤ ENNReal.ofReal (g (initialWord N ω)) := by
      dsimp only [f, g, pay]
      split_ifs with h
      · apply ENNReal.ofReal_le_ofReal
        have hexp := Real.add_one_le_exp (-lam * sgn * pathPay k (gain k) N 1 (initialWord N ω))
        have hu : -lam * sgn * pathPay k (gain k) N 1 (initialWord N ω) ≤
            Real.exp (-lam * sgn * pathPay k (gain k) N 1 (initialWord N ω)) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 1 / lam)
        have hrew : (1 / lam) * (-lam * sgn * pathPay k (gain k) N 1 (initialWord N ω)) =
            -sgn * pathPay k (gain k) N 1 (initialWord N ω) := by
          field_simp [hlam.ne']
        linarith
      · exact zero_le
    calc ∫⁻ ω, f N ω ∂law n
        ≤ ∫⁻ ω, ENNReal.ofReal (g (initialWord N ω)) ∂law n := lintegral_mono hpw
      _ = ENNReal.ofReal (∫ ω, g (initialWord N ω) ∂law n) :=
          (ofReal_integral_eq_lintegral_ofReal
            (OMA.R_mo_379086_R1.cylinder_integrable hn N g) (ae_of_all _ hg_nn)).symm
      _ ≤ ENNReal.ofReal (1 / lam) := by
          apply ENNReal.ofReal_le_ofReal
          rw [OMA.R_mo_379086_R1.wordIntegral n N hn g]
          dsimp only [g]
          rw [← Finset.mul_sum]
          have hsum := sum_exp_pathPay_le lam sgn hstep N 1
          have hn_ne : (n : ℝ) ≠ 0 := by positivity
          calc ((n : ℝ)⁻¹) ^ N * ((1 / lam) *
                ∑ w : Word n N, Real.exp (-lam * sgn * pathPay k (gain k) N 1 w))
              = (1 / lam) * (((n : ℝ)⁻¹) ^ N *
                  ∑ w : Word n N, Real.exp (-lam * sgn * pathPay k (gain k) N 1 w)) := by ring
            _ ≤ (1 / lam) * (((n : ℝ)⁻¹) ^ N * (n : ℝ) ^ N) := by
                gcongr
            _ = 1 / lam := by
                rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero N hn_ne), mul_one]
  have hsup_eq : (∫⁻ ω, terminalPart (n := n) k (-sgn) 0 ω ∂law n) =
      ⨆ N, ∫⁻ ω, f N ω ∂law n := by
    have h1 : (fun ω => terminalPart (n := n) k (-sgn) 0 ω) = fun ω => ⨆ N, f N ω :=
      funext fun ω => (hf_sup ω).symm
    rw [h1, lintegral_iSup hf_meas hf_mono]
  rw [hsup_eq]
  exact lt_of_le_of_lt (iSup_le hbound_N) ENNReal.ofReal_lt_top

/-! ## Part 2: Finite-word excursion decomposition and same-sign divergence -/

private def hitAt {n : ℕ} (k : ℕ) : (m s : ℕ) → Word n m → Prop
  | 0, s, _ => s = 0
  | _ + 1, 0, _ => False
  | m + 1, s + 1, u => hitAt k m (s + children k ((u 0).val + 1)) (Fin.tail u)

private instance decidableHitAt {n : ℕ} (k : ℕ) :
    ∀ (m s : ℕ) (u : Word n m), Decidable (hitAt k m s u)
  | 0, s, _ => inferInstanceAs (Decidable (s = 0))
  | _ + 1, 0, _ => isFalse id
  | m + 1, s + 1, u => decidableHitAt k m (s + children k ((u 0).val + 1)) (Fin.tail u)

private def hitTimeWord {n : ℕ} (k : ℕ) : (N s : ℕ) → Word n N → Option (Fin (N + 1))
  | _, 0, _ => some 0
  | 0, _ + 1, _ => none
  | N + 1, s + 1, w =>
      Option.map Fin.succ
        (hitTimeWord k N (s + children k ((w 0).val + 1)) (Fin.tail w))

private def prefixWord {n m N : ℕ} (h : m ≤ N) (w : Word n N) : Word n m :=
  fun i => w ⟨i.val, lt_of_lt_of_le i.isLt h⟩

private def suffixWord {n : ℕ} (m M : ℕ) (w : Word n (m + M)) : Word n M :=
  fun j => w ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩

private def joinWord {n : ℕ} (m M : ℕ) (u : Word n m) (v : Word n M) : Word n (m + M) :=
  fun i => if h : i.val < m then u ⟨i.val, h⟩ else v ⟨i.val - m, by omega⟩

private def splitWordEquiv (n m M : ℕ) : Word n (m + M) ≃ Word n m × Word n M where
  toFun w := (prefixWord (Nat.le_add_right m M) w, suffixWord m M w)
  invFun p := joinWord m M p.1 p.2
  left_inv w := by
    funext i
    dsimp only [joinWord, prefixWord, suffixWord]
    split_ifs with h
    · rfl
    · congr 1; exact Fin.ext (by dsimp; omega)
  right_inv := fun ⟨u, v⟩ => by
    apply Prod.ext
    · funext i
      dsimp only [prefixWord, joinWord]
      rw [dif_pos i.isLt]
    · funext j
      dsimp only [suffixWord, joinWord]
      have hnot : ¬(m + j.val < m) := by omega
      rw [dif_neg hnot]
      congr 1; exact Fin.ext (by dsimp; omega)

private lemma remaining_mono_s {n : ℕ} (k N : ℕ) {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) (w : Word n N) :
    remaining k N s₁ w ≤ remaining k N s₂ w := by
  induction N generalizing s₁ s₂ with
  | zero => exact hle
  | succ N ih =>
    have hm : move k s₁ ((w 0).val + 1) ≤ move k s₂ ((w 0).val + 1) := by
      cases s₁ with
      | zero => simp [move]
      | succ s₁' =>
        cases s₂ with
        | zero => omega
        | succ s₂' => simp only [move]; omega
    exact ih hm (Fin.tail w)

private lemma hitTimeWord_isSome_iff {n : ℕ} (k N s : ℕ) (w : Word n N) :
    (hitTimeWord k N s w).isSome ↔ remaining k N s w = 0 := by
  induction N generalizing s with
  | zero =>
    cases s with
    | zero => simp [hitTimeWord, remaining]
    | succ s => simp [hitTimeWord, remaining]
  | succ N ih =>
    cases s with
    | zero =>
      simp [hitTimeWord, OMA.R_mo_379086_R1.queue_zero]
    | succ s =>
      simp only [hitTimeWord, Option.isSome_map, remaining, move]
      exact ih (s + children k ((w 0).val + 1)) (Fin.tail w)

private lemma hitTimeWord_eq_some_iff {n : ℕ} (k N s : ℕ) (w : Word n N) (i : Fin (N + 1)) :
    hitTimeWord k N s w = some i ↔
      hitAt k i.val s (prefixWord (Nat.le_of_lt_succ i.isLt) w) := by
  induction N generalizing s with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    cases s with
    | zero => simp [hitTimeWord, hitAt]
    | succ s => simp [hitTimeWord, hitAt]
  | succ N ih =>
    cases s with
    | zero =>
      by_cases hi : i = 0
      · subst hi; simp [hitTimeWord, hitAt]
      · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi
        exact ⟨fun h => False.elim (Fin.succ_ne_zero j (Option.some.inj h).symm),
          fun h => False.elim h⟩
    | succ s =>
      by_cases hi : i = 0
      · subst hi
        constructor
        · simp only [hitTimeWord, Option.map_eq_some_iff]
          rintro ⟨j, _, hsucc⟩
          exact False.elim (Fin.succ_ne_zero j hsucc)
        · intro h0
          simp only [Fin.val_zero, hitAt] at h0
          exact False.elim (Nat.succ_ne_zero s h0)
      · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi
        simp only [hitTimeWord, Option.map_eq_some_iff]
        have hinj : ∀ a : Fin (N + 1), a.succ = j.succ ↔ a = j :=
          fun a => ⟨Fin.succ_inj.mp, fun h => h ▸ rfl⟩
        simp only [hinj, exists_eq_right]
        rw [ih (s + children k ((w 0).val + 1)) (Fin.tail w) j]
        have htail_pref :
            Fin.tail (prefixWord (Nat.le_of_lt_succ j.succ.isLt) w) =
              prefixWord (Nat.le_of_lt_succ j.isLt) (Fin.tail w) := by
          funext r
          rfl
        simp only [Fin.val_succ, hitAt, prefixWord, htail_pref]
        rfl

private lemma joinWord_hitAt_props {n : ℕ} (k : ℕ) (f : ℕ → ℝ) :
    ∀ (m M s₁ s₂ : ℕ) (u : Word n m) (v : Word n M),
      hitAt k m s₁ u →
      remaining k (m + M) (s₁ + s₂) (joinWord m M u v) = remaining k M s₂ v ∧
      pathPay k f (m + M) (s₁ + s₂) (joinWord m M u v) =
        pathPay k f m s₁ u + pathPay k f M s₂ v
  | 0, M, s₁, s₂, u, v, hhit => by
      change s₁ = 0 at hhit
      subst hhit
      have heq_len : 0 + M = M := Nat.zero_add M
      have hcast : ∀ (N' : ℕ) (h : N' = M) (w : Word n N'),
          remaining k N' (0 + s₂) w = remaining k M s₂ (fun j => w ⟨j.val, by omega⟩) ∧
          pathPay k f N' (0 + s₂) w = pathPay k f M s₂ (fun j => w ⟨j.val, by omega⟩) := by
        rintro N' rfl w
        rw [Nat.zero_add]
        exact ⟨rfl, rfl⟩
      obtain ⟨hr, hp⟩ := hcast (0 + M) heq_len (joinWord 0 M u v)
      have hjv : (fun j : Fin M => joinWord 0 M u v ⟨j.val, by omega⟩) = v := by
        funext j
        dsimp only [joinWord]
        have hnot : ¬(j.val < 0) := Nat.not_lt_zero _
        rw [dif_neg hnot]
        congr 1
      rw [hjv] at hr hp
      have hp0 : pathPay k f 0 0 u = 0 := rfl
      rw [hp0, zero_add (pathPay k f M s₂ v)]
      exact ⟨hr, hp⟩
  | _ + 1, _, 0, _, _, _, hhit => False.elim hhit
  | m + 1, M, s + 1, s₂, u, v, hhit => by
      have heq_add : (m + 1) + M = (m + M) + 1 := Nat.succ_add m M
      let x := (u 0).val + 1
      have h0 : (joinWord (m + 1) M u v 0).val + 1 = x := by
        have hz0 : (0 : Fin (m + 1 + M)).val < m + 1 := by simp
        have hfin0 : (⟨(0 : Fin (m + 1 + M)).val, hz0⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp)
        dsimp only [joinWord, x]
        rw [dif_pos hz0, hfin0]
      have hmove : move k ((s + 1) + s₂) x = (s + children k x) + s₂ := by
        rw [Nat.succ_add]
        dsimp only [move]
        omega
      let w_step : Word n (m + 1 + M) := joinWord (m + 1) M u v
      have hrem_step :
          remaining k (m + 1 + M) ((s + 1) + s₂) w_step =
            remaining k (m + M) ((s + children k x) + s₂) (joinWord m M (Fin.tail u) v) := by
        have hcast : ∀ (N' L : ℕ) (h : N' = L + 1) (w : Word n N'),
            remaining k N' ((s + 1) + s₂) w =
              remaining k L (move k ((s + 1) + s₂) ((w ⟨0, by omega⟩).val + 1))
                (fun i : Fin L => w ⟨i.val + 1, by omega⟩) := by
          rintro N' L rfl w
          rfl
        have h0_fin : (⟨0, by omega⟩ : Fin (m + 1 + M)) = 0 := Fin.ext (by simp)
        rw [hcast (m + 1 + M) (m + M) heq_add w_step, h0_fin, h0, hmove]
        congr 1
        funext i
        dsimp only [w_step, joinWord, Fin.tail]
        by_cases hi : i.val < m
        · have hi1 : i.val + 1 < m + 1 := Nat.succ_lt_succ hi
          rw [dif_pos hi1, dif_pos hi]
          rfl
        · have hi1 : ¬(i.val + 1 < m + 1) := by omega
          rw [dif_neg hi1, dif_neg hi]
          congr 1; exact Fin.ext (by dsimp; omega)
      have hpay_step :
          pathPay k f (m + 1 + M) ((s + 1) + s₂) w_step =
            f x + pathPay k f (m + M) ((s + children k x) + s₂) (joinWord m M (Fin.tail u) v) := by
        have hcast : ∀ (N' L : ℕ) (h : N' = L + 1) (w : Word n N'),
            pathPay k f N' ((s + 1) + s₂) w =
              alive ((s + 1) + s₂) * f ((w ⟨0, by omega⟩).val + 1) +
                pathPay k f L (move k ((s + 1) + s₂) ((w ⟨0, by omega⟩).val + 1))
                  (fun i : Fin L => w ⟨i.val + 1, by omega⟩) := by
          rintro N' L rfl w
          rfl
        have h0_fin : (⟨0, by omega⟩ : Fin (m + 1 + M)) = 0 := Fin.ext (by simp)
        rw [hcast (m + 1 + M) (m + M) heq_add w_step, h0_fin, h0, hmove]
        have halive : alive ((s + 1) + s₂) = 1 := by
          rw [Nat.succ_add]; simp [alive]
        rw [halive, one_mul]
        congr 2
        funext i
        dsimp only [w_step, joinWord, Fin.tail]
        by_cases hi : i.val < m
        · have hi1 : i.val + 1 < m + 1 := Nat.succ_lt_succ hi
          rw [dif_pos hi1, dif_pos hi]
          rfl
        · have hi1 : ¬(i.val + 1 < m + 1) := by omega
          rw [dif_neg hi1, dif_neg hi]
          congr 1; exact Fin.ext (by dsimp; omega)
      obtain ⟨ih_r, ih_p⟩ := joinWord_hitAt_props k f m M (s + children k x) s₂ (Fin.tail u) v hhit
      rw [hrem_step, ih_r, hpay_step, ih_p]
      refine ⟨rfl, ?_⟩
      simp only [pathPay, alive, Nat.succ_ne_zero, if_false, one_mul, move]
      dsimp only [x]
      ring

private noncomputable def pHit (n k m s : ℕ) : ℝ :=
  ((n : ℝ)⁻¹) ^ m * ∑ u : Word n m, if hitAt k m s u then (1 : ℝ) else 0

private noncomputable def eHit (n k m s : ℕ) : ℝ :=
  ((n : ℝ)⁻¹) ^ m * ∑ u : Word n m, if hitAt k m s u then pathPay k (gain k) m s u else 0

private noncomputable def aHit (n k m s : ℕ) : ℝ :=
  ((n : ℝ)⁻¹) ^ m * ∑ u : Word n m, if hitAt k m s u then |pathPay k (gain k) m s u| else 0

private noncomputable def pCum (n k N s : ℕ) : ℝ :=
  ((n : ℝ)⁻¹) ^ N * ∑ w : Word n N, if remaining k N s w = 0 then (1 : ℝ) else 0

private noncomputable def eCum (n k N s : ℕ) : ℝ :=
  ((n : ℝ)⁻¹) ^ N * ∑ w : Word n N, if remaining k N s w = 0 then pathPay k (gain k) N s w else 0

private noncomputable def aCum (n k N s : ℕ) : ℝ :=
  ((n : ℝ)⁻¹) ^ N * ∑ w : Word n N, if remaining k N s w = 0 then |pathPay k (gain k) N s w| else 0

private lemma pHit_nonneg (n k m s : ℕ) : 0 ≤ pHit n k m s := by
  unfold pHit
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)

private lemma aHit_nonneg (n k m s : ℕ) : 0 ≤ aHit n k m s := by
  unfold aHit
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)

private lemma abs_eHit_le_aHit (n k m s : ℕ) : |eHit n k m s| ≤ aHit n k m s := by
  unfold eHit aHit
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ)⁻¹) ^ m)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  split_ifs <;> simp

private lemma abs_eCum_le_aCum (n k N s : ℕ) : |eCum n k N s| ≤ aCum n k N s := by
  unfold eCum aCum
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ)⁻¹) ^ N)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  split_ifs <;> simp

private lemma fiber_sum_split {n : ℕ} (k N s₁ s₂ : ℕ) (F : ℝ → ℝ → ℝ)
    (hF0 : ∀ a b, F a b = F a b) :
    (∑ w : Word n N,
      if remaining k N (s₁ + s₂) w = 0 then
        F (pathPay k (gain k) N (s₁ + s₂) w) 0
      else 0) =
    ∑ m ∈ Finset.range (N + 1),
      ∑ u : Word n m, ∑ v : Word n (N - m),
        if hitAt k m s₁ u ∧ remaining k (N - m) s₂ v = 0 then
          F (pathPay k (gain k) m s₁ u + pathPay k (gain k) (N - m) s₂ v) 0
        else 0 := by
  classical
  let _ := hF0
  let S : Finset (Word n N) := Finset.univ.filter fun w => remaining k N (s₁ + s₂) w = 0
  have hS_sum :
      (∑ w : Word n N,
        if remaining k N (s₁ + s₂) w = 0 then
          F (pathPay k (gain k) N (s₁ + s₂) w) 0
        else 0) =
      ∑ w ∈ S, F (pathPay k (gain k) N (s₁ + s₂) w) 0 := by
    rw [Finset.sum_filter]
  rw [hS_sum]
  let idxOf : Word n N → Fin (N + 1) := fun w =>
    (hitTimeWord k N s₁ w).getD 0
  have hmaps : ∀ w ∈ S, idxOf w ∈ (Finset.univ : Finset (Fin (N + 1))) :=
    fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  let m := i.val
  have hm_le : m ≤ N := Nat.le_of_lt_succ i.isLt
  have hadd : m + (N - m) = N := Nat.add_sub_of_le hm_le
  have hfiber :
      (∑ w ∈ S.filter (fun w => idxOf w = i), F (pathPay k (gain k) N (s₁ + s₂) w) 0) =
      ∑ w : Word n N,
        if hitTimeWord k N s₁ w = some i ∧ remaining k N (s₁ + s₂) w = 0 then
          F (pathPay k (gain k) N (s₁ + s₂) w) 0
        else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext w
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, idxOf]
    constructor
    · rintro ⟨hrem, hidx⟩
      have hrem1 : remaining k N s₁ w = 0 :=
        Nat.eq_zero_of_le_zero
          (hrem ▸ remaining_mono_s k N (Nat.le_add_right s₁ s₂) w)
      have hsome := (hitTimeWord_isSome_iff k N s₁ w).mpr hrem1
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hsome
      rw [hj, Option.getD_some] at hidx
      subst hidx
      exact ⟨hj, hrem⟩
    · rintro ⟨hj, hrem⟩
      rw [hj, Option.getD_some]
      exact ⟨hrem, rfl⟩
  rw [hfiber]
  let castEquiv : Word n (m + (N - m)) ≃ Word n N :=
    Equiv.piCongrLeft' (fun _ => Fin n) (finCongr hadd)
  rw [← castEquiv.sum_comp]
  have hcast_term (w₀ : Word n (m + (N - m))) :
      (if hitTimeWord k N s₁ (castEquiv w₀) = some i ∧
          remaining k N (s₁ + s₂) (castEquiv w₀) = 0 then
        F (pathPay k (gain k) N (s₁ + s₂) (castEquiv w₀)) 0
      else 0) =
      if hitAt k m s₁ (prefixWord (Nat.le_add_right m (N - m)) w₀) ∧
          remaining k (m + (N - m)) (s₁ + s₂) w₀ = 0 then
        F (pathPay k (gain k) (m + (N - m)) (s₁ + s₂) w₀) 0
      else 0 := by
    simp only [hitTimeWord_eq_some_iff]
    have hgen : ∀ (L : ℕ) (hL : m + (N - m) = L) (hmL : m ≤ L),
        let ce : Word n (m + (N - m)) ≃ Word n L :=
          Equiv.piCongrLeft' (fun _ => Fin n) (finCongr hL)
        prefixWord hmL (ce w₀) = prefixWord (Nat.le_add_right m (N - m)) w₀ ∧
        remaining k L (s₁ + s₂) (ce w₀) = remaining k (m + (N - m)) (s₁ + s₂) w₀ ∧
        pathPay k (gain k) L (s₁ + s₂) (ce w₀) =
          pathPay k (gain k) (m + (N - m)) (s₁ + s₂) w₀ := by
      rintro L rfl hmL
      intro ce
      have hce : ce w₀ = w₀ := by
        funext r; dsimp only [ce]; simp
      rw [hce]
      exact ⟨rfl, rfl, rfl⟩
    obtain ⟨hp1, hp2, hp3⟩ := hgen N hadd (Nat.le_of_lt_succ i.isLt)
    dsimp only [castEquiv, m] at hp1 hp2 hp3 ⊢
    simp only [hp1, hp2, hp3]
  simp_rw [hcast_term]
  rw [← (splitWordEquiv n m (N - m)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have hpref : prefixWord (Nat.le_add_right m (N - m))
      ((splitWordEquiv n m (N - m)).symm (u, v)) = u :=
    congrArg Prod.fst ((splitWordEquiv n m (N - m)).apply_symm_apply (u, v))
  change (if hitAt k m s₁ (prefixWord (Nat.le_add_right m (N - m))
        ((splitWordEquiv n m (N - m)).symm (u, v))) ∧
      remaining k (m + (N - m)) (s₁ + s₂) (joinWord m (N - m) u v) = 0 then
      F (pathPay k (gain k) (m + (N - m)) (s₁ + s₂) (joinWord m (N - m) u v)) 0 else 0) = _
  rw [hpref]
  by_cases hhit : hitAt k m s₁ u
  · obtain ⟨hr, hp⟩ := joinWord_hitAt_props k (gain k) m (N - m) s₁ s₂ u v hhit
    dsimp only [m] at hr hp hhit ⊢
    rw [hr, hp]
  · dsimp only [m] at hhit ⊢
    simp [hhit]

private lemma pCum_zero_s (n k M : ℕ) (hn : 0 < n) : pCum n k M 0 = 1 := by
  unfold pCum
  simp_rw [OMA.R_mo_379086_R1.queue_zero, if_true]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, nsmul_eq_mul, mul_one, Nat.cast_pow]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero M hn_ne)]

private lemma eCum_zero_s (n k M : ℕ) : eCum n k M 0 = 0 := by
  unfold eCum
  simp_rw [OMA.R_mo_379086_R1.queue_zero, OMA.R_mo_379086_R1.empty_pay, if_true,
    Finset.sum_const_zero, mul_zero]

private lemma aCum_zero_s (n k M : ℕ) : aCum n k M 0 = 0 := by
  unfold aCum
  simp_rw [OMA.R_mo_379086_R1.queue_zero, OMA.R_mo_379086_R1.empty_pay, abs_zero, if_true,
    Finset.sum_const_zero, mul_zero]

private lemma pow_inv_split (n N m : ℕ) (hm : m ≤ N) :
    ((n : ℝ)⁻¹) ^ N = ((n : ℝ)⁻¹) ^ m * ((n : ℝ)⁻¹) ^ (N - m) := by
  rw [← pow_add, Nat.add_sub_of_le hm]

private lemma pCum_add (n k N s₁ s₂ : ℕ) :
    pCum n k N (s₁ + s₂) =
      ∑ m ∈ Finset.range (N + 1), pHit n k m s₁ * pCum n k (N - m) s₂ := by
  unfold pCum
  have hsp := fiber_sum_split (n := n) k N s₁ s₂ (fun _ _ => (1 : ℝ)) (fun _ _ => rfl)
  rw [hsp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : m ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  rw [pow_inv_split n N m hm_le]
  unfold pHit
  have hprod :
      (∑ u : Word n m, ∑ v : Word n (N - m),
        if hitAt k m s₁ u ∧ remaining k (N - m) s₂ v = 0 then (1 : ℝ) else 0) =
      (∑ u : Word n m, if hitAt k m s₁ u then (1 : ℝ) else 0) *
        (∑ v : Word n (N - m), if remaining k (N - m) s₂ v = 0 then (1 : ℝ) else 0) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : hitAt k m s₁ u <;> by_cases h2 : remaining k (N - m) s₂ v = 0 <;>
      simp [h1, h2]
  rw [hprod]
  ring

private lemma eCum_add (n k N s₁ s₂ : ℕ) :
    eCum n k N (s₁ + s₂) =
      ∑ m ∈ Finset.range (N + 1),
        (eHit n k m s₁ * pCum n k (N - m) s₂ + pHit n k m s₁ * eCum n k (N - m) s₂) := by
  unfold eCum
  have hsp := fiber_sum_split (n := n) k N s₁ s₂ (fun a _ => a) (fun _ _ => rfl)
  rw [hsp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : m ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  rw [pow_inv_split n N m hm_le]
  unfold eHit pCum pHit
  have hprod :
      (∑ u : Word n m, ∑ v : Word n (N - m),
        if hitAt k m s₁ u ∧ remaining k (N - m) s₂ v = 0 then
          pathPay k (gain k) m s₁ u + pathPay k (gain k) (N - m) s₂ v
        else 0) =
      (∑ u : Word n m, if hitAt k m s₁ u then pathPay k (gain k) m s₁ u else 0) *
        (∑ v : Word n (N - m), if remaining k (N - m) s₂ v = 0 then (1 : ℝ) else 0) +
      (∑ u : Word n m, if hitAt k m s₁ u then (1 : ℝ) else 0) *
        (∑ v : Word n (N - m),
          if remaining k (N - m) s₂ v = 0 then pathPay k (gain k) (N - m) s₂ v else 0) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : hitAt k m s₁ u <;> by_cases h2 : remaining k (N - m) s₂ v = 0 <;>
      simp [h1, h2]
  rw [hprod]
  ring

private lemma aCum_eq_sum_aHit (n k N s : ℕ) (hn : 0 < n) :
    aCum n k N s = ∑ m ∈ Finset.range (N + 1), aHit n k m s := by
  have h0 : s + 0 = s := Nat.add_zero s
  rw [← h0]
  unfold aCum
  have hsp := fiber_sum_split (n := n) k N s 0 (fun a _ => |a|) (fun _ _ => rfl)
  rw [hsp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : m ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  rw [pow_inv_split n N m hm_le]
  have hp0 := pCum_zero_s n k (N - m) hn
  unfold pCum at hp0
  unfold aHit
  have hprod :
      (∑ u : Word n m, ∑ v : Word n (N - m),
        if hitAt k m s u ∧ remaining k (N - m) 0 v = 0 then
          |pathPay k (gain k) m s u + pathPay k (gain k) (N - m) 0 v|
        else 0) =
      (∑ u : Word n m, if hitAt k m s u then |pathPay k (gain k) m s u| else 0) *
        (∑ v : Word n (N - m), if remaining k (N - m) 0 v = 0 then (1 : ℝ) else 0) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [OMA.R_mo_379086_R1.queue_zero, OMA.R_mo_379086_R1.empty_pay, add_zero]
    by_cases h1 : hitAt k m s u <;> simp [h1]
  rw [hprod]
  calc (((n : ℝ)⁻¹) ^ m * ((n : ℝ)⁻¹) ^ (N - m)) *
        ((∑ u : Word n m, if hitAt k m s u then |pathPay k (gain k) m s u| else 0) *
          (∑ v : Word n (N - m), if remaining k (N - m) 0 v = 0 then (1 : ℝ) else 0))
      = (((n : ℝ)⁻¹) ^ m *
          ∑ u : Word n m, if hitAt k m s u then |pathPay k (gain k) m s u| else 0) *
        (((n : ℝ)⁻¹) ^ (N - m) *
          ∑ v : Word n (N - m), if remaining k (N - m) 0 v = 0 then (1 : ℝ) else 0) := by ring
    _ = aHit n k m s * 1 := by rw [hp0]; rfl
    _ = aHit n k m s := mul_one _

private lemma pCum_eq_sum_pHit (n k N s : ℕ) (hn : 0 < n) :
    pCum n k N s = ∑ m ∈ Finset.range (N + 1), pHit n k m s := by
  have h := pCum_add n k N s 0
  rw [Nat.add_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pCum_zero_s n k (N - m) hn, mul_one]

private lemma eCum_eq_sum_eHit (n k N s : ℕ) (hn : 0 < n) :
    eCum n k N s = ∑ m ∈ Finset.range (N + 1), eHit n k m s := by
  have h := eCum_add n k N s 0
  rw [Nat.add_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pCum_zero_s n k (N - m) hn, eCum_zero_s n k (N - m), mul_one, mul_zero, add_zero]

private lemma pCum_eq_empty_prob {n : ℕ} (hn : 0 < n) (k N s : ℕ) :
    pCum n k N s = (law n).real (emptyAt k N s) :=
  (OMA.R_mo_379086_R1.empty_probability hn k N s).symm

private lemma pCum_le_one {n : ℕ} (hn : 0 < n) (k N s : ℕ) :
    pCum n k N s ≤ 1 := by
  let := OMA.R_mo_379086_R1.atomProb n hn
  have : IsProbabilityMeasure (law n) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  rw [pCum_eq_empty_prob hn]
  exact measureReal_le_one

private lemma pCum_nonneg (n k N s : ℕ) : 0 ≤ pCum n k N s := by
  unfold pCum
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)

private lemma aCum_mono {n : ℕ} (hn : 0 < n) (k s : ℕ) :
    Monotone (fun N => aCum n k N s) := by
  refine monotone_nat_of_le_succ fun N => ?_
  rw [aCum_eq_sum_aHit n k N s hn, aCum_eq_sum_aHit n k (N + 1) s hn,
    Finset.sum_range_succ _ (N + 1)]
  linarith [aHit_nonneg n k (N + 1) s]

private lemma aCum_add_le {n : ℕ} (hn : 0 < n) (k N s₁ s₂ : ℕ) :
    aCum n k N (s₁ + s₂) ≤ aCum n k N s₁ + aCum n k N s₂ := by
  unfold aCum
  have hsp := fiber_sum_split (n := n) k N s₁ s₂ (fun a _ => |a|) (fun _ _ => rfl)
  rw [hsp, Finset.mul_sum]
  have hterm :
      (∑ m ∈ Finset.range (N + 1),
        ((n : ℝ)⁻¹) ^ N *
          ∑ u : Word n m, ∑ v : Word n (N - m),
            if hitAt k m s₁ u ∧ remaining k (N - m) s₂ v = 0 then
              |pathPay k (gain k) m s₁ u + pathPay k (gain k) (N - m) s₂ v|
            else 0) ≤
      ∑ m ∈ Finset.range (N + 1),
        (aHit n k m s₁ * pCum n k (N - m) s₂ + pHit n k m s₁ * aCum n k (N - m) s₂) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hm_le : m ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    rw [pow_inv_split n N m hm_le]
    unfold aHit pCum pHit aCum
    have hsum_le :
        (∑ u : Word n m, ∑ v : Word n (N - m),
          if hitAt k m s₁ u ∧ remaining k (N - m) s₂ v = 0 then
            |pathPay k (gain k) m s₁ u + pathPay k (gain k) (N - m) s₂ v|
          else 0) ≤
        (∑ u : Word n m, if hitAt k m s₁ u then |pathPay k (gain k) m s₁ u| else 0) *
          (∑ v : Word n (N - m), if remaining k (N - m) s₂ v = 0 then (1 : ℝ) else 0) +
        (∑ u : Word n m, if hitAt k m s₁ u then (1 : ℝ) else 0) *
          (∑ v : Word n (N - m),
            if remaining k (N - m) s₂ v = 0 then |pathPay k (gain k) (N - m) s₂ v| else 0) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases h1 : hitAt k m s₁ u <;> by_cases h2 : remaining k (N - m) s₂ v = 0
      · simp only [h1, h2, and_self, ↓reduceIte, mul_one, one_mul]
        exact abs_add_le _ _
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    calc (((n : ℝ)⁻¹) ^ m * ((n : ℝ)⁻¹) ^ (N - m)) * _
        ≤ (((n : ℝ)⁻¹) ^ m * ((n : ℝ)⁻¹) ^ (N - m)) * _ :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = _ := by ring
  refine hterm.trans ?_
  rw [Finset.sum_add_distrib]
  have h1 : (∑ m ∈ Finset.range (N + 1), aHit n k m s₁ * pCum n k (N - m) s₂) ≤
      aCum n k N s₁ := by
    rw [aCum_eq_sum_aHit n k N s₁ hn]
    refine Finset.sum_le_sum fun m _ => ?_
    exact mul_le_of_le_one_right (aHit_nonneg n k m s₁) (pCum_le_one hn k (N - m) s₂)
  have h2 : (∑ m ∈ Finset.range (N + 1), pHit n k m s₁ * aCum n k (N - m) s₂) ≤
      aCum n k N s₂ := by
    have hle_N :
        (∑ m ∈ Finset.range (N + 1), pHit n k m s₁ * aCum n k (N - m) s₂) ≤
        (∑ m ∈ Finset.range (N + 1), pHit n k m s₁) * aCum n k N s₂ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun m _ => ?_
      exact mul_le_mul_of_nonneg_left (aCum_mono hn k s₂ (Nat.sub_le N m))
        (pHit_nonneg n k m s₁)
    refine hle_N.trans ?_
    rw [← pCum_eq_sum_pHit n k N s₁ hn]
    have ha_nn : 0 ≤ aCum n k N s₂ := by
      rw [aCum_eq_sum_aHit n k N s₂ hn]
      exact Finset.sum_nonneg fun m _ => aHit_nonneg n k m s₂
    exact mul_le_of_le_one_left ha_nn (pCum_le_one hn k N s₁)
  exact add_le_add h1 h2

private lemma aCum_le_mul_one {n : ℕ} (hn : 0 < n) (k N s : ℕ) :
    aCum n k N s ≤ (s : ℝ) * aCum n k N 1 := by
  induction s with
  | zero => simp [aCum_zero_s]
  | succ s ih =>
    push_cast
    calc aCum n k N (s + 1)
        ≤ aCum n k N s + aCum n k N 1 := aCum_add_le hn k N s 1
      _ ≤ (s : ℝ) * aCum n k N 1 + aCum n k N 1 := by linarith
      _ = ((s : ℝ) + 1) * aCum n k N 1 := by ring

private lemma tendsto_pCum_critical {k : ℕ} (h1 : 1 ≤ k) (s : ℕ) :
    Tendsto (fun N => pCum (k + 1) k N s) atTop (𝓝 1) := by
  have hn : 0 < k + 1 := by omega
  have hk : k ≤ k + 1 := by omega
  have hq : q (k + 1) k = 1 := (OMA.R_mo_379086_R1.q_criterion h1 hk).mpr (by omega)
  let := OMA.R_mo_379086_R1.atomProb (k + 1) hn
  have : IsProbabilityMeasure (law (k + 1)) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have hm := tendsto_measure_iUnion_atTop (μ := law (k + 1))
    (OMA.R_mo_379086_R1.empty_increasing (n := k + 1) k s)
  let P := (law (k + 1)).real (terminates k s)
  have hlim : Tendsto (fun N => pCum (k + 1) k N s) atTop (𝓝 P) := by
    have h1' : Tendsto (fun N => (law (k + 1)).real (emptyAt k N s)) atTop (𝓝 P) :=
      (ENNReal.continuousAt_toReal (measure_ne_top (law (k + 1)) _)).tendsto.comp hm
    exact h1'.congr fun N => (pCum_eq_empty_prob hn k N s).symm
  suffices hP1 : P = 1 by rwa [hP1] at hlim
  apply le_antisymm measureReal_le_one
  have hfix1 : (1 : ℝ) * pgf (k + 1) k 1 = 1 := by
    have hf := (OMA.R_mo_379086_R1.pgf_fixed hn hk).2.2
    rw [hq] at hf
    linarith
  have hpos_t : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
  -- Use discounted_root as t → 1⁻: r(t) → 1 because any subsequential/pointwise root r_t → 1!
  -- Even simpler: byDepth (k+1) k j → q (k+1) k = 1, and A t j ≤ r_t, P ≥ r_t^s ≥ (A t j)^s!
  have hby (j : ℕ) : (byDepth (k + 1) k j) ^ s ≤ P := by
    let A : ℝ → ℕ → ℝ := fun t i => (fun x : ℝ => t * pgf (k + 1) k x)^[i] 0
    have hc (i : ℕ) : Continuous (fun t => A t i ^ s) := by
      have hcA : Continuous (fun t => A t i) := by
        induction i with
        | zero => exact continuous_const
        | succ i ih =>
          have eqn (t : ℝ) : A t (i + 1) = t * pgf (k + 1) k (A t i) :=
            Function.iterate_succ_apply' ..
          simp_rw [eqn]
          exact continuous_id.mul
            ((show Continuous (pgf (k + 1) k) by unfold pgf; fun_prop).comp ih)
      exact hcA.pow s
    have hA1 : A 1 j ^ s = byDepth (k + 1) k j ^ s := by simp [A, byDepth, generation]
    rw [← hA1]
    have hlimA : Tendsto (fun t => A t j ^ s) (𝓝[<] (1 : ℝ)) (𝓝 (A 1 j ^ s)) :=
      (hc j).continuousAt.continuousWithinAt
    refine le_of_tendsto hlimA ?_
    filter_upwards [hpos_t, self_mem_nhdsWithin] with t ht0 ht1
    obtain ⟨r, hr, hfix⟩ := OMA.R_mo_379086_R1.discounted_root hn hk ⟨ht0.le, ht1.le⟩
    have hb (i : ℕ) : 0 ≤ A t i ∧ A t i ≤ r := by
      induction i with
      | zero => exact ⟨le_rfl, hr.1⟩
      | succ i ih =>
        rw [show A t (i + 1) = t * pgf (k + 1) k (A t i) from Function.iterate_succ_apply' ..]
        refine ⟨mul_nonneg ht0.le ?_,
          (mul_le_mul_of_nonneg_left (OMA.R_mo_379086_R1.pgf_mono ih.1 ih.2) ht0.le).trans_eq hfix⟩
        unfold pgf
        exact div_nonneg
          (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => pow_nonneg ih.1 _))
          (by positivity)
    have hpow_le : A t j ^ s ≤ r ^ s := pow_le_pow_left₀ (hb j).1 (hb j).2 s
    refine hpow_le.trans ?_
    have htl : Tendsto (fun N : ℕ => P + t ^ N) atTop (𝓝 (P + 0)) :=
      tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one ht0.le ht1)
    rw [add_zero] at htl
    refine ge_of_tendsto' htl fun N => ?_
    have hsw := (OMA.R_mo_379086_R1.extinction_sandwich hn hk ht0.le ht1.le hr.1 hr.2 hfix N s).1
    exact hsw.trans (add_le_add_left
      (measureReal_mono (μ := law (k + 1))
        (Set.subset_iUnion (fun m => emptyAt k m s) N) (measure_ne_top _ _)) _)
  have hb_bdd : BddAbove (Set.range (byDepth (k + 1) k)) :=
    ⟨1, by rintro _ ⟨j, rfl⟩; exact (OMA.R_mo_379086_R1.depth_bounds hn hk j).2⟩
  have hm_d : Monotone (byDepth (k + 1) k) := by
    refine monotone_nat_of_le_succ fun j => ?_
    induction j with
    | zero => exact (OMA.R_mo_379086_R1.depth_bounds hn hk 1).1
    | succ j ih =>
      rw [OMA.R_mo_379086_R1.depth_step (k + 1) k (j + 1),
        OMA.R_mo_379086_R1.depth_step (k + 1) k j]
      exact OMA.R_mo_379086_R1.pgf_mono
        (OMA.R_mo_379086_R1.depth_bounds hn hk j).1
        (by simpa only [← OMA.R_mo_379086_R1.depth_step] using ih)
  have hlim_d : Tendsto (fun j => byDepth (k + 1) k j ^ s) atTop (𝓝 ((q (k + 1) k) ^ s)) :=
    (tendsto_atTop_ciSup hm_d hb_bdd).pow s
  rw [hq, one_pow] at hlim_d
  exact le_of_tendsto' hlim_d hby

private lemma tendsto_eCum_add {k : ℕ} (h1 : 1 ≤ k) {s₁ s₂ : ℕ} {L₁ L₂ M₀ : ℝ}
    (hM₀ : 0 ≤ M₀)
    (ha₁ : ∀ N, aCum (k + 1) k N s₁ ≤ M₀)
    (ha₂ : ∀ N, aCum (k + 1) k N s₂ ≤ M₀)
    (he₁ : Tendsto (fun N => eCum (k + 1) k N s₁) atTop (𝓝 L₁))
    (he₂ : Tendsto (fun N => eCum (k + 1) k N s₂) atTop (𝓝 L₂)) :
    Tendsto (fun N => eCum (k + 1) k N (s₁ + s₂)) atTop (𝓝 (L₁ + L₂)) := by
  have hn : 0 < k + 1 := by omega
  have hp₁ := tendsto_pCum_critical h1 s₁
  have hp₂ := tendsto_pCum_critical h1 s₂
  have ha₁_bdd : BddAbove (Set.range (fun N => aCum (k + 1) k N s₁)) := by
    refine ⟨M₀, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact ha₁ N
  let A₁ := ⨆ N, aCum (k + 1) k N s₁
  have ha₁_lim : Tendsto (fun N => aCum (k + 1) k N s₁) atTop (𝓝 A₁) :=
    tendsto_atTop_ciSup (aCum_mono hn k s₁) ha₁_bdd
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := M₀ + |L₂| + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp ha₁_lim (ε / 6) (by positivity)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hp₁ (ε / (6 * C)) (by positivity)
  obtain ⟨K₃, hK₃⟩ := Metric.tendsto_atTop.mp he₁ (ε / 6) (by positivity)
  let K := max K₁ (max K₂ K₃)
  have hK_ge1 : K₁ ≤ K := le_max_left _ _
  have hK_ge2 : K₂ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK_ge3 : K₃ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have haK : A₁ - aCum (k + 1) k K s₁ < ε / 6 := by
    have hle : aCum (k + 1) k K s₁ ≤ A₁ := le_ciSup ha₁_bdd K
    have hd := hK₁ K hK_ge1
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hd
    exact hd
  have hpK : (1 - pCum (k + 1) k K s₁) * C < ε / 6 := by
    have hle : pCum (k + 1) k K s₁ ≤ 1 := pCum_le_one hn k K s₁
    have hd := hK₂ K hK_ge2
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hd
    have hm := mul_lt_mul_of_pos_right hd hC
    have hrew : ε / (6 * C) * C = ε / 6 := by field_simp [hC.ne']
    linarith
  have heK : |eCum (k + 1) k K s₁ - L₁| < ε / 6 := by
    simpa only [Real.dist_eq] using hK₃ K hK_ge3
  -- Finite prefix m ∈ Finset.range (K + 1) converges as N → ∞
  let pref : ℕ → ℝ := fun N =>
    ∑ m ∈ Finset.range (K + 1),
      (eHit (k + 1) k m s₁ * pCum (k + 1) k (N - m) s₂ +
        pHit (k + 1) k m s₁ * eCum (k + 1) k (N - m) s₂)
  let prefLim : ℝ := eCum (k + 1) k K s₁ + pCum (k + 1) k K s₁ * L₂
  have hpref_lim : Tendsto pref atTop (𝓝 prefLim) := by
    have hsum_lim :
        Tendsto pref atTop
          (𝓝 (∑ m ∈ Finset.range (K + 1),
            (eHit (k + 1) k m s₁ * 1 + pHit (k + 1) k m s₁ * L₂))) := by
      refine tendsto_finsetSum _ fun m _ => ?_
      have hsub : Tendsto (fun N : ℕ => N - m) atTop atTop :=
        tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.sub_le_sub_right h m)
          (fun b => ⟨b + m, by omega⟩)
      exact ((hp₂.comp hsub).const_mul _).add ((he₂.comp hsub).const_mul _)
    have heq_lim :
        (∑ m ∈ Finset.range (K + 1),
          (eHit (k + 1) k m s₁ * 1 + pHit (k + 1) k m s₁ * L₂)) = prefLim := by
      simp only [mul_one, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← eCum_eq_sum_eHit (k + 1) k K s₁ hn, ← pCum_eq_sum_pHit (k + 1) k K s₁ hn, prefLim]
    rwa [heq_lim] at hsum_lim
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hpref_lim (ε / 6) (by positivity)
  refine ⟨max K N₀, fun N hN => ?_⟩
  have hNK : K ≤ N := (le_max_left K N₀).trans hN
  have hNN₀ : N₀ ≤ N := (le_max_right K N₀).trans hN
  have hpref_close : |pref N - prefLim| < ε / 6 := by
    simpa only [Real.dist_eq] using hN₀ N hNN₀
  have hsplit : eCum (k + 1) k N (s₁ + s₂) =
      pref N +
        ∑ j ∈ Finset.range (N - K),
          (eHit (k + 1) k (K + 1 + j) s₁ * pCum (k + 1) k (N - (K + 1 + j)) s₂ +
            pHit (k + 1) k (K + 1 + j) s₁ * eCum (k + 1) k (N - (K + 1 + j)) s₂) := by
    rw [eCum_add (k + 1) k N s₁ s₂]
    have hlen : N + 1 = (K + 1) + (N - K) := by omega
    rw [hlen, Finset.sum_range_add]
  let tail :=
    ∑ j ∈ Finset.range (N - K),
      (eHit (k + 1) k (K + 1 + j) s₁ * pCum (k + 1) k (N - (K + 1 + j)) s₂ +
        pHit (k + 1) k (K + 1 + j) s₁ * eCum (k + 1) k (N - (K + 1 + j)) s₂)
  have htail_bd : |tail| ≤ (A₁ - aCum (k + 1) k K s₁) + (1 - pCum (k + 1) k K s₁) * M₀ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm_le :
        (∑ j ∈ Finset.range (N - K),
          |eHit (k + 1) k (K + 1 + j) s₁ * pCum (k + 1) k (N - (K + 1 + j)) s₂ +
            pHit (k + 1) k (K + 1 + j) s₁ * eCum (k + 1) k (N - (K + 1 + j)) s₂|) ≤
        (∑ j ∈ Finset.range (N - K), aHit (k + 1) k (K + 1 + j) s₁) +
          (∑ j ∈ Finset.range (N - K), pHit (k + 1) k (K + 1 + j) s₁) * M₀ := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (pCum_nonneg _ _ _ _)]
        exact (mul_le_mul_of_nonneg_right (abs_eHit_le_aHit _ _ _ _)
          (pCum_nonneg _ _ _ _)).trans
          (mul_le_of_le_one_right (aHit_nonneg _ _ _ _) (pCum_le_one hn _ _ _))
      · rw [abs_mul, abs_of_nonneg (pHit_nonneg _ _ _ _)]
        exact mul_le_mul_of_nonneg_left
          ((abs_eCum_le_aCum _ _ _ _).trans (ha₂ _)) (pHit_nonneg _ _ _ _)
    refine hterm_le.trans (add_le_add ?_ ?_)
    · have ha_split : aCum (k + 1) k N s₁ =
          aCum (k + 1) k K s₁ + ∑ j ∈ Finset.range (N - K), aHit (k + 1) k (K + 1 + j) s₁ := by
        rw [aCum_eq_sum_aHit (k + 1) k N s₁ hn, aCum_eq_sum_aHit (k + 1) k K s₁ hn]
        have hlen : N + 1 = (K + 1) + (N - K) := by omega
        rw [hlen, Finset.sum_range_add]
      have haN_le : aCum (k + 1) k N s₁ ≤ A₁ := le_ciSup ha₁_bdd N
      linarith
    · have hp_split : pCum (k + 1) k N s₁ =
          pCum (k + 1) k K s₁ + ∑ j ∈ Finset.range (N - K), pHit (k + 1) k (K + 1 + j) s₁ := by
        rw [pCum_eq_sum_pHit (k + 1) k N s₁ hn, pCum_eq_sum_pHit (k + 1) k K s₁ hn]
        have hlen : N + 1 = (K + 1) + (N - K) := by omega
        rw [hlen, Finset.sum_range_add]
      have hpN_le : pCum (k + 1) k N s₁ ≤ 1 := pCum_le_one hn k N s₁
      have hdiff_le : (∑ j ∈ Finset.range (N - K), pHit (k + 1) k (K + 1 + j) s₁) ≤
          1 - pCum (k + 1) k K s₁ := by linarith
      exact mul_le_mul_of_nonneg_right hdiff_le hM₀
  have hprefLim_close : |prefLim - (L₁ + L₂)| ≤
      |eCum (k + 1) k K s₁ - L₁| + (1 - pCum (k + 1) k K s₁) * |L₂| := by
    have hrew : prefLim - (L₁ + L₂) =
        (eCum (k + 1) k K s₁ - L₁) - (1 - pCum (k + 1) k K s₁) * L₂ := by
      dsimp only [prefLim]; ring
    have habs2 : |(1 - pCum (k + 1) k K s₁) * L₂| = (1 - pCum (k + 1) k K s₁) * |L₂| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (pCum_le_one hn k K s₁))]
    rw [hrew]
    linarith [abs_sub (eCum (k + 1) k K s₁ - L₁) ((1 - pCum (k + 1) k K s₁) * L₂)]
  have h1mP_nn : 0 ≤ 1 - pCum (k + 1) k K s₁ := sub_nonneg.mpr (pCum_le_one hn k K s₁)
  have hMC : (1 - pCum (k + 1) k K s₁) * M₀ + (1 - pCum (k + 1) k K s₁) * |L₂| ≤
      (1 - pCum (k + 1) k K s₁) * C := by
    dsimp only [C]
    nlinarith
  rw [Real.dist_eq, hsplit]
  change |(pref N + tail) - (L₁ + L₂)| < ε
  have htri : |(pref N + tail) - (L₁ + L₂)| ≤
      |pref N - prefLim| + |tail| + |prefLim - (L₁ + L₂)| := by
    have hrew : (pref N + tail) - (L₁ + L₂) =
        (pref N - prefLim) + tail + (prefLim - (L₁ + L₂)) := by ring
    rw [hrew]
    linarith [abs_add_le (pref N - prefLim + tail) (prefLim - (L₁ + L₂)),
      abs_add_le (pref N - prefLim) tail]
  linarith

private lemma eCum_step_one {n : ℕ} (k N : ℕ) :
    eCum n k (N + 1) 1 =
      (n : ℝ)⁻¹ * ∑ x : Fin n,
        (gain k (x.val + 1) * pCum n k N (children k (x.val + 1)) +
          eCum n k N (children k (x.val + 1))) := by
  classical
  unfold eCum pCum
  let e := Fin.consEquiv (fun _ : Fin (N + 1) => Fin n)
  have htail (x : Fin n) (w : Word n N) : Fin.tail (e (x, w)) = w := Fin.tail_cons _ _
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have hinner (x : Fin n) :
      (∑ w : Word n N,
        if remaining k (N + 1) 1 (e (x, w)) = 0 then
          pathPay k (gain k) (N + 1) 1 (e (x, w))
        else 0) =
      gain k (x.val + 1) *
        (∑ w : Word n N, if remaining k N (children k (x.val + 1)) w = 0 then (1 : ℝ) else 0) +
      (∑ w : Word n N,
        if remaining k N (children k (x.val + 1)) w = 0 then
          pathPay k (gain k) N (children k (x.val + 1)) w
        else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [e, Fin.consEquiv_apply, remaining, pathPay, Fin.cons_zero, htail,
      move, Nat.zero_add, alive, one_ne_zero, if_false, one_mul]
    by_cases hr : remaining k N (children k (x.val + 1)) w = 0 <;> simp [hr]
  simp_rw [hinner]
  rw [pow_succ', Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

private lemma sum_children_critical (k : ℕ) :
    (∑ x : Fin (k + 1), (children k (x.val + 1) : ℝ)) = ((k + 1 : ℕ) : ℝ) := by
  rw [Fin.sum_univ_castSucc]
  have hinit : (∑ i : Fin k, (children k ((Fin.castSucc i).val + 1) : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [children, Nat.succ_le_of_lt i.isLt]
  rw [hinit, zero_add, Fin.val_last]
  simp [children]

private lemma same_tail_eq_top {n k : ℕ} (h1 : 1 ≤ k) (hkn : k < n)
    (sgn : ℝ) (hpos : 0 < sgn * drift n k) :
    (∫⁻ ω, terminalPart (n := n) k sgn ⊤ ω ∂law n) = ⊤ := by
  have hn : 0 < n := by omega
  let := OMA.R_mo_379086_R1.atomProb n hn
  have : IsProbabilityMeasure (law n) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  by_cases hcrit : n - 1 ≤ k
  · -- Critical case: n = k + 1
    have hn_eq : n = k + 1 := by omega
    subst hn_eq
    by_contra hne_top
    have hprob1 : (law (k + 1)).real (terminates k 1) = 1 := by
      rw [OMA.R_mo_379086_R1.termination_probability hn hkn.le]
      exact (OMA.R_mo_379086_R1.q_criterion h1 hkn.le).mpr hcrit
    have ht : ∀ᵐ ω ∂law (k + 1), ω ∈ terminates k 1 := by
      rw [ae_iff]
      change (law (k + 1)) (terminates k 1)ᶜ = 0
      have hm_term := measurableSet_terminates (n := k + 1) k 1
      have htot := measure_add_measure_compl (μ := law (k + 1)) hm_term
      rw [measure_univ] at htot
      have h1_enn : (law (k + 1)) (terminates k 1) = 1 := by
        have htr : ((law (k + 1)) (terminates k 1)).toReal = 1 := hprob1
        exact (ENNReal.toReal_eq_one_iff _).mp htr
      rw [h1_enn] at htot
      have hfin1 : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
      exact (ENNReal.add_right_inj hfin1).mp (by rw [add_zero]; exact htot)
    have hlt_pos : (∫⁻ ω, ENNReal.ofReal (sgn * cash k ω) ∂law (k + 1)) < ⊤ := by
      rw [← lintegral_congr_ae (OMA.R_mo_379086_R1.parts_ae k sgn ⊤ ht)]
      exact lt_top_iff_ne_top.mpr hne_top
    have hlt_neg : (∫⁻ ω, ENNReal.ofReal (-sgn * cash k ω) ∂law (k + 1)) < ⊤ := by
      rw [← lintegral_congr_ae (OMA.R_mo_379086_R1.parts_ae k (-sgn) 0 ht)]
      exact opposite_tail_lt_top hn hkn.le sgn hpos
    have hsgn_ne : sgn ≠ 0 := fun h0 => by rw [h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
    have hint_sgn : Integrable (fun ω => sgn * cash k ω) (law (k + 1)) := by
      refine ⟨(measurable_const.mul (OMA.R_mo_379086_R1.measurable_cash (k + 1) k)).aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have hle_sum (ω : ℕ → Fin (k + 1)) :
          ‖sgn * cash k ω‖ₑ ≤
            ENNReal.ofReal (sgn * cash k ω) + ENNReal.ofReal (-sgn * cash k ω) := by
        rw [← ofReal_norm, Real.norm_eq_abs]
        rcases le_total 0 (sgn * cash k ω) with hnn | hnp
        · rw [abs_of_nonneg hnn]
          exact le_self_add
        · have hneg : -(sgn * cash k ω) = -sgn * cash k ω := by ring
          rw [abs_of_nonpos hnp, hneg]
          exact le_add_self
      have hm_pos : Measurable (fun ω : ℕ → Fin (k + 1) => ENNReal.ofReal (sgn * cash k ω)) :=
        (measurable_const.mul (OMA.R_mo_379086_R1.measurable_cash (k + 1) k)).ennreal_ofReal
      exact lt_of_le_of_lt (lintegral_mono hle_sum)
        (by rw [lintegral_add_left hm_pos];
            exact ENNReal.add_lt_top.mpr ⟨hlt_pos, hlt_neg⟩)
    have hint_cash : Integrable (cash (n := k + 1) k) (law (k + 1)) := by
      have h := hint_sgn.const_mul sgn⁻¹
      refine h.congr (ae_of_all _ fun ω => ?_)
      dsimp only
      rw [← mul_assoc, inv_mul_cancel₀ hsgn_ne, one_mul]
    let E₁ : ℝ := ∫ ω, cash k ω ∂law (k + 1)
    let B₁ : ℝ := ∫ ω, |cash k ω| ∂law (k + 1)
    have hB₁_nn : 0 ≤ B₁ := integral_nonneg fun _ => abs_nonneg _
    have ha1_le (N : ℕ) : aCum (k + 1) k N 1 ≤ B₁ := by
      let gW : Word (k + 1) N → ℝ := fun w =>
        if remaining k N 1 w = 0 then |pathPay k (gain k) N 1 w| else 0
      have heq_int : aCum (k + 1) k N 1 = ∫ ω, gW (initialWord N ω) ∂law (k + 1) :=
        (OMA.R_mo_379086_R1.wordIntegral (k + 1) N hn gW).symm
      rw [heq_int]
      refine integral_mono (OMA.R_mo_379086_R1.cylinder_integrable hn N gW) hint_cash.abs
        fun ω => ?_
      dsimp only [gW]
      by_cases hrem : remaining k N 1 (initialWord N ω) = 0
      · rw [if_pos hrem]
        have hpay_eq : pathPay k (gain k) N 1 (initialWord N ω) = cash k ω :=
          pay_eq_cash_of_emptyAt k N hrem
        rw [hpay_eq]
      · rw [if_neg hrem]
        exact abs_nonneg _
    have he1_lim : Tendsto (fun N => eCum (k + 1) k N 1) atTop (𝓝 E₁) := by
      let gN : ∀ N, Word (k + 1) N → ℝ := fun N w =>
        if remaining k N 1 w = 0 then pathPay k (gain k) N 1 w else 0
      let fN : ℕ → (ℕ → Fin (k + 1)) → ℝ := fun N ω => gN N (initialWord N ω)
      have hfN_int (N : ℕ) : (∫ ω, fN N ω ∂law (k + 1)) = eCum (k + 1) k N 1 :=
        OMA.R_mo_379086_R1.wordIntegral (k + 1) N hn (gN N)
      simp_rw [← hfN_int]
      refine tendsto_integral_of_dominated_convergence (fun ω => ‖cash k ω‖)
        (fun N => (OMA.R_mo_379086_R1.cylinder_integrable hn N (gN N)).aestronglyMeasurable)
        hint_cash.norm
        (fun N => ae_of_all _ fun ω => ?_)
        ?_
      · dsimp only [fN, gN]
        by_cases hrem : remaining k N 1 (initialWord N ω) = 0
        · rw [if_pos hrem]
          have hpay_eq : pathPay k (gain k) N 1 (initialWord N ω) = cash k ω :=
            pay_eq_cash_of_emptyAt k N hrem
          rw [hpay_eq]
        · rw [if_neg hrem, norm_zero]
          exact norm_nonneg _
      · filter_upwards [ht] with ω hω
        obtain ⟨N₀, hN₀⟩ := Set.mem_iUnion.mp hω
        refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
        have hrem : remaining k N 1 (initialWord N ω) = 0 :=
          OMA.R_mo_379086_R1.empty_increasing k 1 hN hN₀
        dsimp only [fN, gN]
        rw [if_pos hrem]
        exact pay_eq_cash_of_emptyAt k N hrem
    have he_all (s : ℕ) : Tendsto (fun N => eCum (k + 1) k N s) atTop (𝓝 ((s : ℝ) * E₁)) := by
      induction s with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, eCum_zero_s]
        exact tendsto_const_nhds
      | succ s ih =>
        let M₀ : ℝ := ((s + 1 : ℕ) : ℝ) * B₁
        have hM₀_nn : 0 ≤ M₀ := by dsimp only [M₀]; positivity
        have ha_s (N : ℕ) : aCum (k + 1) k N s ≤ M₀ := by
          refine (aCum_le_mul_one hn k N s).trans ?_
          have h1' : (s : ℝ) * aCum (k + 1) k N 1 ≤ (s : ℝ) * B₁ :=
            mul_le_mul_of_nonneg_left (ha1_le N) (Nat.cast_nonneg s)
          have h2' : (s : ℝ) * B₁ ≤ ((s + 1 : ℕ) : ℝ) * B₁ := by
            push_cast; nlinarith
          exact h1'.trans h2'
        have ha_1 (N : ℕ) : aCum (k + 1) k N 1 ≤ M₀ := by
          refine (ha1_le N).trans ?_
          dsimp only [M₀]
          have hs1 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
          nlinarith
        have hadd := tendsto_eCum_add h1 hM₀_nn ha_s ha_1 ih he1_lim
        have hlin : (s : ℝ) * E₁ + E₁ = ((s + 1 : ℕ) : ℝ) * E₁ := by push_cast; ring
        rwa [hlin] at hadd
    -- One-step recurrence at roll 0
    have hlhs : Tendsto (fun N => eCum (k + 1) k (N + 1) 1) atTop (𝓝 E₁) :=
      he1_lim.comp (tendsto_add_atTop_nat 1)
    have hrhs : Tendsto (fun N => eCum (k + 1) k (N + 1) 1) atTop
        (𝓝 (drift (k + 1) k + E₁)) := by
      have hstep_lim :
          Tendsto (fun N =>
            (((k + 1 : ℕ) : ℝ))⁻¹ * ∑ x : Fin (k + 1),
              (gain k (x.val + 1) * pCum (k + 1) k N (children k (x.val + 1)) +
                eCum (k + 1) k N (children k (x.val + 1))))
            atTop
            (𝓝 ((((k + 1 : ℕ) : ℝ))⁻¹ * ∑ x : Fin (k + 1),
              (gain k (x.val + 1) * 1 + (children k (x.val + 1) : ℝ) * E₁))) := by
        refine (tendsto_finsetSum _ fun x _ => ?_).const_mul _
        exact ((tendsto_pCum_critical h1 (children k (x.val + 1))).const_mul _).add
          (he_all (children k (x.val + 1)))
      have hstep_congr := hstep_lim.congr fun N => (eCum_step_one (n := k + 1) k N).symm
      have hval :
          (((k + 1 : ℕ) : ℝ))⁻¹ * (∑ x : Fin (k + 1),
            (gain k (x.val + 1) * 1 + (children k (x.val + 1) : ℝ) * E₁)) =
          drift (k + 1) k + E₁ := by
        simp only [mul_one, Finset.sum_add_distrib, ← Finset.sum_mul,
          sum_gain_eq hkn.le, sum_children_critical k]
        have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hk1_ne]
      rwa [hval] at hstep_congr
    have heq_E₁ : E₁ = drift (k + 1) k + E₁ := tendsto_nhds_unique hlhs hrhs
    have hdrift0 : drift (k + 1) k = 0 := by linarith
    rw [hdrift0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · -- Supercritical case: k < n - 1, positive non-termination probability
    have hq_ne1 : q n k ≠ 1 := fun hq1 => hcrit ((OMA.R_mo_379086_R1.q_criterion h1 hkn.le).mp hq1)
    have hprob_ne1 : (law n).real (terminates k 1) ≠ 1 := by
      rw [OMA.R_mo_379086_R1.termination_probability hn hkn.le]
      exact hq_ne1
    have hcompl_ne0 : (law n) (terminates k 1)ᶜ ≠ 0 := by
      intro hc0
      apply hprob_ne1
      have hm_term := measurableSet_terminates (n := n) k 1
      have htot := measure_add_measure_compl (μ := law n) hm_term
      rw [hc0, add_zero, measure_univ] at htot
      simp [Measure.real, htot]
    have hge : ∀ ω : ℕ → Fin n,
        (terminates (n := n) k 1)ᶜ.indicator (fun _ => (⊤ : ℝ≥0∞)) ω ≤
          terminalPart k sgn ⊤ ω := by
      intro ω
      by_cases hω : ω ∈ (terminates (n := n) k 1)ᶜ
      · simp [terminalPart, DieDriftLaw.onInfinite, hω]
      · simp [Set.indicator_of_notMem hω]
    apply top_unique
    calc (⊤ : ℝ≥0∞)
        = ⊤ * (law n) (terminates k 1)ᶜ := (ENNReal.top_mul hcompl_ne0).symm
      _ = ∫⁻ ω, (terminates (n := n) k 1)ᶜ.indicator (fun _ => (⊤ : ℝ≥0∞)) ω ∂law n :=
          (lintegral_indicator_const (measurableSet_terminates k 1).compl ⊤).symm
      _ ≤ ∫⁻ ω, terminalPart k sgn ⊤ ω ∂law n := lintegral_mono hge

theorem h1_proof :
    ∀ n k : ℕ, 1 ≤ k → k < n → ∀ sgn : ℝ, 0 < sgn * drift n k →
      (∫⁻ ω, terminalPart (n := n) k (-sgn) 0 ω ∂law n) < ⊤ ∧
      (∫⁻ ω, terminalPart (n := n) k sgn ⊤ ω ∂law n) = ⊤ :=
  fun _ _ h1 hkn sgn hpos =>
    ⟨opposite_tail_lt_top (by omega) hkn.le sgn hpos, same_tail_eq_top h1 hkn sgn hpos⟩

end OMA.P_mo_379086_R1_H1

theorem OMA.solution : OMA.R_mo_379086_R1.H1 :=
  OMA.P_mo_379086_R1_H1.h1_proof
