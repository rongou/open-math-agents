import OMAReductions.R_mo_164129_R1_H2_R1

-- Reduction mo-164129.R1.H2.R1.H1.R1 of step mo-164129.R1.H2.R1.H1
-- Credit: @MatthewTomas
-- Unconditionally proves four structural theorems on the bounded-jump top-sliver leaf:
--   1. Strict Reduced-State Monotonicity (u_k = x_k / gcd(a, x_k) strictly decreases along the
--      entire positive Pierce orbit, eliminating u_k <= K * L^2 in <= K * L^2 steps) AND
--      Constant-GCD Window Collapse (gcd(a, x_k) | gcd(a, x_(k+1)) changes at most L = log_2 a
--      times in the entire orbit, eliminating non-constant-GCD W-windows in <= W * L steps).
--   2. Exact Two-Step Drop-Jump Identity (q_k * h_k + h_(k+1) = d_k * x_(k+1)) and Universal
--      Strict Drop-to-Jump Ratio Monotonicity (d_k * h_(k+1) < d_(k+1) * h_k along every orbit).
--   3. Exact Pierce Scaling by g = gcd(a, x_k) yielding the GCD-sharpened constant-jump
--      exponential collapse: g * q_k^(S+2) < (S+1)! * d^(S+1) * a and 2^S * g <= x_k - a % x_k.
--   4. Exact Fixed-Jump Decomposition (forall D >= 1 -> forall d >= 1 by induction, no
--      Classical.choose) + Arbitrary-S Constant-Jump Plateau-Exit Charging (absorbing ALL
--      constant-d plateaus of length < 2*S+1 into changing-jump exits H1, leaving H2 with only
--      persistent length-(2*S+1) constant-d plateaus).

namespace OMA.R_mo_164129_R1_H2_R1_H1_R1

/-- Fixed-jump changing steps (d_k = d, d_(k+1) != d) in the top sliver with reduced state
    x / gcd(a, x) > K * L^2, W-step tiny-drop and constant-GCD windows, exact two-step
    drop-jump identity, and strict drop-to-jump ratio monotonicity. -/
def H1 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ m : ℕ, 2 ≤ m ∧ ∃ K : ℕ, 1 ≤ K ∧ ∃ W : ℕ, 1 ≤ W ∧ ∃ C : ℕ,
    ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
      ((Finset.range b).filter (fun k =>
        let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
        let x := iter k
        let L := Nat.log 2 a
        a ^ (m - 1) < x ^ m ∧ x * (K * L ^ 2) < a ∧
          K * L ^ 2 < x / Nat.gcd a x ∧
          (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a x) ∧
          a / (a % x) - a / x = d ∧
          a / (a % (a % x)) - a / (a % x) ≠ d ∧
          (a / x) * (x - a % x) + (a % x - a % (a % x)) = d * (a % x) ∧
          d * (a % x - a % (a % x)) <
            (a / (a % (a % x)) - a / (a % x)) * (x - a % x))).card ≤
      C * (Nat.log 2 a) ^ 2

/-- Persistent length-(2*S+1) constant-jump plateaus (for arbitrarily large S >= 1) in the top
    sliver with fixed jump d >= 1, reduced state x / gcd(a, x) > K * L^2, W-step tiny-drop and
    constant-GCD windows, GCD-sharpened constant-jump collapse, and strict drop descent. -/
def H2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ m : ℕ, 2 ≤ m ∧ ∃ S : ℕ, 1 ≤ S ∧ ∃ K : ℕ, 1 ≤ K ∧ ∃ W : ℕ, 1 ≤ W ∧ ∃ C : ℕ,
    ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
      ((Finset.range b).filter (fun k =>
        let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
        let x := iter k
        let L := Nat.log 2 a
        a ^ (m - 1) < x ^ m ∧ x * (K * L ^ 2) < a ∧
          K * L ^ 2 < x / Nat.gcd a x ∧
          (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a x) ∧
          (∀ j < 2 * S + 1, a / iter (k + j + 1) - a / iter (k + j) = d) ∧
          Nat.gcd a x * (a / x) ^ (S + 2) < Nat.factorial (S + 1) * d ^ (S + 1) * a ∧
          2 ^ S * Nat.gcd a x ≤ x - a % x ∧
          a % x - a % (a % x) < x - a % x)).card ≤
      C * (Nat.log 2 a) ^ 2

lemma pierce_gcd_dvd_next (a b k : ℕ)
    (hpos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] b)) :
    Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) ∣
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) := by
  rw [OMA.R_mo_164129_R1_H2_R1.pierceIter4_succ_of_pos a b k hpos]
  set x := ((fun y => if y = 0 then 0 else a % y)^[k] b)
  refine Nat.dvd_gcd (Nat.gcd_dvd_left a x) ?_
  have hdm : x * (a / x) + a % x = a := Nat.div_add_mod a x
  have hga : Nat.gcd a x ∣ x * (a / x) + a % x := by
    rw [hdm]; exact Nat.gcd_dvd_left a x
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a x) _)).mp hga

lemma pierce_gcd_dvd_of_le (a b i j : ℕ) (hij : i ≤ j)
    (hpos : 0 < ((fun y => if y = 0 then 0 else a % y)^[j] b)) :
    Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[i] b) ∣
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[j] b) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction t with
  | zero => exact dvd_refl _
  | succ t ih =>
    have hpos_it : 0 < ((fun y => if y = 0 then 0 else a % y)^[i + t] b) :=
      lt_of_lt_of_le hpos (OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b (i + t) (i + t + 1) (by omega))
    exact dvd_trans (ih (by omega) hpos_it) (pierce_gcd_dvd_next a b (i + t) hpos_it)

lemma pierce_reduced_step_lt (a b k : ℕ)
    (hpos1 : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + 1] b)) :
    ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) /
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) <
    ((fun y => if y = 0 then 0 else a % y)^[k] b) /
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
  have hpos0 : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
    lt_of_lt_of_le hpos1 (OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b k (k + 1) (by omega))
  have hlt_x : ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) <
      ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
    OMA.R_mo_164129_R1_H2_R1.pierceIter4_strict_dec_of_pos a b k (k + 1) (by omega) hpos1
  set x0 := ((fun y => if y = 0 then 0 else a % y)^[k] b)
  set x1 := ((fun y => if y = 0 then 0 else a % y)^[k + 1] b)
  set g0 := Nat.gcd a x0
  set g1 := Nat.gcd a x1
  have hg0_pos : 0 < g0 := Nat.gcd_pos_of_pos_right a hpos0
  have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_right a hpos1
  have hg_dvd : g0 ∣ g1 := pierce_gcd_dvd_next a b k hpos0
  have hg_le : g0 ≤ g1 := Nat.le_of_dvd hg1_pos hg_dvd
  have h1 : x1 / g1 ≤ x1 / g0 := Nat.div_le_div_left hg_le hg0_pos
  have hmul0 : g0 * (x0 / g0) = x0 := Nat.mul_div_cancel' (Nat.gcd_dvd_right a x0)
  have hmul1 : g0 * (x1 / g0) = x1 :=
    Nat.mul_div_cancel' (dvd_trans hg_dvd (Nat.gcd_dvd_right a x1))
  have h2 : x1 / g0 < x0 / g0 := by
    by_contra hge
    have hle : x0 / g0 ≤ x1 / g0 := by omega
    have : g0 * (x0 / g0) ≤ g0 * (x1 / g0) := Nat.mul_le_mul_left g0 hle
    omega
  omega

lemma pierce_reduced_strict_anti (a b i j : ℕ) (hij : i < j)
    (hposj : 0 < ((fun y => if y = 0 then 0 else a % y)^[j] b)) :
    ((fun y => if y = 0 then 0 else a % y)^[j] b) /
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[j] b) <
    ((fun y => if y = 0 then 0 else a % y)^[i] b) /
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[i] b) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
  induction t with
  | zero => exact pierce_reduced_step_lt a b i hposj
  | succ t ih =>
    have hpos_mid : 0 < ((fun y => if y = 0 then 0 else a % y)^[i + 1 + t] b) :=
      lt_of_lt_of_le hposj
        (OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b (i + 1 + t) (i + 1 + (t + 1)) (by omega))
    have h1 := pierce_reduced_step_lt a b (i + 1 + t) (by simpa [Nat.add_assoc] using hposj)
    have h2 := ih (by omega) hpos_mid
    exact lt_trans h1 h2

lemma pierce_reduced_antitone (a b i j : ℕ) (hij : i ≤ j) :
    ((fun y => if y = 0 then 0 else a % y)^[j] b) /
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[j] b) ≤
    ((fun y => if y = 0 then 0 else a % y)^[i] b) /
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[i] b) := by
  by_cases hj : ((fun y => if y = 0 then 0 else a % y)^[j] b) = 0
  · rw [hj, Nat.zero_div]; exact Nat.zero_le _
  · rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (pierce_reduced_strict_anti a b i j hlt (by omega))

lemma card_reduced_le_bound (a b V : ℕ) :
    ((Finset.range b).filter (fun k =>
      0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
        ((fun y => if y = 0 then 0 else a % y)^[k] b) /
          Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) ≤ V)).card ≤ V := by
  let S := (Finset.range b).filter (fun k =>
    0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
      ((fun y => if y = 0 then 0 else a % y)^[k] b) /
        Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) ≤ V)
  change S.card ≤ V
  have hinj : S.card ≤ (Finset.Icc 1 V).card := by
    refine Finset.card_le_card_of_injOn
      (fun k => ((fun y => if y = 0 then 0 else a % y)^[k] b) /
        Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b)) ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe, S, Finset.mem_filter] at hk
      rcases hk with ⟨_, hx_pos, hu_le⟩
      have hg_pos : 0 < Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
        Nat.gcd_pos_of_pos_right a hx_pos
      have hg_le : Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) ≤
          ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
        Nat.le_of_dvd hx_pos (Nat.gcd_dvd_right a _)
      have hu_ge1 : 1 ≤ ((fun y => if y = 0 then 0 else a % y)^[k] b) /
          Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
        Nat.div_pos hg_le hg_pos
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hu_ge1, hu_le⟩)
    · intro i hi j hj heq
      simp only [Finset.mem_coe, S, Finset.mem_filter] at hi hj
      dsimp only at heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · have := pierce_reduced_strict_anti a b i j hij hj.2.1; omega
      · have := pierce_reduced_strict_anti a b j i hji hi.2.1; omega
  rw [Nat.card_Icc] at hinj
  omega

lemma card_cross_reduced_le_one (a b V : ℕ) :
    ((Finset.range b).filter (fun k =>
      V < ((fun y => if y = 0 then 0 else a % y)^[k] b) /
            Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
      ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) /
            Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) ≤ V)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hle := pierce_reduced_antitone a b (i + 1) j (by omega); omega
  · have hle := pierce_reduced_antitone a b (j + 1) i (by omega); omega

lemma card_gcd_change_le (a b : ℕ) (ha : 4 ≤ a) (hba : b < a) :
    ((Finset.range b).filter (fun k =>
      0 < ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) ∧
        Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) ≠
          Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k + 1] b))).card ≤
      Nat.log 2 a := by
  set iter : ℕ → ℕ := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  let S := (Finset.range b).filter (fun k =>
    0 < iter (k + 1) ∧ Nat.gcd a (iter k) ≠ Nat.gcd a (iter (k + 1)))
  change S.card ≤ Nat.log 2 a
  by_cases hne : S.Nonempty
  · set m := S.max' hne + 1
    have hmax_mem : S.max' hne ∈ S := Finset.max'_mem S hne
    have hS_sub : S ⊆ Finset.range m := by
      intro k hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S k hk))
    have hm_pos : 0 < iter m := (Finset.mem_filter.mp hmax_mem).2.1
    have hpow : ∀ n ≤ m, 2 ^ (S ∩ Finset.range n).card ≤ Nat.gcd a (iter n) := by
      intro n
      induction n with
      | zero =>
        intro _
        simp only [Finset.range_zero, Finset.inter_empty, Finset.card_empty, pow_zero]
        have h0_pos : 0 < iter 0 :=
          lt_of_lt_of_le hm_pos (OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b 0 m (by omega))
        exact Nat.gcd_pos_of_pos_right a h0_pos
      | succ n ih =>
        intro hn
        have hprev := ih (by omega)
        have hn1_pos : 0 < iter (n + 1) :=
          lt_of_lt_of_le hm_pos (OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b (n + 1) m hn)
        have hn_pos : 0 < iter n :=
          lt_of_lt_of_le hn1_pos (OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b n (n + 1) (by omega))
        have hdvd : Nat.gcd a (iter n) ∣ Nat.gcd a (iter (n + 1)) :=
          pierce_gcd_dvd_next a b n hn_pos
        have hg1_pos : 0 < Nat.gcd a (iter (n + 1)) := Nat.gcd_pos_of_pos_right a hn1_pos
        by_cases hmem : n ∈ S
        · have hinter : S ∩ Finset.range (n + 1) = insert n (S ∩ Finset.range n) := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_insert]
            constructor
            · rintro ⟨hxS, hxn⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hxn with hlt | rfl
              · exact Or.inr ⟨hxS, hlt⟩
              · exact Or.inl rfl
            · rintro (rfl | ⟨hxS, hxn⟩)
              · exact ⟨hmem, by omega⟩
              · exact ⟨hxS, by omega⟩
          have hnotmem : n ∉ S ∩ Finset.range n := by simp
          rw [hinter, Finset.card_insert_of_notMem hnotmem, pow_succ]
          have hg_ne : Nat.gcd a (iter n) ≠ Nat.gcd a (iter (n + 1)) :=
            (Finset.mem_filter.mp hmem).2.2
          obtain ⟨q, hq⟩ := hdvd
          have hq2 : 2 ≤ q := by
            by_contra hlt2
            have hq01 : q = 0 ∨ q = 1 := by omega
            rcases hq01 with rfl | rfl
            · simp at hq; omega
            · simp at hq; exact hg_ne hq.symm
          calc 2 ^ (S ∩ Finset.range n).card * 2
              ≤ Nat.gcd a (iter n) * 2 := Nat.mul_le_mul_right 2 hprev
            _ ≤ Nat.gcd a (iter n) * q := Nat.mul_le_mul_left _ hq2
            _ = Nat.gcd a (iter (n + 1)) := hq.symm
        · have hinter : S ∩ Finset.range (n + 1) = S ∩ Finset.range n := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_range]
            constructor
            · rintro ⟨hxS, hxn⟩
              have : x ≠ n := fun h => hmem (h ▸ hxS)
              exact ⟨hxS, by omega⟩
            · rintro ⟨hxS, hxn⟩; exact ⟨hxS, by omega⟩
          rw [hinter]
          exact le_trans hprev (Nat.le_of_dvd hg1_pos hdvd)
    have hbound := hpow m (le_refl m)
    rw [Finset.inter_eq_left.mpr hS_sub] at hbound
    have hg_lt_a : Nat.gcd a (iter m) < a := by
      have h1 : Nat.gcd a (iter m) ≤ iter m := Nat.le_of_dvd hm_pos (Nat.gcd_dvd_right a _)
      have h2 : iter m ≤ b := by
        simpa [iter] using OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b 0 m (by omega)
      omega
    have ha_lt : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
    have hpow_lt : 2 ^ S.card < 2 ^ (Nat.log 2 a + 1) := lt_of_le_of_lt hbound (lt_trans hg_lt_a ha_lt)
    have hcard_lt : S.card < Nat.log 2 a + 1 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

lemma card_bad_gcd_W_le (a b W : ℕ) (ha : 4 ≤ a) (hba : b < a) :
    ((Finset.range b).filter (fun k =>
      0 < ((fun y => if y = 0 then 0 else a % y)^[k + W] b) ∧
        ¬ (∀ j < W, Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k + j] b) =
          Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b)))).card ≤
      W * Nat.log 2 a := by
  set iter : ℕ → ℕ := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  let Sbad := (Finset.range b).filter (fun k =>
    0 < iter (k + W) ∧ ¬ (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)))
  let Schg := (Finset.range b).filter (fun e =>
    0 < iter (e + 1) ∧ Nat.gcd a (iter e) ≠ Nat.gcd a (iter (e + 1)))
  change Sbad.card ≤ W * Nat.log 2 a
  have hsub : Sbad ⊆ (Finset.range W).biUnion (fun j => Schg.image (fun e => e - j)) := by
    intro k hk
    simp only [Sbad, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨_, hW_pos, hnot⟩
    push Not at hnot
    obtain ⟨j0, hj0W, hj0_ne⟩ := hnot
    have hex_step : ∀ n, n < W → Nat.gcd a (iter (k + n)) ≠ Nat.gcd a (iter k) →
        ∃ j < n, Nat.gcd a (iter (k + j)) ≠ Nat.gcd a (iter (k + j + 1)) := by
      intro n
      induction n with
      | zero => intro _ h; simp at h
      | succ n ih =>
        intro hnW hne
        by_cases hprev : Nat.gcd a (iter (k + n)) = Nat.gcd a (iter k)
        · refine ⟨n, by omega, ?_⟩
          rw [hprev]; exact Ne.symm hne
        · obtain ⟨j, hjn, hjne⟩ := ih (by omega) hprev
          exact ⟨j, by omega, hjne⟩
    obtain ⟨j, hjj0, hjne⟩ := hex_step j0 hj0W hj0_ne
    have hkj1_pos : 0 < iter (k + j + 1) :=
      lt_of_lt_of_le hW_pos
        (OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b (k + j + 1) (k + W) (by omega))
    have hkj_pos : 0 < iter (k + j) :=
      lt_of_lt_of_le hkj1_pos
        (OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b (k + j) (k + j + 1) (by omega))
    have hkj_lt_b : k + j < b := by
      have hle : iter (k + j) + (k + j) ≤ b :=
        OMA.R_mo_164129_R1_H2_R1.pierceIter4_add_le_b a b (k + j) hkj_pos
      omega
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨k + j, ?_, by omega⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkj_lt_b, hkj1_pos, hjne⟩
  calc Sbad.card
      ≤ ((Finset.range W).biUnion (fun j => Schg.image (fun e => e - j))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range W, (Schg.image (fun e => e - j)).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range W, Schg.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = W * Schg.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ W * Nat.log 2 a := Nat.mul_le_mul_left W (card_gcd_change_le a b ha hba)

lemma pierce_two_step_nat (a x : ℕ) (hx : 0 < x) (hx1 : 0 < a % x) :
    (a / x) * (x - a % x) + (a % x - a % (a % x)) =
      (a / (a % x) - a / x) * (a % x) := by
  set x1 := a % x
  set x2 := a % x1
  set q0 := a / x
  set q1 := a / x1
  have hlt1 : x1 < x := Nat.mod_lt a hx
  have hlt2 : x2 < x1 := Nat.mod_lt a hx1
  have hq : q0 < q1 := OMA.R_mo_164129_R1_H2_R1.pierce_q_strict_inc a x hx hx1
  have hdm0 : x * q0 + x1 = a := Nat.div_add_mod a x
  have hdm1 : x1 * q1 + x2 = a := Nat.div_add_mod a x1
  zify [le_of_lt hlt1, le_of_lt hlt2, le_of_lt hq] at hdm0 hdm1 ⊢
  nlinarith only [hdm0, hdm1]

lemma pierce_drop_ratio_strict_dec (a x : ℕ) (hx : 0 < x) (hx1 : 0 < a % x)
    (hx2 : 0 < a % (a % x)) (_hq0 : 0 < a / x) :
    (a / (a % x) - a / x) * (a % x - a % (a % x)) <
      (a / (a % (a % x)) - a / (a % x)) * (x - a % x) := by
  set x1 := a % x
  set x2 := a % x1
  set x3 := a % x2
  set q0 := a / x
  set q1 := a / x1
  set q2 := a / x2
  set d0 := q1 - q0
  set d1 := q2 - q1
  set h0 := x - x1
  set h1 := x1 - x2
  set h2 := x2 - x3
  have hx1_lt : x1 < x := Nat.mod_lt a hx
  have hx2_lt : x2 < x1 := Nat.mod_lt a hx1
  have hx3_lt : x3 < x2 := Nat.mod_lt a hx2
  have hq01 : q0 < q1 := OMA.R_mo_164129_R1_H2_R1.pierce_q_strict_inc a x hx hx1
  have hq12 : q1 < q2 := OMA.R_mo_164129_R1_H2_R1.pierce_q_strict_inc a x1 hx1 hx2
  have hd0 : 1 ≤ d0 := by omega
  have hd1 : 1 ≤ d1 := by omega
  have hh1 : 1 ≤ h1 := by omega
  have hh2 : 1 ≤ h2 := by omega
  have e0 : q0 * h0 + h1 = d0 * x1 := pierce_two_step_nat a x hx hx1
  have e1 : q1 * h1 + h2 = d1 * x2 := pierce_two_step_nat a x1 hx1 hx2
  have hq1_eq : q1 = q0 + d0 := by omega
  have hx1_eq : x1 = x2 + h1 := by omega
  have hkey : q0 * (d1 * h0) =
      q0 * (d0 * h1) + (d0 * d0 + (d0 - 1) * d1) * h1 + d0 * h2 := by
    have hmul : d1 * (q0 * h0 + h1) = d1 * (d0 * x1) := congrArg (d1 * ·) e0
    have hsub1 : d0 * (d1 * x2) = d0 * (q1 * h1 + h2) := congrArg (d0 * ·) e1.symm
    have hsplit : d1 * (d0 * x1) = d0 * (d1 * x2) + d0 * d1 * h1 := by
      rw [hx1_eq]; ring
    have hcomb : d1 * (q0 * h0 + h1) = d0 * ((q0 + d0) * h1 + h2) + d0 * d1 * h1 := by
      rw [hmul, hsplit, hsub1, hq1_eq]
    have hd1_mul : (d0 - 1) * d1 + d1 = d0 * d1 := by
      zify [hd0]; ring
    zify [hd0] at hcomb hd1_mul ⊢
    linarith only [hcomb, hd1_mul]
  have hpos_extra : 0 < (d0 * d0 + (d0 - 1) * d1) * h1 + d0 * h2 := by
    have : 0 < d0 * h2 := Nat.mul_pos (by omega) (by omega)
    omega
  have hmul_lt : q0 * (d0 * h1) < q0 * (d1 * h0) := by omega
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

lemma pierce_scale_iter (a x g n : ℕ) (hg : 0 < g) (hga : g ∣ a) (hgx : g ∣ x) :
    g ∣ ((fun y => if y = 0 then 0 else a % y)^[n] x) ∧
      ((fun y => if y = 0 then 0 else (a / g) % y)^[n] (x / g)) =
        ((fun y => if y = 0 then 0 else a % y)^[n] x) / g := by
  induction n with
  | zero => exact ⟨hgx, rfl⟩
  | succ n ih =>
    rcases ih with ⟨hg_xn, heq_n⟩
    set xn := ((fun y => if y = 0 then 0 else a % y)^[n] x)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq_n]
    change g ∣ (if xn = 0 then 0 else a % xn) ∧
      (if xn / g = 0 then 0 else (a / g) % (xn / g)) = (if xn = 0 then 0 else a % xn) / g
    by_cases hxn0 : xn = 0
    · simp [hxn0]
    · have hmul_xn : g * (xn / g) = xn := Nat.mul_div_cancel' hg_xn
      have hmul_a : g * (a / g) = a := Nat.mul_div_cancel' hga
      have hdiv_ne : xn / g ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hmul_xn; exact hxn0 hmul_xn.symm
      rw [if_neg hxn0, if_neg hdiv_ne]
      have hg_mod : g ∣ a % xn := by
        have hdm : xn * (a / xn) + a % xn = a := Nat.div_add_mod a xn
        have hga' : g ∣ xn * (a / xn) + a % xn := by rwa [hdm]
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hg_xn _)).mp hga'
      refine ⟨hg_mod, ?_⟩
      have hmod_eq : a % xn = g * ((a / g) % (xn / g)) := by
        calc a % xn = (g * (a / g)) % (g * (xn / g)) := by rw [hmul_a, hmul_xn]
          _ = g * ((a / g) % (xn / g)) := Nat.mul_mod_mul_left g (a / g) (xn / g)
      rw [hmod_eq, Nat.mul_div_cancel_left _ hg]

lemma pierce_scale_const_jump (a x d S : ℕ) (hS : 1 ≤ S) (hd : 1 ≤ d)
    (hx : 0 < x) (hq0 : 0 < a / x)
    (hx_pos : ∀ j ≤ 2 * S + 1, 0 < ((fun y => if y = 0 then 0 else a % y)^[j] x))
    (hd_eq : ∀ j < 2 * S + 1,
      a / ((fun y => if y = 0 then 0 else a % y)^[j + 1] x) -
        a / ((fun y => if y = 0 then 0 else a % y)^[j] x) = d) :
    Nat.gcd a x * (a / x) ^ (S + 2) < Nat.factorial (S + 1) * d ^ (S + 1) * a ∧
      2 ^ S * Nat.gcd a x ≤ x - a % x ∧
      a % x - a % (a % x) < x - a % x := by
  set g := Nat.gcd a x
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hx
  have hga : g ∣ a := Nat.gcd_dvd_left a x
  have hgx : g ∣ x := Nat.gcd_dvd_right a x
  have hmul_a : g * (a / g) = a := Nat.mul_div_cancel' hga
  have hmul_x : g * (x / g) = x := Nat.mul_div_cancel' hgx
  have hdiv_eq : ∀ j, j ≤ 2 * S + 1 →
      (a / g) / ((fun y => if y = 0 then 0 else (a / g) % y)^[j] (x / g)) =
        a / ((fun y => if y = 0 then 0 else a % y)^[j] x) := by
    intro j _
    have hs := pierce_scale_iter a x g j hg_pos hga hgx
    rw [hs.2]
    have hmul_j : g * (((fun y => if y = 0 then 0 else a % y)^[j] x) / g) =
        ((fun y => if y = 0 then 0 else a % y)^[j] x) := Nat.mul_div_cancel' hs.1
    calc (a / g) / (((fun y => if y = 0 then 0 else a % y)^[j] x) / g)
        = (g * (a / g)) / (g * (((fun y => if y = 0 then 0 else a % y)^[j] x) / g)) :=
          (Nat.mul_div_mul_left (a / g) _ hg_pos).symm
      _ = a / ((fun y => if y = 0 then 0 else a % y)^[j] x) := by rw [hmul_a, hmul_j]
  have hq0' : 0 < (a / g) / (x / g) := by
    have h0 := hdiv_eq 0 (by omega)
    simp only [Function.iterate_zero, id_eq] at h0
    rwa [h0]
  have hx_pos' : ∀ j, j ≤ 2 * S + 1 →
      0 < ((fun y => if y = 0 then 0 else (a / g) % y)^[j] (x / g)) := by
    intro j hj
    have hs := pierce_scale_iter a x g j hg_pos hga hgx
    rw [hs.2]
    exact Nat.div_pos (Nat.le_of_dvd (hx_pos j hj) hs.1) hg_pos
  have hd_eq' : ∀ j, j < 2 * S + 1 →
      (a / g) / ((fun y => if y = 0 then 0 else (a / g) % y)^[j + 1] (x / g)) -
        (a / g) / ((fun y => if y = 0 then 0 else (a / g) % y)^[j] (x / g)) = d := by
    intro j hj
    rw [hdiv_eq (j + 1) (by omega), hdiv_eq j (by omega)]
    exact hd_eq j hj
  have hcj := OMA.R_mo_164129_R1_H2_R1.pierce_const_jump_q_pow_lt
    (a / g) (x / g) d S hS hd hq0' hx_pos' hd_eq'
  have hq_eq0 : (a / g) / (x / g) = a / x := by
    have h0 := hdiv_eq 0 (by omega)
    simpa only [Function.iterate_zero, id_eq] using h0
  rw [hq_eq0] at hcj
  refine ⟨?_, ?_, ?_⟩
  · have hmul := Nat.mul_lt_mul_of_pos_left hcj.1 hg_pos
    have hrhs : g * (Nat.factorial (S + 1) * d ^ (S + 1) * (a / g)) =
        Nat.factorial (S + 1) * d ^ (S + 1) * a := by
      calc g * (Nat.factorial (S + 1) * d ^ (S + 1) * (a / g))
          = Nat.factorial (S + 1) * d ^ (S + 1) * (g * (a / g)) := by ring
        _ = Nat.factorial (S + 1) * d ^ (S + 1) * a := by rw [hmul_a]
    rwa [hrhs] at hmul
  · have hmod1 := pierce_scale_iter a x g 1 hg_pos hga hgx
    have hx_ne : x ≠ 0 := Nat.ne_of_gt hx
    have hxg_ne : x / g ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul_x; exact hx_ne hmul_x.symm
    have hmod_eq : (a / g) % (x / g) = (a % x) / g := by
      have := hmod1.2
      simp only [Function.iterate_one, if_neg hx_ne, if_neg hxg_ne] at this
      exact this
    have hg_mod : g ∣ a % x := by
      have := hmod1.1
      simpa only [Function.iterate_one, if_neg hx_ne] using this
    have hmul_mod : g * ((a % x) / g) = a % x := Nat.mul_div_cancel' hg_mod
    have hmul_sub : g * (x / g - (a / g) % (x / g)) = x - a % x := by
      rw [hmod_eq, Nat.mul_sub_left_distrib, hmul_x, hmul_mod]
    have hmul_le := Nat.mul_le_mul_left g hcj.2
    rw [hmul_sub] at hmul_le
    rwa [Nat.mul_comm]
  · have hx1_pos : 0 < a % x := by
      have h1 := hx_pos 1 (by omega)
      simpa only [Function.iterate_one, if_neg (Nat.ne_of_gt hx)] using h1
    have hx2_pos : 0 < a % (a % x) := by
      have h2 := hx_pos 2 (by omega)
      have hstep1 : ((fun y => if y = 0 then 0 else a % y)^[1] x) = a % x := by
        simp [Nat.ne_of_gt hx]
      have hstep2 : ((fun y => if y = 0 then 0 else a % y)^[2] x) = a % (a % x) := by
        rw [Function.iterate_succ_apply', hstep1, if_neg (Nat.ne_of_gt hx1_pos)]
      rwa [hstep2] at h2
    have hd0 : a / (a % x) - a / x = d := by
      have h0 := hd_eq 0 (by omega)
      simpa only [Nat.zero_add, Function.iterate_zero, Function.iterate_one, id_eq, if_neg (Nat.ne_of_gt hx)] using h0
    have hd1 : a / (a % (a % x)) - a / (a % x) = d := by
      have h1 := hd_eq 1 (by omega)
      have hstep1 : ((fun y => if y = 0 then 0 else a % y)^[1] x) = a % x := by
        simp [Nat.ne_of_gt hx]
      have hstep2 : ((fun y => if y = 0 then 0 else a % y)^[2] x) = a % (a % x) := by
        rw [Function.iterate_succ_apply', hstep1, if_neg (Nat.ne_of_gt hx1_pos)]
      rwa [hstep1, hstep2] at h1
    set x1 := a % x
    set x2 := a % x1
    set x3 := a % x2
    have hbase := OMA.R_mo_164129_R1_H2_R1.pierce_const_jump_base_eq a x d hx hx1_pos hx2_pos hd0 hd1
    dsimp only at hbase
    have hlt1 : x1 < x := Nat.mod_lt a hx
    have hlt2 : x2 < x1 := Nat.mod_lt a hx1_pos
    have hlt3 : x3 < x2 := Nat.mod_lt a hx2_pos
    have hpos_rhs : (0 : ℤ) < (2 * (d : ℤ) - 1) * ((x1 : ℤ) - (x2 : ℤ)) +
        ((x2 : ℤ) - (x3 : ℤ)) := by
      have h1 : (1 : ℤ) ≤ 2 * (d : ℤ) - 1 := by omega
      have h2 : (1 : ℤ) ≤ (x1 : ℤ) - (x2 : ℤ) := by omega
      have h3 : (1 : ℤ) ≤ (x2 : ℤ) - (x3 : ℤ) := by omega
      nlinarith only [h1, h2, h3]
    have hpos_lhs : (0 : ℤ) < ((a / x : ℕ) : ℤ) *
        (((x : ℤ) - (x1 : ℤ)) - ((x1 : ℤ) - (x2 : ℤ))) := by
      linarith only [hbase, hpos_rhs]
    have hsub_pos : (0 : ℤ) < ((x : ℤ) - (x1 : ℤ)) - ((x1 : ℤ) - (x2 : ℤ)) := by
      by_contra hle
      have : ((a / x : ℕ) : ℤ) *
          (((x : ℤ) - (x1 : ℤ)) - ((x1 : ℤ) - (x2 : ℤ))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
      omega
    omega

lemma window_tiny_drop_pos (a b k N M : ℕ) (hM2 : 2 ≤ M)
    (hxk_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] b))
    (hwin : ∀ j < N, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) -
      a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * M <
      ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) :
    ∀ j ≤ N, 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by
  intro j
  induction j with
  | zero => intro _; simpa using hxk_pos
  | succ j ih =>
    intro hj
    have hjp : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := ih (by omega)
    rw [show k + (j + 1) = (k + j) + 1 by omega,
        OMA.R_mo_164129_R1_H2_R1.pierceIter4_succ_of_pos a b (k + j) hjp]
    have hs := hwin j (by omega)
    by_contra h0
    have hz : a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b) = 0 := by omega
    rw [hz, Nat.sub_zero] at hs
    have : ((fun y => if y = 0 then 0 else a % y)^[k + j] b) * 2 ≤
        ((fun y => if y = 0 then 0 else a % y)^[k + j] b) * M :=
      Nat.mul_le_mul_left _ hM2
    omega

lemma exists_first_not_eq_d (P : ℕ → Prop) [DecidablePred P] (N : ℕ)
    (h : ∃ j < N, ¬ P j) :
    ∃ j0 < N, ¬ P j0 ∧ ∀ j < j0, P j := by
  induction N with
  | zero => rcases h with ⟨j, hj, _⟩; omega
  | succ N ih =>
    by_cases hpre : ∃ j < N, ¬ P j
    · obtain ⟨j0, hj0, hnp, hall⟩ := ih hpre
      exact ⟨j0, by omega, hnp, hall⟩
    · push Not at hpre
      rcases h with ⟨j, hj, hnp⟩
      have hjN : j = N := by
        by_contra hne
        exact hnp (hpre j (by omega))
      subst hjN
      exact ⟨j, by omega, hnp, hpre⟩

lemma elim_short_plat_fixed_d (a b d m S K W W1 : ℕ)
    (ha : 4 ≤ a) (hd : 1 ≤ d) (_hm : 2 ≤ m) (_hS : 1 ≤ S)
    (hK : 1 ≤ K) (hW1 : 1 ≤ W1) (hW : W1 + 2 * S + 3 ≤ W) :
    let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
    let L := Nat.log 2 a
    ((Finset.range b).filter (fun k =>
      a ^ (m - 1) < (iter k) ^ m ∧ iter k * (K * L ^ 2) < a ∧
        K * L ^ 2 < iter k / Nat.gcd a (iter k) ∧
        (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
        (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)) ∧
        a / (a % iter k) - a / iter k = d ∧
        ¬ (∀ j < 2 * S + 1, a / iter (k + j + 1) - a / iter (k + j) = d))).card ≤
      2 * S * ((Finset.range b).filter (fun k =>
        a ^ (m - 1) < (iter k) ^ m ∧ iter k * (K * L ^ 2) < a ∧
          K * L ^ 2 < iter k / Nat.gcd a (iter k) ∧
          (∀ j < W1, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          (∀ j < W1, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)) ∧
          a / (a % iter k) - a / iter k = d ∧
          a / (a % (a % iter k)) - a / (a % iter k) ≠ d ∧
          (a / iter k) * (iter k - a % iter k) + (a % iter k - a % (a % iter k)) =
            d * (a % iter k) ∧
          d * (a % iter k - a % (a % iter k)) <
            (a / (a % (a % iter k)) - a / (a % iter k)) * (iter k - a % iter k))).card +
      4 * S := by
  dsimp only
  set iter : ℕ → ℕ := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  set L := Nat.log 2 a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this; exact this
  have hKL2 : 2 ≤ K * L := by
    have : 1 * 2 ≤ K * L := Nat.mul_le_mul hK hL2; omega
  let Short := (Finset.range b).filter (fun k =>
    a ^ (m - 1) < (iter k) ^ m ∧ iter k * (K * L ^ 2) < a ∧
      K * L ^ 2 < iter k / Nat.gcd a (iter k) ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)) ∧
      a / (a % iter k) - a / iter k = d ∧
      ¬ (∀ j < 2 * S + 1, a / iter (k + j + 1) - a / iter (k + j) = d))
  let GoodH1 := (Finset.range b).filter (fun k =>
    a ^ (m - 1) < (iter k) ^ m ∧ iter k * (K * L ^ 2) < a ∧
      K * L ^ 2 < iter k / Nat.gcd a (iter k) ∧
      (∀ j < W1, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      (∀ j < W1, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)) ∧
      a / (a % iter k) - a / iter k = d ∧
      a / (a % (a % iter k)) - a / (a % iter k) ≠ d ∧
      (a / iter k) * (iter k - a % iter k) + (a % iter k - a % (a % iter k)) =
        d * (a % iter k) ∧
      d * (a % iter k - a % (a % iter k)) <
        (a / (a % (a % iter k)) - a / (a % iter k)) * (iter k - a % iter k))
  let CrossPow := (Finset.range b).filter (fun k =>
    a ^ (m - 1) < (iter k) ^ m ∧ (iter (k + 1)) ^ m ≤ a ^ (m - 1))
  let CrossU := (Finset.range b).filter (fun k =>
    K * L ^ 2 < iter k / Nat.gcd a (iter k) ∧
      iter (k + 1) / Nat.gcd a (iter (k + 1)) ≤ K * L ^ 2)
  change Short.card ≤ 2 * S * GoodH1.card + 4 * S
  have hsub : Short ⊆ (Finset.range (2 * S)).biUnion (fun j =>
      (GoodH1 ∪ CrossPow ∪ CrossU).image (fun e => e - j)) := by
    intro k hk
    simp only [Short, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨_, hxm, hxKL, huKL, hwin, hgcd, hd0, hnot_all⟩
    have hxk_pos : 0 < iter k := by
      by_contra h0
      have hz : iter k = 0 := by omega
      simp [hz] at huKL
    have hpos_all : ∀ j ≤ W, 0 < iter (k + j) :=
      window_tiny_drop_pos a b k W (K * L) hKL2 hxk_pos hwin
    push Not at hnot_all
    obtain ⟨j0, hj0_lt, hj0_ne, hj0_min⟩ :=
      exists_first_not_eq_d (fun j => a / iter (k + j + 1) - a / iter (k + j) = d) (2 * S + 1)
        hnot_all
    have hj0_pos : 1 ≤ j0 := by
      by_contra h0
      have hz : j0 = 0 := by omega
      subst hz
      have hs1 : iter (k + 1) = a % iter k :=
        OMA.R_mo_164129_R1_H2_R1.pierceIter4_succ_of_pos a b k hxk_pos
      simp only [Nat.add_zero] at hj0_ne
      rw [hs1] at hj0_ne
      exact hj0_ne hd0
    set t := j0 - 1
    have ht_lt : t < 2 * S := by omega
    set e := k + t
    have he_pos : 0 < iter e := hpos_all t (by omega)
    have he1_pos : 0 < iter (e + 1) := hpos_all (t + 1) (by omega)
    have he2_pos : 0 < iter (e + 2) := hpos_all (t + 2) (by omega)
    have he_lt_b : e < b := by
      have hle : iter e + e ≤ b := OMA.R_mo_164129_R1_H2_R1.pierceIter4_add_le_b a b e he_pos
      omega
    have hstep_e1 : iter (e + 1) = a % iter e :=
      OMA.R_mo_164129_R1_H2_R1.pierceIter4_succ_of_pos a b e he_pos
    have hstep_e2 : iter (e + 2) = a % (a % iter e) := by
      have h1 : iter (e + 2) = a % iter (e + 1) := by
        dsimp only [iter]
        rw [show e + 2 = (e + 1) + 1 by omega]
        exact OMA.R_mo_164129_R1_H2_R1.pierceIter4_succ_of_pos a b (e + 1) he1_pos
      rw [h1, hstep_e1]
    by_cases hpow_e : a ^ (m - 1) < (iter e) ^ m
    · by_cases hu_e : K * L ^ 2 < iter e / Nat.gcd a (iter e)
      · rw [Finset.mem_biUnion]
        refine ⟨t, Finset.mem_range.mpr ht_lt, Finset.mem_image.mpr ⟨e, ?_, by omega⟩⟩
        refine Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he_lt_b, hpow_e, ?_, hu_e, ?_, ?_, ?_, ?_, ?_, ?_⟩))
        · have hle : iter e ≤ iter k :=
            OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b k e (by omega)
          exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hxKL
        · intro j hj
          have h := hwin (t + j) (by omega)
          simpa [e, Nat.add_assoc] using h
        · intro j hj
          have h1 := hgcd (t + j) (by omega)
          have h2 := hgcd t (by omega)
          simpa [e, Nat.add_assoc] using h1.trans h2.symm
        · have h := hj0_min t (by omega)
          rw [show k + t + 1 = e + 1 by omega, hstep_e1] at h
          exact h
        · have h := hj0_ne
          rw [show k + j0 = e + 1 by omega, show e + 1 + 1 = e + 2 by omega, hstep_e1, hstep_e2] at h
          exact h
        · have hd_e : a / (a % iter e) - a / iter e = d := by
            have h := hj0_min t (by omega)
            rw [show k + t + 1 = e + 1 by omega, hstep_e1] at h
            exact h
          rw [← hd_e]
          exact pierce_two_step_nat a (iter e) he_pos (by rwa [← hstep_e1])
        · have hd_e : a / (a % iter e) - a / iter e = d := by
            have h := hj0_min t (by omega)
            rw [show k + t + 1 = e + 1 by omega, hstep_e1] at h
            exact h
          have hqe_pos : 0 < a / iter e := by
            have hle : iter e ≤ iter k :=
              OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b k e (by omega)
            have h1 : iter e * (K * L ^ 2) < a := lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hxKL
            have hKLsq : 1 ≤ K * L ^ 2 := by
              have : 1 * 4 ≤ K * L ^ 2 := Nat.mul_le_mul hK (by nlinarith only [hL2])
              omega
            have hlt : iter e ≤ a := le_trans (Nat.le_mul_of_pos_right _ hKLsq) (le_of_lt h1)
            exact Nat.div_pos hlt he_pos
          rw [← hd_e]
          exact pierce_drop_ratio_strict_dec a (iter e) he_pos
            (by rwa [← hstep_e1]) (by rwa [← hstep_e2]) hqe_pos
      · push Not at hu_e
        have hex_cross : ∃ r < t, K * L ^ 2 < iter (k + r) / Nat.gcd a (iter (k + r)) ∧
            iter (k + r + 1) / Nat.gcd a (iter (k + r + 1)) ≤ K * L ^ 2 := by
          obtain ⟨j1, hj1_lt, hj1_le, hj1_min⟩ :=
            exists_first_not_eq_d (fun j => K * L ^ 2 < iter (k + j) / Nat.gcd a (iter (k + j)))
              (t + 1) ⟨t, by omega, by simpa [e] using Nat.not_lt.mpr hu_e⟩
          have hj1_pos : 1 ≤ j1 := by
            by_contra h0
            have hz : j1 = 0 := by omega
            subst hz; simp at hj1_le; omega
          refine ⟨j1 - 1, by omega, hj1_min (j1 - 1) (by omega), ?_⟩
          rw [show k + (j1 - 1) + 1 = k + j1 by omega]
          exact Nat.not_lt.mp hj1_le
        obtain ⟨r, hrt, hr_gt, hr_le⟩ := hex_cross
        have hkr_pos : 0 < iter (k + r) := hpos_all r (by omega)
        have hkr_lt_b : k + r < b := by
          have hle : iter (k + r) + (k + r) ≤ b :=
            OMA.R_mo_164129_R1_H2_R1.pierceIter4_add_le_b a b (k + r) hkr_pos
          omega
        rw [Finset.mem_biUnion]
        refine ⟨r, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨k + r, ?_, by omega⟩⟩
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkr_lt_b, hr_gt, hr_le⟩)
    · push Not at hpow_e
      have hex_cross : ∃ r < t, a ^ (m - 1) < (iter (k + r)) ^ m ∧
          (iter (k + r + 1)) ^ m ≤ a ^ (m - 1) := by
        obtain ⟨j1, hj1_lt, hj1_le, hj1_min⟩ :=
          exists_first_not_eq_d (fun j => a ^ (m - 1) < (iter (k + j)) ^ m)
            (t + 1) ⟨t, by omega, by simpa [e] using Nat.not_lt.mpr hpow_e⟩
        have hj1_pos : 1 ≤ j1 := by
          by_contra h0
          have hz : j1 = 0 := by omega
          subst hz; simp at hj1_le; omega
        refine ⟨j1 - 1, by omega, hj1_min (j1 - 1) (by omega), ?_⟩
        rw [show k + (j1 - 1) + 1 = k + j1 by omega]
        exact Nat.not_lt.mp hj1_le
      obtain ⟨r, hrt, hr_gt, hr_le⟩ := hex_cross
      have hkr_pos : 0 < iter (k + r) := hpos_all r (by omega)
      have hkr_lt_b : k + r < b := by
        have hle : iter (k + r) + (k + r) ≤ b :=
          OMA.R_mo_164129_R1_H2_R1.pierceIter4_add_le_b a b (k + r) hkr_pos
        omega
      rw [Finset.mem_biUnion]
      refine ⟨r, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨k + r, ?_, by omega⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkr_lt_b, hr_gt, hr_le⟩))
  have hcp_le : CrossPow.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro i hi j hj
    simp only [CrossPow, Finset.mem_filter, Finset.mem_range] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hle := OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b (i + 1) j (by omega)
      have hpow : (iter j) ^ m ≤ (iter (i + 1)) ^ m := Nat.pow_le_pow_left hle m
      omega
    · have hle := OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b (j + 1) i (by omega)
      have hpow : (iter i) ^ m ≤ (iter (j + 1)) ^ m := Nat.pow_le_pow_left hle m
      omega
  have hcu_le : CrossU.card ≤ 1 := card_cross_reduced_le_one a b (K * L ^ 2)
  have hunion_le : (GoodH1 ∪ CrossPow ∪ CrossU).card ≤ GoodH1.card + 2 := by
    have h1 := Finset.card_union_le (GoodH1 ∪ CrossPow) CrossU
    have h2 := Finset.card_union_le GoodH1 CrossPow
    omega
  calc Short.card
      ≤ ((Finset.range (2 * S)).biUnion (fun j =>
          (GoodH1 ∪ CrossPow ∪ CrossU).image (fun e => e - j))).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range (2 * S),
          ((GoodH1 ∪ CrossPow ∪ CrossU).image (fun e => e - j)).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range (2 * S), (GoodH1 ∪ CrossPow ∪ CrossU).card :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = 2 * S * (GoodH1 ∪ CrossPow ∪ CrossU).card := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ 2 * S * (GoodH1.card + 2) := Nat.mul_le_mul_left (2 * S) hunion_le
    _ = 2 * S * GoodH1.card + 4 * S := by ring

lemma top_sliver_mono_m (a x m1 m2 : ℕ) (ha : 1 ≤ a) (_hx : 0 < x)
    (hm1 : 2 ≤ m1) (h12 : m1 ≤ m2) (h : a ^ (m2 - 1) < x ^ m2) :
    a ^ (m1 - 1) < x ^ m1 := by
  by_contra hle
  push Not at hle
  have hstep2 : (x ^ m1) ^ m2 ≤ (a ^ (m1 - 1)) ^ m2 := Nat.pow_le_pow_left hle m2
  have hstep3 : (a ^ (m2 - 1)) ^ m1 < (x ^ m2) ^ m1 := Nat.pow_lt_pow_left h (by omega)
  simp only [← pow_mul] at hstep2 hstep3
  have hexp1 : m1 * m2 = m2 * m1 := by ring
  have hexp2 : (m1 - 1) * m2 ≤ (m2 - 1) * m1 := by
    zify [show 1 ≤ m1 by omega, show 1 ≤ m2 by omega]
    nlinarith only [h12]
  have hmono : a ^ ((m1 - 1) * m2) ≤ a ^ ((m2 - 1) * m1) := Nat.pow_le_pow_right ha hexp2
  rw [hexp1] at hstep2
  omega

theorem main : H1 → H2 → OMA.R_mo_164129_R1_H2_R1.H1 := by
  intro hH1 hH2 D hD
  have hind : ∀ n : ℕ, ∃ m : ℕ, 2 ≤ m ∧ ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ W0 : ℕ, 1 ≤ W0 ∧ ∃ C : ℕ,
      ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
        ∀ K W : ℕ, K0 ≤ K → W0 ≤ W →
          ((Finset.range b).filter (fun k =>
            let iter := fun j => (fun y => if y = 0 then 0 else a % y)^[j] b
            let x := iter k
            let L := Nat.log 2 a
            a ^ (m - 1) < x ^ m ∧ x * (K * L ^ 2) < a ∧
              K * L ^ 2 < x / Nat.gcd a x ∧
              (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
              (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a x) ∧
              1 ≤ a / (a % x) - a / x ∧ a / (a % x) - a / x ≤ n)).card ≤
            C * (Nat.log 2 a) ^ 2 := by
    intro n
    induction n with
    | zero =>
      refine ⟨2, le_rfl, 1, le_rfl, 1, le_rfl, 0, ?_⟩
      intro a b _ _ _ K W _ _
      have hempty : ((Finset.range b).filter (fun k =>
          let iter := fun j => (fun y => if y = 0 then 0 else a % y)^[j] b
          let x := iter k
          let L := Nat.log 2 a
          a ^ (2 - 1) < x ^ 2 ∧ x * (K * L ^ 2) < a ∧
            K * L ^ 2 < x / Nat.gcd a x ∧
            (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
            (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a x) ∧
            1 ≤ a / (a % x) - a / x ∧ a / (a % x) - a / x ≤ 0)) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨_, _, _, _, _, _, h1, h0⟩
        omega
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    | succ n ih =>
      obtain ⟨m_p, hm_p, K_p, hK_p, W_p, hW_p, C_p, hC_p⟩ := ih
      obtain ⟨m1, hm1, K1, hK1, W1, hW1, C1, hC1⟩ := hH1 (n + 1) (by omega)
      obtain ⟨m2, hm2, S2, hS2, K2, hK2, W2, hW2, C2, hC2⟩ := hH2 (n + 1) (by omega)
      set m := max m_p (max m1 m2)
      set K0 := max K_p (max K1 K2)
      set W0 := max W_p (max (W1 + 2 * S2 + 3) (max W2 (2 * S2 + 3)))
      have hm_ge2 : 2 ≤ m := le_trans hm_p (le_max_left _ _)
      have hK0_ge1 : 1 ≤ K0 := le_trans hK_p (le_max_left _ _)
      have hW0_ge1 : 1 ≤ W0 := le_trans hW_p (le_max_left _ _)
      refine ⟨m, hm_ge2, K0, hK0_ge1, W0, hW0_ge1, C_p + 2 * S2 * C1 + C2 + 4 * S2, ?_⟩
      intro a b ha hb1 hba K W hKK0 hWW0
      set iter : ℕ → ℕ := fun j => (fun y => if y = 0 then 0 else a % y)^[j] b
      set L := Nat.log 2 a
      have hL2 : 2 ≤ L := by
        have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
        rw [Nat.log_pow (by decide : 1 < 2) 2] at this; exact this
      have hLsq1 : 1 ≤ L ^ 2 := by nlinarith only [hL2]
      have hKL2 : 2 ≤ K * L := by
        have : 1 * 2 ≤ K * L := Nat.mul_le_mul (le_trans hK0_ge1 hKK0) hL2; omega
      have hK_ge_p : K_p ≤ K := le_trans (le_max_left _ _) hKK0
      have hW_ge_p : W_p ≤ W := le_trans (le_max_left _ _) hWW0
      have hK_ge1 : K1 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hKK0
      have hK_ge2 : K2 ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hKK0
      have hW_ge_S : W1 + 2 * S2 + 3 ≤ W :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hWW0
      have hW_ge2 : W2 ≤ W :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hWW0
      have hW_ge_2S : 2 * S2 + 3 ≤ W :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hWW0
      let Cur := (Finset.range b).filter (fun k =>
        a ^ (m - 1) < (iter k) ^ m ∧ iter k * (K * L ^ 2) < a ∧
          K * L ^ 2 < iter k / Nat.gcd a (iter k) ∧
          (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)) ∧
          1 ≤ a / (a % iter k) - a / iter k ∧ a / (a % iter k) - a / iter k ≤ n + 1)
      let Prev := (Finset.range b).filter (fun k =>
        a ^ (m_p - 1) < (iter k) ^ m_p ∧ iter k * (K * L ^ 2) < a ∧
          K * L ^ 2 < iter k / Nat.gcd a (iter k) ∧
          (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)) ∧
          1 ≤ a / (a % iter k) - a / iter k ∧ a / (a % iter k) - a / iter k ≤ n)
      let GoodH1 := (Finset.range b).filter (fun k =>
        a ^ (m - 1) < (iter k) ^ m ∧ iter k * (K * L ^ 2) < a ∧
          K * L ^ 2 < iter k / Nat.gcd a (iter k) ∧
          (∀ j < W1, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          (∀ j < W1, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)) ∧
          a / (a % iter k) - a / iter k = n + 1 ∧
          a / (a % (a % iter k)) - a / (a % iter k) ≠ n + 1 ∧
          (a / iter k) * (iter k - a % iter k) + (a % iter k - a % (a % iter k)) =
            (n + 1) * (a % iter k) ∧
          (n + 1) * (a % iter k - a % (a % iter k)) <
            (a / (a % (a % iter k)) - a / (a % iter k)) * (iter k - a % iter k))
      let GoodH2 := (Finset.range b).filter (fun k =>
        a ^ (m - 1) < (iter k) ^ m ∧ iter k * (K * L ^ 2) < a ∧
          K * L ^ 2 < iter k / Nat.gcd a (iter k) ∧
          (∀ j < W2, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          (∀ j < W2, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)) ∧
          (∀ j < 2 * S2 + 1, a / iter (k + j + 1) - a / iter (k + j) = n + 1) ∧
          Nat.gcd a (iter k) * (a / iter k) ^ (S2 + 2) <
            Nat.factorial (S2 + 1) * (n + 1) ^ (S2 + 1) * a ∧
          2 ^ S2 * Nat.gcd a (iter k) ≤ iter k - a % iter k ∧
          a % iter k - a % (a % iter k) < iter k - a % iter k)
      let ShortPlat := (Finset.range b).filter (fun k =>
        a ^ (m - 1) < (iter k) ^ m ∧ iter k * (K * L ^ 2) < a ∧
          K * L ^ 2 < iter k / Nat.gcd a (iter k) ∧
          (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)) ∧
          a / (a % iter k) - a / iter k = n + 1 ∧
          ¬ (∀ j < 2 * S2 + 1, a / iter (k + j + 1) - a / iter (k + j) = n + 1))
      change Cur.card ≤ (C_p + 2 * S2 * C1 + C2 + 4 * S2) * L ^ 2
      have hPrev_le : Prev.card ≤ C_p * L ^ 2 := hC_p a b ha hb1 hba K W hK_ge_p hW_ge_p
      have hGoodH1_le : GoodH1.card ≤ C1 * L ^ 2 := by
        refine le_trans (Finset.card_le_card ?_) (hC1 a b ha hb1 hba)
        intro k hk
        simp only [GoodH1, Finset.mem_filter, Finset.mem_range] at hk
        rcases hk with ⟨hkb, hxm, hxKL, huKL, hwin, hgcd, hd, hne, hid, hrat⟩
        have hxk_pos : 0 < iter k := by
          by_contra h0
          have hz : iter k = 0 := by omega
          simp [hz] at huKL
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, ?_, ?_, ?_, ?_, hgcd, hd, hne, hid, hrat⟩
        · exact top_sliver_mono_m a (iter k) m1 m (by omega) hxk_pos hm1
            (le_trans (le_max_left m1 m2) (le_max_right _ _)) hxm
        · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK_ge1)) hxKL
        · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hK_ge1) huKL
        · intro j hjW1
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L hK_ge1)) (hwin j hjW1)
      have hGoodH2_le : GoodH2.card ≤ C2 * L ^ 2 := by
        refine le_trans (Finset.card_le_card ?_) (hC2 a b ha hb1 hba)
        intro k hk
        simp only [GoodH2, Finset.mem_filter, Finset.mem_range] at hk
        rcases hk with ⟨hkb, hxm, hxKL, huKL, hwin, hgcd, hall, hqpow, h2s, hdec⟩
        have hxk_pos : 0 < iter k := by
          by_contra h0
          have hz : iter k = 0 := by omega
          simp [hz] at huKL
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, ?_, ?_, ?_, ?_, hgcd, hall, hqpow, h2s, hdec⟩
        · exact top_sliver_mono_m a (iter k) m2 m (by omega) hxk_pos hm2
            (le_trans (le_max_right m1 m2) (le_max_right _ _)) hxm
        · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK_ge2)) hxKL
        · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hK_ge2) huKL
        · intro j hjW2
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L hK_ge2)) (hwin j hjW2)
      have hShort_le : ShortPlat.card ≤ 2 * S2 * C1 * L ^ 2 + 4 * S2 * L ^ 2 := by
        have h1 := elim_short_plat_fixed_d a b (n + 1) m S2 K W W1 ha (by omega) hm_ge2 hS2
          (le_trans hK0_ge1 hKK0) hW1 hW_ge_S
        have h2 : 2 * S2 * GoodH1.card ≤ 2 * S2 * (C1 * L ^ 2) := Nat.mul_le_mul_left _ hGoodH1_le
        have h3 : 4 * S2 ≤ 4 * S2 * L ^ 2 := Nat.le_mul_of_pos_right _ hLsq1
        have hrew : 2 * S2 * (C1 * L ^ 2) = 2 * S2 * C1 * L ^ 2 := by ring
        calc ShortPlat.card
            ≤ 2 * S2 * GoodH1.card + 4 * S2 := h1
          _ ≤ 2 * S2 * (C1 * L ^ 2) + 4 * S2 * L ^ 2 := Nat.add_le_add h2 h3
          _ = 2 * S2 * C1 * L ^ 2 + 4 * S2 * L ^ 2 := by rw [hrew]
      have hcover : Cur ⊆ Prev ∪ GoodH2 ∪ ShortPlat := by
        intro k hk
        simp only [Cur, Finset.mem_filter, Finset.mem_range] at hk
        rcases hk with ⟨hkb, hxm, hxKL, huKL, hwin, hgcd, hd1, hd_le⟩
        have hxk_pos : 0 < iter k := by
          by_contra h0
          have hz : iter k = 0 := by omega
          simp [hz] at huKL
        by_cases hle_n : a / (a % iter k) - a / iter k ≤ n
        · refine Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, ?_, hxKL, huKL, hwin, hgcd, hd1, hle_n⟩))
          exact top_sliver_mono_m a (iter k) m_p m (by omega) hxk_pos hm_p (le_max_left _ _) hxm
        · have hd_eq : a / (a % iter k) - a / iter k = n + 1 := by omega
          by_cases hall : ∀ j < 2 * S2 + 1, a / iter (k + j + 1) - a / iter (k + j) = n + 1
          · have hpos_all : ∀ j ≤ 2 * S2 + 1, 0 < iter (k + j) := fun j hj =>
              window_tiny_drop_pos a b k W (K * L) hKL2 hxk_pos hwin j (by omega)
            have hq0_pos : 0 < a / iter k := by
              have hKLsq : 1 ≤ K * L ^ 2 := by
                have : 1 * 4 ≤ K * L ^ 2 := Nat.mul_le_mul (le_trans hK0_ge1 hKK0) (by nlinarith only [hL2])
                omega
              exact Nat.div_pos (le_trans (Nat.le_mul_of_pos_right _ hKLsq) (le_of_lt hxKL)) hxk_pos
            have hpos_x : ∀ j ≤ 2 * S2 + 1, 0 < ((fun y => if y = 0 then 0 else a % y)^[j] (iter k)) := by
              intro j hj
              rw [← OMA.R_mo_164129_R1_H2_R1.pierceIter4_add a b k j]
              exact hpos_all j hj
            have hd_x : ∀ j < 2 * S2 + 1,
                a / ((fun y => if y = 0 then 0 else a % y)^[j + 1] (iter k)) -
                  a / ((fun y => if y = 0 then 0 else a % y)^[j] (iter k)) = n + 1 := by
              intro j hj
              rw [← OMA.R_mo_164129_R1_H2_R1.pierceIter4_add a b k (j + 1),
                  ← OMA.R_mo_164129_R1_H2_R1.pierceIter4_add a b k j,
                  show k + (j + 1) = k + j + 1 by omega]
              exact hall j hj
            have hcj := pierce_scale_const_jump a (iter k) (n + 1) S2 hS2 (by omega) hxk_pos hq0_pos hpos_x hd_x
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxm, hxKL, huKL,
                fun j hj => hwin j (by omega), fun j hj => hgcd j (by omega),
                hall, hcj.1, hcj.2.1, hcj.2.2⟩))
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxm, hxKL, huKL, hwin, hgcd, hd_eq, hall⟩)
      have htot := Finset.card_le_card hcover
      have hu1 := Finset.card_union_le (Prev ∪ GoodH2) ShortPlat
      have hu2 := Finset.card_union_le Prev GoodH2
      have hrew : (C_p + 2 * S2 * C1 + C2 + 4 * S2) * L ^ 2 =
          C_p * L ^ 2 + C2 * L ^ 2 + (2 * S2 * C1 * L ^ 2 + 4 * S2 * L ^ 2) := by ring
      omega
  obtain ⟨m, hm2, K, hK1, W, hW1, C_tot, hC_tot⟩ := hind D
  refine ⟨m, hm2, K, hK1, W, hW1, C_tot + K + W, ?_⟩
  intro a b ha hb1 hba
  set iter : ℕ → ℕ := fun j => (fun y => if y = 0 then 0 else a % y)^[j] b
  set L := Nat.log 2 a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this; exact this
  have hKL2 : 2 ≤ K * L := by
    have : 1 * 2 ≤ K * L := Nat.mul_le_mul hK1 hL2; omega
  let Target := (Finset.range b).filter (fun k =>
    a ^ (m - 1) < (iter k) ^ m ∧ iter k * (K * L ^ 2) < a ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      a / (a % iter k) - a / iter k ≤ D)
  let Main := (Finset.range b).filter (fun k =>
    a ^ (m - 1) < (iter k) ^ m ∧ iter k * (K * L ^ 2) < a ∧
      K * L ^ 2 < iter k / Nat.gcd a (iter k) ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)) ∧
      1 ≤ a / (a % iter k) - a / iter k ∧ a / (a % iter k) - a / iter k ≤ D)
  let BadLowU := (Finset.range b).filter (fun k =>
    0 < iter k ∧ iter k / Nat.gcd a (iter k) ≤ K * L ^ 2)
  let BadGcd := (Finset.range b).filter (fun k =>
    0 < iter (k + W) ∧ ¬ (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)))
  change Target.card ≤ (C_tot + K + W) * L ^ 2
  have hMain_le : Main.card ≤ C_tot * L ^ 2 := hC_tot a b ha hb1 hba K W (le_refl K) (le_refl W)
  have hBadLowU_le : BadLowU.card ≤ K * L ^ 2 := card_reduced_le_bound a b (K * L ^ 2)
  have hBadGcd_le : BadGcd.card ≤ W * L ^ 2 := by
    have h1 := card_bad_gcd_W_le a b W ha hba
    have hL_le : L ≤ L ^ 2 := by nlinarith only [hL2]
    exact le_trans h1 (Nat.mul_le_mul_left W hL_le)
  have hcover : Target ⊆ Main ∪ BadLowU ∪ BadGcd := by
    intro k hk
    simp only [Target, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkb, hxm, hxKL, hwin, hdD⟩
    have hxk_pos : 0 < iter k := by
      by_contra h0
      have hz : iter k = 0 := by omega
      have hpow0 : (iter k) ^ m = 0 := by rw [hz, zero_pow (by omega)]
      omega
    have hpos_W : ∀ j ≤ W, 0 < iter (k + j) :=
      window_tiny_drop_pos a b k W (K * L) hKL2 hxk_pos hwin
    have hx1_pos : 0 < a % iter k := by
      have h1 := hpos_W 1 (by omega)
      have hstep1 : iter (k + 1) = a % iter k :=
        OMA.R_mo_164129_R1_H2_R1.pierceIter4_succ_of_pos a b k hxk_pos
      rwa [hstep1] at h1
    have hd1 : 1 ≤ a / (a % iter k) - a / iter k := by
      have := OMA.R_mo_164129_R1_H2_R1.pierce_q_strict_inc a (iter k) hxk_pos hx1_pos
      omega
    by_cases hu : iter k / Nat.gcd a (iter k) ≤ K * L ^ 2
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxk_pos, hu⟩))
    · push Not at hu
      by_cases hgcd : ∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxm, hxKL, hu, hwin, hgcd, hd1, hdD⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hpos_W W (le_refl W), hgcd⟩)
  have htot := Finset.card_le_card hcover
  have hu1 := Finset.card_union_le (Main ∪ BadLowU) BadGcd
  have hu2 := Finset.card_union_le Main BadLowU
  have hrew : (C_tot + K + W) * L ^ 2 = C_tot * L ^ 2 + K * L ^ 2 + W * L ^ 2 := by ring
  omega

end OMA.R_mo_164129_R1_H2_R1_H1_R1
