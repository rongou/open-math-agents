import OMAReductions.R_mo_164129_R1_H2_R1

-- Reduction mo-164129.R1.H2.R1.H2.R1 of step mo-164129.R1.H2.R1.H2
-- Credit: @MatthewTomas
-- Unconditionally proves five structural theorems on the changing-jump high-half leaf:
--   1. Strict Reduced-State Monotonicity (u_k = x_k / gcd(a, x_k) > K * L^2, card <= K * L^2)
--      AND Constant-GCD Window Collapse (gcd(a, x_k) changes at most L = log_2 a times in the
--      entire orbit, eliminating non-constant-GCD W-windows in <= W * L steps).
--   2. Exact Universal Jump Ceiling (d_k * (K * L) < 2 * (a / x_k)) and Universal Strict
--      Drop-to-Jump Ratio Monotonicity (d_k * h_(k+1) < d_(k+1) * h_k along every Pierce orbit).
--   3. Exact Pierce Scaling by g = gcd(a, x_k) lifting the Grand Unified Arbitrary-Order
--      Hankel-Stieltjes Theorem to the GCD-sharpened bound:
--          gcd(a, x_k) * (a / x_k)^r < (2*r)^(r*(r+1)/2) * D_max^(r*(r-1)/2) * a.
--   4. Maximal Constant-Jump Plateau-Skipping Injection ([s, e] |-> e): jumps cleanly over
--      arbitrary-length constant-jump plateaus via pairwise-disjoint maximal runs, enforcing
--      the GCD-sharpened Hankel-Stieltjes bound simultaneously for ALL 2 <= r < R globally on
--      (sqrt(a), a / (K * L^2)) (eliminating even the top-sliver vacuum at every fixed R).
--   5. Clean geometric split at the Chase-Pandey-Davies crossover x = a^(3/5):
--      H1: critical corridor (sqrt(a), a^(3/5)]
--      H2: upper regime (a^(3/5), a / (K * L^2))

namespace OMA.R_mo_164129_R1_H2_R1_H2_R1

/-- Critical Chase-Pandey-Davies corridor (sqrt(a), a^(3/5)] changing-jump steps with reduced
    state x / gcd(a, x) > K * L^2, W-step tiny-drop and constant-GCD windows, universal jump
    ceiling d * (K * L) < 2 * (a / x), strict drop-to-jump ratio monotonicity, and simultaneous
    GCD-sharpened Hankel-Stieltjes lower bounds for ALL 2 <= r < R. -/
def H1 : Prop :=
  ∃ R : ℕ, 4 ≤ R ∧ ∃ D : ℕ, 1 ≤ D ∧ ∃ K : ℕ, 1 ≤ K ∧ ∃ W : ℕ, 1 ≤ W ∧ ∃ C : ℕ,
    ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
      ((Finset.range b).filter (fun k =>
        let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
        let x := iter k
        let L := Nat.log 2 a
        let d := a / (a % x) - a / x
        let d_next := a / (a % (a % x)) - a / (a % x)
        a < x ^ 2 ∧ x ^ 5 ≤ a ^ 3 ∧ x * (K * L ^ 2) < a ∧
          K * L ^ 2 < x / Nat.gcd a x ∧
          (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a x) ∧
          D < d ∧ d_next ≠ d ∧
          d * (K * L) < 2 * (a / x) ∧
          d * (a % x - a % (a % x)) < d_next * (x - a % x) ∧
          (∀ r < R, 2 ≤ r →
            Nat.gcd a x * (a / x) ^ r <
              4 ^ r * (2 * r) ^ (r * (r + 1) / 2) * d ^ (r * (r - 1) / 2) * a))).card ≤
      C * (Nat.log 2 a) ^ 2

/-- Upper regime (a^(3/5), a / (K * L^2)) changing-jump steps with reduced state
    x / gcd(a, x) > K * L^2, W-step tiny-drop and constant-GCD windows, universal jump ceiling
    d * (K * L) < 2 * (a / x), strict drop-to-jump ratio monotonicity, and simultaneous
    GCD-sharpened Hankel-Stieltjes lower bounds for ALL 2 <= r < R globally. -/
def H2 : Prop :=
  ∃ R : ℕ, 4 ≤ R ∧ ∃ D : ℕ, 1 ≤ D ∧ ∃ K : ℕ, 1 ≤ K ∧ ∃ W : ℕ, 1 ≤ W ∧ ∃ C : ℕ,
    ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
      ((Finset.range b).filter (fun k =>
        let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
        let x := iter k
        let L := Nat.log 2 a
        let d := a / (a % x) - a / x
        let d_next := a / (a % (a % x)) - a / (a % x)
        a ^ 3 < x ^ 5 ∧ x * (K * L ^ 2) < a ∧
          K * L ^ 2 < x / Nat.gcd a x ∧
          (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a x) ∧
          D < d ∧ d_next ≠ d ∧
          d * (K * L) < 2 * (a / x) ∧
          d * (a % x - a % (a % x)) < d_next * (x - a % x) ∧
          (∀ r < R, 2 ≤ r →
            Nat.gcd a x * (a / x) ^ r <
              4 ^ r * (2 * r) ^ (r * (r + 1) / 2) * d ^ (r * (r - 1) / 2) * a))).card ≤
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
      lt_of_lt_of_le hpos
        (OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b (i + t) (i + t + 1) (by omega))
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

lemma card_disjoint_doubling_le (S : Finset ℕ) (lo hi : ℕ → ℕ) (a : ℕ)
    (h1 : ∀ e ∈ S, 1 ≤ lo e ∧ 2 * lo e ≤ hi e ∧ hi e < a)
    (hsep : ∀ e1 ∈ S, ∀ e2 ∈ S, e1 < e2 → hi e1 ≤ lo e2) :
    S.card ≤ Nat.log 2 a := by
  have hind : ∀ n (T : Finset ℕ), T.card = n →
      (∀ e ∈ T, 1 ≤ lo e ∧ 2 * lo e ≤ hi e) →
      (∀ e1 ∈ T, ∀ e2 ∈ T, e1 < e2 → hi e1 ≤ lo e2) →
      ∀ hne : T.Nonempty, 2 ^ n ≤ hi (T.max' hne) := by
    intro n
    induction n with
    | zero =>
      intro T hcard _ _ hne
      exfalso
      have := Finset.card_pos.mpr hne
      omega
    | succ n ih =>
      intro T hcard hlo hTsep hne
      set m := T.max' hne
      have hm_mem : m ∈ T := Finset.max'_mem T hne
      let T' := T.erase m
      have hT'_card : T'.card = n := by rw [Finset.card_erase_of_mem hm_mem]; omega
      by_cases hne' : T'.Nonempty
      · set m' := T'.max' hne'
        have hm'_mem : m' ∈ T' := Finset.max'_mem T' hne'
        have hm'_in : m' ∈ T := Finset.mem_of_mem_erase hm'_mem
        have hm'_ne : m' ≠ m := Finset.ne_of_mem_erase hm'_mem
        have hm'_le : m' ≤ m := Finset.le_max' T m' hm'_in
        have hm'_lt : m' < m := lt_of_le_of_ne hm'_le hm'_ne
        have hih := ih T' hT'_card
          (fun e he => hlo e (Finset.mem_of_mem_erase he))
          (fun e1 he1 e2 he2 hlt => hTsep e1 (Finset.mem_of_mem_erase he1) e2 (Finset.mem_of_mem_erase he2) hlt)
          hne'
        have hgap : hi m' ≤ lo m := hTsep m' hm'_in m hm_mem hm'_lt
        have hm_dbl : 2 * lo m ≤ hi m := (hlo m hm_mem).2
        rw [pow_succ']
        calc 2 * 2 ^ n ≤ 2 * hi m' := Nat.mul_le_mul_left 2 hih
          _ ≤ 2 * lo m := Nat.mul_le_mul_left 2 hgap
          _ ≤ hi m := hm_dbl
      · have hT'_empty : T' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne'
        have hn0 : n = 0 := by rw [hT'_empty, Finset.card_empty] at hT'_card; omega
        subst hn0
        have hm_lo := hlo m hm_mem
        omega
  by_cases hne : S.Nonempty
  · have hpow := hind S.card S rfl
      (fun e he => ⟨(h1 e he).1, (h1 e he).2.1⟩) hsep hne
    have hlt_a : hi (S.max' hne) < a := (h1 (S.max' hne) (Finset.max'_mem S hne)).2.2
    have ha_lt : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
    have hpow_lt : 2 ^ S.card < 2 ^ (Nat.log 2 a + 1) := lt_of_le_of_lt hpow (lt_trans hlt_a ha_lt)
    have hcard_lt : S.card < Nat.log 2 a + 1 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

lemma card_gcd_change_le (a b : ℕ) (hba : b < a) :
    ((Finset.range b).filter (fun k =>
      0 < ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) ∧
        Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) ≠
          Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k + 1] b))).card ≤
      Nat.log 2 a := by
  set iter : ℕ → ℕ := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  let S := (Finset.range b).filter (fun k =>
    0 < iter (k + 1) ∧ Nat.gcd a (iter k) ≠ Nat.gcd a (iter (k + 1)))
  change S.card ≤ Nat.log 2 a
  refine card_disjoint_doubling_le S
    (fun k => Nat.gcd a (iter k)) (fun k => Nat.gcd a (iter (k + 1))) a ?_ ?_
  · intro k hk
    simp only [S, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨_, hk1_pos, hg_ne⟩
    have hk_pos : 0 < iter k :=
      lt_of_lt_of_le hk1_pos (OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b k (k + 1) (by omega))
    have hg0_pos : 0 < Nat.gcd a (iter k) := Nat.gcd_pos_of_pos_right a hk_pos
    have hg1_pos : 0 < Nat.gcd a (iter (k + 1)) := Nat.gcd_pos_of_pos_right a hk1_pos
    have hdvd : Nat.gcd a (iter k) ∣ Nat.gcd a (iter (k + 1)) := pierce_gcd_dvd_next a b k hk_pos
    obtain ⟨q, hq⟩ := hdvd
    have hq2 : 2 ≤ q := by
      by_contra hlt2
      have hq01 : q = 0 ∨ q = 1 := by omega
      rcases hq01 with rfl | rfl
      · simp at hq; omega
      · simp at hq; exact hg_ne hq.symm
    have hdbl : 2 * Nat.gcd a (iter k) ≤ Nat.gcd a (iter (k + 1)) := by
      rw [hq, Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ hq2
    have hlt_a : Nat.gcd a (iter (k + 1)) < a := by
      have h1 : Nat.gcd a (iter (k + 1)) ≤ iter (k + 1) :=
        Nat.le_of_dvd hk1_pos (Nat.gcd_dvd_right a _)
      have h2 : iter (k + 1) ≤ b := by
        simpa [iter] using OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b 0 (k + 1) (by omega)
      omega
    exact ⟨hg0_pos, hdbl, hlt_a⟩
  · intro e1 he1 e2 he2 hlt
    simp only [S, Finset.mem_filter, Finset.mem_range] at he1 he2
    have he2_pos : 0 < iter e2 :=
      lt_of_lt_of_le he2.2.1 (OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b e2 (e2 + 1) (by omega))
    have hdvd := pierce_gcd_dvd_of_le a b (e1 + 1) e2 (by omega) he2_pos
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right a he2_pos) hdvd

lemma card_bad_gcd_W_le (a b W : ℕ) (hba : b < a) :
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
    _ ≤ W * Nat.log 2 a := Nat.mul_le_mul_left W (card_gcd_change_le a b hba)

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

lemma pierce_jump_ceiling (a x M : ℕ) (hx : 0 < x) (hx1 : 0 < a % x)
    (hM4 : 4 ≤ M) (hq2 : 2 ≤ a / x)
    (ht0 : (x - a % x) * M < x)
    (ht1 : (a % x - a % (a % x)) * M < a % x) :
    (a / (a % x) - a / x) * M < 2 * (a / x) := by
  set x1 := a % x
  set q0 := a / x
  set d0 := a / x1 - q0
  have hlt1 : x1 < x := Nat.mod_lt a hx
  have h4 : (x - x1) * 4 < x := lt_of_le_of_lt (Nat.mul_le_mul_left _ hM4) ht0
  have h3x : 3 * x < 4 * x1 := by omega
  have e0 : q0 * (x - x1) + (x1 - a % x1) = d0 * x1 := pierce_two_step_nat a x hx hx1
  have hmul : 3 * (d0 * M) * x1 < 3 * (2 * q0) * x1 := by
    have h1 : 3 * (d0 * M) * x1 = 3 * q0 * ((x - x1) * M) + 3 * ((x1 - a % x1) * M) := by
      calc 3 * (d0 * M) * x1 = 3 * M * (d0 * x1) := by ring
        _ = 3 * M * (q0 * (x - x1) + (x1 - a % x1)) := by rw [e0]
        _ = 3 * q0 * ((x - x1) * M) + 3 * ((x1 - a % x1) * M) := by ring
    rw [h1]
    have ha1 : 3 * q0 * ((x - x1) * M) < 3 * q0 * x :=
      Nat.mul_lt_mul_of_pos_left ht0 (by omega)
    have ha2 : 3 * ((x1 - a % x1) * M) < 3 * x1 :=
      Nat.mul_lt_mul_of_pos_left ht1 (by decide)
    have ha3 : 3 * q0 * x < 4 * q0 * x1 := by
      calc 3 * q0 * x = q0 * (3 * x) := by ring
        _ < q0 * (4 * x1) := Nat.mul_lt_mul_of_pos_left h3x (by omega)
        _ = 4 * q0 * x1 := by ring
    have ha4 : 4 * q0 * x1 + 3 * x1 ≤ 6 * q0 * x1 := by
      have : 3 ≤ 2 * q0 := by omega
      have : 3 * x1 ≤ 2 * q0 * x1 := Nat.mul_le_mul_right x1 this
      linarith only [this]
    have ha5 : 6 * q0 * x1 = 3 * (2 * q0) * x1 := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right hmul)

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

lemma pierce_scale_hankel (a x r D : ℕ)
    (hr2 : 2 ≤ r) (hD : 1 ≤ D) (hx : 0 < x) (hq0 : 0 < a / x)
    (hx_pos : ∀ j ≤ 2 * r - 2, 0 < ((fun y => if y = 0 then 0 else a % y)^[j] x))
    (hd_le : ∀ j < 2 * r - 3,
      a / ((fun y => if y = 0 then 0 else a % y)^[j + 1] x) -
        a / ((fun y => if y = 0 then 0 else a % y)^[j] x) ≤ D) :
    Nat.gcd a x * (a / x) ^ r <
      (2 * r) ^ (r * (r + 1) / 2) * D ^ (r * (r - 1) / 2) * a := by
  set g := Nat.gcd a x
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hx
  have hga : g ∣ a := Nat.gcd_dvd_left a x
  have hgx : g ∣ x := Nat.gcd_dvd_right a x
  have hmul_a : g * (a / g) = a := Nat.mul_div_cancel' hga
  have hdiv_eq : ∀ j, j ≤ 2 * r - 2 →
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
  have hx_pos' : ∀ j, j ≤ 2 * r - 2 →
      0 < ((fun y => if y = 0 then 0 else (a / g) % y)^[j] (x / g)) := by
    intro j hj
    have hs := pierce_scale_iter a x g j hg_pos hga hgx
    rw [hs.2]
    exact Nat.div_pos (Nat.le_of_dvd (hx_pos j hj) hs.1) hg_pos
  have hd_le' : ∀ j, j < 2 * r - 3 →
      (a / g) / ((fun y => if y = 0 then 0 else (a / g) % y)^[j + 1] (x / g)) -
        (a / g) / ((fun y => if y = 0 then 0 else (a / g) % y)^[j] (x / g)) ≤ D := by
    intro j hj
    rw [hdiv_eq (j + 1) (by omega), hdiv_eq j (by omega)]
    exact hd_le j hj
  have hh := OMA.R_mo_164129_R1_H2_R1.pierce_orbit_hankel_q_pow_lt
    (a / g) (x / g) r D hr2 hD hq0' hx_pos' hd_le'
  have hq_eq0 : (a / g) / (x / g) = a / x := by
    have h0 := hdiv_eq 0 (by omega)
    simpa only [Function.iterate_zero, id_eq] using h0
  rw [hq_eq0] at hh
  have hmul := Nat.mul_lt_mul_of_pos_left hh hg_pos
  have hrhs : g * ((2 * r) ^ (r * (r + 1) / 2) * D ^ (r * (r - 1) / 2) * (a / g)) =
      (2 * r) ^ (r * (r + 1) / 2) * D ^ (r * (r - 1) / 2) * a := by
    calc g * ((2 * r) ^ (r * (r + 1) / 2) * D ^ (r * (r - 1) / 2) * (a / g))
        = (2 * r) ^ (r * (r + 1) / 2) * D ^ (r * (r - 1) / 2) * (g * (a / g)) := by ring
      _ = (2 * r) ^ (r * (r + 1) / 2) * D ^ (r * (r - 1) / 2) * a := by rw [hmul_a]
  rwa [hrhs] at hmul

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

lemma exists_first_not_pred (P : ℕ → Prop) [DecidablePred P] (N : ℕ)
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

lemma elim_bad_gcd_hankel (a b R D K W : ℕ)
    (ha : 4 ≤ a) (hb1 : 1 ≤ b) (hba : b < a)
    (hR : 4 ≤ R) (hD : 1 ≤ D) (hK : 4 * R + 4 ≤ K) (hW : 2 * R + 3 ≤ W) :
    let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
    let L := Nat.log 2 a
    ((Finset.range b).filter (fun k =>
      a < (iter k) ^ 2 ∧ iter k * (K * L ^ 2) < a ∧
        K * L ^ 2 < iter k / Nat.gcd a (iter k) ∧
        (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
        (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)) ∧
        D < a / (a % iter k) - a / iter k ∧
        a / (a % (a % iter k)) - a / (a % iter k) ≠ a / (a % iter k) - a / iter k ∧
        ¬ (∀ r < R, 2 ≤ r →
          Nat.gcd a (iter k) * (a / iter k) ^ r <
            4 ^ r * (2 * r) ^ (r * (r + 1) / 2) *
              (a / (a % iter k) - a / iter k) ^ (r * (r - 1) / 2) * a))).card ≤
      (2 * R) * (((Finset.range b).filter (fun e =>
        a < (iter e) ^ 2 ∧ iter e * (K * L ^ 2) < a ∧
          K * L ^ 2 < iter e / Nat.gcd a (iter e) ∧
          (∀ j < W, (iter (e + j) - a % iter (e + j)) * (K * L) < iter (e + j)) ∧
          (∀ j < W, Nat.gcd a (iter (e + j)) = Nat.gcd a (iter e)) ∧
          D < a / (a % iter e) - a / iter e ∧
          a / (a % (a % iter e)) - a / (a % iter e) ≠ a / (a % iter e) - a / iter e ∧
          (a / (a % iter e) - a / iter e) * (K * L) < 2 * (a / iter e) ∧
          (a / (a % iter e) - a / iter e) * (a % iter e - a % (a % iter e)) <
            (a / (a % (a % iter e)) - a / (a % iter e)) * (iter e - a % iter e) ∧
          (∀ r < R, 2 ≤ r →
            Nat.gcd a (iter e) * (a / iter e) ^ r <
              4 ^ r * (2 * r) ^ (r * (r + 1) / 2) *
                (a / (a % iter e) - a / iter e) ^ (r * (r - 1) / 2) * a))).card +
        (2 * W * K + W + K + 5) * L ^ 2) := by
  dsimp only
  set iter : ℕ → ℕ := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  set L := Nat.log 2 a
  set jump : ℕ → ℕ := fun n => a / iter (n + 1) - a / iter n
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this; exact this
  have hLsq1 : 1 ≤ L ^ 2 := by nlinarith only [hL2]
  have hL_le_Lsq : L ≤ L ^ 2 := by nlinarith only [hL2]
  have hKL_ge : 8 * R + 8 ≤ K * L := by
    have : (4 * R + 4) * 2 ≤ K * L := Nat.mul_le_mul hK hL2
    omega
  have hKL4 : 4 ≤ K * L := by omega
  have hKL2 : 2 ≤ K * L := by omega
  have hKLsq4 : 4 ≤ K * L ^ 2 := by nlinarith only [hK, hL2]
  let runStart : ℕ → ℕ := fun e =>
    (((Finset.range (e + 1)).filter (fun u => ∀ v, u ≤ v → v ≤ e → jump v = jump e)).min).getD 0
  have hrunStart_eq : ∀ e s, 1 ≤ s → s ≤ e → jump (s - 1) ≠ jump e →
      (∀ v, s ≤ v → v ≤ e → jump v = jump e) → runStart e = s := by
    intro e s hs1 hse hprev hall
    set F := (Finset.range (e + 1)).filter (fun u => ∀ v, u ≤ v → v ≤ e → jump v = jump e)
    have hs_mem : s ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hall⟩
    have hs_le : ∀ u ∈ F, s ≤ u := by
      intro u hu
      have hall_u := (Finset.mem_filter.mp hu).2
      by_contra hlt
      have h1 : u ≤ s - 1 := by omega
      have h2 : s - 1 ≤ e := by omega
      exact hprev (hall_u (s - 1) h1 h2)
    have hmin_eq : F.min = (s : WithTop ℕ) := by
      have hneF : F.Nonempty := ⟨s, hs_mem⟩
      obtain ⟨m, hm⟩ := Finset.min_of_nonempty hneF
      have hm_mem : m ∈ F := Finset.mem_of_min hm
      have hms : m ≤ s := WithTop.coe_le_coe.mp (hm ▸ Finset.min_le hs_mem)
      have hsm : s ≤ m := hs_le m hm_mem
      have hms_eq : m = s := le_antisymm hms hsm
      rw [hm, hms_eq]; rfl
    dsimp only [runStart]
    rw [hmin_eq]; rfl
  let Bad := (Finset.range b).filter (fun k =>
    a < (iter k) ^ 2 ∧ iter k * (K * L ^ 2) < a ∧
      K * L ^ 2 < iter k / Nat.gcd a (iter k) ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)) ∧
      D < a / (a % iter k) - a / iter k ∧
      a / (a % (a % iter k)) - a / (a % iter k) ≠ a / (a % iter k) - a / iter k ∧
      ¬ (∀ r < R, 2 ≤ r →
        Nat.gcd a (iter k) * (a / iter k) ^ r <
          4 ^ r * (2 * r) ^ (r * (r + 1) / 2) *
            (a / (a % iter k) - a / iter k) ^ (r * (r - 1) / 2) * a))
  let GoodE := (Finset.range b).filter (fun e =>
    a < (iter e) ^ 2 ∧ iter e * (K * L ^ 2) < a ∧
      K * L ^ 2 < iter e / Nat.gcd a (iter e) ∧
      (∀ j < W, (iter (e + j) - a % iter (e + j)) * (K * L) < iter (e + j)) ∧
      (∀ j < W, Nat.gcd a (iter (e + j)) = Nat.gcd a (iter e)) ∧
      D < a / (a % iter e) - a / iter e ∧
      a / (a % (a % iter e)) - a / (a % iter e) ≠ a / (a % iter e) - a / iter e ∧
      (a / (a % iter e) - a / iter e) * (K * L) < 2 * (a / iter e) ∧
      (a / (a % iter e) - a / iter e) * (a % iter e - a % (a % iter e)) <
        (a / (a % (a % iter e)) - a / (a % iter e)) * (iter e - a % iter e) ∧
      (∀ r < R, 2 ≤ r →
        Nat.gcd a (iter e) * (a / iter e) ^ r <
          4 ^ r * (2 * r) ^ (r * (r + 1) / 2) *
            (a / (a % iter e) - a / iter e) ^ (r * (r - 1) / 2) * a))
  let ValidEnd := (Finset.range b).filter (fun e =>
    0 < iter (e + 1) ∧
      1 ≤ runStart e ∧ runStart e ≤ e ∧
      jump (runStart e - 1) ≠ jump e ∧
      (∀ v, runStart e ≤ v → v ≤ e → 0 < iter (v + 1) ∧ jump v = jump e) ∧
      (iter (e + 2) = 0 ∨ jump (e + 1) ≠ jump e))
  have hdisj : ∀ e1 ∈ ValidEnd, ∀ e2 ∈ ValidEnd, e1 < e2 → e1 < runStart e2 := by
    intro e1 he1 e2 he2 hlt
    simp only [ValidEnd, Finset.mem_filter, Finset.mem_range] at he1 he2
    by_contra hle
    have h1 : runStart e2 ≤ e1 := by omega
    have h2 : runStart e2 ≤ e1 + 1 := by omega
    have h3 : e1 + 1 ≤ e2 := by omega
    have hv1 := he2.2.2.2.2.2.1 e1 h1 (by omega)
    have hv2 := he2.2.2.2.2.2.1 (e1 + 1) h2 h3
    have hne := he1.2.2.2.2.2.2
    rcases hne with hz | hjne
    · have : iter (e1 + 2) = iter (e1 + 1 + 1) := rfl
      omega
    · rw [hv1.2, hv2.2] at hjne; exact hjne rfl
  let E_end := ValidEnd.filter (fun e => iter (e + 2) = 0)
  let E_cross := ValidEnd.filter (fun e => a < (iter (runStart e)) ^ 2 ∧ (iter e) ^ 2 ≤ a)
  let E_qdbl := ValidEnd.filter (fun e => 2 * (a / iter (runStart e)) ≤ a / iter e)
  let E_gdbl := ValidEnd.filter (fun e => Nat.gcd a (iter (runStart e)) ≠ Nat.gcd a (iter e))
  let E_bwin := (Finset.range b).filter (fun e =>
    0 < iter e ∧ ¬ (∀ j < W, (iter (e + j) - a % iter (e + j)) * (K * L) < iter (e + j)))
  let E_bgcd := (Finset.range b).filter (fun e =>
    0 < iter (e + W) ∧ ¬ (∀ j < W, Nat.gcd a (iter (e + j)) = Nat.gcd a (iter e)))
  let E_bu := (Finset.range b).filter (fun e =>
    0 < iter e ∧ iter e / Nat.gcd a (iter e) ≤ K * L ^ 2)
  let CrossSqrt := (Finset.range b).filter (fun t =>
    a < (iter t) ^ 2 ∧ (iter (t + 1)) ^ 2 ≤ a)
  let E_all := GoodE ∪ E_end ∪ E_cross ∪ E_qdbl ∪ E_gdbl ∪ E_bwin ∪ E_bgcd ∪ E_bu
  have hE_end_le : E_end.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro e1 he1 e2 he2
    simp only [E_end, ValidEnd, Finset.mem_filter, Finset.mem_range] at he1 he2
    by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hle : iter (e2 + 1) ≤ iter (e1 + 2) :=
        OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b (e1 + 2) (e2 + 1) (by omega)
      omega
    · have hle : iter (e1 + 1) ≤ iter (e2 + 2) :=
        OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b (e2 + 2) (e1 + 1) (by omega)
      omega
  have hE_cross_le : E_cross.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro e1 he1 e2 he2
    have hv1 : e1 ∈ ValidEnd := (Finset.mem_filter.mp he1).1
    have hv2 : e2 ∈ ValidEnd := (Finset.mem_filter.mp he2).1
    have hc1 := (Finset.mem_filter.mp he1).2
    have hc2 := (Finset.mem_filter.mp he2).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hlt := hdisj e1 hv1 e2 hv2 h12
      have hle := OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b e1 (runStart e2) (by omega)
      have hsq : (iter (runStart e2)) ^ 2 ≤ (iter e1) ^ 2 := Nat.pow_le_pow_left hle 2
      omega
    · have hlt := hdisj e2 hv2 e1 hv1 h21
      have hle := OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b e2 (runStart e1) (by omega)
      have hsq : (iter (runStart e1)) ^ 2 ≤ (iter e2) ^ 2 := Nat.pow_le_pow_left hle 2
      omega
  have hE_qdbl_le : E_qdbl.card ≤ L := by
    refine card_disjoint_doubling_le E_qdbl
      (fun e => a / iter (runStart e)) (fun e => a / iter e) a ?_ ?_
    · intro e he
      have hv := (Finset.mem_filter.mp he).1
      have hdbl := (Finset.mem_filter.mp he).2
      simp only [ValidEnd, Finset.mem_filter, Finset.mem_range] at hv
      have he1_lt_e : iter (e + 1) < iter e :=
        OMA.R_mo_164129_R1_H2_R1.pierceIter4_strict_dec_of_pos a b e (e + 1) (by omega) hv.2.1
      have he_ge2 : 2 ≤ iter e := by omega
      have hs_pos : 0 < iter (runStart e) :=
        lt_of_lt_of_le (show 0 < iter e by omega)
          (OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b (runStart e) e hv.2.2.2.1)
      have hs_lt_a : iter (runStart e) < a := by
        have : iter (runStart e) ≤ b := by
          simpa [iter] using OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b 0 (runStart e) (by omega)
        omega
      have hq_pos : 1 ≤ a / iter (runStart e) := Nat.div_pos (le_of_lt hs_lt_a) hs_pos
      have hq_lt_a : a / iter e < a := Nat.div_lt_self (by omega) (by omega)
      exact ⟨hq_pos, hdbl, hq_lt_a⟩
    · intro e1 he1 e2 he2 hlt
      have hv1 := (Finset.mem_filter.mp he1).1
      have hv2 := (Finset.mem_filter.mp he2).1
      have hsep := hdisj e1 hv1 e2 hv2 hlt
      simp only [ValidEnd, Finset.mem_filter, Finset.mem_range] at hv2
      have hs2_pos : 0 < iter (runStart e2) :=
        lt_of_lt_of_le hv2.2.1
          (OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b (runStart e2) (e2 + 1) (by omega))
      exact le_of_lt (OMA.R_mo_164129_R1_H2_R1.pierceIter4_q_strict_inc a b e1 (runStart e2) hsep hs2_pos)
  have hE_gdbl_le : E_gdbl.card ≤ L := by
    refine card_disjoint_doubling_le E_gdbl
      (fun e => Nat.gcd a (iter (runStart e))) (fun e => Nat.gcd a (iter e)) a ?_ ?_
    · intro e he
      have hv := (Finset.mem_filter.mp he).1
      have hne := (Finset.mem_filter.mp he).2
      simp only [ValidEnd, Finset.mem_filter, Finset.mem_range] at hv
      have he_pos : 0 < iter e :=
        lt_of_lt_of_le hv.2.1 (OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b e (e + 1) (by omega))
      have hs_pos : 0 < iter (runStart e) :=
        lt_of_lt_of_le he_pos (OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b (runStart e) e hv.2.2.2.1)
      have hgs_pos : 0 < Nat.gcd a (iter (runStart e)) := Nat.gcd_pos_of_pos_right a hs_pos
      have hge_pos : 0 < Nat.gcd a (iter e) := Nat.gcd_pos_of_pos_right a he_pos
      have hdvd := pierce_gcd_dvd_of_le a b (runStart e) e hv.2.2.2.1 he_pos
      obtain ⟨q, hq⟩ := hdvd
      have hq2 : 2 ≤ q := by
        by_contra hlt2
        have hq01 : q = 0 ∨ q = 1 := by omega
        rcases hq01 with rfl | rfl
        · simp at hq; omega
        · simp at hq; exact hne hq.symm
      have hdbl : 2 * Nat.gcd a (iter (runStart e)) ≤ Nat.gcd a (iter e) := by
        rw [hq, Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ hq2
      have hlt_a : Nat.gcd a (iter e) < a := by
        have h1 : Nat.gcd a (iter e) ≤ iter e := Nat.le_of_dvd he_pos (Nat.gcd_dvd_right a _)
        have h2 : iter e ≤ b := by
          simpa [iter] using OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b 0 e (by omega)
        omega
      exact ⟨hgs_pos, hdbl, hlt_a⟩
    · intro e1 he1 e2 he2 hlt
      have hv1 := (Finset.mem_filter.mp he1).1
      have hv2 := (Finset.mem_filter.mp he2).1
      have hsep := hdisj e1 hv1 e2 hv2 hlt
      simp only [ValidEnd, Finset.mem_filter, Finset.mem_range] at hv2
      have hs2_pos : 0 < iter (runStart e2) :=
        lt_of_lt_of_le hv2.2.1
          (OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b (runStart e2) (e2 + 1) (by omega))
      exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right a hs2_pos)
        (pierce_gcd_dvd_of_le a b e1 (runStart e2) (by omega) hs2_pos)
  have hE_bwin_le : E_bwin.card ≤ 2 * W * K * L ^ 2 := by
    have h := OMA.R_mo_164129_R1_H2_R1.card_bad_drop_W_le a b K W ha hb1 hba (by omega)
    simpa [E_bwin, iter, L, Nat.mul_assoc] using h
  have hE_bgcd_le : E_bgcd.card ≤ W * L ^ 2 :=
    le_trans (card_bad_gcd_W_le a b W hba) (Nat.mul_le_mul_left W hL_le_Lsq)
  have hE_bu_le : E_bu.card ≤ K * L ^ 2 := card_reduced_le_bound a b (K * L ^ 2)
  have hCrossSqrt_le : CrossSqrt.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro i hi j hj
    simp only [CrossSqrt, Finset.mem_filter, Finset.mem_range] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hle := OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b (i + 1) j (by omega)
      have hsq : (iter j) ^ 2 ≤ (iter (i + 1)) ^ 2 := Nat.pow_le_pow_left hle 2
      omega
    · have hle := OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b (j + 1) i (by omega)
      have hsq : (iter i) ^ 2 ≤ (iter (j + 1)) ^ 2 := Nat.pow_le_pow_left hle 2
      omega
  have hBad_sub : Bad ⊆
      ((Finset.range (2 * R)).biUnion (fun j => E_all.image (fun e => runStart e - j))) ∪
      ((Finset.range (2 * R)).biUnion (fun j => CrossSqrt.image (fun t => t - j))) := by
    intro k hk
    simp only [Bad, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkb, hsq_k, hxKL_k, huKL_k, hwin_k, hgcd_k, hd_k, hdne_k, hnot_all⟩
    have hxk_pos : 0 < iter k := by
      by_contra h0
      have hz : iter k = 0 := by omega
      simp [hz] at huKL_k
    have hpos_W : ∀ j ≤ W, 0 < iter (k + j) :=
      window_tiny_drop_pos a b k W (K * L) hKL2 hxk_pos hwin_k
    have hq0_ge4 : 4 ≤ a / iter k := by
      have : iter k * 4 ≤ iter k * (K * L ^ 2) := Nat.mul_le_mul_left _ hKLsq4
      exact (Nat.le_div_iff_mul_le hxk_pos).mpr (by linarith only [this, hxKL_k])
    have hq_win : ∀ j ≤ 2 * R - 2, 0 < iter (k + j) ∧ a / iter (k + j) < 2 * (a / iter k) :=
      OMA.R_mo_164129_R1_H2_R1.pierce_window_q_lt_two_q0 a b k (2 * R - 2) (K * L)
        (by omega) hKL2 hxk_pos hq0_ge4
        (fun j hj => ⟨hpos_W j (by omega), hwin_k j (by omega)⟩)
    -- Maximize jump (k + j) over j ∈ Finset.range (2 * R - 2)
    have hne_rng : (Finset.range (2 * R - 2)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    obtain ⟨jstar, hjstar_mem, hjstar_max⟩ :=
      Finset.exists_max_image (Finset.range (2 * R - 2)) (fun j => jump (k + j)) hne_rng
    have hjstar_lt : jstar < 2 * R - 2 := Finset.mem_range.mp hjstar_mem
    set t0 := k + jstar
    set dstar := jump t0
    have hdstar_ge1 : 1 ≤ dstar := by
      have hp1 : 0 < iter (t0 + 1) := by simpa [t0, Nat.add_assoc] using hpos_W (jstar + 1) (by omega)
      have hq : a / iter t0 < a / iter (t0 + 1) :=
        OMA.R_mo_164129_R1_H2_R1.pierceIter4_q_strict_inc a b t0 (t0 + 1) (by omega) hp1
      dsimp only [dstar, jump]; omega
    -- Simultaneous GCD-scaled Hankel-Stieltjes at k for all 2 <= r < R with jump bound dstar
    have hhank_all : ∀ r < R, 2 ≤ r →
        Nat.gcd a (iter k) * (a / iter k) ^ r <
          (2 * r) ^ (r * (r + 1) / 2) * dstar ^ (r * (r - 1) / 2) * a := by
      intro r hrR hr2
      have hpos_x : ∀ j ≤ 2 * r - 2, 0 < ((fun y => if y = 0 then 0 else a % y)^[j] (iter k)) := by
        intro j hj
        rw [← OMA.R_mo_164129_R1_H2_R1.pierceIter4_add a b k j]
        exact hpos_W j (by omega)
      have hd_le_x : ∀ j < 2 * r - 3,
          a / ((fun y => if y = 0 then 0 else a % y)^[j + 1] (iter k)) -
            a / ((fun y => if y = 0 then 0 else a % y)^[j] (iter k)) ≤ dstar := by
        intro j hj
        rw [← OMA.R_mo_164129_R1_H2_R1.pierceIter4_add a b k (j + 1),
            ← OMA.R_mo_164129_R1_H2_R1.pierceIter4_add a b k j,
            show k + (j + 1) = k + j + 1 by omega]
        exact hjstar_max j (Finset.mem_range.mpr (by omega))
      exact pierce_scale_hankel a (iter k) r dstar hr2 hdstar_ge1 hxk_pos (by omega) hpos_x hd_le_x
    -- Deduce jump k < dstar from hnot_all
    have hdk_eq : jump k = a / (a % iter k) - a / iter k := by
      have hstep1 : iter (k + 1) = a % iter k :=
        OMA.R_mo_164129_R1_H2_R1.pierceIter4_succ_of_pos a b k hxk_pos
      dsimp only [jump]
      rw [hstep1]
    have hdk_lt_dstar : jump k < dstar := by
      push Not at hnot_all
      obtain ⟨r0, hr0R, hr02, hge_r0⟩ := hnot_all
      have hlt_r0 := hhank_all r0 hr0R hr02
      by_contra hle
      have hd_le : dstar ≤ a / (a % iter k) - a / iter k := by omega
      have hpow_d : dstar ^ (r0 * (r0 - 1) / 2) ≤
          (a / (a % iter k) - a / iter k) ^ (r0 * (r0 - 1) / 2) :=
        Nat.pow_le_pow_left hd_le _
      have h4_ge1 : 1 ≤ 4 ^ r0 := Nat.one_le_pow r0 4 (by decide)
      have h1 : (2 * r0) ^ (r0 * (r0 + 1) / 2) * dstar ^ (r0 * (r0 - 1) / 2) * a ≤
          4 ^ r0 * (2 * r0) ^ (r0 * (r0 + 1) / 2) *
            (a / (a % iter k) - a / iter k) ^ (r0 * (r0 - 1) / 2) * a := by
        have hstep1 : (2 * r0) ^ (r0 * (r0 + 1) / 2) * dstar ^ (r0 * (r0 - 1) / 2) ≤
            (2 * r0) ^ (r0 * (r0 + 1) / 2) *
              (a / (a % iter k) - a / iter k) ^ (r0 * (r0 - 1) / 2) :=
          Nat.mul_le_mul_left _ hpow_d
        have hstep2 : (2 * r0) ^ (r0 * (r0 + 1) / 2) *
            (a / (a % iter k) - a / iter k) ^ (r0 * (r0 - 1) / 2) ≤
            4 ^ r0 * ((2 * r0) ^ (r0 * (r0 + 1) / 2) *
              (a / (a % iter k) - a / iter k) ^ (r0 * (r0 - 1) / 2)) :=
          Nat.le_mul_of_pos_left _ h4_ge1
        have hstep3 := Nat.mul_le_mul_right a (le_trans hstep1 hstep2)
        simpa [Nat.mul_assoc] using hstep3
      omega
    have hjstar_pos : 1 ≤ jstar := by
      by_contra h0
      have hz : jstar = 0 := by omega
      have : dstar = jump k := by simp [dstar, t0, hz]
      omega
    -- Construct left endpoint s in [k + 1, t0]
    let LeftSet := (Finset.Icc (k + 1) t0).filter (fun u => ∀ v, u ≤ v → v ≤ t0 → jump v = dstar)
    have hLeft_ne : LeftSet.Nonempty := ⟨t0, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, fun v hv1 hv2 => by
        have hv_eq : v = t0 := by omega
        rw [hv_eq]⟩⟩
    set s := LeftSet.min' hLeft_ne
    have hs_mem : s ∈ LeftSet := Finset.min'_mem LeftSet hLeft_ne
    have hs_lo : k + 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs_mem).1).1
    have hs_hi : s ≤ t0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs_mem).1).2
    have hs_all : ∀ v, s ≤ v → v ≤ t0 → jump v = dstar := (Finset.mem_filter.mp hs_mem).2
    have hs_prev : jump (s - 1) ≠ dstar := by
      by_cases hsk : s = k + 1
      · rw [show s - 1 = k by omega]; exact ne_of_lt hdk_lt_dstar
      · intro heq
        have hmem_prev : s - 1 ∈ LeftSet := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          intro v hv1 hv2
          by_cases hvs : v = s - 1
          · subst hvs; exact heq
          · exact hs_all v (by omega) hv2
        have hle := Finset.min'_le LeftSet (s - 1) hmem_prev
        omega
    -- Check if (iter s)^2 <= a (crossing sqrt(a) within 2*R steps of k)
    by_cases hsq_s : a < (iter s) ^ 2
    · -- Construct right endpoint e >= t0
      have ht0_lt_b : t0 < b := by
        have ht0_pos : 0 < iter t0 := hpos_W jstar (by omega)
        have hle : iter t0 + t0 ≤ b := OMA.R_mo_164129_R1_H2_R1.pierceIter4_add_le_b a b t0 ht0_pos
        omega
      let RightSet := (Finset.Ico t0 b).filter (fun u =>
        ∀ v, t0 ≤ v → v ≤ u → 0 < iter (v + 1) ∧ jump v = dstar)
      have hRight_ne : RightSet.Nonempty := ⟨t0, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨le_rfl, ht0_lt_b⟩, fun v hv1 hv2 => by
          have hv_eq : v = t0 := by omega
          rw [hv_eq]
          exact ⟨by simpa [t0, Nat.add_assoc] using hpos_W (jstar + 1) (by omega), rfl⟩⟩⟩
      set e := RightSet.max' hRight_ne
      have he_mem : e ∈ RightSet := Finset.max'_mem RightSet hRight_ne
      have he_lo : t0 ≤ e := (Finset.mem_Ico.mp (Finset.mem_filter.mp he_mem).1).1
      have he_lt_b : e < b := (Finset.mem_Ico.mp (Finset.mem_filter.mp he_mem).1).2
      have he_all : ∀ v, t0 ≤ v → v ≤ e → 0 < iter (v + 1) ∧ jump v = dstar :=
        (Finset.mem_filter.mp he_mem).2
      have he_jump : jump e = dstar := (he_all e he_lo le_rfl).2
      have he1_pos : 0 < iter (e + 1) := (he_all e he_lo le_rfl).1
      have hse_all : ∀ v, s ≤ v → v ≤ e → 0 < iter (v + 1) ∧ jump v = dstar := by
        intro v hv1 hv2
        by_cases hvt : v ≤ t0
        · refine ⟨?_, hs_all v hv1 hvt⟩
          exact lt_of_lt_of_le he1_pos
            (OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b (v + 1) (e + 1) (by omega))
        · exact he_all v (by omega) hv2
      have he_max_exit : iter (e + 2) = 0 ∨ jump (e + 1) ≠ dstar := by
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨he2_ne, hje1_eq⟩
        have he2_pos : 0 < iter (e + 2) := Nat.pos_of_ne_zero he2_ne
        have he1_lt_b : e + 1 < b := by
          have hle : iter (e + 1) + (e + 1) ≤ b :=
            OMA.R_mo_164129_R1_H2_R1.pierceIter4_add_le_b a b (e + 1) he1_pos
          omega
        have hmem_next : e + 1 ∈ RightSet := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, he1_lt_b⟩, ?_⟩
          intro v hv1 hv2
          by_cases hve : v = e + 1
          · subst hve; exact ⟨he2_pos, hje1_eq⟩
          · exact he_all v hv1 (by omega)
        have hle := Finset.le_max' RightSet (e + 1) hmem_next
        omega
      have hrs_eq : runStart e = s :=
        hrunStart_eq e s (by omega) (by omega) (by rwa [he_jump])
          (fun v hv1 hv2 => by rw [he_jump]; exact (hse_all v hv1 hv2).2)
      have he_valid : e ∈ ValidEnd := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he_lt_b, he1_pos, by omega, by omega,
          by rw [hrs_eq, he_jump]; exact hs_prev, ?_, ?_⟩
        · intro v hv1 hv2
          rw [hrs_eq] at hv1
          rw [he_jump]; exact hse_all v hv1 hv2
        · rw [he_jump]; exact he_max_exit
      have hhe_in_Eall : e ∈ E_all := by
        have he_pos : 0 < iter e :=
          lt_of_lt_of_le he1_pos (OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b e (e + 1) (by omega))
        by_cases h1 : iter (e + 2) = 0
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he_valid, h1⟩)))))))
        · by_cases h2 : (iter e) ^ 2 ≤ a
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he_valid, by rwa [hrs_eq], h2⟩))))))
          · push Not at h2
            by_cases h3 : 2 * (a / iter s) ≤ a / iter e
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _
                  (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he_valid, by rwa [hrs_eq]⟩)))))
            · push Not at h3
              by_cases h4 : Nat.gcd a (iter s) ≠ Nat.gcd a (iter e)
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he_valid, by rwa [hrs_eq]⟩))))
              · push Not at h4
                by_cases h5 : ∀ j < W, (iter (e + j) - a % iter (e + j)) * (K * L) < iter (e + j)
                · have hpos_eW : ∀ j ≤ W, 0 < iter (e + j) :=
                    window_tiny_drop_pos a b e W (K * L) hKL2 he_pos h5
                  by_cases h6 : ∀ j < W, Nat.gcd a (iter (e + j)) = Nat.gcd a (iter e)
                  · by_cases h7 : iter e / Nat.gcd a (iter e) ≤ K * L ^ 2
                    · exact Finset.mem_union_right _
                        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he_lt_b, he_pos, h7⟩)
                    · push Not at h7
                      -- e ∈ GoodE!
                      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                          (Finset.mem_union_left _ ?_))))))
                      have hstep_e1 : iter (e + 1) = a % iter e :=
                        OMA.R_mo_164129_R1_H2_R1.pierceIter4_succ_of_pos a b e he_pos
                      have hstep_e2 : iter (e + 2) = a % (a % iter e) := by
                        have h1 : iter (e + 2) = a % iter (e + 1) := by
                          dsimp only [iter]
                          rw [show e + 2 = (e + 1) + 1 by omega]
                          exact OMA.R_mo_164129_R1_H2_R1.pierceIter4_succ_of_pos a b (e + 1) he1_pos
                        rw [h1, hstep_e1]
                      have hd_e_eq : a / (a % iter e) - a / iter e = dstar := by
                        rw [← hstep_e1]; exact he_jump
                      have hd_e_ne : a / (a % (a % iter e)) - a / (a % iter e) ≠
                          a / (a % iter e) - a / iter e := by
                        rw [hd_e_eq, ← hstep_e2, ← hstep_e1]
                        rcases he_max_exit with hz | hjne
                        · exact absurd hz h1
                        · exact hjne
                      have hxe_le_xk : iter e ≤ iter k :=
                        OMA.R_mo_164129_R1_H2_R1.pierceIter4_antitone a b k e (by omega)
                      have hxeKL : iter e * (K * L ^ 2) < a :=
                        lt_of_le_of_lt (Nat.mul_le_mul_right _ hxe_le_xk) hxKL_k
                      have hqe_ge2 : 2 ≤ a / iter e := by
                        have hle1 : iter e * 2 ≤ iter e * (K * L ^ 2) :=
                          Nat.mul_le_mul_left _ (by omega)
                        exact (Nat.le_div_iff_mul_le he_pos).mpr (by linarith only [hle1, hxeKL])
                      have hceil : (a / (a % iter e) - a / iter e) * (K * L) < 2 * (a / iter e) := by
                        have ht0 := h5 0 (by omega); simp only [Nat.add_zero] at ht0
                        have ht1 := h5 1 (by omega); rw [hstep_e1] at ht1
                        exact pierce_jump_ceiling a (iter e) (K * L) he_pos
                          (by rwa [← hstep_e1]) hKL4 hqe_ge2 ht0 ht1
                      have hrat : (a / (a % iter e) - a / iter e) * (a % iter e - a % (a % iter e)) <
                          (a / (a % (a % iter e)) - a / (a % iter e)) * (iter e - a % iter e) :=
                        pierce_drop_ratio_strict_dec a (iter e) he_pos
                          (by rwa [← hstep_e1]) (by rw [← hstep_e2]; exact hpos_eW 2 (by omega))
                          (by omega)
                      have hge_eq_gk : Nat.gcd a (iter e) = Nat.gcd a (iter k) := by
                        have hgs_eq_gk : Nat.gcd a (iter s) = Nat.gcd a (iter k) := by
                          have h := hgcd_k (s - k) (by omega)
                          rwa [show k + (s - k) = s by omega] at h
                        exact h4.symm.trans hgs_eq_gk
                      have hqe_lt_4qk : a / iter e < 4 * (a / iter k) := by
                        have hqs_lt : a / iter s < 2 * (a / iter k) := by
                          have h := (hq_win (s - k) (by omega)).2
                          rwa [show k + (s - k) = s by omega] at h
                        omega
                      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he_lt_b,
                        h2, hxeKL, h7, h5, h6, by omega, hd_e_ne, hceil, hrat, ?_⟩
                      intro r hrR hr2
                      rw [hd_e_eq, hge_eq_gk]
                      have hpow_q : (a / iter e) ^ r < (4 * (a / iter k)) ^ r :=
                        Nat.pow_lt_pow_left hqe_lt_4qk (by omega)
                      have hh_r := hhank_all r hrR hr2
                      have hgk_pos : 0 < Nat.gcd a (iter k) := Nat.gcd_pos_of_pos_right a hxk_pos
                      calc Nat.gcd a (iter k) * (a / iter e) ^ r
                          < Nat.gcd a (iter k) * (4 * (a / iter k)) ^ r :=
                            Nat.mul_lt_mul_of_pos_left hpow_q hgk_pos
                        _ = 4 ^ r * (Nat.gcd a (iter k) * (a / iter k) ^ r) := by
                            rw [mul_pow]; ring
                        _ < 4 ^ r * ((2 * r) ^ (r * (r + 1) / 2) * dstar ^ (r * (r - 1) / 2) * a) :=
                            Nat.mul_lt_mul_of_pos_left hh_r (by positivity)
                        _ = 4 ^ r * (2 * r) ^ (r * (r + 1) / 2) * dstar ^ (r * (r - 1) / 2) * a := by
                            ring
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _
                      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he_lt_b, hpos_eW W le_rfl, h6⟩))
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he_lt_b, he_pos, h5⟩)))
      refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨s - k, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨e, hhe_in_Eall, by rw [hrs_eq]; omega⟩⟩)
    · -- Crossing sqrt(a) between k and s
      push Not at hsq_s
      obtain ⟨j1, hj1_lt, hj1_le, hj1_min⟩ :=
        exists_first_not_pred (fun j => a < (iter (k + j)) ^ 2) (s - k + 1)
          ⟨s - k, by omega, by rw [show k + (s - k) = s by omega]; exact Nat.not_lt.mpr hsq_s⟩
      have hj1_pos : 1 ≤ j1 := by
        by_contra h0
        have hz : j1 = 0 := by omega
        subst hz; simp at hj1_le; omega
      set t := k + (j1 - 1)
      have ht_pos : 0 < iter t := hpos_W (j1 - 1) (by omega)
      have ht_lt_b : t < b := by
        have hle : iter t + t ≤ b := OMA.R_mo_164129_R1_H2_R1.pierceIter4_add_le_b a b t ht_pos
        omega
      have ht_mem : t ∈ CrossSqrt := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_lt_b, hj1_min (j1 - 1) (by omega), ?_⟩
        rw [show t + 1 = k + j1 by omega]
        exact Nat.not_lt.mp hj1_le
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j1 - 1, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨t, ht_mem, by omega⟩⟩)
  have hEall_card : E_all.card ≤ GoodE.card + (2 * W * K + W + K + 4) * L ^ 2 := by
    have u1 := Finset.card_union_le (GoodE ∪ E_end ∪ E_cross ∪ E_qdbl ∪ E_gdbl ∪ E_bwin ∪ E_bgcd) E_bu
    have u2 := Finset.card_union_le (GoodE ∪ E_end ∪ E_cross ∪ E_qdbl ∪ E_gdbl ∪ E_bwin) E_bgcd
    have u3 := Finset.card_union_le (GoodE ∪ E_end ∪ E_cross ∪ E_qdbl ∪ E_gdbl) E_bwin
    have u4 := Finset.card_union_le (GoodE ∪ E_end ∪ E_cross ∪ E_qdbl) E_gdbl
    have u5 := Finset.card_union_le (GoodE ∪ E_end ∪ E_cross) E_qdbl
    have u6 := Finset.card_union_le (GoodE ∪ E_end) E_cross
    have u7 := Finset.card_union_le GoodE E_end
    have hrew : (2 * W * K + W + K + 4) * L ^ 2 =
        2 * W * K * L ^ 2 + W * L ^ 2 + K * L ^ 2 + 4 * L ^ 2 := by ring
    change (GoodE ∪ E_end ∪ E_cross ∪ E_qdbl ∪ E_gdbl ∪ E_bwin ∪ E_bgcd ∪ E_bu).card ≤
      GoodE.card + (2 * W * K + W + K + 4) * L ^ 2
    omega
  have hb1 : ((Finset.range (2 * R)).biUnion (fun j => E_all.image (fun e => runStart e - j))).card ≤
      2 * R * E_all.card := by
    calc ((Finset.range (2 * R)).biUnion (fun j => E_all.image (fun e => runStart e - j))).card
        ≤ ∑ j ∈ Finset.range (2 * R), (E_all.image (fun e => runStart e - j)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range (2 * R), E_all.card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = 2 * R * E_all.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hb2 : ((Finset.range (2 * R)).biUnion (fun j => CrossSqrt.image (fun t => t - j))).card ≤
      2 * R * L ^ 2 := by
    calc ((Finset.range (2 * R)).biUnion (fun j => CrossSqrt.image (fun t => t - j))).card
        ≤ ∑ j ∈ Finset.range (2 * R), (CrossSqrt.image (fun t => t - j)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range (2 * R), CrossSqrt.card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = 2 * R * CrossSqrt.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 * R * 1 := Nat.mul_le_mul_left _ hCrossSqrt_le
      _ ≤ 2 * R * L ^ 2 := Nat.mul_le_mul_left _ hLsq1
  have htot := Finset.card_le_card hBad_sub
  have hu := Finset.card_union_le
    ((Finset.range (2 * R)).biUnion (fun j => E_all.image (fun e => runStart e - j)))
    ((Finset.range (2 * R)).biUnion (fun j => CrossSqrt.image (fun t => t - j)))
  have hstep1 : 2 * R * E_all.card ≤
      2 * R * (GoodE.card + (2 * W * K + W + K + 4) * L ^ 2) :=
    Nat.mul_le_mul_left _ hEall_card
  have hrew : 2 * R * (GoodE.card + (2 * W * K + W + K + 4) * L ^ 2) + 2 * R * L ^ 2 =
      2 * R * (GoodE.card + (2 * W * K + W + K + 5) * L ^ 2) := by ring
  change Bad.card ≤ (2 * R) * (GoodE.card + (2 * W * K + W + K + 5) * L ^ 2)
  omega

theorem main : H1 → H2 → OMA.R_mo_164129_R1_H2_R1.H2 := by
  intro hH1 hH2
  obtain ⟨R1, hR1, D1, hD1, K1, hK1, W1, hW1, C1, hC1⟩ := hH1
  obtain ⟨R2, hR2, D2, hD2, K2, hK2, W2, hW2, C2, hC2⟩ := hH2
  set R := max R1 R2
  set D := max D1 D2
  set K := max (max K1 K2) (4 * R + 4)
  set W := max (max W1 W2) (2 * R + 3)
  have hR4 : 4 ≤ R := le_trans hR1 (le_max_left _ _)
  have hD1' : 1 ≤ D := le_trans hD1 (le_max_left _ _)
  have hK_ge : 4 * R + 4 ≤ K := le_max_right _ _
  have hK1' : 1 ≤ K := by omega
  have hW_ge : 2 * R + 3 ≤ W := le_max_right _ _
  have hW1' : 1 ≤ W := by omega
  have hK_ge1 : K1 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK_ge2 : K2 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hW_ge1 : W1 ≤ W := le_trans (le_max_left _ _) (le_max_left _ _)
  have hW_ge2 : W2 ≤ W := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨R, hR4, D, hD1', K, hK1', W, hW1',
    (2 * R + 1) * (C1 + C2) + (2 * R) * (2 * W * K + W + K + 5) + K + W, ?_⟩
  intro a b ha hb1 hba
  set iter : ℕ → ℕ := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  set L := Nat.log 2 a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this; exact this
  have hL_le_Lsq : L ≤ L ^ 2 := by nlinarith only [hL2]
  have hKL4 : 4 ≤ K * L := by
    have : (4 * R + 4) * 2 ≤ K * L := Nat.mul_le_mul hK_ge hL2; omega
  have hKL2 : 2 ≤ K * L := by omega
  have hKLsq4 : 4 ≤ K * L ^ 2 := by nlinarith only [hK_ge, hL2]
  let Target := (Finset.range b).filter (fun k =>
    let x := iter k
    let d := a / (a % x) - a / x
    let d_next := a / (a % (a % x)) - a / (a % x)
    a < x ^ 2 ∧ x * (K * L ^ 2) < a ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      D < d ∧ d_next ≠ d ∧
      (∀ r < R, 4 ≤ r →
        a ^ (r - 2) < x ^ r → x ^ (r + 1) ≤ a ^ (r - 1) →
        (a / x) ^ r <
          4 ^ r * (2 * r) ^ (r * (r + 1) / 2) * d ^ (r * (r - 1) / 2) * a))
  let GoodAll := (Finset.range b).filter (fun k =>
    a < (iter k) ^ 2 ∧ iter k * (K * L ^ 2) < a ∧
      K * L ^ 2 < iter k / Nat.gcd a (iter k) ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)) ∧
      D < a / (a % iter k) - a / iter k ∧
      a / (a % (a % iter k)) - a / (a % iter k) ≠ a / (a % iter k) - a / iter k ∧
      (a / (a % iter k) - a / iter k) * (K * L) < 2 * (a / iter k) ∧
      (a / (a % iter k) - a / iter k) * (a % iter k - a % (a % iter k)) <
        (a / (a % (a % iter k)) - a / (a % iter k)) * (iter k - a % iter k) ∧
      (∀ r < R, 2 ≤ r →
        Nat.gcd a (iter k) * (a / iter k) ^ r <
          4 ^ r * (2 * r) ^ (r * (r + 1) / 2) *
            (a / (a % iter k) - a / iter k) ^ (r * (r - 1) / 2) * a))
  let BadHank := (Finset.range b).filter (fun k =>
    a < (iter k) ^ 2 ∧ iter k * (K * L ^ 2) < a ∧
      K * L ^ 2 < iter k / Nat.gcd a (iter k) ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)) ∧
      D < a / (a % iter k) - a / iter k ∧
      a / (a % (a % iter k)) - a / (a % iter k) ≠ a / (a % iter k) - a / iter k ∧
      ¬ (∀ r < R, 2 ≤ r →
        Nat.gcd a (iter k) * (a / iter k) ^ r <
          4 ^ r * (2 * r) ^ (r * (r + 1) / 2) *
            (a / (a % iter k) - a / iter k) ^ (r * (r - 1) / 2) * a))
  let BadLowU := (Finset.range b).filter (fun k =>
    0 < iter k ∧ iter k / Nat.gcd a (iter k) ≤ K * L ^ 2)
  let BadGcd := (Finset.range b).filter (fun k =>
    0 < iter (k + W) ∧ ¬ (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)))
  change Target.card ≤
    ((2 * R + 1) * (C1 + C2) + (2 * R) * (2 * W * K + W + K + 5) + K + W) * L ^ 2
  have hGoodAll_le : GoodAll.card ≤ (C1 + C2) * L ^ 2 := by
    let G1 := GoodAll.filter (fun k => (iter k) ^ 5 ≤ a ^ 3)
    let G2 := GoodAll.filter (fun k => a ^ 3 < (iter k) ^ 5)
    have hG1_le : G1.card ≤ C1 * L ^ 2 := by
      refine le_trans (Finset.card_le_card ?_) (hC1 a b ha hb1 hba)
      intro k hk
      simp only [G1, GoodAll, Finset.mem_filter, Finset.mem_range] at hk
      rcases hk with ⟨⟨hkb, hsq, hxKL, huKL, hwin, hgcd, hd, hdne, hceil, hrat, hhank⟩, h53⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hsq, h53,
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK_ge1)) hxKL,
        lt_of_le_of_lt (Nat.mul_le_mul_right _ hK_ge1) huKL,
        fun j hj => lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L hK_ge1))
          (hwin j (by omega)),
        fun j hj => hgcd j (by omega),
        lt_of_le_of_lt (le_max_left D1 D2) hd, hdne,
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L hK_ge1)) hceil,
        hrat,
        fun r hrR1 hr2 => hhank r (lt_of_lt_of_le hrR1 (le_max_left R1 R2)) hr2⟩
    have hG2_le : G2.card ≤ C2 * L ^ 2 := by
      refine le_trans (Finset.card_le_card ?_) (hC2 a b ha hb1 hba)
      intro k hk
      simp only [G2, GoodAll, Finset.mem_filter, Finset.mem_range] at hk
      rcases hk with ⟨⟨hkb, _, hxKL, huKL, hwin, hgcd, hd, hdne, hceil, hrat, hhank⟩, h35⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, h35,
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK_ge2)) hxKL,
        lt_of_le_of_lt (Nat.mul_le_mul_right _ hK_ge2) huKL,
        fun j hj => lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L hK_ge2))
          (hwin j (by omega)),
        fun j hj => hgcd j (by omega),
        lt_of_le_of_lt (le_max_right D1 D2) hd, hdne,
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L hK_ge2)) hceil,
        hrat,
        fun r hrR2 hr2 => hhank r (lt_of_lt_of_le hrR2 (le_max_right R1 R2)) hr2⟩
    have hsubG : GoodAll ⊆ G1 ∪ G2 := by
      intro k hk
      by_cases h53 : (iter k) ^ 5 ≤ a ^ 3
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, h53⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, by omega⟩)
    have hcardG := Finset.card_le_card hsubG
    have huG := Finset.card_union_le G1 G2
    have hrew : (C1 + C2) * L ^ 2 = C1 * L ^ 2 + C2 * L ^ 2 := by ring
    omega
  have hBadHank_le : BadHank.card ≤
      (2 * R) * ((C1 + C2) * L ^ 2 + (2 * W * K + W + K + 5) * L ^ 2) := by
    have h1 := elim_bad_gcd_hankel a b R D K W ha hb1 hba hR4 hD1' hK_ge hW_ge
    exact le_trans h1 (Nat.mul_le_mul_left (2 * R) (Nat.add_le_add_right hGoodAll_le _))
  have hBadLowU_le : BadLowU.card ≤ K * L ^ 2 := card_reduced_le_bound a b (K * L ^ 2)
  have hBadGcd_le : BadGcd.card ≤ W * L ^ 2 :=
    le_trans (card_bad_gcd_W_le a b W hba) (Nat.mul_le_mul_left W hL_le_Lsq)
  have hcover : Target ⊆ GoodAll ∪ BadHank ∪ BadLowU ∪ BadGcd := by
    intro k hk
    simp only [Target, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkb, hsq, hxKL, hwin, hd, hdne, _⟩
    have hxk_pos : 0 < iter k := by
      by_contra h0
      have hz : iter k = 0 := by omega
      simp [hz] at hsq
    have hpos_W : ∀ j ≤ W, 0 < iter (k + j) :=
      window_tiny_drop_pos a b k W (K * L) hKL2 hxk_pos hwin
    by_cases hu : iter k / Nat.gcd a (iter k) ≤ K * L ^ 2
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxk_pos, hu⟩))
    · push Not at hu
      by_cases hgcd : ∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)
      · by_cases hhank : ∀ r < R, 2 ≤ r →
            Nat.gcd a (iter k) * (a / iter k) ^ r <
              4 ^ r * (2 * r) ^ (r * (r + 1) / 2) *
                (a / (a % iter k) - a / iter k) ^ (r * (r - 1) / 2) * a
        · have hstep1 : iter (k + 1) = a % iter k :=
            OMA.R_mo_164129_R1_H2_R1.pierceIter4_succ_of_pos a b k hxk_pos
          have hx1_pos : 0 < a % iter k := by rw [← hstep1]; exact hpos_W 1 (by omega)
          have hstep2 : iter (k + 2) = a % (a % iter k) := by
            have h1 : iter (k + 2) = a % iter (k + 1) := by
              dsimp only [iter]
              rw [show k + 2 = (k + 1) + 1 by omega]
              exact OMA.R_mo_164129_R1_H2_R1.pierceIter4_succ_of_pos a b (k + 1) (hpos_W 1 (by omega))
            rw [h1, hstep1]
          have hx2_pos : 0 < a % (a % iter k) := by rw [← hstep2]; exact hpos_W 2 (by omega)
          have hqk_ge2 : 2 ≤ a / iter k := by
            have hle1 : iter k * 2 ≤ iter k * (K * L ^ 2) := Nat.mul_le_mul_left _ (by omega)
            exact (Nat.le_div_iff_mul_le hxk_pos).mpr (by linarith only [hle1, hxKL])
          have hceil : (a / (a % iter k) - a / iter k) * (K * L) < 2 * (a / iter k) := by
            have ht0 := hwin 0 (by omega); simp only [Nat.add_zero] at ht0
            have ht1 := hwin 1 (by omega); rw [hstep1] at ht1
            exact pierce_jump_ceiling a (iter k) (K * L) hxk_pos hx1_pos hKL4 hqk_ge2 ht0 ht1
          have hrat : (a / (a % iter k) - a / iter k) * (a % iter k - a % (a % iter k)) <
              (a / (a % (a % iter k)) - a / (a % iter k)) * (iter k - a % iter k) :=
            pierce_drop_ratio_strict_dec a (iter k) hxk_pos hx1_pos hx2_pos (by omega)
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hsq, hxKL, hu, hwin, hgcd,
              hd, hdne, hceil, hrat, hhank⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hsq, hxKL, hu, hwin, hgcd,
              hd, hdne, hhank⟩)))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hpos_W W le_rfl, hgcd⟩)
  have htot := Finset.card_le_card hcover
  have hu1 := Finset.card_union_le (GoodAll ∪ BadHank ∪ BadLowU) BadGcd
  have hu2 := Finset.card_union_le (GoodAll ∪ BadHank) BadLowU
  have hu3 := Finset.card_union_le GoodAll BadHank
  have hrew : ((2 * R + 1) * (C1 + C2) + (2 * R) * (2 * W * K + W + K + 5) + K + W) * L ^ 2 =
      (C1 + C2) * L ^ 2 + (2 * R) * ((C1 + C2) * L ^ 2 + (2 * W * K + W + K + 5) * L ^ 2) +
        K * L ^ 2 + W * L ^ 2 := by ring
  omega

end OMA.R_mo_164129_R1_H2_R1_H2_R1
