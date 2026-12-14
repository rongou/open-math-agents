import OMAReductions.R_mo_164129_R1_H1_R1_H2_R1

-- Reduction mo-164129.R1.H1.R1.H2.R1.H1.R1 of step mo-164129.R1.H1.R1.H2.R1.H1
-- Credit: @MatthewTomas
-- Unconditionally proves four structural theorems on the changing-drop low-half leaf:
--   1. Strict Reduced-State Monotonicity (u_k = x_k / gcd(a, x_k) > L^2, card <= L^2) AND
--      Constant-GCD Window Collapse (gcd(a, x_k) changes at most L = log_2 a times in the
--      entire orbit, eliminating non-constant-GCD W-windows in <= W * L steps).
--   2. Exact Divisor & Bounded-GCD Characterization: x_k | (a + h_k) and
--      gcd(a, x_k) = gcd(x_k, h_k) <= h_k on every positive step.
--   3. Exact Pierce Scaling by g = gcd(a, x_k) lifting pierce_low_divdiff_x_pow_le to the
--      exponentially sharper g^(r*(r-1)/2)-weighted divided-difference inequality:
--          gcd(a, x_k)^(r*(r-1)/2) * x_k^(r+1) < 2^(r+2) * (r * H_max)^(r*(r+1)/2) * a.
--   4. Maximal Constant-Drop Plateau-Skipping Injection ([s, e] |-> e): jumps cleanly over
--      arbitrary-length constant-drop plateaus via pairwise-disjoint maximal runs, enforcing
--      the g^(r*(r-1)/2)-sharpened bound simultaneously for ALL 3 <= r < R with x_k^r <= a
--      (removing the lower-band guard a < x^(r+1)), plus clean geometric split at x = a^(1/4):
--      H1: top band (a^(1/4), a^(1/3)] (where r = 3 gives g^3 * x^4 < 32 * (3*h)^6 * a)
--      H2: lower bands (L^2, a^(1/4)] (where r = 3, 4, ..., R-1 all fire simultaneously)

namespace OMA.R_mo_164129_R1_H1_R1_H2_R1_H1_R1

/-- Top band (a^(1/4), a^(1/3)] changing-drop steps with reduced state x / gcd(a, x) > L^2,
    W-step tiny-drop and constant-GCD windows, exact divisor and bounded-GCD constraints, and
    the g^3-sharpened order-3 divided-difference bound g^3 * x^4 < 32 * (3 * h)^6 * a. -/
def H1 : Prop :=
  ∃ H : ℕ, 1 ≤ H ∧ ∃ K : ℕ, 1 ≤ K ∧ ∃ W : ℕ, 1 ≤ W ∧ ∃ C : ℕ,
    ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
      ((Finset.range b).filter (fun k =>
        let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
        let x := iter k
        let L := Nat.log 2 a
        let h := x - a % x
        let h_next := a % x - a % (a % x)
        L ^ 2 < x / Nat.gcd a x ∧ a < x ^ 4 ∧ x ^ 3 ≤ a ∧
          (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a x) ∧
          H < h ∧ h_next ≠ h ∧
          x ∣ (a + h) ∧ Nat.gcd a x ≤ h ∧
          (Nat.gcd a x) ^ 3 * x ^ 4 < 32 * (3 * h) ^ 6 * a)).card ≤
      C * (Nat.log 2 a) ^ 2

/-- Lower bands (L^2, a^(1/4)] changing-drop steps with reduced state x / gcd(a, x) > L^2,
    W-step tiny-drop and constant-GCD windows, exact divisor and bounded-GCD constraints, and
    simultaneous g^(r*(r-1)/2)-sharpened divided-difference bounds for ALL 3 <= r < R with x^r <= a. -/
def H2 : Prop :=
  ∃ R : ℕ, 4 ≤ R ∧ ∃ H : ℕ, 1 ≤ H ∧ ∃ K : ℕ, 1 ≤ K ∧ ∃ W : ℕ, 1 ≤ W ∧ ∃ C : ℕ,
    ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
      ((Finset.range b).filter (fun k =>
        let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
        let x := iter k
        let L := Nat.log 2 a
        let h := x - a % x
        let h_next := a % x - a % (a % x)
        L ^ 2 < x / Nat.gcd a x ∧ x ^ 4 ≤ a ∧
          (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a x) ∧
          H < h ∧ h_next ≠ h ∧
          x ∣ (a + h) ∧ Nat.gcd a x ≤ h ∧
          (∀ r < R, 3 ≤ r → x ^ r ≤ a →
            (Nat.gcd a x) ^ (r * (r - 1) / 2) * x ^ (r + 1) <
              2 ^ (r + 2) * (r * h) ^ (r * (r + 1) / 2) * a))).card ≤
      C * (Nat.log 2 a) ^ 2

lemma pierce_dvd_add_drop (a x : ℕ) (hx : 0 < x) :
    x ∣ (a + (x - a % x)) := by
  have hmod : a % x < x := Nat.mod_lt a hx
  have hdm : x * (a / x) + a % x = a := Nat.div_add_mod a x
  refine ⟨a / x + 1, ?_⟩
  rw [Nat.mul_add, mul_one]
  omega

lemma pierce_gcd_eq_drop (a x : ℕ) (hx : 0 < x) :
    Nat.gcd a x = Nat.gcd x (x - a % x) := by
  have hmod : a % x < x := Nat.mod_lt a hx
  have hdm : x * (a / x) + a % x = a := Nat.div_add_mod a x
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_right a x) ?_
    have hga : Nat.gcd a x ∣ x * (a / x) + a % x := by
      rw [hdm]; exact Nat.gcd_dvd_left a x
    have hgx : Nat.gcd a x ∣ x := Nat.gcd_dvd_right a x
    have hgmod : Nat.gcd a x ∣ a % x := (Nat.dvd_add_right (dvd_mul_of_dvd_left hgx _)).mp hga
    exact Nat.dvd_sub hgx hgmod
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_left x (x - a % x))
    have hgx : Nat.gcd x (x - a % x) ∣ x := Nat.gcd_dvd_left x (x - a % x)
    have hgh : Nat.gcd x (x - a % x) ∣ (x - a % x) := Nat.gcd_dvd_right x (x - a % x)
    have hmod_eq : x = (x - a % x) + a % x := by omega
    have hgmod : Nat.gcd x (x - a % x) ∣ a % x := (Nat.dvd_add_right hgh).mp (hmod_eq ▸ hgx)
    have hd : Nat.gcd x (x - a % x) ∣ x * (a / x) + a % x :=
      dvd_add (dvd_mul_of_dvd_left hgx _) hgmod
    rwa [hdm] at hd

lemma pierce_gcd_le_drop (a x : ℕ) (hx : 0 < x) :
    Nat.gcd a x ≤ x - a % x := by
  rw [pierce_gcd_eq_drop a x hx]
  have hmod : a % x < x := Nat.mod_lt a hx
  exact Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right x (x - a % x))

lemma pierce_gcd_dvd_next (a b k : ℕ)
    (hpos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] b)) :
    Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) ∣
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) := by
  rw [OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_succ_of_pos a b k hpos]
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
        (OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b (i + t) (i + t + 1) (by omega))
    exact dvd_trans (ih (by omega) hpos_it) (pierce_gcd_dvd_next a b (i + t) hpos_it)

lemma pierce_reduced_step_lt (a b k : ℕ)
    (hpos1 : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + 1] b)) :
    ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) /
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) <
    ((fun y => if y = 0 then 0 else a % y)^[k] b) /
      Nat.gcd a ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
  have hpos0 : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
    lt_of_lt_of_le hpos1 (OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b k (k + 1) (by omega))
  have hlt_x : ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) <
      ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
    OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_strict_dec_of_pos a b k (k + 1) (by omega) hpos1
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
        (OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b (i + 1 + t) (i + 1 + (t + 1)) (by omega))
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
      lt_of_lt_of_le hk1_pos (OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b k (k + 1) (by omega))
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
        simpa [iter] using OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b 0 (k + 1) (by omega)
      omega
    exact ⟨hg0_pos, hdbl, hlt_a⟩
  · intro e1 he1 e2 he2 hlt
    simp only [S, Finset.mem_filter, Finset.mem_range] at he1 he2
    have he2_pos : 0 < iter e2 :=
      lt_of_lt_of_le he2.2.1 (OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b e2 (e2 + 1) (by omega))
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
        (OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b (k + j + 1) (k + W) (by omega))
    have hkj_pos : 0 < iter (k + j) :=
      lt_of_lt_of_le hkj1_pos
        (OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b (k + j) (k + j + 1) (by omega))
    have hkj_lt_b : k + j < b := by
      have hle : iter (k + j) + (k + j) ≤ b :=
        OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_pos_add_le_b a b (k + j) hkj_pos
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

lemma tri_sub_add_eq (r : ℕ) (hr : 1 ≤ r) :
    r * (r - 1) / 2 + (r + 1) = r * (r + 1) / 2 + 1 := by
  have hev1 : 2 ∣ r * (r - 1) := by
    rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by rw [show 2 * k + 1 - 1 = 2 * k by omega]; ring⟩
  have hev2 : 2 ∣ r * (r + 1) := by
    rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  have h1 : 2 * (r * (r - 1) / 2) = r * (r - 1) := Nat.mul_div_cancel' hev1
  have h2 : 2 * (r * (r + 1) / 2) = r * (r + 1) := Nat.mul_div_cancel' hev2
  have h3 : r * (r - 1) + 2 * r = r * (r + 1) := by
    zify [hr]; ring
  omega

lemma pierce_scale_divdiff (a x r H : ℕ)
    (hr : 3 ≤ r) (hH : 1 ≤ H) (hx : 0 < x) (hx_pow : x ^ r ≤ a)
    (hgH : Nat.gcd a x ∣ H)
    (hx_pos : ∀ j ≤ r, 0 < ((fun y => if y = 0 then 0 else a % y)^[j] x))
    (hh_le : ∀ j ≤ r,
      ((fun y => if y = 0 then 0 else a % y)^[j] x) -
        a % ((fun y => if y = 0 then 0 else a % y)^[j] x) ≤ H) :
    (Nat.gcd a x) ^ (r * (r - 1) / 2) *
        ((fun y => if y = 0 then 0 else a % y)^[r] x) ^ (r + 1) ≤
      2 * (r * H) ^ (r * (r + 1) / 2) * a := by
  set g := Nat.gcd a x
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hx
  have hga : g ∣ a := Nat.gcd_dvd_left a x
  have hgx : g ∣ x := Nat.gcd_dvd_right a x
  have hmul_a : g * (a / g) = a := Nat.mul_div_cancel' hga
  have hmul_x : g * (x / g) = x := Nat.mul_div_cancel' hgx
  have hmul_H : g * (H / g) = H := Nat.mul_div_cancel' hgH
  have hH' : 1 ≤ H / g := Nat.div_pos (Nat.le_of_dvd hH hgH) hg_pos
  have hx_pow' : (x / g) ^ r ≤ a / g := by
    have h1 : g ^ r * (x / g) ^ r = x ^ r := by rw [← mul_pow, hmul_x]
    have h2 : g ≤ g ^ r := Nat.le_self_pow (by omega) g
    have h3 : g * (a / g) ≤ g ^ r * (a / g) := Nat.mul_le_mul_right _ h2
    have h4 : g ^ r * (x / g) ^ r ≤ g ^ r * (a / g) := by omega
    exact Nat.le_of_mul_le_mul_left h4 (by positivity)
  have hx_pos' : ∀ j, j ≤ r →
      0 < ((fun y => if y = 0 then 0 else (a / g) % y)^[j] (x / g)) := by
    intro j hj
    have hs := pierce_scale_iter a x g j hg_pos hga hgx
    rw [hs.2]
    exact Nat.div_pos (Nat.le_of_dvd (hx_pos j hj) hs.1) hg_pos
  have hh_le' : ∀ j, j ≤ r →
      ((fun y => if y = 0 then 0 else (a / g) % y)^[j] (x / g)) -
        (a / g) % ((fun y => if y = 0 then 0 else (a / g) % y)^[j] (x / g)) ≤ H / g := by
    intro j hj
    have hs := pierce_scale_iter a x g j hg_pos hga hgx
    rw [hs.2]
    set xj := ((fun y => if y = 0 then 0 else a % y)^[j] x)
    have hxj_pos : 0 < xj := hx_pos j hj
    have hmul_xj : g * (xj / g) = xj := Nat.mul_div_cancel' hs.1
    have hg_mod : g ∣ a % xj := by
      have hdm : xj * (a / xj) + a % xj = a := Nat.div_add_mod a xj
      have hga' : g ∣ xj * (a / xj) + a % xj := by rwa [hdm]
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hs.1 _)).mp hga'
    have hmod_eq : (a / g) % (xj / g) = (a % xj) / g := by
      have h1 : a % xj = g * ((a / g) % (xj / g)) := by
        calc a % xj = (g * (a / g)) % (g * (xj / g)) := by rw [hmul_a, hmul_xj]
          _ = g * ((a / g) % (xj / g)) := Nat.mul_mod_mul_left g (a / g) (xj / g)
      rw [h1, Nat.mul_div_cancel_left _ hg_pos]
    rw [hmod_eq]
    have hmul_sub : g * (xj / g - (a % xj) / g) = xj - a % xj := by
      rw [Nat.mul_sub_left_distrib, hmul_xj, Nat.mul_div_cancel' hg_mod]
    have hle_j : xj - a % xj ≤ H := hh_le j hj
    have hmul_le : g * (xj / g - (a % xj) / g) ≤ g * (H / g) := by omega
    exact Nat.le_of_mul_le_mul_left hmul_le hg_pos
  have hdd := OMA.R_mo_164129_R1_H1_R1_H2_R1.pierce_low_divdiff_x_pow_le
    (a / g) (x / g) r (H / g) hr hH' hx_pow' hx_pos' hh_le'
  have hsr := pierce_scale_iter a x g r hg_pos hga hgx
  rw [hsr.2] at hdd
  set xr := ((fun y => if y = 0 then 0 else a % y)^[r] x)
  have hmul_xr : g * (xr / g) = xr := Nat.mul_div_cancel' hsr.1
  have hmul := Nat.mul_le_mul_left (g ^ (r * (r + 1) / 2 + 1)) hdd
  have hlhs : g ^ (r * (r + 1) / 2 + 1) * (xr / g) ^ (r + 1) =
      g ^ (r * (r - 1) / 2) * xr ^ (r + 1) := by
    rw [← tri_sub_add_eq r (by omega), pow_add, mul_assoc, ← mul_pow, hmul_xr]
  have hrhs : g ^ (r * (r + 1) / 2 + 1) * (2 * (r * (H / g)) ^ (r * (r + 1) / 2) * (a / g)) =
      2 * (r * H) ^ (r * (r + 1) / 2) * a := by
    calc g ^ (r * (r + 1) / 2 + 1) * (2 * (r * (H / g)) ^ (r * (r + 1) / 2) * (a / g))
        = 2 * (g ^ (r * (r + 1) / 2) * (r * (H / g)) ^ (r * (r + 1) / 2)) * (g * (a / g)) := by
          rw [pow_succ]; ring
      _ = 2 * (g * (r * (H / g))) ^ (r * (r + 1) / 2) * a := by rw [← mul_pow, hmul_a]
      _ = 2 * (r * (g * (H / g))) ^ (r * (r + 1) / 2) * a := by
          congr 2; ring
      _ = 2 * (r * H) ^ (r * (r + 1) / 2) * a := by rw [hmul_H]
  rwa [hlhs, hrhs] at hmul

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
        OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_succ_of_pos a b (k + j) hjp]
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

lemma elim_bad_gcd_divdiff (a b R H K W : ℕ)
    (ha : 4 ≤ a) (hb1 : 1 ≤ b) (hba : b < a)
    (hR : 4 ≤ R) (_hH : 1 ≤ H) (hK : 2 * R + 4 ≤ K) (hW : R + 3 ≤ W) :
    let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
    let L := Nat.log 2 a
    ((Finset.range b).filter (fun k =>
      L ^ 2 < iter k / Nat.gcd a (iter k) ∧ (iter k) ^ 3 ≤ a ∧
        (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
        (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)) ∧
        H < iter k - a % iter k ∧
        a % iter k - a % (a % iter k) ≠ iter k - a % iter k ∧
        ¬ (∀ r < R, 3 ≤ r → (iter k) ^ r ≤ a →
          (Nat.gcd a (iter k)) ^ (r * (r - 1) / 2) * (iter k) ^ (r + 1) <
            2 ^ (r + 2) * (r * (iter k - a % iter k)) ^ (r * (r + 1) / 2) * a))).card ≤
      (R + 1) * (((Finset.range b).filter (fun e =>
        L ^ 2 < iter e / Nat.gcd a (iter e) ∧ (iter e) ^ 3 ≤ a ∧
          (∀ j < W, (iter (e + j) - a % iter (e + j)) * (K * L) < iter (e + j)) ∧
          (∀ j < W, Nat.gcd a (iter (e + j)) = Nat.gcd a (iter e)) ∧
          H < iter e - a % iter e ∧
          a % iter e - a % (a % iter e) ≠ iter e - a % iter e ∧
          iter e ∣ (a + (iter e - a % iter e)) ∧
          Nat.gcd a (iter e) ≤ iter e - a % iter e ∧
          (∀ r < R, 3 ≤ r → (iter e) ^ r ≤ a →
            (Nat.gcd a (iter e)) ^ (r * (r - 1) / 2) * (iter e) ^ (r + 1) <
              2 ^ (r + 2) * (r * (iter e - a % iter e)) ^ (r * (r + 1) / 2) * a))).card +
        (2 * W * K + W + 2 * R + 3) * L ^ 2) := by
  dsimp only
  set iter : ℕ → ℕ := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  set L := Nat.log 2 a
  set drop : ℕ → ℕ := fun n => iter n - a % iter n
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this; exact this
  have hLsq1 : 1 ≤ L ^ 2 := by nlinarith only [hL2]
  have hL_le_Lsq : L ≤ L ^ 2 := by nlinarith only [hL2]
  have hKL_ge : 4 * R + 8 ≤ K * L := by
    have : (2 * R + 4) * 2 ≤ K * L := Nat.mul_le_mul hK hL2; omega
  have hKL2 : 2 ≤ K * L := by omega
  let runStart : ℕ → ℕ := fun e =>
    (((Finset.range (e + 1)).filter (fun u => ∀ v, u ≤ v → v ≤ e → drop v = drop e)).min).getD 0
  have hrunStart_eq : ∀ e s, 1 ≤ s → s ≤ e → drop (s - 1) ≠ drop e →
      (∀ v, s ≤ v → v ≤ e → drop v = drop e) → runStart e = s := by
    intro e s hs1 hse hprev hall
    set F := (Finset.range (e + 1)).filter (fun u => ∀ v, u ≤ v → v ≤ e → drop v = drop e)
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
    L ^ 2 < iter k / Nat.gcd a (iter k) ∧ (iter k) ^ 3 ≤ a ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)) ∧
      H < iter k - a % iter k ∧
      a % iter k - a % (a % iter k) ≠ iter k - a % iter k ∧
      ¬ (∀ r < R, 3 ≤ r → (iter k) ^ r ≤ a →
        (Nat.gcd a (iter k)) ^ (r * (r - 1) / 2) * (iter k) ^ (r + 1) <
          2 ^ (r + 2) * (r * (iter k - a % iter k)) ^ (r * (r + 1) / 2) * a))
  let GoodE := (Finset.range b).filter (fun e =>
    L ^ 2 < iter e / Nat.gcd a (iter e) ∧ (iter e) ^ 3 ≤ a ∧
      (∀ j < W, (iter (e + j) - a % iter (e + j)) * (K * L) < iter (e + j)) ∧
      (∀ j < W, Nat.gcd a (iter (e + j)) = Nat.gcd a (iter e)) ∧
      H < iter e - a % iter e ∧
      a % iter e - a % (a % iter e) ≠ iter e - a % iter e ∧
      iter e ∣ (a + (iter e - a % iter e)) ∧
      Nat.gcd a (iter e) ≤ iter e - a % iter e ∧
      (∀ r < R, 3 ≤ r → (iter e) ^ r ≤ a →
        (Nat.gcd a (iter e)) ^ (r * (r - 1) / 2) * (iter e) ^ (r + 1) <
          2 ^ (r + 2) * (r * (iter e - a % iter e)) ^ (r * (r + 1) / 2) * a))
  let ValidEnd := (Finset.range b).filter (fun e =>
    0 < iter (e + 1) ∧
      1 ≤ runStart e ∧ runStart e ≤ e ∧
      drop (runStart e - 1) ≠ drop e ∧
      (∀ v, runStart e ≤ v → v ≤ e → 0 < iter (v + 1) ∧ drop v = drop e) ∧
      (iter (e + 2) = 0 ∨ drop (e + 1) ≠ drop e))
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
  let E_gdbl := ValidEnd.filter (fun e => Nat.gcd a (iter (runStart e)) ≠ Nat.gcd a (iter e))
  let E_cband := ValidEnd.filter (fun e =>
    ∃ r < R, 3 ≤ r ∧ a < (iter (runStart e)) ^ r ∧ (iter e) ^ r ≤ a)
  let E_bwin := (Finset.range b).filter (fun e =>
    0 < iter e ∧ ¬ (∀ j < W, (iter (e + j) - a % iter (e + j)) * (K * L) < iter (e + j)))
  let E_bgcd := (Finset.range b).filter (fun e =>
    0 < iter (e + W) ∧ ¬ (∀ j < W, Nat.gcd a (iter (e + j)) = Nat.gcd a (iter e)))
  let E_bu := (Finset.range b).filter (fun e =>
    0 < iter e ∧ iter e / Nat.gcd a (iter e) ≤ L ^ 2)
  let CrossBand := (Finset.range R).biUnion (fun r =>
    (Finset.range b).filter (fun t => a < (iter t) ^ r ∧ (iter (t + 1)) ^ r ≤ a))
  let E_all := GoodE ∪ E_end ∪ E_gdbl ∪ E_cband ∪ E_bwin ∪ E_bgcd ∪ E_bu
  have hE_end_le : E_end.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro e1 he1 e2 he2
    simp only [E_end, ValidEnd, Finset.mem_filter, Finset.mem_range] at he1 he2
    by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hle : iter (e2 + 1) ≤ iter (e1 + 2) :=
        OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b (e1 + 2) (e2 + 1) (by omega)
      omega
    · have hle : iter (e1 + 1) ≤ iter (e2 + 2) :=
        OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b (e2 + 2) (e1 + 1) (by omega)
      omega
  have hE_gdbl_le : E_gdbl.card ≤ L := by
    refine card_disjoint_doubling_le E_gdbl
      (fun e => Nat.gcd a (iter (runStart e))) (fun e => Nat.gcd a (iter e)) a ?_ ?_
    · intro e he
      have hv := (Finset.mem_filter.mp he).1
      have hne := (Finset.mem_filter.mp he).2
      simp only [ValidEnd, Finset.mem_filter, Finset.mem_range] at hv
      have he_pos : 0 < iter e :=
        lt_of_lt_of_le hv.2.1 (OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b e (e + 1) (by omega))
      have hs_pos : 0 < iter (runStart e) :=
        lt_of_lt_of_le he_pos (OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b (runStart e) e hv.2.2.2.1)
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
          simpa [iter] using OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b 0 e (by omega)
        omega
      exact ⟨hgs_pos, hdbl, hlt_a⟩
    · intro e1 he1 e2 he2 hlt
      have hv1 := (Finset.mem_filter.mp he1).1
      have hv2 := (Finset.mem_filter.mp he2).1
      have hsep := hdisj e1 hv1 e2 hv2 hlt
      simp only [ValidEnd, Finset.mem_filter, Finset.mem_range] at hv2
      have hs2_pos : 0 < iter (runStart e2) :=
        lt_of_lt_of_le hv2.2.1
          (OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b (runStart e2) (e2 + 1) (by omega))
      exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right a hs2_pos)
        (pierce_gcd_dvd_of_le a b e1 (runStart e2) (by omega) hs2_pos)
  have hE_cband_le : E_cband.card ≤ R := by
    have hsub : E_cband ⊆ (Finset.range R).biUnion (fun r =>
        ValidEnd.filter (fun e => a < (iter (runStart e)) ^ r ∧ (iter e) ^ r ≤ a)) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨hv, r, hrR, _, hlo, hhi⟩
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hrR, Finset.mem_filter.mpr ⟨hv, hlo, hhi⟩⟩
    have hle1 : ∀ r ∈ Finset.range R,
        (ValidEnd.filter (fun e => a < (iter (runStart e)) ^ r ∧ (iter e) ^ r ≤ a)).card ≤ 1 := by
      intro r _
      refine Finset.card_le_one.mpr ?_
      intro e1 he1 e2 he2
      rcases Finset.mem_filter.mp he1 with ⟨hv1, hc1⟩
      rcases Finset.mem_filter.mp he2 with ⟨hv2, hc2⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have hlt := hdisj e1 hv1 e2 hv2 h12
        have hle := OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b e1 (runStart e2) (by omega)
        have hpow : (iter (runStart e2)) ^ r ≤ (iter e1) ^ r := Nat.pow_le_pow_left hle r
        omega
      · have hlt := hdisj e2 hv2 e1 hv1 h21
        have hle := OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b e2 (runStart e1) (by omega)
        have hpow : (iter (runStart e1)) ^ r ≤ (iter e2) ^ r := Nat.pow_le_pow_left hle r
        omega
    calc E_cband.card
        ≤ ((Finset.range R).biUnion (fun r =>
            ValidEnd.filter (fun e => a < (iter (runStart e)) ^ r ∧ (iter e) ^ r ≤ a))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ r ∈ Finset.range R,
            (ValidEnd.filter (fun e => a < (iter (runStart e)) ^ r ∧ (iter e) ^ r ≤ a)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ Finset.range R, 1 := Finset.sum_le_sum hle1
      _ = R := by simp
  have hE_bwin_le : E_bwin.card ≤ 2 * W * K * L ^ 2 := by
    have h := OMA.R_mo_164129_R1_H1_R1_H2_R1.card_bad_drop_W_le a b K W ha hb1 hba (by omega)
    simpa [E_bwin, iter, L, Nat.mul_assoc] using h
  have hE_bgcd_le : E_bgcd.card ≤ W * L ^ 2 :=
    le_trans (card_bad_gcd_W_le a b W hba) (Nat.mul_le_mul_left W hL_le_Lsq)
  have hE_bu_le : E_bu.card ≤ L ^ 2 := card_reduced_le_bound a b (L ^ 2)
  have hCrossBand_le : CrossBand.card ≤ R := by
    have hle1 : ∀ r ∈ Finset.range R,
        ((Finset.range b).filter (fun t => a < (iter t) ^ r ∧ (iter (t + 1)) ^ r ≤ a)).card ≤ 1 := by
      intro r _
      refine Finset.card_le_one.mpr ?_
      intro i hi j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · have hle := OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b (i + 1) j (by omega)
        have hpow : (iter j) ^ r ≤ (iter (i + 1)) ^ r := Nat.pow_le_pow_left hle r
        omega
      · have hle := OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b (j + 1) i (by omega)
        have hpow : (iter i) ^ r ≤ (iter (j + 1)) ^ r := Nat.pow_le_pow_left hle r
        omega
    calc CrossBand.card
        ≤ ∑ r ∈ Finset.range R,
            ((Finset.range b).filter (fun t => a < (iter t) ^ r ∧ (iter (t + 1)) ^ r ≤ a)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ Finset.range R, 1 := Finset.sum_le_sum hle1
      _ = R := by simp
  have hBad_sub : Bad ⊆
      ((Finset.range (R + 1)).biUnion (fun j => E_all.image (fun e => runStart e - j))) ∪
      ((Finset.range (R + 1)).biUnion (fun j => CrossBand.image (fun t => t - j))) := by
    intro k hk
    simp only [Bad, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkb, huL_k, hx3_k, hwin_k, hgcd_k, hh_k, hhne_k, hnot_all⟩
    have hxk_pos : 0 < iter k := by
      by_contra h0
      have hz : iter k = 0 := by omega
      simp [hz] at huL_k
    have hpos_W : ∀ j ≤ W, 0 < iter (k + j) :=
      window_tiny_drop_pos a b k W (K * L) hKL2 hxk_pos hwin_k
    have hx_win : ∀ j ≤ R, 0 < iter (k + j) ∧ iter k < 2 * iter (k + j) :=
      OMA.R_mo_164129_R1_H1_R1_H2_R1.pierce_window_x_lt_two a b k R (K * L)
        (by omega) hKL2 hxk_pos (fun j hj => hwin_k j (by omega))
    -- Maximize drop (k + j) over j ∈ Finset.range (R + 1)
    have hne_rng : (Finset.range (R + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    obtain ⟨jstar, hjstar_mem, hjstar_max⟩ :=
      Finset.exists_max_image (Finset.range (R + 1)) (fun j => drop (k + j)) hne_rng
    have hjstar_lt : jstar < R + 1 := Finset.mem_range.mp hjstar_mem
    set t0 := k + jstar
    set hstar := drop t0
    have hhstar_ge1 : 1 ≤ hstar := by
      have hp0 : 0 < iter t0 := hpos_W jstar (by omega)
      have hmod := Nat.mod_lt a hp0
      dsimp only [hstar, drop]; omega
    have hgk_dvd_hstar : Nat.gcd a (iter k) ∣ hstar := by
      have hgt0 : Nat.gcd a (iter t0) = Nat.gcd a (iter k) := hgcd_k jstar (by omega)
      rw [← hgt0, pierce_gcd_eq_drop a (iter t0) (hpos_W jstar (by omega))]
      exact Nat.gcd_dvd_right (iter t0) hstar
    -- Simultaneous g^(r*(r-1)/2)-sharpened divided-difference bound at k
    have hdd_all : ∀ r < R, 3 ≤ r → (iter k) ^ r ≤ a →
        (Nat.gcd a (iter k)) ^ (r * (r - 1) / 2) * (iter k) ^ (r + 1) <
          2 ^ (r + 2) * (r * hstar) ^ (r * (r + 1) / 2) * a := by
      intro r hrR hr3 hxr
      have hpos_x : ∀ j ≤ r, 0 < ((fun y => if y = 0 then 0 else a % y)^[j] (iter k)) := by
        intro j hj
        rw [← OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_add a b k j]
        exact hpos_W j (by omega)
      have hh_le_x : ∀ j ≤ r,
          ((fun y => if y = 0 then 0 else a % y)^[j] (iter k)) -
            a % ((fun y => if y = 0 then 0 else a % y)^[j] (iter k)) ≤ hstar := by
        intro j hj
        rw [← OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_add a b k j]
        exact hjstar_max j (Finset.mem_range.mpr (by omega))
      have hsc := pierce_scale_divdiff a (iter k) r hstar hr3 hhstar_ge1 hxk_pos hxr
        hgk_dvd_hstar hpos_x hh_le_x
      rw [← OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_add a b k r] at hsc
      have hlt2 : iter k < 2 * iter (k + r) := (hx_win r (by omega)).2
      have hpow_lt : (iter k) ^ (r + 1) < (2 * iter (k + r)) ^ (r + 1) :=
        Nat.pow_lt_pow_left hlt2 (by omega)
      have hgk_pos : 0 < (Nat.gcd a (iter k)) ^ (r * (r - 1) / 2) :=
        pow_pos (Nat.gcd_pos_of_pos_right a hxk_pos) _
      calc (Nat.gcd a (iter k)) ^ (r * (r - 1) / 2) * (iter k) ^ (r + 1)
          < (Nat.gcd a (iter k)) ^ (r * (r - 1) / 2) * (2 * iter (k + r)) ^ (r + 1) :=
            Nat.mul_lt_mul_of_pos_left hpow_lt hgk_pos
        _ = 2 ^ (r + 1) * ((Nat.gcd a (iter k)) ^ (r * (r - 1) / 2) * (iter (k + r)) ^ (r + 1)) := by
            rw [mul_pow]; ring
        _ ≤ 2 ^ (r + 1) * (2 * (r * hstar) ^ (r * (r + 1) / 2) * a) :=
            Nat.mul_le_mul_left _ hsc
        _ = 2 ^ (r + 2) * (r * hstar) ^ (r * (r + 1) / 2) * a := by
            rw [pow_succ]; ring
    have hhk_lt_hstar : drop k < hstar := by
      push Not at hnot_all
      obtain ⟨r0, hr0R, hr03, hxr0, hge_r0⟩ := hnot_all
      have hlt_r0 := hdd_all r0 hr0R hr03 hxr0
      by_contra hle
      dsimp only [drop] at hle
      have hle' : hstar ≤ iter k - a % iter k := by omega
      have h1 : (r0 * hstar) ^ (r0 * (r0 + 1) / 2) ≤
          (r0 * (iter k - a % iter k)) ^ (r0 * (r0 + 1) / 2) :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left r0 hle') _
      have h2 : 2 ^ (r0 + 2) * (r0 * hstar) ^ (r0 * (r0 + 1) / 2) * a ≤
          2 ^ (r0 + 2) * (r0 * (iter k - a % iter k)) ^ (r0 * (r0 + 1) / 2) * a :=
        Nat.mul_le_mul_right a (Nat.mul_le_mul_left _ h1)
      omega
    have hjstar_pos : 1 ≤ jstar := by
      by_contra h0
      have hz : jstar = 0 := by omega
      have : hstar = drop k := by simp [hstar, t0, hz]
      omega
    -- Construct left endpoint s in [k + 1, t0]
    let LeftSet := (Finset.Icc (k + 1) t0).filter (fun u => ∀ v, u ≤ v → v ≤ t0 → drop v = hstar)
    have hLeft_ne : LeftSet.Nonempty := ⟨t0, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, fun v hv1 hv2 => by
        have hv_eq : v = t0 := by omega
        rw [hv_eq]⟩⟩
    set s := LeftSet.min' hLeft_ne
    have hs_mem : s ∈ LeftSet := Finset.min'_mem LeftSet hLeft_ne
    have hs_lo : k + 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs_mem).1).1
    have hs_hi : s ≤ t0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs_mem).1).2
    have hs_all : ∀ v, s ≤ v → v ≤ t0 → drop v = hstar := (Finset.mem_filter.mp hs_mem).2
    have hs_prev : drop (s - 1) ≠ hstar := by
      by_cases hsk : s = k + 1
      · rw [show s - 1 = k by omega]; exact ne_of_lt hhk_lt_hstar
      · intro heq
        have hmem_prev : s - 1 ∈ LeftSet := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          intro v hv1 hv2
          by_cases hvs : v = s - 1
          · subst hvs; exact heq
          · exact hs_all v (by omega) hv2
        have hle := Finset.min'_le LeftSet (s - 1) hmem_prev
        omega
    -- Check if any band r < R was crossed between k and s
    by_cases hcross_ks : ∃ r < R, 3 ≤ r ∧ a < (iter k) ^ r ∧ (iter s) ^ r ≤ a
    · obtain ⟨r0, hr0R, _, hgt_k, hle_s⟩ := hcross_ks
      obtain ⟨j1, hj1_lt, hj1_le, hj1_min⟩ :=
        exists_first_not_pred (fun j => a < (iter (k + j)) ^ r0) (s - k + 1)
          ⟨s - k, by omega, by rw [show k + (s - k) = s by omega]; exact Nat.not_lt.mpr hle_s⟩
      have hj1_pos : 1 ≤ j1 := by
        by_contra h0
        have hz : j1 = 0 := by omega
        subst hz; simp at hj1_le; omega
      set t := k + (j1 - 1)
      have ht_pos : 0 < iter t := hpos_W (j1 - 1) (by omega)
      have ht_lt_b : t < b := by
        have hle : iter t + t ≤ b :=
          OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_pos_add_le_b a b t ht_pos
        omega
      have ht_mem : t ∈ CrossBand := by
        refine Finset.mem_biUnion.mpr ⟨r0, Finset.mem_range.mpr hr0R,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_lt_b, hj1_min (j1 - 1) (by omega), ?_⟩⟩
        rw [show t + 1 = k + j1 by omega]
        exact Nat.not_lt.mp hj1_le
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j1 - 1, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨t, ht_mem, by omega⟩⟩)
    · push Not at hcross_ks
      -- Construct right endpoint e >= t0
      have ht0_lt_b : t0 < b := by
        have ht0_pos : 0 < iter t0 := hpos_W jstar (by omega)
        have hle : iter t0 + t0 ≤ b :=
          OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_pos_add_le_b a b t0 ht0_pos
        omega
      let RightSet := (Finset.Ico t0 b).filter (fun u =>
        ∀ v, t0 ≤ v → v ≤ u → 0 < iter (v + 1) ∧ drop v = hstar)
      have hRight_ne : RightSet.Nonempty := ⟨t0, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨le_rfl, ht0_lt_b⟩, fun v hv1 hv2 => by
          have hv_eq : v = t0 := by omega
          rw [hv_eq]
          exact ⟨by simpa [t0, Nat.add_assoc] using hpos_W (jstar + 1) (by omega), rfl⟩⟩⟩
      set e := RightSet.max' hRight_ne
      have he_mem : e ∈ RightSet := Finset.max'_mem RightSet hRight_ne
      have he_lo : t0 ≤ e := (Finset.mem_Ico.mp (Finset.mem_filter.mp he_mem).1).1
      have he_lt_b : e < b := (Finset.mem_Ico.mp (Finset.mem_filter.mp he_mem).1).2
      have he_all : ∀ v, t0 ≤ v → v ≤ e → 0 < iter (v + 1) ∧ drop v = hstar :=
        (Finset.mem_filter.mp he_mem).2
      have he_drop : drop e = hstar := (he_all e he_lo le_rfl).2
      have he1_pos : 0 < iter (e + 1) := (he_all e he_lo le_rfl).1
      have hse_all : ∀ v, s ≤ v → v ≤ e → 0 < iter (v + 1) ∧ drop v = hstar := by
        intro v hv1 hv2
        by_cases hvt : v ≤ t0
        · refine ⟨?_, hs_all v hv1 hvt⟩
          exact lt_of_lt_of_le he1_pos
            (OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b (v + 1) (e + 1) (by omega))
        · exact he_all v (by omega) hv2
      have he_max_exit : iter (e + 2) = 0 ∨ drop (e + 1) ≠ hstar := by
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨he2_ne, hde1_eq⟩
        have he2_pos : 0 < iter (e + 2) := Nat.pos_of_ne_zero he2_ne
        have he1_lt_b : e + 1 < b := by
          have hle : iter (e + 1) + (e + 1) ≤ b :=
            OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_pos_add_le_b a b (e + 1) he1_pos
          omega
        have hmem_next : e + 1 ∈ RightSet := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, he1_lt_b⟩, ?_⟩
          intro v hv1 hv2
          by_cases hve : v = e + 1
          · subst hve; exact ⟨he2_pos, hde1_eq⟩
          · exact he_all v hv1 (by omega)
        have hle := Finset.le_max' RightSet (e + 1) hmem_next
        omega
      have hrs_eq : runStart e = s :=
        hrunStart_eq e s (by omega) (by omega) (by rwa [he_drop])
          (fun v hv1 hv2 => by rw [he_drop]; exact (hse_all v hv1 hv2).2)
      have he_valid : e ∈ ValidEnd := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he_lt_b, he1_pos, by omega, by omega,
          by rw [hrs_eq, he_drop]; exact hs_prev, ?_, ?_⟩
        · intro v hv1 hv2
          rw [hrs_eq] at hv1
          rw [he_drop]; exact hse_all v hv1 hv2
        · rw [he_drop]; exact he_max_exit
      have hhe_in_Eall : e ∈ E_all := by
        have he_pos : 0 < iter e :=
          lt_of_lt_of_le he1_pos (OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b e (e + 1) (by omega))
        by_cases h1 : iter (e + 2) = 0
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he_valid, h1⟩))))))
        · by_cases h2 : Nat.gcd a (iter s) ≠ Nat.gcd a (iter e)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he_valid, by rwa [hrs_eq]⟩)))))
          · push Not at h2
            by_cases h3 : ∃ r < R, 3 ≤ r ∧ a < (iter s) ^ r ∧ (iter e) ^ r ≤ a
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he_valid, by rwa [hrs_eq]⟩))))
            · push Not at h3
              by_cases h4 : ∀ j < W, (iter (e + j) - a % iter (e + j)) * (K * L) < iter (e + j)
              · have hpos_eW : ∀ j ≤ W, 0 < iter (e + j) :=
                  window_tiny_drop_pos a b e W (K * L) hKL2 he_pos h4
                by_cases h5 : ∀ j < W, Nat.gcd a (iter (e + j)) = Nat.gcd a (iter e)
                · by_cases h6 : iter e / Nat.gcd a (iter e) ≤ L ^ 2
                  · exact Finset.mem_union_right _
                      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he_lt_b, he_pos, h6⟩)
                  · push Not at h6
                    -- e ∈ GoodE!
                    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_)))))
                    have hstep_e1 : iter (e + 1) = a % iter e :=
                      OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_succ_of_pos a b e he_pos
                    have he_drop' : iter e - a % iter e = hstar := he_drop
                    have hne_drop_e : a % iter e - a % (a % iter e) ≠ iter e - a % iter e := by
                      rw [he_drop', ← hstep_e1]
                      rcases he_max_exit with hz | hdne
                      · exact absurd hz h1
                      · exact hdne
                    have hh_e : H < iter e - a % iter e := by
                      rw [he_drop']
                      exact lt_trans hh_k hhk_lt_hstar
                    have hxe_le_xk : iter e ≤ iter k :=
                      OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b k e (by omega)
                    have hxe3 : (iter e) ^ 3 ≤ a := le_trans (Nat.pow_le_pow_left hxe_le_xk 3) hx3_k
                    have hge_eq_gk : Nat.gcd a (iter e) = Nat.gcd a (iter k) := by
                      have hgs_eq_gk : Nat.gcd a (iter s) = Nat.gcd a (iter k) := by
                        have h := hgcd_k (s - k) (by omega)
                        rwa [show k + (s - k) = s by omega] at h
                      exact h2.symm.trans hgs_eq_gk
                    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he_lt_b,
                      h6, hxe3, h4, h5, hh_e, hne_drop_e,
                      pierce_dvd_add_drop a (iter e) he_pos,
                      pierce_gcd_le_drop a (iter e) he_pos, ?_⟩
                    intro r hrR hr3 hxer
                    have hxsr : (iter s) ^ r ≤ a := by
                      by_contra hgt_s
                      have := h3 r hrR hr3 (by omega)
                      omega
                    have hxkr : (iter k) ^ r ≤ a := by
                      by_contra hgt_k
                      have := hcross_ks r hrR hr3 (by omega)
                      omega
                    have hdd_r := hdd_all r hrR hr3 hxkr
                    have hpow_le : (iter e) ^ (r + 1) ≤ (iter k) ^ (r + 1) :=
                      Nat.pow_le_pow_left hxe_le_xk (r + 1)
                    rw [hge_eq_gk, he_drop']
                    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow_le) hdd_r
                · exact Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he_lt_b, hpos_eW W le_rfl, h5⟩))
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he_lt_b, he_pos, h4⟩)))
      refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨s - k, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨e, hhe_in_Eall, by rw [hrs_eq]; omega⟩⟩)
  have hEall_card : E_all.card ≤ GoodE.card + (2 * W * K + W + R + 3) * L ^ 2 := by
    have u1 := Finset.card_union_le (GoodE ∪ E_end ∪ E_gdbl ∪ E_cband ∪ E_bwin ∪ E_bgcd) E_bu
    have u2 := Finset.card_union_le (GoodE ∪ E_end ∪ E_gdbl ∪ E_cband ∪ E_bwin) E_bgcd
    have u3 := Finset.card_union_le (GoodE ∪ E_end ∪ E_gdbl ∪ E_cband) E_bwin
    have u4 := Finset.card_union_le (GoodE ∪ E_end ∪ E_gdbl) E_cband
    have u5 := Finset.card_union_le (GoodE ∪ E_end) E_gdbl
    have u6 := Finset.card_union_le GoodE E_end
    have hR_le : R ≤ R * L ^ 2 := Nat.le_mul_of_pos_right R hLsq1
    have hrew : (2 * W * K + W + R + 3) * L ^ 2 =
        2 * W * K * L ^ 2 + W * L ^ 2 + R * L ^ 2 + 3 * L ^ 2 := by ring
    change (GoodE ∪ E_end ∪ E_gdbl ∪ E_cband ∪ E_bwin ∪ E_bgcd ∪ E_bu).card ≤
      GoodE.card + (2 * W * K + W + R + 3) * L ^ 2
    omega
  have hb1 : ((Finset.range (R + 1)).biUnion (fun j => E_all.image (fun e => runStart e - j))).card ≤
      (R + 1) * E_all.card := by
    calc ((Finset.range (R + 1)).biUnion (fun j => E_all.image (fun e => runStart e - j))).card
        ≤ ∑ j ∈ Finset.range (R + 1), (E_all.image (fun e => runStart e - j)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range (R + 1), E_all.card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = (R + 1) * E_all.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hb2 : ((Finset.range (R + 1)).biUnion (fun j => CrossBand.image (fun t => t - j))).card ≤
      (R + 1) * (R * L ^ 2) := by
    have hR_le : R ≤ R * L ^ 2 := Nat.le_mul_of_pos_right R hLsq1
    calc ((Finset.range (R + 1)).biUnion (fun j => CrossBand.image (fun t => t - j))).card
        ≤ ∑ j ∈ Finset.range (R + 1), (CrossBand.image (fun t => t - j)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range (R + 1), CrossBand.card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = (R + 1) * CrossBand.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ (R + 1) * R := Nat.mul_le_mul_left _ hCrossBand_le
      _ ≤ (R + 1) * (R * L ^ 2) := Nat.mul_le_mul_left _ hR_le
  have htot := Finset.card_le_card hBad_sub
  have hu := Finset.card_union_le
    ((Finset.range (R + 1)).biUnion (fun j => E_all.image (fun e => runStart e - j)))
    ((Finset.range (R + 1)).biUnion (fun j => CrossBand.image (fun t => t - j)))
  have hstep1 : (R + 1) * E_all.card ≤
      (R + 1) * (GoodE.card + (2 * W * K + W + R + 3) * L ^ 2) :=
    Nat.mul_le_mul_left _ hEall_card
  have hrew : (R + 1) * (GoodE.card + (2 * W * K + W + R + 3) * L ^ 2) + (R + 1) * (R * L ^ 2) =
      (R + 1) * (GoodE.card + (2 * W * K + W + 2 * R + 3) * L ^ 2) := by ring
  change Bad.card ≤ (R + 1) * (GoodE.card + (2 * W * K + W + 2 * R + 3) * L ^ 2)
  omega

theorem main : H1 → H2 → OMA.R_mo_164129_R1_H1_R1_H2_R1.H1 := by
  intro hH1 hH2
  obtain ⟨H1, hH1_1, K1, hK1, W1, hW1, C1, hC1⟩ := hH1
  obtain ⟨R2, hR2, H2, hH2_1, K2, hK2, W2, hW2, C2, hC2⟩ := hH2
  set R := R2
  set H := max H1 H2
  set K := max (max K1 K2) (2 * R + 4)
  set W := max (max W1 W2) (R + 3)
  have hR4 : 4 ≤ R := hR2
  have hH1' : 1 ≤ H := le_trans hH1_1 (le_max_left _ _)
  have hK_ge : 2 * R + 4 ≤ K := le_max_right _ _
  have hK1' : 1 ≤ K := by omega
  have hW_ge : R + 3 ≤ W := le_max_right _ _
  have hW1' : 1 ≤ W := by omega
  have hK_ge1 : K1 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK_ge2 : K2 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hW_ge1 : W1 ≤ W := le_trans (le_max_left _ _) (le_max_left _ _)
  have hW_ge2 : W2 ≤ W := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨R, hR4, H, hH1', K, hK1', W, hW1',
    (R + 2) * (C1 + C2) + (R + 1) * (2 * W * K + W + 2 * R + 3) + W + 1, ?_⟩
  intro a b ha hb1 hba
  set iter : ℕ → ℕ := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  set L := Nat.log 2 a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this; exact this
  have hL_le_Lsq : L ≤ L ^ 2 := by nlinarith only [hL2]
  have hKL2 : 2 ≤ K * L := by
    have : (2 * R + 4) * 2 ≤ K * L := Nat.mul_le_mul hK_ge hL2; omega
  let Target := (Finset.range b).filter (fun k =>
    let x := iter k
    let h := x - a % x
    let h_next := a % x - a % (a % x)
    L ^ 2 < x ∧ x ^ 3 ≤ a ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      H < h ∧ h_next ≠ h ∧
      (∀ r < R, 3 ≤ r →
        a < x ^ (r + 1) → x ^ r ≤ a →
        x ^ (r + 1) < 2 ^ (r + 2) * (r * h) ^ (r * (r + 1) / 2) * a))
  let GoodAll := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k / Nat.gcd a (iter k) ∧ (iter k) ^ 3 ≤ a ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)) ∧
      H < iter k - a % iter k ∧
      a % iter k - a % (a % iter k) ≠ iter k - a % iter k ∧
      iter k ∣ (a + (iter k - a % iter k)) ∧
      Nat.gcd a (iter k) ≤ iter k - a % iter k ∧
      (∀ r < R, 3 ≤ r → (iter k) ^ r ≤ a →
        (Nat.gcd a (iter k)) ^ (r * (r - 1) / 2) * (iter k) ^ (r + 1) <
          2 ^ (r + 2) * (r * (iter k - a % iter k)) ^ (r * (r + 1) / 2) * a))
  let BadDD := (Finset.range b).filter (fun k =>
    L ^ 2 < iter k / Nat.gcd a (iter k) ∧ (iter k) ^ 3 ≤ a ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)) ∧
      H < iter k - a % iter k ∧
      a % iter k - a % (a % iter k) ≠ iter k - a % iter k ∧
      ¬ (∀ r < R, 3 ≤ r → (iter k) ^ r ≤ a →
        (Nat.gcd a (iter k)) ^ (r * (r - 1) / 2) * (iter k) ^ (r + 1) <
          2 ^ (r + 2) * (r * (iter k - a % iter k)) ^ (r * (r + 1) / 2) * a))
  let BadLowU := (Finset.range b).filter (fun k =>
    0 < iter k ∧ iter k / Nat.gcd a (iter k) ≤ L ^ 2)
  let BadGcd := (Finset.range b).filter (fun k =>
    0 < iter (k + W) ∧ ¬ (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)))
  change Target.card ≤
    ((R + 2) * (C1 + C2) + (R + 1) * (2 * W * K + W + 2 * R + 3) + W + 1) * L ^ 2
  have hGoodAll_le : GoodAll.card ≤ (C1 + C2) * L ^ 2 := by
    let G1 := GoodAll.filter (fun k => a < (iter k) ^ 4)
    let G2 := GoodAll.filter (fun k => (iter k) ^ 4 ≤ a)
    have hG1_le : G1.card ≤ C1 * L ^ 2 := by
      refine le_trans (Finset.card_le_card ?_) (hC1 a b ha hb1 hba)
      intro k hk
      simp only [G1, GoodAll, Finset.mem_filter, Finset.mem_range] at hk
      rcases hk with ⟨⟨hkb, huL, hx3, hwin, hgcd, hh, hhne, hdvd, hgle, hdd⟩, hx4⟩
      have hr3 := hdd 3 (by omega) le_rfl hx3
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, huL, hx4, hx3,
        fun j hj => lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L hK_ge1))
          (hwin j (by omega)),
        fun j hj => hgcd j (by omega),
        lt_of_le_of_lt (le_max_left H1 H2) hh, hhne, hdvd, hgle, ?_⟩
      simpa using hr3
    have hG2_le : G2.card ≤ C2 * L ^ 2 := by
      refine le_trans (Finset.card_le_card ?_) (hC2 a b ha hb1 hba)
      intro k hk
      simp only [G2, GoodAll, Finset.mem_filter, Finset.mem_range] at hk
      rcases hk with ⟨⟨hkb, huL, _, hwin, hgcd, hh, hhne, hdvd, hgle, hdd⟩, hx4⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, huL, hx4,
        fun j hj => lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L hK_ge2))
          (hwin j (by omega)),
        fun j hj => hgcd j (by omega),
        lt_of_le_of_lt (le_max_right H1 H2) hh, hhne, hdvd, hgle, hdd⟩
    have hsubG : GoodAll ⊆ G1 ∪ G2 := by
      intro k hk
      by_cases hx4 : a < (iter k) ^ 4
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, hx4⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, by omega⟩)
    have hcardG := Finset.card_le_card hsubG
    have huG := Finset.card_union_le G1 G2
    have hrew : (C1 + C2) * L ^ 2 = C1 * L ^ 2 + C2 * L ^ 2 := by ring
    omega
  have hBadDD_le : BadDD.card ≤
      (R + 1) * ((C1 + C2) * L ^ 2 + (2 * W * K + W + 2 * R + 3) * L ^ 2) := by
    have h1 := elim_bad_gcd_divdiff a b R H K W ha hb1 hba hR4 hH1' hK_ge hW_ge
    exact le_trans h1 (Nat.mul_le_mul_left (R + 1) (Nat.add_le_add_right hGoodAll_le _))
  have hBadLowU_le : BadLowU.card ≤ L ^ 2 := card_reduced_le_bound a b (L ^ 2)
  have hBadGcd_le : BadGcd.card ≤ W * L ^ 2 :=
    le_trans (card_bad_gcd_W_le a b W hba) (Nat.mul_le_mul_left W hL_le_Lsq)
  have hcover : Target ⊆ GoodAll ∪ BadDD ∪ BadLowU ∪ BadGcd := by
    intro k hk
    simp only [Target, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkb, hxL, hx3, hwin, hh, hhne, _⟩
    have hxk_pos : 0 < iter k := by omega
    have hpos_W : ∀ j ≤ W, 0 < iter (k + j) :=
      window_tiny_drop_pos a b k W (K * L) hKL2 hxk_pos hwin
    by_cases hu : iter k / Nat.gcd a (iter k) ≤ L ^ 2
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxk_pos, hu⟩))
    · push Not at hu
      by_cases hgcd : ∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)
      · by_cases hdd : ∀ r < R, 3 ≤ r → (iter k) ^ r ≤ a →
            (Nat.gcd a (iter k)) ^ (r * (r - 1) / 2) * (iter k) ^ (r + 1) <
              2 ^ (r + 2) * (r * (iter k - a % iter k)) ^ (r * (r + 1) / 2) * a
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hu, hx3, hwin, hgcd, hh, hhne,
              pierce_dvd_add_drop a (iter k) hxk_pos,
              pierce_gcd_le_drop a (iter k) hxk_pos, hdd⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hu, hx3, hwin, hgcd, hh, hhne, hdd⟩)))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hpos_W W le_rfl, hgcd⟩)
  have htot := Finset.card_le_card hcover
  have hu1 := Finset.card_union_le (GoodAll ∪ BadDD ∪ BadLowU) BadGcd
  have hu2 := Finset.card_union_le (GoodAll ∪ BadDD) BadLowU
  have hu3 := Finset.card_union_le GoodAll BadDD
  have hrew : ((R + 2) * (C1 + C2) + (R + 1) * (2 * W * K + W + 2 * R + 3) + W + 1) * L ^ 2 =
      (C1 + C2) * L ^ 2 + (R + 1) * ((C1 + C2) * L ^ 2 + (2 * W * K + W + 2 * R + 3) * L ^ 2) +
        L ^ 2 + W * L ^ 2 := by ring
  omega

end OMA.R_mo_164129_R1_H1_R1_H2_R1_H1_R1
