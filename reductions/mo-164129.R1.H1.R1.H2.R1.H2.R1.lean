import OMAReductions.R_mo_164129_R1_H1_R1_H2_R1

-- Reduction mo-164129.R1.H1.R1.H2.R1.H2.R1 of step mo-164129.R1.H1.R1.H2.R1.H2
-- Credit: @MatthewTomas
-- Unconditionally proves four structural theorems on the constant-drop low-half leaf:
--   1. Strict Reduced-State Monotonicity (u_k = x_k / gcd(a, x_k) > L^2, card <= L^2) AND
--      Constant-GCD Window Collapse (gcd(a, x_k) changes at most L = log_2 a times in the
--      entire orbit, eliminating non-constant-GCD W-windows in <= W * L steps).
--   2. Exact GCD Identity (gcd(a, x_k) = gcd(x_k, h_k)), Reduced Coprimality
--      (Nat.Coprime (x_k / gcd(a, x_k)) (h_k / gcd(a, x_k))), and Exact Equal-Drop Product
--      Divisibility (x_k * (x_k - h_k) | gcd(a, x_k) * (a + h_k)).
--   3. Exact Constant-Drop Plateau-Tail Charging: collapses ALL short constant-drop plateaus
--      (length <= S2 + 1) by factor <= S2 onto exact plateau-exit tails H1
--      (h_next = h and h_next2 != h), carrying the sharp reduced-state envelope
--      x^(S1+1) < 2^(S1+1) * S1! * gcd(a, x)^S1 * (a + h).
--   4. Persistent (S2+1)-Step Constant-Drop Plateaus H2: carrying full simultaneous AP
--      divisibility (forall j <= S2, (x - j * h) | (a + h)) and the S2-step factorial-GCD
--      envelope x^(S2+1) < 2^(S2+1) * S2! * gcd(a, x)^S2 * (a + h).

namespace OMA.R_mo_164129_R1_H1_R1_H2_R1_H2_R1

/-- Exact constant-drop plateau tails (h_next = h, h_next2 != h) with reduced state
    x / gcd(a, x) > L^2, W-step tiny-drop and constant-GCD windows, coprime reduced
    state and drop, equal-drop product divisibility x * (x - h) | gcd(a, x) * (a + h),
    and the S-step factorial-GCD envelope. -/
def H1 : Prop :=
  ∃ S : ℕ, 1 ≤ S ∧ ∃ H : ℕ, 1 ≤ H ∧ ∃ K : ℕ, 1 ≤ K ∧ ∃ W : ℕ, 1 ≤ W ∧ ∃ C : ℕ,
    ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
      ((Finset.range b).filter (fun k =>
        let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
        let x := iter k
        let L := Nat.log 2 a
        let h := x - a % x
        let h_next := a % x - a % (a % x)
        let h_next2 := a % (a % x) - a % (a % (a % x))
        L ^ 2 < x / Nat.gcd a x ∧ x ^ 3 ≤ a ∧
          (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a x) ∧
          H < h ∧ h_next = h ∧ h_next2 ≠ h ∧
          Nat.Coprime (x / Nat.gcd a x) (h / Nat.gcd a x) ∧
          x * (x - h) ∣ Nat.gcd a x * (a + h) ∧
          x ^ (S + 1) < 2 ^ (S + 1) * Nat.factorial S * (Nat.gcd a x) ^ S * (a + h))).card ≤
      C * (Nat.log 2 a) ^ 2

/-- Persistent (S+1)-step constant-drop plateaus (forall j <= S, drop (k + j) = h) with
    reduced state x / gcd(a, x) > L^2, W-step tiny-drop and constant-GCD windows, coprime
    reduced state and drop, simultaneous AP divisibility (forall j <= S, (x - j * h) | (a + h)),
    and the S-step factorial-GCD envelope. -/
def H2 : Prop :=
  ∃ S : ℕ, 1 ≤ S ∧ ∃ H : ℕ, 1 ≤ H ∧ ∃ K : ℕ, 1 ≤ K ∧ ∃ W : ℕ, 1 ≤ W ∧ ∃ C : ℕ,
    ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
      ((Finset.range b).filter (fun k =>
        let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
        let x := iter k
        let L := Nat.log 2 a
        let h := x - a % x
        L ^ 2 < x / Nat.gcd a x ∧ x ^ 3 ≤ a ∧
          (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a x) ∧
          H < h ∧
          (∀ j ≤ S, iter (k + j) - a % iter (k + j) = h) ∧
          (∀ j ≤ S, (x - j * h) ∣ (a + h)) ∧
          Nat.Coprime (x / Nat.gcd a x) (h / Nat.gcd a x) ∧
          x ^ (S + 1) < 2 ^ (S + 1) * Nat.factorial S * (Nat.gcd a x) ^ S * (a + h))).card ≤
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

lemma pierce_coprime_reduced (a x : ℕ) (hx : 0 < x) :
    Nat.Coprime (x / Nat.gcd a x) ((x - a % x) / Nat.gcd a x) := by
  have hg_eq : Nat.gcd a x = Nat.gcd x (x - a % x) := pierce_gcd_eq_drop a x hx
  have hg_pos : 0 < Nat.gcd x (x - a % x) := hg_eq ▸ Nat.gcd_pos_of_pos_right a hx
  rw [hg_eq]
  exact Nat.coprime_div_gcd_div_gcd hg_pos

lemma pierce_equal_drop_prod_dvd (a x : ℕ) (hx : 0 < x) (hx1 : 0 < a % x)
    (heq : a % x - a % (a % x) = x - a % x) :
    x * (x - (x - a % x)) ∣ Nat.gcd a x * (a + (x - a % x)) := by
  set h := x - a % x
  have hmod : a % x < x := Nat.mod_lt a hx
  have hx1_eq : x - h = a % x := by omega
  have hd0 : x ∣ (a + h) := pierce_dvd_add_drop a x hx
  have hd1 : (x - h) ∣ (a + h) := by
    rw [hx1_eq, ← heq]
    exact pierce_dvd_add_drop a (a % x) hx1
  set g := Nat.gcd a x
  have hg_eq : g = Nat.gcd x h := pierce_gcd_eq_drop a x hx
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hx
  set u := x / g
  set v := h / g
  have hgu : g * u = x := Nat.mul_div_cancel' (Nat.gcd_dvd_right a x)
  have hgv : g * v = h := Nat.mul_div_cancel' (hg_eq ▸ Nat.gcd_dvd_right x h)
  have hcop : Nat.Coprime u v := pierce_coprime_reduced a x hx
  have hg_dvd_ah : g ∣ (a + h) := dvd_trans (Nat.gcd_dvd_right a x) hd0
  set M := (a + h) / g
  have hgM : g * M = a + h := Nat.mul_div_cancel' hg_dvd_ah
  have hvu_lt : v < u := by
    have : g * v < g * u := by rw [hgv, hgu]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hcop_sub : Nat.Coprime u (u - v) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.dvd_one.mp
    have hd_u : Nat.gcd u (u - v) ∣ u := Nat.gcd_dvd_left u (u - v)
    have hd_sub : Nat.gcd u (u - v) ∣ (u - v) := Nat.gcd_dvd_right u (u - v)
    have hsum : u = (u - v) + v := by omega
    have hd_v : Nat.gcd u (u - v) ∣ v := (Nat.dvd_add_right hd_sub).mp (hsum ▸ hd_u)
    have hd_uv : Nat.gcd u (u - v) ∣ Nat.gcd u v := Nat.dvd_gcd hd_u hd_v
    rwa [hcop.gcd_eq_one] at hd_uv
  have hu_dvd_M : u ∣ M := (Nat.mul_dvd_mul_iff_left hg_pos).mp (by rw [hgu, hgM]; exact hd0)
  have huv_dvd_M : (u - v) ∣ M := by
    have hfac : g * (u - v) = x - h := by rw [Nat.mul_sub_left_distrib, hgu, hgv]
    exact (Nat.mul_dvd_mul_iff_left hg_pos).mp (by rw [hfac, hgM]; exact hd1)
  have hprod_dvd : u * (u - v) ∣ M := hcop_sub.mul_dvd_of_dvd_of_dvd hu_dvd_M huv_dvd_M
  have hmul_dvd : g ^ 2 * (u * (u - v)) ∣ g ^ 2 * M := Nat.mul_dvd_mul_left (g ^ 2) hprod_dvd
  have hlhs : g ^ 2 * (u * (u - v)) = x * (x - h) := by
    have hfac : g * (u - v) = x - h := by rw [Nat.mul_sub_left_distrib, hgu, hgv]
    calc g ^ 2 * (u * (u - v)) = (g * u) * (g * (u - v)) := by ring
      _ = x * (x - h) := by rw [hgu, hfac]
  have hrhs : g ^ 2 * M = g * (a + h) := by
    calc g ^ 2 * M = g * (g * M) := by ring
      _ = g * (a + h) := by rw [hgM]
  rwa [hlhs, hrhs] at hmul_dvd

lemma pierce_const_drop_ap_dvd (a x h S : ℕ)
    (hx_pos : ∀ j ≤ S, 0 < ((fun y => if y = 0 then 0 else a % y)^[j] x))
    (hconst : ∀ j ≤ S,
      ((fun y => if y = 0 then 0 else a % y)^[j] x) -
        a % ((fun y => if y = 0 then 0 else a % y)^[j] x) = h) :
    ∀ j ≤ S, (x - j * h) ∣ (a + h) := by
  have hx_eq : ∀ j ≤ S, ((fun y => if y = 0 then 0 else a % y)^[j] x) = x - j * h := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj_pos := hx_pos j (by omega)
      have hprev := ih (by omega)
      have hsucc := OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_succ_of_pos a x j hj_pos
      have hdrop := hconst j (by omega)
      have hmod_lt := Nat.mod_lt a hj_pos
      rw [hsucc]
      have hsub1 : a % ((fun y => if y = 0 then 0 else a % y)^[j] x) =
          ((fun y => if y = 0 then 0 else a % y)^[j] x) - h := by omega
      rw [hsub1, hprev, Nat.succ_mul]
      omega
  intro j hj
  have hj_pos := hx_pos j hj
  have hxj := hx_eq j hj
  have hd := pierce_dvd_add_drop a ((fun y => if y = 0 then 0 else a % y)^[j] x) hj_pos
  rw [hconst j hj, hxj] at hd
  exact hd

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

lemma elim_short_const_drop_H2 (a b S1 S2 H K W W1 : ℕ)
    (ha : 4 ≤ a) (_hS1 : 1 ≤ S1) (_hS2 : 1 ≤ S2) (hK : 1 ≤ K) (hW : W1 + S2 + 3 ≤ W) :
    let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
    let L := Nat.log 2 a
    ((Finset.range b).filter (fun k =>
      let x := iter k
      let h := x - a % x
      let h_next := a % x - a % (a % x)
      L ^ 2 < x / Nat.gcd a x ∧ x ^ 3 ≤ a ∧
        (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
        (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a x) ∧
        H < h ∧ h_next = h ∧
        x ^ (S1 + 1) < 2 ^ (S1 + 1) * Nat.factorial S1 * (Nat.gcd a x) ^ S1 * (a + h) ∧
        ¬ (∀ j ≤ S2, iter (k + j) - a % iter (k + j) = h))).card ≤
      S2 * ((Finset.range b).filter (fun m =>
        let x := iter m
        let h := x - a % x
        let h_next := a % x - a % (a % x)
        let h_next2 := a % (a % x) - a % (a % (a % x))
        L ^ 2 < x / Nat.gcd a x ∧ x ^ 3 ≤ a ∧
          (∀ j < W1, (iter (m + j) - a % iter (m + j)) * (K * L) < iter (m + j)) ∧
          (∀ j < W1, Nat.gcd a (iter (m + j)) = Nat.gcd a x) ∧
          H < h ∧ h_next = h ∧ h_next2 ≠ h ∧
          Nat.Coprime (x / Nat.gcd a x) (h / Nat.gcd a x) ∧
          x * (x - h) ∣ Nat.gcd a x * (a + h) ∧
          x ^ (S1 + 1) < 2 ^ (S1 + 1) * Nat.factorial S1 * (Nat.gcd a x) ^ S1 * (a + h))).card +
      S2 := by
  dsimp only
  set iter : ℕ → ℕ := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  set L := Nat.log 2 a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this; exact this
  have hKL2 : 2 ≤ K * L := by
    have : 1 * 2 ≤ K * L := Nat.mul_le_mul hK hL2; omega
  let Short := (Finset.range b).filter (fun k =>
    let x := iter k
    let h := x - a % x
    let h_next := a % x - a % (a % x)
    L ^ 2 < x / Nat.gcd a x ∧ x ^ 3 ≤ a ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a x) ∧
      H < h ∧ h_next = h ∧
      x ^ (S1 + 1) < 2 ^ (S1 + 1) * Nat.factorial S1 * (Nat.gcd a x) ^ S1 * (a + h) ∧
      ¬ (∀ j ≤ S2, iter (k + j) - a % iter (k + j) = h))
  let Tail := (Finset.range b).filter (fun m =>
    let x := iter m
    let h := x - a % x
    let h_next := a % x - a % (a % x)
    let h_next2 := a % (a % x) - a % (a % (a % x))
    L ^ 2 < x / Nat.gcd a x ∧ x ^ 3 ≤ a ∧
      (∀ j < W1, (iter (m + j) - a % iter (m + j)) * (K * L) < iter (m + j)) ∧
      (∀ j < W1, Nat.gcd a (iter (m + j)) = Nat.gcd a x) ∧
      H < h ∧ h_next = h ∧ h_next2 ≠ h ∧
      Nat.Coprime (x / Nat.gcd a x) (h / Nat.gcd a x) ∧
      x * (x - h) ∣ Nat.gcd a x * (a + h) ∧
      x ^ (S1 + 1) < 2 ^ (S1 + 1) * Nat.factorial S1 * (Nat.gcd a x) ^ S1 * (a + h))
  let CrossU := (Finset.range b).filter (fun t =>
    L ^ 2 < iter t / Nat.gcd a (iter t) ∧
      iter (t + 1) / Nat.gcd a (iter (t + 1)) ≤ L ^ 2)
  change Short.card ≤ S2 * Tail.card + S2
  have hsub : Short ⊆ (Finset.range S2).biUnion (fun j =>
      (Tail ∪ CrossU).image (fun e => e - j)) := by
    intro k hk
    simp only [Short, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨_, huL, hx3, hwin, hgcd, hhH, hheq, hfgcd, hnot_all⟩
    have hxk_pos : 0 < iter k := by
      by_contra h0
      have hz : iter k = 0 := by omega
      simp [hz] at huL
    have hpos_W : ∀ j ≤ W, 0 < iter (k + j) :=
      window_tiny_drop_pos a b k W (K * L) hKL2 hxk_pos hwin
    set h := iter k - a % iter k
    push Not at hnot_all
    obtain ⟨j_ex, hj_ex_le, hj_ex_ne⟩ := hnot_all
    obtain ⟨j0, hj0_lt, hj0_ne, hj0_min⟩ :=
      exists_first_not_pred (fun j => iter (k + j) - a % iter (k + j) = h) (S2 + 1)
        ⟨j_ex, by omega, hj_ex_ne⟩
    have hj0_ge2 : 2 ≤ j0 := by
      by_contra hlt2
      have hj01 : j0 = 0 ∨ j0 = 1 := by omega
      rcases hj01 with rfl | rfl
      · simp [h] at hj0_ne
      · have hstep1 : iter (k + 1) = a % iter k :=
          OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_succ_of_pos a b k hxk_pos
        rw [hstep1] at hj0_ne
        exact hj0_ne hheq
    set t := j0 - 2
    have ht_lt : t < S2 := by omega
    set m := k + t
    have hm_pos : 0 < iter m := hpos_W t (by omega)
    have hm1_pos : 0 < iter (m + 1) := hpos_W (t + 1) (by omega)
    have hm2_pos : 0 < iter (m + 2) := hpos_W (t + 2) (by omega)
    have hm_lt_b : m < b := by
      have hle : iter m + m ≤ b :=
        OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_pos_add_le_b a b m hm_pos
      omega
    have hstep_m1 : iter (m + 1) = a % iter m :=
      OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_succ_of_pos a b m hm_pos
    have hstep_m2 : iter (m + 2) = a % (a % iter m) := by
      have h1 : iter (m + 2) = a % iter (m + 1) := by
        dsimp only [iter]
        rw [show m + 2 = (m + 1) + 1 by omega]
        exact OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_succ_of_pos a b (m + 1) hm1_pos
      rw [h1, hstep_m1]
    by_cases hu_m : L ^ 2 < iter m / Nat.gcd a (iter m)
    · have hdrop_m : iter m - a % iter m = h := hj0_min t (by omega)
      have hdrop_m1 : a % iter m - a % (a % iter m) = h := by
        have h1 := hj0_min (t + 1) (by omega)
        rw [show k + (t + 1) = m + 1 by omega, hstep_m1] at h1
        exact h1
      have hdrop_m2 : a % (a % iter m) - a % (a % (a % iter m)) ≠ h := by
        have h2 := hj0_ne
        rw [show k + j0 = m + 2 by omega, hstep_m2] at h2
        exact h2
      have hgm_eq : Nat.gcd a (iter m) = Nat.gcd a (iter k) := hgcd t (by omega)
      have hxm_le_xk : iter m ≤ iter k :=
        OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_antitone a b k m (by omega)
      have hxm3 : (iter m) ^ 3 ≤ a := le_trans (Nat.pow_le_pow_left hxm_le_xk 3) hx3
      have hxm_fgcd : (iter m) ^ (S1 + 1) <
          2 ^ (S1 + 1) * Nat.factorial S1 * (Nat.gcd a (iter m)) ^ S1 * (a + (iter m - a % iter m)) := by
        rw [hgm_eq, hdrop_m]
        exact lt_of_le_of_lt (Nat.pow_le_pow_left hxm_le_xk (S1 + 1)) hfgcd
      rw [Finset.mem_biUnion]
      refine ⟨t, Finset.mem_range.mpr ht_lt, Finset.mem_image.mpr ⟨m, ?_, by omega⟩⟩
      refine Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt_b, hu_m, hxm3, ?_, ?_,
          by rw [hdrop_m]; exact hhH,
          by rw [hdrop_m]; exact hdrop_m1,
          by rw [hdrop_m]; exact hdrop_m2,
          pierce_coprime_reduced a (iter m) hm_pos,
          pierce_equal_drop_prod_dvd a (iter m) hm_pos (by rwa [← hstep_m1])
            (by rw [hdrop_m, hdrop_m1]),
          hxm_fgcd⟩)
      · intro j hj
        have h := hwin (t + j) (by omega)
        simpa [m, Nat.add_assoc] using h
      · intro j hj
        have h1 := hgcd (t + j) (by omega)
        have h2 := hgcd t (by omega)
        simpa [m, Nat.add_assoc] using h1.trans h2.symm
    · push Not at hu_m
      obtain ⟨j1, hj1_lt, hj1_le, hj1_min⟩ :=
        exists_first_not_pred (fun j => L ^ 2 < iter (k + j) / Nat.gcd a (iter (k + j)))
          (t + 1) ⟨t, by omega, by simpa [m] using Nat.not_lt.mpr hu_m⟩
      have hj1_pos : 1 ≤ j1 := by
        by_contra h0
        have hz : j1 = 0 := by omega
        subst hz; simp at hj1_le; omega
      set r := j1 - 1
      have hkr_pos : 0 < iter (k + r) := hpos_W r (by omega)
      have hkr_lt_b : k + r < b := by
        have hle : iter (k + r) + (k + r) ≤ b :=
          OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_pos_add_le_b a b (k + r) hkr_pos
        omega
      rw [Finset.mem_biUnion]
      refine ⟨r, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨k + r, ?_, by omega⟩⟩
      refine Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkr_lt_b, hj1_min r (by omega), ?_⟩)
      rw [show k + r + 1 = k + j1 by omega]
      exact Nat.not_lt.mp hj1_le
  have hcu_le : CrossU.card ≤ 1 := card_cross_reduced_le_one a b (L ^ 2)
  have hunion_le : (Tail ∪ CrossU).card ≤ Tail.card + 1 := by
    have h1 := Finset.card_union_le Tail CrossU
    omega
  calc Short.card
      ≤ ((Finset.range S2).biUnion (fun j => (Tail ∪ CrossU).image (fun e => e - j))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range S2, ((Tail ∪ CrossU).image (fun e => e - j)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range S2, (Tail ∪ CrossU).card :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = S2 * (Tail ∪ CrossU).card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ S2 * (Tail.card + 1) := Nat.mul_le_mul_left S2 hunion_le
    _ = S2 * Tail.card + S2 := by ring

theorem main : H1 → H2 → OMA.R_mo_164129_R1_H1_R1_H2_R1.H2 := by
  intro hH1 hH2
  obtain ⟨S1, hS1, H1, hH1_1, K1, hK1, W1, hW1, C1, hC1⟩ := hH1
  obtain ⟨S2, hS2, H2, hH2_1, K2, hK2, W2, hW2, C2, hC2⟩ := hH2
  set H := max H1 H2
  set K := max (max K1 K2) (2 * S2 + 4)
  set W := max (W1 + S2 + 3) (max W2 (S2 + 3))
  have hH1' : 1 ≤ H := le_trans hH1_1 (le_max_left _ _)
  have hK_ge : 2 * S2 + 4 ≤ K := le_max_right _ _
  have hK1' : 1 ≤ K := by omega
  have hW_ge_S : W1 + S2 + 3 ≤ W := le_max_left _ _
  have hW_ge2 : W2 ≤ W := le_trans (le_max_left _ _) (le_max_right _ _)
  have hW_ge_S2 : S2 + 3 ≤ W := le_trans (le_max_right _ _) (le_max_right _ _)
  have hW1' : 1 ≤ W := by omega
  have hK_ge1 : K1 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK_ge2 : K2 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨S1, hS1, H, hH1', K, hK1', W, hW1', S2 * C1 + C2 + S2 + W + 1, ?_⟩
  intro a b ha hb1 hba
  set iter : ℕ → ℕ := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
  set L := Nat.log 2 a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this; exact this
  have hLsq1 : 1 ≤ L ^ 2 := by nlinarith only [hL2]
  have hL_le_Lsq : L ≤ L ^ 2 := by nlinarith only [hL2]
  have hKL_ge : 4 * S2 + 8 ≤ K * L := by
    have : (2 * S2 + 4) * 2 ≤ K * L := Nat.mul_le_mul hK_ge hL2; omega
  have hKL2 : 2 ≤ K * L := by omega
  let Target := (Finset.range b).filter (fun k =>
    let x := iter k
    let h := x - a % x
    let h_next := a % x - a % (a % x)
    L ^ 2 < x ∧ x ^ 3 ≤ a ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      H < h ∧ h_next = h ∧
      x ^ (S1 + 1) < 2 ^ (S1 + 1) * Nat.factorial S1 * (Nat.gcd x h) ^ S1 * (a + h))
  let GoodTail := (Finset.range b).filter (fun m =>
    let x := iter m
    let h := x - a % x
    let h_next := a % x - a % (a % x)
    let h_next2 := a % (a % x) - a % (a % (a % x))
    L ^ 2 < x / Nat.gcd a x ∧ x ^ 3 ≤ a ∧
      (∀ j < W1, (iter (m + j) - a % iter (m + j)) * (K * L) < iter (m + j)) ∧
      (∀ j < W1, Nat.gcd a (iter (m + j)) = Nat.gcd a x) ∧
      H < h ∧ h_next = h ∧ h_next2 ≠ h ∧
      Nat.Coprime (x / Nat.gcd a x) (h / Nat.gcd a x) ∧
      x * (x - h) ∣ Nat.gcd a x * (a + h) ∧
      x ^ (S1 + 1) < 2 ^ (S1 + 1) * Nat.factorial S1 * (Nat.gcd a x) ^ S1 * (a + h))
  let ShortPlat := (Finset.range b).filter (fun k =>
    let x := iter k
    let h := x - a % x
    let h_next := a % x - a % (a % x)
    L ^ 2 < x / Nat.gcd a x ∧ x ^ 3 ≤ a ∧
      (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a x) ∧
      H < h ∧ h_next = h ∧
      x ^ (S1 + 1) < 2 ^ (S1 + 1) * Nat.factorial S1 * (Nat.gcd a x) ^ S1 * (a + h) ∧
      ¬ (∀ j ≤ S2, iter (k + j) - a % iter (k + j) = h))
  let GoodLong := (Finset.range b).filter (fun k =>
    let x := iter k
    let h := x - a % x
    L ^ 2 < x / Nat.gcd a x ∧ x ^ 3 ≤ a ∧
      (∀ j < W2, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
      (∀ j < W2, Nat.gcd a (iter (k + j)) = Nat.gcd a x) ∧
      H < h ∧
      (∀ j ≤ S2, iter (k + j) - a % iter (k + j) = h) ∧
      (∀ j ≤ S2, (x - j * h) ∣ (a + h)) ∧
      Nat.Coprime (x / Nat.gcd a x) (h / Nat.gcd a x) ∧
      x ^ (S2 + 1) < 2 ^ (S2 + 1) * Nat.factorial S2 * (Nat.gcd a x) ^ S2 * (a + h))
  let BadLowU := (Finset.range b).filter (fun k =>
    0 < iter k ∧ iter k / Nat.gcd a (iter k) ≤ L ^ 2)
  let BadGcd := (Finset.range b).filter (fun k =>
    0 < iter (k + W) ∧ ¬ (∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)))
  change Target.card ≤ (S2 * C1 + C2 + S2 + W + 1) * L ^ 2
  have hGoodTail_le : GoodTail.card ≤ C1 * L ^ 2 := by
    refine le_trans (Finset.card_le_card ?_) (hC1 a b ha hb1 hba)
    intro m hm
    simp only [GoodTail, Finset.mem_filter, Finset.mem_range] at hm
    rcases hm with ⟨hmb, huL, hx3, hwin, hgcd, hh, hheq, hhne2, hcop, hprod, hfgcd⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmb, huL, hx3,
      fun j hj => lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L hK_ge1)) (hwin j hj),
      hgcd, lt_of_le_of_lt (le_max_left H1 H2) hh, hheq, hhne2, hcop, hprod, hfgcd⟩
  have hShort_le : ShortPlat.card ≤ S2 * C1 * L ^ 2 + S2 * L ^ 2 := by
    have h1 := elim_short_const_drop_H2 a b S1 S2 H K W W1 ha hS1 hS2 hK1' hW_ge_S
    have h2 : S2 * GoodTail.card ≤ S2 * (C1 * L ^ 2) := Nat.mul_le_mul_left S2 hGoodTail_le
    have h3 : S2 ≤ S2 * L ^ 2 := Nat.le_mul_of_pos_right S2 hLsq1
    have hrew : S2 * (C1 * L ^ 2) = S2 * C1 * L ^ 2 := by ring
    calc ShortPlat.card
        ≤ S2 * GoodTail.card + S2 := h1
      _ ≤ S2 * (C1 * L ^ 2) + S2 * L ^ 2 := Nat.add_le_add h2 h3
      _ = S2 * C1 * L ^ 2 + S2 * L ^ 2 := by rw [hrew]
  have hGoodLong_le : GoodLong.card ≤ C2 * L ^ 2 := by
    refine le_trans (Finset.card_le_card ?_) (hC2 a b ha hb1 hba)
    intro k hk
    simp only [GoodLong, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkb, huL, hx3, hwin, hgcd, hh, hall, hap, hcop, hfgcd⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, huL, hx3,
      fun j hj => lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L hK_ge2)) (hwin j hj),
      hgcd, lt_of_le_of_lt (le_max_right H1 H2) hh, hall, hap, hcop, hfgcd⟩
  have hBadLowU_le : BadLowU.card ≤ L ^ 2 := card_reduced_le_bound a b (L ^ 2)
  have hBadGcd_le : BadGcd.card ≤ W * L ^ 2 :=
    le_trans (card_bad_gcd_W_le a b W hba) (Nat.mul_le_mul_left W hL_le_Lsq)
  have hcover : Target ⊆ ShortPlat ∪ GoodLong ∪ BadLowU ∪ BadGcd := by
    intro k hk
    simp only [Target, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkb, hxL, hx3, hwin, hh, hheq, hfgcd⟩
    have hxk_pos : 0 < iter k := by omega
    have hpos_W : ∀ j ≤ W, 0 < iter (k + j) :=
      window_tiny_drop_pos a b k W (K * L) hKL2 hxk_pos hwin
    have hgcd_eq : Nat.gcd (iter k) (iter k - a % iter k) = Nat.gcd a (iter k) :=
      (pierce_gcd_eq_drop a (iter k) hxk_pos).symm
    rw [hgcd_eq] at hfgcd
    by_cases hu : iter k / Nat.gcd a (iter k) ≤ L ^ 2
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hxk_pos, hu⟩))
    · push Not at hu
      by_cases hgcd : ∀ j < W, Nat.gcd a (iter (k + j)) = Nat.gcd a (iter k)
      · by_cases hall : ∀ j ≤ S2, iter (k + j) - a % iter (k + j) = iter k - a % iter k
        · have hpos_x : ∀ j ≤ S2, 0 < ((fun y => if y = 0 then 0 else a % y)^[j] (iter k)) := by
            intro j hj
            rw [← OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_add a b k j]
            exact hpos_W j (by omega)
          have hconst_x : ∀ j ≤ S2,
              ((fun y => if y = 0 then 0 else a % y)^[j] (iter k)) -
                a % ((fun y => if y = 0 then 0 else a % y)^[j] (iter k)) =
                  iter k - a % iter k := by
            intro j hj
            rw [← OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_add a b k j]
            exact hall j hj
          have hap := pierce_const_drop_ap_dvd a (iter k) (iter k - a % iter k) S2 hpos_x hconst_x
          have hcd := OMA.R_mo_164129_R1_H1_R1_H2_R1.pierce_const_drop_x_pow_lt
            a (iter k) (iter k - a % iter k) S2 hS2 (by omega) hpos_x hconst_x
          rw [← OMA.R_mo_164129_R1_H1_R1_H2_R1.iter_add a b k S2, hgcd_eq] at hcd
          have hx_lt2 : iter k < 2 * iter (k + S2) :=
            (OMA.R_mo_164129_R1_H1_R1_H2_R1.pierce_window_x_lt_two a b k S2 (K * L)
              (by omega) hKL2 hxk_pos (fun j hj => hwin j (by omega)) S2 le_rfl).2
          have hfgcd2 : (iter k) ^ (S2 + 1) <
              2 ^ (S2 + 1) * Nat.factorial S2 * (Nat.gcd a (iter k)) ^ S2 *
                (a + (iter k - a % iter k)) := by
            have hpow : (iter k) ^ (S2 + 1) < (2 * iter (k + S2)) ^ (S2 + 1) :=
              Nat.pow_lt_pow_left hx_lt2 (by omega)
            calc (iter k) ^ (S2 + 1)
                < (2 * iter (k + S2)) ^ (S2 + 1) := hpow
              _ = 2 ^ (S2 + 1) * (iter (k + S2)) ^ (S2 + 1) := by rw [mul_pow]
              _ < 2 ^ (S2 + 1) * ((Nat.gcd a (iter k)) ^ S2 * Nat.factorial S2 *
                    (a + (iter k - a % iter k))) :=
                  Nat.mul_lt_mul_of_pos_left hcd (by positivity)
              _ = 2 ^ (S2 + 1) * Nat.factorial S2 * (Nat.gcd a (iter k)) ^ S2 *
                    (a + (iter k - a % iter k)) := by ring
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hu, hx3,
              fun j hj => hwin j (by omega), fun j hj => hgcd j (by omega),
              hh, hall, hap, pierce_coprime_reduced a (iter k) hxk_pos, hfgcd2⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hu, hx3, hwin, hgcd,
              hh, hheq, hfgcd, hall⟩)))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, hpos_W W le_rfl, hgcd⟩)
  have htot := Finset.card_le_card hcover
  have hu1 := Finset.card_union_le (ShortPlat ∪ GoodLong ∪ BadLowU) BadGcd
  have hu2 := Finset.card_union_le (ShortPlat ∪ GoodLong) BadLowU
  have hu3 := Finset.card_union_le ShortPlat GoodLong
  have hrew : (S2 * C1 + C2 + S2 + W + 1) * L ^ 2 =
      (S2 * C1 * L ^ 2 + S2 * L ^ 2) + C2 * L ^ 2 + L ^ 2 + W * L ^ 2 := by ring
  omega

end OMA.R_mo_164129_R1_H1_R1_H2_R1_H2_R1
