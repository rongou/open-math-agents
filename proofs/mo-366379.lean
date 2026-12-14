import OMAStatements.S_mo_366379
open OMA.S_mo_366379
open Set Finset
open scoped BigOperators

lemma mo366379_mono {a b : ℝ} {n : ℕ} {p : ℕ → ℝ} (h : IsPartition a b n p) :
    MonotoneOn p (Set.Iic n) := by
  intro i hi j hj hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    exact (ih (le_trans (Nat.le_succ j) hj)).trans (h.2.2 j (by
      have : j + 1 ≤ n := hj
      omega))

lemma mo366379_member {a b : ℝ} {n : ℕ} {p : ℕ → ℝ} (h : IsPartition a b n p)
    {i : ℕ} (hi : i ≤ n) : p i ∈ Icc a b := by
  have hm := mo366379_mono h
  exact ⟨h.1 ▸ hm (Nat.zero_le n) hi (Nat.zero_le i),
    h.2.1 ▸ hm hi (show n ∈ Set.Iic n from Nat.le_refl n) hi⟩

noncomputable def mo366379_grid (a b : ℝ) (n i : ℕ) : ℝ :=
  a + (i : ℝ) * ((b - a) / (n : ℝ))

lemma mo366379_grid_part {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 0 < n) :
    IsPartition a b n (mo366379_grid a b n) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  refine ⟨by simp [mo366379_grid], ?_, ?_⟩
  · unfold mo366379_grid
    field_simp
    ring
  · intro i hi
    unfold mo366379_grid
    push_cast
    have hh : 0 ≤ (b - a) / (n : ℝ) := by positivity
    linarith

lemma mo366379_grid_step (a b : ℝ) (n i : ℕ) :
    mo366379_grid a b n (i + 1) - mo366379_grid a b n i = (b - a) / (n : ℝ) := by
  unfold mo366379_grid
  push_cast
  ring

lemma mo366379_subintegral {X Y : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hA : HasYoungIntegral X Y 0 a (Y a)) (hB : HasYoungIntegral X Y 0 b (Y b)) :
    HasYoungIntegral X Y a b (Y b - Y a) := by
  intro ε hε
  obtain ⟨δA, hdA, hA⟩ := hA (ε / 2) (by positivity)
  obtain ⟨δB, hdB, hB⟩ := hB (ε / 2) (by positivity)
  let δ := min δA δB
  have hd : 0 < δ := lt_min hdA hdB
  refine ⟨δ, hd, ?_⟩
  intro n p hp hm
  obtain ⟨k, hk⟩ := exists_nat_gt (a / δ + 1)
  have hkpos : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
  let q := mo366379_grid 0 a k
  have hq : IsPartition 0 a k q := mo366379_grid_part ha (by exact_mod_cast hkpos)
  have hqm : ∀ i : ℕ, q (i+1) - q i < δ := by
    intro i
    dsimp [q]
    rw [mo366379_grid_step, sub_zero, div_lt_iff₀ hkpos, mul_comm δ, ← div_lt_iff₀ hd]
    linarith
  let r := fun i : ℕ => if i < k then q i else p (i - k)
  have hrL (i : ℕ) (hi : i ≤ k) : r i = q i := by
    rcases lt_or_eq_of_le hi with h | rfl
    · simp [r, h]
    · simp [r, hp.1, hq.2.1]
  have hrR (i : ℕ) : r (k + i) = p i := by simp [r]
  have hrEq : r (k+n) = b := (hrR n).trans hp.2.1
  have hsplit (i : ℕ) (hi : i < k+n) (hik : k ≤ i) :
      i-k < n ∧ r i = p (i-k) ∧ r (i+1) = p (i-k+1) := by
    refine ⟨by omega, by simp [r, not_lt.mpr hik], ?_⟩
    have he : i+1 = k + (i-k+1) := by omega
    rw [he, hrR]
  have hr : IsPartition 0 b (k+n) r := by
    refine ⟨(hrL 0 (Nat.zero_le _)).trans hq.1, hrEq, ?_⟩
    intro i hi
    by_cases h : i < k
    · rw [hrL i (by omega), hrL (i+1) (by omega)]
      exact hq.2.2 i h
    · obtain ⟨h₁,h₂,h₃⟩ := hsplit i hi (by omega)
      rw [h₂,h₃]
      exact hp.2.2 _ h₁
  have hrm : ∀ i < k+n, r (i+1) - r i < δB := by
    intro i hi
    apply lt_of_lt_of_le _ (min_le_right δA δB)
    by_cases h : i < k
    · rw [hrL i (by omega), hrL (i+1) (by omega)]
      exact hqm i
    · obtain ⟨h₁,h₂,h₃⟩ := hsplit i hi (by omega)
      rw [h₂,h₃]
      exact hm _ h₁
  have he : youngSum X Y (k+n) r = youngSum X Y k q + youngSum X Y n p := by
    unfold youngSum
    rw [Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      rw [hrL i (by omega), hrL (i+1) (by omega)]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [hrR, Nat.add_assoc, hrR]
  have h₁ := hA k q hq (fun i _ => (hqm i).trans_le (min_le_left δA δB))
  have h₂ := hB (k+n) r hr hrm
  rw [he] at h₂
  calc
    |youngSum X Y n p - (Y b - Y a)| =
        |(youngSum X Y k q + youngSum X Y n p - Y b) - (youngSum X Y k q - Y a)| := by
          congr 1
          ring
    _ ≤ |youngSum X Y k q + youngSum X Y n p - Y b| +
        |youngSum X Y k q - Y a| := abs_sub _ _
    _ < ε := by linarith

lemma mo366379_fine {a b δ : ℝ} (hab : a ≤ b) (hd : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ (b - a) / (n : ℝ) < δ ∧
      IsPartition a b n (mo366379_grid a b n) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-a) / δ + 1)
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  have hnN : 0 < n := by exact_mod_cast hn'
  refine ⟨n, hnN, ?_, mo366379_grid_part hab hnN⟩
  rw [div_lt_iff₀ hn', mul_comm δ, ← div_lt_iff₀ hd]
  linarith

lemma mo366379_split (X Y : ℝ → ℝ) (a b : ℝ) {n : ℕ} (hn : 0 < n) :
    youngSum X Y (n+n) (mo366379_grid a b (n+n)) =
      youngSum X Y n (mo366379_grid a ((a+b)/2) n) +
      youngSum X Y n (mo366379_grid ((a+b)/2) b n) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hl (i : ℕ) :
      mo366379_grid a b (n+n) i = mo366379_grid a ((a+b)/2) n i := by
    unfold mo366379_grid
    push_cast
    field_simp
    ring
  have hr (i : ℕ) :
      mo366379_grid a b (n+n) (n+i) = mo366379_grid ((a+b)/2) b n i := by
    unfold mo366379_grid
    push_cast
    field_simp
    ring
  unfold youngSum
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [hl, hl]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [hr, Nat.add_assoc, hr]

lemma mo366379_dyadic {X Y : ℝ → ℝ} {α β CX CY D : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hCX : 0 ≤ CX) (hCY : 0 ≤ CY) (hD : 0 ≤ D)
    (hcoef : (D + D) * (1 / 2 : ℝ) ^ (α+β) + CX * CY ≤ D)
    (hX : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |X t - X s| ≤ CX * |t - s| ^ β)
    (hY : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |Y t - Y s| ≤ CY * |t - s| ^ α)
    (k : ℕ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hab : a ≤ b) :
    |youngSum X Y (2^k) (mo366379_grid a b (2^k)) - Y a * (X b - X a)|
      ≤ D * (b-a) ^ (α+β) := by
  induction k generalizing a b with
  | zero =>
    simp [youngSum, mo366379_grid, show a + (b-a) = b by ring]
    positivity
  | succ k ih =>
    let m := (a+b)/2
    have ham : a ≤ m := by dsimp [m]; linarith
    have hmb : m ≤ b := by dsimp [m]; linarith
    have hm : m ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans ham, hmb.trans hb.2⟩
    have hL := ih ha hm ham
    have hR := ih hm hb hmb
    have h₁ := hY a ha m hm
    have h₂ := hX m hm b hb
    rw [abs_of_nonneg (sub_nonneg.mpr ham)] at h₁
    rw [abs_of_nonneg (sub_nonneg.mpr hmb)] at h₂
    have hd : 0 ≤ b-a := sub_nonneg.mpr hab
    have herr : |(Y m - Y a) * (X b - X m)| ≤ (CX*CY) * (b-a)^(α+β) := by
      rw [abs_mul]
      calc
        _ ≤ (CY * (b-a)^α) * (CX * (b-a)^β) := by
          apply mul_le_mul
          · exact h₁.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (sub_nonneg.mpr ham) (by linarith) hα.le) hCY)
          · exact h₂.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (sub_nonneg.mpr hmb) (by linarith) hβ.le) hCX)
          · positivity
          · positivity
        _ = _ := by
          by_cases h : a = b
          · subst b
            simp [Real.zero_rpow, hα.ne', hβ.ne', (add_pos hα hβ).ne']
          · rw [Real.rpow_add (lt_of_le_of_ne hd (by intro he; apply h; linarith))]
            ring
    have hhalf₁ : m-a = (b-a)*(1/2) := by dsimp [m]; ring
    have hhalf₂ : b-m = (b-a)*(1/2) := by dsimp [m]; ring
    rw [hhalf₁, Real.mul_rpow hd (by norm_num)] at hL
    rw [hhalf₂, Real.mul_rpow hd (by norm_num)] at hR
    rw [pow_succ, Nat.mul_two, mo366379_split X Y a b (by positivity)]
    change |youngSum X Y (2^k) (mo366379_grid a m (2^k)) +
      youngSum X Y (2^k) (mo366379_grid m b (2^k)) - Y a * (X b-X a)| ≤ _
    let L := youngSum X Y (2^k) (mo366379_grid a m (2^k)) - Y a * (X m-X a)
    let R := youngSum X Y (2^k) (mo366379_grid m b (2^k)) - Y m * (X b-X m)
    have he : youngSum X Y (2^k) (mo366379_grid a m (2^k)) +
      youngSum X Y (2^k) (mo366379_grid m b (2^k)) - Y a * (X b-X a) =
      (L+R) + (Y m-Y a)*(X b-X m) := by dsimp [L,R]; ring
    rw [he]
    calc
      _ ≤ |L| + |R| + |(Y m-Y a)*(X b-X m)| :=
        (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
      _ ≤ (D * ((b-a)^(α+β)*(1/2 : ℝ)^(α+β))) +
          (D * ((b-a)^(α+β)*(1/2 : ℝ)^(α+β))) + (CX*CY)*(b-a)^(α+β) :=
        add_le_add (add_le_add hL hR) herr
      _ = ((D+D)*(1/2 : ℝ)^(α+β) + CX*CY)*(b-a)^(α+β) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)

lemma mo366379_remainder {X Y : ℝ → ℝ} {a b D : ℝ}
    (hab : a ≤ b) (hI : HasYoungIntegral X Y a b (Y b-Y a))
    (hbound : ∀ k : ℕ,
      |youngSum X Y (2^k) (mo366379_grid a b (2^k)) - Y a * (X b-X a)| ≤ D) :
    |Y b-Y a - Y a*(X b-X a)| ≤ D := by
  by_contra! hc
  let ε := |Y b-Y a - Y a*(X b-X a)| - D
  obtain ⟨δ, hd, hδ⟩ := hI ε (sub_pos.mpr hc)
  obtain ⟨k, hk⟩ := exists_nat_gt ((b-a)/δ)
  have hk' : (k : ℝ) ≤ ((2^k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have hn : 0 < (2^k : ℕ) := by positivity
  have hn' : 0 < ((2^k : ℕ) : ℝ) := by exact_mod_cast hn
  have hm : (b-a) / ((2^k : ℕ) : ℝ) < δ := by
    rw [div_lt_iff₀ hn', mul_comm δ, ← div_lt_iff₀ hd]
    exact hk.trans_le hk'
  let S := youngSum X Y (2^k) (mo366379_grid a b (2^k))
  have hs : |S - (Y b-Y a)| < ε :=
    hδ _ _ (mo366379_grid_part hab hn) (fun i _ => by rwa [mo366379_grid_step])
  have he : Y b-Y a - Y a*(X b-X a) = (S - Y a*(X b-X a)) - (S - (Y b-Y a)) := by ring
  have hh := abs_sub (S - Y a*(X b-X a)) (S - (Y b-Y a))
  rw [← he] at hh
  have hb' : |S - Y a*(X b-X a)| ≤ D := hbound k
  dsimp [ε] at hs
  linarith

lemma mo366379_small {C p ε : ℝ} (hC : 0 ≤ C) (hp : 0 < p) (hε : 0 < ε) :
    ∃ δ > 0, ∀ d : ℝ, 0 ≤ d → d < δ → C*d^p < ε := by
  have h : ContinuousAt (fun x : ℝ => x ^ p) 0 := by
    exact Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
  have h' : ContinuousAt (fun x : ℝ => C*x^p) 0 := continuousAt_const.mul h
  obtain ⟨δ, hd, hh⟩ := Metric.continuousAt_iff.mp h' ε hε
  refine ⟨δ, hd, ?_⟩
  intro d hdn hdl
  have hh' := hh (show dist d 0 < δ by simpa [Real.dist_eq, abs_of_nonneg hdn] using hdl)
  simpa [Real.dist_eq, Real.zero_rpow hp.ne', abs_of_nonneg hC, abs_of_nonneg (Real.rpow_nonneg hdn p)] using hh'

lemma mo366379_accumulate {Z : ℝ → ℝ} {a b δ ε : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) (hd : 0 < δ)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      s ≤ t → t-s < δ → Z t ≤ Z s + ε*(t-s)) :
    Z b ≤ Z a + ε*(b-a) := by
  obtain ⟨n, hn, hm, hp⟩ := mo366379_fine hab hd
  let p := mo366379_grid a b n
  have hmem {i : ℕ} (hi : i ≤ n) : p i ∈ Icc (0 : ℝ) 1 :=
    let hi' := mo366379_member hp hi
    ⟨ha.1.trans hi'.1, hi'.2.trans hb.2⟩
  have hh (i : ℕ) (hi : i ≤ n) : Z (p i) ≤ Z (p 0) + ε*(p i-p 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hi' : i ≤ n := by omega
      have hstep : p (i+1)-p i < δ := by
        change mo366379_grid a b n (i+1)-mo366379_grid a b n i < δ
        rwa [mo366379_grid_step]
      have ht := h (p i) (hmem hi') (p (i+1)) (hmem hi) (hp.2.2 i (by omega)) hstep
      linarith [ih hi']
  have hf := hh n (Nat.le_refl n)
  have h0 : p 0 = a := hp.1
  have hN : p n = b := hp.2.1
  simpa [h0, hN] using hf

theorem OMA.solution : type_of% @OMA.S_mo_366379.main := by
  intro X Y α β hβ hβhalf hαβ hbounded hX hY
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  constructor
  · rintro ⟨hY0, hI⟩
    obtain ⟨M, hM⟩ := hbounded
    obtain ⟨CX, hCX, hX⟩ := hX
    obtain ⟨CY, hCY, hY⟩ := hY
    have hα : 0 < α := by linarith
    have hg : 1 < α+β := by linarith
    let q := (1/2 : ℝ)^(α+β)
    have hq : q < 1 / 2 := by
      change (1/2 : ℝ)^(α+β) < 1/2
      conv_rhs => rw [← Real.rpow_one (1 / 2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hg
    have hden : 0 < 1-2*q := by linarith
    let D := (CX*CY)/(1-2*q)
    have hD : 0 ≤ D := div_nonneg (mul_nonneg hCX hCY) hden.le
    have hcoef : (D+D)*q + CX*CY ≤ D := by
      have hh : D*(1-2*q) = CX*CY := div_mul_cancel₀ _ hden.ne'
      linarith only [show D*(1-2*q) = CX*CY from hh]
    have hrem (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (b : ℝ)
        (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
        |Y b-Y a - Y a*(X b-X a)| ≤ D*(b-a)^(α+β) :=
      mo366379_remainder hab (mo366379_subintegral ha.1 (hI a ha) (hI b hb))
        (fun k => mo366379_dyadic hα hβ hCX hCY hD hcoef hX hY k ha hb hab)
    let Z := fun t : ℝ => Real.exp (-X t) * |Y t|
    let E := Real.exp M * D
    have hE : 0 ≤ E := mul_nonneg (Real.exp_pos M).le hD
    have hZ (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (b : ℝ)
        (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) (hsmall : CX*(b-a)^β < 1) :
        Z b ≤ Z a + E*(b-a)^(α+β) := by
      have hx := hX a ha b hb
      rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hx
      have hx' := (abs_lt.mp (hx.trans_lt hsmall)).1
      have hnon : 0 ≤ 1 + (X b-X a) := by linarith
      let R := Y b-Y a - Y a*(X b-X a)
      have he : Y b = Y a*(1+(X b-X a)) + R := by dsimp [R]; ring
      have hbound : |Y b| ≤ |Y a| * Real.exp (X b-X a) + D*(b-a)^(α+β) := by
        calc
          _ ≤ |Y a| * (1+(X b-X a)) + |R| := by
            have hh := abs_add_le (Y a * (1+(X b-X a))) R
            rw [abs_mul, abs_of_nonneg hnon, ← he] at hh
            exact hh
          _ ≤ _ := add_le_add
            (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (X b-X a)])
              (abs_nonneg _)) (hrem a ha b hb hab)
      have hExp : Real.exp (-X b) ≤ Real.exp M :=
        Real.exp_le_exp.mpr ((neg_le_abs _).trans (hM b hb))
      calc
        Z b ≤ Real.exp (-X b) * (|Y a| * Real.exp (X b-X a) + D*(b-a)^(α+β)) :=
          mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
        _ = Z a + Real.exp (-X b)*(D*(b-a)^(α+β)) := by
          have hex : Real.exp (-X b) * Real.exp (X b-X a) = Real.exp (-X a) := by
            rw [← Real.exp_add]
            congr 1
            ring
          dsimp [Z]
          rw [← hex]
          ring
        _ ≤ _ := by
          apply add_le_add le_rfl
          unfold E
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hExp (by positivity)
    intro t ht
    have hZ0 : Z 0 = 0 := by simp [Z, hY0]
    have hZt : Z t ≤ 0 := by
      by_contra! hpos
      let ε := Z t / 2
      have hε : 0 < ε := by dsimp [ε]; positivity
      obtain ⟨δ₁, hd₁, h₁⟩ := mo366379_small hCX hβ (zero_lt_one : (0 : ℝ) < 1)
      obtain ⟨δ₂, hd₂, h₂⟩ := mo366379_small hE (sub_pos.mpr hg) hε
      have hacc := mo366379_accumulate h0 ht ht.1 (lt_min hd₁ hd₂)
        (Z := Z) (ε := ε) (by
          intro a ha b hb hab hδ
          have hd : 0 ≤ b-a := sub_nonneg.mpr hab
          have hsmall := h₁ _ hd (hδ.trans_le (min_le_left δ₁ δ₂))
          have hsmall' := h₂ _ hd (hδ.trans_le (min_le_right δ₁ δ₂))
          have hpow : (b-a)^(α+β) = (b-a)^(α+β-1)*(b-a) := by
            by_cases hh : b-a = 0
            · simp [hh, Real.zero_rpow (by linarith : α+β ≠ 0)]
            · have hp := Real.rpow_add (lt_of_le_of_ne hd (Ne.symm hh)) (α+β-1) 1
              rwa [Real.rpow_one, sub_add_cancel] at hp
          refine (hZ a ha b hb hab hsmall).trans (add_le_add le_rfl ?_)
          rw [hpow, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hsmall'.le hd)
      rw [hZ0, zero_add, sub_zero] at hacc
      have hmul := mul_le_mul_of_nonneg_left ht.2 hε.le
      dsimp [ε] at hacc hmul
      linarith
    have habs : |Y t| ≤ 0 := by
      by_contra! hpos
      exact (not_lt_of_ge hZt) (mul_pos (Real.exp_pos _) hpos)
    exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
  · intro h
    refine ⟨h 0 h0, ?_⟩
    intro t ht ε hε
    refine ⟨1, zero_lt_one, ?_⟩
    intro n p hp _
    have hs : youngSum X Y n p = 0 := by
      unfold youngSum
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := mo366379_member hp (Nat.le_of_lt (Finset.mem_range.mp hi))
      rw [h _ ⟨hi'.1, hi'.2.trans ht.2⟩, zero_mul]
    simpa [hs, h t ht] using hε
