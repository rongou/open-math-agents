import FormalConjectures.ErdosProblems.«855»

/-! A prime-number-theorem error bound gives subadditivity on long windows. -/

-- Credit: @perturbedmuffin
namespace OMA.R_Erdos855_erdos_855_R2

open Filter Finset
open scoped Topology Nat.Prime BigOperators

/-- An eventual prime number theorem error against a discrete logarithmic
integral. An error of order `x / log^6 x` against the ordinary logarithmic
integral suffices, since the discrete and continuous sums differ by O(1). -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop,
  |(π n : ℝ) - ∑ k ∈ range n, (Real.log ((k : ℝ)+2))⁻¹| ≤
    (n : ℝ) / (Real.log ((n : ℝ)+2))^5

/-- The remaining sufficiently large short prime-counting windows. -/
def H2 : Prop := ∃ N : ℕ, ∀ x y : ℕ, N ≤ y → y ≤ x →
  (y : ℝ) * (Real.log ((x : ℝ)+2))^2 < x →
    ((Ioc x (x+y)).filter Nat.Prime).card ≤ π y

theorem bounded_window {c : ℝ} (hc : 0 < c) {F : ℕ → ℝ} {x y : ℕ}
    (hyx : y ≤ x) (hwindow : (x : ℝ) ≤ y * (Real.log ((x : ℝ)+2))^2)
    (hpower : (Real.log ((x : ℝ)+2))^4 ≤ x)
    (hlarge : 512 / c ≤ Real.log ((x : ℝ)+2))
    (hgap : c * (y : ℝ) / (Real.log (((x+y : ℕ) : ℝ)+2))^2 ≤ F x + F y - F (x+y))
    (happrox : ∀ n : ℕ, y ≤ n →
      |(π n : ℝ) - F n| ≤ (n : ℝ) / (Real.log ((n : ℝ)+2))^5) :
    π (x+y) ≤ π x + π y := by
  let L (n : ℕ) := Real.log ((n : ℝ)+2)
  have hLpos (n : ℕ) : 0 < L n :=
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hLmono : Monotone L := by
    intro a b hab
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact Real.log_le_log (by positivity) (by linarith)
  change (x : ℝ) ≤ (y : ℝ) * (L x)^2 at hwindow
  change (L x)^4 ≤ x at hpower
  change 512 / c ≤ L x at hlarge
  change c * (y : ℝ) / (L (x+y))^2 ≤ F x + F y - F (x+y) at hgap
  have hxy : (y : ℝ) ≤ x := by exact_mod_cast hyx
  have hLx2 : (L x)^2 ≤ y := by
    by_contra! h
    have hmul := mul_lt_mul_of_pos_right h (pow_pos (hLpos x) 2)
    rw [← pow_add] at hmul
    exact (not_lt_of_ge (hpower.trans hwindow)) (by norm_num at hmul; exact hmul)
  have hxy2 : (x : ℝ) ≤ (y : ℝ)^2 := by
    grw [hwindow, hLx2, pow_two]
  have hLxy : L x ≤ 2 * L y := by
    have hbase : (x : ℝ)+2 ≤ ((y : ℝ)+2)^2 := by
      nlinarith [show 0 ≤ (y : ℝ) by positivity]
    have h := Real.log_le_log (by positivity) hbase
    rw [Real.log_pow] at h
    simpa [L] using h
  have hLz : L (x+y) ≤ 2 * L x := by
    have hbase : ((x+y : ℕ) : ℝ)+2 ≤ ((x : ℝ)+2)^2 := by
      push_cast
      nlinarith [show 0 ≤ (x : ℝ) by positivity, sq_nonneg (x : ℝ)]
    have h := Real.log_le_log (by positivity) hbase
    rw [Real.log_pow] at h
    simpa [L] using h
  have herr (n : ℕ) (hn : y ≤ n) :
      |(π n : ℝ) - F n| ≤ 32*(n : ℝ)/(L x)^5 := by
    have hden : L x / 2 ≤ L n := by linarith [hLmono hn]
    have hhalf : 0 < L x / 2 := half_pos (hLpos x)
    calc
      _ ≤ (n : ℝ)/(L n)^5 := happrox n hn
      _ ≤ (n : ℝ)/(L x/2)^5 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg n) (pow_pos hhalf 5)
          (pow_le_pow_left₀ hhalf.le hden 5)
      _ = _ := by rw [div_pow, div_div_eq_mul_div]; norm_num; ring
  have hsum :
      32*(x : ℝ)/(L x)^5 + 32*(y : ℝ)/(L x)^5 + 32*((x+y : ℕ) : ℝ)/(L x)^5
      ≤ 128*(x : ℝ)/(L x)^5 := by
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (pow_nonneg (hLpos x).le 5)
    push_cast
    linarith
  have hbudget : 128*(x : ℝ)/(L x)^5 ≤ c*(y : ℝ)/(4*(L x)^2) := by
    have hconstant : 512 ≤ c*L x := by
      simpa [mul_comm] using (div_le_iff₀ hc).mp hlarge
    apply (div_le_div_iff₀ (pow_pos (hLpos x) 5)
      (mul_pos (by norm_num) (pow_pos (hLpos x) 2))).mpr
    calc
      _ = (512*(x : ℝ))*(L x)^2 := by ring
      _ ≤ (c*L x*(x : ℝ))*(L x)^2 := by gcongr
      _ ≤ (c*L x*((y : ℝ)*(L x)^2))*(L x)^2 := by gcongr
      _ = _ := by ring
  have hgapLower : c*(y : ℝ)/(4*(L x)^2) ≤ c*(y : ℝ)/(L (x+y))^2 := by
    apply div_le_div_of_nonneg_left (by positivity) (pow_pos (hLpos (x+y)) 2)
    calc
      _ ≤ (2*L x)^2 := pow_le_pow_left₀ (le_of_lt (hLpos _)) hLz 2
      _ = _ := by ring
  have hxerr := (abs_le.mp (herr x hyx)).1
  have hyerr := (abs_le.mp (herr y le_rfl)).1
  have hzerr := (abs_le.mp (herr (x+y) (by omega))).2
  have htotal := ((hsum.trans hbudget).trans hgapLower).trans hgap
  have hreal : (π (x+y) : ℝ) ≤ (π x : ℝ) + (π y : ℝ) := by linarith
  exact_mod_cast hreal

theorem interval_card (x y : ℕ) :
    ((Ioc x (x+y)).filter Nat.Prime).card = π (x+y) - π x := by
  have hsub : x.primesLE ⊆ (x+y).primesLE := Nat.primesLE_mono (by omega)
  have hset : (x+y).primesLE \ x.primesLE = (Ioc x (x+y)).filter Nat.Prime := by
    apply Finset.ext
    intro p
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hupper, hprime⟩, hnot⟩
      exact ⟨⟨lt_of_not_ge (fun hlo => hnot ⟨hlo, hprime⟩), hupper⟩, hprime⟩
    · rintro ⟨⟨hlo, hupper⟩, hprime⟩
      exact ⟨⟨hupper, hprime⟩, fun hp => (not_le_of_gt hlo) hp.1⟩
  simpa only [hset, Nat.primesLE_card_eq_primeCounting] using card_sdiff_of_subset hsub

theorem smoothPrimeCount_defect {x y : ℕ} (hy : 2 ≤ y) (hyx : y ≤ x) :
    let F (n : ℕ) : ℝ := ∑ k ∈ range n, (Real.log ((k : ℝ) + 2))⁻¹
    Real.log (3 / 2 : ℝ) * (y : ℝ) / Real.log ((↑(x + y) : ℝ) + 2) ^ 2 ≤
      F x + F y - F (x + y) := by
  dsimp only
  let c : ℝ := Real.log (3 / 2 : ℝ)
  let L : ℝ := Real.log ((↑(x + y) : ℝ) + 2)
  have hc : 0 ≤ c := (Real.log_pos (by norm_num)).le
  have hL : 0 < L := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (x + y)])
  have hterm (k : ℕ) (hk : k ∈ Finset.range y) :
      c / L ^ 2 ≤ (Real.log ((k : ℝ) + 2))⁻¹ - (Real.log ((↑(x + k) : ℝ) + 2))⁻¹ := by
    have hky := Finset.mem_range.mp hk
    let a : ℝ := (k : ℝ) + 2
    let b : ℝ := (↑(x + k) : ℝ) + 2
    have ha : 1 < a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hb : 1 < b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) (x + k)]
    have ha0 := lt_trans zero_lt_one ha
    have hb0 := lt_trans zero_lt_one hb
    have halog := Real.log_pos ha
    have hblog := Real.log_pos hb
    have hxk : k + 2 ≤ 2 * x := by omega
    have hxkr : (k : ℝ) + 2 ≤ 2 * (x : ℝ) := by exact_mod_cast hxk
    have hratio : (3 / 2 : ℝ) ≤ b / a := by
      rw [le_div_iff₀ ha0]
      dsimp [a, b]
      push_cast
      linarith
    have hgap : c ≤ Real.log b - Real.log a := by
      rw [← Real.log_div hb0.ne' ha0.ne']
      exact Real.log_le_log (by norm_num) hratio
    have hka : (k : ℝ) ≤ (↑(x + y) : ℝ) := by
      exact_mod_cast (show k ≤ x + y by omega)
    have hkb : (↑(x + k) : ℝ) ≤ (↑(x + y) : ℝ) := by
      exact_mod_cast (show x + k ≤ x + y by omega)
    have haL : Real.log a ≤ L := Real.log_le_log ha0 (by dsimp [a]; linarith)
    have hbL : Real.log b ≤ L := Real.log_le_log hb0 (by dsimp [b]; linarith)
    have hprod : Real.log a * Real.log b ≤ L ^ 2 := by
      rw [pow_two]
      exact mul_le_mul haL hbL hblog.le hL.le
    change c / L ^ 2 ≤ (Real.log a)⁻¹ - (Real.log b)⁻¹
    have hid : (Real.log a)⁻¹ - (Real.log b)⁻¹ =
        (Real.log b - Real.log a) / (Real.log a * Real.log b) := by
      field_simp [halog.ne', hblog.ne']
    rw [hid, div_le_div_iff₀ (pow_pos hL _) (mul_pos halog hblog)]
    exact (mul_le_mul_of_nonneg_left hprod hc).trans
      (mul_le_mul_of_nonneg_right hgap (sq_nonneg L))
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_sub_distrib] at hsum
  rw [Finset.sum_range_add]
  change c * (y : ℝ) / L ^ 2 ≤ _
  linarith [hsum, show c * (y : ℝ) / L ^ 2 = (y : ℝ) * (c / L ^ 2) by ring]


theorem eventually_log_add_two_pow_four_le : ∀ᶠ x : ℕ in atTop,
    Real.log ((x : ℝ) + 2) ^ (4 : ℕ) ≤ (x : ℝ) := by
  have hshift : Tendsto (fun x : ℕ => (x : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hbound := (isLittleO_log_rpow_rpow_atTop (4 : ℝ)
    (show 0 < (1 : ℝ) by norm_num)).bound (c := (1 / 2 : ℝ)) (by norm_num)
  filter_upwards [hshift.eventually hbound, eventually_ge_atTop 2] with x hx hx2
  change ‖Real.log ((x : ℝ) + 2) ^ (4 : ℝ)‖ ≤
    (1 / 2 : ℝ) * ‖((x : ℝ) + 2) ^ (1 : ℝ)‖ at hx
  have hpow : Real.log ((x : ℝ) + 2) ^ (4 : ℝ) =
      Real.log ((x : ℝ) + 2) ^ (4 : ℕ) := by
    exact Real.rpow_natCast _ 4
  rw [hpow, Real.rpow_one, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity : 0 ≤ (x : ℝ) + 2)] at hx
  have h2 : (2 : ℝ) ≤ x := by exact_mod_cast hx2
  linarith

theorem main : H1 → H2 → type_of% @Erdos855.erdos_855 := by
  intro approximation short
  let c := Real.log (3/2 : ℝ)
  have hc : 0 < c := Real.log_pos (by norm_num)
  have hshift : Tendsto (fun x : ℕ => (x : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ x : ℕ in atTop, 512 / c ≤ Real.log ((x : ℝ)+2) :=
    (Real.tendsto_log_atTop.comp hshift).eventually (eventually_ge_atTop _)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (approximation.and (eventually_log_add_two_pow_four_le.and hlarge))
  obtain ⟨N, hN⟩ := short
  let B := max 2 (max M N)
  have hordered (x y : ℕ) (hy : B ≤ y) (hyx : y ≤ x) : π (x+y) ≤ π x + π y := by
    have hMy : M ≤ y := (le_max_left _ _).trans ((le_max_right _ _).trans hy)
    have hNy : N ≤ y := (le_max_right _ _).trans ((le_max_right _ _).trans hy)
    have hy2 : 2 ≤ y := (le_max_left _ _).trans hy
    by_cases hw : (x : ℝ) ≤ (y : ℝ) * (Real.log ((x : ℝ)+2))^2
    · exact bounded_window hc hyx hw (hM x (hMy.trans hyx)).2.1
        (hM x (hMy.trans hyx)).2.2 (smoothPrimeCount_defect hy2 hyx)
        (fun n hn => (hM n (hMy.trans hn)).1)
    · have h := hN x y hNy hyx (lt_of_not_ge hw)
      rw [interval_card] at h
      omega
  rw [prod_atTop_atTop_eq]
  refine eventually_atTop_prod_self.mpr ⟨B, fun x y hx hy => ?_⟩
  rcases le_total y x with hyx | hxy
  · exact hordered x y hy hyx
  · simpa [Nat.add_comm] using hordered y x hx hxy

end OMA.R_Erdos855_erdos_855_R2
