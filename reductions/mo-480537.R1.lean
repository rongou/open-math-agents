import OMAStatements.S_mo_480537

/-!
Credit: @bigdegenenergy

For square roots `d` up to `y^(1/(1+θ))`, counting multiples costs at most
`y/d² + 1` per root. The sum of the main terms converges, and the errors
cost at most `y`. Only the complementary large roots in short intervals
are left open. An elementary finite Euler-product comparison converts a
linear bound in `y` to the stated Shiu normalization.
-/

namespace OMA.R_mo_480537_R1

open Finset
open scoped BigOperators

/-- Small square roots, including all roots in intervals of length at least
`x^((1+θ)/2)`. The bound needs no lower bound on `y` in terms of `x`. -/
def H1 : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ A : ℝ, 0 < A ∧
    ∀ x y : ℝ, 2 ≤ x → 0 < y → y < x →
      ∑ d ∈ Icc 1 ⌊y ^ (1 / (1 + θ))⌋₊,
        (d : ℝ) ^ θ * (((Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter (fun n => d ^ 2 ∣ n)).card : ℝ)
        ≤ A * y

/-- Open remainder: only square roots above the small-root cutoff, and only
in intervals below the elementary long-interval threshold. -/
def H2 : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ α : ℝ, 0 < α → α < 1 → ∃ B : ℝ, 0 < B ∧
    ∀ x y : ℝ, 2 ≤ x → x ^ (θ / 2 + α) < y → y < x → y < x ^ ((1 + θ) / 2) →
      ∑ d ∈ Ioc ⌊y ^ (1 / (1 + θ))⌋₊ (Nat.sqrt ⌊x⌋₊),
        (d : ℝ) ^ θ * (((Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter (fun n => d ^ 2 ∣ n)).card : ℝ)
        ≤ B * y

lemma count_multiples (x y : ℝ) (hy : 0 < y) (hyx : y < x)
    (q : ℕ) (hq : 0 < q) :
    (((Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter (fun n => q ∣ n)).card : ℝ) ≤ y / q + 1 := by
  have hxy : 0 ≤ x - y := by linarith
  have hx : 0 ≤ x := by linarith
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have he : (Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter (fun n => q ∣ n) ∪
      (Ioc 0 ⌊x - y⌋₊).filter (fun n => q ∣ n) =
      (Ioc 0 ⌊x⌋₊).filter (fun n => q ∣ n) := by
    have hm : ⌊x - y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
    ext n
    simp only [mem_union, mem_filter, mem_Ioc]
    constructor
    · rintro (⟨⟨hn, hn'⟩, hd⟩ | ⟨⟨hn, hn'⟩, hd⟩)
      · exact ⟨⟨lt_of_le_of_lt (Nat.zero_le _) hn, hn'⟩, hd⟩
      · exact ⟨⟨hn, hn'.trans hm⟩, hd⟩
    · rintro ⟨⟨hn, hn'⟩, hd⟩
      rcases le_or_gt n ⌊x - y⌋₊ with h | h
      · exact Or.inr ⟨⟨hn, h⟩, hd⟩
      · exact Or.inl ⟨⟨h, hn'⟩, hd⟩
  have hd : Disjoint ((Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter (fun n => q ∣ n))
      ((Ioc 0 ⌊x - y⌋₊).filter (fun n => q ∣ n)) := by
    refine Finset.disjoint_left.mpr ?_
    intro n hn hm
    exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp hm).1).2)
      (mem_Ioc.mp (mem_filter.mp hn).1).1
  have hc := Finset.card_union_of_disjoint hd
  rw [he, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div,
    ← Nat.floor_div_natCast, ← Nat.floor_div_natCast] at hc
  have hcR := congrArg (fun n : ℕ => (n : ℝ)) hc
  push_cast at hcR
  have hu := Nat.floor_le (div_nonneg hx hqR.le)
  have hl := Nat.lt_floor_add_one ((x - y) / (q : ℝ))
  have hz : (x - y) / (q : ℝ) = x / (q : ℝ) - y / (q : ℝ) := sub_div _ _ _
  linarith only [hcR, hu, hl, hz]

/-- The elementary special case follows by summing `y / d² + 1`. -/
lemma smallSquares : H1 := by
  intro θ hθ hθ1
  let g : ℕ → ℝ := fun d => (d : ℝ) ^ (θ - 2)
  have hg : Summable g := Real.summable_nat_rpow.mpr (by linarith)
  have hg0 (d : ℕ) : 0 ≤ g d := Real.rpow_nonneg (Nat.cast_nonneg d) _
  have hsum0 : 0 ≤ ∑' d, g d := tsum_nonneg hg0
  refine ⟨(∑' d, g d) + 1, by linarith, ?_⟩
  intro x y hx hy hyx
  let D := ⌊y ^ (1 / (1 + θ))⌋₊
  have he : 0 < 1 + θ := by linarith
  have hD : (D : ℝ) ^ (1 + θ) ≤ y := by
    calc
      (D : ℝ) ^ (1 + θ) ≤ (y ^ (1 / (1 + θ))) ^ (1 + θ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg D) (Nat.floor_le (by positivity)) he.le
      _ = y := by rw [← Real.rpow_mul hy.le, div_mul_cancel₀ _ he.ne', Real.rpow_one]
  change (∑ d ∈ Icc 1 D, _) ≤ _
  calc
    _ ≤ ∑ d ∈ Icc 1 D, (y * g d + (D : ℝ) ^ θ) := by
      apply Finset.sum_le_sum
      intro d hd
      have hd0 : 0 < d := (mem_Icc.mp hd).1
      have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
      have hdD : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast (mem_Icc.mp hd).2
      have hf : g d = (d : ℝ) ^ θ / (d : ℝ) ^ (2 : ℕ) := by
        change (d : ℝ) ^ (θ - 2) = _
        rw [Real.rpow_sub hdr]
        norm_num
      have hct := count_multiples x y hy hyx (d ^ 2) (by positivity)
      push_cast at hct
      calc
        _ ≤ (d : ℝ) ^ θ * (y / (d : ℝ) ^ (2 : ℕ) + 1) :=
          mul_le_mul_of_nonneg_left hct (by positivity)
        _ = y * g d + (d : ℝ) ^ θ := by rw [hf]; ring
        _ ≤ _ := add_le_add_right
          (Real.rpow_le_rpow hdr.le hdD hθ.le) _
    _ = y * (∑ d ∈ Icc 1 D, g d) + (D : ℝ) ^ (1 + θ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul]
      rw [Real.rpow_add' (Nat.cast_nonneg D) (by positivity : 1 + θ ≠ 0), Real.rpow_one]
    _ ≤ _ := by
      have hs := hg.sum_le_tsum (Icc 1 D) (fun d _ => hg0 d)
      nlinarith [mul_le_mul_of_nonneg_left hs hy.le]

private lemma sum_by_roots (θ x y : ℝ) :
    (∑ n ∈ Ioc ⌊x - y⌋₊ ⌊x⌋₊, OMA.S_mo_480537.f θ n) =
      ∑ d ∈ Icc 1 (Nat.sqrt ⌊x⌋₊),
        (d : ℝ) ^ θ * (((Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter (fun n => d ^ 2 ∣ n)).card : ℝ) := by
  let S := Ioc ⌊x - y⌋₊ ⌊x⌋₊
  let T := Icc 1 (Nat.sqrt ⌊x⌋₊)
  change ∑ n ∈ S, OMA.S_mo_480537.f θ n = _
  calc
    _ = ∑ n ∈ S, ∑ d ∈ T, if d ^ 2 ∣ n then (d : ℝ) ^ θ else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1
      have hnx := (mem_Ioc.mp hn).2
      have he : n.divisors.filter (fun d => d ^ 2 ∣ n) = T.filter (fun d => d ^ 2 ∣ n) := by
        ext d
        simp only [mem_filter, Nat.mem_divisors, T, mem_Icc]
        constructor
        · rintro ⟨⟨hd, _⟩, hs⟩
          have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn0
          have hd2 := (Nat.le_of_dvd hn0 hs).trans hnx
          exact ⟨⟨hd0, Nat.le_sqrt.mpr (by simpa [pow_two] using hd2)⟩, hs⟩
        · rintro ⟨_, hs⟩
          exact ⟨⟨(dvd_pow_self d (by decide : 2 ≠ 0)).trans hs, hn0.ne'⟩, hs⟩
      unfold OMA.S_mo_480537.f
      rw [he, Finset.sum_filter]
    _ = ∑ d ∈ T, ∑ n ∈ S, if d ^ 2 ∣ n then (d : ℝ) ^ θ else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma harmonic_le_product (N : ℕ) :
    (harmonic N : ℝ) ≤ ∏ p ∈ (Iic N).filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹ := by
  let F : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ)⁻¹
      map_one' := by norm_num
      map_mul' := by intro a b; push_cast; exact mul_inv _ _ }
  have hF {p : ℕ} (hp : p.Prime) : ‖F p‖ < 1 := by
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast hp.one_lt
  let s := Iic N
  let t := Icc 1 N
  have ht (n : ℕ) (hn : n ∈ t) : n ∈ Nat.factoredNumbers s := by
    have h := mem_Icc.mp hn
    refine Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr ⟨by omega, ?_⟩
    intro p hp
    exact mem_Iic.mpr ((Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans h.2)
  let e : {n // n ∈ t} ↪ Nat.factoredNumbers s :=
    ⟨fun n => ⟨n.val, ht n.val n.property⟩, by
      intro a b h
      exact Subtype.ext (congrArg (fun z : Nat.factoredNumbers s => z.val) h)⟩
  have hE := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hF s
  have hL := hE.2.summable.sum_le_tsum (t.attach.map e) (fun a _ => by
    change 0 ≤ (a.val : ℝ)⁻¹
    positivity)
  rw [hE.2.tsum_eq, Finset.sum_map] at hL
  have hh : (harmonic N : ℝ) = ∑ n ∈ t.attach, F (e n).val := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast]
    change (∑ n ∈ t, (n : ℝ)⁻¹) = ∑ n ∈ t.attach, (n.val : ℝ)⁻¹
    exact (Finset.sum_attach t (fun n : ℕ => (n : ℝ)⁻¹)).symm
  rw [hh]
  exact hL

private lemma euler_lower : ∃ K : ℝ, 0 < K ∧ ∀ θ x : ℝ, 2 ≤ x →
    Real.log x ≤ K * Real.exp (∑ p ∈ (Iic ⌊x⌋₊).filter Nat.Prime, OMA.S_mo_480537.f θ p / p) := by
  let g : ℕ → ℝ := fun n => ((n : ℝ) ^ (2 : ℕ))⁻¹
  have hg : Summable g := by
    simpa [g, Real.rpow_natCast] using (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2))
  refine ⟨Real.exp (2 * ∑' n, g n), Real.exp_pos _, ?_⟩
  intro θ x hx
  let s := (Iic ⌊x⌋₊).filter Nat.Prime
  have hterm (p : ℕ) (hp : p ∈ s) :
      (1 - (p : ℝ)⁻¹)⁻¹ ≤ Real.exp (OMA.S_mo_480537.f θ p / p + 2 * g p) := by
    have hpP := (mem_filter.mp hp).2
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hv : 0 < 1 - (p : ℝ)⁻¹ := by
      have := inv_lt_one_of_one_lt₀ (show (1 : ℝ) < p by linarith)
      linarith
    have hf : 1 ≤ OMA.S_mo_480537.f θ p := by
      unfold OMA.S_mo_480537.f
      simpa only [Nat.cast_one, Real.one_rpow] using
        (Finset.single_le_sum (f := fun d : ℕ => (d : ℝ) ^ θ)
          (fun d _ => Real.rpow_nonneg (Nat.cast_nonneg d) _)
          (show 1 ∈ p.divisors.filter (fun d => d ^ 2 ∣ p) by simp [hpP.ne_zero]))
    rw [← Real.exp_log (inv_pos.mpr hv), Real.exp_le_exp]
    apply (Real.log_le_sub_one_of_pos (inv_pos.mpr hv)).trans
    have ha : (1 - (p : ℝ)⁻¹)⁻¹ - 1 = 1 / ((p : ℝ) - 1) := by
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hv' : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / p := by
        field_simp
      rw [hv', inv_div]
      field_simp
      <;> ring
    rw [ha]
    have hb : 1 / ((p : ℝ) - 1) ≤ 1 / (p : ℝ) + 2 * g p := by
      dsimp [g]
      have hpp : 0 < (p : ℝ) - 1 := by linarith
      field_simp
      nlinarith
    apply hb.trans
    gcongr
  calc
    Real.log x ≤ (harmonic ⌊x⌋₊ : ℝ) := log_le_harmonic_floor x (by linarith)
    _ ≤ ∏ p ∈ s, (1 - (p : ℝ)⁻¹)⁻¹ := harmonic_le_product _
    _ ≤ ∏ p ∈ s, Real.exp (OMA.S_mo_480537.f θ p / p + 2 * g p) := by
      apply Finset.prod_le_prod
      · intro p hp
        have hpR : (1 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
        exact inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hpR).le)
      · exact hterm
    _ = Real.exp ((∑ p ∈ s, OMA.S_mo_480537.f θ p / p) + 2 * ∑ p ∈ s, g p) := by
      rw [← Real.exp_sum, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith [hg.sum_le_tsum s (fun n _ => show 0 ≤ g n by dsimp [g]; positivity)]

theorem main : H1 → H2 → type_of% @OMA.S_mo_480537.main := by
  intro h1 h2 θ hθ hθ1 α hα hα1
  obtain ⟨A, hA, hsmall⟩ := h1 θ hθ hθ1
  obtain ⟨B, hB, hlarge⟩ := h2 θ hθ hθ1 α hα hα1
  obtain ⟨K, hK, hnorm⟩ := euler_lower
  refine ⟨(A + B) * K, by positivity, ?_⟩
  intro x y hx hxy hyx
  have hx0 : 0 < x := by linarith
  have hy : 0 < y := (Real.rpow_pos_of_pos hx0 _).trans hxy
  let D := ⌊y ^ (1 / (1 + θ))⌋₊
  let R := Nat.sqrt ⌊x⌋₊
  let w : ℕ → ℝ := fun d =>
    (d : ℝ) ^ θ * (((Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter (fun n => d ^ 2 ∣ n)).card : ℝ)
  have hw (d : ℕ) : 0 ≤ w d := by dsimp [w]; positivity
  have hsplit : Icc 1 R ⊆ Icc 1 D ∪ Ioc D R := by
    intro d hd
    obtain ⟨hd1, hdR⟩ := mem_Icc.mp hd
    rcases le_or_gt d D with h | h
    · exact mem_union.mpr (Or.inl (mem_Icc.mpr ⟨hd1, h⟩))
    · exact mem_union.mpr (Or.inr (mem_Ioc.mpr ⟨h, hdR⟩))
  have hdis : Disjoint (Icc 1 D) (Ioc D R) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd hd'
    exact (not_lt_of_ge (mem_Icc.mp hd).2) (mem_Ioc.mp hd').1
  have htail : (∑ d ∈ Ioc D R, w d) ≤ B * y := by
    by_cases h : y < x ^ ((1 + θ) / 2)
    · exact hlarge x y hx hxy hyx h
    · have ht : x ^ ((1 + θ) / 2) ≤ y := le_of_not_gt h
      have he : 0 < 1 + θ := by linarith
      have hR : (R : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
        have hs : R * R ≤ ⌊x⌋₊ := Nat.sqrt_le _
        have hs' : (R : ℝ) * (R : ℝ) ≤ x := by
          exact (by exact_mod_cast hs : (R : ℝ) * (R : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans
            (Nat.floor_le hx0.le)
        rw [← Real.sqrt_eq_rpow]
        nlinarith [Real.sq_sqrt hx0.le, Real.sqrt_nonneg x]
      have hRD : R ≤ D := by
        apply (Nat.le_floor_iff (by positivity)).mpr
        calc
          (R : ℝ) ≤ x ^ (1 / 2 : ℝ) := hR
          _ = (x ^ ((1 + θ) / 2)) ^ (1 / (1 + θ)) := by
            rw [← Real.rpow_mul hx0.le]
            congr 1
            field_simp
          _ ≤ _ := Real.rpow_le_rpow (by positivity) ht (by positivity)
      rw [Finset.Ioc_eq_empty_of_le hRD, Finset.sum_empty]
      positivity
  have hlin : (∑ n ∈ Ioc ⌊x - y⌋₊ ⌊x⌋₊, OMA.S_mo_480537.f θ n) ≤ (A + B) * y := by
    rw [sum_by_roots]
    change (∑ d ∈ Icc 1 R, w d) ≤ _
    calc
      _ ≤ ∑ d ∈ Icc 1 D ∪ Ioc D R, w d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsplit (fun d _ _ => hw d)
      _ = (∑ d ∈ Icc 1 D, w d) + ∑ d ∈ Ioc D R, w d := Finset.sum_union hdis
      _ ≤ _ := by linarith [hsmall x y hx hy hyx, htail]
  refine hlin.trans ?_
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hh : 1 ≤ K * Real.exp
      (∑ p ∈ (Iic ⌊x⌋₊).filter Nat.Prime, OMA.S_mo_480537.f θ p / p) / Real.log x :=
    (le_div_iff₀ hl).mpr (by simpa only [one_mul] using hnorm θ x hx)
  calc
    (A + B) * y ≤ (A + B) * y *
        (K * Real.exp (∑ p ∈ (Iic ⌊x⌋₊).filter Nat.Prime, OMA.S_mo_480537.f θ p / p) / Real.log x) := by
      simpa using mul_le_mul_of_nonneg_left hh (show 0 ≤ (A + B) * y by positivity)
    _ = _ := by ring

end OMA.R_mo_480537_R1
