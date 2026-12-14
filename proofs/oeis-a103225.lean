import OMAStatements.S_oeis_a103225

/-!
The counterexample 6203 and its lattice count are due to the first disproof
in PR #13787, recorded in desk note #104149 (statement #11683).
We compute the exact set of coprime points by integer square roots.
-/
namespace GaussianDiscCounterexample

open OMA.S_oeis_a103225 Finset

private def x (i : ℕ) : ℤ := i - (6202 : ℤ)
private def height (i : ℕ) : ℕ := (38477208 - x i ^ 2).toNat.sqrt

private def point : (Σ _ : ℕ, ℤ) ↪ GaussianInt where
  toFun p := ⟨x p.1, p.2⟩
  inj' := by
    rintro ⟨i,y⟩ ⟨j,z⟩ h
    have hr := congrArg Zsqrtd.re h
    have hi := congrArg Zsqrtd.im h
    change (i : ℤ) - 6202 = j - 6202 at hr
    change y = z at hi
    obtain rfl : i = j := by omega
    cases hi
    rfl

private noncomputable def disc : Finset GaussianInt :=
  ((range 12405).sigma fun i => Icc (-(height i : ℤ)) (height i)).map point

private lemma column {i : ℕ} (hi : i < 12405) (y : ℤ) :
    (-(height i : ℤ) ≤ y ∧ y ≤ height i) ↔ x i ^ 2 + y ^ 2 < 6203 ^ 2 := by
  have hx : -6202 ≤ x i ∧ x i ≤ 6202 := by dsimp [x]; omega
  have hr : 0 ≤ 38477208 - x i ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ x i + 6202 by omega) (show 0 ≤ 6202 - x i by omega)]
  rw [← abs_le, ← Int.natCast_natAbs, Nat.cast_le, height, Nat.le_sqrt']
  have hcast : ((y.natAbs ^ 2 : ℕ) : ℤ) = y ^ 2 := by simp
  omega

private lemma mem_disc (z : GaussianInt) : z ∈ disc ↔ z.norm < 6203 ^ 2 := by
  simp only [disc, mem_map, mem_sigma, mem_range, mem_Icc]
  constructor
  · rintro ⟨⟨i,y⟩,⟨hi,hy⟩,rfl⟩
    change x i * x i - (-1) * y * y < (6203 : ℤ)^2
    nlinarith only [(column hi y).mp hy]
  · intro h
    have hxy : z.re ^ 2 + z.im ^ 2 < 6203 ^ 2 := by simpa [Zsqrtd.norm, sq] using h
    have hx : |z.re| < 6203 := by
      apply (sq_lt_sq.mp (show z.re ^ 2 < (6203 : ℤ) ^ 2 by nlinarith [sq_nonneg z.im])).trans_le
      norm_num
    let i := (z.re + 6202).toNat
    obtain ⟨hlo,hhi⟩ := abs_lt.mp hx
    have hi : i < 12405 := by dsimp [i]; omega
    have he : x i = z.re := by dsimp [x,i]; omega
    exact ⟨⟨i,z.im⟩, ⟨hi, (column hi z.im).mpr (by simpa [he] using hxy)⟩,
      Zsqrtd.ext he rfl⟩

private def widths : ℕ → ℕ
  | 0 => 0
  | n+1 => widths n + (2 * height n + 1)

private lemma card_disc : disc.card = 120879729 := by
  have sumWidths (n : ℕ) : (∑ i ∈ range n, (2 * height i + 1)) = widths n := by
    induction n with
    | zero => simp [widths]
    | succ n ih => rw [sum_range_succ, ih, widths]
  have width (i : ℕ) : (Icc (-(height i : ℤ)) (height i)).card = 2 * height i + 1 := by
    rw [Int.card_Icc]; omega
  simp only [disc, card_map, card_sigma, width, sumWidths]
  set_option maxRecDepth 150000 in
    decide +kernel

private theorem prime : Prime (6203 : GaussianInt) := by
  have : Fact (Nat.Prime 6203) := ⟨by norm_num⟩
  exact GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 6203 (by decide)

private theorem coprime_of_inside {z : GaussianInt} (hz : z ≠ 0)
    (hn : z.norm < (6203 : ℤ)^2) : IsCoprime (6203 : GaussianInt) z := by
  apply prime.coprime_iff_not_dvd.mpr
  rintro ⟨w, hw⟩
  have hw₀ : w ≠ 0 := by intro h; simp [h] at hw; contradiction
  have hwpos := GaussianInt.norm_pos.mpr hw₀
  have hpN : ((6203 : ℕ) : GaussianInt).norm = 38477209 := by
    rw [Zsqrtd.norm_natCast]
    norm_num
  simp only [Nat.cast_ofNat] at hpN
  rw [hw, Zsqrtd.norm_mul, hpN] at hn
  omega

private theorem exact_count (s : Finset GaussianInt)
    (mem_iff : ∀ z : GaussianInt, z ∈ s ↔ z.norm < (6203 : ℤ)^2) :
    a 6203 = s.card - 1 := by
  have hs : {z : GaussianInt | z.norm < (6203 : ℤ)^2 ∧ IsCoprime (6203 : GaussianInt) z} =
      (↑(s.erase 0) : Set GaussianInt) := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_coe, mem_erase, mem_iff]
    exact ⟨fun ⟨h,c⟩ => ⟨fun e => by
      subst z
      exact prime.not_isUnit (isCoprime_zero_right.mp c), h⟩,
      fun ⟨hn,h⟩ => ⟨h, coprime_of_inside hn h⟩⟩
  unfold a
  simp only [Nat.cast_ofNat]
  have hz : (0 : GaussianInt) ∈ s := (mem_iff 0).mpr (by rw [Zsqrtd.norm_zero]; decide)
  rw [hs, Set.ncard_coe_finset, card_erase_of_mem hz]

end GaussianDiscCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a103225.main) := by
  intro h
  have hu := h 6203 (by decide)
  rw [GaussianDiscCounterexample.exact_count _ GaussianDiscCounterexample.mem_disc,
    GaussianDiscCounterexample.card_disc] at hu
  norm_num at hu
  linarith only [hu, Real.pi_lt_d20]
