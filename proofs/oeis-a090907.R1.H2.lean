import OMAReductions.R_oeis_a090907_R1
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Complex.ExponentialBounds

namespace OeisA090907R1H2

open Finset ArithmeticFunction
open scoped Classical

/-! ### Part 1: Finite prime ladder covering `1000 < n < 400000` -/

/-- Binary-tree odd-divisor checker on `[lo, lo + 2^d)` (depth ≤ 9). -/
private def noOddDivTree (n : ℕ) : ℕ → ℕ → Bool
  | 0, lo => decide (n < (2 * lo + 3) * (2 * lo + 3)) || !(n % (2 * lo + 3) == 0)
  | d + 1, lo => noOddDivTree n d lo && noOddDivTree n d (lo + 2 ^ d)

private lemma noOddDivTree_sound (n : ℕ) :
    ∀ d lo : ℕ, noOddDivTree n d lo = true →
      ∀ j, lo ≤ j → j < lo + 2 ^ d → (2 * j + 3) * (2 * j + 3) ≤ n → ¬ (2 * j + 3) ∣ n := by
  intro d
  induction d with
  | zero =>
    intro lo h j h1 h2 hsq hdiv
    simp only [noOddDivTree, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      beq_eq_false_iff_ne] at h
    have hj : j = lo := by simp at h2; omega
    subst hj
    rcases h with hgt | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hdiv)
  | succ d ih =>
    intro lo h j h1 h2 hsq
    simp only [noOddDivTree, Bool.and_eq_true] at h
    by_cases hlt : j < lo + 2 ^ d
    · exact ih lo h.1 j h1 hlt hsq
    · exact ih (lo + 2 ^ d) h.2 j (by omega) (by rw [pow_succ] at h2; omega) hsq

private lemma prime_of_noOddDivTree {n : ℕ} (hn3 : 3 ≤ n) (hnle : n ≤ 490000)
    (hodd : n % 2 = 1) (hnd : noOddDivTree n 9 0 = true) : n.Prime := by
  by_contra hnp
  have hmin_p : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmin_ne2 : n.minFac ≠ 2 := by
    intro h2
    rw [h2] at hmin_dvd
    omega
  have hmin_odd : n.minFac % 2 = 1 := by
    have := hmin_p.eq_two_or_odd
    omega
  have hmin_sq : n.minFac * n.minFac ≤ n := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have hmin_le : n.minFac ≤ 700 := by nlinarith
  have hmin_ge3 : 3 ≤ n.minFac := by
    have := hmin_p.two_le
    omega
  have hj : (n.minFac - 3) / 2 < 0 + 2 ^ 9 := by omega
  have heq : 2 * ((n.minFac - 3) / 2) + 3 = n.minFac := by omega
  exact noOddDivTree_sound n 9 0 hnd ((n.minFac - 3) / 2) (Nat.zero_le _) hj (heq.symm ▸ hmin_sq) (heq.symm ▸ hmin_dvd)

private def ladder : List ℕ :=
  [1009, 1201, 1439, 1723, 2063, 2473, 2963, 3547, 4253, 5101, 6121, 7333, 8783, 10531,
   12637, 15161, 18191, 21821, 26183, 31397, 37663, 45191, 54217, 65053, 78059, 93637,
   112363, 134807, 161761, 194113, 232919, 279481, 335347, 402403, 482873]

private lemma ladder_primes_check :
    ladder.all (fun p => decide (3 ≤ p ∧ p ≤ 490000 ∧ p % 2 = 1) && noOddDivTree p 9 0) = true := by
  decide

private lemma ladder_all_prime : ∀ p ∈ ladder, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp ladder_primes_check p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact prime_of_noOddDivTree h.1.1 h.1.2.1 h.1.2.2 h.2

private def checkChain : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b ∧ 5 * b < 6 * a) && checkChain (b :: rest)

private lemma ladder_chain_ok : checkChain ladder = true := by decide

private lemma chain_covers :
    ∀ (L : List ℕ) (a : ℕ), checkChain (a :: L) = true →
      ∀ n : ℕ, a ≤ n → (∃ p ∈ a :: L, n < p) →
        ∃ p ∈ a :: L, n < p ∧ 5 * p < 6 * n := by
  intro L
  induction L with
  | nil =>
    intro a _ n han ⟨p, hp, hnp⟩
    simp only [List.mem_singleton] at hp
    omega
  | cons b rest ih =>
    intro a hch n han hex
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hch
    by_cases hnb : n < b
    · exact ⟨b, by simp, hnb, by omega⟩
    · have hbn : b ≤ n := by omega
      have hex' : ∃ p ∈ b :: rest, n < p := by
        obtain ⟨p, hp, hnp⟩ := hex
        rcases List.mem_cons.mp hp with rfl | hmem
        · omega
        · exact ⟨p, hmem, hnp⟩
      obtain ⟨p, hp, hnp, h56⟩ := ih b hch.2 n hbn hex'
      exact ⟨p, List.mem_cons_of_mem a hp, hnp, h56⟩

private lemma nagura_small (n : ℕ) (hn1 : 1000 < n) (hn2 : n < 400000) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p < 6 * n := by
  by_cases h1 : n < 1009
  · refine ⟨1009, ladder_all_prime 1009 (by simp [ladder]), h1, by omega⟩
  · have hex : ∃ p ∈ ladder, n < p := ⟨482873, by simp [ladder], by omega⟩
    obtain ⟨p, hp, hnp, h56⟩ := chain_covers ladder.tail 1009 ladder_chain_ok n (by omega) hex
    exact ⟨p, ladder_all_prime p hp, hnp, h56⟩

/-! ### Part 2: Elementary Chebyshev `T`, `U`, `ψ`, `θ` machinery -/

private noncomputable def T (x : ℝ) : ℝ :=
  ∑ k ∈ Icc 1 ⌊x⌋₊, Real.log k

private noncomputable def ψ (x : ℝ) : ℝ :=
  ∑ m ∈ Icc 1 ⌊x⌋₊, Λ m

private noncomputable def θ (x : ℝ) : ℝ :=
  ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p

private noncomputable def U (x : ℝ) : ℝ :=
  T x - T (x / 2) - T (x / 3) - T (x / 5) + T (x / 30)

private noncomputable def Aconst : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

private lemma ψ_nonneg (x : ℝ) : 0 ≤ ψ x :=
  sum_nonneg fun _ _ => vonMangoldt_nonneg

private lemma θ_le_ψ (x : ℝ) : θ x ≤ ψ x := by
  unfold θ ψ
  calc ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p
      = ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Λ p := by
        apply sum_congr rfl
        intro p hp
        exact (vonMangoldt_apply_prime (mem_filter.mp hp).2).symm
    _ ≤ ∑ m ∈ Icc 1 ⌊x⌋₊, Λ m :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => vonMangoldt_nonneg

private lemma floor_div_natCast_eq (x : ℝ) (d : ℕ) :
    ⌊x / (d : ℝ)⌋₊ = ⌊x⌋₊ / d := by
  exact Nat.floor_div_natCast (a := x) (n := d)

/-- `T x = ∑_{m=1}^{⌊x⌋} Λ(m) * ⌊x/m⌋`. -/
private lemma T_eq_sum_floor (x : ℝ) (_hx : 0 ≤ x) :
    T x = ∑ m ∈ Icc 1 ⌊x⌋₊, Λ m * (⌊x / (m : ℝ)⌋₊ : ℝ) := by
  unfold T
  have h1 : ∑ k ∈ Icc 1 ⌊x⌋₊, Real.log k = ∑ k ∈ Icc 1 ⌊x⌋₊, ∑ d ∈ k.divisors, Λ d := by
    apply sum_congr rfl
    intro k _
    exact vonMangoldt_sum.symm
  rw [h1]
  have h2 : ∑ k ∈ Icc 1 ⌊x⌋₊, ∑ d ∈ k.divisors, Λ d =
      ∑ k ∈ Icc 1 ⌊x⌋₊, ∑ d ∈ Icc 1 ⌊x⌋₊, if d ∣ k then Λ d else 0 := by
    apply sum_congr rfl
    intro k hk
    have hk_mem := mem_Icc.mp hk
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hdvd, hkne⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdk : d ≤ k := Nat.le_of_dvd (by omega) hdvd
      exact ⟨⟨hd1, hdk.trans hk_mem.2⟩, hdvd⟩
    · rintro ⟨⟨_, _⟩, hdvd⟩
      exact ⟨hdvd, by omega⟩
  rw [h2, sum_comm]
  apply sum_congr rfl
  intro d hd
  have hd_mem := mem_Icc.mp hd
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hcard : ((Icc 1 ⌊x⌋₊).filter (fun k => d ∣ k)).card = ⌊x⌋₊ / d := by
    have hbij : (Icc 1 ⌊x⌋₊).filter (fun k => d ∣ k) = (Icc 1 (⌊x⌋₊ / d)).image (fun q => d * q) := by
      ext k
      simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hk1, hk2⟩, q, rfl⟩
        refine ⟨q, ⟨?_, ?_⟩, rfl⟩
        · by_contra hq0
          have : q = 0 := by omega
          subst this; omega
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using hk2)
      · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, ⟨q, rfl⟩⟩
        · nlinarith
        · have := (Nat.le_div_iff_mul_le (by omega)).mp hq2
          linarith
    rw [hbij, card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
    simp
  rw [hcard]
  congr 1
  exact (floor_div_natCast_eq x d).symm

private lemma chebyshev_coeff_bounds (n : ℕ) :
    let c : ℤ := (n : ℤ) - (n / 2 : ℕ) - (n / 3 : ℕ) - (n / 5 : ℕ) + (n / 30 : ℕ)
    0 ≤ c ∧ c ≤ 1 ∧ (1 ≤ n → n < 6 → c = 1) ∧ (7 ≤ n → n < 10 → c = 1) := by
  omega

private lemma floor_div_nat (x : ℝ) (m k : ℕ) :
    ⌊x / (k : ℝ) / (m : ℝ)⌋₊ = ⌊x / (m : ℝ)⌋₊ / k := by
  rw [div_div, mul_comm (k : ℝ) (m : ℝ), ← div_div, floor_div_natCast_eq]

private lemma U_eq_sum_coeff (x : ℝ) (hx : 0 ≤ x) :
    U x = ∑ m ∈ Icc 1 ⌊x⌋₊,
      Λ m * (((⌊x / (m : ℝ)⌋₊ : ℤ) - (⌊x / (m : ℝ)⌋₊ / 2 : ℕ) -
        (⌊x / (m : ℝ)⌋₊ / 3 : ℕ) - (⌊x / (m : ℝ)⌋₊ / 5 : ℕ) +
        (⌊x / (m : ℝ)⌋₊ / 30 : ℕ) : ℤ) : ℝ) := by
  have ext_sum : ∀ k : ℕ, 1 ≤ k →
      T (x / (k : ℝ)) = ∑ m ∈ Icc 1 ⌊x⌋₊, Λ m * ((⌊x / (m : ℝ)⌋₊ / k : ℕ) : ℝ) := by
    intro k hk
    rw [T_eq_sum_floor (x / (k : ℝ)) (by positivity)]
    have hsub : Icc 1 ⌊x / (k : ℝ)⌋₊ ⊆ Icc 1 ⌊x⌋₊ := by
      intro m hm
      simp only [mem_Icc] at hm ⊢
      refine ⟨hm.1, hm.2.trans (Nat.floor_mono ?_)⟩
      exact div_le_self hx (by exact_mod_cast hk)
    rw [← sum_subset hsub]
    · apply sum_congr rfl
      intro m _
      rw [floor_div_nat x m k]
    · intro m hm hnot
      simp only [mem_Icc] at hm hnot
      have hgt : ⌊x / (k : ℝ)⌋₊ < m := by omega
      have hdiv0 : ⌊x / (m : ℝ)⌋₊ / k = 0 := by
        rw [← floor_div_nat x m k]
        apply Nat.floor_eq_zero.mpr
        rw [div_lt_one (by exact_mod_cast (by omega : 0 < m))]
        have hlt : x / (k : ℝ) < (⌊x / (k : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hle : (⌊x / (k : ℝ)⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
        linarith
      simp [hdiv0]
  have hT2 : T (x / 2) = ∑ m ∈ Icc 1 ⌊x⌋₊, Λ m * ((⌊x / (m : ℝ)⌋₊ / 2 : ℕ) : ℝ) := by
    simpa using ext_sum 2 (by omega)
  have hT3 : T (x / 3) = ∑ m ∈ Icc 1 ⌊x⌋₊, Λ m * ((⌊x / (m : ℝ)⌋₊ / 3 : ℕ) : ℝ) := by
    simpa using ext_sum 3 (by omega)
  have hT5 : T (x / 5) = ∑ m ∈ Icc 1 ⌊x⌋₊, Λ m * ((⌊x / (m : ℝ)⌋₊ / 5 : ℕ) : ℝ) := by
    simpa using ext_sum 5 (by omega)
  have hT30 : T (x / 30) = ∑ m ∈ Icc 1 ⌊x⌋₊, Λ m * ((⌊x / (m : ℝ)⌋₊ / 30 : ℕ) : ℝ) := by
    simpa using ext_sum 30 (by omega)
  unfold U
  rw [T_eq_sum_floor x hx, hT2, hT3, hT5, hT30]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
  ring

private lemma U_le_ψ (x : ℝ) (hx : 0 ≤ x) : U x ≤ ψ x := by
  rw [U_eq_sum_coeff x hx]
  unfold ψ
  apply sum_le_sum
  intro m _
  have hcb := (chebyshev_coeff_bounds ⌊x / (m : ℝ)⌋₊).2.1
  have hcbR : (((⌊x / (m : ℝ)⌋₊ : ℤ) - (⌊x / (m : ℝ)⌋₊ / 2 : ℕ) -
      (⌊x / (m : ℝ)⌋₊ / 3 : ℕ) - (⌊x / (m : ℝ)⌋₊ / 5 : ℕ) +
      (⌊x / (m : ℝ)⌋₊ / 30 : ℕ) : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hcb
  calc Λ m * _ ≤ Λ m * 1 := mul_le_mul_of_nonneg_left hcbR vonMangoldt_nonneg
    _ = Λ m := mul_one _

private lemma ψ_sub_le_U (x : ℝ) (hx : 0 ≤ x) :
    ψ x - ψ (x / 6) ≤ U x := by
  rw [U_eq_sum_coeff x hx]
  have hsub : Icc 1 ⌊x / 6⌋₊ ⊆ Icc 1 ⌊x⌋₊ := by
    intro m hm
    simp only [mem_Icc] at hm ⊢
    exact ⟨hm.1, hm.2.trans (Nat.floor_mono (by linarith))⟩
  unfold ψ
  rw [← sum_sdiff hsub, add_sub_cancel_right]
  calc ∑ m ∈ Icc 1 ⌊x⌋₊ \ Icc 1 ⌊x / 6⌋₊, Λ m
      ≤ ∑ m ∈ Icc 1 ⌊x⌋₊ \ Icc 1 ⌊x / 6⌋₊,
          Λ m * (((⌊x / (m : ℝ)⌋₊ : ℤ) - (⌊x / (m : ℝ)⌋₊ / 2 : ℕ) -
            (⌊x / (m : ℝ)⌋₊ / 3 : ℕ) - (⌊x / (m : ℝ)⌋₊ / 5 : ℕ) +
            (⌊x / (m : ℝ)⌋₊ / 30 : ℕ) : ℤ) : ℝ) := by
        apply sum_le_sum
        intro m hm
        simp only [mem_sdiff, mem_Icc] at hm
        have hmpos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have h1 : 1 ≤ ⌊x / (m : ℝ)⌋₊ := by
          apply Nat.le_floor
          rw [Nat.cast_one, one_le_div hmpos]
          have : (m : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hm.1.2
          exact this.trans (Nat.floor_le hx)
        have h6 : ⌊x / (m : ℝ)⌋₊ < 6 := by
          have hmgt : ⌊x / 6⌋₊ < m := by omega
          have hx6 : x / 6 < (m : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hmgt)
          apply (Nat.floor_lt (by positivity)).mpr
          rw [div_lt_iff₀ hmpos]
          push_cast; linarith
        have hceq := (chebyshev_coeff_bounds ⌊x / (m : ℝ)⌋₊).2.2.1 h1 h6
        have hceqR : (((⌊x / (m : ℝ)⌋₊ : ℤ) - (⌊x / (m : ℝ)⌋₊ / 2 : ℕ) -
            (⌊x / (m : ℝ)⌋₊ / 3 : ℕ) - (⌊x / (m : ℝ)⌋₊ / 5 : ℕ) +
            (⌊x / (m : ℝ)⌋₊ / 30 : ℕ) : ℤ) : ℝ) = 1 := by exact_mod_cast hceq
        rw [hceqR, mul_one]
    _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg sdiff_subset
        intro m _ _
        have hc0 := (chebyshev_coeff_bounds ⌊x / (m : ℝ)⌋₊).1
        have hc0R : (0 : ℝ) ≤ (((⌊x / (m : ℝ)⌋₊ : ℤ) - (⌊x / (m : ℝ)⌋₊ / 2 : ℕ) -
            (⌊x / (m : ℝ)⌋₊ / 3 : ℕ) - (⌊x / (m : ℝ)⌋₊ / 5 : ℕ) +
            (⌊x / (m : ℝ)⌋₊ / 30 : ℕ) : ℤ) : ℝ) := by exact_mod_cast hc0
        exact mul_nonneg vonMangoldt_nonneg hc0R

private lemma ψ_two_bands_le_U (x : ℝ) (hx : 0 ≤ x) :
    (ψ x - ψ (x / 6)) + (ψ (x / 7) - ψ (x / 10)) ≤ U x := by
  rw [U_eq_sum_coeff x hx]
  have hsub6 : Icc 1 ⌊x / 6⌋₊ ⊆ Icc 1 ⌊x⌋₊ := by
    intro m hm; simp only [mem_Icc] at hm ⊢
    exact ⟨hm.1, hm.2.trans (Nat.floor_mono (by linarith))⟩
  have hsub10 : Icc 1 ⌊x / 10⌋₊ ⊆ Icc 1 ⌊x / 7⌋₊ := by
    intro m hm; simp only [mem_Icc] at hm ⊢
    exact ⟨hm.1, hm.2.trans (Nat.floor_mono (by linarith))⟩
  have hsub7 : Icc 1 ⌊x / 7⌋₊ ⊆ Icc 1 ⌊x / 6⌋₊ := by
    intro m hm; simp only [mem_Icc] at hm ⊢
    exact ⟨hm.1, hm.2.trans (Nat.floor_mono (by linarith))⟩
  set S1 := Icc 1 ⌊x⌋₊ \ Icc 1 ⌊x / 6⌋₊
  set S2 := Icc 1 ⌊x / 7⌋₊ \ Icc 1 ⌊x / 10⌋₊
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    exact (mem_sdiff.mp hm1).2 (hsub7 (mem_sdiff.mp hm2).1)
  have hunion_sub : S1 ∪ S2 ⊆ Icc 1 ⌊x⌋₊ :=
    Finset.union_subset sdiff_subset (sdiff_subset.trans (hsub7.trans hsub6))
  unfold ψ
  rw [← sum_sdiff hsub6, add_sub_cancel_right, ← sum_sdiff hsub10, add_sub_cancel_right,
      ← sum_union hdisj]
  calc ∑ m ∈ S1 ∪ S2, Λ m
      ≤ ∑ m ∈ S1 ∪ S2,
          Λ m * (((⌊x / (m : ℝ)⌋₊ : ℤ) - (⌊x / (m : ℝ)⌋₊ / 2 : ℕ) -
            (⌊x / (m : ℝ)⌋₊ / 3 : ℕ) - (⌊x / (m : ℝ)⌋₊ / 5 : ℕ) +
            (⌊x / (m : ℝ)⌋₊ / 30 : ℕ) : ℤ) : ℝ) := by
        apply sum_le_sum
        intro m hm
        have hmpos : 0 < (m : ℝ) := by
          rcases mem_union.mp hm with h | h
          · exact_mod_cast (by have := (mem_Icc.mp (mem_sdiff.mp h).1).1; omega : 0 < m)
          · exact_mod_cast (by have := (mem_Icc.mp (mem_sdiff.mp h).1).1; omega : 0 < m)
        have hceq : ((⌊x / (m : ℝ)⌋₊ : ℤ) - (⌊x / (m : ℝ)⌋₊ / 2 : ℕ) -
            (⌊x / (m : ℝ)⌋₊ / 3 : ℕ) - (⌊x / (m : ℝ)⌋₊ / 5 : ℕ) +
            (⌊x / (m : ℝ)⌋₊ / 30 : ℕ) : ℤ) = 1 := by
          rcases mem_union.mp hm with h1 | h2
          · simp only [S1, mem_sdiff, mem_Icc] at h1
            have hge1 : 1 ≤ ⌊x / (m : ℝ)⌋₊ := by
              apply Nat.le_floor; rw [Nat.cast_one, one_le_div hmpos]
              exact (by exact_mod_cast h1.1.2 : (m : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx)
            have hlt6 : ⌊x / (m : ℝ)⌋₊ < 6 := by
              have hmgt : ⌊x / 6⌋₊ < m := by omega
              have hx6 : x / 6 < (m : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hmgt)
              apply (Nat.floor_lt (by positivity)).mpr; rw [div_lt_iff₀ hmpos]; push_cast; linarith
            exact (chebyshev_coeff_bounds ⌊x / (m : ℝ)⌋₊).2.2.1 hge1 hlt6
          · simp only [S2, mem_sdiff, mem_Icc] at h2
            have hge7 : 7 ≤ ⌊x / (m : ℝ)⌋₊ := by
              apply Nat.le_floor; rw [Nat.cast_ofNat, le_div_iff₀ hmpos]
              have hmle : (m : ℝ) ≤ x / 7 :=
                (by exact_mod_cast h2.1.2 : (m : ℝ) ≤ (⌊x / 7⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
              linarith
            have hlt10 : ⌊x / (m : ℝ)⌋₊ < 10 := by
              have hmgt : ⌊x / 10⌋₊ < m := by omega
              have hx10 : x / 10 < (m : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hmgt)
              apply (Nat.floor_lt (by positivity)).mpr; rw [div_lt_iff₀ hmpos]; push_cast; linarith
            exact (chebyshev_coeff_bounds ⌊x / (m : ℝ)⌋₊).2.2.2 hge7 hlt10
        have hceqR : (((⌊x / (m : ℝ)⌋₊ : ℤ) - (⌊x / (m : ℝ)⌋₊ / 2 : ℕ) -
            (⌊x / (m : ℝ)⌋₊ / 3 : ℕ) - (⌊x / (m : ℝ)⌋₊ / 5 : ℕ) +
            (⌊x / (m : ℝ)⌋₊ / 30 : ℕ) : ℤ) : ℝ) = 1 := by exact_mod_cast hceq
        rw [hceqR, mul_one]
    _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg hunion_sub
        intro m _ _
        have hc0 := (chebyshev_coeff_bounds ⌊x / (m : ℝ)⌋₊).1
        have hc0R : (0 : ℝ) ≤ (((⌊x / (m : ℝ)⌋₊ : ℤ) - (⌊x / (m : ℝ)⌋₊ / 2 : ℕ) -
            (⌊x / (m : ℝ)⌋₊ / 3 : ℕ) - (⌊x / (m : ℝ)⌋₊ / 5 : ℕ) +
            (⌊x / (m : ℝ)⌋₊ / 30 : ℕ) : ℤ) : ℝ) := by exact_mod_cast hc0
        exact mul_nonneg vonMangoldt_nonneg hc0R

/-! ### Part 3: Elementary Stirling bounds on `T` and `U` -/

private lemma T_nat_bounds (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.log N - N + 1 ≤ T N ∧
    T N ≤ (N : ℝ) * Real.log N - N + Real.log N + 1 := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      simp [T]
    · have hn1 : 1 ≤ n := by omega
      obtain ⟨hlo, hhi⟩ := ih hn1
      have hTsucc : T ((n + 1 : ℕ) : ℝ) = T (n : ℝ) + Real.log (n + 1 : ℕ) := by
        unfold T
        rw [Nat.floor_natCast, Nat.floor_natCast]
        have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
          ext k; simp [mem_Icc]; omega
        rw [hIcc, sum_insert (by simp [mem_Icc]), add_comm]
      rw [hTsucc]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlog_ub : Real.log (((n : ℝ) + 1) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
        have := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
        have heq : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by field_simp; ring
        linarith
      have hlog_lb : 1 / ((n : ℝ) + 1) ≤ Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
        have := Real.one_sub_inv_le_log_of_pos (div_pos hn1_pos hn_pos)
        have heq : 1 - (((n : ℝ) + 1) / (n : ℝ))⁻¹ = 1 / ((n : ℝ) + 1) := by field_simp; ring
        linarith
      rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at hlog_ub hlog_lb
      have h1 : (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog_ub hn_pos.le
        field_simp at this
        linarith
      have h2 : 1 ≤ ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hlog_lb hn1_pos.le
        field_simp at this
        linarith
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      constructor <;> linarith

private lemma T_real_bounds {x : ℝ} (hx : 1 ≤ x) :
    x * Real.log x - x + 1 - Real.log x ≤ T x ∧
    T x ≤ x * Real.log x - x + 1 + Real.log x := by
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using hx)
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hTN : T x = T (N : ℝ) := by
    unfold T; rw [Nat.floor_natCast]
  rw [hTN]
  obtain ⟨hlo, hhi⟩ := T_nat_bounds N hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hx_pos : (0 : ℝ) < x := by linarith
  have hlog_ge0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hlog_mono : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log hN_pos hN_le
  have h1 : (N : ℝ) * Real.log (x / (N : ℝ)) ≤ x - (N : ℝ) := by
    have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx_pos hN_pos)) hN_pos.le
    have heq : (N : ℝ) * (x / (N : ℝ) - 1) = x - (N : ℝ) := by field_simp
    linarith
  have h2 : x - (N : ℝ) ≤ x * Real.log (x / (N : ℝ)) := by
    have := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (div_pos hx_pos hN_pos)) hx_pos.le
    have heq : x * (1 - (x / (N : ℝ))⁻¹) = x - (N : ℝ) := by field_simp
    linarith
  rw [Real.log_div hx_pos.ne' hN_pos.ne'] at h1 h2
  have hstep1 : (x - (N : ℝ)) * Real.log x ≤ Real.log x := by
    have : x - (N : ℝ) ≤ 1 := by linarith
    nlinarith [Real.log_nonneg hx]
  have hstep2 : 0 ≤ (x - (N : ℝ)) * Real.log (N : ℝ) := mul_nonneg (by linarith) hlog_ge0
  constructor <;> nlinarith

private lemma U_bounds_ge30 {x : ℝ} (hx : 30 ≤ x) :
    Aconst * x - 5 * Real.log x ≤ U x ∧ U x ≤ Aconst * x + 5 * Real.log x := by
  have hx1 : 1 ≤ x := by linarith
  have hx2 : 1 ≤ x / 2 := by linarith
  have hx3 : 1 ≤ x / 3 := by linarith
  have hx5 : 1 ≤ x / 5 := by linarith
  have hx30 : 1 ≤ x / 30 := by linarith
  obtain ⟨h1l, h1u⟩ := T_real_bounds hx1
  obtain ⟨h2l, h2u⟩ := T_real_bounds hx2
  obtain ⟨h3l, h3u⟩ := T_real_bounds hx3
  obtain ⟨h5l, h5u⟩ := T_real_bounds hx5
  obtain ⟨h30l, h30u⟩ := T_real_bounds hx30
  have hxpos : 0 < x := by linarith
  have hlog2 : Real.log (x / 2) = Real.log x - Real.log 2 := Real.log_div hxpos.ne' (by norm_num)
  have hlog3 : Real.log (x / 3) = Real.log x - Real.log 3 := Real.log_div hxpos.ne' (by norm_num)
  have hlog5 : Real.log (x / 5) = Real.log x - Real.log 5 := Real.log_div hxpos.ne' (by norm_num)
  have hlog30 : Real.log (x / 30) = Real.log x - Real.log 30 := Real.log_div hxpos.ne' (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hlog30_gt1 : 1 < Real.log 30 := by
    have h1 : (2 : ℝ) ^ 4 < 30 := by norm_num
    have h2 := Real.log_lt_log (by positivity) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith [Real.log_two_gt_d9]
  unfold U Aconst
  rw [hlog2] at h2l h2u
  rw [hlog3] at h3l h3u
  rw [hlog5] at h5l h5u
  rw [hlog30] at h30l h30u
  constructor <;> linarith

/-! ### Part 4: Numerical log bounds and two-step Chebyshev induction for `ψ` -/

private lemma log_bounds :
    0.693147 < Real.log 2 ∧ Real.log 2 < 0.693148 ∧
    19 / 12 * Real.log 2 < Real.log 3 ∧ Real.log 3 < 8 / 5 * Real.log 2 ∧
    16 / 7 * Real.log 2 < Real.log 5 ∧ Real.log 5 < 7 / 3 * Real.log 2 := by
  have hl2_lo : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 0.693148 := by linarith [Real.log_two_lt_d9]
  have h3_lo : 19 / 12 * Real.log 2 < Real.log 3 := by
    have hpow : ((2 : ℝ) ^ 19) < (3 : ℝ) ^ 12 := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith
  have h3_hi : Real.log 3 < 8 / 5 * Real.log 2 := by
    have hpow : ((3 : ℝ) ^ 5) < (2 : ℝ) ^ 8 := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith
  have h5_lo : 16 / 7 * Real.log 2 < Real.log 5 := by
    have hpow : ((2 : ℝ) ^ 16) < (5 : ℝ) ^ 7 := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith
  have h5_hi : Real.log 5 < 7 / 3 * Real.log 2 := by
    have hpow : ((5 : ℝ) ^ 3) < (2 : ℝ) ^ 7 := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith
  exact ⟨hl2_lo, hl2_hi, h3_lo, h3_hi, h5_lo, h5_hi⟩

private lemma Aconst_bounds : (0.91 : ℝ) < Aconst ∧ Aconst < 0.93 := by
  obtain ⟨hl2l, hl2h, h3l, h3h, h5l, h5h⟩ := log_bounds
  have hl30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    have : (30 : ℝ) = 2 * 3 * 5 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  unfold Aconst
  rw [hl30]
  constructor <;> linarith

private lemma log6_bounds : (1.79 : ℝ) < Real.log 6 ∧ Real.log 6 < 1.81 := by
  obtain ⟨hl2l, hl2h, h3l, h3h, _, _⟩ := log_bounds
  have hl6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    have : (6 : ℝ) = 2 * 3 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num)]
  rw [hl6]
  constructor <;> linarith

private lemma log30_lt : Real.log 30 < 3.5 := by
  obtain ⟨_, hl2h, _, h3h, _, h5h⟩ := log_bounds
  have hl30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    have : (30 : ℝ) = 2 * 3 * 5 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  linarith

private lemma vonMangoldt_le_log (m : ℕ) (hm : 1 ≤ m) : Λ m ≤ Real.log m := by
  rw [← vonMangoldt_sum]
  exact single_le_sum (f := fun d => Λ d) (fun _ _ => vonMangoldt_nonneg)
    (Nat.mem_divisors.mpr ⟨dvd_refl m, by omega⟩)

/-- Base bound for `x < 30`: `ψ x ≤ 105`. -/
private lemma ψ_le_105_of_lt_30 {x : ℝ} (hx : x < 30) : ψ x ≤ 105 := by
  unfold ψ
  have hfl : ⌊x⌋₊ ≤ 29 := by
    by_cases hx0 : 0 ≤ x
    · have := (Nat.floor_lt hx0).mpr (by exact_mod_cast hx : x < (30 : ℕ))
      omega
    · rw [Nat.floor_of_nonpos (le_of_not_ge hx0)]; omega
  calc ∑ m ∈ Icc 1 ⌊x⌋₊, Λ m
      ≤ ∑ m ∈ Icc 1 ⌊x⌋₊, (3.5 : ℝ) := by
        apply sum_le_sum
        intro m hm
        have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
        have hm30 : (m : ℝ) ≤ 30 := by
          have := (mem_Icc.mp hm).2
          exact_mod_cast (by omega : m ≤ 30)
        calc Λ m ≤ Real.log m := vonMangoldt_le_log m hm1
          _ ≤ Real.log 30 := Real.log_le_log (by exact_mod_cast hm1) hm30
          _ ≤ 3.5 := log30_lt.le
    _ = ((Icc 1 ⌊x⌋₊).card : ℝ) * 3.5 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 29 * 3.5 := by
        have hcard : (Icc 1 ⌊x⌋₊).card ≤ 29 := by simp; omega
        gcongr
        exact_mod_cast hcard
    _ ≤ 105 := by norm_num

/-- Step 1 Chebyshev upper bound: `ψ x ≤ (6/5) A x + 3 (log x)² + 10 log x + 105` for all `x ≥ 1`. -/
private lemma ψ_step1 : ∀ (N : ℕ) (x : ℝ), 1 ≤ x → ⌊x⌋₊ ≤ N →
    ψ x ≤ 6 / 5 * Aconst * x + 3 * (Real.log x) ^ 2 + 10 * Real.log x + 105 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro x hx hxN
    by_cases h30 : x < 30
    · have h1 := ψ_le_105_of_lt_30 h30
      have hA := Aconst_bounds.1
      have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
      nlinarith [sq_nonneg (Real.log x)]
    · push Not at h30
      have hx6_ge1 : 1 ≤ x / 6 := by linarith
      have hfl_lt : ⌊x / 6⌋₊ < N := by
        have hfl_x : 30 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast h30)
        have hfl_div : ⌊x / 6⌋₊ = ⌊x⌋₊ / 6 := by simpa using floor_div_natCast_eq x 6
        omega
      have hih := ih ⌊x / 6⌋₊ hfl_lt (x / 6) hx6_ge1 le_rfl
      have hsub := ψ_sub_le_U x (by linarith)
      have hU := (U_bounds_ge30 h30).2
      have hlog_div : Real.log (x / 6) = Real.log x - Real.log 6 :=
        Real.log_div (by linarith) (by norm_num)
      rw [hlog_div] at hih
      obtain ⟨hl6_lo, hl6_hi⟩ := log6_bounds
      have hlogx_ge0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      nlinarith

/-- Step 2 Chebyshev upper bound: `ψ x ≤ (6/5)(171/175) A x + (log x)³ + 10 (log x)² + 30 log x + 200`. -/
private lemma ψ_step2 : ∀ (N : ℕ) (x : ℝ), 1 ≤ x → ⌊x⌋₊ ≤ N →
    ψ x ≤ 6 / 5 * (171 / 175) * Aconst * x + (Real.log x) ^ 3 + 10 * (Real.log x) ^ 2 +
      30 * Real.log x + 200 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro x hx hxN
    by_cases h210 : x < 210
    · have hs1 := ψ_step1 ⌊x⌋₊ x hx le_rfl
      have hA_hi := Aconst_bounds.2
      have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
      have hlog3 : 0 ≤ (Real.log x) ^ 3 := pow_nonneg hlog0 3
      have hlog2 : 0 ≤ (Real.log x) ^ 2 := sq_nonneg (Real.log x)
      nlinarith
    · push Not at h210
      have hx6_ge1 : 1 ≤ x / 6 := by linarith
      have hx7_ge30 : 30 ≤ x / 7 := by linarith
      have hx10_ge1 : 1 ≤ x / 10 := by linarith
      have hfl_lt : ⌊x / 6⌋₊ < N := by
        have hfl_x : 210 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast h210)
        have hfl_div : ⌊x / 6⌋₊ = ⌊x⌋₊ / 6 := by simpa using floor_div_natCast_eq x 6
        omega
      have hih := ih ⌊x / 6⌋₊ hfl_lt (x / 6) hx6_ge1 le_rfl
      have h2b := ψ_two_bands_le_U x (by linarith)
      have hUx := (U_bounds_ge30 (by linarith : 30 ≤ x)).2
      have hU7 := (U_bounds_ge30 hx7_ge30).1
      have hψ7 : U (x / 7) ≤ ψ (x / 7) := U_le_ψ (x / 7) (by linarith)
      have hψ10 := ψ_step1 ⌊x / 10⌋₊ (x / 10) hx10_ge1 le_rfl
      have hlog7_le : Real.log (x / 7) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
      have hlog10_le : Real.log (x / 10) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
      have hlog10_ge0 : 0 ≤ Real.log (x / 10) := Real.log_nonneg hx10_ge1
      have hlog10_sq : (Real.log (x / 10)) ^ 2 ≤ (Real.log x) ^ 2 := by nlinarith
      have hlog_div6 : Real.log (x / 6) = Real.log x - Real.log 6 :=
        Real.log_div (by linarith) (by norm_num)
      rw [hlog_div6] at hih
      obtain ⟨hl6_lo, hl6_hi⟩ := log6_bounds
      have hlog210 : (5.3 : ℝ) < Real.log x := by
        have hpow : (2 : ℝ) ^ 23 < (210 : ℝ) ^ 3 := by norm_num
        have hlog := Real.log_lt_log (by positivity) hpow
        rw [Real.log_pow, Real.log_pow] at hlog
        push_cast at hlog
        have hlx : Real.log 210 ≤ Real.log x := Real.log_le_log (by norm_num) h210
        linarith [log_bounds.1]
      set L := Real.log x
      set c := Real.log 6
      have hstep_poly :
          (L - c) ^ 3 + 10 * (L - c) ^ 2 + 30 * (L - c) + 200 + (3 * L ^ 2 + 20 * L + 105) ≤
          L ^ 3 + 10 * L ^ 2 + 30 * L + 200 := by
        have hring : (L ^ 3 + 10 * L ^ 2 + 30 * L + 200) -
            ((L - c) ^ 3 + 10 * (L - c) ^ 2 + 30 * (L - c) + 200 + (3 * L ^ 2 + 20 * L + 105)) =
            (3 * c - 3) * L ^ 2 + (20 * c - 3 * c ^ 2 - 20) * L + (c ^ 3 - 10 * c ^ 2 + 30 * c - 105) := by
          ring
        have hc1 : 2.37 < 3 * c - 3 := by linarith
        have hc2 : 5.9 < 20 * c - 3 * c ^ 2 - 20 := by nlinarith
        have hc3 : -80 < c ^ 3 - 10 * c ^ 2 + 30 * c - 105 := by nlinarith [sq_nonneg c]
        have hL2 : 28.09 < L ^ 2 := by nlinarith
        nlinarith
      linarith

/-! ### Part 5: Prime-power bound `ψ y - θ y` without `rpow` -/

/-- For `y ≥ 1` and `C ≥ 1` with `y ≤ C^3`, we have `ψ y - θ y ≤ ψ (Real.sqrt y) + C * Real.log y`. -/
private lemma minFac_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (p ^ k).minFac = p := by
  have hdvd : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd _
  have hmp : (p ^ k).minFac.Prime := Nat.minFac_prime (by
    have h2 : 2 ≤ p := hp.two_le
    have hpk : p ≤ p ^ k := Nat.le_self_pow hk p
    omega)
  have hdvd_p : (p ^ k).minFac ∣ p := hmp.dvd_of_dvd_pow hdvd
  exact (hp.eq_one_or_self_of_dvd _ hdvd_p).resolve_left hmp.ne_one

private lemma ψ_sub_θ_le {y C : ℝ} (hy : 1 ≤ y) (hC : 1 ≤ C) (hyC : y ≤ C ^ 3) :
    ψ y - θ y ≤ ψ (Real.sqrt y) + C * Real.log y := by
  have hsub : (Icc 1 ⌊y⌋₊).filter Nat.Prime ⊆ Icc 1 ⌊y⌋₊ := filter_subset _ _
  have hθ_eq : θ y = ∑ m ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, Λ m := by
    unfold θ
    apply sum_congr rfl
    intro p hp
    exact (vonMangoldt_apply_prime (mem_filter.mp hp).2).symm
  unfold ψ
  rw [hθ_eq, ← sum_sdiff hsub, add_sub_cancel_right]
  set S_rest := Icc 1 ⌊y⌋₊ \ (Icc 1 ⌊y⌋₊).filter Nat.Prime
  set S_sq := S_rest.filter (fun m => ∃ p : ℕ, p.Prime ∧ m = p ^ 2)
  set S_hi := S_rest.filter (fun m => ¬ ∃ p : ℕ, p.Prime ∧ m = p ^ 2)
  have hsplit : ∑ m ∈ S_rest, Λ m = (∑ m ∈ S_sq, Λ m) + (∑ m ∈ S_hi, Λ m) :=
    (sum_filter_add_sum_filter_not S_rest (fun m => ∃ p : ℕ, p.Prime ∧ m = p ^ 2) (fun m => Λ m)).symm
  rw [hsplit]
  apply add_le_add
  · have hmap : ∑ m ∈ S_sq, Λ m ≤ ∑ p ∈ (Icc 1 ⌊Real.sqrt y⌋₊).filter Nat.Prime, Λ p := by
      have hinj : ∀ m ∈ S_sq, m.minFac ∈ (Icc 1 ⌊Real.sqrt y⌋₊).filter Nat.Prime := by
        intro m hm
        obtain ⟨hm_rest, p, hp, rfl⟩ := mem_filter.mp hm
        have hm_icc := (mem_sdiff.mp hm_rest).1
        have hp_le : p ^ 2 ≤ ⌊y⌋₊ := (mem_Icc.mp hm_icc).2
        have hmf : (p ^ 2).minFac = p := by
          rw [minFac_prime_pow hp (by omega)]
        rw [hmf, mem_filter, mem_Icc]
        refine ⟨⟨hp.one_le, ?_⟩, hp⟩
        apply Nat.le_floor
        rw [Real.le_sqrt (by positivity) (by linarith)]
        exact (by exact_mod_cast hp_le : (p : ℝ) ^ 2 ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
      calc ∑ m ∈ S_sq, Λ m
          = ∑ m ∈ S_sq, Λ m.minFac := by
            apply sum_congr rfl
            intro m hm
            obtain ⟨_, p, hp, rfl⟩ := mem_filter.mp hm
            rw [minFac_prime_pow hp (by omega), vonMangoldt_apply_pow (by omega)]
        _ = ∑ p ∈ S_sq.image Nat.minFac, Λ p := by
            rw [sum_image]
            intro a ha b hb hab
            obtain ⟨_, pa, hpa, rfl⟩ := mem_filter.mp ha
            obtain ⟨_, pb, hpb, rfl⟩ := mem_filter.mp hb
            rw [minFac_prime_pow hpa (by omega), minFac_prime_pow hpb (by omega)] at hab
            rw [hab]
        _ ≤ ∑ p ∈ (Icc 1 ⌊Real.sqrt y⌋₊).filter Nat.Prime, Λ p := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro p hp
              obtain ⟨m, hm, rfl⟩ := mem_image.mp hp
              exact hinj m hm
            · intro _ _ _; exact vonMangoldt_nonneg
    calc ∑ m ∈ S_sq, Λ m
        ≤ ∑ p ∈ (Icc 1 ⌊Real.sqrt y⌋₊).filter Nat.Prime, Λ p := hmap
      _ ≤ ∑ m ∈ Icc 1 ⌊Real.sqrt y⌋₊, Λ m :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => vonMangoldt_nonneg
  · have hsupport : ∀ m ∈ S_hi, Λ m ≠ 0 →
        ∃ p k : ℕ, p.Prime ∧ 3 ≤ k ∧ m = p ^ k ∧ p ∈ Icc 1 ⌊C⌋₊ := by
      intro m hm hne
      obtain ⟨hm_rest, hnot2⟩ := mem_filter.mp hm
      have hm_icc := (mem_sdiff.mp hm_rest).1
      have hm_notp : ¬ m.Prime := by
        intro hp
        exact (mem_sdiff.mp hm_rest).2 (mem_filter.mpr ⟨hm_icc, hp⟩)
      have hpp : IsPrimePow m := by
        by_contra h
        exact hne (vonMangoldt_eq_zero_iff.mpr h)
      obtain ⟨p, k, hp_pr, hk_pos, rfl⟩ := hpp
      have hp : p.Prime := Nat.prime_iff.mpr hp_pr
      have hk3 : 3 ≤ k := by
        by_contra hklt
        have hk12 : k = 1 ∨ k = 2 := by omega
        rcases hk12 with rfl | rfl
        · simp at hm_notp; exact hm_notp hp
        · exact hnot2 ⟨p, hp, rfl⟩
      have hp3_le : (p : ℝ) ^ 3 ≤ y := by
        have h1 : p ^ 3 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk3
        have h2 : p ^ k ≤ ⌊y⌋₊ := (mem_Icc.mp hm_icc).2
        have h3 : (p ^ 3 : ℕ) ≤ ⌊y⌋₊ := h1.trans h2
        exact (by exact_mod_cast h3 : (p : ℝ) ^ 3 ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
      have hp_le_C : (p : ℝ) ≤ C := by
        by_contra hgt
        push Not at hgt
        have : C ^ 3 < (p : ℝ) ^ 3 := pow_lt_pow_left₀ hgt (by linarith) (by norm_num)
        linarith
      exact ⟨p, k, hp, hk3, rfl, mem_Icc.mpr ⟨hp.one_le, Nat.le_floor hp_le_C⟩⟩
    set S_hi' := S_hi.filter (fun m => Λ m ≠ 0)
    have hsum_eq : ∑ m ∈ S_hi, Λ m = ∑ m ∈ S_hi', Λ m :=
      (Finset.sum_filter_ne_zero S_hi).symm
    rw [hsum_eq]
    have hfib : ∑ m ∈ S_hi', Λ m =
        ∑ p ∈ Icc 1 ⌊C⌋₊, ∑ m ∈ S_hi'.filter (fun m => m.minFac = p), Λ m := by
      symm
      apply Finset.sum_fiberwise_of_maps_to (g := Nat.minFac) (t := Icc 1 ⌊C⌋₊)
      intro m hm
      obtain ⟨p, k, hp, hk3, rfl, hp_mem⟩ := hsupport m (mem_filter.mp hm).1 (mem_filter.mp hm).2
      rw [minFac_prime_pow hp (by omega)]
      exact hp_mem
    rw [hfib]
    calc ∑ p ∈ Icc 1 ⌊C⌋₊, ∑ m ∈ S_hi'.filter (fun m => m.minFac = p), Λ m
        ≤ ∑ p ∈ Icc 1 ⌊C⌋₊, Real.log y := by
          apply sum_le_sum
          intro p hp_mem
          set Fp := S_hi'.filter (fun m => m.minFac = p)
          by_cases hFp : Fp.Nonempty
          · obtain ⟨m0, hm0⟩ := hFp
            have hm0_hi := mem_filter.mp (mem_filter.mp hm0).1
            obtain ⟨q, k0, hq, hk0, rfl, _⟩ := hsupport m0 hm0_hi.1 hm0_hi.2
            have hqp : q = p := by
              have := (mem_filter.mp hm0).2
              rw [minFac_prime_pow hq (by omega)] at this
              exact this
            have hp_prime : p.Prime := hqp ▸ hq
            have hbound_card : ∀ m ∈ Fp, ∃ k : ℕ, 1 ≤ k ∧ m = p ^ k ∧ (p : ℝ) ^ k ≤ y := by
              intro m hm
              have hm_hi := mem_filter.mp (mem_filter.mp hm).1
              obtain ⟨r, k, hr, hk3, rfl, _⟩ := hsupport m hm_hi.1 hm_hi.2
              have hrp : r = p := by
                have := (mem_filter.mp hm).2
                rw [minFac_prime_pow hr (by omega)] at this
                exact this
              subst hrp
              have hle : r ^ k ≤ ⌊y⌋₊ := (mem_Icc.mp (mem_sdiff.mp (mem_filter.mp hm_hi.1).1).1).2
              exact ⟨k, by omega, rfl, (by exact_mod_cast hle : (r : ℝ) ^ k ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))⟩
            have hsum_Fp : ∑ m ∈ Fp, Λ m = (Fp.card : ℝ) * Real.log p := by
              calc ∑ m ∈ Fp, Λ m
                  = ∑ _m ∈ Fp, Real.log p := by
                    apply sum_congr rfl
                    intro m hm
                    obtain ⟨k, hk1, rfl, _⟩ := hbound_card m hm
                    rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp_prime]
                _ = (Fp.card : ℝ) * Real.log p := by rw [sum_const, nsmul_eq_mul]
            rw [hsum_Fp]
            have hK : (p : ℝ) ^ Fp.card ≤ y := by
              have hcard_le : Fp.card ≤ Nat.log p ⌊y⌋₊ := by
                have hsub_log : Fp.image (Nat.log p) ⊆ Icc 1 (Nat.log p ⌊y⌋₊) := by
                  intro k hk
                  obtain ⟨m, hm, rfl⟩ := mem_image.mp hk
                  obtain ⟨j, hj1, rfl, _⟩ := hbound_card m hm
                  rw [Nat.log_pow hp_prime.one_lt, mem_Icc]
                  have hle : p ^ j ≤ ⌊y⌋₊ :=
                    (mem_Icc.mp (mem_sdiff.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).1).1).1).2
                  exact ⟨hj1, (Nat.le_log_iff_pow_le hp_prime.one_lt (by have := Nat.one_le_pow j p hp_prime.pos; omega)).mpr hle⟩
                have hinj_log : Set.InjOn (Nat.log p) (Fp : Set ℕ) := by
                  intro a ha b hb hab
                  obtain ⟨ja, _, rfl, _⟩ := hbound_card a ha
                  obtain ⟨jb, _, rfl, _⟩ := hbound_card b hb
                  rw [Nat.log_pow hp_prime.one_lt, Nat.log_pow hp_prime.one_lt] at hab
                  rw [hab]
                calc Fp.card = (Fp.image (Nat.log p)).card := (card_image_of_injOn hinj_log).symm
                  _ ≤ (Icc 1 (Nat.log p ⌊y⌋₊)).card := card_le_card hsub_log
                  _ = Nat.log p ⌊y⌋₊ := by simp
              have hpow_nat : p ^ Fp.card ≤ ⌊y⌋₊ := by
                have h1 := Nat.pow_le_pow_right hp_prime.pos hcard_le
                have h2 := Nat.pow_log_le_self p (by
                  have : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy)
                  omega : ⌊y⌋₊ ≠ 0)
                exact h1.trans h2
              exact (by exact_mod_cast hpow_nat : (p : ℝ) ^ Fp.card ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
            have hlog_pow := Real.log_le_log (pow_pos hp_pos _) hK
            rw [Real.log_pow] at hlog_pow
            exact hlog_pow
          · rw [Finset.not_nonempty_iff_eq_empty.mp hFp, sum_empty]
            exact Real.log_nonneg hy
      _ = ((Icc 1 ⌊C⌋₊).card : ℝ) * Real.log y := by rw [sum_const, nsmul_eq_mul]
      _ ≤ C * Real.log y := by
          have hcard : ((Icc 1 ⌊C⌋₊).card : ℝ) ≤ C := by
            simp only [Nat.card_Icc, Nat.add_sub_cancel]
            exact Nat.floor_le (by linarith)
          exact mul_le_mul_of_nonneg_right hcard (Real.log_nonneg hy)

/-! ### Part 6: Combine everything for `n ≥ 400000` -/

private lemma log_480000_lt : Real.log 480000 < 13.2 := by
  have hlt : (480000 : ℝ) < 2 ^ 19 := by norm_num
  have h1 := Real.log_lt_log (by norm_num) hlt
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith [log_bounds.2.1]

private lemma nagura_poly (w : ℝ) (hw : 1 ≤ w) :
    (8 * w + 5.2) ^ 3 + 10 * (8 * w + 5.2) ^ 2 + 30 * (8 * w + 5.2) + 200 +
    (6 / 5 * 0.93 * (693 * w ^ 4) + 3 * (4 * w + 2.6) ^ 2 + 10 * (4 * w + 2.6) + 105) +
    137 * w ^ 3 * (8 * w + 5.2) + 5 * (8 * w + 5.2) + 1 < 9960 * w ^ 8 := by
  have ht : 0 ≤ w - 1 := sub_nonneg.mpr hw
  have hring : 9960 * w ^ 8 -
      ((8 * w + 5.2) ^ 3 + 10 * (8 * w + 5.2) ^ 2 + 30 * (8 * w + 5.2) + 200 +
      (6 / 5 * 0.93 * (693 * w ^ 4) + 3 * (4 * w + 2.6) ^ 2 + 10 * (4 * w + 2.6) + 105) +
      137 * w ^ 3 * (8 * w + 5.2) + 5 * (8 * w + 5.2) + 1) =
      9960 * (w - 1) ^ 8 + 79680 * (w - 1) ^ 7 + 278880 * (w - 1) ^ 6 + 557760 * (w - 1) ^ 5 +
      (173832653 / 250 : ℝ) * (w - 1) ^ 4 + (68632256 / 125 : ℝ) * (w - 1) ^ 3 +
      (32788009 / 125 : ℝ) * (w - 1) ^ 2 + (7911636 / 125 : ℝ) * (w - 1) + (592791 / 250 : ℝ) := by
    ring
  have hpos : (0 : ℝ) <
      9960 * (w - 1) ^ 8 + 79680 * (w - 1) ^ 7 + 278880 * (w - 1) ^ 6 + 557760 * (w - 1) ^ 5 +
      (173832653 / 250 : ℝ) * (w - 1) ^ 4 + (68632256 / 125 : ℝ) * (w - 1) ^ 3 +
      (32788009 / 125 : ℝ) * (w - 1) ^ 2 + (7911636 / 125 : ℝ) * (w - 1) + (592791 / 250 : ℝ) := by
    positivity
  exact sub_pos.mp (hring.symm ▸ hpos)

private lemma nagura_large (n : ℕ) (hn : 400000 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p < 6 * n := by
  set y : ℝ := ((6 * n - 1 : ℕ) : ℝ) / 5
  have hnR : (400000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hy_eq : y = (6 * (n : ℝ) - 1) / 5 := by
    have : 1 ≤ 6 * n := by omega
    simp only [y, Nat.cast_sub this, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hy_ge : (479999 : ℝ) ≤ y := by linarith
  have hy_ge30 : (30 : ℝ) ≤ y := by linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  set z : ℝ := 6 / 5 * (n : ℝ) with hz_def
  have hz_ge : (480000 : ℝ) ≤ z := by linarith
  have hy_le_z : y ≤ z := by linarith
  have hy_ge_z : z - 1 ≤ y := by linarith
  set w : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (z / 480000)))
  have hw_ge1 : 1 ≤ w := by
    have h1 : 1 ≤ z / 480000 := by linarith
    have h2 : 1 ≤ Real.sqrt (z / 480000) := by rwa [Real.le_sqrt (by norm_num) (by linarith), one_pow]
    have h3 : 1 ≤ Real.sqrt (Real.sqrt (z / 480000)) := by
      rwa [Real.le_sqrt (by norm_num) (by positivity), one_pow]
    rwa [Real.le_sqrt (by norm_num) (by positivity), one_pow]
  have hw8 : z = 480000 * w ^ 8 := by
    have h1 : w ^ 2 = Real.sqrt (Real.sqrt (z / 480000)) := Real.sq_sqrt (by positivity)
    have h2 : (w ^ 2) ^ 2 = Real.sqrt (z / 480000) := by rw [h1, Real.sq_sqrt (by positivity)]
    have h3 : ((w ^ 2) ^ 2) ^ 2 = z / 480000 := by rw [h2, Real.sq_sqrt (by linarith)]
    have hw8' : w ^ 8 = z / 480000 := by linear_combination h3
    linarith
  have hn_w : (n : ℝ) = 400000 * w ^ 8 := by linarith
  have hlog_z : Real.log z ≤ 8 * w + 5.2 := by
    have hlog_w : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos (by linarith)
    rw [hw8, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    linarith [log_480000_lt]
  have hlog_y : Real.log y ≤ 8 * w + 5.2 :=
    (Real.log_le_log (by linarith) hy_le_z).trans hlog_z
  have hlog_n : Real.log (n : ℝ) ≤ 8 * w + 5.2 :=
    (Real.log_le_log (by linarith) (by linarith : (n : ℝ) ≤ z)).trans hlog_z
  have hlog_n_ge0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have hsqrt_y : Real.sqrt y ≤ 693 * w ^ 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : 480000 ≤ (693 : ℝ) ^ 2 := by norm_num
    nlinarith [pow_nonneg (by linarith : 0 ≤ w) 8]
  have hsqrt_ge1 : 1 ≤ Real.sqrt y := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hy_cube : y ≤ (137 * w ^ 3) ^ 3 := by
    have h1 : w ^ 8 ≤ w ^ 9 := by
      have : w ^ 8 * 1 ≤ w ^ 8 * w := mul_le_mul_of_nonneg_left hw_ge1 (by positivity)
      linarith [show w ^ 8 * w = w ^ 9 by ring]
    have h2 : (480000 : ℝ) ≤ 137 ^ 3 := by norm_num
    nlinarith [pow_nonneg (by linarith : 0 ≤ w) 8]
  have hC_ge1 : (1 : ℝ) ≤ 137 * w ^ 3 := by
    have : (1 : ℝ) ≤ w ^ 3 := one_le_pow₀ hw_ge1
    linarith
  have hψy_lo : Aconst * y - 5 * Real.log y ≤ ψ y :=
    (U_bounds_ge30 hy_ge30).1.trans (U_le_ψ y (by linarith))
  have hψn_hi : ψ (n : ℝ) ≤ 6 / 5 * (171 / 175) * Aconst * (n : ℝ) +
      (Real.log (n : ℝ)) ^ 3 + 10 * (Real.log (n : ℝ)) ^ 2 + 30 * Real.log (n : ℝ) + 200 :=
    ψ_step2 ⌊(n : ℝ)⌋₊ (n : ℝ) hn_ge1 le_rfl
  have hpp := ψ_sub_θ_le (by linarith : 1 ≤ y) hC_ge1 hy_cube
  have hψ_sq := ψ_step1 ⌊Real.sqrt y⌋₊ (Real.sqrt y) hsqrt_ge1 le_rfl
  have hlog_sq : Real.log (Real.sqrt y) ≤ 4 * w + 2.6 := by
    rw [Real.log_sqrt (by linarith)]
    linarith
  have hlog_sq_ge0 : 0 ≤ Real.log (Real.sqrt y) := Real.log_nonneg hsqrt_ge1
  have hA_lo := Aconst_bounds.1
  have hA_hi := Aconst_bounds.2
  have hθ_lt : θ (n : ℝ) < θ y := by
    have hθn_le : θ (n : ℝ) ≤ ψ (n : ℝ) := θ_le_ψ (n : ℝ)
    have hL3 : (Real.log (n : ℝ)) ^ 3 ≤ (8 * w + 5.2) ^ 3 :=
      pow_le_pow_left₀ hlog_n_ge0 hlog_n 3
    have hL2 : (Real.log (n : ℝ)) ^ 2 ≤ (8 * w + 5.2) ^ 2 :=
      pow_le_pow_left₀ hlog_n_ge0 hlog_n 2
    have hLsq2 : (Real.log (Real.sqrt y)) ^ 2 ≤ (4 * w + 2.6) ^ 2 :=
      pow_le_pow_left₀ hlog_sq_ge0 hlog_sq 2
    have hClog : 137 * w ^ 3 * Real.log y ≤ 137 * w ^ 3 * (8 * w + 5.2) :=
      mul_le_mul_of_nonneg_left hlog_y (by positivity)
    have hgap : Aconst * y - 6 / 5 * (171 / 175) * Aconst * (n : ℝ) ≥
        9960 * w ^ 8 - 1 := by
      have hdiff : Aconst * y - 6 / 5 * (171 / 175) * Aconst * (n : ℝ) ≥
          24 / 875 * Aconst * (n : ℝ) - Aconst := by nlinarith
      nlinarith [pow_nonneg (by linarith : 0 ≤ w) 8]
    have hpoly := nagura_poly w hw_ge1
    have hψ_sq' : ψ (Real.sqrt y) ≤ 6 / 5 * 0.93 * (693 * w ^ 4) +
        3 * (4 * w + 2.6) ^ 2 + 10 * (4 * w + 2.6) + 105 := by
      have h1 : 6 / 5 * Aconst * Real.sqrt y ≤ 6 / 5 * 0.93 * (693 * w ^ 4) := by
        have hA0 : 0 ≤ Aconst := by linarith only [hA_lo]
        have hmul1 : Aconst * Real.sqrt y ≤ 0.93 * (693 * w ^ 4) :=
          mul_le_mul hA_hi.le hsqrt_y (Real.sqrt_nonneg y) (by norm_num)
        linarith only [hmul1]
      linarith only [hψ_sq, hLsq2, hlog_sq, h1]
    have hψn_hi' : ψ (n : ℝ) ≤ 6 / 5 * (171 / 175) * Aconst * (n : ℝ) +
        (8 * w + 5.2) ^ 3 + 10 * (8 * w + 5.2) ^ 2 + 30 * (8 * w + 5.2) + 200 := by
      linarith only [hψn_hi, hL3, hL2, hlog_n]
    linarith only [hθn_le, hψn_hi', hψy_lo, hpp, hψ_sq', hClog, hlog_y, hgap, hpoly]
  by_contra hno
  push Not at hno
  have hsub_eq : (Icc 1 ⌊y⌋₊).filter Nat.Prime ⊆ (Icc 1 ⌊(n : ℝ)⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp_icc, hp_pr⟩ := mem_filter.mp hp
    rw [mem_filter, mem_Icc, Nat.floor_natCast]
    refine ⟨⟨(mem_Icc.mp hp_icc).1, ?_⟩, hp_pr⟩
    by_contra hgt
    push Not at hgt
    have h5p : 6 * n ≤ 5 * p := hno p hp_pr hgt
    have hp_le_y : (p : ℝ) ≤ y :=
      (by exact_mod_cast (mem_Icc.mp hp_icc).2 : (p : ℝ) ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
    have h5pR : 6 * (n : ℝ) ≤ 5 * (p : ℝ) := by exact_mod_cast h5p
    linarith
  have hθ_le : θ y ≤ θ (n : ℝ) := by
    unfold θ
    apply sum_le_sum_of_subset_of_nonneg hsub_eq
    intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1)
  linarith

theorem solution : OMA.R_oeis_a090907_R1.H2 := by
  intro n hn
  by_cases hsmall : n < 400000
  · exact nagura_small n hn hsmall
  · exact nagura_large n (by omega)

end OeisA090907R1H2

theorem OMA.solution : OMA.R_oeis_a090907_R1.H2 := OeisA090907R1H2.solution
