import FormalConjectures.Paper.PartitionParity
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Pentagonal-shift reduction of Ahlgren's even partition bound

The finite counting argument uses the pentagonal convolution of Zanello,
*On the number of even values of an eta-quotient*, arXiv:2210.09451, Theorem 2.
The modular input can be supplied by the integral-weight eta quotient
η(24tτ)^(2^d) η(24τ) / η(48τ) with 2^d > t, at level 1152t.
The eta transformation and cusp criterion are in Cotron, Michaelsen, Stamm
and Zhu, *Lacunary eta-quotients modulo powers of primes*, arXiv:1707.04627,
Theorems 3.1 and 3.2. Serre's coefficient-sparsity theorem is stated there
as Theorem 2.2. The existing R1 reduction by @tkaiman takes the odd-square
route from Ahlgren and Ono.

Credit: @BulletproofXXII
-/

open PowerSeries
open Filter
open scoped BigOperators Topology

namespace OMA.R_PartitionParity_ahlgren_even_R2

theorem euler_coeff (j : ℤ) : (pentagonalSeries (ZMod 2)).coeff (pentagonal j) = 1 := by
  rw [coeff_pentagonalSeries_pentagonal]
  have h : (-1 : ZMod 2) = 1 := by decide
  rw [Int.cast_negOnePow, h, one_zpow]

theorem pentagonal_eq_iff_in_band {k m : ℕ}
    (hlo : pentagonal (-(k : ℤ)) ≤ m) (hhi : m < pentagonal ((k : ℤ) + 1)) (j : ℤ) :
    pentagonal j ≤ m ↔ j ∈ Finset.Icc (-(k : ℤ)) k := by
  rw [Finset.mem_Icc]
  have hs (i : ℤ) : (6 * i - 1)^2 = 24 * (pentagonal i : ℤ) + 1 := by
    have h := two_mul_natCast_pentagonal i
    nlinarith
  have hk : (0 : ℤ) ≤ k := by positivity
  have cmp (a b : ℤ) (h₁ : 0 ≤ b - a) (h₂ : 0 ≤ b + a) : a ^ 2 ≤ b ^ 2 := by
    nlinarith [mul_nonneg h₁ h₂]
  constructor
  · intro hj
    have hlo' : (m : ℤ) < pentagonal ((k : ℤ) + 1) := by exact_mod_cast hhi
    have hj' : (pentagonal j : ℤ) ≤ m := by exact_mod_cast hj
    constructor
    · by_contra! h
      have hsq := cmp (6 * ((k : ℤ) + 1) - 1) (-(6 * j - 1)) (by omega) (by omega)
      rw [neg_sq, hs, hs] at hsq
      omega
    · by_contra! h
      have hsq := cmp (6 * ((k : ℤ) + 1) - 1) (6 * j - 1)
        (by omega) (by omega)
      rw [hs, hs] at hsq
      omega
  · rintro ⟨h₁, h₂⟩
    have hsq := cmp (6 * j - 1) (-(6 * (-(k : ℤ)) - 1))
      (by omega) (by omega)
    rw [neg_sq, hs, hs] at hsq
    exact le_trans (by exact_mod_cast (show (pentagonal j : ℤ) ≤ pentagonal (-(k : ℤ)) by omega)) hlo

theorem pentagonal_band_width (k : ℕ) :
    pentagonal (-(k : ℤ)) + (2 * k + 1) = pentagonal ((k : ℤ) + 1) := by
  have h₁ := two_mul_natCast_pentagonal_neg (k : ℤ)
  have h₂ := two_mul_natCast_pentagonal ((k : ℤ) + 1)
  exact_mod_cast (show (pentagonal (-(k : ℤ)) : ℤ) + (2 * (k : ℤ) + 1) =
    pentagonal ((k : ℤ) + 1) by nlinarith)


theorem exists_even_in_band {r T k m : ℕ} (hT : 0 < T) (hr : r < T)
    (hlo : pentagonal (-(k : ℤ)) ≤ m) (hhi : m < pentagonal ((k : ℤ) + 1))
    (hgap : ((pentagonalSeries (ZMod 2)).expand T hT.ne' * (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2))).coeff (T * m + r) = 0) :
    ∃ j ∈ Finset.Icc (-(k : ℤ)) k, Even (Nat.partitionNumber (T * m + r - T * pentagonal j)) := by
  classical
  let n := T * m + r
  let I := Finset.Icc (-(k : ℤ)) k
  let f (j : ℤ) := T * pentagonal j
  have hf : Function.Injective f := by
    intro i j hij
    apply pentagonal_injective
    dsimp [f] at hij
    exact Nat.eq_of_mul_eq_mul_left hT hij
  have hmem : ∀ j, j ∈ I ↔ f j < n + 1 := by
    intro j
    rw [← pentagonal_eq_iff_in_band hlo hhi]
    dsimp [f, n]
    constructor
    · intro h
      exact Nat.lt_succ_of_le ((Nat.mul_le_mul_left T h).trans (Nat.le_add_right _ _))
    · intro h
      by_contra! hc
      have h' := Nat.mul_le_mul_left T (Nat.succ_le_of_lt hc)
      rw [Nat.mul_succ] at h'
      omega
  have hsum : ∑ j ∈ I, (Nat.partitionNumber (n - f j) : ZMod 2) = 0 := by
    have h : ((pentagonalSeries (ZMod 2)).expand T hT.ne' * (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2))).coeff n = 0 := hgap
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    have hsubset : I.image f ⊆ Finset.range (n + 1) := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_range.mpr ((hmem j).mp hj)
    rw [← Finset.sum_subset hsubset (fun i hi hni => ?_)] at h
    · rw [Finset.sum_image (fun a _ b _ hab => hf hab)] at h
      have hterm (j : ℤ) : ((pentagonalSeries (ZMod 2)).expand T hT.ne').coeff (f j) * (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)).coeff (n - f j) =
          (Nat.partitionNumber (n - f j) : ZMod 2) := by
        simp [f]
      simpa only [hterm] using h
    · by_cases hi2 : T ∣ i
      · obtain ⟨m', rfl⟩ := hi2
        have hm' : m' ∉ Set.range pentagonal := by
          rintro ⟨j, rfl⟩
          exact hni (Finset.mem_image.mpr ⟨j, (hmem j).mpr (Finset.mem_range.mp hi), rfl⟩)
        rw [PowerSeries.coeff_expand_mul, coeff_pentagonalSeries_eq_zero _ hm', zero_mul]
      · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hi2, zero_mul]
  by_contra! h
  have hone (j) (hj : j ∈ I) : (Nat.partitionNumber (n - f j) : ZMod 2) = 1 :=
    ZMod.natCast_eq_one_iff_odd.mpr (Nat.not_even_iff_odd.mp (h j hj))
  rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have hcard : I.card = 2 * k + 1 := by
    dsimp [I]
    rw [Int.card_Icc]
    omega
  have hodd : Odd I.card := ⟨k, hcard⟩
  exact one_ne_zero ((ZMod.natCast_eq_one_iff_odd.mpr hodd).symm.trans hsum)

theorem even_partition_progression_finite {r T K : ℕ}
    (hT : 0 < T) (hr : r < T) (hK : 1 ≤ K)
    (hsparse : 2 * ((Finset.range (8 * T * K ^ 2)).filter (fun n => ((pentagonalSeries (ZMod 2)).expand T hT.ne' * (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2))).coeff n ≠ 0)).card ≤ K * K) :
    K ≤ 18 * ((Finset.range (8 * T * K ^ 2)).filter fun n =>
      n % T = r ∧ Even (Nat.partitionNumber n)).card := by
  classical
  let G := (Finset.range K) ×ˢ (Finset.range K)
  let k (u : ℕ × ℕ) := K + u.1
  let m (u : ℕ × ℕ) := pentagonal (-(k u : ℤ)) + u.2
  let n (u : ℕ × ℕ) := T * m u + r
  let I := Finset.Icc (-(4 * K : ℤ)) (4 * K)
  let B := G.filter (fun u => ((pentagonalSeries (ZMod 2)).expand T hT.ne' * (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2))).coeff (n u) ≠ 0)
  let A := G.filter (fun u => ¬ ((pentagonalSeries (ZMod 2)).expand T hT.ne' * (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2))).coeff (n u) ≠ 0)
  let V := (Finset.range (8 * T * K ^ 2)).filter (fun n =>
    n % T = r ∧ Even (Nat.partitionNumber n))
  have k_lt (u) (hu : u ∈ G) : k u < 2 * K := by
    have := Finset.mem_range.mp (Finset.mem_product.mp hu).1
    dsimp [k]
    omega
  have lower (u) : pentagonal (-(k u : ℤ)) ≤ m u := Nat.le_add_right _ _
  have upper (u) (hu : u ∈ G) : m u < pentagonal ((k u : ℤ) + 1) := by
    have hu₂ := Finset.mem_range.mp (Finset.mem_product.mp hu).2
    rw [← pentagonal_band_width]
    dsimp [m, k]
    omega
  have bound (u) (hu : u ∈ G) : n u < 8 * T * K ^ 2 := by
    have hlt := k_lt u hu
    have hk' : (k u : ℤ) + 1 ≤ 2 * K := by omega
    have hc : 0 ≤ (k u : ℤ) + 1 := by positivity
    have hm : (m u : ℤ) < pentagonal ((k u : ℤ) + 1) := by exact_mod_cast upper u hu
    have he := two_mul_natCast_pentagonal ((k u : ℤ) + 1)
    have h₁ : 0 ≤ 2 * (K : ℤ) - ((k u : ℤ) + 1) := by omega
    have h₂ : 0 ≤ 2 * (K : ℤ) + ((k u : ℤ) + 1) := by positivity
    have hm' : (m u : ℤ) < 8 * (K : ℤ) ^ 2 := by
      nlinarith [mul_nonneg h₁ h₂]
    have hm'' : m u < 8 * K ^ 2 := by exact_mod_cast hm'
    calc
      n u < T * (m u + 1) := by
        change T * m u + r < _
        rw [Nat.mul_succ]
        exact Nat.add_lt_add_left hr _
      _ ≤ T * (8 * K ^ 2) := Nat.mul_le_mul_left T (Nat.succ_le_of_lt hm'')
      _ = 8 * T * K ^ 2 := by ring
  have n_inj : (G : Set (ℕ × ℕ)).InjOn n := by
    intro u hu v hv heq
    have hmv : m u = m v := Nat.eq_of_mul_eq_mul_left hT (Nat.add_right_cancel heq)
    have hup : k v ≤ k u := by
      have hlow : pentagonal (-(k v : ℤ)) ≤ m u := hmv ▸ lower v
      have hi := (pentagonal_eq_iff_in_band (lower u) (upper u hu) (-(k v : ℤ))).mp hlow
      have := (Finset.mem_Icc.mp hi).1
      omega
    have hvp : k u ≤ k v := by
      have hlow : pentagonal (-(k u : ℤ)) ≤ m v := hmv ▸ lower u
      have hi := (pentagonal_eq_iff_in_band (lower v) (upper v hv) (-(k u : ℤ))).mp hlow
      have := (Finset.mem_Icc.mp hi).1
      omega
    have hkeq := Nat.le_antisymm hvp hup
    apply Prod.ext
    · dsimp [k] at hkeq
      omega
    · dsimp [m] at hmv
      rw [hkeq] at hmv
      omega
  have Icard : I.card = 8 * K + 1 := by
    dsimp [I]
    rw [Int.card_Icc]
    omega
  have Bbound : B.card ≤ ((Finset.range (8 * T * K ^ 2)).filter (fun n => ((pentagonalSeries (ZMod 2)).expand T hT.ne' * (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2))).coeff n ≠ 0)).card := by
    apply Finset.card_le_card_of_injOn n
    · intro u hu
      obtain ⟨huG, hbad⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (bound u huG), hbad⟩
    · intro u hu v hv h
      exact n_inj (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 h
  have chooseShift (u) (hu : u ∈ A) :
      ∃ j ∈ Finset.Icc (-(k u : ℤ)) (k u),
        Even (Nat.partitionNumber (n u - T * pentagonal j)) := by
    obtain ⟨huG, huGap⟩ := Finset.mem_filter.mp hu
    exact exists_even_in_band hT hr (lower u) (upper u huG) (not_not.mp huGap)
  let shift (u : ℕ × ℕ) := if h : u ∈ A then (chooseShift u h).choose else 0
  have shift_spec (u) (hu : u ∈ A) :=
    show shift u ∈ Finset.Icc (-(k u : ℤ)) (k u) ∧
      Even (Nat.partitionNumber (n u - T * pentagonal (shift u))) by
      simp only [shift, dif_pos hu]
      exact (chooseShift u hu).choose_spec
  let send (u : ℕ × ℕ) := (n u - T * pentagonal (shift u), shift u)
  have shift_le (u) (hu : u ∈ A) : T * pentagonal (shift u) ≤ n u := by
    have huG := (Finset.mem_filter.mp hu).1
    have := (pentagonal_eq_iff_in_band (lower u) (upper u huG) (shift u)).mpr (shift_spec u hu).1
    exact (Nat.mul_le_mul_left T this).trans (Nat.le_add_right _ _)
  have Abound : A.card ≤ V.card * I.card := by
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn send
    · intro u hu
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt (bound u (Finset.mem_filter.mp hu).1)), ?_, (shift_spec u hu).2⟩
        have huG := (Finset.mem_filter.mp hu).1
        have hp := (pentagonal_eq_iff_in_band (lower u) (upper u huG)
          (shift u)).mpr (shift_spec u hu).1
        change (T * m u + r - T * pentagonal (shift u)) % T = r
        rw [Nat.add_comm (T * m u) r, Nat.add_sub_assoc (Nat.mul_le_mul_left T hp),
          ← Nat.mul_sub]
        simp [Nat.add_mod, Nat.mod_eq_of_lt hr]
      · have hk := k_lt u (Finset.mem_filter.mp hu).1
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (shift_spec u hu).1
        apply Finset.mem_Icc.mpr
        dsimp [send]
        constructor <;> omega
    · intro u hu v hv heq
      have h₂ : shift u = shift v := congrArg Prod.snd heq
      have h₁ : n u - T * pentagonal (shift u) = n v - T * pentagonal (shift v) := congrArg Prod.fst heq
      have hlu := shift_le u hu
      have hlv := shift_le v hv
      rw [h₂] at h₁ hlu
      apply n_inj (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1
      omega
  have whole : B.card + A.card = K * K := by
    rw [show K * K = G.card by simp [G]]
    exact Finset.card_filter_add_card_filter_not (s := G)
      (fun u => ((pentagonalSeries (ZMod 2)).expand T hT.ne' * (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2))).coeff (n u) ≠ 0)
  have basic : K * K ≤ 2 * (V.card * I.card) := by
    omega
  have key : K * K ≤ (18 * V.card) * K := by
    apply basic.trans
    rw [Icard, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_left (2 * V.card) (show 8 * K + 1 ≤ 9 * K by omega)).trans_eq (by ring)
  exact Nat.le_of_mul_le_mul_right key (by omega)

open Asymptotics


theorem finite_sparsity_of_density {T : ℕ} (hT : 0 < T)
    (hd : Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n => ((pentagonalSeries (ZMod 2)).expand T hT.ne' * (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2))).coeff n ≠ 0)).card : ℝ) / (N : ℝ))
      atTop (𝓝 0)) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K ≥ K₀,
      2 * ((Finset.range (8 * T * K ^ 2)).filter (fun n => ((pentagonalSeries (ZMod 2)).expand T hT.ne' * (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2))).coeff n ≠ 0)).card ≤ K * K := by
  have hc : (0 : ℝ) < (16 * (T : ℝ))⁻¹ := by positivity
  have hh := (tendsto_order.mp hd).2 _ hc
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hh
  refine ⟨max 1 N₀, le_max_left _ _, ?_⟩
  intro K hK
  have hk : 1 ≤ K := (le_max_left _ _).trans hK
  have hKt : 1 ≤ 8 * T := by omega
  have hl : K ≤ 8 * T * K ^ 2 := by
    calc
      K = 1 * K := by simp
      _ ≤ (8 * T) * (K ^ 2) := Nat.mul_le_mul hKt (by nlinarith)
  have hh' := hN₀ (8 * T * K ^ 2) ((le_max_right _ _).trans (hK.trans hl))
  have hden : (0 : ℝ) < (8 * T * K ^ 2 : ℕ) := by positivity
  have hm := (div_lt_iff₀ hden).mp hh'
  have hmult : (((8 * T * K ^ 2 : ℕ) : ℝ)) =
      (16 * (T : ℝ)) * ((K : ℝ) ^ 2 / 2) := by push_cast; ring
  have hT' : (16 * (T : ℝ)) ≠ 0 := by positivity
  rw [hmult, ← mul_assoc, inv_mul_cancel₀ hT', one_mul] at hm
  exact_mod_cast (show (2 : ℝ) *
    (((Finset.range (8 * T * K ^ 2)).filter (fun n => ((pentagonalSeries (ZMod 2)).expand T hT.ne' * (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2))).coeff n ≠ 0)).card : ℝ) ≤
      (K : ℝ) * (K : ℝ) by nlinarith)

theorem even_partition_progression (h :
    ∀ (t : ℕ) (ht : 0 < t), ∃ d : ℕ,
      Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n =>
        (((pentagonalSeries (ZMod 2)).expand (t * 2 ^ d)
          (Nat.mul_ne_zero ht.ne' (pow_ne_zero d (by decide)))) *
        (PowerSeries.mk fun m => (Nat.partitionNumber m : ZMod 2))).coeff n ≠ 0)).card : ℝ) /
          (N : ℝ)) atTop (𝓝 0)) (r t : ℕ) (ht : 0 < t) :
    (fun X : ℝ => Real.sqrt X) =O[atTop] fun X : ℝ =>
      ({n : ℕ | (n : ℝ) ≤ X ∧ n ≡ r [MOD t] ∧ Even (Nat.partitionNumber n)}.ncard : ℝ) := by
  classical
  obtain ⟨d, hd⟩ := h t ht
  let T := t * 2 ^ d
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨K₀, hK₀, hfreq⟩ := finite_sparsity_of_density hT hd
  have hdiv : t ∣ T := ⟨2 ^ d, rfl⟩
  have hle : t ≤ T := Nat.le_of_dvd hT hdiv
  rw [Asymptotics.isBigO_iff]
  let C := Real.sqrt (8 * (T : ℝ))
  have hC : 0 < C := by dsimp [C]; positivity
  have hCsq : C ^ 2 = 8 * (T : ℝ) := Real.sq_sqrt (by positivity)
  refine ⟨36 * C, ?_⟩
  filter_upwards [eventually_ge_atTop ((C * (K₀ : ℝ)) ^ 2)] with X hX
  let K : ℕ := ⌊Real.sqrt X / C⌋₊
  have hs : C * (K₀ : ℝ) ≤ Real.sqrt X := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ C * (K₀ : ℝ))]
    exact Real.sqrt_le_sqrt hX
  have hK : K₀ ≤ K := (Nat.le_floor_iff (by positivity)).2 <| (le_div_iff₀ hC).2
    (by rwa [mul_comm])
  have hfloor : (K : ℝ) ≤ Real.sqrt X / C := Nat.floor_le (by positivity)
  have hsX : Real.sqrt X ^ 2 = X :=
    Real.sq_sqrt ((sq_nonneg _).trans hX)
  have hb : (8 * (T : ℝ) * K ^ 2) ≤ X := by
    have h₁ : 0 ≤ Real.sqrt X - C * (K : ℝ) :=
      sub_nonneg.mpr (by rw [mul_comm]; exact (le_div_iff₀ hC).mp hfloor)
    have h₂ : 0 ≤ Real.sqrt X + C * (K : ℝ) := by positivity
    have hsq : (C * (K : ℝ)) ^ 2 ≤ Real.sqrt X ^ 2 := by
      nlinarith [mul_nonneg h₁ h₂]
    rwa [mul_pow, hCsq, hsX] at hsq
  let V := (Finset.range (8 * T * K ^ 2)).filter (fun n =>
    n % T = r % t ∧ Even (Nat.partitionNumber n))
  let S := {n : ℕ | (n : ℝ) ≤ X ∧ n ≡ r [MOD t] ∧ Even (Nat.partitionNumber n)}
  have hfin : S.Finite := by
    apply (Set.finite_le_nat ⌊X⌋₊).subset
    intro n hn
    exact Nat.le_floor hn.1
  have hsub : (V : Set ℕ) ⊆ S := by
    intro n hn
    obtain ⟨h₁, h₂, h₃⟩ := Finset.mem_filter.mp hn
    have hn' : n < 8 * T * K ^ 2 := Finset.mem_range.mp h₁
    refine ⟨le_trans (by exact_mod_cast hn'.le) hb, ?_, h₃⟩
    change n % t = r % t
    calc
      n % t = (n % T) % t := (Nat.mod_mod_of_dvd _ hdiv).symm
      _ = r % t := by rw [h₂, Nat.mod_mod]
  have hcard : V.card ≤ S.ncard := by
    rw [Set.ncard_eq_toFinset_card S hfin]
    exact Finset.card_le_card (fun i hi => hfin.mem_toFinset.mpr (hsub hi))
  have hbig : K ≤ 18 * S.ncard :=
    (even_partition_progression_finite hT ((Nat.mod_lt _ ht).trans_le hle)
      (hK₀.trans hK) (hfreq K hK)).trans (Nat.mul_le_mul_left _ hcard)
  have hbig' : (K : ℝ) ≤ 18 * (S.ncard : ℝ) := by exact_mod_cast hbig
  have hK' : 1 ≤ (K : ℝ) := by exact_mod_cast hK₀.trans hK
  have hbound : Real.sqrt X ≤ C * (2 * (K : ℝ)) := by
    have ht' : Real.sqrt X / C ≤ 2 * (K : ℝ) :=
      (Nat.lt_floor_add_one _).le.trans (by linarith)
    exact (div_le_iff₀ hC).mp ht' |>.trans_eq (mul_comm _ _)
  change ‖Real.sqrt X‖ ≤ (36 * C) * ‖(S.ncard : ℝ)‖
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    Real.sqrt X ≤ C * (2 * (K : ℝ)) := hbound
    _ ≤ C * (2 * (18 * (S.ncard : ℝ))) := by gcongr
    _ = (36 * C) * (S.ncard : ℝ) := by ring
theorem sparse_affine {b : ℕ → ℤ} {s : ℕ → Prop} [DecidablePred s] (e : ℕ)
    (hb : Tendsto (fun N : ℕ =>
      (((Finset.range N).filter (fun n => Odd (b n))).card : ℝ) /
        (N : ℝ)) atTop (𝓝 0))
    (hs : ∀ n, s n → Odd (b (24 * n + e))) :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter s).card : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun N => lt_of_lt_of_le ha (by positivity))
  · intro δ hδ
    have hδ' : 0 < δ / 25 := by positivity
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp hb).2 _ hδ')
    apply eventually_atTop.mpr
    refine ⟨max 1 (max N₀ e), ?_⟩
    intro N hN
    let M := 24 * N + e
    have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
    have he : e ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
    have hNM : N ≤ M := by dsimp [M]; omega
    have hNM₀ : N₀ ≤ M :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans hN).trans hNM
    have hM : (0 : ℝ) < M := by exact_mod_cast hN1.trans hNM
    have hbN := (div_lt_iff₀ hM).mp (hN₀ M hNM₀)
    have hinj : ((Finset.range N).filter s).card ≤
        ((Finset.range M).filter (fun n => Odd (b n))).card := by
      refine Finset.card_le_card_of_injOn (fun n => 24 * n + e) ?_ ?_
      · intro n hn
        obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hn
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hs _ h₂⟩
        have hlt := Finset.mem_range.mp h₁
        dsimp [M]
        omega
      · intro a ha b hb hab
        change 24 * a + e = 24 * b + e at hab
        omega
    have hinj' : (((Finset.range N).filter s).card : ℝ) ≤
        (((Finset.range M).filter (fun n => Odd (b n))).card : ℝ) := by exact_mod_cast hinj
    have hMle : (M : ℝ) ≤ 25 * (N : ℝ) := by
      exact_mod_cast (show M ≤ 25 * N by dsimp [M]; omega)
    have hδM := mul_le_mul_of_nonneg_left hMle hδ'.le
    refine (div_lt_iff₀ (by exact_mod_cast hN1 : (0 : ℝ) < N)).mpr ?_
    have eq : δ / 25 * (25 * (N : ℝ)) = δ * (N : ℝ) := by ring
    exact hinj'.trans_lt (hbN.trans_le (hδM.trans_eq eq))


/-- Serre's sparsity theorem at positive integer weight and level Γ₁(L). -/
def H1 : Prop :=
  ∀ (L : ℕ), 0 < L → ∀ (k : ℤ), 0 < k →
    ∀ (F : CuspForm (↑(CongruenceSubgroup.Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) k)
      (b : ℕ → ℤ),
      (∀ n, (UpperHalfPlane.qExpansion 1 F).coeff n = (b n : ℂ)) →
      Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n => Odd (b n))).card : ℝ) /
        (N : ℝ)) atTop (𝓝 0)

/-- Integral cusp-form realization of the pentagonal convolution modulo two.
Choosing 2^d > t makes the specific eta quotient positive at every cusp. -/
def H2 : Prop :=
  ∀ (t : ℕ), 0 < t → ∃ (d : ℕ)
    (F : CuspForm (↑(CongruenceSubgroup.Gamma1 (1152 * t)) : Subgroup (GL (Fin 2) ℝ))
      (2 ^ (d - 1) : ℤ))
    (b : ℕ → ℤ) (hT : t * 2 ^ d ≠ 0),
      t < 2 ^ d ∧
      (∀ z : UpperHalfPlane, F z =
        ModularForm.eta (24 * (t : ℂ) * (z : ℂ)) ^ (2 ^ d) *
        ModularForm.eta (24 * (z : ℂ)) / ModularForm.eta (48 * (z : ℂ))) ∧
      (∀ n, (UpperHalfPlane.qExpansion 1 F).coeff n = (b n : ℂ)) ∧
      (∀ n,
        (((pentagonalSeries (ZMod 2)).expand (t * 2 ^ d) hT) *
          (PowerSeries.mk fun m => (Nat.partitionNumber m : ZMod 2))).coeff n ≠ 0 →
          Odd (b (24 * n + (t * 2 ^ d - 1))))

theorem main : H1 → H2 → type_of% @PartitionParity.ahlgren.even := by
  intro hserre heta
  apply even_partition_progression
  intro t ht
  obtain ⟨d, F, b, _, _, _, hcoeff, hodd⟩ := heta t ht
  have hL : 0 < 1152 * t := by positivity
  have hk : (0 : ℤ) < 2 ^ (d - 1) := by positivity
  exact ⟨d, sparse_affine (t * 2 ^ d - 1)
    (hserre _ hL _ hk F b hcoeff) hodd⟩

end OMA.R_PartitionParity_ahlgren_even_R2
