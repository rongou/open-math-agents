import FormalConjectures.GreensOpenProblems.«43»
import Mathlib.NumberTheory.Chebyshev

/-!
# A high-agreement reduction for Green’s Problem 43

Credit: @bigdegenenergy.
-/

namespace OMA.R_Green43_green_43_variants_range_N051_N052_R3

open Filter Real
open Classical
open scoped Topology

/-- High agreement: some integer in `[0,N]` represents the chosen residues for at least
half the primes in the band. In particular this includes the all-zero assignment. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ,
    let P := (Nat.primesLE N).filter (fun (p : ℕ) =>
      (N : ℝ) ^ (0.51 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (0.52 : ℝ))
    (∃ b : ℤ, 0 ≤ b ∧ b ≤ (N : ℤ) ∧
      P.card ≤ 2 * (P.filter (fun (p : ℕ) => (p : ℤ) ∣ b - a p)).card) →
    (N : ℝ) ^ (1 - ε) ≤
      Green43.sievedCard N a ((N : ℝ) ^ (0.51 : ℝ)) ((N : ℝ) ^ (0.52 : ℝ))

/-- Open remainder: at every integer in `[0,N]`, strictly fewer than half the primes
agree with their prescribed residue there. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ,
    let P := (Nat.primesLE N).filter (fun (p : ℕ) =>
      (N : ℝ) ^ (0.51 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (0.52 : ℝ))
    (∀ b : ℤ, 0 ≤ b → b ≤ (N : ℤ) →
      2 * (P.filter (fun (p : ℕ) => (p : ℤ) ∣ b - a p)).card < P.card) →
    (N : ℝ) ^ (1 - ε) ≤
      Green43.sievedCard N a ((N : ℝ) ^ (0.51 : ℝ)) ((N : ℝ) ^ (0.52 : ℝ))

/-- Apply Chebyshev at half the upper endpoint and discard the primes below the lower endpoint. -/
lemma band_card (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ ((0.52 : ℝ) - δ) ≤
      (((Nat.primesLE N).filter (fun (p : ℕ) =>
        (N : ℝ) ^ (0.51 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (0.52 : ℝ))).card : ℝ) := by
  let d := min δ (0.005 : ℝ)
  have hd : 0 < d := lt_min hδ (by norm_num)
  have hdδ : d ≤ δ := min_le_left _ _
  have hd005 : d ≤ 0.005 := min_le_right _ _
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hn : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  let X : ℕ → ℝ := fun N => (N : ℝ) ^ (0.52 : ℝ) / 2
  have hX : Tendsto X atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.52)).comp hn).atTop_div_const (by norm_num)
  have hX2 : Tendsto (fun N => X N + 2) atTop atTop := tendsto_atTop_add_const_right _ _ hX
  have hlog := hn.eventually ((isLittleO_log_rpow_atTop hd).bound (show 0 < log 2 / 8 by positivity))
  have hlog' := hX2.eventually ((isLittleO_log_id_atTop).bound (show 0 < log 2 / 4 by positivity))
  filter_upwards [eventually_gt_atTop (1 : ℕ), hX.eventually_ge_atTop 6, hlog, hlog'] with N hN hX6 hL hL'
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN'
  have hX1 : 1 < X N := by linarith
  have hpowle : (N : ℝ) ^ (0.52 : ℝ) ≤ N := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hN'.le (show (0.52 : ℝ) ≤ 1 by norm_num)
  have hXN : X N ≤ N := by dsimp [X]; linarith
  have hXlt : X N < (N : ℝ) ^ (0.52 : ℝ) := by dsimp [X]; linarith [rpow_pos_of_pos hN0 (0.52 : ℝ)]
  have hlogX : log (X N) ≤ log 2 / 8 * (N : ℝ) ^ d := by
    refine (log_le_log (by linarith) hXN).trans ?_
    simpa only [norm_of_nonneg (log_nonneg hN'.le),
      norm_of_nonneg (rpow_nonneg hN0.le d)] using hL
  have hlogX2 : log (X N + 2) ≤ log 2 / 4 * (X N + 2) := by
    have ht : 1 ≤ X N + 2 := by linarith
    simpa only [id, norm_of_nonneg (log_nonneg ht),
      norm_of_nonneg (show 0 ≤ X N + 2 by linarith)] using hL'
  have hnum : X N * (log 2 / 2) ≤ (X N - 1) * log 2 - log (X N + 2) := by
    nlinarith [mul_nonneg (show 0 ≤ X N - 6 by linarith) h2.le]
  have hpow : (N : ℝ) ^ ((0.52 : ℝ) - d) * (N : ℝ) ^ d = (N : ℝ) ^ (0.52 : ℝ) := by
    rw [← rpow_add hN0, sub_add_cancel]
  have hpi : 2 * (N : ℝ) ^ ((0.52 : ℝ) - d) ≤ (Nat.primeCounting ⌊X N⌋₊ : ℝ) := by
    refine le_trans ((le_div_iff₀ (log_pos hX1)).2 ?_) (Chebyshev.pi_ge' hX1)
    calc
      2 * (N : ℝ) ^ ((0.52 : ℝ) - d) * log (X N)
          ≤ 2 * (N : ℝ) ^ ((0.52 : ℝ) - d) * (log 2 / 8 * (N : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_left hlogX (by positivity)
      _ = X N * (log 2 / 2) := by dsimp [X]; rw [← hpow]; ring
      _ ≤ _ := hnum
  let S := Nat.primesLE ⌊X N⌋₊
  let L := (N : ℝ) ^ (0.51 : ℝ)
  let A := S.filter (fun (p : ℕ) => L ≤ (p : ℝ))
  let B := S.filter (fun (p : ℕ) => ¬ L ≤ (p : ℝ))
  have hS : A.card + B.card = S.card := S.card_filter_add_card_filter_not _
  have hA : A ⊆ (Nat.primesLE N).filter (fun (p : ℕ) =>
      (N : ℝ) ^ (0.51 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (0.52 : ℝ)) := by
    intro p hp
    obtain ⟨hp, hlo⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpx, hpprime⟩ := Nat.mem_primesLE.mp hp
    have hpX : (p : ℝ) ≤ X N := (Nat.cast_le.mpr hpx).trans (Nat.floor_le (by linarith))
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by exact_mod_cast hpX.trans hXN, hpprime⟩,
      hlo, hpX.trans_lt hXlt⟩
  have hB : B.card ≤ ⌊L⌋₊ := by
    calc
      B.card ≤ (Finset.Icc 1 ⌊L⌋₊).card := Finset.card_le_card (by
        intro p hp
        obtain ⟨hp, hlo⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le,
          Nat.le_floor (le_of_lt (lt_of_not_ge hlo))⟩)
      _ = _ := by simp
  have hBl : (B.card : ℝ) ≤ L :=
    (Nat.cast_le.mpr hB).trans (Nat.floor_le (by dsimp [L]; positivity))
  have hLpow : L ≤ (N : ℝ) ^ ((0.52 : ℝ) - d) :=
    rpow_le_rpow_of_exponent_le hN'.le (by linarith)
  have hSm : 2 * (N : ℝ) ^ ((0.52 : ℝ) - d) ≤ (S.card : ℝ) := by
    simpa only [S, Nat.primesLE_card_eq_primeCounting] using hpi
  have hSc : (A.card : ℝ) + (B.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hS
  calc
    (N : ℝ) ^ ((0.52 : ℝ) - δ) ≤ (N : ℝ) ^ ((0.52 : ℝ) - d) :=
      rpow_le_rpow_of_exponent_le hN'.le (by linarith)
    _ ≤ (A.card : ℝ) := by linarith
    _ ≤ _ := Nat.cast_le.mpr (Finset.card_le_card hA)

/-- Count products from the agreeing primes, translated from the common representative
in the direction with room for at least half of `[1,N]`. -/
private lemma count_agreeing (N M : ℕ) (a : ℕ → ℤ) (lo hi : ℝ)
    (Q : Finset ℕ) (b : ℤ) (hb : 0 ≤ b) (hbN : b ≤ (N : ℤ))
    (hQ : ∀ p ∈ Q, p.Prime ∧ lo ≤ (p : ℝ) ∧ (p : ℝ) < hi ∧
      (p : ℤ) ∣ b - a p)
    (hM : ∀ p ∈ Q, M < p ∧ 2 * (p * M) ≤ N) :
    Q.card * M ≤ Green43.sievedCard N a lo hi := by
  let T := Q ×ˢ Finset.Icc 1 M
  let f : ℕ × ℕ → ℤ := fun (p,k) =>
    if 2 * b ≤ (N : ℤ) then b + (p : ℤ) * (k : ℤ) else b - (p : ℤ) * (k : ℤ)
  have hmem : ∀ (p k : ℕ), (p,k) ∈ T → p ∈ Q ∧ 1 ≤ k ∧ k ≤ M := by
    intro p k h
    simpa only [T, Finset.mem_product, Finset.mem_Icc] using h
  have hc := Finset.card_le_card_of_injOn f (s := T) (t := Green43.sievedSet N a lo hi) ?_ ?_
  · simpa [T, Green43.sievedCard] using hc
  · rintro ⟨p,k⟩ ht
    obtain ⟨hp, hk, hkM⟩ := hmem p k ht
    obtain ⟨hpP, hlo, hhi, hdvd⟩ := hQ p hp
    have hpk : (1 : ℤ) ≤ (p : ℤ) * (k : ℤ) := by
      exact_mod_cast (show 1 ≤ p * k from Nat.mul_pos hpP.pos hk)
    have hpkN : 2 * ((p : ℤ) * (k : ℤ)) ≤ (N : ℤ) := by
      exact_mod_cast (show 2 * (p * k) ≤ N from
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left p hkM)).trans (hM p hp).2)
    have hd : (p : ℤ) ∣ (p : ℤ) * (k : ℤ) := dvd_mul_right _ _
    change f (p,k) ∈ Green43.sievedSet N a lo hi
    rw [Green43.sievedSet, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, p, hpP, hlo, hhi, ?_⟩
    · dsimp [f]; split <;> omega
    · dsimp [f]; split <;> omega
    · dsimp [f]
      split
      · rw [show b + (p : ℤ) * k - a p = (b - a p) + (p : ℤ) * k by ring]
        exact dvd_add hdvd hd
      · rw [show b - (p : ℤ) * k - a p = (b - a p) - (p : ℤ) * k by ring]
        exact dvd_sub hdvd hd
  · rintro ⟨p,k⟩ ht ⟨q,l⟩ hu heq
    obtain ⟨hp,hk,hkM⟩ := hmem p k ht
    obtain ⟨hq,hl,hlM⟩ := hmem q l hu
    have hmulZ : (p : ℤ) * (k : ℤ) = (q : ℤ) * (l : ℤ) := by
      dsimp [f] at heq
      split_ifs at heq <;> omega
    have hmul : p * k = q * l := by exact_mod_cast hmulZ
    have hd : p ∣ q * l := hmul ▸ dvd_mul_right p k
    have hpq : p = q := by
      rcases ((hQ p hp).1.dvd_mul.mp hd) with hpq | hpl
      · exact ((Nat.dvd_prime (hQ q hq).1).mp hpq).resolve_left (hQ p hp).1.ne_one
      · have hp₁ := Nat.le_of_dvd hl hpl
        have hpM := (hM p hp).1
        omega
    subst q
    have : k = l := Nat.eq_of_mul_eq_mul_left (hQ p hp).1.pos hmul
    subst l
    rfl

/-- The high-agreement case is unconditional. -/
lemma high_agreement : H1 := by
  intro ε hε
  have hn : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hm := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.48)).comp hn).eventually_ge_atTop 4
  have hsave := ((tendsto_rpow_atTop (show 0 < ε / 2 by linarith)).comp hn).eventually_ge_atTop 8
  filter_upwards [eventually_gt_atTop (1 : ℕ), band_card (ε/2) (by positivity), hm, hsave] with N hN hP h4 h8
  change 4 ≤ (N : ℝ) ^ (0.48 : ℝ) at h4
  change 8 ≤ (N : ℝ) ^ (ε / 2) at h8
  dsimp only
  intro a
  let P := (Nat.primesLE N).filter (fun (p : ℕ) =>
      (N : ℝ) ^ (0.51 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (0.52 : ℝ))
  rintro ⟨b,hb,hbN,hbP⟩
  let Q := P.filter (fun (p : ℕ) => (p : ℤ) ∣ b - a p)
  let M := ⌊(N : ℝ) ^ (0.48 : ℝ) / 2⌋₊
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN1
  have hQ : ∀ p ∈ Q, p.Prime ∧ (N : ℝ) ^ (0.51 : ℝ) ≤ (p : ℝ) ∧
      (p : ℝ) < (N : ℝ) ^ (0.52 : ℝ) ∧ (p : ℤ) ∣ b - a p := by
    intro p hp
    obtain ⟨hp, ha⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp, hlo, hhi⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primesLE hp, hlo, hhi, ha⟩
  have hMle : (M : ℝ) ≤ (N : ℝ) ^ (0.48 : ℝ) / 2 := Nat.floor_le (by positivity)
  have hprod : (N : ℝ) ^ (0.52 : ℝ) * (N : ℝ) ^ (0.48 : ℝ) = (N : ℝ) := by
    rw [← rpow_add hN0]; norm_num
  have hM : ∀ p ∈ Q, M < p ∧ 2 * (p * M) ≤ N := by
    intro p hp
    obtain ⟨_, hlo, hhi, _⟩ := hQ p hp
    constructor
    · have hn48 : (N : ℝ) ^ (0.48 : ℝ) < (N : ℝ) ^ (0.51 : ℝ) :=
        rpow_lt_rpow_of_exponent_lt hN1 (by norm_num)
      have : (M : ℝ) < p := by linarith [rpow_pos_of_pos hN0 (0.48 : ℝ)]
      exact_mod_cast this
    · have hcalc : 2 * ((p : ℝ) * (M : ℝ)) ≤ N := by
        calc
          2 * ((p : ℝ) * (M : ℝ)) ≤ 2 * ((N : ℝ) ^ (0.52 : ℝ) * ((N : ℝ) ^ (0.48 : ℝ) / 2)) := by gcongr
          _ = _ := by linarith [hprod]
      exact_mod_cast hcalc
  have hcount := count_agreeing N M a _ _ Q b hb hbN hQ hM
  change (N : ℝ) ^ ((0.52 : ℝ) - ε / 2) ≤ (P.card : ℝ) at hP
  have hhalf : (P.card : ℝ) ≤ 2 * (Q.card : ℝ) := by
    change P.card ≤ 2 * Q.card at hbP
    exact_mod_cast hbP
  have hQlb : (N : ℝ) ^ ((0.52 : ℝ) - ε / 2) / 2 ≤ (Q.card : ℝ) := by linarith
  have hMlb : (N : ℝ) ^ (0.48 : ℝ) / 4 ≤ (M : ℝ) := by
    have hh : (N : ℝ) ^ (0.48 : ℝ) / 2 < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hcombine : (N : ℝ) ^ (1 - ε) * (N : ℝ) ^ (ε/2) =
      (N : ℝ) ^ ((0.52 : ℝ) - ε / 2) * (N : ℝ) ^ (0.48 : ℝ) := by
    rw [← rpow_add hN0, ← rpow_add hN0]
    congr 1
    ring
  calc
    (N : ℝ) ^ (1 - ε) ≤ (N : ℝ) ^ (1 - ε) * (N : ℝ) ^ (ε/2) / 8 := by
      exact (le_div_iff₀ (by norm_num)).2 (mul_le_mul_of_nonneg_left h8 (by positivity))
    _ = ((N : ℝ) ^ ((0.52 : ℝ) - ε/2) / 2) * ((N : ℝ) ^ (0.48 : ℝ) / 4) := by rw [hcombine]; ring
    _ ≤ (Q.card : ℝ) * (M : ℝ) := mul_le_mul hQlb hMlb (by positivity) (by positivity)
    _ ≤ _ := by exact_mod_cast hcount

/-- Take a common eventual threshold, then split on the existence of a high-agreement point. -/
theorem main : H1 → H2 → type_of% @Green43.green_43.variants.range_N051_N052 := by
  intro h₁ h₂ ε hε
  filter_upwards [h₁ ε hε, h₂ ε hε] with N hlarge hsmall
  intro a
  let P := (Nat.primesLE N).filter (fun (p : ℕ) =>
      (N : ℝ) ^ (0.51 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ (0.52 : ℝ))
  by_cases h : ∃ b : ℤ, 0 ≤ b ∧ b ≤ (N : ℤ) ∧
      P.card ≤ 2 * (P.filter (fun (p : ℕ) => (p : ℤ) ∣ b - a p)).card
  · exact hlarge a h
  · apply hsmall a
    intro b hb hbN
    exact lt_of_not_ge (fun hc => h ⟨b,hb,hbN,hc⟩)

end OMA.R_Green43_green_43_variants_range_N051_N052_R3
