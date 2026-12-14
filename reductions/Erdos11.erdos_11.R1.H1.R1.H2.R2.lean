import OMAReductions.R_Erdos11_erdos_11_R1_H1_R1

/-!
# Repeated prime-square hits in a dyadic window
For exponent windows of lengths 156 through 201 the only new repeated
prime above 23 is 31. In larger windows the order of 2 modulo each prime
square determines the maximum number of repeats. A small product of the
prime squares lets one odd integer simultaneously attain those maxima.
For larger products a residue and its distance from the start of the
window determine which choices of phases are realizable.
-/
-- Credit: @William7743

namespace E11Window

theorem dyadic_attainer (L Q : ℕ) (hL : 156 ≤ L) (hQ : Odd Q) (hfits : 2 * Q ≤ 2 ^ L) :
    ∃ n : ℕ, Odd n ∧ 10 ^ 7 ≤ n ∧ Nat.log 2 (n - 1) = L ∧
      2 ^ L < n ∧ n ≡ 2 [MOD Q] := by
  let B : ℕ := 2 ^ L
  have hlarge : 10 ^ 7 ≤ B := by
    calc
      10 ^ 7 ≤ 2 ^ (156 : ℕ) := by norm_num
      _ ≤ B := Nat.pow_le_pow_right (by decide) hL
  have hQpos : 0 < Q := by
    obtain ⟨k, hk⟩ := hQ
    omega
  have hbase : Q + 2 ≤ B := by
    change 2 * Q ≤ B at hfits
    omega
  let x := B - (Q + 2)
  let j := x / (2 * Q)
  let n := Q + 2 + (j + 1) * (2 * Q)
  have hdiv : x % (2 * Q) + j * (2 * Q) = x := by
    simpa [j, Nat.mul_comm] using Nat.mod_add_div x (2 * Q)
  have hmod : x % (2 * Q) < 2 * Q := Nat.mod_lt _ (by omega)
  have hx : x + (Q + 2) = B := Nat.sub_add_cancel hbase
  have hn : n = Q + 2 + (j * (2 * Q) + 2 * Q) := by
    dsimp [n]
    ring
  have hlo : B < n := by omega
  have hhi : n ≤ B + B := by
    change 2 * Q ≤ B at hfits
    omega
  refine ⟨n, ?_, by omega, ?_, hlo, ?_⟩
  · obtain ⟨k, hk⟩ := hQ
    refine ⟨k + 1 + (j + 1) * Q, ?_⟩
    rw [hn]
    linear_combination hk
  · apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · rw [pow_succ]
      change n - 1 < B * 2
      omega
  · have hn' : n = 2 + (1 + 2 * (j + 1)) * Q := by
      dsimp [n]
      ring
    rw [hn']
    simp [Nat.ModEq]

end E11Window

namespace E11Window

theorem normalized_first_member (K b a : ℕ) (hK : 0 < K) :
    b + (a + (K - b % K)) % K ≡ a [MOD K] := by
  have hmod : b % K ≤ K := (Nat.mod_lt b hK).le
  change (b + (a + (K - b % K)) % K) % K = a % K
  calc
    _ = (b % K + (a + (K - b % K))) % K := by
      calc
        _ = (b % K + (a + (K - b % K)) % K) % K := by
          rw [Nat.add_mod b]
          simp
        _ = _ := by
          rw [Nat.add_mod (b % K) (a + (K - b % K)) K]
          simp
    _ = (a + K) % K := by congr 1; omega
    _ = a % K := by simp

theorem normalized_window_iff (K W b a : ℕ) (hK : 0 < K) :
    (∃ n : ℕ, b ≤ n ∧ n < b + W ∧ n ≡ a [MOD K]) ↔
      (a + (K - b % K)) % K < W := by
  let r := (a + (K - b % K)) % K
  have hr : r < K := Nat.mod_lt _ hK
  have hfirst : b + r ≡ a [MOD K] := normalized_first_member K b a hK
  change (∃ n : ℕ, b ≤ n ∧ n < b + W ∧ n ≡ a [MOD K]) ↔ r < W
  constructor
  · rintro ⟨n, hbn, hnW, hn⟩
    have hd : b + (n - b) = n := Nat.add_sub_of_le hbn
    have hc : b + r ≡ b + (n - b) [MOD K] := by
      rw [hd]
      exact hfirst.trans hn.symm
    have heq : r % K = (n - b) % K := Nat.ModEq.add_left_cancel' b hc
    rw [Nat.mod_eq_of_lt hr] at heq
    have hle := Nat.mod_le (n - b) K
    omega
  · intro hrW
    exact ⟨b + r, by omega, by omega, hfirst⟩

end E11Window

/- Sharp bounds for repeated square divisors in a dyadic window. -/

open Finset

namespace E11Window

private theorem capacity_div (L r : ℕ) (hl : 0 < L) (hr : 0 < r) :
    (L / r + (if L % r = 0 then 0 else 1)) - 1 = (L - 1) / r := by
  have hdecomp := Nat.div_add_mod L r
  rw [Nat.mul_comm r] at hdecomp
  have hrem := Nat.mod_lt L hr
  apply Eq.symm
  apply (Nat.div_eq_iff hr).mpr
  split_ifs with hz
  · have hq : 1 ≤ L / r := by
      apply Nat.pos_of_ne_zero
      intro hzero
      simp [hzero, hz] at hdecomp
      omega
    have hmul : (L / r - 1) * r + r = (L / r) * r := by
      conv_rhs => rw [← Nat.sub_add_cancel hq, Nat.add_mul, Nat.one_mul]
    simp only [Nat.add_zero]
    omega
  · rw [Nat.add_sub_cancel]
    omega

private theorem window_filter (n L m : ℕ) (fits : 2^L < n) :
    (range L).filter (fun j => m ∣ n - 2^(j+1)) =
      (range L).filter (fun j => 2^(j+1) ≡ n [MOD m]) := by
  apply filter_congr
  intro j hj
  have hj' := mem_range.mp hj
  exact (Nat.modEq_iff_dvd'
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j+1 ≤ L)).trans fits.le)).symm

theorem capacity (n L p r : ℕ) (hp : p.Prime) (_hb : 23 < p)
    (hc : Nat.Coprime 2 p) (hr : r = orderOf (ZMod.unitOfCoprime 2 (hc.pow_right 2)))
    (hl : 0 < L) (fits : 2^L < n) :
    ((range L).filter (fun j => p^2 ∣ n - 2^(j+1))).card - 1 ≤ (L-1)/r := by
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  subst r
  rw [window_filter _ _ _ fits, ← capacity_div _ _ hl (orderOf_pos _)]
  exact Nat.sub_le_sub_right (Erdos11Sieve.one_class_bound (p^2) n 1 L (hc.pow_right 2)) 1

theorem attain_capacity (n L p r : ℕ) (_hp : p.Prime) (_hb : 23 < p)
    (hc : Nat.Coprime 2 p) (hr : r = orderOf (ZMod.unitOfCoprime 2 (hc.pow_right 2)))
    (hl : 0 < L) (fits : 2^L < n) (hmod : n ≡ 2 [MOD p^2]) :
    ((range L).filter (fun j => p^2 ∣ n - 2^(j+1))).card - 1 = (L-1)/r := by
  have hrpos : 0 < r := by
    rw [hr]
    exact orderOf_pos _
  have hcfilter :
      (range L).filter (fun j => 2^(j+1) ≡ n [MOD p^2]) =
        (range L).filter (fun j => j ≡ 0 [MOD r]) := by
    ext j
    have hsplit : 2^(j+1) ≡ n [MOD p^2] ↔ 2^(j+1) ≡ 2 [MOD p^2] :=
      ⟨fun h => h.trans hmod, fun h => h.trans hmod.symm⟩
    have hclass : 2^(j+1) ≡ 2 [MOD p^2] ↔ j ≡ 0 [MOD r] := by
      rw [hr]
      simpa using Erdos11Sieve.powers_same_class (p^2) (hc.pow_right 2) j 0 1
    simp only [mem_filter, hsplit, hclass]
  rw [window_filter _ _ _ fits, hcfilter, ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card _ hrpos 0]
  simp only [Nat.zero_mod]
  rw [← capacity_div L r hl hrpos]
  by_cases hz : L % r = 0
  · simp [hz]
  · have hpos : 0 < L % r := Nat.pos_of_ne_zero hz
    simp [hz, hpos]

end E11Window

/- A nonempty window of hits lies in a single phase of the order modulo a prime square. -/

namespace E11Window

private theorem phase_hit (n L p j : ℕ) (fits : 2^L < n) (hj : j < L) :
    p^2 ∣ n - 2^(j+1) ↔ n ≡ 2^(j+1) [MOD p^2] := by
  have hpow : 2^(j+1) ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hj)).trans fits.le
  exact (Nat.modEq_iff_dvd' hpow).symm.trans ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩

theorem phase_count (n L p r a : ℕ) (_hp : p.Prime) (_hb : 23 < p)
    (hc : Nat.Coprime 2 p) (hr : r = orderOf (ZMod.unitOfCoprime 2 (hc.pow_right 2)))
    (fits : 2^L < n) (ha : a < r) (hm : n ≡ 2^(a+1) [MOD p^2]) (haL : a < L) :
    (((Finset.range L).filter fun j => p^2 ∣ n - 2^(j+1)).card - 1) =
      (L - 1 - a) / r := by
  have : NeZero (p^2) := ⟨pow_ne_zero _ _hp.ne_zero⟩
  have hrpos : 0 < r := hr ▸ orderOf_pos _
  have hfilter : ((Finset.range L).filter fun j => p^2 ∣ n - 2^(j+1)) =
      (Finset.range L).filter (fun j => j ≡ a [MOD r]) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun hj => ?_
    rw [phase_hit n L p j fits hj, hr, ← Erdos11Sieve.powers_same_class (p^2) (hc.pow_right 2)]
    exact ⟨fun h => h.symm.trans hm, fun h => hm.trans h.symm⟩
  rw [hfilter, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card L hrpos a,
    Nat.mod_eq_of_lt ha]
  have hdecomp : L % r + (L / r) * r = L := by
    simpa [Nat.mul_comm] using Nat.mod_add_div L r
  have hmod := Nat.mod_lt L hrpos
  by_cases h : a < L % r
  · rw [if_pos h, Nat.add_sub_cancel]
    symm
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul, Nat.one_mul]
      omega
  · rw [if_neg h, Nat.add_zero]
    have hq : 0 < L / r := by
      by_cases he : L / r = 0
      · rw [he, Nat.zero_mul, Nat.add_zero] at hdecomp
        omega
      · exact Nat.pos_of_ne_zero he
    symm
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul, Nat.one_mul]
      omega
    · rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hq)]
      omega

theorem phase_exists (n L p r : ℕ) (_hp : p.Prime)
    (hc : Nat.Coprime 2 p) (hr : r = orderOf (ZMod.unitOfCoprime 2 (hc.pow_right 2)))
    (fits : 2^L < n)
    (hits : ((Finset.range L).filter fun j => p^2 ∣ n - 2^(j+1)).Nonempty) :
    ∃ a : ℕ, a < r ∧ a < L ∧ n ≡ 2^(a+1) [MOD p^2] := by
  have : NeZero (p^2) := ⟨pow_ne_zero _ _hp.ne_zero⟩
  have hrpos : 0 < r := hr ▸ orderOf_pos _
  obtain ⟨j, hj⟩ := hits
  obtain ⟨hjrange, hjdvd⟩ := Finset.mem_filter.mp hj
  have hjL := Finset.mem_range.mp hjrange
  have hjn := (phase_hit n L p j fits hjL).mp hjdvd
  have hja : j ≡ j % r [MOD r] := by simp [Nat.ModEq]
  have hjp := (Erdos11Sieve.powers_same_class (p^2) (hc.pow_right 2) j (j % r) 1).mpr
    (hr ▸ hja)
  exact ⟨j % r, Nat.mod_lt _ hrpos, (Nat.mod_le _ _).trans_lt hjL, hjn.trans hjp⟩

end E11Window
namespace E11Window

theorem raw_order {p : ℕ} (hc : Nat.Coprime 2 p) :
    orderOf (2 : ZMod (p^2)) = orderOf (ZMod.unitOfCoprime 2 (hc.pow_right 2)) := by
  simpa [ZMod.coe_unitOfCoprime] using
    (orderOf_units (y := ZMod.unitOfCoprime 2 (hc.pow_right 2)))

end E11Window

namespace OMA.R_Erdos11_erdos_11_R1_H1_R1_H2_R2

open Finset

/-- At most one excess hit across the first 46 lengths of the tail. -/
def H1 : Prop := ∀ n L : ℕ, 156 ≤ L → L ≤ 201 → 2 ^ L < n →
  let hits := fun p : ℕ => (range L).filter fun j => p^2 ∣ n-2^(j+1)
  let active := ((range (n+1)).filter Nat.Prime).filter fun p => 23<p ∧ (hits p).Nonempty
  ∑ p ∈ active, ((hits p).card-1) ≤ 1

/-- The simultaneous maximum when the dyadic interval contains a whole residue period. -/
def H2 : Prop := ∀ (L : ℕ) (S : Finset ℕ), 201 < L →
  (∀ p ∈ S, p.Prime ∧ 23 < p) → 2 * (∏ p ∈ S, p^2) ≤ 2^L →
  10 * (∑ p ∈ S, (L-1) / orderOf (2 : ZMod (p^2))) + 41 ≤ 2*L

/-- For a period longer than the interval, test only residues whose least
nonnegative offset lies in the interval. The exponent phases start at zero. -/
def H3 : Prop := ∀ (L : ℕ) (S : Finset ℕ) (a : ℕ → ℕ) (x : ℕ), 201 < L →
  let K := 2 * ∏ p ∈ S, p^2
  let b := 2^L+1
  let r := fun p : ℕ => orderOf (2 : ZMod (p^2))
  2^L < K → x < K → Odd x → (x + (K - b%K))%K < 2^L →
  (∀ p ∈ S, p.Prime ∧ 23 < p ∧ a p < r p ∧ a p + r p < L ∧
    x ≡ 2^(a p + 1) [MOD p^2]) →
  10 * (∑ p ∈ S, (L-1-a p) / r p) + 41 ≤ 2*L

end OMA.R_Erdos11_erdos_11_R1_H1_R1_H2_R2

namespace OMA.R_Erdos11_erdos_11_R1_H1_R1_H2_R2
open Finset E11Window

theorem necessary_small (hh : OMA.R_Erdos11_erdos_11_R1_H1_R1.H2) : H2 := by
  classical
  intro L S hL hS hsmall
  let Q := ∏ p ∈ S, p^2
  have hodd : Odd Q := Finset.prod_induction (fun p : ℕ => p^2) (fun x : ℕ => Odd x)
    (fun _ _ hx hy => hx.mul hy) (by decide) (fun p hp =>
      ((hS p hp).1.odd_of_ne_two (by have := (hS p hp).2; omega)).pow)
  obtain ⟨n, hn, hbig, hlog, fits, halign⟩ :=
    dyadic_attainer L Q (by omega) hodd hsmall
  let hits := fun p : ℕ => (range L).filter fun j => p^2 ∣ n - 2^(j+1)
  let active := ((range (n+1)).filter Nat.Prime).filter fun p => 23 < p ∧ (hits p).Nonempty
  have hbudget := hh n hn hbig
  dsimp only at hbudget
  rw [hlog] at hbudget
  have hq (p : ℕ) (hp : p ∈ S) : p^2 ∣ Q := Finset.dvd_prod_of_mem _ hp
  have hal (p : ℕ) (hp : p ∈ S) : n ≡ 2 [MOD p^2] := halign.of_dvd (hq p hp)
  have hsub : S ⊆ active := by
    intro p hp
    obtain ⟨hprime, hlarge⟩ := hS p hp
    have hQpos : 0 < Q := hodd.pos
    have hs := Nat.le_of_dvd hQpos (hq p hp)
    have hpsq : p ≤ p^2 := by simpa using Nat.pow_le_pow_right (by omega : 0<p) (show 1≤2 by decide)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by change 2*Q ≤ 2^L at hsmall; omega),hprime⟩,
      hlarge, 0, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩⟩
    change p^2 ∣ n-2
    exact (Nat.modEq_iff_dvd' (by omega : 2 ≤ n)).mp (hal p hp).symm
  have hc (p : ℕ) (hp : p ∈ S) : Nat.Coprime 2 p :=
    (Nat.coprime_primes Nat.prime_two (hS p hp).1).mpr (by have := (hS p hp).2; omega)
  have heq : (∑ p ∈ S, (L-1) / orderOf (2 : ZMod (p^2))) =
      ∑ p ∈ S, ((hits p).card-1) := by
    apply sum_congr rfl
    intro p hp
    exact (attain_capacity n L p _ (hS p hp).1 (hS p hp).2 (hc p hp)
      (raw_order (hc p hp)) (by omega) fits (hal p hp)).symm
  rw [heq]
  have hb : 10*(∑ p ∈ active, ((hits p).card-1))+41 ≤ 2*L := hbudget (by omega)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le ((hits i).card-1))
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos11_erdos_11_R1_H1_R1.H2 := by
  classical
  intro hf hs hl n hn hnlarge L hits active hL
  have fits : 2^L < n := lt_of_le_of_lt (Nat.pow_log_le_self 2 (by omega : n-1 ≠ 0)) (by omega)
  by_cases hshort : L ≤ 201
  · have hsmall : ∑ p ∈ active, ((hits p).card-1) ≤ 1 := hf n L hL hshort fits
    omega
  let S := active.filter fun p => 1 < (hits p).card
  have hmem (p : ℕ) (hp : p ∈ S) : p ∈ active := (mem_filter.mp hp).1
  have hprime (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 23 < p :=
    ⟨(mem_filter.mp (mem_filter.mp (hmem p hp)).1).2,(mem_filter.mp (hmem p hp)).2.1⟩
  have cop (p : ℕ) (hp : p ∈ S) : Nat.Coprime 2 p :=
    (Nat.coprime_primes Nat.prime_two (hprime p hp).1).mpr (by have := (hprime p hp).2; omega)
  have hrestrict : ∑ p ∈ S, ((hits p).card-1) = ∑ p ∈ active, ((hits p).card-1) := by
    apply sum_subset (filter_subset ..)
    intro p hp h
    have ht : ¬1 < (hits p).card := fun hh => h (mem_filter.mpr ⟨hp,hh⟩)
    omega
  rw [← hrestrict]
  let r := fun p : ℕ => orderOf (2 : ZMod (p^2))
  let K := 2 * ∏ p ∈ S, p^2
  by_cases hsmall : K ≤ 2^L
  · have hb := hs L S (by omega) hprime hsmall
    have hle : (∑ p ∈ S, ((hits p).card-1)) ≤ ∑ p ∈ S, (L-1)/r p := by
      apply sum_le_sum
      intro p hp
      exact capacity n L p _ (hprime p hp).1 (hprime p hp).2 (cop p hp)
        (raw_order (cop p hp)) (by omega) fits
    change 10*(∑ p ∈ S, (L-1)/r p)+41 ≤ 2*L at hb
    omega
  have hph (p : ℕ) (hp : p ∈ S) : ∃ a, a < r p ∧ a < L ∧ n ≡ 2^(a+1) [MOD p^2] :=
    phase_exists n L p _ (hprime p hp).1 (cop p hp) (raw_order (cop p hp)) fits
      (mem_filter.mp (hmem p hp)).2.2
  choose! a ha using hph
  have hcount (p : ℕ) (hp : p ∈ S) : (hits p).card-1 = (L-1-a p)/r p :=
    phase_count n L p _ _ (hprime p hp).1 (hprime p hp).2 (cop p hp)
      (raw_order (cop p hp)) fits (ha p hp).1 (ha p hp).2.2 (ha p hp).2.1
  let x := n % K
  have hpos : 0 < K := lt_of_le_of_lt (Nat.zero_le _) (lt_of_not_ge hsmall)
  have hnmod : n ≡ x [MOD K] := (Nat.mod_modEq n K).symm
  have hxodd : Odd x := by
    rw [Nat.odd_iff] at hn ⊢
    have h2 := hnmod.of_dvd (show 2 ∣ K from ⟨_, rfl⟩)
    change n%2=x%2 at h2
    omega
  have hhi : n < (2^L+1) + 2^L := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1<2) (n-1)
    change n-1 < 2^(L+1) at hh
    rw [pow_succ] at hh
    omega
  have hw := (normalized_window_iff K (2^L) (2^L+1) x hpos).mp ⟨n,by omega,hhi,hnmod⟩
  have hdata (p : ℕ) (hp : p ∈ S) :
      p.Prime ∧ 23 < p ∧ a p < r p ∧ a p + r p < L ∧ x ≡ 2^(a p+1) [MOD p^2] := by
    have hr : 0 < r p := by dsimp [r]; rw [raw_order (cop p hp)]; exact orderOf_pos _
    have hc := hcount p hp
    have nonzero := (mem_filter.mp hp).2
    have hdiv : 0 < (L-1-a p)/r p := by omega
    have hh := (Nat.div_pos_iff.mp hdiv).2
    have hq : p^2 ∣ K := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) _
    exact ⟨(hprime p hp).1, (hprime p hp).2, (ha p hp).1, by omega,
      (hnmod.of_dvd hq).symm.trans (ha p hp).2.2⟩
  have hb := hl L S a x (by omega) (by change 2^L<K; omega) (Nat.mod_lt _ hpos) hxodd hw hdata
  rw [Finset.sum_congr rfl hcount]
  exact hb

end OMA.R_Erdos11_erdos_11_R1_H1_R1_H2_R2

/- Necessity of the large-period window condition. -/

namespace OMA.R_Erdos11_erdos_11_R1_H1_R1_H2_R2

open Finset

theorem necessary_large (hh : OMA.R_Erdos11_erdos_11_R1_H1_R1.H2) : H3 := by
  intro L S a x hL K b r hKlarge _ hxodd hwindow hS
  have hK : 0 < K := by omega
  obtain ⟨n, hbn, hnb, hnx⟩ :=
    (E11Window.normalized_window_iff K (2^L) b x hK).mpr hwindow
  change 2^L + 1 ≤ n at hbn
  change n < (2^L + 1) + 2^L at hnb
  have fits : 2^L < n := by omega
  have hlarge : 10^7 ≤ n := by
    calc
      10^7 ≤ 2^(156 : ℕ) := by norm_num
      _ ≤ 2^L := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ n := fits.le
  have hlog : Nat.log 2 (n - 1) = L := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · rw [pow_succ]
      omega
  have hodd : Odd n := by
    have htwo : 2 ∣ K := dvd_mul_right _ _
    have hmod : n % 2 = x % 2 := hnx.of_dvd htwo
    simpa only [Nat.odd_iff, hmod] using hxodd
  let hits := fun p : ℕ => (range L).filter fun j => p^2 ∣ n - 2^(j+1)
  let active := ((range (n+1)).filter Nat.Prime).filter fun p => 23<p ∧ (hits p).Nonempty
  have hnphase (p : ℕ) (hp : p ∈ S) : n ≡ 2^(a p + 1) [MOD p^2] := by
    have hd : p^2 ∣ K := (Finset.dvd_prod_of_mem (fun q : ℕ => q^2) hp).trans (dvd_mul_left _ _)
    exact (hnx.of_dvd hd).trans (hS p hp).2.2.2.2
  have hsub : S ⊆ active := by
    intro p hp
    obtain ⟨hpprime, hpbig, _, haphase, _⟩ := hS p hp
    have haL : a p < L := by omega
    have hpown : 2^(a p+1) < n :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : a p+1 ≤ L)).trans_lt fits
    have hd : p^2 ∣ n - 2^(a p+1) :=
      (Nat.modEq_iff_dvd' hpown.le).mp (hnphase p hp).symm
    have hpp : p ≤ p^2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ hpprime.pos
    have hpn : p ≤ n :=
      hpp.trans ((Nat.le_of_dvd (Nat.sub_pos_of_lt hpown) hd).trans (Nat.sub_le _ _))
    exact mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hpprime⟩,
       hpbig, ⟨a p, mem_filter.mpr ⟨mem_range.mpr haL, hd⟩⟩⟩
  have hcount (p : ℕ) (hp : p ∈ S) :
      (L - 1 - a p) / r p = (hits p).card - 1 := by
    obtain ⟨hpprime, hpbig, ha, haphase, _⟩ := hS p hp
    have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hpprime).mpr (by omega)
    let : NeZero (p^2) := ⟨pow_ne_zero _ hpprime.ne_zero⟩
    exact (E11Window.phase_count n L p (r p) (a p) hpprime hpbig hc
      (E11Window.raw_order hc) fits ha (hnphase p hp) (by omega)).symm
  have hbound : 10 * (∑ p ∈ active, ((hits p).card - 1)) + 41 ≤ 2*L := by
    have hparent := hh n hodd hlarge (by rw [hlog]; omega)
    simpa only [hlog] using hparent
  have hsum : (∑ p ∈ S, (L - 1 - a p) / r p) ≤ ∑ p ∈ active, ((hits p).card - 1) := by
    rw [Finset.sum_congr rfl hcount]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; omega)
  omega

end OMA.R_Erdos11_erdos_11_R1_H1_R1_H2_R2


/- The one-repeat bound is attained at every length of the finite window. -/

open Finset
open OMA.R_Erdos11_erdos_11_R1_H1_R1_H2_R2 (H1)

namespace E11Window

theorem finite_one_sharp (bound : H1) (L : ℕ) (long : 156 ≤ L) (short : L ≤ 201) :
    ∃ n : ℕ, Odd n ∧ 10^7 ≤ n ∧ Nat.log 2 (n-1) = L ∧ 2^L < n ∧
      let hits := fun p : ℕ => (range L).filter fun j => p^2 ∣ n-2^(j+1)
      let active := ((range (n+1)).filter Nat.Prime).filter fun p =>
        23 < p ∧ (hits p).Nonempty
      (∑ p ∈ active, ((hits p).card-1)) = 1 := by
  have powBound := Nat.pow_le_pow_right (by decide : 0 < 2) long
  have periodFits : 2 * 31^2 ≤ 2^L := le_trans (by decide : 2 * 31^2 ≤ 2^156) powBound
  obtain ⟨n, odd, large, log, fits, residue⟩ :=
    dyadic_attainer L (31^2) long (by decide) periodFits
  refine ⟨n, odd, large, log, fits, ?_⟩
  intro hits active
  have hit (j : ℕ) (idx : j < L) (h : 2^(j+1) ≡ 2 [MOD 31^2]) :
      j ∈ hits 31 := by
    have le := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt idx)).trans fits.le
    exact mem_filter.mpr ⟨mem_range.mpr idx, (Nat.modEq_iff_dvd' le).mp (h.trans residue.symm)⟩
  have first : 0 ∈ hits 31 := hit 0 (by omega) (by decide)
  have second : 155 ∈ hits 31 := hit 155 (by omega) (by decide)
  have pair : ({0, 155} : Finset ℕ) ⊆ hits 31 := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact first
    · exact second
  have cardTwo := card_le_card pair
  have pairCard : ({0, 155} : Finset ℕ).card = 2 := by decide
  rw [pairCard] at cardTwo
  have active31 : 31 ∈ active := by
    have nLarge : 31 < n+1 := by omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr nLarge, by decide⟩,
      by decide, ⟨0, first⟩⟩
  apply le_antisymm (bound n L long short fits)
  have term := Finset.single_le_sum (f := fun p => (hits p).card-1)
    (fun p _ => Nat.zero_le ((hits p).card-1)) active31
  exact (by omega : 1 ≤ (hits 31).card-1).trans term

end E11Window
