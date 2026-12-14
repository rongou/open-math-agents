import OMAReductions.R_oeis_a000225_R2

-- Reduction oeis-a000225.R2.H1.R1 of step oeis-a000225.R2.H1
-- Credit: @Eloitor

/-!
# Removing proper powers from a two-bit von Mangoldt sum

For each exponent d ≥ 3 and length L ≥ 18, at most floor(L/d) bit
pairs with 3 ≤ j < k < L give d-th powers. Write h = floor(L/d).
If k ≤ h, all candidates lie in a window shorter than the gap between
consecutive powers. Otherwise the root is determined by j modulo 2^(h+1),
and the congruence at 2^j forces j ≤ h+1.

Only odd exponents occur. The weight per occurrence is at most L log(2)/d.
Summing the resulting inverse squares gives a strict bound L² log(2)/4.
This leaves an explicit lower bound for the full weighted sum and a finite
certificate problem. Lengths below 19 are proved directly.
-/

namespace OMA.R_oeis_a000225_R2_H1_R1

open Finset
open ArithmeticFunction

/-- Raising odd residues to an odd exponent permutes the units modulo a power of two. -/
lemma odd_inj {t d : ℕ} (ht : 0 < t) (hd : Odd d)
    {x y : ZMod (2 ^ t)} (hx : IsUnit x) (hy : IsUnit y)
    (h : x ^ d = y ^ d) : x = y := by
  have hc : (Nat.card (ZMod (2 ^ t))ˣ).Coprime d := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow Nat.prime_two ht, show 2 - 1 = (1 : ℕ) by decide, mul_one]
    exact (hd.coprime_two_right.pow_right _).symm
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  have hab : a ^ d = b ^ d := Units.ext (by simpa using h)
  exact congrArg Units.val (hc.pow_left_bijective.1 hab)

/-- Basic size and residue information for a candidate that is a power. -/
lemma power_info {L j k x d : ℕ} (hj : 3 ≤ j) (hjk : j < k) (hk : k < L)
    (hd : 0 < d) (he : x ^ d = 2 ^ L - 2 ^ j - 2 ^ k - 1) :
    x ^ d + 2 ^ j + 2 ^ k + 1 = 2 ^ L ∧ 2 ^ L ≤ 4 * (x ^ d + 1) ∧
    Odd x ∧ Odd d ∧ 2 ^ j ∣ x + 1 := by
  have twice {a b : ℕ} (h : a < b) : 2 * 2 ^ a ≤ 2 ^ b := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) h
  have eq : x ^ d + 2 ^ j + 2 ^ k + 1 = 2 ^ L := by
    have := twice hjk
    have := twice hk
    have := Nat.one_le_two_pow (n := j)
    omega
  have hv : 2 ^ j ∣ x ^ d + 1 := by
    have e : x ^ d + 1 = 2 ^ L - 2 ^ k - 2 ^ j := by omega
    rw [e]
    exact Nat.dvd_sub (Nat.dvd_sub (pow_dvd_pow 2 (hjk.trans hk).le)
      (pow_dvd_pow 2 hjk.le)) (dvd_refl _)
  have h4 : 4 ∣ x ^ d + 1 := dvd_trans (show 2 ^ 2 ∣ 2 ^ j from
    pow_dvd_pow 2 (by omega)) hv
  have hx : Odd x := by
    rw [Nat.odd_iff]
    by_contra h
    have hh : 2 ∣ x := by omega
    have : 2 ∣ x ^ d := dvd_pow hh hd.ne'
    omega
  have ho : Odd d := by
    rcases Nat.even_or_odd d with ⟨u, hu⟩ | h
    · rw [hu, pow_add] at h4
      obtain ⟨v,hv'⟩ := (show Odd (x ^ u) from hx.pow)
      have : x ^ u * x ^ u = 4 * (v * v + v) + 1 := by rw [hv']; ring
      omega
    · exact h
  refine ⟨eq, ?_, hx, ho, ?_⟩
  · have := twice hjk
    have := twice hk
    omega
  · have hmod : (x : ZMod (2 ^ j)) ^ d = (-1 : ZMod (2 ^ j)) ^ d := by
      rw [ho.neg_pow, one_pow, eq_neg_iff_add_eq_zero]
      simpa using (ZMod.natCast_eq_zero_iff (x ^ d + 1) (2 ^ j)).2 hv
    have hu : IsUnit (x : ZMod (2 ^ j)) :=
      (ZMod.isUnit_iff_coprime _ _).2 (hx.coprime_two_right.pow_right _)
    have h := odd_inj (by omega : 0 < j) ho hu isUnit_one.neg hmod
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, h, neg_add_cancel]

lemma root_size {L x d : ℕ} (hd : 0 < d) (hx : x ^ d < 2 ^ L) :
    x < 2 ^ (L / d + 1) := by
  apply (Nat.pow_lt_pow_iff_left hd.ne').mp
  rw [← pow_mul]
  exact hx.trans (Nat.pow_lt_pow_right (by decide)
    ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)))

/-- The gap between consecutive powers near the top exceeds the whole low-bit window. -/
lemma spaced {L d x y : ℕ} (hL : 18 ≤ L) (hd : 3 ≤ d)
    (hx : 2 ^ L ≤ 4 * (x ^ d + 1)) (hxl : x ^ d < 2 ^ L)
    (hxy : x < y) : x ^ d + 2 ^ (L / d + 1) ≤ y ^ d := by
  have hd0 : 0 < d := by omega
  have h := root_size hd0 hxl
  have hb : 3 * (L / d) ≤ L := by
    exact (Nat.mul_le_mul_right _ hd).trans (Nat.mul_div_le L d)
  have he : 8 * (2 ^ (L / d + 1) * 2 ^ (L / d + 1)) ≤ 2 ^ L := by
    rw [← pow_add, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have heq : x ^ d = x ^ (d - 1) * x := by
    rw [← pow_succ, Nat.sub_add_cancel hd0]
  have hl : 2 ^ (L / d + 1) ≤ x ^ (d - 1) := by
    by_contra! hsmall
    have := Nat.mul_lt_mul_of_lt_of_lt hsmall h
    omega
  calc
    _ ≤ x ^ (d - 1) * (x + 1) := by rw [Nat.mul_add, Nat.mul_one, ← heq]; omega
    _ ≤ y ^ (d - 1) * y := Nat.mul_le_mul (Nat.pow_le_pow_left hxy.le _) hxy
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hd0]

lemma bits_unique {j k a b : ℕ} (hj : j < k) (ha : a < b)
    (he : 2 ^ j + 2 ^ k = 2 ^ a + 2 ^ b) : (j,k) = (a,b) := by
  have t {u v : ℕ} (h : u < v) : 2 * 2 ^ u ≤ 2 ^ v := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) h
  have hkb : k = b := by
    rcases lt_trichotomy k b with h | h | h
    · have := t h
      have := t hj
      have := Nat.one_le_two_pow (n := a)
      omega
    · exact h
    · have := t h
      have := t ha
      have := Nat.one_le_two_pow (n := j)
      omega
  subst b
  have he' : (2 : ℕ) ^ j = 2 ^ a := Nat.add_right_cancel he
  exact Prod.ext (Nat.pow_right_injective (by decide : 2 ≤ 2) he') rfl

lemma unique_high {L j k b d x y : ℕ} (hj : 3 ≤ j) (hk : j < k) (hb : j < b)
    (hkl : k < L) (hbl : b < L) (hd : 0 < d)
    (hkh : L / d < k) (hbh : L / d < b)
    (hex : x ^ d = 2 ^ L - 2 ^ j - 2 ^ k - 1)
    (hey : y ^ d = 2 ^ L - 2 ^ j - 2 ^ b - 1) : x = y := by
  obtain ⟨ex, _, hx, ho, _⟩ := power_info hj hk hkl hd hex
  obtain ⟨ey, _, hy, _, _⟩ := power_info hj hb hbl hd hey
  let M := 2 ^ (L / d + 1)
  have pk := Nat.one_le_two_pow (n := k)
  have pb := Nat.one_le_two_pow (n := b)
  have he : x ^ d + 2 ^ k = y ^ d + 2 ^ b := by omega
  have hm : x ^ d ≡ y ^ d [MOD M] := by
    have hk0 : 2 ^ k ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hkh)
    have hb0 : 2 ^ b ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hbh)
    exact Nat.ModEq.add_right_cancel (hk0.trans hb0.symm) (by rw [he])
  have hu : IsUnit (x : ZMod M) :=
    (ZMod.isUnit_iff_coprime _ _).2 (hx.coprime_two_right.pow_right _)
  have hv : IsUnit (y : ZMod M) :=
    (ZMod.isUnit_iff_coprime _ _).2 (hy.coprime_two_right.pow_right _)
  have he' : (x : ZMod M) ^ d = (y : ZMod M) ^ d := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
    exact hm
  have hxy := odd_inj (Nat.succ_pos _) ho hu hv he'
  exact (ZMod.natCast_eq_natCast_iff _ _ _ |>.mp hxy).eq_of_lt_of_lt
    (root_size hd (by omega)) (root_size hd (by omega))

lemma slot_bound {L j k d x : ℕ} (hj : 3 ≤ j) (hjk : j < k) (hk : k < L)
    (hd : 0 < d) (he : x ^ d = 2 ^ L - 2 ^ j - 2 ^ k - 1) :
    (if k ≤ L / d then 0 else j - 2) < L / d := by
  obtain ⟨eq, _, _, _, hv⟩ := power_info hj hjk hk hd he
  have pk := Nat.one_le_two_pow (n := k)
  have pj := Nat.one_le_two_pow (n := j)
  have h := root_size (x := x) (L := L) hd (by omega)
  have hle : 2 ^ j ≤ 2 ^ (L / d + 1) :=
    (Nat.le_of_dvd (Nat.succ_pos _) hv).trans h
  have : j < L / d + 1 ∨ j = L / d + 1 := by
    exact lt_or_eq_of_le ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle)
  split <;> omega

lemma low_window {L j k d x : ℕ} (hj : 3 ≤ j) (hjk : j < k) (hk : k < L)
    (hd : 0 < d) (he : x ^ d = 2 ^ L - 2 ^ j - 2 ^ k - 1) (hl : k ≤ L / d) :
    x ^ d < 2 ^ L ∧ 2 ^ L ≤ x ^ d + 2 ^ (L / d + 1) := by
  have eq := (power_info hj hjk hk hd he).1
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) hjk
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  have := Nat.one_le_two_pow (n := j)
  rw [pow_succ]
  omega

/-- At fixed exponent d, put every low pair in slot zero, and a high pair
in slot j - 2. The slots distinguish all pairs giving d-th powers. -/
lemma slot_inj {L j k a b d x y : ℕ} (hL : 18 ≤ L) (hd : 3 ≤ d)
    (hj : 3 ≤ j) (hjk : j < k) (hk : k < L)
    (ha : 3 ≤ a) (hab : a < b) (hb : b < L)
    (hex : x ^ d = 2 ^ L - 2 ^ j - 2 ^ k - 1)
    (hey : y ^ d = 2 ^ L - 2 ^ a - 2 ^ b - 1)
    (hs : (if k ≤ L / d then 0 else j - 2) = (if b ≤ L / d then 0 else a - 2)) :
    (j,k) = (a,b) := by
  have hd0 : 0 < d := by omega
  obtain ⟨ex, bx, _⟩ := power_info hj hjk hk hd0 hex
  obtain ⟨ey, by', _⟩ := power_info ha hab hb hd0 hey
  have hxy : x = y := by
    split_ifs at hs with h1 h2 h3
    · obtain ⟨lx, ux⟩ := low_window hj hjk hk hd0 hex h1
      obtain ⟨ly, uy⟩ := low_window ha hab hb hd0 hey h2
      rcases lt_trichotomy x y with h | h | h
      · have := spaced hL hd bx lx h
        omega
      · exact h
      · have := spaced hL hd by' ly h
        omega
    · omega
    · omega
    · have hja : j = a := by omega
      subst a
      exact unique_high hj hjk hab hk hb hd0 (by omega) (by omega) hex hey
  subst y
  exact bits_unique hjk hab (by omega)

/-- There are at most floor(L/d) occurrences of d-th powers. -/
theorem power_count (L d : ℕ) (hL : 18 ≤ L) (hd : 3 ≤ d)
    (S : Finset (ℕ × ℕ)) (hs : ∀ z ∈ S, 3 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 < L)
    (hp : ∀ z ∈ S, ∃ x : ℕ, x ^ d = 2 ^ L - 2 ^ z.1 - 2 ^ z.2 - 1) :
    S.card ≤ L / d := by
  let f : ℕ × ℕ → ℕ := fun z => if z.2 ≤ L / d then 0 else z.1 - 2
  rw [← card_range (L / d)]
  apply card_le_card_of_injOn f
  · intro z hz
    obtain ⟨hj,hjk,hk⟩ := hs z hz
    obtain ⟨x,hx⟩ := hp z hz
    exact mem_range.mpr (slot_bound hj hjk hk (by omega) hx)
  · intro z hz w hw h
    obtain ⟨hj,hjk,hk⟩ := hs z hz
    obtain ⟨ha,hab,hb⟩ := hs w hw
    obtain ⟨x,hx⟩ := hp z hz
    obtain ⟨y,hy⟩ := hp w hw
    exact slot_inj hL hd hj hjk hk ha hab hb hx hy h

lemma log_bound {L x d : ℕ} (hx : Nat.Prime x) (hd : 0 < d) (he : x ^ d < 2 ^ L) :
    Real.log x ≤ (L : ℝ) * Real.log 2 / d := by
  have hx0 := hx.pos
  have hp : (x : ℝ) ^ d < 2 ^ L := by exact_mod_cast he
  have hh := Real.log_le_log (by positivity) hp.le
  rw [Real.log_pow, Real.log_pow] at hh
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact hh

/-- Cover a non-prime candidate's weight by the term for its odd exponent. -/
lemma weight_cover {L j k : ℕ} (hj : 3 ≤ j) (hjk : j < k) (hk : k < L)
    (n : ℕ) (hn : n = 2 ^ L - 2 ^ j - 2 ^ k - 1) (hc : ¬ n.Prime)
    (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ i : ℕ, (∃ x : ℕ, x ^ (2 * (i+1) + 1) = n) →
      (L : ℝ) * Real.log 2 / (2 * ((i : ℝ) + 1) + 1) ≤ w i) :
    vonMangoldt n ≤ ∑ i ∈ range L, w i := by
  by_cases h : IsPrimePow n
  · obtain ⟨p,d,hp',hd,he⟩ := (isPrimePow_nat_iff n).mp h
    obtain ⟨eq, _, _, ⟨u, hu⟩, _⟩ := power_info hj hjk hk hd (he.trans hn)
    have hne : d ≠ 1 := by
      intro h1
      rw [h1, pow_one] at he
      exact hc (he ▸ hp')
    have hjp := Nat.one_le_two_pow (n := j)
    have hkp := Nat.one_le_two_pow (n := k)
    have hl : p ^ d < 2 ^ L := by omega
    have hdl : d < L := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left hp'.two_le d).trans_lt hl)
    have hd' : d = 2 * (u - 1 + 1) + 1 := by omega
    have hlow := hp (u - 1) ⟨p, by rw [← hd', he]⟩
    have hlog := log_bound hp' hd hl
    have hcast : (d : ℝ) = 2 * (((u - 1 : ℕ) : ℝ) + 1) + 1 := by exact_mod_cast hd'
    rw [hcast] at hlog
    rw [← he, vonMangoldt_apply_pow hd.ne', vonMangoldt_apply_prime hp']
    exact hlog.trans (hlow.trans (single_le_sum (fun i _ => hw i) (mem_range.mpr (by omega))))
  · rw [vonMangoldt_eq_zero_iff.mpr h]
    exact sum_nonneg fun i _ => hw i

/-- Use 4t(t+1) < (2t+1)^2 to telescope the exponent costs. -/
lemma telescope_term (i : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    B / (2 * ((i : ℝ) + 1) + 1) ^ 2 ≤
      B / 4 / ((i : ℝ) + 1) - B / 4 / (((i+1 : ℕ) : ℝ) + 1) := by
  push_cast
  field_simp
  nlinarith
open scoped Classical

lemma fixed_cost (L i : ℕ) (hL : 18 ≤ L)
    (S : Finset (ℕ × ℕ)) (hs : ∀ z ∈ S, 3 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 < L)
    (N : ℕ × ℕ → ℕ) (hN : ∀ z, N z = 2 ^ L - 2 ^ z.1 - 2 ^ z.2 - 1) :
    let d := 2 * (i+1) + 1
    let T := S.filter fun z => ∃ x : ℕ, x ^ d = N z
    (T.card : ℝ) * ((L : ℝ) * Real.log 2 / d) ≤
      (L : ℝ) ^ 2 * Real.log 2 / (2 * ((i : ℝ) + 1) + 1) ^ 2 := by
  classical
  intro d T
  have hd : 3 ≤ d := by dsimp [d]; omega
  have hcard : T.card ≤ L / d := by
    refine power_count L d hL hd T (fun z hz => hs z (mem_filter.mp hz).1) ?_
    intro z hz
    obtain ⟨x,hx⟩ := (mem_filter.mp hz).2
    exact ⟨x, hx.trans (hN z)⟩
  have hc : (T.card : ℝ) ≤ (L : ℝ) / d := by
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < d by omega))]
    exact_mod_cast (Nat.mul_le_mul_right d hcard).trans (Nat.div_mul_le_self L d)
  have hc' : (d : ℝ) = 2 * ((i : ℝ) + 1) + 1 := by simp [d]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← hc']
  calc
    _ ≤ ((L : ℝ) / d) * (L * Real.log 2 / d) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

/-- An explicit finite upper bound for the weight that could come entirely
from proper powers. The set may be any subset of the eligible bit pairs. -/
theorem composite_mass (L : ℕ) (hL : 18 ≤ L)
    (S : Finset (ℕ × ℕ)) (hs : ∀ z ∈ S, 3 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 < L)
    (N : ℕ × ℕ → ℕ) (hN : ∀ z, N z = 2 ^ L - 2 ^ z.1 - 2 ^ z.2 - 1)
    (hc : ∀ z ∈ S, ¬ (N z).Prime) :
    ∑ z ∈ S, vonMangoldt (N z) < (L : ℝ) ^ 2 * Real.log 2 / 4 := by
  classical
  let B := (L : ℝ) ^ 2 * Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 < B := by unfold B; positivity
  let w (z : ℕ × ℕ) (i : ℕ) : ℝ :=
    if ∃ x : ℕ, x ^ (2 * (i+1) + 1) = N z then
      (L : ℝ) * Real.log 2 / ((2 * (i+1) + 1 : ℕ) : ℝ) else 0
  let f (i : ℕ) := B / 4 / ((i : ℝ) + 1)
  calc
    _ ≤ ∑ z ∈ S, ∑ i ∈ range L, w z i := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨hj,hjk,hk⟩ := hs z hz
      apply weight_cover hj hjk hk (N z) (hN z) (hc z hz)
      · intro i
        unfold w
        split <;> positivity
      · intro i hi
        simp [w,hi]
    _ = ∑ i ∈ range L, ∑ z ∈ S, w z i := sum_comm
    _ ≤ ∑ i ∈ range L, (f i - f (i+1)) := by
      refine sum_le_sum fun i _ => ?_
      apply le_trans _ (telescope_term i B hB.le)
      unfold w
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact fixed_cost L i hL S hs N hN
    _ = f 0 - f L := sum_range_sub' f L
    _ < B / 4 := by
      have hf : 0 < f L := by unfold f; positivity
      have hf0 : f 0 = B / 4 := by simp [f]
      rw [hf0]
      exact sub_lt_self _ hf

/-- The finite range ends at the cutoff of the sibling certificate proof
for oeis-a000225.R1.H1.R1.H1. Its witnesses suffice for this step. -/
def H1 : Prop := ∀ L : ℕ, 19 ≤ L → L ≤ 129 → Odd L →
  ∃ j k : ℕ, j < k ∧ k < L ∧ (2 ^ L - 2 ^ j - 2 ^ k - 1).Prime

/-- A lower bound for the unrestricted von Mangoldt sum on the tail.
No test for primality or exclusion of proper powers occurs in the sum. -/
def H2 : Prop := ∀ L : ℕ, 129 < L → Odd L →
  (L : ℝ) ^ 2 * Real.log 2 / 4 ≤
    ∑ z ∈ ((range L ×ˢ range L).filter fun z => 3 ≤ z.1 ∧ z.1 < z.2),
      vonMangoldt (2 ^ L - 2 ^ z.1 - 2 ^ z.2 - 1)

lemma small_witness (L : ℕ) (hl : 3 ≤ L) (hu : L < 19) (ho : Odd L) :
    ∃ j k : ℕ, j < k ∧ k < L ∧ (2 ^ L - 2 ^ j - 2 ^ k - 1).Prime := by
  obtain ⟨t, rfl⟩ := ho
  have ht : 1 ≤ t := by omega
  have ht' : t ≤ 8 := by omega
  interval_cases t
  · exact ⟨0, 2, by decide, by decide, by norm_num⟩
  · exact ⟨2, 3, by decide, by decide, by norm_num⟩
  · exact ⟨1, 4, by decide, by decide, by norm_num⟩
  · exact ⟨2, 3, by decide, by decide, by norm_num⟩
  · exact ⟨1, 4, by decide, by decide, by norm_num⟩
  · exact ⟨2, 3, by decide, by decide, by norm_num⟩
  · exact ⟨1, 4, by decide, by decide, by norm_num⟩
  · exact ⟨2, 3, by decide, by decide, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a000225_R2.H1 := by
  intro finiteRange mass m hm ho hc
  let L := m + 1
  by_cases h : L ≤ 129
  · have hw : ∃ j k : ℕ, j < k ∧ k < L ∧ (2 ^ L - 2 ^ j - 2 ^ k - 1).Prime := by
      rcases lt_or_ge L 19 with hl | hl
      · exact small_witness L hm hl ho
      · exact finiteRange L hl h ho
    obtain ⟨j,k,hjk,hk,hp⟩ := hw
    exact hc j k hjk (Nat.le_of_lt_succ hk) hp
  · let S := (range L ×ˢ range L).filter fun z => 3 ≤ z.1 ∧ z.1 < z.2
    have hs : ∀ z ∈ S, 3 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 < L := by
      intro z hz
      obtain ⟨hz',hj,hjk⟩ := mem_filter.mp hz
      exact ⟨hj,hjk,mem_range.mp (mem_product.mp hz').2⟩
    apply (composite_mass L (by omega) S hs
      (fun z => 2 ^ L - 2 ^ z.1 - 2 ^ z.2 - 1) (fun _ => rfl) ?_).not_ge
      (mass L (by omega) ho)
    intro z hz
    obtain ⟨_,hjk,hk⟩ := hs z hz
    exact hc z.1 z.2 hjk (Nat.le_of_lt_succ hk)

end OMA.R_oeis_a000225_R2_H1_R1
