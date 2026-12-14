import OMAReductions.R_OeisA214560_conjecture_R2
import Mathlib

/-! A constraint on the position of missing binary digits in odd squares.
Suppose the square has `2*m` bits and at most `r` nontrivial zero bits
(the two forced by the suffix 001 do not count). For `m > r + 2`,
at least one such zero has position above roughly `(3*m-r)/2`,
counting from the low end.

Write the root as `2^m - d`. Modulo `2^(m+1)`, the low part of
the deficit from `2^(2*m)`, plus `d^2`, must be divisible by
`2^(m+1)`. An omitted position among the top `r+1` low positions
forces a gap in that multiple. The size of the full deficit then
forces a zero well above the midpoint. -/

namespace OMA.R_OeisA214560_conjecture_R2_H2_R1

open Finset

private theorem geom (n : ℕ) : (∑ e ∈ range n, (2:ℕ)^e) + 1 = 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    omega

private theorem list_sum_powers {es : List ℕ} (h : es.Nodup) :
    (es.map (fun e => (2:ℕ)^e)).sum = ∑ e ∈ es.toFinset, (2:ℕ)^e := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, sum_insert (by simpa using h.1), ih h.2]

private theorem power_tail (b : ℕ) (hb : 3 ≤ b) :
    8 * 2^(b-3) = 2^b := by
  rw [show (8:ℕ) = 2^3 by decide, ← pow_add, Nat.add_sub_cancel' hb]

/-- For even length, boundedly many missing bits cannot all lie below
the stated position. The exponent in the original binary expansion is
`e+3` (the suffix 001 has length three). -/
theorem high_missing_power {t m r : ℕ} {es : List ℕ} (hm : r+2 < m)
    (hlen : es.length ≤ r) (horder : es.Pairwise (· < ·))
    (heq : t^2 + 7 + 8*(es.map (fun e => 2^e)).sum = 2^(2*m)) :
    ∃ e ∈ es, 3*m < 2*(e+4)+r := by
  classical
  by_contra! hsmall
  let s := es.toFinset
  have hnd : es.Nodup := horder.imp (fun h => h.ne)
  have hs : s.card ≤ r := by simpa [s,List.toFinset_card_of_nodup hnd] using hlen
  have hsum : (es.map (fun e => (2:ℕ)^e)).sum = ∑ e ∈ s, (2:ℕ)^e := list_sum_powers hnd
  rw [hsum] at heq
  let B := (3*m-r)/2
  have hB : m ≤ B := by dsimp [B]; omega
  have hBr : 2*(B-m) ≤ m-r := by dsimp [B]; omega
  have hsub : s ⊆ range (B-3) := by
    intro e he
    have hh := hsmall e (List.mem_toFinset.mp he)
    rw [mem_range]
    dsimp [B]
    omega
  have hfullsum := sum_le_sum_of_subset_of_nonneg hsub
    (fun e _ _ => Nat.zero_le ((2:ℕ)^e))
  have hgeomB := geom (B-3)
  have hpowB := power_tail B (by omega)
  let D := 7 + 8 * ∑ e ∈ s, (2:ℕ)^e
  have hD : D < 2^B := by
    dsimp [D]
    omega
  let T := (2:ℕ)^m
  have hTsq : 2^(2*m) = T^2 := by rw [mul_comm, pow_mul]
  have hdiff : t^2 + D = T^2 := by dsimp only [D]; omega
  have ht : t < T := by
    by_contra! h
    have ht' := Nat.pow_le_pow_left h 2
    have hpos : 0 < D := by dsimp [D]; omega
    omega
  let d := T-t
  have hd : T = t+d := by dsimp [d]; omega
  have hiden : D + d^2 = (2*T)*d := by
    nlinarith only [hdiff, congrArg (fun z : ℕ => z^2) hd, congrArg (fun z : ℕ => 2*z*d) hd]
  have hTd : T*d ≤ D := by
    have he : D = d*(T+t) := by
      nlinarith only [hdiff, congrArg (fun z : ℕ => z^2) hd, congrArg (fun z : ℕ => z*d) hd]
    rw [he, mul_comm T d]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hdlt : d < 2^(B-m) := by
    have h := hTd.trans_lt hD
    have hpow : 2^B = T*2^(B-m) := by
      dsimp [T]
      rw [← pow_add, Nat.add_sub_cancel' hB]
    rw [hpow] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have hdsq : d^2 < 2^(m-r) := by
    have hp : d^2 < ((2:ℕ)^(B-m))^2 := Nat.pow_lt_pow_left hdlt (by decide)
    rw [← pow_mul, mul_comm (B-m) 2] at hp
    exact hp.trans_le (Nat.pow_le_pow_right (by decide) hBr)
  let lo := s.filter (· < m-2)
  let hi := s.filter (fun e => ¬ e < m-2)
  let Z := (2:ℕ)^(m+1)
  have hZ : Z = 2*T := by dsimp [Z,T]; rw [pow_succ']
  have hsplit : (∑ e ∈ lo, (2:ℕ)^e) + (∑ e ∈ hi, (2:ℕ)^e) = ∑ e ∈ s, (2:ℕ)^e :=
    sum_filter_add_sum_filter_not _ _ _
  have hhidvd : Z ∣ 8*(∑ e ∈ hi, (2:ℕ)^e) := by
    rw [mul_sum]
    apply Finset.dvd_sum
    intro e he
    have hr := (mem_filter.mp he).2
    rw [show 8*(2:ℕ)^e = 2^(e+3) by rw [pow_add]; norm_num [mul_comm]]
    exact pow_dvd_pow _ (by omega)
  have hDvd : Z ∣ d^2 + 7 + 8*(∑ e ∈ lo, (2:ℕ)^e) := by
    have htotal : Z ∣ (d^2 + 7 + 8*(∑ e ∈ lo, (2:ℕ)^e)) + 8*(∑ e ∈ hi, (2:ℕ)^e) := by
      refine ⟨d, ?_⟩
      rw [hZ]
      rw [← hiden]
      dsimp [D] at *
      omega
    exact (Nat.dvd_add_iff_left hhidvd).mpr htotal
  let J := Ico (m-r-3) (m-2)
  have hJ : s.card < J.card := by
    dsimp [J]
    rw [Nat.card_Ico]
    omega
  obtain ⟨j,hj,hjs⟩ := Finset.exists_mem_notMem_of_card_lt_card hJ
  have hj' := mem_Ico.mp hj
  have hjlo : j ∉ lo := fun h => hjs (mem_filter.mp h).1
  have hlow_sub : insert j lo ⊆ range (m-2) := by
    intro e he
    rw [mem_insert] at he
    rcases he with rfl | he
    · exact mem_range.mpr hj'.2
    · exact mem_range.mpr (mem_filter.mp he).2
  have hlow_sum := sum_le_sum_of_subset_of_nonneg hlow_sub
    (fun e _ _ => Nat.zero_le ((2:ℕ)^e))
  rw [sum_insert hjlo] at hlow_sum
  have hG := geom (m-2)
  have hZG : 8*2^(m-2) = Z := by
    rw [show (8:ℕ) = 2^3 by decide, ← pow_add]
    congr 1
    omega
  have hgap : (2:ℕ)^(m-r) ≤ 8*2^j := by
    rw [show (8:ℕ) = 2^3 by decide, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega
  have hpos : 0 < d^2 + 7 + 8*(∑ e ∈ lo, (2:ℕ)^e) := by omega
  have hlower := Nat.le_of_dvd hpos hDvd
  omega

private def Equation (t k : ℕ) (es : List ℕ) : Prop :=
  t^2 + 7 + 8*(es.map (fun e => 2^e)).sum = 2^(k+3)

/-- The odd leading exponent case. -/
def H1 : Prop :=
  ∀ r : ℕ, ∃ B : ℕ, ∀ (t k : ℕ) (es : List ℕ),
    Odd (k+3) → es ≠ [] → es.length ≤ r → es.Pairwise (· < ·) →
    (∀ e ∈ es, e+1 < k) → Equation t k es → k ≤ B

/-- At even length `2*m`, only positions satisfying the high-bit
constraint still need to be considered. -/
def H2 : Prop :=
  ∀ r : ℕ, ∃ B : ℕ, ∀ (t k m : ℕ) (es : List ℕ),
    k+3 = 2*m → r+2 < m → es ≠ [] → es.length ≤ r → es.Pairwise (· < ·) →
    (∀ e ∈ es, e+1 < k) → (∃ e ∈ es, 3*m < 2*(e+4)+r) → Equation t k es → k ≤ B

theorem main : H1 → H2 → OMA.R_OeisA214560_conjecture_R2.H2 := by
  intro h1 h2 r
  obtain ⟨B1,hB1⟩ := h1 r
  obtain ⟨B2,hB2⟩ := h2 r
  refine ⟨max (max B1 B2) (2*(r+2)), ?_⟩
  intro t k es hes hlen horder hrange heq
  rcases Nat.even_or_odd (k+3) with ⟨m,hm⟩ | ho
  · have hm' : k+3 = 2*m := by omega
    by_cases h : r+2 < m
    · have hpos : ∃ e ∈ es, 3*m < 2*(e+4)+r :=
        high_missing_power h hlen horder (hm' ▸ heq)
      exact (hB2 t k m es hm' h hes hlen horder hrange hpos heq).trans
        ((le_max_right B1 B2).trans (le_max_left _ _))
    · have hh : k ≤ 2*(r+2) := by omega
      exact hh.trans (le_max_right _ _)
  · exact (hB1 t k es ho hes hlen horder hrange heq).trans
      ((le_max_left B1 B2).trans (le_max_left _ _))

end OMA.R_OeisA214560_conjecture_R2_H2_R1
