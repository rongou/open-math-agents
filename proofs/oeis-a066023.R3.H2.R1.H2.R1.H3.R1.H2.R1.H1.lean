import OMAReductions.R_oeis_a066023_R3_H2_R1_H2_R1_H3_R1_H2_R1

/-!
The cubic, center and positive-root comparison come from the merged reduction
in PR 243527. For a deficit at least as large as the carry, the next multiple
of `108 * k` above the center gives a bound in each residue class modulo `3 * k`.
For the remaining parameter pairs, the kernel checks two strict signs at
consecutive positive integers. The search functions only propose endpoints.
-/

namespace A066023CarryWindow

open private center cubic scaled monic relative_sign from
  OMAReductions.R_oeis_a066023_R3_H2_R1_H2_R1_H3_R1_H2_R1

private def cost (k : ℤ) : ℤ := k ^ 3 + 200 * k

private theorem scaledCubic (k s ell : ℤ) :
    scaled s k (108 * k * ell) = 1259712 * k ^ 2 * cubic k s ell := by
  unfold scaled monic cubic
  ring

private def rescaled (s k d x : ℤ) : ℤ :=
  monic (d * (108 * (6 * s ^ 2 + 2))) (d ^ 2 * (11664 * k * (4 * s ^ 3 + 9 * s + 2 * k)))
    (d ^ 3 * (1259712 * k ^ 2 * (s ^ 4 + (4 * s + k) ^ 2))) x

private theorem rescale (s k d x : ℤ) : rescaled s k d (d * x) = d ^ 3 * scaled s k x := by
  unfold rescaled scaled monic
  ring

/-- After shifting `k` and `s - k` to nonnegative variables, the required
signs are certificates with nonnegative coefficients. -/
private theorem centerSigns {k s : ℤ} (hk : 8 ≤ k) (hs : k ≤ s) :
    0 < center s k ∧ scaled s k (center s k) < 0 ∧
      0 < rescaled s k s (s * center s k + cost k) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ s = k + u := ⟨s - k, by omega, by ring⟩
  obtain ⟨v, hv, rfl⟩ : ∃ v : ℤ, 0 ≤ v ∧ k = 8 + v := ⟨k - 8, by omega, by ring⟩
  unfold rescaled center scaled monic cost
  refine ⟨?_, ?_, ?_⟩
  · ring_nf
    positivity
  · rw [← neg_pos]
    ring_nf
    positivity
  · ring_nf
    positivity

private theorem rootWindow {k s ell : ℤ} (hk : 8 ≤ k) (hs : k ≤ s) (hell : 0 < ell)
    (hroot : cubic k s ell = 0) :
    center s k < 108 * k * ell ∧ (108 * k * ell - center s k) * s < cost k := by
  let x := 108 * k * ell
  have hk0 : 0 < k := by omega
  have hs0 : 0 < s := by omega
  have hx : 0 < x := by unfold x; positivity
  obtain ⟨hB, hlo, hhi⟩ := centerSigns hk hs
  have hscaled : scaled s k x = 0 := by
    rw [show x = 108 * k * ell from rfl, scaledCubic, hroot, mul_zero]
  have hb : 0 ≤ 11664 * k * (4 * s ^ 3 + 9 * s + 2 * k) := by positivity
  have hc : 0 ≤ 1259712 * k ^ 2 * (s ^ 4 + (4 * s + k) ^ 2) := by positivity
  have low : center s k < x := (relative_sign hx hB hb hc hscaled).1 hlo
  have hscaled' : rescaled s k s (s * x) = 0 := by rw [rescale, hscaled, mul_zero]
  have hx' : 0 < s * x := mul_pos hs0 hx
  have hcost : 0 < cost k := by unfold cost; positivity
  have hy : 0 < s * center s k + cost k := by positivity
  have hb' : 0 ≤ s ^ 2 * (11664 * k * (4 * s ^ 3 + 9 * s + 2 * k)) := by positivity
  have hc' : 0 ≤ s ^ 3 * (1259712 * k ^ 2 * (s ^ 4 + (4 * s + k) ^ 2)) := by positivity
  have high : s * x < s * center s k + cost k :=
    (relative_sign hx' hy hb' hc' hscaled').2 hhi
  change center s k < x ∧ (x - center s k) * s < cost k
  exact ⟨low, by nlinarith only [high]⟩

private theorem excludeBracket {k s ell lo : ℤ} (hk : 0 < k) (hs : 0 < s)
    (hell : 0 < ell) (hlo : 0 < lo) (hneg : cubic k s lo < 0)
    (hpos : 0 < cubic k s (lo + 1)) (hroot : cubic k s ell = 0) : False := by
  have hkM : 0 < 108 * k := by positivity
  have hw : 0 < 1259712 * k ^ 2 := by positivity
  have hscaled : scaled s k (108 * k * ell) = 0 := by rw [scaledCubic, hroot, mul_zero]
  have hb : 0 ≤ 11664 * k * (4 * s ^ 3 + 9 * s + 2 * k) := by positivity
  have hc : 0 ≤ 1259712 * k ^ 2 * (s ^ 4 + (4 * s + k) ^ 2) := by positivity
  have hlo' : scaled s k (108 * k * lo) < 0 := by
    rw [scaledCubic]
    exact mul_neg_of_pos_of_neg hw hneg
  have hhi' : 0 < scaled s k (108 * k * (lo + 1)) := by
    rw [scaledCubic]
    exact mul_pos hw hpos
  have left := (relative_sign (mul_pos hkM hell) (mul_pos hkM hlo) hb hc hscaled).1 hlo'
  have right := (relative_sign (mul_pos hkM hell) (mul_pos hkM (by omega)) hb hc hscaled).2 hhi'
  have hlo'' := (mul_lt_mul_iff_of_pos_left hkM).mp left
  have hhi'' := (mul_lt_mul_iff_of_pos_left hkM).mp right
  omega


private def gap (k r : ℕ) : ℕ :=
  let d : ℤ := 108 * k
  (d - center r k % d).toNat

private def cap (k r : ℕ) : ℕ :=
  min ((7 * k ^ 3 + 1260 * k - 1) / 45) ((k ^ 3 + 200 * k - 1) / gap k r)

private def count (k r : ℕ) : ℕ := (cap k r - r) / (3 * k) + 1

private def cubicLeft (k ell : ℕ) : ℕ := k * ell ^ 3

private def cubicRight (k s ell : ℕ) : ℕ :=
  ((6 * s ^ 2 + 2) * ell + (4 * s ^ 3 + 9 * s + 2 * k)) * ell + s ^ 4 + (4 * s + k) ^ 2

private theorem cubicAsDifference (k s ell : ℕ) :
    cubic k s ell = (cubicLeft k ell : ℤ) - (cubicRight k s ell : ℤ) := by
  unfold cubic cubicLeft cubicRight
  push_cast
  ring

/-- The integer comparisons use natural arithmetic on both sides of the cubic. -/
private def bisect (k s : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if cubicLeft k mid ≤ cubicRight k s mid then bisect k s fuel mid hi
    else bisect k s fuel lo mid

private def bracket (k s : ℕ) : ℕ :=
  let lo := (648 * s ^ 2 + 72 * k * s + 216 - 5 * k ^ 2) / (108 * k)
  if cubicRight k s (lo + 1) < cubicLeft k (lo + 1) then lo
  else if cubicRight k s (lo + 2) < cubicLeft k (lo + 2) then lo + 1
  else bisect k s 16 0 (2 + 20 * s ^ 2 / k + s + k)

/-- The proposed endpoints only matter through their verified sign tests. -/
private def checkBracket (k s : ℕ) : Bool :=
  let lo := bracket k s
  decide (0 < lo ∧ cubicLeft k lo < cubicRight k s lo ∧
    cubicRight k s (lo + 1) < cubicLeft k (lo + 1))

private def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => p n && allBelow p n

private theorem ofAllBelow {p : ℕ → Bool} {n : ℕ} (hp : allBelow p n = true)
    (j : ℕ) (hj : j < n) : p j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow] at hp
    obtain ⟨hn, htail⟩ := (Bool.and_eq_true _ _).mp hp
    by_cases he : j = n
    · rwa [he]
    · exact ih htail (by omega)

private def smallScan (k : ℕ) : Bool :=
  allBelow (fun s => if s = 0 then true else checkBracket k s) k

private def largeScan (k : ℕ) : Bool :=
  allBelow (fun r => allBelow (fun t =>
    let s := r + 3 * k * t
    if s < k then true else checkBracket k s) (count k r)) (3 * k)

private def scanBlock (block : ℕ) : Bool :=
  allBelow (fun r =>
    let k := 8 + 11 * block + r
    smallScan k && largeScan k) 11

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem checkBlock0 : scanBlock 0 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem checkBlock1 : scanBlock 1 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem checkBlock2 : scanBlock 2 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem checkBlock3 : scanBlock 3 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem checkBlock4 : scanBlock 4 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem checkBlock5 : scanBlock 5 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem checkBlock6 : scanBlock 6 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem checkBlock7 : scanBlock 7 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem checkBlock8 : scanBlock 8 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem checkBlock9 : scanBlock 9 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem checkBlock10 : scanBlock 10 = true := by decide +kernel

private theorem scanBlockTrue (block : Fin 11) : scanBlock block.val = true := by
  fin_cases block
  · exact checkBlock0
  · exact checkBlock1
  · exact checkBlock2
  · exact checkBlock3
  · exact checkBlock4
  · exact checkBlock5
  · exact checkBlock6
  · exact checkBlock7
  · exact checkBlock8
  · exact checkBlock9
  · exact checkBlock10

private theorem gapCast {k r : ℕ} (hk : 0 < k) :
    (gap k r : ℤ) = 108 * (k : ℤ) - center r k % (108 * (k : ℤ)) := by
  unfold gap
  have hd : 0 < 108 * (k : ℤ) := by positivity
  exact Int.toNat_of_nonneg (sub_nonneg.mpr (Int.emod_lt_of_pos _ hd).le)

private theorem gapPos {k r : ℕ} (hk : 0 < k) : 0 < gap k r := by
  have hd : 0 < 108 * (k : ℤ) := by positivity
  have hh : 0 < (gap k r : ℤ) := by
    rw [gapCast hk]
    exact sub_pos.mpr (Int.emod_lt_of_pos _ hd)
  exact_mod_cast hh

private theorem gapPeriodic (k s : ℕ) : gap k s = gap k (s % (3 * k)) := by
  let r := s % (3 * k)
  let t := s / (3 * k)
  have hst : (r : ℤ) + 3 * (k : ℤ) * (t : ℤ) = (s : ℤ) := by
    exact_mod_cast Nat.mod_add_div s (3 * k)
  have hstep : center s k = center r k + (108 * (k : ℤ)) *
      (36 * (r : ℤ) * (t : ℤ) + 54 * (k : ℤ) * (t : ℤ) ^ 2 + 2 * (k : ℤ) * (t : ℤ)) := by
    calc
      center s k = center ((r : ℤ) + 3 * (k : ℤ) * (t : ℤ)) k :=
        congrArg (fun x : ℤ => center x k) hst.symm
      _ = _ := by unfold center; ring
  change gap k s = gap k r
  dsimp only [gap]
  rw [hstep, Int.add_mul_emod_self_left]

/-- The distance to the next multiple of `108 * k` only depends on
the residue of the deficit modulo `3 * k`. -/
private theorem gapBound {k s ell : ℕ} (hk : 8 ≤ k) (hs : k ≤ s) (hell : 0 < ell)
    (hroot : cubic k s ell = 0) : gap k (s % (3 * k)) * s < k ^ 3 + 200 * k := by
  have hk0 : 0 < k := by omega
  have ⟨low, high⟩ := rootWindow (by exact_mod_cast hk) (by exact_mod_cast hs)
    (by exact_mod_cast hell) hroot
  let d : ℤ := 108 * k
  have hd : 0 < d := by unfold d; positivity
  have hfloor : center s k / d < (ell : ℤ) :=
    (Int.ediv_lt_iff_lt_mul hd).mpr (by simpa only [mul_comm (ell : ℤ) d] using low)
  have hnext := mul_le_mul_of_nonneg_left
    (show center s k / d + 1 ≤ (ell : ℤ) by omega) hd.le
  rw [mul_add, mul_one] at hnext
  have hdecomp := Int.emod_add_mul_ediv (center s k) d
  have hdist : d - center s k % d ≤ d * (ell : ℤ) - center s k := by omega
  have hprod := mul_le_mul_of_nonneg_right hdist (show 0 ≤ (s : ℤ) by positivity)
  have hcast : (gap k s : ℤ) * (s : ℤ) < (k : ℤ) ^ 3 + 200 * (k : ℤ) := by
    rw [gapCast hk0]
    exact lt_of_le_of_lt hprod high
  rw [← gapPeriodic k s]
  exact_mod_cast hcast

private theorem capBound {k s ell : ℕ} (hk : 8 ≤ k) (hs : k ≤ s) (hell : 0 < ell)
    (hroot : cubic k s ell = 0) (hbound : 45 * s < 7 * k ^ 3 + 1260 * k) :
    s ≤ cap k (s % (3 * k)) := by
  have hk0 : 0 < k := by omega
  have hgap := gapBound hk hs hell hroot
  unfold cap
  apply le_min
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 45)).mpr
    rw [mul_comm]
    omega
  · apply (Nat.le_div_iff_mul_le (gapPos hk0)).mpr
    rw [mul_comm]
    omega

private theorem allScans {k : ℕ} (hk : 8 ≤ k) (hk' : k ≤ 128) :
    smallScan k = true ∧ largeScan k = true := by
  let index := k - 8
  let block := index / 11
  let r := index % 11
  have hi : index < 121 := by unfold index; omega
  have hb : block < 11 := by unfold block; omega
  have hr : r < 11 := Nat.mod_lt _ (by decide)
  have hsplit : r + 11 * block = index := Nat.mod_add_div _ _
  have hK : 8 + 11 * block + r = k := by unfold index at hsplit; omega
  have hcheck := scanBlockTrue ⟨block, hb⟩
  change scanBlock block = true at hcheck
  unfold scanBlock at hcheck
  have checked := ofAllBelow hcheck r hr
  dsimp only at checked
  rw [hK] at checked
  exact (Bool.and_eq_true _ _).mp checked

private theorem checkedSmall {k s : ℕ} (hscan : smallScan k = true) (hs : 0 < s)
    (hsk : s < k) : checkBracket k s = true := by
  unfold smallScan at hscan
  have found := ofAllBelow hscan s hsk
  simpa only [if_neg (Nat.ne_of_gt hs)] using found

private theorem checkedLarge {k s : ℕ} (hk : 0 < k) (hscan : largeScan k = true) (hs : k ≤ s)
    (hc : s ≤ cap k (s % (3 * k))) : checkBracket k s = true := by
  let r := s % (3 * k)
  let t := s / (3 * k)
  have hD : 0 < 3 * k := by positivity
  have hr : r < 3 * k := Nat.mod_lt _ hD
  have hsplit : r + 3 * k * t = s := Nat.mod_add_div _ _
  have hc' : s ≤ cap k r := hc
  have ht : t < count k r := by
    unfold count
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le hD).mpr
    rw [mul_comm]
    omega
  unfold largeScan at hscan
  have hrow := ofAllBelow hscan r hr
  have found := ofAllBelow hrow t ht
  dsimp only at found
  rw [hsplit] at found
  simpa only [if_neg (not_lt.mpr hs)] using found

private theorem solve : OMA.R_oeis_a066023_R3_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n m p e h A L s k chart _ _ _ _ carry hk hk' hbound
  rcases chart with ⟨_, _, _, _, _, _, _, _, _, hL, hLA, _, _, _, _, _, _, _, _⟩
  rcases carry with ⟨hDef, _, _, _, _, hCubic, _, _, _, _, _, _⟩
  have hs : 0 < s := by
    rw [hDef]
    exact sub_pos.mpr (by exact_mod_cast hLA)
  let kn := k.toNat
  let sn := s.toNat
  have hkn : (kn : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hsn : (sn : ℤ) = s := Int.toNat_of_nonneg hs.le
  have hk8 : 8 ≤ kn := by exact_mod_cast (show 8 ≤ (kn : ℤ) by rwa [hkn])
  have hk128 : kn ≤ 128 := by exact_mod_cast (show (kn : ℤ) ≤ 128 by rwa [hkn])
  have hsn0 : 0 < sn := by exact_mod_cast (show 0 < (sn : ℤ) by rwa [hsn])
  have hroot : cubic kn sn L = 0 := by
    rw [hkn, hsn]
    unfold cubic
    linear_combination hCubic
  obtain ⟨hsmall, hlarge⟩ := allScans hk8 hk128
  have checked : checkBracket kn sn = true := by
    by_cases hsk : sn < kn
    · exact checkedSmall hsmall hsn0 hsk
    · have hb : 45 * sn < 7 * kn ^ 3 + 1260 * kn := by
        exact_mod_cast (show 45 * (sn : ℤ) < 7 * (kn : ℤ) ^ 3 + 1260 * (kn : ℤ) by
          rwa [hkn, hsn])
      have hcap := capBound hk8 (not_lt.mp hsk) hL hroot hb
      exact checkedLarge (by omega) hlarge (not_lt.mp hsk) hcap
  let lo := bracket kn sn
  unfold checkBracket at checked
  obtain ⟨hb, hlo, hhi⟩ := of_decide_eq_true checked
  have hlo' : cubic kn sn lo < 0 := by
    rw [cubicAsDifference]
    exact sub_neg.mpr (by exact_mod_cast hlo)
  have hhi' : 0 < cubic kn sn (↑lo + 1) := by
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add, cubicAsDifference]
    exact sub_pos.mpr (by exact_mod_cast hhi)
  exact excludeBracket (by exact_mod_cast (show 0 < kn by omega)) (by exact_mod_cast hsn0)
    (by exact_mod_cast hL) (by exact_mod_cast hb) hlo' hhi' hroot

end A066023CarryWindow

theorem OMA.solution : OMA.R_oeis_a066023_R3_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  exact A066023CarryWindow.solve
