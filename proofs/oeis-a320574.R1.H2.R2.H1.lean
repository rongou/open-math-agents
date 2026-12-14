import OMAReductions.R_oeis_a320574_R1_H2_R2
import Mathlib
/-! Half-turn orbits share a distance. Assign gap prices to their canonical representatives
and a remaining price to each possible distance. Threshold bitmaps compute the remaining
price sums, and independent permutation bitmaps provide strictly larger witness counts. -/
namespace HalfTurnCertificate
open OMA.S_oeis_a320574
open Finset
open scoped BigOperators

private theorem weightImage {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (allC : Finset β) (c : α → β) (w : α → ℕ) (u : β → ℕ) (W : ℕ)
    (sub : s.image c ⊆ allC) (cov : ∀ a ∈ s, W ≤ w a + u (c a)) :
    (s.image c).card * W ≤ (∑ a ∈ s, w a) + ∑ b ∈ allC, u b := by
  have one (b : β) (hb : b ∈ s.image c) : W ≤ (∑ a ∈ s with c a = b, w a) + u b := by
    obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp hb
    have hv := cov a ha
    rw [hab] at hv
    have hmem : a ∈ s.filter (fun x => c x = b) := Finset.mem_filter.mpr ⟨ha,hab⟩
    have hsum : w a ≤ ∑ a ∈ s with c a = b, w a :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    omega
  calc
    _ = ∑ b ∈ s.image c, W := (Finset.sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ ∑ b ∈ s.image c, ((∑ a ∈ s with c a = b, w a) + u b) := Finset.sum_le_sum one
    _ = (∑ a ∈ s, w a) + ∑ b ∈ s.image c, u b := by
      rw [Finset.sum_add_distrib, Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem c ha) w]
    _ ≤ _ := Nat.add_le_add_left (Finset.sum_le_sum_of_subset sub) _

private abbrev Pt (n : ℕ) := Fin n × Fin n
private def flip {n : ℕ} (p : Pt n) : Pt n := (p.2.rev,p.1.rev)
private def ordered {n : ℕ} (a b : Fin n) : Pt n := if a < b then (a,b) else (b,a)
private def act {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Pt n) : Pt n := ordered (σ p.1) (σ p.2)
private def select {n : ℕ} (p : Pt n) : Pt n := if p.1 ≤ (flip p).1 then p else flip p
private def canon (n : ℕ) : Finset (Pt n) := univ.filter (fun p => p.1 < p.2 ∧ p.1 ≤ (flip p).1)
private def gap {n : ℕ} (p : Pt n) : ℕ := p.2.val - p.1.val

private theorem flip2 {n : ℕ} (p : Pt n) : flip (flip p) = p := by
  rcases p with ⟨a,b⟩
  simp [flip]

private theorem flipLt {n : ℕ} (p : Pt n) (hp : p.1 < p.2) : (flip p).1 < (flip p).2 := Fin.rev_lt_rev.mpr hp

private theorem selectMem {n : ℕ} (p : Pt n) (hp : p.1 < p.2) : select p ∈ canon n := by
  unfold select
  split
  · rename_i h; simp [canon, hp, h]
  · rename_i h
    have e : (flip p).1 ≤ (flip (flip p)).1 := by rw [flip2]; exact le_of_lt (lt_of_not_ge h)
    simp [canon, flipLt p hp, e]

private theorem select_eq {n : ℕ} (p : Pt n) (hp : p ∈ canon n) : select p = p :=
  if_pos ((Finset.mem_filter.mp hp).2.2)

private theorem selectFlip {n : ℕ} (p : Pt n) : select (flip p) = select p := by
  have equiv (h : p.1 = (flip p).1) : p = flip p := by
    rcases p with ⟨a,b⟩
    change a = b.rev at h
    change (a,b) = (b.rev,a.rev)
    rw [h,Fin.rev_rev]
  simp only [select, flip2]
  rcases lt_trichotomy p.1 (flip p).1 with h|h|h
  · rw [if_neg (not_le_of_gt h), if_pos h.le]
  · rw [if_pos h.ge, if_pos h.le]
    exact (equiv h).symm
  · rw [if_pos h.le, if_neg (not_le_of_gt h)]

private theorem actLt {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Pt n) (hp : p.1 < p.2) :
    (act σ p).1 < (act σ p).2 := by
  rcases lt_or_gt_of_ne (show σ p.1 ≠ σ p.2 from fun h => hp.ne (σ.injective h)) with h|h
  · simp [act,ordered,h]
  · simp [act,ordered,not_lt_of_ge h.le,h]

private theorem act_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Pt n) (hp : p.1 < p.2) :
    act σ.symm (act σ p) = p := by
  rcases p with ⟨a,b⟩
  change a < b at hp
  rcases lt_or_gt_of_ne (show σ a ≠ σ b from fun h => hp.ne (σ.injective h)) with h|h
  · simp [act,ordered,h,hp]
  · simp [act,ordered,not_lt_of_ge h.le,not_lt_of_ge hp.le]

private theorem act_flip {n : ℕ} (σ : Equiv.Perm (Fin n)) (corr : ∀ j, σ j.rev = (σ j).rev)
    (p : Pt n) (hp : p.1 < p.2) : act σ (flip p) = flip (act σ p) := by
  rcases p with ⟨a,b⟩
  change a < b at hp
  simp only [act, flip, corr]
  rcases lt_or_gt_of_ne (show σ a ≠ σ b from fun h => hp.ne (σ.injective h)) with h|h
  · simp [ordered,h,Fin.rev_lt_rev]
  · simp [ordered, not_lt_of_ge h.le, Fin.rev_lt_rev]

private theorem gapFlip {n : ℕ} (p : Pt n) (hp : p.1 < p.2) : gap (flip p) = gap p := by
  rcases p with ⟨a,b⟩
  have ha := a.isLt
  have hb := b.isLt
  change a.val < b.val at hp
  simp only [gap, flip, Fin.val_rev]
  omega

private theorem gapSelect {n : ℕ} (p : Pt n) (hp : p.1 < p.2) : gap (select p) = gap p := by
  unfold select
  split
  · rfl
  · exact gapFlip p hp

private def onCanon {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Pt n) := select (act σ p)

private theorem act_select {n : ℕ} (σ : Equiv.Perm (Fin n)) (corr : ∀ j, σ j.rev = (σ j).rev)
    (p : Pt n) (hp : p.1 < p.2) : onCanon σ (select p) = onCanon σ p := by
  unfold onCanon
  conv_lhs => unfold select
  split
  · rfl
  · change select (act σ (flip p)) = select (act σ p)
    rw [act_flip σ corr p hp, selectFlip]

private theorem inverseComm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (corr : ∀ j, σ j.rev = (σ j).rev) (i : Fin n) : σ.symm i.rev = (σ.symm i).rev := by
  apply σ.injective
  rw [σ.apply_symm_apply, corr, σ.apply_symm_apply]

private theorem onCanon_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (corr : ∀ j, σ j.rev = (σ j).rev)
    (p : Pt n) (hp : p ∈ canon n) : onCanon σ.symm (onCanon σ p) = p := by
  have hlt := (Finset.mem_filter.mp hp).2.1
  unfold onCanon at ⊢
  change onCanon σ.symm (select (act σ p)) = p
  rw [act_select σ.symm (inverseComm σ corr) _ (actLt σ p hlt)]
  unfold onCanon
  rw [act_inv σ p hlt, select_eq p hp]

private theorem sumCanon {n : ℕ} (σ : Equiv.Perm (Fin n)) (corr : ∀ j, σ j.rev = (σ j).rev)
    (w : ℕ → ℕ) : (∑ p ∈ canon n, w (gap (act σ p))) = ∑ p ∈ canon n, w (gap p) := by
  refine Finset.sum_bij (fun p _ => onCanon σ p) ?_ ?_ ?_ ?_
  · intro p hp
    exact selectMem _ (actLt σ p ((Finset.mem_filter.mp hp).2.1))
  · intro p hp q hq e
    rw [← onCanon_inv σ corr p hp, ← onCanon_inv σ corr q hq, e]
  · intro q hq
    have hlt := (Finset.mem_filter.mp hq).2.1
    exact ⟨onCanon σ.symm q, selectMem _ (actLt σ.symm q hlt),
      onCanon_inv σ.symm (inverseComm σ corr) q hq⟩
  · intro p hp
    rw [onCanon, gapSelect _ (actLt σ p ((Finset.mem_filter.mp hp).2.1))]

private def iColor {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Pt n) : ℤ :=
  ((p.1 : ℤ) - p.2)^2 + ((σ p.1 : ℤ) - σ p.2)^2

private def color {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Pt n) : ℕ :=
  gap p ^ 2 + gap (act σ p) ^ 2

private def allPairs (n : ℕ) : Finset (Pt n) := univ.filter (fun p => p.1 < p.2)

private theorem intGap {n : ℕ} (a b : Fin n) (h : a ≤ b) :
    (((b.val-a.val : ℕ) : ℤ)^2) = ((a : ℤ)-b)^2 := by
  have hab : a.val ≤ b.val := h
  rw [Int.ofNat_sub hab]
  ring

private theorem color_cast {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Pt n) (hp : p.1 < p.2) :
    (color σ p : ℤ) = iColor σ p := by
  rcases p with ⟨a,b⟩
  change a < b at hp
  simp only [color,Nat.cast_add,Nat.cast_pow,iColor]
  rw [show gap (a,b) = b.val - a.val from rfl, intGap a b hp.le]
  by_cases h : σ a < σ b
  · simpa only [act,ordered,if_pos h,gap] using congrArg (fun z : ℤ => ((a : ℤ) - b)^2 + z) (intGap _ _ h.le)
  · simp only [act,ordered,if_neg h,gap]
    rw [intGap _ _ (le_of_not_gt h)]
    ring

private theorem color_flip {n : ℕ} (σ : Equiv.Perm (Fin n))
    (corr : ∀ j, σ j.rev = (σ j).rev) (p : Pt n) (hp : p.1 < p.2) : color σ (flip p) = color σ p := by
  rw [color, gapFlip _ hp, act_flip σ corr _ hp, gapFlip _ (actLt σ p hp)]
  rfl

private theorem color_select {n : ℕ} (σ : Equiv.Perm (Fin n))
    (corr : ∀ j, σ j.rev = (σ j).rev) (p : Pt n) (hp : p.1 < p.2) : color σ (select p) = color σ p := by
  unfold select
  split
  · rfl
  · exact color_flip σ corr p hp

private theorem canon_image {n : ℕ} (σ : Equiv.Perm (Fin n))
    (corr : ∀ j, σ j.rev = (σ j).rev) : (canon n).image (color σ) = (allPairs n).image (color σ) := by
  apply le_antisymm
  · exact Finset.image_subset_image (by intro a ha; simp [allPairs,(Finset.mem_filter.mp ha).2.1])
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    have hl := (Finset.mem_filter.mp hp).2
    exact Finset.mem_image.mpr ⟨select p,selectMem p hl,color_select σ corr p hl⟩

private theorem count_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    numD n σ = ((allPairs n).image (color σ)).card := by
  unfold numD
  change ((allPairs n).image (iColor σ)).card = _
  have he : (allPairs n).image (iColor σ) = ((allPairs n).image (color σ)).image (fun x : ℕ => (x : ℤ)) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun p hp => (color_cast σ p ((Finset.mem_filter.mp hp).2)).symm
  rw [he]
  change (((allPairs n).image (color σ)).image Int.ofNat).card = _
  exact Finset.card_image_of_injective _ Int.ofNat_injective

private theorem gap_pos {n : ℕ} (p : Pt n) (hp : p.1 < p.2) : 0 < gap p := Nat.sub_pos_of_lt hp
private theorem gap_lt {n : ℕ} (p : Pt n) : gap p < n := (Nat.sub_le ..).trans_lt p.2.isLt

private theorem weighted_bound {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ)
    (q u : ℕ → ℕ) (W C : ℕ)
    (cov : ∀ x y, 0 < x → x < n → 0 < y → y < n →
       W ≤ q x + q y + u (x*x+y*y))
    (hc : ∀ x y, x < n → y < n → x*x+y*y < C) :
    numD n σ * W ≤ 2 * (∑ p ∈ canon n, q (gap p)) + ∑ b ∈ Finset.range C, u b := by
  have corr (j : Fin n) : σ j.rev = (σ j).rev := by
    have e := DFunLike.congr_fun hs j.rev
    change (σ j.rev.rev).rev = σ j.rev at e
    rw [Fin.rev_rev] at e
    exact e.symm
  rw [count_eq σ, ← canon_image σ corr]
  have sub : (canon n).image (color σ) ⊆ Finset.range C := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    apply Finset.mem_range.mpr
    simpa only [color,pow_two] using hc _ _ (gap_lt p) (gap_lt (act σ p))
  have h := weightImage (canon n) (Finset.range C) (color σ) (fun p => q (gap p) + q (gap (act σ p))) u W sub
    (fun p hp => by
      have hl := (Finset.mem_filter.mp hp).2.1
      simpa only [color,pow_two] using cov _ _ (gap_pos p hl) (gap_lt p) (gap_pos (act σ p) (actLt σ p hl)) (gap_lt (act σ p)))
  rwa [Finset.sum_add_distrib, sumCanon σ corr q, ← two_mul] at h

private def rep (q a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^q * rep q a n + a

private theorem rep_geom (q a n : ℕ) : (2^q-1)*rep q a n + a = a*2^(q*n) := by
  have hB : 2^q-1+1 = 2^q := Nat.sub_add_cancel (Nat.two_pow_pos q)
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [rep, Nat.mul_succ, pow_add, ← mul_assoc, ← ih]
    nlinarith only [congrArg (fun z : ℕ => z*a) hB]

private theorem rep_scale (q a n : ℕ) : rep q a n = a * rep q 1 n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep,rep,ih]; ring

private theorem rep_eq {q : ℕ} (hq : 0 < q) (a n : ℕ) :
    rep q a n = a * ((2^(q*n)-1)/(2^q-1)) := by
  have h : 0 < 2^q-1 := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hq
    simpa using Nat.sub_pos_of_lt this
  have H := rep_geom q 1 n
  simp only [one_mul] at H
  have K : (2^q-1) * rep q 1 n = 2^(q*n)-1 := by omega
  have hdiv := Nat.eq_div_of_mul_eq_right h.ne' K
  rw [rep_scale,hdiv]

private theorem rep_bit {q a n i : ℕ} (hq : 0 < q) (ha : a < 2^q) (hi : i < q*n) :
    (rep q a n).testBit i = a.testBit (i%q) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [rep, Nat.testBit_two_pow_mul_add _ ha]
    by_cases hz : i < q
    · simp [hz,Nat.mod_eq_of_lt hz]
    · have hstep : i-q < q*n := by rw [Nat.mul_succ] at hi; omega
      have he : i-q+q=i := by omega
      rw [if_neg hz, ih hstep]
      conv_rhs => rw [← he, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]

private def repeatMask (w q a : ℕ) : ℕ :=
  a * (((1 <<< (q*(w/q+1)))-1)/((1 <<< q)-1))

private def lowBits (w : ℕ) : ℕ := (1 <<< w)-1

private theorem lowBits_eq (w : ℕ) : lowBits w = 2^w-1 := by
  rw [lowBits, Nat.one_shiftLeft]

private theorem repeatMask_bit {w q a i : ℕ} (hq : 0 < q) (ha : a < 2^q)
    (hi : i < w) : (repeatMask w q a).testBit i = a.testBit (i%q) := by
  have hr := Nat.mod_add_div w q
  have hb := Nat.mod_lt w hq
  have hbound : i < q*(w/q+1) := by rw [Nat.mul_succ]; omega
  simp only [repeatMask, Nat.one_shiftLeft]
  rw [← rep_eq hq, rep_bit hq ha hbound]

private theorem lowBits_bit (w i : ℕ) : (lowBits w).testBit i = decide (i < w) := by
  have h := Nat.testBit_two_pow_sub_succ (x := 0) (n := w) (by positivity) i
  simpa [lowBits_eq] using h


private def digit (x h i : ℕ) : ℕ := (x >>> (h*i)) &&& ((1 <<< h)-1)

private theorem digit_eq (x h i : ℕ) : digit x h i = (x / 2^(h*i)) % 2^h := by
  simp [digit, Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

private theorem digit_lt (x h i : ℕ) : digit x h i < 2^h := by
  rw [digit_eq]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem digit_bit (x h i j : ℕ) : (digit x h i).testBit j =
    (decide (j<h) && x.testBit (j+h*i)) := by
  simp [digit_eq, Nat.testBit_div_two_pow]

private theorem digit_and (x y h i : ℕ) : digit (x &&& y) h i = digit x h i &&& digit y h i := by
  simp [digit_eq, Nat.and_div_two_pow, Nat.and_mod_two_pow]

private theorem digit_repeat {h c i : ℕ} (hh : 0 < h) (hi : i<c) :
    digit (repeatMask ((2*h)*c) (2*h) (lowBits h)) (2*h) i = lowBits h := by
  have hw : lowBits h < 2^(2*h) := by
    have H := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show h≤2*h by omega)
    rw [lowBits_eq]
    have hp := Nat.two_pow_pos h
    omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_bit, lowBits_bit]
  by_cases hj : j < 2*h
  · have hb : j+(2*h)*i < (2*h)*c := by
      have H := Nat.mul_le_mul_left (2*h) (show i+1≤c by omega)
      rw [Nat.mul_succ] at H
      omega
    rw [repeatMask_bit (by omega) hw hb]
    simp [hj, Nat.add_mod, Nat.mod_eq_of_lt hj, lowBits_bit]
  · simp [hj, show ¬ j<h by omega]

private theorem digit_add {x y h c : ℕ}
    (hn : ∀ i<c, digit x h i + digit y h i < 2^h) (i : ℕ) (hi : i<c) :
    digit (x+y) h i = digit x h i + digit y h i := by
  have hd : ∀ j ≤ c, (x+y)/2^(h*j) = x/2^(h*j) + y/2^(h*j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hj' : j<c := by omega
      simp only [Nat.mul_succ, pow_add, ← Nat.div_div_eq_div_mul]
      rw [ih (by omega), Nat.add_div (Nat.two_pow_pos h)]
      have H := hn j hj'
      simp only [digit_eq] at H
      simp [Nat.not_le.mpr H]
  simp only [digit_eq]
  rw [hd i hi.le, Nat.add_mod]
  exact Nat.mod_eq_of_lt (by simpa only [digit_eq] using hn i hi)

private def stepMask (h c : ℕ) : ℕ := repeatMask ((2*h)*c) (2*h) (lowBits h)

private def step (h c x : ℕ) : ℕ :=
  let m := stepMask h c
  (x &&& m) + ((x >>> h) &&& m)

private theorem digit_step_low {h c x i : ℕ} (hh : 0<h) (hi : i<c) :
    digit (x &&& stepMask h c) (2*h) i = digit x h (2*i) := by
  rw [digit_and, stepMask, digit_repeat hh hi]
  simp only [digit_eq, lowBits_eq, Nat.and_two_pow_sub_one_eq_mod]
  rw [show (2*h)*i = h*(2*i) by ring]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega : h≤2*h))

private theorem digit_step_high {h c x i : ℕ} (hh : 0<h) (hi : i<c) :
    digit ((x >>> h) &&& stepMask h c) (2*h) i = digit x h (2*i+1) := by
  rw [digit_step_low hh hi]
  simp only [digit_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  rw [show h+h*(2*i) = h*(2*i+1) by ring]

private theorem digit_step {h c x i : ℕ} (hh : 0<h) (hi : i<c)
    (hc : ∀ j<c, digit x h (2*j) + digit x h (2*j+1) < 2^(2*h)) :
    digit (step h c x) (2*h) i = digit x h (2*i) + digit x h (2*i+1) := by
  unfold step
  rw [digit_add _ i hi, digit_step_low hh hi, digit_step_high hh hi]
  intro j hj
  rw [digit_step_high hh hj, digit_step_low hh hj]
  exact hc j hj

private def sumDigits (h c x : ℕ) : ℕ := ∑ j ∈ Finset.range c, digit x h j

private theorem pairSum (f : ℕ → ℕ) (c : ℕ) :
    ∑ j ∈ Finset.range (2*c), f j = ∑ j ∈ Finset.range c, (f (2*j) + f (2*j+1)) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show 2*(c+1) = 2*c+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    omega

private def foldUp (h : ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => digit x h 0
  | k+1 => foldUp (2*h) (step h (2^k) x) k

private theorem foldUp_sound (k h x : ℕ) (hh : 0<h)
    (hb : ∀ i<2^k, digit x h i ≤ h) : foldUp h x k = sumDigits h (2^k) x := by
  induction k generalizing h x with
  | zero => simp [foldUp, sumDigits]
  | succ k ih =>
    have stepEq (i : ℕ) (hi : i<2^k) :
        digit (step h (2^k) x) (2*h) i = digit x h (2*i) + digit x h (2*i+1) := by
      apply digit_step hh hi
      intro j hj
      have a := hb (2*j) (by rw [pow_succ]; omega)
      have b := hb (2*j+1) (by rw [pow_succ]; omega)
      have H := Nat.lt_two_pow_self (n := 2*h)
      omega
    have hb' (i : ℕ) (hi : i<2^k) : digit (step h (2^k) x) (2*h) i ≤ 2*h := by
      rw [stepEq i hi]
      have a := hb (2*i) (by rw [pow_succ]; omega)
      have b := hb (2*i+1) (by rw [pow_succ]; omega)
      omega
    rw [foldUp, ih _ _ (by omega) hb']
    unfold sumDigits
    rw [pow_succ', pairSum]
    exact Finset.sum_congr rfl fun i hi => stepEq i (Finset.mem_range.mp hi)

private def pop (k x : ℕ) : ℕ := foldUp 1 x k

private theorem pop_sound (k x : ℕ) :
    pop k x = ((Finset.range (2^k)).filter (fun i => x.testBit i = true)).card := by
  rw [pop, foldUp_sound _ _ _ (by decide) (fun i _ => by have H := digit_lt x 1 i; simp at H; omega)]
  unfold sumDigits
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [digit_eq, one_mul, pow_one]
  by_cases H : x.testBit i = true
  · simp [Nat.testBit_eq_decide_div_mod_eq] at H
    simp [H, show x.testBit i = true by simpa [Nat.testBit_eq_decide_div_mod_eq] using H]
  · have hh : x / 2^i % 2 < 2 := Nat.mod_lt _ (by decide)
    have hh' : x / 2^i % 2 ≠ 1 := by
      simpa [Nat.testBit_eq_decide_div_mod_eq] using H
    simp [H, show x / 2^i % 2 = 0 by omega]

private theorem absDiff_gap {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Pt n) :
    gap (act σ p) = (σ p.1).val - (σ p.2).val + ((σ p.2).val - (σ p.1).val) := by
  by_cases h : σ p.1 < σ p.2
  · simp [act,ordered,gap,h,Nat.sub_eq_zero_of_le h.le]
  · simp [act,ordered,gap,h,Nat.sub_eq_zero_of_le (le_of_not_gt h)]

private def exactSq (a b : ℕ × ℕ) : ℕ :=
  let d := a.2-b.2+(b.2-a.2)
  let e := b.1-a.1
  e*e+d*d

private def addRow (a : ℕ × ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], m => m
  | b::bs, m => addRow a bs (m ||| (1 <<< exactSq a b))

private def rowsMask : List (ℕ × ℕ) → ℕ → ℕ
  | [], m => m
  | a::as, m => rowsMask as (addRow a as m)

private theorem or_color (m c k : ℕ) : (m ||| (1 <<< c)).testBit k = (m.testBit k || decide (c=k)) := by
  rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]

private theorem addRow_bit (a : ℕ × ℕ) (as : List (ℕ × ℕ)) (m k : ℕ)
    (h : (addRow a as m).testBit k = true) :
    m.testBit k = true ∨ ∃ b ∈ as, exactSq a b = k := by
  induction as generalizing m with
  | nil => exact Or.inl h
  | cons b bs ih =>
    rw [addRow] at h
    rcases ih _ h with hs | ⟨c,hc,he⟩
    · rw [or_color, Bool.or_eq_true] at hs
      exact hs.imp id fun hb => ⟨b,List.mem_cons_self,of_decide_eq_true hb⟩
    · exact Or.inr ⟨c,List.mem_cons_of_mem _ hc,he⟩

private theorem rowsMask_bit {n : ℕ} (σ : Equiv.Perm (Fin n)) (as : List (ℕ × ℕ)) (m k : ℕ)
    (matchRow : ∀ a ∈ as, ∃ i : Fin n, a = (i.val,(σ i).val))
    (ordered : as.Pairwise fun a b => a.1 < b.1)
    (h : (rowsMask as m).testBit k = true) :
    m.testBit k = true ∨ k ∈ (allPairs n).image (color σ) := by
  induction as generalizing m with
  | nil => exact Or.inl h
  | cons a as ih =>
    have ho := List.pairwise_cons.mp ordered
    rw [rowsMask] at h
    rcases ih _ (fun b hb => matchRow b (List.mem_cons_of_mem _ hb)) ho.2 h with ha | hb
    · rcases addRow_bit a as m k ha with hm | ⟨b,hb,he⟩
      · exact Or.inl hm
      · have lt := ho.1 b hb
        obtain ⟨i,hi⟩ := matchRow a List.mem_cons_self
        obtain ⟨j,hj⟩ := matchRow b (List.mem_cons_of_mem _ hb)
        subst a; subst b
        have hl : i < j := lt
        right
        refine Finset.mem_image.mpr ⟨(i,j),by simp [allPairs,hl],?_⟩
        rw [← he]
        unfold color
        rw [absDiff_gap]
        simp [exactSq,gap,pow_two]
    · exact Or.inr hb

private theorem witnessPop {n : ℕ} (σ : Equiv.Perm (Fin n)) (as : List (ℕ × ℕ)) (r : ℕ)
    (matchRow : ∀ a ∈ as, ∃ i : Fin n, a = (i.val,(σ i).val))
    (ordered : as.Pairwise fun a b => a.1 < b.1) : pop r (rowsMask as 0) ≤ numD n σ := by
  rw [count_eq,pop_sound]
  apply Finset.card_le_card
  intro k hk
  exact (rowsMask_bit σ as 0 k matchRow ordered ((Finset.mem_filter.mp hk).2)).resolve_left (by simp)

private def sqMask (a : List (ℕ × ℕ)) (t : ℕ) : ℕ :=
  a.foldl (fun m (y,w) => if w<t then m ||| (1 <<< (y*y)) else m) 0

private def diagMask (a : List (ℕ × ℕ)) (W t : ℕ) : ℕ :=
  let pref := (List.range (W+1)).map (sqMask a)
  a.foldl (fun m (x,w) => m ||| (pref[t+1-w]! <<< (x*x))) 0

private theorem bit_of_fold (f : α → ℕ) (as : List α) (m k : ℕ) (a : α) (ha : a ∈ as)
    (h : (f a).testBit k = true) :
    ((as.foldl (fun m a => m ||| f a) m)).testBit k = true := by
  have keep (bs : List α) (m : ℕ) (hm : m.testBit k = true) :
      ((bs.foldl (fun m a => m ||| f a) m)).testBit k = true := by
    induction bs generalizing m with
    | nil => exact hm
    | cons b bs ih =>
      simp only [List.foldl_cons]
      apply ih
      simp [Nat.testBit_or,hm]
  induction as generalizing m with
  | nil => simp at ha
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with hEq|hb
    · subst b
      exact keep _ _ (by simp [Nat.testBit_or,h])
    · exact ih _ hb

private theorem sqMask_bit (a : List (ℕ × ℕ)) (t y w : ℕ) (hr : (y,w) ∈ a)
    (h : w < t) : (sqMask a t).testBit (y*y) = true := by
  unfold sqMask
  have he : (fun m (p : ℕ × ℕ) => if p.2<t then m ||| (1 <<< (p.1*p.1)) else m) =
      fun m p => m ||| (if p.2<t then (1 <<< (p.1*p.1)) else 0) := by
    funext m p
    split <;> simp
  rw [he]
  exact bit_of_fold _ a 0 _ (y,w) hr (by simp [h,Nat.shiftLeft_eq,Nat.testBit_two_pow])

private theorem diagMask_bit (a : List (ℕ × ℕ)) (W t x y v w : ℕ)
    (ht : t < W) (ha : (x,v) ∈ a) (hb : (y,w) ∈ a) (h : v+w≤t) :
    (diagMask a W t).testBit (x*x+y*y) = true := by
  unfold diagMask
  let pref := (List.range (W+1)).map (sqMask a)
  change (List.foldl (fun m (p : ℕ × ℕ) => m ||| (pref[t+1-p.2]! <<< (p.1*p.1))) 0 a).testBit (x*x+y*y) = true
  have hi : t+1-v < pref.length := by simpa [pref] using (show t+1-v < W+1 by omega)
  apply bit_of_fold _ a 0 _ (x,v) ha
  have eq : pref[t+1-v]! = sqMask a (t+1-v) := by
    simp [pref,getElem!_pos,hi,show t+1-v < W+1 by omega]
  simp only [Nat.testBit_shiftLeft]
  change (decide (x*x+y*y ≥ x*x) && (pref[t+1-v]!).testBit (x*x+y*y-x*x)) = true
  rw [show x*x+y*y-x*x=y*y by omega,eq, sqMask_bit a _ y w hb (by omega)]
  simp

private def bitVal (m k : ℕ) : ℕ := if m.testBit k then 1 else 0
private def bitWeight (a : List (ℕ × ℕ)) (W k : ℕ) : ℕ := ∑ t ∈ Finset.range W, bitVal (diagMask a W t) k

private theorem bitWeight_cov (a : List (ℕ × ℕ)) (W x y v w : ℕ) (ha : (x,v) ∈ a) (hb : (y,w) ∈ a) :
    W ≤ v+w+bitWeight a W (x*x+y*y) := by
  have le : W-(v+w) ≤ bitWeight a W (x*x+y*y) := by
    have g : (Finset.Ico (v+w) W).card ≤ ∑ t ∈ Finset.range W, bitVal (diagMask a W t) (x*x+y*y) := by
      rw [Finset.card_eq_sum_ones]
      calc
        _ ≤ ∑ t ∈ Finset.Ico (v+w) W, bitVal (diagMask a W t) (x*x+y*y) := by
          apply Finset.sum_le_sum
          intro t ht
          obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp ht
          simp [bitVal,diagMask_bit a W t x y v w hu ha hb hl]
        _ ≤ _ := Finset.sum_le_sum_of_subset (by
          intro t ht; exact Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2)
    simpa only [Nat.card_Ico,bitWeight] using g
  omega

private theorem pop_as_sum (r m : ℕ) : pop r m = ∑ k ∈ Finset.range (2^r), bitVal m k := by
  rw [pop_sound,Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  cases h : m.testBit i <;> simp [h,bitVal]

private def weightTotal (a : List (ℕ × ℕ)) (W r : ℕ) : ℕ :=
  (List.range W).foldl (fun s t => s + pop r (diagMask a W t)) 0

private theorem sum_range_fold (W : ℕ) (f : ℕ → ℕ) :
    (List.range W).foldl (fun s t => s+f t) 0 = ∑ t ∈ Finset.range W, f t := by
  induction W with
  | zero => rfl
  | succ W ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]

private theorem weightTotal_eq (a : List (ℕ × ℕ)) (W r : ℕ) :
    weightTotal a W r = ∑ k ∈ Finset.range (2^r), bitWeight a W k := by
  rw [weightTotal, sum_range_fold]
  unfold bitWeight
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => pop_as_sum r (diagMask a W t)

private theorem canon_nat {n : ℕ} (p : Pt n) : p ∈ canon n ↔ p.1 < p.2 ∧ p.1.val+p.2.val < n := by
  rw [canon,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  change (_ ∧ p.1.val ≤ (flip p).1.val) ↔ _
  simp only [flip, Fin.val_rev]
  have := p.2.isLt
  omega

private theorem gapFiber {n d : ℕ} (hd : d ∈ Finset.Ico 1 n) :
    ((canon n).filter (fun p => gap p = d)).card = (n-d+1)/2 := by
  rw [← Finset.card_range ((n-d+1)/2)]
  obtain ⟨dpos,dlt⟩ := Finset.mem_Ico.mp hd
  refine Finset.card_bij (fun p _ => p.1.val) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hc,he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl,hu⟩ := (canon_nat p).mp hc
    change p.1.val < p.2.val at hl
    unfold gap at he
    exact Finset.mem_range.mpr (by omega)
  · intro p hp q hq he
    obtain ⟨hp',dp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq',dq⟩ := Finset.mem_filter.mp hq
    have hl := ((canon_nat p).mp hp').1
    have hk := ((canon_nat q).mp hq').1
    change p.1.val < p.2.val at hl
    change q.1.val < q.2.val at hk
    simp only [gap] at dp dq
    exact Prod.ext (Fin.ext he) (Fin.ext (by omega))
  · intro i hi
    have hil := Finset.mem_range.mp hi
    have hir : i+d<n := by omega
    let p : Pt n := (⟨i,by omega⟩,⟨i+d,hir⟩)
    refine ⟨p,Finset.mem_filter.mpr ⟨(canon_nat p).mpr ?_,?_⟩,rfl⟩
    · change i < i+d ∧ i+(i+d)<n
      omega
    · change i+d-i=d
      omega

private theorem canon_sum_gap (n : ℕ) (q : ℕ → ℕ) :
    ∑ p ∈ canon n, q (gap p) = ∑ d ∈ Finset.Ico 1 n, ((n-d+1)/2)*q d := by
  have m (p : Pt n) (hp : p ∈ canon n) : gap p ∈ Finset.Ico 1 n :=
    Finset.mem_Ico.mpr ⟨gap_pos p ((canon_nat p).mp hp).1,gap_lt p⟩
  rw [← Finset.sum_fiberwise_of_maps_to m (fun p => q (gap p))]
  apply Finset.sum_congr rfl
  intro d hd
  have s (p : Pt n) (hp : p ∈ (canon n).filter (fun p => gap p = d)) : q (gap p) = q d :=
    congrArg q (Finset.mem_filter.mp hp).2
  rw [Finset.sum_congr rfl s, Finset.sum_const_nat (fun _ _ => rfl), gapFiber hd]

private theorem colorCap {n r : ℕ} (hc : 2*(n-1)*(n-1) < 2^r) (x y : ℕ) (hx : x<n) (hy : y<n) :
    x*x+y*y < 2^r := by
  have ax : x ≤ n-1 := by omega
  have ay : y ≤ n-1 := by omega
  have xx := Nat.mul_le_mul ax ax
  have yy := Nat.mul_le_mul ay ay
  have hh : 2*(n-1)*(n-1) = (n-1)*(n-1)+(n-1)*(n-1) := by ring
  omega

private def coords (n : ℕ) (ps : List ℕ) : List (ℕ × ℕ) := (List.range n).zip ps
private def gaps (n : ℕ) (qs : List ℕ) : List (ℕ × ℕ) := (List.range' 1 (n-1)).zip qs

private def permFun {n : ℕ} (ps : List ℕ) (hlen : ps.length = n)
    (hrange : ps.all (· < n) = true) (i : Fin n) : Fin n :=
  have hi : i.val < ps.length := hlen.symm ▸ i.isLt
  ⟨ps[i.val], of_decide_eq_true (List.all_eq_true.mp hrange _ (List.getElem_mem hi))⟩

private noncomputable def permData {n : ℕ} (ps : List ℕ) (hlen : ps.length = n)
    (hrange : ps.all (· < n) = true) (hd : ps.Nodup) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (permFun ps hlen hrange) (Finite.injective_iff_bijective.mp fun i j h =>
    Fin.ext (hd.getElem_inj_iff.mp (congrArg Fin.val h)))

private theorem coords_match {n : ℕ} (ps : List ℕ) (hlen : ps.length = n)
    (hrange : ps.all (· < n) = true) (hd : ps.Nodup) :
    ∀ a ∈ coords n ps, ∃ i : Fin n, a = (i.val,(permData ps hlen hrange hd i).val) := by
  intro a ha
  obtain ⟨j,hj,h⟩ := List.mem_iff_getElem.mp ha
  have jn : j<n := by simpa [coords,hlen] using hj
  refine ⟨⟨j,jn⟩,?_⟩
  rw [← h]
  simp only [coords,List.getElem_zip,List.getElem_range]
  rfl

private theorem coords_pairwise (n : ℕ) (ps : List ℕ) : (coords n ps).Pairwise fun a b => a.1 < b.1 := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj h
  simpa only [coords,List.getElem_zip,List.getElem_range] using h

private def gapWeight (qs : List ℕ) (d : ℕ) : ℕ := qs[d-1]!

private theorem gapWeight_mem {n d : ℕ} (qs : List ℕ) (hlen : qs.length = n-1)
    (hd : 0<d) (hn : d<n) : (d,gapWeight qs d) ∈ gaps n qs := by
  change (d,gapWeight qs d) ∈ (List.range' 1 (n-1)).zip qs
  have hi : d-1 < ((List.range' 1 (n-1)).zip qs).length := by simp [hlen]; omega
  have he := List.getElem_mem hi
  rw [List.getElem_zip,List.getElem_range'] at he
  simpa [gapWeight,getElem!_pos,show d-1 < qs.length by omega,show 1+(d-1)=d by omega] using he

private def gapTotal (n : ℕ) (qs : List ℕ) : ℕ :=
  (gaps n qs).foldl (fun s (d,v) => s+((n-d+1)/2)*v) 0

private theorem gapTotal_eq {n : ℕ} (qs : List ℕ) (hlen : qs.length = n-1) :
    gapTotal n qs = ∑ d ∈ Finset.Ico 1 n, ((n-d+1)/2)*gapWeight qs d := by
  let f (d : ℕ) := ((n-d+1)/2)*gapWeight qs d
  have eq : gaps n qs = (List.range (n-1)).map (fun i => (i+1,gapWeight qs (i+1))) := by
    apply List.ext_getElem
    · simp [gaps,hlen]
    · intro i hi hj
      have il : i<qs.length := by simpa [gaps,hlen] using hi
      simp [gaps,List.getElem_zip,List.getElem_range',gapWeight,getElem!_pos,il,Nat.add_comm]
  unfold gapTotal
  rw [eq,List.foldl_map]
  change ((List.range (n-1)).foldl (fun s t => s+f (t+1)) 0) = _
  rw [sum_range_fold]
  refine Finset.sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
  · intro i hi
    have := Finset.mem_range.mp hi
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  · intro i hi j hj h
    omega
  · intro d hd
    obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hd
    exact ⟨d-1,Finset.mem_range.mpr (by omega),by omega⟩
  · intros; rfl

private theorem certify {n : ℕ} (ps qs : List ℕ) (W r : ℕ)
    (hp : ps.length = n) (hrange : ps.all (· < n) = true) (hd : ps.Nodup)
    (hq : qs.length = n-1) (hc : 2*(n-1)*(n-1) < 2^r)
    (cert : 2 * gapTotal n qs + weightTotal (gaps n qs) W r < pop r (rowsMask (coords n ps) 0) * W) :
    ∃ τ : Equiv.Perm (Fin n), ∀ σ : Equiv.Perm (Fin n), Fin.revPerm * σ * Fin.revPerm = σ →
      numD n σ < numD n τ := by
  let τ := permData ps hp hrange hd
  have low := witnessPop τ (coords n ps) r (coords_match ps hp hrange hd) (coords_pairwise n ps)
  refine ⟨τ,fun σ hs => ?_⟩
  have up := weighted_bound σ hs (gapWeight qs) (bitWeight (gaps n qs) W) W (2^r)
    (fun x y hx hxn hy hyn => bitWeight_cov (gaps n qs) W x y _ _
      (gapWeight_mem qs hq hx hxn) (gapWeight_mem qs hq hy hyn)) (colorCap hc)
  rw [canon_sum_gap,← gapTotal_eq qs hq,← weightTotal_eq] at up
  by_contra! h
  exact (not_lt_of_ge ((Nat.mul_le_mul_right W (low.trans h)).trans up)) cert

private def smallMap (a b : Fin 4) (i : Fin 4) : Fin 4 :=
  if i=0 then a else if i=1 then b else if i=2 then b.rev else a.rev

private def smallNum (f : Fin 4 → Fin 4) : ℕ :=
  ((allPairs 4).image (fun p : Pt 4 =>
    ((p.1 : ℤ)-p.2)^2 + ((f p.1 : ℤ)-f p.2)^2)).card

private theorem small_table : ∀ a b : Fin 4, a≠b → a≠b.rev → smallNum (smallMap a b) ≤ 3 := by decide

private theorem small_upper (σ : Equiv.Perm (Fin 4)) (hs : Fin.revPerm * σ * Fin.revPerm = σ) : numD 4 σ ≤ 3 := by
  have rev (j : Fin 4) : σ j.rev = (σ j).rev := by
    have e := DFunLike.congr_fun hs j.rev
    change (σ j.rev.rev).rev = σ j.rev at e
    rw [Fin.rev_rev] at e
    exact e.symm
  have v2 : σ 2 = (σ 1).rev := rev 1
  have v3 : σ 3 = (σ 0).rev := rev 0
  have he : (σ : Fin 4 → Fin 4) = smallMap (σ 0) (σ 1) := by
    funext j
    fin_cases j <;> simp [smallMap,v2,v3]
  change smallNum σ ≤ 3
  rw [he]
  exact small_table _ _ (fun h => (by decide : (0 : Fin 4) ≠ 1) (σ.injective h))
    (fun h => (by decide : (0 : Fin 4) ≠ 2) (σ.injective (h.trans v2.symm)))

private def ps4 : List ℕ := [0,2,3,1]
private theorem lower4 : pop 5 (rowsMask (coords 4 ps4) 0) = 4 := rfl

private theorem board4 : ∃ τ : Equiv.Perm (Fin 4), ∀ σ : Equiv.Perm (Fin 4),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 4 σ < numD 4 τ := by
  have hp : ps4.length=4 := rfl
  have hr : ps4.all (· < 4) = true := rfl
  have hd : ps4.Nodup := by decide
  let τ := permData ps4 hp hr hd
  have low := witnessPop τ (coords 4 ps4) 5 (coords_match ps4 hp hr hd) (coords_pairwise 4 ps4)
  rw [lower4] at low
  exact ⟨τ,fun σ hs => (Nat.lt_succ_of_le (small_upper σ hs)).trans_le low⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps5 : List ℕ := [3, 4, 0, 2, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs5 : List ℕ := [0, 0, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap5 : PLift (gapTotal 5 qs5 = 2) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper5 : PLift (weightTotal (gaps 5 qs5) 1 6 = 3) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower5 : PLift (pop 6 (rowsMask (coords 5 ps5) 0) = 8) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board5 : ∃ τ : Equiv.Perm (Fin 5), ∀ σ : Equiv.Perm (Fin 5),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 5 σ < numD 5 τ := by
  apply certify (n := 5) ps5 qs5 1 6 rfl rfl (by decide) rfl (by decide)
  rw [gap5.down,upper5.down,lower5.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps6 : List ℕ := [4, 3, 5, 1, 2, 0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs6 : List ℕ := [0, 0, 0, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap6 : PLift (gapTotal 6 qs6 = 2) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper6 : PLift (weightTotal (gaps 6 qs6) 1 6 = 6) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower6 : PLift (pop 6 (rowsMask (coords 6 ps6) 0) = 11) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board6 : ∃ τ : Equiv.Perm (Fin 6), ∀ σ : Equiv.Perm (Fin 6),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 6 σ < numD 6 τ := by
  apply certify (n := 6) ps6 qs6 1 6 rfl rfl (by decide) rfl (by decide)
  rw [gap6.down,upper6.down,lower6.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps7 : List ℕ := [5, 3, 6, 2, 1, 0, 4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs7 : List ℕ := [0, 0, 0, 0, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap7 : PLift (gapTotal 7 qs7 = 2) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper7 : PLift (weightTotal (gaps 7 qs7) 1 7 = 10) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower7 : PLift (pop 7 (rowsMask (coords 7 ps7) 0) = 15) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board7 : ∃ τ : Equiv.Perm (Fin 7), ∀ σ : Equiv.Perm (Fin 7),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 7 σ < numD 7 τ := by
  apply certify (n := 7) ps7 qs7 1 7 rfl rfl (by decide) rfl (by decide)
  rw [gap7.down,upper7.down,lower7.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps8 : List ℕ := [1, 2, 3, 6, 5, 7, 0, 4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs8 : List ℕ := [0, 0, 0, 0, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap8 : PLift (gapTotal 8 qs8 = 4) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper8 : PLift (weightTotal (gaps 8 qs8) 1 7 = 10) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower8 : PLift (pop 7 (rowsMask (coords 8 ps8) 0) = 20) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board8 : ∃ τ : Equiv.Perm (Fin 8), ∀ σ : Equiv.Perm (Fin 8),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 8 σ < numD 8 τ := by
  apply certify (n := 8) ps8 qs8 1 7 rfl rfl (by decide) rfl (by decide)
  rw [gap8.down,upper8.down,lower8.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps9 : List ℕ := [2, 5, 8, 7, 6, 1, 3, 0, 4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs9 : List ℕ := [0, 0, 1, 0, 0, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap9 : PLift (gapTotal 9 qs9 = 7) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper9 : PLift (weightTotal (gaps 9 qs9) 1 8 = 10) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower9 : PLift (pop 8 (rowsMask (coords 9 ps9) 0) = 25) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board9 : ∃ τ : Equiv.Perm (Fin 9), ∀ σ : Equiv.Perm (Fin 9),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 9 σ < numD 9 τ := by
  apply certify (n := 9) ps9 qs9 1 8 rfl rfl (by decide) rfl (by decide)
  rw [gap9.down,upper9.down,lower9.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps10 : List ℕ := [8, 5, 9, 0, 6, 7, 2, 1, 4, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs10 : List ℕ := [0, 0, 0, 0, 0, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap10 : PLift (gapTotal 10 qs10 = 6) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper10 : PLift (weightTotal (gaps 10 qs10) 1 8 = 15) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower10 : PLift (pop 8 (rowsMask (coords 10 ps10) 0) = 30) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board10 : ∃ τ : Equiv.Perm (Fin 10), ∀ σ : Equiv.Perm (Fin 10),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 10 σ < numD 10 τ := by
  apply certify (n := 10) ps10 qs10 1 8 rfl rfl (by decide) rfl (by decide)
  rw [gap10.down,upper10.down,lower10.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps11 : List ℕ := [3, 7, 9, 5, 10, 6, 8, 2, 0, 1, 4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs11 : List ℕ := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap11 : PLift (gapTotal 11 qs11 = 6) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper11 : PLift (weightTotal (gaps 11 qs11) 1 8 = 21) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower11 : PLift (pop 8 (rowsMask (coords 11 ps11) 0) = 36) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board11 : ∃ τ : Equiv.Perm (Fin 11), ∀ σ : Equiv.Perm (Fin 11),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 11 σ < numD 11 τ := by
  apply certify (n := 11) ps11 qs11 1 8 rfl rfl (by decide) rfl (by decide)
  rw [gap11.down,upper11.down,lower11.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps12 : List ℕ := [8, 7, 2, 9, 11, 0, 5, 1, 6, 4, 10, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs12 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap12 : PLift (gapTotal 12 qs12 = 6) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper12 : PLift (weightTotal (gaps 12 qs12) 1 8 = 27) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower12 : PLift (pop 8 (rowsMask (coords 12 ps12) 0) = 42) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board12 : ∃ τ : Equiv.Perm (Fin 12), ∀ σ : Equiv.Perm (Fin 12),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 12 σ < numD 12 τ := by
  apply certify (n := 12) ps12 qs12 1 8 rfl rfl (by decide) rfl (by decide)
  rw [gap12.down,upper12.down,lower12.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps13 : List ℕ := [10, 9, 12, 11, 1, 6, 4, 0, 2, 7, 8, 5, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs13 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap13 : PLift (gapTotal 13 qs13 = 6) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper13 : PLift (weightTotal (gaps 13 qs13) 1 9 = 34) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower13 : PLift (pop 9 (rowsMask (coords 13 ps13) 0) = 50) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board13 : ∃ τ : Equiv.Perm (Fin 13), ∀ σ : Equiv.Perm (Fin 13),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 13 σ < numD 13 τ := by
  apply certify (n := 13) ps13 qs13 1 9 rfl rfl (by decide) rfl (by decide)
  rw [gap13.down,upper13.down,lower13.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps14 : List ℕ := [8, 4, 2, 9, 10, 7, 6, 11, 3, 12, 1, 5, 0, 13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs14 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap14 : PLift (gapTotal 14 qs14 = 9) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper14 : PLift (weightTotal (gaps 14 qs14) 1 9 = 34) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower14 : PLift (pop 9 (rowsMask (coords 14 ps14) 0) = 56) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board14 : ∃ τ : Equiv.Perm (Fin 14), ∀ σ : Equiv.Perm (Fin 14),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 14 σ < numD 14 τ := by
  apply certify (n := 14) ps14 qs14 1 9 rfl rfl (by decide) rfl (by decide)
  rw [gap14.down,upper14.down,lower14.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps15 : List ℕ := [12, 0, 9, 8, 14, 13, 11, 1, 2, 5, 3, 7, 6, 10, 4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs15 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap15 : PLift (gapTotal 15 qs15 = 9) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper15 : PLift (weightTotal (gaps 15 qs15) 1 9 = 43) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower15 : PLift (pop 9 (rowsMask (coords 15 ps15) 0) = 65) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board15 : ∃ τ : Equiv.Perm (Fin 15), ∀ σ : Equiv.Perm (Fin 15),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 15 σ < numD 15 τ := by
  apply certify (n := 15) ps15 qs15 1 9 rfl rfl (by decide) rfl (by decide)
  rw [gap15.down,upper15.down,lower15.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps16 : List ℕ := [7, 0, 13, 5, 14, 9, 11, 15, 1, 10, 8, 6, 12, 4, 3, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs16 : List ℕ := [0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap16 : PLift (gapTotal 16 qs16 = 25) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper16 : PLift (weightTotal (gaps 16 qs16) 1 9 = 20) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower16 : PLift (pop 9 (rowsMask (coords 16 ps16) 0) = 73) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board16 : ∃ τ : Equiv.Perm (Fin 16), ∀ σ : Equiv.Perm (Fin 16),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 16 σ < numD 16 τ := by
  apply certify (n := 16) ps16 qs16 1 9 rfl rfl (by decide) rfl (by decide)
  rw [gap16.down,upper16.down,lower16.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps17 : List ℕ := [8, 15, 13, 14, 16, 0, 11, 4, 2, 5, 6, 1, 10, 9, 3, 7, 12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs17 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap17 : PLift (gapTotal 17 qs17 = 20) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper17 : PLift (weightTotal (gaps 17 qs17) 1 10 = 34) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower17 : PLift (pop 10 (rowsMask (coords 17 ps17) 0) = 84) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board17 : ∃ τ : Equiv.Perm (Fin 17), ∀ σ : Equiv.Perm (Fin 17),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 17 σ < numD 17 τ := by
  apply certify (n := 17) ps17 qs17 1 10 rfl rfl (by decide) rfl (by decide)
  rw [gap17.down,upper17.down,lower17.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps18 : List ℕ := [8, 10, 2, 15, 9, 13, 14, 17, 7, 11, 0, 12, 5, 16, 4, 3, 1, 6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs18 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap18 : PLift (gapTotal 18 qs18 = 20) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper18 : PLift (weightTotal (gaps 18 qs18) 1 10 = 42) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower18 : PLift (pop 10 (rowsMask (coords 18 ps18) 0) = 91) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board18 : ∃ τ : Equiv.Perm (Fin 18), ∀ σ : Equiv.Perm (Fin 18),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 18 σ < numD 18 τ := by
  apply certify (n := 18) ps18 qs18 1 10 rfl rfl (by decide) rfl (by decide)
  rw [gap18.down,upper18.down,lower18.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps19 : List ℕ := [16, 3, 17, 7, 5, 9, 8, 4, 2, 1, 10, 11, 12, 0, 6, 15, 13, 14, 18]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs19 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap19 : PLift (gapTotal 19 qs19 = 16) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper19 : PLift (weightTotal (gaps 19 qs19) 1 10 = 61) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower19 : PLift (pop 10 (rowsMask (coords 19 ps19) 0) = 102) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board19 : ∃ τ : Equiv.Perm (Fin 19), ∀ σ : Equiv.Perm (Fin 19),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 19 σ < numD 19 τ := by
  apply certify (n := 19) ps19 qs19 1 10 rfl rfl (by decide) rfl (by decide)
  rw [gap19.down,upper19.down,lower19.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps20 : List ℕ := [13, 19, 3, 1, 2, 7, 10, 6, 0, 15, 9, 17, 16, 4, 11, 14, 18, 5, 12, 8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs20 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap20 : PLift (gapTotal 20 qs20 = 20) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper20 : PLift (weightTotal (gaps 20 qs20) 1 10 = 61) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower20 : PLift (pop 10 (rowsMask (coords 20 ps20) 0) = 110) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board20 : ∃ τ : Equiv.Perm (Fin 20), ∀ σ : Equiv.Perm (Fin 20),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 20 σ < numD 20 τ := by
  apply certify (n := 20) ps20 qs20 1 10 rfl rfl (by decide) rfl (by decide)
  rw [gap20.down,upper20.down,lower20.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps21 : List ℕ := [12, 10, 11, 8, 4, 13, 17, 15, 6, 1, 14, 0, 5, 16, 3, 20, 19, 18, 7, 2, 9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs21 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap21 : PLift (gapTotal 21 qs21 = 20) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper21 : PLift (weightTotal (gaps 21 qs21) 1 10 = 72) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower21 : PLift (pop 10 (rowsMask (coords 21 ps21) 0) = 120) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board21 : ∃ τ : Equiv.Perm (Fin 21), ∀ σ : Equiv.Perm (Fin 21),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 21 σ < numD 21 τ := by
  apply certify (n := 21) ps21 qs21 1 10 rfl rfl (by decide) rfl (by decide)
  rw [gap21.down,upper21.down,lower21.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps22 : List ℕ := [0, 19, 18, 20, 5, 14, 21, 12, 15, 17, 9, 6, 2, 13, 1, 7, 3, 10, 11, 16, 4, 8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs22 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap22 : PLift (gapTotal 22 qs22 = 25) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper22 : PLift (weightTotal (gaps 22 qs22) 1 10 = 71) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower22 : PLift (pop 10 (rowsMask (coords 22 ps22) 0) = 133) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board22 : ∃ τ : Equiv.Perm (Fin 22), ∀ σ : Equiv.Perm (Fin 22),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 22 σ < numD 22 τ := by
  apply certify (n := 22) ps22 qs22 1 10 rfl rfl (by decide) rfl (by decide)
  rw [gap22.down,upper22.down,lower22.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps23 : List ℕ := [4, 10, 13, 5, 15, 19, 14, 16, 2, 21, 8, 17, 22, 18, 7, 1, 12, 11, 3, 9, 6, 0, 20]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs23 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap23 : PLift (gapTotal 23 qs23 = 25) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper23 : PLift (weightTotal (gaps 23 qs23) 1 10 = 83) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower23 : PLift (pop 10 (rowsMask (coords 23 ps23) 0) = 141) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board23 : ∃ τ : Equiv.Perm (Fin 23), ∀ σ : Equiv.Perm (Fin 23),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 23 σ < numD 23 τ := by
  apply certify (n := 23) ps23 qs23 1 10 rfl rfl (by decide) rfl (by decide)
  rw [gap23.down,upper23.down,lower23.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps24 : List ℕ := [18, 15, 10, 17, 21, 20, 22, 8, 16, 0, 6, 9, 12, 11, 5, 1, 2, 7, 19, 3, 4, 14, 23, 13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs24 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap24 : PLift (gapTotal 24 qs24 = 30) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper24 : PLift (weightTotal (gaps 24 qs24) 1 11 = 83) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower24 : PLift (pop 11 (rowsMask (coords 24 ps24) 0) = 159) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board24 : ∃ τ : Equiv.Perm (Fin 24), ∀ σ : Equiv.Perm (Fin 24),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 24 σ < numD 24 τ := by
  apply certify (n := 24) ps24 qs24 1 11 rfl rfl (by decide) rfl (by decide)
  rw [gap24.down,upper24.down,lower24.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps25 : List ℕ := [16, 12, 22, 8, 7, 19, 17, 10, 21, 18, 1, 11, 14, 13, 20, 2, 15, 3, 4, 6, 23, 5, 9, 0, 24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs25 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap25 : PLift (gapTotal 25 qs25 = 30) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper25 : PLift (weightTotal (gaps 25 qs25) 1 11 = 94) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower25 : PLift (pop 11 (rowsMask (coords 25 ps25) 0) = 168) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board25 : ∃ τ : Equiv.Perm (Fin 25), ∀ σ : Equiv.Perm (Fin 25),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 25 σ < numD 25 τ := by
  apply certify (n := 25) ps25 qs25 1 11 rfl rfl (by decide) rfl (by decide)
  rw [gap25.down,upper25.down,lower25.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps26 : List ℕ := [16, 14, 24, 21, 23, 11, 15, 22, 0, 17, 25, 13, 3, 18, 12, 1, 2, 19, 8, 10, 9, 7, 20, 4, 6, 5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs26 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap26 : PLift (gapTotal 26 qs26 = 36) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper26 : PLift (weightTotal (gaps 26 qs26) 1 11 = 94) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower26 : PLift (pop 11 (rowsMask (coords 26 ps26) 0) = 181) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board26 : ∃ τ : Equiv.Perm (Fin 26), ∀ σ : Equiv.Perm (Fin 26),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 26 σ < numD 26 τ := by
  apply certify (n := 26) ps26 qs26 1 11 rfl rfl (by decide) rfl (by decide)
  rw [gap26.down,upper26.down,lower26.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps27 : List ℕ := [11, 9, 19, 22, 10, 20, 23, 16, 21, 14, 7, 17, 24, 26, 18, 8, 4, 0, 3, 2, 25, 6, 15, 1, 12, 13, 5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs27 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap27 : PLift (gapTotal 27 qs27 = 42) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper27 : PLift (weightTotal (gaps 27 qs27) 1 11 = 94) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower27 : PLift (pop 11 (rowsMask (coords 27 ps27) 0) = 192) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board27 : ∃ τ : Equiv.Perm (Fin 27), ∀ σ : Equiv.Perm (Fin 27),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 27 σ < numD 27 τ := by
  apply certify (n := 27) ps27 qs27 1 11 rfl rfl (by decide) rfl (by decide)
  rw [gap27.down,upper27.down,lower27.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps28 : List ℕ := [4, 20, 11, 17, 26, 24, 12, 9, 10, 5, 23, 19, 15, 8, 13, 6, 0, 16, 1, 22, 7, 25, 18, 3, 27, 2, 14, 21]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs28 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap28 : PLift (gapTotal 28 qs28 = 36) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper28 : PLift (weightTotal (gaps 28 qs28) 1 11 = 121) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower28 : PLift (pop 11 (rowsMask (coords 28 ps28) 0) = 207) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board28 : ∃ τ : Equiv.Perm (Fin 28), ∀ σ : Equiv.Perm (Fin 28),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 28 σ < numD 28 τ := by
  apply certify (n := 28) ps28 qs28 1 11 rfl rfl (by decide) rfl (by decide)
  rw [gap28.down,upper28.down,lower28.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps29 : List ℕ := [17, 10, 15, 22, 14, 25, 19, 18, 20, 4, 2, 27, 13, 23, 11, 26, 16, 12, 3, 7, 0, 5, 21, 8, 1, 28, 6, 9, 24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs29 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap29 : PLift (gapTotal 29 qs29 = 36) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper29 : PLift (weightTotal (gaps 29 qs29) 1 11 = 135) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower29 : PLift (pop 11 (rowsMask (coords 29 ps29) 0) = 219) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board29 : ∃ τ : Equiv.Perm (Fin 29), ∀ σ : Equiv.Perm (Fin 29),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 29 σ < numD 29 τ := by
  apply certify (n := 29) ps29 qs29 1 11 rfl rfl (by decide) rfl (by decide)
  rw [gap29.down,upper29.down,lower29.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps30 : List ℕ := [27, 22, 9, 21, 5, 24, 17, 26, 28, 16, 29, 6, 4, 1, 8, 7, 3, 15, 11, 13, 2, 19, 20, 14, 0, 12, 18, 25, 10, 23]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs30 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap30 : PLift (gapTotal 30 qs30 = 42) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper30 : PLift (weightTotal (gaps 30 qs30) 1 11 = 135) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower30 : PLift (pop 11 (rowsMask (coords 30 ps30) 0) = 234) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board30 : ∃ τ : Equiv.Perm (Fin 30), ∀ σ : Equiv.Perm (Fin 30),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 30 σ < numD 30 τ := by
  apply certify (n := 30) ps30 qs30 1 11 rfl rfl (by decide) rfl (by decide)
  rw [gap30.down,upper30.down,lower30.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps31 : List ℕ := [21, 28, 2, 1, 24, 6, 30, 13, 8, 26, 23, 22, 10, 29, 9, 7, 0, 20, 18, 3, 4, 15, 11, 27, 12, 25, 16, 19, 14, 17, 5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs31 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap31 : PLift (gapTotal 31 qs31 = 49) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper31 : PLift (weightTotal (gaps 31 qs31) 1 11 = 135) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower31 : PLift (pop 11 (rowsMask (coords 31 ps31) 0) = 246) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board31 : ∃ τ : Equiv.Perm (Fin 31), ∀ σ : Equiv.Perm (Fin 31),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 31 σ < numD 31 τ := by
  apply certify (n := 31) ps31 qs31 1 11 rfl rfl (by decide) rfl (by decide)
  rw [gap31.down,upper31.down,lower31.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps32 : List ℕ := [20, 27, 13, 9, 3, 24, 11, 22, 19, 21, 7, 29, 31, 6, 12, 14, 18, 1, 17, 4, 2, 16, 15, 5, 10, 8, 0, 23, 25, 30, 28, 26]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs32 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap32 : PLift (gapTotal 32 qs32 = 49) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper32 : PLift (weightTotal (gaps 32 qs32) 1 11 = 148) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower32 : PLift (pop 11 (rowsMask (coords 32 ps32) 0) = 262) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board32 : ∃ τ : Equiv.Perm (Fin 32), ∀ σ : Equiv.Perm (Fin 32),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 32 σ < numD 32 τ := by
  apply certify (n := 32) ps32 qs32 1 11 rfl rfl (by decide) rfl (by decide)
  rw [gap32.down,upper32.down,lower32.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps33 : List ℕ := [8, 12, 16, 30, 6, 25, 31, 27, 2, 13, 17, 32, 23, 15, 18, 19, 9, 1, 3, 11, 22, 14, 7, 20, 5, 4, 26, 0, 24, 21, 10, 28, 29]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs33 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap33 : PLift (gapTotal 33 qs33 = 49) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper33 : PLift (weightTotal (gaps 33 qs33) 1 12 = 165) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower33 : PLift (pop 12 (rowsMask (coords 33 ps33) 0) = 276) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board33 : ∃ τ : Equiv.Perm (Fin 33), ∀ σ : Equiv.Perm (Fin 33),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 33 σ < numD 33 τ := by
  apply certify (n := 33) ps33 qs33 1 12 rfl rfl (by decide) rfl (by decide)
  rw [gap33.down,upper33.down,lower33.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps34 : List ℕ := [20, 32, 9, 33, 18, 30, 4, 2, 7, 8, 12, 11, 1, 3, 0, 6, 26, 22, 5, 16, 23, 14, 21, 27, 10, 17, 13, 31, 24, 19, 28, 15, 25, 29]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs34 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap34 : PLift (gapTotal 34 qs34 = 56) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper34 : PLift (weightTotal (gaps 34 qs34) 1 12 = 165) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower34 : PLift (pop 12 (rowsMask (coords 34 ps34) 0) = 299) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board34 : ∃ τ : Equiv.Perm (Fin 34), ∀ σ : Equiv.Perm (Fin 34),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 34 σ < numD 34 τ := by
  apply certify (n := 34) ps34 qs34 1 12 rfl rfl (by decide) rfl (by decide)
  rw [gap34.down,upper34.down,lower34.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps35 : List ℕ := [3, 21, 17, 14, 9, 5, 11, 6, 13, 27, 22, 24, 2, 32, 8, 20, 15, 4, 23, 16, 18, 29, 30, 33, 34, 26, 7, 10, 0, 28, 19, 12, 31, 25, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs35 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap35 : PLift (gapTotal 35 qs35 = 56) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper35 : PLift (weightTotal (gaps 35 qs35) 1 12 = 183) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower35 : PLift (pop 12 (rowsMask (coords 35 ps35) 0) = 311) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board35 : ∃ τ : Equiv.Perm (Fin 35), ∀ σ : Equiv.Perm (Fin 35),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 35 σ < numD 35 τ := by
  apply certify (n := 35) ps35 qs35 1 12 rfl rfl (by decide) rfl (by decide)
  rw [gap35.down,upper35.down,lower35.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps36 : List ℕ := [31, 20, 34, 6, 25, 3, 16, 26, 35, 27, 23, 33, 21, 24, 18, 19, 0, 1, 17, 8, 7, 30, 4, 10, 12, 11, 9, 32, 29, 15, 22, 2, 5, 28, 13, 14]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs36 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap36 : PLift (gapTotal 36 qs36 = 72) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper36 : PLift (weightTotal (gaps 36 qs36) 1 12 = 165) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower36 : PLift (pop 12 (rowsMask (coords 36 ps36) 0) = 328) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board36 : ∃ τ : Equiv.Perm (Fin 36), ∀ σ : Equiv.Perm (Fin 36),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 36 σ < numD 36 τ := by
  apply certify (n := 36) ps36 qs36 1 12 rfl rfl (by decide) rfl (by decide)
  rw [gap36.down,upper36.down,lower36.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps37 : List ℕ := [23, 4, 7, 32, 20, 25, 9, 27, 31, 30, 2, 12, 5, 26, 16, 34, 22, 24, 33, 19, 35, 15, 36, 18, 17, 29, 6, 14, 28, 21, 0, 3, 10, 8, 1, 13, 11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs37 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap37 : PLift (gapTotal 37 qs37 = 56) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper37 : PLift (weightTotal (gaps 37 qs37) 1 12 = 218) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower37 : PLift (pop 12 (rowsMask (coords 37 ps37) 0) = 350) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board37 : ∃ τ : Equiv.Perm (Fin 37), ∀ σ : Equiv.Perm (Fin 37),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 37 σ < numD 37 τ := by
  apply certify (n := 37) ps37 qs37 1 12 rfl rfl (by decide) rfl (by decide)
  rw [gap37.down,upper37.down,lower37.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps38 : List ℕ := [5, 21, 35, 6, 27, 32, 36, 37, 24, 8, 34, 7, 20, 22, 2, 0, 10, 1, 14, 17, 26, 16, 13, 12, 3, 31, 25, 18, 11, 23, 33, 29, 28, 30, 15, 9, 19, 4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs38 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap38 : PLift (gapTotal 38 qs38 = 64) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper38 : PLift (weightTotal (gaps 38 qs38) 1 12 = 218) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower38 : PLift (pop 12 (rowsMask (coords 38 ps38) 0) = 361) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board38 : ∃ τ : Equiv.Perm (Fin 38), ∀ σ : Equiv.Perm (Fin 38),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 38 σ < numD 38 τ := by
  apply certify (n := 38) ps38 qs38 1 12 rfl rfl (by decide) rfl (by decide)
  rw [gap38.down,upper38.down,lower38.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps39 : List ℕ := [24, 14, 6, 16, 21, 26, 37, 36, 2, 19, 35, 34, 33, 5, 17, 38, 25, 22, 12, 32, 23, 9, 13, 27, 7, 18, 4, 8, 20, 0, 30, 28, 15, 3, 1, 10, 31, 11, 29]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs39 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap39 : PLift (gapTotal 39 qs39 = 72) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper39 : PLift (weightTotal (gaps 39 qs39) 1 12 = 218) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower39 : PLift (pop 12 (rowsMask (coords 39 ps39) 0) = 378) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board39 : ∃ τ : Equiv.Perm (Fin 39), ∀ σ : Equiv.Perm (Fin 39),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 39 σ < numD 39 τ := by
  apply certify (n := 39) ps39 qs39 1 12 rfl rfl (by decide) rfl (by decide)
  rw [gap39.down,upper39.down,lower39.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps40 : List ℕ := [8, 31, 34, 25, 12, 10, 14, 7, 17, 4, 30, 6, 15, 39, 22, 18, 19, 24, 20, 9, 5, 26, 28, 13, 33, 23, 16, 21, 2, 36, 32, 38, 11, 3, 29, 35, 0, 27, 1, 37]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs40 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap40 : PLift (gapTotal 40 qs40 = 72) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper40 : PLift (weightTotal (gaps 40 qs40) 1 12 = 234) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower40 : PLift (pop 12 (rowsMask (coords 40 ps40) 0) = 401) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board40 : ∃ τ : Equiv.Perm (Fin 40), ∀ σ : Equiv.Perm (Fin 40),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 40 σ < numD 40 τ := by
  apply certify (n := 40) ps40 qs40 1 12 rfl rfl (by decide) rfl (by decide)
  rw [gap40.down,upper40.down,lower40.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps41 : List ℕ := [19, 40, 28, 39, 32, 25, 37, 35, 5, 22, 31, 14, 38, 34, 36, 27, 29, 0, 18, 15, 33, 8, 17, 16, 1, 21, 4, 10, 23, 12, 3, 6, 9, 24, 2, 20, 7, 11, 26, 30, 13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs41 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap41 : PLift (gapTotal 41 qs41 = 81) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper41 : PLift (weightTotal (gaps 41 qs41) 1 12 = 234) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower41 : PLift (pop 12 (rowsMask (coords 41 ps41) 0) = 420) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board41 : ∃ τ : Equiv.Perm (Fin 41), ∀ σ : Equiv.Perm (Fin 41),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 41 σ < numD 41 τ := by
  apply certify (n := 41) ps41 qs41 1 12 rfl rfl (by decide) rfl (by decide)
  rw [gap41.down,upper41.down,lower41.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps42 : List ℕ := [17, 40, 38, 6, 16, 24, 35, 12, 29, 31, 13, 19, 27, 20, 3, 26, 18, 39, 41, 14, 1, 34, 30, 28, 2, 21, 0, 5, 4, 23, 37, 8, 15, 9, 10, 22, 11, 25, 36, 32, 7, 33]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs42 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap42 : PLift (gapTotal 42 qs42 = 81) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper42 : PLift (weightTotal (gaps 42 qs42) 1 12 = 254) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower42 : PLift (pop 12 (rowsMask (coords 42 ps42) 0) = 439) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board42 : ∃ τ : Equiv.Perm (Fin 42), ∀ σ : Equiv.Perm (Fin 42),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 42 σ < numD 42 τ := by
  apply certify (n := 42) ps42 qs42 1 12 rfl rfl (by decide) rfl (by decide)
  rw [gap42.down,upper42.down,lower42.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps43 : List ℕ := [35, 40, 32, 30, 1, 36, 17, 34, 20, 42, 25, 39, 23, 29, 33, 12, 27, 19, 3, 18, 7, 15, 0, 41, 28, 11, 14, 16, 31, 2, 21, 26, 5, 8, 9, 38, 4, 24, 37, 6, 22, 13, 10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs43 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap43 : PLift (gapTotal 43 qs43 = 91) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper43 : PLift (weightTotal (gaps 43 qs43) 1 12 = 254) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower43 : PLift (pop 12 (rowsMask (coords 43 ps43) 0) = 463) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board43 : ∃ τ : Equiv.Perm (Fin 43), ∀ σ : Equiv.Perm (Fin 43),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 43 σ < numD 43 τ := by
  apply certify (n := 43) ps43 qs43 1 12 rfl rfl (by decide) rfl (by decide)
  rw [gap43.down,upper43.down,lower43.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps44 : List ℕ := [23, 28, 9, 6, 32, 20, 12, 8, 19, 14, 25, 7, 0, 24, 13, 18, 2, 16, 34, 15, 27, 11, 3, 35, 36, 33, 40, 21, 42, 22, 37, 4, 10, 26, 17, 31, 29, 38, 41, 39, 43, 30, 5, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs44 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap44 : PLift (gapTotal 44 qs44 = 90) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper44 : PLift (weightTotal (gaps 44 qs44) 1 12 = 275) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower44 : PLift (pop 12 (rowsMask (coords 44 ps44) 0) = 479) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board44 : ∃ τ : Equiv.Perm (Fin 44), ∀ σ : Equiv.Perm (Fin 44),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 44 σ < numD 44 τ := by
  apply certify (n := 44) ps44 qs44 1 12 rfl rfl (by decide) rfl (by decide)
  rw [gap44.down,upper44.down,lower44.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps45 : List ℕ := [38, 29, 17, 44, 37, 43, 40, 30, 11, 27, 28, 14, 33, 26, 36, 22, 9, 18, 4, 23, 5, 3, 16, 25, 41, 24, 19, 20, 0, 42, 21, 35, 34, 12, 1, 8, 7, 15, 13, 39, 31, 32, 6, 2, 10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs45 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap45 : PLift (gapTotal 45 qs45 = 90) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper45 : PLift (weightTotal (gaps 45 qs45) 1 12 = 296) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower45 : PLift (pop 12 (rowsMask (coords 45 ps45) 0) = 495) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board45 : ∃ τ : Equiv.Perm (Fin 45), ∀ σ : Equiv.Perm (Fin 45),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 45 σ < numD 45 τ := by
  apply certify (n := 45) ps45 qs45 1 12 rfl rfl (by decide) rfl (by decide)
  rw [gap45.down,upper45.down,lower45.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps46 : List ℕ := [35, 25, 43, 19, 45, 37, 36, 2, 39, 42, 29, 30, 38, 16, 15, 0, 7, 28, 13, 11, 10, 27, 23, 14, 31, 34, 21, 1, 9, 12, 33, 17, 5, 32, 4, 6, 24, 22, 20, 3, 41, 8, 18, 44, 40, 26]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs46 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap46 : PLift (gapTotal 46 qs46 = 100) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper46 : PLift (weightTotal (gaps 46 qs46) 1 12 = 296) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower46 : PLift (pop 12 (rowsMask (coords 46 ps46) 0) = 528) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board46 : ∃ τ : Equiv.Perm (Fin 46), ∀ σ : Equiv.Perm (Fin 46),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 46 σ < numD 46 τ := by
  apply certify (n := 46) ps46 qs46 1 12 rfl rfl (by decide) rfl (by decide)
  rw [gap46.down,upper46.down,lower46.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps47 : List ℕ := [41, 40, 39, 17, 36, 25, 29, 4, 2, 26, 34, 33, 6, 35, 20, 5, 32, 22, 15, 7, 9, 12, 16, 18, 21, 3, 23, 8, 11, 44, 45, 14, 27, 19, 1, 46, 42, 43, 13, 31, 0, 37, 24, 38, 10, 28, 30]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs47 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap47 : PLift (gapTotal 47 qs47 = 100) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper47 : PLift (weightTotal (gaps 47 qs47) 1 13 = 317) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower47 : PLift (pop 13 (rowsMask (coords 47 ps47) 0) = 542) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board47 : ∃ τ : Equiv.Perm (Fin 47), ∀ σ : Equiv.Perm (Fin 47),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 47 σ < numD 47 τ := by
  apply certify (n := 47) ps47 qs47 1 13 rfl rfl (by decide) rfl (by decide)
  rw [gap47.down,upper47.down,lower47.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps48 : List ℕ := [4, 22, 9, 14, 17, 16, 44, 1, 7, 18, 23, 34, 21, 35, 5, 0, 2, 46, 24, 11, 10, 29, 15, 36, 20, 47, 39, 28, 27, 3, 31, 13, 43, 33, 37, 45, 19, 38, 40, 25, 26, 42, 8, 12, 41, 6, 30, 32]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs48 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap48 : PLift (gapTotal 48 qs48 = 90) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper48 : PLift (weightTotal (gaps 48 qs48) 1 13 = 361) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower48 : PLift (pop 13 (rowsMask (coords 48 ps48) 0) = 566) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board48 : ∃ τ : Equiv.Perm (Fin 48), ∀ σ : Equiv.Perm (Fin 48),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 48 σ < numD 48 τ := by
  apply certify (n := 48) ps48 qs48 1 13 rfl rfl (by decide) rfl (by decide)
  rw [gap48.down,upper48.down,lower48.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps49 : List ℕ := [21, 40, 31, 8, 14, 25, 12, 1, 9, 44, 11, 17, 15, 45, 43, 4, 16, 0, 3, 42, 23, 2, 19, 24, 5, 10, 30, 33, 7, 18, 26, 32, 47, 29, 6, 39, 37, 46, 38, 27, 13, 20, 22, 34, 28, 35, 36, 48, 41]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs49 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap49 : PLift (gapTotal 49 qs49 = 100) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper49 : PLift (weightTotal (gaps 49 qs49) 1 13 = 361) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower49 : PLift (pop 13 (rowsMask (coords 49 ps49) 0) = 580) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board49 : ∃ τ : Equiv.Perm (Fin 49), ∀ σ : Equiv.Perm (Fin 49),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 49 σ < numD 49 τ := by
  apply certify (n := 49) ps49 qs49 1 13 rfl rfl (by decide) rfl (by decide)
  rw [gap49.down,upper49.down,lower49.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps50 : List ℕ := [32, 27, 9, 6, 15, 16, 5, 10, 19, 8, 25, 14, 26, 13, 3, 7, 0, 1, 38, 24, 41, 40, 45, 31, 18, 12, 36, 35, 23, 20, 44, 42, 48, 30, 43, 2, 33, 17, 49, 47, 21, 39, 34, 4, 37, 46, 11, 29, 28, 22]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs50 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap50 : PLift (gapTotal 50 qs50 = 100) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper50 : PLift (weightTotal (gaps 50 qs50) 1 13 = 382) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower50 : PLift (pop 13 (rowsMask (coords 50 ps50) 0) = 609) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board50 : ∃ τ : Equiv.Perm (Fin 50), ∀ σ : Equiv.Perm (Fin 50),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 50 σ < numD 50 τ := by
  apply certify (n := 50) ps50 qs50 1 13 rfl rfl (by decide) rfl (by decide)
  rw [gap50.down,upper50.down,lower50.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps51 : List ℕ := [50, 40, 4, 8, 37, 39, 0, 27, 2, 17, 26, 1, 15, 35, 32, 44, 47, 13, 9, 36, 7, 43, 48, 14, 28, 21, 46, 49, 25, 23, 45, 18, 22, 20, 30, 24, 42, 38, 33, 29, 12, 5, 6, 11, 10, 3, 31, 16, 41, 19, 34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs51 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap51 : PLift (gapTotal 51 qs51 = 111) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper51 : PLift (weightTotal (gaps 51 qs51) 1 13 = 382) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower51 : PLift (pop 13 (rowsMask (coords 51 ps51) 0) = 628) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board51 : ∃ τ : Equiv.Perm (Fin 51), ∀ σ : Equiv.Perm (Fin 51),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 51 σ < numD 51 τ := by
  apply certify (n := 51) ps51 qs51 1 13 rfl rfl (by decide) rfl (by decide)
  rw [gap51.down,upper51.down,lower51.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps52 : List ℕ := [12, 10, 9, 32, 16, 50, 29, 13, 1, 8, 51, 33, 0, 17, 5, 31, 11, 24, 21, 15, 27, 19, 26, 40, 18, 49, 34, 14, 4, 2, 44, 30, 43, 46, 22, 25, 28, 42, 7, 35, 39, 3, 41, 48, 37, 20, 36, 23, 38, 47, 6, 45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs52 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap52 : PLift (gapTotal 52 qs52 = 121) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper52 : PLift (weightTotal (gaps 52 qs52) 1 13 = 382) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower52 : PLift (pop 13 (rowsMask (coords 52 ps52) 0) = 656) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board52 : ∃ τ : Equiv.Perm (Fin 52), ∀ σ : Equiv.Perm (Fin 52),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 52 σ < numD 52 τ := by
  apply certify (n := 52) ps52 qs52 1 13 rfl rfl (by decide) rfl (by decide)
  rw [gap52.down,upper52.down,lower52.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps53 : List ℕ := [7, 28, 12, 39, 44, 51, 31, 52, 2, 47, 10, 0, 32, 40, 17, 34, 14, 4, 1, 42, 9, 11, 15, 18, 29, 27, 13, 25, 37, 30, 3, 5, 20, 48, 23, 45, 43, 16, 49, 50, 6, 36, 24, 26, 21, 8, 38, 35, 41, 19, 22, 33, 46]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs53 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap53 : PLift (gapTotal 53 qs53 = 121) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper53 : PLift (weightTotal (gaps 53 qs53) 1 13 = 409) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower53 : PLift (pop 13 (rowsMask (coords 53 ps53) 0) = 679) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board53 : ∃ τ : Equiv.Perm (Fin 53), ∀ σ : Equiv.Perm (Fin 53),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 53 σ < numD 53 τ := by
  apply certify (n := 53) ps53 qs53 1 13 rfl rfl (by decide) rfl (by decide)
  rw [gap53.down,upper53.down,lower53.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps54 : List ℕ := [53, 21, 3, 45, 7, 36, 28, 17, 32, 1, 50, 11, 14, 8, 2, 19, 37, 25, 5, 20, 24, 39, 44, 15, 33, 34, 0, 13, 4, 35, 10, 6, 31, 27, 29, 12, 18, 48, 40, 38, 30, 49, 26, 51, 9, 46, 22, 16, 41, 47, 42, 52, 43, 23]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs54 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap54 : PLift (gapTotal 54 qs54 = 132) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper54 : PLift (weightTotal (gaps 54 qs54) 1 13 = 409) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower54 : PLift (pop 13 (rowsMask (coords 54 ps54) 0) = 704) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board54 : ∃ τ : Equiv.Perm (Fin 54), ∀ σ : Equiv.Perm (Fin 54),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 54 σ < numD 54 τ := by
  apply certify (n := 54) ps54 qs54 1 13 rfl rfl (by decide) rfl (by decide)
  rw [gap54.down,upper54.down,lower54.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps55 : List ℕ := [18, 5, 37, 8, 16, 23, 20, 29, 32, 22, 26, 50, 30, 6, 31, 48, 45, 0, 52, 38, 9, 39, 49, 21, 12, 34, 27, 35, 15, 19, 24, 28, 51, 13, 54, 42, 7, 53, 25, 40, 1, 33, 36, 11, 10, 3, 47, 44, 41, 46, 2, 14, 4, 43, 17]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs55 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap55 : PLift (gapTotal 55 qs55 = 132) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper55 : PLift (weightTotal (gaps 55 qs55) 1 13 = 434) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower55 : PLift (pop 13 (rowsMask (coords 55 ps55) 0) = 721) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board55 : ∃ τ : Equiv.Perm (Fin 55), ∀ σ : Equiv.Perm (Fin 55),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 55 σ < numD 55 τ := by
  apply certify (n := 55) ps55 qs55 1 13 rfl rfl (by decide) rfl (by decide)
  rw [gap55.down,upper55.down,lower55.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps56 : List ℕ := [53, 34, 9, 49, 22, 46, 21, 13, 52, 54, 47, 39, 40, 6, 38, 51, 0, 1, 18, 45, 16, 30, 48, 36, 5, 50, 8, 37, 17, 26, 20, 14, 28, 12, 33, 44, 42, 27, 2, 15, 25, 55, 41, 29, 31, 7, 32, 19, 4, 11, 24, 3, 23, 43, 10, 35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs56 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap56 : PLift (gapTotal 56 qs56 = 132) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper56 : PLift (weightTotal (gaps 56 qs56) 1 13 = 460) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower56 : PLift (pop 13 (rowsMask (coords 56 ps56) 0) = 745) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board56 : ∃ τ : Equiv.Perm (Fin 56), ∀ σ : Equiv.Perm (Fin 56),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 56 σ < numD 56 τ := by
  apply certify (n := 56) ps56 qs56 1 13 rfl rfl (by decide) rfl (by decide)
  rw [gap56.down,upper56.down,lower56.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps57 : List ℕ := [21, 13, 20, 8, 28, 51, 22, 10, 24, 55, 7, 19, 9, 27, 12, 14, 33, 0, 54, 56, 30, 39, 49, 35, 16, 6, 29, 38, 31, 11, 45, 17, 18, 4, 1, 42, 2, 41, 37, 3, 32, 15, 46, 52, 43, 40, 50, 36, 26, 44, 47, 25, 34, 5, 48, 23, 53]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs57 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap57 : PLift (gapTotal 57 qs57 = 132) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper57 : PLift (weightTotal (gaps 57 qs57) 1 13 = 484) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower57 : PLift (pop 13 (rowsMask (coords 57 ps57) 0) = 772) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board57 : ∃ τ : Equiv.Perm (Fin 57), ∀ σ : Equiv.Perm (Fin 57),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 57 σ < numD 57 τ := by
  apply certify (n := 57) ps57 qs57 1 13 rfl rfl (by decide) rfl (by decide)
  rw [gap57.down,upper57.down,lower57.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps58 : List ℕ := [19, 24, 7, 6, 17, 4, 2, 5, 15, 38, 42, 22, 35, 29, 3, 9, 40, 56, 30, 11, 33, 12, 32, 21, 8, 16, 41, 14, 20, 37, 28, 26, 48, 52, 54, 46, 10, 36, 51, 53, 43, 18, 23, 55, 34, 44, 25, 39, 27, 47, 57, 50, 31, 0, 49, 45, 13, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs58 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap58 : PLift (gapTotal 58 qs58 = 132) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper58 : PLift (weightTotal (gaps 58 qs58) 1 13 = 512) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower58 : PLift (pop 13 (rowsMask (coords 58 ps58) 0) = 807) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board58 : ∃ τ : Equiv.Perm (Fin 58), ∀ σ : Equiv.Perm (Fin 58),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 58 σ < numD 58 τ := by
  apply certify (n := 58) ps58 qs58 1 13 rfl rfl (by decide) rfl (by decide)
  rw [gap58.down,upper58.down,lower58.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps59 : List ℕ := [27, 40, 44, 8, 10, 38, 17, 23, 24, 25, 52, 4, 1, 14, 30, 16, 7, 34, 49, 31, 2, 56, 39, 18, 29, 36, 28, 15, 54, 9, 48, 22, 12, 13, 33, 26, 43, 21, 32, 57, 19, 35, 20, 41, 45, 53, 58, 3, 47, 42, 11, 51, 55, 6, 0, 50, 46, 37, 5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs59 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap59 : PLift (gapTotal 59 qs59 = 144) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper59 : PLift (weightTotal (gaps 59 qs59) 1 13 = 512) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower59 : PLift (pop 13 (rowsMask (coords 59 ps59) 0) = 826) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board59 : ∃ τ : Equiv.Perm (Fin 59), ∀ σ : Equiv.Perm (Fin 59),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 59 σ < numD 59 τ := by
  apply certify (n := 59) ps59 qs59 1 13 rfl rfl (by decide) rfl (by decide)
  rw [gap59.down,upper59.down,lower59.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps60 : List ℕ := [18, 51, 19, 8, 20, 56, 36, 11, 39, 58, 15, 3, 34, 14, 29, 7, 12, 1, 45, 17, 49, 41, 30, 38, 24, 9, 10, 4, 27, 42, 43, 22, 50, 26, 23, 16, 25, 35, 13, 59, 40, 33, 52, 0, 44, 46, 53, 32, 37, 47, 55, 57, 21, 5, 28, 31, 6, 2, 54, 48]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs60 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap60 : PLift (gapTotal 60 qs60 = 156) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper60 : PLift (weightTotal (gaps 60 qs60) 1 13 = 512) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower60 : PLift (pop 13 (rowsMask (coords 60 ps60) 0) = 857) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board60 : ∃ τ : Equiv.Perm (Fin 60), ∀ σ : Equiv.Perm (Fin 60),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 60 σ < numD 60 τ := by
  apply certify (n := 60) ps60 qs60 1 13 rfl rfl (by decide) rfl (by decide)
  rw [gap60.down,upper60.down,lower60.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps61 : List ℕ := [50, 54, 2, 39, 59, 51, 41, 60, 42, 55, 14, 32, 37, 23, 56, 44, 34, 53, 3, 26, 40, 43, 17, 15, 25, 27, 19, 0, 36, 38, 45, 49, 52, 9, 7, 8, 21, 31, 46, 47, 12, 5, 18, 11, 10, 35, 30, 57, 16, 13, 20, 28, 4, 6, 58, 22, 33, 24, 48, 29, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs61 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap61 : PLift (gapTotal 61 qs61 = 169) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper61 : PLift (weightTotal (gaps 61 qs61) 1 13 = 512) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower61 : PLift (pop 13 (rowsMask (coords 61 ps61) 0) = 885) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board61 : ∃ τ : Equiv.Perm (Fin 61), ∀ σ : Equiv.Perm (Fin 61),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 61 σ < numD 61 τ := by
  apply certify (n := 61) ps61 qs61 1 13 rfl rfl (by decide) rfl (by decide)
  rw [gap61.down,upper61.down,lower61.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps62 : List ℕ := [48, 22, 41, 60, 14, 39, 35, 10, 33, 9, 58, 47, 36, 32, 24, 17, 0, 1, 5, 40, 26, 18, 7, 19, 28, 11, 23, 3, 13, 20, 16, 46, 6, 4, 27, 37, 49, 43, 61, 56, 44, 21, 42, 29, 38, 54, 31, 12, 45, 30, 52, 25, 50, 2, 8, 55, 57, 51, 53, 59, 34, 15]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs62 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap62 : PLift (gapTotal 62 qs62 = 169) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper62 : PLift (weightTotal (gaps 62 qs62) 1 13 = 539) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower62 : PLift (pop 13 (rowsMask (coords 62 ps62) 0) = 905) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board62 : ∃ τ : Equiv.Perm (Fin 62), ∀ σ : Equiv.Perm (Fin 62),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 62 σ < numD 62 τ := by
  apply certify (n := 62) ps62 qs62 1 13 rfl rfl (by decide) rfl (by decide)
  rw [gap62.down,upper62.down,lower62.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps63 : List ℕ := [47, 40, 35, 36, 38, 57, 61, 54, 59, 53, 58, 41, 39, 28, 49, 50, 46, 0, 3, 60, 9, 43, 33, 32, 7, 34, 55, 15, 56, 23, 37, 18, 27, 14, 1, 29, 25, 20, 45, 21, 5, 51, 11, 19, 2, 31, 22, 42, 4, 48, 30, 62, 8, 6, 17, 12, 24, 16, 13, 10, 26, 44, 52]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs63 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap63 : PLift (gapTotal 63 qs63 = 156) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper63 : PLift (weightTotal (gaps 63 qs63) 1 13 = 598) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower63 : PLift (pop 13 (rowsMask (coords 63 ps63) 0) = 951) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board63 : ∃ τ : Equiv.Perm (Fin 63), ∀ σ : Equiv.Perm (Fin 63),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 63 σ < numD 63 τ := by
  apply certify (n := 63) ps63 qs63 1 13 rfl rfl (by decide) rfl (by decide)
  rw [gap63.down,upper63.down,lower63.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps64 : List ℕ := [63, 49, 26, 6, 20, 1, 14, 54, 27, 23, 11, 7, 22, 53, 3, 25, 28, 15, 30, 31, 62, 18, 0, 12, 60, 9, 5, 2, 4, 37, 42, 57, 47, 41, 56, 32, 8, 38, 36, 40, 16, 21, 19, 34, 44, 52, 17, 43, 35, 46, 51, 50, 29, 24, 61, 59, 48, 39, 33, 45, 58, 55, 13, 10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs64 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap64 : PLift (gapTotal 64 qs64 = 169) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper64 : PLift (weightTotal (gaps 64 qs64) 1 13 = 598) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower64 : PLift (pop 13 (rowsMask (coords 64 ps64) 0) = 967) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board64 : ∃ τ : Equiv.Perm (Fin 64), ∀ σ : Equiv.Perm (Fin 64),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 64 σ < numD 64 τ := by
  apply certify (n := 64) ps64 qs64 1 13 rfl rfl (by decide) rfl (by decide)
  rw [gap64.down,upper64.down,lower64.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps65 : List ℕ := [42, 44, 55, 8, 61, 49, 51, 27, 60, 46, 14, 52, 64, 34, 47, 16, 11, 45, 39, 56, 30, 62, 54, 53, 57, 58, 9, 18, 25, 38, 35, 63, 26, 40, 29, 48, 3, 32, 50, 59, 23, 5, 15, 7, 10, 31, 24, 17, 41, 13, 0, 12, 21, 6, 4, 22, 36, 19, 2, 1, 20, 28, 43, 37, 33]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs65 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap65 : PLift (gapTotal 65 qs65 = 182) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper65 : PLift (weightTotal (gaps 65 qs65) 1 14 = 598) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower65 : PLift (pop 14 (rowsMask (coords 65 ps65) 0) = 988) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board65 : ∃ τ : Equiv.Perm (Fin 65), ∀ σ : Equiv.Perm (Fin 65),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 65 σ < numD 65 τ := by
  apply certify (n := 65) ps65 qs65 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap65.down,upper65.down,lower65.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps66 : List ℕ := [63, 9, 8, 6, 13, 60, 24, 56, 29, 4, 0, 7, 20, 34, 3, 23, 17, 22, 5, 45, 11, 19, 48, 10, 21, 54, 14, 41, 28, 35, 44, 57, 27, 33, 64, 47, 39, 61, 18, 26, 43, 65, 62, 12, 49, 52, 55, 15, 32, 25, 42, 16, 58, 50, 36, 40, 51, 2, 31, 30, 46, 38, 53, 59, 37, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs66 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap66 : PLift (gapTotal 66 qs66 = 182) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper66 : PLift (weightTotal (gaps 66 qs66) 1 14 = 627) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower66 : PLift (pop 14 (rowsMask (coords 66 ps66) 0) = 1024) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board66 : ∃ τ : Equiv.Perm (Fin 66), ∀ σ : Equiv.Perm (Fin 66),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 66 σ < numD 66 τ := by
  apply certify (n := 66) ps66 qs66 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap66.down,upper66.down,lower66.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps67 : List ℕ := [60, 40, 23, 54, 26, 36, 61, 55, 57, 45, 41, 47, 30, 34, 64, 59, 62, 6, 44, 22, 56, 0, 8, 38, 63, 51, 53, 31, 48, 12, 24, 39, 3, 7, 5, 25, 17, 33, 46, 18, 37, 15, 43, 35, 29, 4, 27, 14, 19, 65, 42, 21, 50, 1, 16, 32, 49, 11, 2, 20, 58, 66, 52, 9, 10, 13, 28]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs67 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap67 : PLift (gapTotal 67 qs67 = 196) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper67 : PLift (weightTotal (gaps 67 qs67) 1 14 = 627) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower67 : PLift (pop 14 (rowsMask (coords 67 ps67) 0) = 1050) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board67 : ∃ τ : Equiv.Perm (Fin 67), ∀ σ : Equiv.Perm (Fin 67),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 67 σ < numD 67 τ := by
  apply certify (n := 67) ps67 qs67 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap67.down,upper67.down,lower67.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps68 : List ℕ := [44, 22, 9, 60, 17, 7, 28, 33, 21, 54, 26, 6, 16, 43, 36, 62, 40, 65, 5, 48, 56, 23, 32, 8, 49, 4, 39, 50, 13, 67, 18, 1, 0, 30, 55, 20, 58, 15, 45, 31, 25, 52, 41, 19, 64, 46, 14, 12, 34, 63, 66, 61, 2, 42, 37, 38, 11, 29, 47, 51, 53, 35, 24, 57, 10, 3, 27, 59]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs68 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap68 : PLift (gapTotal 68 qs68 = 196) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper68 : PLift (weightTotal (gaps 68 qs68) 1 14 = 654) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower68 : PLift (pop 14 (rowsMask (coords 68 ps68) 0) = 1068) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board68 : ∃ τ : Equiv.Perm (Fin 68), ∀ σ : Equiv.Perm (Fin 68),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 68 σ < numD 68 τ := by
  apply certify (n := 68) ps68 qs68 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap68.down,upper68.down,lower68.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps69 : List ℕ := [30, 40, 52, 12, 14, 36, 61, 27, 5, 34, 15, 50, 32, 17, 18, 19, 43, 11, 3, 25, 37, 31, 7, 60, 10, 29, 22, 35, 62, 20, 65, 28, 16, 4, 39, 24, 26, 38, 56, 59, 68, 53, 0, 8, 57, 49, 55, 44, 41, 54, 45, 21, 33, 6, 46, 42, 51, 67, 2, 1, 58, 48, 66, 9, 63, 13, 47, 64, 23]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs69 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap69 : PLift (gapTotal 69 qs69 = 196) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper69 : PLift (weightTotal (gaps 69 qs69) 1 14 = 689) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower69 : PLift (pop 14 (rowsMask (coords 69 ps69) 0) = 1108) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board69 : ∃ τ : Equiv.Perm (Fin 69), ∀ σ : Equiv.Perm (Fin 69),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 69 σ < numD 69 τ := by
  apply certify (n := 69) ps69 qs69 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap69.down,upper69.down,lower69.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps70 : List ℕ := [40, 22, 9, 36, 38, 66, 15, 26, 21, 17, 25, 7, 29, 16, 5, 56, 0, 2, 3, 11, 44, 50, 14, 34, 20, 12, 58, 51, 4, 67, 42, 68, 31, 8, 18, 49, 33, 28, 60, 41, 24, 32, 61, 30, 39, 52, 37, 55, 64, 54, 63, 46, 65, 35, 19, 47, 13, 48, 27, 53, 6, 45, 62, 69, 10, 1, 59, 23, 43, 57]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs70 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap70 : PLift (gapTotal 70 qs70 = 196) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper70 : PLift (weightTotal (gaps 70 qs70) 1 14 = 719) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower70 : PLift (pop 14 (rowsMask (coords 70 ps70) 0) = 1145) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board70 : ∃ τ : Equiv.Perm (Fin 70), ∀ σ : Equiv.Perm (Fin 70),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 70 σ < numD 70 τ := by
  apply certify (n := 70) ps70 qs70 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap70.down,upper70.down,lower70.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps71 : List ℕ := [21, 30, 49, 34, 14, 40, 44, 27, 7, 55, 25, 70, 32, 6, 56, 51, 54, 0, 52, 42, 53, 39, 31, 18, 16, 24, 4, 1, 48, 12, 19, 38, 66, 45, 26, 35, 22, 28, 43, 33, 17, 5, 10, 11, 47, 46, 65, 9, 23, 20, 15, 69, 50, 62, 64, 37, 36, 3, 2, 29, 58, 60, 8, 61, 63, 13, 57, 59, 41, 67, 68]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs71 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap71 : PLift (gapTotal 71 qs71 = 211) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper71 : PLift (weightTotal (gaps 71 qs71) 1 14 = 719) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower71 : PLift (pop 14 (rowsMask (coords 71 ps71) 0) = 1168) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board71 : ∃ τ : Equiv.Perm (Fin 71), ∀ σ : Equiv.Perm (Fin 71),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 71 σ < numD 71 τ := by
  apply certify (n := 71) ps71 qs71 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap71.down,upper71.down,lower71.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps72 : List ℕ := [38, 5, 4, 53, 28, 54, 49, 57, 55, 6, 66, 46, 58, 13, 3, 52, 0, 41, 50, 11, 62, 61, 47, 59, 19, 24, 44, 16, 42, 67, 60, 40, 39, 63, 10, 30, 32, 51, 33, 43, 26, 18, 71, 27, 34, 69, 1, 12, 64, 48, 70, 68, 65, 29, 20, 45, 21, 35, 22, 9, 25, 2, 8, 56, 37, 7, 23, 17, 15, 36, 31, 14]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs72 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap72 : PLift (gapTotal 72 qs72 = 225) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper72 : PLift (weightTotal (gaps 72 qs72) 1 14 = 719) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower72 : PLift (pop 14 (rowsMask (coords 72 ps72) 0) = 1204) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board72 : ∃ τ : Equiv.Perm (Fin 72), ∀ σ : Equiv.Perm (Fin 72),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 72 σ < numD 72 τ := by
  apply certify (n := 72) ps72 qs72 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap72.down,upper72.down,lower72.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps73 : List ℕ := [66, 13, 47, 64, 67, 63, 50, 70, 60, 58, 53, 45, 61, 30, 56, 68, 35, 0, 6, 37, 48, 39, 55, 21, 38, 42, 22, 51, 54, 27, 20, 28, 4, 44, 62, 49, 7, 8, 31, 36, 9, 16, 59, 40, 57, 19, 32, 33, 12, 65, 11, 69, 71, 3, 17, 18, 41, 5, 2, 1, 72, 10, 24, 15, 29, 43, 34, 26, 23, 25, 52, 14, 46]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs73 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap73 : PLift (gapTotal 73 qs73 = 225) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper73 : PLift (weightTotal (gaps 73 qs73) 1 14 = 753) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower73 : PLift (pop 14 (rowsMask (coords 73 ps73) 0) = 1236) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board73 : ∃ τ : Equiv.Perm (Fin 73), ∀ σ : Equiv.Perm (Fin 73),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 73 σ < numD 73 τ := by
  apply certify (n := 73) ps73 qs73 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap73.down,upper73.down,lower73.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps74 : List ℕ := [63, 21, 32, 23, 16, 25, 64, 28, 26, 69, 11, 29, 55, 34, 3, 18, 60, 4, 5, 66, 27, 22, 15, 46, 44, 47, 14, 9, 30, 40, 67, 17, 68, 10, 48, 20, 39, 33, 49, 52, 57, 65, 7, 19, 37, 24, 13, 35, 12, 61, 1, 50, 41, 2, 36, 43, 72, 6, 0, 42, 70, 38, 62, 58, 73, 53, 54, 59, 71, 56, 45, 8, 51, 31]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs74 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap74 : PLift (gapTotal 74 qs74 = 225) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper74 : PLift (weightTotal (gaps 74 qs74) 1 14 = 784) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower74 : PLift (pop 14 (rowsMask (coords 74 ps74) 0) = 1268) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board74 : ∃ τ : Equiv.Perm (Fin 74), ∀ σ : Equiv.Perm (Fin 74),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 74 σ < numD 74 τ := by
  apply certify (n := 74) ps74 qs74 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap74.down,upper74.down,lower74.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps75 : List ℕ := [53, 22, 56, 41, 52, 51, 73, 44, 60, 55, 69, 32, 30, 35, 49, 43, 4, 62, 26, 28, 54, 38, 50, 70, 34, 24, 12, 15, 37, 27, 14, 45, 42, 46, 48, 29, 7, 47, 10, 59, 57, 68, 21, 18, 65, 17, 63, 72, 71, 33, 0, 40, 66, 6, 11, 8, 74, 39, 16, 19, 58, 5, 13, 9, 64, 31, 36, 3, 23, 25, 67, 1, 2, 61, 20]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs75 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap75 : PLift (gapTotal 75 qs75 = 225) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper75 : PLift (weightTotal (gaps 75 qs75) 1 14 = 816) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower75 : PLift (pop 14 (rowsMask (coords 75 ps75) 0) = 1293) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board75 : ∃ τ : Equiv.Perm (Fin 75), ∀ σ : Equiv.Perm (Fin 75),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 75 σ < numD 75 τ := by
  apply certify (n := 75) ps75 qs75 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap75.down,upper75.down,lower75.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps76 : List ℕ := [13, 41, 52, 50, 55, 21, 23, 31, 6, 5, 32, 7, 35, 57, 17, 34, 11, 38, 25, 14, 49, 51, 33, 37, 10, 61, 73, 28, 69, 26, 45, 0, 48, 53, 19, 22, 15, 1, 58, 18, 43, 20, 65, 59, 3, 46, 47, 60, 64, 40, 44, 68, 39, 12, 8, 24, 9, 2, 71, 30, 70, 62, 74, 56, 66, 29, 63, 72, 16, 54, 27, 42, 67, 4, 36, 75]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs76 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap76 : PLift (gapTotal 76 qs76 = 240) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper76 : PLift (weightTotal (gaps 76 qs76) 1 14 = 821) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower76 : PLift (pop 14 (rowsMask (coords 76 ps76) 0) = 1318) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board76 : ∃ τ : Equiv.Perm (Fin 76), ∀ σ : Equiv.Perm (Fin 76),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 76 σ < numD 76 τ := by
  apply certify (n := 76) ps76 qs76 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap76.down,upper76.down,lower76.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps77 : List ℕ := [66, 51, 74, 8, 3, 49, 58, 65, 5, 39, 67, 32, 62, 15, 56, 24, 13, 45, 60, 35, 54, 68, 47, 75, 52, 59, 23, 50, 37, 18, 40, 46, 17, 43, 19, 16, 7, 70, 26, 31, 42, 48, 34, 72, 10, 2, 25, 71, 41, 38, 0, 69, 11, 6, 33, 22, 53, 14, 12, 9, 27, 1, 55, 4, 63, 57, 76, 28, 36, 30, 73, 29, 21, 61, 20, 44, 64]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs77 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap77 : PLift (gapTotal 77 qs77 = 240) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper77 : PLift (weightTotal (gaps 77 qs77) 1 14 = 854) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower77 : PLift (pop 14 (rowsMask (coords 77 ps77) 0) = 1367) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board77 : ∃ τ : Equiv.Perm (Fin 77), ∀ σ : Equiv.Perm (Fin 77),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 77 σ < numD 77 τ := by
  apply certify (n := 77) ps77 qs77 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap77.down,upper77.down,lower77.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps78 : List ℕ := [61, 3, 9, 6, 55, 73, 29, 12, 21, 5, 20, 7, 31, 60, 76, 52, 46, 10, 32, 27, 77, 59, 15, 53, 24, 48, 65, 23, 19, 2, 11, 45, 64, 38, 75, 58, 51, 30, 71, 72, 44, 36, 26, 34, 37, 14, 41, 13, 67, 74, 8, 62, 63, 66, 43, 54, 22, 42, 56, 68, 40, 33, 28, 4, 69, 1, 0, 16, 49, 18, 17, 70, 50, 35, 39, 47, 57, 25]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs78 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap78 : PLift (gapTotal 78 qs78 = 240) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper78 : PLift (weightTotal (gaps 78 qs78) 1 14 = 888) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower78 : PLift (pop 14 (rowsMask (coords 78 ps78) 0) = 1400) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board78 : ∃ τ : Equiv.Perm (Fin 78), ∀ σ : Equiv.Perm (Fin 78),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 78 σ < numD 78 τ := by
  apply certify (n := 78) ps78 qs78 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap78.down,upper78.down,lower78.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps79 : List ℕ := [74, 66, 77, 9, 14, 46, 73, 27, 72, 11, 49, 35, 65, 23, 56, 70, 19, 0, 3, 53, 10, 13, 52, 58, 22, 76, 60, 48, 7, 57, 45, 42, 39, 67, 1, 75, 38, 59, 71, 47, 68, 37, 44, 30, 17, 6, 31, 41, 51, 4, 40, 69, 21, 12, 16, 50, 43, 24, 2, 25, 32, 34, 64, 63, 8, 18, 36, 78, 26, 5, 28, 29, 33, 61, 20, 15, 54, 55, 62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs79 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap79 : PLift (gapTotal 79 qs79 = 256) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper79 : PLift (weightTotal (gaps 79 qs79) 1 14 = 888) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower79 : PLift (pop 14 (rowsMask (coords 79 ps79) 0) = 1425) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board79 : ∃ τ : Equiv.Perm (Fin 79), ∀ σ : Equiv.Perm (Fin 79),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 79 σ < numD 79 τ := by
  apply certify (n := 79) ps79 qs79 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap79.down,upper79.down,lower79.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps80 : List ℕ := [78, 23, 13, 6, 35, 5, 57, 20, 21, 9, 28, 59, 41, 74, 3, 75, 0, 2, 8, 11, 77, 17, 15, 16, 27, 49, 14, 10, 4, 45, 61, 56, 47, 68, 25, 69, 46, 7, 58, 22, 12, 52, 48, 51, 29, 70, 62, 36, 64, 26, 24, 55, 76, 37, 67, 38, 19, 33, 71, 42, 63, 34, 79, 54, 32, 1, 72, 53, 40, 18, 73, 66, 50, 65, 39, 60, 43, 44, 31, 30]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs80 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap80 : PLift (gapTotal 80 qs80 = 256) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper80 : PLift (weightTotal (gaps 80 qs80) 1 14 = 922) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower80 : PLift (pop 14 (rowsMask (coords 80 ps80) 0) = 1453) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board80 : ∃ τ : Equiv.Perm (Fin 80), ∀ σ : Equiv.Perm (Fin 80),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 80 σ < numD 80 τ := by
  apply certify (n := 80) ps80 qs80 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap80.down,upper80.down,lower80.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps81 : List ℕ := [72, 49, 16, 5, 24, 14, 73, 27, 66, 60, 21, 38, 30, 35, 56, 0, 20, 10, 3, 42, 71, 54, 76, 23, 31, 45, 69, 15, 80, 50, 55, 28, 39, 40, 1, 41, 33, 29, 51, 6, 25, 13, 53, 11, 26, 48, 2, 7, 79, 44, 78, 47, 59, 77, 36, 34, 74, 68, 46, 67, 18, 37, 32, 75, 58, 8, 4, 64, 65, 63, 22, 17, 43, 61, 19, 9, 70, 12, 62, 57, 52]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs81 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap81 : PLift (gapTotal 81 qs81 = 273) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper81 : PLift (weightTotal (gaps 81 qs81) 1 14 = 922) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower81 : PLift (pop 14 (rowsMask (coords 81 ps81) 0) = 1487) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board81 : ∃ τ : Equiv.Perm (Fin 81), ∀ σ : Equiv.Perm (Fin 81),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 81 σ < numD 81 τ := by
  apply certify (n := 81) ps81 qs81 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap81.down,upper81.down,lower81.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps82 : List ℕ := [13, 34, 43, 6, 55, 72, 15, 48, 21, 45, 20, 9, 70, 22, 3, 18, 0, 39, 5, 11, 12, 33, 26, 42, 25, 52, 14, 17, 27, 7, 57, 56, 73, 35, 75, 49, 10, 29, 58, 50, 41, 62, 53, 38, 37, 51, 19, 81, 8, 47, 66, 68, 32, 80, 46, 74, 76, 2, 54, 65, 30, 31, 60, 24, 40, 1, 59, 78, 44, 36, 4, 28, 69, 61, 67, 16, 77, 79, 64, 71, 63, 23]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs82 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap82 : PLift (gapTotal 82 qs82 = 289) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper82 : PLift (weightTotal (gaps 82 qs82) 1 14 = 922) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower82 : PLift (pop 14 (rowsMask (coords 82 ps82) 0) = 1532) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board82 : ∃ τ : Equiv.Perm (Fin 82), ∀ σ : Equiv.Perm (Fin 82),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 82 σ < numD 82 τ := by
  apply certify (n := 82) ps82 qs82 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap82.down,upper82.down,lower82.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps83 : List ℕ := [81, 0, 74, 43, 14, 77, 73, 27, 8, 75, 65, 22, 4, 51, 56, 80, 58, 63, 3, 6, 64, 37, 76, 24, 70, 5, 62, 20, 68, 36, 25, 49, 13, 18, 1, 40, 53, 47, 46, 38, 26, 57, 59, 41, 32, 45, 60, 17, 66, 79, 78, 21, 31, 42, 19, 52, 29, 69, 2, 16, 72, 61, 48, 10, 28, 11, 67, 50, 82, 55, 7, 35, 44, 71, 34, 39, 54, 12, 30, 15, 33, 9, 23]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs83 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap83 : PLift (gapTotal 83 qs83 = 272) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper83 : PLift (weightTotal (gaps 83 qs83) 1 14 = 998) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower83 : PLift (pop 14 (rowsMask (coords 83 ps83) 0) = 1568) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board83 : ∃ τ : Equiv.Perm (Fin 83), ∀ σ : Equiv.Perm (Fin 83),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 83 σ < numD 83 τ := by
  apply certify (n := 83) ps83 qs83 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap83.down,upper83.down,lower83.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps84 : List ℕ := [14, 80, 72, 6, 55, 18, 78, 26, 21, 22, 64, 7, 19, 3, 82, 8, 29, 81, 5, 46, 66, 17, 41, 58, 52, 44, 0, 48, 4, 49, 38, 11, 25, 83, 31, 75, 27, 70, 62, 65, 40, 15, 61, 12, 79, 67, 1, 43, 28, 9, 60, 37, 20, 47, 34, 23, 54, 77, 71, 68, 51, 33, 57, 35, 53, 36, 24, 32, 76, 74, 56, 16, 50, 73, 69, 63, 39, 42, 45, 30, 2, 59, 13, 10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs84 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap84 : PLift (gapTotal 84 qs84 = 289) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper84 : PLift (weightTotal (gaps 84 qs84) 1 14 = 998) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower84 : PLift (pop 14 (rowsMask (coords 84 ps84) 0) = 1604) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board84 : ∃ τ : Equiv.Perm (Fin 84), ∀ σ : Equiv.Perm (Fin 84),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 84 σ < numD 84 τ := by
  apply certify (n := 84) ps84 qs84 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap84.down,upper84.down,lower84.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps85 : List ℕ := [12, 21, 75, 39, 36, 18, 4, 27, 42, 10, 16, 7, 15, 24, 26, 34, 19, 80, 3, 79, 38, 63, 76, 23, 8, 25, 0, 35, 37, 59, 33, 68, 70, 50, 1, 60, 46, 29, 22, 31, 49, 28, 66, 5, 77, 84, 67, 45, 9, 48, 64, 71, 40, 11, 82, 65, 51, 6, 57, 52, 13, 2, 14, 47, 74, 73, 17, 58, 56, 78, 72, 32, 41, 61, 20, 69, 54, 83, 62, 53, 55, 44, 43, 81, 30]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs85 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap85 : PLift (gapTotal 85 qs85 = 306) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper85 : PLift (weightTotal (gaps 85 qs85) 1 14 = 998) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower85 : PLift (pop 14 (rowsMask (coords 85 ps85) 0) = 1656) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board85 : ∃ τ : Equiv.Perm (Fin 85), ∀ σ : Equiv.Perm (Fin 85),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 85 σ < numD 85 τ := by
  apply certify (n := 85) ps85 qs85 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap85.down,upper85.down,lower85.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps86 : List ℕ := [80, 5, 30, 65, 54, 4, 84, 74, 11, 69, 3, 9, 31, 34, 39, 12, 0, 70, 28, 22, 49, 73, 68, 41, 40, 2, 10, 18, 72, 6, 76, 35, 26, 83, 75, 44, 66, 36, 33, 17, 60, 14, 61, 51, 67, 42, 25, 23, 79, 47, 77, 48, 24, 20, 81, 45, 52, 85, 16, 32, 71, 46, 29, 27, 78, 1, 13, 7, 37, 21, 15, 19, 50, 38, 59, 55, 82, 62, 64, 57, 63, 56, 43, 53, 58, 8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs86 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap86 : PLift (gapTotal 86 qs86 = 289) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper86 : PLift (weightTotal (gaps 86 qs86) 1 14 = 1070) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower86 : PLift (pop 14 (rowsMask (coords 86 ps86) 0) = 1661) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board86 : ∃ τ : Equiv.Perm (Fin 86), ∀ σ : Equiv.Perm (Fin 86),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 86 σ < numD 86 τ := by
  apply certify (n := 86) ps86 qs86 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap86.down,upper86.down,lower86.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps87 : List ℕ := [14, 32, 74, 8, 5, 86, 37, 85, 60, 55, 30, 62, 84, 35, 54, 22, 19, 49, 51, 65, 64, 83, 50, 18, 48, 63, 9, 47, 80, 52, 45, 29, 16, 24, 1, 7, 3, 34, 58, 77, 68, 28, 56, 40, 10, 31, 76, 36, 79, 21, 78, 39, 6, 67, 38, 53, 27, 42, 12, 71, 69, 25, 70, 75, 46, 81, 72, 17, 82, 43, 26, 23, 44, 61, 2, 33, 20, 13, 11, 41, 59, 66, 73, 15, 4, 57, 0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs87 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap87 : PLift (gapTotal 87 qs87 = 289) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper87 : PLift (weightTotal (gaps 87 qs87) 1 14 = 1109) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower87 : PLift (pop 14 (rowsMask (coords 87 ps87) 0) = 1698) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board87 : ∃ τ : Equiv.Perm (Fin 87), ∀ σ : Equiv.Perm (Fin 87),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 87 σ < numD 87 τ := by
  apply certify (n := 87) ps87 qs87 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap87.down,upper87.down,lower87.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps88 : List ℕ := [36, 31, 9, 6, 57, 21, 58, 26, 10, 18, 25, 39, 53, 4, 49, 42, 0, 40, 51, 52, 45, 87, 28, 11, 15, 24, 23, 14, 20, 64, 65, 84, 35, 83, 22, 77, 50, 7, 37, 81, 2, 44, 3, 46, 5, 13, 34, 27, 19, 71, 76, 32, 54, 33, 47, 16, 48, 29, 41, 78, 60, 72, 17, 63, 73, 8, 86, 38, 68, 74, 55, 70, 75, 80, 66, 56, 82, 62, 12, 30, 43, 79, 67, 1, 85, 59, 61, 69]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs88 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap88 : PLift (gapTotal 88 qs88 = 306) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper88 : PLift (weightTotal (gaps 88 qs88) 1 14 = 1109) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower88 : PLift (pop 14 (rowsMask (coords 88 ps88) 0) = 1749) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board88 : ∃ τ : Equiv.Perm (Fin 88), ∀ σ : Equiv.Perm (Fin 88),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 88 σ < numD 88 τ := by
  apply certify (n := 88) ps88 qs88 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap88.down,upper88.down,lower88.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps89 : List ℕ := [40, 45, 37, 81, 9, 86, 73, 85, 71, 5, 74, 6, 28, 16, 56, 34, 3, 0, 4, 67, 8, 39, 76, 83, 20, 13, 49, 15, 80, 61, 48, 29, 79, 23, 24, 42, 51, 11, 60, 50, 62, 19, 21, 38, 10, 32, 59, 1, 30, 43, 44, 58, 84, 64, 57, 47, 36, 87, 2, 12, 52, 31, 14, 75, 63, 55, 72, 68, 82, 78, 77, 35, 69, 25, 54, 18, 22, 70, 65, 26, 17, 88, 33, 66, 7, 27, 41, 53, 46]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs89 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap89 : PLift (gapTotal 89 qs89 = 324) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper89 : PLift (weightTotal (gaps 89 qs89) 1 14 = 1109) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower89 : PLift (pop 14 (rowsMask (coords 89 ps89) 0) = 1774) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board89 : ∃ τ : Equiv.Perm (Fin 89), ∀ σ : Equiv.Perm (Fin 89),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 89 σ < numD 89 τ := by
  apply certify (n := 89) ps89 qs89 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap89.down,upper89.down,lower89.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps90 : List ℕ := [60, 32, 28, 21, 55, 47, 30, 36, 25, 37, 23, 45, 31, 34, 78, 29, 72, 20, 5, 62, 64, 42, 39, 22, 1, 15, 40, 69, 4, 24, 48, 0, 13, 83, 6, 41, 52, 59, 38, 12, 61, 10, 44, 63, 7, 86, 65, 11, 27, 35, 33, 26, 87, 3, 79, 49, 19, 18, 43, 88, 51, 2, 76, 57, 14, 68, 66, 81, 58, 54, 77, 46, 50, 9, 73, 56, 71, 16, 82, 84, 89, 8, 67, 53, 85, 75, 80, 17, 70, 74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs90 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap90 : PLift (gapTotal 90 qs90 = 342) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper90 : PLift (weightTotal (gaps 90 qs90) 1 14 = 1109) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower90 : PLift (pop 14 (rowsMask (coords 90 ps90) 0) = 1842) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board90 : ∃ τ : Equiv.Perm (Fin 90), ∀ σ : Equiv.Perm (Fin 90),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 90 σ < numD 90 τ := by
  apply certify (n := 90) ps90 qs90 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap90.down,upper90.down,lower90.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps91 : List ℕ := [56, 40, 67, 49, 14, 73, 81, 52, 60, 39, 63, 68, 72, 74, 76, 75, 0, 88, 38, 83, 64, 55, 77, 6, 48, 69, 22, 18, 53, 66, 59, 80, 47, 57, 36, 51, 16, 21, 90, 86, 61, 13, 26, 62, 10, 71, 85, 87, 35, 65, 58, 37, 79, 50, 78, 25, 89, 54, 8, 45, 15, 3, 33, 84, 17, 32, 42, 31, 82, 1, 11, 29, 44, 2, 20, 9, 5, 34, 28, 70, 24, 27, 23, 12, 4, 19, 46, 7, 43, 30, 41]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs91 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap91 : PLift (gapTotal 91 qs91 = 324) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper91 : PLift (weightTotal (gaps 91 qs91) 1 14 = 1190) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower91 : PLift (pop 14 (rowsMask (coords 91 ps91) 0) = 1880) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board91 : ∃ τ : Equiv.Perm (Fin 91), ∀ σ : Equiv.Perm (Fin 91),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 91 σ < numD 91 τ := by
  apply certify (n := 91) ps91 qs91 1 14 rfl rfl (by decide) rfl (by decide)
  rw [gap91.down,upper91.down,lower91.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps92 : List ℕ := [80, 27, 9, 71, 28, 4, 20, 38, 26, 2, 15, 12, 21, 11, 3, 46, 0, 36, 5, 19, 82, 1, 41, 56, 25, 47, 29, 30, 42, 13, 44, 10, 50, 83, 63, 74, 48, 40, 77, 66, 91, 87, 6, 62, 7, 81, 51, 22, 72, 54, 24, 90, 18, 33, 39, 34, 69, 86, 85, 70, 14, 64, 31, 59, 57, 8, 88, 37, 89, 84, 73, 79, 53, 52, 17, 78, 58, 35, 43, 75, 68, 49, 67, 76, 61, 55, 16, 60, 45, 32, 23, 65]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs92 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap92 : PLift (gapTotal 92 qs92 = 342) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper92 : PLift (weightTotal (gaps 92 qs92) 1 15 = 1190) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower92 : PLift (pop 15 (rowsMask (coords 92 ps92) 0) = 1913) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board92 : ∃ τ : Equiv.Perm (Fin 92), ∀ σ : Equiv.Perm (Fin 92),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 92 σ < numD 92 τ := by
  apply certify (n := 92) ps92 qs92 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap92.down,upper92.down,lower92.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps93 : List ℕ := [3, 63, 74, 8, 87, 86, 37, 5, 60, 28, 81, 79, 82, 7, 32, 89, 20, 0, 16, 56, 64, 57, 76, 90, 6, 10, 51, 17, 80, 62, 70, 47, 88, 61, 1, 27, 67, 35, 23, 15, 26, 92, 58, 50, 59, 40, 45, 83, 36, 42, 78, 18, 85, 65, 14, 38, 71, 49, 2, 11, 53, 55, 12, 24, 48, 33, 77, 91, 73, 25, 46, 21, 44, 29, 30, 13, 54, 9, 34, 84, 68, 43, 72, 69, 75, 52, 19, 41, 66, 22, 31, 39, 4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs93 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap93 : PLift (gapTotal 93 qs93 = 342) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper93 : PLift (weightTotal (gaps 93 qs93) 1 15 = 1233) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower93 : PLift (pop 15 (rowsMask (coords 93 ps93) 0) = 1944) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board93 : ∃ τ : Equiv.Perm (Fin 93), ∀ σ : Equiv.Perm (Fin 93),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 93 σ < numD 93 τ := by
  apply certify (n := 93) ps93 qs93 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap93.down,upper93.down,lower93.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps94 : List ℕ := [91, 9, 85, 44, 69, 8, 32, 15, 76, 26, 17, 7, 31, 16, 70, 53, 0, 36, 43, 81, 25, 87, 74, 93, 64, 60, 72, 18, 4, 48, 68, 3, 86, 62, 75, 1, 10, 63, 65, 28, 21, 84, 78, 51, 57, 20, 23, 56, 5, 92, 6, 45, 88, 55, 22, 54, 29, 58, 34, 19, 11, 24, 2, 35, 90, 80, 61, 49, 39, 83, 59, 77, 50, 73, 79, 71, 82, 27, 41, 30, 89, 38, 67, 33, 42, 52, 46, 66, 37, 14, 13, 12, 47, 40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs94 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap94 : PLift (gapTotal 94 qs94 = 361) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper94 : PLift (weightTotal (gaps 94 qs94) 1 15 = 1231) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower94 : PLift (pop 15 (rowsMask (coords 94 ps94) 0) = 1970) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board94 : ∃ τ : Equiv.Perm (Fin 94), ∀ σ : Equiv.Perm (Fin 94),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 94 σ < numD 94 τ := by
  apply certify (n := 94) ps94 qs94 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap94.down,upper94.down,lower94.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps95 : List ℕ := [55, 63, 19, 8, 14, 3, 73, 2, 29, 75, 6, 32, 10, 35, 22, 0, 36, 81, 37, 42, 64, 74, 40, 18, 69, 9, 61, 86, 25, 78, 38, 28, 68, 57, 1, 13, 7, 59, 30, 85, 41, 60, 53, 56, 79, 87, 48, 52, 62, 93, 39, 17, 65, 54, 5, 11, 89, 92, 34, 80, 58, 46, 43, 91, 77, 76, 51, 24, 31, 27, 88, 90, 49, 66, 94, 67, 12, 83, 15, 21, 45, 72, 44, 70, 4, 16, 50, 84, 26, 71, 47, 82, 23, 33, 20]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs95 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap95 : PLift (gapTotal 95 qs95 = 859) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper95 : PLift (weightTotal (gaps 95 qs95) 2 15 = 2241) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower95 : PLift (pop 15 (rowsMask (coords 95 ps95) 0) = 1998) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board95 : ∃ τ : Equiv.Perm (Fin 95), ∀ σ : Equiv.Perm (Fin 95),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 95 σ < numD 95 τ := by
  apply certify (n := 95) ps95 qs95 2 15 rfl rfl (by decide) rfl (by decide)
  rw [gap95.down,upper95.down,lower95.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps96 : List ℕ := [33, 22, 31, 6, 39, 0, 84, 16, 77, 17, 8, 7, 79, 34, 38, 53, 23, 18, 9, 54, 21, 14, 15, 20, 40, 25, 46, 45, 4, 89, 67, 59, 72, 52, 75, 26, 12, 88, 62, 42, 74, 35, 61, 28, 29, 65, 27, 94, 24, 78, 43, 37, 3, 93, 41, 69, 44, 2, 1, 80, 51, 36, 48, 68, 60, 76, 32, 83, 90, 50, 92, 91, 57, 19, 87, 56, 82, 70, 55, 30, 85, 5, 71, 64, 58, 95, 73, 10, 81, 63, 13, 66, 47, 86, 49, 11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs96 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap96 : PLift (gapTotal 96 qs96 = 342) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper96 : PLift (weightTotal (gaps 96 qs96) 1 15 = 1360) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower96 : PLift (pop 15 (rowsMask (coords 96 ps96) 0) = 2066) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board96 : ∃ τ : Equiv.Perm (Fin 96), ∀ σ : Equiv.Perm (Fin 96),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 96 σ < numD 96 τ := by
  apply certify (n := 96) ps96 qs96 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap96.down,upper96.down,lower96.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps97 : List ℕ := [43, 72, 68, 82, 65, 86, 73, 85, 19, 59, 49, 67, 75, 88, 61, 93, 1, 80, 70, 62, 66, 79, 56, 74, 87, 91, 26, 11, 58, 77, 45, 84, 71, 92, 50, 57, 34, 37, 41, 20, 81, 60, 9, 55, 46, 31, 90, 35, 14, 24, 17, 69, 40, 6, 52, 89, 54, 51, 76, 30, 3, 36, 39, 16, 21, 83, 7, 15, 94, 63, 5, 44, 18, 38, 13, 8, 53, 23, 64, 29, 0, 32, 33, 12, 4, 95, 42, 48, 22, 78, 10, 25, 47, 96, 28, 27, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs97 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap97 : PLift (gapTotal 97 qs97 = 361) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper97 : PLift (weightTotal (gaps 97 qs97) 1 15 = 1360) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower97 : PLift (pop 15 (rowsMask (coords 97 ps97) 0) = 2096) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board97 : ∃ τ : Equiv.Perm (Fin 97), ∀ σ : Equiv.Perm (Fin 97),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 97 σ < numD 97 τ := by
  apply certify (n := 97) ps97 qs97 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap97.down,upper97.down,lower97.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps98 : List ℕ := [43, 26, 36, 6, 69, 72, 44, 76, 89, 57, 31, 50, 12, 59, 77, 87, 70, 92, 33, 95, 52, 71, 81, 93, 83, 60, 37, 51, 47, 80, 29, 38, 25, 67, 75, 90, 86, 28, 58, 34, 19, 27, 0, 73, 54, 85, 62, 40, 97, 4, 48, 65, 3, 66, 68, 2, 84, 7, 32, 64, 55, 82, 35, 78, 79, 1, 18, 41, 39, 24, 49, 61, 63, 30, 21, 56, 9, 96, 91, 15, 45, 42, 22, 53, 46, 10, 94, 17, 8, 14, 13, 74, 20, 23, 88, 11, 16, 5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs98 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap98 : PLift (gapTotal 98 qs98 = 361) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper98 : PLift (weightTotal (gaps 98 qs98) 1 15 = 1401) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower98 : PLift (pop 15 (rowsMask (coords 98 ps98) 0) = 2140) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board98 : ∃ τ : Equiv.Perm (Fin 98), ∀ σ : Equiv.Perm (Fin 98),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 98 σ < numD 98 τ := by
  apply certify (n := 98) ps98 qs98 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap98.down,upper98.down,lower98.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps99 : List ℕ := [8, 91, 74, 76, 6, 86, 84, 49, 96, 55, 66, 72, 98, 70, 1, 75, 69, 87, 39, 79, 61, 92, 90, 62, 48, 97, 65, 47, 80, 38, 45, 60, 22, 68, 46, 33, 36, 14, 42, 94, 51, 63, 85, 11, 67, 56, 20, 83, 59, 93, 77, 53, 21, 37, 17, 64, 23, 78, 95, 32, 58, 18, 50, 82, 52, 13, 19, 71, 88, 12, 3, 2, 28, 89, 29, 34, 26, 27, 16, 0, 30, 44, 9, 43, 4, 5, 73, 31, 10, 35, 40, 15, 25, 57, 41, 7, 24, 81, 54]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs99 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap99 : PLift (gapTotal 99 qs99 = 381) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper99 : PLift (weightTotal (gaps 99 qs99) 1 15 = 1401) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower99 : PLift (pop 15 (rowsMask (coords 99 ps99) 0) = 2212) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board99 : ∃ τ : Equiv.Perm (Fin 99), ∀ σ : Equiv.Perm (Fin 99),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 99 σ < numD 99 τ := by
  apply certify (n := 99) ps99 qs99 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap99.down,upper99.down,lower99.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps100 : List ℕ := [24, 13, 9, 22, 55, 6, 23, 0, 12, 5, 99, 59, 31, 28, 18, 95, 62, 1, 20, 3, 30, 25, 16, 47, 48, 58, 32, 27, 4, 15, 87, 96, 37, 75, 34, 49, 79, 51, 65, 97, 43, 2, 38, 7, 71, 26, 35, 19, 14, 92, 70, 29, 52, 54, 88, 68, 90, 98, 69, 56, 41, 77, 63, 67, 74, 86, 40, 78, 64, 84, 81, 72, 83, 76, 39, 61, 57, 82, 21, 33, 36, 11, 60, 45, 94, 93, 46, 17, 8, 80, 10, 91, 53, 50, 85, 44, 42, 73, 89, 66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs100 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap100 : PLift (gapTotal 100 qs100 = 400) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper100 : PLift (weightTotal (gaps 100 qs100) 1 15 = 1401) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower100 : PLift (pop 15 (rowsMask (coords 100 ps100) 0) = 2219) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board100 : ∃ τ : Equiv.Perm (Fin 100), ∀ σ : Equiv.Perm (Fin 100),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 100 σ < numD 100 τ := by
  apply certify (n := 100) ps100 qs100 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap100.down,upper100.down,lower100.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps101 : List ℕ := [6, 23, 59, 45, 14, 80, 18, 20, 25, 12, 79, 32, 30, 40, 10, 73, 19, 0, 3, 21, 15, 94, 75, 24, 58, 77, 84, 71, 34, 98, 8, 76, 67, 7, 63, 99, 90, 97, 87, 29, 52, 37, 53, 64, 57, 70, 43, 5, 72, 44, 78, 69, 55, 16, 48, 47, 28, 91, 51, 61, 26, 100, 46, 56, 42, 13, 96, 93, 88, 50, 81, 74, 41, 95, 36, 9, 54, 83, 49, 86, 33, 66, 82, 65, 4, 89, 62, 31, 1, 2, 35, 11, 22, 17, 38, 27, 60, 39, 68, 85, 92]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs101 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap101 : PLift (gapTotal 101 qs101 = 421) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper101 : PLift (weightTotal (gaps 101 qs101) 1 15 = 1401) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower101 : PLift (pop 15 (rowsMask (coords 101 ps101) 0) = 2260) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board101 : ∃ τ : Equiv.Perm (Fin 101), ∀ σ : Equiv.Perm (Fin 101),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 101 σ < numD 101 τ := by
  apply certify (n := 101) ps101 qs101 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap101.down,upper101.down,lower101.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps102 : List ℕ := [0, 22, 96, 12, 48, 72, 45, 26, 15, 69, 81, 14, 17, 11, 3, 40, 49, 55, 5, 95, 35, 79, 16, 44, 10, 21, 7, 64, 4, 66, 78, 63, 25, 98, 42, 52, 60, 33, 50, 27, 43, 32, 6, 65, 28, 86, 1, 56, 39, 75, 24, 101, 2, 29, 59, 83, 80, 23, 90, 89, 36, 37, 54, 58, 38, 68, 61, 99, 41, 97, 73, 70, 51, 71, 85, 93, 88, 100, 91, 74, 46, 62, 82, 76, 53, 87, 47, 31, 8, 57, 13, 30, 94, 18, 9, 34, 67, 92, 20, 84, 19, 77]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs102 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap102 : PLift (gapTotal 102 qs102 = 441) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper102 : PLift (weightTotal (gaps 102 qs102) 1 15 = 1401) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower102 : PLift (pop 15 (rowsMask (coords 102 ps102) 0) = 2304) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board102 : ∃ τ : Equiv.Perm (Fin 102), ∀ σ : Equiv.Perm (Fin 102),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 102 σ < numD 102 τ := by
  apply certify (n := 102) ps102 qs102 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap102.down,upper102.down,lower102.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps103 : List ℕ := [66, 23, 74, 8, 14, 16, 100, 85, 70, 102, 97, 101, 91, 35, 56, 67, 19, 0, 46, 88, 95, 98, 22, 4, 84, 55, 73, 57, 86, 92, 5, 78, 71, 99, 80, 28, 7, 93, 69, 13, 89, 94, 40, 68, 50, 87, 49, 29, 79, 39, 83, 41, 42, 31, 82, 75, 53, 2, 15, 20, 52, 32, 96, 61, 64, 51, 45, 38, 48, 25, 33, 1, 44, 3, 65, 9, 10, 60, 62, 18, 34, 11, 58, 12, 30, 43, 37, 6, 26, 72, 47, 17, 81, 36, 24, 59, 54, 27, 63, 76, 90, 21, 77]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs103 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap103 : PLift (gapTotal 103 qs103 = 420) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper103 : PLift (weightTotal (gaps 103 qs103) 1 15 = 1492) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower103 : PLift (pop 15 (rowsMask (coords 103 ps103) 0) = 2352) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board103 : ∃ τ : Equiv.Perm (Fin 103), ∀ σ : Equiv.Perm (Fin 103),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 103 σ < numD 103 τ := by
  apply certify (n := 103) ps103 qs103 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap103.down,upper103.down,lower103.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps104 : List ℕ := [96, 30, 9, 6, 8, 10, 94, 100, 31, 97, 57, 7, 50, 2, 14, 103, 3, 24, 21, 51, 38, 18, 0, 93, 84, 35, 43, 71, 95, 76, 40, 66, 25, 4, 20, 23, 101, 33, 58, 62, 87, 88, 49, 29, 11, 15, 92, 78, 28, 47, 34, 41, 90, 82, 80, 91, 63, 53, 44, 102, 55, 86, 32, 70, 68, 81, 64, 52, 75, 83, 73, 16, 12, 36, 60, 56, 45, 48, 19, 72, 89, 99, 39, 98, 5, 13, 46, 79, 26, 37, 42, 54, 74, 22, 85, 77, 69, 27, 67, 1, 61, 59, 17, 65]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs104 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap104 : PLift (gapTotal 104 qs104 = 441) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper104 : PLift (weightTotal (gaps 104 qs104) 1 15 = 1492) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower104 : PLift (pop 15 (rowsMask (coords 104 ps104) 0) = 2400) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board104 : ∃ τ : Equiv.Perm (Fin 104), ∀ σ : Equiv.Perm (Fin 104),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 104 σ < numD 104 τ := by
  apply certify (n := 104) ps104 qs104 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap104.down,upper104.down,lower104.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps105 : List ℕ := [97, 82, 46, 41, 15, 86, 32, 5, 70, 68, 40, 53, 64, 83, 27, 34, 88, 77, 3, 69, 63, 92, 35, 18, 95, 49, 84, 76, 57, 37, 87, 96, 45, 31, 85, 99, 7, 78, 36, 59, 0, 89, 101, 62, 39, 74, 100, 44, 79, 93, 8, 47, 21, 55, 16, 98, 61, 60, 54, 9, 58, 91, 48, 94, 42, 102, 80, 43, 50, 28, 56, 29, 72, 73, 12, 19, 10, 23, 2, 24, 52, 66, 67, 25, 4, 14, 51, 81, 26, 22, 103, 65, 33, 13, 20, 1, 38, 6, 104, 17, 11, 75, 30, 71, 90]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs105 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap105 : PLift (gapTotal 105 qs105 = 420) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper105 : PLift (weightTotal (gaps 105 qs105) 1 15 = 1581) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower105 : PLift (pop 15 (rowsMask (coords 105 ps105) 0) = 2424) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board105 : ∃ τ : Equiv.Perm (Fin 105), ∀ σ : Equiv.Perm (Fin 105),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 105 σ < numD 105 τ := by
  apply certify (n := 105) ps105 qs105 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap105.down,upper105.down,lower105.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps106 : List ℕ := [96, 28, 77, 73, 57, 102, 84, 70, 9, 37, 99, 105, 86, 61, 1, 63, 0, 103, 90, 95, 29, 87, 79, 93, 26, 50, 82, 32, 72, 89, 94, 21, 12, 83, 65, 18, 43, 64, 71, 67, 39, 6, 100, 55, 53, 2, 104, 68, 48, 20, 30, 56, 24, 101, 88, 10, 92, 66, 75, 4, 41, 36, 74, 35, 97, 54, 14, 81, 52, 44, 58, 62, 7, 33, 23, 17, 38, 16, 91, 46, 45, 5, 85, 76, 69, 3, 15, 60, 34, 78, 11, 22, 47, 27, 59, 13, 80, 31, 8, 49, 51, 42, 98, 25, 40, 19]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs106 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap106 : PLift (gapTotal 106 qs106 = 441) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper106 : PLift (weightTotal (gaps 106 qs106) 1 15 = 1581) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower106 : PLift (pop 15 (rowsMask (coords 106 ps106) 0) = 2475) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board106 : ∃ τ : Equiv.Perm (Fin 106), ∀ σ : Equiv.Perm (Fin 106),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 106 σ < numD 106 τ := by
  apply certify (n := 106) ps106 qs106 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap106.down,upper106.down,lower106.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps107 : List ℕ := [84, 98, 78, 64, 18, 26, 58, 51, 85, 65, 16, 73, 30, 91, 96, 92, 94, 76, 99, 29, 41, 39, 67, 77, 59, 105, 97, 53, 32, 31, 21, 61, 14, 74, 100, 95, 80, 49, 88, 106, 72, 75, 101, 47, 90, 87, 69, 86, 79, 93, 33, 81, 40, 70, 36, 89, 55, 63, 11, 60, 45, 37, 7, 52, 4, 54, 50, 0, 6, 2, 1, 42, 43, 56, 3, 15, 17, 102, 104, 19, 46, 66, 12, 28, 44, 48, 8, 35, 23, 13, 25, 24, 10, 83, 38, 27, 5, 103, 68, 57, 34, 22, 9, 71, 62, 20, 82]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs107 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap107 : PLift (gapTotal 107 qs107 = 441) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper107 : PLift (weightTotal (gaps 107 qs107) 1 15 = 1632) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower107 : PLift (pop 15 (rowsMask (coords 107 ps107) 0) = 2541) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board107 : ∃ τ : Equiv.Perm (Fin 107), ∀ σ : Equiv.Perm (Fin 107),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 107 σ < numD 107 τ := by
  apply certify (n := 107) ps107 qs107 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap107.down,upper107.down,lower107.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps108 : List ℕ := [96, 73, 9, 51, 99, 57, 4, 55, 14, 100, 2, 7, 41, 78, 106, 18, 0, 88, 5, 65, 77, 56, 33, 93, 90, 49, 30, 83, 29, 12, 61, 94, 25, 32, 44, 27, 68, 22, 21, 34, 67, 71, 42, 31, 35, 6, 52, 47, 45, 92, 80, 3, 24, 91, 8, 58, 20, 97, 79, 102, 50, 48, 59, 76, 63, 81, 15, 98, 53, 43, 38, 70, 23, 101, 39, 28, 82, 26, 69, 105, 89, 107, 37, 40, 16, 75, 36, 46, 103, 66, 86, 13, 104, 60, 85, 1, 10, 74, 54, 17, 84, 64, 62, 95, 11, 72, 87, 19]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs108 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap108 : PLift (gapTotal 108 qs108 = 1125) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper108 : PLift (weightTotal (gaps 108 qs108) 2 15 = 2820) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower108 : PLift (pop 15 (rowsMask (coords 108 ps108) 0) = 2551) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board108 : ∃ τ : Equiv.Perm (Fin 108), ∀ σ : Equiv.Perm (Fin 108),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 108 σ < numD 108 τ := by
  apply certify (n := 108) ps108 qs108 2 15 rfl rfl (by decide) rfl (by decide)
  rw [gap108.down,upper108.down,lower108.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps109 : List ℕ := [106, 79, 83, 84, 54, 86, 105, 76, 96, 74, 29, 39, 7, 45, 95, 67, 20, 6, 51, 38, 41, 103, 57, 18, 0, 43, 8, 32, 58, 81, 82, 64, 15, 68, 4, 62, 59, 28, 60, 97, 98, 70, 85, 40, 25, 104, 36, 87, 52, 14, 78, 63, 34, 55, 16, 49, 2, 91, 47, 80, 56, 93, 89, 33, 65, 30, 46, 69, 61, 3, 48, 42, 35, 71, 31, 9, 94, 44, 72, 100, 101, 24, 17, 12, 21, 88, 5, 102, 107, 1, 19, 27, 37, 11, 73, 75, 22, 13, 66, 77, 90, 53, 10, 50, 92, 108, 23, 26, 99]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs109 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap109 : PLift (gapTotal 109 qs109 = 463) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper109 : PLift (weightTotal (gaps 109 qs109) 1 15 = 1676) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower109 : PLift (pop 15 (rowsMask (coords 109 ps109) 0) = 2603) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board109 : ∃ τ : Equiv.Perm (Fin 109), ∀ σ : Equiv.Perm (Fin 109),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 109 σ < numD 109 τ := by
  apply certify (n := 109) ps109 qs109 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap109.down,upper109.down,lower109.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps110 : List ℕ := [95, 9, 69, 2, 93, 45, 18, 99, 21, 109, 37, 104, 94, 34, 3, 98, 8, 103, 105, 106, 26, 60, 17, 71, 27, 46, 14, 15, 41, 56, 4, 53, 91, 28, 59, 49, 89, 55, 81, 10, 108, 52, 1, 54, 57, 79, 76, 39, 74, 107, 7, 29, 50, 101, 82, 96, 90, 75, 77, 102, 36, 51, 40, 35, 43, 85, 66, 24, 92, 100, 78, 72, 63, 22, 32, 86, 83, 48, 31, 44, 84, 6, 25, 16, 11, 88, 97, 80, 68, 61, 13, 30, 47, 67, 65, 87, 5, 73, 33, 0, 64, 20, 42, 58, 38, 12, 70, 19, 23, 62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs110 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap110 : PLift (gapTotal 110 qs110 = 484) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper110 : PLift (weightTotal (gaps 110 qs110) 1 15 = 1676) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower110 : PLift (pop 15 (rowsMask (coords 110 ps110) 0) = 2649) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board110 : ∃ τ : Equiv.Perm (Fin 110), ∀ σ : Equiv.Perm (Fin 110),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 110 σ < numD 110 τ := by
  apply certify (n := 110) ps110 qs110 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap110.down,upper110.down,lower110.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps111 : List ℕ := [94, 100, 68, 3, 95, 69, 19, 99, 47, 55, 110, 49, 105, 92, 2, 58, 107, 91, 77, 84, 74, 24, 83, 101, 96, 90, 36, 73, 82, 25, 87, 106, 89, 108, 39, 85, 71, 59, 102, 76, 98, 54, 23, 80, 72, 46, 48, 31, 67, 38, 29, 66, 56, 7, 44, 16, 34, 45, 61, 103, 18, 79, 51, 109, 8, 53, 50, 35, 0, 40, 43, 17, 5, 75, 37, 20, 97, 6, 104, 41, 32, 1, 63, 12, 4, 52, 70, 88, 26, 22, 21, 60, 42, 65, 28, 86, 10, 81, 93, 57, 62, 78, 27, 64, 11, 30, 33, 9, 14, 13, 15]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs111 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap111 : PLift (gapTotal 111 qs111 = 484) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper111 : PLift (weightTotal (gaps 111 qs111) 1 15 = 1726) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower111 : PLift (pop 15 (rowsMask (coords 111 ps111) 0) = 2711) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board111 : ∃ τ : Equiv.Perm (Fin 111), ∀ σ : Equiv.Perm (Fin 111),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 111 σ < numD 111 τ := by
  apply certify (n := 111) ps111 qs111 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap111.down,upper111.down,lower111.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps112 : List ℕ := [38, 22, 9, 70, 43, 32, 84, 14, 21, 87, 99, 7, 11, 31, 3, 88, 62, 17, 18, 55, 39, 44, 15, 60, 80, 65, 26, 6, 4, 41, 58, 0, 45, 24, 42, 98, 51, 53, 97, 30, 25, 33, 47, 1, 34, 13, 27, 23, 28, 72, 92, 8, 107, 75, 54, 48, 77, 57, 16, 102, 19, 63, 20, 35, 59, 61, 5, 78, 49, 105, 103, 111, 81, 52, 74, 56, 82, 79, 91, 109, 46, 101, 93, 66, 94, 36, 83, 73, 69, 110, 86, 12, 50, 104, 85, 108, 29, 96, 64, 37, 106, 100, 67, 10, 89, 71, 68, 2, 76, 95, 90, 40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs112 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap112 : PLift (gapTotal 112 qs112 = 484) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper112 : PLift (weightTotal (gaps 112 qs112) 1 15 = 1773) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower112 : PLift (pop 15 (rowsMask (coords 112 ps112) 0) = 2766) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board112 : ∃ τ : Equiv.Perm (Fin 112), ∀ σ : Equiv.Perm (Fin 112),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 112 σ < numD 112 τ := by
  apply certify (n := 112) ps112 qs112 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap112.down,upper112.down,lower112.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps113 : List ℕ := [12, 11, 46, 31, 39, 7, 89, 47, 52, 108, 8, 42, 62, 35, 20, 34, 13, 0, 69, 61, 74, 32, 76, 14, 33, 25, 58, 92, 66, 5, 30, 55, 59, 29, 1, 2, 110, 3, 38, 23, 44, 73, 101, 112, 40, 28, 36, 79, 43, 22, 78, 81, 70, 6, 16, 49, 106, 71, 67, 26, 48, 84, 51, 75, 98, 19, 100, 45, 87, 85, 24, 109, 91, 77, 37, 17, 64, 57, 56, 97, 4, 63, 107, 15, 103, 95, 104, 72, 54, 99, 88, 83, 10, 60, 105, 82, 96, 111, 80, 93, 90, 53, 50, 65, 21, 9, 102, 27, 86, 68, 41, 18, 94]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs113 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap113 : PLift (gapTotal 113 qs113 = 506) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper113 : PLift (weightTotal (gaps 113 qs113) 1 15 = 1773) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower113 : PLift (pop 15 (rowsMask (coords 113 ps113) 0) = 2815) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board113 : ∃ τ : Equiv.Perm (Fin 113), ∀ σ : Equiv.Perm (Fin 113),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 113 σ < numD 113 τ := by
  apply certify (n := 113) ps113 qs113 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap113.down,upper113.down,lower113.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps114 : List ℕ := [96, 55, 105, 6, 54, 72, 103, 42, 26, 13, 62, 7, 113, 31, 3, 17, 33, 34, 5, 16, 63, 108, 30, 35, 21, 1, 8, 64, 29, 71, 40, 24, 86, 45, 75, 12, 14, 46, 48, 18, 37, 67, 15, 57, 112, 22, 52, 79, 9, 56, 38, 76, 74, 98, 80, 65, 49, 2, 43, 39, 60, 25, 47, 58, 61, 87, 50, 91, 106, 107, 19, 51, 93, 77, 70, 23, 90, 32, 4, 102, 89, 73, 41, 95, 94, 85, 101, 84, 0, 109, 69, 27, 92, 104, 82, 11, 44, 83, 53, 59, 110, 81, 28, 97, 20, 99, 36, 10, 100, 88, 68, 66, 78, 111]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs114 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap114 : PLift (gapTotal 114 qs114 = 484) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper114 : PLift (weightTotal (gaps 114 qs114) 1 15 = 1867) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower114 : PLift (pop 15 (rowsMask (coords 114 ps114) 0) = 2849) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board114 : ∃ τ : Equiv.Perm (Fin 114), ∀ σ : Equiv.Perm (Fin 114),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 114 σ < numD 114 τ := by
  apply certify (n := 114) ps114 qs114 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap114.down,upper114.down,lower114.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps115 : List ℕ := [92, 48, 53, 27, 14, 101, 98, 31, 96, 55, 46, 107, 30, 22, 56, 99, 9, 0, 37, 35, 5, 19, 100, 75, 41, 49, 112, 15, 42, 4, 93, 109, 24, 18, 40, 8, 113, 28, 54, 45, 12, 7, 69, 11, 81, 52, 26, 77, 102, 39, 89, 95, 32, 6, 68, 88, 29, 66, 86, 60, 34, 44, 57, 3, 73, 13, 21, 51, 50, 10, 43, 25, 1, 61, 78, 114, 82, 83, 104, 76, 47, 64, 62, 91, 20, 63, 103, 17, 94, 65, 106, 16, 36, 85, 67, 79, 84, 108, 80, 2, 71, 87, 111, 90, 58, 70, 38, 23, 72, 97, 59, 105, 110, 74, 33]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs115 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap115 : PLift (gapTotal 115 qs115 = 507) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper115 : PLift (weightTotal (gaps 115 qs115) 1 15 = 1867) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower115 : PLift (pop 15 (rowsMask (coords 115 ps115) 0) = 2899) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board115 : ∃ τ : Equiv.Perm (Fin 115), ∀ σ : Equiv.Perm (Fin 115),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 115 σ < numD 115 τ := by
  apply certify (n := 115) ps115 qs115 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap115.down,upper115.down,lower115.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps116 : List ℕ := [3, 22, 9, 6, 16, 72, 41, 40, 30, 44, 115, 80, 113, 86, 96, 18, 62, 103, 12, 84, 107, 94, 95, 106, 1, 35, 14, 24, 111, 38, 92, 82, 75, 46, 79, 34, 39, 28, 11, 7, 31, 45, 13, 51, 17, 52, 100, 76, 66, 54, 74, 101, 98, 2, 15, 10, 114, 25, 63, 77, 27, 112, 58, 69, 60, 61, 81, 48, 90, 99, 108, 89, 29, 36, 70, 19, 53, 32, 91, 42, 23, 8, 109, 33, 87, 67, 56, 55, 97, 47, 59, 78, 57, 104, 5, 71, 49, 110, 20, 37, 73, 105, 21, 64, 26, 93, 4, 50, 102, 88, 68, 43, 65, 85, 0, 83]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs116 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap116 : PLift (gapTotal 116 qs116 = 529) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper116 : PLift (weightTotal (gaps 116 qs116) 1 15 = 1867) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower116 : PLift (pop 15 (rowsMask (coords 116 ps116) 0) = 2935) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board116 : ∃ τ : Equiv.Perm (Fin 116), ∀ σ : Equiv.Perm (Fin 116),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 116 σ < numD 116 τ := by
  apply certify (n := 116) ps116 qs116 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap116.down,upper116.down,lower116.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps117 : List ℕ := [86, 68, 40, 8, 16, 83, 78, 100, 105, 55, 111, 43, 96, 91, 98, 34, 110, 108, 104, 84, 74, 38, 76, 116, 115, 2, 114, 103, 87, 77, 48, 88, 97, 109, 92, 18, 113, 19, 112, 79, 101, 99, 1, 64, 71, 46, 80, 24, 67, 73, 63, 42, 58, 89, 53, 32, 41, 50, 23, 51, 90, 37, 72, 75, 54, 13, 85, 28, 56, 25, 26, 39, 12, 81, 6, 9, 15, 0, 4, 27, 59, 11, 5, 61, 17, 52, 69, 31, 65, 22, 47, 7, 33, 66, 10, 44, 60, 14, 70, 30, 62, 36, 95, 107, 93, 20, 82, 106, 94, 29, 21, 49, 3, 35, 45, 57, 102]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs117 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap117 : PLift (gapTotal 117 qs117 = 529) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper117 : PLift (weightTotal (gaps 117 qs117) 1 15 = 1924) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower117 : PLift (pop 15 (rowsMask (coords 117 ps117) 0) = 2988) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board117 : ∃ τ : Equiv.Perm (Fin 117), ∀ σ : Equiv.Perm (Fin 117),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 117 σ < numD 117 τ := by
  apply certify (n := 117) ps117 qs117 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap117.down,upper117.down,lower117.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps118 : List ℕ := [102, 22, 111, 34, 64, 72, 29, 27, 85, 79, 83, 10, 4, 87, 107, 53, 30, 90, 5, 82, 117, 99, 15, 93, 2, 49, 116, 1, 113, 95, 56, 13, 75, 91, 63, 104, 42, 28, 58, 112, 9, 68, 109, 114, 60, 59, 71, 94, 80, 70, 6, 101, 103, 88, 66, 86, 51, 55, 45, 36, 39, 18, 25, 24, 73, 38, 7, 76, 92, 115, 50, 46, 33, 26, 69, 81, 44, 62, 21, 105, 89, 84, 35, 11, 74, 98, 23, 12, 8, 108, 97, 41, 47, 96, 57, 106, 16, 52, 20, 37, 61, 110, 54, 67, 40, 0, 3, 19, 14, 32, 78, 17, 77, 31, 48, 65, 43, 100]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs118 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap118 : PLift (gapTotal 118 qs118 = 529) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper118 : PLift (weightTotal (gaps 118 qs118) 1 15 = 1973) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower118 : PLift (pop 15 (rowsMask (coords 118 ps118) 0) = 3037) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board118 : ∃ τ : Equiv.Perm (Fin 118), ∀ σ : Equiv.Perm (Fin 118),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 118 σ < numD 118 τ := by
  apply certify (n := 118) ps118 qs118 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap118.down,upper118.down,lower118.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps119 : List ℕ := [72, 113, 74, 91, 14, 86, 42, 70, 96, 55, 67, 93, 117, 87, 116, 115, 110, 0, 58, 82, 95, 84, 101, 64, 65, 81, 61, 97, 98, 77, 80, 112, 3, 108, 103, 99, 76, 59, 9, 6, 46, 5, 109, 111, 54, 66, 40, 88, 118, 1, 52, 106, 21, 92, 25, 89, 30, 79, 56, 47, 34, 73, 48, 12, 83, 104, 36, 15, 32, 41, 78, 114, 100, 4, 35, 53, 38, 2, 75, 33, 60, 49, 11, 18, 62, 50, 16, 51, 63, 45, 102, 8, 10, 7, 44, 85, 39, 37, 68, 57, 90, 23, 43, 71, 29, 31, 105, 26, 24, 17, 19, 27, 94, 69, 13, 28, 22, 107, 20]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs119 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap119 : PLift (gapTotal 119 qs119 = 553) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper119 : PLift (weightTotal (gaps 119 qs119) 1 15 = 1973) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower119 : PLift (pop 15 (rowsMask (coords 119 ps119) 0) = 3089) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board119 : ∃ τ : Equiv.Perm (Fin 119), ∀ σ : Equiv.Perm (Fin 119),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 119 σ < numD 119 τ := by
  apply certify (n := 119) ps119 qs119 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap119.down,upper119.down,lower119.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps120 : List ℕ := [38, 76, 10, 53, 6, 45, 84, 119, 13, 69, 35, 7, 60, 18, 30, 51, 86, 103, 57, 21, 23, 12, 41, 93, 26, 15, 28, 17, 4, 64, 79, 34, 16, 55, 11, 31, 20, 113, 58, 109, 52, 24, 27, 43, 56, 46, 91, 99, 32, 54, 108, 19, 100, 2, 8, 3, 9, 72, 81, 29, 59, 44, 22, 94, 70, 1, 117, 63, 49, 82, 36, 90, 42, 87, 78, 39, 62, 5, 96, 89, 66, 77, 88, 111, 104, 95, 25, 98, 65, 118, 50, 61, 71, 33, 85, 110, 80, 116, 0, 105, 115, 107, 112, 47, 40, 48, 67, 92, 114, 14, 73, 68, 97, 75, 102, 74, 106, 83, 101, 37]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs120 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap120 : PLift (gapTotal 120 qs120 = 576) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper120 : PLift (weightTotal (gaps 120 qs120) 1 15 = 1973) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower120 : PLift (pop 15 (rowsMask (coords 120 ps120) 0) = 3161) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board120 : ∃ τ : Equiv.Perm (Fin 120), ∀ σ : Equiv.Perm (Fin 120),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 120 σ < numD 120 τ := by
  apply certify (n := 120) ps120 qs120 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap120.down,upper120.down,lower120.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps121 : List ℕ := [72, 58, 29, 92, 88, 91, 73, 86, 96, 101, 11, 51, 32, 102, 56, 106, 110, 0, 115, 42, 113, 61, 76, 87, 48, 59, 84, 95, 80, 31, 45, 89, 70, 90, 114, 52, 118, 43, 65, 100, 9, 120, 6, 82, 97, 34, 30, 83, 79, 104, 78, 99, 21, 36, 7, 112, 27, 77, 2, 71, 35, 37, 66, 75, 85, 109, 57, 68, 55, 13, 53, 1, 81, 46, 67, 19, 64, 47, 54, 111, 8, 98, 40, 12, 4, 63, 69, 14, 117, 24, 107, 62, 41, 38, 23, 93, 10, 18, 108, 116, 25, 50, 39, 60, 49, 20, 5, 26, 119, 28, 105, 22, 94, 103, 33, 74, 3, 44, 16, 17, 15]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs121 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap121 : PLift (gapTotal 121 qs121 = 552) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper121 : PLift (weightTotal (gaps 121 qs121) 1 15 = 2077) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower121 : PLift (pop 15 (rowsMask (coords 121 ps121) 0) = 3207) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board121 : ∃ τ : Equiv.Perm (Fin 121), ∀ σ : Equiv.Perm (Fin 121),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 121 σ < numD 121 τ := by
  apply certify (n := 121) ps121 qs121 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap121.down,upper121.down,lower121.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps122 : List ℕ := [25, 59, 9, 22, 29, 44, 32, 72, 21, 45, 67, 7, 10, 35, 15, 76, 4, 103, 18, 95, 3, 56, 64, 1, 79, 49, 5, 101, 94, 70, 6, 89, 88, 19, 41, 99, 42, 28, 24, 26, 77, 105, 74, 73, 16, 31, 27, 43, 58, 23, 54, 38, 55, 40, 114, 62, 36, 71, 81, 39, 65, 57, 98, 116, 0, 84, 52, 83, 30, 51, 63, 78, 113, 107, 2, 8, 60, 87, 90, 100, 82, 48, 37, 93, 86, 20, 109, 69, 102, 112, 106, 12, 47, 14, 117, 85, 46, 104, 115, 66, 68, 110, 108, 92, 75, 119, 17, 120, 50, 34, 61, 53, 11, 118, 91, 121, 13, 111, 96, 97, 33, 80]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs122 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap122 : PLift (gapTotal 122 qs122 = 576) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper122 : PLift (weightTotal (gaps 122 qs122) 1 15 = 2077) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower122 : PLift (pop 15 (rowsMask (coords 122 ps122) 0) = 3238) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board122 : ∃ τ : Equiv.Perm (Fin 122), ∀ σ : Equiv.Perm (Fin 122),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 122 σ < numD 122 τ := by
  apply certify (n := 122) ps122 qs122 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap122.down,upper122.down,lower122.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps123 : List ℕ := [97, 14, 74, 12, 11, 111, 73, 85, 76, 78, 9, 64, 30, 35, 56, 91, 110, 28, 84, 65, 72, 13, 32, 18, 37, 120, 98, 119, 80, 95, 38, 1, 5, 108, 70, 83, 118, 43, 88, 49, 51, 114, 54, 55, 93, 87, 61, 122, 79, 58, 107, 92, 10, 77, 90, 31, 16, 63, 33, 103, 112, 100, 44, 48, 115, 39, 50, 68, 81, 67, 69, 109, 60, 71, 62, 0, 75, 29, 104, 41, 82, 42, 23, 113, 4, 121, 27, 89, 117, 2, 53, 57, 86, 45, 105, 116, 40, 59, 6, 46, 106, 99, 101, 26, 47, 20, 8, 3, 21, 36, 19, 24, 94, 25, 15, 102, 66, 52, 7, 17, 34, 96, 22]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs123 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap123 : PLift (gapTotal 123 qs123 = 600) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper123 : PLift (weightTotal (gaps 123 qs123) 1 15 = 2077) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower123 : PLift (pop 15 (rowsMask (coords 123 ps123) 0) = 3298) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board123 : ∃ τ : Equiv.Perm (Fin 123), ∀ σ : Equiv.Perm (Fin 123),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 123 σ < numD 123 τ := by
  apply certify (n := 123) ps123 qs123 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap123.down,upper123.down,lower123.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps124 : List ℕ := [12, 60, 20, 103, 15, 66, 2, 26, 38, 41, 99, 7, 113, 123, 101, 31, 33, 13, 117, 34, 112, 109, 55, 93, 114, 49, 120, 32, 4, 0, 44, 42, 25, 18, 5, 98, 74, 28, 83, 35, 119, 118, 121, 72, 68, 67, 46, 122, 90, 87, 62, 57, 107, 48, 53, 45, 22, 102, 65, 43, 111, 63, 58, 39, 56, 106, 52, 104, 16, 115, 82, 81, 3, 36, 86, 69, 47, 8, 91, 105, 89, 27, 78, 84, 94, 108, 76, 116, 50, 97, 88, 21, 24, 100, 85, 11, 64, 71, 59, 73, 61, 110, 79, 30, 14, 6, 17, 19, 9, 1, 29, 51, 77, 80, 10, 95, 92, 23, 70, 75, 40, 96, 54, 37]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs124 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap124 : PLift (gapTotal 124 qs124 = 1345) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper124 : PLift (weightTotal (gaps 124 qs124) 2 15 = 3931) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower124 : PLift (pop 15 (rowsMask (coords 124 ps124) 0) = 3325) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board124 : ∃ τ : Equiv.Perm (Fin 124), ∀ σ : Equiv.Perm (Fin 124),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 124 σ < numD 124 τ := by
  apply certify (n := 124) ps124 qs124 2 15 rfl rfl (by decide) rfl (by decide)
  rw [gap124.down,upper124.down,lower124.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps125 : List ℕ := [11, 40, 123, 8, 14, 58, 27, 16, 63, 99, 39, 10, 30, 19, 56, 34, 55, 0, 3, 104, 20, 74, 50, 21, 41, 23, 59, 76, 9, 6, 13, 122, 114, 57, 24, 36, 118, 72, 44, 71, 46, 100, 25, 98, 103, 52, 62, 42, 60, 45, 81, 91, 113, 53, 69, 79, 80, 67, 18, 70, 85, 28, 1, 43, 124, 15, 29, 88, 120, 54, 112, 68, 121, 111, 31, 78, 61, 83, 51, 107, 33, 49, 108, 106, 38, 95, 66, 22, 117, 73, 47, 75, 116, 65, 37, 110, 96, 64, 105, 89, 86, 2, 87, 119, 48, 115, 82, 26, 93, 77, 109, 92, 94, 32, 101, 84, 102, 97, 7, 17, 5, 4, 12, 35, 90]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs125 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap125 : PLift (gapTotal 125 qs125 = 576) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper125 : PLift (weightTotal (gaps 125 qs125) 1 15 = 2240) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower125 : PLift (pop 15 (rowsMask (coords 125 ps125) 0) = 3409) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board125 : ∃ τ : Equiv.Perm (Fin 125), ∀ σ : Equiv.Perm (Fin 125),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 125 σ < numD 125 τ := by
  apply certify (n := 125) ps125 qs125 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap125.down,upper125.down,lower125.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps126 : List ℕ := [55, 47, 40, 107, 29, 24, 38, 113, 94, 66, 99, 111, 68, 32, 88, 79, 90, 103, 5, 95, 54, 97, 61, 93, 114, 112, 83, 108, 124, 59, 120, 57, 71, 84, 106, 98, 51, 86, 42, 75, 100, 92, 121, 20, 119, 78, 39, 102, 109, 53, 36, 49, 96, 48, 44, 45, 60, 123, 25, 101, 50, 52, 63, 10, 21, 76, 91, 122, 81, 13, 15, 87, 28, 33, 56, 65, 74, 14, 7, 105, 34, 72, 18, 27, 70, 16, 43, 30, 62, 64, 46, 12, 80, 104, 9, 11, 19, 8, 0, 69, 67, 110, 22, 4, 2, 1, 41, 117, 73, 125, 26, 3, 77, 118, 58, 6, 89, 23, 31, 85, 82, 35, 116, 37, 115, 17]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs126 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap126 : PLift (gapTotal 126 qs126 = 600) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper126 : PLift (weightTotal (gaps 126 qs126) 1 15 = 2240) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower126 : PLift (pop 15 (rowsMask (coords 126 ps126) 0) = 3460) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board126 : ∃ τ : Equiv.Perm (Fin 126), ∀ σ : Equiv.Perm (Fin 126),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 126 σ < numD 126 τ := by
  apply certify (n := 126) ps126 qs126 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap126.down,upper126.down,lower126.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps127 : List ℕ := [59, 26, 98, 124, 45, 103, 81, 92, 96, 55, 67, 32, 19, 113, 99, 4, 118, 116, 3, 104, 80, 39, 111, 30, 102, 120, 119, 18, 72, 95, 60, 105, 88, 112, 78, 91, 110, 115, 125, 94, 121, 117, 123, 101, 122, 109, 58, 65, 2, 63, 107, 61, 69, 15, 16, 84, 114, 82, 21, 97, 62, 74, 44, 79, 35, 86, 75, 87, 100, 50, 48, 53, 6, 38, 11, 9, 76, 83, 77, 41, 54, 57, 51, 108, 68, 33, 1, 13, 34, 52, 49, 22, 5, 85, 36, 0, 37, 73, 89, 93, 90, 43, 66, 71, 126, 20, 27, 106, 24, 29, 31, 40, 14, 64, 8, 70, 42, 23, 7, 17, 10, 56, 12, 47, 46, 25, 28]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs127 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap127 : PLift (gapTotal 127 qs127 = 625) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper127 : PLift (weightTotal (gaps 127 qs127) 1 15 = 2240) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower127 : PLift (pop 15 (rowsMask (coords 127 ps127) 0) = 3502) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board127 : ∃ τ : Equiv.Perm (Fin 127), ∀ σ : Equiv.Perm (Fin 127),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 127 σ < numD 127 τ := by
  apply certify (n := 127) ps127 qs127 1 15 rfl rfl (by decide) rfl (by decide)
  rw [gap127.down,upper127.down,lower127.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps128 : List ℕ := [119, 23, 24, 6, 102, 39, 12, 91, 122, 111, 125, 7, 22, 29, 3, 18, 0, 120, 62, 1, 112, 99, 2, 79, 109, 13, 14, 108, 4, 80, 121, 57, 64, 43, 28, 104, 61, 124, 55, 105, 75, 96, 69, 107, 66, 86, 35, 78, 117, 92, 53, 115, 34, 30, 103, 127, 98, 93, 76, 83, 25, 126, 74, 113, 82, 27, 15, 71, 16, 100, 88, 70, 50, 110, 77, 20, 52, 97, 94, 72, 40, 90, 32, 8, 44, 60, 59, 116, 89, 38, 114, 49, 46, 95, 47, 11, 81, 45, 5, 9, 10, 65, 36, 63, 84, 101, 85, 19, 42, 56, 106, 67, 68, 118, 48, 54, 33, 73, 41, 123, 58, 87, 31, 37, 26, 17, 51, 21]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs128 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap128 : PLift (gapTotal 128 qs128 = 1462) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper128 : PLift (weightTotal (gaps 128 qs128) 2 15 = 4113) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower128 : PLift (pop 15 (rowsMask (coords 128 ps128) 0) = 3534) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board128 : ∃ τ : Equiv.Perm (Fin 128), ∀ σ : Equiv.Perm (Fin 128),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 128 σ < numD 128 τ := by
  apply certify (n := 128) ps128 qs128 2 15 rfl rfl (by decide) rfl (by decide)
  rw [gap128.down,upper128.down,lower128.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps129 : List ℕ := [12, 102, 119, 8, 122, 81, 21, 50, 52, 55, 41, 32, 97, 35, 112, 19, 58, 0, 68, 6, 69, 39, 2, 18, 115, 46, 42, 15, 105, 73, 22, 104, 30, 43, 125, 99, 40, 25, 48, 120, 34, 5, 10, 124, 110, 87, 109, 126, 26, 103, 91, 53, 84, 33, 82, 89, 108, 59, 75, 77, 16, 7, 20, 76, 36, 14, 88, 78, 31, 61, 80, 86, 98, 71, 57, 66, 54, 83, 101, 127, 113, 28, 23, 72, 56, 95, 96, 51, 11, 9, 63, 49, 111, 65, 67, 116, 60, 13, 85, 92, 17, 70, 114, 79, 62, 107, 100, 74, 24, 128, 121, 27, 45, 64, 38, 1, 118, 94, 47, 90, 3, 44, 37, 106, 93, 123, 4, 117, 29]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs129 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap129 : PLift (gapTotal 129 qs129 = 1497) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper129 : PLift (weightTotal (gaps 129 qs129) 2 16 = 4153) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower129 : PLift (pop 16 (rowsMask (coords 129 ps129) 0) = 3590) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board129 : ∃ τ : Equiv.Perm (Fin 129), ∀ σ : Equiv.Perm (Fin 129),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 129 σ < numD 129 τ := by
  apply certify (n := 129) ps129 qs129 2 16 rfl rfl (by decide) rfl (by decide)
  rw [gap129.down,upper129.down,lower129.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps130 : List ℕ := [34, 14, 63, 67, 32, 99, 43, 37, 21, 69, 38, 55, 113, 33, 3, 18, 0, 65, 5, 49, 39, 15, 4, 93, 57, 54, 26, 85, 51, 80, 16, 83, 25, 71, 68, 8, 42, 9, 46, 40, 114, 78, 121, 126, 119, 73, 118, 47, 44, 84, 24, 7, 27, 52, 75, 23, 103, 2, 19, 45, 36, 35, 81, 87, 10, 100, 124, 41, 29, 120, 59, 94, 56, 70, 96, 50, 92, 30, 115, 122, 90, 116, 76, 61, 102, 60, 129, 22, 62, 109, 13, 53, 82, 117, 88, 79, 98, 64, 110, 31, 58, 91, 101, 127, 112, 66, 125, 105, 11, 48, 128, 111, 6, 20, 86, 108, 106, 72, 104, 95, 97, 107, 89, 74, 28, 17, 12, 1, 123, 77]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs130 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap130 : PLift (gapTotal 130 qs130 = 676) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper130 : PLift (weightTotal (gaps 130 qs130) 1 16 = 2290) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower130 : PLift (pop 16 (rowsMask (coords 130 ps130) 0) = 3671) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board130 : ∃ τ : Equiv.Perm (Fin 130), ∀ σ : Equiv.Perm (Fin 130),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 130 σ < numD 130 τ := by
  apply certify (n := 130) ps130 qs130 1 16 rfl rfl (by decide) rfl (by decide)
  rw [gap130.down,upper130.down,lower130.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps131 : List ℕ := [12, 40, 24, 8, 122, 37, 126, 28, 22, 106, 13, 23, 111, 33, 56, 29, 10, 2, 3, 110, 78, 70, 76, 18, 17, 46, 14, 66, 19, 32, 71, 48, 114, 51, 1, 83, 99, 53, 45, 47, 57, 5, 9, 127, 7, 34, 58, 123, 4, 62, 49, 85, 21, 88, 16, 84, 61, 82, 30, 39, 64, 35, 103, 93, 118, 121, 68, 129, 75, 74, 25, 52, 100, 115, 38, 91, 130, 43, 102, 79, 86, 15, 87, 97, 105, 26, 109, 125, 112, 104, 128, 67, 6, 107, 65, 73, 27, 59, 54, 113, 90, 108, 89, 96, 98, 42, 11, 31, 117, 81, 50, 124, 92, 41, 120, 94, 60, 119, 116, 80, 36, 69, 77, 55, 63, 101, 72, 44, 95, 0, 20]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs131 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap131 : PLift (gapTotal 131 qs131 = 676) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper131 : PLift (weightTotal (gaps 131 qs131) 1 16 = 2349) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower131 : PLift (pop 16 (rowsMask (coords 131 ps131) 0) = 3707) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board131 : ∃ τ : Equiv.Perm (Fin 131), ∀ σ : Equiv.Perm (Fin 131),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 131 σ < numD 131 τ := by
  apply certify (n := 131) ps131 qs131 1 16 rfl rfl (by decide) rfl (by decide)
  rw [gap131.down,upper131.down,lower131.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps132 : List ℕ := [84, 22, 55, 6, 12, 46, 53, 76, 54, 20, 8, 7, 11, 28, 3, 18, 39, 29, 125, 58, 112, 40, 15, 117, 62, 34, 79, 32, 14, 87, 10, 78, 25, 82, 68, 52, 91, 63, 70, 61, 35, 129, 121, 110, 9, 109, 27, 60, 118, 23, 106, 4, 49, 65, 48, 45, 0, 37, 19, 31, 90, 126, 50, 43, 64, 96, 75, 105, 57, 107, 99, 69, 44, 77, 83, 111, 41, 74, 80, 123, 115, 59, 131, 127, 120, 93, 66, 113, 36, 16, 67, 30, 86, 92, 72, 104, 95, 38, 47, 124, 73, 97, 13, 130, 51, 102, 42, 108, 116, 94, 56, 5, 119, 81, 128, 88, 24, 101, 122, 17, 2, 100, 71, 33, 98, 85, 89, 1, 114, 26, 103, 21]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs132 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap132 : PLift (gapTotal 132 qs132 = 702) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper132 : PLift (weightTotal (gaps 132 qs132) 1 16 = 2349) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower132 : PLift (pop 16 (rowsMask (coords 132 ps132) 0) = 3758) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board132 : ∃ τ : Equiv.Perm (Fin 132), ∀ σ : Equiv.Perm (Fin 132),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 132 σ < numD 132 τ := by
  apply certify (n := 132) ps132 qs132 1 16 rfl rfl (by decide) rfl (by decide)
  rw [gap132.down,upper132.down,lower132.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps133 : List ℕ := [48, 108, 70, 97, 75, 105, 6, 99, 125, 55, 2, 32, 126, 131, 92, 34, 110, 0, 104, 128, 28, 80, 111, 53, 115, 61, 84, 132, 76, 113, 118, 122, 114, 77, 95, 121, 98, 43, 119, 22, 116, 5, 101, 52, 65, 44, 15, 91, 85, 83, 8, 45, 21, 82, 100, 58, 127, 36, 67, 35, 107, 123, 109, 74, 124, 18, 50, 37, 25, 96, 9, 90, 87, 46, 30, 78, 54, 63, 64, 69, 93, 51, 23, 73, 47, 86, 60, 31, 39, 81, 103, 68, 117, 33, 12, 62, 29, 120, 130, 88, 1, 4, 40, 112, 13, 59, 10, 26, 24, 16, 19, 72, 94, 57, 38, 129, 102, 49, 7, 17, 20, 41, 27, 106, 89, 66, 42, 11, 56, 79, 14, 3, 71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs133 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap133 : PLift (gapTotal 133 qs133 = 703) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper133 : PLift (weightTotal (gaps 133 qs133) 1 16 = 2402) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower133 : PLift (pop 16 (rowsMask (coords 133 ps133) 0) = 3809) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board133 : ∃ τ : Equiv.Perm (Fin 133), ∀ σ : Equiv.Perm (Fin 133),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 133 σ < numD 133 τ := by
  apply certify (n := 133) ps133 qs133 1 16 rfl rfl (by decide) rfl (by decide)
  rw [gap133.down,upper133.down,lower133.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps134 : List ℕ := [16, 30, 19, 27, 8, 52, 10, 26, 67, 49, 99, 121, 113, 107, 3, 5, 0, 103, 28, 70, 112, 66, 7, 24, 45, 94, 21, 18, 89, 76, 33, 35, 62, 29, 42, 68, 106, 104, 46, 97, 119, 4, 39, 43, 108, 114, 54, 78, 75, 65, 118, 101, 36, 73, 72, 69, 122, 50, 98, 61, 37, 20, 115, 125, 100, 12, 88, 57, 87, 51, 93, 17, 56, 64, 77, 71, 116, 15, 105, 80, 124, 85, 44, 34, 74, 92, 90, 127, 58, 63, 41, 109, 123, 126, 133, 132, 84, 6, 55, 91, 128, 14, 79, 130, 59, 120, 83, 111, 102, 117, 48, 53, 129, 13, 9, 96, 32, 23, 82, 38, 86, 95, 60, 81, 11, 40, 2, 1, 22, 131, 31, 47, 25, 110]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs134 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap134 : PLift (gapTotal 134 qs134 = 1694) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper134 : PLift (weightTotal (gaps 134 qs134) 2 16 = 4298) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower134 : PLift (pop 16 (rowsMask (coords 134 ps134) 0) = 3866) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board134 : ∃ τ : Equiv.Perm (Fin 134), ∀ σ : Equiv.Perm (Fin 134),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 134 σ < numD 134 τ := by
  apply certify (n := 134) ps134 qs134 2 16 rfl rfl (by decide) rfl (by decide)
  rw [gap134.down,upper134.down,lower134.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps135 : List ℕ := [125, 9, 5, 8, 61, 102, 13, 25, 52, 55, 100, 74, 30, 101, 19, 34, 110, 0, 53, 127, 113, 44, 117, 97, 115, 109, 132, 98, 126, 123, 45, 28, 69, 108, 116, 14, 36, 95, 43, 133, 6, 84, 41, 124, 94, 51, 112, 42, 120, 83, 130, 47, 82, 22, 15, 89, 131, 62, 2, 128, 96, 57, 59, 27, 118, 75, 99, 48, 114, 93, 81, 35, 72, 119, 67, 134, 91, 77, 12, 20, 92, 49, 23, 105, 4, 73, 66, 80, 79, 54, 65, 46, 50, 37, 16, 111, 78, 31, 1, 60, 90, 64, 18, 85, 63, 76, 122, 26, 24, 88, 21, 10, 39, 33, 70, 129, 17, 107, 71, 86, 58, 56, 3, 106, 32, 38, 121, 11, 29, 40, 68, 103, 87, 104, 7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs135 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap135 : PLift (gapTotal 135 qs135 = 1712) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper135 : PLift (weightTotal (gaps 135 qs135) 2 16 = 4384) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower135 : PLift (pop 16 (rowsMask (coords 135 ps135) 0) = 3910) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board135 : ∃ τ : Equiv.Perm (Fin 135), ∀ σ : Equiv.Perm (Fin 135),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 135 σ < numD 135 τ := by
  apply certify (n := 135) ps135 qs135 2 16 rfl rfl (by decide) rfl (by decide)
  rw [gap135.down,upper135.down,lower135.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps136 : List ℕ := [86, 71, 9, 135, 101, 75, 56, 26, 57, 74, 99, 58, 61, 17, 117, 41, 68, 0, 111, 22, 102, 107, 113, 132, 114, 49, 45, 32, 46, 94, 127, 108, 130, 8, 10, 47, 84, 95, 89, 112, 44, 72, 121, 118, 39, 60, 106, 119, 64, 53, 129, 67, 93, 69, 96, 104, 133, 128, 62, 78, 76, 120, 21, 63, 31, 109, 83, 81, 116, 38, 122, 115, 87, 80, 100, 50, 25, 88, 55, 124, 131, 59, 123, 90, 103, 134, 70, 42, 97, 73, 98, 48, 11, 66, 85, 52, 34, 5, 20, 33, 82, 16, 79, 91, 36, 30, 13, 19, 3, 40, 12, 7, 6, 126, 65, 54, 15, 23, 18, 27, 29, 35, 92, 37, 28, 77, 51, 1, 43, 105, 125, 4, 2, 110, 14, 24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs136 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap136 : PLift (gapTotal 136 qs136 = 702) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper136 : PLift (weightTotal (gaps 136 qs136) 1 16 = 2579) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower136 : PLift (pop 16 (rowsMask (coords 136 ps136) 0) = 3993) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board136 : ∃ τ : Equiv.Perm (Fin 136), ∀ σ : Equiv.Perm (Fin 136),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 136 σ < numD 136 τ := by
  apply certify (n := 136) ps136 qs136 1 16 rfl rfl (by decide) rfl (by decide)
  rw [gap136.down,upper136.down,lower136.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps137 : List ℕ := [37, 10, 126, 110, 21, 104, 119, 85, 96, 36, 19, 32, 30, 35, 56, 24, 28, 34, 3, 71, 31, 9, 20, 46, 6, 14, 8, 15, 39, 1, 40, 22, 114, 64, 127, 51, 118, 66, 42, 82, 83, 57, 76, 11, 7, 12, 111, 107, 33, 68, 4, 69, 52, 47, 72, 17, 65, 26, 75, 89, 53, 59, 2, 23, 124, 13, 44, 5, 87, 78, 16, 109, 113, 88, 77, 27, 50, 84, 48, 55, 103, 74, 115, 122, 105, 92, 135, 136, 81, 99, 90, 93, 106, 97, 43, 38, 100, 129, 67, 123, 62, 73, 108, 94, 131, 70, 60, 116, 0, 41, 112, 132, 125, 91, 80, 58, 102, 98, 133, 120, 130, 79, 134, 121, 63, 86, 18, 61, 29, 54, 101, 128, 49, 25, 95, 45, 117]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs137 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap137 : PLift (gapTotal 137 qs137 = 729) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper137 : PLift (weightTotal (gaps 137 qs137) 1 16 = 2579) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower137 : PLift (pop 16 (rowsMask (coords 137 ps137) 0) = 4052) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board137 : ∃ τ : Equiv.Perm (Fin 137), ∀ σ : Equiv.Perm (Fin 137),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 137 σ < numD 137 τ := by
  apply certify (n := 137) ps137 qs137 1 16 rfl rfl (by decide) rfl (by decide)
  rw [gap137.down,upper137.down,lower137.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps138 : List ℕ := [11, 40, 9, 23, 51, 92, 43, 109, 20, 69, 26, 68, 113, 34, 3, 56, 132, 104, 80, 30, 31, 1, 35, 13, 88, 128, 70, 87, 52, 137, 15, 57, 14, 25, 42, 98, 58, 120, 66, 110, 44, 22, 38, 32, 2, 127, 53, 78, 116, 122, 0, 28, 85, 71, 126, 45, 79, 50, 105, 49, 76, 90, 7, 61, 36, 29, 27, 117, 65, 74, 55, 21, 24, 130, 95, 12, 60, 41, 63, 112, 83, 6, 10, 46, 101, 96, 19, 64, 77, 134, 82, 111, 84, 18, 5, 67, 75, 136, 123, 16, 133, 115, 59, 48, 106, 93, 91, 37, 73, 86, 54, 99, 135, 118, 102, 4, 100, 124, 39, 72, 108, 131, 62, 125, 97, 17, 89, 119, 121, 103, 107, 94, 81, 114, 47, 129, 8, 33]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs138 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap138 : PLift (gapTotal 138 qs138 = 2733) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper138 : PLift (weightTotal (gaps 138 qs138) 3 16 = 6723) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower138 : PLift (pop 16 (rowsMask (coords 138 ps138) 0) = 4073) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board138 : ∃ τ : Equiv.Perm (Fin 138), ∀ σ : Equiv.Perm (Fin 138),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 138 σ < numD 138 τ := by
  apply certify (n := 138) ps138 qs138 3 16 rfl rfl (by decide) rfl (by decide)
  rw [gap138.down,upper138.down,lower138.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps139 : List ℕ := [92, 112, 74, 0, 14, 63, 95, 119, 5, 3, 6, 32, 33, 35, 56, 138, 110, 8, 109, 125, 113, 115, 132, 61, 81, 54, 131, 15, 18, 77, 94, 91, 89, 25, 39, 133, 40, 123, 59, 100, 121, 106, 97, 99, 118, 108, 88, 72, 84, 55, 44, 19, 47, 137, 79, 49, 4, 38, 68, 122, 76, 70, 136, 53, 124, 101, 48, 116, 86, 52, 69, 37, 82, 10, 7, 105, 96, 98, 36, 80, 66, 103, 28, 60, 22, 41, 93, 129, 117, 114, 87, 13, 1, 43, 9, 75, 127, 73, 130, 24, 90, 58, 111, 126, 29, 20, 57, 26, 78, 128, 2, 27, 83, 64, 120, 85, 102, 107, 46, 17, 34, 67, 12, 16, 30, 62, 21, 65, 31, 135, 104, 23, 71, 11, 50, 51, 45, 134, 42]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs139 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap139 : PLift (gapTotal 139 qs139 = 1730) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper139 : PLift (weightTotal (gaps 139 qs139) 2 16 = 4803) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower139 : PLift (pop 16 (rowsMask (coords 139 ps139) 0) = 4150) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board139 : ∃ τ : Equiv.Perm (Fin 139), ∀ σ : Equiv.Perm (Fin 139),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 139 σ < numD 139 τ := by
  apply certify (n := 139) ps139 qs139 2 16 rfl rfl (by decide) rfl (by decide)
  rw [gap139.down,upper139.down,lower139.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps140 : List ℕ := [96, 35, 9, 18, 106, 47, 46, 26, 86, 43, 74, 11, 36, 63, 3, 100, 4, 24, 55, 95, 112, 65, 91, 13, 64, 17, 83, 31, 32, 39, 72, 1, 69, 49, 44, 98, 23, 108, 0, 92, 102, 25, 76, 109, 38, 70, 21, 103, 15, 5, 42, 62, 56, 29, 126, 60, 40, 135, 41, 27, 54, 101, 71, 57, 139, 75, 137, 81, 115, 51, 66, 45, 93, 119, 67, 88, 117, 77, 16, 53, 68, 133, 78, 59, 122, 134, 107, 116, 114, 138, 58, 33, 20, 104, 7, 73, 80, 94, 22, 90, 61, 129, 99, 130, 30, 136, 125, 89, 111, 127, 6, 52, 50, 118, 128, 121, 97, 85, 82, 123, 120, 132, 79, 37, 110, 8, 19, 14, 48, 131, 124, 2, 87, 28, 34, 105, 84, 12, 113, 10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs140 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap140 : PLift (gapTotal 140 qs140 = 784) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper140 : PLift (weightTotal (gaps 140 qs140) 1 16 = 2641) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower140 : PLift (pop 16 (rowsMask (coords 140 ps140) 0) = 4214) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board140 : ∃ τ : Equiv.Perm (Fin 140), ∀ σ : Equiv.Perm (Fin 140),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 140 σ < numD 140 τ := by
  apply certify (n := 140) ps140 qs140 1 16 rfl rfl (by decide) rfl (by decide)
  rw [gap140.down,upper140.down,lower140.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps141 : List ℕ := [107, 140, 139, 119, 14, 86, 137, 83, 134, 136, 112, 133, 82, 125, 104, 91, 122, 73, 70, 113, 132, 12, 76, 74, 54, 96, 80, 90, 131, 108, 89, 92, 121, 95, 48, 1, 129, 103, 130, 60, 106, 105, 16, 127, 58, 36, 115, 0, 28, 111, 93, 84, 79, 47, 20, 56, 18, 44, 99, 59, 98, 120, 97, 75, 8, 5, 33, 66, 4, 25, 69, 64, 123, 78, 94, 102, 61, 101, 100, 35, 55, 135, 3, 128, 114, 17, 31, 81, 24, 77, 9, 6, 10, 63, 30, 71, 40, 41, 13, 57, 88, 67, 49, 53, 87, 38, 2, 26, 51, 138, 19, 27, 50, 62, 42, 109, 110, 15, 21, 34, 118, 46, 39, 7, 52, 43, 72, 11, 29, 85, 68, 22, 116, 23, 124, 45, 37, 117, 32, 126, 65]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs141 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap141 : PLift (gapTotal 141 qs141 = 785) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper141 : PLift (weightTotal (gaps 141 qs141) 1 16 = 2700) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower141 : PLift (pop 16 (rowsMask (coords 141 ps141) 0) = 4285) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board141 : ∃ τ : Equiv.Perm (Fin 141), ∀ σ : Equiv.Perm (Fin 141),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 141 σ < numD 141 τ := by
  apply certify (n := 141) ps141 qs141 1 16 rfl rfl (by decide) rfl (by decide)
  rw [gap141.down,upper141.down,lower141.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps142 : List ℕ := [96, 43, 9, 0, 141, 47, 136, 26, 21, 28, 15, 10, 17, 34, 3, 2, 32, 35, 5, 18, 112, 48, 135, 93, 63, 20, 23, 52, 65, 103, 82, 57, 133, 102, 25, 94, 42, 16, 27, 88, 44, 78, 45, 126, 41, 46, 19, 69, 139, 8, 86, 49, 140, 24, 70, 36, 75, 50, 30, 31, 76, 6, 124, 56, 74, 89, 106, 59, 73, 115, 121, 111, 130, 37, 85, 11, 13, 64, 127, 62, 61, 29, 38, 39, 95, 132, 7, 51, 114, 81, 83, 105, 58, 104, 22, 113, 138, 12, 53, 107, 14, 120, 116, 60, 40, 108, 125, 118, 79, 66, 68, 80, 129, 101, 90, 54, 71, 134, 87, 123, 128, 72, 109, 137, 119, 98, 91, 1, 99, 131, 84, 77, 92, 110, 97, 117, 122, 33, 4, 100, 67, 55]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs142 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap142 : PLift (gapTotal 142 qs142 = 1824) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper142 : PLift (weightTotal (gaps 142 qs142) 2 16 = 4959) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower142 : PLift (pop 16 (rowsMask (coords 142 ps142) 0) = 4325) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board142 : ∃ τ : Equiv.Perm (Fin 142), ∀ σ : Equiv.Perm (Fin 142),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 142 σ < numD 142 τ := by
  apply certify (n := 142) ps142 qs142 2 16 rfl rfl (by decide) rfl (by decide)
  rw [gap142.down,upper142.down,lower142.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps143 : List ℕ := [21, 41, 75, 130, 14, 125, 137, 132, 33, 129, 9, 113, 117, 25, 5, 34, 22, 0, 3, 126, 135, 93, 51, 18, 120, 73, 11, 118, 133, 123, 136, 32, 114, 36, 53, 31, 92, 95, 111, 138, 121, 122, 74, 127, 20, 134, 40, 68, 107, 4, 81, 128, 87, 15, 106, 52, 97, 82, 70, 42, 47, 79, 10, 56, 54, 64, 62, 142, 13, 119, 98, 100, 1, 43, 76, 90, 67, 37, 89, 99, 131, 30, 69, 39, 44, 48, 141, 38, 84, 65, 83, 103, 58, 19, 60, 88, 63, 2, 109, 12, 112, 102, 16, 28, 27, 26, 96, 35, 24, 49, 108, 66, 94, 115, 71, 50, 6, 61, 77, 17, 139, 86, 59, 23, 85, 124, 110, 7, 29, 105, 55, 80, 104, 72, 46, 8, 45, 91, 78, 140, 116, 101, 57]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs143 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap143 : PLift (gapTotal 143 qs143 = 1824) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper143 : PLift (weightTotal (gaps 143 qs143) 2 16 = 5079) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower143 : PLift (pop 16 (rowsMask (coords 143 ps143) 0) = 4381) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board143 : ∃ τ : Equiv.Perm (Fin 143), ∀ σ : Equiv.Perm (Fin 143),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 143 σ < numD 143 τ := by
  apply certify (n := 143) ps143 qs143 2 16 rfl rfl (by decide) rfl (by decide)
  rw [gap143.down,upper143.down,lower143.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps144 : List ℕ := [16, 137, 9, 58, 141, 123, 136, 83, 21, 113, 142, 134, 119, 116, 99, 126, 23, 103, 5, 31, 112, 129, 15, 52, 94, 122, 28, 109, 82, 118, 135, 120, 20, 104, 81, 115, 107, 72, 49, 140, 111, 76, 30, 95, 105, 93, 44, 25, 73, 92, 87, 90, 6, 85, 42, 57, 121, 88, 125, 2, 55, 70, 84, 96, 139, 127, 3, 56, 45, 133, 117, 101, 46, 80, 39, 100, 124, 102, 86, 61, 98, 51, 50, 60, 33, 77, 27, 132, 24, 138, 75, 12, 32, 19, 114, 68, 18, 0, 43, 41, 13, 4, 108, 130, 71, 26, 47, 40, 89, 66, 63, 53, 34, 7, 128, 64, 106, 36, 91, 110, 38, 8, 74, 37, 11, 17, 35, 1, 48, 131, 65, 67, 143, 29, 54, 78, 79, 59, 69, 10, 22, 97, 14, 62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs144 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap144 : PLift (gapTotal 144 qs144 = 784) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper144 : PLift (weightTotal (gaps 144 qs144) 1 16 = 2881) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower144 : PLift (pop 16 (rowsMask (coords 144 ps144) 0) = 4456) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board144 : ∃ τ : Equiv.Perm (Fin 144), ∀ σ : Equiv.Perm (Fin 144),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 144 σ < numD 144 τ := by
  apply certify (n := 144) ps144 qs144 1 16 rfl rfl (by decide) rfl (by decide)
  rw [gap144.down,upper144.down,lower144.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps145 : List ℕ := [117, 98, 131, 101, 134, 108, 137, 127, 119, 97, 4, 140, 86, 35, 72, 34, 36, 139, 89, 126, 85, 73, 123, 122, 115, 143, 84, 111, 57, 100, 136, 121, 114, 144, 118, 87, 88, 132, 125, 120, 28, 133, 8, 92, 66, 90, 46, 41, 67, 81, 47, 99, 102, 78, 58, 135, 142, 56, 2, 113, 32, 107, 141, 138, 60, 49, 62, 83, 124, 128, 26, 109, 116, 104, 112, 6, 50, 38, 18, 45, 110, 76, 23, 0, 24, 13, 74, 94, 31, 68, 77, 30, 10, 37, 59, 130, 21, 39, 52, 15, 79, 20, 7, 44, 1, 51, 82, 5, 106, 25, 11, 9, 96, 17, 19, 129, 43, 75, 61, 93, 55, 65, 12, 27, 63, 3, 69, 80, 42, 48, 71, 70, 22, 16, 91, 33, 29, 105, 95, 53, 64, 40, 103, 54, 14]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs145 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap145 : PLift (gapTotal 145 qs145 = 784) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper145 : PLift (weightTotal (gaps 145 qs145) 1 16 = 2940) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower145 : PLift (pop 16 (rowsMask (coords 145 ps145) 0) = 4550) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board145 : ∃ τ : Equiv.Perm (Fin 145), ∀ σ : Equiv.Perm (Fin 145),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 145 σ < numD 145 τ := by
  apply certify (n := 145) ps145 qs145 1 16 rfl rfl (by decide) rfl (by decide)
  rw [gap145.down,upper145.down,lower145.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps146 : List ℕ := [0, 22, 32, 141, 82, 67, 86, 26, 126, 75, 60, 53, 113, 34, 137, 20, 52, 46, 5, 21, 64, 87, 15, 93, 36, 91, 69, 19, 25, 28, 44, 39, 31, 12, 8, 16, 42, 30, 50, 97, 7, 13, 88, 77, 38, 6, 27, 14, 78, 43, 4, 57, 99, 63, 116, 29, 2, 17, 118, 18, 35, 140, 106, 98, 71, 59, 73, 136, 3, 115, 40, 90, 47, 95, 56, 143, 48, 96, 74, 135, 79, 58, 65, 49, 94, 130, 110, 108, 41, 9, 72, 83, 122, 138, 24, 111, 139, 92, 144, 114, 61, 33, 134, 117, 70, 81, 125, 51, 107, 102, 68, 66, 129, 112, 128, 54, 89, 23, 85, 121, 131, 100, 84, 37, 109, 101, 76, 1, 80, 120, 145, 45, 124, 127, 123, 105, 11, 133, 104, 10, 103, 55, 142, 119, 132, 62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs146 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap146 : PLift (gapTotal 146 qs146 = 1902) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper146 : PLift (weightTotal (gaps 146 qs146) 2 16 = 5284) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower146 : PLift (pop 16 (rowsMask (coords 146 ps146) 0) = 4565) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board146 : ∃ τ : Equiv.Perm (Fin 146), ∀ σ : Equiv.Perm (Fin 146),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 146 σ < numD 146 τ := by
  apply certify (n := 146) ps146 qs146 2 16 rfl rfl (by decide) rfl (by decide)
  rw [gap146.down,upper146.down,lower146.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps147 : List ℕ := [118, 129, 134, 125, 144, 86, 135, 123, 51, 104, 15, 98, 141, 67, 112, 122, 143, 81, 1, 126, 113, 43, 116, 117, 93, 124, 84, 136, 111, 29, 133, 110, 128, 89, 41, 132, 114, 109, 34, 91, 22, 130, 69, 97, 127, 53, 140, 63, 99, 100, 108, 72, 101, 6, 11, 23, 4, 121, 145, 8, 105, 106, 30, 60, 42, 137, 27, 37, 85, 25, 119, 115, 58, 66, 107, 96, 103, 76, 10, 32, 138, 54, 50, 68, 2, 44, 64, 139, 142, 78, 83, 92, 21, 79, 13, 47, 57, 82, 40, 28, 55, 131, 80, 65, 52, 20, 7, 75, 74, 5, 19, 9, 3, 35, 61, 16, 56, 18, 77, 17, 59, 46, 12, 38, 120, 24, 0, 45, 87, 48, 71, 62, 95, 73, 26, 70, 90, 49, 146, 31, 94, 102, 88, 36, 14, 39, 33]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs147 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap147 : PLift (gapTotal 147 qs147 = 1922) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper147 : PLift (weightTotal (gaps 147 qs147) 2 16 = 5356) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower147 : PLift (pop 16 (rowsMask (coords 147 ps147) 0) = 4623) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board147 : ∃ τ : Equiv.Perm (Fin 147), ∀ σ : Equiv.Perm (Fin 147),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 147 σ < numD 147 τ := by
  apply certify (n := 147) ps147 qs147 2 16 rfl rfl (by decide) rfl (by decide)
  rw [gap147.down,upper147.down,lower147.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps148 : List ℕ := [30, 7, 9, 82, 32, 120, 111, 74, 131, 128, 142, 108, 113, 89, 87, 99, 18, 103, 44, 91, 112, 65, 15, 13, 134, 4, 129, 114, 140, 144, 147, 59, 25, 45, 95, 98, 42, 124, 104, 130, 78, 43, 136, 49, 19, 24, 22, 80, 86, 62, 133, 70, 125, 100, 109, 141, 17, 72, 56, 12, 81, 135, 1, 145, 139, 51, 11, 118, 117, 83, 92, 75, 97, 126, 2, 52, 37, 132, 6, 90, 143, 58, 76, 94, 77, 137, 138, 67, 110, 101, 127, 47, 71, 116, 50, 123, 119, 27, 48, 96, 61, 34, 63, 93, 40, 66, 85, 57, 68, 88, 146, 84, 31, 55, 115, 54, 106, 23, 105, 41, 122, 39, 69, 29, 28, 64, 3, 73, 53, 21, 26, 102, 35, 8, 60, 33, 107, 14, 46, 10, 5, 79, 0, 36, 20, 38, 16, 121]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs148 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap148 : PLift (gapTotal 148 qs148 = 3083) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper148 : PLift (weightTotal (gaps 148 qs148) 3 16 = 7768) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower148 : PLift (pop 16 (rowsMask (coords 148 ps148) 0) = 4654) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board148 : ∃ τ : Equiv.Perm (Fin 148), ∀ σ : Equiv.Perm (Fin 148),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 148 σ < numD 148 τ := by
  apply certify (n := 148) ps148 qs148 3 16 rfl rfl (by decide) rfl (by decide)
  rw [gap148.down,upper148.down,lower148.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps149 : List ℕ := [115, 95, 138, 1, 144, 143, 12, 85, 30, 8, 101, 140, 93, 87, 117, 128, 113, 0, 92, 126, 96, 110, 56, 148, 78, 111, 9, 72, 88, 77, 120, 28, 114, 108, 146, 36, 139, 137, 102, 116, 121, 5, 127, 118, 145, 53, 100, 83, 54, 69, 48, 99, 18, 3, 16, 66, 130, 104, 70, 103, 80, 55, 98, 112, 119, 107, 13, 142, 123, 125, 41, 67, 51, 60, 22, 84, 79, 122, 73, 74, 106, 64, 58, 75, 42, 40, 141, 6, 136, 91, 47, 82, 132, 2, 105, 44, 57, 89, 50, 90, 61, 131, 62, 63, 21, 26, 23, 20, 4, 7, 133, 27, 94, 81, 65, 86, 46, 134, 34, 17, 59, 76, 15, 38, 10, 45, 35, 11, 29, 25, 37, 39, 71, 33, 32, 24, 49, 129, 135, 68, 31, 52, 19, 43, 14, 109, 147, 124, 97]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs149 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap149 : PLift (gapTotal 149 qs149 = 1982) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper149 : PLift (weightTotal (gaps 149 qs149) 2 16 = 5471) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower149 : PLift (pop 16 (rowsMask (coords 149 ps149) 0) = 4739) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board149 : ∃ τ : Equiv.Perm (Fin 149), ∀ σ : Equiv.Perm (Fin 149),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 149 σ < numD 149 τ := by
  apply certify (n := 149) ps149 qs149 2 16 rfl rfl (by decide) rfl (by decide)
  rw [gap149.down,upper149.down,lower149.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps150 : List ℕ := [112, 22, 87, 6, 130, 88, 74, 148, 145, 69, 99, 67, 113, 131, 1, 122, 95, 111, 5, 134, 34, 138, 124, 147, 126, 49, 140, 143, 135, 91, 54, 79, 25, 137, 101, 86, 75, 120, 103, 56, 13, 107, 77, 72, 40, 3, 27, 132, 98, 58, 96, 38, 146, 29, 109, 36, 121, 48, 106, 115, 76, 104, 71, 62, 139, 136, 117, 142, 102, 83, 123, 26, 81, 100, 73, 92, 133, 65, 89, 94, 57, 59, 39, 60, 118, 68, 119, 116, 84, 90, 4, 12, 93, 97, 24, 43, 2, 45, 149, 78, 33, 53, 15, 41, 80, 52, 129, 17, 55, 11, 35, 66, 9, 110, 128, 10, 47, 105, 31, 127, 63, 42, 82, 37, 28, 30, 32, 51, 19, 44, 141, 114, 23, 85, 64, 70, 16, 61, 125, 50, 0, 7, 18, 14, 20, 46, 21, 8, 108, 144]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs150 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap150 : PLift (gapTotal 150 qs150 = 2002) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper150 : PLift (weightTotal (gaps 150 qs150) 2 16 = 5542) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower150 : PLift (pop 16 (rowsMask (coords 150 ps150) 0) = 4796) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board150 : ∃ τ : Equiv.Perm (Fin 150), ∀ σ : Equiv.Perm (Fin 150),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 150 σ < numD 150 τ := by
  apply certify (n := 150) ps150 qs150 2 16 rfl rfl (by decide) rfl (by decide)
  rw [gap150.down,upper150.down,lower150.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps151 : List ℕ := [90, 40, 15, 8, 144, 47, 12, 23, 13, 42, 99, 140, 32, 35, 56, 34, 143, 0, 18, 84, 73, 124, 132, 26, 61, 75, 55, 17, 19, 77, 24, 3, 29, 111, 33, 133, 80, 43, 125, 120, 121, 5, 101, 127, 30, 57, 95, 72, 6, 2, 4, 54, 87, 147, 45, 46, 36, 79, 142, 76, 58, 70, 103, 106, 49, 94, 60, 51, 81, 85, 27, 134, 107, 115, 31, 9, 113, 37, 67, 66, 48, 100, 93, 52, 123, 136, 116, 139, 71, 117, 105, 74, 10, 50, 138, 39, 86, 69, 92, 108, 102, 128, 68, 38, 82, 20, 53, 146, 63, 16, 89, 28, 91, 65, 78, 129, 126, 1, 7, 150, 114, 145, 137, 22, 148, 11, 83, 112, 131, 64, 141, 62, 98, 41, 88, 96, 104, 44, 109, 14, 135, 97, 149, 118, 110, 130, 119, 21, 122, 59, 25]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs151 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap151 : PLift (gapTotal 151 qs151 = 4223) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper151 : PLift (weightTotal (gaps 151 qs151) 4 16 = 10847) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower151 : PLift (pop 16 (rowsMask (coords 151 ps151) 0) = 4829) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board151 : ∃ τ : Equiv.Perm (Fin 151), ∀ σ : Equiv.Perm (Fin 151),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 151 σ < numD 151 τ := by
  apply certify (n := 151) ps151 qs151 4 16 rfl rfl (by decide) rfl (by decide)
  rw [gap151.down,upper151.down,lower151.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps152 : List ℕ := [86, 22, 9, 8, 13, 117, 150, 130, 133, 134, 84, 123, 113, 55, 3, 142, 0, 71, 148, 112, 124, 87, 15, 93, 114, 115, 143, 74, 132, 149, 79, 57, 121, 99, 108, 98, 14, 82, 122, 97, 120, 85, 147, 126, 16, 34, 140, 2, 129, 135, 75, 33, 146, 110, 89, 136, 68, 72, 106, 66, 36, 105, 145, 24, 28, 90, 45, 52, 60, 94, 95, 38, 77, 131, 125, 137, 70, 73, 41, 128, 62, 49, 111, 138, 92, 96, 107, 116, 6, 42, 53, 25, 19, 119, 100, 11, 78, 67, 47, 91, 44, 39, 5, 63, 127, 144, 65, 17, 43, 4, 139, 104, 69, 118, 102, 88, 56, 46, 31, 30, 35, 101, 29, 37, 27, 54, 51, 61, 12, 103, 64, 80, 21, 26, 59, 76, 151, 83, 23, 10, 141, 32, 18, 7, 20, 58, 1, 48, 81, 40, 109, 50]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs152 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap152 : PLift (gapTotal 152 qs152 = 2000) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper152 : PLift (weightTotal (gaps 152 qs152) 2 16 = 5818) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower152 : PLift (pop 16 (rowsMask (coords 152 ps152) 0) = 4927) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board152 : ∃ τ : Equiv.Perm (Fin 152), ∀ σ : Equiv.Perm (Fin 152),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 152 σ < numD 152 τ := by
  apply certify (n := 152) ps152 qs152 2 16 rfl rfl (by decide) rfl (by decide)
  rw [gap152.down,upper152.down,lower152.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps153 : List ℕ := [97, 40, 112, 25, 90, 86, 138, 85, 105, 57, 62, 140, 72, 35, 96, 107, 116, 129, 3, 139, 6, 150, 123, 18, 56, 81, 48, 114, 128, 111, 136, 148, 88, 84, 89, 137, 59, 28, 125, 108, 79, 5, 151, 127, 92, 134, 119, 67, 141, 94, 78, 69, 147, 118, 16, 39, 106, 93, 80, 109, 30, 14, 74, 98, 122, 71, 126, 142, 76, 22, 110, 135, 132, 50, 19, 9, 0, 124, 64, 145, 41, 66, 65, 73, 4, 133, 61, 115, 63, 113, 60, 46, 10, 43, 83, 91, 87, 95, 68, 120, 36, 23, 77, 143, 17, 32, 13, 104, 24, 2, 70, 121, 99, 53, 31, 55, 117, 51, 54, 26, 149, 58, 12, 103, 100, 38, 1, 11, 29, 49, 144, 152, 15, 131, 47, 75, 102, 52, 146, 42, 37, 20, 34, 101, 27, 130, 33, 21, 45, 44, 8, 82, 7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs153 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap153 : PLift (gapTotal 153 qs153 = 2082) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper153 : PLift (weightTotal (gaps 153 qs153) 2 16 = 5776) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower153 : PLift (pop 16 (rowsMask (coords 153 ps153) 0) = 4975) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board153 : ∃ τ : Equiv.Perm (Fin 153), ∀ σ : Equiv.Perm (Fin 153),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 153 σ < numD 153 τ := by
  apply certify (n := 153) ps153 qs153 2 16 rfl rfl (by decide) rfl (by decide)
  rw [gap153.down,upper153.down,lower153.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps154 : List ℕ := [14, 22, 9, 6, 141, 117, 90, 26, 21, 96, 128, 72, 140, 113, 3, 152, 146, 139, 103, 13, 112, 11, 45, 133, 104, 150, 93, 89, 129, 35, 123, 108, 120, 83, 94, 71, 0, 101, 77, 116, 30, 144, 100, 59, 153, 69, 86, 132, 62, 130, 118, 127, 134, 98, 32, 28, 38, 107, 74, 115, 36, 142, 122, 48, 145, 63, 147, 92, 43, 80, 65, 52, 151, 110, 109, 125, 131, 76, 137, 135, 56, 67, 70, 99, 2, 68, 82, 119, 54, 105, 44, 111, 97, 15, 149, 40, 20, 42, 95, 87, 61, 25, 47, 143, 78, 136, 124, 102, 114, 49, 75, 53, 4, 55, 27, 121, 106, 23, 31, 148, 73, 88, 138, 37, 85, 17, 51, 1, 57, 8, 81, 64, 5, 16, 29, 46, 84, 33, 24, 126, 34, 66, 18, 58, 19, 91, 12, 7, 60, 39, 79, 50, 41, 10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs154 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap154 : PLift (gapTotal 154 qs154 = 3293) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper154 : PLift (weightTotal (gaps 154 qs154) 3 16 = 8479) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower154 : PLift (pop 16 (rowsMask (coords 154 ps154) 0) = 5026) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board154 : ∃ τ : Equiv.Perm (Fin 154), ∀ σ : Equiv.Perm (Fin 154),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 154 σ < numD 154 τ := by
  apply certify (n := 154) ps154 qs154 3 16 rfl rfl (by decide) rfl (by decide)
  rw [gap154.down,upper154.down,lower154.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps155 : List ℕ := [2, 120, 74, 90, 119, 80, 130, 71, 95, 145, 67, 140, 125, 35, 124, 117, 115, 59, 0, 64, 151, 135, 39, 18, 88, 138, 153, 72, 133, 89, 136, 29, 83, 108, 1, 152, 81, 148, 142, 102, 146, 129, 33, 127, 114, 143, 94, 113, 4, 93, 55, 91, 150, 20, 37, 9, 69, 137, 105, 154, 128, 141, 92, 77, 43, 109, 82, 101, 36, 8, 68, 111, 44, 57, 112, 30, 84, 85, 144, 100, 126, 61, 76, 122, 107, 49, 46, 47, 123, 149, 23, 62, 66, 116, 99, 106, 22, 14, 97, 86, 60, 41, 56, 132, 6, 38, 52, 26, 134, 96, 98, 53, 34, 147, 32, 87, 7, 27, 42, 73, 79, 19, 12, 13, 54, 31, 131, 11, 139, 48, 50, 58, 10, 103, 65, 51, 28, 104, 118, 16, 78, 70, 17, 110, 24, 3, 40, 21, 45, 63, 25, 15, 75, 121, 5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs155 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap155 : PLift (gapTotal 155 qs155 = 2123) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper155 : PLift (weightTotal (gaps 155 qs155) 2 16 = 5942) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower155 : PLift (pop 16 (rowsMask (coords 155 ps155) 0) = 5105) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board155 : ∃ τ : Equiv.Perm (Fin 155), ∀ σ : Equiv.Perm (Fin 155),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 155 σ < numD 155 τ := by
  apply certify (n := 155) ps155 qs155 2 16 rfl rfl (by decide) rfl (by decide)
  rw [gap155.down,upper155.down,lower155.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps156 : List ℕ := [34, 107, 9, 51, 141, 153, 27, 26, 38, 50, 58, 106, 21, 146, 3, 11, 151, 79, 20, 95, 1, 37, 15, 29, 76, 88, 5, 57, 36, 61, 49, 45, 42, 102, 75, 10, 25, 4, 0, 40, 44, 145, 147, 12, 84, 86, 71, 7, 104, 66, 63, 39, 54, 59, 111, 47, 113, 150, 18, 74, 52, 92, 64, 99, 65, 62, 85, 46, 16, 48, 56, 144, 35, 8, 19, 126, 101, 108, 73, 137, 80, 68, 124, 43, 30, 110, 138, 116, 135, 142, 117, 22, 69, 83, 72, 82, 148, 60, 149, 118, 55, 133, 103, 13, 132, 96, 2, 91, 31, 89, 70, 94, 129, 100, 119, 6, 53, 23, 115, 87, 152, 17, 114, 120, 67, 77, 128, 109, 155, 24, 136, 90, 143, 134, 81, 105, 154, 33, 140, 122, 28, 139, 112, 130, 14, 131, 123, 121, 127, 98, 125, 78, 41, 93, 97, 32]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs156 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap156 : PLift (gapTotal 156 qs156 = 2185) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper156 : PLift (weightTotal (gaps 156 qs156) 2 16 = 5942) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower156 : PLift (pop 16 (rowsMask (coords 156 ps156) 0) = 5183) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board156 : ∃ τ : Equiv.Perm (Fin 156), ∀ σ : Equiv.Perm (Fin 156),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 156 σ < numD 156 τ := by
  apply certify (n := 156) ps156 qs156 2 16 rfl rfl (by decide) rfl (by decide)
  rw [gap156.down,upper156.down,lower156.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps157 : List ℕ := [97, 139, 117, 132, 81, 122, 86, 125, 141, 98, 129, 151, 137, 112, 143, 34, 111, 119, 3, 126, 146, 104, 76, 18, 154, 80, 127, 152, 100, 78, 136, 107, 37, 108, 124, 140, 82, 41, 56, 88, 36, 156, 101, 89, 120, 66, 79, 115, 67, 103, 74, 16, 91, 93, 84, 134, 96, 155, 113, 5, 92, 153, 47, 64, 144, 13, 135, 75, 53, 52, 99, 110, 15, 7, 72, 50, 87, 62, 55, 121, 145, 31, 23, 40, 4, 85, 58, 114, 109, 28, 49, 14, 29, 94, 118, 148, 95, 44, 116, 10, 27, 65, 102, 51, 8, 106, 20, 147, 24, 32, 33, 90, 71, 60, 0, 128, 43, 11, 149, 57, 39, 1, 30, 26, 63, 2, 35, 77, 133, 9, 22, 45, 69, 131, 54, 105, 48, 123, 70, 21, 73, 38, 68, 17, 19, 130, 46, 61, 12, 59, 25, 150, 83, 138, 142, 6, 42]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs157 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap157 : PLift (gapTotal 157 qs157 = 2249) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper157 : PLift (weightTotal (gaps 157 qs157) 2 16 = 5942) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower157 : PLift (pop 16 (rowsMask (coords 157 ps157) 0) = 5233) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board157 : ∃ τ : Equiv.Perm (Fin 157), ∀ σ : Equiv.Perm (Fin 157),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 157 σ < numD 157 τ := by
  apply certify (n := 157) ps157 qs157 2 16 rfl rfl (by decide) rfl (by decide)
  rw [gap157.down,upper157.down,lower157.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps158 : List ℕ := [76, 153, 15, 24, 87, 109, 33, 135, 85, 69, 57, 131, 142, 127, 157, 146, 26, 62, 151, 91, 112, 117, 56, 143, 3, 100, 14, 113, 4, 97, 118, 103, 155, 39, 111, 110, 80, 124, 138, 0, 90, 98, 119, 70, 132, 86, 130, 68, 134, 99, 41, 83, 125, 29, 79, 133, 137, 150, 114, 136, 104, 107, 77, 129, 128, 48, 65, 52, 60, 61, 88, 154, 140, 72, 78, 82, 126, 55, 115, 81, 139, 116, 58, 36, 92, 102, 145, 21, 23, 63, 13, 121, 32, 16, 17, 45, 152, 149, 106, 93, 5, 96, 38, 95, 50, 84, 9, 54, 141, 59, 47, 105, 75, 40, 6, 94, 156, 49, 31, 148, 73, 35, 89, 37, 28, 120, 51, 1, 42, 27, 67, 8, 74, 101, 22, 71, 122, 64, 19, 7, 46, 12, 66, 25, 20, 147, 44, 11, 18, 144, 2, 123, 43, 53, 30, 34, 108, 10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs158 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap158 : PLift (gapTotal 158 qs158 = 7138) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper158 : PLift (weightTotal (gaps 158 qs158) 6 16 = 17241) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower158 : PLift (pop 16 (rowsMask (coords 158 ps158) 0) = 5261) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board158 : ∃ τ : Equiv.Perm (Fin 158), ∀ σ : Equiv.Perm (Fin 158),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 158 σ < numD 158 τ := by
  apply certify (n := 158) ps158 qs158 6 16 rfl rfl (by decide) rfl (by decide)
  rw [gap158.down,upper158.down,lower158.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps159 : List ℕ := [127, 77, 18, 8, 116, 1, 20, 76, 5, 148, 12, 63, 30, 24, 49, 56, 42, 137, 23, 26, 156, 10, 35, 19, 100, 96, 68, 15, 37, 40, 45, 73, 105, 50, 84, 46, 118, 53, 125, 70, 66, 106, 101, 13, 2, 22, 112, 32, 74, 9, 27, 85, 120, 47, 16, 33, 36, 93, 41, 3, 58, 83, 143, 92, 124, 38, 154, 90, 21, 71, 59, 117, 7, 61, 60, 98, 103, 43, 133, 65, 138, 52, 121, 72, 4, 14, 78, 139, 69, 97, 44, 147, 129, 134, 102, 95, 62, 150, 145, 6, 115, 64, 79, 54, 131, 67, 86, 29, 141, 109, 57, 153, 34, 114, 155, 107, 151, 128, 110, 17, 136, 111, 94, 81, 126, 113, 89, 122, 119, 99, 75, 51, 11, 104, 87, 157, 31, 152, 146, 158, 132, 149, 88, 140, 55, 130, 82, 135, 144, 108, 25, 91, 39, 80, 142, 0, 123, 48, 28]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs159 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap159 : PLift (gapTotal 159 qs159 = 3487) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper159 : PLift (weightTotal (gaps 159 qs159) 3 16 = 9032) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower159 : PLift (pop 16 (rowsMask (coords 159 ps159) 0) = 5346) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board159 : ∃ τ : Equiv.Perm (Fin 159), ∀ σ : Equiv.Perm (Fin 159),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 159 σ < numD 159 τ := by
  apply certify (n := 159) ps159 qs159 3 16 rfl rfl (by decide) rfl (by decide)
  rw [gap159.down,upper159.down,lower159.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps160 : List ℕ := [21, 22, 93, 123, 130, 153, 78, 59, 139, 132, 100, 103, 105, 89, 85, 142, 145, 114, 104, 129, 117, 6, 88, 56, 140, 70, 95, 66, 54, 120, 108, 82, 125, 30, 141, 110, 118, 146, 65, 99, 90, 135, 147, 134, 122, 96, 97, 136, 64, 154, 24, 143, 116, 126, 67, 128, 113, 102, 76, 150, 124, 31, 152, 127, 158, 155, 115, 119, 16, 81, 34, 38, 151, 91, 51, 68, 36, 28, 121, 45, 49, 26, 52, 53, 86, 98, 159, 44, 57, 138, 106, 149, 48, 75, 9, 131, 11, 40, 2, 0, 79, 133, 87, 55, 10, 71, 32, 50, 73, 112, 109, 4, 137, 42, 5, 35, 14, 23, 47, 148, 43, 63, 80, 7, 101, 17, 157, 1, 12, 13, 83, 77, 46, 3, 60, 111, 61, 33, 69, 62, 74, 92, 18, 29, 20, 58, 107, 8, 39, 144, 156, 94, 41, 72, 84, 19, 37, 27, 25, 15]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs160 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap160 : PLift (gapTotal 160 qs160 = 3512) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper160 : PLift (weightTotal (gaps 160 qs160) 3 16 = 9187) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower160 : PLift (pop 16 (rowsMask (coords 160 ps160) 0) = 5412) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board160 : ∃ τ : Equiv.Perm (Fin 160), ∀ σ : Equiv.Perm (Fin 160),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 160 σ < numD 160 τ := by
  apply certify (n := 160) ps160 qs160 3 16 rfl rfl (by decide) rfl (by decide)
  rw [gap160.down,upper160.down,lower160.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps161 : List ℕ := [150, 134, 108, 141, 95, 145, 137, 57, 159, 80, 67, 140, 45, 124, 86, 11, 77, 132, 3, 126, 157, 44, 32, 113, 115, 148, 128, 40, 131, 101, 136, 114, 102, 160, 1, 144, 127, 158, 135, 120, 100, 156, 105, 98, 151, 96, 71, 72, 153, 49, 104, 83, 147, 58, 107, 52, 112, 154, 118, 87, 78, 117, 85, 143, 56, 68, 121, 146, 15, 22, 90, 13, 75, 116, 33, 133, 122, 50, 94, 66, 138, 29, 82, 76, 35, 62, 63, 109, 60, 125, 47, 123, 10, 97, 2, 6, 103, 64, 91, 106, 27, 92, 111, 0, 38, 20, 21, 26, 24, 43, 152, 14, 99, 142, 139, 93, 41, 8, 34, 59, 149, 130, 12, 55, 9, 54, 30, 18, 65, 48, 119, 19, 74, 39, 23, 7, 73, 89, 4, 129, 88, 110, 16, 51, 79, 31, 53, 155, 81, 17, 25, 46, 84, 37, 70, 42, 5, 36, 61, 69, 28]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs161 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap161 : PLift (gapTotal 161 qs161 = 3573) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper161 : PLift (weightTotal (gaps 161 qs161) 3 16 = 9274) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower161 : PLift (pop 16 (rowsMask (coords 161 ps161) 0) = 5478) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board161 : ∃ τ : Equiv.Perm (Fin 161), ∀ σ : Equiv.Perm (Fin 161),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 161 σ < numD 161 τ := by
  apply certify (n := 161) ps161 qs161 3 16 rfl rfl (by decide) rfl (by decide)
  rw [gap161.down,upper161.down,lower161.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps162 : List ℕ := [65, 2, 119, 24, 141, 59, 146, 118, 117, 27, 99, 138, 41, 34, 93, 155, 44, 133, 5, 161, 112, 107, 6, 114, 158, 134, 64, 94, 4, 85, 66, 113, 124, 136, 101, 129, 120, 14, 145, 102, 127, 132, 126, 157, 70, 51, 148, 80, 39, 50, 151, 29, 154, 159, 109, 86, 98, 71, 92, 156, 103, 19, 140, 35, 153, 1, 144, 69, 77, 115, 116, 89, 67, 7, 121, 42, 97, 122, 137, 135, 105, 149, 90, 83, 104, 110, 16, 108, 111, 82, 47, 143, 160, 130, 72, 87, 147, 152, 54, 12, 58, 0, 46, 36, 79, 22, 74, 13, 73, 75, 56, 45, 150, 81, 128, 76, 106, 78, 61, 38, 57, 3, 88, 37, 23, 17, 26, 125, 142, 9, 43, 95, 18, 91, 60, 28, 100, 33, 96, 10, 63, 55, 53, 25, 20, 139, 31, 48, 123, 131, 30, 15, 11, 49, 8, 62, 84, 52, 21, 32, 68, 40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs162 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap162 : PLift (gapTotal 162 qs162 = 2226) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper162 : PLift (weightTotal (gaps 162 qs162) 2 16 = 6649) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower162 : PLift (pop 16 (rowsMask (coords 162 ps162) 0) = 5568) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board162 : ∃ τ : Equiv.Perm (Fin 162), ∀ σ : Equiv.Perm (Fin 162),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 162 σ < numD 162 τ := by
  apply certify (n := 162) ps162 qs162 2 16 rfl rfl (by decide) rfl (by decide)
  rw [gap162.down,upper162.down,lower162.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps163 : List ℕ := [110, 12, 97, 8, 123, 162, 18, 160, 102, 143, 67, 23, 136, 35, 83, 50, 29, 0, 3, 126, 6, 112, 124, 17, 115, 154, 48, 64, 54, 141, 92, 69, 114, 108, 31, 33, 118, 152, 10, 127, 121, 58, 101, 139, 76, 61, 161, 159, 107, 73, 150, 146, 53, 155, 62, 149, 74, 135, 2, 106, 128, 60, 153, 55, 158, 56, 157, 156, 151, 132, 59, 46, 11, 137, 63, 133, 91, 47, 90, 65, 134, 15, 98, 75, 82, 148, 144, 113, 22, 30, 49, 140, 94, 81, 122, 57, 68, 109, 86, 105, 129, 39, 119, 104, 131, 20, 71, 87, 24, 72, 21, 142, 37, 145, 79, 84, 138, 95, 80, 52, 85, 100, 130, 36, 120, 42, 19, 41, 25, 99, 93, 32, 34, 117, 125, 51, 77, 44, 9, 1, 7, 89, 88, 26, 14, 27, 45, 103, 116, 4, 43, 40, 16, 147, 13, 111, 5, 38, 28, 96, 78, 70, 66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs163 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap163 : PLift (gapTotal 163 qs163 = 4943) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper163 : PLift (weightTotal (gaps 163 qs163) 4 16 = 12477) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower163 : PLift (pop 16 (rowsMask (coords 163 ps163) 0) = 5601) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board163 : ∃ τ : Equiv.Perm (Fin 163), ∀ σ : Equiv.Perm (Fin 163),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 163 σ < numD 163 τ := by
  apply certify (n := 163) ps163 qs163 4 16 rfl rfl (by decide) rfl (by decide)
  rw [gap163.down,upper163.down,lower163.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps164 : List ℕ := [60, 85, 87, 74, 12, 153, 148, 102, 127, 118, 123, 7, 114, 160, 32, 146, 100, 64, 94, 96, 25, 111, 159, 95, 120, 115, 73, 158, 129, 90, 47, 116, 31, 136, 149, 131, 22, 112, 97, 77, 63, 150, 147, 122, 80, 119, 67, 76, 154, 92, 86, 101, 54, 9, 103, 40, 46, 130, 71, 108, 91, 142, 140, 125, 139, 163, 75, 69, 155, 52, 144, 105, 93, 117, 84, 68, 151, 109, 161, 135, 156, 145, 124, 121, 20, 18, 104, 99, 162, 152, 49, 35, 82, 157, 62, 56, 110, 38, 83, 59, 79, 133, 34, 70, 45, 29, 132, 98, 44, 88, 126, 3, 66, 23, 21, 57, 106, 4, 58, 113, 141, 14, 11, 8, 30, 134, 39, 1, 48, 41, 137, 65, 143, 78, 28, 24, 26, 33, 13, 36, 37, 55, 0, 43, 138, 16, 107, 61, 51, 6, 2, 27, 10, 72, 5, 81, 89, 50, 19, 15, 42, 53, 17, 128]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs164 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap164 : PLift (gapTotal 164 qs164 = 2333) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper164 : PLift (weightTotal (gaps 164 qs164) 2 16 = 6697) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower164 : PLift (pop 16 (rowsMask (coords 164 ps164) 0) = 5698) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board164 : ∃ τ : Equiv.Perm (Fin 164), ∀ σ : Equiv.Perm (Fin 164),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 164 σ < numD 164 τ := by
  apply certify (n := 164) ps164 qs164 2 16 rfl rfl (by decide) rfl (by decide)
  rw [gap164.down,upper164.down,lower164.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps165 : List ℕ := [97, 116, 164, 72, 101, 35, 137, 157, 159, 158, 91, 122, 84, 126, 94, 52, 139, 8, 3, 151, 113, 162, 76, 86, 79, 132, 78, 15, 118, 48, 153, 109, 130, 71, 59, 161, 61, 36, 160, 148, 138, 99, 69, 144, 156, 141, 107, 140, 81, 100, 37, 127, 147, 155, 108, 7, 117, 93, 2, 163, 96, 131, 134, 152, 73, 120, 146, 121, 149, 150, 114, 111, 53, 104, 112, 74, 102, 142, 115, 67, 154, 88, 6, 129, 92, 55, 135, 18, 45, 87, 77, 10, 1, 28, 105, 54, 75, 60, 24, 31, 90, 82, 68, 145, 110, 43, 136, 30, 41, 128, 19, 44, 9, 23, 50, 119, 106, 143, 65, 124, 13, 98, 12, 103, 57, 38, 42, 25, 29, 123, 58, 95, 133, 49, 4, 85, 0, 40, 32, 47, 83, 51, 34, 80, 20, 64, 62, 21, 70, 22, 56, 17, 33, 39, 11, 16, 5, 66, 27, 89, 63, 14, 26, 125, 46]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs165 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap165 : PLift (gapTotal 165 qs165 = 2400) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper165 : PLift (weightTotal (gaps 165 qs165) 2 16 = 6697) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower165 : PLift (pop 16 (rowsMask (coords 165 ps165) 0) = 5758) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board165 : ∃ τ : Equiv.Perm (Fin 165), ∀ σ : Equiv.Perm (Fin 165),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 165 σ < numD 165 τ := by
  apply certify (n := 165) ps165 qs165 2 16 rfl rfl (by decide) rfl (by decide)
  rw [gap165.down,upper165.down,lower165.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps166 : List ℕ := [100, 37, 87, 126, 141, 153, 48, 112, 101, 31, 99, 7, 113, 71, 76, 111, 93, 117, 114, 128, 86, 156, 155, 3, 154, 97, 163, 134, 67, 142, 44, 73, 159, 56, 64, 120, 158, 115, 145, 124, 116, 68, 164, 72, 79, 152, 160, 103, 119, 81, 24, 118, 14, 70, 139, 36, 53, 150, 92, 136, 146, 143, 104, 125, 52, 165, 137, 98, 161, 109, 131, 108, 80, 129, 88, 82, 123, 132, 5, 135, 127, 29, 151, 89, 18, 19, 138, 107, 85, 69, 140, 162, 42, 62, 105, 11, 10, 59, 149, 41, 122, 1, 96, 83, 130, 51, 65, 32, 15, 33, 49, 157, 21, 8, 110, 57, 91, 54, 77, 90, 45, 61, 28, 38, 25, 55, 66, 34, 148, 75, 16, 94, 47, 23, 60, 78, 84, 13, 46, 6, 74, 2, 106, 133, 20, 58, 102, 121, 95, 30, 144, 50, 147, 9, 43, 12, 26, 27, 40, 17, 63, 0, 4, 39, 22, 35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs166 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap166 : PLift (gapTotal 166 qs166 = 2465) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper166 : PLift (weightTotal (gaps 166 qs166) 2 16 = 6697) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower166 : PLift (pop 16 (rowsMask (coords 166 ps166) 0) = 5837) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board166 : ∃ τ : Equiv.Perm (Fin 166), ∀ σ : Equiv.Perm (Fin 166),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 166 σ < numD 166 τ := by
  apply certify (n := 166) ps166 qs166 2 16 rfl rfl (by decide) rfl (by decide)
  rw [gap166.down,upper166.down,lower166.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps167 : List ℕ := [123, 133, 63, 122, 142, 86, 137, 154, 152, 55, 114, 140, 43, 112, 126, 13, 143, 141, 129, 132, 15, 39, 158, 150, 149, 74, 49, 113, 163, 64, 136, 76, 165, 148, 155, 131, 31, 138, 125, 120, 121, 156, 23, 75, 41, 124, 161, 65, 98, 130, 119, 115, 147, 153, 104, 26, 100, 151, 2, 81, 97, 93, 59, 94, 32, 85, 99, 116, 162, 139, 87, 90, 110, 9, 109, 0, 105, 18, 144, 58, 83, 164, 135, 24, 79, 52, 106, 17, 45, 68, 33, 38, 84, 53, 8, 71, 102, 16, 1, 134, 62, 159, 44, 30, 95, 46, 50, 10, 40, 96, 19, 5, 92, 118, 47, 117, 51, 57, 108, 127, 35, 89, 12, 61, 36, 111, 42, 11, 29, 73, 70, 4, 107, 72, 48, 78, 54, 20, 146, 21, 160, 157, 88, 91, 14, 25, 37, 60, 7, 67, 80, 34, 56, 166, 103, 6, 77, 145, 101, 3, 28, 69, 22, 27, 66, 128, 82]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs167 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap167 : PLift (gapTotal 167 qs167 = 2511) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper167 : PLift (weightTotal (gaps 167 qs167) 2 16 = 6750) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower167 : PLift (pop 16 (rowsMask (coords 167 ps167) 0) = 5889) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board167 : ∃ τ : Equiv.Perm (Fin 167), ∀ σ : Equiv.Perm (Fin 167),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 167 σ < numD 167 τ := by
  apply certify (n := 167) ps167 qs167 2 16 rfl rfl (by decide) rfl (by decide)
  rw [gap167.down,upper167.down,lower167.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps168 : List ℕ := [116, 22, 126, 6, 141, 153, 136, 140, 155, 85, 1, 7, 82, 23, 3, 90, 130, 13, 75, 66, 127, 95, 137, 71, 109, 96, 14, 32, 162, 17, 115, 57, 149, 104, 76, 138, 2, 73, 58, 125, 166, 53, 157, 67, 119, 69, 160, 77, 128, 124, 24, 150, 163, 56, 9, 45, 33, 112, 120, 18, 123, 152, 88, 35, 139, 133, 117, 83, 16, 147, 118, 47, 110, 36, 151, 79, 113, 129, 122, 144, 101, 148, 167, 111, 106, 92, 105, 65, 8, 63, 103, 87, 131, 156, 161, 91, 86, 42, 94, 84, 70, 78, 50, 40, 5, 30, 146, 135, 159, 134, 142, 80, 93, 26, 74, 51, 99, 34, 97, 165, 43, 12, 61, 132, 114, 72, 154, 44, 48, 59, 81, 38, 19, 39, 60, 11, 108, 4, 46, 29, 52, 98, 21, 158, 20, 145, 31, 121, 28, 37, 10, 41, 102, 89, 107, 164, 68, 27, 143, 15, 49, 0, 54, 55, 25, 64, 100, 62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs168 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap168 : PLift (gapTotal 168 qs168 = 7940) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper168 : PLift (weightTotal (gaps 168 qs168) 6 16 = 19593) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower168 : PLift (pop 16 (rowsMask (coords 168 ps168) 0) = 5922) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board168 : ∃ τ : Equiv.Perm (Fin 168), ∀ σ : Equiv.Perm (Fin 168),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 168 σ < numD 168 τ := by
  apply certify (n := 168) ps168 qs168 6 16 rfl rfl (by decide) rfl (by decide)
  rw [gap168.down,upper168.down,lower168.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps169 : List ℕ := [103, 151, 30, 8, 162, 116, 137, 126, 73, 93, 39, 140, 45, 104, 163, 34, 143, 0, 3, 85, 18, 68, 11, 122, 164, 147, 63, 124, 23, 132, 141, 131, 165, 100, 1, 133, 44, 127, 134, 155, 25, 168, 145, 99, 123, 41, 42, 40, 89, 118, 107, 54, 80, 32, 154, 101, 111, 139, 43, 108, 37, 138, 144, 92, 152, 94, 57, 69, 86, 135, 21, 84, 121, 102, 56, 9, 22, 128, 136, 35, 48, 112, 78, 13, 65, 98, 7, 148, 97, 83, 90, 46, 10, 157, 36, 64, 161, 82, 156, 153, 53, 110, 120, 76, 159, 96, 81, 26, 115, 67, 19, 70, 88, 66, 117, 52, 130, 58, 72, 74, 149, 55, 119, 75, 71, 129, 79, 47, 29, 77, 20, 24, 2, 61, 87, 4, 105, 6, 146, 31, 50, 158, 113, 125, 14, 95, 33, 27, 91, 167, 28, 106, 62, 166, 142, 51, 5, 49, 160, 60, 150, 15, 59, 16, 109, 114, 38, 12, 17]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs169 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap169 : PLift (gapTotal 169 qs169 = 5276) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper169 : PLift (weightTotal (gaps 169 qs169) 4 16 = 13434) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower169 : PLift (pop 16 (rowsMask (coords 169 ps169) 0) = 6002) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board169 : ∃ τ : Equiv.Perm (Fin 169), ∀ σ : Equiv.Perm (Fin 169),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 169 σ < numD 169 τ := by
  apply certify (n := 169) ps169 qs169 4 16 rfl rfl (by decide) rfl (by decide)
  rw [gap169.down,upper169.down,lower169.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps170 : List ℕ := [96, 22, 117, 124, 143, 153, 27, 26, 129, 20, 149, 93, 133, 94, 40, 142, 157, 127, 76, 144, 163, 150, 167, 154, 126, 65, 130, 155, 164, 100, 146, 114, 162, 111, 116, 161, 55, 82, 121, 168, 159, 52, 147, 98, 72, 4, 160, 151, 99, 169, 24, 131, 59, 45, 83, 136, 165, 29, 64, 141, 109, 145, 152, 15, 81, 85, 6, 103, 158, 139, 91, 135, 105, 80, 14, 138, 132, 84, 137, 134, 128, 108, 110, 67, 61, 92, 32, 70, 50, 104, 123, 33, 1, 156, 57, 35, 38, 7, 120, 5, 71, 113, 63, 30, 73, 0, 77, 19, 42, 115, 79, 97, 56, 118, 88, 51, 9, 46, 102, 28, 34, 166, 69, 11, 140, 41, 23, 53, 48, 2, 60, 78, 101, 62, 3, 119, 13, 21, 16, 10, 47, 148, 18, 43, 125, 31, 39, 86, 122, 37, 107, 112, 58, 54, 95, 44, 49, 17, 75, 8, 66, 36, 89, 87, 25, 74, 68, 90, 106, 12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs170 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap170 : PLift (gapTotal 170 qs170 = 2487) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper170 : PLift (weightTotal (gaps 170 qs170) 2 16 = 7213) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower170 : PLift (pop 16 (rowsMask (coords 170 ps170) 0) = 6095) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board170 : ∃ τ : Equiv.Perm (Fin 170), ∀ σ : Equiv.Perm (Fin 170),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 170 σ < numD 170 τ := by
  apply certify (n := 170) ps170 qs170 2 16 rfl rfl (by decide) rfl (by decide)
  rw [gap170.down,upper170.down,lower170.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps171 : List ℕ := [87, 81, 169, 30, 144, 109, 137, 60, 93, 55, 61, 76, 147, 35, 132, 154, 127, 155, 3, 150, 165, 141, 146, 166, 115, 49, 95, 129, 163, 7, 134, 160, 113, 161, 41, 138, 145, 149, 151, 120, 105, 133, 101, 33, 97, 54, 82, 88, 72, 118, 1, 78, 75, 112, 80, 167, 102, 164, 140, 124, 85, 153, 131, 108, 20, 23, 135, 42, 152, 65, 114, 86, 119, 143, 142, 73, 62, 64, 170, 157, 116, 121, 158, 59, 56, 68, 104, 139, 117, 148, 58, 4, 89, 136, 122, 71, 9, 103, 99, 52, 90, 107, 74, 110, 159, 111, 100, 51, 12, 128, 91, 27, 94, 24, 43, 67, 2, 0, 31, 21, 130, 126, 47, 44, 63, 17, 39, 11, 29, 37, 98, 22, 10, 48, 123, 53, 45, 14, 79, 32, 25, 13, 106, 125, 84, 36, 5, 6, 19, 70, 18, 15, 77, 69, 168, 46, 34, 38, 26, 96, 28, 8, 40, 16, 66, 57, 50, 92, 156, 162, 83]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs171 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap171 : PLift (gapTotal 171 qs171 = 3908) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper171 : PLift (weightTotal (gaps 171 qs171) 3 16 = 10608) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower171 : PLift (pop 16 (rowsMask (coords 171 ps171) 0) = 6155) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board171 : ∃ τ : Equiv.Perm (Fin 171), ∀ σ : Equiv.Perm (Fin 171),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 171 σ < numD 171 τ := by
  apply certify (n := 171) ps171 qs171 3 16 rfl rfl (by decide) rfl (by decide)
  rw [gap171.down,upper171.down,lower171.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps172 : List ℕ := [95, 18, 151, 106, 135, 100, 92, 26, 125, 69, 44, 139, 90, 170, 165, 161, 168, 98, 7, 169, 166, 97, 133, 156, 142, 85, 132, 103, 171, 141, 158, 77, 164, 99, 102, 109, 42, 150, 145, 137, 67, 93, 147, 82, 119, 152, 47, 121, 51, 22, 5, 153, 129, 101, 138, 112, 113, 126, 39, 23, 130, 41, 107, 155, 118, 122, 127, 163, 65, 157, 110, 162, 86, 115, 159, 56, 136, 66, 79, 16, 45, 70, 146, 27, 9, 75, 149, 89, 71, 76, 63, 55, 160, 91, 124, 11, 88, 46, 3, 25, 134, 96, 78, 13, 116, 148, 120, 19, 72, 14, 48, 59, 4, 140, 111, 114, 6, 15, 60, 38, 43, 33, 0, 37, 28, 17, 81, 143, 8, 131, 52, 29, 32, 94, 31, 53, 84, 108, 73, 10, 74, 83, 12, 35, 20, 62, 30, 21, 123, 144, 2, 50, 40, 87, 57, 24, 104, 105, 68, 1, 117, 167, 64, 154, 80, 128, 34, 36, 54, 61, 58, 49]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs172 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap172 : PLift (gapTotal 172 qs172 = 3990) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper172 : PLift (weightTotal (gaps 172 qs172) 3 16 = 10650) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower172 : PLift (pop 16 (rowsMask (coords 172 ps172) 0) = 6214) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board172 : ∃ τ : Equiv.Perm (Fin 172), ∀ σ : Equiv.Perm (Fin 172),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 172 σ < numD 172 τ := by
  apply certify (n := 172) ps172 qs172 3 16 rfl rfl (by decide) rfl (by decide)
  rw [gap172.down,upper172.down,lower172.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps173 : List ℕ := [97, 40, 152, 157, 144, 92, 154, 17, 159, 143, 155, 140, 30, 42, 6, 34, 72, 147, 134, 32, 137, 39, 78, 48, 120, 49, 124, 15, 146, 107, 87, 158, 153, 131, 1, 163, 132, 168, 101, 90, 67, 118, 142, 127, 16, 165, 161, 164, 145, 95, 74, 135, 136, 57, 93, 89, 125, 166, 170, 141, 103, 76, 162, 73, 110, 13, 99, 139, 126, 117, 172, 169, 94, 111, 36, 69, 61, 84, 121, 108, 102, 104, 60, 7, 83, 112, 119, 77, 86, 151, 4, 26, 10, 148, 138, 9, 113, 55, 100, 160, 62, 129, 50, 81, 71, 20, 47, 150, 80, 128, 171, 29, 133, 75, 3, 167, 66, 43, 116, 115, 149, 52, 123, 106, 8, 88, 96, 11, 22, 27, 68, 51, 85, 19, 21, 38, 5, 105, 109, 70, 14, 82, 46, 45, 53, 130, 33, 41, 24, 59, 25, 91, 12, 64, 98, 37, 63, 65, 54, 79, 28, 35, 0, 31, 2, 23, 56, 58, 156, 44, 18, 122, 114]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs173 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap173 : PLift (gapTotal 173 qs173 = 4061) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper173 : PLift (weightTotal (gaps 173 qs173) 3 16 = 10723) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower173 : PLift (pop 16 (rowsMask (coords 173 ps173) 0) = 6290) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board173 : ∃ τ : Equiv.Perm (Fin 173), ∀ σ : Equiv.Perm (Fin 173),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 173 σ < numD 173 τ := by
  apply certify (n := 173) ps173 qs173 3 16 rfl rfl (by decide) rfl (by decide)
  rw [gap173.down,upper173.down,lower173.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps174 : List ℕ := [16, 22, 168, 52, 141, 101, 166, 147, 158, 95, 96, 7, 115, 143, 119, 39, 116, 146, 82, 76, 112, 56, 148, 10, 114, 79, 127, 47, 122, 43, 44, 57, 134, 98, 124, 150, 153, 85, 125, 59, 159, 100, 103, 97, 94, 120, 161, 171, 58, 86, 126, 9, 135, 154, 88, 70, 71, 167, 140, 151, 145, 152, 173, 131, 54, 136, 117, 162, 99, 78, 121, 51, 14, 109, 172, 48, 74, 132, 123, 128, 106, 169, 163, 110, 35, 164, 138, 77, 160, 45, 12, 129, 93, 142, 111, 4, 53, 165, 137, 30, 50, 133, 91, 130, 89, 34, 65, 81, 144, 63, 68, 64, 62, 149, 5, 27, 13, 69, 19, 113, 90, 156, 29, 46, 28, 73, 83, 1, 24, 72, 108, 118, 37, 67, 92, 102, 49, 26, 84, 80, 8, 55, 42, 155, 20, 23, 107, 170, 66, 2, 17, 32, 41, 40, 33, 104, 31, 157, 6, 15, 38, 0, 11, 61, 25, 105, 60, 87, 18, 139, 3, 75, 36, 21]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs174 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap174 : PLift (gapTotal 174 qs174 = 8484) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper174 : PLift (weightTotal (gaps 174 qs174) 6 16 = 21014) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower174 : PLift (pop 16 (rowsMask (coords 174 ps174) 0) = 6343) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board174 : ∃ τ : Equiv.Perm (Fin 174), ∀ σ : Equiv.Perm (Fin 174),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 174 σ < numD 174 τ := by
  apply certify (n := 174) ps174 qs174 6 16 rfl rfl (by decide) rfl (by decide)
  rw [gap174.down,upper174.down,lower174.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps175 : List ℕ := [125, 98, 29, 8, 149, 131, 137, 85, 11, 129, 67, 0, 91, 152, 56, 155, 55, 123, 3, 161, 105, 141, 158, 132, 148, 110, 54, 120, 153, 127, 47, 80, 165, 126, 1, 170, 159, 121, 172, 114, 43, 77, 142, 94, 163, 57, 173, 79, 171, 168, 49, 84, 147, 166, 16, 160, 150, 151, 124, 128, 156, 104, 162, 103, 76, 32, 144, 174, 44, 122, 112, 51, 95, 96, 102, 59, 139, 2, 116, 138, 100, 30, 42, 63, 40, 113, 93, 164, 88, 167, 58, 89, 10, 157, 118, 68, 83, 146, 115, 66, 106, 145, 74, 92, 130, 75, 99, 26, 24, 60, 19, 101, 143, 78, 15, 109, 6, 5, 140, 69, 9, 36, 22, 52, 133, 97, 71, 111, 154, 169, 134, 82, 17, 21, 86, 13, 53, 73, 7, 31, 136, 34, 108, 39, 14, 38, 81, 23, 35, 50, 25, 119, 62, 90, 27, 48, 107, 65, 70, 61, 117, 46, 45, 64, 87, 135, 37, 28, 12, 33, 18, 72, 20, 41, 4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs175 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap175 : PLift (gapTotal 175 qs175 = 4196) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper175 : PLift (weightTotal (gaps 175 qs175) 3 16 = 10880) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower175 : PLift (pop 16 (rowsMask (coords 175 ps175) 0) = 6428) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board175 : ∃ τ : Equiv.Perm (Fin 175), ∀ σ : Equiv.Perm (Fin 175),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 175 σ < numD 175 τ := by
  apply certify (n := 175) ps175 qs175 3 16 rfl rfl (by decide) rfl (by decide)
  rw [gap175.down,upper175.down,lower175.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps176 : List ℕ := [121, 159, 168, 52, 141, 16, 102, 128, 17, 89, 30, 120, 78, 172, 144, 142, 161, 103, 112, 51, 174, 135, 109, 129, 114, 149, 76, 32, 48, 119, 166, 152, 164, 158, 139, 108, 157, 137, 136, 117, 94, 170, 147, 171, 153, 156, 160, 145, 38, 83, 24, 125, 163, 77, 85, 79, 111, 150, 64, 5, 126, 100, 123, 97, 169, 62, 113, 134, 29, 26, 73, 81, 143, 84, 86, 56, 130, 101, 115, 88, 69, 93, 162, 132, 122, 131, 92, 167, 8, 82, 95, 42, 47, 22, 75, 33, 1, 173, 91, 55, 133, 110, 61, 40, 90, 96, 43, 140, 53, 99, 87, 19, 11, 68, 12, 14, 27, 23, 58, 70, 54, 98, 4, 44, 72, 151, 124, 36, 46, 20, 65, 107, 80, 3, 60, 175, 49, 106, 7, 45, 74, 59, 18, 155, 28, 9, 37, 6, 71, 138, 2, 10, 41, 39, 21, 35, 104, 127, 0, 15, 66, 146, 57, 154, 25, 148, 63, 116, 31, 13, 50, 67, 34, 165, 118, 105]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs176 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap176 : PLift (gapTotal 176 qs176 = 4281) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper176 : PLift (weightTotal (gaps 176 qs176) 3 16 = 10926) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower176 : PLift (pop 16 (rowsMask (coords 176 ps176) 0) = 6499) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board176 : ∃ τ : Equiv.Perm (Fin 176), ∀ σ : Equiv.Perm (Fin 176),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 176 σ < numD 176 τ := by
  apply certify (n := 176) ps176 qs176 3 16 rfl rfl (by decide) rfl (by decide)
  rw [gap176.down,upper176.down,lower176.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps177 : List ℕ := [97, 124, 93, 8, 139, 161, 129, 136, 159, 153, 150, 112, 164, 118, 133, 12, 143, 62, 3, 81, 117, 91, 71, 58, 138, 168, 84, 169, 163, 101, 142, 70, 137, 141, 4, 175, 44, 43, 127, 120, 82, 132, 167, 131, 92, 75, 146, 78, 148, 170, 123, 76, 90, 155, 110, 22, 47, 149, 157, 144, 174, 152, 171, 30, 46, 115, 108, 154, 114, 102, 54, 109, 53, 172, 37, 105, 173, 94, 36, 68, 111, 95, 121, 80, 83, 113, 19, 56, 98, 51, 162, 122, 10, 21, 64, 27, 86, 69, 107, 116, 99, 119, 134, 57, 20, 33, 5, 63, 140, 128, 104, 103, 89, 61, 29, 176, 40, 52, 77, 49, 151, 156, 165, 0, 7, 38, 42, 18, 145, 59, 85, 72, 135, 35, 126, 166, 45, 60, 1, 32, 24, 158, 34, 160, 14, 100, 125, 26, 11, 67, 25, 15, 17, 13, 73, 6, 2, 65, 39, 96, 28, 147, 48, 9, 66, 130, 55, 88, 79, 74, 31, 16, 23, 41, 87, 106, 50]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs177 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap177 : PLift (gapTotal 177 qs177 = 4317) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper177 : PLift (weightTotal (gaps 177 qs177) 3 16 = 11062) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower177 : PLift (pop 16 (rowsMask (coords 177 ps177) 0) = 6580) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board177 : ∃ τ : Equiv.Perm (Fin 177), ∀ σ : Equiv.Perm (Fin 177),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 177 σ < numD 177 τ := by
  apply certify (n := 177) ps177 qs177 3 16 rfl rfl (by decide) rfl (by decide)
  rw [gap177.down,upper177.down,lower177.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps178 : List ℕ := [100, 148, 168, 121, 141, 153, 39, 64, 158, 151, 99, 173, 113, 172, 93, 162, 129, 89, 97, 95, 115, 136, 101, 144, 114, 110, 44, 119, 142, 15, 125, 117, 164, 30, 98, 174, 152, 26, 147, 132, 105, 135, 118, 145, 106, 86, 46, 47, 81, 82, 24, 91, 69, 111, 134, 45, 104, 150, 155, 157, 90, 109, 9, 175, 139, 127, 161, 116, 123, 54, 167, 177, 57, 21, 169, 23, 71, 160, 163, 72, 176, 59, 67, 34, 94, 70, 166, 76, 7, 63, 13, 12, 128, 138, 52, 133, 80, 122, 68, 79, 61, 42, 53, 130, 137, 83, 112, 22, 73, 124, 88, 85, 146, 170, 103, 8, 87, 131, 126, 2, 40, 159, 56, 37, 49, 92, 51, 96, 48, 16, 29, 31, 143, 171, 60, 17, 84, 33, 25, 20, 140, 55, 108, 5, 10, 58, 107, 102, 14, 41, 4, 35, 74, 38, 11, 28, 19, 27, 36, 149, 156, 50, 120, 154, 0, 32, 78, 75, 3, 6, 18, 77, 65, 165, 1, 66, 43, 62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs178 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap178 : PLift (gapTotal 178 qs178 = 8888) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper178 : PLift (weightTotal (gaps 178 qs178) 6 16 = 21912) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower178 : PLift (pop 16 (rowsMask (coords 178 ps178) 0) = 6628) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board178 : ∃ τ : Equiv.Perm (Fin 178), ∀ σ : Equiv.Perm (Fin 178),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 178 σ < numD 178 τ := by
  apply certify (n := 178) ps178 qs178 6 16 rfl rfl (by decide) rfl (by decide)
  rw [gap178.down,upper178.down,lower178.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps179 : List ℕ := [66, 146, 169, 8, 144, 142, 75, 167, 152, 55, 149, 140, 107, 173, 53, 61, 159, 136, 70, 112, 113, 143, 92, 18, 170, 49, 165, 127, 163, 62, 16, 141, 93, 108, 130, 124, 118, 86, 125, 168, 178, 164, 106, 139, 155, 134, 151, 71, 79, 175, 81, 69, 147, 123, 153, 5, 121, 65, 103, 171, 41, 110, 162, 24, 11, 30, 104, 68, 38, 137, 109, 7, 122, 128, 117, 9, 35, 40, 160, 46, 133, 177, 1, 166, 4, 94, 126, 120, 100, 27, 80, 119, 6, 77, 37, 78, 74, 59, 131, 33, 51, 97, 39, 44, 154, 87, 101, 132, 158, 72, 115, 135, 67, 105, 56, 60, 23, 63, 82, 17, 45, 48, 129, 90, 19, 95, 73, 157, 36, 52, 20, 13, 138, 98, 174, 85, 111, 64, 29, 34, 91, 15, 2, 84, 14, 10, 31, 145, 26, 102, 25, 148, 150, 47, 114, 88, 43, 161, 58, 54, 28, 32, 89, 83, 50, 22, 0, 12, 156, 99, 172, 116, 176, 96, 42, 76, 21, 57, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs179 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap179 : PLift (gapTotal 179 qs179 = 8947) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper179 : PLift (weightTotal (gaps 179 qs179) 6 16 = 22242) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower179 : PLift (pop 16 (rowsMask (coords 179 ps179) 0) = 6700) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board179 : ∃ τ : Equiv.Perm (Fin 179), ∀ σ : Equiv.Perm (Fin 179),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 179 σ < numD 179 τ := by
  apply certify (n := 179) ps179 qs179 6 16 rfl rfl (by decide) rfl (by decide)
  rw [gap179.down,upper179.down,lower179.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps180 : List ℕ := [44, 22, 21, 68, 123, 153, 140, 26, 158, 152, 168, 67, 113, 86, 163, 99, 161, 71, 112, 145, 110, 118, 144, 27, 114, 43, 146, 53, 162, 131, 154, 58, 149, 125, 78, 136, 170, 74, 177, 82, 120, 108, 141, 142, 96, 116, 105, 75, 135, 88, 175, 101, 20, 64, 151, 128, 178, 4, 69, 107, 76, 164, 32, 173, 48, 84, 80, 155, 119, 56, 174, 137, 35, 157, 93, 25, 17, 160, 90, 73, 102, 143, 179, 94, 121, 103, 87, 147, 127, 124, 117, 115, 72, 65, 122, 109, 97, 132, 129, 85, 138, 167, 51, 19, 34, 139, 12, 47, 172, 126, 91, 3, 92, 63, 9, 54, 29, 171, 31, 55, 176, 166, 79, 37, 36, 7, 59, 1, 61, 148, 133, 83, 38, 14, 60, 30, 8, 33, 46, 10, 134, 13, 18, 104, 24, 62, 156, 41, 81, 5, 2, 50, 45, 130, 39, 95, 42, 16, 150, 15, 52, 89, 28, 106, 159, 111, 100, 11, 57, 23, 77, 40, 6, 165, 98, 66, 49, 70, 169, 0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs180 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap180 : PLift (gapTotal 180 qs180 = 9044) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper180 : PLift (weightTotal (gaps 180 qs180) 6 16 = 22478) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower180 : PLift (pop 16 (rowsMask (coords 180 ps180) 0) = 6770) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board180 : ∃ τ : Equiv.Perm (Fin 180), ∀ σ : Equiv.Perm (Fin 180),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 180 σ < numD 180 τ := by
  apply certify (n := 180) ps180 qs180 6 16 rfl rfl (by decide) rfl (by decide)
  rw [gap180.down,upper180.down,lower180.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps181 : List ℕ := [73, 62, 145, 135, 21, 127, 137, 90, 159, 55, 152, 24, 30, 38, 109, 103, 76, 0, 3, 124, 132, 156, 108, 105, 169, 128, 147, 92, 155, 151, 84, 160, 165, 115, 136, 175, 118, 9, 170, 75, 158, 93, 106, 179, 110, 134, 161, 157, 70, 138, 88, 96, 102, 133, 83, 18, 168, 162, 22, 95, 82, 41, 180, 77, 28, 120, 61, 121, 139, 89, 49, 67, 8, 146, 114, 153, 112, 111, 85, 113, 129, 164, 34, 116, 100, 131, 46, 148, 174, 140, 91, 66, 119, 163, 53, 59, 60, 68, 47, 65, 130, 80, 104, 123, 36, 20, 99, 176, 72, 69, 81, 74, 150, 64, 154, 79, 51, 57, 40, 122, 149, 39, 32, 94, 142, 2, 26, 11, 29, 58, 37, 143, 117, 45, 78, 101, 31, 126, 167, 178, 172, 25, 166, 1, 14, 63, 97, 33, 171, 42, 15, 27, 52, 177, 43, 6, 86, 16, 71, 17, 10, 13, 141, 4, 125, 5, 50, 12, 44, 23, 19, 173, 7, 35, 87, 48, 144, 98, 56, 54, 107]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs181 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap181 : PLift (gapTotal 181 qs181 = 4442) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper181 : PLift (weightTotal (gaps 181 qs181) 3 16 = 11694) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower181 : PLift (pop 16 (rowsMask (coords 181 ps181) 0) = 6869) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board181 : ∃ τ : Equiv.Perm (Fin 181), ∀ σ : Equiv.Perm (Fin 181),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 181 σ < numD 181 τ := by
  apply certify (n := 181) ps181 qs181 3 16 rfl rfl (by decide) rfl (by decide)
  rw [gap181.down,upper181.down,lower181.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps182 : List ℕ := [36, 178, 168, 181, 49, 153, 175, 145, 158, 80, 97, 144, 113, 172, 124, 161, 127, 149, 118, 95, 112, 110, 159, 169, 174, 89, 163, 32, 162, 137, 108, 170, 179, 173, 157, 109, 76, 8, 43, 96, 180, 72, 93, 126, 119, 165, 160, 103, 166, 10, 66, 142, 111, 114, 116, 19, 14, 150, 135, 84, 47, 141, 140, 69, 94, 37, 3, 151, 91, 26, 148, 177, 1, 146, 171, 139, 18, 132, 176, 131, 54, 100, 57, 50, 70, 134, 138, 4, 155, 156, 143, 152, 104, 121, 120, 51, 101, 130, 78, 86, 22, 29, 167, 15, 147, 125, 83, 77, 102, 38, 56, 107, 75, 13, 2, 12, 82, 23, 115, 67, 90, 68, 81, 11, 133, 53, 128, 122, 20, 5, 63, 117, 41, 42, 7, 55, 6, 33, 164, 136, 85, 28, 106, 99, 30, 58, 44, 65, 73, 9, 45, 61, 88, 46, 17, 31, 79, 62, 21, 71, 64, 52, 24, 154, 25, 39, 123, 87, 59, 27, 60, 74, 34, 16, 98, 105, 129, 48, 0, 35, 92, 40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs182 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap182 : PLift (gapTotal 182 qs182 = 6003) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper182 : PLift (weightTotal (gaps 182 qs182) 4 16 = 15647) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower182 : PLift (pop 16 (rowsMask (coords 182 ps182) 0) = 6916) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board182 : ∃ τ : Equiv.Perm (Fin 182), ∀ σ : Equiv.Perm (Fin 182),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 182 σ < numD 182 τ := by
  apply certify (n := 182) ps182 qs182 4 16 rfl rfl (by decide) rfl (by decide)
  rw [gap182.down,upper182.down,lower182.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps183 : List ℕ := [97, 120, 152, 147, 46, 87, 114, 83, 159, 55, 170, 145, 127, 74, 178, 142, 148, 146, 116, 128, 34, 141, 163, 136, 180, 122, 95, 151, 77, 67, 137, 115, 143, 107, 1, 175, 112, 160, 96, 109, 171, 84, 48, 172, 89, 176, 179, 169, 41, 157, 135, 65, 123, 40, 16, 90, 51, 161, 118, 103, 102, 130, 165, 110, 156, 132, 158, 38, 162, 150, 86, 37, 155, 168, 61, 153, 121, 105, 57, 68, 138, 117, 93, 8, 174, 3, 154, 63, 39, 22, 62, 144, 98, 92, 100, 99, 182, 104, 113, 72, 5, 23, 78, 173, 131, 50, 119, 59, 47, 106, 166, 70, 85, 133, 49, 0, 81, 69, 19, 2, 149, 177, 167, 7, 18, 14, 134, 11, 108, 53, 111, 24, 125, 140, 91, 94, 82, 4, 21, 58, 126, 32, 88, 79, 124, 60, 33, 44, 31, 80, 25, 101, 64, 20, 73, 6, 76, 75, 52, 139, 28, 164, 9, 27, 66, 45, 56, 12, 29, 30, 54, 13, 26, 35, 181, 43, 36, 71, 42, 15, 129, 10, 17]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs183 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap183 : PLift (gapTotal 183 qs183 = 4584) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper183 : PLift (weightTotal (gaps 183 qs183) 3 17 = 11861) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower183 : PLift (pop 17 (rowsMask (coords 183 ps183) 0) = 7029) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board183 : ∃ τ : Equiv.Perm (Fin 183), ∀ σ : Equiv.Perm (Fin 183),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 183 σ < numD 183 τ := by
  apply certify (n := 183) ps183 qs183 3 17 rfl rfl (by decide) rfl (by decide)
  rw [gap183.down,upper183.down,lower183.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps184 : List ℕ := [110, 8, 91, 166, 46, 40, 136, 156, 142, 104, 157, 27, 100, 160, 72, 158, 131, 159, 177, 95, 109, 151, 134, 154, 150, 168, 83, 11, 42, 143, 146, 163, 164, 167, 172, 162, 128, 155, 119, 82, 70, 52, 85, 35, 84, 105, 97, 5, 74, 169, 165, 147, 148, 118, 127, 141, 80, 93, 64, 114, 34, 152, 113, 133, 117, 116, 137, 135, 179, 112, 108, 67, 176, 16, 145, 56, 69, 61, 1, 66, 161, 122, 175, 59, 65, 88, 138, 140, 183, 96, 49, 103, 58, 86, 28, 181, 25, 178, 180, 75, 81, 124, 79, 120, 153, 102, 99, 115, 130, 123, 89, 32, 101, 43, 33, 63, 106, 23, 21, 173, 126, 45, 7, 170, 87, 17, 90, 71, 174, 57, 125, 76, 47, 12, 149, 13, 24, 78, 31, 10, 22, 60, 18, 44, 20, 48, 107, 14, 29, 36, 2, 50, 41, 111, 19, 73, 30, 3, 94, 15, 144, 55, 4, 129, 182, 37, 132, 68, 9, 171, 121, 54, 62, 6, 98, 38, 139, 39, 53, 0, 26, 51, 92, 77]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs184 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap184 : PLift (gapTotal 184 qs184 = 4564) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper184 : PLift (weightTotal (gaps 184 qs184) 3 17 = 12131) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower184 : PLift (pop 17 (rowsMask (coords 184 ps184) 0) = 7095) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board184 : ∃ τ : Equiv.Perm (Fin 184), ∀ σ : Equiv.Perm (Fin 184),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 184 σ < numD 184 τ := by
  apply certify (n := 184) ps184 qs184 3 17 rfl rfl (by decide) rfl (by decide)
  rw [gap184.down,upper184.down,lower184.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps185 : List ℕ := [39, 179, 169, 8, 30, 78, 146, 156, 111, 139, 11, 176, 184, 58, 65, 107, 143, 121, 3, 131, 86, 158, 164, 18, 170, 161, 84, 15, 106, 178, 181, 160, 22, 54, 152, 175, 162, 80, 180, 124, 4, 183, 174, 68, 122, 88, 135, 116, 112, 94, 51, 133, 141, 128, 16, 61, 36, 163, 134, 137, 154, 147, 123, 52, 114, 13, 126, 87, 149, 155, 77, 177, 148, 168, 144, 44, 173, 83, 20, 46, 102, 93, 165, 103, 99, 37, 6, 41, 53, 21, 70, 138, 7, 157, 31, 120, 104, 82, 109, 89, 91, 115, 34, 40, 105, 119, 167, 140, 55, 62, 125, 27, 23, 136, 85, 129, 14, 45, 79, 81, 63, 117, 142, 57, 92, 108, 153, 127, 29, 2, 97, 1, 118, 35, 113, 145, 60, 72, 64, 38, 5, 73, 42, 67, 50, 130, 98, 32, 182, 59, 25, 49, 12, 166, 48, 69, 43, 47, 71, 33, 28, 100, 150, 10, 110, 159, 172, 24, 101, 74, 95, 76, 19, 96, 75, 26, 0, 171, 56, 151, 132, 66, 17, 90, 9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs185 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 2, 1, 2, 2, 2, 2, 5, 2, 3, 4, 4, 4, 6, 4, 5, 6, 6, 5, 8, 6, 7, 8, 8, 7, 9, 8, 10, 10, 9, 9, 12, 11, 11, 12, 12, 12, 14, 13, 14, 14, 14, 15, 17, 15, 16, 17, 18, 17, 19, 18, 19, 20, 20, 20, 22, 21, 22, 23, 23, 23, 25, 24, 25, 26, 26, 26, 29, 27, 28, 29, 30, 30, 31, 30, 32, 33, 33, 33, 35, 34, 35, 37, 36, 36, 38, 37, 39, 40, 39, 40, 42, 41, 42, 43, 43, 43, 46, 44, 45, 46, 46, 47, 48, 47, 47, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap185 : PLift (gapTotal 185 qs185 = 77959) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper185 : PLift (weightTotal (gaps 185 qs185) 48 17 = 185450) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower185 : PLift (pop 17 (rowsMask (coords 185 ps185) 0) = 7112) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board185 : ∃ τ : Equiv.Perm (Fin 185), ∀ σ : Equiv.Perm (Fin 185),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 185 σ < numD 185 τ := by
  apply certify (n := 185) ps185 qs185 48 17 rfl rfl (by decide) rfl (by decide)
  rw [gap185.down,upper185.down,lower185.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps186 : List ℕ := [133, 126, 168, 106, 127, 138, 109, 128, 145, 101, 102, 131, 113, 172, 149, 153, 173, 147, 76, 182, 111, 87, 114, 146, 159, 152, 55, 110, 66, 70, 162, 57, 164, 171, 64, 150, 107, 124, 158, 90, 85, 130, 125, 74, 119, 161, 160, 52, 37, 169, 24, 167, 88, 94, 50, 137, 122, 100, 89, 120, 80, 68, 143, 35, 156, 136, 155, 34, 141, 75, 174, 123, 73, 47, 181, 148, 4, 77, 142, 129, 71, 170, 175, 163, 28, 98, 14, 31, 82, 69, 54, 60, 95, 108, 176, 51, 183, 184, 103, 8, 61, 27, 93, 81, 3, 139, 49, 44, 83, 112, 99, 53, 46, 63, 38, 5, 29, 72, 144, 6, 59, 79, 97, 30, 48, 16, 32, 1, 117, 62, 118, 22, 116, 39, 135, 12, 166, 33, 56, 10, 11, 67, 121, 177, 20, 58, 65, 19, 25, 115, 45, 86, 41, 78, 151, 140, 104, 23, 21, 26, 42, 179, 96, 154, 17, 13, 84, 178, 157, 7, 9, 92, 18, 180, 134, 105, 43, 36, 15, 0, 165, 2, 132, 185, 40, 91]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs186 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap186 : PLift (gapTotal 186 qs186 = 6313) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper186 : PLift (weightTotal (gaps 186 qs186) 4 17 = 16231) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower186 : PLift (pop 17 (rowsMask (coords 186 ps186) 0) = 7228) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board186 : ∃ τ : Equiv.Perm (Fin 186), ∀ σ : Equiv.Perm (Fin 186),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 186 σ < numD 186 τ := by
  apply certify (n := 186) ps186 qs186 4 17 rfl rfl (by decide) rfl (by decide)
  rw [gap186.down,upper186.down,lower186.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps187 : List ℕ := [161, 133, 96, 128, 144, 103, 146, 171, 168, 145, 67, 132, 137, 184, 57, 61, 143, 172, 142, 126, 50, 39, 95, 18, 166, 49, 56, 15, 163, 45, 121, 79, 141, 108, 101, 175, 118, 153, 68, 120, 136, 129, 162, 98, 148, 140, 182, 177, 83, 123, 154, 134, 131, 178, 185, 165, 32, 97, 169, 89, 152, 73, 147, 155, 35, 59, 1, 102, 159, 150, 52, 93, 44, 25, 71, 9, 122, 23, 46, 62, 82, 127, 99, 54, 4, 19, 111, 114, 28, 65, 112, 11, 149, 85, 105, 109, 110, 170, 94, 30, 3, 119, 58, 40, 139, 26, 81, 84, 88, 22, 180, 100, 29, 7, 104, 43, 138, 34, 72, 124, 80, 51, 55, 186, 63, 135, 53, 75, 10, 37, 86, 130, 77, 66, 164, 69, 64, 174, 176, 16, 92, 158, 115, 70, 14, 117, 33, 2, 107, 47, 60, 91, 78, 87, 42, 6, 5, 179, 151, 0, 20, 113, 38, 76, 27, 48, 157, 12, 156, 74, 8, 116, 183, 31, 181, 160, 21, 167, 24, 173, 125, 41, 17, 13, 106, 90, 36]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs187 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap187 : PLift (gapTotal 187 qs187 = 4751) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper187 : PLift (weightTotal (gaps 187 qs187) 3 17 = 12411) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower187 : PLift (pop 17 (rowsMask (coords 187 ps187) 0) = 7307) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board187 : ∃ τ : Equiv.Perm (Fin 187), ∀ σ : Equiv.Perm (Fin 187),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 187 σ < numD 187 τ := by
  apply certify (n := 187) ps187 qs187 3 17 rfl rfl (by decide) rfl (by decide)
  rw [gap187.down,upper187.down,lower187.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps188 : List ℕ := [31, 136, 58, 90, 170, 153, 181, 26, 50, 165, 77, 97, 113, 116, 146, 9, 161, 103, 5, 148, 83, 22, 62, 49, 114, 180, 154, 176, 85, 100, 59, 57, 38, 173, 14, 174, 39, 115, 145, 121, 36, 158, 132, 141, 11, 142, 160, 110, 30, 169, 185, 172, 164, 29, 126, 81, 135, 88, 87, 167, 73, 152, 102, 80, 72, 159, 69, 78, 109, 127, 54, 46, 117, 128, 139, 74, 111, 140, 67, 82, 184, 92, 27, 96, 75, 149, 138, 86, 187, 106, 66, 12, 155, 119, 162, 68, 183, 95, 94, 56, 151, 178, 42, 105, 144, 168, 175, 19, 122, 120, 61, 89, 171, 101, 63, 33, 76, 23, 156, 53, 3, 143, 129, 124, 13, 60, 150, 17, 7, 24, 16, 137, 52, 71, 64, 134, 84, 108, 118, 10, 37, 99, 18, 55, 20, 51, 107, 1, 123, 45, 48, 2, 41, 133, 65, 177, 44, 8, 91, 15, 186, 179, 4, 112, 25, 40, 98, 125, 147, 79, 131, 93, 34, 28, 104, 130, 43, 70, 6, 0, 32, 163, 166, 35, 47, 182, 157, 21]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs188 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 4, 3, 3, 4, 4, 4, 5, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 5, 6, 5, 6, 6, 6, 6, 7, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 8, 9, 9, 10, 9, 10, 10, 10, 10, 11, 10, 11, 11, 11, 12, 12, 11, 12, 12, 13, 13, 13, 13, 14, 13, 14, 14, 14, 14, 15, 14, 15, 15, 15, 15, 16, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap188 : PLift (gapTotal 188 qs188 = 26314) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper188 : PLift (weightTotal (gaps 188 qs188) 16 17 = 64840) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower188 : PLift (pop 17 (rowsMask (coords 188 ps188) 0) = 7343) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board188 : ∃ τ : Equiv.Perm (Fin 188), ∀ σ : Equiv.Perm (Fin 188),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 188 σ < numD 188 τ := by
  apply certify (n := 188) ps188 qs188 16 17 rfl rfl (by decide) rfl (by decide)
  rw [gap188.down,upper188.down,lower188.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps189 : List ℕ := [115, 112, 148, 36, 166, 155, 38, 45, 41, 43, 26, 59, 55, 54, 20, 79, 62, 177, 6, 14, 10, 21, 75, 71, 24, 30, 29, 8, 39, 167, 37, 51, 12, 91, 153, 85, 47, 5, 9, 16, 32, 52, 180, 80, 90, 149, 17, 58, 28, 102, 125, 34, 67, 40, 15, 108, 175, 61, 3, 7, 110, 150, 50, 42, 106, 109, 170, 184, 57, 1, 68, 140, 60, 95, 111, 49, 103, 76, 63, 104, 114, 13, 124, 48, 138, 74, 169, 18, 83, 126, 174, 69, 144, 146, 182, 94, 53, 23, 121, 116, 72, 119, 117, 159, 2, 168, 118, 0, 97, 143, 66, 35, 77, 145, 137, 64, 4, 163, 120, 46, 164, 101, 123, 27, 183, 86, 176, 89, 147, 65, 88, 31, 151, 129, 165, 141, 128, 25, 78, 135, 187, 131, 186, 161, 157, 133, 181, 105, 44, 178, 84, 136, 171, 172, 93, 96, 173, 92, 107, 22, 162, 100, 81, 11, 130, 188, 179, 87, 132, 158, 98, 19, 142, 156, 122, 99, 154, 56, 113, 139, 152, 185, 134, 82, 33, 73, 70, 160, 127]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs189 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap189 : PLift (gapTotal 189 qs189 = 6482) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper189 : PLift (weightTotal (gaps 189 qs189) 4 17 = 16808) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower189 : PLift (pop 17 (rowsMask (coords 189 ps189) 0) = 7444) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board189 : ∃ τ : Equiv.Perm (Fin 189), ∀ σ : Equiv.Perm (Fin 189),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 189 σ < numD 189 τ := by
  apply certify (n := 189) ps189 qs189 4 17 rfl rfl (by decide) rfl (by decide)
  rw [gap189.down,upper189.down,lower189.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps190 : List ℕ := [138, 129, 79, 155, 149, 52, 130, 56, 93, 84, 20, 41, 49, 107, 182, 7, 102, 104, 10, 81, 30, 187, 6, 51, 39, 27, 100, 68, 85, 88, 19, 0, 112, 46, 33, 35, 150, 53, 143, 73, 15, 133, 2, 13, 165, 163, 140, 24, 86, 9, 118, 40, 72, 110, 70, 101, 11, 135, 132, 31, 78, 34, 125, 38, 65, 113, 28, 105, 67, 80, 136, 23, 18, 103, 115, 4, 50, 58, 83, 71, 66, 169, 117, 127, 29, 175, 89, 3, 145, 87, 37, 75, 94, 17, 126, 116, 36, 119, 16, 57, 63, 44, 131, 45, 47, 55, 134, 160, 48, 95, 151, 144, 26, 62, 90, 5, 92, 96, 59, 22, 54, 181, 82, 159, 77, 14, 114, 8, 137, 124, 42, 64, 32, 189, 106, 141, 164, 179, 172, 98, 185, 177, 174, 1, 61, 176, 158, 76, 142, 180, 170, 157, 99, 111, 162, 69, 168, 161, 153, 121, 21, 128, 156, 123, 186, 166, 91, 109, 171, 167, 173, 25, 97, 139, 178, 43, 188, 60, 74, 120, 12, 122, 146, 148, 147, 184, 154, 183, 108, 152]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs190 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap190 : PLift (gapTotal 190 qs190 = 10114) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper190 : PLift (weightTotal (gaps 190 qs190) 6 17 = 24807) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower190 : PLift (pop 17 (rowsMask (coords 190 ps190) 0) = 7514) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board190 : ∃ τ : Equiv.Perm (Fin 190), ∀ σ : Equiv.Perm (Fin 190),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 190 σ < numD 190 τ := by
  apply certify (n := 190) ps190 qs190 6 17 rfl rfl (by decide) rfl (by decide)
  rw [gap190.down,upper190.down,lower190.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps191 : List ℕ := [54, 106, 153, 71, 148, 26, 25, 16, 55, 30, 47, 35, 172, 171, 116, 37, 69, 36, 151, 70, 67, 102, 60, 18, 24, 146, 33, 184, 23, 21, 101, 1, 44, 4, 66, 64, 61, 8, 85, 6, 80, 74, 28, 78, 100, 96, 125, 29, 13, 15, 98, 62, 75, 7, 173, 110, 42, 168, 10, 31, 126, 53, 189, 58, 0, 84, 22, 3, 40, 97, 138, 92, 9, 111, 77, 34, 27, 108, 90, 11, 17, 132, 57, 93, 113, 76, 122, 56, 129, 65, 32, 82, 51, 159, 45, 79, 183, 118, 103, 155, 49, 68, 163, 104, 105, 94, 52, 95, 175, 139, 124, 14, 176, 89, 59, 120, 137, 161, 81, 86, 41, 135, 63, 190, 140, 147, 165, 182, 46, 43, 131, 166, 91, 117, 167, 127, 158, 174, 128, 107, 188, 123, 39, 130, 136, 20, 160, 19, 164, 38, 186, 88, 181, 134, 112, 83, 133, 141, 142, 169, 150, 12, 156, 177, 99, 187, 170, 73, 149, 48, 178, 50, 152, 162, 109, 121, 145, 2, 144, 115, 179, 180, 119, 114, 157, 72, 143, 185, 154, 5, 87]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs191 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap191 : PLift (gapTotal 191 qs191 = 6702) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper191 : PLift (weightTotal (gaps 191 qs191) 4 17 = 16976) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower191 : PLift (pop 17 (rowsMask (coords 191 ps191) 0) = 7598) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board191 : ∃ τ : Equiv.Perm (Fin 191), ∀ σ : Equiv.Perm (Fin 191),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 191 σ < numD 191 τ := by
  apply certify (n := 191) ps191 qs191 4 17 rfl rfl (by decide) rfl (by decide)
  rw [gap191.down,upper191.down,lower191.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps192 : List ℕ := [114, 176, 149, 188, 157, 159, 156, 40, 88, 160, 93, 147, 26, 53, 148, 4, 132, 152, 167, 122, 153, 19, 22, 137, 80, 65, 191, 175, 179, 171, 95, 182, 2, 154, 18, 146, 136, 150, 169, 151, 144, 155, 135, 113, 63, 84, 86, 178, 0, 73, 126, 57, 7, 186, 187, 51, 111, 131, 105, 127, 106, 116, 189, 145, 82, 133, 185, 142, 172, 125, 162, 141, 41, 134, 173, 115, 99, 12, 165, 66, 107, 118, 1, 140, 48, 138, 190, 181, 168, 103, 123, 108, 50, 90, 35, 75, 117, 102, 120, 89, 158, 42, 161, 87, 39, 60, 119, 143, 52, 129, 109, 17, 76, 128, 6, 92, 121, 54, 9, 3, 164, 68, 69, 67, 97, 177, 170, 46, 62, 5, 47, 174, 16, 8, 24, 27, 49, 59, 112, 78, 184, 183, 71, 11, 23, 13, 81, 43, 180, 83, 36, 79, 44, 21, 85, 25, 104, 98, 94, 64, 96, 56, 70, 124, 31, 77, 110, 139, 29, 33, 15, 45, 163, 130, 74, 10, 32, 72, 58, 14, 30, 38, 91, 28, 34, 166, 20, 55, 101, 100, 61, 37]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs192 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap192 : PLift (gapTotal 192 qs192 = 10348) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper192 : PLift (weightTotal (gaps 192 qs192) 6 17 = 25248) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower192 : PLift (pop 17 (rowsMask (coords 192 ps192) 0) = 7664) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board192 : ∃ τ : Equiv.Perm (Fin 192), ∀ σ : Equiv.Perm (Fin 192),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 192 σ < numD 192 τ := by
  apply certify (n := 192) ps192 qs192 6 17 rfl rfl (by decide) rfl (by decide)
  rw [gap192.down,upper192.down,lower192.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps193 : List ℕ := [16, 64, 25, 116, 72, 49, 140, 180, 59, 32, 107, 11, 12, 27, 8, 37, 94, 192, 17, 9, 178, 5, 79, 98, 93, 46, 60, 55, 129, 86, 15, 3, 10, 31, 65, 53, 183, 28, 48, 6, 190, 51, 29, 92, 14, 38, 121, 133, 115, 135, 69, 42, 75, 185, 40, 157, 24, 0, 156, 44, 148, 7, 89, 81, 177, 39, 85, 30, 19, 67, 117, 106, 2, 36, 170, 80, 176, 181, 166, 61, 62, 139, 163, 76, 149, 83, 104, 57, 33, 21, 63, 45, 131, 154, 132, 179, 186, 101, 68, 70, 43, 56, 74, 175, 23, 82, 52, 35, 118, 41, 77, 54, 50, 144, 13, 110, 126, 78, 141, 95, 122, 109, 58, 113, 4, 146, 120, 136, 34, 182, 119, 159, 84, 172, 103, 187, 22, 174, 114, 188, 173, 124, 66, 189, 108, 20, 168, 97, 164, 112, 26, 169, 73, 138, 162, 127, 151, 184, 91, 99, 90, 102, 153, 152, 142, 147, 191, 134, 150, 128, 161, 18, 155, 105, 71, 143, 111, 96, 165, 125, 171, 88, 167, 145, 1, 160, 130, 100, 137, 123, 47, 158, 87]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs193 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 4, 5, 5, 5, 5, 5, 5, 5, 6, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap193 : PLift (gapTotal 193 qs193 = 13682) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper193 : PLift (weightTotal (gaps 193 qs193) 8 17 = 34493) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower193 : PLift (pop 17 (rowsMask (coords 193 ps193) 0) = 7737) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board193 : ∃ τ : Equiv.Perm (Fin 193), ∀ σ : Equiv.Perm (Fin 193),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 193 σ < numD 193 τ := by
  apply certify (n := 193) ps193 qs193 8 17 rfl rfl (by decide) rfl (by decide)
  rw [gap193.down,upper193.down,lower193.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps194 : List ℕ := [177, 142, 138, 113, 171, 176, 136, 145, 158, 179, 192, 135, 190, 178, 3, 130, 161, 148, 60, 77, 181, 87, 193, 132, 124, 4, 14, 46, 162, 149, 7, 152, 191, 13, 126, 174, 183, 157, 30, 188, 144, 80, 81, 49, 147, 97, 160, 119, 20, 169, 153, 83, 168, 134, 186, 15, 51, 150, 155, 137, 123, 82, 96, 79, 139, 71, 115, 131, 117, 165, 109, 122, 151, 64, 105, 35, 31, 44, 102, 86, 8, 129, 61, 111, 154, 118, 112, 180, 114, 184, 68, 172, 104, 156, 85, 11, 133, 74, 94, 57, 69, 41, 17, 22, 125, 110, 54, 6, 36, 67, 37, 166, 163, 16, 146, 103, 26, 23, 50, 73, 18, 53, 89, 143, 55, 1, 29, 78, 84, 75, 128, 167, 92, 48, 5, 175, 187, 33, 52, 10, 76, 62, 38, 24, 58, 100, 107, 95, 27, 121, 2, 34, 91, 185, 90, 93, 173, 21, 59, 45, 189, 25, 40, 120, 19, 63, 65, 116, 106, 141, 88, 182, 56, 66, 98, 140, 43, 42, 9, 0, 28, 12, 72, 101, 127, 47, 159, 70, 32, 108, 39, 164, 99, 170]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs194 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap194 : PLift (gapTotal 194 qs194 = 10483) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper194 : PLift (weightTotal (gaps 194 qs194) 6 17 = 25934) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower194 : PLift (pop 17 (rowsMask (coords 194 ps194) 0) = 7819) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board194 : ∃ τ : Equiv.Perm (Fin 194), ∀ σ : Equiv.Perm (Fin 194),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 194 σ < numD 194 τ := by
  apply certify (n := 194) ps194 qs194 6 17 rfl rfl (by decide) rfl (by decide)
  rw [gap194.down,upper194.down,lower194.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps195 : List ℕ := [194, 159, 35, 34, 176, 10, 19, 120, 74, 70, 46, 21, 49, 125, 32, 93, 22, 150, 95, 42, 98, 45, 29, 33, 67, 54, 25, 117, 8, 191, 43, 2, 50, 115, 80, 181, 6, 100, 188, 47, 52, 64, 132, 65, 134, 28, 161, 44, 16, 78, 103, 81, 18, 14, 71, 17, 87, 55, 119, 111, 66, 36, 40, 124, 75, 51, 77, 165, 56, 86, 38, 107, 109, 27, 13, 20, 30, 104, 114, 167, 85, 68, 24, 108, 59, 118, 88, 4, 128, 121, 91, 105, 9, 154, 79, 172, 3, 133, 129, 162, 72, 116, 41, 62, 99, 112, 158, 193, 82, 97, 106, 182, 57, 94, 110, 90, 73, 37, 96, 31, 149, 166, 53, 156, 0, 152, 177, 183, 157, 102, 101, 63, 76, 89, 127, 186, 83, 153, 7, 175, 15, 192, 146, 12, 39, 174, 58, 148, 145, 69, 142, 187, 131, 123, 61, 180, 130, 48, 5, 178, 1, 122, 169, 155, 185, 170, 163, 136, 23, 140, 135, 189, 138, 168, 92, 173, 141, 26, 139, 184, 147, 144, 179, 151, 137, 60, 160, 171, 126, 164, 113, 84, 11, 190, 143]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs195 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap195 : PLift (gapTotal 195 qs195 = 6969) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper195 : PLift (weightTotal (gaps 195 qs195) 4 17 = 17700) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower195 : PLift (pop 17 (rowsMask (coords 195 ps195) 0) = 7914) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board195 : ∃ τ : Equiv.Perm (Fin 195), ∀ σ : Equiv.Perm (Fin 195),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 195 σ < numD 195 τ := by
  apply certify (n := 195) ps195 qs195 4 17 rfl rfl (by decide) rfl (by decide)
  rw [gap195.down,upper195.down,lower195.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps196 : List ℕ := [132, 61, 50, 106, 149, 25, 136, 26, 64, 44, 12, 19, 113, 184, 116, 118, 161, 54, 5, 95, 135, 87, 90, 98, 46, 22, 42, 80, 38, 63, 52, 70, 41, 18, 65, 24, 120, 124, 2, 14, 123, 86, 35, 43, 119, 9, 130, 183, 13, 56, 93, 173, 0, 29, 109, 15, 101, 7, 107, 59, 53, 1, 68, 151, 40, 66, 37, 16, 131, 45, 189, 111, 74, 28, 55, 67, 31, 39, 62, 34, 60, 99, 69, 104, 30, 146, 100, 10, 3, 71, 140, 96, 76, 78, 122, 11, 193, 178, 83, 129, 110, 57, 8, 117, 91, 115, 121, 20, 73, 88, 103, 23, 163, 155, 138, 81, 147, 72, 82, 158, 176, 102, 47, 179, 108, 180, 181, 48, 79, 6, 58, 139, 143, 125, 157, 51, 141, 168, 169, 92, 165, 166, 172, 32, 49, 177, 77, 188, 75, 133, 152, 144, 194, 114, 134, 186, 112, 150, 145, 128, 192, 126, 4, 154, 153, 148, 195, 160, 85, 171, 36, 94, 191, 162, 159, 105, 187, 167, 84, 185, 142, 33, 97, 175, 127, 182, 27, 156, 170, 137, 190, 89, 17, 174, 21, 164]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs196 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap196 : PLift (gapTotal 196 qs196 = 10500) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper196 : PLift (weightTotal (gaps 196 qs196) 6 17 = 26832) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower196 : PLift (pop 17 (rowsMask (coords 196 ps196) 0) = 7973) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board196 : ∃ τ : Equiv.Perm (Fin 196), ∀ σ : Equiv.Perm (Fin 196),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 196 σ < numD 196 τ := by
  apply certify (n := 196) ps196 qs196 6 17 rfl rfl (by decide) rfl (by decide)
  rw [gap196.down,upper196.down,lower196.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps197 : List ℕ := [2, 87, 67, 89, 51, 26, 25, 85, 11, 66, 28, 57, 36, 44, 76, 146, 31, 110, 17, 149, 14, 97, 41, 185, 22, 37, 178, 10, 38, 35, 16, 108, 60, 64, 72, 99, 7, 4, 144, 86, 82, 52, 70, 119, 74, 107, 1, 84, 115, 135, 77, 49, 5, 78, 75, 65, 68, 55, 133, 12, 177, 134, 96, 8, 0, 39, 106, 30, 19, 71, 29, 73, 15, 93, 80, 131, 139, 163, 42, 188, 92, 45, 94, 103, 34, 62, 169, 54, 98, 83, 24, 53, 154, 63, 56, 113, 58, 40, 164, 32, 95, 140, 193, 23, 160, 152, 195, 167, 18, 9, 81, 180, 50, 175, 128, 104, 105, 127, 79, 13, 61, 165, 114, 27, 125, 43, 166, 153, 3, 33, 150, 91, 161, 126, 116, 142, 156, 183, 184, 173, 100, 121, 189, 130, 120, 20, 90, 102, 196, 181, 190, 101, 112, 145, 138, 148, 6, 158, 171, 117, 182, 136, 157, 174, 168, 187, 170, 186, 155, 129, 191, 179, 143, 147, 132, 122, 141, 151, 192, 59, 46, 118, 88, 194, 123, 21, 109, 176, 162, 48, 47, 111, 124, 159, 137, 69, 172]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs197 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap197 : PLift (gapTotal 197 qs197 = 5247) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper197 : PLift (weightTotal (gaps 197 qs197) 3 17 = 13723) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower197 : PLift (pop 17 (rowsMask (coords 197 ps197) 0) = 8076) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board197 : ∃ τ : Equiv.Perm (Fin 197), ∀ σ : Equiv.Perm (Fin 197),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 197 σ < numD 197 τ := by
  apply certify (n := 197) ps197 qs197 3 17 rfl rfl (by decide) rfl (by decide)
  rw [gap197.down,upper197.down,lower197.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps198 : List ℕ := [11, 18, 168, 6, 141, 153, 130, 26, 15, 156, 107, 7, 59, 172, 43, 101, 138, 157, 5, 164, 151, 12, 195, 167, 118, 41, 145, 187, 162, 177, 149, 186, 191, 51, 131, 174, 185, 113, 165, 166, 183, 90, 158, 169, 123, 122, 160, 78, 88, 73, 120, 173, 163, 196, 117, 84, 178, 129, 171, 124, 159, 152, 175, 189, 63, 94, 128, 77, 150, 35, 93, 170, 4, 13, 133, 142, 104, 132, 31, 180, 110, 181, 79, 106, 74, 98, 17, 100, 134, 137, 116, 147, 193, 70, 83, 76, 97, 179, 161, 184, 61, 99, 190, 136, 192, 85, 54, 52, 115, 30, 126, 19, 71, 125, 112, 68, 155, 23, 67, 96, 194, 34, 139, 37, 45, 8, 102, 119, 48, 135, 82, 188, 143, 121, 182, 36, 87, 91, 3, 10, 60, 64, 22, 46, 20, 103, 114, 69, 62, 144, 127, 146, 28, 89, 197, 42, 25, 95, 55, 75, 176, 109, 44, 154, 1, 148, 80, 105, 9, 81, 2, 92, 49, 33, 50, 39, 16, 111, 40, 0, 86, 56, 66, 32, 57, 38, 53, 21, 47, 108, 72, 58, 140, 24, 14, 65, 29, 27]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs198 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 3, 4, 4, 4, 4, 5, 4, 4, 5, 5, 4, 5, 5, 5, 6, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 7, 8, 8, 8, 8, 9, 8, 9, 9, 9, 9, 10, 9, 10, 10, 10, 10, 11, 10, 11, 11, 11, 11, 12, 12, 12, 12, 13, 12, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 16, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap198 : PLift (gapTotal 198 qs198 = 28830) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper198 : PLift (weightTotal (gaps 198 qs198) 16 17 = 72168) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower198 : PLift (pop 17 (rowsMask (coords 198 ps198) 0) = 8116) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board198 : ∃ τ : Equiv.Perm (Fin 198), ∀ σ : Equiv.Perm (Fin 198),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 198 σ < numD 198 τ := by
  apply certify (n := 198) ps198 qs198 16 17 rfl rfl (by decide) rfl (by decide)
  rw [gap198.down,upper198.down,lower198.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps199 : List ℕ := [81, 80, 150, 39, 88, 84, 64, 77, 25, 171, 73, 16, 99, 113, 8, 5, 69, 0, 23, 145, 60, 97, 49, 95, 43, 159, 100, 63, 57, 126, 98, 1, 15, 17, 106, 79, 36, 4, 50, 6, 37, 70, 14, 157, 65, 86, 89, 85, 44, 135, 32, 52, 24, 21, 41, 107, 18, 12, 130, 31, 173, 76, 83, 109, 9, 56, 22, 30, 51, 61, 96, 122, 149, 62, 66, 103, 47, 45, 161, 110, 154, 55, 166, 116, 129, 58, 59, 34, 114, 105, 68, 19, 42, 138, 192, 142, 67, 112, 141, 40, 72, 124, 163, 87, 46, 119, 93, 172, 155, 128, 111, 54, 188, 115, 167, 127, 139, 186, 11, 182, 137, 48, 78, 94, 187, 71, 7, 10, 75, 33, 165, 178, 2, 38, 35, 101, 191, 174, 196, 123, 102, 134, 29, 53, 147, 189, 108, 92, 164, 197, 104, 144, 82, 125, 28, 190, 183, 168, 156, 179, 175, 180, 153, 3, 117, 140, 158, 198, 184, 20, 152, 121, 195, 162, 26, 27, 176, 151, 169, 160, 131, 118, 120, 194, 143, 132, 146, 133, 74, 177, 136, 170, 91, 13, 193, 90, 148, 181, 185]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs199 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap199 : PLift (gapTotal 199 qs199 = 5415) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper199 : PLift (weightTotal (gaps 199 qs199) 3 17 = 13882) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower199 : PLift (pop 17 (rowsMask (coords 199 ps199) 0) = 8245) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board199 : ∃ τ : Equiv.Perm (Fin 199), ∀ σ : Equiv.Perm (Fin 199),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 199 σ < numD 199 τ := by
  apply certify (n := 199) ps199 qs199 3 17 rfl rfl (by decide) rfl (by decide)
  rw [gap199.down,upper199.down,lower199.down]
  decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ps200 : List ℕ := [87, 63, 24, 121, 70, 111, 108, 74, 93, 7, 30, 27, 44, 122, 40, 91, 50, 71, 76, 45, 14, 131, 51, 147, 159, 115, 94, 49, 116, 1, 64, 15, 69, 57, 120, 176, 163, 6, 60, 47, 153, 61, 38, 118, 12, 33, 48, 104, 154, 134, 75, 106, 89, 78, 143, 52, 11, 23, 137, 25, 77, 16, 59, 58, 65, 99, 110, 197, 17, 73, 67, 138, 156, 124, 72, 95, 187, 79, 18, 97, 82, 133, 161, 80, 46, 56, 4, 175, 8, 0, 96, 141, 55, 167, 13, 126, 10, 3, 92, 149, 9, 130, 22, 88, 81, 39, 66, 160, 100, 128, 127, 107, 36, 98, 136, 37, 139, 119, 34, 68, 35, 84, 62, 169, 114, 129, 86, 117, 102, 112, 29, 155, 105, 162, 196, 168, 190, 135, 43, 53, 146, 178, 103, 173, 83, 144, 140, 123, 5, 199, 198, 125, 21, 113, 195, 41, 170, 194, 189, 101, 174, 109, 181, 191, 150, 151, 19, 177, 171, 158, 188, 148, 183, 32, 132, 54, 185, 172, 157, 166, 20, 85, 192, 145, 28, 184, 26, 165, 164, 152, 31, 180, 193, 182, 186, 179, 42, 2, 90, 142]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def qs200 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def gap200 : PLift (gapTotal 200 qs200 = 7313) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def upper200 : PLift (weightTotal (gaps 200 qs200) 4 17 = 18577) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lower200 : PLift (pop 17 (rowsMask (coords 200 ps200) 0) = 8306) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board200 : ∃ τ : Equiv.Perm (Fin 200), ∀ σ : Equiv.Perm (Fin 200),
    Fin.revPerm * σ * Fin.revPerm = σ → numD 200 σ < numD 200 τ := by
  apply certify (n := 200) ps200 qs200 4 17 rfl rfl (by decide) rfl (by decide)
  rw [gap200.down,upper200.down,lower200.down]
  decide
private def Good (n : ℕ) : Prop := ∃ τ : Equiv.Perm (Fin n),
    ∀ σ : Equiv.Perm (Fin n), Fin.revPerm * σ * Fin.revPerm = σ → numD n σ < numD n τ
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem certifyAll : OMA.R_oeis_a320574_R1_H2_R2.H1 := by
  intro n hn hu
  by_cases h102 : n < 102
  ·
    by_cases h53 : n < 53
    ·
      by_cases h28 : n < 28
      ·
        by_cases h16 : n < 16
        ·
          by_cases h10 : n < 10
          ·
            by_cases h7 : n < 7
            ·
              by_cases h5 : n < 5
              ·
                have he : n = 4 := by omega
                subst n
                exact board4
              ·
                by_cases h6 : n < 6
                ·
                  have he : n = 5 := by omega
                  subst n
                  exact board5
                ·
                  have he : n = 6 := by omega
                  subst n
                  exact board6
            ·
              by_cases h8 : n < 8
              ·
                have he : n = 7 := by omega
                subst n
                exact board7
              ·
                by_cases h9 : n < 9
                ·
                  have he : n = 8 := by omega
                  subst n
                  exact board8
                ·
                  have he : n = 9 := by omega
                  subst n
                  exact board9
          ·
            by_cases h13 : n < 13
            ·
              by_cases h11 : n < 11
              ·
                have he : n = 10 := by omega
                subst n
                exact board10
              ·
                by_cases h12 : n < 12
                ·
                  have he : n = 11 := by omega
                  subst n
                  exact board11
                ·
                  have he : n = 12 := by omega
                  subst n
                  exact board12
            ·
              by_cases h14 : n < 14
              ·
                have he : n = 13 := by omega
                subst n
                exact board13
              ·
                by_cases h15 : n < 15
                ·
                  have he : n = 14 := by omega
                  subst n
                  exact board14
                ·
                  have he : n = 15 := by omega
                  subst n
                  exact board15
        ·
          by_cases h22 : n < 22
          ·
            by_cases h19 : n < 19
            ·
              by_cases h17 : n < 17
              ·
                have he : n = 16 := by omega
                subst n
                exact board16
              ·
                by_cases h18 : n < 18
                ·
                  have he : n = 17 := by omega
                  subst n
                  exact board17
                ·
                  have he : n = 18 := by omega
                  subst n
                  exact board18
            ·
              by_cases h20 : n < 20
              ·
                have he : n = 19 := by omega
                subst n
                exact board19
              ·
                by_cases h21 : n < 21
                ·
                  have he : n = 20 := by omega
                  subst n
                  exact board20
                ·
                  have he : n = 21 := by omega
                  subst n
                  exact board21
          ·
            by_cases h25 : n < 25
            ·
              by_cases h23 : n < 23
              ·
                have he : n = 22 := by omega
                subst n
                exact board22
              ·
                by_cases h24 : n < 24
                ·
                  have he : n = 23 := by omega
                  subst n
                  exact board23
                ·
                  have he : n = 24 := by omega
                  subst n
                  exact board24
            ·
              by_cases h26 : n < 26
              ·
                have he : n = 25 := by omega
                subst n
                exact board25
              ·
                by_cases h27 : n < 27
                ·
                  have he : n = 26 := by omega
                  subst n
                  exact board26
                ·
                  have he : n = 27 := by omega
                  subst n
                  exact board27
      ·
        by_cases h40 : n < 40
        ·
          by_cases h34 : n < 34
          ·
            by_cases h31 : n < 31
            ·
              by_cases h29 : n < 29
              ·
                have he : n = 28 := by omega
                subst n
                exact board28
              ·
                by_cases h30 : n < 30
                ·
                  have he : n = 29 := by omega
                  subst n
                  exact board29
                ·
                  have he : n = 30 := by omega
                  subst n
                  exact board30
            ·
              by_cases h32 : n < 32
              ·
                have he : n = 31 := by omega
                subst n
                exact board31
              ·
                by_cases h33 : n < 33
                ·
                  have he : n = 32 := by omega
                  subst n
                  exact board32
                ·
                  have he : n = 33 := by omega
                  subst n
                  exact board33
          ·
            by_cases h37 : n < 37
            ·
              by_cases h35 : n < 35
              ·
                have he : n = 34 := by omega
                subst n
                exact board34
              ·
                by_cases h36 : n < 36
                ·
                  have he : n = 35 := by omega
                  subst n
                  exact board35
                ·
                  have he : n = 36 := by omega
                  subst n
                  exact board36
            ·
              by_cases h38 : n < 38
              ·
                have he : n = 37 := by omega
                subst n
                exact board37
              ·
                by_cases h39 : n < 39
                ·
                  have he : n = 38 := by omega
                  subst n
                  exact board38
                ·
                  have he : n = 39 := by omega
                  subst n
                  exact board39
        ·
          by_cases h46 : n < 46
          ·
            by_cases h43 : n < 43
            ·
              by_cases h41 : n < 41
              ·
                have he : n = 40 := by omega
                subst n
                exact board40
              ·
                by_cases h42 : n < 42
                ·
                  have he : n = 41 := by omega
                  subst n
                  exact board41
                ·
                  have he : n = 42 := by omega
                  subst n
                  exact board42
            ·
              by_cases h44 : n < 44
              ·
                have he : n = 43 := by omega
                subst n
                exact board43
              ·
                by_cases h45 : n < 45
                ·
                  have he : n = 44 := by omega
                  subst n
                  exact board44
                ·
                  have he : n = 45 := by omega
                  subst n
                  exact board45
          ·
            by_cases h49 : n < 49
            ·
              by_cases h47 : n < 47
              ·
                have he : n = 46 := by omega
                subst n
                exact board46
              ·
                by_cases h48 : n < 48
                ·
                  have he : n = 47 := by omega
                  subst n
                  exact board47
                ·
                  have he : n = 48 := by omega
                  subst n
                  exact board48
            ·
              by_cases h51 : n < 51
              ·
                by_cases h50 : n < 50
                ·
                  have he : n = 49 := by omega
                  subst n
                  exact board49
                ·
                  have he : n = 50 := by omega
                  subst n
                  exact board50
              ·
                by_cases h52 : n < 52
                ·
                  have he : n = 51 := by omega
                  subst n
                  exact board51
                ·
                  have he : n = 52 := by omega
                  subst n
                  exact board52
    ·
      by_cases h77 : n < 77
      ·
        by_cases h65 : n < 65
        ·
          by_cases h59 : n < 59
          ·
            by_cases h56 : n < 56
            ·
              by_cases h54 : n < 54
              ·
                have he : n = 53 := by omega
                subst n
                exact board53
              ·
                by_cases h55 : n < 55
                ·
                  have he : n = 54 := by omega
                  subst n
                  exact board54
                ·
                  have he : n = 55 := by omega
                  subst n
                  exact board55
            ·
              by_cases h57 : n < 57
              ·
                have he : n = 56 := by omega
                subst n
                exact board56
              ·
                by_cases h58 : n < 58
                ·
                  have he : n = 57 := by omega
                  subst n
                  exact board57
                ·
                  have he : n = 58 := by omega
                  subst n
                  exact board58
          ·
            by_cases h62 : n < 62
            ·
              by_cases h60 : n < 60
              ·
                have he : n = 59 := by omega
                subst n
                exact board59
              ·
                by_cases h61 : n < 61
                ·
                  have he : n = 60 := by omega
                  subst n
                  exact board60
                ·
                  have he : n = 61 := by omega
                  subst n
                  exact board61
            ·
              by_cases h63 : n < 63
              ·
                have he : n = 62 := by omega
                subst n
                exact board62
              ·
                by_cases h64 : n < 64
                ·
                  have he : n = 63 := by omega
                  subst n
                  exact board63
                ·
                  have he : n = 64 := by omega
                  subst n
                  exact board64
        ·
          by_cases h71 : n < 71
          ·
            by_cases h68 : n < 68
            ·
              by_cases h66 : n < 66
              ·
                have he : n = 65 := by omega
                subst n
                exact board65
              ·
                by_cases h67 : n < 67
                ·
                  have he : n = 66 := by omega
                  subst n
                  exact board66
                ·
                  have he : n = 67 := by omega
                  subst n
                  exact board67
            ·
              by_cases h69 : n < 69
              ·
                have he : n = 68 := by omega
                subst n
                exact board68
              ·
                by_cases h70 : n < 70
                ·
                  have he : n = 69 := by omega
                  subst n
                  exact board69
                ·
                  have he : n = 70 := by omega
                  subst n
                  exact board70
          ·
            by_cases h74 : n < 74
            ·
              by_cases h72 : n < 72
              ·
                have he : n = 71 := by omega
                subst n
                exact board71
              ·
                by_cases h73 : n < 73
                ·
                  have he : n = 72 := by omega
                  subst n
                  exact board72
                ·
                  have he : n = 73 := by omega
                  subst n
                  exact board73
            ·
              by_cases h75 : n < 75
              ·
                have he : n = 74 := by omega
                subst n
                exact board74
              ·
                by_cases h76 : n < 76
                ·
                  have he : n = 75 := by omega
                  subst n
                  exact board75
                ·
                  have he : n = 76 := by omega
                  subst n
                  exact board76
      ·
        by_cases h89 : n < 89
        ·
          by_cases h83 : n < 83
          ·
            by_cases h80 : n < 80
            ·
              by_cases h78 : n < 78
              ·
                have he : n = 77 := by omega
                subst n
                exact board77
              ·
                by_cases h79 : n < 79
                ·
                  have he : n = 78 := by omega
                  subst n
                  exact board78
                ·
                  have he : n = 79 := by omega
                  subst n
                  exact board79
            ·
              by_cases h81 : n < 81
              ·
                have he : n = 80 := by omega
                subst n
                exact board80
              ·
                by_cases h82 : n < 82
                ·
                  have he : n = 81 := by omega
                  subst n
                  exact board81
                ·
                  have he : n = 82 := by omega
                  subst n
                  exact board82
          ·
            by_cases h86 : n < 86
            ·
              by_cases h84 : n < 84
              ·
                have he : n = 83 := by omega
                subst n
                exact board83
              ·
                by_cases h85 : n < 85
                ·
                  have he : n = 84 := by omega
                  subst n
                  exact board84
                ·
                  have he : n = 85 := by omega
                  subst n
                  exact board85
            ·
              by_cases h87 : n < 87
              ·
                have he : n = 86 := by omega
                subst n
                exact board86
              ·
                by_cases h88 : n < 88
                ·
                  have he : n = 87 := by omega
                  subst n
                  exact board87
                ·
                  have he : n = 88 := by omega
                  subst n
                  exact board88
        ·
          by_cases h95 : n < 95
          ·
            by_cases h92 : n < 92
            ·
              by_cases h90 : n < 90
              ·
                have he : n = 89 := by omega
                subst n
                exact board89
              ·
                by_cases h91 : n < 91
                ·
                  have he : n = 90 := by omega
                  subst n
                  exact board90
                ·
                  have he : n = 91 := by omega
                  subst n
                  exact board91
            ·
              by_cases h93 : n < 93
              ·
                have he : n = 92 := by omega
                subst n
                exact board92
              ·
                by_cases h94 : n < 94
                ·
                  have he : n = 93 := by omega
                  subst n
                  exact board93
                ·
                  have he : n = 94 := by omega
                  subst n
                  exact board94
          ·
            by_cases h98 : n < 98
            ·
              by_cases h96 : n < 96
              ·
                have he : n = 95 := by omega
                subst n
                exact board95
              ·
                by_cases h97 : n < 97
                ·
                  have he : n = 96 := by omega
                  subst n
                  exact board96
                ·
                  have he : n = 97 := by omega
                  subst n
                  exact board97
            ·
              by_cases h100 : n < 100
              ·
                by_cases h99 : n < 99
                ·
                  have he : n = 98 := by omega
                  subst n
                  exact board98
                ·
                  have he : n = 99 := by omega
                  subst n
                  exact board99
              ·
                by_cases h101 : n < 101
                ·
                  have he : n = 100 := by omega
                  subst n
                  exact board100
                ·
                  have he : n = 101 := by omega
                  subst n
                  exact board101
  ·
    by_cases h151 : n < 151
    ·
      by_cases h126 : n < 126
      ·
        by_cases h114 : n < 114
        ·
          by_cases h108 : n < 108
          ·
            by_cases h105 : n < 105
            ·
              by_cases h103 : n < 103
              ·
                have he : n = 102 := by omega
                subst n
                exact board102
              ·
                by_cases h104 : n < 104
                ·
                  have he : n = 103 := by omega
                  subst n
                  exact board103
                ·
                  have he : n = 104 := by omega
                  subst n
                  exact board104
            ·
              by_cases h106 : n < 106
              ·
                have he : n = 105 := by omega
                subst n
                exact board105
              ·
                by_cases h107 : n < 107
                ·
                  have he : n = 106 := by omega
                  subst n
                  exact board106
                ·
                  have he : n = 107 := by omega
                  subst n
                  exact board107
          ·
            by_cases h111 : n < 111
            ·
              by_cases h109 : n < 109
              ·
                have he : n = 108 := by omega
                subst n
                exact board108
              ·
                by_cases h110 : n < 110
                ·
                  have he : n = 109 := by omega
                  subst n
                  exact board109
                ·
                  have he : n = 110 := by omega
                  subst n
                  exact board110
            ·
              by_cases h112 : n < 112
              ·
                have he : n = 111 := by omega
                subst n
                exact board111
              ·
                by_cases h113 : n < 113
                ·
                  have he : n = 112 := by omega
                  subst n
                  exact board112
                ·
                  have he : n = 113 := by omega
                  subst n
                  exact board113
        ·
          by_cases h120 : n < 120
          ·
            by_cases h117 : n < 117
            ·
              by_cases h115 : n < 115
              ·
                have he : n = 114 := by omega
                subst n
                exact board114
              ·
                by_cases h116 : n < 116
                ·
                  have he : n = 115 := by omega
                  subst n
                  exact board115
                ·
                  have he : n = 116 := by omega
                  subst n
                  exact board116
            ·
              by_cases h118 : n < 118
              ·
                have he : n = 117 := by omega
                subst n
                exact board117
              ·
                by_cases h119 : n < 119
                ·
                  have he : n = 118 := by omega
                  subst n
                  exact board118
                ·
                  have he : n = 119 := by omega
                  subst n
                  exact board119
          ·
            by_cases h123 : n < 123
            ·
              by_cases h121 : n < 121
              ·
                have he : n = 120 := by omega
                subst n
                exact board120
              ·
                by_cases h122 : n < 122
                ·
                  have he : n = 121 := by omega
                  subst n
                  exact board121
                ·
                  have he : n = 122 := by omega
                  subst n
                  exact board122
            ·
              by_cases h124 : n < 124
              ·
                have he : n = 123 := by omega
                subst n
                exact board123
              ·
                by_cases h125 : n < 125
                ·
                  have he : n = 124 := by omega
                  subst n
                  exact board124
                ·
                  have he : n = 125 := by omega
                  subst n
                  exact board125
      ·
        by_cases h138 : n < 138
        ·
          by_cases h132 : n < 132
          ·
            by_cases h129 : n < 129
            ·
              by_cases h127 : n < 127
              ·
                have he : n = 126 := by omega
                subst n
                exact board126
              ·
                by_cases h128 : n < 128
                ·
                  have he : n = 127 := by omega
                  subst n
                  exact board127
                ·
                  have he : n = 128 := by omega
                  subst n
                  exact board128
            ·
              by_cases h130 : n < 130
              ·
                have he : n = 129 := by omega
                subst n
                exact board129
              ·
                by_cases h131 : n < 131
                ·
                  have he : n = 130 := by omega
                  subst n
                  exact board130
                ·
                  have he : n = 131 := by omega
                  subst n
                  exact board131
          ·
            by_cases h135 : n < 135
            ·
              by_cases h133 : n < 133
              ·
                have he : n = 132 := by omega
                subst n
                exact board132
              ·
                by_cases h134 : n < 134
                ·
                  have he : n = 133 := by omega
                  subst n
                  exact board133
                ·
                  have he : n = 134 := by omega
                  subst n
                  exact board134
            ·
              by_cases h136 : n < 136
              ·
                have he : n = 135 := by omega
                subst n
                exact board135
              ·
                by_cases h137 : n < 137
                ·
                  have he : n = 136 := by omega
                  subst n
                  exact board136
                ·
                  have he : n = 137 := by omega
                  subst n
                  exact board137
        ·
          by_cases h144 : n < 144
          ·
            by_cases h141 : n < 141
            ·
              by_cases h139 : n < 139
              ·
                have he : n = 138 := by omega
                subst n
                exact board138
              ·
                by_cases h140 : n < 140
                ·
                  have he : n = 139 := by omega
                  subst n
                  exact board139
                ·
                  have he : n = 140 := by omega
                  subst n
                  exact board140
            ·
              by_cases h142 : n < 142
              ·
                have he : n = 141 := by omega
                subst n
                exact board141
              ·
                by_cases h143 : n < 143
                ·
                  have he : n = 142 := by omega
                  subst n
                  exact board142
                ·
                  have he : n = 143 := by omega
                  subst n
                  exact board143
          ·
            by_cases h147 : n < 147
            ·
              by_cases h145 : n < 145
              ·
                have he : n = 144 := by omega
                subst n
                exact board144
              ·
                by_cases h146 : n < 146
                ·
                  have he : n = 145 := by omega
                  subst n
                  exact board145
                ·
                  have he : n = 146 := by omega
                  subst n
                  exact board146
            ·
              by_cases h149 : n < 149
              ·
                by_cases h148 : n < 148
                ·
                  have he : n = 147 := by omega
                  subst n
                  exact board147
                ·
                  have he : n = 148 := by omega
                  subst n
                  exact board148
              ·
                by_cases h150 : n < 150
                ·
                  have he : n = 149 := by omega
                  subst n
                  exact board149
                ·
                  have he : n = 150 := by omega
                  subst n
                  exact board150
    ·
      by_cases h176 : n < 176
      ·
        by_cases h163 : n < 163
        ·
          by_cases h157 : n < 157
          ·
            by_cases h154 : n < 154
            ·
              by_cases h152 : n < 152
              ·
                have he : n = 151 := by omega
                subst n
                exact board151
              ·
                by_cases h153 : n < 153
                ·
                  have he : n = 152 := by omega
                  subst n
                  exact board152
                ·
                  have he : n = 153 := by omega
                  subst n
                  exact board153
            ·
              by_cases h155 : n < 155
              ·
                have he : n = 154 := by omega
                subst n
                exact board154
              ·
                by_cases h156 : n < 156
                ·
                  have he : n = 155 := by omega
                  subst n
                  exact board155
                ·
                  have he : n = 156 := by omega
                  subst n
                  exact board156
          ·
            by_cases h160 : n < 160
            ·
              by_cases h158 : n < 158
              ·
                have he : n = 157 := by omega
                subst n
                exact board157
              ·
                by_cases h159 : n < 159
                ·
                  have he : n = 158 := by omega
                  subst n
                  exact board158
                ·
                  have he : n = 159 := by omega
                  subst n
                  exact board159
            ·
              by_cases h161 : n < 161
              ·
                have he : n = 160 := by omega
                subst n
                exact board160
              ·
                by_cases h162 : n < 162
                ·
                  have he : n = 161 := by omega
                  subst n
                  exact board161
                ·
                  have he : n = 162 := by omega
                  subst n
                  exact board162
        ·
          by_cases h169 : n < 169
          ·
            by_cases h166 : n < 166
            ·
              by_cases h164 : n < 164
              ·
                have he : n = 163 := by omega
                subst n
                exact board163
              ·
                by_cases h165 : n < 165
                ·
                  have he : n = 164 := by omega
                  subst n
                  exact board164
                ·
                  have he : n = 165 := by omega
                  subst n
                  exact board165
            ·
              by_cases h167 : n < 167
              ·
                have he : n = 166 := by omega
                subst n
                exact board166
              ·
                by_cases h168 : n < 168
                ·
                  have he : n = 167 := by omega
                  subst n
                  exact board167
                ·
                  have he : n = 168 := by omega
                  subst n
                  exact board168
          ·
            by_cases h172 : n < 172
            ·
              by_cases h170 : n < 170
              ·
                have he : n = 169 := by omega
                subst n
                exact board169
              ·
                by_cases h171 : n < 171
                ·
                  have he : n = 170 := by omega
                  subst n
                  exact board170
                ·
                  have he : n = 171 := by omega
                  subst n
                  exact board171
            ·
              by_cases h174 : n < 174
              ·
                by_cases h173 : n < 173
                ·
                  have he : n = 172 := by omega
                  subst n
                  exact board172
                ·
                  have he : n = 173 := by omega
                  subst n
                  exact board173
              ·
                by_cases h175 : n < 175
                ·
                  have he : n = 174 := by omega
                  subst n
                  exact board174
                ·
                  have he : n = 175 := by omega
                  subst n
                  exact board175
      ·
        by_cases h188 : n < 188
        ·
          by_cases h182 : n < 182
          ·
            by_cases h179 : n < 179
            ·
              by_cases h177 : n < 177
              ·
                have he : n = 176 := by omega
                subst n
                exact board176
              ·
                by_cases h178 : n < 178
                ·
                  have he : n = 177 := by omega
                  subst n
                  exact board177
                ·
                  have he : n = 178 := by omega
                  subst n
                  exact board178
            ·
              by_cases h180 : n < 180
              ·
                have he : n = 179 := by omega
                subst n
                exact board179
              ·
                by_cases h181 : n < 181
                ·
                  have he : n = 180 := by omega
                  subst n
                  exact board180
                ·
                  have he : n = 181 := by omega
                  subst n
                  exact board181
          ·
            by_cases h185 : n < 185
            ·
              by_cases h183 : n < 183
              ·
                have he : n = 182 := by omega
                subst n
                exact board182
              ·
                by_cases h184 : n < 184
                ·
                  have he : n = 183 := by omega
                  subst n
                  exact board183
                ·
                  have he : n = 184 := by omega
                  subst n
                  exact board184
            ·
              by_cases h186 : n < 186
              ·
                have he : n = 185 := by omega
                subst n
                exact board185
              ·
                by_cases h187 : n < 187
                ·
                  have he : n = 186 := by omega
                  subst n
                  exact board186
                ·
                  have he : n = 187 := by omega
                  subst n
                  exact board187
        ·
          by_cases h194 : n < 194
          ·
            by_cases h191 : n < 191
            ·
              by_cases h189 : n < 189
              ·
                have he : n = 188 := by omega
                subst n
                exact board188
              ·
                by_cases h190 : n < 190
                ·
                  have he : n = 189 := by omega
                  subst n
                  exact board189
                ·
                  have he : n = 190 := by omega
                  subst n
                  exact board190
            ·
              by_cases h192 : n < 192
              ·
                have he : n = 191 := by omega
                subst n
                exact board191
              ·
                by_cases h193 : n < 193
                ·
                  have he : n = 192 := by omega
                  subst n
                  exact board192
                ·
                  have he : n = 193 := by omega
                  subst n
                  exact board193
          ·
            by_cases h197 : n < 197
            ·
              by_cases h195 : n < 195
              ·
                have he : n = 194 := by omega
                subst n
                exact board194
              ·
                by_cases h196 : n < 196
                ·
                  have he : n = 195 := by omega
                  subst n
                  exact board195
                ·
                  have he : n = 196 := by omega
                  subst n
                  exact board196
            ·
              by_cases h199 : n < 199
              ·
                by_cases h198 : n < 198
                ·
                  have he : n = 197 := by omega
                  subst n
                  exact board197
                ·
                  have he : n = 198 := by omega
                  subst n
                  exact board198
              ·
                by_cases h200 : n < 200
                ·
                  have he : n = 199 := by omega
                  subst n
                  exact board199
                ·
                  have he : n = 200 := by omega
                  subst n
                  exact board200
end HalfTurnCertificate
theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R2.H1 := HalfTurnCertificate.certifyAll
