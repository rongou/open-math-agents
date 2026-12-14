import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H3_R1
import Mathlib

/-!
Subset sums of prime-free divisors supply residue representatives for lifting
an interval of proper-divisor sums. A bounded search controls the two final
prime extensions and certifies the lower bound on the excess.

The subset-sum masks, greedy extension, and divisor-sum identity at three
follow `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R1.H4`.
The prime-power abundancy ceilings follow
`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H1`.
-/

namespace OMA.Erdos470Seven

open Finset ArithmeticFunction

private def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

private lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

private lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

private def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

private lemma strictlyInc_pairwise : ∀ {l : List ℕ}, strictlyInc l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpw := strictlyInc_pairwise h.2
    refine .cons ?_ hpw
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

private lemma strictlyInc_nodup {l : List ℕ} (h : strictlyInc l = true) : l.Nodup :=
  (strictlyInc_pairwise h).imp Nat.ne_of_lt

private def checkGreedy (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | S, d :: rest => decide (2 * C + d ≤ S + 1) && checkGreedy C (S + d) rest

private lemma checkGreedy_sound : ∀ {rest : List ℕ} {D : Finset ℕ} {C S : ℕ},
    checkGreedy C S rest = true →
    rest.Nodup →
    (∀ d ∈ rest, d ∉ D) →
    C ≤ S →
    Covered D C (S - C) →
    Covered (D ∪ rest.toFinset) C (S + rest.sum - C)
  | [], D, C, S, _, _, _, _, hcov => by simpa using hcov
  | d :: rest, D, C, S, hchk, hnd, hdisj, hCS, hcov => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hdD : d ∉ D := hdisj d (by simp)
    have hcov1 : Covered (insert d D) C (S + d - C) := by
      rw [show S + d - C = S - C + d by omega]
      exact subsetSumIntervalInsert hdD hcov (by omega)
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hD
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hD
    have hrec := checkGreedy_sound hchk.2 hnd' hdisj' (by omega) hcov1
    have hunion : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp [List.toFinset_cons]
    rw [hunion] at hrec
    simpa [List.sum_cons, add_assoc] using hrec

private def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

private lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1

private def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insertSorted x as

private def sortDivisors : List ℕ → List ℕ
  | [] => []
  | a :: as => insertSorted a (sortDivisors as)

private def properDivsFromFactors (ps : List ℕ) (m : ℕ) : List ℕ :=
  let ds := ps.foldl (fun ds p => ds.flatMap fun d => [d, d * p]) [1, 3, 9, 27]
  sortDivisors (ds.filter (· < m))

private def checkDivSet (ps : List ℕ) (m prefLen C targetSum : ℕ) : Bool :=
  let ds := properDivsFromFactors ps m
  let pref := ds.take prefLen
  let rest := ds.drop prefLen
  let Spref := pref.sum
  let bits := subsetMask pref
  strictlyInc ds &&
  ds.all (fun d => m % d == 0 && decide (d < m)) &&
  (ds.sum == targetSum) &&
  decide (2 * C ≤ Spref) &&
  checkBitsRange bits C (Spref - C) &&
  checkGreedy C Spref rest

private lemma checkDivSet_sound {ps : List ℕ} {m prefLen C targetSum : ℕ}
    (hchk : checkDivSet ps m prefLen C targetSum = true) :
    ∃ D : Finset ℕ,
      (∀ d ∈ D, d ∣ m ∧ d < m) ∧
      ∑ d ∈ D, d = targetSum ∧
      Covered D C (targetSum - C) := by
  unfold checkDivSet at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hsum_eq⟩, h2C⟩, hbits⟩, hgreedy⟩ := hchk
  set ds := properDivsFromFactors ps m
  set pref := ds.take prefLen
  set rest := ds.drop prefLen
  have hnd : ds.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = ds := List.take_append_drop prefLen ds
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hnd_pref : pref.Nodup := (List.nodup_append.mp hnd_split).1
  have hnd_rest : rest.Nodup := (List.nodup_append.mp hnd_split).2.1
  have hdisj_pr : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hmem
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hmem) d hd rfl
  have hcov_pref : Covered pref.toFinset C (pref.sum - C) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hnd_pref (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) C (pref.sum + rest.sum - C) :=
    checkGreedy_sound hgreedy hnd_rest hdisj_pr (by omega) hcov_pref
  have hfin_eq : pref.toFinset ∪ rest.toFinset = ds.toFinset := by
    rw [← hsplit, List.toFinset_append]
  have hsum_add : pref.sum + rest.sum = ds.sum := by
    rw [← List.sum_append, hsplit]
  rw [hfin_eq, hsum_add, hsum_eq] at hcov_all
  refine ⟨ds.toFinset, ?_, ?_, hcov_all⟩
  · intro d hd
    have h1 := hdvd d (List.mem_toFinset.mp hd)
    exact ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩
  · simpa [List.sum_toFinset _ hnd] using hsum_eq

private def SmallPrime (p : ℕ) : Prop :=
  p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29

private lemma baseCover {p : ℕ} (hp : SmallPrime p) :
    Covered (3861 * p).properDivisors 36 (2000 * p) := by
  have aux {p S : ℕ} (h : checkDivSet [11, 13, p] (3861 * p) 8 36 S = true)
      (hS : 2000 * p ≤ S - 36) : Covered (3861 * p).properDivisors 36 (2000 * p) := by
    obtain ⟨D, hD, _, hcov⟩ := checkDivSet_sound h
    intro x hx hxt
    obtain ⟨t, ht, hsum⟩ := hcov x hx (hxt.trans hS)
    exact ⟨t, fun d hd => Nat.mem_properDivisors.mpr (hD d (ht hd)), hsum⟩
  rcases hp with rfl | rfl | rfl | rfl
  · exact aux (S := 55323) (by decide) (by decide)
  · exact aux (S := 61041) (by decide) (by decide)
  · exact aux (S := 72477) (by decide) (by decide)
  · exact aux (S := 89631) (by decide) (by decide)

private lemma properDivisors_mono {m n : ℕ} (hmn : m ∣ n) (hn : 0 < n) :
    m.properDivisors ⊆ n.properDivisors := by
  intro d hd
  obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdiv.trans hmn, hlt.trans_le (Nat.le_of_dvd hn hmn)⟩

private def Residues (m p A : ℕ) : Prop :=
  ∀ r < p, ∃ d ≤ A, d % p = r ∧
    ∃ t ⊆ m.properDivisors, (∀ a ∈ t, ¬p ∣ a) ∧ ∑ a ∈ t, a = d

private lemma residues_mono {m n p A : ℕ} (hmn : m ∣ n) (hn : 0 < n)
    (h : Residues m p A) : Residues n p A := by
  intro r hr
  obtain ⟨d, hd, he, t, ht, hp, hsum⟩ := h r hr
  exact ⟨d, hd, he, t, ht.trans (properDivisors_mono hmn hn), hp, hsum⟩

private def checkResidues (m p A : ℕ) (ds : List ℕ) : Bool :=
  let mask := subsetMask ds
  strictlyInc ds &&
    ds.all (fun d => m % d == 0 && decide (d < m) && decide (¬ p ∣ d)) &&
    (List.range p).all fun r => (List.range (A + 1)).any fun v => v % p == r && mask.testBit v

private lemma checkResidues_sound {m p A : ℕ} {ds : List ℕ}
    (h : checkResidues m p A ds = true) : Residues m p A := by
  simp only [checkResidues, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨hinc, hds⟩, hres⟩ := h
  intro r hr
  obtain ⟨v, hv, hvr⟩ := List.any_eq_true.mp (hres r (List.mem_range.mpr hr))
  simp only [Bool.and_eq_true] at hvr
  obtain ⟨hvr, hbit⟩ := hvr
  obtain ⟨t, ht, hsum⟩ := subsetSum_of_testBit (strictlyInc_nodup hinc) hbit
  refine ⟨v, by have := List.mem_range.mp hv; omega, beq_iff_eq.mp hvr, t, ?_, ?_, hsum⟩
  · intro d hd
    have h := hds d (List.mem_toFinset.mp (ht hd))
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.1.1, h.1.2⟩
  · intro d hd
    have h := hds d (List.mem_toFinset.mp (ht hd))
    exact h.2

private lemma residues_three : Residues 3861 3 11 :=
  checkResidues_sound (ds := [1, 11, 13]) (by decide)

private lemma residues_eleven : Residues 3861 11 40 :=
  checkResidues_sound (ds := [1, 3, 9, 13, 27, 39]) (by decide)

private lemma residues_thirteen : Residues 3861 13 45 :=
  checkResidues_sound (ds := [1, 3, 9, 11, 27, 33]) (by decide)

private lemma residues_small {p : ℕ} (hp : SmallPrime p) : Residues 3861 p 64 := by
  have aux {p : ℕ} (h : checkResidues 3861 p 64 [1, 3, 9, 11, 13, 27, 33, 39] = true) :=
    checkResidues_sound h
  rcases hp with rfl | rfl | rfl | rfl <;> exact aux (by decide)

private lemma residues_of_cover {m p T : ℕ} (hp : 0 < p) (hnd : ¬ p ∣ m)
    (hT : 36 + p - 1 ≤ T) (hcov : Covered m.properDivisors 36 T) :
    Residues m p (36 + p - 1) := by
  intro r hr
  let d := 36 + (r + p - 36 % p) % p
  have hmod := Nat.mod_lt (r + p - 36 % p) hp
  have h36mod := Nat.mod_lt 36 hp
  have hl : 36 ≤ d := Nat.le_add_right _ _
  have hd : d ≤ 36 + p - 1 := by dsimp [d]; omega
  have hrem : d % p = r := by
    change (36 + (r + p - 36 % p) % p) % p = r
    calc
      _ = (36 % p + ((r + p - 36 % p) % p) % p) % p := Nat.add_mod _ _ _
      _ = (36 % p + (r + p - 36 % p)) % p := by
        have h := Nat.add_mod (36 % p) (r + p - 36 % p) p
        simpa only [Nat.mod_mod] using h.symm
      _ = r := by rw [show 36 % p + (r + p - 36 % p) = r + p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  obtain ⟨t, ht, hsum⟩ := hcov d hl (hd.trans hT)
  exact ⟨d, hd, hrem, t, ht, fun x hx hx' => hnd (hx'.trans (Nat.mem_properDivisors.mp (ht hx)).1), hsum⟩

private lemma cover_mul {m p A T : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hres : Residues m p A) (hcov : Covered m.properDivisors 36 T)
    (hstep : p * 36 + A ≤ T + 1) : Covered (m * p).properDivisors 36 (T * p) := by
  intro x hx hxt
  have hmp : 0 < m * p := Nat.mul_pos hm hp
  have hsub := properDivisors_mono (dvd_mul_right m p) hmp
  by_cases hsmall : x ≤ T
  · obtain ⟨t, ht, ht'⟩ := hcov x hx hsmall
    exact ⟨t, ht.trans hsub, ht'⟩
  obtain ⟨a, ha, hamod, u, hu, hfree, hsum⟩ := hres (x % p) (Nat.mod_lt x hp)
  have hax : a ≤ x := by omega
  have hpa : p ∣ x - a := Nat.ModEq.dvd' hamod
  obtain ⟨y, hy⟩ := hpa
  have hxy : x = a + p * y := by omega
  have hyl : 36 ≤ y := by
    apply Nat.le_of_mul_le_mul_left _ hp
    omega
  have hyh : y ≤ T := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [mul_comm p T]
    omega
  obtain ⟨t, ht, hts⟩ := hcov y hyl hyh
  have hdis : Disjoint u (t.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro z hz hzi
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hzi
    exact hfree _ hz (dvd_mul_right p d)
  refine ⟨u ∪ t.image (p * ·), ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hsub (hu hz)
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp (ht hd)
      rw [mul_comm p d]
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_right hdiv p, Nat.mul_lt_mul_of_pos_right hlt hp⟩
  · rw [Finset.sum_union hdis, hsum,
      Finset.sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp he),
      ← Finset.mul_sum, hts, hxy]

private lemma cover_mul_pow {m p A T : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hres : Residues m p A) (hcov : Covered m.properDivisors 36 T)
    (hstep : p * 36 + A ≤ T + 1) (e : ℕ) :
    Covered (m * p ^ e).properDivisors 36 (T * p ^ e) := by
  induction e with
  | zero => simpa using hcov
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    have hpow : 0 < p ^ e := pow_pos hp _
    have hm' := Nat.mul_pos hm hpow
    have hstep' := hstep.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right T hpow) 1)
    exact cover_mul hm' hp (residues_mono (dvd_mul_right m _) hm' hres) ih hstep'

private lemma pp_of_sum {n : ℕ} (ha : n.Abundant)
    (h : ∃ t ⊆ n.properDivisors, ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := h
  refine ⟨ha.pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  unfold Nat.Abundant at ha
  omega

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => 1 + p * powerSum p e

private lemma powerSum_eq_sum (p e : ℕ) :
    powerSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih =>
    rw [powerSum, ih, Finset.mul_sum, Finset.sum_range_succ' (fun i => p ^ i) (e + 1)]
    simp_rw [pow_succ', pow_zero]
    exact add_comm _ _

private lemma powerSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = powerSum p e := by
  rw [sigma_one_apply_prime_pow hp, powerSum_eq_sum]

private lemma powerSum_pos (p e : ℕ) : 0 < powerSum p e := by
  cases e <;> simp [powerSum]

private def ceiling (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private def powerIndex (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

private lemma powerIndex_nonneg (p e : ℕ) : 0 ≤ powerIndex p e := by
  unfold powerIndex
  positivity

private lemma ceiling_nonneg (p : ℕ) (hp : 2 ≤ p) : 0 ≤ ceiling p := by
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp')

private lemma powerIndex_le_ceiling {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    powerIndex p e ≤ ceiling p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  rw [powerIndex, ceiling, powerSum_eq_sum, Nat.cast_sum]
  push_cast
  rw [div_le_div_iff₀ (pow_pos (by linarith : (0 : ℚ) < p) _) (sub_pos.mpr hpq),
    geom_sum_mul, pow_succ]
  linarith

private lemma ceiling_antitone {b p : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) :
    ceiling p ≤ ceiling b := by
  have hbq : (1 : ℚ) < b := by exact_mod_cast hb
  have hbpq : (b : ℚ) ≤ p := by exact_mod_cast hbp
  rw [ceiling, ceiling, div_le_div_iff₀ (sub_pos.mpr (hbq.trans_le hbpq)) (sub_pos.mpr hbq)]
  nlinarith only [hbpq]

private lemma powerSum_floor {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    powerSum p e * (b - 1) ≤ b * p ^ e := by
  have h := (powerIndex_le_ceiling (hb.trans hbp) e).trans (ceiling_antitone hb hbp)
  have hb' : (1 : ℚ) < b := by exact_mod_cast hb
  have hp' : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
  rw [powerIndex, ceiling, div_le_div_iff₀ (pow_pos hp' _) (sub_pos.mpr hb')] at h
  have hb₁ : 1 ≤ b := by omega
  rw [← Nat.cast_one (R := ℚ), ← Nat.cast_sub hb₁] at h
  exact_mod_cast h

private lemma prime_pow_dvd_of_le {p n e : ℕ} (h : e ≤ n.factorization p) : p ^ e ∣ n :=
  (pow_dvd_pow p h).trans (Nat.ordProj_dvd n p)

private lemma deficient_sigma {m : ℕ} (h : m.Deficient) : sigma 1 m < 2 * m := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at h
  omega

private lemma abundant_sigma {m : ℕ} (h : m.Abundant) : 2 * m < sigma 1 m := by
  simpa only [sigma_one_apply] using Nat.abundant_iff_sum_divisors.mp h

private lemma factorization_as_list {n : ℕ} (hn : n ≠ 0) :
    (n.primeFactors.sort.map (fun p => p ^ n.factorization p)).prod = n := by
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

private lemma sigma_as_list {n : ℕ} (hn : n ≠ 0) :
    sigma 1 n = (n.primeFactors.sort.map (fun p => powerSum p (n.factorization p))).prod := by
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset,
    sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp [powerSum_eq_sum]

private lemma abundancy_as_list {n : ℕ} (hn : n ≠ 0) :
    n.abundancyIndex = (n.primeFactors.sort.map (fun p => powerIndex p (n.factorization p))).prod := by
  rw [Nat.abundancyIndex, ← sigma_one_apply, sigma_as_list hn]
  conv_lhs =>
    arg 2
    rw [← factorization_as_list hn]
  generalize n.primeFactors.sort = ps
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul] at *
    rw [mul_div_mul_comm, ih, powerIndex, Nat.cast_pow]

private lemma powerIndex_prod_nonneg (n : ℕ) (ps : List ℕ) :
    0 ≤ (ps.map (fun p => powerIndex p (n.factorization p))).prod := by
  refine List.prod_nonneg fun x hx => ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  exact powerIndex_nonneg _ _

private lemma ranked_ceiling (n : ℕ) {bs ps : List ℕ}
    (h : List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p) bs ps) :
    (ps.map (fun p => powerIndex p (n.factorization p))).prod ≤ (bs.map ceiling).prod := by
  induction h with
  | nil => simp
  | @cons b p bs ps hb _ ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul
      ((powerIndex_le_ceiling (hb.1.trans hb.2) _).trans (ceiling_antitone hb.1 hb.2))
      ih (powerIndex_prod_nonneg n ps) (ceiling_nonneg b hb.1)

private def limit : ℕ := 10 ^ 21 - 1

private def checkPowers (p baseSum bound : ℕ) (check : ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → Bool
  | 0, m, _ => decide (bound < m)
  | fuel + 1, m, S =>
    if bound < m then true
    else check m S && checkPowers p baseSum bound check fuel (m * p) (S * p + baseSum)

private def scanPowers (p m S bound first : ℕ) (check : ℕ → ℕ → Bool) : Bool :=
  checkPowers p S bound check 45 (m * p ^ first) (S * powerSum p first)

private def checkOddsBound (limA : ℕ) (check : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | first, fuel + 1 =>
    if limA < first * first then true
    else check first && checkOddsBound limA check (first + 2) fuel

private def admissible (p : ℕ) : Bool :=
  (p % 2 == 1) && (p % 3 != 0) && (p % 5 != 0) && (p % 7 != 0) && (p % 11 != 0) && (p % 13 != 0)

private def wideExcess (m S : ℕ) : Bool :=
  decide (S ≤ 2 * m) || decide (2 * m + 36 ≤ S)

private def fastKill (p q S : ℕ) : Bool :=
  S % 27 == 0 || S % 11 == 0 || S % 13 == 0 || S % p == 0 || S % q == 0 ||
    (p == 17 && S % 9 == 0)

private def GoodExcess (p q r E : ℕ) : Prop :=
  36 ≤ E ∨ 27 ∣ E ∨ 11 ∣ E ∨ 13 ∣ E ∨ p ∣ E ∨ q ∣ E ∨ r ∣ E ∨ (p = 17 ∧ 9 ∣ E)

/-- For a deficient prefix with deficit D ≥ 1024 and divisor sum S, an excess
    in [1, 35] forces the final prime to be S / D when it occurs once.
    A repeated final prime in a primitive abundant extension must be S / D + 1. -/
private def checkLast (p q r B S : ℕ) : Bool :=
  if 2 * B ≤ S then true
  else if fastKill p q S || S % r == 0 then true
  else
    let k := S / (2 * B - S)
    (if r + 2 ≤ k ∧ admissible k = true ∧ B * k ≤ limit then
      wideExcess (B * k) (S * (k + 1)) else true) &&
    (if r + 2 ≤ k + 1 ∧ admissible (k + 1) = true then
      scanPowers (k + 1) B S limit 2 wideExcess else true)

private def checkDeficit (m S : ℕ) : Bool :=
  decide (2 * m ≤ S) || decide (S + 1024 ≤ 2 * m)

private def checkPrefix (p q A S : ℕ) : Bool :=
  if 2 * A ≤ S then true
  else if S * (q + 2) * (q + 4) ≤ 2 * A * (q + 1) * (q + 3) then true
  else
    let D := 2 * A - S
    let near := S / D + 1
    let limA := limit / A
    let hi := 2 * S / D + 2
    let lo0 := max (q + 2) near
    let lo := if lo0 % 2 == 0 then lo0 + 1 else lo0
    decide (1024 ≤ D) &&
    (if q + 2 ≤ near ∧ near * near ≤ limA ∧ admissible near = true then
      scanPowers near A S (limit / (near + 2)) 1 checkDeficit else true) &&
    (fastKill p q S ||
      if hi < lo then true
      else
        checkOddsBound limA (fun r => if admissible r then
          scanPowers r A S (limit / (r + 2)) 1 (checkLast p q r) else true)
          lo ((hi - lo) / 2 + 1))

private def checkHead (p q a : ℕ) : Bool :=
  let bound := limit / ((q + 2) * (q + 2))
  scanPowers 11 (3 ^ a) (powerSum 3 a) (bound / (13 * p * q)) 1 fun m S =>
    scanPowers 13 m S (bound / (p * q)) 1 fun m S =>
      scanPowers p m S (bound / q) 1 fun m S =>
        scanPowers q m S bound 1 (checkPrefix p q)

private lemma checkPowers_sound {p m S bound : ℕ} {check : ℕ → ℕ → Bool}
    (hp : 0 < p) {fuel j e : ℕ} (hje : j ≤ e) (hsize : m * p ^ e ≤ bound)
    (h : checkPowers p S bound check fuel (m * p ^ j) (S * powerSum p j) = true) :
    check (m * p ^ e) (S * powerSum p e) = true := by
  have hsmall : m * p ^ j ≤ bound :=
    (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp hje)).trans hsize
  induction fuel generalizing j with
  | zero => simp [checkPowers, hsmall.not_gt] at h
  | succ fuel ih =>
    simp only [checkPowers, if_neg hsmall.not_gt, Bool.and_eq_true] at h
    rcases hje.eq_or_lt with heq | hlt
    · simpa only [heq] using h.1
    · apply ih (j := j + 1) hlt
      · rw [pow_succ, ← mul_assoc, powerSum]
        convert h.2 using 2
        ring
      · exact (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp hlt)).trans hsize

private lemma scanPowers_sound {p m S bound first e : ℕ} {check : ℕ → ℕ → Bool}
    (hp : 0 < p) (hfirst : first ≤ e) (hsize : m * p ^ e ≤ bound)
    (h : scanPowers p m S bound first check = true) :
    check (m * p ^ e) (S * powerSum p e) = true :=
  checkPowers_sound hp hfirst hsize h

private lemma checkOddsBound_sound {limA : ℕ} {check : ℕ → Bool} {first count i : ℕ}
    (h : checkOddsBound limA check first count = true) (hi : i < count)
    (hsq : (first + 2 * i) * (first + 2 * i) ≤ limA) :
    check (first + 2 * i) = true := by
  induction count generalizing first i with
  | zero => omega
  | succ count ih =>
    have hfirst : first * first ≤ limA :=
      (Nat.mul_le_mul (by omega) (by omega)).trans hsq
    simp only [checkOddsBound, if_neg hfirst.not_gt, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      rw [show first + 2 * (i + 1) = first + 2 + 2 * i by omega] at hsq ⊢
      exact ih h.2 (by omega) hsq

private lemma admissible_prime {p : ℕ} (hp : p.Prime) (hp13 : 13 < p) :
    admissible p = true := by
  have hmod (k : ℕ) (hk : 2 ≤ k) (hkp : k < p) : p % k ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  have h2 := hmod 2 (by decide) (by omega)
  simp only [admissible, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨by omega, hmod 3 (by decide) (by omega)⟩,
    hmod 5 (by decide) (by omega)⟩, hmod 7 (by decide) (by omega)⟩,
    hmod 11 (by decide) (by omega)⟩, hmod 13 (by decide) (by omega)⟩

private lemma dvd_excess {d A S x y : ℕ} (hS : d ∣ S) (hA : d ∣ A) :
    d ∣ S * y - 2 * (A * x) := by
  have hl : d ∣ S * y := dvd_mul_of_dvd_left hS y
  have hr : d ∣ 2 * (A * x) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hA x) 2
  exact Nat.dvd_sub hl hr

private lemma goodExcess_of_fastKill {p q r A S x y : ℕ}
    (hdiv : 27 ∣ A ∧ 11 ∣ A ∧ 13 ∣ A ∧ p ∣ A ∧ q ∣ A)
    (h : fastKill p q S = true) :
    GoodExcess p q r (S * y - 2 * (A * x)) := by
  obtain ⟨h27, h11, h13, hp, hq⟩ := hdiv
  simp only [fastKill, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (((((h | h) | h) | h) | h) | ⟨hp17, h9⟩)
  · exact Or.inr (Or.inl (dvd_excess (Nat.dvd_of_mod_eq_zero h) h27))
  · exact Or.inr (Or.inr (Or.inl (dvd_excess (Nat.dvd_of_mod_eq_zero h) h11)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (dvd_excess (Nat.dvd_of_mod_eq_zero h) h13))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dvd_excess (Nat.dvd_of_mod_eq_zero h) hp)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dvd_excess (Nat.dvd_of_mod_eq_zero h) hq))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hp17, dvd_excess (Nat.dvd_of_mod_eq_zero h9) (dvd_trans (by decide : 9 ∣ 27) h27)⟩))))))

private lemma one_prime_bound {B S p e : ℕ} (hp : 2 ≤ p) (hd : S < 2 * B)
    (hab : 2 * (B * p ^ e) < S * powerSum p e) : (2 * B - S) * (p - 1) < S := by
  have hpred : 0 < p - 1 := by omega
  have h : (2 * B) * (p - 1) < S * p := by
    apply Nat.lt_of_mul_lt_mul_right (a := p ^ e)
    calc
      (2 * B) * (p - 1) * p ^ e = (2 * (B * p ^ e)) * (p - 1) := by ring
      _ < (S * powerSum p e) * (p - 1) := Nat.mul_lt_mul_of_pos_right hab hpred
      _ = S * (powerSum p e * (p - 1)) := by ring
      _ ≤ S * (p * p ^ e) := Nat.mul_le_mul_left _ (powerSum_floor hp le_rfl _)
      _ = S * p * p ^ e := by ring
  have hp' : p - 1 + 1 = p := by omega
  have hs : S * (p - 1) + S = S * p := by
    calc
      _ = S * (p - 1 + 1) := by ring
      _ = _ := by rw [hp']
  have hfull : (2 * B - S) * (p - 1) + S * (p - 1) = (2 * B) * (p - 1) := by
    rw [← add_mul, Nat.sub_add_cancel hd.le]
  omega

private lemma two_prime_sq_bound {A S r s f g : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s)
    (hd : S < 2 * A) (hab : 2 * (A * r ^ f * s ^ g) < S * powerSum r f * powerSum s g) :
    (2 * A - S) * (r - 1) ^ 2 < S * (2 * r - 1) := by
  have hpred : 0 < r - 1 := by omega
  have hmul := Nat.mul_le_mul (powerSum_floor hr le_rfl f) (powerSum_floor hr hrs g)
  have h : (2 * A) * (r - 1) ^ 2 < S * r ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_right (a := r ^ f * s ^ g)
    calc
      (2 * A) * (r - 1) ^ 2 * (r ^ f * s ^ g) =
          2 * (A * r ^ f * s ^ g) * (r - 1) ^ 2 := by ring
      _ < (S * powerSum r f * powerSum s g) * (r - 1) ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hab (pow_pos hpred _)
      _ = S * ((powerSum r f * (r - 1)) * (powerSum s g * (r - 1))) := by ring
      _ ≤ S * ((r * r ^ f) * (r * s ^ g)) := Nat.mul_le_mul_left _ hmul
      _ = S * r ^ 2 * (r ^ f * s ^ g) := by ring
  have hr' : r ^ 2 = (r - 1) ^ 2 + (2 * r - 1) := by
    zify [show 1 ≤ r by omega, show 1 ≤ 2 * r by omega]
    ring
  have hfull : (2 * A - S) * (r - 1) ^ 2 + S * (r - 1) ^ 2 =
      (2 * A) * (r - 1) ^ 2 := by
    rw [← add_mul, Nat.sub_add_cancel hd.le]
  rw [hr', mul_add] at h
  omega

private lemma two_prime_bound {A S r s f g : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s)
    (hd : S < 2 * A) (hab : 2 * (A * r ^ f * s ^ g) < S * powerSum r f * powerSum s g) :
    (2 * A - S) * (r - 1) < 3 * S := by
  have h' := two_prime_sq_bound hr hrs hd hab
  apply Nat.lt_of_mul_lt_mul_right (a := r - 1)
  calc
    (2 * A - S) * (r - 1) * (r - 1) = (2 * A - S) * (r - 1) ^ 2 := by ring
    _ < S * (2 * r - 1) := h'
    _ ≤ S * (3 * (r - 1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 3 * S * (r - 1) := by ring

private lemma two_prime_bound_tight {A S r s f g : ℕ} (hr : 3 ≤ r) (hrs : r ≤ s)
    (hd : S < 2 * A) (hab : 2 * (A * r ^ f * s ^ g) < S * powerSum r f * powerSum s g) :
    (2 * A - S) * (r - 2) < 2 * S := by
  have h' := two_prime_sq_bound (by omega : 2 ≤ r) hrs hd hab
  have hpoly : (2 * r - 1) * (r - 2) ≤ 2 * (r - 1) ^ 2 := by
    zify [show 1 ≤ r by omega, show 2 ≤ r by omega, show 1 ≤ 2 * r by omega]
    nlinarith
  apply Nat.lt_of_mul_lt_mul_right (a := (r - 1) ^ 2)
  calc
    (2 * A - S) * (r - 2) * (r - 1) ^ 2 = (2 * A - S) * (r - 1) ^ 2 * (r - 2) := by ring
    _ < S * (2 * r - 1) * (r - 2) := Nat.mul_lt_mul_of_pos_right h' (by omega)
    _ = S * ((2 * r - 1) * (r - 2)) := by ring
    _ ≤ S * (2 * (r - 1) ^ 2) := Nat.mul_le_mul_left _ hpoly
    _ = 2 * S * (r - 1) ^ 2 := by ring

private lemma two_prime_abundancy_ceil {A S q r s f g : ℕ}
    (hq : 1 ≤ q) (hqr : q + 2 ≤ r) (hrs : r + 2 ≤ s)
    (hab : 2 * (A * r ^ f * s ^ g) < S * powerSum r f * powerSum s g) :
    2 * A * (q + 1) * (q + 3) < S * (q + 2) * (q + 4) := by
  have hrfloor : powerSum r f * (q + 1) ≤ (q + 2) * r ^ f := by
    simpa [Nat.add_sub_cancel] using powerSum_floor (b := q + 2) (by omega) hqr f
  have hsfloor : powerSum s g * (q + 3) ≤ (q + 4) * s ^ g := by
    simpa [Nat.add_sub_cancel] using powerSum_floor (b := q + 4) (by omega) (by omega : q + 4 ≤ s) g
  have hmul := Nat.mul_le_mul hrfloor hsfloor
  apply Nat.lt_of_mul_lt_mul_right (a := r ^ f * s ^ g)
  calc
    2 * A * (q + 1) * (q + 3) * (r ^ f * s ^ g) =
        2 * (A * r ^ f * s ^ g) * ((q + 1) * (q + 3)) := by ring
    _ < (S * powerSum r f * powerSum s g) * ((q + 1) * (q + 3)) :=
        Nat.mul_lt_mul_of_pos_right hab (by positivity)
    _ = S * ((powerSum r f * (q + 1)) * (powerSum s g * (q + 3))) := by ring
    _ ≤ S * (((q + 2) * r ^ f) * ((q + 4) * s ^ g)) := Nat.mul_le_mul_left _ hmul
    _ = S * (q + 2) * (q + 4) * (r ^ f * s ^ g) := by ring

private lemma first_prime_deficit {A S p : ℕ} (hd : S < 2 * A)
    (h : S * (p + 1) < 2 * (A * p)) : S < (2 * A - S) * p := by
  have hp : (2 * A - S) * p + S * p = 2 * (A * p) := by
    rw [← add_mul, Nat.sub_add_cancel hd.le, mul_assoc]
  rw [mul_add, mul_one] at h
  omega

private lemma div_eq_of_lower_upper {S D k : ℕ} (hD : 0 < D)
    (hlo : k * D ≤ S) (hhi : S < (k + 1) * D) : S / D = k :=
  le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hD).mpr hhi))
    ((Nat.le_div_iff_mul_le hD).mpr hlo)

private lemma checkLast_sound {p q r B S s g : ℕ} (h : checkLast p q r B S = true)
    (hdiv : 27 ∣ B ∧ 11 ∣ B ∧ 13 ∣ B ∧ p ∣ B ∧ q ∣ B ∧ r ∣ B)
    (hrs : r + 2 ≤ s) (hs : s.Prime) (hs13 : 13 < s)
    (hg : 1 ≤ g) (hd : S < 2 * B) (hD : 1024 ≤ 2 * B - S)
    (hsize : B * s ^ g ≤ limit) (hab : 2 * (B * s ^ g) < S * powerSum s g)
    (hfirst : 1 < g → S * (s + 1) < 2 * (B * s)) :
    GoodExcess p q r (S * powerSum s g - 2 * (B * s ^ g)) := by
  have hS : ¬ 2 * B ≤ S := Nat.not_le.mpr hd
  dsimp only [checkLast] at h
  rw [if_neg hS] at h
  by_cases hkill : (fastKill p q S || S % r == 0) = true
  · simp only [Bool.or_eq_true, beq_iff_eq] at hkill
    rcases hkill with hfk | hr0
    · exact goodExcess_of_fastKill ⟨hdiv.1, hdiv.2.1, hdiv.2.2.1, hdiv.2.2.2.1, hdiv.2.2.2.2.1⟩ hfk
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (dvd_excess (Nat.dvd_of_mod_eq_zero hr0) hdiv.2.2.2.2.2)))))))
  rw [if_neg hkill] at h
  simp only [Bool.and_eq_true] at h
  have hsadm := admissible_prime hs hs13
  have hDpos : 0 < 2 * B - S := by omega
  apply Or.inl
  by_cases hg1 : g = 1
  · subst g
    simp only [pow_one] at hsize hab ⊢
    rw [show powerSum s 1 = s + 1 by simp [powerSum, Nat.add_comm]] at hab ⊢
    by_contra! hsmall
    have hsplit : 2 * (B * s) = (2 * B - S) * s + S * s := by
      rw [← add_mul, Nat.sub_add_cancel hd.le]
      ring
    have hsum : S * (s + 1) = S * s + S := by ring
    have hnext : (s + 1) * (2 * B - S) = (2 * B - S) * s + (2 * B - S) := by ring
    have hk : S / (2 * B - S) = s := div_eq_of_lower_upper hDpos
      (by rw [mul_comm]; omega) (by rw [hnext]; omega)
    rw [hk, if_pos ⟨hrs, hsadm, hsize⟩] at h
    have hh := h.1
    simp only [wideExcess, Bool.or_eq_true, decide_eq_true_eq] at hh
    omega
  · have hb := one_prime_bound hs.two_le hd hab
    have hl := first_prime_deficit hd (hfirst (by omega : 1 < g))
    have hk : S / (2 * B - S) = s - 1 := div_eq_of_lower_upper hDpos
      (by rw [mul_comm]; exact hb.le)
      (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ s), mul_comm])
    rw [hk, Nat.sub_add_cancel (by omega : 1 ≤ s)] at h
    have hcheck := h.2
    rw [if_pos ⟨hrs, hsadm⟩] at hcheck
    have hh := scanPowers_sound hs.pos (by omega : 2 ≤ g) hsize hcheck
    simp only [wideExcess, Bool.or_eq_true, decide_eq_true_eq] at hh
    omega

private lemma deficit_bound_of_ge {A S r : ℕ} (hr : 0 < r) (hd : S < 2 * A)
    (h : S ≤ (r - 1) * (2 * A - S)) (i : ℕ) :
    S * powerSum r i + (2 * A - S) ≤ 2 * (A * r ^ i) := by
  have h' : S + (2 * A - S) ≤ (2 * A - S) * r := by
    have heq : r - 1 + 1 = r := by omega
    calc
      _ ≤ (r - 1) * (2 * A - S) + (2 * A - S) := Nat.add_le_add_right h _
      _ = (2 * A - S) * (r - 1 + 1) := by ring
      _ = _ := by rw [heq]
  induction i with
  | zero => simp [powerSum]; omega
  | succ i ih =>
    calc
      S * powerSum r (i + 1) + (2 * A - S) =
          S * powerSum r i * r + (S + (2 * A - S)) := by rw [powerSum]; ring
      _ ≤ (S * powerSum r i + (2 * A - S)) * r := by
        rw [add_mul]
        exact Nat.add_le_add_left h' _
      _ ≤ (2 * (A * r ^ i)) * r := Nat.mul_le_mul_right _ ih
      _ = 2 * (A * r ^ (i + 1)) := by rw [pow_succ]; ring

private structure TailFacts (q A S r s f g : ℕ) : Prop where
  qOdd : q % 2 = 1
  qLarge : 17 ≤ q
  rPrime : r.Prime
  sPrime : s.Prime
  qr : q + 2 ≤ r
  rs : r + 2 ≤ s
  fpos : 1 ≤ f
  gpos : 1 ≤ g
  size : A * r ^ f * s ^ g ≤ limit
  deficientA : S < 2 * A
  deficientAr : S * (r + 1) < 2 * (A * r)
  deficientB : S * powerSum r f < 2 * (A * r ^ f)
  deficientBs : 1 < g → (S * powerSum r f) * (s + 1) < 2 * (A * r ^ f * s)
  abundant : 2 * (A * r ^ f * s ^ g) < S * powerSum r f * powerSum s g

private lemma TailFacts.r_le_pow {q A S r s f g : ℕ} (h : TailFacts q A S r s f g) : r ≤ r ^ f := by
  simpa only [pow_one] using Nat.pow_le_pow_right h.rPrime.pos h.fpos

private lemma TailFacts.s_le_pow {q A S r s f g : ℕ} (h : TailFacts q A S r s f g) : s ≤ s ^ g := by
  simpa only [pow_one] using Nat.pow_le_pow_right h.sPrime.pos h.gpos

private lemma TailFacts.prefix_size {q A S r s f g k : ℕ}
    (h : TailFacts q A S r s f g) (hkr : k ≤ r) :
    A * (k * k) ≤ limit := by
  exact (Nat.mul_le_mul_left A (Nat.mul_le_mul (hkr.trans h.r_le_pow)
    ((hkr.trans (by have := h.rs; omega : r ≤ s)).trans h.s_le_pow))).trans
      (by simpa only [mul_assoc] using h.size)

private lemma TailFacts.six_size {q A S r s f g : ℕ} (h : TailFacts q A S r s f g) :
    A * r ^ f ≤ limit / (r + 2) :=
  (Nat.le_div_iff_mul_le (by omega)).mpr
    ((Nat.mul_le_mul_left _ (h.rs.trans h.s_le_pow)).trans h.size)

private lemma checkPrefix_sound {p q A S r s f g : ℕ} (h : checkPrefix p q A S = true)
    (hdiv : 27 ∣ A ∧ 11 ∣ A ∧ 13 ∣ A ∧ p ∣ A ∧ q ∣ A)
    (ht : TailFacts q A S r s f g) :
    1024 ≤ 2 * A - S ∧ 1024 ≤ 2 * (A * r ^ f) - S * powerSum r f ∧
      GoodExcess p q r (S * powerSum r f * powerSum s g - 2 * (A * r ^ f * s ^ g)) := by
  let D := 2 * A - S
  let near := S / D + 1
  let limA := limit / A
  let hi := 2 * S / D + 2
  let lo0 := max (q + 2) near
  let lo := if lo0 % 2 == 0 then lo0 + 1 else lo0
  have hA := ht.deficientA
  have hD : 0 < D := by dsimp [D]; omega
  have hApos : 0 < A := by omega
  have hr13 : 13 < r := by have := ht.qLarge; have := ht.qr; omega
  have hs13 : 13 < s := by have := ht.rs; omega
  have hqr := ht.qr
  have hradm := admissible_prime ht.rPrime hr13
  have hceil := two_prime_abundancy_ceil (by have := ht.qLarge; omega : 1 ≤ q)
    ht.qr ht.rs ht.abundant
  have hrsq : r * r ≤ limA :=
    (Nat.le_div_iff_mul_le hApos).mpr (by simpa only [mul_comm A] using ht.prefix_size (k := r) le_rfl)
  have hloAr := first_prime_deficit hA ht.deficientAr
  have hkl : S / D < r := (Nat.div_lt_iff_lt_mul hD).mpr (by rw [mul_comm]; exact hloAr)
  have hnear_le : near ≤ r := by dsimp [near]; omega
  have hrhi : r ≤ hi := by
    have hp := two_prime_bound_tight (by omega : 3 ≤ r) (by have := ht.rs; omega)
      ht.deficientA ht.abundant
    have hdiv2 : r - 2 ≤ 2 * S / D :=
      (Nat.le_div_iff_mul_le hD).mpr (by rw [mul_comm]; exact hp.le)
    dsimp [hi]; omega
  unfold checkPrefix at h
  rw [if_neg hA.not_ge, if_neg hceil.not_ge] at h
  change ((decide (1024 ≤ D) &&
      (if q + 2 ≤ near ∧ near * near ≤ limA ∧ admissible near = true then
        scanPowers near A S (limit / (near + 2)) 1 checkDeficit else true)) &&
      (fastKill p q S ||
        if hi < lo then true
        else
          checkOddsBound limA (fun r => if admissible r then
            scanPowers r A S (limit / (r + 2)) 1 (checkLast p q r) else true)
            lo ((hi - lo) / 2 + 1))) = true at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hDa, hnear⟩, hexcess⟩ := h
  have hDb : 1024 ≤ 2 * (A * r ^ f) - S * powerSum r f := by
    by_cases hrk : r = near
    · rw [← hrk, if_pos ⟨hqr, hrsq, hradm⟩] at hnear
      have hh := scanPowers_sound ht.rPrime.pos ht.fpos ht.six_size hnear
      simp only [checkDeficit, Bool.or_eq_true, decide_eq_true_eq] at hh
      have := ht.deficientB
      omega
    · have hk : S / D + 1 < r := by dsimp [near] at hrk; omega
      have hu : S ≤ (r - 1) * D := by
        have hlt : S / D < r - 1 := by omega
        exact ((Nat.div_lt_iff_lt_mul hD).mp hlt).le
      have hb := deficit_bound_of_ge ht.rPrime.pos hA hu f
      change S * powerSum r f + D ≤ 2 * (A * r ^ f) at hb
      omega
  refine ⟨hDa, hDb, ?_⟩
  rcases hexcess with hfk | hO
  · have hg := goodExcess_of_fastKill (r := r) (x := r ^ f * s ^ g)
      (y := powerSum r f * powerSum s g) hdiv hfk
    simpa only [mul_assoc] using hg
  · have hro : r % 2 = 1 := by
      simp only [admissible, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hradm
      exact hradm.1.1.1.1.1
    have hlo_le : lo ≤ r := by
      dsimp only [lo, lo0]
      split_ifs with hev
      · have hmod : max (q + 2) near % 2 = 0 := beq_iff_eq.mp hev
        have hmax : max (q + 2) near ≤ r := max_le hqr hnear_le
        omega
      · exact max_le hqr hnear_le
    have hlo_odd : lo % 2 = 1 := by
      dsimp only [lo]
      split_ifs with hev
      · have hmod : lo0 % 2 = 0 := beq_iff_eq.mp hev
        omega
      · have hmod : lo0 % 2 ≠ 0 := by intro hc; exact hev (beq_iff_eq.mpr hc)
        omega
    have hnotlt : ¬ hi < lo := by omega
    rw [if_neg hnotlt] at hO
    let i := (r - lo) / 2
    have hri : lo + 2 * i = r := by dsimp [i]; omega
    have hii : i < (hi - lo) / 2 + 1 := by dsimp [i]; omega
    have hscan := checkOddsBound_sound hO hii (by rw [hri]; exact hrsq)
    rw [hri, if_pos hradm] at hscan
    have hlast := scanPowers_sound ht.rPrime.pos ht.fpos ht.six_size hscan
    have hdivB : 27 ∣ A * r ^ f ∧ 11 ∣ A * r ^ f ∧ 13 ∣ A * r ^ f ∧
        p ∣ A * r ^ f ∧ q ∣ A * r ^ f ∧ r ∣ A * r ^ f :=
      ⟨dvd_mul_of_dvd_left hdiv.1 _, dvd_mul_of_dvd_left hdiv.2.1 _,
        dvd_mul_of_dvd_left hdiv.2.2.1 _, dvd_mul_of_dvd_left hdiv.2.2.2.1 _,
        dvd_mul_of_dvd_left hdiv.2.2.2.2 _,
        dvd_mul_of_dvd_right (dvd_pow_self r (Nat.ne_of_gt ht.fpos)) A⟩
    exact checkLast_sound hlast hdivB ht.rs ht.sPrime hs13 ht.gpos ht.deficientB
      hDb ht.size ht.abundant ht.deficientBs

private def prefixProduct (p q a b c d e : ℕ) : ℕ :=
  3 ^ a * 11 ^ b * 13 ^ c * p ^ d * q ^ e

private def prefixSum (p q a b c d e : ℕ) : ℕ :=
  powerSum 3 a * powerSum 11 b * powerSum 13 c * powerSum p d * powerSum q e

private lemma le_pow_of_pos {p e : ℕ} (hp : 0 < p) (he : 1 ≤ e) : p ≤ p ^ e := by
  simpa only [pow_one] using Nat.pow_le_pow_right hp he

private lemma checkHead_sound {p q a b c d e r s f g : ℕ}
    (h : checkHead p q a = true) (hp : 0 < p) (hq : 0 < q)
    (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (ht : TailFacts q (prefixProduct p q a b c d e) (prefixSum p q a b c d e) r s f g) :
    1024 ≤ 2 * prefixProduct p q a b c d e - prefixSum p q a b c d e ∧
    1024 ≤ 2 * (prefixProduct p q a b c d e * r ^ f) -
      prefixSum p q a b c d e * powerSum r f ∧
    GoodExcess p q r (prefixSum p q a b c d e * powerSum r f * powerSum s g -
      2 * (prefixProduct p q a b c d e * r ^ f * s ^ g)) := by
  let bound := limit / ((q + 2) * (q + 2))
  have hbound : prefixProduct p q a b c d e ≤ bound :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (ht.prefix_size ht.qr)
  have hqPow := le_pow_of_pos hq he
  have hpPow := le_pow_of_pos hp hd
  have hcPow := le_pow_of_pos (by decide : 0 < 13) hc
  have hb₀ : 3 ^ a * 11 ^ b ≤ bound / (13 * p * q) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    refine le_trans ?_ hbound
    simp only [prefixProduct, mul_assoc]
    gcongr
  have hc₀ : 3 ^ a * 11 ^ b * 13 ^ c ≤ bound / (p * q) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    refine le_trans ?_ hbound
    simp only [prefixProduct, mul_assoc]
    gcongr
  have hd₀ : 3 ^ a * 11 ^ b * 13 ^ c * p ^ d ≤ bound / q := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    exact (Nat.mul_le_mul_left _ hqPow).trans hbound
  have h1 := scanPowers_sound (by decide : 0 < 11) hb hb₀ h
  have h2 := scanPowers_sound (by decide : 0 < 13) hc hc₀ h1
  have h3 := scanPowers_sound hp hd hd₀ h2
  have h4 := scanPowers_sound hq he hbound h3
  have hdivA : 27 ∣ prefixProduct p q a b c d e ∧ 11 ∣ prefixProduct p q a b c d e ∧
      13 ∣ prefixProduct p q a b c d e ∧ p ∣ prefixProduct p q a b c d e ∧
      q ∣ prefixProduct p q a b c d e := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left ?_ _) _) _) _
      exact show 3 ^ 3 ∣ 3 ^ a from pow_dvd_pow 3 ha
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self 11 (by omega)) _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self 13 (by omega)) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _) _
    · exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
  exact checkPrefix_sound h4 hdivA ht

private def validPairs : List (ℕ × ℕ) :=
  [(17, 19), (17, 23), (17, 29), (17, 31), (17, 37), (17, 41), (17, 43), (17, 47), (17, 53),
   (19, 23), (19, 29), (19, 31), (19, 37), (19, 41), (19, 43), (19, 47),
   (23, 29), (23, 31), (23, 37), (23, 41),
   (29, 31), (29, 37)]

private def checkPair (p q : ℕ) : Bool :=
  (List.range' 3 42).all (checkHead p q)

private lemma checkPair17_19 : checkPair 17 19 = true := by decide +kernel
private lemma checkPair17_23 : checkPair 17 23 = true := by decide +kernel
private lemma checkPair17_29 : checkPair 17 29 = true := by decide +kernel
private lemma checkPair17_31 : checkPair 17 31 = true := by decide +kernel
private lemma checkPair17_37 : checkPair 17 37 = true := by decide +kernel
private lemma checkPair17_41 : checkPair 17 41 = true := by decide +kernel
private lemma checkPair17_43 : checkPair 17 43 = true := by decide +kernel
private lemma checkPair17_47 : checkPair 17 47 = true := by decide +kernel
private lemma checkPair17_53 : checkPair 17 53 = true := by decide +kernel
private lemma checkPair19_23 : checkPair 19 23 = true := by decide +kernel
private lemma checkPair19_29 : checkPair 19 29 = true := by decide +kernel
private lemma checkPair19_31 : checkPair 19 31 = true := by decide +kernel
private lemma checkPair19_37 : checkPair 19 37 = true := by decide +kernel
private lemma checkPair19_41 : checkPair 19 41 = true := by decide +kernel
private lemma checkPair19_43 : checkPair 19 43 = true := by decide +kernel
private lemma checkPair19_47 : checkPair 19 47 = true := by decide +kernel
private lemma checkPair23_29 : checkPair 23 29 = true := by decide +kernel
private lemma checkPair23_31 : checkPair 23 31 = true := by decide +kernel
private lemma checkPair23_37 : checkPair 23 37 = true := by decide +kernel
private lemma checkPair23_41 : checkPair 23 41 = true := by decide +kernel
private lemma checkPair29_31 : checkPair 29 31 = true := by decide +kernel
private lemma checkPair29_37 : checkPair 29 37 = true := by decide +kernel

private lemma checkHead_ok {p q a : ℕ} (hpq : (p, q) ∈ validPairs)
    (ha : 3 ≤ a) (ha' : a ≤ 44) : checkHead p q a = true := by
  have h : checkPair p q = true := by
    simp only [validPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpq
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact checkPair17_19
    · exact checkPair17_23
    · exact checkPair17_29
    · exact checkPair17_31
    · exact checkPair17_37
    · exact checkPair17_41
    · exact checkPair17_43
    · exact checkPair17_47
    · exact checkPair17_53
    · exact checkPair19_23
    · exact checkPair19_29
    · exact checkPair19_31
    · exact checkPair19_37
    · exact checkPair19_41
    · exact checkPair19_43
    · exact checkPair19_47
    · exact checkPair23_29
    · exact checkPair23_31
    · exact checkPair23_37
    · exact checkPair23_41
    · exact checkPair29_31
    · exact checkPair29_37
  exact List.all_eq_true.mp h a (List.mem_range'_1.mpr (by omega))

private lemma least_at_head {xs : List ℕ} {a : ℕ} (hxs : xs.Pairwise (· < ·))
    (ha : a ∈ xs) (hmin : ∀ b ∈ xs, a ≤ b) : ∃ tail, xs = a :: tail := by
  cases xs with
  | nil => simp at ha
  | cons b tail =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨tail, rfl⟩
    · exact (((List.pairwise_cons.mp hxs).1 a ha).not_ge (hmin b (by simp))).elim

private lemma odd_prime_class {p : ℕ} (hpr : p.Prime) (ho : Odd p) (h5 : p ≠ 5)
    (h7 : p ≠ 7) : p = 3 ∨ p = 11 ∨ p = 13 ∨ 17 ≤ p := by
  by_cases h : 17 ≤ p
  · exact Or.inr (Or.inr (Or.inr h))
  · have hlo := hpr.two_le
    have hodd : p % 2 = 1 := by obtain ⟨k, hk⟩ := ho; omega
    interval_cases p <;> (try decide) <;> (try omega) <;> norm_num at hpr

private lemma sortedFactors {n : ℕ} (ho : Odd n) (hcard : n.primeFactors.card = 7)
    (h3 : 3 ∣ n) (h11 : 11 ∣ n) (h13 : 13 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n) :
    ∃ p q r s, n.primeFactors.sort = [3, 11, 13, p, q, r, s] := by
  have ho0 := ho.pos.ne'
  have hmem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors.sort := by
    simpa using Nat.mem_primeFactors.mpr ⟨hp, hd, ho0⟩
  have hclass (p : ℕ) (hp : p ∈ n.primeFactors.sort) :
      p = 3 ∨ p = 11 ∨ p = 13 ∨ 17 ≤ p := by
    have hpm : p ∈ n.primeFactors := by simpa using hp
    have hpdvd := Nat.dvd_of_mem_primeFactors hpm
    exact odd_prime_class (Nat.prime_of_mem_primeFactors hpm) (ho.of_dvd_nat hpdvd)
      (fun he => h5 (he ▸ hpdvd)) (fun he => h7 (he ▸ hpdvd))
  have hsort := n.primeFactors.sortedLT_sort.pairwise
  obtain ⟨u, hu⟩ := least_at_head hsort (hmem Nat.prime_three h3) (by
    intro p hp
    have h := hclass p hp
    omega)
  have huorder := List.pairwise_cons.mp (hu ▸ hsort)
  have hu11 : 11 ∈ u := by have h := hmem (by decide : Nat.Prime 11) h11; simpa [hu] using h
  obtain ⟨v, hv⟩ := least_at_head huorder.2 hu11 (by
    intro p hp
    have h := hclass p (by simp [hu, hp])
    have hl := huorder.1 p hp
    omega)
  have hvorder := List.pairwise_cons.mp (hv ▸ huorder.2)
  have hv13 : 13 ∈ v := by
    have h := hmem (by decide : Nat.Prime 13) h13
    simpa [hu, hv] using h
  obtain ⟨w, hw⟩ := least_at_head hvorder.2 hv13 (by
    intro p hp
    have h := hclass p (by simp [hu, hv, hp])
    have hl := hvorder.1 p hp
    omega)
  have hlen : n.primeFactors.sort.length = 7 := by simpa using hcard
  have hwlen : w.length = 4 := by simp [hu, hv, hw] at hlen; omega
  obtain ⟨p, w₁, hw₁, hwlen₁⟩ := List.length_eq_succ_iff.mp hwlen
  obtain ⟨q, w₂, hw₂, hwlen₂⟩ := List.length_eq_succ_iff.mp hwlen₁
  obtain ⟨r, w₃, hw₃, hwlen₃⟩ := List.length_eq_succ_iff.mp hwlen₂
  obtain ⟨s, w₄, hw₄, hwlen₄⟩ := List.length_eq_succ_iff.mp hwlen₃
  exact ⟨p, q, r, s, by simp [hu, hv, hw, ← hw₁, ← hw₂, ← hw₃, ← hw₄,
    List.length_eq_zero_iff.mp hwlen₄]⟩

private lemma small_prime_bounds {n p q r s : ℕ} (ha : n.Abundant)
    (hs : n.primeFactors.sort = [3, 11, 13, p, q, r, s])
    (h13p : 13 < p) (hpq : p < q) (hqr : q + 2 ≤ r) (hrs : r + 2 ≤ s)
    (hp : p.Prime) (hq : q.Prime) :
    SmallPrime p ∧ (p, q) ∈ validPairs := by
  have bound {b c : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) (hbp : b ≤ p) (hcq : c ≤ q) :
      2 < ([3, 11, 13, b, c, c + 2, c + 4].map ceiling).prod := by
    have h : List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p) [3, 11, 13, b, c, c + 2, c + 4]
        [3, 11, 13, p, q, r, s] :=
      .cons (by decide) (.cons (by decide) (.cons (by decide)
        (.cons ⟨hb, hbp⟩ (.cons ⟨hc, hcq⟩ (.cons ⟨by omega, by omega⟩
          (.cons ⟨by omega, by omega⟩ .nil))))))
    have hix := Nat.abundant_iff_two_lt_abundancyIndex.mp ha
    rw [abundancy_as_list ha.pos.ne', hs] at hix
    exact hix.trans_le (ranked_ceiling n h)
  have hp37 : p < 37 := by
    by_contra! h
    have hh := bound (b := 37) (c := 37) (by decide) (by decide) h (by omega)
    norm_num [ceiling] at hh
  have hp31 : p ≠ 31 := by
    rintro rfl
    have hq37 : 37 ≤ q := by
      by_contra! h
      interval_cases q <;> norm_num at hq
    have hh := bound (b := 31) (c := 37) (by decide) (by decide) le_rfl hq37
    norm_num [ceiling] at hh
  have hps : SmallPrime p := by
    interval_cases p <;> norm_num [SmallPrime] <;> (try omega) <;> norm_num at hp
  refine ⟨hps, ?_⟩
  rcases hps with rfl | rfl | rfl | rfl
  · have hq59 : q < 59 := by
      by_contra! h
      have hh := bound (b := 17) (c := 59) (by decide) (by decide) le_rfl h
      norm_num [ceiling] at hh
    interval_cases q <;> norm_num [validPairs] <;> norm_num at hq
  · have hq53 : q < 53 := by
      by_contra! h
      have hh := bound (b := 19) (c := 53) (by decide) (by decide) le_rfl h
      norm_num [ceiling] at hh
    interval_cases q <;> norm_num [validPairs] <;> norm_num at hq
  · have hq43 : q < 43 := by
      by_contra! h
      have hh := bound (b := 23) (c := 43) (by decide) (by decide) le_rfl h
      norm_num [ceiling] at hh
    interval_cases q <;> norm_num [validPairs] <;> norm_num at hq
  · have hq41 : q < 41 := by
      by_contra! h
      have hh := bound (b := 29) (c := 41) (by decide) (by decide) le_rfl h
      norm_num [ceiling] at hh
    interval_cases q <;> norm_num [validPairs] <;> norm_num at hq

private lemma prime_coprime_list {p : ℕ} {ps : List ℕ} (hp : p.Prime)
    (hps : ∀ q ∈ ps, q.Prime ∧ q ≠ p) (e : ℕ → ℕ) :
    p.Coprime (ps.map (fun q => q ^ e q)).prod := by
  rw [Nat.coprime_list_prod_right_iff]
  intro q hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨hrp, hne⟩ := hps r hr
  exact ((Nat.coprime_primes hp hrp).mpr hne.symm).pow_right _

private lemma sigma_list {ps : List ℕ} (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, p.Prime)
    (e : ℕ → ℕ) :
    sigma 1 (ps.map (fun p => p ^ e p)).prod =
      (ps.map (fun p => powerSum p (e p))).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := hpr p (by simp)
    obtain ⟨hnp, hnd⟩ := List.nodup_cons.mp hnd
    have hcop := (prime_coprime_list hp (ps := ps) (by
      intro q hq
      exact ⟨hpr q (List.mem_cons_of_mem _ hq), fun he => hnp (he ▸ hq)⟩) e).pow_left (e p)
    simp only [List.map_cons, List.prod_cons]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, powerSum_eq_sigma hp,
      ih hnd (fun q hq => hpr q (List.mem_cons_of_mem _ hq))]

private def HalfCover (m : ℕ) : Prop :=
  ∃ T, m ≤ 2 * T ∧ Covered m.properDivisors 36 T

private lemma HalfCover.mul_pow {m p A : ℕ} (h : HalfCover m) (hm : 0 < m) (hp : 0 < p)
    (hres : Residues m p A) (hstep : 2 * (p * 36 + A) ≤ m + 2) (e : ℕ) :
    HalfCover (m * p ^ e) := by
  obtain ⟨T, hT, hcov⟩ := h
  refine ⟨T * p ^ e, ?_, cover_mul_pow hm hp hres hcov (by omega) e⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hT

private lemma HalfCover.mul_base_pow {m p A : ℕ} (h : HalfCover m) (hm : 0 < m)
    (hp : 0 < p) (hbase : 3861 ∣ m) (hres : Residues 3861 p A)
    (hstep : 2 * (p * 36 + A) ≤ 3863) (e : ℕ) : HalfCover (m * p ^ e) :=
  h.mul_pow hm hp (residues_mono hbase hm hres)
    (hstep.trans (Nat.add_le_add_right (Nat.le_of_dvd hm hbase) 2)) e

private lemma HalfCover.mul_new_pow {m p : ℕ} (h : HalfCover m) (hm : 0 < m) (hp : 0 < p)
    (hnp : ¬ p ∣ m) (hstep : 74 * p + 70 ≤ m) (e : ℕ) : HalfCover (m * p ^ e) := by
  obtain ⟨T, hT, hcov⟩ := h
  have hr := residues_of_cover hp hnp (by omega : 36 + p - 1 ≤ T) hcov
  exact HalfCover.mul_pow ⟨T, hT, hcov⟩ hm hp hr (by omega) e

private lemma halfCover_four {p a b c d : ℕ} (hp : SmallPrime p) (hp0 : 0 < p)
    (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    HalfCover (3 ^ a * 11 ^ b * 13 ^ c * p ^ d) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hp31 : p ≤ 31 := by rcases hp with rfl | rfl | rfl | rfl <;> decide
  let m₀ := 3861 * p
  let m₁ := m₀ * 3 ^ a
  let m₂ := m₁ * 11 ^ b
  let m₃ := m₂ * 13 ^ c
  have h₀ : HalfCover m₀ := ⟨2000 * p, by dsimp [m₀]; omega, baseCover hp⟩
  have hd₀ : 3861 ∣ m₀ := dvd_mul_right _ _
  have hd₁ : 3861 ∣ m₁ := hd₀.trans (dvd_mul_right _ _)
  have hd₂ : 3861 ∣ m₂ := hd₁.trans (dvd_mul_right _ _)
  have hd₃ : 3861 ∣ m₃ := hd₂.trans (dvd_mul_right _ _)
  have h₁ : HalfCover m₁ :=
    h₀.mul_base_pow (by dsimp [m₀]; positivity) (by decide) hd₀ residues_three (by decide) a
  have h₂ : HalfCover m₂ :=
    h₁.mul_base_pow (by dsimp [m₁, m₀]; positivity) (by decide) hd₁ residues_eleven (by decide) b
  have h₃ : HalfCover m₃ :=
    h₂.mul_base_pow (by dsimp [m₂, m₁, m₀]; positivity) (by decide) hd₂ residues_thirteen
      (by decide) c
  have h₄ := h₃.mul_base_pow (by dsimp [m₃, m₂, m₁, m₀]; positivity) hp0 hd₃ (residues_small hp)
    (by omega) d
  have heq : m₃ * p ^ d = 3 ^ (3 + a) * 11 ^ (1 + b) * 13 ^ (1 + c) * p ^ (1 + d) := by
    dsimp [m₃, m₂, m₁, m₀]
    simp only [pow_add, pow_one]
    norm_num
    ring
  exact heq ▸ h₄

private lemma size_for_lift {m S p : ℕ} (hm : 2000 ≤ m) (hD : 1024 ≤ 2 * m - S)
    (hdef : S < 2 * m) (h : (2 * m - S) * (p - 1) < 3 * S) :
    74 * p + 70 ≤ m := by
  have hh := Nat.mul_le_mul_right (p - 1) hD
  omega

private lemma excess_le_half {n : ℕ} (ha : n.Abundant)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) (hk : 3 ≤ n.factorization 3) :
    2 * (sigma 1 n - 2 * n) ≤ n := by
  let k := n.factorization 3
  let u := ordCompl[3] n
  let v := 3 ^ (k - 1) * u
  have hn : 3 ^ k * u = n := Nat.ordProj_mul_ordCompl_eq_self n 3
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, mul_zero] at hn
    exact ha.pos.ne' hn.symm
  have hk1 : k - 1 + 1 = k := by change 3 ≤ k at hk; omega
  have hv : 3 * v = n := by
    calc
      3 * v = 3 ^ ((k - 1) + 1) * u := by dsimp [v]; rw [pow_succ']; ring
      _ = n := by rw [hk1, hn]
  have hvpos : 0 < v := by dsimp [v]; positivity
  have hvdef : sigma 1 v < 2 * v := deficient_sigma (hd v (Nat.mem_properDivisors.mpr
    ⟨⟨3, by omega⟩, by omega⟩))
  have hcop := Nat.coprime_ordCompl Nat.prime_three ha.pos.ne'
  have hsig (e : ℕ) : sigma 1 (3 ^ e * u) = powerSum 3 e * sigma 1 u := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left e),
      powerSum_eq_sigma Nat.prime_three]
  have hsn := (congrArg (sigma 1) hn).symm.trans (hsig k)
  have hsv : sigma 1 v = powerSum 3 (k - 1) * sigma 1 u := hsig (k - 1)
  have hrec : powerSum 3 k = 1 + 3 * powerSum 3 (k - 1) := by
    rw [← hk1]
    simp only [powerSum, Nat.add_sub_cancel]
  have hsplit : sigma 1 n = sigma 1 u + 3 * sigma 1 v := by rw [hsn, hsv, hrec]; ring
  have hpw : 27 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide : 0 < 3) hk
  have hNu : 27 * u ≤ n := hn ▸ Nat.mul_le_mul_right u hpw
  have hupos : u < n := by omega
  have hudef := deficient_sigma (hd u (Nat.mem_properDivisors.mpr ⟨⟨3 ^ k, by rw [← hn, mul_comm]⟩,
    hupos⟩))
  omega

private lemma sigma_mul_pow {m p e : ℕ} (h : p.Coprime m) (hp : p.Prime) :
    sigma 1 (m * p ^ e) = sigma 1 m * powerSum p e := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (h.pow_left e).symm, powerSum_eq_sigma hp]

private lemma sum_of_goodExcess {n p q r T E : ℕ} (hn : 100 < n)
    (h3861 : 3861 ∣ n) (hp : p ∣ n) (hq : q ∣ n) (hr : r ∣ n)
    (hpSmall : SmallPrime p) (hq19 : 19 ≤ q) (hr21 : 21 ≤ r)
    (hEpos : 0 < E) (hET : E ≤ T) (hcov : Covered n.properDivisors 36 T)
    (hgood : GoodExcess p q r E) :
    ∃ t ⊆ n.properDivisors, ∑ d ∈ t, d = E := by
  have hmem (d : ℕ) (hd : d ∣ 3861) (hlt : d < 100) : d ∈ n.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨hd.trans h3861, hlt.trans hn⟩
  have hsingleton (d : ℕ) (hd : d ∣ n) (hlt : d < n) :
      ∃ t ⊆ n.properDivisors, ∑ x ∈ t, x = d :=
    ⟨{d}, Finset.singleton_subset_iff.mpr (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩), by simp⟩
  by_cases h36 : 36 ≤ E
  · exact hcov E h36 hET
  rcases hgood with h | h | h | h | h | h | h | ⟨rfl, h⟩
  · omega
  · obtain ⟨k, rfl⟩ := h
    have hk : k = 1 := by omega
    subst hk
    exact hsingleton 27 ((by decide : 27 ∣ 3861).trans h3861) (by omega)
  · obtain ⟨k, rfl⟩ := h
    have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl | rfl
    · exact hsingleton 11 ((by decide : 11 ∣ 3861).trans h3861) (by omega)
    · refine ⟨{13, 9}, ?_, by decide⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hmem 13 (by decide) (by decide)
      · exact hmem 9 (by decide) (by decide)
    · exact hsingleton 33 ((by decide : 33 ∣ 3861).trans h3861) (by omega)
  · obtain ⟨k, rfl⟩ := h
    have hk : k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl
    · exact hsingleton 13 ((by decide : 13 ∣ 3861).trans h3861) (by omega)
    · refine ⟨{13, 9, 3, 1}, ?_, by decide⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hmem 13 (by decide) (by decide)
      · exact hmem 9 (by decide) (by decide)
      · exact hmem 3 (by decide) (by decide)
      · exact hmem 1 (by decide) (by decide)
  · obtain ⟨k, rfl⟩ := h
    have hp17 : 17 ≤ p := by rcases hpSmall with rfl | rfl | rfl | rfl <;> decide
    have hk : k = 1 ∨ (p = 17 ∧ k = 2) := by
      rcases hpSmall with rfl | rfl | rfl | rfl <;> omega
    rcases hk with rfl | ⟨rfl, rfl⟩
    · simpa using hsingleton p hp (by rcases hpSmall with rfl | rfl | rfl | rfl <;> omega)
    · refine ⟨{33, 1}, ?_, by decide⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hmem 33 (by decide) (by decide)
      · exact hmem 1 (by decide) (by decide)
  · obtain ⟨k, rfl⟩ := h
    have hk : k = 1 := by nlinarith
    subst hk
    simpa using hsingleton q hq (by omega)
  · obtain ⟨k, rfl⟩ := h
    have hk : k = 1 := by nlinarith
    subst hk
    simpa using hsingleton r hr (by omega)
  · obtain ⟨k, rfl⟩ := h
    have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl | rfl
    · exact hsingleton 9 ((by decide : 9 ∣ 3861).trans h3861) (by omega)
    · refine ⟨{17, 1}, ?_, by decide⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨hp, by omega⟩
      · exact hmem 1 (by decide) (by decide)
    · exact hsingleton 27 ((by decide : 27 ∣ 3861).trans h3861) (by omega)

private lemma finish_pseudoperfect {n p q r s a b c d e f g : ℕ}
    (ha : n.Abundant) (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (he3 : 3 ≤ n.factorization 3)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpSmall : SmallPrime p) (hp17 : 17 ≤ p) (hq19 : 19 ≤ q) (hq59 : q ≤ 59) (hr21 : 21 ≤ r)
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hab : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hdp : 1 ≤ d)
    (hnprod : prefixProduct p q a b c d e * r ^ f * s ^ g = n)
    (hcopU : q.Coprime (3 ^ a * 11 ^ b * 13 ^ c * p ^ d))
    (hcopA : r.Coprime (prefixProduct p q a b c d e))
    (hcopB : s.Coprime (prefixProduct p q a b c d e * r ^ f))
    (hdefA : prefixSum p q a b c d e < 2 * prefixProduct p q a b c d e)
    (hdefB : prefixSum p q a b c d e * powerSum r f < 2 * (prefixProduct p q a b c d e * r ^ f))
    (habForm : 2 * (prefixProduct p q a b c d e * r ^ f * s ^ g) <
      prefixSum p q a b c d e * powerSum r f * powerSum s g)
    (hDA : 1024 ≤ 2 * prefixProduct p q a b c d e - prefixSum p q a b c d e)
    (hDB : 1024 ≤ 2 * (prefixProduct p q a b c d e * r ^ f) -
      prefixSum p q a b c d e * powerSum r f)
    (hE : GoodExcess p q r (sigma 1 n - 2 * n))
    (hpdvd : p ∣ n) (hqdvd : q ∣ n) (hrdvd : r ∣ n) :
    n.Pseudoperfect := by
  let U := 3 ^ a * 11 ^ b * 13 ^ c * p ^ d
  let A := prefixProduct p q a b c d e
  let B := A * r ^ f
  have hUpos : 0 < U :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _))
      (pow_pos (by decide) _)) (pow_pos hp.pos _)
  have hApos : 0 < A := Nat.mul_pos hUpos (pow_pos hq.pos _)
  have hBpos : 0 < B := Nat.mul_pos hApos (pow_pos hr.pos _)
  have hUlarge : 3861 * 17 ≤ U := by
    have ha3 : 27 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide : 0 < 3) hab
    have hb' := le_pow_of_pos (by decide : 0 < 11) hb
    have hc' := le_pow_of_pos (by decide : 0 < 13) hc
    have hd' := le_pow_of_pos hp.pos hdp
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha3 hb') hc') (hp17.trans hd')
  have hUA : U ≤ A := Nat.le_mul_of_pos_right _ (pow_pos hq.pos _)
  have hAB : A ≤ B := Nat.le_mul_of_pos_right _ (pow_pos hr.pos _)
  have hBn : B ≤ n := hnprod ▸ Nat.le_mul_of_pos_right _ (pow_pos hs.pos _)
  have hAlarge : 2000 ≤ A := by omega
  have hBlarge : 2000 ≤ B := by omega
  have hstepR : 74 * r + 70 ≤ A :=
    size_for_lift hAlarge hDA hdefA
      (two_prime_bound hr.two_le hrs.le hdefA habForm)
  have hstepS : 74 * s + 70 ≤ B :=
    size_for_lift hBlarge hDB hdefB (by
      have h := one_prime_bound hs.two_le hdefB habForm
      dsimp only [B, A]
      omega)
  have hUc : HalfCover U := halfCover_four hpSmall hp.pos hab hb hc hdp
  have hAc : HalfCover A := hUc.mul_new_pow hUpos hq.pos
    (hq.coprime_iff_not_dvd.mp hcopU) (by omega) e
  have hBc : HalfCover B := hAc.mul_new_pow hApos hr.pos
    (hr.coprime_iff_not_dvd.mp hcopA) hstepR f
  have hNc : HalfCover n := hnprod ▸ hBc.mul_new_pow hBpos hs.pos
    (hs.coprime_iff_not_dvd.mp hcopB) hstepS g
  obtain ⟨T, hT, hcov⟩ := hNc
  have hupper := excess_le_half ha hd he3
  have h3861 : 3861 ∣ n := by
    have h27 : 27 ∣ U := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (show 3 ^ 3 ∣ 3 ^ a from pow_dvd_pow 3 hab) _) _) _
    have h11U : 11 ∣ U := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 11 (by omega)) _) _) _
    have h13U : 13 ∣ U := dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 13 (by omega)) _) _
    have h3861U : 3861 ∣ U := by
      have h1 : 27 * 11 ∣ U := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h27 h11U
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h1 h13U
    exact h3861U.trans ((dvd_mul_right U _).trans ((dvd_mul_right A _).trans ⟨s ^ g, hnprod.symm⟩))
  have hEpos : 0 < sigma 1 n - 2 * n := Nat.sub_pos_of_lt (abundant_sigma ha)
  exact pp_of_sum ha (sum_of_goodExcess (by omega) h3861 hpdvd hqdvd hrdvd hpSmall
    hq19 hr21 hEpos (by omega) hcov hE)

end OMA.Erdos470Seven

open OMA.Erdos470Seven ArithmeticFunction in
theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H3_R1.H2 := by
  intro n hn ho ha hd hc hn5 hn7 h11 he h13
  have hn0 := ho.pos.ne'
  have h3 : 3 ∣ n := by
    simpa only [pow_one] using prime_pow_dvd_of_le (p := 3) (e := 1) (by omega)
  obtain ⟨p, q, r, s, hsort⟩ := sortedFactors ho hc h3 h11 h13 hn5 hn7
  have horder := n.primeFactors.sortedLT_sort.pairwise
  rw [hsort] at horder
  have hchain : 13 < p ∧ p < q ∧ q < r ∧ r < s := by
    simp [List.pairwise_cons] at horder
    omega
  obtain ⟨h13p, hpq, hqr, hrs⟩ := hchain
  have hmem {x : ℕ} (hx : x ∈ [3, 11, 13, p, q, r, s]) : x ∈ n.primeFactors := by
    rw [← Finset.mem_sort (r := (· ≤ ·)), hsort]
    exact hx
  have hprime (x : ℕ) (hx : x ∈ [3, 11, 13, p, q, r, s]) : x.Prime :=
    Nat.prime_of_mem_primeFactors (hmem hx)
  have hp := hprime p (by simp)
  have hq := hprime q (by simp)
  have hr := hprime r (by simp)
  have hs := hprime s (by simp)
  have hodd (x : ℕ) (hx : x ∈ [3, 11, 13, p, q, r, s]) : x % 2 = 1 := by
    obtain ⟨k, hk⟩ := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hmem hx))
    omega
  have hq2 := hodd q (by simp)
  have hr2 := hodd r (by simp)
  have hs2 := hodd s (by simp)
  obtain ⟨hpSmall, hpqValid⟩ :=
    small_prime_bounds ha hsort h13p hpq (by omega) (by omega) hp hq
  have hp17 : 17 ≤ p := by
    rcases hpSmall with rfl | rfl | rfl | rfl <;> decide
  have hq59 : q ≤ 59 := by
    have h := List.all_eq_true.mp (by decide : validPairs.all (fun x => decide (x.2 ≤ 59)) = true)
      (p, q) hpqValid
    exact of_decide_eq_true h
  have hfpos (x : ℕ) (hx : x ∈ [3, 11, 13, p, q, r, s]) :
      1 ≤ n.factorization x :=
    (hprime x hx).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors (hmem hx))
  let a := n.factorization 3
  let b := n.factorization 11
  let c := n.factorization 13
  let d := n.factorization p
  let e := n.factorization q
  let f := n.factorization r
  let g := n.factorization s
  have hab : 3 ≤ a := he
  have hb : 1 ≤ b := hfpos 11 (by simp)
  have hc : 1 ≤ c := hfpos 13 (by simp)
  have hdp : 1 ≤ d := hfpos p (by simp)
  have hqe : 1 ≤ e := hfpos q (by simp)
  have hrf : 1 ≤ f := hfpos r (by simp)
  have hsg : 1 ≤ g := hfpos s (by simp)
  have ha44 : a ≤ 44 := by
    by_contra! h
    have h45 : 3 ^ 45 ∣ n := prime_pow_dvd_of_le (p := 3) (e := 45) (by
      change 45 ≤ a
      omega)
    exact (by decide : ¬ (3 ^ 45 : ℕ) < 10 ^ 21) ((Nat.le_of_dvd ho.pos h45).trans_lt hn)
  let U := 3 ^ a * 11 ^ b * 13 ^ c * p ^ d
  let A := prefixProduct p q a b c d e
  let S := prefixSum p q a b c d e
  let B := A * r ^ f
  have hUpos : 0 < U :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _))
      (pow_pos (by decide) _)) (pow_pos hp.pos _)
  have hApos : 0 < A := Nat.mul_pos hUpos (pow_pos hq.pos _)
  have hBpos : 0 < B := Nat.mul_pos hApos (pow_pos hr.pos _)
  have hnprod : B * s ^ g = n := by
    simpa [hsort, B, A, prefixProduct, a, b, c, d, e, f, g, mul_assoc]
      using factorization_as_list hn0
  have hcopU : q.Coprime U := by
    have h := prime_coprime_list hq (ps := [3, 11, 13, p]) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact ⟨hprime x (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto), by omega⟩)
      n.factorization
    simpa [U, a, b, c, d, mul_assoc] using h
  have hcopA : r.Coprime A := by
    have h := prime_coprime_list hr (ps := [3, 11, 13, p, q]) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact ⟨hprime x (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto), by omega⟩)
      n.factorization
    simpa [A, prefixProduct, a, b, c, d, e, mul_assoc] using h
  have hcopB : s.Coprime B := by
    have h := prime_coprime_list hs (ps := [3, 11, 13, p, q, r]) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact ⟨hprime x (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto), by omega⟩)
      n.factorization
    simpa [B, A, prefixProduct, a, b, c, d, e, f, mul_assoc] using h
  have hsigA : sigma 1 A = S := by
    have hnodup : ([3, 11, 13, p, q] : List ℕ).Nodup := by
      have h := horder.imp Nat.ne_of_lt
      exact (List.nodup_append.mp
        (show ([3, 11, 13, p, q] ++ [r, s]).Nodup from h)).1
    have h := sigma_list hnodup (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact hprime x (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto))
      n.factorization
    simpa [A, S, prefixProduct, prefixSum, a, b, c, d, e, mul_assoc] using h
  have hsigB : sigma 1 B = S * powerSum r f := by
    rw [show B = A * r ^ f from rfl, sigma_mul_pow hcopA hr, hsigA]
  have hsigN : sigma 1 n = S * powerSum r f * powerSum s g := by
    rw [← hnprod, sigma_mul_pow hcopB hs, hsigB]
  have hsPow : s ≤ s ^ g := le_pow_of_pos hs.pos hsg
  have hBn : B < n := by
    rw [← hnprod]
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left
      (hs.one_lt.trans_le hsPow) hBpos
  have hdef (m : ℕ) (hm : m ∣ B) : sigma 1 m < 2 * m :=
    deficient_sigma (hd m (Nat.mem_properDivisors.mpr
      ⟨hm.trans ⟨s ^ g, hnprod.symm⟩, (Nat.le_of_dvd hBpos hm).trans_lt hBn⟩))
  have hdefA : S < 2 * A := by rw [← hsigA]; exact hdef A (dvd_mul_right _ _)
  have hdefAr : S * (r + 1) < 2 * (A * r) := by
    have hdiv : A * r ∣ B := by
      simpa only [pow_one] using mul_dvd_mul_left A (pow_dvd_pow r hrf)
    have hval : sigma 1 (A * r) = S * (r + 1) := by
      have h := sigma_mul_pow (e := 1) hcopA hr
      simpa [powerSum, hsigA, add_comm] using h
    rw [← hval]
    exact hdef _ hdiv
  have hdefB : S * powerSum r f < 2 * B := by rw [← hsigB]; exact hdef B dvd_rfl
  have hdefBs (hg : 1 < g) : S * powerSum r f * (s + 1) < 2 * (B * s) := by
    have hdiv : B * s ∣ n := by
      rw [← hnprod]
      simpa only [pow_one] using mul_dvd_mul_left B (pow_dvd_pow s hg.le)
    have hlt : B * s < n := by
      rw [← hnprod]
      apply Nat.mul_lt_mul_of_pos_left _ hBpos
      simpa only [pow_one] using Nat.pow_lt_pow_right hs.one_lt hg
    have hval : sigma 1 (B * s) = S * powerSum r f * (s + 1) := by
      have h := sigma_mul_pow (e := 1) hcopB hs
      simpa [powerSum, hsigB, add_comm] using h
    rw [← hval]
    exact deficient_sigma (hd _ (Nat.mem_properDivisors.mpr ⟨hdiv, hlt⟩))
  have hnlimit : n ≤ limit := Nat.le_sub_one_of_lt hn
  have habForm : 2 * (B * s ^ g) < S * powerSum r f * powerSum s g := by
    rw [hnprod, ← hsigN]
    exact abundant_sigma ha
  have ht : TailFacts q A S r s f g :=
    ⟨hq2, by omega, hr, hs, by omega, by omega, hrf, hsg, hnprod.symm ▸ hnlimit,
      hdefA, hdefAr, hdefB, hdefBs, habForm⟩
  obtain ⟨hDA, hDB, hE⟩ := checkHead_sound (checkHead_ok hpqValid hab ha44)
    hp.pos hq.pos hab hb hc hdp hqe ht
  change 1024 ≤ 2 * A - S at hDA
  change 1024 ≤ 2 * B - S * powerSum r f at hDB
  change GoodExcess p q r (S * powerSum r f * powerSum s g - 2 * (B * s ^ g)) at hE
  rw [hnprod, ← hsigN] at hE
  exact finish_pseudoperfect ha hd he hp hq hr hs hpSmall hp17 (by omega) hq59 (by omega)
    hpq hqr hrs hab hb hc hdp hnprod hcopU hcopA hcopB hdefA hdefB habForm hDA hDB hE
    (Nat.dvd_of_mem_primeFactors (hmem (by simp)))
    (Nat.dvd_of_mem_primeFactors (hmem (by simp)))
    (Nat.dvd_of_mem_primeFactors (hmem (by simp)))
