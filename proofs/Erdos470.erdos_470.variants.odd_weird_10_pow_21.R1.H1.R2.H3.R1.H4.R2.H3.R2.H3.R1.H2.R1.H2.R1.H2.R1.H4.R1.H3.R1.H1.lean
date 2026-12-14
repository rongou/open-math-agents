import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
import Mathlib

namespace OMA.Erdos470S15T2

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

private def powList (p : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | e + 1 => powList p e ++ [p ^ (e + 1)]

private def properDivsFromSpecs (specs : List (ℕ × ℕ)) (m : ℕ) : List ℕ :=
  let ds := specs.foldl (fun ds pe => ds.flatMap fun d => (powList pe.1 pe.2).map (d * ·)) [1]
  sortDivisors (ds.filter (· < m))

private def checkDivSet (specs : List (ℕ × ℕ)) (m prefLen C targetSum : ℕ) : Bool :=
  let ds := properDivsFromSpecs specs m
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

private lemma checkDivSet_sound {specs : List (ℕ × ℕ)} {m prefLen C targetSum : ℕ}
    (hchk : checkDivSet specs m prefLen C targetSum = true) :
    Covered m.properDivisors C (targetSum - C) := by
  unfold checkDivSet at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hsum_eq⟩, h2C⟩, hbits⟩, hgreedy⟩ := hchk
  set ds := properDivsFromSpecs specs m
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
  intro x hlo hhi
  obtain ⟨t, ht, hs⟩ := hcov_all x hlo hhi
  refine ⟨t, fun d hd => ?_, hs⟩
  have h1 := hdvd d (List.mem_toFinset.mp (ht hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩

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

private lemma residues_of_cover {m p C T : ℕ} (hp : 0 < p) (hnd : ¬ p ∣ m)
    (hT : C + p - 1 ≤ T) (hcov : Covered m.properDivisors C T) :
    Residues m p (C + p - 1) := by
  intro r hr
  let d := C + (r + p - C % p) % p
  have hmod := Nat.mod_lt (r + p - C % p) hp
  have hCmod := Nat.mod_lt C hp
  have hl : C ≤ d := Nat.le_add_right _ _
  have hd : d ≤ C + p - 1 := by dsimp [d]; omega
  have hrem : d % p = r := by
    change (C + (r + p - C % p) % p) % p = r
    calc
      _ = (C % p + ((r + p - C % p) % p) % p) % p := Nat.add_mod _ _ _
      _ = (C % p + (r + p - C % p)) % p := by
        have h := Nat.add_mod (C % p) (r + p - C % p) p
        simpa only [Nat.mod_mod] using h.symm
      _ = r := by rw [show C % p + (r + p - C % p) = r + p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  obtain ⟨t, ht, hsum⟩ := hcov d hl (hd.trans hT)
  exact ⟨d, hd, hrem, t, ht, fun x hx hx' => hnd (hx'.trans (Nat.mem_properDivisors.mp (ht hx)).1), hsum⟩

private lemma cover_mul {m p C A T : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hres : Residues m p A) (hcov : Covered m.properDivisors C T)
    (hstep : p * C + A ≤ T + 1) : Covered (m * p).properDivisors C (T * p) := by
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
  have hyl : C ≤ y := by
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

private lemma cover_mul_pow {m p C A T : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hres : Residues m p A) (hcov : Covered m.properDivisors C T)
    (hstep : p * C + A ≤ T + 1) (e : ℕ) :
    Covered (m * p ^ e).properDivisors C (T * p ^ e) := by
  induction e with
  | zero => simpa using hcov
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    have hpow : 0 < p ^ e := pow_pos hp _
    have hm' := Nat.mul_pos hm hpow
    have hstep' := hstep.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right T hpow) 1)
    exact cover_mul hm' hp (residues_mono (dvd_mul_right m _) hm' hres) ih hstep'

private lemma cover_mul_fresh_pow {m p C T : ℕ} (hm : 0 < m) (hp : 0 < p) (hC : 1 ≤ C)
    (hnd : ¬ p ∣ m) (hcov : Covered m.properDivisors C T)
    (hstep : p * (C + 1) + C ≤ T + 2) (e : ℕ) :
    Covered (m * p ^ e).properDivisors C (T * p ^ e) := by
  have hpC : p * C + p = p * (C + 1) := by ring
  have hCp : C + p - 1 + 1 = C + p := Nat.sub_add_cancel (by omega)
  have hpC_pos : 1 ≤ p * C := Nat.mul_pos hp hC
  have hT : C + p - 1 ≤ T := by omega
  have hres := residues_of_cover hp hnd hT hcov
  exact cover_mul_pow hm hp hres hcov (by omega) e

private lemma pp_of_sum {n : ℕ} (ha : n.Abundant)
    (h : ∃ t ⊆ n.properDivisors, ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := h
  refine ⟨ha.pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  unfold Nat.Abundant at ha
  omega

private lemma sigma_bound (p e a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (hap : a ≤ p) :
    sigma 1 (p ^ e) * (a - 1) ≤ p ^ e * a := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hg := geom_sum_mul_of_one_le hp1 (e + 1)
  rw [← sigma_one_apply_prime_pow hp] at hg
  have hx : sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
    have hpos : 0 < p ^ (e + 1) := Nat.pow_pos hp.pos
    omega
  have hh : p ^ e ≤ sigma 1 (p ^ e) := by
    rw [sigma_one_apply_prime_pow hp]
    exact Finset.single_le_sum (f := fun k : ℕ => p ^ k) (fun _ _ => Nat.zero_le _) (by simp)
  have hmul := Nat.mul_le_mul_right (p - a) hh
  have hp' : p - 1 = (a - 1) + (p - a) := by omega
  have hpa : p = a + (p - a) := by omega
  rw [hp', Nat.mul_add, pow_succ] at hx
  have hsplit : p ^ e * p = p ^ e * a + p ^ e * (p - a) := by
    calc p ^ e * p = p ^ e * (a + (p - a)) := congrArg (p ^ e * ·) hpa
      _ = _ := Nat.mul_add ..
  omega

private lemma bound_mul {s t a b c d n m : ℕ}
    (h₁ : s * a ≤ n * b) (h₂ : t * c ≤ m * d) :
    (s * t) * (a * c) ≤ (n * m) * (b * d) := by
  calc (s * t) * (a * c) = (s * a) * (t * c) := by ac_rfl
    _ ≤ (n * b) * (m * d) := Nat.mul_le_mul h₁ h₂
    _ = (n * m) * (b * d) := by ac_rfl

private lemma sigma_list (l : List (ℕ × ℕ)) (hp : ∀ x ∈ l, x.1.Prime)
    (hs : l.Pairwise (fun x y => x.1 < y.1)) :
    sigma 1 ((l.map fun x => x.1 ^ x.2).prod) = (l.map fun x => sigma 1 (x.1 ^ x.2)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    have hcop : (a.1 ^ a.2).Coprime (l.map fun x => x.1 ^ x.2).prod := by
      rw [Nat.coprime_list_prod_right_iff]
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      have hab := (List.pairwise_cons.mp hs).1 b hb
      have hcop' : a.1.Coprime b.1 :=
        (Nat.coprime_primes (hp a (by simp)) (hp b (by simp [hb]))).mpr hab.ne
      exact (hcop'.pow_left _).pow_right _
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
      ih (fun x hx => hp x (List.mem_cons_of_mem a hx)) (List.pairwise_cons.mp hs).2]

private lemma not_dvd_prime_pow_of_ne {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ¬ p ∣ q ^ e := by
  intro h
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))

private lemma not_dvd_mul_iff {p a b : ℕ} (hp : p.Prime) :
    ¬ p ∣ a * b ↔ ¬ p ∣ a ∧ ¬ p ∣ b := by
  rw [hp.dvd_mul, not_or]

private lemma odd_pow_of_odd {a e : ℕ} (ha : Odd a) : Odd (a ^ e) := by
  induction e with
  | zero => exact ⟨0, by simp⟩
  | succ e ih => rw [pow_succ]; exact ih.mul ha

private lemma deficient_sigma_lt {d : ℕ} (hdef : d.Deficient) : sigma 1 d < 2 * d := by
  have hsum : ∑ x ∈ d.properDivisors, x < d := hdef
  have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
  rw [sigma_one_apply]
  omega

private lemma dvd_excess {d n s : ℕ} (hdn : d ∣ n) (hds : d ∣ s) (h2n : 2 * n ≤ s) :
    d ∣ s - 2 * n := by
  rcases hdn with ⟨a, rfl⟩
  rcases hds with ⟨b, rfl⟩
  refine ⟨b - 2 * a, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  have : d * (2 * a) = 2 * (d * a) := by ring
  rw [this]

private lemma step_bound_of_pow {B T C X q rem mp lim : ℕ}
    (hX : mp ≤ X) (hmp : 1 ≤ mp) (hCT : C ≤ T) (hrem : 1 ≤ rem)
    (hsize : B * X * q ^ rem ≤ lim)
    (hcmp : lim * (C + 1) ^ rem < B * mp * ((T - C) * mp) ^ rem) :
    q * (C + 1) + C ≤ T * X + 2 := by
  by_contra! hgt
  have h1 : (T - C) * X < q * (C + 1) := by
    have hCX : C ≤ C * X := Nat.le_mul_of_pos_right C (by omega)
    have hTX : (T - C) * X + C * X = T * X := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hCT]
    omega
  have h2 : (T - C) * mp < q * (C + 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left (T - C) hX) h1
  have h3 : ((T - C) * mp) ^ rem < (q * (C + 1)) ^ rem :=
    Nat.pow_lt_pow_left h2 (by omega)
  have h4 : B * mp * ((T - C) * mp) ^ rem ≤ B * X * (q * (C + 1)) ^ rem :=
    Nat.mul_le_mul (Nat.mul_le_mul_left B hX) (le_of_lt h3)
  rw [mul_pow q (C + 1)] at h4
  have h5 : B * X * (q ^ rem * (C + 1) ^ rem) ≤ lim * (C + 1) ^ rem := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hsize
  linarith

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e * p + 1

private lemma powerSum_eq_sum (p e : ℕ) :
    powerSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih =>
    rw [powerSum, ih, Finset.sum_mul, Finset.sum_range_succ' (fun i => p ^ i) (e + 1)]
    simp only [pow_zero, pow_succ]

private lemma powerSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = powerSum p e := by
  rw [sigma_one_apply_prime_pow hp, powerSum_eq_sum]

private def checkPowers (p baseSum bound : ℕ) (check : ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → Bool
  | 0, m, _ => decide (bound < m)
  | fuel + 1, m, S =>
    if bound < m then true
    else check m S && checkPowers p baseSum bound check fuel (m * p) (S * p + baseSum)

private def scanPowers (fuel p m S bound first : ℕ) (check : ℕ → ℕ → Bool) : Bool :=
  checkPowers p S bound check fuel (m * p ^ first) (S * powerSum p first)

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

private lemma scanPowers_sound {fuel p m S bound first e : ℕ} {check : ℕ → ℕ → Bool}
    (hp : 0 < p) (hfirst : first ≤ e) (hsize : m * p ^ e ≤ bound)
    (h : scanPowers fuel p m S bound first check = true) :
    check (m * p ^ e) (S * powerSum p e) = true :=
  checkPowers_sound hp hfirst hsize h

private def checkStepSplitStop (step : ℕ) (stop check : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, count => count == 0
  | depth + 1, cur, count =>
    if count == 0 || stop cur then true
    else if count == 1 then check cur
    else
      let half := count / 2
      checkStepSplitStop step stop check depth cur half &&
      checkStepSplitStop step stop check depth (cur + step * half) (count - half)

private lemma checkStepSplitStop_sound {step : ℕ} {stop check : ℕ → Bool}
    (hmono : ∀ a b, a ≤ b → stop a = true → stop b = true) :
    ∀ {depth cur count i : ℕ},
      checkStepSplitStop step stop check depth cur count = true →
      i < count →
      stop (cur + step * i) = false →
      check (cur + step * i) = true
  | 0, _, count, i, h, hi, _ => by
    simp [checkStepSplitStop] at h; omega
  | depth + 1, cur, count, i, h, hi, hns => by
    simp only [checkStepSplitStop] at h
    have hstop : stop cur = false := by
      cases hs : stop cur
      · rfl
      · exfalso
        have := hmono cur (cur + step * i) (by omega) hs
        rw [this] at hns; cases hns
    have hc0 : (count == 0) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp only [hc0, hstop, Bool.or_self, Bool.false_eq_true, if_false] at h
    split_ifs at h with hc1
    · simp only [beq_iff_eq] at hc1
      have hi0 : i = 0 := by omega
      subst hi0
      simpa using h
    · simp only [Bool.and_eq_true] at h
      set half := count / 2
      by_cases hlt : i < half
      · exact checkStepSplitStop_sound hmono h.1 hlt hns
      · have hrec := checkStepSplitStop_sound hmono h.2 (i := i - half) (by omega)
          (by
            have : cur + step * half + step * (i - half) = cur + step * i := by
              rw [add_assoc, ← Nat.mul_add, Nat.add_sub_of_le (le_of_not_gt hlt)]
            rwa [this])
        have : cur + step * half + step * (i - half) = cur + step * i := by
          rw [add_assoc, ← Nat.mul_add, Nat.add_sub_of_le (le_of_not_gt hlt)]
        rwa [this] at hrec

private lemma eq_ten_of_bad_dvd5 {E : ℕ} (h : E = 2 ∨ E = 10) (h5 : 5 ∣ E) : E = 10 := by
  rcases h5 with ⟨k, hk⟩; omega

private lemma not_dvd_bad {E d : ℕ} (h : E = 2 ∨ E = 10) (hd : d ∣ E)
    (hge : d = 3 ∨ 11 ≤ d) : False := by
  rcases hd with ⟨k, hk⟩
  rcases hge with rfl | h11
  · omega
  · have : k = 0 ∨ 1 ≤ k := by omega
    rcases this with rfl | hk1
    · omega
    · have := Nat.mul_le_mul h11 hk1; omega

private def limit : ℕ := 10 ^ 21 - 1
private def B0 : ℕ := 830775
private def T0 : ℕ := 776251
private def C0 : ℕ := 14
private def mSpec : ℕ := 7091248659825
private def SSpec : ℕ := 13836358392080

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private lemma baseCover : Covered B0.properDivisors C0 T0 := by
  have h : checkDivSet [(3, 1), (5, 2), (11, 1), (19, 1), (53, 1)] B0 6 C0 776265 = true := by
    decide +kernel
  exact checkDivSet_sound h

private lemma res5 : Residues B0 5 12 :=
  checkResidues_sound (ds := [1, 3, 11]) (by decide +kernel)

private lemma res11 : Residues B0 11 24 :=
  checkResidues_sound (ds := [1, 3, 5, 15]) (by decide +kernel)

private lemma res19 : Residues B0 19 32 :=
  checkResidues_sound (ds := [1, 3, 5, 11, 15]) (by decide +kernel)

private lemma resp5 : Residues B0 53 66 :=
  checkResidues_sound (ds := [1, 3, 5, 11, 15, 19, 25, 33]) (by decide +kernel)

private def checkSlotLeaf (m S : ℕ) : Bool :=
  decide (2 * m ≤ S) || (S % 3 == 0) || (S % 25 == 0) || (S % 11 == 0) ||
    (S % 19 == 0) || (S % 53 == 0) || (m == mSpec && S == SSpec)

private def checkSlots : Bool :=
  let b := 58409703533956
  scanPowers 15 5 3 4 (b / (11 * 19 * 53)) 2 fun m S =>
    scanPowers 12 11 m S (b / (19 * 53)) 1 fun m S =>
      scanPowers 10 19 m S (b / 53) 1 fun m S =>
        scanPowers 8 53 m S b 1 checkSlotLeaf

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private lemma slots_ok : checkSlots = true := by
  decide +kernel

private def checkSpecialLeaf (m3 S3 q3 : ℕ) : Bool :=
  decide (2 * m3 ≤ S3) || decide (S3 ≤ 10) ||
    !(((S3 - 10) % (2 * m3 - S3) == 0) &&
      decide (q3 + 6 ≤ (S3 - 10) / (2 * m3 - S3)) &&
      decide (m3 * ((S3 - 10) / (2 * m3 - S3)) ≤ limit))

private def checkSpecial : Bool :=
  checkStepSplitStop 6
    (fun q1 => decide (limit < mSpec * q1 * (q1 + 6) * (q1 + 12) * (q1 + 18)))
    (fun q1 =>
      if q1 % 5 == 4 then true
      else
        let m1 := mSpec * q1
        let S1 := SSpec * (q1 + 1)
        checkStepSplitStop 6
          (fun q2 => decide (limit < m1 * q2 * (q2 + 6) * (q2 + 12)))
          (fun q2 =>
            if q2 % 5 == 4 then true
            else
              let m2 := m1 * q2
              let S2 := S1 * (q2 + 1)
              checkStepSplitStop 6
                (fun q3 => decide (limit < m2 * q3 * (q3 + 6)))
                (fun q3 =>
                  if q3 % 5 == 4 then true
                  else checkSpecialLeaf (m2 * q3) (S2 * (q3 + 1)) q3)
                6 (q2 + 6) 32)
          5 (q1 + 6) 16)
    5 61 16

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private lemma special_ok : checkSpecial = true := by
  decide +kernel

private lemma sigma_3_1 : sigma 1 (3 ^ 1) = 4 := by
  rw [sigma_one_apply_prime_pow (by decide)]; decide

private lemma special_exps_eq_one {q1 q2 q3 q4 f1 f2 f3 f4 : ℕ}
    (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2) (hf3 : 1 ≤ f3) (hf4 : 1 ≤ f4)
    (hq1_min : 59 ≤ q1) (hq2_min : 61 ≤ q2) (hq3_min : 67 ≤ q3) (hq4_min : 71 ≤ q4)
    (hq1_le_pow : q1 ≤ q1 ^ f1) (hq2_le_pow : q2 ≤ q2 ^ f2) (hq3_le_pow : q3 ≤ q3 ^ f3) (hq4_le_pow : q4 ≤ q4 ^ f4)
    (hbase_le : mSpec * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) ≤ limit) :
    f1 = 1 ∧ f2 = 1 ∧ f3 = 1 ∧ f4 = 1 := by
  have hsq_contra : ∀ (q f a b c : ℕ), 2 ≤ f → 59 ≤ q →
      59 * 61 * 67 * 71 ≤ q * (a * b * c) →
      mSpec * (q ^ f * a * b * c) ≤ limit → False := by
    intro q f a b c hf hq hprod hle
    have hq2 : q * q ≤ q ^ f := by
      calc q * q = q ^ 2 := by ring
        _ ≤ q ^ f := Nat.pow_le_pow_right (by omega) hf
    have h1 : mSpec * (59 * (59 * 61 * 67 * 71)) ≤ mSpec * (q ^ f * a * b * c) := by
      apply Nat.mul_le_mul_left
      calc 59 * (59 * 61 * 67 * 71)
          ≤ q * (q * (a * b * c)) := Nat.mul_le_mul hq hprod
        _ = q * q * (a * b * c) := by ring
        _ ≤ q ^ f * (a * b * c) := Nat.mul_le_mul_right _ hq2
        _ = q ^ f * a * b * c := by ring
    have h2 : limit < mSpec * (59 * (59 * 61 * 67 * 71)) := by
      dsimp [mSpec, limit]; norm_num
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hf; apply hsq_contra q1 f1 (q2 ^ f2) (q3 ^ f3) (q4 ^ f4) (by omega) hq1_min
    · calc 59 * 61 * 67 * 71
          = 59 * (61 * 67 * 71) := by ring
        _ ≤ q1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4) :=
          Nat.mul_le_mul hq1_min (Nat.mul_le_mul (Nat.mul_le_mul (le_trans hq2_min hq2_le_pow)
            (le_trans hq3_min hq3_le_pow)) (le_trans hq4_min hq4_le_pow))
    · exact hbase_le
  · by_contra hf; apply hsq_contra q2 f2 (q1 ^ f1) (q3 ^ f3) (q4 ^ f4) (by omega) (by omega)
    · calc 59 * 61 * 67 * 71
          = 61 * (59 * 67 * 71) := by ring
        _ ≤ q2 * (q1 ^ f1 * q3 ^ f3 * q4 ^ f4) :=
          Nat.mul_le_mul hq2_min (Nat.mul_le_mul (Nat.mul_le_mul (le_trans hq1_min hq1_le_pow)
            (le_trans hq3_min hq3_le_pow)) (le_trans hq4_min hq4_le_pow))
    · convert hbase_le using 2; ring
  · by_contra hf; apply hsq_contra q3 f3 (q1 ^ f1) (q2 ^ f2) (q4 ^ f4) (by omega) (by omega)
    · calc 59 * 61 * 67 * 71
          = 67 * (59 * 61 * 71) := by ring
        _ ≤ q3 * (q1 ^ f1 * q2 ^ f2 * q4 ^ f4) :=
          Nat.mul_le_mul hq3_min (Nat.mul_le_mul (Nat.mul_le_mul (le_trans hq1_min hq1_le_pow)
            (le_trans hq2_min hq2_le_pow)) (le_trans hq4_min hq4_le_pow))
    · convert hbase_le using 2; ring
  · by_contra hf; apply hsq_contra q4 f4 (q1 ^ f1) (q2 ^ f2) (q3 ^ f3) (by omega) (by omega)
    · calc 59 * 61 * 67 * 71
          = 71 * (59 * 61 * 67) := by ring
        _ ≤ q4 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3) :=
          Nat.mul_le_mul hq4_min (Nat.mul_le_mul (Nat.mul_le_mul (le_trans hq1_min hq1_le_pow)
            (le_trans hq2_min hq2_le_pow)) (le_trans hq3_min hq3_le_pow))
    · convert hbase_le using 2; ring

private lemma special_case_contra {q1 q2 q3 q4 n : ℕ}
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime) (hq4p : q4.Prime)
    (hq1o : Odd q1) (hq2o : Odd q2) (hq3o : Odd q3) (hq4o : Odd q4)
    (hq1_min : 59 ≤ q1) (hq2_lo : q1 + 2 ≤ q2) (hq3_lo : q2 + 2 ≤ q3) (hq4_lo : q3 + 2 ≤ q4)
    (hn_sp : n = mSpec * q1 * q2 * q3 * q4)
    (hsig_sp : sigma 1 n = SSpec * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1))
    (hn_le_lim : n ≤ limit)
    (habund : 2 * n < sigma 1 n)
    (hE_eq10 : sigma 1 n - 2 * n = 10)
    (h3_n : 3 ∣ n) (h25_n : 25 ∣ n)
    (hS3_def : SSpec * (q1 + 1) * (q2 + 1) * (q3 + 1) < 2 * (mSpec * q1 * q2 * q3)) : False := by
  have h5_Sspec : 5 ∣ SSpec := by dsimp [SSpec]; decide
  have hq_mod : ∀ {q : ℕ}, q.Prime → Odd q → 3 < q → (q + 1) ∣ sigma 1 n →
      SSpec * (q + 1) ∣ sigma 1 n → q % 6 = 1 ∧ q % 5 ≠ 4 := by
    intro q hqp hqo hq3 hd1 hd2
    have h3_ne0 : q % 3 ≠ 0 := by
      intro h0
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hqp).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    have h3_ne2 : q % 3 ≠ 2 := by
      intro h2
      have h3q : 3 ∣ q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      have hd := dvd_excess h3_n (dvd_trans h3q hd1) habund.le
      rw [hE_eq10] at hd
      exact absurd hd (by decide)
    have h5_ne4 : q % 5 ≠ 4 := by
      intro h4
      have h5q : 5 ∣ q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      have h25q : 25 ∣ SSpec * (q + 1) := by
        rcases h5_Sspec with ⟨a, ha⟩
        rcases h5q with ⟨b, hb⟩
        exact ⟨a * b, by rw [ha, hb]; ring⟩
      have hd := dvd_excess h25_n (dvd_trans h25q hd2) habund.le
      rw [hE_eq10] at hd
      exact absurd hd (by decide)
    rcases hqo with ⟨u, hu⟩
    omega
  have hq1_c := hq_mod hq1p hq1o (by omega)
    (by rw [hsig_sp]; exact ⟨SSpec * (q2 + 1) * (q3 + 1) * (q4 + 1), by ring⟩)
    (by rw [hsig_sp]; exact ⟨(q2 + 1) * (q3 + 1) * (q4 + 1), by ring⟩)
  have hq2_c := hq_mod hq2p hq2o (by omega)
    (by rw [hsig_sp]; exact ⟨SSpec * (q1 + 1) * (q3 + 1) * (q4 + 1), by ring⟩)
    (by rw [hsig_sp]; exact ⟨(q1 + 1) * (q3 + 1) * (q4 + 1), by ring⟩)
  have hq3_c := hq_mod hq3p hq3o (by omega)
    (by rw [hsig_sp]; exact ⟨SSpec * (q1 + 1) * (q2 + 1) * (q4 + 1), by ring⟩)
    (by rw [hsig_sp]; exact ⟨(q1 + 1) * (q2 + 1) * (q4 + 1), by ring⟩)
  have hq4_c := hq_mod hq4p hq4o (by omega)
    (by rw [hsig_sp]; exact ⟨SSpec * (q1 + 1) * (q2 + 1) * (q3 + 1), by ring⟩)
    (by rw [hsig_sp]; exact ⟨(q1 + 1) * (q2 + 1) * (q3 + 1), by ring⟩)
  have hq1_ne55 : q1 ≠ 55 := fun h => by subst h; exact absurd hq1p (by decide)
  have hq1_61 : 61 ≤ q1 := by omega
  have hq12_6 : q1 + 6 ≤ q2 := by omega
  have hq23_6 : q2 + 6 ≤ q3 := by omega
  have hq34_6 : q3 + 6 ≤ q4 := by omega
  have hq1_stop : mSpec * q1 * (q1 + 6) * (q1 + 12) * (q1 + 18) ≤ limit := by
    calc mSpec * q1 * (q1 + 6) * (q1 + 12) * (q1 + 18)
        ≤ mSpec * q1 * q2 * q3 * q4 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq12_6) (by omega)) (by omega)
      _ = n := hn_sp.symm
      _ ≤ limit := hn_le_lim
  have hq2_stop : mSpec * q1 * q2 * (q2 + 6) * (q2 + 12) ≤ limit := by
    calc mSpec * q1 * q2 * (q2 + 6) * (q2 + 12)
        ≤ mSpec * q1 * q2 * q3 * q4 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hq23_6) (by omega)
      _ = n := hn_sp.symm
      _ ≤ limit := hn_le_lim
  have hq3_stop : mSpec * q1 * q2 * q3 * (q3 + 6) ≤ limit := by
    calc mSpec * q1 * q2 * q3 * (q3 + 6)
        ≤ mSpec * q1 * q2 * q3 * q4 := Nat.mul_le_mul_left _ hq34_6
      _ = n := hn_sp.symm
      _ ≤ limit := hn_le_lim
  have hi1_lt : (q1 - 61) / 6 < 16 := by
    by_contra! hbig
    have hq1_ge : 157 ≤ q1 := by omega
    have h1 : mSpec * 157 * 163 * 169 * 175 ≤ mSpec * q1 * (q1 + 6) * (q1 + 12) * (q1 + 18) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq1_ge) (by omega)) (by omega)) (by omega)
    have h2 : limit < mSpec * 157 * 163 * 169 * 175 := by dsimp [mSpec, limit]; norm_num
    omega
  have hi2_lt : (q2 - (q1 + 6)) / 6 < 16 := by
    by_contra! hbig
    have hq2_ge : 163 ≤ q2 := by omega
    have h1 : mSpec * 61 * 163 * 169 * 175 ≤ mSpec * q1 * q2 * (q2 + 6) * (q2 + 12) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq1_61) hq2_ge) (by omega)) (by omega)
    have h2 : limit < mSpec * 61 * 163 * 169 * 175 := by dsimp [mSpec, limit]; norm_num
    omega
  have hi3_lt : (q3 - (q2 + 6)) / 6 < 32 := by
    by_contra! hbig
    have hq3_ge : 259 ≤ q3 := by omega
    have h1 : mSpec * 61 * 67 * 259 * 265 ≤ mSpec * q1 * q2 * q3 * (q3 + 6) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq1_61) (by omega)) hq3_ge) (by omega)
    have h2 : limit < mSpec * 61 * 67 * 259 * 265 := by dsimp [mSpec, limit]; norm_num
    omega
  have hstep1 := checkStepSplitStop_sound
    (fun a b hab h => by
      simp only [decide_eq_true_eq] at h ⊢
      have : mSpec * a * (a + 6) * (a + 12) * (a + 18) ≤ mSpec * b * (b + 6) * (b + 12) * (b + 18) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hab) (by omega)) (by omega)) (by omega)
      omega)
    special_ok hi1_lt
    (by
      have heq : 61 + 6 * ((q1 - 61) / 6) = q1 := by omega
      rw [heq]; simp only [decide_eq_false_iff_not]; omega)
  rw [show 61 + 6 * ((q1 - 61) / 6) = q1 by omega] at hstep1
  simp only [show (q1 % 5 == 4) = false by simp [hq1_c.2], Bool.false_eq_true, if_false] at hstep1
  have hstep2 := checkStepSplitStop_sound
    (fun a b hab h => by
      simp only [decide_eq_true_eq] at h ⊢
      have : mSpec * q1 * a * (a + 6) * (a + 12) ≤ mSpec * q1 * b * (b + 6) * (b + 12) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hab) (by omega)) (by omega)
      omega)
    hstep1 hi2_lt
    (by
      have heq : q1 + 6 + 6 * ((q2 - (q1 + 6)) / 6) = q2 := by omega
      rw [heq]; simp only [decide_eq_false_iff_not]; omega)
  rw [show q1 + 6 + 6 * ((q2 - (q1 + 6)) / 6) = q2 by omega] at hstep2
  simp only [show (q2 % 5 == 4) = false by simp [hq2_c.2], Bool.false_eq_true, if_false] at hstep2
  have hstep3 := checkStepSplitStop_sound
    (fun a b hab h => by
      simp only [decide_eq_true_eq] at h ⊢
      have : mSpec * q1 * q2 * a * (a + 6) ≤ mSpec * q1 * q2 * b * (b + 6) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hab) (by omega)
      omega)
    hstep2 hi3_lt
    (by
      have heq : q2 + 6 + 6 * ((q3 - (q2 + 6)) / 6) = q3 := by omega
      rw [heq]; simp only [decide_eq_false_iff_not]; omega)
  rw [show q2 + 6 + 6 * ((q3 - (q2 + 6)) / 6) = q3 by omega] at hstep3
  simp only [show (q3 % 5 == 4) = false by simp [hq3_c.2], Bool.false_eq_true, if_false] at hstep3
  generalize hm3_def : mSpec * q1 * q2 * q3 = m3_sp at hstep3 hS3_def hn_sp
  generalize hS3_eq : SSpec * (q1 + 1) * (q2 + 1) * (q3 + 1) = S3_sp at hstep3 hS3_def hsig_sp
  have hDq4 : S3_sp = (2 * m3_sp - S3_sp) * q4 + 10 := by
    have heq : S3_sp * (q4 + 1) = 2 * (m3_sp * q4) + 10 := by
      rw [← hsig_sp, ← hn_sp]; omega
    have h2m : 2 * m3_sp = S3_sp + (2 * m3_sp - S3_sp) := by omega
    have h2mq : 2 * (m3_sp * q4) = S3_sp * q4 + (2 * m3_sp - S3_sp) * q4 := by
      have h := congrArg (· * q4) h2m
      rw [Nat.add_mul] at h
      linarith
    have : S3_sp * (q4 + 1) = S3_sp * q4 + S3_sp := by ring
    omega
  have hD_pos : 0 < 2 * m3_sp - S3_sp := by omega
  have hS3_gt10 : 10 < S3_sp := by
    have : 0 < (2 * m3_sp - S3_sp) * q4 := Nat.mul_pos hD_pos hq4p.pos
    omega
  have hdiv_eq : (S3_sp - 10) / (2 * m3_sp - S3_sp) = q4 := by
    rw [show S3_sp - 10 = (2 * m3_sp - S3_sp) * q4 by omega]
    exact Nat.mul_div_right q4 hD_pos
  have hmod_eq : (S3_sp - 10) % (2 * m3_sp - S3_sp) = 0 := by
    rw [show S3_sp - 10 = (2 * m3_sp - S3_sp) * q4 by omega]
    exact Nat.mul_mod_right (2 * m3_sp - S3_sp) q4
  simp only [checkSpecialLeaf, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hstep3
  rcases hstep3 with (h | h) | ((h | h) | h)
  · exact absurd h (not_le_of_gt hS3_def)
  · exact absurd h (not_le_of_gt hS3_gt10)
  · exact h hmod_eq
  · rw [hdiv_eq] at h; exact h hq34_6
  · rw [hdiv_eq] at h; exact h (by rw [← hn_sp]; exact hn_le_lim)

set_option maxHeartbeats 800000 in
theorem solve :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro xs ys ⟨hfa, hfold, hlen⟩ ⟨hprimes, hpw⟩ n hlt hweird hprim
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩
  · cases hfa
  · cases hfa with | cons _ hfa => cases hfa
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa
  · rcases hfa with _ | ⟨h0, hfa⟩
    rcases hfa with _ | ⟨h1, hfa⟩
    rcases hfa with _ | ⟨h2, hfa⟩
    rcases hfa with _ | ⟨h3, hfa⟩
    rcases hfa with _ | ⟨h4, _⟩
    rcases x0 with ⟨p3', e3⟩; rcases x1 with ⟨p5', e5⟩; rcases x2 with ⟨p11', e11⟩
    rcases x3 with ⟨p19', e19⟩; rcases x4 with ⟨pp5', ep5⟩
    have hp3 : p3' = 3 := h0.2.1.symm
    have he3 : e3 = 1 := (h0.2.2.2 rfl).symm
    have hp5 : p5' = 5 := h1.2.1.symm
    have he5 : 2 ≤ e5 := h1.2.2.1
    have hp11 : p11' = 11 := h2.2.1.symm
    have he11 : 1 ≤ e11 := h2.2.2.1
    have hp19 : p19' = 19 := h3.2.1.symm
    have he19 : 1 ≤ e19 := h3.2.2.1
    have hpp5 : pp5' = 53 := h4.2.1.symm
    have hep5 : 1 ≤ ep5 := h4.2.2.1
    subst hp3; subst he3; subst hp5; subst hp11; subst hp19; subst hpp5
    rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | _⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · rcases y1 with ⟨q1, f1⟩; rcases y2 with ⟨q2, f2⟩; rcases y3 with ⟨q3, f3⟩; rcases y4 with ⟨q4, f4⟩
      simp only [List.foldr_cons, List.foldr_nil] at hfold
      rcases hfold with ⟨hq1_lo, _, hq1p, hq1o, hf1,
        hq2_lo, _, hq2p, hq2o, hf2,
        hq3_lo, _, hq3p, hq3o, hf3,
        hq4_lo, _, hq4p, hq4o, hf4, _⟩
      have hq1_min : 59 ≤ q1 := by
        have hlo : 55 ≤ q1 := by omega
        by_contra! hlt_p
        interval_cases q1 <;> exact absurd hq1p (by decide)
      have hq2_min : 61 ≤ q2 := by omega
      have hq3_min : 67 ≤ q3 := by
        have hlo : 63 ≤ q3 := by omega
        by_contra! hlt_p
        interval_cases q3 <;> exact absurd hq3p (by decide)
      have hq4_min : 71 ≤ q4 := by
        have hlo : 69 ≤ q4 := by omega
        by_contra! hlt_p
        interval_cases q4 <;> exact absurd hq4p (by decide)
      have hn_eq : n = 3 ^ 1 * 5 ^ e5 * 11 ^ e11 * 19 ^ e19 * 53 ^ ep5 *
          (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
        dsimp only [n]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one]
        ring
      have hsig_eq : sigma 1 n = sigma 1 (3 ^ 1) * sigma 1 (5 ^ e5) * sigma 1 (11 ^ e11) *
          sigma 1 (19 ^ e19) * sigma 1 (53 ^ ep5) *
          (sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * sigma 1 (q4 ^ f4)) := by
        dsimp only [n]
        rw [sigma_list _ hprimes hpw]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one]
        ring
      let K_slot : ℕ := 5 ^ (e5 - 2) * 11 ^ (e11 - 1) * 19 ^ (e19 - 1) * 53 ^ (ep5 - 1)
      let m_s1 : ℕ := B0 * 5 ^ (e5 - 2)
      let m_s2 : ℕ := m_s1 * 11 ^ (e11 - 1)
      let m_s3 : ℕ := m_s2 * 19 ^ (e19 - 1)
      let m_s4 : ℕ := m_s3 * 53 ^ (ep5 - 1)
      let m1 : ℕ := m_s4 * q1 ^ f1
      let m2 : ℕ := m1 * q2 ^ f2
      let m3 : ℕ := m2 * q3 ^ f3
      let m4 : ℕ := m3 * q4 ^ f4
      have hms4_eq : m_s4 = 3 ^ 1 * 5 ^ e5 * 11 ^ e11 * 19 ^ e19 * 53 ^ ep5 := by
        dsimp [m_s4, m_s3, m_s2, m_s1, B0]
        have h5 : 25 * 5 ^ (e5 - 2) = 5 ^ e5 := by
          calc 25 * 5 ^ (e5 - 2) = 5 ^ 2 * 5 ^ (e5 - 2) := by norm_num
            _ = 5 ^ (2 + (e5 - 2)) := (pow_add 5 2 (e5 - 2)).symm
            _ = 5 ^ e5 := by rw [show 2 + (e5 - 2) = e5 by omega]
        have h11 : 11 * 11 ^ (e11 - 1) = 11 ^ e11 := by
          rw [← pow_succ', show e11 - 1 + 1 = e11 by omega]
        have h19 : 19 * 19 ^ (e19 - 1) = 19 ^ e19 := by
          rw [← pow_succ', show e19 - 1 + 1 = e19 by omega]
        have hp5_pow : 53 * 53 ^ (ep5 - 1) = 53 ^ ep5 := by
          rw [← pow_succ', show ep5 - 1 + 1 = ep5 by omega]
        calc 830775 * 5 ^ (e5 - 2) * 11 ^ (e11 - 1) * 19 ^ (e19 - 1) * 53 ^ (ep5 - 1)
            = 3 * (25 * 5 ^ (e5 - 2)) * (11 * 11 ^ (e11 - 1)) * (19 * 19 ^ (e19 - 1)) *
                (53 * 53 ^ (ep5 - 1)) := by ring
          _ = 3 ^ 1 * 5 ^ e5 * 11 ^ e11 * 19 ^ e19 * 53 ^ ep5 := by
              rw [h5, h11, h19, hp5_pow, pow_one]
      have hm4_eq : n = m4 := by
        rw [hn_eq, ← hms4_eq]; dsimp [m4, m3, m2, m1]; ring
      have hK_slot_pos : 0 < K_slot := by positivity
      have hm_s1_pos : 0 < m_s1 := by dsimp [m_s1, B0]; positivity
      have hm_s2_pos : 0 < m_s2 := by dsimp [m_s2]; exact Nat.mul_pos hm_s1_pos (by positivity)
      have hm_s3_pos : 0 < m_s3 := by dsimp [m_s3]; exact Nat.mul_pos hm_s2_pos (by positivity)
      have hm_s4_pos : 0 < m_s4 := by dsimp [m_s4]; exact Nat.mul_pos hm_s3_pos (by positivity)
      have hm1_pos : 0 < m1 := Nat.mul_pos hm_s4_pos (Nat.pow_pos hq1p.pos)
      have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (Nat.pow_pos hq2p.pos)
      have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (Nat.pow_pos hq3p.pos)
      have hq1_le_pow : q1 ≤ q1 ^ f1 := Nat.le_self_pow (by omega) q1
      have hq2_le_pow : q2 ≤ q2 ^ f2 := Nat.le_self_pow (by omega) q2
      have hq3_le_pow : q3 ≤ q3 ^ f3 := Nat.le_self_pow (by omega) q3
      have hq4_le_pow : q4 ≤ q4 ^ f4 := Nat.le_self_pow (by omega) q4
      -- Propagate base cover through extra slot powers
      have hcov_s1 : Covered m_s1.properDivisors C0 (T0 * 5 ^ (e5 - 2)) :=
        cover_mul_pow (by dsimp [B0]; omega) (by omega) res5 baseCover (by dsimp [T0, C0]; omega) (e5 - 2)
      have hcov_s2 : Covered m_s2.properDivisors C0 (T0 * 5 ^ (e5 - 2) * 11 ^ (e11 - 1)) := by
        have hres11' : Residues m_s1 11 24 := residues_mono (dvd_mul_right B0 _) hm_s1_pos res11
        have hTle : T0 ≤ T0 * 5 ^ (e5 - 2) := Nat.le_mul_of_pos_right T0 (by positivity)
        exact cover_mul_pow hm_s1_pos (by omega) hres11' hcov_s1 (by dsimp [T0, C0] at hTle ⊢; omega) (e11 - 1)
      have hcov_s3 : Covered m_s3.properDivisors C0 (T0 * 5 ^ (e5 - 2) * 11 ^ (e11 - 1) * 19 ^ (e19 - 1)) := by
        have hres19' : Residues m_s2 19 32 :=
          residues_mono (dvd_trans (dvd_mul_right B0 _) (dvd_mul_right m_s1 _)) hm_s2_pos res19
        have hTle : T0 ≤ T0 * 5 ^ (e5 - 2) * 11 ^ (e11 - 1) :=
          (Nat.le_mul_of_pos_right T0 (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity))
        exact cover_mul_pow hm_s2_pos (by omega) hres19' hcov_s2 (by dsimp [T0, C0] at hTle ⊢; omega) (e19 - 1)
      have hcov_s4 : Covered m_s4.properDivisors C0 (T0 * K_slot) := by
        have hresp5' : Residues m_s3 53 66 :=
          residues_mono (dvd_trans (dvd_trans (dvd_mul_right B0 _) (dvd_mul_right m_s1 _)) (dvd_mul_right m_s2 _)) hm_s3_pos resp5
        have hTle : T0 ≤ T0 * 5 ^ (e5 - 2) * 11 ^ (e11 - 1) * 19 ^ (e19 - 1) :=
          ((Nat.le_mul_of_pos_right T0 (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans
            (Nat.le_mul_of_pos_right _ (by positivity))
        simpa only [K_slot, mul_assoc] using
          cover_mul_pow hm_s3_pos (by omega) hresp5' hcov_s3 (by dsimp [T0, C0] at hTle ⊢; omega) (ep5 - 1)
      -- Coprimality of fresh primes with m_s4
      have hnd_ms4 : ∀ {q : ℕ}, q.Prime → 55 ≤ q → ¬ q ∣ m_s4 := by
        intro q hqp hqlo
        rw [hms4_eq, not_dvd_mul_iff hqp, not_dvd_mul_iff hqp, not_dvd_mul_iff hqp, not_dvd_mul_iff hqp]
        exact ⟨⟨⟨⟨not_dvd_prime_pow_of_ne hqp (by decide) (by omega),
          not_dvd_prime_pow_of_ne hqp (by decide) (by omega)⟩,
          not_dvd_prime_pow_of_ne hqp (by decide) (by omega)⟩,
          not_dvd_prime_pow_of_ne hqp (by decide) (by omega)⟩,
          not_dvd_prime_pow_of_ne hqp (by decide) (by omega)⟩
      -- Step bounds for q1..q4
      have hn_le_lim : n ≤ limit := by dsimp [limit]; omega
      have hq1_step : q1 * (C0 + 1) + C0 ≤ T0 * K_slot + 2 := by
        apply step_bound_of_pow (B := B0) (T := T0) (C := C0) (X := K_slot) (q := q1) (rem := 4) (mp := 1) (lim := limit)
          (by omega) (by omega) (by dsimp [T0, C0]; omega) (by omega)
        · calc B0 * K_slot * q1 ^ 4
              = m_s4 * (q1 * q1 * q1 * q1) := by dsimp [m_s4, m_s3, m_s2, m_s1, K_slot]; ring
            _ ≤ m_s4 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
                apply Nat.mul_le_mul_left
                exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq1_le_pow
                  (le_trans (by omega) hq2_le_pow)) (le_trans (by omega) hq3_le_pow))
                  (le_trans (by omega) hq4_le_pow)
            _ = n := by rw [hm4_eq]; dsimp [m4, m3, m2, m1]; ring
            _ ≤ limit := hn_le_lim
        · dsimp [B0, T0, C0, limit]; norm_num
      have hq2_step : q2 * (C0 + 1) + C0 ≤ T0 * (K_slot * q1 ^ f1) + 2 := by
        apply step_bound_of_pow (B := B0) (T := T0) (C := C0) (X := K_slot * q1 ^ f1) (q := q2) (rem := 3) (mp := 59) (lim := limit)
        · calc 59 = 1 * 59 := by norm_num
            _ ≤ K_slot * q1 ^ f1 := Nat.mul_le_mul hK_slot_pos (le_trans hq1_min hq1_le_pow)
        · omega
        · dsimp [T0, C0]; omega
        · omega
        · calc B0 * (K_slot * q1 ^ f1) * q2 ^ 3
              = m1 * (q2 * q2 * q2) := by dsimp [m1, m_s4, m_s3, m_s2, m_s1, K_slot]; ring
            _ ≤ m1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
                apply Nat.mul_le_mul_left
                exact Nat.mul_le_mul (Nat.mul_le_mul hq2_le_pow (le_trans (by omega) hq3_le_pow))
                  (le_trans (by omega) hq4_le_pow)
            _ = n := by rw [hm4_eq]; dsimp [m4, m3, m2]; ring
            _ ≤ limit := hn_le_lim
        · dsimp [B0, T0, C0, limit]; norm_num
      have hq3_step : q3 * (C0 + 1) + C0 ≤ T0 * (K_slot * q1 ^ f1 * q2 ^ f2) + 2 := by
        apply step_bound_of_pow (B := B0) (T := T0) (C := C0) (X := K_slot * q1 ^ f1 * q2 ^ f2) (q := q3) (rem := 2) (mp := 3599) (lim := limit)
        · calc 3599 = 1 * 59 * 61 := by norm_num
            _ ≤ K_slot * q1 ^ f1 * q2 ^ f2 :=
              Nat.mul_le_mul (Nat.mul_le_mul hK_slot_pos (le_trans hq1_min hq1_le_pow))
                (le_trans hq2_min hq2_le_pow)
        · omega
        · dsimp [T0, C0]; omega
        · omega
        · calc B0 * (K_slot * q1 ^ f1 * q2 ^ f2) * q3 ^ 2
              = m2 * (q3 * q3) := by dsimp [m2, m1, m_s4, m_s3, m_s2, m_s1, K_slot]; ring
            _ ≤ m2 * (q3 ^ f3 * q4 ^ f4) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hq3_le_pow (le_trans (by omega) hq4_le_pow))
            _ = n := by rw [hm4_eq]; dsimp [m4, m3]; ring
            _ ≤ limit := hn_le_lim
        · dsimp [B0, T0, C0, limit]; norm_num
      have hq4_step : q4 * (C0 + 1) + C0 ≤ T0 * (K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) + 2 := by
        apply step_bound_of_pow (B := B0) (T := T0) (C := C0) (X := K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) (q := q4) (rem := 1) (mp := 241133) (lim := limit)
        · calc 241133 = 1 * 59 * 61 * 67 := by norm_num
            _ ≤ K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hK_slot_pos (le_trans hq1_min hq1_le_pow))
                (le_trans hq2_min hq2_le_pow)) (le_trans hq3_min hq3_le_pow)
        · omega
        · dsimp [T0, C0]; omega
        · omega
        · calc B0 * (K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) * q4 ^ 1
              = m3 * q4 := by dsimp [m3, m2, m1, m_s4, m_s3, m_s2, m_s1, K_slot]; ring
            _ ≤ m3 * q4 ^ f4 := Nat.mul_le_mul_left _ hq4_le_pow
            _ = n := hm4_eq.symm
            _ ≤ limit := hn_le_lim
        · dsimp [B0, T0, C0, limit]; norm_num
      -- Propagate cover through q1..q4
      have hcov1 : Covered m1.properDivisors C0 (T0 * (K_slot * q1 ^ f1)) := by
        simpa only [mul_assoc] using
          cover_mul_fresh_pow hm_s4_pos hq1p.pos (by dsimp [C0]; omega) (hnd_ms4 hq1p hq1_lo) hcov_s4 hq1_step f1
      have hcov2 : Covered m2.properDivisors C0 (T0 * (K_slot * q1 ^ f1 * q2 ^ f2)) := by
        have hnd2 : ¬ q2 ∣ m1 := by
          dsimp [m1]; rw [not_dvd_mul_iff hq2p]
          exact ⟨hnd_ms4 hq2p (by omega), not_dvd_prime_pow_of_ne hq2p hq1p (by omega)⟩
        simpa only [mul_assoc] using cover_mul_fresh_pow hm1_pos hq2p.pos (by dsimp [C0]; omega) hnd2 hcov1 hq2_step f2
      have hcov3 : Covered m3.properDivisors C0 (T0 * (K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3)) := by
        have hnd3 : ¬ q3 ∣ m2 := by
          dsimp [m2, m1]; rw [not_dvd_mul_iff hq3p, not_dvd_mul_iff hq3p]
          exact ⟨⟨hnd_ms4 hq3p (by omega), not_dvd_prime_pow_of_ne hq3p hq1p (by omega)⟩,
            not_dvd_prime_pow_of_ne hq3p hq2p (by omega)⟩
        simpa only [mul_assoc] using cover_mul_fresh_pow hm2_pos hq3p.pos (by dsimp [C0]; omega) hnd3 hcov2 hq3_step f3
      let K_all : ℕ := K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4
      have hcov4 : Covered n.properDivisors C0 (T0 * K_all) := by
        have hnd4 : ¬ q4 ∣ m3 := by
          dsimp [m3, m2, m1]
          rw [not_dvd_mul_iff hq4p, not_dvd_mul_iff hq4p, not_dvd_mul_iff hq4p]
          exact ⟨⟨⟨hnd_ms4 hq4p (by omega), not_dvd_prime_pow_of_ne hq4p hq1p (by omega)⟩,
            not_dvd_prime_pow_of_ne hq4p hq2p (by omega)⟩,
            not_dvd_prime_pow_of_ne hq4p hq3p (by omega)⟩
        rw [hm4_eq]
        simpa only [K_all, mul_assoc] using cover_mul_fresh_pow hm3_pos hq4p.pos (by dsimp [C0]; omega) hnd4 hcov3 hq4_step f4
      -- Upper bound E = sigma 1 n - 2 * n <= T0 * K_all
      have hn_B0K : n = B0 * K_all := by
        rw [hm4_eq]; dsimp [m4, m3, m2, m1, m_s4, m_s3, m_s2, m_s1, K_all, K_slot]; ring
      have hE_upper : sigma 1 n - 2 * n ≤ T0 * K_all := by
        have hb3 : sigma 1 (3 ^ 1) * 3 ≤ 3 ^ 1 * 4 := by rw [sigma_3_1]; norm_num
        have hb5 : sigma 1 (5 ^ e5) * 4 ≤ 5 ^ e5 * 5 := sigma_bound 5 e5 5 (by decide) (by omega) (by omega)
        have hb11 : sigma 1 (11 ^ e11) * 10 ≤ 11 ^ e11 * 11 := sigma_bound 11 e11 11 (by decide) (by omega) (by omega)
        have hb19 : sigma 1 (19 ^ e19) * 18 ≤ 19 ^ e19 * 19 := sigma_bound 19 e19 19 (by decide) (by omega) (by omega)
        have hbp5 : sigma 1 (53 ^ ep5) * (53 - 1) ≤ 53 ^ ep5 * 53 :=
          sigma_bound 53 ep5 53 (by decide) (by omega) (by omega)
        have hbq1 : sigma 1 (q1 ^ f1) * (59 - 1) ≤ q1 ^ f1 * 59 :=
          sigma_bound q1 f1 59 hq1p (by omega) hq1_min
        have hbq2 : sigma 1 (q2 ^ f2) * (61 - 1) ≤ q2 ^ f2 * 61 :=
          sigma_bound q2 f2 61 hq2p (by omega) hq2_min
        have hbq3 : sigma 1 (q3 ^ f3) * (67 - 1) ≤ q3 ^ f3 * 67 :=
          sigma_bound q3 f3 67 hq3p (by omega) hq3_min
        have hbq4 : sigma 1 (q4 ^ f4) * (71 - 1) ≤ q4 ^ f4 * 71 :=
          sigma_bound q4 f4 71 hq4p (by omega) hq4_min
        have hball := bound_mul (bound_mul (bound_mul (bound_mul hb3 hb5) hb11) (bound_mul hb19 hbp5))
          (bound_mul (bound_mul hbq1 hbq2) (bound_mul hbq3 hbq4))
        have hsig_re : sigma 1 (3 ^ 1) * sigma 1 (5 ^ e5) * sigma 1 (11 ^ e11) *
            (sigma 1 (19 ^ e19) * sigma 1 (53 ^ ep5)) *
            (sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * (sigma 1 (q3 ^ f3) * sigma 1 (q4 ^ f4))) = sigma 1 n := by
          rw [hsig_eq]; ring
        have hn_re : 3 ^ 1 * 5 ^ e5 * 11 ^ e11 * (19 ^ e19 * 53 ^ ep5) *
            (q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4)) = n := by
          rw [hn_eq]; ring
        rw [hsig_re, hn_re] at hball
        have hcoeff : B0 * 3792862942220 ≤ (2 * B0 + T0) * 1805836032000 := by dsimp [B0, T0]; norm_num
        have hsig_le : sigma 1 n * 1805836032000 ≤ (2 * B0 + T0) * K_all * 1805836032000 := by
          calc sigma 1 n * 1805836032000
              = sigma 1 n * (3 * 4 * 10 * (18 * (53 - 1)) * ((59 - 1) * (61 - 1) * ((67 - 1) * (71 - 1)))) := by norm_num
            _ ≤ n * (4 * 5 * 11 * (19 * 53) * (59 * 61 * (67 * 71))) := hball
            _ = B0 * 3792862942220 * K_all := by rw [hn_B0K]; ring
            _ ≤ (2 * B0 + T0) * 1805836032000 * K_all := Nat.mul_le_mul_right K_all hcoeff
            _ = (2 * B0 + T0) * K_all * 1805836032000 := by ring
        have hsig_le' : sigma 1 n ≤ (2 * B0 + T0) * K_all := Nat.le_of_mul_le_mul_right hsig_le (by omega)
        have hsig_le'' : sigma 1 n ≤ T0 * K_all + 2 * n := by
          rw [show (2 * B0 + T0) * K_all = T0 * K_all + 2 * n by rw [hn_B0K]; ring] at hsig_le'
          exact hsig_le'
        exact Nat.sub_le_of_le_add hsig_le''
      -- Analyze E = sigma 1 n - 2 * n
      have habund : 2 * n < sigma 1 n := by
        simpa only [sigma_one_apply] using Nat.abundant_iff_sum_divisors.mp hweird.1
      by_cases hE_big : C0 ≤ sigma 1 n - 2 * n
      · exact hweird.2 (pp_of_sum hweird.1 (hcov4 (sigma 1 n - 2 * n) hE_big hE_upper))
      · have h4_sig : 4 ∣ sigma 1 n := by
          rw [hsig_eq, sigma_3_1]
          exact ⟨sigma 1 (5 ^ e5) * sigma 1 (11 ^ e11) * sigma 1 (19 ^ e19) * sigma 1 (53 ^ ep5) *
            (sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * sigma 1 (q4 ^ f4)), by ring⟩
        have hn_odd : Odd n := by
          rw [hn_eq]
          exact (((((odd_pow_of_odd (by decide : Odd 3)).mul (odd_pow_of_odd (by decide : Odd 5))).mul
            (odd_pow_of_odd (by decide : Odd 11))).mul (odd_pow_of_odd (by decide : Odd 19))).mul
            (odd_pow_of_odd (by decide : Odd 53))).mul
            ((((odd_pow_of_odd hq1o).mul (odd_pow_of_odd hq2o)).mul (odd_pow_of_odd hq3o)).mul
              (odd_pow_of_odd hq4o))
        have hE_cases : sigma 1 n - 2 * n = 6 ∨ (sigma 1 n - 2 * n = 2 ∨ sigma 1 n - 2 * n = 10) := by
          rcases h4_sig with ⟨a, ha⟩
          rcases hn_odd with ⟨k, hk⟩
          dsimp [C0] at hE_big
          omega
        rcases hE_cases with hE6 | hE_bad
        · -- E = 6 covered by {1, 5}
          apply hweird.2
          apply pp_of_sum hweird.1
          refine ⟨{1, 5}, ?_, by rw [hE6]; decide⟩
          intro d hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          have hK_all_pos : 0 < K_all := by dsimp [K_all]; positivity
          have hn_gt5 : 5 < n := by
            rw [hn_B0K]; dsimp [B0]
            have : 830775 * 1 ≤ 830775 * K_all := Nat.mul_le_mul_left _ hK_all_pos
            omega
          rcases hd with rfl | rfl
          · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by omega⟩
          · refine Nat.mem_properDivisors.mpr ⟨?_, hn_gt5⟩
            rw [hn_B0K]; dsimp [B0]; exact ⟨166155 * K_all, by ring⟩
        · -- Both E = 2 and E = 10 are handled via slots_ok + special_ok
          clear hcov_s1 hcov_s2 hcov_s3 hcov_s4 hcov1 hcov2 hcov3 hcov4
            hq1_step hq2_step hq3_step hq4_step hnd_ms4 hE_upper hE_big h4_sig hn_odd hweird
          set S_slot := sigma 1 (3 ^ 1) * sigma 1 (5 ^ e5) * sigma 1 (11 ^ e11) *
            sigma 1 (19 ^ e19) * sigma 1 (53 ^ ep5)
          have hS_slot_eq : S_slot = 4 * powerSum 5 e5 * powerSum 11 e11 * powerSum 19 e19 * powerSum 53 ep5 := by
            dsimp only [S_slot]
            rw [sigma_3_1, powerSum_eq_sigma (by decide), powerSum_eq_sigma (by decide),
              powerSum_eq_sigma (by decide), powerSum_eq_sigma (by decide)]
          have hms4_le_b : m_s4 ≤ 58409703533956 := by
            have htail_ge : 17120443 ≤ q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by
              calc 17120443 = 59 * 61 * 67 * 71 := by norm_num
                _ ≤ q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 :=
                  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_trans hq1_min hq1_le_pow)
                    (le_trans hq2_min hq2_le_pow)) (le_trans hq3_min hq3_le_pow))
                    (le_trans hq4_min hq4_le_pow)
            have hprod_le : m_s4 * 17120443 ≤ limit := by
              calc m_s4 * 17120443 ≤ m_s4 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) :=
                    Nat.mul_le_mul_left m_s4 htail_ge
                _ = n := by rw [hm4_eq]; dsimp [m4, m3, m2, m1]; ring
                _ ≤ limit := hn_le_lim
            dsimp [limit] at hprod_le
            omega
          have hleaf : checkSlotLeaf m_s4 S_slot = true := by
            have hs1 := scanPowers_sound (by omega : 0 < 5) he5 (e := e5)
              (by
                have h1 : 3 * 5 ^ e5 * (11 * 19 * 53) ≤ m_s4 := by
                  rw [hms4_eq, pow_one]
                  have h11' : 11 ≤ 11 ^ e11 := Nat.le_self_pow (by omega) 11
                  have h19' : 19 ≤ 19 ^ e19 := Nat.le_self_pow (by omega) 19
                  have hp5' : 53 ≤ 53 ^ ep5 := Nat.le_self_pow (by omega) 53
                  calc 3 * 5 ^ e5 * (11 * 19 * 53)
                      = 3 * 5 ^ e5 * 11 * 19 * 53 := by ring
                    _ ≤ 3 * 5 ^ e5 * 11 ^ e11 * 19 ^ e19 * 53 ^ ep5 :=
                      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h11') h19') hp5'
                omega)
              slots_ok
            have hs2 := scanPowers_sound (by omega : 0 < 11) he11 (e := e11)
              (by
                have h1 : 3 * 5 ^ e5 * 11 ^ e11 * (19 * 53) ≤ m_s4 := by
                  rw [hms4_eq, pow_one]
                  have h19' : 19 ≤ 19 ^ e19 := Nat.le_self_pow (by omega) 19
                  have hp5' : 53 ≤ 53 ^ ep5 := Nat.le_self_pow (by omega) 53
                  calc 3 * 5 ^ e5 * 11 ^ e11 * (19 * 53)
                      = 3 * 5 ^ e5 * 11 ^ e11 * 19 * 53 := by ring
                    _ ≤ 3 * 5 ^ e5 * 11 ^ e11 * 19 ^ e19 * 53 ^ ep5 :=
                      Nat.mul_le_mul (Nat.mul_le_mul_left _ h19') hp5'
                omega)
              hs1
            have hs3 := scanPowers_sound (by omega : 0 < 19) he19 (e := e19)
              (by
                have h1 : 3 * 5 ^ e5 * 11 ^ e11 * 19 ^ e19 * 53 ≤ m_s4 := by
                  rw [hms4_eq, pow_one]
                  exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) 53)
                omega)
              hs2
            have hs4 := scanPowers_sound (by omega : 0 < 53) hep5 (e := ep5)
              (by rwa [hms4_eq, pow_one] at hms4_le_b) hs3
            rw [hms4_eq, pow_one, hS_slot_eq]
            exact hs4
          have hS_slot_dvd : S_slot ∣ sigma 1 n := by
            rw [hsig_eq]; exact dvd_mul_right S_slot _
          have h3_n : 3 ∣ n := by rw [hn_B0K]; dsimp [B0]; exact ⟨276925 * K_all, by ring⟩
          have h25_n : 25 ∣ n := by rw [hn_B0K]; dsimp [B0]; exact ⟨33231 * K_all, by ring⟩
          have h11_n : 11 ∣ n := by rw [hn_B0K]; dsimp [B0]; exact ⟨75525 * K_all, by ring⟩
          have h19_n : 19 ∣ n := by rw [hn_B0K]; dsimp [B0]; exact ⟨43725 * K_all, by ring⟩
          have hp5_n : 53 ∣ n := by rw [hn_B0K]; dsimp [B0]; exact ⟨15675 * K_all, by ring⟩
          have hms4_def : S_slot < 2 * m_s4 := by
            have hms4_dvd : m_s4 ∣ n := by
              rw [hm4_eq]; dsimp [m4, m3, m2, m1]
              exact ⟨q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4, by ring⟩
            have htail_gt1 : 1 < q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by
              have h1 : 1 < q1 ^ f1 := lt_of_lt_of_le (by omega) (le_trans hq1_min hq1_le_pow)
              have h2 : 0 < q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by positivity
              calc 1 < q1 ^ f1 := h1
                _ ≤ q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.le_mul_of_pos_right _ h2
                _ = q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
            have hms4_lt : m_s4 < n := by
              have : n = m_s4 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
                rw [hm4_eq]; dsimp [m4, m3, m2, m1]; ring
              rw [this]; exact lt_mul_of_one_lt_right hm_s4_pos htail_gt1
            have hsig_ms4 : sigma 1 m_s4 = S_slot := by
              let xs' : List (ℕ × ℕ) := [(3, 1), (5, e5), (11, e11), (19, e19), (53, ep5)]
              let ys' : List (ℕ × ℕ) := [(q1, f1), (q2, f2), (q3, f3), (q4, f4)]
              have hxs_primes : ∀ x ∈ xs', x.1.Prime := fun x hx => hprimes x (List.mem_append_left ys' hx)
              have hxs_pw : xs'.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_append.mp hpw).1
              have h1 := sigma_list xs' hxs_primes hxs_pw
              simp only [xs', List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h1
              have hprod_ms4 : 3 ^ 1 * (5 ^ e5 * (11 ^ e11 * (19 ^ e19 * 53 ^ ep5))) = m_s4 := by
                rw [hms4_eq]; ring
              rw [hprod_ms4] at h1
              rw [h1]; dsimp [S_slot]; ring
            have hdef := deficient_sigma_lt (hprim m_s4 (Nat.mem_properDivisors.mpr ⟨hms4_dvd, hms4_lt⟩))
            rwa [hsig_ms4] at hdef
          simp only [checkSlotLeaf, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hleaf
          have hspec_eq : m_s4 = mSpec ∧ S_slot = SSpec := by
            rcases hleaf with (((((h | h) | h) | h) | h) | h) | h
            · exact absurd h (not_le_of_gt hms4_def)
            · exact absurd (dvd_excess h3_n (dvd_trans (Nat.dvd_of_mod_eq_zero h) hS_slot_dvd) habund.le)
                (fun hd => not_dvd_bad hE_bad hd (Or.inl rfl))
            · exact absurd (dvd_excess h25_n (dvd_trans (Nat.dvd_of_mod_eq_zero h) hS_slot_dvd) habund.le)
                (fun hd => not_dvd_bad hE_bad hd (Or.inr (by decide)))
            · exact absurd (dvd_excess h11_n (dvd_trans (Nat.dvd_of_mod_eq_zero h) hS_slot_dvd) habund.le)
                (fun hd => not_dvd_bad hE_bad hd (Or.inr (by decide)))
            · exact absurd (dvd_excess h19_n (dvd_trans (Nat.dvd_of_mod_eq_zero h) hS_slot_dvd) habund.le)
                (fun hd => not_dvd_bad hE_bad hd (Or.inr (by decide)))
            · exact absurd (dvd_excess hp5_n (dvd_trans (Nat.dvd_of_mod_eq_zero h) hS_slot_dvd) habund.le)
                (fun hd => not_dvd_bad hE_bad hd (Or.inr (by decide)))
            · exact h
          clear hleaf
          rcases hspec_eq with ⟨hm_sp, hS_sp⟩
          have h5_Sspec : 5 ∣ SSpec := by dsimp [SSpec]; decide
          have h5_n : 5 ∣ n := dvd_trans (by decide : 5 ∣ 25) h25_n
          have h5_E : 5 ∣ sigma 1 n - 2 * n :=
            dvd_excess h5_n (dvd_trans (by rwa [← hS_sp] at h5_Sspec) hS_slot_dvd) habund.le
          have hE_eq10 : sigma 1 n - 2 * n = 10 := eq_ten_of_bad_dvd5 hE_bad h5_E
          clear hE_bad h11_n h19_n hp5_n hms4_def h5_Sspec h5_n h5_E
          have hbase_le : mSpec * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) ≤ limit := by
            rw [← hm_sp]
            calc m_s4 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4)
                = n := by rw [hm4_eq]; dsimp [m4, m3, m2, m1]; ring
              _ ≤ limit := hn_le_lim
          have hf_one := special_exps_eq_one hf1 hf2 hf3 hf4 hq1_min hq2_min hq3_min hq4_min
            hq1_le_pow hq2_le_pow hq3_le_pow hq4_le_pow hbase_le
          rcases hf_one with ⟨hf1_1, hf2_1, hf3_1, hf4_1⟩
          have hn_sp : n = mSpec * q1 * q2 * q3 * q4 := by
            rw [hm4_eq]; dsimp [m4, m3, m2, m1]
            rw [hm_sp, hf1_1, hf2_1, hf3_1, hf4_1, pow_one, pow_one, pow_one, pow_one]
          have hsig_sp : sigma 1 n = SSpec * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
            rw [hsig_eq]
            have h1 : sigma 1 (q1 ^ f1) = q1 + 1 := by
              rw [hf1_1, powerSum_eq_sigma hq1p]; simp [powerSum]
            have h2 : sigma 1 (q2 ^ f2) = q2 + 1 := by
              rw [hf2_1, powerSum_eq_sigma hq2p]; simp [powerSum]
            have h3 : sigma 1 (q3 ^ f3) = q3 + 1 := by
              rw [hf3_1, powerSum_eq_sigma hq3p]; simp [powerSum]
            have h4 : sigma 1 (q4 ^ f4) = q4 + 1 := by
              rw [hf4_1, powerSum_eq_sigma hq4p]; simp [powerSum]
            rw [hS_sp, h1, h2, h3, h4]; ring
          have hS3_def : SSpec * (q1 + 1) * (q2 + 1) * (q3 + 1) < 2 * (mSpec * q1 * q2 * q3) := by
            have hm3_dvd : mSpec * q1 * q2 * q3 ∣ n := by rw [hn_sp]; exact dvd_mul_right _ q4
            have hm3_lt : mSpec * q1 * q2 * q3 < n := by
              rw [hn_sp]
              exact lt_mul_of_one_lt_right
                (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by dsimp [mSpec]; decide) hq1p.pos) hq2p.pos) hq3p.pos)
                hq4p.one_lt
            have hsig_m3 : sigma 1 (mSpec * q1 * q2 * q3) = SSpec * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
              let xs' : List (ℕ × ℕ) := [(3, 1), (5, e5), (11, e11), (19, e19), (53, ep5)]
              let ys' : List (ℕ × ℕ) := [(q1, f1), (q2, f2), (q3, f3), (q4, f4)]
              have hpref_primes : ∀ x ∈ xs' ++ [(q1, 1), (q2, 1), (q3, 1)], x.1.Prime := by
                intro x hx
                have : x ∈ xs' ++ ys' := by
                  simp only [ys', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
                  rcases hx with hx | rfl | rfl | rfl
                  · exact Or.inl hx
                  · exact Or.inr (Or.inl (by rw [hf1_1]))
                  · exact Or.inr (Or.inr (Or.inl (by rw [hf2_1])))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hf3_1]))))
                exact hprimes x this
              have hq12_lt : q1 < q2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hq2_lo
              have hq23_lt : q2 < q3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hq3_lo
              have hpref_pw : (xs' ++ [(q1, 1), (q2, 1), (q3, 1)]).Pairwise (fun (x y : ℕ × ℕ) => x.1 < y.1) := by
                have hpw1 := List.pairwise_append.mp hpw
                rw [List.pairwise_append]
                refine ⟨hpw1.1, ?_, ?_⟩
                · simp [hq12_lt, lt_trans hq12_lt hq23_lt, hq23_lt]
                · intro a ha b hb
                  have hb' : b ∈ ys' := by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
                    rcases hb with rfl | rfl | rfl
                    · simp [ys', hf1_1]
                    · simp [ys', hf2_1]
                    · simp [ys', hf3_1]
                  exact hpw1.2.2 a ha b hb'
              have h1 := sigma_list _ hpref_primes hpref_pw
              simp only [xs', List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                List.prod_cons, List.prod_nil, mul_one] at h1
              have hprod3 : 3 ^ 1 * (5 ^ e5 * (11 ^ e11 * (19 ^ e19 * (53 ^ ep5 *
                  (q1 ^ 1 * (q2 ^ 1 * q3 ^ 1)))))) = mSpec * q1 * q2 * q3 := by
                have : 3 ^ 1 * 5 ^ e5 * 11 ^ e11 * 19 ^ e19 * 53 ^ ep5 = mSpec := by
                  rw [← hms4_eq, hm_sp]
                rw [← this]; ring
              rw [hprod3] at h1
              rw [h1]
              have hq1s : sigma 1 (q1 ^ 1) = q1 + 1 := by rw [powerSum_eq_sigma hq1p]; simp [powerSum]
              have hq2s : sigma 1 (q2 ^ 1) = q2 + 1 := by rw [powerSum_eq_sigma hq2p]; simp [powerSum]
              have hq3s : sigma 1 (q3 ^ 1) = q3 + 1 := by rw [powerSum_eq_sigma hq3p]; simp [powerSum]
              rw [← hS_sp]; dsimp only [S_slot]; rw [hq1s, hq2s, hq3s]; ring
            have hdef := deficient_sigma_lt (hprim _ (Nat.mem_properDivisors.mpr ⟨hm3_dvd, hm3_lt⟩))
            rwa [hsig_m3] at hdef
          exact special_case_contra hq1p hq2p hq3p hq4p hq1o hq2o hq3o hq4o
            hq1_min hq2_lo hq3_lo hq4_lo hn_sp hsig_sp hn_le_lim habund hE_eq10 h3_n h25_n hS3_def
    · simp at hlen
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa

end OMA.Erdos470S15T2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 :=
  OMA.Erdos470S15T2.solve
