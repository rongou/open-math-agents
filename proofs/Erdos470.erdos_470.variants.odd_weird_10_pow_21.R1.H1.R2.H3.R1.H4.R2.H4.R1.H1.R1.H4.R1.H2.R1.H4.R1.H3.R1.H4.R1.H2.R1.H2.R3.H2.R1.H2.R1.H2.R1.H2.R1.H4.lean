import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Eloitor
-- Fang's excess criterion, specialized to 3^5, 5^a, 37^b, 43^c and five larger primes.
-- Divisor subset sums cover every possible excess except 2 and 22.
-- For those two gaps we check a finite tree of factorizations in the kernel.

namespace Weird470

open Finset ArithmeticFunction

-- The interval lemmas below are from OddWeird10No11 in the repository.
-- They express the subset-sum criterion of Fang, arXiv:2207.12906.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H2.R1.H2.R1.H3.lean#L463-L527
def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · have hxlo : a ≤ x - v := by omega
    have hxhi : x - v ≤ b := by omega
    obtain ⟨t, ht, hs⟩ := hcover (x - v) hxlo hxhi
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

lemma testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [Finset.sum_insert hnot, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := (1 <<< (b + 1 - a)) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

lemma cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H2.R1.H2.R1.H3.lean#L824-L825
def GapUpTo (n G : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ G + ∑ x ∈ n.properDivisors.filter (· < d), x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H2.R1.H2.R1.H3.lean#L873-L1102
lemma cover_of_fresh_finset_steps {D E : Finset ℕ} {C : ℕ}
    (hcover : Covered D C ((∑ x ∈ D, x) - C))
    (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases hE : E = ∅
    · subst hE
      simpa using hcover
    · obtain ⟨d, hdE, hmax⟩ := Finset.exists_max_image E id (Finset.nonempty_iff_ne_empty.mpr hE)
      let E' := E.erase d
      have hsub : E' ⊂ E := Finset.erase_ssubset hdE
      have hdis' : Disjoint D E' := hdis.mono_right (Finset.erase_subset d E)
      have hfilter_eq : ∀ y ∈ E', E'.filter (· < y) = E.filter (· < y) := by
        intro y hy
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, E']
        constructor
        · rintro ⟨⟨_, hz⟩, hzy⟩; exact ⟨hz, hzy⟩
        · rintro ⟨hz, hzy⟩
          have hzd : z ≠ d := by
            have hyE : y ∈ E := Finset.mem_of_mem_erase hy
            have := hmax y hyE
            simp at this
            omega
          exact ⟨⟨hzd, hz⟩, hzy⟩
      have hstep' : ∀ y ∈ E', y + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ E'.filter (· < y), x) + 1 := by
        intro y hy
        rw [hfilter_eq y hy]
        exact hstep y (Finset.mem_of_mem_erase hy)
      have hcov' := ih E' hsub hdis' hstep'
      have hflt_d : E.filter (· < d) = E' := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, E']
        constructor
        · rintro ⟨hz, hzd⟩; exact ⟨Nat.ne_of_lt hzd, hz⟩
        · rintro ⟨hne, hz⟩
          have := hmax z hz
          simp at this
          exact ⟨hz, lt_of_le_of_ne this hne⟩
      have hsd := hstep d hdE
      rw [hflt_d] at hsd
      have hd_not : d ∉ D ∪ E' := by
        simp only [Finset.mem_union, Finset.mem_erase, not_or, E']
        exact ⟨Finset.disjoint_right.mp hdis hdE, fun h => h.1 rfl⟩
      have hsumE : ∑ x ∈ E, x = d + ∑ x ∈ E', x := by
        have := Finset.add_sum_erase E (fun x : ℕ => x) hdE
        change d + ∑ x ∈ E', x = ∑ x ∈ E, x at this
        omega
      have hstep_ins : C + d ≤ ((∑ x ∈ D, x) + ∑ x ∈ E', x) - C + 1 := by omega
      have hins := subsetSumIntervalInsert hd_not hcov' hstep_ins
      have hunion : insert d (D ∪ E') = D ∪ E := by
        rw [← Finset.union_insert, Finset.insert_erase hdE]
      rw [hunion] at hins
      rw [hsumE]
      have heq_end : ((∑ x ∈ D, x) + ∑ x ∈ E', x) - C + d =
          ((∑ x ∈ D, x) + (d + ∑ x ∈ E', x)) - C := by omega
      rwa [heq_end] at hins

lemma cover_raise_existing_prime {n q C G : ℕ}
    (hn : 0 < n) (hq : q.Prime) (hqn : q ∣ n)
    (hgap : GapUpTo n G)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hbound : q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1) :
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  let u := ordCompl[q] n
  have hu_pos : 0 < u := Nat.pos_of_ne_zero (Nat.ordCompl_pos q hn.ne').ne'
  have hqu : ¬ q ∣ u := Nat.not_dvd_ordCompl hq hn.ne'
  have ha_pos : 0 < n.factorization q := Nat.Prime.factorization_pos_of_dvd hq hn.ne' hqn
  have hnq_eq : u * q ^ n.factorization q = n := by
    rw [mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self n q
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors :=
    (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ n.factorization q := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha_pos
    have hult : u < n := by
      rw [← hnq_eq]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu_pos
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (hnq_eq ▸ dvd_mul_right u _), (Nat.le_of_dvd hu_pos hdu).trans_lt hult⟩
  have hstep : ∀ d ∈ E, d + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ E.filter (· < d), x) + 1 := by
    intro d hd
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr
            ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    rw [← hIsum] at hgw
    change q * G + 2 * C ≤ (∑ x ∈ u.divisors, x) + 1 at hbound
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf

lemma cover_mul_fresh_prime {n q C G : ℕ}
    (hn : 0 < n) (hq : q.Prime) (hqn : ¬ q ∣ n)
    (hgap : GapUpTo n G)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hbound1 : q * G + 2 * C ≤ (∑ d ∈ n.properDivisors, d) + 1)
    (hbound2 : n + 2 * C ≤ (q + 1) * (∑ d ∈ n.properDivisors, d) + 1) :
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  let D := n.properDivisors
  let M := D.image (q * ·)
  have hDisDM : Disjoint D M := by
    apply Finset.disjoint_left.mpr
    intro x hx hxM
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxM
    exact hqn ((dvd_mul_right q y).trans (Nat.mem_properDivisors.mp hx).1)
  have hstepM : ∀ d ∈ M, d + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ M.filter (· < d), x) + 1 := by
    intro d hd
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
    have hfilt : (D.filter (· < w)).image (q * ·) ⊆ M.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨y, hyD, rfl⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hfilt
    rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum] at hle
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    change q * G + 2 * C ≤ (∑ x ∈ D, x) + 1 at hbound1
    change q * w ≤ q * G + q * ∑ x ∈ D.filter (· < w), x at hgw
    omega
  have hcov1 := cover_of_fresh_finset_steps hcover hDisDM hstepM
  have hsumM : ∑ x ∈ M, x = q * ∑ x ∈ D, x := by
    unfold M
    rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
  rw [hsumM] at hcov1
  have hn_not : n ∉ D ∪ M := by
    simp only [Finset.mem_union, not_or]
    refine ⟨fun h => lt_irrefl n (Nat.mem_properDivisors.mp h).2, fun h => ?_⟩
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h
    exact hqn ⟨y, hy.symm⟩
  have hstep_n : C + n ≤ ((∑ x ∈ D, x) + q * ∑ x ∈ D, x) - C + 1 := by
    change n + 2 * C ≤ (q + 1) * (∑ x ∈ D, x) + 1 at hbound2
    have : (q + 1) * (∑ x ∈ D, x) = (∑ x ∈ D, x) + q * ∑ x ∈ D, x := by ring
    omega
  have hcov2 := subsetSumIntervalInsert hn_not hcov1 hstep_n
  have hunion : insert n (D ∪ M) = (n * q).properDivisors := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Nat.mem_properDivisors, D, M]
    constructor
    · rintro (hx | ⟨hd, hlt⟩ | ⟨y, ⟨hy, hylt⟩, rfl⟩)
      · subst x; exact ⟨dvd_mul_right n q, by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hn⟩
      · exact ⟨hd.trans (dvd_mul_right n q), hlt.trans (by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hn)⟩
      · exact ⟨mul_comm n q ▸ mul_dvd_mul_left q hy, mul_comm n q ▸ Nat.mul_lt_mul_of_pos_left hylt hq.pos⟩
    · rintro ⟨hdvd, hlt⟩
      by_cases hqx : q ∣ x
      · obtain ⟨y, rfl⟩ := hqx
        refine Or.inr (Or.inr ⟨y, ⟨?_, ?_⟩, rfl⟩)
        · exact (Nat.mul_dvd_mul_iff_left hq.pos).mp (mul_comm n q ▸ hdvd)
        · exact (Nat.mul_lt_mul_left hq.pos).mp (mul_comm n q ▸ hlt)
      · have hcop := (hq.coprime_iff_not_dvd.mpr hqx).symm
        have hxn : x ∣ n := hcop.dvd_of_dvd_mul_right hdvd
        rcases eq_or_lt_of_le (Nat.le_of_dvd hn hxn) with hx | hxlt
        · exact Or.inl hx
        · exact Or.inr (Or.inl ⟨hxn, hxlt⟩)
  have hsum_eq : ∑ d ∈ (n * q).properDivisors, d = (∑ x ∈ D, x) + q * ∑ x ∈ D, x + n := by
    rw [← hunion, Finset.sum_insert hn_not, Finset.sum_union hDisDM, hsumM]
    ring
  rw [hunion] at hcov2
  have heq_hi : ((∑ x ∈ D, x) + q * ∑ x ∈ D, x) - C + n =
      (∑ d ∈ (n * q).properDivisors, d) - C := by
    rw [hsum_eq]
    omega
  rwa [heq_hi] at hcov2

lemma properDivisors_sum_mul_prime_ge {a q : ℕ} (hq : q.Prime) :
    q * (∑ d ∈ a.properDivisors, d) ≤ ∑ d ∈ (a * q).properDivisors, d := by
  have himg : a.properDivisors.image (q * ·) ⊆ (a * q).properDivisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
    rw [mul_comm a q]
    exact Nat.mem_properDivisors.mpr
      ⟨mul_dvd_mul_left q hdvd, Nat.mul_lt_mul_of_pos_left hlt hq.pos⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) himg
  rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum] at hle
  exact hle

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H2.R1.H2.R1.H3.lean#L1225-L1239
lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = ∑ d ∈ n.divisors, d - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot : ∑ d ∈ n.divisors, d = ∑ d ∈ n.properDivisors, d + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  omega

def seed : List ℕ :=
  [1,3,5,9,15,25,27,45,75,81,135,225,243,405,675,1215,2025]

lemma seed_sub : seed.toFinset ⊆ (6075 : ℕ).properDivisors := by
  intro x hx
  rw [List.mem_toFinset] at hx
  exact Nat.mem_properDivisors.mpr
    ((show ∀ x ∈ seed, x ∣ 6075 ∧ x < 6075 by decide) x hx)

lemma seed_sum : ∑ d ∈ (6075 : ℕ).properDivisors, d = 5209 := by
  have h : sigma 1 6075 = 11284 := by
    rw [show 6075 = 3 ^ 5 * 5 ^ 2 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide),
      sigma_one_apply_prime_pow Nat.prime_three, sigma_one_apply_prime_pow (by decide)]
    decide
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  exact Nat.add_right_cancel (show (∑ d ∈ (6075 : ℕ).properDivisors, d) + 6075 = 5209 + 6075 from h)

def Rich (n : ℕ) : Prop :=
  6075 ∣ n ∧ 0 < n ∧ 3 * n ≤ 4 * (∑ d ∈ n.properDivisors, d) ∧
  Covered n.properDivisors 23 ((∑ d ∈ n.properDivisors, d) - 23)

lemma startRich : Rich 6075 := by
  refine ⟨dvd_refl _, by decide, by rw [seed_sum]; decide, ?_⟩
  rw [seed_sum]
  intro x hl hu
  obtain ⟨t, ht, h⟩ := cover_of_bitIntervalOk (ds := seed) (a := 23) (b := 5186)
    (by decide) (by decide) x hl hu
  exact ⟨t, ht.trans seed_sub, h⟩

lemma richGap {n : ℕ} (h : Rich n) : GapUpTo n 8 := by
  obtain ⟨hd, hn, hs, hc⟩ := h
  have hn' := Nat.le_of_dvd hn hd
  intro d hmem
  obtain ⟨hdn, hlt⟩ := Nat.mem_properDivisors.mp hmem
  have hhalf : 2 * d ≤ n := by
    obtain ⟨k, rfl⟩ := hdn
    have hk : 1 < k := by
      by_contra! hle
      exact hlt.not_ge (by simpa using Nat.mul_le_mul_left d hle)
    rw [mul_comm]
    exact Nat.mul_le_mul_left d hk
  by_cases hsmall : d ≤ 23
  · have step : ∀ l : List ℕ, (∀ a ∈ l, a ∣ 6075 ∧ a < d) →
        (∑ a ∈ l.toFinset, a) ≤ ∑ a ∈ n.properDivisors.filter (· < d), a := by
      intro l H
      apply Finset.sum_le_sum_of_subset
      intro a ha
      obtain ⟨ha', ha''⟩ := H a (List.mem_toFinset.mp ha)
      exact mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨ha'.trans hd, by omega⟩, ha''⟩
    by_cases h9 : d ≤ 9
    · by_cases h8 : d ≤ 8
      · omega
      have hh := step [1] (by simp; omega)
      change 1 ≤ _ at hh
      omega
    have hh := step [1,3,5,9] (by simp; omega)
    have hsum : (∑ a ∈ ([1,3,5,9] : List ℕ).toFinset, a) = 18 := by decide
    rw [hsum] at hh
    omega
  obtain ⟨t, ht, he⟩ := hc (d - 1) (by omega) (by omega)
  have sub : t ⊆ n.properDivisors.filter (· < d) := by
    intro x hx
    have hle : x ≤ ∑ y ∈ t, y := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
    exact mem_filter.mpr ⟨ht hx, by omega⟩
  have := sum_le_sum_of_subset (f := fun x : ℕ => x) sub
  omega

lemma richStep {n q : ℕ} (h : Rich n) (hp : q.Prime)
    (hq : q = 5 ∨ q = 37 ∨ q = 43 ∨ (115 ≤ q ∧ q ≤ 600000 ∧ 9665325 ∣ n)) :
    Rich (n * q) := by
  have hg := richGap h
  obtain ⟨hd, hn, hs, hc⟩ := h
  have hn' := Nat.le_of_dvd hn hd
  have hq5 : 5 ≤ q := by omega
  have hb : q * 8 + 46 ≤ (∑ d ∈ n.properDivisors, d) + 1 := by
    rcases hq with rfl | rfl | rfl | ⟨_, _, hbase⟩
    · omega
    · omega
    · omega
    · have := Nat.le_of_dvd hn hbase
      omega
  refine ⟨dvd_mul_of_dvd_left hd q, Nat.mul_pos hn hp.pos, ?_, ?_⟩
  · have h1 := properDivisors_sum_mul_prime_ge (a := n) hp
    have h2 := Nat.mul_le_mul_left q hs
    linarith
  by_cases hqn : q ∣ n
  · apply cover_raise_existing_prime hn hp hqn hg hc
    have he : ∃ t : ℕ, t ∣ n ∧ ¬ q ∣ t ∧ q * 8 + 46 ≤ t := by
      rcases hq with rfl | rfl | rfl | ⟨hlo, hhi, hm⟩
      · exact ⟨243, dvd_trans (by decide : 243 ∣ 6075) hd, by decide, by decide⟩
      · exact ⟨6075, hd, by decide, by decide⟩
      · exact ⟨6075, hd, by decide, by decide⟩
      · refine ⟨9665325, hm, ?_, by omega⟩
        rw [show 9665325 = 3 ^ 5 * 5 ^ 2 * 37 * 43 by decide]
        simp only [hp.dvd_mul, hp.prime.dvd_pow_iff_dvd (by decide : 5 ≠ 0),
          hp.prime.dvd_pow_iff_dvd (by decide : 2 ≠ 0)]
        rintro (((h|h)|h)|h) <;> have := Nat.le_of_dvd (by decide) h <;> omega
    obtain ⟨t, htn, hqt, ht⟩ := he
    have hmem : t ∈ (ordCompl[q] n).divisors :=
      Nat.mem_divisors.mpr ⟨Nat.dvd_ordCompl_of_dvd_not_dvd htn hqt,
        (Nat.ordCompl_pos q hn.ne').ne'⟩
    have hle : t ≤ ∑ d ∈ (ordCompl[q] n).divisors, d :=
      Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hmem
    omega
  apply cover_mul_fresh_prime hn hp hqn hg hc hb
  have := Nat.mul_le_mul_right (∑ d ∈ n.properDivisors, d) (show 6 ≤ q + 1 by omega)
  omega

lemma richBase : Rich 9665325 :=
  richStep (q := 43) (richStep (q := 37) startRich (by decide) (by simp))
    (by decide) (by simp)

lemma richAll (m : ℕ) (hm : 0 < m)
    (hb : ∀ q : ℕ, q.Prime → q ∣ m → q = 5 ∨ q = 37 ∨ q = 43 ∨ (115 ≤ q ∧ q ≤ 600000)) :
    Rich (9665325 * m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m = 1
    · simpa [h1] using richBase
    let q := m.minFac
    have hp : q.Prime := Nat.minFac_prime h1
    have hd : q ∣ m := Nat.minFac_dvd m
    obtain ⟨k, hk⟩ := hd
    have hk0 : 0 < k := Nat.pos_of_ne_zero (by intro h; simp [h] at hk; omega)
    have hkm : k < m := by
      rw [hk]
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hk0
    have hr := ih k hkm hk0 (fun p hpd hpk => hb p hpd (hk ▸ dvd_mul_of_dvd_right hpk q))
    have hq := hb q hp ⟨k, hk⟩
    rw [hk, mul_comm q, ← mul_assoc]
    apply richStep hr hp
    exact hq.imp_right fun h => h.imp_right fun h => h.imp_right fun h =>
      ⟨h.1, h.2, dvd_mul_right _ _⟩

lemma richExcess {n s : ℕ} (hr : Rich n) (hw : n.Weird)
    (hs : s = ∑ d ∈ n.divisors, d) (he : 2 ∣ s) :
    s = 2 * n + 2 ∨ s = 2 * n + 22 := by
  have ha := Nat.abundant_iff_sum_divisors.mp hw.1
  obtain ⟨hd, hn, _, hc⟩ := hr
  have hl := Nat.le_of_dvd hn hd
  have hsum : s = (∑ d ∈ n.properDivisors, d) + n :=
    hs.trans Nat.sum_divisors_eq_sum_properDivisors_add_self
  by_contra hbad
  apply hw.2
  by_cases hbig : 23 ≤ s - 2 * n
  · obtain ⟨t, ht, h⟩ := hc (s - 2 * n) hbig (by omega)
    exact pseudoperfect_of_excess_subset hw.1 ht (by rw [← hs]; exact h)
  have hbit : (subsetBits seed).testBit (s - 2 * n) = true := by
    have hcases : ∀ a : Fin 23, a.val % 2 = 0 → a.val ≠ 2 → a.val ≠ 22 →
        (subsetBits seed).testBit a.val = true := by decide
    exact hcases ⟨s - 2 * n, by omega⟩ (by simp; omega) (by simp; omega) (by simp; omega)
  obtain ⟨t, ht, hh⟩ := testBit_subsetBits (ds := seed) (by decide) hbit
  apply pseudoperfect_of_excess_subset hw.1 (t := t) _ (by rw [← hs]; exact hh)
  intro x hx
  obtain ⟨hx', hlt⟩ := Nat.mem_properDivisors.mp (seed_sub (ht hx))
  exact Nat.mem_properDivisors.mpr ⟨hx'.trans hd, hlt.trans_le hl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean#L20-L181
open Finset

abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

def limit : Nat := 1000000000000000000000

-- A single gcd with 100! sieves the possible non-final primes.
def fac100 : Nat := 93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000000000

def pool : List Nat :=
  (List.range' 115 8200).filter fun p => p.gcd fac100 == 1

def viable (n s : Nat) : Bool :=
  s < 2 * n && s % 3 != 0 && s % 5 != 0

def lastOK (n s : Nat) : Bool :=
  let d := 2 * n - s
  let p := s / d + 1
  let a := s * (p + 1)
  let b := d * p ^ 2
  (s - 2) % d != 0 && (s - 22) % d != 0 && a != b + 2 && a != b + 22

-- At prime p the remaining k powers contribute at least p^k to the number
-- and at most (p/(p-1))^k to its abundancy index. Both bounds improve as p grows.
def scan (k n s : Nat) (next : Nat → Nat → List Nat → Bool) : List Nat → Bool
  | [] => true
  | p :: ps =>
    if n * p ^ k ≥ limit || s * p ^ k ≤ 2 * n * (p - 1) ^ k then true
    else
      let m := n * p
      let t := s * (p + 1)
      let u := s * (p ^ 2 + p + 1)
      (!viable m t || next m t ps) &&
      (n * p ^ (k+1) ≥ limit || !viable (m*p) u || next (m*p) u ps) &&
      scan k n s next ps

def search : Nat → Nat → Nat → List Nat → Bool
  | 0, n, s, _ => lastOK n s
  | k+1, n, s, ps => scan (k+2) n s (search k) ps

def box (n s : Nat) : Bool :=
  n * 115 ^ 5 ≥ limit || !viable n s || search 4 n s pool

def testExponents (a b c : ℕ) : Bool :=
  box (243 * 5^a * 37^b * 43^c)
    (364 * powerSum 5 a * powerSum 37 b * powerSum 43 c)

def testFirst (a : ℕ) : Bool :=
  (List.range' 1 3).all fun b => (List.range' 1 3).all fun c => testExponents a b c

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
lemma verified : (List.range' 2 6).all testFirst = true := by decide +kernel

-- x is the product of the remaining prime powers and y its divisor sum.
inductive Tail : ℕ → ℕ → ℕ → ℕ → Prop where
  | nil {lo : ℕ} : Tail 0 lo 1 1
  | cons {k lo p e x y : ℕ} (hlo : lo ≤ p) (hp : p.Prime) (he : 0 < e)
      (rest : Tail k (p+2) x y) :
      Tail (k+1) lo (p^e*x) (powerSum p e*y)

lemma tailOfList {ys : Coordinates} {lo : ℕ}
    (h : ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) lo) :
    Tail ys.length lo (number ys) (divisorSum ys) := by
  induction ys generalizing lo with
  | nil => exact .nil
  | cons a ys ih =>
    obtain ⟨hl, _, hp, _, he, ht⟩ := h
    exact .cons hl hp he (ih ht)

lemma Tail.weaken {k lo x y t : ℕ} (h : Tail k lo x y) (ht : t ≤ lo) : Tail k t x y := by
  cases h with
  | nil => exact .nil
  | cons hl hp he rest => exact .cons (ht.trans hl) hp he rest

lemma Tail.lower {k lo x y : ℕ} (h : Tail k lo x y) : lo ^ k ≤ x := by
  induction h with
  | nil => exact le_rfl
  | @cons k lo p e x y hl hp he rest ih =>
    rw [pow_succ']
    exact Nat.mul_le_mul (hl.trans (Nat.le_self_pow he.ne' _))
      ((Nat.pow_le_pow_left (by omega : lo ≤ p+2) k).trans ih)

lemma Tail.largePrime {k lo x y q : ℕ} (h : Tail (k+1) lo x y)
    (hq : q.Prime) (hd : q ∣ x) : lo ≤ q ∧ q * lo^k ≤ x := by
  induction k generalizing lo x y with
  | zero =>
    cases h with
    | @cons _ _ p e a b hl hp he rest =>
      cases rest
      rw [mul_one] at hd
      have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
      subst q
      simp only [pow_zero, mul_one]
      exact ⟨hl, Nat.le_self_pow he.ne' _⟩
  | succ k ih =>
    cases h with
    | @cons _ _ p e a b hl hp he rest =>
      have hpe := Nat.le_self_pow he.ne' p
      rcases hq.dvd_mul.mp hd with h1 | h2
      · have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h1)
        subst q
        exact ⟨hl, Nat.mul_le_mul hpe (rest.weaken (by omega : lo ≤ p+2)).lower⟩
      obtain ⟨hqlo, hsize⟩ := ih (rest.weaken (by omega : lo ≤ p+2)) h2
      refine ⟨hqlo, ?_⟩
      rw [pow_succ, ← mul_assoc, mul_comm _ lo]
      exact Nat.mul_le_mul (hl.trans hpe) hsize

lemma powerSum_gt {p e : ℕ} (he : 0 < e) : p ^ e < powerSum p e := by
  have ha : ∀ i, 0 < powerSum p i := by
    intro i
    induction i with
    | zero => exact Nat.zero_lt_one
    | succ i ih => rw [powerSum]; omega
  cases e with
  | zero => omega
  | succ i => rw [powerSum]; have := ha i; omega

lemma Tail.sum_ge {k lo x y : ℕ} (h : Tail k lo x y) : x ≤ y := by
  induction h with
  | nil => exact le_rfl
  | cons _ _ he _ ih => exact Nat.mul_le_mul (powerSum_gt he).le ih

lemma powerSum_ratio {p e b : ℕ} (hb : 1 < b) (hp : b ≤ p) :
    powerSum p e * (b-1) ≤ p^e * b := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih =>
    rw [powerSum, Nat.add_mul]
    have hn : p ^ e * b ≤ p ^ (e+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_left _ hp
    have hh := Nat.mul_succ (p^(e+1)) (b-1)
    rw [show (b-1).succ = b by omega] at hh
    omega

lemma Tail.ratio {k lo x y : ℕ} (h : Tail k lo x y) (b : ℕ) (hb : 1 < b) (hl : b ≤ lo) :
    y * (b-1)^k ≤ x * b^k := by
  induction h with
  | nil => simp
  | @cons k lo p e x y hp _ _ rest ih =>
    have h1 := powerSum_ratio (e := e) hb (hl.trans hp)
    have h2 := ih (by omega)
    rw [pow_succ', pow_succ' b, mul_mul_mul_comm, mul_mul_mul_comm (p^e)]
    exact Nat.mul_le_mul h1 h2

-- The invariant retains both the product budget and the exact excess.
structure State (k lo n s x y E : ℕ) : Prop where
  tail : Tail k lo x y
  first : 115 ≤ lo
  size : 9665325 ≤ n
  budget : 9665325 * 115^5 ≤ n * 115^k
  multiple : 15 ∣ n
  bound : n * x < limit
  excess : E = 2 ∨ E = 22
  eqn : s * y = 2 * (n*x) + E

variable {k lo n s x y E p e : ℕ}

lemma State.valid (h : State (k+1) lo n s x y E) : viable n s = true := by
  have he := h.excess
  have hn := h.size
  have hm := h.multiple
  have heq := h.eqn
  have hns : s < 2 * n := by
    have hxy : x < y := by
      cases h.tail with
      | @cons _ _ p e a b hl hp hpos rest =>
        have ha : 0 < a := lt_of_lt_of_le (by positivity) rest.lower
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (powerSum_gt hpos) ha)
          (Nat.mul_le_mul_left _ rest.sum_ge)
    by_contra! hle
    have hh := Nat.mul_le_mul hle (show x+1 ≤ y from hxy)
    rw [mul_add, mul_one, mul_assoc] at hh
    omega
  have hmn : 15 ∣ n*x := dvd_mul_of_dvd_left hm x
  have h3 : s % 3 ≠ 0 := by
    intro ht
    have : 3 ∣ s*y := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero ht) y
    omega
  have h5 : s % 5 ≠ 0 := by
    intro ht
    have : 5 ∣ s*y := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero ht) y
    omega
  simp [viable, hns, h3, h5]

lemma State.sizeBound (h : State (k+1) lo n s (p^e*x) (powerSum p e*y) E)
    (ht : Tail k (p+2) x y) (_hl : lo ≤ p) :
    n * p^(k+e) < limit := by
  apply lt_of_le_of_lt _ h.bound
  rw [Nat.add_comm k, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (ht.weaken (by omega : p ≤ p+2)).lower)

lemma State.expBound (h : State (k+1) lo n s (p^e*x) (powerSum p e*y) E)
    (ht : Tail k (p+2) x y) (hl : lo ≤ p) : e ≤ 2 := by
  have hf := h.first
  have hu := h.sizeBound ht hl
  have hb := h.budget
  by_contra! h3
  have hpow : 115^(k+1) * 115^2 ≤ p^(k+e) := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 115) (by omega : k+1+2 ≤ k+e)).trans
      (Nat.pow_le_pow_left (by omega) _)
  have hc := (Nat.mul_le_mul_right (115^2) hb)
  rw [mul_assoc n] at hc
  have hf' := (hc.trans (Nat.mul_le_mul_left n hpow)).trans_lt hu
  exact (by decide : ¬ 9665325 * 115^5 * 115^2 < limit) hf'

lemma State.primeBound (h : State (k+2) lo n s (p^e*x) (powerSum p e*y) E)
    (ht : Tail (k+1) (p+2) x y) (hl : lo ≤ p) (he : 0 < e) : p < 8315 := by
  have hu := h.sizeBound ht hl
  have hb := h.budget
  by_contra! hbig
  have hprod : 115^k * 8315^2 ≤ p^(k+1+e) := by
    apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 115 ≤ p) k)
      (Nat.pow_le_pow_left hbig 2))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hm := (Nat.mul_le_mul_left n hprod).trans_lt hu
  rw [pow_add, ← mul_assoc] at hb
  rw [← mul_assoc] at hm
  unfold limit at hm
  omega

lemma State.advance (h : State (k+1) lo n s (p^e*x) (powerSum p e*y) E)
    (ht : Tail k (p+2) x y) (hl : lo ≤ p) (he : 0 < e) :
    State k (p+2) (n*p^e) (s*powerSum p e) x y E := by
  have hf := h.first
  have hp : 115 ≤ p^e := (hf.trans hl).trans (Nat.le_self_pow he.ne' p)
  refine ⟨ht, by omega, h.size.trans (Nat.le_mul_of_pos_right _ (by omega)), ?_,
    dvd_mul_of_dvd_left h.multiple _, ?_, h.excess, ?_⟩
  · rw [mul_assoc]
    apply h.budget.trans
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp)
  · rw [mul_assoc]; exact h.bound
  · rw [mul_assoc, mul_assoc n]; exact h.eqn

-- If the last power is p² and D is the deficiency of the prefix,
-- D p² = s(p+1) - E forces p = floor(s/D) + 1.
lemma forcedSquare {n s p E : ℕ} (hn : 9665325 ≤ n) (hp : 1 < p)
    (hs : s < 2*n) (he : E ≤ 22) (h : s * (p^2+p+1) = 2*(n*p^2)+E) :
    let d := 2*n-s
    s / d + 1 = p ∧ s * (p+1) = d * p^2 + E := by
  let d := 2*n-s
  have hd : d + s = 2*n := Nat.sub_add_cancel hs.le
  have heq : s * (p+1) = d * p^2 + E := by
    linarith only [h, congrArg (· * p^2) hd]
  have hu : s < d*p := by
    by_contra! hle
    have hl := (Nat.le_mul_of_pos_right d (by omega : 0 < p)).trans hle
    have hn' : n ≤ s := by omega
    linarith only [heq, Nat.mul_le_mul_right p hle, hn', hn, he]
  have hl : (p-1)*d ≤ s := by
    apply le_of_mul_le_mul_right _ (by omega : 0 < p)
    have hpp : p-1+1 = p := by omega
    linarith only [heq, hu, congrArg (fun z => z*d*p) hpp, Nat.zero_le E]
  have heq' : s / d = p-1 := by
    apply Nat.div_eq_of_lt_le
    · exact hl
    · rw [Nat.sub_add_cancel hp.le, mul_comm]; exact hu
  exact ⟨by change s / d + 1 = p; omega, heq⟩

lemma lastSound {lo n s x y E : ℕ} (h : State 1 lo n s x y E)
    (hok : lastOK n s = true) : False := by
  have hv := h.valid
  simp only [viable, Bool.and_eq_true, decide_eq_true_eq] at hv
  have hs : s < 2*n := hv.1.1
  have hn := h.size
  have he := h.excess
  have heq := h.eqn
  simp only [lastOK, Bool.and_eq_true, bne_iff_ne] at hok
  cases h.tail with
  | @cons _ _ p e a b hl hp hpos ht =>
    have hle := h.expBound ht hl
    cases ht
    simp only [mul_one] at heq
    rcases (by omega : e = 1 ∨ e = 2) with rfl | rfl
    · have hsum : powerSum p 1 = p+1 := by simp [powerSum, add_comm]
      rw [hsum, pow_one] at heq
      have hd : 2*n-s+s = 2*n := Nat.sub_add_cancel hs.le
      have heq' : (2*n-s)*p + E = s := by
        linarith only [heq, congrArg (· * p) hd]
      have hmod : (s-E) % (2*n-s) = 0 := by
        rw [← Nat.eq_sub_of_add_eq heq', Nat.mul_mod_right]
      rcases he with rfl | rfl
      · exact hok.1.1.1 hmod
      · exact hok.1.1.2 hmod
    · rw [show powerSum p 2 = p^2+p+1 by simp [powerSum]; ring] at heq
      obtain ⟨heq', hh⟩ := forcedSquare hn hp.one_lt hs (by omega : E ≤ 22) heq
      rw [heq'] at hok
      rcases he with rfl | rfl
      · exact hok.1.2 hh
      · exact hok.2 hh

def Available (lo : ℕ) (ps : List ℕ) : Prop :=
  ps.Pairwise (· < ·) ∧ (∀ p ∈ ps, 1 < p) ∧
  ∀ p : ℕ, lo ≤ p → p.Prime → p < 8315 → p ∈ ps

lemma poolAvailable : Available 115 pool := by
  refine ⟨List.Pairwise.filter _ (List.pairwise_lt_range' _ (by decide)), ?_, ?_⟩
  · intro p hp
    have := List.mem_range'_1.mp (List.mem_filter.mp hp).1
    omega
  · intro p hl hp hu
    apply List.mem_filter.mpr
    refine ⟨List.mem_range'_1.mpr ⟨hl, by omega⟩, ?_⟩
    have hcop : p.Coprime (Nat.factorial 100) :=
      hp.coprime_iff_not_dvd.mpr (fun h => by have := hp.dvd_factorial.mp h; omega)
    rw [show fac100 = Nat.factorial 100 by decide, beq_iff_eq]
    exact hcop

lemma noCut {k lo n s x y E b : ℕ} (h : State k lo n s x y E) (hb : 1 < b)
    (ht : Tail k b x y) :
    n*b^k < limit ∧ 2*n*(b-1)^k < s*b^k := by
  have he := h.excess
  have hxy : 0 < x := lt_of_lt_of_le (by positivity) ht.lower
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left n ht.lower) h.bound, ?_⟩
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le x)
  calc
    2*n*(b-1)^k*x = 2*(n*x)*(b-1)^k := by ring
    _ < s*y*(b-1)^k := Nat.mul_lt_mul_of_pos_right (by have := h.eqn; omega)
      (pow_pos (by omega) _)
    _ ≤ s*(x*b^k) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left s (ht.ratio b hb le_rfl)
    _ = s*b^k*x := by ring

lemma scanHit {k lo n s p : ℕ} {ps : List ℕ} {next : ℕ → ℕ → List ℕ → Bool}
    (hav : Available lo ps) (hl : lo ≤ p) (hp : p.Prime) (hu : p < 8315)
    (hcut : ∀ b : ℕ, 1 < b → b ≤ p → n*b^k < limit ∧ 2*n*(b-1)^k < s*b^k)
    (hok : scan k n s next ps = true) :
    ∃ qs, Available (p+2) qs ∧
      (viable (n*p) (s*(p+1)) = true → next (n*p) (s*(p+1)) qs = true) ∧
      (n*p^(k+1) < limit → viable (n*p*p) (s*(p^2+p+1)) = true →
        next (n*p*p) (s*(p^2+p+1)) qs = true) := by
  have hmem := hav.2.2 p hl hp hu
  clear hp hu
  induction ps generalizing lo with
  | nil => simp at hmem
  | cons q qs ih =>
    obtain ⟨hsort, hgt, hm⟩ := hav
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsort
    have hqp : q ≤ p := by
      rcases List.mem_cons.mp hmem with he|ht
      · exact he.ge
      · exact (hhead p ht).le
    obtain ⟨h1,h2⟩ := hcut q (hgt q (by simp)) hqp
    rw [scan, if_neg (by simp [not_le.mpr h1, not_le.mpr h2])] at hok
    simp only [Bool.and_eq_true] at hok
    have hgt' : ∀ a ∈ qs, 1 < a := fun a ha => hgt a (List.mem_cons_of_mem _ ha)
    rcases eq_or_lt_of_le hqp with he | hlt
    · subst q
      refine ⟨qs, ⟨htail, hgt', ?_⟩, ?_, ?_⟩
      · intro a ha hap hau
        have hpl := List.mem_cons.mp (hm a (by omega) hap hau)
        exact hpl.resolve_left (by omega)
      · intro hv
        simpa [hv] using hok.1.1
      · intro hb hv
        simpa [hv, not_le.mpr hb] using hok.1.2
    · have hrest := (List.mem_cons.mp hmem).resolve_left hlt.ne'
      apply ih (lo := p) _ le_rfl hok.2 hrest
      refine ⟨htail, hgt', ?_⟩
      intro a ha hap hau
      exact (List.mem_cons.mp (hm a (hl.trans ha) hap hau)).resolve_left (by omega)

lemma searchSound {k lo n s x y E : ℕ} {ps : List ℕ}
    (h : State (k+1) lo n s x y E) (hav : Available lo ps)
    (hok : search k n s ps = true) : False := by
  induction k generalizing lo n s x y ps with
  | zero => exact lastSound h hok
  | succ k ih =>
    cases h.tail with
    | @cons _ _ p e a b hl hp he ht =>
      rw [search] at hok
      obtain ⟨qs, hqs, h1, h2⟩ :=
        scanHit hav hl hp (h.primeBound ht hl he)
          (fun q hq hqp => noCut h hq (.cons hqp hp he ht)) hok
      have ha := h.advance ht hl he
      have hex := h.expBound ht hl
      rcases (by omega : e = 1 ∨ e = 2) with rfl | rfl
      · rw [pow_one, show powerSum p 1 = p+1 by simp [powerSum, add_comm]] at ha
        exact ih ha hqs (h1 ha.valid)
      · have hb := h.sizeBound ht hl
        rw [show powerSum p 2 = p^2+p+1 by simp [powerSum]; ring, show n*p^2 = n*p*p by ring] at ha
        exact ih ha hqs (h2 hb ha.valid)

lemma passGate (cut valid result : Bool) (hc : cut = false) (hv : valid = true)
    (h : (cut || !valid || result) = true) : result = true := by
  simpa [hc, hv] using h

set_option maxRecDepth 30000 in
lemma boxSound {n s x y E : ℕ} (h : State 5 115 n s x y E) (hok : box n s = true) : False := by
  have hb := (Nat.mul_le_mul_left n h.tail.lower).trans_lt h.bound
  exact searchSound h poolAvailable
    (passGate (decide (n * 115^5 ≥ limit)) (viable n s) (search 4 n s pool)
      (decide_eq_false (not_le.mpr hb)) h.valid hok)

lemma finish {a b c x y : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (ht : Tail 5 115 x y) :
    let n := 243 * 5^a * 37^b * 43^c
    let s := 364 * powerSum 5 a * powerSum 37 b * powerSum 43 c
    n*x < limit → (n*x).Weird → s*y = ∑ d ∈ (n*x).divisors, d → False := by
  intro n s hbound hw hsig
  let m := 5^(a-2) * 37^(b-1) * 43^(c-1)
  have heq : n = 9665325 * m := by
    have split (p i j : ℕ) (h : i ≤ j) : p^j = p^i * p^(j-i) := by
      rw [← pow_add, Nat.add_sub_of_le h]
    unfold n m
    rw [split 5 2 a ha, split 37 1 b hb, split 43 1 c hc]
    ring
  have hm : 0 < m := by unfold m; positivity
  have hn : 9665325 ≤ n := heq.symm ▸ Nat.le_mul_of_pos_right _ hm
  have hx := ht.lower
  have hx0 : 0 < x := by omega
  have hxmax := (Nat.mul_le_mul_right x hn).trans_lt hbound
  have hnmax := (Nat.mul_le_mul_left n hx).trans_lt hbound
  have hrich : Rich (n*x) := by
    rw [heq, mul_assoc]
    apply richAll _ (Nat.mul_pos hm hx0)
    intro q hq hdiv
    rcases hq.dvd_mul.mp hdiv with hleft | hright
    · unfold m at hleft
      simp only [hq.dvd_mul] at hleft
      rcases hleft with (h5|h37)|h43
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp (hq.dvd_of_dvd_pow h5))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 37)).mp
          (hq.dvd_of_dvd_pow h37)))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 43)).mp
          (hq.dvd_of_dvd_pow h43))))
    obtain ⟨hl, hm'⟩ := ht.largePrime hq hright
    unfold limit at hxmax
    exact Or.inr (Or.inr (Or.inr ⟨hl, by omega⟩))
  have heven : 2 ∣ s*y := by
    unfold s
    repeat apply dvd_mul_of_dvd_left
    decide
  have he := richExcess hrich hw hsig heven
  have small : m < 5144 := by
    unfold limit at hnmax
    omega
  have h5 : 5^(a-2) ≤ m := Nat.le_of_dvd hm
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have h37 : 37^(b-1) ≤ m := Nat.le_of_dvd hm
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have h43 : 43^(c-1) ≤ m := Nat.le_of_dvd hm (dvd_mul_left _ _)
  have ha' : a < 8 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 5) (show 6 ≤ a-2 by omega)
    omega
  have hb' : b < 4 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 37) (show 3 ≤ b-1 by omega)
    omega
  have hc' : c < 4 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 43) (show 3 ≤ c-1 by omega)
    omega
  have va := List.all_eq_true.mp verified a (List.mem_range'_1.mpr ⟨ha, ha'⟩)
  unfold testFirst at va
  have vb := List.all_eq_true.mp va b (List.mem_range'_1.mpr ⟨hb, hb'⟩)
  have vc := List.all_eq_true.mp vb c (List.mem_range'_1.mpr ⟨hc, hc'⟩)
  have hd : 15 ∣ n := heq.symm ▸ dvd_mul_of_dvd_left (by decide : 15 ∣ 9665325) m
  have hex : ∃ E, (E = 2 ∨ E = 22) ∧ s*y = 2*(n*x) + E := by
    rcases he with he | he
    · exact ⟨2, Or.inl rfl, he⟩
    · exact ⟨22, Or.inr rfl, he⟩
  obtain ⟨E, hE, hsy⟩ := hex
  exact boxSound (n := n) (s := s) (x := x) (y := y) (E := E)
    ⟨ht, le_rfl, hn, Nat.mul_le_mul_right _ hn, hd, hbound, hE, hsy⟩ vc

end Weird470

open Weird470

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro xs ys ⟨hs, hy, hlen⟩ hcoord n hn hw _
  rcases List.forall₂_cons_left_iff.mp hs with ⟨⟨p, i⟩, xs1, h3, hs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hs1 with ⟨⟨q, a⟩, xs2, h5, hs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hs2 with ⟨⟨r, b⟩, xs3, h37, hs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hs3 with ⟨⟨t, c⟩, xs4, h43, hs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hs4 with rfl
  rcases h3 with ⟨_, rfl, _, hi⟩
  rcases h5 with ⟨_, rfl, ha, _⟩
  rcases h37 with ⟨_, rfl, hb, _⟩
  rcases h43 with ⟨_, rfl, hc, _⟩
  have he : i = 5 := (hi rfl).symm
  subst i
  have ht := tailOfList hy
  rw [hlen] at ht
  have hsig := divisorSum_eq hcoord
  have hnum : number ([(3,5),(5,a),(37,b),(43,c)] ++ ys) =
      243 * 5^a * 37^b * 43^c * number ys := by
    rw [number_append]
    simp only [number, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have hsum : divisorSum ([(3,5),(5,a),(37,b),(43,c)] ++ ys) =
      364 * powerSum 5 a * powerSum 37 b * powerSum 43 c * divisorSum ys := by
    rw [divisorSum_append]
    simp only [divisorSum, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      show powerSum 3 5 = 364 by decide]
    ring
  rw [hnum, hsum] at hsig
  apply finish (a := a) (b := b) (c := c) ha hb hc ht
  · rw [← hnum]; exact hn
  · rw [← hnum]; exact hw
  · exact hsig
