import OMAReductions.R_oeis_a394514_R1
import Mathlib

/-!
Prime columns and falling centres in A394514. The first namespace
contains the prefix helpers from @faddat (#206827). The column idea
comes from @wzwzwz9394, root desk note 2386696.
-/

-- Credit: @faddat (prefix helpers)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a394514.R1.H1.lean#L46-L59 (via LTS Wiki)

namespace A394514F

open OMA.S_oeis_a394514

lemma next_spec (L : List ℕ) (hq : 2 ≤ L.getD 0 0) :
    next L ∉ L ∧ 2 ≤ next L := by
  unfold next
  simp only
  split_ifs with hg
  · have h := Nat.findGreatest_of_ne_zero
      (P := fun m => 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m (L.getD 0 0)) rfl hg
    refine ⟨h.2.1, ?_⟩
    have h1 := h.2.2
    have h2 := Nat.gcd_le_left (L.getD 0 0) h.1
    omega
  · set q := L.getD 0 0
    set p := L.getD 1 0
    have hne : ({m : ℕ | p < m ∧ m ∉ L ∧ 1 < Nat.gcd m q} : Set ℕ).Nonempty := by
      refine ⟨q * (p + L.sum + 1), ?_, ?_, ?_⟩
      · have : p + L.sum + 1 ≤ q * (p + L.sum + 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · intro hm
        have := List.le_sum_of_mem hm
        have : p + L.sum + 1 ≤ q * (p + L.sum + 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · rw [Nat.gcd_mul_right_left]; omega
    obtain ⟨hp, hL, h1⟩ := Nat.sInf_mem hne
    refine ⟨hL, ?_⟩
    have h0 : 0 < sInf {m : ℕ | p < m ∧ m ∉ L ∧ 1 < Nat.gcd m q} := by omega
    have h2 := Nat.gcd_le_left q h0
    omega

lemma inv (k : ℕ) : (terms k).Nodup ∧ (∀ z ∈ terms k, 1 ≤ z) ∧ 2 ≤ (terms k).getD 0 0 ∧
    (terms k).length = k + 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨n1, n2⟩ := next_spec (terms k) h3
    show (next (terms k) :: terms k).Nodup ∧ (∀ z ∈ next (terms k) :: terms k, 1 ≤ z) ∧
      2 ≤ (next (terms k) :: terms k).getD 0 0 ∧ (next (terms k) :: terms k).length = k + 1 + 2
    refine ⟨List.nodup_cons.mpr ⟨n1, h1⟩, ?_, by simpa using n2, by simp [h4]⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · omega
    · exact h2 z hz

lemma rev_stable (k : ℕ) : ∀ j, ∀ i, i < k + 2 →
    (terms (k + j)).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  intro j
  induction j with
  | zero => intro i _; rfl
  | succ j ih =>
    intro i hi
    show (next (terms (k + j)) :: terms (k + j)).reverse.getD i 0 = _
    rw [List.reverse_cons, List.getD_append _ _ _ _ (by rw [List.length_reverse, (inv _).2.2.2]; omega)]
    exact ih i hi

lemma a_eq (n M : ℕ) (h : n ≤ M) : a n = (terms M).reverse.getD (n - 1) 0 := by
  unfold a
  have := rev_stable n (M - n) (n - 1) (by omega)
  rw [Nat.add_sub_cancel' h] at this
  exact this.symm

end A394514F

namespace OMA.R_oeis_a394514_R1_H2_R1

open OMA.S_oeis_a394514

lemma column_head_mem (n : ℕ) : (terms n).getD 0 0 ∈ terms n := by
  have hl := (A394514F.inv n).2.2.2
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

lemma column_prev_mem (n : ℕ) : (terms n).getD 1 0 ∈ terms n := by
  have hl := (A394514F.inv n).2.2.2
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

lemma column_terms_mono {n m : ℕ} (hnm : n ≤ m) :
    ∀ ⦃z : ℕ⦄, z ∈ terms n → z ∈ terms m := by
  induction hnm with
  | refl => intro z hz; exact hz
  | step _ ih =>
    intro z hz
    exact List.mem_cons_of_mem _ (ih hz)

lemma column_next_gcd (n : ℕ) : 1 < Nat.gcd (next (terms n)) ((terms n).getD 0 0) := by
  unfold next
  simp only
  split_ifs with hg
  · exact (Nat.findGreatest_of_ne_zero
      (P := fun m => 0 < m ∧ m ∉ terms n ∧ 1 < Nat.gcd m ((terms n).getD 0 0))
      rfl hg).2.2
  · let q := (terms n).getD 0 0
    let x := (terms n).getD 1 0
    have hq : 2 ≤ q := (A394514F.inv n).2.2.1
    have hne : ({m : ℕ | x < m ∧ m ∉ terms n ∧ 1 < Nat.gcd m q} : Set ℕ).Nonempty := by
      have hlarge : x + (terms n).sum + 1 ≤ q * (x + (terms n).sum + 1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      refine ⟨q * (x + (terms n).sum + 1), ?_, ?_, ?_⟩
      · change x < q * (x + (terms n).sum + 1)
        omega
      · intro hm
        have hsum := List.le_sum_of_mem hm
        omega
      · change 1 < Nat.gcd (q * (x + (terms n).sum + 1)) q
        rw [Nat.gcd_mul_right_left]
        omega
    exact (Nat.sInf_mem hne).2.2

lemma column_rise_le (n m : ℕ) (hrise : (terms n).getD 1 0 < next (terms n))
    (hmpos : 0 < m) (hmunused : m ∉ terms n)
    (hgcd : 1 < Nat.gcd m ((terms n).getD 0 0)) : next (terms n) ≤ m := by
  unfold next at hrise ⊢
  simp only at hrise ⊢
  split_ifs with hg
  · rw [if_pos hg] at hrise
    have hbound := Nat.findGreatest_le
      (P := fun j => 0 < j ∧ j ∉ terms n ∧ 1 < Nat.gcd j ((terms n).getD 0 0))
      ((terms n).getD 1 0 - 1)
    omega
  · by_cases hm : (terms n).getD 1 0 < m
    · exact Nat.sInf_le
        (s := {j : ℕ | (terms n).getD 1 0 < j ∧ j ∉ terms n ∧
          1 < Nat.gcd j ((terms n).getD 0 0)}) ⟨hm, hmunused, hgcd⟩
    · have hne : m ≠ (terms n).getD 1 0 := by
        intro he
        apply hmunused
        rw [he]
        exact column_prev_mem n
      have hmb : m ≤ (terms n).getD 1 0 - 1 := by omega
      have hz : Nat.findGreatest
          (fun j => 0 < j ∧ j ∉ terms n ∧ 1 < Nat.gcd j ((terms n).getD 0 0))
          ((terms n).getD 1 0 - 1) = 0 := by
        simpa only [ne_eq, not_not] using hg
      exact ((Nat.findGreatest_eq_zero_iff.mp hz) hmpos hmb ⟨hmpos, hmunused, hgcd⟩).elim

lemma column_adjacent_gcd (n : ℕ) (hn : 0 < n) :
    1 < Nat.gcd ((terms n).getD 0 0) ((terms n).getD 1 0) := by
  cases n with
  | zero => omega
  | succ k =>
    change 1 < Nat.gcd (next (terms k)) ((terms k).getD 0 0)
    exact column_next_gcd k

theorem column (K : ℕ) (hK : 2 ≤ K) :
    ∃ r : ℕ, r.Prime ∧ r ≤ K ^ 3 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ K → j * r ∈ terms (K ^ 4) := by
  classical
  by_contra hno
  have hKpos : 0 < K := by omega
  have hK3 : 2 ≤ K ^ 3 := by
    exact le_trans (by decide : 2 ≤ (2 : ℕ) ^ 3) (Nat.pow_le_pow_left hK 3)
  have hK23 : K ^ 2 ≤ K ^ 3 := by
    rw [show K ^ 3 = K * K ^ 2 from pow_succ' K 2]
    exact Nat.le_mul_of_pos_left _ hKpos
  have hK34 : K ^ 3 ≤ K ^ 4 := by
    rw [show K ^ 4 = K * K ^ 3 from pow_succ' K 3]
    exact Nat.le_mul_of_pos_left _ hKpos
  have hlimit (n p : ℕ) (hn : n ≤ K ^ 4) (hp : p.Prime) (hpb : p ≤ K ^ 3)
      (hpd : p ∣ (terms n).getD 0 0) (hrise : (terms n).getD 1 0 < next (terms n)) :
      next (terms n) ≤ K * p := by
    by_contra! hlarge
    apply hno
    refine ⟨p, hp, hpb, ?_⟩
    intro j hj hjK
    have hmem : j * p ∈ terms n := by
      by_contra hfree
      have hjp : 0 < j * p := Nat.mul_pos (by omega) hp.pos
      have hgpos : 0 < Nat.gcd (j * p) ((terms n).getD 0 0) :=
        Nat.gcd_pos_of_pos_left _ hjp
      have hgcd : 1 < Nat.gcd (j * p) ((terms n).getD 0 0) :=
        hp.one_lt.trans_le (Nat.le_of_dvd hgpos (Nat.dvd_gcd (Nat.dvd_mul_left _ _) hpd))
      have hy := column_rise_le n (j * p) hrise hjp hfree hgcd
      exact (not_le_of_gt hlarge) (hy.trans (Nat.mul_le_mul_right p hjK))
    exact column_terms_mono hn hmem
  -- The whole prefix stays below K^4, and one of its last two terms stays below K^3.
  have hprefix : ∀ n : ℕ, n ≤ K ^ 4 →
      (∀ z ∈ terms n, z ≤ K ^ 4) ∧
        ((terms n).getD 0 0 ≤ K ^ 3 ∨ (terms n).getD 1 0 ≤ K ^ 3) := by
    intro n
    induction n with
    | zero =>
      intro _
      change (∀ z ∈ ([2, 1] : List ℕ), z ≤ K ^ 4) ∧ (2 ≤ K ^ 3 ∨ 1 ≤ K ^ 3)
      refine ⟨?_, Or.inl hK3⟩
      have hb := hK3.trans hK34
      intro z hz
      simp at hz
      rcases hz with rfl | rfl <;> omega
    | succ n ih =>
      intro hn
      have hn' : n ≤ K ^ 4 := by omega
      obtain ⟨hb, hsmall⟩ := ih hn'
      let x := (terms n).getD 1 0
      let q := (terms n).getD 0 0
      let y := next (terms n)
      have hxb : x ≤ K ^ 4 := hb _ (column_prev_mem n)
      have hqb : q ≤ K ^ 4 := hb _ (column_head_mem n)
      have hq : 2 ≤ q := (A394514F.inv n).2.2.1
      have hqpos : 0 < q := by omega
      have hqp : q.minFac.Prime := Nat.minFac_prime (by omega)
      have hqd : q.minFac ∣ q := Nat.minFac_dvd q
      have hstep : y ≤ K ^ 4 ∧ (y ≤ K ^ 3 ∨ q ≤ K ^ 3) := by
        by_cases hrise : x < y
        · by_cases hqsmall : q ≤ K ^ 3
          · have hpb := (Nat.minFac_le hqpos).trans hqsmall
            have hy := hlimit n q.minFac hn' hqp hpb hqd hrise
            refine ⟨?_, Or.inr hqsmall⟩
            calc
              y ≤ K * q.minFac := hy
              _ ≤ K * K ^ 3 := Nat.mul_le_mul_left K hpb
              _ = K ^ 4 := (pow_succ' K 3).symm
          · have hxsmall : x ≤ K ^ 3 := hsmall.resolve_left hqsmall
            have hxpos : 0 < x :=
              (A394514F.inv n).2.1 _ (column_prev_mem n)
            have hnpos : 0 < n := by
              by_contra! hn0
              have he : n = 0 := by omega
              have hqeq : q = 2 := by
                change (terms n).getD 0 0 = 2
                rw [he] <;> rfl
              omega
            have hgcd : 1 < Nat.gcd q x := column_adjacent_gcd n hnpos
            have hqcomp : ¬q.Prime := by
              intro hp
              have hg := (hp.eq_one_or_self_of_dvd (Nat.gcd q x) (Nat.gcd_dvd_left q x)).resolve_left
                (by omega)
              have hd : q ∣ x := by simpa only [hg] using Nat.gcd_dvd_right q x
              have hle := Nat.le_of_dvd hxpos hd
              omega
            have hpb : q.minFac ≤ K ^ 2 := by
              apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
              calc
                q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self hqpos hqcomp
                _ ≤ K ^ 4 := hqb
                _ = (K ^ 2) ^ 2 := pow_mul K 2 2
            have hy : y ≤ K ^ 3 := calc
              y ≤ K * q.minFac := hlimit n q.minFac hn' hqp (hpb.trans hK23) hqd hrise
              _ ≤ K * K ^ 2 := Nat.mul_le_mul_left K hpb
              _ = K ^ 3 := (pow_succ' K 2).symm
            exact ⟨hy.trans hK34, Or.inl hy⟩
        · have hyx : y ≤ x := le_of_not_gt hrise
          refine ⟨hyx.trans hxb, ?_⟩
          rcases hsmall with hqsmall | hxsmall
          · exact Or.inr hqsmall
          · exact Or.inl (hyx.trans hxsmall)
      change (∀ z ∈ y :: terms n, z ≤ K ^ 4) ∧ (y ≤ K ^ 3 ∨ q ≤ K ^ 3)
      refine ⟨?_, hstep.2⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hstep.1
      · exact hb z hz
  have hs : (terms (K ^ 4)).toFinset ⊆ Finset.range (K ^ 4 + 1) := by
    intro z hz
    have hzb := (hprefix _ le_rfl).1 z (List.mem_toFinset.mp hz)
    exact Finset.mem_range.mpr (by omega)
  have hcard := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup (A394514F.inv _).1, (A394514F.inv _).2.2.2,
    Finset.card_range] at hcard
  omega

end OMA.R_oeis_a394514_R1_H2_R1

namespace OMA.R_oeis_a394514_R1_H2_R1

open OMA.S_oeis_a394514 A394514F

/-- A fixed full prime column forces arbitrarily large non-falling centres
divisible by each prescribed prime. Only a column complete in the limit
is relevant, with no bound on when its entries arrive. -/
def H1 : Prop :=
  ∀ r : ℕ, r.Prime → (∀ j : ℕ, 1 ≤ j → ∃ k : ℕ, j * r ∈ terms k) →
    ∀ p : ℕ, p.Prime → ∀ B : ℕ, ∃ n : ℕ,
      B < (terms n).getD 0 0 ∧ p ∣ (terms n).getD 0 0 ∧
        ¬ next (terms n) < (terms n).getD 1 0

/-- At arbitrarily large scales, control just the complete columns
whose prime exceeds a fixed threshold depending on p. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ R : ℕ, ∀ B : ℕ, ∃ L : ℕ, B < L ∧
    ∀ r : ℕ, r.Prime → R < r → r ≤ (2 * L * p)^3 →
      (∀ i : ℕ, 1 ≤ i → i ≤ 2 * L * p → i * r ∈ terms ((2 * L * p)^4)) →
      ∃ j : ℕ, L ≤ j ∧ j ≤ 2 * L ∧
        ∀ n : ℕ, n ≤ (2 * L * p)^4 →
          (terms n).getD 0 0 = j * p * r →
          ¬ next (terms n) < (terms n).getD 1 0

section

private theorem hit_of_mem {m k : ℕ} (hm : m ∈ terms k) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = m := by

  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hm)
  have hl := (inv k).2.2.2
  have hi' : i < k + 2 := by simpa [List.length_reverse, hl] using hi
  refine ⟨i+1, by omega, ?_⟩
  rw [a_eq (i+1) (k+2) (by omega), Nat.add_sub_cancel]
  rw [rev_stable k 2 i hi', List.getD_eq_getElem _ _ hi]
  exact he

private theorem centre_index {m k : ℕ} (hm : m ∈ terms k) (hm1 : 1 < m) :
    ∃ n : ℕ, n ≤ k ∧ (terms n).getD 0 0 = m := by
  induction k with
  | zero =>
    simp [terms] at hm
    exact ⟨0, le_rfl, by simp [terms] <;> omega⟩
  | succ k ih =>
    rw [terms] at hm
    rcases List.mem_cons.mp hm with hm | hm
    · exact ⟨k+1, le_rfl, by simp [terms, hm]⟩
    · obtain ⟨n, hn, he⟩ := ih hm
      exact ⟨n, by omega, he⟩

private theorem later_outputs (b : ℕ) :
    ∃ A : ℕ, ∀ n : ℕ, A ≤ n → b < next (terms n) := by
  induction b with
  | zero =>
    exact ⟨0, fun n _ => lt_of_lt_of_le (by decide : 0 < 2)
      (next_spec (terms n) (inv n).2.2.1).2⟩
  | succ b ih =>
    obtain ⟨A, hA⟩ := ih
    by_cases h : ∃ k : ℕ, next (terms k) = b + 1
    · obtain ⟨k, hk⟩ := h
      refine ⟨max A (k + 1), fun n hn => ?_⟩
      have hlarge := hA n ((le_max_left _ _).trans hn)
      have hmem : next (terms k) ∈ terms (k + 1) := by simp [terms]
      have hmem' := column_terms_mono ((le_max_right A (k+1)).trans hn) hmem
      have hfresh := (next_spec (terms n) (inv n).2.2.1).1
      rw [hk] at hmem'
      have hne : next (terms n) ≠ b + 1 := fun he => hfresh (he.symm ▸ hmem')
      omega
    · refine ⟨A, fun n hn => ?_⟩
      have hlarge := hA n hn
      have hne : next (terms n) ≠ b + 1 := fun he => h ⟨n, he⟩
      omega

/-- If no fixed prime column is full, all columns up to a fixed bound
have a permanently missing entry with uniformly bounded row index. -/
private lemma holes
    (hn : ¬ ∃ r : ℕ, r.Prime ∧ (∀ j : ℕ, 1 ≤ j → ∃ k : ℕ, j * r ∈ terms k))
    (R : ℕ) :
    ∃ B : ℕ, ∀ r : ℕ, r.Prime → r ≤ R →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ B ∧ ∀ k : ℕ, j * r ∉ terms k := by
  induction R with
  | zero =>
    exact ⟨0, fun r hr h => False.elim (hr.pos.not_ge h)⟩
  | succ R ih =>
    obtain ⟨B, hB⟩ := ih
    by_cases h : (R + 1).Prime
    · have hnot : ¬ ∀ j : ℕ, 1 ≤ j → ∃ k : ℕ, j * (R+1) ∈ terms k :=
        fun hall => hn ⟨R+1, h, hall⟩
      push Not at hnot
      obtain ⟨j, hj, hjmiss⟩ := hnot
      refine ⟨max B j, ?_⟩
      intro r hr hrR
      by_cases he : r = R+1
      · subst r
        exact ⟨j, hj, le_max_right _ _, hjmiss⟩
      · obtain ⟨i, hi, hiB, hiabs⟩ := hB r hr (by omega)
        exact ⟨i, hi, hiB.trans (le_max_left _ _), hiabs⟩
    · refine ⟨B, ?_⟩
      intro r hr hrR
      have hne : r ≠ R+1 := fun e => h (e ▸ hr)
      exact hB r hr (by omega)

private lemma high_centre (hfixed : H1) (hmoving : H2)
    (p : ℕ) (hp : p.Prime) (T : ℕ) :
    ∃ n : ℕ, T < (terms n).getD 0 0 ∧ p ∣ (terms n).getD 0 0 ∧
      ¬ next (terms n) < (terms n).getD 1 0 := by
  by_cases hall : ∃ r : ℕ, r.Prime ∧ (∀ j : ℕ, 1 ≤ j → ∃ k : ℕ, j * r ∈ terms k)
  · obtain ⟨r, hr, hfull⟩ := hall
    exact hfixed r hr hfull p hp T
  obtain ⟨R, hR⟩ := hmoving p hp
  obtain ⟨B, hB⟩ := holes hall R
  obtain ⟨L, hL, hcover⟩ := hR (max B T)
  have hLp : 0 < L := by omega
  have hK : 2 ≤ 2 * L * p :=
    (Nat.le_mul_of_pos_right 2 hLp).trans (Nat.le_mul_of_pos_right _ hp.pos)
  obtain ⟨r, hr, hbound, hcol⟩ := column (2 * L * p) hK
  have hrR : R < r := by
    by_contra! hsmall
    obtain ⟨i, hi, hiB, hiabs⟩ := hB r hr hsmall
    have hLK : L ≤ 2 * L * p :=
      (Nat.le_mul_of_pos_left L (by decide : 0 < 2)).trans (Nat.le_mul_of_pos_right _ hp.pos)
    exact hiabs _ (hcol i hi (by omega))
  obtain ⟨j, hj, hj', htest⟩ := hcover r hr hrR hbound hcol
  have hjpos : 0 < j := by omega
  have hprod : j * p * r ∈ terms ((2 * L * p)^4) :=
    hcol (j*p) (Nat.mul_pos hjpos hp.pos) (Nat.mul_le_mul_right p hj')
  have hjm : j ≤ j * p * r :=
    (Nat.le_mul_of_pos_right j hp.pos).trans (Nat.le_mul_of_pos_right _ hr.pos)
  have hpm' : p ≤ j * p * r :=
    (Nat.le_mul_of_pos_left p hjpos).trans (Nat.le_mul_of_pos_right _ hr.pos)
  obtain ⟨n, hn, he⟩ := centre_index hprod (hp.one_lt.trans_le hpm')
  refine ⟨n, ?_, ?_, htest n hn he⟩
  · rw [he]
    omega
  · rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_left p j) r

theorem main : H1 → H2 → OMA.R_oeis_a394514_R1.H2 := by
  intro hfixed hmoving m hm
  change 1 ≤ m at hm
  suffices hh : ∃ i : ℕ, 1 ≤ i ∧ a i = m by exact hh
  by_cases one : m = 1
  · exact hit_of_mem (k := 0) (by simp [terms, one])
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd one
  obtain ⟨A, hA⟩ := later_outputs m
  obtain ⟨n, hlarge, hd, hweak⟩ := high_centre hfixed hmoving p hp (terms A).sum
  have hnA : A ≤ n := by
    by_contra! hsmall
    have hc := column_terms_mono hsmall.le (column_head_mem n)
    have hle := List.le_sum_of_mem hc
    exact (not_lt_of_ge hle) hlarge
  have hprior := column_prev_mem n
  have hne : next (terms n) ≠ (terms n).getD 1 0 := by
    intro heq
    exact (next_spec (terms n) (inv n).2.2.1).1 (heq.symm ▸ hprior)
  have hrise : (terms n).getD 1 0 < next (terms n) := by omega
  have hg : 1 < Nat.gcd m ((terms n).getD 0 0) :=
    hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd hpm hd))
  by_cases mem : m ∈ terms n
  · exact hit_of_mem mem
  · exact (not_lt_of_ge (column_rise_le n m hrise hm mem hg) (hA n hnA)).elim

end

end OMA.R_oeis_a394514_R1_H2_R1
