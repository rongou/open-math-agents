import OMAReductions.R_oeis_a257311_R1

-- Step oeis-a257311.R1.H2: hypothesis H2 of reduction oeis-a257311.R1
-- Credit: @MatEE404
-- H2 := distinct positive indices give distinct values a n - 2.
-- Proof: the defining set of each new term is nonempty (newest term h is odd with an odd prime factor q;
-- Dirichlet gives a prime p above all earlier terms with p = -2 mod q, and p + 2 is admissible), so each
-- new term is outside the earlier ones and every terms k is duplicate-free; reversed, terms j is a prefix
-- of terms k, so a n and a m are entries n - 1 and m - 1 of one duplicate-free list, and both are >= 2.

namespace OMA.A257311K

open OMA.S_oeis_a257311

def Good (l : List ℕ) : Prop :=
  4 ∈ l ∧ (∀ x ∈ l, 2 ≤ x ∧ (x - 2).Prime) ∧ l ≠ [] ∧ l.headD 0 ≠ 4

lemma next_mem (l : List ℕ) (hg : Good l) :
    next l ∈ {m : ℕ | 2 ≤ m ∧ (m - 2).Prime ∧ m ∉ l ∧ 1 < Nat.gcd m (l.headD 0)} := by
  obtain ⟨_, hall, hne, h4⟩ := hg
  apply Nat.sInf_mem
  have hmem : l.headD 0 ∈ l := by
    cases l with
    | nil => exact absurd rfl hne
    | cons x t => simp
  set h := l.headD 0 with hh
  obtain ⟨h2, hp⟩ := hall h hmem
  have hodd : ¬ 2 ∣ h := by
    intro hd
    rcases hp.eq_two_or_odd' with he | ho
    · omega
    · obtain ⟨r, hr⟩ := ho
      omega
  have h1 : h ≠ 1 := by intro e; omega
  set q := h.minFac
  have hq : q.Prime := Nat.minFac_prime h1
  have hqd : q ∣ h := Nat.minFac_dvd h
  have hq2 : q ≠ 2 := by
    intro e
    exact hodd (e ▸ hqd)
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hcop : (q - 2).Coprime q := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd hq).2
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  obtain ⟨p, hpgt, hpp, hpmod⟩ := Nat.forall_exists_prime_gt_and_modEq l.sum (by omega) hcop
  have hm2 : p + 2 ≡ q [MOD q] := by
    have := hpmod.add_right 2
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ q)] at this
  have hdv : q ∣ p + 2 :=
    Nat.modEq_zero_iff_dvd.1 (hm2.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl))
  refine ⟨p + 2, by omega, by simpa using hpp, ?_, ?_⟩
  · intro hm
    have := List.le_sum_of_mem hm
    omega
  · have hg : q ∣ Nat.gcd (p + 2) h := Nat.dvd_gcd hdv hqd
    have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) hg
    omega

lemma terms_good (k : ℕ) : Good (terms k) := by
  induction k with
  | zero =>
    refine ⟨by simp [terms], ?_, by simp [terms], by simp [terms]⟩
    intro x hx
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num⟩
  | succ k ih =>
    have hn := next_mem _ ih
    obtain ⟨h4, hall, _, _⟩ := ih
    refine ⟨?_, ?_, by simp [terms], ?_⟩
    · simp only [terms]
      exact List.mem_cons_of_mem _ h4
    · intro x hx
      simp only [terms, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨hn.1, hn.2.1⟩
      · exact hall x hx
    · simp only [terms, List.headD_cons]
      intro e
      exact hn.2.2.1 (e ▸ h4)

lemma terms_nodup (k : ℕ) : (terms k).Nodup := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    simp only [terms]
    exact List.nodup_cons.mpr ⟨(next_mem _ (terms_good k)).2.2.1, ih⟩

lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => simp [terms]
  | succ k ih => simp [terms, ih]

lemma terms_prefix (j k : ℕ) (h : j ≤ k) : (terms j).reverse <+: (terms k).reverse := by
  induction k with
  | zero =>
    have : j = 0 := by omega
    subst this
    exact List.prefix_refl _
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with hj | hj
    · refine (ih (by omega)).trans ?_
      simp only [terms, List.reverse_cons]
      exact List.prefix_append _ _
    · have : j = k + 1 := by omega
      subst this
      exact List.prefix_refl _

lemma a_eq (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) (hi : n - 1 < (terms N).reverse.length) :
    a n = (terms N).reverse[n - 1] := by
  unfold a
  rw [if_neg (by omega)]
  have hlen : n - 1 < (terms n).reverse.length := by
    rw [List.length_reverse, terms_length]; omega
  rw [List.getD_eq_getElem _ _ hlen]
  exact (terms_prefix n N hN).getElem hlen

lemma a_good (n : ℕ) (hn : 1 ≤ n) : 2 ≤ a n ∧ (a n - 2).Prime := by
  have hi : n - 1 < (terms n).reverse.length := by
    rw [List.length_reverse, terms_length]; omega
  rw [a_eq n n hn le_rfl hi]
  exact (terms_good n).2.1 _ (List.mem_reverse.mp (List.getElem_mem hi))

end OMA.A257311K

theorem OMA.solution : OMA.R_oeis_a257311_R1.H2 := by
  intro n hn m hm hc
  simp only [Set.mem_setOf_eq] at hn hm
  have h1 := (OMA.A257311K.a_good n hn).1
  have h2 := (OMA.A257311K.a_good m hm).1
  have he : OMA.S_oeis_a257311.a n = OMA.S_oeis_a257311.a m := by
    simp only at hc
    omega
  have hnl : n - 1 < (OMA.S_oeis_a257311.terms (max n m)).reverse.length := by
    rw [List.length_reverse, OMA.A257311K.terms_length]; omega
  have hml : m - 1 < (OMA.S_oeis_a257311.terms (max n m)).reverse.length := by
    rw [List.length_reverse, OMA.A257311K.terms_length]; omega
  rw [OMA.A257311K.a_eq n (max n m) hn (le_max_left _ _) hnl,
    OMA.A257311K.a_eq m (max n m) hm (le_max_right _ _) hml] at he
  have hnd := List.nodup_reverse.mpr (OMA.A257311K.terms_nodup (max n m))
  have := (hnd.getElem_inj_iff).mp he
  omega
