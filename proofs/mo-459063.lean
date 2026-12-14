import OMAStatements.S_mo_459063
import Mathlib

namespace W251c
open OMA.S_mo_459063
open scoped Classical

theorem le_pow_of {a k : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) : a ≤ a ^ k := by
  calc a = a ^ 1 := (pow_one a).symm
    _ ≤ a ^ k := Nat.pow_le_pow_right ha hk

theorem exists_rep : ∀ d, 2 ≤ d → ∃ q : ℕ × ℕ, IsPrimitiveBase q.1 ∧ 1 ≤ q.2 ∧ q.1 ^ q.2 = d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    by_cases h : IsPrimitiveBase d
    · exact ⟨(d, 1), h, le_rfl, pow_one d⟩
    · obtain ⟨a, k, ha, hk, hak⟩ : ∃ a k, 2 ≤ a ∧ 2 ≤ k ∧ a ^ k = d := by
        by_contra hne
        exact h ⟨hd, fun a k ha hk hak => hne ⟨a, k, ha, hk, hak⟩⟩
      have hlt : a < d := by
        rw [← hak]
        calc a < a * a := by nlinarith
          _ = a ^ 2 := (sq a).symm
          _ ≤ a ^ k := Nat.pow_le_pow_right (by omega) hk
      obtain ⟨⟨b, j⟩, hb, hj, hbj⟩ := ih a hlt ha
      refine ⟨(b, j * k), hb, ?_, ?_⟩
      · simp only at hj ⊢
        exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
      · simp only at hbj ⊢
        rw [pow_mul, hbj, hak]

theorem uniq {b c j k : ℕ} (hb : IsPrimitiveBase b) (hc : IsPrimitiveBase c) (hj : 1 ≤ j)
    (hk : 1 ≤ k) (h : b ^ j = c ^ k) : b = c ∧ j = k := by
  obtain ⟨r, hr1, hr2⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl (by omega)) h
  have hg : 0 < Nat.gcd j k := Nat.gcd_pos_of_pos_left _ hj
  have hgk : Nat.gcd j k ≤ k := Nat.gcd_le_right _ hk
  have hgj : Nat.gcd j k ≤ j := Nat.gcd_le_left _ hj
  have hk1 : 1 ≤ k / Nat.gcd j k := (Nat.one_le_div_iff hg).2 hgk
  have hj1 : 1 ≤ j / Nat.gcd j k := (Nat.one_le_div_iff hg).2 hgj
  have key : ∀ x n : ℕ, IsPrimitiveBase x → 1 ≤ n → x = r ^ n → n = 1 := by
    intro x n hx hn hxr
    by_contra hne
    have hr : 2 ≤ r := by
      by_contra hr
      interval_cases r
      · rw [zero_pow (by omega)] at hxr; have := hx.1; omega
      · rw [one_pow] at hxr; have := hx.1; omega
    exact hx.2 r n hr (by omega) hxr.symm
  have e1 := key b _ hb hk1 hr1
  have e2 := key c _ hc hj1 hr2
  rw [e1, pow_one] at hr1
  rw [e2, pow_one] at hr2
  have hbc : b = c := hr1.trans hr2.symm
  refine ⟨hbc, ?_⟩
  rw [← hbc] at h
  exact Nat.pow_right_injective hb.1 h

noncomputable def dec (d : ℕ) : ℕ × ℕ :=
  if h : 2 ≤ d then Classical.choose (exists_rep d h) else (0, 0)

theorem dec_spec {d : ℕ} (hd : 2 ≤ d) :
    IsPrimitiveBase (dec d).1 ∧ 1 ≤ (dec d).2 ∧ (dec d).1 ^ (dec d).2 = d := by
  unfold dec
  rw [dif_pos hd]
  exact Classical.choose_spec (exists_rep d hd)

theorem dec_pow {b j : ℕ} (hb : IsPrimitiveBase b) (hj : 1 ≤ j) : dec (b ^ j) = (b, j) := by
  have h2 : 2 ≤ b ^ j := le_trans hb.1 (le_pow_of (by have := hb.1; omega) hj)
  obtain ⟨h1, h2', h3⟩ := dec_spec h2
  obtain ⟨e1, e2⟩ := uniq h1 hb h2' hj h3
  exact Prod.ext e1 e2

def Q (m : ℕ) := {π : Base m → Multiset ℕ // (∀ b, ∀ k ∈ π b, 0 < k) ∧
  ∏ b : Base m, b.val.val ^ (π b).sum = m}

theorem prod_pow_map (b : ℕ) (t : Multiset ℕ) : (t.map (fun k => b ^ k)).prod = b ^ t.sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, pow_add]

theorem filt_sum {ι : Type} (s : Finset ι) (f : ι → Multiset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ i ∈ s, f i).filter P = ∑ i ∈ s, (f i).filter P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.filter_add, ih]

theorem decomp (m : ℕ) (s : Multiset ℕ) (hs : ∀ d ∈ s, 2 ≤ d ∧ d ≤ m) :
    ∑ b : Base m, s.filter (fun d => (dec d).1 = b.val.val) = s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have ih' := ih (fun d hd => hs d (Multiset.mem_cons_of_mem hd))
    obtain ⟨hp, hj, hpow⟩ := dec_spec ha.1
    have hle : (dec a).1 ≤ m := by
      have := le_pow_of (a := (dec a).1) (by have := hp.1; omega) hj
      omega
    let b0 : Base m := ⟨⟨(dec a).1, by omega⟩, hp⟩
    simp only [Multiset.filter_cons]
    rw [Finset.sum_add_distrib, ih']
    have : ∑ b : Base m, (if (dec a).1 = b.val.val then {a} else 0 : Multiset ℕ) = {a} := by
      rw [Finset.sum_eq_single b0]
      · simp [b0]
      · intro b _ hb
        rw [if_neg]
        intro h
        apply hb
        exact Subtype.ext (Fin.ext h.symm)
      · intro h
        exact absurd (Finset.mem_univ b0) h
    rw [this, Multiset.singleton_add]

theorem recon (m : ℕ) (b : Base m) (s : Multiset ℕ) (hs : ∀ d ∈ s, 2 ≤ d) :
    ((s.filter (fun d => (dec d).1 = b.val.val)).map (fun d => (dec d).2)).map
      (fun k => b.val.val ^ k) = s.filter (fun d => (dec d).1 = b.val.val) := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id (s.filter _)]
  apply Multiset.map_congr rfl
  intro d hd
  rw [Multiset.mem_filter] at hd
  simp only [Function.comp, id]
  rw [← hd.2]
  exact (dec_spec (hs d hd.1)).2.2

theorem fact_bounds {m : ℕ} (hm : 1 ≤ m) (s : Factorizations m) :
    ∀ d ∈ s.1, 2 ≤ d ∧ d ≤ m := by
  intro d hd
  refine ⟨s.2.1 d hd, ?_⟩
  have : d ∣ s.1.prod := Multiset.dvd_prod hd
  rw [s.2.2] at this
  exact Nat.le_of_dvd (by omega) this

noncomputable def F {m : ℕ} (hm : 1 ≤ m) (s : Factorizations m) : Q m :=
  ⟨fun b => (s.1.filter (fun d => (dec d).1 = b.val.val)).map (fun d => (dec d).2), by
    intro b k hk
    obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hk
    exact (dec_spec (s.2.1 d (Multiset.mem_filter.1 hd).1)).2.1, by
    calc ∏ b : Base m, b.val.val ^ ((s.1.filter (fun d => (dec d).1 = b.val.val)).map
          (fun d => (dec d).2)).sum
        = ∏ b : Base m, (s.1.filter (fun d => (dec d).1 = b.val.val)).prod := by
          refine Finset.prod_congr rfl (fun b _ => ?_)
          rw [← prod_pow_map, recon m b s.1 s.2.1]
      _ = (∑ b : Base m, s.1.filter (fun d => (dec d).1 = b.val.val)).prod :=
          (Multiset.prod_sum _ _).symm
      _ = m := by rw [decomp m s.1 (fact_bounds hm s)]; exact s.2.2⟩

noncomputable def G (m : ℕ) (π : Q m) : Factorizations m :=
  ⟨∑ b : Base m, (π.1 b).map (fun k => b.val.val ^ k), by
    intro d hd
    obtain ⟨b, _, hb⟩ := Multiset.mem_sum.1 hd
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hb
    exact le_trans b.2.1 (le_pow_of (by have := b.2.1; omega) (π.2.1 b k hk)), by
    rw [Multiset.prod_sum]
    simp only [prod_pow_map]
    exact π.2.2⟩

noncomputable def eqv1 (m : ℕ) (hm : 1 ≤ m) : Factorizations m ≃ Q m where
  toFun := F hm
  invFun := G m
  left_inv := by
    intro s
    apply Subtype.ext
    simp only [G, F]
    rw [Finset.sum_congr rfl (fun b _ => recon m b s.1 s.2.1)]
    exact decomp m s.1 (fact_bounds hm s)
  right_inv := by
    intro π
    apply Subtype.ext
    funext b
    simp only [G, F]
    rw [filt_sum, Finset.sum_eq_single b]
    · rw [Multiset.filter_map, Multiset.filter_eq_self.2, Multiset.map_map]
      · conv_rhs => rw [← Multiset.map_id (π.1 b)]
        apply Multiset.map_congr rfl
        intro k hk
        simp only [Function.comp, id]
        rw [dec_pow b.2 (π.2.1 b k hk)]
      · intro k hk
        simp only [Function.comp]
        rw [dec_pow b.2 (π.2.1 b k hk)]
    · intro c _ hcb
      rw [Multiset.filter_map, Multiset.filter_eq_nil.2, Multiset.map_zero]
      intro k hk
      simp only [Function.comp]
      rw [dec_pow c.2 (π.2.1 c k hk)]
      intro h
      exact hcb (Subtype.ext (Fin.ext h))
    · intro h
      exact absurd (Finset.mem_univ b) h

abbrev Sig (m : ℕ) := Σ e : Profiles m, ∀ b : Base m, Nat.Partition (e.val b).val

theorem bound {m : ℕ} (π : Q m) (b : Base m) : (π.1 b).sum < m + 1 := by
  obtain ⟨_, hprod⟩ := π.2
  have hd' : b.val.val ^ (π.1 b).sum ∣ ∏ c : Base m, c.val.val ^ (π.1 c).sum :=
    Finset.dvd_prod_of_mem (fun c : Base m => c.val.val ^ (π.1 c).sum) (Finset.mem_univ b)
  have hd : b.val.val ^ (π.1 b).sum ∣ m := hd'.trans (dvd_of_eq hprod)
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      obtain ⟨c, _, hc⟩ := Finset.prod_eq_zero_iff.1 (hprod.trans h)
      have := c.2.1
      rw [pow_eq_zero_iff'] at hc
      omega
    · exact h
  have h1 := Nat.le_of_dvd hm hd
  have h2 : 2 ^ (π.1 b).sum ≤ b.val.val ^ (π.1 b).sum := Nat.pow_le_pow_left b.2.1 _
  have h3 : (π.1 b).sum < 2 ^ (π.1 b).sum := Nat.lt_two_pow_self
  omega

theorem sig_ext {m : ℕ} (x y : Sig m) (h : ∀ b, (x.2 b).parts = (y.2 b).parts) : x = y := by
  obtain ⟨⟨e, he⟩, π⟩ := x
  obtain ⟨⟨e', he'⟩, π'⟩ := y
  have hee : e = e' := funext fun b => Fin.ext (by
    rw [← (π b).parts_sum, ← (π' b).parts_sum]
    exact congrArg Multiset.sum (h b))
  subst hee
  have : π = π' := funext fun b => Nat.Partition.ext (h b)
  subst this
  rfl

def eqv2 (m : ℕ) : Sig m ≃ Q m where
  toFun x := ⟨fun b => (x.2 b).parts, fun b _ hk => (x.2 b).parts_pos hk, by
    simp only [Nat.Partition.parts_sum]
    exact x.1.2⟩
  invFun π := ⟨⟨fun b => ⟨(π.1 b).sum, bound π b⟩, π.2.2⟩,
    fun b => ⟨π.1 b, fun hk => π.2.1 b _ hk, rfl⟩⟩
  left_inv x := sig_ext _ _ (fun b => rfl)
  right_inv π := rfl

end W251c

open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_mo_459063.main := by
  intro m hm
  rw [Nat.card_congr ((W251c.eqv1 m hm).trans (W251c.eqv2 m).symm)]
  rw [Nat.card_sigma]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Nat.card_pi]
  refine Finset.prod_congr rfl (fun b _ => ?_)
  exact Nat.card_eq_fintype_card
