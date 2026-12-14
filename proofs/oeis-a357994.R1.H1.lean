import OMAReductions.R_oeis_a357994_R1

namespace OMA.Proof_oeis_a357994_R1_H1

open OMA.S_oeis_a357994 Sycamore357994

private theorem seqList_head_pair (k : ℕ) :
    ∃ l, seqList k = a (k + 2) :: a (k + 1) :: l := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨a (k + 1) :: l, ?_⟩
    rw [seqList, ← step_value k, hl]

private theorem foldr_max_const (c : ℕ) (l : List ℕ) (hne : l ≠ [])
    (h : ∀ x ∈ l, x = c) : l.foldr max 0 = c := by
  induction l with
  | nil => contradiction
  | cons x t ih =>
    have hx : x = c := h x (by simp)
    by_cases ht : t = []
    · subst ht
      simp [hx]
    · have hrec := ih ht (fun y hy => h y (by simp [hy]))
      simp [hx, hrec]

private theorem nxt_of_unique_cand {x y p : ℕ} {l : List ℕ}
    (hx : 0 < x) (hp : p.Prime) (hpx : p ∣ x) (hpy : ¬ p ∣ y)
    (huniq : ∀ q, q.Prime → q ∣ x → ¬ q ∣ y → q = p) :
    nxt (x :: y :: l) = firstNew p (x :: y :: l) := by
  let c := (List.range (x + 1)).filter (fun q => decide (q.Prime ∧ q ∣ x ∧ ¬ q ∣ y))
  have hple : p ≤ x := Nat.le_of_dvd hx hpx
  have hpmem : p ∈ c := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩
    exact decide_eq_true ⟨hp, hpx, hpy⟩
  have hcne : c ≠ [] := List.ne_nil_of_mem hpmem
  let vs := c.map (fun q => firstNew q (x :: y :: l))
  have hvsne : vs ≠ [] := by
    simpa [vs] using hcne
  have hvsconst : ∀ v ∈ vs, v = firstNew p (x :: y :: l) := by
    intro v hv
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
    have hprops : q.Prime ∧ q ∣ x ∧ ¬ q ∣ y := of_decide_eq_true (List.mem_filter.mp hq).2
    rw [huniq q hprops.1 hprops.2.1 hprops.2.2]
  change (if c.isEmpty then firstNew (x.primeFactors.prod id) (x :: y :: l)
    else vs.foldr max 0) = firstNew p (x :: y :: l)
  simpa [List.isEmpty_iff, hcne] using foldr_max_const _ vs hvsne hvsconst

private theorem squarefree_dvd_prod {S : Finset ℕ} {r : ℕ}
    (hS : ∀ q ∈ S, q.Prime) (hr : Squarefree r) (hr0 : 0 < r)
    (hfac : ∀ q, q.Prime → q ∣ r → q ∈ S) :
    r ∣ S.prod id := by
  classical
  induction S using Finset.induction generalizing r with
  | empty =>
    by_cases hr1 : r = 1
    · subst hr1; exact one_dvd _
    · have hq := Nat.minFac_prime hr1
      have hmem := hfac r.minFac hq (Nat.minFac_dvd r)
      simp at hmem
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have haP : a.Prime := hS a (Finset.mem_insert_self a s)
    have hsP : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    by_cases had : a ∣ r
    · obtain ⟨r', rfl⟩ := had
      have hr'0 : 0 < r' := Nat.pos_of_ne_zero (by rintro rfl; simp at hr0)
      have hr'sq : Squarefree r' := fun x hx =>
        hr x (dvd_mul_of_dvd_right hx a)
      have hna : ¬ a ∣ r' := by
        intro h
        obtain ⟨u, rfl⟩ := h
        have hsq : a * a ∣ a * (a * u) := ⟨u, (Nat.mul_assoc a a u).symm⟩
        exact haP.ne_one (Nat.isUnit_iff.mp (hr a hsq))
      have hfac' : ∀ q, q.Prime → q ∣ r' → q ∈ s := by
        intro q hq hqr'
        have hmem := hfac q hq (dvd_mul_of_dvd_right hqr' a)
        rcases Finset.mem_insert.mp hmem with rfl | hs
        · exact False.elim (hna hqr')
        · exact hs
      exact Nat.mul_dvd_mul_left a (ih hsP hr'sq hr'0 hfac')
    · have hfac' : ∀ q, q.Prime → q ∣ r → q ∈ s := by
        intro q hq hqr
        have hmem := hfac q hq hqr
        rcases Finset.mem_insert.mp hmem with rfl | hs
        · exact False.elim (had hqr)
        · exact hs
      exact dvd_mul_of_dvd_right (ih hsP hr hr0 hfac') a

private theorem first_div_spec {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hex : ∃ i, 1 ≤ i ∧ p ∣ a i) :
    ∃ m, 3 ≤ m ∧
      (∀ j, 1 ≤ j → j < m → ¬ p ∣ a j) ∧
      (∀ q, 0 < q → q < p → ∃ j, 1 ≤ j ∧ j < m ∧ q ∣ a j) ∧
      a (m + 1) = p := by
  classical
  set m := Nat.find hex
  have hspec : 1 ≤ m ∧ p ∣ a m := Nat.find_spec hex
  have hmin : ∀ j, j < m → ¬ (1 ≤ j ∧ p ∣ a j) := fun j hj => Nat.find_min hex hj
  have hm3 : 3 ≤ m := by
    by_contra hlt
    have hm_cases : m = 1 ∨ m = 2 := by omega
    rcases hm_cases with hm1 | hm2
    · have h1 : p ∣ 1 := by simpa [hm1, a] using hspec.2
      exact hp.ne_one (Nat.dvd_one.mp h1)
    · have h2 : p ∣ 2 := by simpa only [hm2, show a 2 = 2 by decide] using hspec.2
      exact hp2 (((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left hp.ne_one)
  have hm_sub : m - 3 + 3 = m := by omega
  have hm_sub2 : m - 3 + 2 = m - 1 := by omega
  have hm_sub1 : m - 3 + 1 = m - 2 := by omega
  obtain ⟨l, hl⟩ := seqList_head_pair (m - 3)
  rw [hm_sub2, hm_sub1] at hl
  obtain ⟨x, y, l0, hl0, hx1⟩ := pair_form (m - 3)
  have hx_eq : x = a (m - 1) := (List.cons.inj (hl0.symm.trans hl)).1
  have ha1_gt : 1 < a (m - 1) := hx_eq ▸ hx1
  obtain ⟨r, hr1, hrsq, hrdvd, hnxt⟩ := sq_choice ha1_gt (y := a (m - 2)) l
  obtain ⟨t, ht0, hft, _, hminimal⟩ := first_spec (by omega : 0 < r) (a (m - 1) :: a (m - 2) :: l)
  have ham_eq : a m = r * t := by
    have hstep := step_value (m - 3)
    rw [hm_sub, hl, hnxt, hft] at hstep
    exact hstep
  have hndvd_prev : ¬ p ∣ a (m - 1) := fun h => hmin (m - 1) (by omega) ⟨by omega, h⟩
  have hndvd_r : ¬ p ∣ r := fun h => hndvd_prev (dvd_trans h hrdvd)
  have hpt : p ∣ t := (hp.dvd_mul.mp (ham_eq ▸ hspec.2)).resolve_left hndvd_r
  have hple : p ≤ t := Nat.le_of_dvd ht0 hpt
  have hteq : t = p := by
    by_contra hne
    have hlt : p < t := by omega
    have hmem : r * p ∈ seqList (m - 3) := by
      rw [hl]
      exact hminimal p hp.pos hlt
    obtain ⟨j, hj1, hjb, haj⟩ := history_index hmem
    exact hmin j (by omega) ⟨hj1, ⟨r, by rw [haj, mul_comm]⟩⟩
  subst t
  have hsmaller : ∀ q, 0 < q → q < p → ∃ j, 1 ≤ j ∧ j < m ∧ q ∣ a j := by
    intro q hq0 hqp
    have hmem : r * q ∈ seqList (m - 3) := by
      rw [hl]
      exact hminimal q hq0 hqp
    obtain ⟨j, hj1, hjb, haj⟩ := history_index hmem
    exact ⟨j, hj1, by omega, ⟨r, by rw [haj, mul_comm]⟩⟩
  have ham1 : a (m + 1) = p := by
    have hstep : a (m + 1) = nxt (seqList (m - 2)) := by
      have h := step_value (m - 2)
      rwa [show m - 2 + 3 = m + 1 by omega] at h
    obtain ⟨l', hl'⟩ := seqList_head_pair (m - 2)
    rw [show m - 2 + 2 = m by omega, show m - 2 + 1 = m - 1 by omega] at hl'
    have hnxt_p : nxt (seqList (m - 2)) = firstNew p (seqList (m - 2)) := by
      rw [hl']
      refine nxt_of_unique_cand (pos_term (by omega : 0 < m)) hp ⟨r, by rw [ham_eq, mul_comm]⟩ hndvd_prev ?_
      intro q hq hqam hqndvd
      rw [ham_eq] at hqam
      have hqnr : ¬ q ∣ r := fun h => hqndvd (dvd_trans h hrdvd)
      have hqp : q ∣ p := (hq.dvd_mul.mp hqam).resolve_left hqnr
      exact ((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one
    have hp_not_mem : p ∉ seqList (m - 2) := by
      intro hmem
      obtain ⟨j, hj1, hjb, haj⟩ := history_index hmem
      by_cases hjm : j < m
      · exact hmin j hjm ⟨hj1, ⟨1, by rw [haj, mul_one]⟩⟩
      · have hjeq : j = m := by omega
        subst hjeq
        have h1 : r * p = 1 * p := by rw [← ham_eq, haj, one_mul]
        have hr_eq : r = 1 := Nat.eq_of_mul_eq_mul_right hp.pos h1
        omega
    obtain ⟨u, hu0, hfu, _, humin⟩ := first_spec hp.pos (seqList (m - 2))
    have hu1 : u = 1 := by
      by_contra hne
      have hmem : p * 1 ∈ seqList (m - 2) := humin 1 (by omega) (by omega)
      rw [mul_one] at hmem
      exact hp_not_mem hmem
    rw [hstep, hnxt_p, hfu, hu1, mul_one]
  exact ⟨m, hm3, fun j hj1 hjm hpd => hmin j hjm ⟨hj1, hpd⟩, hsmaller, ham1⟩

private theorem exists_prime_dvd (p : ℕ) (hp : p.Prime) : ∃ i, 1 ≤ i ∧ p ∣ a i := by
  classical
  by_contra hnone
  push_neg at hnone
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hnone 2 (by decide) (by decide : 2 ∣ a 2)
  have hno_ge : ∀ q, q.Prime → p ≤ q → ∀ i, 1 ≤ i → ¬ q ∣ a i := by
    intro q hq hpq i hi hqd
    by_cases hqp : q = p
    · subst hqp
      exact hnone i hi hqd
    · have hlt : p < q := by omega
      have hq2 : q ≠ 2 := by
        have := hp.two_le
        omega
      obtain ⟨_, _, _, hsmaller, _⟩ := first_div_spec hq hq2 ⟨i, hi, hqd⟩
      obtain ⟨j, hj1, _, hjp⟩ := hsmaller p hp.pos hlt
      exact hnone j hj1 hjp
  let P := (Finset.range p).filter Nat.Prime
  let R := P.prod id
  have hRpos : 0 < R := by
    refine Finset.prod_pos ?_
    intro q hq
    exact (Finset.mem_filter.mp hq).2.pos
  have hbound : ∀ n, 3 ≤ n → a n < R * p := by
    intro n hn
    obtain ⟨x, y, l, hl, hx1⟩ := pair_form (n - 3)
    obtain ⟨l', hl'⟩ := seqList_head_pair (n - 3)
    have hx_eq : x = a (n - 1) := by
      have := hl.symm.trans hl'
      rw [show n - 3 + 2 = n - 1 by omega] at this
      exact (List.cons.inj this).1
    obtain ⟨r, hr1, hrsq, hrdvd, hnxt⟩ := sq_choice hx1 (y := y) l
    obtain ⟨t, ht0, hft, _, hminimal⟩ := first_spec (by omega : 0 < r) (x :: y :: l)
    have han : a n = r * t := by
      have hstep := step_value (n - 3)
      rw [show n - 3 + 3 = n by omega, hl, hnxt, hft] at hstep
      exact hstep
    have hr_le : r ≤ R := by
      refine Nat.le_of_dvd hRpos (squarefree_dvd_prod ?_ hrsq (by omega) ?_)
      · intro q hq
        exact (Finset.mem_filter.mp hq).2
      · intro q hq hqr
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hq⟩
        by_contra hge
        have hqge : p ≤ q := by omega
        exact hno_ge q hq hqge (n - 1) (by omega) (dvd_trans hqr (hx_eq ▸ hrdvd))
    have ht_lt : t < p := by
      by_contra hge
      by_cases htp : t = p
      · subst htp
        exact hnone n (by omega) ⟨r, by rw [han, mul_comm]⟩
      · have hlt : p < t := by omega
        have hmem : r * p ∈ seqList (n - 3) := by
          rw [hl]
          exact hminimal p hp.pos hlt
        obtain ⟨j, hj1, _, haj⟩ := history_index hmem
        exact hnone j hj1 ⟨r, by rw [haj, mul_comm]⟩
    rw [han]
    calc r * t ≤ R * t := Nat.mul_le_mul_right t hr_le
      _ < R * p := Nat.mul_lt_mul_of_pos_left ht_lt hRpos
  let f : ℕ → ℕ := fun i => a (i + 3)
  have hinj : Function.Injective f := by
    intro i j hij
    have h := positive_inj (by omega : 0 < i + 3) (by omega : 0 < j + 3) hij
    omega
  have hsub : (Finset.range (R * p + 1)).image f ⊆ Finset.range (R * p) := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_range.mpr (hbound (i + 3) (by omega))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range, Finset.card_range] at hcard
  omega

end OMA.Proof_oeis_a357994_R1_H1

open OMA.S_oeis_a357994 Sycamore357994 OMA.Proof_oeis_a357994_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a357994_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro p hp
    by_cases hp2 : p = 2
    · subst hp2
      exact ⟨2, by decide, by decide⟩
    · obtain ⟨m, hm3, _, _, ham1⟩ := first_div_spec hp hp2 (exists_prime_dvd p hp)
      exact ⟨m + 1, by omega, ham1⟩
  · intro p q hp hq hpq i j hi hj hai haj
    have hq2 : q ≠ 2 := by
      have := hp.two_le
      omega
    obtain ⟨mq, hmq3, _, hsmallerq, hamq1⟩ := first_div_spec hq hq2 (exists_prime_dvd q hq)
    have hjeq : j = mq + 1 :=
      positive_inj (by omega) (by omega) (haj.trans hamq1.symm)
    by_cases hp2 : p = 2
    · subst hp2
      have hieq : i = 2 :=
        positive_inj (by omega) (by decide) (hai.trans (by decide : 2 = a 2))
      omega
    · obtain ⟨mp, hmp3, hminp, _, hamp1⟩ := first_div_spec hp hp2 (exists_prime_dvd p hp)
      have hieq : i = mp + 1 :=
        positive_inj (by omega) (by omega) (hai.trans hamp1.symm)
      obtain ⟨j', hj'1, hj'lt, hj'dvd⟩ := hsmallerq p hp.pos hpq
      have hmp_le : mp ≤ j' := by
        by_contra hgt
        exact hminp j' hj'1 (by omega) hj'dvd
      omega
