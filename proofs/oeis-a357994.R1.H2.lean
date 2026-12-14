import OMAReductions.R_oeis_a357994_R1

namespace OMA.SycamoreH2

open OMA.S_oeis_a357994 Sycamore357994

private theorem history_succ (k : ℕ) :
    seqList (k + 1) = a (k + 3) :: seqList k := by
  rw [step_value, seqList]

private theorem first_le {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    {l : List ℕ} (hm : d * k ∉ l) : firstNew d l ≤ d * k := by
  obtain ⟨t, ht, he, hout, hmin⟩ := first_spec hd l
  have htk : t ≤ k := by
    by_contra! h
    exact hm (hmin k hk h)
  rw [he]
  exact Nat.mul_le_mul_left d htk

private theorem first_eq {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    {l : List ℕ} (hm : d * k ∉ l)
    (hprev : ∀ t, 0 < t → t < k → d * t ∈ l) :
    firstNew d l = d * k := by
  obtain ⟨t, ht, he, hout, hmin⟩ := first_spec hd l
  have htk : t ≤ k := by
    by_contra! h
    exact hm (hmin k hk h)
  have hkt : k ≤ t := by
    by_contra! h
    exact hout (hprev t ht h)
  rw [he, Nat.le_antisymm htk hkt]

private theorem fold_constant (l : List ℕ) (v : ℕ)
    (h : ∀ x ∈ l, x = v) :
    l.foldr max 0 = if l = [] then 0 else v := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hb : b = v := h b (by simp)
    have ht : ∀ x ∈ l, x = v := fun x hx => h x (by simp [hx])
    rw [List.foldr_cons, hb, ih ht]
    by_cases he : l = [] <;> simp [he]

private theorem nxt_unique {x y p : ℕ} (hx : 0 < x) (hp : p.Prime)
    (hpx : p ∣ x) (hpy : ¬ p ∣ y)
    (hu : ∀ q, q.Prime → q ∣ x → (¬ q ∣ y) → q = p)
    (l : List ℕ) :
    nxt (x :: y :: l) = firstNew p (x :: y :: l) := by
  let c := (List.range (x + 1)).filter
    (fun q => decide (q.Prime ∧ q ∣ x ∧ ¬ q ∣ y))
  have hmem : p ∈ c := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr (by have := Nat.le_of_dvd hx hpx; omega),
      by simp [hp, hpx, hpy]⟩
  have hc : c ≠ [] := by
    intro he
    simpa [he] using hmem
  let vs := c.map (fun q => firstNew q (x :: y :: l))
  have hvs : vs ≠ [] := by simpa [vs] using hc
  have hall : ∀ v ∈ vs, v = firstNew p (x :: y :: l) := by
    intro v hv
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
    have hq' : q.Prime ∧ q ∣ x ∧ ¬ q ∣ y :=
      of_decide_eq_true (List.mem_filter.mp hq).2
    rw [hu q hq'.1 hq'.2.1 hq'.2.2]
  change (if c.isEmpty then _ else vs.foldr max 0) = _
  simp [List.isEmpty_iff, hc, fold_constant vs _ hall, hvs]

private theorem nxt_prime_of_dvd {p y : ℕ} (hp : p.Prime) (hpy : p ∣ y)
    (l : List ℕ) :
    nxt (p :: y :: l) = firstNew p (p :: y :: l) := by
  let c := (List.range (p + 1)).filter
    (fun q => decide (q.Prime ∧ q ∣ p ∧ ¬ q ∣ y))
  have hc : c = [] := by
    cases he : c with
    | nil => rfl
    | cons q t =>
      have hq : q ∈ c := by rw [he]; simp
      have hq' : q.Prime ∧ q ∣ p ∧ ¬ q ∣ y :=
        of_decide_eq_true (List.mem_filter.mp hq).2
      rcases (Nat.dvd_prime hp).mp hq'.2.1 with h | h
      · exact (hq'.1.ne_one h).elim
      · exact (hq'.2.2 (h.symm ▸ hpy)).elim
  change (if c.isEmpty then _ else _) = _
  have hpfs : p.primeFactors = {p} := by
    ext q
    simp only [Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hdiv, _⟩
      exact ((Nat.dvd_prime hp).mp hdiv).resolve_left hq.ne_one
    · intro hq
      rw [hq]
      exact ⟨hp, dvd_refl p, hp.ne_zero⟩
  simp [hc, hpfs]

private theorem first_div_spec {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hex : ∃ i, 1 ≤ i ∧ p ∣ a i) :
    ∃ m, 3 ≤ m ∧ (∀ j, 1 ≤ j → j < m → ¬ p ∣ a j) ∧
      ∃ r, 1 < r ∧ Squarefree r ∧ r ∣ a (m - 1) ∧
        a m = firstNew r (seqList (m - 3)) ∧ a m = r * p ∧ a (m + 1) = p := by
  let m := Nat.find hex
  have hm : 1 ≤ m ∧ p ∣ a m := Nat.find_spec hex
  have hprev : ∀ j, 1 ≤ j → j < m → ¬ p ∣ a j := by
    intro j hj hjm hd
    have h : m ≤ j := Nat.find_min' hex ⟨hj, hd⟩
    omega
  have hm1 : m ≠ 1 := by
    intro h
    have hd := hm.2
    rw [h, show a 1 = 1 by decide] at hd
    exact hp.ne_one (Nat.dvd_one.mp hd)
  have hm2 : m ≠ 2 := by
    intro h
    have hd := hm.2
    rw [h, show a 2 = 2 by decide] at hd
    exact ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp hd).elim hp.ne_one hp2
  have hm3 : 3 ≤ m := by omega
  obtain ⟨x, y, l, hl, hx⟩ := pair_form (m - 3)
  have hxval : a (m - 1) = x := by
    simp [a, show m - 1 ≠ 1 by omega, show m - 1 ≠ 0 by omega,
      show m - 1 - 2 = m - 3 by omega, hl]
  have hpx : ¬ p ∣ x := by
    rw [← hxval]
    exact hprev (m - 1) (by omega) (by omega)
  obtain ⟨r, hr, hsq, hrx, hsel⟩ := sq_choice hx (y := y) l
  have hf : a m = firstNew r (seqList (m - 3)) := by
    have h := step_value (m - 3)
    rw [Nat.sub_add_cancel hm3, hl, hsel] at h
    simpa only [hl] using h
  obtain ⟨t, ht, he, hout, hmin⟩ :=
    first_spec (by omega : 0 < r) (seqList (m - 3))
  have hval : a m = r * t := hf.trans he
  have hpt : p ∣ t := by
    have hd : p ∣ r * t := hval ▸ hm.2
    exact (hp.dvd_mul.mp hd).resolve_left (fun h => hpx (dvd_trans h hrx))
  have hpt' : p ≤ t := Nat.le_of_dvd ht hpt
  have htp : t ≤ p := by
    by_contra! h
    obtain ⟨j, hj, hjb, hjval⟩ := history_index (hmin p hp.pos h)
    apply hprev j hj (by omega)
    rw [hjval]
    exact ⟨r, Nat.mul_comm r p⟩
  have hval' : a m = r * p := by
    simpa only [Nat.le_antisymm htp hpt'] using hval
  have hs : seqList (m - 2) = (r * p) :: x :: y :: l := by
    rw [show m - 2 = (m - 3) + 1 by omega, history_succ,
      Nat.sub_add_cancel hm3, hval', hl]
  have hsel' : nxt ((r * p) :: x :: y :: l) =
      firstNew p ((r * p) :: x :: y :: l) := by
    apply nxt_unique (Nat.mul_pos (by omega) hp.pos) hp
      (show p ∣ r * p from ⟨r, Nat.mul_comm r p⟩) hpx
    intro q hq hqr hqx
    have hqp := (hq.dvd_mul.mp hqr).resolve_left (fun h => hqx (dvd_trans h hrx))
    exact ((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one
  have hpout : p * 1 ∉ seqList (m - 2) := by
    intro hin
    obtain ⟨j, hj, hjb, hjval⟩ := history_index hin
    have hjp : a j = p := by simpa using hjval
    have hjm : j ≤ m := by omega
    rcases lt_or_eq_of_le hjm with hjm | rfl
    · exact hprev j hj hjm (hjp.symm ▸ dvd_refl p)
    · have h := Nat.eq_of_mul_eq_mul_left hp.pos
        (calc
          p * r = r * p := Nat.mul_comm p r
          _ = a m := hval'.symm
          _ = p := hjp
          _ = p * 1 := (Nat.mul_one p).symm)
      omega
  have hpfirst : firstNew p (seqList (m - 2)) = p := by
    simpa using first_eq hp.pos (by decide : 0 < (1 : ℕ)) hpout
      (fun _ ht' hlt => by omega)
  have hnext := step_value (m - 2)
  rw [show m - 2 + 3 = m + 1 by omega, hs, hsel', ← hs, hpfirst] at hnext
  exact ⟨m, hm3, hprev, r, hr, hsq, hxval.symm ▸ hrx, hf, hval', hnext⟩

private theorem dvd_factorial_power (P r : ℕ) (hr : 0 < r)
    (h : ∀ q, q.Prime → q ∣ r → q < P) :
    ∃ e : ℕ, 0 < e ∧ r ∣ P.factorial ^ e := by
  refine Nat.strongRecOn
    (motive := fun n => 0 < n → (∀ q, q.Prime → q ∣ n → q < P) →
      ∃ e : ℕ, 0 < e ∧ n ∣ P.factorial ^ e) r ?_ hr h
  intro n ih hn hall
  by_cases hn1 : n = 1
  · subst n
    exact ⟨1, by decide, one_dvd _⟩
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hn1
  have hqfac : q ∣ P.factorial :=
    Nat.dvd_factorial hq.pos (Nat.le_of_lt (hall q hq hd))
  obtain ⟨s, hs⟩ := hd
  have hspos : 0 < s := by
    by_contra! hh
    have hz : s = 0 := by omega
    simp [hs, hz] at hn
  have hsn : s < n := by
    rw [hs]
    simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hq.one_lt hspos
  obtain ⟨e, he, hed⟩ := ih s hsn hspos (by
    intro z hz hzs
    exact hall z hz (dvd_trans hzs ⟨q, hs.trans (Nat.mul_comm q s)⟩))
  refine ⟨e + 1, by omega, ?_⟩
  rw [hs, pow_succ']
  exact mul_dvd_mul hqfac hed

private theorem no_bounded_injection (B : ℕ) (f : ℕ → ℕ)
    (hf : Function.Injective f) (hb : ∀ i, f i ≤ B) : False := by
  have hsub : (Finset.range (B + 2)).image f ⊆ Finset.range (B + 1) := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_range.mpr (by have := hb i; omega)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf, Finset.card_range, Finset.card_range] at hc
  omega

private theorem exists_prime_dvd {p : ℕ} (hp : p.Prime) :
    ∃ i, 1 ≤ i ∧ p ∣ a i := by
  by_contra hnone
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    exact hnone ⟨2, by decide, by decide⟩
  have hpl : 2 < p := by have := hp.two_le; omega
  have hsmall : ∀ q, q.Prime → (∃ i, 1 ≤ i ∧ q ∣ a i) → q < p := by
    intro q hq hh
    by_contra! hle
    by_cases he : q = p
    · subst q
      exact hnone hh
    have hpq : p < q := by omega
    obtain ⟨m, hm, _, r, hr, _, _, hf, hv, _⟩ :=
      first_div_spec hq (by omega) hh
    obtain ⟨t, ht, htval, _, hmin⟩ :=
      first_spec (by omega : 0 < r) (seqList (m - 3))
    have htq : t = q :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) (htval.symm.trans (hf.symm.trans hv))
    obtain ⟨j, hj, _, hjval⟩ := history_index (hmin p hp.pos (by omega : p < t))
    apply hnone
    refine ⟨j, hj, ?_⟩
    rw [hjval]
    exact ⟨r, Nat.mul_comm r p⟩
  apply no_bounded_injection (p.factorial * p) (fun k => a (k + 3))
  · intro i j hij
    have he : i + 3 = j + 3 := positive_inj (by omega) (by omega) hij
    omega
  · intro k
    obtain ⟨x, y, l, hl, hx⟩ := pair_form k
    obtain ⟨r, hr, hsq, hrx, hsel⟩ := sq_choice hx (y := y) l
    have hxin : x ∈ seqList k := by rw [hl]; simp
    obtain ⟨i, hi, _, hix⟩ := history_index hxin
    obtain ⟨e, he, hed⟩ := dvd_factorial_power p r (by omega) (by
      intro q hq hqr
      exact hsmall q hq ⟨i, hi, hix.symm ▸ dvd_trans hqr hrx⟩)
    have hrd : r ∣ p.factorial := (hsq.dvd_pow_iff_dvd (by omega : e ≠ 0)).mp hed
    have hrle : r ≤ p.factorial := Nat.le_of_dvd (Nat.factorial_pos p) hrd
    have hout : r * p ∉ seqList k := by
      intro hin
      obtain ⟨j, hj, _, hjval⟩ := history_index hin
      apply hnone
      refine ⟨j, hj, ?_⟩
      rw [hjval]
      exact ⟨r, Nat.mul_comm r p⟩
    have hbound := first_le (by omega : 0 < r) hp.pos hout
    rw [hl] at hbound
    rw [step_value, hl, hsel]
    exact hbound.trans (Nat.mul_le_mul_right p hrle)

private theorem bounded_after_prime {k p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hkp : k < p) (hb : ∀ u, firstNew 2 (seqList u) ≤ 2 * k) :
    ∃ m, 3 ≤ m ∧ a (m + 1) = p ∧ a (m + 3) ≤ 2 * k := by
  obtain ⟨m, hm, hprev, r, hr, _, _, hf, hv, hpnext⟩ :=
    first_div_spec hp hp2 (exists_prime_dvd hp)
  have hr2 : r ≠ 2 := by
    intro he
    have hh := hv.symm.trans hf
    rw [he] at hh
    have h := (hb (m - 3))
    rw [← hh] at h
    omega
  have hout : p * 2 ∉ seqList (m - 1) := by
    intro hin
    obtain ⟨j, hj, hjb, hjval⟩ := history_index hin
    by_cases hjm : j < m
    · exact hprev j hj hjm (hjval.symm ▸ (show p ∣ p * 2 from ⟨2, rfl⟩))
    by_cases he : j = m
    · rw [he] at hjval
      apply hr2
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      exact (Nat.mul_comm p r).trans (hv.symm.trans hjval)
    · have he' : j = m + 1 := by omega
      rw [he', hpnext] at hjval
      have := hp.pos
      omega
  have hs₁ : seqList (m - 2) = (r * p) :: seqList (m - 3) := by
    rw [show m - 2 = (m - 3) + 1 by omega, history_succ, Nat.sub_add_cancel hm, hv]
  have hs₂ : seqList (m - 1) = p :: (r * p) :: seqList (m - 3) := by
    rw [show m - 1 = (m - 2) + 1 by omega, history_succ,
      show m - 2 + 3 = m + 1 by omega, hpnext, hs₁]
  have hfirst : firstNew p (seqList (m - 1)) = 2 * p := by
    rw [Nat.mul_comm 2 p]
    apply first_eq hp.pos (by decide) hout
    intro t ht hlt
    have he : t = 1 := by omega
    simp [he, hs₂]
  have hstep := step_value (m - 1)
  rw [show m - 1 + 3 = m + 2 by omega, hs₂,
    nxt_prime_of_dvd hp (show p ∣ r * p from ⟨r, Nat.mul_comm r p⟩),
    ← hs₂, hfirst] at hstep
  have hs₃ : seqList m = (2 * p) :: p :: (r * p) :: seqList (m - 3) := by
    calc
      seqList m = seqList ((m - 1) + 1) := by rw [show m - 1 + 1 = m by omega]
      _ = _ := by
        rw [history_succ, show m - 1 + 3 = m + 2 by omega, hstep, hs₂]
  have hnot : ¬ 2 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with he | he
    · omega
    · exact hp2 he.symm
  have hsel : nxt (seqList m) = firstNew 2 (seqList m) := by
    rw [hs₃]
    apply nxt_unique (Nat.mul_pos (by decide) hp.pos) (by decide : Nat.Prime 2)
      (show 2 ∣ 2 * p from ⟨p, rfl⟩) hnot
    intro q hq hd hqp
    exact ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp
      ((hq.dvd_mul.mp hd).resolve_right hqp)).resolve_left hq.ne_one
  exact ⟨m, hm, hpnext, (by rw [step_value m, hsel]; exact hb m)⟩

private theorem prime_above (b : ℕ) : ∃ p, b < p ∧ p.Prime := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (b + 1)
  exact ⟨p, by omega, hprime⟩

private noncomputable def nextPrime (b : ℕ) : ℕ := Nat.find (prime_above b)

private theorem nextPrime_spec (b : ℕ) : b < nextPrime b ∧ (nextPrime b).Prime :=
  Nat.find_spec (prime_above b)

private noncomputable def primeChain (b : ℕ) : ℕ → ℕ
  | 0 => nextPrime b
  | i + 1 => nextPrime (primeChain b i)

private theorem primeChain_spec (b i : ℕ) :
    b < primeChain b i ∧ (primeChain b i).Prime := by
  induction i with
  | zero => exact nextPrime_spec b
  | succ i ih =>
    exact ⟨ih.1.trans (nextPrime_spec (primeChain b i)).1,
      (nextPrime_spec (primeChain b i)).2⟩

private theorem primeChain_strictMono (b : ℕ) : StrictMono (primeChain b) :=
  strictMono_nat_of_lt_succ (fun i => (nextPrime_spec (primeChain b i)).1)

theorem evens : OMA.R_oeis_a357994_R1.H2 := by
  intro m hm hd
  obtain ⟨k, rfl⟩ := hd
  have hk : 0 < k := by omega
  by_contra hmiss
  have hb (u : ℕ) : firstNew 2 (seqList u) ≤ 2 * k := by
    apply first_le (by decide) hk
    intro hmem
    obtain ⟨j, hj, _, hjval⟩ := history_index hmem
    exact hmiss ⟨j, hj, hjval⟩
  let b := max k 2
  have hex (i : ℕ) :
      ∃ j, 3 ≤ j ∧ a (j + 1) = primeChain b i ∧ a (j + 3) ≤ 2 * k := by
    obtain ⟨hlt, hp⟩ := primeChain_spec b i
    have hk' : k ≤ b := le_max_left _ _
    have h2' : 2 ≤ b := le_max_right _ _
    exact bounded_after_prime hp (by omega) (by omega) hb
  choose j hj hpj hbj using hex
  apply no_bounded_injection (2 * k) (fun i => a (j i + 3))
  · intro i t he
    have h₁ : j i + 3 = j t + 3 := positive_inj (by omega) (by omega) he
    have h₂ : j i + 1 = j t + 1 := by omega
    apply (primeChain_strictMono b).injective
    rw [← hpj i, ← hpj t, h₂]
  · exact hbj

end OMA.SycamoreH2

theorem OMA.solution : OMA.R_oeis_a357994_R1.H2 := by
  exact OMA.SycamoreH2.evens
