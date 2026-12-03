import OMAStatements.S_oeis_a379440

/-!
# OEIS A379440: prime-neighbor pattern and remaining coverage

For every prime term p > 2, the preceding term is p² and the following
term is 2p². The recurrence is well defined, positive, and injective.
Coverage of integers with two distinct prime factors forces every prime
power to occur. The residual conditions partition coverage of integers
with at least two distinct prime factors.

Source: https://oeis.org/A379440 (Scott R. Shannon).
Credit: @SudharsanAnimations for the statement.
-/

namespace A379440

open OMA.S_oeis_a379440

private lemma primeFactors_prime {p : ℕ} (hp : p.Prime) : p.primeFactors = {p} := by
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hd⟩
    exact ((Nat.dvd_prime hp).mp hd.1).resolve_left hq.ne_one
  · rintro rfl
    exact ⟨hp, dvd_rfl, hp.ne_zero⟩

private lemma powFac {p k : ℕ} (hp : p.Prime) : (p ^ k).factorization p = k := by
  simp [hp.factorization_pow]

private lemma adm_pow {p h k : ℕ} (hp : p.Prime) (hk : 0 < k) (hd : p ∣ h)
    (he : ((k : ℤ) - h.factorization p).natAbs = 1) : Adm h (p ^ k) := by
  refine ⟨pow_pos hp.pos _, ?_, ?_⟩
  · intro hg
    have := Nat.dvd_gcd (dvd_pow_self p hk.ne') hd
    rw [hg] at this
    exact hp.ne_one (Nat.dvd_one.mp this)
  · intro q hq
    rw [Nat.primeFactors_pow p hk.ne', primeFactors_prime hp, Finset.mem_singleton] at hq
    subst q
    rw [powFac hp]
    exact he

private lemma adm_extend {L : List ℕ} (hh : 1 < L.headD 0) :
    ∃ m : ℕ, m ∉ L ∧ Adm (L.headD 0) m := by
  let h := L.headD 0
  obtain ⟨p, hp, hpH⟩ := Nat.exists_prime_and_dvd (show h ≠ 1 by exact hh.ne')
  obtain ⟨q, hqL, hq⟩ := Nat.exists_infinite_primes (L.sum + h + 1)
  have hqp : q ≠ p := by
    have := Nat.le_of_dvd (show 0 < h by omega) hpH
    omega
  have hqh : ¬ q ∣ h := fun hd => by
    have := Nat.le_of_dvd (show 0 < h by omega) hd
    omega
  let k := h.factorization p + 1
  let m := p ^ k * q
  have hk : k ≠ 0 := by simp [k]
  have hm : 0 < m := Nat.mul_pos (pow_pos hp.pos _) hq.pos
  refine ⟨m, ?_, hm, ?_, ?_⟩
  · intro hmem
    have hmL : m ≤ L.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) m hmem
    have hqm : q ∣ m := dvd_mul_left q _
    have := Nat.le_of_dvd hm hqm
    omega
  · intro hg
    have hd : p ∣ m := (dvd_pow_self p hk).trans (dvd_mul_right _ _)
    have := Nat.dvd_gcd hd hpH
    rw [hg] at this
    exact hp.ne_one (Nat.dvd_one.mp this)
  · intro r hr
    have hf : m.factorization = (Finsupp.single p k) + Finsupp.single q 1 := by
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero, hp.factorization_pow]
      simpa using congrArg ((Finsupp.single p k) + ·) (hq.factorization_pow (k := 1))
    rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero,
      Nat.primeFactors_pow p hk, primeFactors_prime hp, primeFactors_prime hq] at hr
    rcases Finset.mem_union.mp hr with hr | hr
    · have hr' := Finset.mem_singleton.mp hr
      subst r
      change ((m.factorization p : ℤ) - h.factorization p).natAbs = 1
      simp [hf, hqp.symm, k]
    · have hr' := Finset.mem_singleton.mp hr
      subst r
      change ((m.factorization q : ℤ) - h.factorization q).natAbs = 1
      simp [hf, hqp, Nat.factorization_eq_zero_of_not_dvd hqh]

private lemma next_least {L : List ℕ} (hh : 1 < L.headD 0) :
    IsLeast {m : ℕ | m ∉ L ∧ Adm (L.headD 0) m} (next L) :=
  Nat.sInf_mem (adm_extend hh) |>.elim fun hnew hadm =>
    ⟨⟨hnew, hadm⟩, fun _ h => Nat.sInf_le h⟩

private lemma core (k : ℕ) : 1 < (terms k).headD 0 ∧ (terms k).Nodup := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hnew, hpos, hg, _⟩ := (next_least ih.1).1
    have hh : 1 < next (terms k) := by
      by_contra! h
      have he : next (terms k) = 1 := by omega
      exact hg (by simp [he])
    simpa [terms] using And.intro hh (List.nodup_cons.mpr ⟨hnew, ih.2⟩)

private lemma term_head (k : ℕ) : a (k + 2) = (terms k).headD 0 := by
  by_cases hk : k = 0
  · subst k
    rfl
  · simp [a, show ¬ k + 2 ≤ 2 by omega]

private lemma head_mem (k : ℕ) : (terms k).headD 0 ∈ terms k := by
  cases k <;> simp [terms]

private lemma term_mem (i k : ℕ) (hi : 1 ≤ i) (hik : i ≤ k + 2) : a i ∈ terms k := by
  induction k with
  | zero => interval_cases i <;> decide
  | succ k ih =>
    by_cases h : i ≤ k + 2
    · simp [terms, ih h]
    · have he : i = k + 1 + 2 := by omega
      rw [he, term_head]
      exact head_mem _

private lemma mem_term (k m : ℕ) (hm : m ∈ terms k) : ∃ i, 1 ≤ i ∧ i ≤ k + 2 ∧ a i = m := by
  induction k with
  | zero =>
    rcases (show m = 2 ∨ m = 1 by simpa [terms] using hm) with rfl | rfl
    · exact ⟨2, by decide, by decide, rfl⟩
    · exact ⟨1, by decide, by decide, rfl⟩
  | succ k ih =>
    rw [terms, List.mem_cons] at hm
    rcases hm with he | hm
    · refine ⟨k + 1 + 2, by omega, by omega, ?_⟩
      rw [term_head, terms]
      simpa using he.symm
    · obtain ⟨i, hi, hik, he⟩ := ih hm
      exact ⟨i, hi, by omega, he⟩

private lemma term_pos (i : ℕ) (hi : 1 ≤ i) : 0 < a i := by
  by_cases h : i = 1
  · subst i
    decide
  · have he : i = (i - 2) + 2 := by omega
    rw [he, term_head]
    exact Nat.zero_lt_of_lt (core _).1

private lemma term_inj : Set.InjOn a (Set.Ici 1) := by
  intro i hi j hj hij
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  suffices contra : ∀ u v : ℕ, 1 ≤ u → u < v → a u ≠ a v by
    rcases lt_trichotomy i j with h | h | h
    · exact (contra i j hi h hij).elim
    · exact h
    · exact (contra j i hj h hij.symm).elim
  intro u v hu huv he
  by_cases h : v = 2
  · have : u = 1 := by omega
    subst u v
    contradiction
  · have hv : v = (v - 3 + 1) + 2 := by omega
    have hm := term_mem u (v - 3) hu (by omega)
    have hf : a v = next (terms (v - 3)) := by
      conv_lhs => rw [hv, term_head, terms]
      rfl
    rw [he, hf] at hm
    exact (next_least (core (v - 3)).1).1.1 hm

private lemma prime_dvd_pow {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : q ∣ p ^ k) : q = p :=
  ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one

private lemma least_p_after {p k : ℕ} (hp : p.Prime)
    (hfac : (terms k).headD 0 = p ^ 2) (hnew : p ∉ terms k) : next (terms k) = p := by
  have hadm : Adm ((terms k).headD 0) p := by
    rw [hfac]
    simpa only [pow_one] using adm_pow hp (k := 1) (by decide) (dvd_pow_self p (by decide : 2 ≠ 0))
      (by rw [powFac hp]; decide)
  have hleast := next_least (core k).1
  apply le_antisymm (hleast.2 ⟨hnew, hadm⟩)
  have h := hleast.1.2
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd h.2.1
  have hqH := hd.trans (Nat.gcd_dvd_right _ _)
  rw [hfac] at hqH
  rw [prime_dvd_pow hp hq hqH] at hd
  exact Nat.le_of_dvd h.1 (hd.trans (Nat.gcd_dvd_left _ _))

private lemma vtwo_pure {p k : ℕ} (hp : p.Prime) (h2 : 2 < p) (hnew : p ∉ terms k) :
    ∀ m ∈ terms k, m.factorization p = 2 → m = p ^ 2 ∧ m = (terms k).headD 0 := by
  induction k with
  | zero =>
    intro m hm hf
    rcases (show m = 2 ∨ m = 1 by simpa [terms] using hm) with rfl | rfl
    · have : ¬p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
      simp [Nat.factorization_eq_zero_of_not_dvd this] at hf
    · simp at hf
  | succ k ih =>
    have ht : p ∉ terms k := fun h => hnew (by simp [terms, h])
    have hn : next (terms k) ≠ p := fun h => hnew (by simp [terms, h])
    have htail : ∀ m ∈ terms k, m.factorization p ≠ 2 := by
      intro m hm hf
      rcases ih ht _ hm hf with ⟨hpow, hhead⟩
      exact hn (least_p_after hp (hhead.symm.trans hpow) ht)
    intro m hm hf
    rw [terms, List.mem_cons] at hm
    rcases hm with rfl | hm
    · have hl := next_least (core k).1
      have hp2 : p ^ 2 ∣ next (terms k) :=
        (hp.pow_dvd_iff_le_factorization hl.1.2.1.ne').2 (by rw [hf])
      have hmem : p ∈ (next (terms k)).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2, hl.1.2.1.ne'⟩
      have hstep := hl.1.2.2.2 p hmem
      rw [hf] at hstep
      have hpos : 1 ≤ ((terms k).headD 0).factorization p := by omega
      have hD := (hp.dvd_iff_one_le_factorization (by have := (core k).1; omega)).2 hpos
      have hp2new : p ^ 2 ∉ terms k := by
        intro hm
        exact htail _ hm (powFac hp)
      exact ⟨le_antisymm (hl.2 ⟨hp2new, adm_pow hp (by decide) hD hstep⟩)
        (Nat.le_of_dvd hl.1.2.1 hp2), by simp [terms]⟩
    · exact (htail _ hm hf).elim

private lemma share_prime {m p : ℕ} (hp : p.Prime) (h : m.gcd p ≠ 1) : p ∣ m := by
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd h
  have hqp := ((Nat.dvd_prime hp).mp (hd.trans (Nat.gcd_dvd_right _ _))).resolve_left hq.ne_one
  simpa [hqp] using hd.trans (Nat.gcd_dvd_left m p)

private lemma vtwo_after_prime {m p : ℕ} (hp : p.Prime) (h : Adm p m) : m.factorization p = 2 := by
  have hd := share_prime hp h.2.1
  have hq := h.2.2 p (Nat.mem_primeFactors.mpr ⟨hp, hd, h.1.ne'⟩)
  rw [hp.factorization_self] at hq
  have hpos := (hp.dvd_iff_one_le_factorization h.1.ne').1 hd
  omega

private lemma vtwo_before_prime {m p : ℕ} (hp : p.Prime) (hm : m ≠ 0) (h : Adm m p) :
    m.factorization p = 2 := by
  have hd := share_prime hp (by simpa [Nat.gcd_comm] using h.2.1 : m.gcd p ≠ 1)
  have hq := h.2.2 p (Nat.mem_primeFactors.mpr ⟨hp, dvd_rfl, hp.ne_zero⟩)
  rw [hp.factorization_self] at hq
  have hpos := (hp.dvd_iff_one_le_factorization hm).1 hd
  omega

private lemma two_times_pow_fact {p : ℕ} (hp : p.Prime) :
    (2 * p ^ 2).factorization = Finsupp.single 2 1 + Finsupp.single p 2 := by
  rw [Nat.factorization_mul (by decide) (pow_ne_zero 2 hp.ne_zero), hp.factorization_pow]
  have hf : (2 : ℕ).factorization = Finsupp.single 2 1 := by
    simpa using Nat.prime_two.factorization_pow (k := 1)
  rw [hf]

private lemma adm_two_times_pow {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) : Adm p (2 * p ^ 2) := by
  have hd := (dvd_pow_self p (by decide : 2 ≠ 0)).trans (dvd_mul_left (p ^ 2) 2)
  have he : p ≠ 2 := by omega
  refine ⟨Nat.mul_pos (by decide) (pow_pos hp.pos _), ?_, ?_⟩
  · intro hg
    have hh := Nat.dvd_gcd hd (dvd_rfl : p ∣ p)
    rw [hg] at hh
    exact hp.ne_one (Nat.dvd_one.mp hh)
  · intro q hq
    rw [Nat.primeFactors_mul (by decide) (pow_ne_zero 2 hp.ne_zero),
      Nat.primeFactors_pow p (by decide), primeFactors_prime Nat.prime_two,
      primeFactors_prime hp, Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · have hf := Nat.factorization_eq_zero_of_not_dvd ((Nat.dvd_prime hp).not.mpr (by omega) : ¬ 2 ∣ p)
      simp [two_times_pow_fact hp, hf, he]
    · simp [two_times_pow_fact hp, hp.factorization_self, he.symm]

private lemma prime_pattern (n : ℕ) (hn : 1 ≤ n) (hp : (a n).Prime) (h2 : 2 < a n) :
    a (n - 1) = a n ^ 2 ∧ a (n + 1) = 2 * a n ^ 2 := by
  let p := a n
  have hp' : p.Prime := hp
  have h2' : 2 < p := h2
  have h3 : 3 ≤ n := by
    by_contra! hf
    interval_cases n <;> simp [a] at h2
  let k := n - 3
  have he : n = k + 1 + 2 := by omega
  have hp_next : next (terms k) = p := by
    dsimp [p]
    conv_rhs => rw [he, term_head, terms]
    rfl
  have hladm := (next_least (core k).1).1
  rw [hp_next] at hladm
  have hf := vtwo_before_prime hp' (by have := (core k).1; omega) hladm.2
  have hbefore : (terms k).headD 0 = p ^ 2 := (vtwo_pure hp' h2' hladm.1 _ (head_mem k) hf).1
  have hAfter : (terms (k + 1)).headD 0 = p := by simp [terms, hp_next]
  have hAfterNew : 2 * p ^ 2 ∉ terms (k + 1) := by
    intro hm
    rw [terms, hp_next, List.mem_cons] at hm
    rcases hm with hm | hm
    · have hsq : p ≤ p ^ 2 := Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self p (by decide))
      omega
    · have hfac : (2 * p ^ 2).factorization p = 2 := by
        rw [two_times_pow_fact hp']
        simp [show 2 ≠ p by omega]
      have hbad := (vtwo_pure hp' h2' hladm.1 _ hm hfac).1
      have hpos : 0 < p ^ 2 := pow_pos hp.pos _
      omega
  have hAfterLeast := next_least (core (k + 1)).1
  rw [hAfter] at hAfterLeast
  have hAfterEq : next (terms (k + 1)) = 2 * p ^ 2 := by
    apply le_antisymm (hAfterLeast.2 ⟨hAfterNew, adm_two_times_pow hp h2⟩)
    have hv := vtwo_after_prime hp' hAfterLeast.1.2
    obtain ⟨z, hz⟩ := (hp.pow_dvd_iff_le_factorization hAfterLeast.1.2.1.ne').2 (by rw [hv])
    have hz2 : 2 ≤ z := by
      by_contra! hz2
      interval_cases z
      · have hpos := hAfterLeast.1.2.1
        simp [hz] at hpos
      · have hm : p ^ 2 ∈ terms (k + 1) := by
          rw [← hbefore, terms]
          exact List.mem_cons_of_mem _ (head_mem k)
        simp [hz] at hAfterLeast
        exact hAfterLeast.1.1 hm
    rw [hz, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ hz2
  constructor
  · have hind : n - 1 = k + 2 := by omega
    rw [hind, term_head]
    exact hbefore
  · have hind : n + 1 = k + 1 + 1 + 2 := by omega
    rw [hind, term_head, terms]
    exact hAfterEq

private lemma missing_power {p e k : ℕ} (hp : p.Prime) (he : 2 ≤ e)
    (hm : p ^ e ∉ terms k) : ∀ x ∈ terms k, x.factorization p ≠ e := by
  induction k with
  | zero =>
    intro x hx hxe
    rcases (show x = 2 ∨ x = 1 by simpa [terms] using hx) with rfl | rfl
    · by_cases hp2 : p = 2
      · subst p
        rw [Nat.prime_two.factorization_self] at hxe
        omega
      · have hd : ¬ p ∣ 2 := fun h =>
          ((Nat.dvd_prime Nat.prime_two).mp h).elim hp.ne_one hp2
        rw [Nat.factorization_eq_zero_of_not_dvd hd] at hxe
        omega
    · simp at hxe
      omega
  | succ k ih =>
    have hn : p ^ e ∉ terms k := fun h => hm (by simp [terms, h])
    intro x hx hxe
    rw [terms, List.mem_cons] at hx
    rcases hx with rfl | hx
    · have hl := next_least (core k).1
      have hd : p ^ e ∣ next (terms k) :=
        (hp.pow_dvd_iff_le_factorization hl.1.2.1.ne').2 (by rw [hxe])
      have hmem : p ∈ (next (terms k)).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p (by omega : e ≠ 0)).trans hd,
          hl.1.2.1.ne'⟩
      have hstep := hl.1.2.2.2 p hmem
      rw [hxe] at hstep
      have hd' := (hp.dvd_iff_one_le_factorization (by have := (core k).1; omega)).2
        (by omega : 1 ≤ ((terms k).headD 0).factorization p)
      have heq := le_antisymm (hl.2 ⟨hn, adm_pow hp (by omega) hd' hstep⟩)
        (Nat.le_of_dvd hl.1.2.1 hd)
      exact hm (by simp [terms, heq])
    · exact ih hn _ hx hxe

private lemma power_occurs {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e)
    (h : ∀ m : ℕ, m.primeFactors.card = 2 → ∃ n, 1 ≤ n ∧ a n = m) :
    ∃ n, 1 ≤ n ∧ a n = p ^ e := by
  obtain ⟨q, hq, hqp⟩ : ∃ q : ℕ, q.Prime ∧ q ≠ p := by
    by_cases h : p = 2
    · exact ⟨3, by decide, by omega⟩
    · exact ⟨2, by decide, by omega⟩
  let m := p ^ e * q
  have hm : m.primeFactors.card = 2 := by
    dsimp [m]
    rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero,
      Nat.primeFactors_pow p (by omega), primeFactors_prime hp, primeFactors_prime hq]
    simp [Finset.singleton_union, hqp.symm]
  have hf : m.factorization p = e := by
    dsimp [m]
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero, Finsupp.add_apply, powFac hp]
    rw [Nat.factorization_eq_zero_of_not_dvd ((Nat.dvd_prime hq).not.mpr (by simp [hp.ne_one, hqp.symm])), add_zero]
  obtain ⟨i, hi, hei⟩ := h m hm
  have hmem : m ∈ terms i := hei ▸ term_mem i i hi (by omega)
  by_contra! hno
  have hnot : p ^ e ∉ terms i := by
    intro hmem'
    obtain ⟨j, hj, _, he'⟩ := mem_term i (p ^ e) hmem'
    exact hno j hj he'
  exact missing_power hp he hnot _ hmem hf

private lemma prime_of_square {p : ℕ} (hp : p.Prime)
    (h : ∃ n, 1 ≤ n ∧ a n = p ^ 2) : ∃ n, 1 ≤ n ∧ a n = p := by
  by_cases hp2 : p = 2
  · subst p
    exact ⟨2, by decide, rfl⟩
  have h2 : 2 < p := by have := hp.two_le; omega
  obtain ⟨n, hn, he⟩ := h
  have hm : p ^ 2 ∈ terms n := he ▸ term_mem n n hn (by omega)
  by_contra! hno
  have hnone (k : ℕ) : p ∉ terms k := by
    intro hm
    obtain ⟨i, hi, _, he⟩ := mem_term k p hm
    exact hno i hi he
  have hhead := (vtwo_pure hp h2 (hnone n) _ hm (powFac hp)).2
  have hnext := least_p_after hp hhead.symm (hnone n)
  exact hnone (n + 1) (by simp [terms, hnext])

end A379440

namespace OMA.R_oeis_a379440_R1

open OMA.S_oeis_a379440

/-- Coverage of integers with exactly two distinct prime factors. -/
def H1 : Prop := ∀ m : ℕ, m.primeFactors.card = 2 → ∃ n, 1 ≤ n ∧ a n = m

/-- Coverage of integers with at least three distinct prime factors. -/
def H2 : Prop := ∀ m : ℕ, 3 ≤ m.primeFactors.card → ∃ n, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379440.main := by
  intro h1 h2
  refine ⟨A379440.prime_pattern, ?_, A379440.term_inj, ?_⟩
  · intro i hi
    exact A379440.term_pos i hi
  · intro m hm
    change 1 ≤ m at hm
    rcases (show m.primeFactors.card = 0 ∨ m.primeFactors.card = 1 ∨
        m.primeFactors.card = 2 ∨ 3 ≤ m.primeFactors.card by omega) with h | h | h | h
    · have he := Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp h)
      have hm1 : m = 1 := by omega
      subst m
      exact ⟨1, by decide, rfl⟩
    · obtain ⟨p, e, hp, he, rfl⟩ :=
        (isPrimePow_nat_iff m).mp (isPrimePow_iff_card_primeFactors_eq_one.mpr h)
      by_cases h2' : 2 ≤ e
      · exact A379440.power_occurs hp h2' h1
      · have he1 : e = 1 := by omega
        rw [he1, pow_one]
        exact A379440.prime_of_square hp (A379440.power_occurs hp (e := 2) (by decide) h1)
    · exact h1 m h
    · exact h2 m h

/-- The residual hypotheses follow from the original conjecture. -/
theorem converse (h : type_of% @OMA.S_oeis_a379440.main) : H1 ∧ H2 := by
  have cover (m : ℕ) (hm : 0 < m.primeFactors.card) : ∃ n, 1 ≤ n ∧ a n = m := by
    have hpos : 1 ≤ m := by
      by_contra! hbad
      have hm0 : m = 0 := by omega
      simp [hm0] at hm
    exact h.2.2.2 (show m ∈ {m : ℕ | 1 ≤ m} from hpos)
  exact ⟨fun m hm => cover m (by omega), fun m hm => cover m (by omega)⟩

end OMA.R_oeis_a379440_R1
