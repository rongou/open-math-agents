import OMAReductions.R_oeis_a366908_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/statements/oeis-a366908.lean (via LTS Wiki)
-- Credit: Sudharsan Rajendiran (sequence and parent statement).
namespace OMA.P_a366908
open OMA.S_oeis_a366908

private def Candidate (n : ℕ) (l : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ l ∧ m ≠ n ∧ 1 < Nat.gcd m n ∧ Nat.gcd m (l.headD 0) = 1 ∧
    ¬ (n+1).primeFactors ⊆ m.primeFactors

private lemma member_le_sum {v : ℕ} {l : List ℕ} (h : v ∈ l) : v ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons x t ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h
      simp only [List.sum_cons]
      omega

private lemma not_successor {p n : ℕ} (hp : p.Prime) (h : p ∣ n) : ¬ p ∣ n+1 := by
  intro hs
  have h1 : p ∣ 1 := by simpa using Nat.dvd_sub hs h
  exact hp.ne_one (Nat.dvd_one.mp h1)

private lemma gcd_gt_one {p m n : ℕ} (hp : p.Prime) (hm : p ∣ m)
    (hn : p ∣ n) (hn0 : 0 < n) : 1 < Nat.gcd m n := by
  have hg := Nat.gcd_pos_of_pos_right m hn0
  have hd := Nat.dvd_gcd hm hn
  have hne : Nat.gcd m n ≠ 1 := by
    intro he
    rw [he] at hd
    exact hp.ne_one (Nat.dvd_one.mp hd)
  omega

private lemma candidates_nonempty (n : ℕ) (l : List ℕ) (hn : 2 ≤ n)
    (hl : 0 < l.headD 0) (missing : ¬ n.primeFactors ⊆ (l.headD 0).primeFactors) :
    {m | Candidate n l m}.Nonempty := by
  classical
  have hex : ∃ q ∈ n.primeFactors, q ∉ (l.headD 0).primeFactors := by
    by_contra h
    apply missing
    intro q hq
    by_contra hnq
    exact h ⟨q, hq, hnq⟩
  obtain ⟨q, hqn, hqout⟩ := hex
  obtain ⟨hq, hqd, _⟩ := Nat.mem_primeFactors.mp hqn
  have hqnot : ¬ q ∣ l.headD 0 := by
    intro hd
    exact hqout (Nat.mem_primeFactors.mpr ⟨hq, hd, hl.ne'⟩)
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (show n+1 ≠ 1 by omega)
  have hrle : r ≤ n+1 := Nat.le_of_dvd (by omega) hrd
  obtain ⟨s, hs, hsp⟩ := Nat.exists_infinite_primes (n+2+l.headD 0+l.sum)
  have hsn : n < s := by omega
  have hsl : l.sum < s := by omega
  have hsh : l.headD 0 < s := by omega
  have hsnot : ¬ s ∣ l.headD 0 := by
    intro hd
    have := Nat.le_of_dvd hl hd
    omega
  have hprod : s ≤ q*s := by have := hq.two_le; nlinarith
  refine ⟨q*s, Nat.mul_pos hq.pos hsp.pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro hm
    have := member_le_sum hm
    omega
  · omega
  · exact gcd_gt_one hq (dvd_mul_right q s) hqd (by omega)
  · exact (hq.coprime_iff_not_dvd.mpr hqnot).mul_left
      (hsp.coprime_iff_not_dvd.mpr hsnot)
  · intro sub
    have hrm := sub (Nat.mem_primeFactors.mpr ⟨hr, hrd, by omega⟩)
    have hd := (Nat.mem_primeFactors.mp hrm).2.1
    rcases hr.dvd_mul.mp hd with h | h
    · have he : r = q := ((Nat.dvd_prime hq).mp h).resolve_left hr.ne_one
      subst r
      exact not_successor hq hqd hrd
    · have he : r = s := ((Nat.dvd_prime hsp).mp h).resolve_left hr.ne_one
      omega

private lemma chosen_spec (n : ℕ) (l : List ℕ) (hn : 2 ≤ n)
    (hl : 0 < l.headD 0) (missing : ¬ n.primeFactors ⊆ (l.headD 0).primeFactors) :
    Candidate n l (next n l) := by
  have h := Nat.sInf_mem (candidates_nonempty n l hn hl missing)
  simpa only [Set.mem_setOf_eq, Candidate, next] using h

private lemma invariant (k : ℕ) : 0 < (terms k).headD 0 ∧
    ¬ (k+2).primeFactors ⊆ ((terms k).headD 0).primeFactors := by
  induction k with
  | zero =>
    refine ⟨by decide, ?_⟩
    intro h
    have hmem : 2 ∈ (2 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by norm_num, dvd_rfl, by norm_num⟩
    have hbad : 2 ∈ ((terms 0).headD 0).primeFactors := h hmem
    norm_num [terms] at hbad
  | succ k ih =>
    have hc := chosen_spec (k+2) (terms k) (by omega) ih.1 ih.2
    exact ⟨hc.1, hc.2.2.2.2.2⟩

private lemma step_value (k : ℕ) : a (k+2) = next (k+2) (terms k) := by
  simp [a, terms]

private lemma term_pos (i : ℕ) (_hi : 1 ≤ i) : 0 < a i := by
  exact (invariant (i-1)).1

private lemma term_lookahead (i : ℕ) (_hi : 1 ≤ i) :
    ¬ (i+1).primeFactors ⊆ (a i).primeFactors := by
  simpa only [show i-1+2=i+1 by omega, a] using (invariant (i-1)).2

private lemma history {k v : ℕ} (hv : v ∈ terms k) :
    ∃ i, 1 ≤ i ∧ i ≤ k+1 ∧ a i = v := by
  induction k with
  | zero =>
    have he : v=1 := by simpa [terms] using hv
    exact ⟨1, le_rfl, le_rfl, he.symm⟩
  | succ k ih =>
    change v ∈ next (k+2) (terms k) :: terms k at hv
    rcases List.mem_cons.mp hv with h | h
    · exact ⟨k+2, by omega, by omega, (step_value k).trans h.symm⟩
    · obtain ⟨i, hi, hib, he⟩ := ih h
      exact ⟨i, hi, by omega, he⟩

private lemma in_history {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k+1) : a i ∈ terms k := by
  induction k with
  | zero =>
    have he : i=1 := by omega
    subst i
    simp [a, terms]
  | succ k ih =>
    change a i ∈ next (k+2) (terms k) :: terms k
    by_cases he : i=k+2
    · subst i
      exact List.mem_cons.mpr (Or.inl (step_value k))
    · exact List.mem_cons.mpr (Or.inr (ih (by omega)))

private lemma positive_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (he : a i = a j) : i=j := by
  suffices h : ∀ i j : ℕ, 1 ≤ i → i < j → a i ≠ a j by
    rcases lt_trichotomy i j with hlt | hEq | hlt
    · exact (h i j hi hlt he).elim
    · exact hEq
    · exact (h j i hj hlt he.symm).elim
  intro i j hi hij hEq
  have hj2 : 2 ≤ j := by omega
  have hjk : j-2+2=j := by omega
  have old := in_history (k:=j-2) hi (by omega)
  have hc := chosen_spec j (terms (j-2)) hj2
    (invariant (j-2)).1 (by simpa only [hjk] using (invariant (j-2)).2)
  apply hc.2.1
  have e : a j = next j (terms (j-2)) := by
    simpa only [hjk] using step_value (j-2)
  rwa [hEq, e] at old

private lemma prime_of_dvd_power {p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : q ∣ p^e) : q=p :=
  ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hd)).resolve_left hq.ne_one

private lemma power_candidate {p e j : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hej : e < j) (missing : ∀ i, 1 ≤ i → a i ≠ p^e) :
    Candidate (p^j) (terms (p^j-2)) (p^e) := by
  have hn : 2 ≤ p^j := by
    have hpow : p ≤ p^j := by
      simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ j by omega)
    exact le_trans hp.two_le hpow
  have hpd : p ∣ p^j := dvd_pow_self p (by omega)
  have hprev : ¬ p ∣ a (p^j-1) := by
    intro hd
    apply term_lookahead (p^j-1) (by omega)
    intro q hq
    have hindex : p^j - 1 + 1 = p^j := Nat.sub_add_cancel (by omega)
    have hq' : q ∈ (p^j).primeFactors := by simpa only [hindex] using hq
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq'
    have eq := prime_of_dvd_power hp hqp hqd
    subst q
    exact Nat.mem_primeFactors.mpr ⟨hp, hd, (term_pos _ (by omega)).ne'⟩
  have hpn : p^e < p^j := (pow_right_strictMono₀ hp.one_lt) hej
  refine ⟨pow_pos hp.pos e, ?_, ne_of_lt hpn, ?_, ?_, ?_⟩
  · intro hm
    obtain ⟨i, hi, _, hv⟩ := history hm
    exact missing i hi hv
  · exact gcd_gt_one hp (dvd_pow_self p (by omega)) hpd (by omega)
  · have hc := (hp.coprime_iff_not_dvd.mpr hprev).pow_left e
    change Nat.gcd (p^e) (a (p^j-1)) = 1
    exact hc
  · intro sub
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (show p^j+1 ≠ 1 by omega)
    have hqm := sub (Nat.mem_primeFactors.mpr ⟨hq, hd, by omega⟩)
    have eq := prime_of_dvd_power hp hq (Nat.mem_primeFactors.mp hqm).2.1
    subst q
    exact not_successor hp hpd hd

private lemma powers_occur (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    ∃ i, 1 ≤ i ∧ a i = p^e := by
  classical
  by_contra hnone
  have missing : ∀ i, 1 ≤ i → a i ≠ p^e := by
    intro i hi h
    exact hnone ⟨i, hi, h⟩
  let f : ℕ → ℕ := fun k => a (p^(e+1+k))
  have bound (k : ℕ) : f k ≤ p^e := by
    have hc := power_candidate hp he (show e<e+1+k by omega) missing
    have hle : next (p^(e+1+k)) (terms (p^(e+1+k)-2)) ≤ p^e := by
      change sInf {v | Candidate (p^(e+1+k)) (terms (p^(e+1+k)-2)) v} ≤ p^e
      exact Nat.sInf_le hc
    have hn : 2 ≤ p^(e+1+k) := by
      have hpow : p ≤ p^(e+1+k) := by
        simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ e+1+k by omega)
      exact le_trans hp.two_le hpow
    have hs : a (p^(e+1+k)) =
        next (p^(e+1+k)) (terms (p^(e+1+k)-2)) := by
      simpa only [show p^(e+1+k)-2+2=p^(e+1+k) by omega] using
        step_value (p^(e+1+k)-2)
    change a (p^(e+1+k)) ≤ p^e
    rw [hs]
    exact hle
  have inj : Function.Injective f := by
    intro i j hij
    have h := positive_inj
      (show 1 ≤ p^(e+1+i) by have := pow_pos hp.pos (e+1+i); omega)
      (show 1 ≤ p^(e+1+j) by have := pow_pos hp.pos (e+1+j); omega) hij
    have := Nat.pow_right_injective hp.two_le h
    omega
  have sub : (Finset.range (p^e+2)).image f ⊆ Finset.range (p^e+1) := by
    intro v hv
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_range.mpr (by have := bound k; omega)
  have card := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj, Finset.card_range, Finset.card_range] at card
  omega

end OMA.P_a366908

theorem OMA.solution : OMA.R_oeis_a366908_R1.H1 := by
  refine ⟨fun n hn => OMA.P_a366908.term_pos n hn, ?_, ?_⟩
  · intro i hi j hj h
    exact OMA.P_a366908.positive_inj hi hj h
  · exact OMA.P_a366908.powers_occur
