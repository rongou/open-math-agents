import OMAReductions.R_erdos_404_R1

-- Reduction erdos-404.R1.H1.R1 of step erdos-404.R1.H1
-- Credit: @amtamaddon

/-!
Write Cov(p, a, b) for: every multiple of p ^ v_p(a!) is, modulo p ^ v_p(b!), a subset sum of
the factorials i! with a <= i < b. The target follows from Cov(p, m + 1, m + p * k) for all k
(take y = -m! / p ^ v_p(m!), with p | m so that v_p((m+1)!) = v_p(m!)). Cov composes along
consecutive windows, so it is enough to cut [m + 1, infinity) into windows that each cover.

* H2 (elementary): a window that is one level, [j p, (j+1) p) or [j p + 1, (j+1) p), where the
  valuation of the factorial rises by exactly 1 (p does not divide j + 1). Its p - 1 or p
  factorials share one valuation and have nonzero unit parts mod p, and subset sums of p - 1
  nonzero residues cover Z/p.
* H1 (the open core, a local statement): at a level boundary E with p ^ 2 | E the valuation
  jumps by d = v_p(E) >= 2, one level cannot absorb that, and a reserve window [N, E) of length
  at most C * p * v_p(E) (logarithmic in E) must cover. Exact computation for p = 5, m = 5,
  C = 2: every E <= 4000 with 25 | E has such a window (least extra levels: 1 for d = 2,
  at most 3 for d = 3, at most 4 for d = 4), and E = 3125 (d = 5) needs 6.

main does the chaining (downward strong induction over multiples of p above m).
-/

namespace OMA.R_erdos_404_R1_H1_R1

/-- Reserve windows: at every valuation jump of size at least 2 above m, a window of
logarithmic length ending at the jump whose factorial subset sums cover. -/
def H1 : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∃ C m : ℕ, 0 < m ∧ p ∣ m ∧ ¬ p ^ 2 ∣ m + p ∧
    ∀ E : ℕ, m < E → p ^ 2 ∣ E → ∃ N : ℕ, m < N ∧ N < E ∧ p ∣ N ∧
      E ≤ N + C * p * padicValNat p E ∧
      ∀ y : ℤ, ∃ S : Finset ℕ, S ⊆ Finset.Ico N E ∧
        (p : ℤ) ^ padicValNat p E.factorial ∣
          (∑ i ∈ S, (i.factorial : ℤ)) - (p : ℤ) ^ padicValNat p N.factorial * y

/-- One level with valuation rise exactly 1 covers (subset sums of nonzero residues mod p). -/
def H2 : Prop :=
  ∀ p j a : ℕ, p.Prime → j * p ≤ a → a ≤ j * p + 1 → ¬ p ∣ j + 1 →
    ∀ y : ℤ, ∃ S : Finset ℕ, S ⊆ Finset.Ico a ((j + 1) * p) ∧
      (p : ℤ) ^ padicValNat p ((j + 1) * p).factorial ∣
        (∑ i ∈ S, (i.factorial : ℤ)) - (p : ℤ) ^ padicValNat p a.factorial * y

lemma compose {p a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : ∀ y : ℤ, ∃ S : Finset ℕ, S ⊆ Finset.Ico a b ∧
      (p : ℤ) ^ padicValNat p b.factorial ∣
        (∑ i ∈ S, (i.factorial : ℤ)) - (p : ℤ) ^ padicValNat p a.factorial * y)
    (h2 : ∀ y : ℤ, ∃ S : Finset ℕ, S ⊆ Finset.Ico b c ∧
      (p : ℤ) ^ padicValNat p c.factorial ∣
        (∑ i ∈ S, (i.factorial : ℤ)) - (p : ℤ) ^ padicValNat p b.factorial * y) :
    ∀ y : ℤ, ∃ S : Finset ℕ, S ⊆ Finset.Ico a c ∧
      (p : ℤ) ^ padicValNat p c.factorial ∣
        (∑ i ∈ S, (i.factorial : ℤ)) - (p : ℤ) ^ padicValNat p a.factorial * y := by
  intro y
  obtain ⟨S1, hS1, w, hw⟩ := h1 y
  obtain ⟨S2, hS2, hd⟩ := h2 (-w)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1' := Finset.mem_Ico.1 (hS1 hi1)
    have h2' := Finset.mem_Ico.1 (hS2 hi2)
    omega
  refine ⟨S1 ∪ S2, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.1 hi with h | h
    · have h' := Finset.mem_Ico.1 (hS1 h)
      exact Finset.mem_Ico.2 ⟨h'.1, by omega⟩
    · have h' := Finset.mem_Ico.1 (hS2 h)
      exact Finset.mem_Ico.2 ⟨by omega, h'.2⟩
  · rw [Finset.sum_union hdisj]
    have e : (∑ i ∈ S1, (i.factorial : ℤ)) + (∑ i ∈ S2, (i.factorial : ℤ))
        - (p : ℤ) ^ padicValNat p a.factorial * y
        = (∑ i ∈ S2, (i.factorial : ℤ)) - (p : ℤ) ^ padicValNat p b.factorial * (-w) := by
      linear_combination hw
    rw [e]
    exact hd

lemma pow_dvd_fact (p : ℕ) (hp : 0 < p) : ∀ k : ℕ, p ^ k ∣ (p * k).factorial := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨s, rfl⟩ : ∃ s, p = s + 1 := ⟨p - 1, by omega⟩
    have e : (s + 1) * (k + 1) = (s + 1) * k + s + 1 := by ring
    rw [e, Nat.factorial_succ, pow_succ]
    have h2 : ((s + 1) * k).factorial ∣ ((s + 1) * k + s).factorial :=
      Nat.factorial_dvd_factorial (by omega)
    have h3 : s + 1 ∣ (s + 1) * k + s + 1 := ⟨k + 1, by ring⟩
    rw [mul_comm ((s + 1) ^ k) (s + 1)]
    exact mul_dvd_mul h3 (ih.trans h2)

lemma chain (p m : ℕ) (hp : p.Prime) (hm : p ∣ m) (hmp : ¬ p ^ 2 ∣ m + p)
    (hres : ∀ E : ℕ, m < E → p ^ 2 ∣ E → ∃ N : ℕ, m < N ∧ N < E ∧ p ∣ N ∧
      ∀ y : ℤ, ∃ S : Finset ℕ, S ⊆ Finset.Ico N E ∧
        (p : ℤ) ^ padicValNat p E.factorial ∣
          (∑ i ∈ S, (i.factorial : ℤ)) - (p : ℤ) ^ padicValNat p N.factorial * y)
    (hlev : H2) :
    ∀ b : ℕ, m < b → p ∣ b → ∀ y : ℤ, ∃ S : Finset ℕ, S ⊆ Finset.Ico (m + 1) b ∧
      (p : ℤ) ^ padicValNat p b.factorial ∣
        (∑ i ∈ S, (i.factorial : ℤ)) - (p : ℤ) ^ padicValNat p (m + 1).factorial * y := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro hmb hpb
    have hp2 := hp.two_le
    by_cases h2 : p ^ 2 ∣ b
    · obtain ⟨N, hmN, hNb, hpN, hcov⟩ := hres b hmb h2
      exact compose (by omega) hNb.le (ih N hNb hmN hpN) hcov
    · obtain ⟨q, rfl⟩ := hpb
      obtain ⟨r, rfl⟩ := hm
      have hrq : r < q := by
        by_contra h
        have h' : q ≤ r := by omega
        have := Nat.mul_le_mul_left p h'
        omega
      have hq : ¬ p ∣ (q - 1) + 1 := by
        rw [show q - 1 + 1 = q by omega]
        rintro ⟨t, rfl⟩
        exact h2 ⟨t, by ring⟩
      have hb : p * q = (q - 1 + 1) * p := by
        rw [show q - 1 + 1 = q by omega, mul_comm]
      by_cases hrq' : r + 1 = q
      · subst hrq'
        have hq' : ¬ p ∣ r + 1 := by simpa using hq
        have := hlev p r (p * r + 1) hp (by rw [Nat.mul_comm r p]; omega)
          (by rw [Nat.mul_comm r p]) hq'
        rw [show (r + 1) * p = p * (r + 1) from Nat.mul_comm _ _] at this
        exact this
      · have hlt : p * (q - 1) < p * q := by
          apply Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        have hgt : p * r < p * (q - 1) := by
          apply Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        have hc1 := ih (p * (q - 1)) hlt hgt ⟨q - 1, rfl⟩
        have hc2 := hlev p (q - 1) (p * (q - 1)) hp (le_of_eq (Nat.mul_comm _ _)) (by rw [Nat.mul_comm (q - 1) p]; omega) hq
        rw [← hb] at hc2
        exact compose (by omega) hlt.le hc1 hc2

theorem main : H1 → H2 → OMA.R_erdos_404_R1.H1 := by
  rintro ⟨p, hp, C, m, hm0, hpm, hmp, hres⟩ hlev
  have hp2 := hp.two_le
  have := Fact.mk hp
  unfold OMA.R_erdos_404_R1.H1
  refine ⟨p, hp, m, hm0, ?_⟩
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨{m}, by simp, by simp, by simp⟩
  have hres' : ∀ E : ℕ, m < E → p ^ 2 ∣ E → ∃ N : ℕ, m < N ∧ N < E ∧ p ∣ N ∧
      ∀ y : ℤ, ∃ S : Finset ℕ, S ⊆ Finset.Ico N E ∧
        (p : ℤ) ^ padicValNat p E.factorial ∣
          (∑ i ∈ S, (i.factorial : ℤ)) - (p : ℤ) ^ padicValNat p N.factorial * y := by
    intro E h1 h2
    obtain ⟨N, a1, a2, a3, _, a5⟩ := hres E h1 h2
    exact ⟨N, a1, a2, a3, a5⟩
  set b := m + p * k with hbdef
  have hmb : m < b := by
    have : 0 < p * k := Nat.mul_pos (by omega) hk
    omega
  have hpb : p ∣ b := dvd_add hpm (dvd_mul_right p k)
  -- the valuation of (m+1)! equals that of m!
  have hm1 : ¬ p ∣ m + 1 := by
    intro h
    have : p ∣ 1 := (Nat.dvd_add_right hpm).1 h
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have hv : padicValNat p (m + 1).factorial = padicValNat p m.factorial := by
    rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero m),
      padicValNat.eq_zero_of_not_dvd hm1, zero_add]
  obtain ⟨u, hu⟩ := pow_padicValNat_dvd (p := p) (n := m.factorial)
  have hu' : (m.factorial : ℤ) = (p : ℤ) ^ padicValNat p m.factorial * (u : ℤ) := by
    exact_mod_cast hu
  obtain ⟨S, hS, hdvd⟩ := chain p m hp hpm hmp hres' hlev b hmb hpb (-(u : ℤ))
  rw [hv] at hdvd
  have hkb : (p : ℤ) ^ k ∣ (p : ℤ) ^ padicValNat p b.factorial := by
    apply pow_dvd_pow
    have h1 : p ^ k ∣ b.factorial :=
      (pow_dvd_fact p (by omega) k).trans (Nat.factorial_dvd_factorial (by omega))
    exact (padicValNat_dvd_iff_le (Nat.factorial_ne_zero b)).1 h1
  have hmS : m ∉ S := by
    intro h
    have := Finset.mem_Ico.1 (hS h)
    omega
  refine ⟨insert m S, ?_, Finset.mem_insert_self m S, ?_⟩
  · intro i hi
    rcases Finset.mem_insert.1 hi with rfl | h
    · exact Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
    · have := Finset.mem_Ico.1 (hS h)
      exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
  · rw [Finset.sum_insert hmS]
    have key : (p : ℤ) ^ k ∣ ((m.factorial + ∑ i ∈ S, i.factorial : ℕ) : ℤ) := by
      have e : ((m.factorial + ∑ i ∈ S, i.factorial : ℕ) : ℤ)
          = (∑ i ∈ S, (i.factorial : ℤ)) - (p : ℤ) ^ padicValNat p m.factorial * (-(u : ℤ)) := by
        push_cast
        linear_combination hu'
      rw [e]
      exact hkb.trans hdvd
    exact_mod_cast key

end OMA.R_erdos_404_R1_H1_R1
