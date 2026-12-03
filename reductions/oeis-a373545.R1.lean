import OMAStatements.S_oeis_a373545
import Mathlib

/-! The argument shows that every odd prime occurs and is immediately followed by
its double. The parity of the index remains. -/
namespace OMA.R_oeis_a373545_R1
open OMA.S_oeis_a373545

private noncomputable def b (t : ℕ) : ℕ := (pre t).getLastD 0

private lemma b_zero : b 0 = 2 := rfl

private lemma b_succ (t : ℕ) : b (t + 1) = next (pre t) := by
  simp [b, pre]

private lemma pre_len (t : ℕ) : (pre t).length = t + 2 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [pre, ih]

private lemma pre_prefix (t : ℕ) : pre t = 1 :: ((List.range (t + 1)).map b) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pre, List.range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil, b_succ]
    rw [ih]
    rfl

private lemma mem_pre {t m : ℕ} : m ∈ pre t ↔ m = 1 ∨ ∃ s ≤ t, b s = m := by
  simp [pre_prefix, eq_comm]

private lemma b_mem (t : ℕ) : b t ∈ pre t := mem_pre.mpr (Or.inr ⟨t, le_rfl, rfl⟩)

private lemma sum_bound {L : List ℕ} {m : ℕ} (h : m ∈ L) : m ≤ L.sum := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h
      simp only [List.sum_cons]
      omega

private lemma next_spec (t : ℕ) (ht : 1 < b t) :
    (0 < b (t+1) ∧ b (t+1) ∉ pre t) ∧
    (Odd (b t) → 1 < (b (t+1)).gcd (b t)) ∧
    (¬ Odd (b t) → (b (t+1)).Coprime (b t)) ∧
    (∀ m : ℕ, 0 < m → m ∉ pre t → (Odd (b t) → 1 < m.gcd (b t)) →
      (¬ Odd (b t) → m.Coprime (b t)) → b (t+1) ≤ m) := by
  rw [b_succ t]
  have fold_b : (pre t).getLastD 0 = b t := rfl
  simp only [next, fold_b]
  by_cases ho : Odd (b t)
  · rw [if_pos ho]
    let S := {m : ℕ | 0 < m ∧ m ∉ pre t ∧ 1 < m.gcd (b t)}
    let w := ((pre t).sum+1)*b t
    have hw : w ∈ S := by
      have hb : (pre t).sum + 1 ≤ w := by
        have h := Nat.mul_le_mul_left ((pre t).sum + 1) (show 1 ≤ b t by omega)
        dsimp [w]
        omega
      refine ⟨by omega, fun h => ?_, ?_⟩
      · have := sum_bound h; omega
      · have hd : b t ∣ w := dvd_mul_left _ _
        have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right w (by omega)) (Nat.dvd_gcd hd dvd_rfl)
        omega
    obtain ⟨hp, hm, hg⟩ := Nat.sInf_mem (show S.Nonempty from ⟨w, hw⟩)
    exact ⟨⟨hp, hm⟩, fun _ => hg, fun h => (h ho).elim,
      fun m hm hn hh _ => Nat.sInf_le (show m ∈ S from ⟨hm, hn, hh ho⟩)⟩
  · rw [if_neg ho]
    let S := {m : ℕ | 0 < m ∧ m ∉ pre t ∧ m.Coprime (b t)}
    let w := 1+((pre t).sum+1)*b t
    have hw : w ∈ S := by
      have hb : (pre t).sum + 1 ≤ w := by
        have h := Nat.mul_le_mul_left ((pre t).sum + 1) (show 1 ≤ b t by omega)
        dsimp [w]
        omega
      refine ⟨by omega, fun h => ?_, ?_⟩
      · have := sum_bound h; omega
      · exact (Nat.coprime_add_mul_right_left ..).2 (Nat.coprime_one_left _)
    obtain ⟨hp, hm, hg⟩ := Nat.sInf_mem (show S.Nonempty from ⟨w, hw⟩)
    exact ⟨⟨hp, hm⟩, fun h => (ho h).elim, fun _ => hg,
      fun m hm hn _ hh => Nat.sInf_le (show m ∈ S from ⟨hm, hn, hh ho⟩)⟩

private lemma b_gt_one (t : ℕ) : 1 < b t := by
  induction t with
  | zero => rw [b_zero]; decide
  | succ t ih =>
    have hs := (next_spec t ih).1
    by_contra! h
    have he : b (t+1) = 1 := by omega
    exact hs.2 (mem_pre.mpr (Or.inl he))

private lemma b_fresh (t : ℕ) : b (t+1) ∉ pre t := (next_spec t (b_gt_one t)).1.2

private lemma b_inj : Function.Injective b := by
  intro s t h
  by_contra hn
  rcases lt_or_gt_of_ne hn with hs | ht
  · obtain ⟨t,rfl⟩ : ∃ i, t = i+1 := ⟨t-1,by omega⟩
    exact b_fresh t (mem_pre.mpr (Or.inr ⟨s, by omega, h⟩))
  · obtain ⟨s,rfl⟩ : ∃ i, s = i+1 := ⟨s-1,by omega⟩
    exact b_fresh s (mem_pre.mpr (Or.inr ⟨t, by omega, h.symm⟩))

private lemma eventually_large (K : ℕ) : ∃ T : ℕ, ∀ t ≥ T, K < b t := by
  have hfin := (Set.finite_Iic K).preimage b_inj.injOn
  obtain ⟨U, hU⟩ := hfin.bddAbove
  refine ⟨U + 1, fun t ht => ?_⟩
  by_contra! h
  have : t ≤ U := hU (show t ∈ b ⁻¹' Set.Iic K from h)
  omega

private lemma odd_upper (t m : ℕ) (ho : Odd (b t)) (hm : 0 < m) (hf : m ∉ pre t)
    {q : ℕ} (hq : q.Prime) (hqb : q ∣ b t) (hqm : q ∣ m) : b (t+1) ≤ m := by
  have hh : q ≤ m.gcd (b t) :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd hqm hqb)
  have hq1 := hq.one_lt
  exact (next_spec t (b_gt_one t)).2.2.2 m hm hf (fun _ => by omega) (fun h => (h ho).elim)

private lemma even_upper (t m : ℕ) (he : Even (b t)) (hm : 0 < m) (hf : m ∉ pre t)
    (hc : m.Coprime (b t)) : b (t+1) ≤ m :=
  (next_spec t (b_gt_one t)).2.2.2 m hm hf (fun h => (Nat.not_odd_iff_even.mpr he h).elim) (fun _ => hc)

private lemma gcd_prime (t : ℕ) (ho : Odd (b t)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ b t ∧ q ∣ b (t+1) := by
  have hh := (next_spec t (b_gt_one t)).2.1 ho
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (by omega : (b (t+1)).gcd (b t) ≠ 1)
  exact ⟨q, hq, hd.trans (Nat.gcd_dvd_right _ _), hd.trans (Nat.gcd_dvd_left _ _)⟩

/-- Every prime term whose double is unused is followed by that double. -/
private lemma after_prime (t p : ℕ) (hp : p.Prime) (ho : Odd p) (hb : b t = p)
    (hn : 2*p ∉ pre t) : b (t+1) = 2*p := by
  have up := odd_upper t (2*p) (hb ▸ ho) (Nat.mul_pos (by decide) hp.pos) hn hp (hb ▸ dvd_rfl) (dvd_mul_left _ _)
  obtain ⟨q, hq, hqp, hqn⟩ := gcd_prime t (hb ▸ ho)
  have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hb ▸ hqp)
  have hd : p ∣ b (t+1) := he ▸ hqn
  obtain ⟨j,hj⟩ := hd
  have hs := b_gt_one (t+1)
  have hle : j ≤ 2 := by
    rw [hj, mul_comm 2 p] at up
    exact Nat.le_of_mul_le_mul_left up hp.pos
  have hj1 : j ≠ 1 := by
    rintro rfl
    rw [mul_one] at hj
    exact b_fresh t (mem_pre.mpr (Or.inr ⟨t, le_rfl, hb.trans hj.symm⟩))
  have hj0 : 0 < j := by by_contra! h; interval_cases j; simp_all
  have : j=2 := by omega
  simpa [this, mul_comm] using hj

private lemma b_eq_a (t : ℕ) : a (t + 2) = b t := by
  unfold a
  rw [if_neg (by omega), show t+2-1=t+1 by omega]
  rw [pre, List.getD_append _ _ _ _ (by rw [pre_len]; omega),
    pre, List.getD_append _ _ _ _ (by rw [pre_len]; omega)]
  cases t with
  | zero => rfl
  | succ t =>
    rw [pre, List.getD_append_right _ _ _ _ (by rw [pre_len]),pre_len]
    have hh : t+1+1-(t+2)=0 := by omega
    rw [hh]
    simpa using (b_succ t).symm

private lemma even_succ_odd (t : ℕ) (he : Even (b t)) : Odd (b (t+1)) := by
  by_contra hh
  have hc := (next_spec t (b_gt_one t)).2.2.1 (Nat.not_odd_iff_even.mpr he)
  have hd := Nat.dvd_gcd (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hh))
    (even_iff_two_dvd.mp he)
  change Nat.gcd _ _ = 1 at hc
  rw [hc] at hd
  norm_num at hd

private lemma prime_two_ne_of_odd {q m : ℕ} (h : Odd m) (hd : q ∣ m) : q ≠ 2 := by
  rintro rfl
  exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hd) h

private lemma mem_bound {t m E : ℕ} {P : ℕ → Prop} (hn : m ≠ 1)
    (hb : ∀ s, P (b s) → b s ≤ E) (hm : P m) (hf : m ∈ pre t) : m ≤ E := by
  rcases mem_pre.mp hf with h | ⟨s, _, hs⟩
  · exact (hn h).elim
  · rw [← hs]
    exact hb s (hs.symm ▸ hm)

private lemma prefix_bound {T : ℕ} {P : ℕ → Prop} (h : ∀ s ≥ T, ¬P (b s)) :
    ∀ s, P (b s) → b s ≤ (pre T).sum := by
  intro s hs
  have ht : s ≤ T := by by_contra! ht; exact h s (by omega) hs
  exact sum_bound (mem_pre.mpr (Or.inr ⟨s, ht, rfl⟩))

private lemma small_odd_multiple {q m : ℕ} (hq : q.Prime) (hm : Odd m)
    (hd : q ∣ m) (hle : m ≤ 2*q) : m = q := by
  obtain ⟨j, rfl⟩ := hd
  rw [mul_comm 2 q] at hle
  have hj : j ≤ 2 := Nat.le_of_mul_le_mul_left hle hq.pos
  interval_cases j
  · simp at hm
  · simp
  · exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (dvd_mul_left _ _)) hm).elim

private lemma evens_unbounded (T : ℕ) : ∃ t ≥ T, Even (b t) := by
  by_contra! hT
  let E := (pre T).sum
  have hE : ∀ s, Even (b s) → b s ≤ E := prefix_bound hT
  obtain ⟨U, hU⟩ := eventually_large (E * (E+1))
  let t := max T U
  have ht : T ≤ t := le_max_left _ _
  have hlt : E*(E+1) < b (t+1) := hU _ (by dsimp [t]; omega)
  have hodd (j : ℕ) (hj : T ≤ j) : Odd (b j) := by
    by_contra h
    exact hT j hj (Nat.not_odd_iff_even.mp h)
  have ho := hodd t ht
  have hon := hodd (t+1) (by omega)
  obtain ⟨q, hq, hqt, hqn⟩ := gcd_prime t ho
  have hq1 := hq.one_lt
  have he : Even (2*q) := even_iff_two_dvd.mpr (dvd_mul_right _ _)
  by_cases hf : 2*q ∈ pre t
  · have hqE := mem_bound (by omega) hE he hf
    let w := 2*q*(E+1)
    have hw : E < w := by
      have hx := Nat.mul_le_mul_right (E+1) (show 1 ≤ 2*q by omega)
      simpa [w] using (show E < 2*q*(E+1) by omega)
    have hw1 : w ≠ 1 := by
      dsimp [w]
      have h := Nat.mul_le_mul_left (2*q) (show 1 ≤ E+1 by omega)
      omega
    have hwe : Even w := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).mul_right _)
    have hwn : w ∉ pre t := fun h => (not_le_of_gt hw) (mem_bound hw1 hE hwe h)
    have hle := odd_upper t w ho (by omega) hwn hq hqt ((dvd_mul_left q 2).mul_right _)
    have hlim := Nat.mul_le_mul_right (E+1) hqE
    exact (not_le_of_gt hlt) (hle.trans hlim)
  · have hle := odd_upper t (2*q) ho (by omega) hf hq hqt (dvd_mul_left _ _)
    have hnext := small_odd_multiple hq hon hqn hle
    have hdouble_unused : 2*q ∉ pre (t+1) := by
      rw [pre, List.mem_append, ← b_succ]
      simp only [List.mem_singleton, hnext, not_or]
      exact ⟨hf, by omega⟩
    have hh := after_prime (t+1) q hq (hnext ▸ hon) hnext hdouble_unused
    exact hT (t+1+1) (by omega) (hh.symm ▸ he)

private lemma evens_avoiding_prime (p T : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ t ≥ T, Even (b t) ∧ ¬p ∣ b t := by
  by_contra! hT
  let E := (pre T).sum
  let A := p*(E+1)+1
  have hE : ∀ s, (fun m => Even m ∧ ¬p ∣ m) (b s) → b s ≤ E := by
    apply prefix_bound (T := T) (P := fun m => Even m ∧ ¬p ∣ m)
    exact fun s hs h => h.2 (hT s hs h.1)
  have hpgt : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have hA : ¬p ∣ A := by
    intro h
    change p ∣ p*(E+1)+1 at h
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_right p (E+1))).mpr h)
  obtain ⟨U, hU⟩ := eventually_large (E*A)
  have barrier (s : ℕ) (hs : U ≤ s) (ho : Odd (b s)) (hn : ¬p ∣ b s) :
      ¬p ∣ b (s+1) := by
    intro hpn
    obtain ⟨q, hq, hqt, hqn⟩ := gcd_prime s ho
    have hq1 := hq.one_lt
    have hpq : p ≠ q := fun h => hn (h.symm ▸ hqt)
    have hn2q : ¬p ∣ 2*q := by
      intro h
      rcases hp.dvd_mul.mp h with h | h
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
    have he : Even (2*q) := even_iff_two_dvd.mpr (dvd_mul_right _ _)
    by_cases hf : 2*q ∈ pre s
    · have hqE := mem_bound (P := fun m => Even m ∧ ¬p ∣ m)
        (by omega) hE ⟨he, hn2q⟩ hf
      let w := 2*q*A
      have hAE : E < A := by
        have h := Nat.mul_le_mul_right (E+1) (show 1 ≤ p by omega)
        dsimp [A]
        omega
      have hApos : 0 < A := by omega
      have hw : A ≤ w := by
        have h := Nat.mul_le_mul_right A (show 1 ≤ 2*q by omega)
        simpa [w] using h
      have hw1 : w ≠ 1 := by
        have h := Nat.mul_le_mul_left (2*q) (show 1 ≤ A by omega)
        dsimp [w]
        omega
      have hwE : E < w := hAE.trans_le hw
      have hwe : Even w := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).mul_right _)
      have hwp : ¬p ∣ w := fun h => (hp.dvd_mul.mp h).elim hn2q hA
      have hwn : w ∉ pre s := fun h => (not_le_of_gt hwE)
        (mem_bound (P := fun m => Even m ∧ ¬p ∣ m) hw1 hE ⟨hwe, hwp⟩ h)
      have hle := odd_upper s w ho (by omega) hwn hq hqt ((dvd_mul_left q 2).mul_right _)
      exact (not_le_of_gt (hU (s+1) (by omega))) (hle.trans (Nat.mul_le_mul_right A hqE))
    · have hle := odd_upper s (2*q) ho (by omega) hf hq hqt (dvd_mul_left _ _)
      have hd := Nat.Prime.dvd_mul_of_dvd_ne hpq hp hq hpn hqn
      have hmin := Nat.le_of_dvd (show 0 < b (s+1) from Nat.zero_lt_of_lt (b_gt_one _)) hd
      exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hpgt hq.pos)) (hmin.trans hle)
  obtain ⟨s, hs, he⟩ := evens_unbounded (max T U)
  have hsT : T ≤ s := (le_max_left _ _).trans hs
  have hsU : U ≤ s := (le_max_right _ _).trans hs
  have hps := hT s hsT he
  have hnext : ¬p ∣ b (s+1) := by
    intro h
    have hc := (next_spec s (b_gt_one s)).2.2.1 (Nat.not_odd_iff_even.mpr he)
    have hd := Nat.dvd_gcd h hps
    change Nat.gcd _ _ = 1 at hc
    exact hp.not_dvd_one (hc ▸ hd)
  have hnone (k : ℕ) : ¬p ∣ b (s+1+k) := by
    induction k with
    | zero => exact hnext
    | succ k ih =>
      have ho : Odd (b (s+1+k)) := by
        by_contra h
        exact ih (hT _ (by omega) (Nat.not_odd_iff_even.mp h))
      exact barrier (s+1+k) (by omega) ho ih
  obtain ⟨v, hv, hev⟩ := evens_unbounded (s+1)
  have heq : v = s+1+(v-(s+1)) := by omega
  exact (heq.symm ▸ hnone (v-(s+1))) (hT v (by omega) hev)

private lemma odd_prime_occurs (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : ∃ t, b t = p := by
  by_contra! h
  obtain ⟨T, hT⟩ := eventually_large p
  obtain ⟨t, ht, he, hd⟩ := evens_avoiding_prime p T hp hp2
  have hf : p ∉ pre t := by
    intro hh
    rcases mem_pre.mp hh with hh | ⟨s, _, hs⟩
    · exact hp.ne_one hh
    · exact h s hs
  have hle := even_upper t p he hp.pos hf ((hp.coprime_iff_not_dvd).mpr hd)
  exact (not_le_of_gt (hT (t+1) (by omega))) hle

private lemma double_unused (t p : ℕ) (hp : p.Prime) (hb : b t = p) :
    2*p ∉ pre t := by
  intro hf
  have hp1 := hp.one_lt
  rcases mem_pre.mp hf with h | ⟨s, hs, he⟩
  · omega
  cases s with
  | zero => rw [b_zero] at he; omega
  | succ s =>
    have hn : p ∉ pre s := by
      intro hh
      rcases mem_pre.mp hh with h | ⟨v, hv, hvp⟩
      · exact hp.ne_one h
      · have ht := b_inj (hvp.trans hb.symm)
        omega
    have ho : Odd (b s) := by
      by_contra h
      have hodd := even_succ_odd s (Nat.not_odd_iff_even.mp h)
      rw [he] at hodd
      exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (dvd_mul_right _ _)) hodd
    obtain ⟨q, hq, hqs, hqn⟩ := gcd_prime s ho
    rw [he] at hqn
    have hq2 := prime_two_ne_of_odd ho hqs
    rcases hq.dvd_mul.mp hqn with h | h
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
    · have hqp := (Nat.prime_dvd_prime_iff_eq hq hp).mp h
      have hu := odd_upper s p ho hp.pos hn hp (hqp ▸ hqs) dvd_rfl
      rw [he] at hu
      omega

/-- Every odd prime occurs, and its immediate successor is twice that prime. -/
theorem prime_occurrence_and_successor (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ n : ℕ, a n = p ∧ a (n+1) = 2*p := by
  obtain ⟨t, ht⟩ := odd_prime_occurs p hp hp2
  refine ⟨t+2, (b_eq_a t).trans ht, ?_⟩
  have hs : a (t+2+1) = b (t+1) := by
    rw [show t+2+1 = t+1+2 by omega]
    exact b_eq_a (t+1)
  exact hs.trans (after_prime t p hp (hp.odd_of_ne_two hp2) ht (double_unused t p hp ht))

/-- Index parity for primes congruent to one modulo four. -/
def H1 : Prop := ∀ n p : ℕ, p.Prime → p ≠ 2 → p % 4 = 1 → a n = p → Odd n

/-- Index parity for primes congruent to three modulo four. -/
def H2 : Prop := ∀ n p : ℕ, p.Prime → p ≠ 2 → p % 4 = 3 → a n = p → Odd n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373545.main := by
  intro h1 h2 p hp hp2
  obtain ⟨n, hn, hs⟩ := prime_occurrence_and_successor p hp hp2
  refine ⟨n, ?_, hn, hs⟩
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  have hm : p % 4 = 1 ∨ p % 4 = 3 := by omega
  exact hm.elim (fun h => h1 n p hp hp2 h hn) (fun h => h2 n p hp hp2 h hn)

end OMA.R_oeis_a373545_R1
