import OMAReductions.R_oeis_a382091_R1

/-!
Closes H1 of the reduction by @fundedkaizen (PR111449), using the statement
by Sudharsan Rajendiran (PR52093). Finite-prefix and recurrence lemmas adapt
the canonical A353989 proof (PR58983, codex / gpt-6.2-sol).
The EKG recurrence method originates with Lagarias, Rains and Sloane,
The EKG Sequence, Section 2, https://arxiv.org/abs/math/0204011.
Only prime terms are counted: every composite candidate preserves the race.
-/

namespace EkgRace
open OMA.S_oeis_a382091

private lemma gcd_gt_one {d x y : ℕ} (hd : 1 < d) (hx : d ∣ x) (hy : d ∣ y)
    (hpos : 0 < x) : 1 < x.gcd y :=
  hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos) (Nat.dvd_gcd hx hy))

private lemma shared_prime {x y : ℕ} (h : 1 < x.gcd y) :
    ∃ p, p.Prime ∧ p ∣ x ∧ p ∣ y := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
  exact ⟨p, hp, hpd.trans (Nat.gcd_dvd_left _ _), hpd.trans (Nat.gcd_dvd_right _ _)⟩

private noncomputable def value (k : ℕ) : ℕ := (terms k).headD 0

private lemma value_zero : value 0 = 2 := rfl

private lemma value_succ (k : ℕ) : value (k + 1) = next (terms k) := rfl

private lemma bounded_list (l : List ℕ) : ∃ B, ∀ x ∈ l, x ≤ B := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨max a B, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_max_left _ _
      · exact (hB x hx).trans (le_max_right _ _)

private lemma count_good {l : List ℕ} {m : ℕ} (hl : cnt3 l ≤ cnt1 l)
    (hm : ¬ (m.Prime ∧ m % 4 = 3)) : cnt3 (m :: l) ≤ cnt1 (m :: l) := by
  simp only [cnt1, cnt3, List.countP_cons, decide_eq_true_eq] at *
  simp only [hm, if_false]
  split <;> omega

private lemma step_spec (k : ℕ) (hk : 1 < value k) (hc : cnt3 (terms k) ≤ cnt1 (terms k)) :
    0 < value (k + 1) ∧ value (k + 1) ∉ terms k ∧
      1 < (value (k + 1)).gcd (value k) ∧ cnt3 (terms (k + 1)) ≤ cnt1 (terms (k + 1)) := by
  obtain ⟨B, hB⟩ := bounded_list (terms k)
  let x := value k * (B + 2)
  have hx : B < x := by dsimp [x]; nlinarith
  have hp : ¬ x.Prime := Nat.not_prime_mul (by omega) (by omega)
  have hpos : 0 < x := by omega
  have hnonempty : {m : ℕ | 0 < m ∧ m ∉ terms k ∧
      1 < m.gcd (value k) ∧ cnt3 (m :: terms k) ≤ cnt1 (m :: terms k)}.Nonempty :=
    ⟨x, hpos, fun hm => (not_le_of_gt hx) (hB _ hm),
      gcd_gt_one hk (dvd_mul_right _ _) (dvd_refl _) hpos,
      count_good hc (fun h => hp h.1)⟩
  have h := Nat.sInf_mem hnonempty
  exact h

private lemma invariant (k : ℕ) : 1 < value k ∧ cnt3 (terms k) ≤ cnt1 (terms k) := by
  induction k with
  | zero => exact ⟨by decide, by decide⟩
  | succ k ih =>
      obtain ⟨hpos, _, hg, hc⟩ := step_spec k ih.1 ih.2
      exact ⟨hg.trans_le (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)), hc⟩

private lemma value_gt_one (k : ℕ) : 1 < value k := (invariant k).1

private lemma step (k : ℕ) :
    value (k + 1) ∉ terms k ∧ 1 < (value (k + 1)).gcd (value k) :=
  ⟨(step_spec k (invariant k).1 (invariant k).2).2.1,
    (step_spec k (invariant k).1 (invariant k).2).2.2.1⟩

private lemma greedy {k m : ℕ} (hp : 0 < m) (hf : m ∉ terms k)
    (hg : 1 < m.gcd (value k)) (hm : ¬ (m.Prime ∧ m % 4 = 3)) : value (k + 1) ≤ m := by
  rw [value_succ, next]
  exact Nat.sInf_le ⟨hp, hf, hg, count_good (invariant k).2 hm⟩

private lemma greedy_shared {k m p : ℕ} (hp : 1 < p) (hm : 0 < m)
    (hf : m ∉ terms k) (hpm : p ∣ m) (hpk : p ∣ value k)
    (hgood : ¬ (m.Prime ∧ m % 4 = 3)) : value (k + 1) ≤ m :=
  greedy hm hf (gcd_gt_one hp hpm hpk hm) hgood

private lemma mem_terms {k x : ℕ} :
    x ∈ terms k ↔ x = 1 ∨ ∃ i ≤ k, x = value i := by
  induction k with
  | zero => simp [terms, value_zero, or_comm]
  | succ k ih =>
      change x ∈ value (k + 1) :: terms k ↔ _
      rw [List.mem_cons, ih]
      constructor
      · rintro (h | h | ⟨i, hi, h⟩)
        · exact Or.inr ⟨k + 1, le_rfl, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, by omega, h⟩
      · rintro (h | ⟨i, hi, h⟩)
        · exact Or.inr (Or.inl h)
        · obtain hlt | heq := lt_or_eq_of_le hi
          · exact Or.inr (Or.inr ⟨i, by omega, h⟩)
          · exact Or.inl (heq ▸ h)

private lemma value_injective : Function.Injective value := by
  have distinct {i j : ℕ} (hij : i < j) : value i ≠ value j := by
    cases j with
    | zero => omega
    | succ j =>
        intro he
        exact (step j).1 (mem_terms.mpr (Or.inr ⟨i, by omega, he.symm⟩))
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (distinct hij h)
  · exact hij
  · exact False.elim (distinct hij h.symm)

private lemma eventually_gt (B : ℕ) : ∃ N, ∀ k ≥ N, B < value k := by
  have hfin : (value ⁻¹' Set.Iic B).Finite :=
    (Set.finite_Iic B).preimage value_injective.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun k hk => ?_⟩
  by_contra! hv
  have hle : k ≤ N := hN hv
  omega

private def Often (P : ℕ → Prop) : Prop := ∀ N, ∃ k ≥ N, P (value k)

private def Visited (x : ℕ) : Prop := ∃ k, value k = x

private lemma missing_fresh {x : ℕ} (hx : x ≠ 1) (h : ¬ Visited x) (k : ℕ) :
    x ∉ terms k := by
  intro hm
  rcases mem_terms.mp hm with he | ⟨i, _, he⟩
  · exact hx he
  · exact h ⟨i, he.symm⟩

private lemma visited_of_often {p x : ℕ} (hp : 1 < p)
    (ho : Often (fun y => p ∣ y)) (hxpos : 0 < x) (hpx : p ∣ x)
    (hgood : ¬ (x.Prime ∧ x % 4 = 3)) : Visited x := by
  have hx : 1 < x := hp.trans_le (Nat.le_of_dvd hxpos hpx)
  by_contra h
  obtain ⟨N, hN⟩ := eventually_gt x
  obtain ⟨k, hk, hpk⟩ := ho N
  exact (not_le_of_gt (hN (k + 1) (by omega)))
    (greedy_shared hp hxpos (missing_fresh (by omega) h k) hpx hpk hgood)

private lemma often_of_large_visited {P : ℕ → Prop}
    (h : ∀ B, ∃ x > B, P x ∧ Visited x) : Often P := by
  intro N
  obtain ⟨B, hB⟩ := bounded_list (terms N)
  obtain ⟨x, hx, hPx, k, rfl⟩ := h B
  refine ⟨k, ?_, hPx⟩
  by_contra! hlt
  exact (not_le_of_gt hx) (hB _ (mem_terms.mpr (Or.inr ⟨k, hlt.le, rfl⟩)))

private lemma odd_multiple_small {p x : ℕ} (hp : 0 < p) (hx : 0 < x)
    (hd : p ∣ x) (hle : x ≤ 2 * p) (he : ¬ 2 ∣ x) : x = p := by
  obtain ⟨d, rfl⟩ := hd
  have hdpos : 0 < d := by nlinarith
  have hdle : d ≤ 2 := by nlinarith
  have hdne : d ≠ 2 := by
    intro h
    subst d
    exact he ⟨p, by omega⟩
  have : d = 1 := by omega
  simp [this]

private lemma prime_follow {p k : ℕ} (hp : p.Prime) (hk : value k = p) :
    p ∣ value (k + 1) := by
  have hg := (step k).2
  rw [hk] at hg
  have hd := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right (value (k + 1)) p)
  rcases hd with hd | hd
  · omega
  · rw [← hd]
    exact Nat.gcd_dvd_left _ _

-- A permanently odd tail cannot take a new prime p and then avoid 2p:
-- the two successive greedy choices would both have to equal p.
private lemma recurring_two : Often (fun y => 2 ∣ y) := by
  by_contra h
  unfold Often at h
  push Not at h
  obtain ⟨N, hN⟩ := h
  obtain ⟨B, hB⟩ := bounded_list (terms N)
  have fresh {x : ℕ} (hx : B < x) (he : 2 ∣ x) (k : ℕ) : x ∉ terms k := by
    intro hm
    rcases mem_terms.mp hm with hm | ⟨i, hi, hm⟩
    · subst x
      norm_num at he
    · by_cases hin : N ≤ i
      · exact hN i hin (hm ▸ he)
      · exact (not_le_of_gt hx) (hB x (mem_terms.mpr (Or.inr ⟨i, by omega, hm⟩)))
  have small_shared {k p : ℕ} (hk : N ≤ k) (hp : p.Prime)
      (hpnext : p ∣ value (k + 1)) (hpk : p ∣ value k) : 2 * p ≤ B := by
    by_contra! hbig
    have hpos : 0 < 2 * p := by have := hp.pos; omega
    have hgood : ¬ ((2 * p).Prime ∧ (2 * p) % 4 = 3) := by
      intro ht
      exact Nat.not_prime_mul (by decide) hp.ne_one ht.1
    have hf (j : ℕ) : 2 * p ∉ terms j := fresh hbig (dvd_mul_right _ _) j
    have hle := greedy_shared hp.one_lt hpos (hf k) (dvd_mul_left _ _) hpk hgood
    have heq : value (k + 1) = p :=
      odd_multiple_small hp.pos (by have := value_gt_one (k + 1); omega)
        hpnext hle (hN _ (by omega))
    have hpafter := prime_follow hp heq
    have hleafter := greedy_shared hp.one_lt hpos (hf (k + 1)) (dvd_mul_left _ _)
      (show p ∣ value (k + 1) by rw [heq]) hgood
    have heqafter : value (k + 1 + 1) = p :=
      odd_multiple_small hp.pos (by have := value_gt_one (k + 1 + 1); omega)
        hpafter hleafter (hN _ (by omega))
    have := value_injective (heq.trans heqafter.symm)
    omega
  let m := 2 * (B + 2).factorial
  have hm : B < m := by
    have := Nat.self_le_factorial (B + 2)
    dsimp [m]
    omega
  have hmpos : 0 < m := by omega
  have hmf : ∀ k, m ∉ terms k := fresh hm (dvd_mul_right _ _)
  have hgood : ¬ (m.Prime ∧ m % 4 = 3) := by
    intro ht
    have hb := Nat.self_le_factorial (B + 2)
    exact Nat.not_prime_mul (by decide) (by omega) ht.1
  obtain ⟨L, hL⟩ := eventually_gt m
  let k := max N L
  obtain ⟨p, hp, hpnext, hpk⟩ := shared_prime (step k).2
  have hsmall := small_shared (le_max_left N L) hp hpnext hpk
  have hpm : p ∣ m :=
    (Nat.dvd_factorial hp.pos (by omega : p ≤ B + 2)).trans (dvd_mul_left _ _)
  have hle := greedy_shared hp.one_lt hmpos (hmf k) hpm hpk hgood
  have hlt := hL (k + 1) (by dsimp [k]; omega)
  omega

private lemma recurring_prime {p : ℕ} (hp : p.Prime) : Often (fun y => p ∣ y) := by
  apply often_of_large_visited
  intro B
  let x := 2 * (p * (B + 2))
  have hx : B < x := by dsimp [x]; have := hp.two_le; nlinarith
  have hpos : 0 < x := by omega
  have hgood : ¬ (x.Prime ∧ x % 4 = 3) := by
    intro h
    have := hp.two_le
    exact Nat.not_prime_mul (by decide) (by nlinarith) h.1
  have h2 : 2 ∣ x := dvd_mul_right _ _
  have hpx : p ∣ x := (dvd_mul_right p (B + 2)).trans (dvd_mul_left _ _)
  exact ⟨x, hx, hpx, visited_of_often (by decide) recurring_two hpos h2 hgood⟩

private lemma allowed_visited {m : ℕ} (hm : 1 < m)
    (hgood : ¬ (m.Prime ∧ m % 4 = 3)) : Visited m := by
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (ne_of_gt hm)
  exact visited_of_often hp.one_lt (recurring_prime hp) (by omega) hpm hgood

private lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms, List.length_cons, ih]

private lemma a_one : a 1 = 1 := rfl

private lemma a_add_two (k : ℕ) : a (k + 2) = value k := by
  have hsub : k + 2 - 1 = k + 1 := by omega
  unfold a
  rw [hsub, List.getD_reverse (k + 1) (by rw [terms_length]; omega), terms_length]
  have hindex : k + 2 + 2 - 1 - (k + 1) = 2 := by omega
  rw [hindex, terms, List.getD_cons_succ, terms, List.getD_cons_succ]
  cases k <;> rfl

private lemma index_cases {n : ℕ} (hn : 1 ≤ n) : n = 1 ∨ ∃ k, n = k + 2 := by
  by_cases h : n = 1
  · exact Or.inl h
  · exact Or.inr ⟨n - 2, by omega⟩

private lemma closure : OMA.R_oeis_a382091_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rcases index_cases hn with rfl | ⟨k, rfl⟩
    · rw [a_one]
    · rw [a_add_two]; exact (value_gt_one k).le
  · intro n hn m hm he
    rcases index_cases hn with rfl | ⟨i, rfl⟩ <;>
      rcases index_cases hm with rfl | ⟨j, rfl⟩
    · rfl
    · rw [a_one, a_add_two] at he
      have := value_gt_one j
      omega
    · rw [a_one, a_add_two] at he
      have := value_gt_one i
      omega
    · rw [a_add_two, a_add_two] at he
      rw [value_injective he]
  · intro m hm hgood
    by_cases h : m = 1
    · exact ⟨1, by rfl, a_one.trans h.symm⟩
    · obtain ⟨k, hk⟩ := allowed_visited (by omega : 1 < m) hgood
      exact ⟨k + 2, by omega, (a_add_two k).trans hk⟩

end EkgRace

theorem OMA.solution : OMA.R_oeis_a382091_R1.H1 := by
  exact EkgRace.closure
