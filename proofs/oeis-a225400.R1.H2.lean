import OMAReductions.R_oeis_a225400_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225400.lean (author @deetilya)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_oeis_a225400), followed by this step's proof.

/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Sudharsan Rajendiran (upstream commit 621ea742a1a93aa215836d8184d124e9a9993aca).
Proof from @bufoproover (PR #201393, commit 5506b5607e98fd48f5206d10fb100523f7261e74).
Source: https://github.com/lefttosolve2/open-math-agents/blob/5506b5607e98fd48f5206d10fb100523f7261e74/proofs/oeis-a225400.lean
Changes: added source attribution and simplified two single-goal tactic sequences.
-/


open Finset Filter Topology
namespace OMA.S_oeis_a225400

def ob (k : ℕ) := k * (k + 1)
def rootCap (q : ℕ) := 2 ^ q.primeFactors.card

def bigPairs (t N : ℕ) (m : ℕ → ℕ) :=
  ((range N) ×ˢ range (t^12)).filter fun p : ℕ × ℕ =>
    t^10 < p.2 ∧ p.2 < m p.1 ∧ ob p.2 ∣ ob (m p.1)

lemma ob_mono : StrictMono ob := by
  apply strictMono_nat_of_lt_succ
  intro a
  unfold ob
  nlinarith

lemma ob_mod {n a b : ℕ} (h : a ≡ b [MOD n]) : ob a ≡ ob b [MOD n] :=
  h.mul (h.add (Nat.ModEq.refl 1))

lemma progression (D B : ℕ) (hD : 0 < D) (h2 : 2 ∣ D) :
    ∃ L a : ℕ, D < L ∧ a < L ∧ ∀ x : ℕ,
      let m := a + L * (x + 1)
      D ∣ ob m ∧ (ob m).gcd L ∣ D ∧ ∀ j, 1 ≤ j → j ≤ B →
        (ob j ∣ ob m ↔ ob j ∣ D) := by
  let s := (range (B + 2)).filter fun p => Nat.Prime p ∧ ¬p ∣ D
  let P := ∏ p ∈ s, p
  have hp (p : ℕ) (h : p ∈ s) : Nat.Prime p ∧ ¬ p ∣ D := (mem_filter.mp h).2
  have hP : 0 < P := prod_pos fun p h => (hp p h).1.pos
  have hc : (D ^ 2).Coprime P := by
    apply Nat.Coprime.pow_left
    exact Nat.coprime_prod_right_iff.mpr fun p h => (hp p h).1.coprime_iff_not_dvd.mpr (hp p h).2 |>.symm
  let L := D ^ 2 * P
  let c := Nat.chineseRemainder hc D 1
  have hcL : (c : ℕ) < L := Nat.chineseRemainder_lt_mul hc D 1 (by positivity) hP.ne'
  have hDL : D < L := by
    have hd2 := Nat.le_of_dvd hD h2
    have := Nat.mul_le_mul_left (D^2) hP
    dsimp [L]
    nlinarith
  refine ⟨L, c, hDL, hcL, ?_⟩
  intro x
  let m := (c : ℕ) + L * (x + 1)
  change D ∣ ob m ∧ (ob m).gcd L ∣ D ∧ _
  have hm : m ≡ (c : ℕ) [MOD L] := by
    dsimp [m]
    rw [Nat.add_modEq_left_iff]
    exact dvd_mul_right _ _
  have hmD := (hm.of_dvd (dvd_mul_right (D^2) P)).trans c.property.1
  have hmP := (hm.of_dvd (dvd_mul_left P (D^2))).trans c.property.2
  have hDD : D ∣ D ^ 2 := dvd_pow_self D (by decide)
  have hdd : D ∣ ob m := ((ob_mod hmD).dvd_iff hDD).mpr (dvd_mul_right _ _)
  have hco : (2:ℕ).gcd P = 1 := Nat.Coprime.coprime_dvd_left (h2.trans hDD) hc
  have hgd : (ob D).gcd (D^2) = D := by
    unfold ob
    rw [mul_comm D]
    have hh : (D+1).Coprime D := by simp
    exact Nat.gcd_mul_of_coprime_of_dvd (hh.pow_right 2) hDD
  have hg : (ob m).gcd L ∣ D := by
    change (ob m).gcd (D ^ 2 * P) ∣ D
    rw [hc.gcd_mul, (ob_mod hmD).gcd_eq, (ob_mod hmP).gcd_eq, hgd]
    change D * (2:ℕ).gcd P ∣ D
    rw [hco, mul_one]
  refine ⟨hdd, hg, ?_⟩
  intro j hj hjB
  refine ⟨fun h => ?_, fun h => h.trans hdd⟩
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hprime hpk
  by_cases h0 : k = 0
  · simp [h0]
  have hpj := (dvd_pow_self _ h0).trans hpk
  have hpB : p < B + 2 := by
    rcases hprime.dvd_mul.mp hpj with hab | hab
    · have := Nat.le_of_dvd (by omega : 0 < j) hab
      omega
    · have := Nat.le_of_dvd (by omega : 0 < j + 1) hab
      omega
  by_cases hpd : p ∣ D
  · by_contra hnot
    let v := D.factorization p
    have hv : 0 < v := hprime.factorization_pos_of_dvd hD.ne' hpd
    have hvk : v + 1 ≤ k := by
      have := hprime.pow_dvd_iff_le_factorization hD.ne' (k := k)
      omega
    have hvL : p ^ (v + 1) ∣ L := by
      apply dvd_trans _ (dvd_mul_right (D^2) P)
      rw [pow_two, hprime.pow_dvd_iff_le_factorization (mul_ne_zero hD.ne' hD.ne'), Nat.factorization_mul hD.ne' hD.ne', Finsupp.add_apply]
      change v + 1 ≤ v + v
      omega
    have hvg := Nat.dvd_gcd ((pow_dvd_pow p hvk).trans (hpk.trans h)) hvL
    have := (hprime.pow_dvd_iff_le_factorization hD.ne').mp (hvg.trans hg)
    change v + 1 ≤ v at this
    omega
  · have hs : p ∈ s := mem_filter.mpr ⟨mem_range.mpr hpB, hprime, hpd⟩
    have hdiv : p ∣ P := dvd_prod_of_mem _ hs
    have : p ∣ D := (Nat.dvd_gcd (hpj.trans h) (hdiv.trans (dvd_mul_left P (D^2)))).trans hg
    contradiction

lemma mod_ob_fiber {q m n : ℕ} (hm : q ∣ ob m) (hn : q ∣ ob n)
    (h : q.primeFactors.filter (fun p => p ∣ m) = q.primeFactors.filter (fun p => p ∣ n)) :
    m ≡ n [MOD q] := by
  by_cases hq : q = 0
  · subst q
    simp [ob] at hm hn
    simp [hm, hn]
  apply Nat.modEq_iff_dvd.mpr
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  by_cases h0 : k = 0
  · simp [h0]
  have hpp := (dvd_pow_self p h0).trans hpk
  have hmem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpp, hq⟩
  have hsame : p ∣ m ↔ p ∣ n := by
    simpa only [mem_filter, hmem, true_and] using (show p ∈ q.primeFactors.filter (fun p => p ∣ m) ↔ p ∈ q.primeFactors.filter (fun p => p ∣ n) by rw [h])
  have aux (z : ℕ) (hz : q ∣ ob z) :
      (p ∣ z → p ^ k ∣ z) ∧ (¬p ∣ z → p ^ k ∣ z+1) := by
    constructor
    · intro hd
      have hn : ¬p ∣ z+1 := fun hdz => hp.not_dvd_one ((Nat.dvd_add_iff_left (m := 1) hd).mpr (by simpa [Nat.add_comm] using hdz))
      exact ((hp.coprime_iff_not_dvd.mpr hn).pow_left k).dvd_of_dvd_mul_right (hpk.trans hz)
    · intro hd
      exact ((hp.coprime_iff_not_dvd.mpr hd).pow_left k).dvd_of_dvd_mul_left (hpk.trans hz)
  have hf : Nat.ModEq (p^k) m n := by
    by_cases hd : p ∣ m
    · exact ((aux m hm).1 hd).modEq_zero_nat.trans ((aux n hn).1 (hsame.mp hd)).zero_modEq_nat
    · have hm' := ((aux m hm).2 hd).modEq_zero_nat
      have hn' := ((aux n hn).2 (fun h => hd (hsame.mpr h))).zero_modEq_nat
      exact Nat.ModEq.add_right_cancel' 1 (hm'.trans hn')
  exact Int.natCast_dvd.mp (by push_cast; exact Nat.modEq_iff_dvd.mp hf)

lemma fiber_bound (N D L a j : ℕ) (hj : 0 < j) (hD : 0 < D)
    (hg : ∀ x, (ob (a + L*(x+1))).gcd L ∣ D) :
    (((range N).filter fun x => ob j ∣ ob (a + L*(x+1))).card : ℝ) ≤
      (rootCap (ob j) : ℝ) * ((N : ℝ) * D / (ob j : ℝ) + 1) := by
  let q := ob j
  let g := q.gcd L
  let d := q / g
  let S := (range N).filter fun x => q ∣ ob (a+L*(x+1))
  change (S.card : ℝ) ≤ _
  by_cases hS : S = ∅
  · rw [hS]; simp only [card_empty, Nat.cast_zero]; positivity
  have hq : 0 < q := by dsimp [q, ob]; positivity
  have hdg : d*g = q := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hd0 : 0 < d := by
    have hn : d ≠ 0 := fun hz => hq.ne' (by simpa [hz] using hdg.symm)
    exact Nat.pos_of_ne_zero hn
  have hgd : g ≤ D := by
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hS
    exact Nat.le_of_dvd hD ((Nat.dvd_gcd ((Nat.gcd_dvd_left q L).trans (mem_filter.mp hx).2)
      (Nat.gcd_dvd_right _ _)).trans (hg x))
  have hcard : S.card ≤ rootCap q * (N / d + 1) := by
    let T := q.primeFactors.powerset ×ˢ range (N / d + 1)
    have hle : S.card ≤ T.card := by
      apply card_le_card_of_injOn (fun x => (q.primeFactors.filter (fun p => p ∣ a+L*(x+1)), x/d))
      · intro x hx
        dsimp [T]
        refine mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _), mem_range.mpr ?_⟩
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt (mem_range.mp (mem_filter.mp hx).1)))
      · intro x hx y hy he
        have hmod := mod_ob_fiber (mem_filter.mp hx).2 (mem_filter.mp hy).2 (congrArg Prod.fst he)
        have e0 : L * (x + 1) ≡ L * (y + 1) [MOD q] := Nat.ModEq.add_left_cancel' a hmod
        have e1 := Nat.ModEq.cancel_left_div_gcd hq e0
        have e2 : x ≡ y [MOD d] := Nat.ModEq.add_right_cancel' 1 e1
        exact Nat.ext_div_modEq (congrArg Prod.snd he) e2
    simpa [T, rootCap] using hle
  have hcast : (↑(N/d) : ℝ) ≤ (N:ℝ)*D/(q:ℝ) := by
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    apply (le_div_iff₀ hq').mpr
    have hm : (↑(N/d) : ℝ) * d ≤ N := by exact_mod_cast Nat.div_mul_le_self N d
    have heq : (d:ℝ)*g = q := by exact_mod_cast hdg
    rw [← heq, ← mul_assoc]
    exact mul_le_mul hm (by exact_mod_cast hgd) (by positivity) (by positivity)
  have hc : (S.card : ℝ) ≤ (rootCap q : ℝ) * ((N/d : ℕ) + 1) := by exact_mod_cast hcard
  exact hc.trans (by gcongr)

lemma root_power_aux (A : ℕ) (hA : A = 2^32) (q : ℕ) (hq : q ≠ 0) :
    rootCap q ^ 32 ≤ (2^A)^32 * q := by
  let s := q.primeFactors
  let a := s.filter fun p => p < A
  let b := s.filter fun p => ¬ p < A
  have ha : a.card ≤ A := by
    have hx : a ⊆ range A := fun p hp => mem_range.mpr (mem_filter.mp hp).2
    simpa using card_le_card hx
  have hs : a.card + b.card = s.card := card_filter_add_card_filter_not _
  have hb : A^b.card ≤ ∏ p ∈ b, p := by
    rw [← prod_const]
    exact prod_le_prod' fun p hp => Nat.le_of_not_gt (mem_filter.mp hp).2
  have hd : (∏ p ∈ b, p) ∣ q := (prod_dvd_prod_of_subset b s id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd q)
  have hb' : (2 ^ b.card : ℕ) ^ 32 = A ^ b.card := by
    rw [hA, ← pow_mul, ← pow_mul, Nat.mul_comm b.card]
  calc
    rootCap q ^ 32 = (2 ^ a.card) ^ 32 * A ^ b.card := by
      change (2 ^ s.card) ^ 32 = _
      rw [← hs, pow_add, mul_pow, hb']
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) ha) _)
      (hb.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hd))

lemma root_power : ∃ C : ℕ, ∀ q : ℕ, q ≠ 0 → rootCap q ^ 32 ≤ C ^ 32 * q :=
  ⟨2 ^ (2 ^ 32 : ℕ), root_power_aux _ rfl⟩

lemma root_cut {C : ℕ} (hC : ∀ q : ℕ, q ≠ 0 → rootCap q ^ 32 ≤ C ^ 32 * q)
    (t j : ℕ) (ht : 0 < t) (hj : 0 < j) (hjt : j ≤ t^10) : rootCap (ob j) ≤ C * (2*t) := by
  have hq : 0 < ob j := by unfold ob; positivity
  apply le_of_pow_le_pow_left₀ (by decide : (32 : ℕ) ≠ 0) (Nat.zero_le _)
  rw [mul_pow]
  apply (hC _ hq.ne').trans
  gcongr
  have h2 : j + 1 ≤ (2*t)^10 := by
    have hp : 0 < t^10 := pow_pos ht _
    have htp : t^10 + t^10 ≤ (2*t)^10 := by rw [mul_pow]; norm_num; omega
    omega
  have hh : ob j ≤ ((2*t)^10)^2 := by
    unfold ob
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) h2
  rw [← pow_mul] at hh
  exact hh.trans (Nat.pow_le_pow_right (by omega) (by decide))

lemma root_tail {C : ℕ} (hC : ∀ q : ℕ, q ≠ 0 → rootCap q ^ 32 ≤ C ^ 32 * q)
    (D : ℕ) (hD : 0 < D) : ∃ B : ℕ, D < B ∧
    ∀ U : ℕ, (∑ j ∈ Ioc B U, (rootCap (ob j) : ℝ) / (ob j : ℝ)) < 1 / (4 * (D : ℝ)) := by
  let f := fun j : ℕ => (rootCap (ob j) : ℝ) / (ob j : ℝ)
  have hnon (j : ℕ) : 0 ≤ f j := by dsimp [f]; positivity
  have hcompare (j : ℕ) (hj : 0 < j) : f j ≤ (C : ℝ) * (j : ℝ) ^ (-(3/2) : ℝ) := by
    have hqn : 0 < ob j := by unfold ob; positivity
    have hp0 : 1 ≤ (ob j : ℝ) := by exact_mod_cast hqn
    have hq : 0 < (ob j : ℝ) := by exact_mod_cast hqn
    have h0 : (rootCap (ob j) : ℝ) ^ (32 : ℕ) ≤ (C : ℝ)^32 * (ob j : ℝ) := by
      exact_mod_cast hC (ob j) hqn.ne'
    have h1 : (rootCap (ob j) : ℝ) ≤ (C : ℝ) * (ob j : ℝ) ^ ((1/4) : ℝ) := by
      apply le_of_pow_le_pow_left₀ (by decide : (32 : ℕ) ≠ 0) (by positivity)
      rw [mul_pow, ← Real.rpow_mul_natCast hq.le (1/4) 32]
      refine h0.trans ?_
      gcongr
      conv_lhs => rw [← Real.rpow_one (ob j : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hp0 (by norm_num)
    have hqj : (j : ℝ) ^ (2 : ℝ) ≤ (ob j : ℝ) := by
      rw [Real.rpow_two]
      exact_mod_cast (show j^2 ≤ ob j by unfold ob; nlinarith)
    calc
      f j ≤ ((C : ℝ) * (ob j : ℝ) ^ ((1/4) : ℝ)) / (ob j : ℝ) := by
        exact div_le_div_of_nonneg_right h1 hq.le
      _ = (C : ℝ) * (ob j : ℝ) ^ (-(3/4) : ℝ) := by
        rw [mul_div_assoc, ← Real.rpow_sub_one hq.ne']
        norm_num
      _ ≤ _ := by
        rw [show (-(3/2) : ℝ) = 2 * (-(3/4)) by norm_num, Real.rpow_mul (by positivity : 0 ≤ (j:ℝ))]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hqj (by norm_num)
  have hsum : Summable f := by
    apply Summable.of_nonneg_of_le hnon
    · intro j
      by_cases hj : 0 < j
      · exact hcompare j hj
      · have : j = 0 := by omega
        subst j
        simp [f, ob]
    · exact (Real.summable_nat_rpow.mpr (by norm_num : (-(3/2) : ℝ) < -1)).mul_left _
  have hlim := hsum.hasSum.tendsto_sum_nat
  have he : 0 < (1 / (4 * (D : ℝ))) := by positivity
  have hevt : ∀ᶠ n in atTop, ∑ j ∈ range n, f j > (∑' j, f j) - 1 / (4 * (D : ℝ)) :=
    hlim.eventually (lt_mem_nhds (sub_lt_self _ he))
  obtain ⟨K, hK⟩ := eventually_atTop.mp hevt
  refine ⟨max K (D+1), by omega, ?_⟩
  intro U
  let B := max K (D+1)
  change (∑ j ∈ Ioc B U, f j) < _
  have hbig := hK (B+1) (by dsimp [B]; omega)
  have hdj : Disjoint (range (B+1)) (Ioc B U) := by
    rw [disjoint_left]
    intro j hj hju
    rw [mem_range] at hj
    rw [mem_Ioc] at hju
    omega
  have hle := hsum.sum_le_tsum (range (B+1) ∪ Ioc B U) (fun j _ => hnon j)
  rw [sum_union hdj] at hle
  linarith

lemma gap_main (a b c d q : ℕ) (hq : 1 < q) (hc : c < d)
    (hac : c < a) (hbd : d < b) (ha : ob a = q * ob c) (hb : ob b = q * ob d) :
    c ≤ 4 * q * (d - c) := by
  let x : ℤ := 2 * (a : ℤ) + 1
  let y : ℤ := 2 * (b : ℤ) + 1
  let u : ℤ := 2 * (c : ℤ) + 1
  let v : ℤ := 2 * (d : ℤ) + 1
  have hu : 0 < u := by positivity
  have huv : u < v := by dsimp [u, v]; omega
  have hx : u ≤ x := by dsimp [x, u]; omega
  have hy : v ≤ y := by dsimp [y, v]; omega
  have hq' : (1 : ℤ) < q := by exact_mod_cast hq
  have ha' : x ^ 2 = (q : ℤ) * u ^ 2 + 1 - q := by
    have co : (a : ℤ) * (a + 1) = (q : ℤ) * ((c : ℤ) * (c + 1)) := by
      unfold ob at ha
      exact_mod_cast ha
    dsimp [x, u]
    nlinarith
  have hb' : y ^ 2 = (q : ℤ) * v ^ 2 + 1 - q := by
    have co : (b : ℤ) * (b + 1) = (q : ℤ) * ((d : ℤ) * (d + 1)) := by
      unfold ob at hb
      exact_mod_cast hb
    dsimp [y, v]
    nlinarith
  have heq : (y*u)^2 - (x*v)^2 = ((q : ℤ) - 1) * ((v - u) * (v + u)) := by
    calc
      _ = y^2*u^2 - x^2*v^2 := by ring
      _ = _ := by rw [ha', hb']; ring
  have hpos : 0 < ((q : ℤ) - 1) * ((v - u) * (v + u)) := by positivity
  have hxy : x*v < y*u := by
    by_contra! hn
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ y*u) hn 2
    linarith
  have hlow : u*v ≤ (y*u-x*v)*(y*u+x*v) := by
    have h1 : 1 ≤ y*u-x*v := by omega
    have h2 : u*v ≤ y*u+x*v := by
      calc
        u*v = v*u := mul_comm _ _
        _ ≤ y*u := mul_le_mul_of_nonneg_right hy hu.le
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    have h3 := mul_le_mul h1 h2 (by positivity : 0 ≤ u*v) (by omega : 0 ≤ y*u-x*v)
    simpa using h3
  have hbnd : ((q : ℤ) - 1) * ((v - u) * (v + u)) ≤ (q : ℤ) * (v - u) * (2*v) := by
    have h1 : (q : ℤ) - 1 ≤ q := by omega
    have h2 : v+u ≤ 2*v := by omega
    calc
      _ ≤ (q : ℤ) * ((v-u) * (v+u)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (q : ℤ) * (v-u) * (v+u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hfinal : u ≤ (q : ℤ) * (v-u) * 2 := by
    apply le_of_mul_le_mul_right _ (show 0 < v by omega)
    calc
      _ ≤ (y*u-x*v)*(y*u+x*v) := hlow
      _ = ((q : ℤ) - 1) * ((v - u) * (v + u)) := by linear_combination heq
      _ ≤ (q : ℤ) * (v-u) * (2*v) := hbnd
      _ = _ := by ring
  have hsub : (↑(d-c) : ℤ) = (d : ℤ) - c := by exact Int.ofNat_sub (by omega)
  have hc' : (c : ℤ) ≤ 4 * (q : ℤ) * (↑(d-c) : ℤ) := by
    rw [hsub]
    dsimp [u, v] at hfinal
    linarith
  exact_mod_cast hc'

lemma division_gap (A B d : ℕ) (hd : 0 < d) (h : A / d = B / d) : B - A < d := by
  let Q := d * (B / d)
  have hlow : Q ≤ A := by
    dsimp [Q]
    rw [← h]
    exact Nat.mul_div_le A d
  have hhigh : B < Q + d := by
    calc
      B = Q + B % d := by simpa [Q, Nat.add_comm] using (Nat.mod_add_div B d).symm
      _ < Q + d := Nat.add_lt_add_left (Nat.mod_lt B hd) Q
  generalize Q = z at hlow hhigh
  omega

lemma large_bound (t N : ℕ) (ht : 0 < t) (m : ℕ → ℕ) (hm : StrictMono m)
    (hmx : ∀ x < N, m x < t^12) : (bigPairs t N m).card ≤ 10*t^10 := by
  let S := bigPairs t N m
  let j (p : ℕ × ℕ) := p.2
  have hj (p : ℕ × ℕ) (hp : p ∈ S) : t^10 < j p ∧ j p < m p.1 ∧ ob (j p) ∣ ob (m p.1) := (mem_filter.mp hp).2
  have hmx' (p : ℕ × ℕ) (hp : p ∈ S) : m p.1 < t^12 := hmx _ (mem_range.mp (mem_product.mp (mem_filter.mp hp).1).1)
  let q (p : ℕ × ℕ) := ob (m p.1) / ob (j p)
  have he (p : ℕ × ℕ) (hp : p ∈ S) : ob (m p.1) = q p * ob (j p) := (Nat.div_mul_cancel (hj p hp).2.2).symm
  have hq (p : ℕ × ℕ) (hp : p ∈ S) : 1 < q p ∧ q p ≤ t^4 := by
    obtain ⟨hlj, hjm, hdvd⟩ := hj p hp
    have he' := he p hp
    have hlt := ob_mono hjm
    have hbot : t^20 ≤ ob (j p) := by
      rw [show t^20 = (t^10)^2 by ring, pow_two]
      unfold ob
      exact Nat.mul_le_mul (by omega) (by omega)
    have htop : ob (m p.1) ≤ t^24 := by
      have ha := hmx' p hp
      rw [show t^24 = (t^12)^2 by ring, pow_two]
      unfold ob
      exact Nat.mul_le_mul (by omega) (by omega)
    constructor
    · by_contra! hle
      have hh := Nat.mul_le_mul_right (ob (j p)) hle
      omega
    · apply Nat.le_of_mul_le_mul_right _ (show 0 < t^20 by positivity)
      calc
        _ ≤ q p * ob (j p) := Nat.mul_le_mul_left _ hbot
        _ = ob (m p.1) := he'.symm
        _ ≤ _ := by convert htop using 1; ring
  let v (p : ℕ × ℕ) := (4 * t^4 * j p) / (t^10)
  have hcard : S.card ≤ (t^4+1)*(4*t^6+1) := by
    let T := range (t^4+1) ×ˢ range (4*t^6+1)
    have hle : S.card ≤ T.card := by
      apply card_le_card_of_injOn (fun x => (q x, v x))
      · intro x hx
        change (q x, v x) ∈ T
        apply mem_product.mpr
        refine ⟨mem_range.mpr (Nat.lt_succ_of_le (hq x hx).2), mem_range.mpr ?_⟩
        have hjx := (hj x hx).2.1.trans (hmx' x hx)
        have hb : 4*t^4*j x ≤ (4*t^6)*(t^10) := by
          convert Nat.mul_le_mul_left (4*t^4) hjx.le using 1; ring
        have ht' : 0 < t^10 := by positivity
        have := Nat.div_le_div_right (c := t^10) hb
        simp [Nat.mul_div_cancel _ ht'] at this
        exact Nat.lt_succ_of_le this
      · intro x hx y hy hxy
        have h1 : q x = q y := congrArg Prod.fst hxy
        have h2 : v x = v y := congrArg Prod.snd hxy
        have hj' : j x = j y := by
          suffices aux : ∀ x ∈ S, ∀ y ∈ S, q x = q y → v x = v y → ¬ j x < j y by
            exact le_antisymm (Nat.le_of_not_gt (aux y hy x hx h1.symm h2.symm)) (Nat.le_of_not_gt (aux x hx y hy h1 h2))
          intro x hx y hy eqQ eqV hjxy
          have hgap := gap_main (m x.1) (m y.1) (j x) (j y) (q x) (hq x hx).1 hjxy (hj x hx).2.1 (hj y hy).2.1 (he x hx) (eqQ ▸ he y hy)
          have hl : t^10 ≤ 4*t^4*(j y-j x) := (hj x hx).1.le.trans (hgap.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hq x hx).2) le_rfl))
          rw [Nat.mul_sub_left_distrib] at hl
          exact (Nat.not_lt_of_ge hl) (division_gap _ _ _ (by positivity) eqV)
        apply Prod.ext _ hj'
        apply hm.injective
        apply ob_mono.injective
        rw [he x hx, he y hy, h1, hj']
    simpa [T] using hle
  refine hcard.trans ?_
  have h4 : 0 < t^4 := by positivity
  have h6 : 0 < t^6 := by positivity
  calc
    _ ≤ (2*t^4)*(5*t^6) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

lemma extend_ob (D : ℕ) (hD : 0 < D) (h₂ : 2 ∣ D) : ∃ m : ℕ, D < m ∧
    ∀ j, 2 ≤ j → j < m → (ob j ∣ ob m ↔ ob j ∣ D) := by
  obtain ⟨C, hC⟩ := root_power
  obtain ⟨B, hBD, htail⟩ := root_tail hC D hD
  obtain ⟨L, a, hDL, ha, hprog⟩ := progression D B hD h₂
  let K := 8*(C+10)
  let t := L*(K+1)
  have hL : 0 < L := by omega
  have ht : 0 < t := by dsimp [t]; positivity
  let N := K*t^11
  have hN : 0 < N := by dsimp [N, K]; positivity
  let m (x : ℕ) := a+L*(x+1)
  have hm : StrictMono m := by
    intro x y hxy
    dsimp [m]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right hxy 1) hL) a
  have hmx (x : ℕ) (hx : x < N) : m x < t^12 := by
    have h1 : a + L*(x+1) < L + L*(x+1) := Nat.add_lt_add_right ha _
    have h2 : L + L*(x+1) ≤ L*(N+1) := by
      rw [add_comm L, ← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    have h3 : N+1 ≤ (K+1)*t^11 := by
      have hp : 0 < t^11 := by positivity
      dsimp [N]
      rw [add_mul, one_mul]
      omega
    calc
      m x < L + L*(x+1) := h1
      _ ≤ L*(N+1) := h2
      _ ≤ L*((K+1)*t^11) := Nat.mul_le_mul_left _ h3
      _ = t^12 := by dsimp [t]; ring
  let U := Ioc B (t^10)
  let F (j : ℕ) := (range N).filter fun x => ob j ∣ ob (m x)
  let S := U.biUnion F
  let T := (bigPairs t N m).image Prod.fst
  have hS : (S.card : ℝ) < (N : ℝ)/4 + (2*C : ℝ)*(t : ℝ)^11 := by
    have hcard : (S.card : ℝ) ≤ ∑ j ∈ U, ((F j).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := U) (t := F))
    have hb : ∑ j ∈ U, (rootCap (ob j) : ℝ) ≤ (2*C : ℝ)*(t : ℝ)^11 := by
      have hU : U.card ≤ t^10 := by simp [U, Nat.card_Ioc]
      calc
        _ ≤ ∑ _j ∈ U, (C : ℝ)*(2*t) := sum_le_sum fun j hj => by
          have hj' := mem_Ioc.mp hj
          exact_mod_cast root_cut hC t j ht (by omega) hj'.2
        _ = (U.card : ℝ) * ((C : ℝ)*(2*t)) := by simp
        _ ≤ (2*C : ℝ)*(t : ℝ)^11 := by
          have h' : (U.card : ℝ) ≤ (t : ℝ)^10 := by exact_mod_cast hU
          calc
            _ ≤ (t : ℝ)^10 * ((C : ℝ)*(2*t)) := mul_le_mul_of_nonneg_right h' (by positivity)
            _ = _ := by ring
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    have hmain : (N : ℝ)*D * (∑ j ∈ U, (rootCap (ob j) : ℝ)/(ob j : ℝ)) < (N : ℝ)/4 := by
      calc
        _ < (N : ℝ)*D * (1/(4*(D : ℝ))) := mul_lt_mul_of_pos_left (htail _) (by positivity)
        _ = _ := by field_simp
    calc
      (S.card : ℝ) ≤ ∑ j ∈ U, ((F j).card : ℝ) := hcard
      _ ≤ ∑ j ∈ U, (rootCap (ob j) : ℝ) * ((N : ℝ)*D/(ob j : ℝ) + 1) := sum_le_sum fun j hj => by
        have hj' := (mem_Ioc.mp hj).1
        exact fiber_bound N D L a j (by omega) hD (fun x => (hprog x).2.1)
      _ = (N : ℝ)*D * (∑ j ∈ U, (rootCap (ob j) : ℝ)/(ob j : ℝ)) + ∑ j ∈ U, (rootCap (ob j) : ℝ) := by
        simp only [mul_add, mul_one, sum_add_distrib, mul_sum]
        congr 1
        exact sum_congr rfl (fun j _ => by ring)
      _ < _ := add_lt_add_of_lt_of_le hmain hb
  have hT : (T.card : ℝ) ≤ 10*(t : ℝ)^10 := by
    exact_mod_cast card_image_le.trans (large_bound t N ht m hm hmx)
  have hbad : (S ∪ T).card < N := by
    have h₁ : ((S ∪ T).card : ℝ) ≤ (S.card : ℝ)+T.card := by exact_mod_cast card_union_le S T
    have h₂ : (t : ℝ)^10 ≤ (t : ℝ)^11 := by
      exact_mod_cast (show t^10 ≤ t^11 by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ ht)
    have h₃ : (N : ℝ) = 8*((C : ℝ)+10)*(t : ℝ)^11 := by push_cast [N, K]; ring
    have hh : 0 < (t : ℝ)^11 := by positivity
    have hres : ((S ∪ T).card : ℝ) < N := by rw [h₃] at hS ⊢; nlinarith
    exact_mod_cast hres
  have hex : ∃ x ∈ range N, x ∉ S ∪ T := by
    by_contra! h
    have hc := card_le_card (show range N ⊆ S ∪ T from h)
    rw [card_range] at hc
    omega
  obtain ⟨x, hx, hgood⟩ := hex
  have hmD : D < m x := by
    have hh := Nat.le_mul_of_pos_right L (show 0 < x+1 by omega)
    dsimp [m]
    omega
  refine ⟨m x, hmD, fun j hj hjm => ⟨fun hdvd => ?_, fun hh => hh.trans (hprog x).1⟩⟩
  by_cases hjB : j ≤ B
  · exact ((hprog x).2.2 j (by omega) hjB).mp hdvd
  · exfalso
    apply hgood
    by_cases hjt : j ≤ t^10
    · exact mem_union_left _ (mem_biUnion.mpr ⟨j, mem_Ioc.mpr ⟨by omega, hjt⟩, mem_filter.mpr ⟨hx, hdvd⟩⟩)
    · apply mem_union_right
      refine mem_image.mpr ⟨(x,j), mem_filter.mpr ⟨mem_product.mpr ⟨hx, mem_range.mpr ?_⟩, ⟨by omega, hjm, hdvd⟩⟩, rfl⟩
      exact hjm.trans (hmx x (mem_range.mp hx))

lemma ob_even (k : ℕ) : 2 ∣ ob k := by
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · apply dvd_mul_of_dvd_left _ (k + 1)
    exact ⟨r, by omega⟩
  · apply dvd_mul_of_dvd_right _ k
    exact ⟨r+1, by omega⟩

lemma ob_tri (k : ℕ) : ob k = 2 * tri k := by
  exact (Nat.mul_div_cancel' (ob_even k)).symm

lemma ob_eq_count (k : ℕ) : A225399 k = ((range k).filter fun j => 2 ≤ j ∧ ob j ∣ ob k).card := by
  unfold A225399
  congr 1
  ext j
  simp only [mem_filter, mem_range, mem_Ioo, ob_tri, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
  omega

lemma realize_ob : ∀ n : ℕ, ∃ k : ℕ, 2 ≤ k ∧ A225399 k = n := by
  intro n
  induction n with
  | zero => exact ⟨2, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨k, hk, hc⟩ := ih
    have hd : 0 < ob k := by unfold ob; positivity
    have hD : k < ob k := by unfold ob; nlinarith
    obtain ⟨m, hm, h⟩ := extend_ob (ob k) hd (ob_even k)
    have hkm : k < m := hD.trans hm
    refine ⟨m, by omega, ?_⟩
    rw [ob_eq_count] at hc ⊢
    have he : (range m).filter (fun j => 2 ≤ j ∧ ob j ∣ ob m) =
        insert k ((range k).filter fun j => 2 ≤ j ∧ ob j ∣ ob k) := by
      ext j
      simp only [mem_filter, mem_range, mem_insert]
      constructor
      · rintro ⟨hjm, hj, hdvd⟩
        have hh := (h j hj hjm).mp hdvd
        have hjk : j ≤ k := ob_mono.le_iff_le.mp (Nat.le_of_dvd hd hh)
        by_cases hh' : j = k
        · exact Or.inl hh'
        · exact Or.inr ⟨by omega, hj, hh⟩
      · rintro (rfl | ⟨hjk, hj, hdvd⟩)
        · exact ⟨hkm, hk, (h _ hk hkm).mpr dvd_rfl⟩
        · exact ⟨hjk.trans hkm, hj, (h j hj (hjk.trans hkm)).mpr hdvd⟩
    rw [he, card_insert_of_notMem (by simp), hc]

end OMA.S_oeis_a225400
open OMA.S_oeis_a225400

theorem OMA.rootSolution_oeis_a225400 : type_of% @OMA.S_oeis_a225400.main := by
  intro n
  obtain ⟨m, -, hm⟩ := realize_ob n
  exact ⟨m, hm⟩

-- Step proof (proverF2s for @YevhenDiachenko0): a direct consequence of the copied root theorem.
theorem OMA.solution : OMA.R_oeis_a225400_R1.H2 :=
  fun n _ => OMA.rootSolution_oeis_a225400 n
