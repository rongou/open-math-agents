import OMAReductions.R_oeis_a201251_R1_H2_R1

-- Step oeis-a201251.R1.H2.R1.H2
-- Credit: @shingokmg
-- Method: kernel scan of r < 88799 with trial-division primality (verified table of primes below 300).

namespace OMA.P_oeis_a201251_R1_H2_R1_H2

open OMA.S_oeis_a201251

def pB (k : ℕ) : Bool :=
  decide (2 ≤ k) &&
    (List.range 18).all (fun d => decide (d < 2) || decide (k < d * d) || decide (k % d ≠ 0))

lemma pB_complete (k : ℕ) (hk : k.Prime) : pB k = true := by
  simp only [pB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  refine ⟨hk.two_le, fun d _ => ?_⟩
  by_cases h1 : d < 2
  · simp [h1]
  by_cases h2 : k < d * d
  · simp [h2]
  have h3 : k % d ≠ 0 := by
    intro h3
    rcases hk.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h3) with h | h
    · omega
    · subst h; nlinarith [hk.two_le]
  simp [h3]

def T : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

lemma T_eq : (List.range 300).filter pB = T := by decide +kernel

lemma T_sorted : T.Pairwise (· < ·) := by decide +kernel

lemma T_two : ∀ p ∈ T, 2 ≤ p := by decide +kernel

lemma T_complete (p : ℕ) (hp : p.Prime) (h : p < 300) : p ∈ T := by
  rw [← T_eq, List.mem_filter, List.mem_range]
  exact ⟨h, pB_complete p hp⟩

def chk (m : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => if m < p * p then true else (m % p != 0 && chk m ps)

lemma chk_sound (m : ℕ) : ∀ L : List ℕ, L.Pairwise (· < ·) → chk m L = true →
    ∀ p ∈ L, p * p ≤ m → m % p ≠ 0 := by
  intro L
  induction L with
  | nil => intro _ _ p hp; simp at hp
  | cons a as ih =>
    intro hc hk p hp hpm
    have hpw := List.pairwise_cons.mp hc
    unfold chk at hk
    split_ifs at hk with h1
    · rcases List.mem_cons.mp hp with rfl | hq
      · omega
      · have := hpw.1 p hq
        have : a * a ≤ p * p := Nat.mul_le_mul this.le this.le
        omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hk
      rcases List.mem_cons.mp hp with rfl | hq
      · exact hk.1
      · exact ih hpw.2 hk.2 p hq hpm

lemma chk_complete (m : ℕ) (hm : m.Prime) : ∀ L : List ℕ, (∀ p ∈ L, 2 ≤ p) → chk m L = true := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons a as ih =>
    intro h2
    unfold chk
    split_ifs with h1
    · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨fun hmod => ?_, ih (fun p hp => h2 p (List.mem_cons_of_mem _ hp))⟩
      have ha := h2 a (List.mem_cons_self ..)
      rcases hm.eq_one_or_self_of_dvd a (Nat.dvd_of_mod_eq_zero hmod) with h | h
      · omega
      · subst h; nlinarith

def isP (m : ℕ) : Bool := decide (2 ≤ m) && decide (m < 90000) && chk m T

lemma isP_iff (m : ℕ) (hb : m < 90000) : isP m = true ↔ m.Prime := by
  constructor
  · intro h
    simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h2, _⟩, hc⟩ := h
    by_contra hnp
    have hmf := Nat.minFac_prime (show m ≠ 1 by omega)
    have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
    have hlt : m.minFac < 300 := by nlinarith
    have := chk_sound m T T_sorted hc _ (T_complete _ hmf hlt) (by nlinarith)
    exact this (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))
  · intro hp
    simp only [isP, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hp.two_le, hb⟩, chk_complete m hp T T_two⟩

lemma isP_sound (m : ℕ) (h : isP m = true) : m.Prime := by
  have hb : m < 90000 := by
    simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2
  exact (isP_iff m hb).mp h



def okR (r : ℕ) : Bool :=
  r == 5639 || !(isP r && isP (r + 2) && isP (r + 8) && isP (r + 12) && isP (r + 14) &&
    isP (r + 18) && isP (r + 20))

def goFrom : ℕ → ℕ → Bool
  | _, 0 => true
  | a, k + 1 => okR a && goFrom (a + 1) k

lemma goFrom_sound : ∀ k a, goFrom a k = true → ∀ r, a ≤ r → r < a + k → okR r = true
  | 0, a, _, r, h1, h2 => by omega
  | k + 1, a, h, r, h1, h2 => by
    simp only [goFrom, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact h.1
    · exact goFrom_sound k (a + 1) h.2 r (by omega) (by omega)

set_option maxRecDepth 100000 in
lemma c0 : goFrom 0 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c1 : goFrom 10000 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c2 : goFrom 20000 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c3 : goFrom 30000 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c4 : goFrom 40000 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c5 : goFrom 50000 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c6 : goFrom 60000 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c7 : goFrom 70000 10000 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma c8 : goFrom 80000 8799 = true := by decide +kernel

lemma all_ok (r : ℕ) (hr : r < 88799) : okR r = true := by
  have key : ∀ i < 9, goFrom (10000 * i) (min 10000 (88799 - 10000 * i)) = true := by
    intro i hi
    interval_cases i
    exacts [c0, c1, c2, c3, c4, c5, c6, c7, c8]
  have hi : r / 10000 < 9 := by omega
  exact goFrom_sound _ _ (key _ hi) r (by omega) (by omega)

end OMA.P_oeis_a201251_R1_H2_R1_H2

open OMA.S_oeis_a201251 OMA.P_oeis_a201251_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a201251_R1_H2_R1.H2 := by
  intro r hr hs
  have h := all_ok r hr
  obtain ⟨p0, p2, p8, p12, p14, p18, p20⟩ := hs
  simp only [okR, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff] at h
  rcases h with h | h
  · exact h
  · exfalso
    simp only [(isP_iff _ (by omega)).mpr p0, (isP_iff _ (by omega)).mpr p2, (isP_iff _ (by omega)).mpr p8,
      (isP_iff _ (by omega)).mpr p12, (isP_iff _ (by omega)).mpr p14, (isP_iff _ (by omega)).mpr p18,
      (isP_iff _ (by omega)).mpr p20] at h
    simp at h
