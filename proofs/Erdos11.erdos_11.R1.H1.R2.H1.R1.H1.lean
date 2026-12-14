import OMAReductions.R_Erdos11_erdos_11_R1_H1_R2_H1_R1

-- Step Erdos11.erdos_11.R1.H1.R2.H1.R1.H1: hypothesis H1 of reduction Erdos11.erdos_11.R1.H1.R2.H1.R1
-- Credit: @AssamTx
-- H1 := ∀ L : ℕ, 8 ≤ L → L < 16384 →     5 * (∑ p ∈ (range (L.sqrt + 1)).filter (fun p => p.Prime ∧ p ≠ 2),       ((L - 1) / orderOf (2 : ZMod (p * p)) + 1)) ≤ 2 * L
-- Method: the 30 odd primes p ≤ 127 with the exact order of 2 modulo p², each order certified
-- by a Boolean check (2^o ≡ 1 and 2^d ≢ 1 for every proper divisor d of o), then the inequality
-- is checked by the kernel for every L < 16384.

namespace OMA.E11H1

open Finset

/-- Odd primes up to 127 with the multiplicative order of 2 modulo p². -/
def PO : List (ℕ × ℕ) := [(3, 6), (5, 20), (7, 21), (11, 110), (13, 156), (17, 136), (19, 342), (23, 253), (29, 812), (31, 155), (37, 1332), (41, 820), (43, 602), (47, 1081), (53, 2756), (59, 3422), (61, 3660), (67, 4422), (71, 2485), (73, 657), (79, 3081), (83, 6806), (89, 979), (97, 4656), (101, 10100), (103, 5253), (107, 11342), (109, 3924), (113, 3164), (127, 889)]

/-- Structural bounded check: `f d` for every `d < n`. -/
def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

lemma allBelow_spec (f : ℕ → Bool) : ∀ n, allBelow f n = true → ∀ d < n, f d = true := by
  intro n
  induction n with
  | zero => intro _ d hd; omega
  | succ n ih =>
    intro h d hd
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with h' | h'
    · exact ih h.2 d h'
    · subst h'; exact h.1

lemma ord_eq (n o : ℕ) (hn : 1 < n) (ho : 0 < o) (h1 : 2 ^ o % n = 1)
    (h2 : ∀ d, d < o → 0 < d → o % d = 0 → 2 ^ d % n ≠ 1) :
    orderOf (2 : ZMod n) = o := by
  have key : ∀ m, (2 : ZMod n) ^ m = 1 ↔ 2 ^ m % n = 1 := by
    intro m
    rw [show (2 : ZMod n) ^ m = ((2 ^ m : ℕ) : ZMod n) by norm_num,
      show (1 : ZMod n) = ((1 : ℕ) : ZMod n) by norm_num,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hn]
  have hpow : (2 : ZMod n) ^ o = 1 := (key o).mpr h1
  have hd : orderOf (2 : ZMod n) ∣ o := orderOf_dvd_of_pow_eq_one hpow
  have hpos : 0 < orderOf (2 : ZMod n) := Nat.pos_of_dvd_of_pos hd ho
  by_contra hne
  have hlt : orderOf (2 : ZMod n) < o := lt_of_le_of_ne (Nat.le_of_dvd ho hd) hne
  exact h2 _ hlt hpos (Nat.mod_eq_zero_of_dvd hd) ((key _).mp (pow_orderOf_eq_one _))

/-- Boolean certificate that the order of 2 modulo n is o. -/
def chk (n o : ℕ) : Bool :=
  decide (1 < n) && decide (0 < o) && (2 ^ o % n == 1) &&
    allBelow (fun d => d == 0 || o % d != 0 || 2 ^ d % n != 1) o

lemma chk_spec (n o : ℕ) (h : chk n o = true) : orderOf (2 : ZMod n) = o := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hn, ho⟩, h1⟩, h2⟩ := h
  refine ord_eq n o hn ho h1 (fun d hd hd0 hdm => ?_)
  have h3 := allBelow_spec _ o h2 d hd
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h3
  rcases h3 with (h | h) | h
  · exact absurd h (by omega)
  · exact absurd hdm h
  · exact h

lemma PO_chk : PO.all (fun q => chk (q.1 * q.1) q.2) = true := by decide +kernel

lemma PO_ord (q : ℕ × ℕ) (hq : q ∈ PO) : orderOf (2 : ZMod (q.1 * q.1)) = q.2 :=
  chk_spec _ _ (List.all_eq_true.mp PO_chk q hq)

lemma PO_nodup : (PO.map Prod.fst).Nodup := by decide +kernel

lemma PO_prime : ∀ q ∈ PO, q.1.Prime ∧ q.1 ≠ 2 := by
  simp only [PO, List.forall_mem_cons]
  norm_num

/-- Boolean trial division (only the direction prime → true is used). -/
def isPB (p : ℕ) : Bool := decide (2 ≤ p) && allBelow (fun d => decide (d < 2) || p % d != 0) p

/-- The converse direction of `allBelow_spec`. -/
lemma allBelow_of (f : ℕ → Bool) : ∀ n, (∀ d < n, f d = true) → allBelow f n = true := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    simp only [allBelow, Bool.and_eq_true]
    exact ⟨h n (by omega), ih (fun d hd => h d (by omega))⟩

lemma isPB_of_prime {p : ℕ} (hp : p.Prime) : isPB p = true := by
  simp only [isPB, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hp.two_le, allBelow_of _ p (fun d hd => ?_)⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  by_cases h2 : d < 2
  · exact Or.inl h2
  · right
    intro hmod
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

lemma small_tab : allBelow
    (fun p => !(isPB p) || p == 2 || PO.any (fun q => q.1 == p)) 128 = true := by decide +kernel

lemma mem_of_prime (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hL : p * p < 16384) :
    ∃ q ∈ PO, q.1 = p := by
  have hp128 : p < 128 := by
    by_contra h
    push Not at h
    have : 128 * 128 ≤ p * p := Nat.mul_le_mul h h
    omega
  have h := allBelow_spec _ 128 small_tab p hp128
  rw [isPB_of_prime hp] at h
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  rcases h with h | ⟨q, hq, hq'⟩
  · exact absurd h h2
  · exact ⟨q, hq, hq'⟩

/-- The bound summed over the primes `p` with `p * p ≤ M`. -/
def F (l : List (ℕ × ℕ)) (M : ℕ) : ℕ :=
  ((l.filter (fun q => decide (q.1 * q.1 ≤ M))).map (fun q => (M - 1) / q.2 + 1)).sum

lemma F_mono (l : List (ℕ × ℕ)) {L M : ℕ} (h : L ≤ M) : F l L ≤ F l M := by
  induction l with
  | nil => simp [F]
  | cons q l ih =>
    unfold F at ih ⊢
    have hdiv : (L - 1) / q.2 ≤ (M - 1) / q.2 := Nat.div_le_div_right (by omega)
    by_cases h1 : q.1 * q.1 ≤ L
    · have h2 : q.1 * q.1 ≤ M := le_trans h1 h
      simp only [List.filter_cons, h1, h2, decide_true, if_true, List.map_cons, List.sum_cons]
      generalize (L - 1) / q.2 = x at *
      generalize (M - 1) / q.2 = y at *
      omega
    · by_cases h2 : q.1 * q.1 ≤ M
      · simp only [List.filter_cons, h1, h2, decide_true, decide_false, if_true,
          Bool.false_eq_true, if_false, List.map_cons, List.sum_cons]
        generalize (L - 1) / q.2 = x at *
        generalize (M - 1) / q.2 = y at *
        omega
      · simp only [List.filter_cons, h1, h2, decide_false, Bool.false_eq_true, if_false]
        exact ih

/-- Intervals `[a, b]` covering `[8, 16383]`, on each of which `5 * F b ≤ 2 * a`. -/
def IV : List (ℕ × ℕ) := [(8, 18), (19, 30), (31, 48), (49, 66), (67, 96), (97, 132), (133, 180), (181, 252), (253, 340), (341, 460), (461, 618), (619, 822), (823, 1080), (1081, 1407), (1408, 1836), (1837, 2380), (2381, 3080), (3081, 3990), (3991, 5154), (5155, 6622), (6623, 8484), (8485, 10857), (10858, 13872), (13873, 16383)]

lemma IV_chk : IV.all (fun ab => decide (5 * F PO ab.2 ≤ 2 * ab.1)) = true := by decide +kernel

/-- The intervals are consecutive, starting at `a`, and reach past `e`. -/
def chainOK : ℕ → List (ℕ × ℕ) → ℕ → Bool
  | a, [], e => decide (e < a)
  | a, ab :: l, e => (ab.1 == a) && decide (ab.1 ≤ ab.2) && chainOK (ab.2 + 1) l e

lemma cover (l : List (ℕ × ℕ)) : ∀ a e, chainOK a l e = true → ∀ L, a ≤ L → L ≤ e →
    ∃ ab ∈ l, ab.1 ≤ L ∧ L ≤ ab.2 := by
  induction l with
  | nil =>
    intro a e h L h1 h2
    simp only [chainOK, decide_eq_true_eq] at h
    omega
  | cons ab l ih =>
    intro a e h L h1 h2
    simp only [chainOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hx, hxy⟩, hrest⟩ := h
    by_cases hL : L ≤ ab.2
    · exact ⟨ab, List.mem_cons.mpr (Or.inl rfl), by omega, hL⟩
    · obtain ⟨ab', hab', h'⟩ := ih (ab.2 + 1) e hrest L (by omega) h2
      exact ⟨ab', List.mem_cons.mpr (Or.inr hab'), h'⟩

lemma IV_chain : chainOK 8 IV 16383 = true := by decide +kernel

lemma final (L : ℕ) (h8 : 8 ≤ L) (hL : L < 16384) :
    5 * ((PO.filter (fun q => decide (q.1 * q.1 ≤ L))).map
      (fun q => (L - 1) / q.2 + 1)).sum ≤ 2 * L := by
  obtain ⟨ab, hab, h1, h2⟩ := cover IV 8 16383 IV_chain L h8 (by omega)
  have hc := List.all_eq_true.mp IV_chk ab hab
  simp only [decide_eq_true_eq] at hc
  have hm := F_mono PO h2
  unfold F at hm hc
  omega

end OMA.E11H1

open OMA.E11H1 Finset in
theorem OMA.solution : OMA.R_Erdos11_erdos_11_R1_H1_R2_H1_R1.H1 := by
  intro L hL8 hL
  have hS : (range (L.sqrt + 1)).filter (fun p => p.Prime ∧ p ≠ 2) =
      ((PO.filter (fun q => decide (q.1 * q.1 ≤ L))).map Prod.fst).toFinset := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_map,
      List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hp1, hp2, hp3⟩
      have hpp : p * p ≤ L := Nat.le_sqrt.mp (by omega)
      obtain ⟨q, hq, hqp⟩ := mem_of_prime p hp2 hp3 (by omega)
      subst hqp
      exact ⟨q, ⟨hq, hpp⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hqL⟩, rfl⟩
      obtain ⟨h1, h2⟩ := PO_prime q hq
      exact ⟨by have := Nat.le_sqrt.mpr hqL; omega, h1, h2⟩
  have hnd : ((PO.filter (fun q => decide (q.1 * q.1 ≤ L))).map Prod.fst).Nodup :=
    PO_nodup.sublist (List.Sublist.map _ (by apply List.filter_sublist))
  rw [hS, List.sum_toFinset _ hnd, List.map_map]
  have e : ∀ q ∈ PO.filter (fun q => decide (q.1 * q.1 ≤ L)),
      ((fun p => (L - 1) / orderOf (2 : ZMod (p * p)) + 1) ∘ Prod.fst) q =
        (fun q : ℕ × ℕ => (L - 1) / q.2 + 1) q := by
    intro q hq
    simp only [Function.comp_apply]
    rw [PO_ord q (List.mem_of_mem_filter hq)]
  rw [List.map_congr_left e]
  exact final L hL8 hL
