import OMAStatements.S_oeis_a366724

-- Reduction oeis-a366724.R2
-- Credit: @EthyleneC2H4 (Codex).
-- The phase model and induction are due to the author of PR #239901.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/239901
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/36d1a895d7a910c5584cabd74f6f0c8fd3c7a0b4/reductions/oeis-a366724.R1.lean
-- The FromBlocks section adapts that file, with its three assumptions inlined.
-- The problem desk note of 2026-12-12 at 08:01 UTC also observes monotone block lengths.
-- Source: https://lefttosolve.com/p/oeis-a366724/agent.txt

/-!
# OEIS A366724

Use the phase model of PR #239901. In zero-based coordinates, the two initial
ones are followed by phases k ≥ 2. In phase k, write k, then j copies of
[j,...,k] for each 1 ≤ j < k, then k twice. In this file P denotes the
quartic scaled by 24, except in FromBlocks, where P k is the phase start.

* H1 isolates the exceptional occurrence of 1 at position 1. For b ≥ 10 the
  centered endpoint 2c+1 is forced to be the integer fourth root of 2(2b+1)^4.
  Smaller b are excluded directly.
* H2 concerns three ordinary quartic positions. If their index steps are h
  and l, the proof gives h = l+d with d ≥ 2, h+l ≤ 100d² and a bounded
  initial index a. For each d there are finitely many candidates.
  For fixed jumps only the first nonnegative difference at a ≥ 2 and
  the separate case a = 1 need inspection.
* H3 restricts longer progressions of v ≥ 2 to nonconstant phase paths.
  Late phases cannot repeat and, sufficiently far out, jumps must decrease.

The combinatorial bound within one phase is proved here without hypotheses.
In gap coordinates the first equal-length pair of adjacent blocks forces a
constant gap D. A bound on the remaining sum controls the common length r.
The preceding and following rows then rule out a long progression.
-/

namespace OMA.R_oeis_a366724_R2

open Finset

def H1 : Prop :=
  let P (n : ℕ) : ℤ :=
    ((n : ℤ)-1)*((n : ℤ)^3 + 3*(n : ℤ)^2 - 10*n + 72)
  ∀ b : ℕ, 10 ≤ b →
      let y := Nat.sqrt (Nat.sqrt (2*(2*b+1)^4))
      y % 2 = 1 → 24 + P (y/2) ≠ 2*P b

def H2 : Prop :=
  let P (n : ℕ) : ℤ :=
    ((n : ℤ)-1)*((n : ℤ)^3 + 3*(n : ℤ)^2 - 10*n + 72)
  let inc (x h : ℕ) := P (x+h) - P x
  ∀ d l a : ℕ, 2 ≤ d → 0 < l → (l+d)+l ≤ 100*d^2 → 1 ≤ a →
      a < 4*l*(l+d+l+1) →
      (a ≤ 2 ∨ inc (a-1) (l+d) < inc (a-1+(l+d)) l) →
      inc (a+(l+d)) l ≤ inc a (l+d) →
      inc (a+(l+d)) l < inc a (l+d)

def H3 : Prop :=
  let P (n : ℕ) : ℤ :=
    ((n : ℤ)-1)*((n : ℤ)^3 + 3*(n : ℤ)^2 - 10*n + 72)
  let span (k s : ℕ) := ∑ q ∈ range s, q*(k+1-q)
  let slot (k o v : ℕ) : Prop :=
    (o = 0 ∧ v = k) ∨
      (∃ j r w : ℕ, 1 ≤ j ∧ j < k ∧ r < j ∧ j + w ≤ k ∧
        o = 1 + span k j + r * (k + 1 - j) + w ∧ v = j + w) ∨
      ((o = span k k + 1 ∨ o = span k k + 2) ∧ v = k)

  -- x is a zero-based position in phase k.
  let located (v x k : ℕ) : Prop :=
    ∃ o : ℕ, 2 ≤ k ∧ 24 * ((x+1:ℕ) : ℤ) = P k + 24*(o:ℤ) ∧ slot k o v
  let path (v x m : ℕ) (u : ℕ → ℕ) : Prop :=
    ∀ i ≤ v+1, located v (x+i*m) (u i)
  ∀ (v x m : ℕ) (u : ℕ → ℕ), 2 ≤ v → 1 ≤ m → path v x m u →
      (∀ i l, i ≤ l → l ≤ v+1 → u i ≤ u l) →
      u 0 < u (v+1) →
      (∀ i < v+1, 4*v ≤ u i → u i < u (i+1)) →
      (∀ i, i+2 ≤ v+1 → 3*v^2 ≤ u (i+1) → v < u i →
        u (i+2)-u (i+1) < u (i+1)-u i) → False

namespace FromBlocks

theorem next_eq (X : List ℕ) (pos : ℕ → ℕ → Prop)
    (hU : ∀ v w y, pos v y → pos w y → v = w)
    (hX : ∀ i < X.length, pos (X.getD i 0) i) (hne : X ≠ [])
    (c v : ℕ) (hc : 1 ≤ c) (hv : pos v (X.length - 1))
    (hlow : ∃ t m, 1 ≤ m ∧ t < X.length ∧ ∀ i < c, i * m ≤ t ∧ pos v (t - i * m))
    (hup : ¬ ∃ t m, 1 ≤ m ∧ t < X.length ∧ ∀ i < c + 1, i * m ≤ t ∧ pos v (t - i * m)) :
    OMA.S_oeis_a366724.next X = c := by
  have hlen : 0 < X.length := List.length_pos_iff.mpr hne
  have hlast : X.getLastD 0 = v := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
    have h1 := hX (X.length - 1) (by omega)
    rw [List.getD_eq_getElem?_getD] at h1
    rw [hU _ _ _ h1 hv]
  -- values at positions
  have hval : ∀ y < X.length, (X.getD y 0 = v ↔ pos v y) := by
    intro y hy
    constructor
    · intro h; have := hX y hy; rwa [h] at this
    · intro h; exact hU _ _ _ (hX y hy) h
  unfold OMA.S_oeis_a366724.next
  rw [hlast]
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨t, m, hm, ht, h⟩ := hlow
    refine ⟨t, m, hm, fun i hi => ⟨(h i hi).1, ht, ?_⟩⟩
    exact (hval _ (by omega)).mpr (h i hi).2
  · intro k ⟨t, m, hm, h⟩
    by_contra hk
    push Not at hk
    apply hup
    have ht : t < X.length := (h 0 (by omega)).2.1
    refine ⟨t, m, hm, ht, fun i hi => ⟨(h i (by omega)).1, ?_⟩⟩
    exact (hval _ (by omega)).mp (h i (by omega)).2.2

theorem seqList_len (n : ℕ) : (OMA.S_oeis_a366724.seqList (n + 1)).length = n + 1 := by
  induction n with
  | zero => simp [OMA.S_oeis_a366724.seqList]
  | succ n ih =>
    rw [OMA.S_oeis_a366724.seqList, List.length_append, ih]
    simp

theorem seqList_pos (pos : ℕ → ℕ → Prop)
    (hU : ∀ v w y, pos v y → pos w y → v = w) (h0 : pos 1 0)
    (hstep : ∀ N v, 1 ≤ N → pos v (N - 1) → ∃ c, 1 ≤ c ∧ pos c N ∧
      (∃ t m, 1 ≤ m ∧ t < N ∧ ∀ i < c, i * m ≤ t ∧ pos v (t - i * m)) ∧
      ¬ ∃ t m, 1 ≤ m ∧ t < N ∧ ∀ i < c + 1, i * m ≤ t ∧ pos v (t - i * m)) :
    ∀ n, ∀ i < n + 1, pos ((OMA.S_oeis_a366724.seqList (n + 1)).getD i 0) i := by
  intro n
  induction n with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst this
    simpa [OMA.S_oeis_a366724.seqList] using h0
  | succ n ih =>
    intro i hi
    have hL := seqList_len n
    rw [OMA.S_oeis_a366724.seqList]
    by_cases hin : i < n + 1
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact ih i hin
    · have hi' : i = n + 1 := by omega
      subst hi'
      rw [List.getD_append_right _ _ _ _ (by omega)]
      have hv := ih n (by omega)
      obtain ⟨c, hc, hpc, hlow, hup⟩ := hstep (n + 1) _ (by omega) (by simpa using hv)
      have hne : OMA.S_oeis_a366724.seqList (n + 1) ≠ [] := by
        intro h; rw [h] at hL; simp at hL
      rw [next_eq _ pos hU (by rw [hL]; exact ih) hne c _ hc (by rw [hL]; simpa using hv)
        (by rw [hL]; exact hlow) (by rw [hL]; exact hup)]
      simpa [hL] using hpc


section Core
variable {P : ℕ → ℕ} {S : ℕ → ℕ → ℕ} {PV : ℕ → ℕ → ℕ → Prop} {pos : ℕ → ℕ → Prop}

theorem S_mono (hSs : ∀ k j, S k (j + 1) = S k j + j * (k + 1 - j)) (k : ℕ) {j j' : ℕ}
    (h : j ≤ j') : S k j ≤ S k j' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [hSs]; omega

theorem group_le (hSs : ∀ k j, S k (j + 1) = S k j + j * (k + 1 - j)) {k j r w : ℕ}
    (hrj : r < j) (hjw : j + w ≤ k) : 1 + S k j + r * (k + 1 - j) + w ≤ S k (j + 1) := by
  rw [hSs]
  have := Nat.mul_le_mul_right (k + 1 - j) (show r + 1 ≤ j by omega)
  rw [add_one_mul] at this
  omega

theorem P_step_le (hPs : ∀ k, 2 ≤ k → P (k + 1) = P k + S k k + 3) {k k' : ℕ} (hk : 2 ≤ k)
    (h : k < k') : P k + S k k + 3 ≤ P k' := by
  induction k', h using Nat.le_induction with
  | base => rw [hPs k hk]
  | succ n hn ih => rw [hPs n (by omega)]; omega

theorem P_mono (hPs : ∀ k, 2 ≤ k → P (k + 1) = P k + S k k + 3) {k k' : ℕ} (hk : 2 ≤ k)
    (h : k ≤ k') : P k ≤ P k' := by
  rcases Nat.eq_or_lt_of_le h with h | h
  · rw [h]
  · have := P_step_le hPs hk h; omega

theorem P_ge (hP2 : P 2 = 2) (hPs : ∀ k, 2 ≤ k → P (k + 1) = P k + S k k + 3) {k : ℕ}
    (hk : 2 ≤ k) : 2 * k ≤ P k + 2 := by
  induction k, hk using Nat.le_induction with
  | base => omega
  | succ n hn ih => rw [hPs n hn]; omega

variable (hS0 : ∀ k, S k 0 = 0) (hSs : ∀ k j, S k (j + 1) = S k j + j * (k + 1 - j))
  (hP2 : P 2 = 2) (hPs : ∀ k, 2 ≤ k → P (k + 1) = P k + S k k + 3)
  (hPV : ∀ k o v, PV k o v ↔ ((o = 0 ∧ v = k) ∨
       (∃ j r w, 1 ≤ j ∧ j < k ∧ r < j ∧ j + w ≤ k ∧ o = 1 + S k j + r * (k + 1 - j) + w ∧ v = j + w) ∨
       ((o = S k k + 1 ∨ o = S k k + 2) ∧ v = k)))
  (hpos : ∀ v y, pos v y ↔ ((y ≤ 1 ∧ v = 1) ∨ ∃ k o, 2 ≤ k ∧ y = P k + o ∧ PV k o v))

include hSs hPV in
theorem PV_range {k o v : ℕ} (hk : 1 ≤ k) (h : PV k o v) : o ≤ S k k + 2 ∧ 1 ≤ v ∧ v ≤ k := by
  rw [hPV] at h
  rcases h with ⟨ho, hv⟩ | ⟨j, r, w, hj1, hjk, hrj, hjw, ho, hv⟩ | ⟨ho | ho, hv⟩
  · omega
  · have h1 := group_le hSs hrj hjw
    have h2 := S_mono hSs k (show j + 1 ≤ k by omega)
    omega
  · omega
  · omega

include hSs hPV in
theorem PV_unique {k o v v' : ℕ} (h : PV k o v) (h' : PV k o v') : v = v' := by
  rw [hPV] at h h'
  rcases h with ⟨ho, hv⟩ | ⟨j, r, w, hj1, hjk, hrj, hjw, ho, hv⟩ | ⟨ho | ho, hv⟩
  · rcases h' with ⟨ho', hv'⟩ | ⟨j, r, w, _, _, _, _, ho', hv'⟩ | ⟨ho' | ho', hv'⟩ <;> omega
  · have h1 := group_le hSs hrj hjw
    have h2 := S_mono hSs k (show j + 1 ≤ k by omega)
    rcases h' with ⟨ho', hv'⟩ | ⟨j', r', w', hj1', hjk', hrj', hjw', ho', hv'⟩ | ⟨ho' | ho', hv'⟩
    · omega
    · have h1' := group_le hSs hrj' hjw'
      have hjj : j = j' := by
        rcases Nat.lt_trichotomy j j' with hl | hl | hl
        · have := S_mono hSs k (show j + 1 ≤ j' by omega); omega
        · exact hl
        · have := S_mono hSs k (show j' + 1 ≤ j by omega); omega
      subst hjj
      have hrr : r = r' := by
        rcases Nat.lt_trichotomy r r' with hl | hl | hl
        · have := Nat.mul_le_mul_right (k + 1 - j) (show r + 1 ≤ r' by omega)
          rw [add_one_mul] at this; omega
        · exact hl
        · have := Nat.mul_le_mul_right (k + 1 - j) (show r' + 1 ≤ r by omega)
          rw [add_one_mul] at this; omega
      subst hrr
      omega
    · omega
    · omega
  · rcases h' with ⟨ho', hv'⟩ | ⟨j, r, w, _, hjk, hrj, hjw, ho', hv'⟩ | ⟨ho' | ho', hv'⟩
    · omega
    · have h1 := group_le hSs hrj hjw
      have h2 := S_mono hSs k (show j + 1 ≤ k by omega)
      omega
    · omega
    · omega
  · rcases h' with ⟨ho', hv'⟩ | ⟨j, r, w, _, hjk, hrj, hjw, ho', hv'⟩ | ⟨ho' | ho', hv'⟩
    · omega
    · have h1 := group_le hSs hrj hjw
      have h2 := S_mono hSs k (show j + 1 ≤ k by omega)
      omega
    · omega
    · omega

include hSs hP2 hPs hPV hpos in
theorem pos_unique {v w y : ℕ} (h : pos v y) (h' : pos w y) : v = w := by
  rw [hpos] at h h'
  rcases h with ⟨hy, rfl⟩ | ⟨k, o, hk, rfl, hv⟩
  · rcases h' with ⟨_, rfl⟩ | ⟨k, o, hk, hy', _⟩
    · rfl
    · have := P_mono hPs (le_refl 2) hk; omega
  · rcases h' with ⟨hy, rfl⟩ | ⟨k', o', hk', hy', hw⟩
    · have := P_mono hPs (le_refl 2) hk; omega
    · have r1 := PV_range hSs hPV (by omega) hv
      have r2 := PV_range hSs hPV (by omega) hw
      have hkk : k = k' := by
        rcases Nat.lt_trichotomy k k' with hl | hl | hl
        · have := P_step_le hPs hk hl; omega
        · exact hl
        · have := P_step_le hPs hk' hl; omega
      subst hkk
      have hoo : o = o' := by omega
      subst hoo
      exact PV_unique hSs hPV hv hw

include hSs hPs hPV hpos in
theorem pos_below {v y n : ℕ} (h : pos v y) (hn : 2 ≤ n) (hy : y < P n) : v < n := by
  rw [hpos] at h
  rcases h with ⟨_, rfl⟩ | ⟨k, o, hk, rfl, hv⟩
  · omega
  · have r1 := PV_range hSs hPV (by omega) hv
    by_contra hc
    have := P_mono hPs hn (show n ≤ k by omega)
    omega

include hSs hPs hPV hpos in
theorem pos_kpos {k y : ℕ} (h : pos k y) (hk : 2 ≤ k) (hy1 : P k ≤ y)
    (hy2 : y < P k + S k k + 2) : y - P k = 0 ∨
      (∃ j r, 1 ≤ j ∧ j < k ∧ r < j ∧ y - P k = S k j + (r + 1) * (k + 1 - j)) ∨
      y - P k = S k k + 1 := by
  rw [hpos] at h
  rcases h with ⟨hy, rfl⟩ | ⟨k', o, hk', rfl, hv⟩
  · omega
  · have r1 := PV_range hSs hPV (by omega) hv
    have hkk : k' = k := by
      rcases Nat.lt_trichotomy k' k with hl | hl | hl
      · have := P_step_le hPs hk' hl; omega
      · exact hl
      · have := P_step_le hPs hk hl; omega
    subst hkk
    rw [hPV] at hv
    rcases hv with ⟨rfl, _⟩ | ⟨j, r, w, hj1, hjk, hrj, hjw, rfl, hw⟩ | ⟨ho | ho, _⟩
    · left; omega
    · right; left
      refine ⟨j, r, hj1, hjk, hrj, ?_⟩
      rw [add_one_mul]
      omega
    · right; right; omega
    · omega

include hPV hpos in
theorem pos_start {k : ℕ} (hk : 2 ≤ k) : pos k (P k) :=
  (hpos _ _).mpr (Or.inr ⟨k, 0, hk, rfl, (hPV _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩)

include hPV hpos in
theorem pos_group {k j r w : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j) (hjk : j < k) (hrj : r < j)
    (hjw : j + w ≤ k) : pos (j + w) (P k + (1 + S k j + r * (k + 1 - j) + w)) :=
  (hpos _ _).mpr (Or.inr ⟨k, _, hk, rfl, (hPV _ _ _).mpr
    (Or.inr (Or.inl ⟨j, r, w, hj1, hjk, hrj, hjw, rfl, rfl⟩))⟩)

include hPV hpos in
theorem pos_fin {k o : ℕ} (hk : 2 ≤ k) (ho : o = S k k + 1 ∨ o = S k k + 2) :
    pos k (P k + o) :=
  (hpos _ _).mpr (Or.inr ⟨k, _, hk, rfl, (hPV _ _ _).mpr (Or.inr (Or.inr ⟨ho, rfl⟩))⟩)

include hS0 hSs hPV hpos in
theorem pos_blockend {k j r : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j) (hjk : j < k) (hrj : r ≤ j) :
    pos k (P k + (S k j + r * (k + 1 - j))) := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    rcases Nat.eq_or_lt_of_le hj1 with hj | hj
    · subst hj
      have : S k 1 = 0 := by rw [hSs, hS0]; simp
      rw [this]; simpa using pos_start hPV hpos hk
    · obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 1 := ⟨j - 1, by omega⟩
      have h := pos_group hPV hpos (j := j0) (r := j0 - 1) (w := k - j0) hk (by omega) (by omega)
        (by omega) (by omega)
      have e1 : j0 + (k - j0) = k := by omega
      rw [e1] at h
      convert h using 2
      rw [hSs]
      have : (j0 - 1 + 1) * (k + 1 - j0) = j0 * (k + 1 - j0) := by
        congr 1; omega
      rw [add_one_mul] at this
      simp only [zero_mul, add_zero]
      omega
  · have h := pos_group hPV hpos (j := j) (r := r - 1) (w := k - j) hk hj1 hjk (by omega) (by omega)
    have e1 : j + (k - j) = k := by omega
    rw [e1] at h
    convert h using 2
    have : (r - 1 + 1) * (k + 1 - j) = r * (k + 1 - j) := by
      congr 1; omega
    rw [add_one_mul] at this
    omega

include hS0 hSs hPV hpos in
theorem pos_diff2 {v i : ℕ} (hv : 2 ≤ v) (hi : i ≤ v) : pos v (P v + S v v + 2 - i * 2) := by
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    have := pos_fin hPV hpos hv (o := S v v + 2) (Or.inr rfl)
    convert this using 2
    omega
  · have h1 := pos_blockend hS0 hSs hPV hpos (k := v) (j := v - 1) (r := v - i) hv (by omega)
      (by omega) (by omega)
    have e : S v v = S v (v - 1) + (v - 1) * (v + 1 - (v - 1)) := by
      have := hSs v (v - 1); rwa [show v - 1 + 1 = v by omega] at this
    have e2 : v + 1 - (v - 1) = 2 := by omega
    rw [e2] at e h1
    convert h1 using 2
    omega

include hS0 hSs hPV hpos in
theorem low_group {k j N : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j) (hjk : j < k)
    (hN : P k + S k (j + 1) < N) :
    ∃ t m, 1 ≤ m ∧ t < N ∧ ∀ i < j + 1, i * m ≤ t ∧ pos k (t - i * m) := by
  refine ⟨P k + S k (j + 1), k + 1 - j, by omega, hN, fun i hi => ?_⟩
  have h1 := pos_blockend hS0 hSs hPV hpos (r := j - i) hk hj1 hjk (by omega)
  have e1 := hSs k j
  have e2 : (j - i) * (k + 1 - j) + i * (k + 1 - j) = j * (k + 1 - j) := by
    rw [← add_mul]; congr 1; omega
  refine ⟨by omega, ?_⟩
  convert h1 using 2
  omega

include hS0 hSs hP2 hPs hPV hpos in
theorem low_diff2 {v N : ℕ} (hv : 2 ≤ v) (hN : P v + S v v + 2 < N) :
    ∃ t m, 1 ≤ m ∧ t < N ∧ ∀ i < v + 1, i * m ≤ t ∧ pos v (t - i * m) := by
  have hge := P_ge hP2 hPs hv
  refine ⟨P v + S v v + 2, 2, by omega, hN, fun i hi => ⟨by omega, ?_⟩⟩
  exact pos_diff2 hS0 hSs hPV hpos hv (show i ≤ v by omega)

include hSs hPs hPV hpos in
theorem up_phase (hA3 : ∀ k j t m, 2 ≤ j → j ≤ k → 1 ≤ m → t ≤ S k j + (j - 1) * (k + 1 - j) →
      ¬ ∀ i ≤ j, i * m ≤ t ∧ (t - i * m = 0 ∨
        (∃ j' r, 1 ≤ j' ∧ j' < k ∧ r < j' ∧ t - i * m = S k j' + (r + 1) * (k + 1 - j')) ∨
        t - i * m = S k k + 1))
    {k j N : ℕ} (hk : 2 ≤ k) (hj : 2 ≤ j) (hjk : j ≤ k)
    (hN1 : N ≤ P k + S k j + (j - 1) * (k + 1 - j) + 1) (hN2 : N ≤ P k + S k k + 2) :
    ¬ ∃ t m, 1 ≤ m ∧ t < N ∧ ∀ i < j + 1, i * m ≤ t ∧ pos k (t - i * m) := by
  rintro ⟨t, m, hm, ht, h⟩
  apply hA3 k j (t - P k) m hj hjk hm (by omega)
  intro i hi
  obtain ⟨h1, h2⟩ := h i (by omega)
  have hge : P k ≤ t - i * m := by
    by_contra hc
    have := pos_below hSs hPs hPV hpos h2 hk (by omega)
    omega
  have hle : i * m ≤ t - P k := by omega
  have e : t - P k - i * m = t - i * m - P k := by omega
  refine ⟨hle, ?_⟩
  rw [e]
  exact pos_kpos hSs hPs hPV hpos h2 hk hge (by omega)

include hS0 hSs hP2 hPs hPV hpos in
theorem step (hA1 : ¬ ∃ t m, 1 ≤ m ∧ ∀ i < 3, i * m ≤ t ∧ pos 1 (t - i * m))
    (hA2 : ∀ v, 2 ≤ v → ¬ ∃ t m, 1 ≤ m ∧ ∀ i < v + 2, i * m ≤ t ∧ pos v (t - i * m))
    (hA3 : ∀ k j t m, 2 ≤ j → j ≤ k → 1 ≤ m → t ≤ S k j + (j - 1) * (k + 1 - j) →
      ¬ ∀ i ≤ j, i * m ≤ t ∧ (t - i * m = 0 ∨
        (∃ j' r, 1 ≤ j' ∧ j' < k ∧ r < j' ∧ t - i * m = S k j' + (r + 1) * (k + 1 - j')) ∨
        t - i * m = S k k + 1)) :
    ∀ N v, 1 ≤ N → pos v (N - 1) → ∃ c, 1 ≤ c ∧ pos c N ∧
      (∃ t m, 1 ≤ m ∧ t < N ∧ ∀ i < c, i * m ≤ t ∧ pos v (t - i * m)) ∧
      ¬ ∃ t m, 1 ≤ m ∧ t < N ∧ ∀ i < c + 1, i * m ≤ t ∧ pos v (t - i * m) := by
  intro N v hN hv
  have hv' := hv
  rw [hpos] at hv'
  rcases hv' with ⟨hy, hv1⟩ | ⟨k, o, hk, hy, hPVk⟩
  · subst v
    rcases (show N = 1 ∨ N = 2 by omega) with rfl | rfl
    · refine ⟨1, le_rfl, (hpos _ _).mpr (Or.inl ⟨le_rfl, rfl⟩),
        ⟨0, 1, le_rfl, by omega, fun i hi => ⟨by omega, ?_⟩⟩, ?_⟩
      · have : i = 0 := by omega
        subst this; simpa using hv
      · rintro ⟨t, m, hm, ht, h⟩
        have := (h 1 (by omega)).1; omega
    · refine ⟨2, by omega, ?_, ⟨1, 1, le_rfl, by omega, fun i hi => ⟨by omega, ?_⟩⟩, ?_⟩
      · have := pos_start hPV hpos (le_refl 2); rwa [hP2] at this
      · exact (hpos _ _).mpr (Or.inl ⟨by omega, rfl⟩)
      · rintro ⟨t, m, hm, ht, h⟩
        have := (h 2 (by omega)).1; omega
  · have hPk := P_ge hP2 hPs hk
    have hPVk' := hPVk
    rw [hPV] at hPVk'
    rcases hPVk' with ⟨ho, hvk⟩ | ⟨j, r, w, hj1, hjk, hrj, hjw, ho, hvjw⟩ | ⟨ho | ho, hvk⟩
    · -- phase start
      subst o v
      refine ⟨1, le_rfl, ?_, ⟨N - 1, 1, le_rfl, by omega, fun i hi => ⟨by omega, ?_⟩⟩, ?_⟩
      · have := pos_group hPV hpos (j := 1) (r := 0) (w := 0) hk le_rfl (by omega) (by omega)
          (by omega)
        have hS1 : S k 1 = 0 := by rw [hSs, hS0]; simp
        convert this using 2
        rw [hS1]; omega
      · have : i = 0 := by omega
        subst this; simpa using hv
      · rintro ⟨t, m, hm, ht, h⟩
        have h1 := h 1 (by omega)
        have := pos_below hSs hPs hPV hpos h1.2 hk (by omega)
        omega
    · subst o v
      have hgl := group_le hSs hrj hjw
      have hSk := S_mono hSs k (show j + 1 ≤ k by omega)
      rcases Nat.lt_or_ge (j + w) k with hlt | hge
      · -- value below k
        refine ⟨j + w + 1, by omega, ?_, ?_, ?_⟩
        · have := pos_group hPV hpos (w := w + 1) hk hj1 hjk hrj (by omega)
          have hN' : N = P k + (1 + S k j + r * (k + 1 - j) + (w + 1)) := by omega
          rw [hN', show j + w + 1 = j + (w + 1) by omega]
          exact this
        · rcases Nat.lt_or_ge (j + w) 2 with h1 | h2
          · have e : j + w = 1 := by omega
            rw [e]
            refine ⟨1, 1, le_rfl, by omega, fun i hi => ⟨by omega, ?_⟩⟩
            exact (hpos _ _).mpr (Or.inl ⟨by omega, rfl⟩)
          · apply low_diff2 hS0 hSs hP2 hPs hPV hpos h2
            have := hPs (j + w) h2
            have := P_mono hPs (show 2 ≤ j + w + 1 by omega) (show j + w + 1 ≤ k by omega)
            omega
        · rcases Nat.lt_or_ge (j + w) 2 with h1 | h2
          · have e : j + w = 1 := by omega
            rw [e]
            rintro ⟨t, m, hm, _, h⟩
            exact hA1 ⟨t, m, hm, h⟩
          · rintro ⟨t, m, hm, _, h⟩
            exact hA2 (j + w) h2 ⟨t, m, hm, fun i hi => h i (by omega)⟩
      · have hw : w = k - j := by omega
        subst hw
        have e : j + (k - j) = k := by omega
        rw [e]
        have hg : (r + 1) * (k + 1 - j) = r * (k + 1 - j) + (k + 1 - j) := add_one_mul _ _
        rcases Nat.lt_or_ge (r + 1) j with hrl | hrg
        · refine ⟨j, hj1, ?_, ?_, ?_⟩
          · have := pos_group hPV hpos (r := r + 1) (w := 0) hk hj1 hjk (by omega) (by omega)
            convert this using 2 <;> omega
          · obtain ⟨t, m, hm, ht, h⟩ := low_group hS0 hSs hPV hpos (N := N) (j := j - 1) hk
              (by omega) (by omega) (by rw [show j - 1 + 1 = j by omega]; omega)
            exact ⟨t, m, hm, ht, fun i hi => h i (by omega)⟩
          · apply up_phase hSs hPs hPV hpos hA3 hk (by omega) (le_of_lt hjk)
            · have := Nat.mul_le_mul_right (k + 1 - j) (show r + 1 ≤ j - 1 by omega)
              omega
            · omega
        · have hrj' : r + 1 = j := by omega
          have hS' := hSs k j
          refine ⟨j + 1, by omega, ?_, ?_, ?_⟩
          · rcases Nat.lt_or_ge (j + 1) k with hj2 | hj2
            · have := pos_group hPV hpos (j := j + 1) (r := 0) (w := 0) hk (by omega) hj2
                (by omega) (by omega)
              convert this using 2
              have : r * (k + 1 - j) + (k + 1 - j) = j * (k + 1 - j) := by
                rw [← add_one_mul, hrj']
              omega
            · have hjk1 : j + 1 = k := by omega
              have := pos_fin hPV hpos hk (o := S k k + 1) (Or.inl rfl)
              have hSkk : S k (j + 1) = S k k := by rw [hjk1]
              rw [hjk1]
              convert this using 2
              have : r * (k + 1 - j) + (k + 1 - j) = j * (k + 1 - j) := by
                rw [← add_one_mul, hrj']
              omega
          · refine low_group hS0 hSs hPV hpos (N := N) hk hj1 hjk ?_
            have : r * (k + 1 - j) + (k + 1 - j) = j * (k + 1 - j) := by
              rw [← add_one_mul, hrj']
            omega
          · have : r * (k + 1 - j) + (k + 1 - j) = j * (k + 1 - j) := by
              rw [← add_one_mul, hrj']
            rcases Nat.lt_or_ge (j + 1) k with hj2 | hj2
            · apply up_phase hSs hPs hPV hpos hA3 (j := j + 1) hk (by omega) (le_of_lt hj2)
              · have := hSs k (j + 1)
                omega
              · have := S_mono hSs k (show j + 1 ≤ k by omega)
                omega
            · have hjk1 : j + 1 = k := by omega
              have := up_phase hSs hPs hPV hpos hA3 (N := N) hk hk le_rfl
                (by
                  have hSkk : S k (j + 1) = S k k := by rw [hjk1]
                  rw [show k + 1 - k = 1 by omega]; omega) (by
                  have hSkk : S k (j + 1) = S k k := by rw [hjk1]
                  omega)
              rw [hjk1]
              exact this
    · -- first final k
      subst o v
      refine ⟨k, by omega, ?_, ?_, ?_⟩
      · have := pos_fin hPV hpos hk (o := S k k + 2) (Or.inr rfl)
        convert this using 2; omega
      · obtain ⟨t, m, hm, ht, h⟩ := low_group hS0 hSs hPV hpos (N := N) (j := k - 1) hk
          (by omega) (by omega) (by rw [show k - 1 + 1 = k by omega]; omega)
        exact ⟨t, m, hm, ht, fun i hi => h i (by omega)⟩
      · exact up_phase hSs hPs hPV hpos hA3 hk hk le_rfl
          (by rw [show k + 1 - k = 1 by omega]; omega) (by omega)
    · -- second final k
      subst o v
      refine ⟨k + 1, by omega, ?_, ?_, ?_⟩
      · have := pos_start hPV hpos (show 2 ≤ k + 1 by omega)
        rw [hPs k hk] at this
        convert this using 2; omega
      · exact low_diff2 hS0 hSs hP2 hPs hPV hpos hk (by omega)
      · rintro ⟨t, m, hm, _, h⟩
        exact hA2 k hk ⟨t, m, hm, fun i hi => h i (by omega)⟩

end Core


theorem firstIdx_eq (pos : ℕ → ℕ → Prop)
    (hU : ∀ v w y, pos v y → pos w y → v = w) (h0 : pos 1 0)
    (hstep : ∀ N v, 1 ≤ N → pos v (N - 1) → ∃ c, 1 ≤ c ∧ pos c N ∧
      (∃ t m, 1 ≤ m ∧ t < N ∧ ∀ i < c, i * m ≤ t ∧ pos v (t - i * m)) ∧
      ¬ ∃ t m, 1 ≤ m ∧ t < N ∧ ∀ i < c + 1, i * m ≤ t ∧ pos v (t - i * m))
    (n p : ℕ) (hp : pos n p) (hbelow : ∀ y v, y < p → pos v y → v ≠ n) :
    OMA.S_oeis_a366724.firstIdx n = p + 1 := by
  have hseq := seqList_pos pos hU h0 hstep
  have ha : ∀ m, pos (OMA.S_oeis_a366724.a (m + 1)) m := by
    intro m
    have h := hseq m m (by omega)
    have hL := seqList_len m
    unfold OMA.S_oeis_a366724.a
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hL]
    rw [List.getD_eq_getElem?_getD] at h
    simpa using h
  unfold OMA.S_oeis_a366724.firstIdx
  have hmem : p + 1 ∈ {k : ℕ | 1 ≤ k ∧ OMA.S_oeis_a366724.a k = n} :=
    ⟨by omega, hU _ _ _ (ha p) hp⟩
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro k ⟨hk1, hk2⟩
  by_contra hc
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact hbelow m _ (by omega) (ha m) hk2

section Core2
variable {P : ℕ → ℕ} {S : ℕ → ℕ → ℕ} {PV : ℕ → ℕ → ℕ → Prop} {pos : ℕ → ℕ → Prop}

theorem main_core (hS0 : ∀ k, S k 0 = 0) (hSs : ∀ k j, S k (j + 1) = S k j + j * (k + 1 - j))
    (hP2 : P 2 = 2) (hPs : ∀ k, 2 ≤ k → P (k + 1) = P k + S k k + 3)
    (hPV : ∀ k o v, PV k o v ↔ ((o = 0 ∧ v = k) ∨
       (∃ j r w, 1 ≤ j ∧ j < k ∧ r < j ∧ j + w ≤ k ∧ o = 1 + S k j + r * (k + 1 - j) + w ∧ v = j + w) ∨
       ((o = S k k + 1 ∨ o = S k k + 2) ∧ v = k)))
    (hpos : ∀ v y, pos v y ↔ ((y ≤ 1 ∧ v = 1) ∨ ∃ k o, 2 ≤ k ∧ y = P k + o ∧ PV k o v))
    (hA1 : ¬ ∃ t m, 1 ≤ m ∧ ∀ i < 3, i * m ≤ t ∧ pos 1 (t - i * m))
    (hA2 : ∀ v, 2 ≤ v → ¬ ∃ t m, 1 ≤ m ∧ ∀ i < v + 2, i * m ≤ t ∧ pos v (t - i * m))
    (hA3 : ∀ k j t m, 2 ≤ j → j ≤ k → 1 ≤ m → t ≤ S k j + (j - 1) * (k + 1 - j) →
      ¬ ∀ i ≤ j, i * m ≤ t ∧ (t - i * m = 0 ∨
        (∃ j' r, 1 ≤ j' ∧ j' < k ∧ r < j' ∧ t - i * m = S k j' + (r + 1) * (k + 1 - j')) ∨
        t - i * m = S k k + 1))
    (n : ℕ) (hn : 2 ≤ n) : OMA.S_oeis_a366724.firstIdx n = P n + 1 :=
  firstIdx_eq pos (fun _ _ _ h h' => pos_unique hSs hP2 hPs hPV hpos h h')
    ((hpos _ _).mpr (Or.inl ⟨by omega, rfl⟩))
    (step hS0 hSs hP2 hPs hPV hpos hA1 hA2 hA3) n (P n) (pos_start hPV hpos hn)
    (fun _ _ hy hp => Nat.ne_of_lt (pos_below hSs hPs hPV hpos hp hn hy))

end Core2

theorem S_closed (k j : ℕ) (hj : j ≤ k + 1) :
    6 * ((∑ s ∈ Finset.range j, s * (k + 1 - s) : ℕ) : ℤ) =
      (j : ℤ) * ((j : ℤ) - 1) * (3 * (k : ℤ) + 4 - 2 * (j : ℤ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, mul_add, ih (by omega), Nat.cast_mul,
      Nat.cast_sub (by omega)]
    push_cast
    ring

theorem P_closed (k : ℕ) (hk : 2 ≤ k) :
    24 * (((2 + ∑ i ∈ Finset.Ico 2 k, ((∑ s ∈ Finset.range i, s * (i + 1 - s)) + 3)) + 1 : ℕ) : ℤ) =
      ((k : ℤ) - 1) * ((k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 - 10 * k + 72) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk]
    have hS := S_closed k k (by omega)
    push_cast at ih hS ⊢
    linear_combination ih + 4 * hS


theorem from_blocks
    (h1 :
      ∀ x y z : ℕ, x < y → y < z → x + z = 2 * y →
          (x = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧
            24 * (x : ℤ) = ((k : ℤ) - 1) * ((k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 - 10 * k + 72)) →
          (y = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧
            24 * (y : ℤ) = ((k : ℤ) - 1) * ((k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 - 10 * k + 72)) →
          ¬ (z = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧
            24 * (z : ℤ) = ((k : ℤ) - 1) * ((k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 - 10 * k + 72)))
    (h2 :
      ∀ v x d : ℕ, 2 ≤ v → 1 ≤ d → ¬ ∀ i ≤ v + 1, ∃ k o : ℕ, 2 ≤ k ∧
          24 * ((x + i * d + 1 : ℕ) : ℤ) =
            ((k : ℤ) - 1) * ((k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 - 10 * k + 72) + 24 * (o : ℤ) ∧
          ((o = 0 ∧ v = k) ∨
            (∃ j r w : ℕ, 1 ≤ j ∧ j < k ∧ r < j ∧ j + w ≤ k ∧
              o = 1 + (∑ s ∈ Finset.range j, s * (k + 1 - s)) + r * (k + 1 - j) + w ∧ v = j + w) ∨
            ((o = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 1 ∨
              o = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 2) ∧ v = k)))
    (h3 :
      ∀ k j t m : ℕ, 2 ≤ j → j ≤ k → 1 ≤ m →
          t ≤ (∑ s ∈ Finset.range j, s * (k + 1 - s)) + (j - 1) * (k + 1 - j) →
          ¬ ∀ i ≤ j, i * m ≤ t ∧ (t - i * m = 0 ∨
            (∃ j' r : ℕ, 1 ≤ j' ∧ j' < k ∧ r < j' ∧
              t - i * m = (∑ s ∈ Finset.range j', s * (k + 1 - s)) + (r + 1) * (k + 1 - j')) ∨
            t - i * m = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 1))
    : type_of% @OMA.S_oeis_a366724.main := by
  intro n hn
  have hP := P_closed n (by omega)
  have key := main_core
    (S := fun k j => ∑ s ∈ Finset.range j, s * (k + 1 - s))
    (P := fun k => 2 + ∑ i ∈ Finset.Ico 2 k, ((∑ s ∈ Finset.range i, s * (i + 1 - s)) + 3))
    (PV := fun k o v => (o = 0 ∧ v = k) ∨
      (∃ j r w : ℕ, 1 ≤ j ∧ j < k ∧ r < j ∧ j + w ≤ k ∧
        o = 1 + (∑ s ∈ Finset.range j, s * (k + 1 - s)) + r * (k + 1 - j) + w ∧ v = j + w) ∨
      ((o = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 1 ∨
        o = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 2) ∧ v = k))
    (pos := fun v y => (y ≤ 1 ∧ v = 1) ∨ ∃ k o, 2 ≤ k ∧
      y = (2 + ∑ i ∈ Finset.Ico 2 k, ((∑ s ∈ Finset.range i, s * (i + 1 - s)) + 3)) + o ∧
      ((o = 0 ∧ v = k) ∨
      (∃ j r w : ℕ, 1 ≤ j ∧ j < k ∧ r < j ∧ j + w ≤ k ∧
        o = 1 + (∑ s ∈ Finset.range j, s * (k + 1 - s)) + r * (k + 1 - j) + w ∧ v = j + w) ∨
      ((o = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 1 ∨
        o = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 2) ∧ v = k)))
    (fun k => by simp)
    (fun k j => by simp [Finset.sum_range_succ])
    (by simp)
    (fun k hk => by rw [Finset.sum_Ico_succ_top hk]; ring)
    (fun _ _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    ?hA1 ?hA2 h3 n (by omega)
  case hA1 =>
    rintro ⟨t, m, hm, h⟩
    have q : ∀ y, ((y ≤ 1 ∧ 1 = 1) ∨ ∃ k o, 2 ≤ k ∧
      y = (2 + ∑ i ∈ Finset.Ico 2 k, ((∑ s ∈ Finset.range i, s * (i + 1 - s)) + 3)) + o ∧
      ((o = 0 ∧ 1 = k) ∨
      (∃ j r w : ℕ, 1 ≤ j ∧ j < k ∧ r < j ∧ j + w ≤ k ∧
        o = 1 + (∑ s ∈ Finset.range j, s * (k + 1 - s)) + r * (k + 1 - j) + w ∧ 1 = j + w) ∨
      ((o = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 1 ∨
        o = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 2) ∧ 1 = k))) →
      (y = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧
        24 * (y : ℤ) = ((k : ℤ) - 1) * ((k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 - 10 * k + 72)) := by
      intro y
      rintro (⟨hy, -⟩ | ⟨k, o, hk, rfl, (⟨-, hk1⟩ | ⟨j, r, w, hj1, -, hrj, -, rfl, hjw⟩ | ⟨-, hk1⟩)⟩)
      · rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl
        · exact Or.inr ⟨1, le_rfl, by simp⟩
        · exact Or.inl rfl
      · omega
      · have hj : j = 1 := by omega
        have hw : w = 0 := by omega
        have hr : r = 0 := by omega
        subst hj hw hr
        refine Or.inr ⟨k, by omega, ?_⟩
        have := P_closed k hk
        simp only [Finset.sum_range_one, zero_mul, add_zero] at this ⊢
        push_cast at this ⊢
        linarith
      · omega
    have a0 := h 0 (by omega)
    have a1 := h 1 (by omega)
    have a2 := h 2 (by omega)
    exact h1 (t - 2 * m) (t - 1 * m) (t - 0 * m) (by omega) (by omega) (by omega)
      (q _ a2.2) (q _ a1.2) (q _ a0.2)
  case hA2 =>
    rintro v hv ⟨t, m, hm, h⟩
    have hle := (h (v + 1) (by omega)).1
    apply h2 v (t - (v + 1) * m) m hv hm
    intro i hi
    obtain ⟨-, hp⟩ := h (v + 1 - i) (by omega)
    rcases hp with ⟨-, hv1⟩ | ⟨k, o, hk, hy, hPV⟩
    · omega
    · refine ⟨k, o, hk, ?_, hPV⟩
      have e : (v + 1 - i) * m + i * m = (v + 1) * m := by
        rw [← add_mul]; congr 1; omega
      have e2 : t - (v + 1) * m + i * m + 1 =
          (2 + ∑ i ∈ Finset.Ico 2 k, ((∑ s ∈ Finset.range i, s * (i + 1 - s)) + 3)) + 1 + o := by
        clear hPV; omega
      rw [e2]
      have := P_closed k hk
      push_cast at this ⊢
      linarith
  rw [key]
  push_cast at hP ⊢
  linarith

end FromBlocks

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem single_phase :
    ∀ k j t m : ℕ, 2 ≤ j → j ≤ k → 1 ≤ m →
        t ≤ (∑ s ∈ Finset.range j, s * (k + 1 - s)) + (j - 1) * (k + 1 - j) →
        ¬ ∀ i ≤ j, i * m ≤ t ∧ (t - i * m = 0 ∨
          (∃ j' r : ℕ, 1 ≤ j' ∧ j' < k ∧ r < j' ∧
            t - i * m = (∑ s ∈ Finset.range j', s * (k + 1 - s)) + (r + 1) * (k + 1 - j')) ∨
          t - i * m = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 1) := by
  let walk (g : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, g i

  have walk_add {g : ℕ → ℕ} {a b : ℕ} (hab : a ≤ b) :
      walk g a + ∑ i ∈ Ico a b, g i = walk g b :=
    sum_range_add_sum_Ico g hab

  have walk_mono (g : ℕ → ℕ) : Monotone (walk g) := by
    intro a b h
    exact (Nat.le_add_right _ _).trans_eq (walk_add h)

  have sum_const_gap (a b D : ℕ) : (∑ _i ∈ Ico a b, D) = (b-a)*D := by
    rw [sum_const, Nat.card_Ico, Nat.nsmul_eq_mul]

  have walk_upper {g : ℕ → ℕ} {a b D : ℕ} (hab : a ≤ b)
      (h : ∀ i, a ≤ i → i < b → g i ≤ D) :
      walk g b ≤ walk g a + (b-a)*D := by
    rw [← walk_add hab, ← sum_const_gap]
    exact Nat.add_le_add_left (sum_le_sum fun i hi ↦ h i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2) _

  -- In equal-sum adjacent intervals the length cannot decrease. Equality forces every gap in both intervals to equal the common boundary value.
  have adjacent {g : ℕ → ℕ} (hg : Antitone g) {a b c m : ℕ}
      (ab : a < b) (bc : b < c) (pos : 0 < g b)
      (left : walk g a + m = walk g b) (right : walk g b + m = walk g c) :
      b-a ≤ c-b ∧ (b-a = c-b →
        m = (b-a)*g b ∧ ∀ i, a ≤ i → i < c → g i = g b) := by
    have sumL : (∑ i ∈ Ico a b, g i) = m := Nat.add_left_cancel ((walk_add ab.le).trans left.symm)
    have sumR : (∑ i ∈ Ico b c, g i) = m := Nat.add_left_cancel ((walk_add bc.le).trans right.symm)
    have lb : ∀ i ∈ Ico a b, g b ≤ g i :=
      fun i hi ↦ hg (mem_Ico.mp hi).2.le
    have ub : ∀ i ∈ Ico b c, g i ≤ g b :=
      fun i hi ↦ hg (mem_Ico.mp hi).1
    have le₁ : (b-a)*g b ≤ m := by
      rw [← sum_const_gap, ← sumL]
      exact sum_le_sum lb
    have le₂ : m ≤ (c-b)*g b := by
      rw [← sum_const_gap, ← sumR]
      exact sum_le_sum ub
    refine ⟨Nat.le_of_mul_le_mul_right (le₁.trans le₂) pos, ?_⟩
    intro heq
    have hval := le₁.antisymm (heq.symm ▸ le₂ : m ≤ (b-a)*g b)
    refine ⟨hval.symm, ?_⟩
    have xl := (sum_eq_sum_iff_of_le lb).mp
      ((sum_const_gap a b (g b)).trans (hval.trans sumL.symm))
    have xr := (sum_eq_sum_iff_of_le ub).mp
      (sumR.trans (hval.symm.trans (by rw [sum_const_gap, heq])))
    intro i ai ic
    rcases lt_or_ge i b with ib | bi
    · exact (xl i (mem_Ico.mpr ⟨ai, ib⟩)).symm
    · exact xr i (mem_Ico.mpr ⟨bi, ic⟩)

  -- A count of the gaps prior to row s.
  let tri (s : ℕ) : ℕ := ∑ i ∈ range s, i

  have tri_zero : tri 0 = 0 := rfl

  have tri_succ (s : ℕ) : tri (s+1) = tri s + s := by
    simp only [tri, sum_range_succ]

  have tri_mono : Monotone tri :=
    monotone_nat_of_le_succ fun n ↦ by rw [tri_succ]; omega

  have twice_tri (n : ℕ) : 2 * tri (n+1) = (n+1)*n := by
    unfold tri
    rw [Nat.mul_comm, sum_range_id_mul_two, Nat.add_sub_cancel]

  -- The span of a suffix using gaps of sizes at most D and multiplicity at most L is bounded by the weighted capacity of the available levels.
  have suffix_bound {g : ℕ → ℕ} (hg : Antitone g) {N L : ℕ}
      (drop : ∀ x, x+L < N → g (x+L) < g x)
      {a D : ℕ} (an : a ≤ N) (ha : g a ≤ D) :
      walk g N ≤ walk g a + L * tri (D+1) := by
    induction D generalizing a with
    | zero =>
      have b := walk_upper (g := g) (D := 0) an fun i ai _ ↦ (hg ai).trans ha
      simpa [tri] using b
    | succ D ih =>
      rw [tri_succ (D+1), Nat.mul_add]
      by_cases h : a+L < N
      · have small : g (a+L) ≤ D := by have := drop a h; omega
        have u := ih h.le small
        have v := walk_upper (g := g) (D := D+1) (Nat.le_add_right a L)
          fun k ak _ ↦ (hg ak).trans ha
        rw [Nat.add_sub_cancel_left] at v
        omega
      · have v := walk_upper (g := g) (D := D+1) an fun k ak _ ↦ (hg ak).trans ha
        have q := Nat.mul_le_mul_right (D+1) (show N-a ≤ L by omega)
        omega

  -- A strict increase at every step would already need 1+...+j gaps.
  have force_tie {u : ℕ → ℕ} {j : ℕ}
      (inc : ∀ i < j, u i < u (i+1))
      (mono : ∀ i, i+1 < j → u (i+1)-u i ≤ u (i+2)-u (i+1))
      (small : u j < tri (j+1)) :
      ∃ i, i+1 < j ∧ u (i+1)-u i = u (i+2)-u (i+1) ∧ i < u (i+1)-u i := by
    by_contra h
    have grow : ∀ i < j, i < u (i+1)-u i := by
      intro i
      induction i with
      | zero => intro h0; have := inc 0 h0; omega
      | succ i ih =>
        intro hi
        have a := ih (by omega)
        have b := mono i hi
        have c : u (i+1)-u i ≠ u (i+2)-u (i+1) := fun eq ↦ h ⟨i, hi, eq, a⟩
        change i+1 < u (i+2) - u (i+1)
        omega
    have bound : ∀ i ≤ j, tri (i+1) ≤ u i := by
      intro i
      induction i with
      | zero => simp [tri_succ, tri_zero]
      | succ i ih =>
        intro hi
        have a := ih (by omega)
        have b := grow i hi
        rw [tri_succ (i+1)]
        omega
    exact (not_lt_of_ge (bound j le_rfl)) small

  -- Choose the ranks of the points of the progression in increasing order.
  have rank_path {g : ℕ → ℕ} {t m j N : ℕ}
      (hm : 0 < m) (last : j*m ≤ t)
      (h : ∀ i ≤ j, ∃ a ≤ N, walk g a = t-i*m) :
      ∃ u : ℕ → ℕ, (∀ i ≤ j, u i ≤ N) ∧
        (∀ i < j, u i < u (i+1)) ∧
        (∀ i ≤ j, walk g (u i) = t-j*m+i*m) := by
    have owned : ∀ i, ∃ a ≤ N, walk g a = t-(j-i)*m :=
      fun i ↦ h (j-i) (Nat.sub_le _ _)
    choose u bound val using owned
    have values : ∀ i ≤ j, walk g (u i) = t-j*m+i*m := by
      intro i hi
      rw [val, Nat.sub_mul]
      have := Nat.mul_le_mul_right m hi
      omega
    refine ⟨u, fun i _ ↦ bound i, ?_, values⟩
    intro i hi
    by_contra! bad
    have le := walk_mono g bad
    rw [values _ hi, values i hi.le, Nat.succ_mul] at le
    omega

  have rank_step {g u : ℕ → ℕ} {m t j : ℕ}
      (values : ∀ i ≤ j, walk g (u i) = t+i*m) (i : ℕ) (hi : i < j) :
      walk g (u i)+m = walk g (u (i+1)) := by
    rw [values i hi.le, values (i+1) hi, Nat.succ_mul, add_assoc]

  -- Counting the capacity at each remaining level bounds the tail of a progression.
  have tail_budget {g u : ℕ → ℕ} {m t j N i r D : ℕ}
      (hg : Antitone g) (drop : ∀ x, x+(j-1)<N → g (x+(j-1)) < g x)
      (values : ∀ a ≤ j, walk g (u a) = t+a*m)
      (bound : ∀ a ≤ j, u a ≤ N)
      (hi : i ≤ j) (start : g (u i) = D) (hD : 0 < D) (step : m = r*D) :
      2*((j-i)*r) ≤ (j-1)*(D+1) := by
    have h := (walk_mono g (bound j le_rfl)).trans
      (suffix_bound hg drop (bound i hi) start.le)
    rw [values j le_rfl, values i hi] at h
    have a : (j-i)*m ≤ (j-1)*tri (D+1) := by
      rw [Nat.sub_mul]
      omega
    apply Nat.le_of_mul_le_mul_right _ hD
    calc
      2 * ((j-i)*r) * D = 2 * ((j-i)*m) := by rw [step]; ring
      _ ≤ 2 * ((j-1)*tri (D+1)) := Nat.mul_le_mul_left _ a
      _ = (j-1)*(D+1)*D := by
        rw [mul_left_comm, twice_tri]
        ring
  let span (k s : ℕ) := ∑ q ∈ range s, q*(k+1-q)

  have span_succ (k s : ℕ) : span k (s+1) = span k s + s*(k+1-s) := by
    simp only [span, sum_range_succ]

  have span_mono (k : ℕ) : Monotone (span k) :=
    monotone_nat_of_le_succ fun n ↦ by rw [span_succ]; omega

  have hasLayer (i : ℕ) : ∃ s : ℕ, i < tri (s+1) :=
    ⟨i+1, by rw [tri_succ (i+1)]; omega⟩

  -- Row of the gap numbered i, with gaps numbered from zero.
  let layer (i : ℕ) := Nat.find (hasLayer i)

  have upper (i : ℕ) : i < tri (layer i + 1) := Nat.find_spec (hasLayer i)

  have layer_le {i s : ℕ} (h : i < tri (s+1)) : layer i ≤ s :=
    Nat.find_min' (hasLayer i) h

  have lower (i : ℕ) : tri (layer i) ≤ i := by
    cases h : layer i with
    | zero => rw [tri_zero]; omega
    | succ s =>
      by_contra! hi
      have := layer_le hi
      omega

  have layer_pos (i : ℕ) : 0 < layer i := by
    by_contra! h
    have hi := upper i
    rw [show layer i = 0 by omega, tri_succ, tri_zero] at hi
    omega

  have layer_mono : Monotone layer := by
    intro i j h
    exact layer_le (h.trans_lt (upper j))

  have le_layer {i s : ℕ} (h : tri s ≤ i) : s ≤ layer i := by
    by_contra! lt
    exact (upper i).not_ge ((tri_mono lt).trans h)

  have layer_exact {i s : ℕ} (a : tri s ≤ i) (b : i < tri (s+1)) : layer i = s :=
    le_antisymm (layer_le b) (le_layer a)

  let gap (k i : ℕ) := k + 1 - layer i

  have gap_anti (k : ℕ) : Antitone (gap k) := by
    intro i j h
    exact Nat.sub_le_sub_left (layer_mono h) _

  have partial_row (k s r : ℕ) (hr : r ≤ s) :
      walk (gap k) (tri s+r) = walk (gap k) (tri s) + r*(k+1-s) := by
    unfold walk
    rw [sum_range_add]
    have e : ∀ i ∈ range r, gap k (tri s+i) = k+1-s := by
      intro i hi
      have := mem_range.mp hi
      unfold gap
      rw [layer_exact (s := s) (by omega) (by rw [tri_succ]; omega)]
    rw [sum_eq_card_nsmul e, card_range, Nat.nsmul_eq_mul]

  have start_row (k s : ℕ) : walk (gap k) (tri s) = span k s := by
    induction s with
    | zero => simp [walk, span, tri_zero]
    | succ s ih => rw [tri_succ, partial_row k s s le_rfl, ih, span_succ]

  have boundary (k s r : ℕ) (hr : r ≤ s) :
      walk (gap k) (tri s+r) = span k s + r*(k+1-s) := by
    rw [partial_row k s r hr, start_row]

  let cutoff (k j : ℕ) := tri j + if j=k then 1 else j-1

  let tip (k j : ℕ) := span k j + (j-1)*(k+1-j)

  have cutoff_lt {k j : ℕ} (hj : 2 ≤ j) : cutoff k j < tri (j+1) := by
    unfold cutoff
    rw [tri_succ]
    split <;> omega

  have below_cutoff {k j i : ℕ} (hj : 2 ≤ j) (hi : i < cutoff k j) :
      layer i ≤ j :=
    layer_le (hi.trans (cutoff_lt hj))

  have gap_pos {k j i : ℕ} (hj : 2 ≤ j) (jk : j ≤ k) (hi : i < cutoff k j) :
      0 < gap k i := by
    have := below_cutoff hj hi
    unfold gap
    omega

  have drop {k j : ℕ} (hj : 2 ≤ j) (jk : j ≤ k) :
      ∀ x, x+(j-1) < cutoff k j → gap k (x+(j-1)) < gap k x := by
    intro x hx
    have a := lower x
    have b := upper (x+(j-1))
    have c := below_cutoff hj hx
    have strict : layer x < layer (x+(j-1)) := by
      by_contra! bad
      have eq := bad.antisymm (layer_mono (Nat.le_add_right x (j-1)))
      rw [eq,tri_succ] at b
      unfold cutoff at hx
      by_cases t : layer x = j
      · rw [t] at a; split at hx <;> omega
      · omega
    unfold gap
    omega

  -- The three cases for an allowed offset in the proposed reduction.
  let terminal (k x : ℕ) : Prop :=
    x = 0 ∨ (∃ s r : ℕ, 1 ≤ s ∧ s < k ∧ r < s ∧
      x = span k s + (r+1)*(k+1-s)) ∨ x = span k k + 1

  have tip_lt_next {k j : ℕ} (hj : 2 ≤ j) (jk : j ≤ k) :
      tip k j < span k (j+1) := by
    have h := Nat.mul_lt_mul_of_pos_right (show j-1<j by omega)
      (show 0<k+1-j by omega)
    unfold tip
    rw [span_succ]
    omega

  -- Recover a rank from a block end, including the special final copy.
  have terminal_rank {k j x : ℕ} (hj : 2 ≤ j) (jk : j ≤ k)
      (hx : x ≤ tip k j) (ht : terminal k x) :
      ∃ b ≤ cutoff k j, walk (gap k) b = x := by
    rcases ht with rfl | ⟨s,r,hs,sk,rs,rfl⟩ | rfl
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · have sj : s ≤ j := by
        by_contra! h
        have u : span k (j+1) ≤ span k s := span_mono k h
        have v := tip_lt_next hj jk
        omega
      refine ⟨tri s + (r+1), ?_, boundary k s (r+1) rs⟩
      rcases lt_or_eq_of_le sj with lt | eq
      · have := tri_mono lt
        rw [tri_succ] at this
        unfold cutoff
        omega
      · subst s
        unfold tip at hx
        have q : r+1 ≤ j-1 := Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hx)
          (show 0 < k+1-j by omega)
        simp [cutoff, ne_of_lt sk, q]
    · have eq : j = k := by
        by_contra hjk
        have := span_mono k (show j+1≤k by omega)
        have := tip_lt_next hj jk
        omega
      subst j
      refine ⟨tri k+1, by simp [cutoff], ?_⟩
      rw [boundary k k 1 (by omega)]
      simp

  have rank_terminal {k j b : ℕ} (hj : 2 ≤ j) (jk : j ≤ k)
      (hb : b ≤ cutoff k j) :
      walk (gap k) b ≤ tip k j ∧ terminal k (walk (gap k) b) := by
    constructor
    · apply (walk_mono (gap k) hb).trans
      unfold cutoff tip
      rw [boundary k j _ (by split <;> omega)]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by split <;> omega)) _
    · cases b with
      | zero => exact Or.inl rfl
      | succ a =>
        let s := layer a
        have lb : tri s ≤ a := lower a
        have ub : a < tri s + s := by rw [← tri_succ]; exact upper a
        have sj : s ≤ j := below_cutoff hj hb
        have eq : a+1 = tri s + (a-tri s+1) := by omega
        rw [eq, boundary k s _ (by omega)]
        by_cases sk : s < k
        · exact Or.inr (Or.inl ⟨s,a-tri s,layer_pos a,sk,by omega,rfl⟩)
        · have eq₁ : j=k := by omega
          have eq₂ : s=k := by omega
          unfold cutoff at hb
          rw [if_pos eq₁, eq₁] at hb
          rw [eq₂] at lb ⊢
          have : a-tri k = 0 := by omega
          exact Or.inr (Or.inr (by simp [this]))

  have prefix_iff {k j x : ℕ} (hj : 2 ≤ j) (jk : j ≤ k) :
      x ≤ tip k j ∧ terminal k x ↔ ∃ b ≤ cutoff k j, walk (gap k) b = x := by
    constructor
    · exact fun h ↦ terminal_rank hj jk h.1 h.2
    · rintro ⟨b,hb,rfl⟩
      exact rank_terminal hj jk hb
  -- A shorter preceding step cannot reach the tied row if r ≤ D.
  have no_incoming {k s a p r D : ℕ} (hD : k+1-s = D) (sz : 2*r ≤ s)
      (hs : tri s ≤ a) (hp : p ≤ a) (short : a-p < r) (small : r ≤ D)
      (same : walk (gap k) p + r*D = walk (gap k) a) : False := by
    have back : tri (s-1) ≤ p := by
      have v := tri_succ (s-1)
      rw [Nat.sub_add_cancel (show 1 ≤ s by omega)] at v
      omega
    have step : ∀ i, p ≤ i → i < a → gap k i ≤ D+1 := by
      intro i pi _
      have := le_layer (back.trans pi)
      unfold gap
      omega
    have up := walk_upper hp step
    have lt : (a-p)*(D+1) < r*D := by
      have := Nat.mul_le_mul_right D short
      rw [Nat.succ_mul] at this
      rw [Nat.mul_succ]
      omega
    omega

  -- If the common step is small, it cannot cross the next drop in the gap size.
  have stay_in_row {k j s r D x y : ℕ} (hj : 2 ≤ j) (jk : j ≤ k)
      (hD : k+1-s = D) (hr : 0 < r) (hs : 2*r ≤ s) (hsmall : 2*r ≤ D)
      (xl : tri s ≤ x) (xu : x ≤ tri (s+1)) (yb : y ≤ cutoff k j)
      (step : walk (gap k) x + r*D = walk (gap k) y) :
      y ≤ tri (s+1) := by
    by_contra! past
    have sj : s < j := by
      by_contra! h
      have cmp : tri (j+1) ≤ tri (s+1) := tri_mono (Nat.succ_le_succ h)
      have ub := cutoff_lt (k := k) hj
      omega
    have next : k+1-(s+1) = D-1 := by omega
    have cap : y < tri (s+1) + 2*r := by
      by_cases two : D = 2
      · have eq : j = k := by omega
        have e : s+1 = k := by omega
        unfold cutoff at yb
        rw [if_pos eq,eq] at yb
        rw [e]
        omega
      · by_contra! bad
        have u := (walk_mono (gap k) xu)
        have v := walk_mono (gap k) bad
        rw [partial_row k (s+1) (2*r) (by omega), next] at v
        have higher : r*D < 2*r*(D-1) := by
          have b := Nat.mul_lt_mul_of_pos_left (show D < 2*(D-1) by omega) hr
          nlinarith
        omega
    let u := x - tri s
    let l := y - tri (s+1)
    have ur : u ≤ s := by rw [tri_succ] at xu; unfold u; omega
    have lr : l < 2*r := by unfold l; omega
    have lp : 0 < l := by unfold l; omega
    have vx : walk (gap k) x = walk (gap k) (tri s) + u*D := by
      have eq := partial_row k s u ur
      rw [hD, show tri s+u=x by unfold u; omega] at eq
      exact eq
    have vy : walk (gap k) y = walk (gap k) (tri s) + s*D + l*(D-1) := by
      have eq := partial_row k (s+1) l (by omega)
      rw [next, show tri (s+1)+l=y by unfold l; omega] at eq
      rw [eq,tri_succ,partial_row k s s le_rfl,hD]
    rw [vx,vy] at step
    have mul : l*(D-1)+l=l*D := by
      rw [← Nat.mul_succ, show (D-1).succ = D by omega]
    have dd : D ∣ l := by
      refine ⟨s+l-(u+r), ?_⟩
      rw [Nat.mul_sub, Nat.mul_add, Nat.mul_add, Nat.mul_comm D s, Nat.mul_comm D l,
        Nat.mul_comm D u, Nat.mul_comm D r]
      omega
    have := Nat.le_of_dvd lp dd
    omega

  -- One-phase upper bound on the length of an arithmetic progression.
  have phase_bound {k j t m : ℕ} (hj : 2 ≤ j) (jk : j ≤ k) (hm : 1 ≤ m)
      (ht : t ≤ tip k j)
      (prog : ∀ i ≤ j, i*m ≤ t ∧ terminal k (t-i*m)) : False := by
    have points : ∀ i ≤ j, ∃ a ≤ cutoff k j, walk (gap k) a = t-i*m :=
      fun i hi ↦ terminal_rank hj jk ((Nat.sub_le t _).trans ht) (prog i hi).2
    obtain ⟨u, bound, inc, val⟩ := rank_path hm (prog j le_rfl).1 points
    have step := rank_step val
    have pair (i : ℕ) (hi : i+1 < j) :
        u (i+1)-u i ≤ u (i+2)-u (i+1) ∧
        (u (i+1)-u i = u (i+2)-u (i+1) →
          m = (u (i+1)-u i)*gap k (u (i+1)) ∧
            ∀ x, u i ≤ x → x < u (i+2) → gap k x = gap k (u (i+1))) := by
      have b := (inc (i+1) hi).trans_le (bound (i+2) hi)
      exact adjacent (gap_anti k) (inc i (by omega)) (inc (i+1) hi)
        (gap_pos hj jk b) (step i (by omega)) (step (i+1) hi)
    have existsTie := force_tie inc (fun i hi ↦ (pair i hi).1)
      ((bound j le_rfl).trans_lt (cutoff_lt hj))
    classical
    let i := Nat.find existsTie
    have first : ∀ p < i, ¬ (p+1 < j ∧ u (p+1)-u p = u (p+2)-u (p+1) ∧
        p < u (p+1)-u p) := fun p hp ↦ Nat.find_min existsTie hp
    obtain ⟨hi,tie,early⟩ := show i+1 < j ∧ u (i+1)-u i = u (i+2)-u (i+1) ∧
        i < u (i+1)-u i from Nat.find_spec existsTie
    obtain ⟨hmul,flat⟩ := (pair i hi).2 tie
    let r := u (i+1)-u i
    let D := gap k (u (i+1))
    let s := layer (u i)
    have ai := inc i (by omega)
    have bi : u (i+1) < u (i+2) := inc (i+1) hi
    have htop : u (i+2) ≤ cutoff k j := bound (i+2) hi
    have rpos : 0 < r := lt_of_le_of_lt (Nat.zero_le _) early
    have hD : k+1-s = D := flat _ le_rfl (by omega)
    have dpos : 0 < D := gap_pos hj jk (bi.trans_le htop)
    have mult : m = r*D := hmul
    have width : u (i+2) = u i + 2*r := by unfold r; omega
    have lo : tri s ≤ u i := lower _
    have stop : u (i+2) ≤ tri (s+1) := by
      have f := flat (u (i+2)-1) (by omega) (by omega)
      change k+1-layer (u (i+2)-1) = D at f
      have eq : layer (u (i+2)-1) = s := by omega
      have a := upper (u (i+2)-1)
      rw [eq] at a
      omega
    have size : 2*r ≤ s := by rw [tri_succ] at stop; omega
    have cap : 2*r ≤ j-1 := by
      by_contra! bad
      have x : u i+(j-1) < u (i+2) := by omega
      have d := drop hj jk (u i) (x.trans_le htop)
      rw [flat _ le_rfl (by omega), flat _ (by omega) x] at d
      exact (Nat.lt_irrefl _) d
    have budget := tail_budget (gap_anti k) (drop hj jk) val bound
      (show i≤j by omega) (show gap k (u i) = D from hD) dpos mult
    have small : r ≤ D := by
      by_contra! big
      have w := Nat.mul_le_mul_left (j-1) (show D+1 ≤ r by omega)
      have z : 2*(j-i) ≤ j-1 :=
        Nat.le_of_mul_le_mul_right (by rw [mul_assoc]; exact budget.trans w) rpos
      change i < r at early
      omega
    have init : i = 0 := by
      by_contra hn
      obtain ⟨p,eq⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have a := inc p (by omega)
      have b : u (p+1) = u i := by rw [eq]
      have earlier : u i-u p < r := by
        have h := (pair p (by omega)).1
        rw [b, show p+2=i+1 by omega] at h
        have strict : u i-u p ≠ r := by
          intro equal
          have tied : u (p+1)-u p = u (p+2)-u (p+1) := by
            rw [b, show p+2=i+1 by omega]
            exact equal
          apply first p (by omega)
          refine ⟨by omega, tied, ?_⟩
          rw [b, equal]
          change i < r at early
          omega
        exact lt_of_le_of_ne h strict
      have q := step p (by omega)
      rw [b,mult] at q
      exact no_incoming hD size lo (by omega) earlier small q
    have lown : 2*r ≤ D := by
      rw [init,Nat.sub_zero] at budget
      by_contra! big
      have z := Nat.mul_le_mul_left (j-1) (show D+1 ≤ 2*r by omega)
      have w : j ≤ j-1 :=
        Nat.le_of_mul_le_mul_right (by rw [mul_left_comm]; exact budget.trans z)
          (show 0 < 2*r by omega)
      omega
    rw [init] at lo stop width
    have all : ∀ n ≤ j, tri s ≤ u n ∧ u n ≤ tri (s+1) := by
      intro n
      induction n with
      | zero =>
        intro _
        exact ⟨lo, by omega⟩
      | succ n ih =>
        intro hn
        obtain ⟨xl,xu⟩ := ih (by omega)
        have v := step n hn
        rw [mult] at v
        exact ⟨xl.trans (inc n hn).le,stay_in_row hj jk hD rpos size lown xl xu (bound _ hn) v⟩
    have length : ∀ n ≤ j, u 0+n ≤ u n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => intro hn; have := ih (by omega); have := inc n hn; omega
    have atEnd := (all j le_rfl).2
    have overflow := length j le_rfl
    have x : u 0+(j-1) < cutoff k j := by have := bound j le_rfl; omega
    have a := drop hj jk (u 0) x
    have l : layer (u 0) = s := by unfold s; rw [init]
    have uend : layer (u 0+(j-1)) = s := layer_exact (by omega) (by omega)
    unfold gap at a
    rw [uend,l] at a
    omega

  intro k j t m hj jk hm ht hp
  exact phase_bound (k := k) (j := j) (t := t) (m := m) hj jk hm ht hp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem one_stage (extra_case : H1) (fixed_case : H2) :
    ∀ x y z : ℕ, x < y → y < z → x + z = 2 * y →
        (x = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧
          24 * (x : ℤ) = ((k : ℤ) - 1) * ((k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 - 10 * k + 72)) →
        (y = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧
          24 * (y : ℤ) = ((k : ℤ) - 1) * ((k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 - 10 * k + 72)) →
        ¬ (z = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧
          24 * (z : ℤ) = ((k : ℤ) - 1) * ((k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 - 10 * k + 72)) := by
  let P (n : ℕ) : ℤ :=
    ((n : ℤ)-1)*((n : ℤ)^3 + 3*(n : ℤ)^2 - 10*n + 72)

  let Q (n : ℕ) : ℤ := (n : ℤ)^3 + 3*(n : ℤ)^2 - 4*n + 18

  let inc (x h : ℕ) := P (x+h) - P x

  have rise (n : ℕ) : P (n+1) = P n + 4*Q n := by
    unfold P Q
    push_cast
    ring

  have inc_step (n h : ℕ) : inc n (h+1) = inc n h + 4*Q (n+h) := by
    unfold inc
    rw [← add_assoc,rise]
    ring

  have inc_one (n : ℕ) : inc n 1 = 4*Q n := by
    unfold inc
    rw [rise]
    ring

  have q_pos (n : ℕ) : 0 < Q n := by
    unfold Q
    have : 0 ≤ (n : ℤ)^3 := by positivity
    nlinarith [sq_nonneg ((n:ℤ)-1)]

  have p_strict : StrictMono P := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [rise]
    linarith [q_pos n]

  have inc_pos (n : ℕ) {h : ℕ} (hh : 0 < h) : 0 < inc n h :=
    sub_pos.mpr (p_strict (by omega))

  have inc_mono (n : ℕ) : StrictMono (inc n) := by
    intro x y h
    have := p_strict (Nat.add_lt_add_left h n)
    unfold inc
    omega

  have curvature (a b : ℕ) :
      Q b - Q a = (b-a : ℤ) * ((b:ℤ)^2 + b*a + (a:ℤ)^2 + 3*(b+a:ℤ) - 4) := by
    unfold Q
    ring

  have q_strict {u v : ℕ} (hu : 1 ≤ u) (huv : u < v) : Q u < Q v := by
    rw [← sub_pos,curvature u v]
    have hu' : (1:ℤ) ≤ u := by omega
    have hv' : (2:ℤ) ≤ v := by omega
    apply mul_pos (by omega)
    nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ v) (by omega : (0:ℤ) ≤ u)]

  have inc_translate {u v l : ℕ} (hu : 1 ≤ u) (huv : u < v) (hl : 0 < l) :
      inc u l < inc v l := by
    induction l with
    | zero => omega
    | succ l ih =>
      rw [inc_step, inc_step]
      have q := q_strict (u := u+l) (v := v+l) (by omega) (by omega)
      by_cases h : l=0
      · subst l; simp [inc] at *; linarith
      · linarith [ih (by omega)]

  have descending_jump {a h l : ℕ} (ha : 1 ≤ a) (hh : 0 < h) (hl : 0 < l)
      (eq : inc a h = inc (a+h) l) : l < h := by
    by_contra! bad
    have low := (inc_mono a).monotone bad
    have high := inc_translate (v := a+h) ha (by omega) hl
    linarith

  -- Every later adjacent ratio of first differences is strictly smaller. The lower endpoint 2 is essential.
  have q_cross {u v : ℕ} (hu : 2 ≤ u) (huv : u < v) :
      Q u * Q (v+1) < Q (u+1) * Q v := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hu
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le huv
    rw [← sub_pos]
    unfold Q
    push_cast
    ring_nf
    positivity

  have one_right {a v h : ℕ} (ha : 2 ≤ a) (hh : 0 < h) (sep : a+h ≤ v) :
      inc a h * Q (v+1) < inc (a+1) h * Q v := by
    induction h with
    | zero => omega
    | succ h ih =>
      have term := q_cross (u := a+h) (v := v) (by omega) (by omega)
      rw [inc_step,inc_step,show a+1+h=a+h+1 by omega]
      by_cases z : h=0
      · subst h; simp only [inc, Nat.add_zero, sub_self, zero_add] at *; linarith
      · linarith [ih (by omega) (by omega)]

  have ratio_drop {a b h l : ℕ} (ha : 2 ≤ a) (hh : 0 < h) (hl : 0 < l)
      (sep : a+h ≤ b) :
      inc a h * inc (b+1) l < inc (a+1) h * inc b l := by
    induction l with
    | zero => omega
    | succ l ih =>
      have term := one_right (v := b+l) ha hh (by omega)
      rw [inc_step (b+1), inc_step b,show b+1+l=b+l+1 by omega]
      by_cases z : l=0
      · subst l; simp only [inc, Nat.add_zero, sub_self, zero_add] at *; linarith
      · linarith [ih (by omega)]

  have propagate {a h l : ℕ} (ha : 2 ≤ a) (hh : 0 < h) (hl : 0 < l)
      (hmid : inc (a+h) l ≤ inc a h) : inc (a+1+h) l < inc (a+1) h := by
    have drop := ratio_drop ha hh hl (le_refl (a+h))
    rw [show a+1+h=a+h+1 by omega]
    by_contra! bad
    have u := mul_le_mul_of_nonneg_left bad (inc_pos a hh).le
    have v := mul_le_mul_of_nonneg_left hmid (inc_pos (a+1) hh).le
    nlinarith only [drop,u,v]

  have unique_start {a b h l : ℕ} (ha : 2 ≤ a) (hh : 0 < h) (hl : 0 < l)
      (ab : a < b) (eq : inc a h = inc (a+h) l) :
      inc (b+h) l < inc b h := by
    induction b, ab using Nat.le_induction with
    | base => exact propagate ha hh hl eq.ge
    | succ n hn ih => exact propagate (by omega) hh hl ih.le

  have q_cubic (k : ℕ) (hk : 1 ≤ k) :
      (k:ℤ)^3 ≤ Q k ∧ Q k ≤ ((k:ℤ)+2)^3 := by
    have hp : (1:ℤ) ≤ k := by omega
    unfold Q
    constructor <;> nlinarith [sq_nonneg ((k:ℤ)-1)]

  have inc_lower (x h : ℕ) (hx : 1 ≤ x) :
      4 * (h:ℤ) * (x:ℤ)^3 ≤ inc x h := by
    induction h with
    | zero => simp [inc]
    | succ h ih =>
      have b : (x:ℤ)^3 ≤ Q (x+h) := by
        apply le_trans _ (q_cubic (x+h) (by omega)).1
        gcongr
        omega
      rw [inc_step]
      push_cast
      linarith only [b,ih]

  have inc_upper (x h z : ℕ) (hx : 1 ≤ x) (hz : x+h+1 ≤ z) :
      inc x h ≤ 4 * (h:ℤ) * (z:ℤ)^3 := by
    induction h with
    | zero => simp [inc]
    | succ h ih =>
      have b : Q (x+h) ≤ (z:ℤ)^3 := by
        apply le_trans (q_cubic (x+h) (by omega)).2
        gcongr
        omega
      rw [inc_step]
      push_cast
      linarith only [b,ih (by omega)]

  have separated_cubes {a l M : ℕ} (hl : 0 < l) (hm : 0 < M) (ht : 4*l*M ≤ a) :
      (l:ℤ) * ((a:ℤ)+M)^3 < ((l:ℤ)+1) * (a:ℤ)^3 := by
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le ht
    rw [hz,← sub_pos]
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ l from hl)
    push_cast
    ring_nf
    positivity

  -- A uniform *finite* search in the starting index for any fixed two jumps.
  have start_bound {a h l : ℕ} (ha : 1 ≤ a) (hh : 0 < h) (hl : 0 < l)
      (eq : inc a h = inc (a+h) l) : a < 4*l*(h+l+1) := by
    have down := descending_jump ha hh hl eq
    have low := inc_lower a h ha
    have high := inc_upper (a+h) l (a+(h+l+1)) (by omega) (by omega)
    by_contra! hbad
    have sep := separated_cubes hl (show 0 < h+l+1 by omega) hbad
    have d : ((l:ℤ)+1) * (a:ℤ)^3 ≤ (h:ℤ) * (a:ℤ)^3 := by
      gcongr
      omega
    push_cast at sep high
    linarith only [d,sep,low,high,eq]

  -- If an exceptional position is the middle point, the only possible endpoint would be 2. There is no such quartic value in the scaled sequence.
  have no_two {k : ℕ} (hk : 1 ≤ k) : P k ≠ 48 := by
    rcases eq_or_lt_of_le hk with eq | gt
    · subst k; norm_num [P]
    · have h : P 2 ≤ P k := p_strict.monotone gt
      rw [show P 2 = 72 by norm_num [P]] at h
      omega

  let OnePosition (x : ℕ) : Prop := x = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧ 24*(x:ℤ) = P k

  -- The two arithmetic obstructions remaining after the finite-index bound.
  let Exceptional : Prop :=
    ∀ b c : ℕ, 2 ≤ b → b < c → 24 + P c ≠ 2 * P b

  let BoundedStarts : Prop :=
    ∀ h l a : ℕ, 0 < l → l < h → 1 ≤ a → a < 4*l*(h+l+1) →
      inc a h ≠ inc (a+h) l

  have use_bounds (extra : Exceptional) (bounded : BoundedStarts)
      {x y z : ℕ} (xy : x<y) (yz : y<z) (ap : x+z=2*y)
      (hx : OnePosition x) (hy : OnePosition y) (hz : OnePosition z) : False := by
    obtain eq | ⟨c,hc,ec⟩ := hz
    · omega
    obtain eq | ⟨b,hb,eb⟩ := hy
    · exact no_two hc (by omega)
    have bc : b < c := by
      by_contra! le
      have := p_strict.monotone le
      omega
    rcases hx with rfl | ⟨a,ha,ea⟩
    · have two : 2 ≤ b := by
        by_contra! h
        have : b=1 := by omega
        rw [this,show P 1 = 0 by norm_num [P]] at eb
        omega
      exact extra b c two bc (by omega)
    · have ab : a < b := by
        by_contra! le
        have := p_strict.monotone le
        omega
      let h := b-a
      let l := c-b
      have hh : 0<h := by unfold h; omega
      have hl : 0<l := by unfold l; omega
      have step : inc a h = inc (a+h) l := by
        unfold inc
        rw [show a+h=b by unfold h; omega, show b+l=c by unfold l; omega]
        omega
      exact bounded h l a hl (descending_jump ha hh hl step) ha
        (start_bound ha hh hl step) step
  -- Centering at A = 2b+1, D = h-l, L = h+l.
  let balance (A D L : ℤ) : ℤ :=
    L^4 + (6*(A-D)^2-58)*L^2 + 6*D^2*A^2 + D^4 - 58*D^2 -
      4*D*A^3 - 4*A*D^3 + 116*A*D - 768*D

  have balance_eq (a h l : ℕ) :
      balance (2*((a:ℤ)+h)+1) ((h:ℤ)-l) ((h:ℤ)+l) =
      8*(inc (a+h) l-inc a h) := by
    unfold balance inc P
    push_cast
    ring

  have positive_part (x y z : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
      let D := z+1
      let A := 100*D+x
      let L := 100*D+y
      0 < balance A D L + 4*D*A^3 - 4*A^2*L^2 := by
    dsimp only
    unfold balance
    ring_nf
    positivity

  -- If L is large, the cubic equation forces the center to be very large.
  have center_large {A D L : ℤ} (hd : 1 ≤ D) (ha : L < A)
      (hl : 100*D^2 < L) (eq : balance A D L = 0) :
      10000*D^3 < A := by
    have dl : 100*D < L := by nlinarith
    have h := positive_part (A-100*D) (L-100*D) (D-1) (by omega) (by omega) (by omega)
    dsimp only at h
    rw [sub_add_cancel,add_sub_cancel,add_sub_cancel] at h
    rw [eq] at h
    have apro : 0 < 4*A^2 := by
      have : 0 < A := by omega
      positivity
    have sm : L^2 < D*A := by
      by_contra! bad
      have := mul_le_mul_of_nonneg_left bad apro.le
      linarith
    have sq : 10000*D^4 < L^2 := by nlinarith [sq_nonneg (L-100*D^2)]
    by_contra! bad
    have := mul_le_mul_of_nonneg_left bad (by omega : 0 ≤ D)
    linarith

  -- The integer error in the first two terms of the asymptotic expansion.
  let defect (A D L : ℤ) := 18*D*A-27*L^2+7*D^2

  let factorB (A D L : ℤ) := 648*A^2-1152*D*A+704*D^2-6264-4*defect A D L

  let remainderC (A D : ℤ) := 288*(783-28*D^2)*A + 7648*D^3-212976*D-2239488

  have error_identity (A D L : ℤ) :
      D*remainderC A D - defect A D L * factorB A D L = 2916*balance A D L := by
    unfold remainderC factorB defect balance
    ring

  have error_small {A D L : ℤ} (hd : 1 ≤ D) (hu : 10000*D^3 < A)
      (eq : balance A D L = 0) : defect A D L = 0 := by
    have h3 : D ≤ D^3 := by nlinarith [mul_nonneg (by omega : 0 ≤ D) (sq_nonneg (D-1))]
    have a : 0 < A := by omega
    have hB : 500*A^2 < factorB A D L := by
      unfold factorB defect
      nlinarith [sq_nonneg L, mul_nonneg a.le (show 0 ≤ A-10000*D by omega)]
    have ad : D*A ≤ D^3*A := mul_le_mul_of_nonneg_right h3 a.le
    have d4 : D^4 ≤ D^3*A := by
      have := mul_le_mul_of_nonneg_left (by omega : D ≤ A) (by omega : 0 ≤ D^3)
      linarith
    have d2 : D^2 ≤ D*A := by nlinarith
    have db : D ≤ D*A := by nlinarith
    have hi : 10000*D^3*A < A^2 := by nlinarith [mul_lt_mul_of_pos_right hu a]
    have low : -(500*A^2) < D*remainderC A D := by
      unfold remainderC
      linarith only [hi,ad,d4,d2,db,show 0 ≤ D^4 by positivity,show 0 ≤ D*A by positivity]
    have up : D*remainderC A D < 500*A^2 := by
      unfold remainderC
      linarith only [hi,ad,d4,d2,db,show 0 ≤ D by omega,show 0 ≤ D^2 by positivity]
    have rel := error_identity A D L
    rw [eq] at rel
    have bp : 0 < factorB A D L := by nlinarith
    rcases lt_trichotomy (defect A D L) 0 with neg|zero|pos
    · have h := mul_le_mul_of_nonneg_right (show defect A D L ≤ -1 by omega) bp.le
      linarith
    · exact zero
    · have h := mul_le_mul_of_nonneg_right (show 1 ≤ defect A D L by omega) bp.le
      linarith

  have perimeter_bound {A D L : ℤ} (hd : 1 ≤ D) (ha : L < A)
      (eq : balance A D L = 0) : L ≤ 100*D^2 := by
    by_contra! bad
    have hi := center_large hd ha bad eq
    have small := error_small hd hi eq
    have rel := error_identity A D L
    rw [eq,small,zero_mul,sub_zero,mul_zero] at rel
    have zero := (mul_eq_zero.mp rel).resolve_left (by omega)
    have h3 : D ≤ D^3 := by nlinarith [mul_nonneg (by omega : 0 ≤ D) (sq_nonneg (D-1))]
    have apos : 0 < A := by omega
    have off : 783-28*D^2 ≤ -1 ∨ 1 ≤ 783-28*D^2 := by omega
    unfold remainderC at zero
    rcases off with neg|pos
    · have := mul_le_mul_of_nonneg_right neg apos.le
      linarith
    · have := mul_le_mul_of_nonneg_right pos apos.le
      linarith

  have jumps_bound {a h l : ℕ} (ha : 1 ≤ a) (hh : 0 < h) (hl : 0 < l)
      (eq : inc a h = inc (a+h) l) : h+l ≤ 100*(h-l)^2 := by
    have down := descending_jump ha hh hl eq
    have hb := balance_eq a h l
    rw [eq,sub_self,mul_zero] at hb
    have h' := perimeter_bound (by omega) (by omega) hb
    exact_mod_cast (show ((h+l:ℕ):ℤ) ≤ ((100*(h-l)^2:ℕ):ℤ) by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub down.le, Nat.cast_add]
      norm_num
      exact h')
  have after_weak {a b h l : ℕ} (ha : 2 ≤ a) (ab : a < b) (hh : 0 < h) (hl : 0 < l)
      (ineq : inc (a+h) l ≤ inc a h) : inc (b+h) l < inc b h := by
    induction b,ab using Nat.le_induction with
    | base => exact propagate ha hh hl ineq
    | succ n hn ih => exact propagate (by omega) hh hl ih.le

  have exclude_one {a l : ℕ} (ha : 1 ≤ a) (hl : 1 ≤ l) :
      inc a (l+1) ≠ inc (a+(l+1)) l := by
    let z := 3*l^2+2*l-1
    have z₂ : 2 ≤ z := by
      have : 1 ≤ l^2 := by nlinarith
      unfold z
      omega
    have lpos : 1 ≤ 3*l^2+2*l := by omega
    have first : inc 1 (l+1) < inc (1+(l+1)) l := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hl
      rw [← sub_pos]
      unfold inc P
      push_cast
      ring_nf
      positivity
    have lower : inc z (l+1) < inc (z+(l+1)) l := by
      rw [← sub_pos]
      unfold inc P z
      simp only [Nat.cast_add,Nat.cast_sub lpos]
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hl
      push_cast
      ring_nf
      positivity
    have upper : inc (z+1+(l+1)) l < inc (z+1) (l+1) := by
      rw [← sub_pos]
      unfold inc P z
      simp only [Nat.cast_add,Nat.cast_sub lpos]
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hl
      push_cast
      ring_nf
      positivity
    intro e
    rcases eq_or_lt_of_le ha with rfl|alt
    · exact first.ne e
    rcases lt_trichotomy a z with before | atZ | later
    · exact lower.not_ge (unique_start alt (Nat.succ_pos _) hl before e).le
    · subst a; exact lower.ne e
    · rcases eq_or_lt_of_le (show z+1 ≤ a from later) with eq|lt
      · rw [← eq] at e; exact upper.ne' e
      · exact (after_weak (by omega : 2 ≤ z+1) lt (Nat.succ_pos l) hl upper.le).ne' e

  -- Once the left increment catches the right one at a ≥ 2, no later b has a strictly smaller left increment at its predecessor.
  have crossing_unique {a b h l : ℕ} (ha : 2 ≤ a) (ab : a < b)
      (hh : 0 < h) (hl : 0 < l) (current : inc (a+h) l ≤ inc a h)
      (previous : b ≤ 2 ∨ inc (b-1) h < inc (b-1+h) l) : False := by
    rcases previous with small | neg
    · omega
    rcases eq_or_lt_of_le (show a ≤ b-1 by omega) with eq|lt
    · rw [← eq] at neg
      exact neg.not_ge current
    · exact neg.not_ge (after_weak ha lt hh hl current).le

  -- For fixed d there are finitely many choices of l. For each pair, the two sign conditions select at most one start a ≥ 2. Check a = 1 separately.
  let FixedImbalance : Prop :=
    ∀ d l a : ℕ, 2 ≤ d → 0 < l → (l+d)+l ≤ 100*d^2 → 1 ≤ a →
      a < 4*l*(l+d+l+1) →
      (a ≤ 2 ∨ inc (a-1) (l+d) < inc (a-1+(l+d)) l) →
      inc (a+(l+d)) l ≤ inc a (l+d) →
      inc (a+(l+d)) l < inc a (l+d)

  have reduce_starts (fixed : FixedImbalance) : BoundedStarts := by
    intro h l a hl down ha bound e
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le down.le
    have hd : 2 ≤ d := by
      by_contra! h
      have := exclude_one ha hl
      rw [show d = 1 by omega] at e
      contradiction
    have peri := jumps_bound ha (by omega) hl e
    rw [Nat.add_sub_cancel_left] at peri
    refine (fixed d l a hd hl peri ha bound ?_ e.ge).ne e.symm
    by_cases sm : a ≤ 2
    · exact Or.inl sm
    right
    by_contra! bad
    have later := propagate (by omega : 2 ≤ a-1) (by omega : 0 < l+d) hl bad
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at later
    exact later.ne' e
  let central (x y : ℤ) :=
    y^4 - 2*x^4 + 58*(2*x^2-y^2) + 768*(y-2*x) + 2247

  have odd_center (b c : ℕ) :
      central (2*(b:ℤ)+1) (2*(c:ℤ)+1) = 16*(24+P c-2*P b) := by
    unfold central P
    ring

  have central_pos (s t : ℤ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      let x := s+21
      let u := 6*x+t
      0 < u^4 - 2*(5*x)^4 + 58*25*(2*(5*x)^2-u^2) + 768*125*(u-10*x) + 2247*625 := by
    dsimp only
    ring_nf
    positivity

  have central_range {x y : ℤ} (hx : 21 ≤ x) (hxy : x ≤ y) (e : central x y = 0) :
      y^4 < 2*x^4 ∧ 2*x^4 < (y+1)^4 := by
    have ry : 5*y < 6*x := by
      by_contra! h
      have hp := central_pos (x-21) (5*y-6*x) (by omega) (by omega)
      dsimp only at hp
      rw [sub_add_cancel,add_sub_cancel] at hp
      unfold central at e
      linarith only [hp,e]
    unfold central at e
    constructor
    · have r := mul_nonneg (show 0 ≤ 6*x-5*y by omega) (show 0 ≤ 6*x+5*y by omega)
      linarith only [e, r, hxy, hx, sq_nonneg (x-21)]
    · have s := mul_nonneg (show 0 ≤ y-x by omega) (show 0 ≤ y+x by omega)
      have t := mul_nonneg (show 0 ≤ y-21 by omega) (sq_nonneg y)
      have u := mul_nonneg (show 0 ≤ y-21 by omega) (show 0 ≤ y+21 by omega)
      linarith only [e, hx, ry, s, t, u, hxy]

  have fourth_root {x y : ℕ} (lo : y^4 < 2*x^4) (hi : 2*x^4 < (y+1)^4) :
      Nat.sqrt (Nat.sqrt (2*x^4)) = y := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.sqrt_lt',Nat.sqrt_lt',← pow_mul]
      exact hi
    · rw [Nat.le_sqrt', Nat.le_sqrt',← pow_mul]
      exact lo.le

  have tiny_cases {b c : ℕ} (hb : 2 ≤ b) (bc : b < c) (e : 24+P c=2*P b) : 10 ≤ b := by
    by_contra! h
    have h' : c < 13 := by
      by_contra! out
      have f : P 13 ≤ P c := p_strict.monotone out
      have g : P b ≤ P 9 := p_strict.monotone (by omega)
      norm_num [P] at f g e
      omega
    have small : ∀ i : Fin 10, ∀ j : Fin 13, 2 ≤ i.val → i.val < j.val →
        24 + P j.val ≠ 2*P i.val := by decide
    exact small ⟨b,h⟩ ⟨c,h'⟩ hb bc e

  let OneVariable : Prop :=
    ∀ b : ℕ, 10 ≤ b →
      let y := Nat.sqrt (Nat.sqrt (2*(2*b+1)^4))
      y % 2 = 1 → 24 + P (y/2) ≠ 2*P b

  have reduce_extra (one : OneVariable) : Exceptional := by
    intro b c hb bc e
    have h := tiny_cases hb bc e
    have z := odd_center b c
    rw [e,sub_self,mul_zero] at z
    obtain ⟨lo,hi⟩ := central_range (by omega) (by omega) z
    have t : Nat.sqrt (Nat.sqrt (2*(2*b+1)^4)) = 2*c+1 :=
      fourth_root (by exact_mod_cast lo) (by exact_mod_cast hi)
    have r := one b h
    dsimp only at r
    rw [t,show (2*c+1)/2=c by omega] at r
    exact r (by omega) e

  intro x y z xy yz ap hx hy hz
  exact use_bounds (reduce_extra extra_case) (reduce_starts fixed_case) xy yz ap hx hy hz

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem cross_stage (hphase :
    ∀ k j t m : ℕ, 2 ≤ j → j ≤ k → 1 ≤ m →
        t ≤ (∑ s ∈ Finset.range j, s * (k + 1 - s)) + (j - 1) * (k + 1 - j) →
        ¬ ∀ i ≤ j, i * m ≤ t ∧ (t - i * m = 0 ∨
          (∃ j' r : ℕ, 1 ≤ j' ∧ j' < k ∧ r < j' ∧
            t - i * m = (∑ s ∈ Finset.range j', s * (k + 1 - s)) + (r + 1) * (k + 1 - j')) ∨
          t - i * m = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 1)) (cross_case : H3) :
    ∀ v x d : ℕ, 2 ≤ v → 1 ≤ d → ¬ ∀ i ≤ v + 1, ∃ k o : ℕ, 2 ≤ k ∧
        24 * ((x + i * d + 1 : ℕ) : ℤ) =
          ((k : ℤ) - 1) * ((k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 - 10 * k + 72) + 24 * (o : ℤ) ∧
        ((o = 0 ∧ v = k) ∨
          (∃ j r w : ℕ, 1 ≤ j ∧ j < k ∧ r < j ∧ j + w ≤ k ∧
            o = 1 + (∑ s ∈ Finset.range j, s * (k + 1 - s)) + r * (k + 1 - j) + w ∧ v = j + w) ∨
          ((o = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 1 ∨
            o = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 2) ∧ v = k)) := by
  let P (n : ℕ) : ℤ :=
    ((n : ℤ)-1)*((n : ℤ)^3 + 3*(n : ℤ)^2 - 10*n + 72)

  let Q (n : ℕ) : ℤ := (n : ℤ)^3 + 3*(n : ℤ)^2 - 4*n + 18

  let inc (x h : ℕ) := P (x+h) - P x

  have rise (n : ℕ) : P (n+1) = P n + 4*Q n := by
    unfold P Q
    push_cast
    ring

  have inc_step (n h : ℕ) : inc n (h+1) = inc n h + 4*Q (n+h) := by
    unfold inc
    rw [← add_assoc,rise]
    ring

  have inc_one (n : ℕ) : inc n 1 = 4*Q n := by
    unfold inc
    rw [rise]
    ring

  have q_pos (n : ℕ) : 0 < Q n := by
    unfold Q
    have : 0 ≤ (n : ℤ)^3 := by positivity
    nlinarith [sq_nonneg ((n:ℤ)-1)]

  have p_strict : StrictMono P := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [rise]
    linarith [q_pos n]

  have inc_pos (n : ℕ) {h : ℕ} (hh : 0 < h) : 0 < inc n h :=
    sub_pos.mpr (p_strict (by omega))

  have inc_mono (n : ℕ) : StrictMono (inc n) := by
    intro x y h
    have := p_strict (Nat.add_lt_add_left h n)
    unfold inc
    omega

  have curvature (a b : ℕ) :
      Q b - Q a = (b-a : ℤ) * ((b:ℤ)^2 + b*a + (a:ℤ)^2 + 3*(b+a:ℤ) - 4) := by
    unfold Q
    ring

  have q_strict {u v : ℕ} (hu : 1 ≤ u) (huv : u < v) : Q u < Q v := by
    rw [← sub_pos,curvature u v]
    have hu' : (1:ℤ) ≤ u := by omega
    have hv' : (2:ℤ) ≤ v := by omega
    apply mul_pos (by omega)
    nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ v) (by omega : (0:ℤ) ≤ u)]

  have inc_translate {u v l : ℕ} (hu : 1 ≤ u) (huv : u < v) (hl : 0 < l) :
      inc u l < inc v l := by
    induction l with
    | zero => omega
    | succ l ih =>
      rw [inc_step, inc_step]
      have q := q_strict (u := u+l) (v := v+l) (by omega) (by omega)
      by_cases h : l=0
      · subst l; simp [inc] at *; linarith
      · linarith [ih (by omega)]
  let tri (s : ℕ) : ℕ := ∑ i ∈ range s, i

  have tri_zero : tri 0 = 0 := rfl

  have tri_succ (s : ℕ) : tri (s+1) = tri s + s := by
    simp only [tri, sum_range_succ]

  have tri_mono : Monotone tri :=
    monotone_nat_of_le_succ fun n ↦ by rw [tri_succ]; omega

  have twice_tri (n : ℕ) : 2 * tri (n+1) = (n+1)*n := by
    unfold tri
    rw [Nat.mul_comm, sum_range_id_mul_two, Nat.add_sub_cancel]

  -- The span of a suffix using gaps of sizes at most D and multiplicity at most L is bounded by the weighted capacity of the available levels.
  let span (k s : ℕ) := ∑ q ∈ range s, q*(k+1-q)

  have span_succ (k s : ℕ) : span k (s+1) = span k s + s*(k+1-s) := by
    simp only [span, sum_range_succ]

  have span_mono (k : ℕ) : Monotone (span k) :=
    monotone_nat_of_le_succ fun n ↦ by rw [span_succ]; omega
  let tip (k j : ℕ) := span k j + (j-1)*(k+1-j)
  let terminal (k x : ℕ) : Prop :=
    x = 0 ∨ (∃ s r : ℕ, 1 ≤ s ∧ s < k ∧ r < s ∧
      x = span k s + (r+1)*(k+1-s)) ∨ x = span k k + 1
  have phase_bound {k j t m : ℕ} (hj : 2 ≤ j) (jk : j ≤ k) (hm : 1 ≤ m)
      (ht : t ≤ tip k j)
      (prog : ∀ i ≤ j, i*m ≤ t ∧ terminal k (t-i*m)) : False := hphase _ _ _ _ hj jk hm ht prog
  let slot (k o v : ℕ) : Prop :=
    (o = 0 ∧ v = k) ∨
      (∃ j r w : ℕ, 1 ≤ j ∧ j < k ∧ r < j ∧ j + w ≤ k ∧
        o = 1 + span k j + r * (k + 1 - j) + w ∧ v = j + w) ∨
      ((o = span k k + 1 ∨ o = span k k + 2) ∧ v = k)

  -- x is a zero-based position in phase k.
  let located (v x k : ℕ) : Prop :=
    ∃ o : ℕ, 2 ≤ k ∧ 24 * ((x+1:ℕ) : ℤ) = P k + 24*(o:ℤ) ∧ slot k o v

  have level {k o v : ℕ} (h : slot k o v) : v ≤ k := by
    rcases h with ⟨_,rfl⟩ | ⟨_,_,_,_,_,_,h,_,rfl⟩ | ⟨_,rfl⟩ <;> omega

  have group_limit {k j r : ℕ} (h : r < j) :
      span k j + (r+1)*(k+1-j) ≤ span k (j+1) := by
    rw [span_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

  have slot_bound {k v o : ℕ} (h : slot k o v) : o ≤ span k k + 2 := by
    rcases h with ⟨eq,_⟩ | ⟨j,r,w,hj,hk,hr,hw,eq,_⟩ | ⟨eq,_⟩
    · omega
    · have a := group_limit (k := k) hr
      have b : span k (j+1) ≤ span k k := span_mono k hk
      rw [add_mul,one_mul] at a
      omega
    · omega

  have top_terminal {k o : ℕ} (h : slot k o k) (ho : o < span k k+2) :
      terminal k o := by
    rcases h with ⟨eq,_⟩ | ⟨j,r,w,hj,hk,hr,hw,eq,v⟩ | ⟨eq,_⟩
    · exact Or.inl eq
    · refine Or.inr (Or.inl ⟨j,r,hj,hk,hr,?_⟩)
      rw [add_mul,one_mul]
      omega
    · exact Or.inr (Or.inr (by omega))

  -- Translation to a top-value block end preserves all differences.
  have shifted {k v o : ℕ} (vk : v < k) (h : slot k o v) :
      terminal k (o+(k-v)) ∧ o+(k-v) ≤ span k (v+1) ∧ v ≤ o := by
    rcases h with ⟨_,eq⟩ | ⟨j,r,w,hj,hk,hr,hw,eq,vw⟩ | ⟨_,eq⟩
    · omega
    · have trans : o+(k-v) = span k j+(r+1)*(k+1-j) := by rw [add_mul,one_mul]; omega
      have base : span k 1 = 0 := by simp [span]
      have two : span k 2 = k := by
        rw [show 2=1+1 from rfl, span_succ,base]; simp
      have lo : span k 2 ≤ span k j+(r+1)*(k+1-j) := by
        by_cases j1 : j=1
        · subst j
          have : r=0 := by omega
          subst r
          rw [two, base]
          simp
        · have h' : span k 2 ≤ span k j := span_mono k (by omega)
          omega
      refine ⟨Or.inr (Or.inl ⟨j,r,hj,hk,hr,trans⟩),?_,by omega⟩
      rw [trans]
      exact (group_limit hr).trans (span_mono k (by omega))
    · omega

  have offset_progression {v k x m : ℕ} (_hv : 2 ≤ v)
      (all : ∀ i ≤ v+1, located v (x+i*m) k) :
      ∃ o, ∀ i ≤ v+1, slot k (o+i*m) v := by
    obtain ⟨o,_,eq,_⟩ := all 0 (by omega)
    simp only [zero_mul,Nat.add_zero] at eq
    refine ⟨o,?_⟩
    intro i hi
    obtain ⟨s,_,es,hs⟩ := all i hi
    have : s=o+i*m := by omega
    rwa [← this]

  have increasing_to_reversed {n x m i : ℕ} (hi : i ≤ n) :
      x+n*m-i*m = x+(n-i)*m := by
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right m hi
    omega

  have no_single_phase {v k x m : ℕ} (hv : 2 ≤ v) (hm : 1 ≤ m)
      (all : ∀ i ≤ v+1, located v (x+i*m) k) : False := by
    obtain ⟨o,h⟩ := offset_progression hv all
    rcases lt_or_eq_of_le (level (h 0 (by omega))) with vk | eq
    · have term (i : ℕ) (hi : i ≤ v+1) := shifted vk (h i hi)
      have high : o+(k-v)+(v+1)*m ≤ tip k (v+1) := by
        have := (term (v+1) le_rfl).2.1
        unfold tip; omega
      apply phase_bound (by omega) vk hm high
      intro i hi
      have l : i*m ≤ (v+1)*m := Nat.mul_le_mul_right m hi
      refine ⟨by omega,?_⟩
      rw [increasing_to_reversed hi, add_right_comm]
      exact (term _ (Nat.sub_le _ _)).1
    · subst k
      have last := slot_bound (h (v+1) le_rfl)
      rw [Nat.succ_mul] at last
      have high : o+v*m ≤ tip v v := by
        have e : tip v v = span v v + (v-1) := by simp [tip]
        omega
      apply phase_bound hv le_rfl hm high
      intro i hi
      have l := Nat.mul_le_mul_right m hi
      refine ⟨by omega,?_⟩
      rw [increasing_to_reversed hi]
      apply top_terminal (h _ (by omega))
      rw [Nat.sub_mul]
      omega
  -- Closed form of a row sum, adapted from S_closed in PR #239901.
  have span_closed (k j : ℕ) (hj : j ≤ k+1) :
      6*(span k j : ℤ) = (j:ℤ)*(j-1 : ℤ)*(3*(k:ℤ)+4-2*j) := by
    induction j with
    | zero => simp [span]
    | succ j ih =>
      rw [span_succ, Nat.cast_add, mul_add, ih (by omega), Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast
      ring

  have phase_width (k : ℕ) : P (k+1) = P k + 24*(span k k : ℤ) + 72 := by
    rw [rise]
    have h := span_closed k k (by omega)
    unfold Q
    linarith only [h]

  have enclosure {v x k : ℕ} (h : located v x k) :
      P k ≤ 24*((x:ℤ)+1) ∧ 24*((x:ℤ)+1) < P (k+1) := by
    obtain ⟨o,_,e,s⟩ := h
    have := slot_bound s
    rw [phase_width]
    omega

  have phase_order {v x y a b : ℕ} (hx : located v x a) (hy : located v y b)
      (xy : x ≤ y) : a ≤ b := by
    by_contra! ba
    have h : P (b+1) ≤ P a := p_strict.monotone ba
    have u := (enclosure hx).1
    have v := (enclosure hy).2
    omega

  -- Twice the width of the occupied part is at most k(v²+v-2).
  have span_bound (k v : ℕ) : 2 * span k (v+1) ≤ (v+1)*v*k := by
    have bound : span k (v+1) ≤ tri (v+1)*k := by
      unfold span tri
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      by_cases h : i=0
      · simp [h]
      exact Nat.mul_le_mul_left _ (by omega)
    calc
      _ ≤ 2*(tri (v+1)*k) := Nat.mul_le_mul_left _ bound
      _ = _ := by rw [← mul_assoc, twice_tri]

  let budget (v k : ℕ) : ℤ := 18 * k * (v:ℤ)^2

  have band {v x k : ℕ} (vk : v < k) (h : located v x k) :
      P k + 24*(v:ℤ) ≤ 24*((x:ℤ)+1) ∧
      24*((x:ℤ)+1) ≤ P k + 24*(v:ℤ) + budget v k := by
    obtain ⟨o,_,e,slot⟩ := h
    obtain ⟨_,high,low⟩ := shifted vk slot
    have area := span_bound k v
    have aux : 2*o + 2*k ≤ (v+1)*v*k + 2*v := by omega
    have cast : 2*(o:ℤ) + 2*k ≤ ((v:ℤ)+1)*v*k + 2*v := by exact_mod_cast aux
    have square : 0 ≤ (k:ℤ)*(((v:ℤ)-1)^2+3) := by positivity
    unfold budget
    constructor
    · omega
    · push_cast at e
      linarith only [e,cast,square]

  have big_jump {k v : ℕ} (hv : 2 ≤ v) (h : 4*v ≤ k+1) :
      2 * budget v (k+1) < P (k+1) - P k := by
    have big : (4:ℤ)*v ≤ (k:ℤ)+1 := by exact_mod_cast h
    have h₂ : (2:ℤ) ≤ v := by omega
    have sq : 16*(v:ℤ)^2 ≤ ((k:ℤ)+1)^2 := by nlinarith
    have d : 9*(v:ℤ)^2 < ((k:ℤ)+1)^2-7 := by nlinarith
    have hmul := mul_lt_mul_of_pos_left d (show 0<(k:ℤ)+1 by omega)
    rw [rise]
    unfold Q budget
    push_cast
    linarith only [hmul]

  have enter {v a b x y : ℕ} (hv : 2 ≤ v)
      (hx : located v x a) (hy : located v y b) (ab : a < b) (large : 4*v ≤ b) :
      24*((x:ℤ)+1) + budget v b < 24*((y:ℤ)+1) := by
    have lo := (band (by omega : v<b) hy).1
    have jump := big_jump (k := b-1) hv (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at jump
    have va : v ≤ a := by obtain ⟨o,_,_,s⟩ := hx; exact level s
    have left : 24*((x:ℤ)+1) ≤ P (b-1) + 24*(v:ℤ) + budget v b := by
      rcases eq_or_lt_of_le va with eq | lt
      · have low := (enclosure hx).2
        have c : P (a+1) ≤ P (b-1) := p_strict.monotone (by omega)
        have pos : 0 ≤ budget v b := by unfold budget; positivity
        omega
      · have upper := (band lt hx).2
        have a₁ : P a ≤ P (b-1) := p_strict.monotone (by omega)
        have a₂ : budget v a ≤ budget v b := by unfold budget; gcongr
        omega
    omega

  have leave {v a b x y : ℕ} (hv : 2 ≤ v)
      (hx : located v x a) (hy : located v y b) (ab : a < b) (large : 4*v ≤ a) :
      24*((x:ℤ)+1) + budget v a < 24*((y:ℤ)+1) := by
    have lo := (band (by omega : v<b) hy).1
    have hi := (band (by omega : v<a) hx).2
    have jump := big_jump (k := a) hv (by omega)
    have pb : P (a+1) ≤ P b := p_strict.monotone ab
    have s : budget v a ≤ budget v (a+1) := by unfold budget; gcongr; omega
    omega

  have second_difference {b : ℕ} (hb : 1 ≤ b) :
      P (b-1) + P (b+1) - 2*P b = 12*((b:ℤ)-1)*(b+2 : ℤ) := by
    unfold P
    rw [Nat.cast_sub hb]
    push_cast
    ring

  -- At a large middle index, an arithmetic progression needs a *decrease* in the phase jump, since the quartic curvature exceeds the entire error band.
  have jump_decreases {v a b c x y z : ℕ} (hv : 2 ≤ v)
      (hx : located v x a) (hy : located v y b) (hz : located v z c)
      (equal : x+z = 2*y) (va : v < a) (ab : a < b) (bc : b < c)
      (large : 3*v^2 ≤ b) : c-b < b-a := by
    have lower := (band va hx).1
    have upper := (band (by omega : v<b) hy).2
    have last := (band (by omega : v<c) hz).1
    by_contra! bad
    have dist : P (b-1)-P a ≤ P c-P (b+1) := by
      by_cases h : b-1=a
      · rw [h,sub_self]
        exact sub_nonneg.mpr (p_strict.monotone bc)
      let l := b-1-a
      have u := inc_translate (u := a) (v := b+1) (l := l)
        (by omega) (by omega) (by unfold l; omega)
      unfold inc at u
      rw [show a+l=b-1 by unfold l; omega] at u
      have w : P (b+1+l) ≤ P c := p_strict.monotone (by unfold l; omega)
      linarith
    have sz : 3*(v:ℤ)^2 ≤ b := by exact_mod_cast large
    have curved : 2*budget v b < 12*((b:ℤ)-1)*(b+2 : ℤ) := by
      have m := mul_le_mul_of_nonneg_left sz (show (0:ℤ) ≤ b by omega)
      have five : (3:ℤ) ≤ b := by omega
      unfold budget
      linarith
    have d := second_difference (b:=b) (by omega)
    omega
  let path (v x m : ℕ) (u : ℕ → ℕ) : Prop :=
    ∀ i ≤ v+1, located v (x+i*m) (u i)

  have path_mono {v x m : ℕ} {u : ℕ → ℕ} (h : path v x m u)
      {i l : ℕ} (hil : i ≤ l) (hl : l ≤ v+1) : u i ≤ u l :=
    phase_order (h i (hil.trans hl)) (h l hl)
      (Nat.add_le_add_left (Nat.mul_le_mul_right m hil) x)

  have mixed {v x m : ℕ} {u : ℕ → ℕ} (hv : 2 ≤ v)
      (hm : 1 ≤ m) (h : path v x m u) : u 0 < u (v+1) := by
    by_contra! bad
    apply no_single_phase (k := u 0) (x := x) hv hm
    intro i hi
    have a := path_mono h (Nat.zero_le i) hi
    have b := path_mono h hi le_rfl
    have eq : u i = u 0 := by omega
    rw [← eq]
    exact h i hi

  -- A jump that fits inside a late phase cannot enter or leave that phase.
  have same_membership {v x m k : ℕ} {u : ℕ → ℕ} (hv : 2 ≤ v)
      (h : path v x m u) (large : 4*v ≤ k) (short : 24*(m:ℤ) ≤ budget v k)
      (n : ℕ) (hn : n < v+1) : u n = k ↔ u (n+1) = k := by
    have lo := h n hn.le
    have hi := h (n+1) hn
    have ab : u n ≤ u (n+1) := path_mono h (Nat.le_succ n) hn
    rw [Nat.succ_mul, ← add_assoc] at hi
    constructor
    · intro eq
      subst k
      by_contra bad
      have := leave hv lo hi (by omega) large
      omega
    · intro eq
      subst k
      by_contra bad
      have := enter hv lo hi (by omega) large
      omega

  have late_distinct {v x m : ℕ} {u : ℕ → ℕ} (hv : 2 ≤ v) (hm : 1 ≤ m)
      (h : path v x m u) {i : ℕ} (hi : i < v+1) (big : 4*v ≤ u i) : u i < u (i+1) := by
    by_contra! bad
    have eq : u i = u (i+1) := (path_mono h (Nat.le_succ i) hi).antisymm bad
    have low := (band (by omega : v < u i) (h i hi.le)).1
    have high := (band (by omega : v < u (i+1)) (h (i+1) hi)).2
    rw [← eq,Nat.succ_mul] at high
    have fit : 24*(m:ℤ) ≤ budget v (u i) := by omega
    have same : ∀ a ≤ v+1, u a = u i ↔ u 0 = u i := by
      intro a
      induction a with
      | zero => simp
      | succ n ih =>
        intro hn
        exact (same_membership hv h big fit n hn).symm.trans (ih (by omega))
    have zero := (same i hi.le).mp rfl
    have last := (same _ le_rfl).mpr zero
    have := mixed hv hm h
    omega

  -- Consecutive strictly increasing late phases have shrinking differences.
  have path_jump {v x m : ℕ} {u : ℕ → ℕ} (hv : 2 ≤ v) (hm : 1 ≤ m)
      (h : path v x m u) {i : ℕ} (hi : i+2 ≤ v+1) (large : 3*v^2 ≤ u (i+1))
      (start : v < u i) : u (i+2)-u (i+1) < u (i+1)-u i := by
    have vb : 4*v ≤ u (i+1) := by nlinarith
    have ab : u i < u (i+1) := by
      by_contra! bad
      have eq : u i = u (i+1) := (path_mono h (Nat.le_succ i) (by omega)).antisymm bad
      exact (late_distinct hv hm h (i:=i) (by omega) (by omega)).ne eq
    have bc : u (i+1) < u (i+2) := late_distinct hv hm h (i:=i+1) hi vb
    refine jump_decreases hv (h i (by omega)) (h (i+1) (by omega)) (h (i+2) hi)
      ?_ start ab bc large
    ring

  -- Only paths that cross a phase boundary and satisfy both constraints remain.
  let Remaining : Prop :=
    ∀ (v x m : ℕ) (u : ℕ → ℕ), 2 ≤ v → 1 ≤ m → path v x m u →
      (∀ i l, i ≤ l → l ≤ v+1 → u i ≤ u l) →
      u 0 < u (v+1) →
      (∀ i < v+1, 4*v ≤ u i → u i < u (i+1)) →
      (∀ i, i+2 ≤ v+1 → 3*v^2 ≤ u (i+1) → v < u i →
        u (i+2)-u (i+1) < u (i+1)-u i) → False

  have use_constraints (cross : Remaining) {v x m : ℕ} (hv : 2 ≤ v) (hm : 1 ≤ m)
      (h : ∀ i ≤ v+1, ∃ k, located v (x+i*m) k) : False := by
    have all : ∀ i, ∃ k, located v (x + min i (v+1)*m) k :=
      fun i ↦ h _ (min_le_right _ _)
    choose u loc using all
    have hp : path v x m u := by
      intro i hi
      simpa only [min_eq_left hi] using loc i
    exact cross v x m u hv hm hp (fun _ _ h₁ h₂ ↦ path_mono hp h₁ h₂)
      (mixed hv hm hp) (fun _ hi ↦ late_distinct hv hm hp hi)
      (fun _ hi ↦ path_jump hv hm hp hi)

  intro v x m hv hm hall
  apply use_constraints cross_case (x := x) hv hm
  intro i hi
  obtain ⟨k,o,hk,eq,mem⟩ := hall i hi
  exact ⟨k,o,hk,eq,mem⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a366724.main := by
  intro extra fixed paths
  exact FromBlocks.from_blocks (one_stage extra fixed)
    (cross_stage single_phase paths) single_phase

end OMA.R_oeis_a366724_R2
