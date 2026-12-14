import OMAReductions.R_opg_rendezvous_on_a_line_R1_H1_R1
import Mathlib

/-!
# Proof of `opg-rendezvous-on-a-line.R1.H1.R1.H1`

Proves soundness of the horizon-`n` truncated discrete hitting-time lower bound
`hit(a, b, w₁|_{<n}, w₂|_{<n})` against infinite unit-speed `±1` walks `w₁, w₂ : ℕ → Bool`
in all 4 local orientations `(a, b) ∈ {±1}²`.

For any hit at step `k`:
* If `k ≤ n`, then `pos (w|_{<n}) k = walk w k`, so the bounded infimum up to `n` is at most `k`.
* If `k > n`, then each walk moves by at most `k - n` between step `n` and step `k`, so
  `|a * walk w₁ n - (2 + b * walk w₂ n)| ≤ 2 * (k - n)`, hence `n + |...| / 2 ≤ k`.
-/

-- Credit: @jrobert1430-cyber

open scoped ENNReal

private lemma pos_eq_walk {n k : ℕ} (hkn : k ≤ n) (w : ℕ → Bool) :
    (∑ i : Fin n, if i.val < k then (if w i.val then (1 : ℤ) else -1) else 0) =
      ∑ i ∈ Finset.range k, if w i then (1 : ℤ) else -1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then (if w i then (1 : ℤ) else -1) else 0) n,
    ← Finset.sum_filter]
  have hfilt : (Finset.range n).filter (fun i => i < k) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt]

private lemma walk_diff_bounds {n k : ℕ} (hnk : n ≤ k) (w : ℕ → Bool) :
    -((k - n : ℕ) : ℤ) ≤
        (∑ i ∈ Finset.range k, if w i then (1 : ℤ) else -1) -
        (∑ i ∈ Finset.range n, if w i then (1 : ℤ) else -1) ∧
      (∑ i ∈ Finset.range k, if w i then (1 : ℤ) else -1) -
        (∑ i ∈ Finset.range n, if w i then (1 : ℤ) else -1) ≤
        ((k - n : ℕ) : ℤ) := by
  induction k, hnk using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    rw [Finset.sum_range_succ]
    cases w m <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private lemma hit_le_gHit (n : ℕ) (w₁ w₂ : ℕ → Bool) {a b : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    let pos (u : Fin n → Bool) (k : ℕ) : ℤ :=
      ∑ i : Fin n, if i.val < k then (if u i then 1 else -1) else 0
    let walk (w : ℕ → Bool) (k : ℕ) : ℤ :=
      ∑ i ∈ Finset.range k, if w i then (1 : ℤ) else -1
    let u : Fin n → Bool := fun i => w₁ i.val
    let v : Fin n → Bool := fun i => w₂ i.val
    min (⨅ k : {k : Fin (n + 1) // a * pos u k = 2 + b * pos v k}, (k.val.val : ℝ≥0∞))
        ((n + (a * pos u n - (2 + b * pos v n)).natAbs / 2 : ℕ) : ℝ≥0∞) ≤
      ⨅ k : {k : ℕ // a * walk w₁ k = 2 + b * walk w₂ k}, (k.val : ℝ≥0∞) := by
  dsimp only
  refine le_iInf fun ⟨k, hk⟩ => ?_
  by_cases hkn : k ≤ n
  · refine min_le_of_left_le ?_
    have hk' : a * (∑ i : Fin n, if i.val < k then (if w₁ i.val then (1 : ℤ) else -1) else 0) =
        2 + b * (∑ i : Fin n, if i.val < k then (if w₂ i.val then (1 : ℤ) else -1) else 0) := by
      rw [pos_eq_walk hkn w₁, pos_eq_walk hkn w₂]
      exact hk
    exact iInf_le
      (fun m : {m : Fin (n + 1) //
          a * (∑ i : Fin n, if i.val < m.val then (if w₁ i.val then (1 : ℤ) else -1) else 0) =
          2 + b * (∑ i : Fin n, if i.val < m.val then (if w₂ i.val then (1 : ℤ) else -1) else 0)} =>
        (m.val.val : ℝ≥0∞))
      ⟨⟨k, Nat.lt_succ_of_le hkn⟩, hk'⟩
  · refine min_le_of_right_le ?_
    have hnk : n ≤ k := by omega
    rw [pos_eq_walk le_rfl w₁, pos_eq_walk le_rfl w₂]
    have hd1 := walk_diff_bounds hnk w₁
    have hd2 := walk_diff_bounds hnk w₂
    have hnat : n + (a * (∑ i ∈ Finset.range n, if w₁ i then (1 : ℤ) else -1) -
        (2 + b * (∑ i ∈ Finset.range n, if w₂ i then (1 : ℤ) else -1))).natAbs / 2 ≤ k := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
    exact_mod_cast hnat

theorem OMA.solution : OMA.R_opg_rendezvous_on_a_line_R1_H1_R1.H1 := by
  intro n w₁ w₂
  dsimp only
  have h11 := hit_le_gHit n w₁ w₂ (a := 1) (b := 1) (Or.inl rfl) (Or.inl rfl)
  have h1m := hit_le_gHit n w₁ w₂ (a := 1) (b := -1) (Or.inl rfl) (Or.inr rfl)
  have hm1 := hit_le_gHit n w₁ w₂ (a := -1) (b := 1) (Or.inr rfl) (Or.inl rfl)
  have hmm := hit_le_gHit n w₁ w₂ (a := -1) (b := -1) (Or.inr rfl) (Or.inr rfl)
  exact ENNReal.div_le_div_right (add_le_add (add_le_add (add_le_add h11 h1m) hm1) hmm) 4
