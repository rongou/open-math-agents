import OMAStatements.S_arxiv_1903_09963
import Mathlib

-- Proof of Theorem 2.4 and Corollary 2.5(1) of arXiv:1903.09963 (Nej–Reddy). A walk of
-- length m from i to j in the digraph of the companion matrix either runs straight along the
-- superdiagonal (j = i + m) or passes through the last vertex, in which case
-- m ≥ (n - i) + runEnd j, where runEnd j is the length of the zero block of the last row that
-- ends at column j. Conversely, the loop at the last vertex lets every such length be realised.

namespace OMA.P_arxiv_1903_09963

open OMA.S_arxiv_1903_09963

section

variable {n : ℕ}

theorem q1 {A : Matrix (Fin n) (Fin n) ℕ} {m : ℕ} {i j : Fin n} :
    0 < (A ^ (m + 1)) i j ↔ ∃ k, 0 < (A ^ m) i k ∧ 0 < A k j := by
  rw [pow_succ, Matrix.mul_apply, Finset.sum_pos_iff]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, Nat.pos_of_mul_pos_right hk, Nat.pos_of_mul_pos_left hk⟩
  · rintro ⟨k, h1, h2⟩
    exact ⟨k, Nat.mul_pos h1 h2⟩

theorem q2 {A : Matrix (Fin n) (Fin n) ℕ} {m₁ m₂ : ℕ} {i k j : Fin n}
    (h₁ : 0 < (A ^ m₁) i k) (h₂ : 0 < (A ^ m₂) k j) : 0 < (A ^ (m₁ + m₂)) i j := by
  rw [pow_add, Matrix.mul_apply]
  exact lt_of_lt_of_le (Nat.mul_pos h₁ h₂)
    (Finset.single_le_sum (f := fun x => (A ^ m₁) i x * (A ^ m₂) x j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))

theorem q3 (a : Fin n → Bool) (i j : Fin n) :
    0 < companion n a i j ↔ (i.val + 1 = j.val ∨ (i.val + 1 = n ∧ a j = true)) := by
  unfold companion
  by_cases h1 : i.val + 1 = j.val
  · simp [h1]
  · by_cases h2 : i.val + 1 = n ∧ a j = true
    · simp [h1, h2]
    · simp [h1, h2]

/-- The last row as a function on `ℕ`. -/
def aN (a : Fin n → Bool) (k : ℕ) : Bool := if h : k < n then a ⟨k, h⟩ else false

theorem q4 (a : Fin n → Bool) (j : Fin n) : aN a j.val = a j := by
  simp [aN, j.isLt]

/-- Length of the block of zeros of the last row that ends at column `k`. -/
def q5 (a : Fin n → Bool) : ℕ → ℕ
  | 0 => if aN a 0 = true then 0 else 1
  | k + 1 => if aN a (k + 1) = true then 0 else q5 a k + 1

theorem q6 (a : Fin n → Bool) {k : ℕ} (h : aN a k = true) : q5 a k = 0 := by
  cases k with
  | zero => simp [q5, h]
  | succ k => simp [q5, h]

theorem q7 (a : Fin n → Bool) (k : ℕ) : q5 a (k + 1) ≤ q5 a k + 1 := by
  simp only [q5]
  split <;> omega

theorem q8 (a : Fin n → Bool) {k : ℕ} (h : aN a (k + 1) = false) :
    q5 a (k + 1) = q5 a k + 1 := by
  simp [q5, h]

/-- The `runEnd k` columns ending at `k` are zeros. -/
theorem q9 (a : Fin n → Bool) :
    ∀ k, ∀ t < q5 a k, t ≤ k ∧ aN a (k - t) = false := by
  intro k
  induction k with
  | zero =>
    intro t ht
    simp only [q5] at ht
    split at ht
    · omega
    · refine ⟨by omega, ?_⟩
      have : t = 0 := by omega
      subst this
      simpa using ‹¬aN a 0 = true›
  | succ k ih =>
    intro t ht
    simp only [q5] at ht
    split at ht
    · omega
    · rename_i hk
      rcases Nat.eq_zero_or_pos t with rfl | htp
      · simpa using hk
      · obtain ⟨h1, h2⟩ := ih (t - 1) (by omega)
        refine ⟨by omega, ?_⟩
        have : k + 1 - t = k - (t - 1) := by omega
        rw [this]; exact h2

/-- A zero block of length `t + 1` starting at `s` forces `runEnd (s + t) ≥ t + 1`. -/
theorem q10 (a : Fin n → Bool) (s : ℕ) :
    ∀ t, (∀ t' ≤ t, aN a (s + t') = false) → t + 1 ≤ q5 a (s + t) := by
  intro t
  induction t with
  | zero =>
    intro h
    have h0 := h 0 le_rfl
    simp only [Nat.add_zero] at h0 ⊢
    cases s with
    | zero => simp [q5, h0]
    | succ s => rw [q8 a h0]; omega
  | succ t ih =>
    intro h
    have h1 := ih (fun t' ht' => h t' (by omega))
    have h2 := h (t + 1) le_rfl
    rw [← Nat.add_assoc] at h2 ⊢
    rw [q8 a h2]
    omega

/-- If column `0` is nonzero, the block ending at `k` is preceded by a nonzero column. -/
theorem q11 (a : Fin n → Bool) (h0 : aN a 0 = true) :
    ∀ k, q5 a k ≤ k ∧ aN a (k - q5 a k) = true := by
  intro k
  induction k with
  | zero => simp [q5, h0]
  | succ k ih =>
    by_cases hk : aN a (k + 1) = true
    · rw [q6 a hk]; simpa using hk
    · rw [q8 a (by simpa using hk)]
      refine ⟨by omega, ?_⟩
      have : k + 1 - (q5 a k + 1) = k - q5 a k := by omega
      rw [this]; exact ih.2

/-- Walks either follow the superdiagonal or pass the last vertex. -/
theorem q12 (a : Fin n → Bool) (i : Fin n) :
    ∀ m (j : Fin n), 0 < (companion n a ^ m) i j →
      j.val = i.val + m ∨ n - i.val + q5 a j.val ≤ m := by
  intro m
  induction m with
  | zero =>
    intro j h
    rw [pow_zero, Matrix.one_apply] at h
    split at h
    · left; subst_vars; simp
    · omega
  | succ m ih =>
    intro j h
    obtain ⟨k, hk, hkj⟩ := q1.mp h
    have ih' := ih k hk
    rcases (q3 a k j).mp hkj with h1 | ⟨h1, h2⟩
    · have := q7 a k.val
      rw [h1] at this
      omega
    · have := q6 a (k := j.val) (by rw [q4]; exact h2)
      have := i.isLt
      omega

theorem q13 (a : Fin n → Bool) :
    ∀ d (k : Fin n) (h : k.val + d < n), 0 < (companion n a ^ d) k ⟨k.val + d, h⟩ := by
  intro d
  induction d with
  | zero => intro k h; simp [Matrix.one_apply]
  | succ d ih =>
    intro k h
    refine q1.mpr ⟨⟨k.val + d, by omega⟩, ih k (by omega), ?_⟩
    rw [q3]; left; simp; omega

theorem q14 (a : Fin n → Bool) (l : Fin n) (hl : l.val + 1 = n) (ha : a l = true) :
    ∀ L, 0 < (companion n a ^ L) l l := by
  intro L
  induction L with
  | zero => simp [Matrix.one_apply]
  | succ L ih =>
    exact q1.mpr ⟨l, ih, (q3 a l l).mpr (Or.inr ⟨hl, ha⟩)⟩

/-- The greatest `runEnd` over the columns. -/
def q15 (a : Fin n → Bool) : ℕ := Finset.univ.sup fun j : Fin n => q5 a j.val

theorem q16 (a : Fin n → Bool) :
    IsGreatest {k : ℕ | ∃ s : ℕ, ∀ t < k, ∃ h : s + t < n, a ⟨s + t, h⟩ = false} (q15 a) := by
  constructor
  · rcases isEmpty_or_nonempty (Fin n) with hE | hN
    · have : q15 a = 0 := by simp [q15, Finset.univ_eq_empty]
      rw [this]; exact ⟨0, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
    · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun j : Fin n => q5 a j.val)
      change q15 a = q5 a j.val at hj
      rw [hj]
      refine ⟨j.val + 1 - q5 a j.val, fun t ht => ?_⟩
      obtain ⟨h1, h2⟩ := q9 a j.val (q5 a j.val - 1 - t) (by omega)
      have hR := (q9 a j.val (q5 a j.val - 1) (by omega)).1
      have hlt : j.val + 1 - q5 a j.val + t < n := by have := j.isLt; omega
      refine ⟨hlt, ?_⟩
      have heq : j.val - (q5 a j.val - 1 - t) = j.val + 1 - q5 a j.val + t := by omega
      rw [heq] at h2
      have := q4 a ⟨_, hlt⟩; simp only at this; rw [← this]; exact h2
  · rintro k ⟨s, hs⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Nat.zero_le _
    · have hge := q10 a s (k - 1) (fun t' ht' => by
        obtain ⟨h, h'⟩ := hs t' (by omega)
        have := q4 a ⟨s + t', h⟩
        simp only at this
        rw [this]; exact h')
      obtain ⟨hlt, -⟩ := hs (k - 1) (by omega)
      have hle : q5 a (s + (k - 1)) ≤ q15 a :=
        Finset.le_sup (f := fun j : Fin n => q5 a j.val) (Finset.mem_univ ⟨s + (k - 1), hlt⟩)
      omega

theorem q17 (a : Fin n → Bool) : maxZeroRun n a = q15 a :=
  (q16 a).csSup_eq

theorem q18 (a : Fin n → Bool) (hn : 0 < n) (h0 : aN a 0 = true) (hl : aN a (n - 1) = true) :
    HasExponent (companion n a) (n + maxZeroRun n a) := by
  rw [q17]
  set r := q15 a
  let last : Fin n := ⟨n - 1, by omega⟩
  have hlast : a last = true := by rw [← q4 a last]; exact hl
  constructor
  · refine ⟨by omega, fun i j => ?_⟩
    have hjr : q5 a j.val ≤ r :=
      Finset.le_sup (f := fun j : Fin n => q5 a j.val) (Finset.mem_univ j)
    obtain ⟨hs1, hs2⟩ := q11 a h0 j.val
    let ks : Fin n := ⟨j.val - q5 a j.val, by have := j.isLt; omega⟩
    have p1 : 0 < (companion n a ^ (n - 1 - i.val)) i last := by
      have := q13 a (n - 1 - i.val) i (by have := i.isLt; omega)
      convert this using 2; ext; simp [last]; have := i.isLt; omega
    have p2 := q14 a last (by simp [last]; omega) hlast (r - q5 a j.val + i.val)
    have p3 : 0 < (companion n a ^ 1) last ks := by
      rw [pow_one, q3]; right
      refine ⟨by simp [last]; omega, ?_⟩
      rw [← q4 a ks]; exact hs2
    have p4 : 0 < (companion n a ^ (q5 a j.val)) ks j := by
      have := q13 a (q5 a j.val) ks (by simp [ks]; have := j.isLt; omega)
      convert this using 2; ext; simp [ks]; omega
    have htot : n + r = (n - 1 - i.val) + (r - q5 a j.val + i.val) + 1 + q5 a j.val := by
      have := i.isLt; omega
    rw [htot]
    exact q2 (q2 (q2 p1 p2) p3) p4
  · rintro m ⟨hm, hall⟩
    let z : Fin n := ⟨0, hn⟩
    have hz := q12 a z m z (hall z z)
    simp only [z] at hz
    have hn_le : n ≤ m := by omega
    rcases Nat.eq_zero_or_pos r with hr | hr
    · omega
    · have hN : (Finset.univ : Finset (Fin n)).Nonempty := ⟨z, Finset.mem_univ _⟩
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ hN
        (fun j : Fin n => q5 a j.val)
      change r = q5 a j.val at hj
      have hw := q12 a z m j (hall z j)
      simp only [z] at hw
      have := j.isLt
      omega

theorem q19 (a : Fin n → Bool) (hp : IsPrimitive (companion n a)) (hn : 0 < n) :
    aN a 0 = true := by
  by_contra h
  have h' : a ⟨0, hn⟩ = false := by
    have := q4 a ⟨0, hn⟩; simp only at this; rw [← this]; simpa using h
  obtain ⟨m, hm, hall⟩ := hp
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨k, -, hk⟩ := q1.mp (hall ⟨0, hn⟩ ⟨0, hn⟩)
  rcases (q3 a k ⟨0, hn⟩).mp hk with h1 | ⟨-, h2⟩
  · simp at h1
  · rw [h'] at h2; exact Bool.false_ne_true h2

theorem q20 (a : Fin n → Bool) (ht : 0 < (companion n a).trace) :
    0 < n ∧ aN a (n - 1) = true := by
  unfold Matrix.trace at ht
  obtain ⟨i, -, hi⟩ := Finset.sum_pos_iff.mp ht
  rw [Matrix.diag_apply, q3] at hi
  rcases hi with h1 | ⟨h1, h2⟩
  · omega
  · refine ⟨by omega, ?_⟩
    have : n - 1 = i.val := by omega
    rw [this, q4]; exact h2

theorem q21 (N : ℕ) (hN : 2 ≤ N) : Set.Icc N (2 * (N - 1)) ⊆ exponentSet N := by
  intro t ht
  obtain ⟨ht1, ht2⟩ := Set.mem_Icc.mp ht
  generalize N = n at *
  set k := t - n with hk
  let a : Fin n → Bool := fun j => decide (j.val = 0 ∨ k < j.val)
  have h0 : aN a 0 = true := by simp [aN, a, show 0 < n by omega]
  have hl : aN a (n - 1) = true := by simp [aN, a, show n - 1 < n by omega]; omega
  have hmz : maxZeroRun n a = k := by
    refine IsGreatest.csSup_eq ⟨⟨1, fun t' ht' => ⟨by omega, ?_⟩⟩, ?_⟩
    · simp [a]; omega
    · rintro k' ⟨s, hs⟩
      by_contra hlt
      push_neg at hlt
      obtain ⟨_, h1⟩ := hs 0 (by omega)
      obtain ⟨_, h2⟩ := hs (k' - 1) (by omega)
      simp [a] at h1 h2
      omega
  have hexp := q18 a (by omega) h0 hl
  rw [hmz] at hexp
  have htk : t = n + k := by omega
  rw [htk]
  exact ⟨a, ⟨n + k, hexp.1.1, hexp.1.2⟩, hexp⟩

theorem q22 :
    (∀ (n : ℕ) (a : Fin n → Bool), IsPrimitive (companion n a) →
      0 < (companion n a).trace → HasExponent (companion n a) (n + maxZeroRun n a)) ∧
    (∀ n : ℕ, 2 ≤ n → Set.Icc n (2 * (n - 1)) ⊆ exponentSet n) := by
  refine ⟨fun n a hp ht => ?_, q21⟩
  obtain ⟨hn, hl⟩ := q20 a ht
  exact q18 a hn (q19 a hp hn) hl

end

end OMA.P_arxiv_1903_09963

open OMA.P_arxiv_1903_09963 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1903_09963.main := q22
