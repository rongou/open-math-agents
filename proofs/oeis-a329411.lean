import OMAStatements.S_oeis_a329411
import Mathlib

open OMA.S_oeis_a329411

def w : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.find (Nat.exists_infinite_primes (2 * w n + 1)) - w n

lemma hw (n : ℕ) : w n < w (n + 1) ∧ (w n + w (n + 1)).Prime := by
  have := Nat.find_spec (Nat.exists_infinite_primes (2 * w n + 1))
  simp only [w]
  exact ⟨by omega, by rw [Nat.add_sub_cancel' (by omega)]; exact this.2⟩

lemma wv : PositiveValid w := by
  have m := strictMono_nat_of_lt_succ fun n => (hw n).1
  refine ⟨⟨m.injective, fun n => ?_⟩, fun n => m.monotone n.zero_le⟩
  have := (hw n).2.eq_two_or_odd; have := (hw (n + 1)).2.eq_two_or_odd
  have := (hw n).1; have := (hw (n + 1)).1; have := m.monotone n.zero_le
  simp [primeCount, (hw n).2, (hw (n + 1)).2]
  exact fun h => by have := h.eq_two_or_odd; simp [w] at *; omega

open Classical in
noncomputable def b (n : ℕ) : ℕ :=
  if h : ∃ v f, PositiveValid f ∧ (∀ j < n, f j = b j) ∧ f n = v then Nat.find h else 0

open Classical in
lemma bmin (n : ℕ) (f : ℕ → ℕ) (hf : PositiveValid f) (h : ∀ j < n, f j = b j) : b n ≤ f n := by
  rw [b, dif_pos ⟨_, f, hf, h, rfl⟩]; exact Nat.find_min' _ ⟨f, hf, h, rfl⟩

open Classical in
lemma L (n : ℕ) : ∃ f, PositiveValid f ∧ ∀ j < n, f j = b j := by
  induction n with
  | zero => exact ⟨w, wv, by simp⟩
  | succ n ih =>
    obtain ⟨f, hf, hfa⟩ := ih
    have h : ∃ v f, PositiveValid f ∧ (∀ j < n, f j = b j) ∧ f n = v := ⟨_, f, hf, hfa, rfl⟩
    obtain ⟨g, hg, hga, hgn⟩ := Nat.find_spec h
    refine ⟨g, hg, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact hga j hj
    · rw [b, dif_pos h, hgn]

theorem OMA.solution : type_of% @OMA.S_oeis_a329411.main := by
  have pos (n) : 0 < b n := by obtain ⟨f, hf, h⟩ := L (n + 1); rw [← h n (by omega)]; exact hf.2 n
  have inj : b.Injective := fun i j e => by
    obtain ⟨f, hf, h⟩ := L (i + j + 1); exact hf.1.1 (by rw [h i (by omega), h j (by omega), e])
  have V : PositiveValid b := ⟨⟨inj, fun n => by
    obtain ⟨f, hf, h⟩ := L (n + 3)
    rw [← h n (by omega), ← h (n + 1) (by omega), ← h (n + 2) (by omega)]; exact hf.1.2 n⟩, pos⟩
  have hL : LexLeast PositiveValid b := ⟨V, fun c hc hne => by
    have h := Function.ne_iff.1 hne
    refine ⟨_, fun j hj => (not_not.1 (Nat.find_min h hj)).symm,
      (bmin _ c hc fun j hj => not_not.1 (Nat.find_min h hj)).lt_of_ne (Nat.find_spec h).symm⟩⟩
  have h0 : b 0 = 1 := by have := bmin 0 w wv (by simp); have := pos 0; simp [w] at *; omega
  have h1 : b 1 = 2 := by
    have := bmin 1 w wv (by simp [h0, w])
    have : Nat.find (Nat.exists_infinite_primes 3) = 3 :=
      (Nat.find_eq_iff _).2 ⟨⟨le_rfl, Nat.prime_three⟩, fun n h h' => by omega⟩
    have := pos 1; have := inj.ne (show 1 ≠ 0 by omega); simp [w] at *; omega
  refine ⟨b, hL, ⟨fun i j h => ?_, fun n => ?_⟩, fun c hc hne => ?_⟩
  · rcases i with _ | i <;> rcases j with _ | j <;> simp_all [prependZero, (pos _).ne', (pos _).ne, inj.eq_iff]
  · rcases n with _ | n
    · simp [prependZero, h0, h1, primeCount]; norm_num
    · exact V.1.2 n
  by_cases z : c 0 = 0
  · obtain ⟨i, hi, hl⟩ := hL.2 (c ∘ (· + 1)) ⟨⟨hc.1.comp (add_left_injective 1), fun n => hc.2 (n + 1)⟩,
      fun n => Nat.pos_of_ne_zero (by simpa [z] using hc.1.ne n.succ_ne_zero)⟩
      fun e => hne (funext fun n => by rcases n with _ | n; exact z; exact congrFun e n)
    exact ⟨i + 1, fun j hj => by rcases j with _ | j; exact z.symm; exact hi j (by omega), hl⟩
  · exact ⟨0, by simp, Nat.pos_of_ne_zero z⟩
