import OMAStatements.S_oeis_a228469

/-! Proof. For a nonempty alternating word let (d,h) be the pair (least denominator, least
numerator above it). The one-letter words 0 and 1 have (2,3) and (3,5); prepending 0 to a word
with pair (d,h) gives (d+h, 2d+h), prepending 1 gives (d+h, d+2h). `valid` shows these pairs
realize the words, `minpair` shows every realizing pair (x,y) has y at least the denominator
(by stripping the first step), and `eqseq` identifies the denominators for words starting with 0
with the recurrence of A228469 (the two-step map has trace 6 and determinant -1). This follows
the merged proof of the sibling A228471. -/

namespace OMA.S_oeis_a228469

private theorem k1 (x y : ℕ) (h : x % y = 0) : trace x y = [] := by
  rw [trace.eq_def]
  simp [h]

private theorem k2 {x y : ℕ} (hy : 0 < y) (hr : x % y ≠ 0) :
    trace x y = decide (y - x % y < x % y) :: trace y (min (x % y) (y-x%y)) := by
  rw [trace.eq_def]
  simp [hy.ne', hr]

private theorem k3 {x z y : ℕ} (h : x % y = z % y) : trace x y = trace z y := by
  rw [trace.eq_def x y, trace.eq_def z y, h]

private theorem k4 (s : Bool) (n : ℕ) : word s n ≠ [] := by
  cases n <;> simp [word]

private def k5 (s : Bool) (p : ℕ × ℕ) : ℕ × ℕ :=
  if s then (p.1+p.2, p.1+2*p.2) else (p.1+p.2, 2*p.1+p.2)

private def pair (s : Bool) : ℕ → ℕ × ℕ
  | 0 => if s then (3,5) else (2,3)
  | n+1 => k5 s (pair (!s) n)

private theorem k6 (s : Bool) (n : ℕ) :
    0 < (pair s n).1 ∧ (pair s n).1 < (pair s n).2 ∧
      trace (pair s n).2 (pair s n).1 = word s n := by
  induction n generalizing s with
  | zero =>
    cases s <;> refine ⟨by decide, by decide, ?_⟩
    · change trace 3 2 = [false]
      rw [k2 (by decide) (by decide)]
      change false :: trace 2 1 = [false]
      rw [k1 2 1 (by decide)]
    · change trace 5 3 = [true]
      rw [k2 (by decide) (by decide)]
      change true :: trace 3 1 = [true]
      rw [k1 3 1 (by decide)]
  | succ n ih =>
    obtain ⟨hd, hh, ht⟩ := ih (!s)
    generalize hp : pair (!s) n = p at *
    obtain ⟨d,h⟩ := p
    dsimp at hd hh ht
    have hshift : trace (d+h) d = word (!s) n := by
      apply Eq.trans _ ht
      apply k3
      simp
    simp only [pair, hp, word]
    cases s
    · simp only [k5, Bool.false_eq_true, if_false, Bool.not_false] at *
      have hm : (2*d+h) % (d+h) = d := by
        rw [show 2*d+h = (d+h)+d by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hdiff : d+h-d=h := by omega
      refine ⟨by omega, by omega, ?_⟩
      rw [k2 (by omega) (by omega), hm, hdiff, min_eq_left hh.le, hshift]
      simp [hh.le.not_gt]
    · simp only [k5, if_true, Bool.not_true] at *
      have hm : (d+2*h) % (d+h) = h := by
        rw [show d+2*h = (d+h)+h by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hdiff : d+h-h=d := by omega
      refine ⟨by omega, by omega, ?_⟩
      rw [k2 (by omega) (by omega), hm, hdiff, min_eq_right hh.le, hshift]
      simp [hh]

private theorem k7 (s : Bool) (n x y : ℕ) (hy : 0 < y)
    (hw : trace x y = word s n) :
    (pair s n).1 ≤ y ∧ (y < x → (pair s n).2 ≤ x) := by
  induction n generalizing s x y with
  | zero =>
    have hr : x % y ≠ 0 := by
      intro h
      exact k4 s 0 ((k1 x y h).symm.trans hw |>.symm)
    have hsmall := Nat.mod_lt x hy
    rw [k2 hy hr, word, List.cons.injEq] at hw
    obtain ⟨hb, _⟩ := hw
    have hx (h : y < x) : y + x % y ≤ x := by
      have hle := Nat.mod_le (x-y) y
      rw [← Nat.mod_eq_sub_mod h.le] at hle
      omega
    cases s <;> simp [pair] at * <;> omega
  | succ n ih =>
    have hr : x % y ≠ 0 := by
      intro h
      exact k4 s (n+1) ((k1 x y h).symm.trans hw |>.symm)
    have hsmall := Nat.mod_lt x hy
    rw [k2 hy hr, word, List.cons.injEq] at hw
    obtain ⟨hb, ht⟩ := hw
    let m := min (x%y) (y-x%y)
    have hm : 0 < m := lt_min (by omega) (by omega)
    have hm2 : 2*m ≤ y := by
      omega
    have hlt : 2*m < y := by
      by_contra! he
      have heq : y = m+m := by omega
      have hz : y % m = 0 := by rw [heq]; simp
      exact k4 (!s) n (ht.symm.trans (k1 y m hz))
    have hsub : (y-m) % m = y % m := by
      apply Eq.symm
      exact Nat.mod_eq_sub_mod (by omega)
    have ht' : trace (y-m) m = word (!s) n := (k3 hsub).trans ht
    obtain ⟨hd,hh⟩ := ih (!s) (y-m) m hm ht'
    specialize hh (by omega)
    have hx (h : y < x) : y + x % y ≤ x := by
      have hle := Nat.mod_le (x-y) y
      rw [← Nat.mod_eq_sub_mod h.le] at hle
      omega
    simp only [pair]
    cases s
    · simp only [k5, Bool.false_eq_true, if_false]
      constructor <;> omega
    · simp only [k5, if_true]
      have hlarge : y-x%y < x%y := by simpa using hb
      constructor <;> omega

private theorem k8 (s : Bool) (n : ℕ) :
    pair s (n+4) =
    (6*(pair s (n+2)).1+(pair s n).1, 6*(pair s (n+2)).2+(pair s n).2) := by
  cases s <;> simp [pair, k5] <;> constructor <;> ring

private theorem k9 (n : ℕ) : (pair false n).1 = a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => decide
    | n+4 =>
      rw [k8, a, ih n (by omega), ih (n+2) (by omega)]

theorem k10 : ∀ n : ℕ, IsLeast (denominators (word false n)) (a n) := by
  intro n
  rw [← k9 n]
  obtain ⟨hd,hh,ht⟩ := k6 false n
  refine ⟨⟨hd, _, by omega, ht⟩, ?_⟩
  rintro y ⟨hy,x,_,hw⟩
  exact (k7 false n x y hy hw).1

end OMA.S_oeis_a228469

open OMA.S_oeis_a228469 in
theorem OMA.solution : type_of% @OMA.S_oeis_a228469.main := k10
