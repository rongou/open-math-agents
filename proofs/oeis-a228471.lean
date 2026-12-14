import OMAStatements.S_oeis_a228471

namespace OMA.S_oeis_a228471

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

private theorem k9 (s : Bool) (n : ℕ) :
    (pair s n).1 = den s n ∧ (pair s n).2 = num s n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => cases s <;> decide
    | n+4 =>
      obtain ⟨hd,hh⟩ := ih n (by omega)
      obtain ⟨hd',hh'⟩ := ih (n+2) (by omega)
      rw [k8]
      simp only [hd,hh,hd',hh']
      cases s <;> simp [den,num,seq]

theorem k10 : Statement := by
  refine ⟨?_, ?_, ?_⟩
  · intro s n
    obtain ⟨hden,hnum⟩ := k9 s n
    rw [← hden, ← hnum]
    obtain ⟨hd,hh,ht⟩ := k6 s n
    refine ⟨⟨⟨hd, _, by omega, ht⟩, ?_⟩, ⟨⟨hh,ht⟩,?_⟩⟩
    · rintro y ⟨hy,x,_,hw⟩
      exact (k7 s n x y hy hw).1
    · rintro x ⟨hx,hw⟩
      exact (k7 s n x _ hd hw).2 hx
  · refine ⟨⟨by decide, 1, by decide, k1 1 1 (by decide)⟩, ?_⟩
    intro y hy
    exact hy.1
  · intro h
    have hw := h.2 (show 3 ∈ denominators [true] from
      ⟨by decide,5,by decide,(k6 true 0).2.2⟩)
    exact (by decide : ¬ den true 1 ≤ 3) hw


end OMA.S_oeis_a228471

open OMA.S_oeis_a228471 in
theorem OMA.solution : type_of% @OMA.S_oeis_a228471.main := k10
