import OMAReductions.R_arxiv_2606_30287_R2

/-!
Reduction of the two-element critical subset step of Milojević and Sudakov's
weighted Bernoulli conjecture.

Write `S = {a, b}` with `w b ≤ w a` and `s = w a + w b`. The file proves the step in
three cases and leaves two.

* `peel_units`: counting bounds. Fix a unit `c > 0` and an integer `r` with
  `w a < r c`. A coordinate outside `S` counts one unit when its weight is in
  `[c, 2c)` and two units when it is at least `2c`; `r` selected units beat `w a`.
  Do the same for `w b` and for `s`, each with its own unit. With `n` coordinates
  outside `S` the probability of the event is then at least

    `s^2 (1 - (1-s)^n) + s (1-s) (F ka la ra + F kb lb rb) + (1-s)^2 F ks ls rs`,

  where `k`, `l` count the coordinates of the two kinds and `F k l r` is the
  probability that `k` units and `l` pairs, each selected with probability `s`, give
  at least `r` units. The step holds when this is at least `s` for some choice of
  units. The function `F` enters through its recursion. For seven equal weights the
  bound is the exact probability.
* `peel`, used when no coordinate is heavier than `w a`: the coordinates outside `S`
  heavier than `w b` weigh more than `s + w a` in total, and this stays true without
  one of them or the other coordinates outside `S` weigh more than `2 * w b`. The
  merged reduction has the bound `2 s` for this total (the partner bound at `a`).
* `peel_heavy`: some coordinate `c` outside `S` is heavier than `w a`, and
  `(1-s) * ((1-s)^ka + 2 * (1-s)^kb) + s * (1-s)^n ≤ (1-s) * (2-s)`, where `ka` and
  `kb` count the coordinates outside `S` heavier than `w a` and than `w b`. With
  `ka ≥ 1` this holds as soon as `kb ≥ 3`.

What remains, in both steps with every counting bound of `peel_units` below `s`:

* `H1`: no coordinate is heavier than `w a`, so `S` contains a heaviest coordinate,
  and the case `peel` is excluded.
* `H2`: some coordinate is heavier than `w a` and the inequality of `peel_heavy` fails
  (then at most two coordinates outside `S` are heavier than `w b`).

The proofs condition on the two coordinates of `S` (`pair_split`) and bound the
four tails of the weight selected outside `S` with `tail_bounds`. Its first three
parts are an induction over the coordinates in the style of the partner lemma of the
merged reduction: coordinates marked `β` exceed both thresholds, coordinates marked
`γ` carry more weight than the two thresholds together, and each `γ` coordinate is
given to one of the two tails. Its last part counts units.
-/

namespace OMA.R_arxiv_2606_30287_R2_H1_R1

open Finset

def H1 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b : Fin m), a ≠ b → S = {a, b} →
    w b ≤ w a → 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 → let s := ∑ i ∈ S, w i
      1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
      (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
      (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
      (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
      (∀ i, w i ≤ w a) →
      ((∑ i, if i ∉ S ∧ w b < w i then w i else 0) ≤ s + w a ∨
        ((∑ i, if i ∉ S ∧ w i ≤ w b then w i else 0) ≤ 2 * w b ∧
          ∀ e, e ∉ S → w b < w e →
            (∑ i, if i ∉ S ∧ w b < w i then w i else 0) - w e ≤ s + w a)) →
      (∀ (F : ℕ → ℕ → ℕ → ℝ) (ca cb cs : ℝ) (ra rb rs : ℕ),
        (∀ k l, F k l 0 = 1) → (∀ r, F 0 0 (r+1) = 0) →
        (∀ k l r, F (k+1) l (r+1) = (1-s)*F k l (r+1) + s*F k l r) →
        (∀ k l r, F k (l+1) (r+1) = (1-s)*F k l (r+1) + s*F k l (r-1)) →
        0 < ca → 0 < cb → 0 < cs → w a < ra*ca → w b < rb*cb → s < rs*cs →
        s^2*(1-(1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ)) +
          s*(1-s)*(F (∑ i, if i ∉ S ∧ ca ≤ w i ∧ w i < 2*ca then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*ca ≤ w i then 1 else 0) ra +
            F (∑ i, if i ∉ S ∧ cb ≤ w i ∧ w i < 2*cb then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*cb ≤ w i then 1 else 0) rb) +
          (1-s)^2*F (∑ i, if i ∉ S ∧ cs ≤ w i ∧ w i < 2*cs then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*cs ≤ w i then 1 else 0) rs < s) →
      s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
        (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

def H2 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b : Fin m), a ≠ b → S = {a, b} →
    w b ≤ w a → 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 → let s := ∑ i ∈ S, w i
      1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
      (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
      (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
      (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
      (∃ i, w a < w i) →
      (1-s) * (2-s) < (1-s) * ((1-s)^(∑ i, if i ∉ S ∧ w a < w i then 1 else 0 : ℕ) +
          2 * (1-s)^(∑ i, if i ∉ S ∧ w b < w i then 1 else 0 : ℕ)) +
        s * (1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ) →
      (∀ (F : ℕ → ℕ → ℕ → ℝ) (ca cb cs : ℝ) (ra rb rs : ℕ),
        (∀ k l, F k l 0 = 1) → (∀ r, F 0 0 (r+1) = 0) →
        (∀ k l r, F (k+1) l (r+1) = (1-s)*F k l (r+1) + s*F k l r) →
        (∀ k l r, F k (l+1) (r+1) = (1-s)*F k l (r+1) + s*F k l (r-1)) →
        0 < ca → 0 < cb → 0 < cs → w a < ra*ca → w b < rb*cb → s < rs*cs →
        s^2*(1-(1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ)) +
          s*(1-s)*(F (∑ i, if i ∉ S ∧ ca ≤ w i ∧ w i < 2*ca then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*ca ≤ w i then 1 else 0) ra +
            F (∑ i, if i ∉ S ∧ cb ≤ w i ∧ w i < 2*cb then 1 else 0)
              (∑ i, if i ∉ S ∧ 2*cb ≤ w i then 1 else 0) rb) +
          (1-s)^2*F (∑ i, if i ∉ S ∧ cs ≤ w i ∧ w i < 2*cs then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*cs ≤ w i then 1 else 0) rs < s) →
      s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
        (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

/-- Integrate out one coordinate `c` against a function that does not depend on it. -/
theorem integrate_coord {m : ℕ} (s : ℝ) (c : Fin m)
    (G : (Fin m → Bool) → ℝ)
    (hG : ∀ (x : Fin m → Bool) (v : Bool), G (Function.update x c v) = G x) :
    (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * ((if x c then 1 else 0) * G x)) =
        s * ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * G x ∧
    (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * ((if x c then 0 else 1) * G x)) =
        (1-s) * ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * G x := by
  have hσ : Function.Involutive
      (fun x : Fin m → Bool => Function.update x c (!(x c))) := by
    intro x
    funext i
    by_cases h : i = c <;> simp [h]
  have wt : ∀ x : Fin m → Bool, x c = true →
      s * (∏ i, if Function.update x c (!(x c)) i then s else 1-s) =
        (1-s) * ∏ i, if x i then s else 1-s := by
    intro x hx
    have e1 : (∏ i, if Function.update x c (!(x c)) i then s else 1-s) =
        (if Function.update x c (!(x c)) c then s else 1-s) *
          ∏ i ∈ Finset.univ.erase c, if Function.update x c (!(x c)) i then s else 1-s :=
      (Finset.mul_prod_erase Finset.univ
        (fun i => if Function.update x c (!(x c)) i then s else 1-s) (Finset.mem_univ c)).symm
    have e2 : (∏ i, if x i then s else 1-s) =
        (if x c then s else 1-s) * ∏ i ∈ Finset.univ.erase c, if x i then s else 1-s :=
      (Finset.mul_prod_erase Finset.univ
        (fun i => if x i then s else 1-s) (Finset.mem_univ c)).symm
    have h2 : (∏ i ∈ Finset.univ.erase c, if Function.update x c (!(x c)) i then s else 1-s) =
        ∏ i ∈ Finset.univ.erase c, if x i then s else 1-s := by
      apply Finset.prod_congr rfl
      intro i hi
      have hne : i ≠ c := Finset.ne_of_mem_erase hi
      rw [Function.update_apply, if_neg hne]
    have f1 : (if Function.update x c (!(x c)) c then s else 1-s) = 1-s := by
      simp [hx]
    have f2 : (if x c then s else 1-s) = s := by
      simp [hx]
    rw [e1, e2, h2, f1, f2]
    ring
  have hB : (∑ x : Fin m → Bool,
        s * ((∏ i, if x i then s else 1-s) * ((if x c then 0 else 1) * G x))) =
      ∑ x : Fin m → Bool,
        (1-s) * ((∏ i, if x i then s else 1-s) * ((if x c then 1 else 0) * G x)) := by
    symm
    apply Fintype.sum_bijective (fun x : Fin m → Bool => Function.update x c (!(x c)))
      hσ.bijective
    intro x
    have hGx : G (Function.update x c (!(x c))) = G x := hG x _
    by_cases hx : x c = true
    · have h1 : Function.update x c (!(x c)) c = false := by simp [hx]
      have e := wt x hx
      show (1-s) * ((∏ i, if x i then s else 1-s) * ((if x c then 1 else 0) * G x)) =
        s * ((∏ i, if Function.update x c (!(x c)) i then s else 1-s) *
          ((if Function.update x c (!(x c)) c then 0 else 1) *
            G (Function.update x c (!(x c)))))
      rw [hGx, h1, if_pos hx, if_neg Bool.false_ne_true]
      linear_combination (-(G x)) * e
    · have hx0 : x c = false := by simpa using hx
      have h1 : Function.update x c (!(x c)) c = true := by simp [hx0]
      show (1-s) * ((∏ i, if x i then s else 1-s) * ((if x c then 1 else 0) * G x)) =
        s * ((∏ i, if Function.update x c (!(x c)) i then s else 1-s) *
          ((if Function.update x c (!(x c)) c then 0 else 1) *
            G (Function.update x c (!(x c)))))
      rw [h1, if_neg hx, if_pos rfl]
      ring
  have hsum : (∑ x : Fin m → Bool,
        (∏ i, if x i then s else 1-s) * ((if x c then 1 else 0) * G x)) +
      (∑ x : Fin m → Bool,
        (∏ i, if x i then s else 1-s) * ((if x c then 0 else 1) * G x)) =
      ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * G x := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x c = true
    · rw [if_pos hx, if_pos hx]
      ring
    · rw [if_neg hx, if_neg hx]
      ring
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hB
  constructor
  · linear_combination s * hsum - hB
  · linear_combination (1-s) * hsum + hB

/-- Conditioning on the two coordinates of `S = {a, b}`. -/
theorem pair_split (m : ℕ) (w : Fin m → ℝ) (s : ℝ) (S : Finset (Fin m)) (a b : Fin m)
    (hab : a ≠ b) (hS : S = {a, b}) :
    (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) =
    s^2 * (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
        (if 0 < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) +
      s*(1-s) * ((∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if w a < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) +
        (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if w b < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0))) +
      (1-s)^2 * (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
        (if (∑ i ∈ S, w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) := by
  have haS : a ∈ S := by rw [hS]; simp
  have hbS : b ∈ S := by rw [hS]; simp
  have inv : ∀ c : Fin m, c ∈ S → ∀ (x : Fin m → Bool) (v : Bool),
      (∑ i ∈ Sᶜ, if Function.update x c v i then w i else 0) =
        ∑ i ∈ Sᶜ, if x i then w i else 0 := by
    intro c hc x v
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ c := by
      intro h
      rw [h] at hi
      exact (Finset.mem_compl.mp hi) hc
    rw [Function.update_apply, if_neg hne]
  have two : ∀ t : ℝ,
      (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * ((if x a then 1 else 0) *
        ((if x b then 1 else 0) * (if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)))) =
        s * (s * ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) ∧
      (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * ((if x a then 1 else 0) *
        ((if x b then 0 else 1) * (if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)))) =
        s * ((1-s) * ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) ∧
      (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * ((if x a then 0 else 1) *
        ((if x b then 1 else 0) * (if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)))) =
        (1-s) * (s * ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) ∧
      (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * ((if x a then 0 else 1) *
        ((if x b then 0 else 1) * (if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)))) =
        (1-s) * ((1-s) * ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) := by
    intro t
    have hb := integrate_coord s b
      (fun x => if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)
      (fun x v => by
        show (if t < ∑ i ∈ Sᶜ, if Function.update x b v i then w i else 0 then (1:ℝ) else 0) =
          if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0
        rw [inv b hbS x v])
    have ha1 := integrate_coord s a
      (fun x => (if x b then 1 else 0) *
        (if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0))
      (fun x v => by
        show (if Function.update x a v b then (1:ℝ) else 0) *
            (if t < ∑ i ∈ Sᶜ, if Function.update x a v i then w i else 0 then 1 else 0) =
          (if x b then 1 else 0) * (if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)
        rw [inv a haS x v, Function.update_apply, if_neg (Ne.symm hab)])
    have ha0 := integrate_coord s a
      (fun x => (if x b then 0 else 1) *
        (if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0))
      (fun x v => by
        show (if Function.update x a v b then (0:ℝ) else 1) *
            (if t < ∑ i ∈ Sᶜ, if Function.update x a v i then w i else 0 then 1 else 0) =
          (if x b then 0 else 1) * (if t < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)
        rw [inv a haS x v, Function.update_apply, if_neg (Ne.symm hab)])
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ha1.1, hb.1]
    · rw [ha0.1, hb.2]
    · rw [ha1.2, hb.1]
    · rw [ha0.2, hb.2]
  have cell : ∀ x : Fin m → Bool,
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0
        then (1:ℝ) else 0) =
      (if x a then 1 else 0) * ((if x b then 1 else 0) *
        (if 0 < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) +
      (if x a then 1 else 0) * ((if x b then 0 else 1) *
        (if w b < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) +
      (if x a then 0 else 1) * ((if x b then 1 else 0) *
        (if w a < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) +
      (if x a then 0 else 1) * ((if x b then 0 else 1) *
        (if (∑ i ∈ S, w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)) := by
    intro x
    have hL : (∑ i ∈ S, if x i then 0 else w i) =
        (if x a then 0 else w a) + (if x b then 0 else w b) := by
      rw [hS, Finset.sum_pair hab]
    have hW : (∑ i ∈ S, w i) = w a + w b := by
      rw [hS, Finset.sum_pair hab]
    rw [hL, hW]
    cases x a <;> cases x b <;> simp
  obtain ⟨c11, -, -, -⟩ := two 0
  obtain ⟨-, c10, -, -⟩ := two (w b)
  obtain ⟨-, -, c01, -⟩ := two (w a)
  obtain ⟨-, -, -, c00⟩ := two (∑ i ∈ S, w i)
  have expand : (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0
        then 1 else 0)) =
      (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * ((if x a then 1 else 0) *
        ((if x b then 1 else 0) * (if 0 < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)))) +
      (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * ((if x a then 1 else 0) *
        ((if x b then 0 else 1) *
          (if w b < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)))) +
      (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * ((if x a then 0 else 1) *
        ((if x b then 1 else 0) *
          (if w a < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)))) +
      (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * ((if x a then 0 else 1) *
        ((if x b then 0 else 1) *
          (if (∑ i ∈ S, w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [cell x]
    ring
  rw [expand, c11, c10, c01, c00]
  ring

/-- Lower bounds for strict tails of a weighted Bernoulli sum with bias `p ∈ [1/4, 1/3]`,
`t = p/(1-p)`. In the first three parts coordinates marked `β` exceed the thresholds and
coordinates marked `γ` together weigh more than the two thresholds. In the last part a
coordinate marked `β` weighs at least `c` and counts one unit, a coordinate marked `γ` weighs
at least `2 c` and counts two; `r` selected units exceed any threshold below `r * c`, and
`F k l r` is the probability that `k` units of the first kind and `l` pairs of the second
kind, each selected with probability `p`, give at least `r` units. -/
theorem tail_bounds {p t : ℝ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/3) (hrel : (1-p)*t = p)
    (m : ℕ) (w : Fin m → ℝ) (hw : ∀ k, 0 ≤ w k) :
    (∀ (γ : Fin m → Bool) (u v : ℝ), u + v < (∑ k, if γ k then w k else 0) →
      t * (1-p)^(∑ k, if γ k then 1 else 0 : ℕ) ≤
        (∑ x : Fin m → Bool, (∏ k, if x k then p else 1-p) *
          (if u < ∑ k, (if x k then w k else 0) then 1 else 0)) +
        t * (∑ x : Fin m → Bool, (∏ k, if x k then p else 1-p) *
          (if v < ∑ k, (if x k then w k else 0) then 1 else 0))) ∧
    (∀ (β γ : Fin m → Bool) (u : ℝ), (∀ k, β k = true → γ k = false) →
      (∀ k, β k = true → u < w k) → u + u < (∑ k, if γ k then w k else 0) →
      1 - (1-p)^(∑ k, if β k then 1 else 0 : ℕ) +
          t * (1-p)^((∑ k, if β k then 1 else 0 : ℕ) + (∑ k, if γ k then 1 else 0 : ℕ)) ≤
        ∑ x : Fin m → Bool, (∏ k, if x k then p else 1-p) *
          (if u < ∑ k, (if x k then w k else 0) then 1 else 0)) ∧
    (∀ (β : Fin m → Bool) (u : ℝ), (∀ k, β k = true → u < w k) →
      1 - (1-p)^(∑ k, if β k then 1 else 0 : ℕ) ≤
        ∑ x : Fin m → Bool, (∏ k, if x k then p else 1-p) *
          (if u < ∑ k, (if x k then w k else 0) then 1 else 0)) ∧
    (∀ (F : ℕ → ℕ → ℕ → ℝ), (∀ k l, F k l 0 = 1) → (∀ r, F 0 0 (r+1) = 0) →
      (∀ k l r, F (k+1) l (r+1) = (1-p)*F k l (r+1) + p*F k l r) →
      (∀ k l r, F k (l+1) (r+1) = (1-p)*F k l (r+1) + p*F k l (r-1)) →
      ∀ (β γ : Fin m → Bool) (c : ℝ) (r : ℕ) (u : ℝ), 0 < c →
        (∀ k, γ k = true → β k = false) → (∀ k, β k = true → c ≤ w k) →
        (∀ k, γ k = true → 2*c ≤ w k) → u < r * c →
        F (∑ k, if β k then 1 else 0) (∑ k, if γ k then 1 else 0) r ≤
          ∑ x : Fin m → Bool, (∏ k, if x k then p else 1-p) *
            (if u < ∑ k, (if x k then w k else 0) then 1 else 0)) := by
  classical
  have ht : 1/3 ≤ t := by
    by_contra h
    have h' := not_le.mp h
    nlinarith [mul_pos (show (0:ℝ) < 1-p by linarith) (show (0:ℝ) < 1/3 - t by linarith)]
  have ht' : t ≤ 1/2 := by
    by_contra h
    have h' := not_le.mp h
    nlinarith [mul_pos (show (0:ℝ) < 1-p by linarith) (show (0:ℝ) < t - 1/2 by linarith)]
  let average {m : ℕ} (p : ℝ) (f : (Fin m → Bool) → ℝ) : ℝ :=
    ∑ x, (∏ i, if x i then p else 1-p) * f x

  have split_average {m : ℕ} (p : ℝ) (f : (Fin (m+1) → Bool) → ℝ) :
      average p f = (1-p) * average p (fun x => f (Fin.cons false x)) +
        p * average p (fun x => f (Fin.cons true x)) := by
    unfold average
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fintype.sum_bool, Finset.mul_sum, mul_assoc]
    simp only [Bool.false_eq_true, if_false, if_true]
    exact add_comm _ _

  have average_mono {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
      {f g : (Fin m → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : average p f ≤ average p g :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x)
      (Finset.prod_nonneg (fun i _ => by split <;> linarith))

  have average_const {m : ℕ} (p c : ℝ) :
      average p (fun _ : Fin m → Bool => c) = c := by
    unfold average
    rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then p else 1-p)]
    simp

  let load {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Bool) := ∑ i, if x i then w i else 0

  let tailAt {m : ℕ} (p : ℝ) (w : Fin m → ℝ) (u : ℝ) :=
    average p (fun x => if u < load w x then 1 else 0)

  have tailAt_split {m : ℕ} (p : ℝ) (w : Fin (m+1) → ℝ) (u : ℝ) :
      tailAt p w u = (1-p)*tailAt p (fun i => w i.succ) u +
        p*tailAt p (fun i => w i.succ) (u-w 0) := by
    unfold tailAt
    rw [split_average]
    have eq (x : Fin m → Bool) : u < w 0 + load (fun i => w i.succ) x ↔
        u-w 0 < load (fun i => w i.succ) x := by constructor <;> intro h <;> linarith
    simp only [load] at eq ⊢
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, if_false,
      if_true, zero_add, eq]

  have tailAt_nonneg {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 ≤ p)
      (hp' : p ≤ 1) (u : ℝ) : 0 ≤ tailAt p w u := by
    rw [← average_const (m := m) p 0]
    exact average_mono hp hp' fun x => by split <;> norm_num

  have tailAt_antitone {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 ≤ p)
      (hp' : p ≤ 1) : Antitone (tailAt p w) := by
    intro u v huv
    apply average_mono hp hp'
    intro x
    by_cases h : v < load w x
    · simp [h, lt_of_le_of_lt huv h]
    · simp [h]; split <;> norm_num

  have tailAt_full {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
      (p : ℝ) {u : ℝ} (hu : u < 0) : tailAt p w u = 1 := by
    have h (x : Fin m → Bool) : u < load w x :=
      lt_of_lt_of_le hu (Finset.sum_nonneg (fun i _ => by split <;> simp [hw i]))
    simp only [tailAt, h, if_true, average_const]

  let pairCost (t : ℝ) (i j : ℕ) : ℝ :=
    if i = j then 2*t^(i+1) else t^(max i j)

  have pairCost_symm (t : ℝ) (i j : ℕ) : pairCost t i j = pairCost t j i := by
    by_cases h : i=j
    · subst i; rfl
    · simp [pairCost, h, Ne.symm h, max_comm]

  have pairCost_le_left {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (i j : ℕ) :
      pairCost t i j ≤ t^i := by
    by_cases h : i=j
    · simp only [pairCost, if_pos h, pow_succ]
      nlinarith only [mul_nonneg (pow_nonneg ht i) (show 0 ≤ 1-2*t by linarith)]
    · simp only [pairCost, if_neg h]
      exact pow_le_pow_of_le_one ht (by linarith) (le_max_left _ _)

  have pairCost_split {t : ℝ} (ht : 1/3 ≤ t) (i j : ℕ) :
      pairCost t i j ≤ pairCost t (i+1) j + pairCost t i (j+1) := by
    have ht0 : 0 ≤ t := by linarith
    wlog hij : i ≤ j generalizing i j
    · rw [pairCost_symm t i j, pairCost_symm t (i+1) j, pairCost_symm t i (j+1), add_comm]
      exact this j i (by omega)
    rcases eq_or_lt_of_le hij with rfl | hlt
    · simp [pairCost, two_mul]
    · by_cases adj : i+1=j
      · subst j
        simp only [pairCost, Nat.ne_of_lt hlt, if_false, if_true,
          max_eq_right hlt.le, show i ≠ i+1+1 by omega, max_eq_right (show i ≤ i+1+1 by omega)]
        rw [pow_succ t (i+1)]
        nlinarith only [mul_nonneg (pow_nonneg ht0 (i+1)) (show 0 ≤ 3*t-1 by linarith)]
      · have gap : i+1 < j := by omega
        simp only [pairCost, Nat.ne_of_lt hlt, Nat.ne_of_lt gap, show i ≠ j+1 by omega,
          if_false, max_eq_right hlt.le, max_eq_right gap.le, max_eq_right (show i ≤ j+1 by omega)]
        linarith [pow_nonneg ht0 (j+1)]

  let cnt {m : ℕ} (b : Fin m → Bool) : ℕ := ∑ i, if b i then 1 else 0

  have key {p t : ℝ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
      (ht : 1/3 ≤ t) (ht' : t ≤ 1/2) (hrel : (1-p)*t=p)
      (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (β γ : Fin m → Bool)
      (hdisj : ∀ k, β k = true → γ k = false)
      (u v : ℝ) (i j : ℕ)
      (hbig : ∀ k, β k = true → u < w k ∧ v < w k)
      (hs : u+v < ∑ k, if γ k then w k else 0) :
      (t^i+t^j)*(1-(1-p)^(cnt β)) + (1-p)^(cnt β + cnt γ) * pairCost t i j ≤
        t^i*tailAt p w u + t^j*tailAt p w v := by
    have P : 0 ≤ p := by linarith
    have Q : 0 ≤ 1-p := by linarith
    have T : 0 ≤ t := by linarith
    induction m generalizing u v i j with
    | zero =>
      simp only [cnt, Finset.univ_eq_empty, Finset.sum_empty, pow_zero, sub_self, mul_zero,
        zero_add, add_zero, one_mul] at hs ⊢
      by_cases U : u < 0
      · rw [tailAt_full w hw p U, mul_one]
        exact (pairCost_le_left T ht' i j).trans (le_add_of_nonneg_right
          (mul_nonneg (pow_nonneg T _) (tailAt_nonneg w P (by linarith) v)))
      · rw [tailAt_full w hw p (show v < 0 by linarith), mul_one, pairCost_symm t i j]
        exact (pairCost_le_left T ht' j i).trans (le_add_of_nonneg_left
          (mul_nonneg (pow_nonneg T _) (tailAt_nonneg w P (by linarith) u)))
    | succ m ih =>
      let z (k : Fin m) := w k.succ
      let β' (k : Fin m) := β k.succ
      let γ' (k : Fin m) := γ k.succ
      have hz (k) : 0 ≤ z k := hw _
      have hd' : ∀ k, β' k = true → γ' k = false := fun k hk => hdisj k.succ hk
      rw [Fin.sum_univ_succ] at hs
      have hcβ : cnt β = (if β 0 then 1 else 0)+cnt β' := by
        simp only [cnt, Fin.sum_univ_succ, β']
      have hcγ : cnt γ = (if γ 0 then 1 else 0)+cnt γ' := by
        simp only [cnt, Fin.sum_univ_succ, γ']
      rw [hcβ, hcγ, tailAt_split p w u, tailAt_split p w v]
      change _ ≤ t^i*((1-p)*tailAt p z u+p*tailAt p z (u-w 0)) +
        t^j*((1-p)*tailAt p z v+p*tailAt p z (v-w 0))
      have w0 := hw 0
      cases hβ0 : β 0 with
      | true =>
        have hγ0 : γ 0 = false := hdisj 0 hβ0
        obtain ⟨hu0, hv0⟩ := hbig 0 hβ0
        simp only [hγ0, Bool.false_eq_true, if_false, if_true, zero_add] at hs ⊢
        have H := ih z hz β' γ' hd' u v i j (fun k hk => hbig k.succ hk) hs
        rw [tailAt_full z hz p (show u - w 0 < 0 by linarith),
          tailAt_full z hz p (show v - w 0 < 0 by linarith)]
        have C := mul_le_mul_of_nonneg_left H Q
        linear_combination C
      | false =>
        cases hγ0 : γ 0 with
        | true =>
          simp only [hγ0, Bool.false_eq_true, if_false, if_true, zero_add] at hs ⊢
          have A := ih z hz β' γ' hd' (u-w 0) v (i+1) j
            (fun k hk => by
              obtain ⟨h1, h2⟩ := hbig k.succ hk
              exact ⟨by show u - w 0 < w k.succ; linarith, h2⟩)
            (by change _ < ∑ k : Fin m, if γ k.succ then w k.succ else 0; linarith)
          have B := ih z hz β' γ' hd' u (v-w 0) i (j+1)
            (fun k hk => by
              obtain ⟨h1, h2⟩ := hbig k.succ hk
              exact ⟨h1, by show v - w 0 < w k.succ; linarith⟩)
            (by change _ < ∑ k : Fin m, if γ k.succ then w k.succ else 0; linarith)
          have H := mul_le_mul_of_nonneg_left (pairCost_split ht i j)
            (pow_nonneg Q (cnt β' + cnt γ'))
          rw [mul_add] at H
          have C1 := mul_le_mul_of_nonneg_left (add_le_add A B) Q
          have C2 := mul_le_mul_of_nonneg_left H Q
          linear_combination C1 + C2 +
            ((t^i*tailAt p z (u-w 0)+t^j*tailAt p z (v-w 0)) -
              (t^i+t^j)*(1-(1-p)^(cnt β'))) * hrel
        | false =>
          simp only [hγ0, Bool.false_eq_true, if_false, zero_add] at hs ⊢
          have H := ih z hz β' γ' hd' u v i j (fun k hk => hbig k.succ hk) hs
          have A := tailAt_antitone z P (by linarith) (show u-w 0 ≤ u by linarith)
          have B := tailAt_antitone z P (by linarith) (show v-w 0 ≤ v by linarith)
          nlinarith only [H, mul_nonneg (mul_nonneg (pow_nonneg T i) P) (sub_nonneg.mpr A),
            mul_nonneg (mul_nonneg (pow_nonneg T j) P) (sub_nonneg.mpr B)]

  have units {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (F : ℕ → ℕ → ℕ → ℝ)
      (F0 : ∀ k l, F k l 0 = 1) (F1 : ∀ r, F 0 0 (r+1) = 0)
      (F2 : ∀ k l r, F (k+1) l (r+1) = (1-p)*F k l (r+1) + p*F k l r)
      (F3 : ∀ k l r, F k (l+1) (r+1) = (1-p)*F k l (r+1) + p*F k l (r-1))
      (c : ℝ) (hc : 0 < c)
      (m : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (β γ : Fin m → Bool)
      (hd : ∀ k, γ k = true → β k = false)
      (h1 : ∀ k, β k = true → c ≤ w k) (h2 : ∀ k, γ k = true → 2*c ≤ w k)
      (r : ℕ) (u : ℝ) (hu : u < r * c) :
      F (cnt β) (cnt γ) r ≤ tailAt p w u := by
    have Q : 0 ≤ 1-p := by linarith
    induction m generalizing r u with
    | zero =>
      have zb : cnt β = 0 := by simp [cnt]
      have zg : cnt γ = 0 := by simp [cnt]
      rw [zb, zg]
      cases r with
      | zero =>
        have hu0 : u < 0 := by simpa using hu
        rw [F0, tailAt_full w hw p hu0]
      | succ r =>
        rw [F1]
        exact tailAt_nonneg w hp hp' u
    | succ m ih =>
      let z (k : Fin m) := w k.succ
      let β' (k : Fin m) := β k.succ
      let γ' (k : Fin m) := γ k.succ
      have hz (k) : 0 ≤ z k := hw _
      have hd' : ∀ k, γ' k = true → β' k = false := fun k hk => hd k.succ hk
      have h1' : ∀ k, β' k = true → c ≤ z k := fun k hk => h1 k.succ hk
      have h2' : ∀ k, γ' k = true → 2*c ≤ z k := fun k hk => h2 k.succ hk
      have hcβ : cnt β = (if β 0 then 1 else 0)+cnt β' := by
        simp only [cnt, Fin.sum_univ_succ, β']
      have hcγ : cnt γ = (if γ 0 then 1 else 0)+cnt γ' := by
        simp only [cnt, Fin.sum_univ_succ, γ']
      have w0 := hw 0
      rw [hcβ, hcγ, tailAt_split p w u]
      change _ ≤ (1-p)*tailAt p z u + p*tailAt p z (u-w 0)
      cases hγ0 : γ 0 with
      | true =>
        have hβ0 : β 0 = false := hd 0 hγ0
        have hc0 : 2*c ≤ w 0 := h2 0 hγ0
        simp only [hβ0, Bool.false_eq_true, if_false, if_true, zero_add]
        cases r with
        | zero =>
          have hu0 : u < 0 := by simpa using hu
          rw [F0, tailAt_full z hz p hu0, tailAt_full z hz p (show u - w 0 < 0 by linarith)]
          linarith
        | succ r =>
          rw [Nat.add_comm 1 (cnt γ'), F3]
          have i1 := ih z hz β' γ' hd' h1' h2' (r+1) u hu
          have C1 := mul_le_mul_of_nonneg_left i1 Q
          cases r with
          | zero =>
            have hu1 : u < c := by simpa using hu
            rw [Nat.zero_sub, F0, tailAt_full z hz p (show u - w 0 < 0 by linarith)]
            linear_combination C1
          | succ r =>
            have hu2 : u - w 0 < r * c := by
              have h := hu
              push_cast at h
              linarith
            have i2 := ih z hz β' γ' hd' h1' h2' r (u - w 0) hu2
            have C2 := mul_le_mul_of_nonneg_left i2 hp
            rw [Nat.add_sub_cancel]
            linear_combination C1 + C2
      | false =>
        cases hβ0 : β 0 with
        | true =>
          have hc0 : c ≤ w 0 := h1 0 hβ0
          simp only [Bool.false_eq_true, if_false, if_true, zero_add]
          cases r with
          | zero =>
            have hu0 : u < 0 := by simpa using hu
            rw [F0, tailAt_full z hz p hu0, tailAt_full z hz p (show u - w 0 < 0 by linarith)]
            linarith
          | succ r =>
            rw [Nat.add_comm 1 (cnt β'), F2]
            have i1 := ih z hz β' γ' hd' h1' h2' (r+1) u hu
            have hu2 : u - w 0 < r * c := by
              have h := hu
              push_cast at h
              linarith
            have i2 := ih z hz β' γ' hd' h1' h2' r (u - w 0) hu2
            have C1 := mul_le_mul_of_nonneg_left i1 Q
            have C2 := mul_le_mul_of_nonneg_left i2 hp
            linear_combination C1 + C2
        | false =>
          simp only [Bool.false_eq_true, if_false, zero_add]
          have i1 := ih z hz β' γ' hd' h1' h2' r u hu
          have A := tailAt_antitone z hp hp' (show u-w 0 ≤ u by linarith)
          have M := mul_nonneg hp (sub_nonneg.mpr A)
          linear_combination i1 + M

  have cnt_false : cnt (fun _ : Fin m => false) = 0 := by simp [cnt]
  have sum_false : (∑ k : Fin m, if (fun _ : Fin m => false) k then w k else 0) = 0 := by simp
  have pc01 : pairCost t 0 1 = t := by simp [pairCost]
  have pc00 : pairCost t 0 0 = 2*t := by simp [pairCost]
  refine ⟨fun γ u v h => ?_, fun β γ u hd hb h => ?_, fun β u hb => ?_,
    fun F F0 F1 F2 F3 β γ c r u hc hd h1 h2 hu => ?_⟩
  · have L := key hp hp' ht ht' hrel m w hw (fun _ => false) γ
      (fun _ hk => absurd hk Bool.false_ne_true) u v 0 1
      (fun k hk => absurd hk Bool.false_ne_true) h
    rw [cnt_false, pc01] at L
    simp only [pow_zero, pow_one, sub_self, mul_zero, zero_add, one_mul] at L
    show t * (1-p)^(cnt γ) ≤ tailAt p w u + t * tailAt p w v
    linarith
  · have L := key hp hp' ht ht' hrel m w hw β γ hd u u 0 0 (fun k hk => ⟨hb k hk, hb k hk⟩) h
    rw [pc00] at L
    simp only [pow_zero, one_mul] at L
    show 1 - (1-p)^(cnt β) + t * (1-p)^(cnt β + cnt γ) ≤ tailAt p w u
    linarith
  · have neg : -(|u| + 1) < 0 := by linarith [abs_nonneg u]
    have L := key hp hp' ht ht' hrel m w hw β (fun _ => false) (fun _ _ => rfl) u (-(|u|+1)) 0 1
      (fun k hk => ⟨hb k hk, lt_of_lt_of_le neg (hw k)⟩)
      (by rw [sum_false]; linarith [le_abs_self u])
    rw [cnt_false, pc01, tailAt_full w hw p neg] at L
    simp only [pow_zero, pow_one, add_zero, one_mul, mul_one] at L
    show 1 - (1-p)^(cnt β) ≤ tailAt p w u
    linarith
  · exact units (by linarith : (0:ℝ) ≤ p) (by linarith : p ≤ 1) F F0 F1 F2 F3 c hc m w hw β γ
      hd h1 h2 r u hu

/-- The step for a pair whose heavy outside coordinates carry more than `s + w a`. -/
theorem peel (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b : Fin m)
    (hab : a ≠ b) (hS : S = {a, b}) (hw : ∀ i, 0 < w i) (s : ℝ) (hs : s = w a + w b)
    (lo : 1/4 < s) (hi : s < 1/3)
    (hβ : s + w a < ∑ i, if i ∉ S ∧ w b < w i then w i else 0)
    (halt : 2 * w b < (∑ i, if i ∉ S ∧ w i ≤ w b then w i else 0) ∨
      ∃ e, e ∉ S ∧ w b < w e ∧
        s + w a < (∑ i, if i ∉ S ∧ w b < w i then w i else 0) - w e) :
    s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0) := by
  have hq : 0 < 1 - s := by linarith
  have hs0 : 0 < s := by linarith
  have hne : (1:ℝ) - s ≠ 0 := ne_of_gt hq
  obtain ⟨t, hrel⟩ : ∃ t : ℝ, (1-s)*t = s := ⟨s/(1-s), by field_simp⟩
  have hSsum : (∑ i ∈ S, w i) = s := by rw [hS, Finset.sum_pair hab, hs]
  rw [pair_split m w s S a b hab hS, hSsum]
  obtain ⟨u, hu_def⟩ : ∃ u : Fin m → ℝ, ∀ k, u k = if k ∈ S then 0 else w k :=
    ⟨fun k => if k ∈ S then 0 else w k, fun _ => rfl⟩
  have hu : ∀ k, 0 ≤ u k := by
    intro k
    rw [hu_def k]
    split
    · exact le_rfl
    · exact (hw k).le
  have conv : ∀ x : Fin m → Bool,
      (∑ i ∈ Sᶜ, if x i then w i else 0) = ∑ k, (if x k then u k else 0) := by
    intro x
    have e1 : (∑ i ∈ Sᶜ, if x i then w i else 0) = ∑ i ∈ Sᶜ, (if x i then u i else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hu_def i, if_neg (Finset.mem_compl.mp hi)]
    rw [e1]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    have hk' : k ∈ S := by simpa using hk
    rw [hu_def k, if_pos hk']
    simp
  simp only [conv]
  obtain ⟨B1, B2, B3, -⟩ := tail_bounds (p := s) (t := t) lo.le hi.le hrel m u hu
  obtain ⟨T, hT⟩ : ∃ T : ℝ → ℝ, ∀ c : ℝ, (∑ x : Fin m → Bool, (∏ k, if x k then s else 1-s) *
      (if c < ∑ k, (if x k then u k else 0) then 1 else 0)) = T c :=
    ⟨fun c => ∑ x : Fin m → Bool, (∏ k, if x k then s else 1-s) *
      (if c < ∑ k, (if x k then u k else 0) then 1 else 0), fun _ => rfl⟩
  simp only [hT] at B1 B2 B3 ⊢
  obtain ⟨inC, hinC⟩ : ∃ g : Fin m → Bool, ∀ k, g k = true ↔ k ∉ S :=
    ⟨fun k => decide (k ∉ S), fun k => by simp⟩
  obtain ⟨big, hbig⟩ : ∃ g : Fin m → Bool, ∀ k, g k = true ↔ (k ∉ S ∧ w b < w k) :=
    ⟨fun k => decide (k ∉ S ∧ w b < w k), fun k => by simp⟩
  obtain ⟨small, hsmall⟩ : ∃ g : Fin m → Bool, ∀ k, g k = true ↔ (k ∉ S ∧ w k ≤ w b) :=
    ⟨fun k => decide (k ∉ S ∧ w k ≤ w b), fun k => by simp⟩
  have sum_big : (∑ k, if big k then u k else 0) =
      ∑ i, if i ∉ S ∧ w b < w i then w i else 0 := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k ∉ S ∧ w b < w k
    · rw [if_pos ((hbig k).mpr h), if_pos h, hu_def k, if_neg h.1]
    · rw [if_neg (fun hb => h ((hbig k).mp hb)), if_neg h]
  have sum_small : (∑ k, if small k then u k else 0) =
      ∑ i, if i ∉ S ∧ w i ≤ w b then w i else 0 := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k ∉ S ∧ w k ≤ w b
    · rw [if_pos ((hsmall k).mpr h), if_pos h, hu_def k, if_neg h.1]
    · rw [if_neg (fun hb => h ((hsmall k).mp hb)), if_neg h]
  have hbigw : ∀ k, big k = true → w b < u k := by
    intro k hk
    have h := (hbig k).mp hk
    rw [hu_def k, if_neg h.1]
    exact h.2
  have A0 := B3 inC 0 (fun k hk => by
    rw [hu_def k, if_neg ((hinC k).mp hk)]
    exact hw k)
  have c0 := mul_le_mul_of_nonneg_left A0 (sq_nonneg s)
  rcases halt with h2 | ⟨e, heS, hbe, hbe2⟩
  · have hdisj : ∀ k, big k = true → small k = false := by
      intro k hk
      have h := (hbig k).mp hk
      apply Bool.eq_false_iff.mpr
      intro hc
      exact absurd ((hsmall k).mp hc).2 (not_le.mpr h.2)
    have hcount : (∑ k, if big k then 1 else 0 : ℕ) + (∑ k, if small k then 1 else 0 : ℕ) =
        (∑ k, if inC k then 1 else 0 : ℕ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h1 : k ∈ S
      · have a1 : ¬ (big k = true) := fun hb => ((hbig k).mp hb).1 h1
        have a2 : ¬ (small k = true) := fun hb => ((hsmall k).mp hb).1 h1
        have a3 : ¬ (inC k = true) := fun hb => ((hinC k).mp hb) h1
        rw [if_neg a1, if_neg a2, if_neg a3]
      · by_cases h3 : w b < w k
        · have a1 : big k = true := (hbig k).mpr ⟨h1, h3⟩
          have a2 : ¬ (small k = true) := fun hb => absurd ((hsmall k).mp hb).2 (not_le.mpr h3)
          have a3 : inC k = true := (hinC k).mpr h1
          rw [if_pos a1, if_neg a2, if_pos a3]
        · have a1 : ¬ (big k = true) := fun hb => h3 ((hbig k).mp hb).2
          have a2 : small k = true := (hsmall k).mpr ⟨h1, not_lt.mp h3⟩
          have a3 : inC k = true := (hinC k).mpr h1
          rw [if_neg a1, if_pos a2, if_pos a3]
    have A1 := B1 big s (w a) (by rw [sum_big]; exact hβ)
    have A2 := B2 big small (w b) hdisj hbigw (by rw [sum_small]; linarith)
    rw [hcount] at A2
    have c1 := mul_le_mul_of_nonneg_left A1 (sq_nonneg (1-s))
    have c2 := mul_le_mul_of_nonneg_left A2 (mul_nonneg hs0.le hq.le)
    linear_combination c0 + c1 + c2 +
      ((1-s) * T (w a) - s * (1-s)^(∑ k, if inC k then 1 else 0 : ℕ) -
        (1-s) * (1-s)^(∑ k, if big k then 1 else 0 : ℕ)) * hrel
  · obtain ⟨bigE, hbigE⟩ : ∃ g : Fin m → Bool, ∀ k, g k = true ↔ (k ∉ S ∧ w b < w k ∧ k ≠ e) :=
      ⟨fun k => decide (k ∉ S ∧ w b < w k ∧ k ≠ e), fun k => by simp⟩
    have hbige : big e = true := (hbig e).mpr ⟨heS, hbe⟩
    have hnE : ¬ (bigE e = true) := fun hb => ((hbigE e).mp hb).2.2 rfl
    have sum_bigE : (∑ k, if bigE k then u k else 0) + w e =
        ∑ i, if i ∉ S ∧ w b < w i then w i else 0 := by
      rw [← sum_big]
      have he : (∑ k : Fin m, if k = e then w e else 0) = w e := by simp
      rw [← he, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h1 : k = e
      · rw [h1, if_neg hnE, if_pos rfl, if_pos hbige, hu_def e, if_neg heS, zero_add]
      · by_cases h3 : big k = true
        · have h4 : bigE k = true :=
            (hbigE k).mpr ⟨((hbig k).mp h3).1, ((hbig k).mp h3).2, h1⟩
          rw [if_pos h4, if_neg h1, if_pos h3, add_zero]
        · have h4 : ¬ (bigE k = true) := fun hb =>
            h3 ((hbig k).mpr ⟨((hbigE k).mp hb).1, ((hbigE k).mp hb).2.1⟩)
          rw [if_neg h4, if_neg h1, if_neg h3, add_zero]
    have hk1 : (∑ k, if bigE k then 1 else 0 : ℕ) + 1 ≤ (∑ k, if big k then 1 else 0 : ℕ) := by
      have he : (∑ k : Fin m, if k = e then 1 else 0 : ℕ) = 1 := by simp
      have hle : (∑ k, ((if bigE k then 1 else 0) + (if k = e then 1 else 0)) : ℕ) ≤
          (∑ k, if big k then 1 else 0 : ℕ) := by
        apply Finset.sum_le_sum
        intro k _
        by_cases h1 : k = e
        · rw [h1, if_neg hnE, if_pos rfl, if_pos hbige]
        · by_cases h3 : bigE k = true
          · have h4 : big k = true :=
              (hbig k).mpr ⟨((hbigE k).mp h3).1, ((hbigE k).mp h3).2.1⟩
            rw [if_pos h3, if_neg h1, if_pos h4]
          · rw [if_neg h3, if_neg h1]
            exact Nat.zero_le _
      rw [Finset.sum_add_distrib, he] at hle
      exact hle
    have hk2 : (∑ k, if big k then 1 else 0 : ℕ) ≤ (∑ k, if inC k then 1 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases h3 : big k = true
      · have h4 : inC k = true := (hinC k).mpr ((hbig k).mp h3).1
        rw [if_pos h3, if_pos h4]
      · rw [if_neg h3]
        exact Nat.zero_le _
    have m1 := pow_le_pow_of_le_one hq.le (by linarith : 1 - s ≤ 1) hk1
    have m2 := pow_le_pow_of_le_one hq.le (by linarith : 1 - s ≤ 1) hk2
    rw [pow_succ] at m1
    have A1 := B1 bigE s (w a) (by linarith [sum_bigE])
    have A2 := B3 big (w b) hbigw
    have c1 := mul_le_mul_of_nonneg_left A1 (sq_nonneg (1-s))
    have c2 := mul_le_mul_of_nonneg_left A2 (mul_nonneg hs0.le hq.le)
    have c3 := mul_le_mul_of_nonneg_left m1 hs0.le
    have c4 := mul_le_mul_of_nonneg_left m2 (sq_nonneg s)
    linear_combination c0 + c1 + c2 + c3 + c4 +
      ((1-s) * (T (w a) - (1-s)^(∑ k, if bigE k then 1 else 0 : ℕ))) * hrel

/-- The step when a coordinate `c` outside `S` is heavier than `w a` and enough coordinates
outside `S` are heavier than `w a` and than `w b`. The coordinate `c` together with any
other outside coordinate heavier than `w b` already exceeds `s`. -/
theorem peel_heavy (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b c : Fin m)
    (hab : a ≠ b) (hS : S = {a, b}) (hw : ∀ i, 0 < w i)
    (s : ℝ) (hs : s = w a + w b) (lo : 1/4 < s) (hi : s < 1/3)
    (hcS : c ∉ S) (hca : w a < w c)
    (hcnt : (1-s) * ((1-s)^(∑ i, if i ∉ S ∧ w a < w i then 1 else 0 : ℕ) +
        2 * (1-s)^(∑ i, if i ∉ S ∧ w b < w i then 1 else 0 : ℕ)) +
      s * (1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ) ≤ (1-s) * (2-s)) :
    s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0) := by
  have hq : 0 < 1 - s := by linarith
  have hs0 : 0 < s := by linarith
  have hne : (1:ℝ) - s ≠ 0 := ne_of_gt hq
  obtain ⟨t, hrel⟩ : ∃ t : ℝ, (1-s)*t = s := ⟨s/(1-s), by field_simp⟩
  have hSsum : (∑ i ∈ S, w i) = s := by rw [hS, Finset.sum_pair hab, hs]
  rw [pair_split m w s S a b hab hS, hSsum]
  obtain ⟨u, hu_def⟩ : ∃ u : Fin m → ℝ, ∀ k, u k = if k ∈ S then 0 else w k :=
    ⟨fun k => if k ∈ S then 0 else w k, fun _ => rfl⟩
  have hu : ∀ k, 0 ≤ u k := by
    intro k
    rw [hu_def k]
    split
    · exact le_rfl
    · exact (hw k).le
  have conv : ∀ x : Fin m → Bool,
      (∑ i ∈ Sᶜ, if x i then w i else 0) = ∑ k, (if x k then u k else 0) := by
    intro x
    have e1 : (∑ i ∈ Sᶜ, if x i then w i else 0) = ∑ i ∈ Sᶜ, (if x i then u i else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hu_def i, if_neg (Finset.mem_compl.mp hi)]
    rw [e1]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    have hk' : k ∈ S := by simpa using hk
    rw [hu_def k, if_pos hk']
    simp
  simp only [conv]
  obtain ⟨-, -, B3, -⟩ := tail_bounds (p := s) (t := t) lo.le hi.le hrel m u hu
  -- the same weights with the coordinate `c` removed
  obtain ⟨v, hv_def⟩ : ∃ v : Fin m → ℝ, ∀ k, v k = if k = c then 0 else u k :=
    ⟨fun k => if k = c then 0 else u k, fun _ => rfl⟩
  have hv : ∀ k, 0 ≤ v k := by
    intro k
    rw [hv_def k]
    split
    · exact le_rfl
    · exact hu k
  have hvc : v c = 0 := by rw [hv_def c, if_pos rfl]
  have huc : u c = w c := by rw [hu_def c, if_neg hcS]
  obtain ⟨-, -, B3v, -⟩ := tail_bounds (p := s) (t := t) lo.le hi.le hrel m v hv
  obtain ⟨inC, hinC⟩ : ∃ g : Fin m → Bool, ∀ k, g k = true ↔ k ∉ S :=
    ⟨fun k => decide (k ∉ S), fun k => by simp⟩
  obtain ⟨bigA, hbigA⟩ : ∃ g : Fin m → Bool, ∀ k, g k = true ↔ (k ∉ S ∧ w a < w k) :=
    ⟨fun k => decide (k ∉ S ∧ w a < w k), fun k => by simp⟩
  obtain ⟨bigB, hbigB⟩ : ∃ g : Fin m → Bool, ∀ k, g k = true ↔ (k ∉ S ∧ w b < w k) :=
    ⟨fun k => decide (k ∉ S ∧ w b < w k), fun k => by simp⟩
  obtain ⟨bigE, hbigE⟩ : ∃ g : Fin m → Bool, ∀ k, g k = true ↔ (k ∉ S ∧ w b < w k ∧ k ≠ c) :=
    ⟨fun k => decide (k ∉ S ∧ w b < w k ∧ k ≠ c), fun k => by simp⟩
  have cntC : (∑ k, if inC k then 1 else 0 : ℕ) = (∑ i, if i ∉ S then 1 else 0 : ℕ) := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k ∉ S
    · rw [if_pos ((hinC k).mpr h), if_pos h]
    · rw [if_neg (fun hb => h ((hinC k).mp hb)), if_neg h]
  have cntA : (∑ k, if bigA k then 1 else 0 : ℕ) =
      (∑ i, if i ∉ S ∧ w a < w i then 1 else 0 : ℕ) := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k ∉ S ∧ w a < w k
    · rw [if_pos ((hbigA k).mpr h), if_pos h]
    · rw [if_neg (fun hb => h ((hbigA k).mp hb)), if_neg h]
  have cntB : (∑ k, if bigB k then 1 else 0 : ℕ) =
      (∑ i, if i ∉ S ∧ w b < w i then 1 else 0 : ℕ) := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k ∉ S ∧ w b < w k
    · rw [if_pos ((hbigB k).mpr h), if_pos h]
    · rw [if_neg (fun hb => h ((hbigB k).mp hb)), if_neg h]
  have hnE : ¬ (bigE c = true) := fun hb => ((hbigE c).mp hb).2.2 rfl
  have hle : (∑ k, if bigB k then 1 else 0 : ℕ) ≤ (∑ k, if bigE k then 1 else 0 : ℕ) + 1 := by
    have he : (∑ k : Fin m, if k = c then 1 else 0 : ℕ) = 1 := by simp
    have h0 : (∑ k, if bigB k then 1 else 0 : ℕ) ≤
        (∑ k, ((if bigE k then 1 else 0) + (if k = c then 1 else 0)) : ℕ) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases h1 : k = c
      · have e1 : (if k = c then 1 else 0 : ℕ) = 1 := if_pos h1
        have e2 : (if bigB k = true then 1 else 0 : ℕ) ≤ 1 := by split <;> norm_num
        rw [e1]
        exact le_trans e2 (Nat.le_add_left 1 _)
      · by_cases h3 : bigB k = true
        · have h4 : bigE k = true :=
            (hbigE k).mpr ⟨((hbigB k).mp h3).1, ((hbigB k).mp h3).2, h1⟩
          simp [h3, h4, h1]
        · rw [if_neg h3]
          exact Nat.zero_le _
    rw [Finset.sum_add_distrib, he] at h0
    exact h0
  have mE := pow_le_pow_of_le_one hq.le (by linarith : 1 - s ≤ 1) hle
  rw [pow_succ] at mE
  -- the tail at `s` is at least `s` times the tail of `v` at `s - w c`
  have hG : ∀ (x : Fin m → Bool) (b' : Bool),
      (if s - w c < ∑ k, (if Function.update x c b' k then v k else 0) then (1:ℝ) else 0) =
        (if s - w c < ∑ k, (if x k then v k else 0) then 1 else 0) := by
    intro x b'
    have e : ∀ k, (if Function.update x c b' k then v k else 0) = (if x k then v k else 0) := by
      intro k
      by_cases hk : k = c
      · rw [hk, hvc]
        simp
      · rw [Function.update_apply, if_neg hk]
    simp only [e]
  have I := (integrate_coord s c
    (fun x => if s - w c < ∑ k, (if x k then v k else 0) then (1:ℝ) else 0) hG).1
  have split_c : ∀ x : Fin m → Bool, x c = true →
      (∑ k, (if x k then u k else 0)) = (∑ k, (if x k then v k else 0)) + w c := by
    intro x hx
    have he : (∑ k : Fin m, if k = c then w c else 0) = w c := by simp
    rw [← he, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k = c
    · rw [hk, if_pos hx, if_pos hx, if_pos rfl, hvc, huc, zero_add]
    · rw [hv_def k, if_neg hk, if_neg hk, add_zero]
  have hmono : (∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) * ((if x c then 1 else 0) *
        (if s - w c < ∑ k, (if x k then v k else 0) then (1:ℝ) else 0))) ≤
      ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
        (if s < ∑ k, (if x k then u k else 0) then 1 else 0) := by
    apply Finset.sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun i _ => by split <;> linarith))
    by_cases hx : x c = true
    · by_cases hg : s - w c < ∑ k, (if x k then v k else 0)
      · have hwin : s < ∑ k, (if x k then u k else 0) := by rw [split_c x hx]; linarith
        rw [if_pos hx, if_pos hg, if_pos hwin]
        norm_num
      · rw [if_neg hg, mul_zero]
        split <;> norm_num
    · rw [if_neg hx, zero_mul]
      split <;> norm_num
  have Av := B3v bigE (s - w c) (fun k hk => by
    have h := (hbigE k).mp hk
    rw [hv_def k, if_neg h.2.2, hu_def k, if_neg h.1]
    linarith [h.2.1])
  obtain ⟨T, hT⟩ : ∃ T : ℝ → ℝ, ∀ θ : ℝ, (∑ x : Fin m → Bool, (∏ k, if x k then s else 1-s) *
      (if θ < ∑ k, (if x k then u k else 0) then 1 else 0)) = T θ :=
    ⟨fun θ => ∑ x : Fin m → Bool, (∏ k, if x k then s else 1-s) *
      (if θ < ∑ k, (if x k then u k else 0) then 1 else 0), fun _ => rfl⟩
  simp only [hT] at B3 hmono ⊢
  have hTs : s * (1 - (1-s)^(∑ k, if bigE k then 1 else 0 : ℕ)) ≤ T s := by
    have h1 := mul_le_mul_of_nonneg_left Av hs0.le
    linarith [I, hmono]
  have A0 := B3 inC 0 (fun k hk => by
    rw [hu_def k, if_neg ((hinC k).mp hk)]
    exact hw k)
  have Aa := B3 bigA (w a) (fun k hk => by
    have h := (hbigA k).mp hk
    rw [hu_def k, if_neg h.1]
    exact h.2)
  have Ab := B3 bigB (w b) (fun k hk => by
    have h := (hbigB k).mp hk
    rw [hu_def k, if_neg h.1]
    exact h.2)
  rw [cntC] at A0
  rw [cntA] at Aa
  rw [cntB] at Ab mE
  have c0 := mul_le_mul_of_nonneg_left A0 (sq_nonneg s)
  have ca := mul_le_mul_of_nonneg_left Aa (mul_nonneg hs0.le hq.le)
  have cb := mul_le_mul_of_nonneg_left Ab (mul_nonneg hs0.le hq.le)
  have cs := mul_le_mul_of_nonneg_left hTs (sq_nonneg (1-s))
  have cq := mul_le_mul_of_nonneg_left mE (mul_nonneg hs0.le hq.le)
  have ch := mul_le_mul_of_nonneg_left hcnt hs0.le
  linear_combination c0 + ca + cb + cs + cq + ch

/-- The step when a counting bound is at least `s`. For each of the thresholds `w a`, `w b`,
`s` a unit `c` and a number `r` of units with threshold `< r * c`; a coordinate outside `S`
counts one unit in `[c, 2c)` and two from `2c` on. -/
theorem peel_units (m : ℕ) (w : Fin m → ℝ) (S : Finset (Fin m)) (a b : Fin m)
    (hab : a ≠ b) (hS : S = {a, b}) (hw : ∀ i, 0 < w i)
    (s : ℝ) (hs : s = w a + w b) (lo : 1/4 < s) (hi : s < 1/3)
    (F : ℕ → ℕ → ℕ → ℝ) (ca cb cs : ℝ) (ra rb rs : ℕ)
    (F0 : ∀ k l, F k l 0 = 1) (F1 : ∀ r, F 0 0 (r+1) = 0)
    (F2 : ∀ k l r, F (k+1) l (r+1) = (1-s)*F k l (r+1) + s*F k l r)
    (F3 : ∀ k l r, F k (l+1) (r+1) = (1-s)*F k l (r+1) + s*F k l (r-1))
    (pa : 0 < ca) (pb : 0 < cb) (ps : 0 < cs)
    (qa : w a < ra*ca) (qb : w b < rb*cb) (qs : s < rs*cs)
    (hcond : s ≤ s^2*(1-(1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ)) +
        s*(1-s)*(F (∑ i, if i ∉ S ∧ ca ≤ w i ∧ w i < 2*ca then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*ca ≤ w i then 1 else 0) ra +
          F (∑ i, if i ∉ S ∧ cb ≤ w i ∧ w i < 2*cb then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*cb ≤ w i then 1 else 0) rb) +
        (1-s)^2*F (∑ i, if i ∉ S ∧ cs ≤ w i ∧ w i < 2*cs then 1 else 0)
          (∑ i, if i ∉ S ∧ 2*cs ≤ w i then 1 else 0) rs) :
    s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
      (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0) := by
  have hq : 0 < 1 - s := by linarith
  have hs0 : 0 < s := by linarith
  have hne : (1:ℝ) - s ≠ 0 := ne_of_gt hq
  obtain ⟨t, hrel⟩ : ∃ t : ℝ, (1-s)*t = s := ⟨s/(1-s), by field_simp⟩
  have hSsum : (∑ i ∈ S, w i) = s := by rw [hS, Finset.sum_pair hab, hs]
  rw [pair_split m w s S a b hab hS, hSsum]
  obtain ⟨u, hu_def⟩ : ∃ u : Fin m → ℝ, ∀ k, u k = if k ∈ S then 0 else w k :=
    ⟨fun k => if k ∈ S then 0 else w k, fun _ => rfl⟩
  have hu : ∀ k, 0 ≤ u k := by
    intro k
    rw [hu_def k]
    split
    · exact le_rfl
    · exact (hw k).le
  have conv : ∀ x : Fin m → Bool,
      (∑ i ∈ Sᶜ, if x i then w i else 0) = ∑ k, (if x k then u k else 0) := by
    intro x
    have e1 : (∑ i ∈ Sᶜ, if x i then w i else 0) = ∑ i ∈ Sᶜ, (if x i then u i else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hu_def i, if_neg (Finset.mem_compl.mp hi)]
    rw [e1]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    have hk' : k ∈ S := by simpa using hk
    rw [hu_def k, if_pos hk']
    simp
  simp only [conv]
  obtain ⟨-, -, B3, B4⟩ := tail_bounds (p := s) (t := t) lo.le hi.le hrel m u hu
  obtain ⟨T, hT⟩ : ∃ T : ℝ → ℝ, ∀ θ : ℝ, (∑ x : Fin m → Bool, (∏ k, if x k then s else 1-s) *
      (if θ < ∑ k, (if x k then u k else 0) then 1 else 0)) = T θ :=
    ⟨fun θ => ∑ x : Fin m → Bool, (∏ k, if x k then s else 1-s) *
      (if θ < ∑ k, (if x k then u k else 0) then 1 else 0), fun _ => rfl⟩
  simp only [hT] at B3 B4 ⊢
  -- `r` selected units of size `c` beat `θ`
  have unit : ∀ (θ c : ℝ) (r : ℕ), 0 < c → θ < r * c →
      F (∑ i, if i ∉ S ∧ c ≤ w i ∧ w i < 2*c then 1 else 0)
        (∑ i, if i ∉ S ∧ 2*c ≤ w i then 1 else 0) r ≤ T θ := by
    intro θ c r hc hθ
    obtain ⟨g1, hg1⟩ : ∃ g : Fin m → Bool, ∀ k, g k = true ↔ (k ∉ S ∧ c ≤ w k ∧ w k < 2*c) :=
      ⟨fun k => decide (k ∉ S ∧ c ≤ w k ∧ w k < 2*c), fun k => by simp⟩
    obtain ⟨g2, hg2⟩ : ∃ g : Fin m → Bool, ∀ k, g k = true ↔ (k ∉ S ∧ 2*c ≤ w k) :=
      ⟨fun k => decide (k ∉ S ∧ 2*c ≤ w k), fun k => by simp⟩
    have hd : ∀ k, g2 k = true → g1 k = false := by
      intro k hk
      apply Bool.eq_false_iff.mpr
      intro hk1
      exact absurd ((hg1 k).mp hk1).2.2 (not_lt.mpr ((hg2 k).mp hk).2)
    have h1 : ∀ k, g1 k = true → c ≤ u k := by
      intro k hk
      have h := (hg1 k).mp hk
      rw [hu_def k, if_neg h.1]
      exact h.2.1
    have h2 : ∀ k, g2 k = true → 2*c ≤ u k := by
      intro k hk
      have h := (hg2 k).mp hk
      rw [hu_def k, if_neg h.1]
      exact h.2
    have c1 : (∑ k, if g1 k then 1 else 0 : ℕ) =
        ∑ i, if i ∉ S ∧ c ≤ w i ∧ w i < 2*c then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : k ∉ S ∧ c ≤ w k ∧ w k < 2*c
      · rw [if_pos ((hg1 k).mpr h), if_pos h]
      · rw [if_neg (fun hb => h ((hg1 k).mp hb)), if_neg h]
    have c2 : (∑ k, if g2 k then 1 else 0 : ℕ) = ∑ i, if i ∉ S ∧ 2*c ≤ w i then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : k ∉ S ∧ 2*c ≤ w k
      · rw [if_pos ((hg2 k).mpr h), if_pos h]
      · rw [if_neg (fun hb => h ((hg2 k).mp hb)), if_neg h]
    have h := B4 F F0 F1 F2 F3 g1 g2 c r θ hc hd h1 h2 hθ
    rw [c1, c2] at h
    exact h
  obtain ⟨inC, hinC⟩ : ∃ g : Fin m → Bool, ∀ k, g k = true ↔ k ∉ S :=
    ⟨fun k => decide (k ∉ S), fun k => by simp⟩
  have cntC : (∑ k, if inC k then 1 else 0 : ℕ) = (∑ i, if i ∉ S then 1 else 0 : ℕ) := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k ∉ S
    · rw [if_pos ((hinC k).mpr h), if_pos h]
    · rw [if_neg (fun hb => h ((hinC k).mp hb)), if_neg h]
  have A0 := B3 inC 0 (fun k hk => by
    rw [hu_def k, if_neg ((hinC k).mp hk)]
    exact hw k)
  rw [cntC] at A0
  have Aa := unit (w a) ca ra pa qa
  have Ab := unit (w b) cb rb pb qb
  have As := unit s cs rs ps qs
  have c0 := mul_le_mul_of_nonneg_left A0 (sq_nonneg s)
  have ca' := mul_le_mul_of_nonneg_left Aa (mul_nonneg hs0.le hq.le)
  have cb' := mul_le_mul_of_nonneg_left Ab (mul_nonneg hs0.le hq.le)
  have cs' := mul_le_mul_of_nonneg_left As (sq_nonneg (1-s))
  linear_combination hcond + c0 + ca' + cb' + cs'

theorem main : H1 → H2 → OMA.R_arxiv_2606_30287_R2.H1 := by
  intro top heavier m w hm hw ht S
  dsimp only
  intro lo hi far light spread partners packed two
  obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp two
  wlog hba : w b ≤ w a generalizing a b
  · exact this b a hab.symm (hS.trans (Finset.pair_comm a b)) (le_of_lt (not_le.mp hba))
  have hsum : (∑ i ∈ S, w i) = w a + w b := by rw [hS, Finset.sum_pair hab]
  generalize hs : (∑ i ∈ S, w i) = s at *
  by_cases hU : ∃ (F : ℕ → ℕ → ℕ → ℝ) (ca cb cs : ℝ) (ra rb rs : ℕ),
      (∀ k l, F k l 0 = 1) ∧ (∀ r, F 0 0 (r+1) = 0) ∧
      (∀ k l r, F (k+1) l (r+1) = (1-s)*F k l (r+1) + s*F k l r) ∧
      (∀ k l r, F k (l+1) (r+1) = (1-s)*F k l (r+1) + s*F k l (r-1)) ∧
      0 < ca ∧ 0 < cb ∧ 0 < cs ∧ w a < ra*ca ∧ w b < rb*cb ∧ s < rs*cs ∧
      s ≤ s^2*(1-(1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ)) +
        s*(1-s)*(F (∑ i, if i ∉ S ∧ ca ≤ w i ∧ w i < 2*ca then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*ca ≤ w i then 1 else 0) ra +
          F (∑ i, if i ∉ S ∧ cb ≤ w i ∧ w i < 2*cb then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*cb ≤ w i then 1 else 0) rb) +
        (1-s)^2*F (∑ i, if i ∉ S ∧ cs ≤ w i ∧ w i < 2*cs then 1 else 0)
          (∑ i, if i ∉ S ∧ 2*cs ≤ w i then 1 else 0) rs
  · obtain ⟨F, ca, cb, cs, ra, rb, rs, F0, F1, F2, F3, pa, pb, ps, qa, qb, qs, hle⟩ := hU
    exact peel_units m w S a b hab hS hw s hsum lo hi F ca cb cs ra rb rs F0 F1 F2 F3
      pa pb ps qa qb qs hle
  have hU' : ∀ (F : ℕ → ℕ → ℕ → ℝ) (ca cb cs : ℝ) (ra rb rs : ℕ),
      (∀ k l, F k l 0 = 1) → (∀ r, F 0 0 (r+1) = 0) →
      (∀ k l r, F (k+1) l (r+1) = (1-s)*F k l (r+1) + s*F k l r) →
      (∀ k l r, F k (l+1) (r+1) = (1-s)*F k l (r+1) + s*F k l (r-1)) →
      0 < ca → 0 < cb → 0 < cs → w a < ra*ca → w b < rb*cb → s < rs*cs →
      s^2*(1-(1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ)) +
        s*(1-s)*(F (∑ i, if i ∉ S ∧ ca ≤ w i ∧ w i < 2*ca then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*ca ≤ w i then 1 else 0) ra +
          F (∑ i, if i ∉ S ∧ cb ≤ w i ∧ w i < 2*cb then 1 else 0)
            (∑ i, if i ∉ S ∧ 2*cb ≤ w i then 1 else 0) rb) +
        (1-s)^2*F (∑ i, if i ∉ S ∧ cs ≤ w i ∧ w i < 2*cs then 1 else 0)
          (∑ i, if i ∉ S ∧ 2*cs ≤ w i then 1 else 0) rs < s :=
    fun F ca cb cs ra rb rs F0 F1 F2 F3 pa pb ps qa qb qs =>
      not_le.mp (fun hle =>
        hU ⟨F, ca, cb, cs, ra, rb, rs, F0, F1, F2, F3, pa, pb, ps, qa, qb, qs, hle⟩)
  by_cases tp : ∀ i, w i ≤ w a
  · by_cases d1 : (∑ i, if i ∉ S ∧ w b < w i then w i else 0) ≤ s + w a ∨
        ((∑ i, if i ∉ S ∧ w i ≤ w b then w i else 0) ≤ 2 * w b ∧
          ∀ e, e ∉ S → w b < w e →
            (∑ i, if i ∉ S ∧ w b < w i then w i else 0) - w e ≤ s + w a)
    · subst hs
      exact top m w S a b hab hS hba hm hw ht lo hi far light spread partners packed tp d1 hU'
    · obtain ⟨n1, n2⟩ := not_or.mp d1
      refine peel m w S a b hab hS hw s hsum lo hi (not_le.mp n1) ?_
      by_contra hcon
      obtain ⟨h1, h2⟩ := not_or.mp hcon
      exact n2 ⟨not_lt.mp h1, fun e he hbe => not_lt.mp (fun h => h2 ⟨e, he, hbe, h⟩)⟩
  obtain ⟨c, hc⟩ := not_forall.mp tp
  have hca : w a < w c := not_le.mp hc
  have hcS : c ∉ S := by
    rw [hS]
    intro hmem
    rcases Finset.mem_insert.mp hmem with h | h
    · rw [h] at hca
      exact lt_irrefl _ hca
    · rw [Finset.mem_singleton.mp h] at hca
      exact lt_irrefl _ (lt_of_lt_of_le hca hba)
  by_cases hh : (1-s) * ((1-s)^(∑ i, if i ∉ S ∧ w a < w i then 1 else 0 : ℕ) +
        2 * (1-s)^(∑ i, if i ∉ S ∧ w b < w i then 1 else 0 : ℕ)) +
      s * (1-s)^(∑ i, if i ∉ S then 1 else 0 : ℕ) ≤ (1-s) * (2-s)
  · exact peel_heavy m w S a b c hab hS hw s hsum lo hi hcS hca hh
  subst hs
  exact heavier m w S a b hab hS hba hm hw ht lo hi far light spread partners packed
    ⟨c, hca⟩ (not_le.mp hh) hU'

end OMA.R_arxiv_2606_30287_R2_H1_R1
