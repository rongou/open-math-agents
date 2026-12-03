import Mathlib

/-!
# "Sorting" a continuous function: the monotone rearrangement

Source: https://mathoverflow.net/questions/91829
Credit: MathOverflow question 91829 ("Continuous function sort").

The question: given a real-valued function `f`, positive, continuous and bounded on an interval,
is there a transform (the continuous analogue of sorting a finite list of values) producing a
monotonic function `g` on that interval which starts at the minimum and ends at the maximum of
`f`, and such that for all `s, t` the definite integral of `g` over the part of the interval where
`s ≤ g ≤ t` equals the integral of `f · [s ≤ f] · [f ≤ t]` over the whole interval?
(The answer, in the comments: yes, the monotone ("decreasing", here increasing) rearrangement.)

Formalization: on a compact interval `[a, b]` with `a < b` (so that the minimum and maximum
exist), for every `f` positive and continuous on `[a, b]` there is a `g` monotone on `[a, b]`
with `g a = min f`, `g b = max f`, and for all `s t`
`∫_{[a,b]} g · 1[s ≤ g ≤ t] = ∫_{[a,b]} f · 1[s ≤ f ≤ t]`.
-/

namespace OMA.S_mo_91829

theorem main :
    ∀ (a b : ℝ), a < b → ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc a b) →
      (∀ x ∈ Set.Icc a b, 0 < f x) →
      ∃ g : ℝ → ℝ, MonotoneOn g (Set.Icc a b) ∧
        g a = sInf (f '' Set.Icc a b) ∧ g b = sSup (f '' Set.Icc a b) ∧
        ∀ s t : ℝ,
          ∫ x in Set.Icc a b, {x | s ≤ g x ∧ g x ≤ t}.indicator g x =
            ∫ x in Set.Icc a b, {x | s ≤ f x ∧ f x ≤ t}.indicator f x := by sorry

end OMA.S_mo_91829
