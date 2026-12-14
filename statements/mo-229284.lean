import Mathlib

/-!
# Zero sets under a sharp Fourier low-pass cutoff

Justin Greenough asks what survives when the Fourier series of a
periodic binary step wave is truncated. Time is in units of one
period. The coefficient integrals in lowPass are the ordinary real
Fourier coefficients with both sine and cosine modes retained.

For finitely many positive intervals (a,b], the wave is -1 outside
their union. Each interval contributes 2(b-a) plus the difference of
two finite harmonic sine sums, one from each jump, multiplied by
2/π. Thus the filtered zeros are exactly the times at which the
sum of the interval contributions equals one. The finite formula
also permits an interval to touch either end of the period.

For the limiting geometry choose the origin inside a negative
plateau, so all the positive intervals are strictly interior and
separated. This choice of phase is available for every nonconstant
periodic binary step wave with finitely many jumps. Constant waves
have no zero crossings. The unfiltered series takes the midpoint
value zero exactly at the jumps. At increasing cutoffs every limit
point of filtered zeros is a jump, and every neighborhood of every
jump contains a filtered zero for all sufficiently large cutoffs.

At a prescribed finite cutoff neither inclusion of zero sets holds
in general. One quarter-duty pulse misses its boundary zero at
every finite cutoff. Its partial sum there is a rational multiple of
1/π plus -1/2. Conversely, for every cutoff some pulse has a filtered
zero at its center, where its full Fourier series converges to +1.
The duty cycle in the second example can depend on the cutoff.

Justin Greenough, original question
https://mathoverflow.net/questions/229284/
Rajesh Dachiraju, prior answer discussing the number of crossings
at high cutoff, a separate question from equality of zero sets
https://mathoverflow.net/a/231659
-/

open Real Set Filter MeasureTheory
open scoped Classical Topology
noncomputable section
namespace OMA.S_mo_229284

section
def pulse (a t : ℝ) : ℝ := if t∈Ioc 0 a then 1 else -1

def lowPass (f : ℝ → ℝ) (N : ℕ) (t : ℝ) :=
  (∫ u in (0:ℝ)..1, f u) + 2 * ∑ k ∈ Finset.range N,
    ((∫ u in (0:ℝ)..1, f u * cos (2*π*(k+1)*u)) * cos (2*π*(k+1)*t) +
    (∫ u in (0:ℝ)..1, f u * sin (2*π*(k+1)*u)) * sin (2*π*(k+1)*t))
end

section
def harmonics (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, sin (((k:ℝ)+1)*x)/((k:ℝ)+1)
end

section
def wave : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => -1
  | (a,b)::s, t => wave s t + pulse b t - pulse a t

def contribution (N : ℕ) (t : ℝ) (e : ℝ × ℝ) : ℝ :=
  2*(e.2-e.1) + 2/π*(harmonics N (2*π*(t-e.1)) - harmonics N (2*π*(t-e.2)))
end

section
def proper (s : List (ℝ × ℝ)) : Prop := ∀ e ∈ s, 0<e.1 ∧ e.1<e.2 ∧ e.2<1
end

section
def ends (s : List (ℝ × ℝ)) (t : ℝ) := ∃ e ∈ s, t=e.1 ∨ t=e.2

def inside (s : List (ℝ × ℝ)) (t : ℝ) := ∃ e ∈ s, e.1<t ∧ t<e.2

def separated (s : List (ℝ × ℝ)) : Prop :=
  s.Pairwise (fun e f => e.2<f.1 ∨ f.2<e.1)
end

section
theorem main :
    (∀ (s : List (ℝ × ℝ)), (∀ e ∈ s, e.1 ∈ Icc (0:ℝ) 1 ∧ e.2 ∈ Icc (0:ℝ) 1) →
      ∀ (N : ℕ) (t : ℝ), lowPass (wave s) N t = -1 + (s.map (contribution N t)).sum) ∧
    (∀ (s : List (ℝ × ℝ)), proper s → separated s →
      (∀ t, wave s t = if ∃ e ∈ s, t∈Ioc e.1 e.2 then 1 else -1) ∧
      (∀ t ∈ Icc (0:ℝ) 1, Tendsto (fun N => lowPass (wave s) N t) atTop
        (𝓝 (if ends s t then 0 else if inside s t then 1 else -1))) ∧
      (∀ {u : ℕ → ℝ} {n : ℕ → ℕ} {t : ℝ}, t∈Icc (0:ℝ) 1 →
        Tendsto n atTop atTop → Tendsto u atTop (𝓝 t) →
        (∀ᶠ j in atTop, lowPass (wave s) (n j) (u j)=0) → ends s t) ∧
      (∀ {t ε : ℝ}, ends s t → 0<ε → ∀ᶠ N in atTop,
        ∃ z ∈ Icc (0:ℝ) 1, |z-t|<ε ∧ lowPass (wave s) N z=0)) ∧
    (∀ a ∈ Ioo (0:ℝ) 1, (∀ t, pulse a t ∈ ({-1,1} : Set ℝ)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∃ v : ℝ, Tendsto (fun N => lowPass (pulse a) N t) atTop (𝓝 v))) ∧
    ((∀ N, lowPass (pulse (1/4)) N 0 ≠ 0) ∧
      Tendsto (fun N => lowPass (pulse (1/4)) N 0) atTop (𝓝 0)) ∧
    (∀ N, ∃ a ∈ Ioo (0:ℝ) 1, lowPass (pulse a) N (a/2)=0 ∧
      Tendsto (fun n => lowPass (pulse a) n (a/2)) atTop (𝓝 1)) := by
  sorry
end

end OMA.S_mo_229284
