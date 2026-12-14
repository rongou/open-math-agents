import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2

/-!
# Reduction ComplexityTheory.P_eq_BPP.R1.H1.R1.H2.R2.H2.R1: hardness versus randomness

Splits the identity-length pseudorandom generator leaf into the three classical pieces of
the Impagliazzo-Wigderson derandomization of BPP:

* `H1` (open): some function in `E` needs NAND circuits of size `2 ^ (k / c)` on every
  large input length `k`.
* `H2` (Impagliazzo-Wigderson 1997, with Nisan-Wigderson 1994): such a function yields, for
  every `d`, a polynomial-time generator whose polynomially many samples of length `n` are
  within `1 / 6` of uniform for every test computed by a NAND circuit with at most
  `n ^ d + d` gates.
* `H3` (simulation of machines by circuits): a polynomial-time verifier `R`, with its first
  argument `x` fixed, is computed on second arguments of length `|x|` by a NAND circuit with
  at most `|x| ^ d + d` gates.

## Circuits

There is no circuit type in the pinned libraries and a reduction may declare nothing but
its hypotheses, so circuits are written out in each hypothesis as NAND straight-line
programs. A circuit on `k` inputs with `s` gates is a map `g : ℕ → ℕ × ℕ`. Its wires are
numbered `0, …, k + s`: wire `0` carries the constant `true`, wire `i + 1` carries input
`i`, and for `k < t ≤ k + s` wire `t` is the NAND of the two earlier wires `(g t).1` and
`(g t).2` (well-formedness: both are `< t`). The output is wire `k + s`. A valuation
`v : ℕ → Bool` describes a run when it satisfies these equations. The lemmas `exists_run`
and `run_unique` below show that a well-formed circuit has a run on every input and that
all its runs agree on the wires `≤ k + s`, so "every run outputs `h z`" and "some run
outputs `h z`" say the same thing.

## Why the hypotheses are true or open

`H1` is the hypothesis of Impagliazzo and Wigderson, "P = BPP if E requires exponential
circuits" (STOC 1997). The function is `z ↦ F (0 ^ (2 ^ |z|), z)` for a polynomial-time
`F`: these are exactly the functions computable in time `2 ^ O(|z|)`. `H2` is their
theorem in its generator form: the generator may run in time polynomial in `n` for a
larger polynomial than the tests it fools, short input lengths are covered by enumerating
all strings, and the number of samples is made a polynomial by cycling through the seeds.
`H3` is the standard simulation of a time-`T` machine by a circuit of size polynomial in
`T`, with `x` hardwired. Conversely the target implies `H1` (take for `R` a circuit
evaluator and read a hard function off the generator's prefixes), so no hypothesis here is
stronger than the target needs.
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1

/-- Some function in `E` has NAND circuit complexity at least `2 ^ (k / c)` on every input
length `k ≥ k₀`: every well-formed circuit with `s` gates, `s ^ c < 2 ^ k`, errs on some
input `z`. -/
def H1 : Prop :=
  ∃ (F : (List Bool × List Bool) → Bool) (c k₀ : ℕ), ComplexityTheory.IsPolyTime F ∧
    ∀ k ≥ k₀, ∀ (s : ℕ) (g : ℕ → ℕ × ℕ), s ^ c < 2 ^ k →
      (∀ t, k < t → t ≤ k + s → (g t).1 < t ∧ (g t).2 < t) →
      ∃ (z : Fin k → Bool) (v : ℕ → Bool), v 0 = true ∧ (∀ i : Fin k, v (i.val + 1) = z i) ∧
        (∀ t, k < t → t ≤ k + s → v t = !(v (g t).1 && v (g t).2)) ∧
        v (k + s) ≠ F (List.replicate (2 ^ k) false, List.ofFn z)

/-- Impagliazzo-Wigderson: the hardness of `H1` gives, for every `d`, a polynomial-time
generator `G` and a polynomial `q` such that the samples `G (0 ^ n, i)`, `i < q n`, have
length `n` and are within `1 / 6` of uniform for every test `h` computed by a well-formed
NAND circuit with at most `n ^ d + d` gates. -/
def H2 : Prop :=
  (∃ (F : (List Bool × List Bool) → Bool) (c k₀ : ℕ), ComplexityTheory.IsPolyTime F ∧
    ∀ k ≥ k₀, ∀ (s : ℕ) (g : ℕ → ℕ × ℕ), s ^ c < 2 ^ k →
      (∀ t, k < t → t ≤ k + s → (g t).1 < t ∧ (g t).2 < t) →
      ∃ (z : Fin k → Bool) (v : ℕ → Bool), v 0 = true ∧ (∀ i : Fin k, v (i.val + 1) = z i) ∧
        (∀ t, k < t → t ≤ k + s → v t = !(v (g t).1 && v (g t).2)) ∧
        v (k + s) ≠ F (List.replicate (2 ^ k) false, List.ofFn z)) →
  ∀ d : ℕ, ∃ (q : Polynomial ℕ) (G : (List Bool × ℕ) → List Bool), ComplexityTheory.IsPolyTime G ∧
    ∀ n : ℕ, 0 < q.eval n ∧ (∀ i < q.eval n, (G (List.replicate n false, i)).length = n) ∧
      ∀ (s : ℕ) (g : ℕ → ℕ × ℕ) (h : List Bool → Bool), s ≤ n ^ d + d →
        (∀ t, n < t → t ≤ n + s → (g t).1 < t ∧ (g t).2 < t) →
        (∀ (z : Fin n → Bool) (v : ℕ → Bool), v 0 = true → (∀ i : Fin n, v (i.val + 1) = z i) →
          (∀ t, n < t → t ≤ n + s → v t = !(v (g t).1 && v (g t).2)) → v (n + s) = h (List.ofFn z)) →
        |(((Finset.range (q.eval n)).filter fun i => h (G (List.replicate n false, i)) = true).card : ℚ) /
            ((q.eval n : ℕ) : ℚ) -
          ((Finset.univ.filter fun r : Fin n → Bool => h (List.ofFn r) = true).card : ℚ) /
            (2 : ℚ) ^ n| < (1 : ℚ) / 6

/-- Machines to circuits: a polynomial-time `R` with its first argument `x` fixed is
computed, on second arguments of length `|x|`, by a well-formed NAND circuit with at most
`|x| ^ d + d` gates, where `d` depends only on `R`. -/
def H3 : Prop :=
  ∀ R : (List Bool × List Bool) → Bool, ComplexityTheory.IsPolyTime R →
    ∃ d : ℕ, ∀ x : List Bool, ∃ (s : ℕ) (g : ℕ → ℕ × ℕ), s ≤ x.length ^ d + d ∧
      (∀ t, x.length < t → t ≤ x.length + s → (g t).1 < t ∧ (g t).2 < t) ∧
      ∀ (z : Fin x.length → Bool) (v : ℕ → Bool), v 0 = true →
        (∀ i : Fin x.length, v (i.val + 1) = z i) →
        (∀ t, x.length < t → t ≤ x.length + s → v t = !(v (g t).1 && v (g t).2)) →
        v (x.length + s) = R (x, List.ofFn z)

/-- A well-formed circuit has a run on every input. -/
lemma exists_run (k s : ℕ) (g : ℕ → ℕ × ℕ)
    (hg : ∀ t, k < t → t ≤ k + s → (g t).1 < t ∧ (g t).2 < t) (z : Fin k → Bool) :
    ∃ v : ℕ → Bool, v 0 = true ∧ (∀ i : Fin k, v (i.val + 1) = z i) ∧
      ∀ t, k < t → t ≤ k + s → v t = !(v (g t).1 && v (g t).2) := by
  induction s with
  | zero =>
    refine ⟨fun t => if t = 0 then true else if ht : t - 1 < k then z ⟨t - 1, ht⟩ else false,
      by simp, fun i => by simp, fun t h1 h2 => by omega⟩
  | succ s ih =>
    obtain ⟨v, hv0, hvz, hvg⟩ := ih fun t h1 h2 => hg t h1 (by omega)
    have hlt := hg (k + (s + 1)) (by omega) le_rfl
    refine ⟨Function.update v (k + (s + 1))
      (!(v (g (k + (s + 1))).1 && v (g (k + (s + 1))).2)), ?_, fun i => ?_, fun t h1 h2 => ?_⟩
    · rw [Function.update_of_ne (by omega), hv0]
    · rw [Function.update_of_ne (by have := i.isLt; omega), hvz]
    · rcases Nat.lt_or_ge t (k + (s + 1)) with h | h
      · have hlt' := hg t h1 h2
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), hvg t h1 (by omega)]
      · obtain rfl : t = k + (s + 1) := by omega
        rw [Function.update_self, Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]

/-- Two runs of a well-formed circuit on the same input agree on every wire up to the
output. -/
lemma run_unique (k s : ℕ) (g : ℕ → ℕ × ℕ)
    (hg : ∀ t, k < t → t ≤ k + s → (g t).1 < t ∧ (g t).2 < t) (z : Fin k → Bool)
    (v w : ℕ → Bool) (hv0 : v 0 = true) (hvz : ∀ i : Fin k, v (i.val + 1) = z i)
    (hvg : ∀ t, k < t → t ≤ k + s → v t = !(v (g t).1 && v (g t).2))
    (hw0 : w 0 = true) (hwz : ∀ i : Fin k, w (i.val + 1) = z i)
    (hwg : ∀ t, k < t → t ≤ k + s → w t = !(w (g t).1 && w (g t).2)) :
    ∀ t, t ≤ k + s → v t = w t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · rw [hv0, hw0]
    · rcases Nat.lt_or_ge k t with hkt | hkt
      · have hlt := hg t hkt ht
        rw [hvg t hkt ht, hwg t hkt ht, ih _ hlt.1 (by omega), ih _ hlt.2 (by omega)]
      · have h1 := hvz ⟨t - 1, by omega⟩
        have h2 := hwz ⟨t - 1, by omega⟩
        simp only [Nat.sub_add_cancel hpos] at h1 h2
        rw [h1, h2]

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2.H2 := by
  intro h1 h2 h3 R hR
  obtain ⟨d, hd⟩ := h3 R hR
  obtain ⟨q, G, hG, hq⟩ := h2 h1 d
  refine ⟨q, G, hG, fun x => ?_⟩
  obtain ⟨s, g, hs, hwf, hcomp⟩ := hd x
  obtain ⟨hpos, hlen, hfool⟩ := hq x.length
  exact ⟨hpos, hlen, hfool s g (fun r => R (x, r)) hs hwf hcomp⟩

end OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1
