import OMAReductions.R_ComplexityTheory_P_ne_NP_R2

/-! Streaming hardness from a time lower bound for any NP relation with linear witnesses.

H1 is the open part. It says that some polynomial-time relation R has no procedure
that decides whether x has an R-witness of length at most |x| in time polynomial in
|x| + 2^t whenever 3|x| ≤ t^4 and 16 ≤ t. The input carries t in unary and an explicit
pad of 2^t bits, so this is a lower bound of the form 2^(O(n^(1/4))) for one language
in NP whose witnesses are no longer than its instances. It follows from the dense
3-SAT bound of the reduction R3 of the same step (take R to be its clause check and
cut its pad), hence from the exponential time hypothesis, and it implies P ≠ NP.

H2 is the generic compilation, meant to be proved. From R it builds an evaluator whose
short-code tables are a flag followed by the self-delimiting copy of x: a code is the
self-delimiting copy of x followed by a witness, and the flag is the value of R on
them. A one-pass recognizer for these tables, run on the table that a polynomial-time
encoder writes with the help of the pad, decides the witness question in polynomial time.
-/

-- Credit: @Sy-Zhang
-- The streaming target is due to @NotoriousPyro. The reduction R3 of the same step,
-- by @davidNbreslauer, has this shape for dense 3-SAT.

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4

open ComplexityTheory

/-- Some polynomial-time relation with witnesses no longer than the instance has no
decision procedure that is polynomial-time on the padded inputs. All other inputs
are outside the promise. -/
def H1 : Prop :=
  ∃ R : (List Bool × List Bool) → Bool, IsPolyTime R ∧
    ¬ ∃ test : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime test ∧
      ∀ t : ℕ, 16 ≤ t → ∀ x : List Bool, 3 * x.length ≤ t ^ 4 →
        (test ((List.replicate t false, List.replicate (2 ^ t) false), x) = true ↔
          ∃ w : List Bool, w.length ≤ x.length ∧ R (x, w) = true)

/-- Every polynomial-time relation has an evaluator such that a bounded one-pass
recognizer of its short-code tables yields a polynomial-time decision procedure
for the witness question on the padded inputs. -/
def H2 : Prop :=
  ∀ R : (List Bool × List Bool) → Bool, IsPolyTime R →
    ∃ eval : (List Bool × List Bool) → Bool, IsPolyTime eval ∧
      ((∃ (init : List Bool → List Bool)
          (step : (List Bool × Bool) → List Bool) (out : List Bool → Bool) (k : ℕ),
          IsPolyTime init ∧ IsPolyTime step ∧ IsPolyTime out ∧
        (∀ (n : ℕ) (initialBits : List Bool), initialBits.length ≤ 2 ^ n →
          (initialBits.foldl (fun s b => step (s, b)) (init (List.replicate n false))).length ≤
              (n + 1) ^ k + k) ∧
          ∀ (n : ℕ) (table : List Bool), table.length = 2 ^ n →
            (out (table.foldl (fun s b => step (s, b)) (init (List.replicate n false))) = true ↔
              ∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
                ∀ addr : List Bool, addr.length = n →
                  eval (code, addr) =
                    (table[addr.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false)) →
        ∃ test : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime test ∧
          ∀ t : ℕ, 16 ≤ t → ∀ x : List Bool, 3 * x.length ≤ t ^ 4 →
            (test ((List.replicate t false, List.replicate (2 ^ t) false), x) = true ↔
              ∃ w : List Bool, w.length ≤ x.length ∧ R (x, w) = true))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2.H3 := by
  rintro ⟨R, relationTime, hard⟩ compile
  obtain ⟨eval, evalTime, decide⟩ := compile R relationTime
  exact ⟨eval, evalTime, fun streaming => hard (decide streaming)⟩

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4
