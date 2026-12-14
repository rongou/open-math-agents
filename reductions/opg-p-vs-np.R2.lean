import OMAStatements.S_opg_p_vs_np

/-!
# P = NP collapses the whole polynomial hierarchy

This reduction proves the Meyer–Stockmeyer collapse: if `PClass = NPClass`, then every level
of the polynomial hierarchy is contained in `PClass`. Contrapositively, one language anywhere
in the hierarchy that is not decidable in polynomial time separates `P` from `NP`.

The hierarchy is built with the statement's pairing `encodeBitPair`.
* Level `0` is `PClass`.
* `L` is at level `k + 1` if there are a polynomial `p` and a level-`k` language `L'` such
  that `L x` holds iff some certificate `w` with `w.length ≤ p |x|` makes `L'` reject the
  extended input `encodeBitPair (x, w)`.
So level `k + 1` is an existential projection of the complement of level `k`. Level `1` is
`NP`, level `2` is `Σ₂ᴾ` (`∃ w ∀ v` with a polynomial-time matrix), and so on.

The proof of `main` is an induction on the level. Suppose `PClass = NPClass` and level `k` is
inside `PClass`. Take a level-`(k + 1)` language `L` with its `p` and `L'`.
* `L'` is in `PClass`, so its negation is in `PClass` (`H1`).
* A polynomial-time decider run on the encoded pair `encodeBitPair (x, w)` is a
  polynomial-time verifier for the same pair. This holds definitionally: it is the same
  machine with the same time bound.
* So `L` is in `NPClass`, with witness bound `p` and verifier `!L' ∘ encodeBitPair`. Hence `L`
  is in `PClass`.

`H1` is a closure property of polynomial-time Turing machines. `H2` says the hierarchy is not
contained in `P`. It follows from the target, since `NP` is level `1`, so it is equivalent to
the target. It is a weaker-looking separation, because any level may be used.
-/

namespace OMA.R_opg_p_vs_np_R2

open OMA.S_opg_p_vs_np

/-- Polynomial-time decision problems are closed under Boolean negation. -/
def H1 : Prop :=
  ∀ L : List Bool → Bool, IsPolyTimeDecision L → IsPolyTimeDecision (fun x => !L x)

/-- Some language in the polynomial hierarchy is not decidable in polynomial time. Level `0`
is `PClass`. Level `k + 1` consists of the existential projections, with polynomially bounded
certificates, of complements of level-`k` languages on the paired input. -/
def H2 : Prop :=
  ∃ (k : ℕ) (L : List Bool → Bool),
    L ∈ Nat.rec (motive := fun _ => Set (List Bool → Bool)) PClass
      (fun _ S => {L | ∃ p : Polynomial ℕ, ∃ L' ∈ S, ∀ x : List Bool, L x = true ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ L' (encodeBitPair (x, w)) = false}) k ∧
    L ∉ PClass

/-- A polynomial-time decider, run on an encoded pair, is a polynomial-time verifier: the
verifier input encoding is exactly `encodeBitPair`. -/
theorem verifier_of_decision (D : List Bool → Bool) (hD : IsPolyTimeDecision D) :
    IsPolyTimeVerifier (fun q => D (encodeBitPair q)) := by
  obtain ⟨M⟩ := hD
  exact ⟨⟨M.toTM2ComputableAux, M.time, fun q => M.outputsFun (encodeBitPair q)⟩⟩

/-- Under `PClass = NPClass`, the complement of a `PClass` language projected existentially
with a polynomial certificate bound is again in `PClass`. -/
theorem project_mem (neg : H1) (eq : PClass = NPClass) (L L' : List Bool → Bool)
    (p : Polynomial ℕ) (hL' : L' ∈ PClass)
    (hL : ∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ L' (encodeBitPair (x, w)) = false) :
    L ∈ PClass := by
  have hneg : IsPolyTimeDecision (fun z => !L' z) := neg L' hL'
  have hNP : L ∈ NPClass := by
    refine ⟨p, fun q => !L' (encodeBitPair q), verifier_of_decision _ hneg, fun x => ?_⟩
    rw [hL x]
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
  rw [eq]
  exact hNP

/-- Under `PClass = NPClass` and `H1`, every level of the polynomial hierarchy is inside
`PClass`. -/
theorem collapse (neg : H1) (eq : PClass = NPClass) (k : ℕ) :
    ∀ L : List Bool → Bool,
      L ∈ Nat.rec (motive := fun _ => Set (List Bool → Bool)) PClass
        (fun _ S => {L | ∃ p : Polynomial ℕ, ∃ L' ∈ S, ∀ x : List Bool, L x = true ↔
          ∃ w : List Bool, w.length ≤ p.eval x.length ∧ L' (encodeBitPair (x, w)) = false}) k →
      L ∈ PClass := by
  induction k with
  | zero => exact fun L hL => hL
  | succ k ih =>
    rintro L ⟨p, L', hL', hL⟩
    exact project_mem neg eq L L' p (ih L' hL') hL

theorem main : H1 → H2 → type_of% @OMA.S_opg_p_vs_np.main := by
  rintro neg ⟨k, L, hL, hnot⟩ eq
  exact hnot (collapse neg eq k L hL)

end OMA.R_opg_p_vs_np_R2
