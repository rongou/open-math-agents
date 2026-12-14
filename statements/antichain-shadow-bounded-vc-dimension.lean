import Mathlib

namespace OMA.S_antichain_shadow_bounded_vc_dimension

/-- The `d`-shadow `∂_d 𝒜` of a family `𝒜` of subsets of `[n]`: the `d`-element
subsets of `[n]` contained in some member of `𝒜` (source: arXiv:2611.24505, §1). -/
def shadow (n d : ℕ) (𝒜 : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  𝒜.biUnion (fun A => A.powerset.filter (fun t => t.card = d))

/-- `S` is shattered by `𝒜` if every subset of `S` equals the trace `A ∩ S`
of some member `A ∈ 𝒜` (source: arXiv:2611.24505, §1). -/
def Shattered (n : ℕ) (𝒜 : Finset (Finset (Fin n))) (S : Finset (Fin n)) : Prop :=
  𝒜.image (fun A => A ∩ S) = S.powerset

/-- Conjecture 4.1 of Zhao–Ge, "Katona's Shadow Equality Persists under Bounded
VC-Dimension" (arXiv:2611.24505, Section 4).

Reading decisions (recorded per the formalize rules):
- Families are finite: `𝒜 : Finset (Finset (Fin n))`, ground set `[n]` as `Fin n`.
- "VC-dimension at most `d`" is stated as the shattered-set bound
  `∀ S, Shattered 𝒜 S → S.card ≤ d` (equivalent to the source's "largest size of a
  shattered set is at most `d`").
- The source's two questions ("Is it true that |𝒜| ≤ |∂_d 𝒜|? Is equality attained only
  when 𝒜 = (Q choose r) with |Q| = r+d and r > d?") are stated as the conjunction of the
  inequality and the full equality classification of Conjecture 4.1: equality holds iff
  𝒜 is the complete layer of all `r`-element subsets of some `Q ⊆ [n]` with `|Q| = r + d`
  and `r > d`.
- The equality case `𝒜 = (Q choose r)` is encoded as `𝒜 = (Finset.univ : Finset (Finset
  (Fin n))).filter (·.card = r) ∧ r + d = n`: a family of subsets of `Fin n` equal to the
  complete layer on `Q` forces `Q = univ` (every `r`-subset of `Q` lies in `𝒜 ⊆ 2^[n]`, and
  any element of `[n] \ Q` together with `r` points of `Q` — nonempty since `r > d ≥ 1` —
  would form an `r`-subset not contained in `Q`), and then `|Q| = r + d` becomes `r + d = n`.
- The source's `d ≥ 1` is the hypothesis `1 ≤ d`; `n` is an arbitrary integer (`ℕ`).
- The theorem body is left unproved: this is a statement, not a proof. -/
theorem main :
    ∀ (n d : ℕ) (hd : 1 ≤ d) (𝒜 : Finset (Finset (Fin n))),
      𝒜.Nonempty →
      (∀ A B, A ∈ 𝒜 → B ∈ 𝒜 → A ⊆ B → A = B) →
      (∀ S, Shattered n 𝒜 S → S.card ≤ d) →
      (∀ A ∈ 𝒜, d + 1 ≤ A.card) →
      𝒜.card ≤ (shadow n d 𝒜).card ∧
        (𝒜.card = (shadow n d 𝒜).card →
          ∃ r, 𝒜 = Finset.univ.filter (fun s : Finset (Fin n) => s.card = r) ∧
            d < r ∧ r + d = n) := by
  sorry

end OMA.S_antichain_shadow_bounded_vc_dimension
