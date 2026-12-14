-- Credit: @MBimrose
import OMAStatements.S_arxiv_2403_19573

/-!
# R2: a four-step reduction of `arxiv-2403.19573`

`reductions/arxiv-2403.19573.R1.lean` reduces the pinned target to three hypotheses
`main : H1 → H2 → H3 → target`, where the middle hypothesis `H2` bundles two claims:
equal stable-principal-specialization counts force

* (a) the same **order** `m = n`, and
* (b) a **spider presentation** of the other tree with the same number of arms.

R2 separates them.  The order claim becomes its own hypothesis `H4`, whose proof already
exists and is committed outside the reduction tree (see below), and `H2` keeps only the
presentation claim.  Hence on merge the row's open content is `H2` alone:

    main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2403.19573.main

**Direction of the implication.**  `H2` and `H4` together give R1's `H2`: the presentation
witness comes from `H2`, and the order equality `m = n` comes from `H4` (consistently with
`arm_carrier_order`, R1's lemma, copied verbatim below).  So discharging `H2` and `H4`
discharges R1's `H2`, and hence R1's `main` — the theorem `main` proved below.  The converse
does not hold globally: R1's `H2` constrains the order only when one side is a large spider,
while `H4` is a statement about all finite trees, and that is exactly why the order half is
kept as its own hypothesis instead of being folded back into `H2`.  The split is genuine:
`H4` mentions no spider, no arm count and no `75`-vertex hypothesis, and `H2` concludes no
order.  No helper lemma is declared here: a reduction file may declare only `H`-definitions
together with R1's two local lemmas, both copied verbatim.

**Status of `H4`.**  `H4` is the statement of the theorem `G10Order.order_recovery`, which
lives in this repository at the path `proofs/arxiv-2403.19573.order_recovery.lean` (953 lines,
md5 `01d8188de799b192bf96b6899fb929a2`, reproducible with
`md5sum proofs/arxiv-2403.19573.order_recovery.lean`); the same content is also present at
`OMAStatements/S_arxiv_2403_19573_Order.lean` with the identical md5.  That file contains,
besides `order_recovery`, the variant `order_recovery_aux` (the same statement without the
`IsTree` hypotheses) and the lemmas `principalCoeff_ne_of_ne_order` and
`order_eq_of_forestRational_eq`.  A reduction file may import the pinned statement and Mathlib
only, and may declare only `H`-definitions, so that proof cannot be imported or inlined here —
which is exactly why the order half is a separate hypothesis.  It is discharged on merge.  `H4` is not a restatement of the whole problem: it
carries no presentation content and no `nonempty (G ≃g H)` conclusion.

**Related literature for `H4`** (a cross-check, not our proof): arXiv:2403.19573v3, Theorem 16,
together with the identity at the end of its §5, `P_G(q) = X_G(q,q²,q³,…)`, gives at `q = 1`
pole order `|V(G)|` for every finite graph — the same conclusion, by the published route.

**`H2`, the residual.**  It is the arm half of R1's `H2` and belongs to the lane of PR
#185683 (`arxiv-2403.19573.R1.H2`); this file does not restate or weaken it.  `H1` (`H3`) is
R1's first (third) hypothesis verbatim, unchanged.

Definitions (`model`, the weight `(∑ v, (c v).val) + 1 = d`, the hypotheses `3 ≤ r`,
`Monotone`, `0 < a i`, `75 ≤ 1 + ∑ i, a i`) and the two lemmas `transport_weight_card`,
`arm_carrier_order` are R1's, copied verbatim: files under `proofs/` are not lake modules,
and R1 is not importable from a reduction.
-/

open SimpleGraph
open OMA.S_arxiv_2403_19573
namespace OMA.R_arxiv_2403_19573_R2

/-- Recover the sorted positive arm lengths with order and number of arms fixed.
(R1's `H1`, verbatim.) -/
def H1 : Prop :=
  let model (r : ℕ) (a : Fin r → ℕ) : SimpleGraph (Option (Σ i, Fin (a i))) :=
    SimpleGraph.fromRel (fun u v =>
      (∃ (i : Fin r) (p : Fin (a i)), p.val = 0 ∧ u = none ∧ v = some ⟨i,p⟩) ∨
      (∃ (i : Fin r) (p q : Fin (a i)), p.val + 1 = q.val ∧ u = some ⟨i,p⟩ ∧ v = some ⟨i,q⟩))
  let count (r : ℕ) (a : Fin r → ℕ) (d : ℕ) :=
    Nat.card {c : (model r a).Coloring (Fin (d+1)) // (∑ v, (c v).val) + 1 = d}
  ∀ (r : ℕ) (a b : Fin r → ℕ), 3 ≤ r → Monotone a → Monotone b →
    (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∑ i, a i) = ∑ i, b i →
    75 ≤ 1 + ∑ i, a i → (∀ d, count r a d = count r b d) → a = b

/-- **The presentation half alone**: from a large spider `G`, the other tree `H` of a pair with
equal count sequences has a spider presentation with the same number of arms.  This is R1's
`H2` with the order conjunct `m = n` REMOVED — that half is `H4` — and nothing else changed:
same hypotheses in the same order, and the conclusion is exactly R1's `∃ b, Monotone b ∧
(∀ i, 0 < b i) ∧ Nonempty (H ≃g model r b)`.  OPEN. -/
def H2 : Prop :=
  let model (r : ℕ) (a : Fin r → ℕ) : SimpleGraph (Option (Σ i, Fin (a i))) :=
    SimpleGraph.fromRel (fun u v =>
      (∃ (i : Fin r) (p : Fin (a i)), p.val = 0 ∧ u = none ∧ v = some ⟨i,p⟩) ∨
      (∃ (i : Fin r) (p q : Fin (a i)), p.val + 1 = q.val ∧ u = some ⟨i,p⟩ ∧ v = some ⟨i,q⟩))
  ∀ (m n : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)), G.IsTree → H.IsTree →
    ∀ (r : ℕ) (a : Fin r → ℕ), 3 ≤ r → Monotone a → (∀ i, 0 < a i) →
    75 ≤ 1 + ∑ i, a i → Nonempty (G ≃g model r a) →
    (∀ d, principalCoeff G d = principalCoeff H d) →
    ∃ b : Fin r → ℕ, Monotone b ∧ (∀ i, 0 < b i) ∧ Nonempty (H ≃g model r b)

/-- Distinguish pairs for which neither tree has a spider presentation of order at least 75.
(R1's `H3`, verbatim.) -/
def H3 : Prop :=
  let model (r : ℕ) (a : Fin r → ℕ) : SimpleGraph (Option (Σ i, Fin (a i))) :=
    SimpleGraph.fromRel (fun u v =>
      (∃ (i : Fin r) (p : Fin (a i)), p.val = 0 ∧ u = none ∧ v = some ⟨i,p⟩) ∨
      (∃ (i : Fin r) (p q : Fin (a i)), p.val + 1 = q.val ∧ u = some ⟨i,p⟩ ∧ v = some ⟨i,q⟩))
  let large {s : ℕ} (T : SimpleGraph (Fin s)) : Prop :=
    ∃ (r : ℕ) (a : Fin r → ℕ), 3 ≤ r ∧ Monotone a ∧
      (∀ i, 0 < a i) ∧ 75 ≤ 1 + ∑ i, a i ∧ Nonempty (T ≃g model r a)
  ∀ (m n : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)), G.IsTree → H.IsTree →
    ¬ large G → ¬ large H → (∀ d, principalCoeff G d = principalCoeff H d) → Nonempty (G ≃g H)

/-- **The order half, as a hypothesis**: equal count sequences force equal order, for every
pair of finite trees.  PROVED outside this file by `G10Order.order_recovery`
(`proofs/arxiv-2403.19573.order_recovery.lean`, md5 `01d8188de799b192bf96b6899fb929a2`;
lake copy `OMAStatements/S_arxiv_2403_19573_Order.lean`), and discharged on merge.  No spider,
no arm count, no `75`-vertex hypothesis — it is the order component alone of R1's `H2`. -/
def H4 : Prop :=
  ∀ (m n : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)), G.IsTree → H.IsTree →
    (∀ d, principalCoeff G d = principalCoeff H d) → m = n

/-- An isomorphism reindexes the entire coloring fiber, including its weight constraint.
(R1's lemma, verbatim.) -/
theorem transport_weight_card {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : ℕ) :
    Nat.card {c : G.Coloring (Fin (d+1)) // (∑ v, (c v).val) + 1 = d} =
    Nat.card {c : H.Coloring (Fin (d+1)) // (∑ v, (c v).val) + 1 = d} := by
  apply Nat.card_congr
  let p := SimpleGraph.coloringCongr e (Equiv.refl (Fin (d+1)))
  apply p.subtypeEquiv
  intro c
  change ((∑ v, (c v).val) + 1 = d) ↔ ((∑ w, (c (e.symm w)).val) + 1 = d)
  have he : (∑ w, (c (e.symm w)).val) = ∑ v, (c v).val :=
    Equiv.sum_comp e.symm.toEquiv (fun v => (c v).val)
  rw [he]

/-- (R1's lemma, verbatim.)  A spider presentation fixes the order of its carrier. -/
theorem arm_carrier_order {m r : ℕ} (a : Fin r → ℕ) (e : Fin m ≃ Option (Σ i, Fin (a i))) :
    m = 1 + ∑ i, a i := by
  simpa [Fintype.card_sigma, Nat.add_comm] using Fintype.card_congr e

/-- **R2's main**: the pinned target from R1's `H1`, the WEAKER `H2` above, `H3`, and the
order half `H4`.  The only change against R1's `main` is that the order `m = n` comes from
`H4` instead of from `H2`, so `H2` keeps the presentation content alone. -/
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2403_19573.main := by
  intro recover recognize residual order_proof m n G H treeG treeH counts
  let model (r : ℕ) (a : Fin r → ℕ) : SimpleGraph (Option (Σ i, Fin (a i))) :=
    SimpleGraph.fromRel (fun u v =>
      (∃ (i : Fin r) (p : Fin (a i)), p.val = 0 ∧ u = none ∧ v = some ⟨i,p⟩) ∨
      (∃ (i : Fin r) (p q : Fin (a i)), p.val + 1 = q.val ∧ u = some ⟨i,p⟩ ∧ v = some ⟨i,q⟩))
  let large {s : ℕ} (T : SimpleGraph (Fin s)) : Prop :=
    ∃ (r : ℕ) (a : Fin r → ℕ), 3 ≤ r ∧ Monotone a ∧
      (∀ i, 0 < a i) ∧ 75 ≤ 1 + ∑ i, a i ∧ Nonempty (T ≃g model r a)
  have from_spider {u v : ℕ} (P : SimpleGraph (Fin u)) (Q : SimpleGraph (Fin v))
      (pT : P.IsTree) (qT : Q.IsTree) (pL : large P)
      (eq : ∀ d, principalCoeff P d = principalCoeff Q d) : Nonempty (P ≃g Q) := by
    obtain ⟨r,a,hr,ma,pa,order,⟨e⟩⟩ := pL
    obtain ⟨b,mb,pb,⟨f⟩⟩ := recognize u v P Q pT qT r a hr ma pa order ⟨e⟩ eq
    have aN := arm_carrier_order a e.toEquiv
    have bN := arm_carrier_order b f.toEquiv
    have uv : u = v := order_proof u v P Q pT qT eq
    have same : (∑ i, a i) = ∑ i, b i := by omega
    have same_counts (d : ℕ) :
        Nat.card {c : (model r a).Coloring (Fin (d+1)) // (∑ x, (c x).val) + 1 = d} =
        Nat.card {c : (model r b).Coloring (Fin (d+1)) // (∑ x, (c x).val) + 1 = d} :=
      (transport_weight_card e d).symm.trans ((eq d).trans (transport_weight_card f d))
    have matched : a = b := recover r a b hr ma mb pa pb same order same_counts
    subst b
    exact ⟨e.trans f.symm⟩
  by_cases gL : large G
  · exact from_spider G H treeG treeH gL counts
  by_cases hL : large H
  · obtain ⟨e⟩ := from_spider H G treeH treeG hL (fun d => (counts d).symm)
    exact ⟨e.symm⟩
  exact residual m n G H treeG treeH gL hL counts

end OMA.R_arxiv_2403_19573_R2
