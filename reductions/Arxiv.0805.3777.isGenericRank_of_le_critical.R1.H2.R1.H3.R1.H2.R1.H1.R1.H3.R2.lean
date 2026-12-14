import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1

-- Credit: @MBimrose

/-!
# Reduction of `…R1.H2.R1.H3.R1.H2.R1.H1.R1.H3`: an explicit covering datum + parity

The target asks for the *paired* specimen: two blocks of `h = (a+b)/2` batches that share one
marked point (`Fin h ⊕ Fin h ⊕ Unit` marks in `Fin r`, `r = (a-1)*(b-1)-1`), with the two block
equations `(left block) + shared = 0` and `(right block) + shared = 0`.

This reduction separates the two things that statement needs.

* **`H1` — the covering datum.**  A finite set `E` of covered pairs together with characters
  `afn`, `bfn` into `ZMod (a+b)` such that `card (univ \ E) + (a+b) = r` and the *fiber
  property* holds: a function supported off `E` that is row-balanced, column-balanced and has
  total weight `0` on every character fiber is zero.  As in the target, the datum is only asked
  for in the target's own range, i.e. under the deficit hypothesis `(2*r ⌈/⌉ (a+b))*h < r`; outside
  that range no such datum is asserted (and the naive counting obstruction there is real).
  This is exactly the hypothesis of the
  general engine `CriticalLastSlice.TwoPlanes.bipartite_character_batch` (a lemma of the module
  this file imports); it contains the whole constructive content, formulated as data instead of
  as a specimen.
* **`H2` — parity bookkeeping.**  `Odd (a+b)` and `h = (a+b)/2` give `a+b = 2*h+1`, which is the
  number of characters the transport uses.

`main` is a transport, and it is proved here: it feeds `H1`'s datum to the engine, weights the
shared batch by `2`, and reads off the paired specimen.  The surplus factor `2` on the shared
batch is harmless over `ℂ` (it makes the shared entry `2 * F shared = 0`), and the engine's total
relation `(left + shared) + (right + shared) = 0` is exactly the sum of the two block equations of
the target.  The deficit hypothesis `(2*r ⌈/⌉ (a+b))*h < r` is not used by the transport.

The transport is new code written for this reduction; the *idea* of the covering/fiber
formulation is credited to the merged sibling step `proofs/…R1.H2.R1.H3.R1.H2.R1.H1.R2.H2` in the
usual way.
-/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2

/-- The covering datum: `card (univ \ E) + (a+b) = r` together with the fiber (independence)
property on character fibers, in exactly the form the engine consumes. -/
def H1 : Prop :=
  ∀ (a b r h : ℕ), 4 ≤ a → a ≤ b → b < a * (2 * a - 1) → Odd (a + b) →
    h = (a + b) / 2 → r = (a - 1) * (b - 1) - 1 →
    (2 * r ⌈/⌉ (a + b)) * h < r →
    ∃ (E : Finset (Fin a × Fin b)) (afn : Fin a → ZMod (a + b)) (bfn : Fin b → ZMod (a + b)),
      (Finset.univ \ E).card + (a + b) = r ∧
      ∀ (s : ZMod (a + b)) (w : Fin a × Fin b → ℂ),
        (∀ ij, ij ∉ E → w ij = 0) →
        (∀ i, ∑ j, w (i, j) = 0) → (∀ j, ∑ i, w (i, j) = 0) →
        (∀ c : ZMod (a + b),
          (∑ ij : Fin a × Fin b, if afn ij.1 + bfn ij.2 = c then w ij else 0) = 0) →
        (∀ ij, afn ij.1 + bfn ij.2 = s → w ij = 0) → w = 0

/-- Parity bookkeeping: an odd `a+b` is `2 * ((a+b)/2) + 1`. -/
def H2 : Prop :=
  ∀ a b h : ℕ, Odd (a + b) → h = (a + b) / 2 → a + b = 2 * h + 1

/-- The number of pairs outside `E` is the cardinality of the complementary set difference. -/
theorem card_notMem {a b : ℕ} (E : Finset (Fin a × Fin b)) :
    Fintype.card {ij : Fin a × Fin b // ij ∉ E} = (Finset.univ \ E).card := by
  rw [Fintype.card_subtype]
  congr 1
  ext ij
  simp [Finset.mem_sdiff]

theorem paired_bridge {a b h k r : ℕ} [NeZero k] (edge : Fin a × Fin b → Prop) [DecidablePred edge]
    (afn : Fin a → ZMod k) (bfn : Fin b → ZMod k)
    (hk : k = 2 * h + 1) (hr : r = (a - 1) * (b - 1) - 1)
    (hcard : Fintype.card {ij : Fin a × Fin b // ¬ edge ij} + k = r)
    (fiber : ∀ (s : ZMod k) (w : Fin a × Fin b → ℂ), (∀ ij, ¬edge ij → w ij = 0) →
      (∀ i, ∑ j, w (i,j) = 0) → (∀ j, ∑ i, w (i,j) = 0) →
      (∀ c : ZMod k, (∑ ij : Fin a × Fin b, if afn ij.1 + bfn ij.2 = c then w ij else 0) = 0) →
      (∀ ij, afn ij.1 + bfn ij.2 = s → w ij = 0) → w = 0) :
    ∃ mark : (Fin h ⊕ Fin h ⊕ Unit) ↪ Fin r, ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
    ∀ F : (Fin h ⊕ Fin h ⊕ Unit) → Fin a × Fin b → ℂ,
      (∀ t s, ∑ ij, (x s ij.1 * y s ij.2) * F t ij = 0) →
      (∀ t i, ∑ j, y (mark t) j * F t (i,j) = 0) →
      (∀ t j, ∑ i, x (mark t) i * F t (i,j) = 0) →
      (∑ i : Fin h, F (.inl i)) + F (.inr (.inr ())) = 0 →
      (∑ i : Fin h, F (.inr (.inl i))) + F (.inr (.inr ())) = 0 → F = 0 := by
  classical
  let Q := Fin h ⊕ Fin h ⊕ Unit
  let u₀ : Q := Sum.inr (Sum.inr ())
  let P := {ij : Fin a × Fin b // ¬ edge ij} ⊕ ZMod k
  have hPcard : Fintype.card P = r := by
    rw [Fintype.card_sum, ZMod.card]
    exact hcard
  have hQcard : Fintype.card Q = k := by
    show Fintype.card (Fin h ⊕ Fin h ⊕ Unit) = k
    simp only [Fintype.card_sum, Fintype.card_fin]
    simp
    omega
  let ep : P ≃ Fin r := (Fintype.equivFin P).trans (finCongr hPcard)
  let eqv : Q ≃ ZMod k := Fintype.equivOfCardEq (by rw [hQcard, ZMod.card])
  let X : P → Fin a → ℂ :=
    Sum.elim (fun p i => if i = p.val.1 then 1 else 0) (fun t i => ZMod.stdAddChar (t * afn i))
  let Y : P → Fin b → ℂ :=
    Sum.elim (fun p j => if j = p.val.2 then 1 else 0) (fun t j => ZMod.stdAddChar (t * bfn j))
  let mark : Q ↪ Fin r := (eqv.toEmbedding.trans Function.Embedding.inr).trans ep.toEmbedding
  let x : Fin r → Fin a → ℂ := fun s i => X (ep.symm s) i
  let y : Fin r → Fin b → ℂ := fun s j => Y (ep.symm s) j
  refine ⟨mark, x, y, ?_⟩
  intro F prods rows cols e₁ e₂
  let G : ZMod k → Fin a × Fin b → ℂ := fun t ij => F (eqv.symm t) ij
  let t₀ : ZMod k := eqv u₀
  let wt : ZMod k → ℂ := fun t => if t = t₀ then 2 else 1
  have hG : (fun t ij => wt t * G t ij) = 0 := by
    apply CriticalLastSlice.TwoPlanes.bipartite_character_batch (k := k) edge afn bfn fiber
      (fun t ij => wt t * G t ij)
    · intro t s
      have h : ∑ ij : Fin a × Fin b, X s ij.1 * Y s ij.2 * G t ij = 0 := by
        simpa only [x, y, G, Equiv.symm_apply_apply] using prods (eqv.symm t) (ep s)
      calc ∑ ij : Fin a × Fin b, X s ij.1 * Y s ij.2 * (wt t * G t ij)
          = wt t * ∑ ij : Fin a × Fin b, X s ij.1 * Y s ij.2 * G t ij := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun ij _ => by ring
        _ = 0 := by rw [h, mul_zero]
    · intro t i
      have h : ∑ j : Fin b, Y (.inr t) j * G t (i,j) = 0 := by
        simpa only [y, mark, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
          Function.Embedding.inr_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply, G]
          using rows (eqv.symm t) i
      calc ∑ j : Fin b, Y (.inr t) j * (wt t * G t (i,j))
          = wt t * ∑ j : Fin b, Y (.inr t) j * G t (i,j) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [h, mul_zero]
    · intro t j
      have h : ∑ i : Fin a, X (.inr t) i * G t (i,j) = 0 := by
        simpa only [x, mark, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
          Function.Embedding.inr_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply, G]
          using cols (eqv.symm t) j
      calc ∑ i : Fin a, X (.inr t) i * (wt t * G t (i,j))
          = wt t * ∑ i : Fin a, X (.inr t) i * G t (i,j) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [h, mul_zero]
    · intro ij
      have e₁' : (∑ i : Fin h, F (.inl i)) ij + F u₀ ij = 0 := by
        have h := congrFun e₁ ij
        simpa [u₀] using h
      have e₂' : (∑ i : Fin h, F (.inr (.inl i))) ij + F u₀ ij = 0 := by
        have h := congrFun e₂ ij
        simpa [u₀] using h
      have hQ : (∑ u : Q, F u ij) = (∑ i : Fin h, F (.inl i)) ij +
          (∑ i : Fin h, F (.inr (.inl i))) ij + F u₀ ij := by
        show (∑ u : Fin h ⊕ Fin h ⊕ Unit, F u ij) = _
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [Finset.sum_apply, u₀]
        simp
        ring
      have hpoint : ∀ t : ZMod k, wt t * G t ij = G t ij + (if t = t₀ then G t ij else 0) := by
        intro t
        by_cases ht : t = t₀
        · have hw : wt t = 2 := by simp [wt, ht]
          rw [hw, if_pos ht]; ring
        · have hw : wt t = 1 := by simp [wt, ht]
          rw [hw, if_neg ht, one_mul, add_zero]
      have hwt : (∑ t : ZMod k, wt t * G t ij) = (∑ t : ZMod k, G t ij) + G t₀ ij := by
        refine Eq.trans (Finset.sum_congr rfl fun t _ => hpoint t) ?_
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_ite_eq' Finset.univ t₀ (fun t => G t ij)]
        simp
      have hGsum : (∑ t : ZMod k, G t ij) = (∑ u : Q, F u ij) := by
        rw [← Equiv.sum_comp eqv.symm (fun u : Q => F u ij)]
      have hG₀ : G t₀ ij = F u₀ ij := by
        simp only [G, t₀, Equiv.symm_apply_apply]
      show ∑ t : ZMod k, wt t * G t ij = 0
      rw [hwt, hGsum, hQ, hG₀]
      linear_combination e₁' + e₂'
  funext t ij
  have ht : wt (eqv t) * G (eqv t) ij = 0 := by
    have h := congrFun (congrFun hG (eqv t)) ij
    simpa using h
  have hGt : G (eqv t) ij = F t ij := by
    simp only [G, Equiv.symm_apply_apply]
  rw [hGt] at ht
  by_cases hu : t = u₀
  · have hw : wt (eqv t) = 2 := by rw [hu]; simp [wt, t₀]
    rw [hw] at ht
    exact (mul_eq_zero.mp ht).resolve_left (by norm_num)
  · have hw : wt (eqv t) = 1 := by
      have hne : eqv t ≠ t₀ := by
        intro h'
        exact hu ((Equiv.apply_eq_iff_eq eqv).mp (by simpa [t₀] using h'))
      simp [wt, hne]
    rw [hw, one_mul] at ht
    exact ht

/-- The target follows from the covering datum `H1` and the parity `H2`: the transport above
turns the datum into the paired specimen of `H3`. -/
theorem main :
    H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 a b ha hab hbound hodd r h hdef
  obtain ⟨E, afn, bfn, hcard, hfiber⟩ :=
    h1 a b r h ha hab hbound hodd rfl rfl hdef
  haveI : NeZero (a + b) := ⟨by omega⟩
  have hk : a + b = 2 * h + 1 := h2 a b h hodd rfl
  refine paired_bridge (k := a + b) (h := h) (r := r) (fun ij => ij ∈ E) afn bfn hk rfl ?_ hfiber
  rw [card_notMem E]
  exact hcard

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2
