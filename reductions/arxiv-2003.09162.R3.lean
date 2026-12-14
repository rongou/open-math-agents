import OMAStatements.S_arxiv_2003_09162

/-!
# Signed sums on ternary vertex colorings

Credit: @Deldor14. Source: Li, Ma, Shi, Wang and Wu, arXiv:2003.09162.
We use Tutte's lifting theorem (Diestel, Graph Theory, Theorem 6.3.3)
and character orthogonality for the flow polynomial at 3.

Each monochromatic edge contributes 2, each other edge contributes −1.
A critical graph gives a zero of this signed partition function, while
deleting any one factor gives a strictly positive sum. The proof of
deletion–contraction keeps the isolated vertex on the contracted side.
The remaining extremal problem H3 uses only ternary assignments and
integer weights, including on multigraphs.
-/

namespace OMA.R_arxiv_2003_09162_R3
open Finset OMA.S_arxiv_2003_09162

private theorem pin {V E : Type} [Fintype V] [DecidableEq V]
    (tail head : E → V) (e : E) (ne : tail e ≠ head e)
    (F : (V → ZMod 3) → ℤ) :
    (∑ c : V → ZMod 3, F (c ∘ merge tail head e)) =
      (∑ c, F c) + ∑ c, (if c (tail e) = c (head e) then (2 : ℤ) else -1) * F c := by
  let Q := fun c : V → ZMod 3 => if c (tail e) = c (head e) then F c else 0
  let h := head e
  have fixed (c : V → ZMod 3) :
      ∑ z : ZMod 3, Q (c + Pi.single h z) = F (c ∘ merge tail head e) := by
    rw [sum_eq_single (c (tail e) - c h)]
    · have eq : c + Pi.single h (c (tail e) - c h) = c ∘ merge tail head e := by
        funext x
        by_cases hx : x = head e
        · subst x; simp [h,merge]
        · simp [h,hx,merge]
      rw [eq]
      simp [Q,merge,ne]
    · intro z _ nz
      have n : c (tail e) ≠ c h + z := by
        intro he
        exact nz (by rw [he]; abel)
      simp [Q,h,ne,show c (tail e) ≠ c (head e) + z from n]
    · simp
  calc
    _ = ∑ c : V → ZMod 3, ∑ z : ZMod 3, Q (c + (Pi.single h z : V → ZMod 3)) := by exact sum_congr rfl fun c _ => (fixed c).symm
    _ = ∑ _ : ZMod 3, ∑ c, Q c := by
      rw [sum_comm]
      exact sum_congr rfl fun z _ => Equiv.sum_comp (Equiv.addRight (Pi.single h z : V → ZMod 3)) Q
    _ = 3 * ∑ c, Q c := by simp [ZMod.card]
    _ = _ := by
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun c _ => ?_
      unfold Q
      split <;> ring

private theorem erase_factor {E : Type} [Fintype E] [DecidableEq E] (e : E) (w : E → ℤ) :
    w e * (∏ i : {i : E // i ≠ e}, w i.val) = ∏ i, w i := by
  rw [← prod_subtype (univ.erase e) (fun i => by simp) w]
  exact mul_prod_erase _ _ (mem_univ e)

/-- Tutte lifting and detection of balance by testing all vertex potentials. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    (∃ z, IsNowhereZeroFlow tail head 3 z) ↔
    ∃ o : E → Bool, ∀ c : V → ZMod 3,
      (∑ e, (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e))) = 0

/-- Character orthogonality counts all modular orientations exactly. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (tail head : E → V),
    (∑ c : V → ZMod 3, ∏ e, if c (tail e) = c (head e) then (2 : ℤ) else -1) =
      3 ^ Fintype.card V * ((univ.filter (fun o : E → Bool => ∀ c : V → ZMod 3,
        (∑ e, (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e))) = 0)).card : ℤ)

/-- The remaining signed enumeration inequality. -/
def H3 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (tail head : E → V),
    7 ≤ Fintype.card V → (∀ e, tail e ≠ head e) →
    (∑ c : V → ZMod 3, ∏ e, if c (tail e) = c (head e) then (2 : ℤ) else -1) = 0 →
    (∀ e : E, 0 < ∑ c : V → ZMod 3,
      ∏ i : {i : E // i ≠ e}, if c (tail i.val) = c (head i.val) then (2 : ℤ) else -1) →
    Fintype.card E ≤ 3 * Fintype.card V - 8

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2003_09162.main := by
  intro lift count bound V E _ _ _ _ tail head ne critical size
  have zero : (∑ c : V → ZMod 3, ∏ e, if c (tail e) = c (head e) then (2 : ℤ) else -1) = 0 := by
    rw [count]
    have no := mt (lift V E tail head).mpr critical.2.1
    have empty : (univ.filter (fun o : E → Bool => ∀ c : V → ZMod 3,
        (∑ e, (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e))) = 0)) = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun o h => no ⟨o,(mem_filter.mp h).2⟩
    rw [empty,card_empty]
    simp
  refine bound V E tail head size ne zero ?_
  intro e
  let F := fun c : V → ZMod 3 => ∏ i : {i : E // i ≠ e},
    if c (tail i.val) = c (head i.val) then (2 : ℤ) else -1
  have rest : (∑ c : V → ZMod 3,
      (if c (tail e) = c (head e) then (2 : ℤ) else -1) * F c) = 0 := by
    refine Eq.trans (sum_congr rfl fun c _ => ?_) zero
    exact erase_factor e (fun i => if c (tail i) = c (head i) then (2 : ℤ) else -1)
  have eq := pin tail head e (ne e) F
  rw [rest,add_zero] at eq
  change 0 < ∑ c, F c
  rw [← eq]
  let I := {i : E // i ≠ e}
  let t := fun i : I => merge tail head e (tail i.val)
  let h := fun i : I => merge tail head e (head i.val)
  change 0 < ∑ c : V → ZMod 3, ∏ i : I, if c (t i) = c (h i) then (2 : ℤ) else -1
  rw [count]
  obtain ⟨o,ho⟩ := (lift V I t h).mp (critical.2.2 e)
  apply mul_pos (by positivity)
  apply Int.natCast_pos.mpr
  exact card_pos.mpr ⟨o,mem_filter.mpr ⟨mem_univ _,ho⟩⟩

end OMA.R_arxiv_2003_09162_R3
