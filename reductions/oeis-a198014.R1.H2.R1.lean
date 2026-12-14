import OMAReductions.R_oeis_a198014_R1
import Mathlib

/-! Count the classes with full corner symmetry by six initial values and a six-step recurrence. -/

-- Source: reductions/oeis-a198014.R1.lean
namespace OMA.R_oeis_a198014_R1_H2_R1
open OMA.S_oeis_a198014
open scoped Pointwise

private noncomputable def symm (n : ℕ) (c : Classes (boundary n)) :
    Subgroup (Equiv.Perm (Fin 2)) := by
  classical
  let M := c.out.val
  let d := if h : ∃ z ∈ outside M, boundaryWord M z = boundary n ∨
      boundaryWord M z = (boundary n).reverse then Classical.choose h else M.root
  let corners (i : Fin 2) : Set (Fin M.size) :=
    let j := (2*n+1)*i.val
    let k := if boundaryWord M d = boundary n then j else (boundary n).length-2-j
    let z := (face M ^ k) d
    {z,M.flip z}
  let D : Subgroup (Equiv.Perm (Fin M.size)) :=
    Subgroup.centralizer {M.flip} ⊓
    (MulAction.stabilizer (ConjAct (Equiv.Perm (Fin M.size)))
      ({M.turn,M.turn⁻¹} : Set _)).comap
      (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
    MulAction.stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M}
  exact Subgroup.closure {s | ∃ h ∈ D, ∀ i, h • corners i = corners (s i)}

private def expected (n : ℕ) : ℕ :=
  match n % 6 with
    | 0 => 12*(n/6)
    | 1 => 6*(n/6)+1
    | 2 => 12*(n/6)+4
    | 3 => 6*(n/6)+4
    | 4 => 12*(n/6)+7
    | _ => 6*(n/6)+6

private theorem perm2_cases (g : Equiv.Perm (Fin 2)) :
    g = 1 ∨ g = Equiv.swap 0 1 := by
  revert g; decide

private theorem conj_eq (g : Equiv.Perm (Fin 2)) :
    (Equiv.swap (0 : Fin 2) 1 * g)⁻¹ * g = Equiv.swap 0 1 := by
  revert g; decide

private theorem fixed_iff (H : Subgroup (Equiv.Perm (Fin 2)))
    (q : Equiv.Perm (Fin 2) ⧸ H) :
    q ∈ MulAction.fixedBy (Equiv.Perm (Fin 2) ⧸ H) (Equiv.swap (0 : Fin 2) 1) ↔ H = ⊤ := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [MulAction.mem_fixedBy, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, conj_eq]
  constructor
  · intro hs
    rw [eq_top_iff]
    intro x _
    rcases perm2_cases x with rfl | rfl
    · exact H.one_mem
    · exact hs
  · intro h
    rw [h]
    exact Subgroup.mem_top _

private theorem only_coset {H : Subgroup (Equiv.Perm (Fin 2))} (ht : H = ⊤)
    (q : Equiv.Perm (Fin 2) ⧸ H) :
    (QuotientGroup.mk (1 : Equiv.Perm (Fin 2)) : Equiv.Perm (Fin 2) ⧸ H) = q := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [QuotientGroup.eq, ht]
  exact Subgroup.mem_top _

private theorem card_fixed {C : Type*} (S : C → Subgroup (Equiv.Perm (Fin 2))) :
    Nat.card (Σ c, MulAction.fixedBy (Equiv.Perm (Fin 2) ⧸ S c) (Equiv.swap (0 : Fin 2) 1))
      = Nat.card {c // S c = ⊤} := by
  apply Nat.card_congr
  exact
    { toFun := fun z => ⟨z.1, (fixed_iff (S z.1) z.2.1).1 z.2.2⟩
      invFun := fun c => ⟨c.1, ⟨QuotientGroup.mk (1 : Equiv.Perm (Fin 2)),
        (fixed_iff (S c.1) _).2 c.2⟩⟩
      left_inv := by
        rintro ⟨c, q, hq⟩
        have h := (fixed_iff (S c) q).1 hq
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext (only_coset h q)))
      right_inv := fun c => rfl }

private noncomputable def total (n : ℕ) : ℕ :=
  Nat.card {c : Classes (boundary n) // symm n c = ⊤}

private lemma step (n : ℕ) :
    expected (n + 6) = expected n + (if n % 2 = 0 then 12 else 6) := by
  unfold expected
  rw [show (n + 6) % 6 = n % 6 by omega, show (n + 6) / 6 = n / 6 + 1 by omega]
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;> simp only [h] <;> split <;> omega

/-- Initial classification for the six positive representatives. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 6 → total n = expected n

/-- The increment in the number of fully symmetric classes depends only on parity. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → total (n + 6) = total n + (if n % 2 = 0 then 12 else 6)

theorem main : H1 → H2 → OMA.R_oeis_a198014_R1.H2 := by
  intro initial growth
  change ∀ n : ℕ, 0 < n →
    Nat.card (Σ c : Classes (boundary n),
      MulAction.fixedBy (Equiv.Perm (Fin 2) ⧸ symm n c) (Equiv.swap (0 : Fin 2) 1)) = expected n
  intro n hn
  rw [card_fixed (symm n)]
  change total n = expected n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases small : n ≤ 6
    · exact initial n hn small
    have hp : 0 < n - 6 := by omega
    have prev := ih (n - 6) (by omega) hp
    have h := growth (n - 6) hp
    rw [prev, ← step, show n - 6 + 6 = n by omega] at h
    exact h

end OMA.R_oeis_a198014_R1_H2_R1
