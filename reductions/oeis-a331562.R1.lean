import OMAStatements.S_oeis_a331562
import Mathlib

/-!
# All positive rows as a single polynomial coefficient

There are `n+1` labels on the path and each occurs `k+1` times. Keep the two
endpoints of a word. At each nonterminal vertex reserve the last departure,
which must point toward the terminal vertex. The remaining `k` destinations
in each row can be picked independently among its neighbors and itself.
Requiring the correct total multiplicity at each destination gives the
coefficient below. This isolates the arithmetic of powers of an explicit
polynomial for Bala's cubic supercongruences.

The statement is by Sudharsan Rajendiran. The start/end and last-departure
counting method was also recorded independently in project note #686680.
-/

namespace OMA.R_oeis_a331562_R1
open MvPolynomial OMA.S_oeis_a331562

/-- The uniform positive-row coefficient identity. -/
def H1 : Prop := ∀ n k : ℕ,
  let degree : Fin (n+1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j =>
    k + (if (0:Fin (n+1))=j then 1 else 0) + (if Fin.last n=j then 1 else 0))
  let P : MvPolynomial (Fin (n+1)) ℕ :=
    (∑ j : Fin (n+1), X j)^2 * ∏ i : Fin (n+1),
      (∑ j ∈ Finset.univ.filter (fun j : Fin (n+1) => |(i.val:ℤ)-(j.val:ℤ)|≤1), X j)^k
  A (n+1) (k+1) = P.coeff degree

/-- Cubic supercongruences of the resulting explicit polynomial coefficients. -/
def H2 : Prop := ∀ n p m r : ℕ, p.Prime → 5≤p → 0 < m → 0<r →
  let value := fun k : ℕ =>
    let degree : Fin (n+1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j =>
      k + (if (0:Fin (n+1))=j then 1 else 0) + (if Fin.last n=j then 1 else 0))
    let P : MvPolynomial (Fin (n+1)) ℕ :=
      (∑ j : Fin (n+1), X j)^2 * ∏ i : Fin (n+1),
        (∑ j ∈ Finset.univ.filter (fun j : Fin (n+1) => |(i.val:ℤ)-(j.val:ℤ)|≤1), X j)^k
    P.coeff degree
  (value (m*p^r-1) : ℤ) ≡ (value (m*p^(r-1)-1) : ℤ) [ZMOD (p:ℤ)^(3*r)]

private theorem empty_row (k : ℕ) : A 0 k=1 := by
  classical
  have ok (w : Fin (0*k)→Fin 0) : OMA.S_oeis_a331562.Balanced 0 k w ∧ Smooth 0 k w := by
    refine ⟨fun i => Fin.elim0 i,?_⟩; intro i; exact False.elim (by have hi:=i.isLt; omega)
  unfold A; rw [Finset.filter_filter,Finset.filter_true_of_mem (by intro w _; exact ok w),Finset.card_univ,Fintype.card_fun]; simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a331562.main := by
  intro count arithmetic n p hp hlarge m r hm hr
  cases n with
  | zero => rw [empty_row,empty_row]
  | succ n =>
    have first := count n (m*p^r-1)
    have second := count n (m*p^(r-1)-1)
    rw [Nat.sub_add_cancel (Nat.mul_pos hm (pow_pos hp.pos _))] at first second
    rw [first,second]; exact arithmetic n p m r hp hlarge hm hr

end OMA.R_oeis_a331562_R1
