import OMAStatements.S_mo_368182
import Mathlib

open Finset

def OMA.sel {R : Type} [CommSemiring R] {d : ℕ} (z : Fin d → R) : Option (Fin d) → R
  | none => 1
  | some k => z k

lemma OMA.aux {R : Type} [CommSemiring R] {α β : Type} [Fintype α] [Fintype β] {d : ℕ}
    (z : α → Fin d → R) (c : α → β → Option (Fin d)) :
    ∏ ik : α × Fin d, z ik.1 ik.2 ^ (univ.filter fun j => c ik.1 j = some ik.2).card
      = ∏ a, ∏ b, OMA.sel (z a) (c a b) := by
  rw [Fintype.prod_prod_type' (fun a k => z a k ^ (univ.filter fun j => c a j = some k).card)]
  refine Finset.prod_congr rfl fun a _ => ?_
  have h1 : ∀ k : Fin d, z a k ^ (univ.filter fun j => c a j = some k).card
      = ∏ b, if c a b = some k then z a k else 1 := by
    intro k
    rw [← Finset.prod_const, Finset.prod_filter]
  simp only [h1]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun b _ => ?_
  cases hc : c a b with
  | none => simp [OMA.sel]
  | some k0 => simp [OMA.sel]

theorem OMA.solution : type_of% @OMA.S_mo_368182.main := by
  intro R _ m n d x y
  have hw : ∀ c : Fin m × Fin n → Option (Fin d),
      ∏ p : Fin m × Fin n, (OMA.sel (x p.1) (c p) * OMA.sel (y p.2) (c p))
      = (∏ ik : Fin m × Fin d, x ik.1 ik.2 ^ (OMA.S_mo_368182.degrees c).1 ik) *
        (∏ jk : Fin n × Fin d, y jk.1 jk.2 ^ (OMA.S_mo_368182.degrees c).2 jk) := by
    intro c
    have hx := OMA.aux x (fun i j => c (i, j))
    have hy := OMA.aux y (fun j i => c (i, j))
    rw [Finset.prod_comm] at hy
    rw [Finset.prod_mul_distrib,
      Fintype.prod_prod_type (fun p : Fin m × Fin n => OMA.sel (x p.1) (c p)),
      Fintype.prod_prod_type (fun p : Fin m × Fin n => OMA.sel (y p.2) (c p))]
    exact (congrArg₂ (· * ·) hx hy).symm
  have e2 : ∀ p : Fin m × Fin n, 1 + ∑ k, x p.1 k * y p.2 k
      = ∑ o : Option (Fin d), OMA.sel (x p.1) o * OMA.sel (y p.2) o := by
    intro p
    rw [Fintype.sum_option]
    simp [OMA.sel]
  rw [← Fintype.prod_prod_type' (fun i j => 1 + ∑ k, x i k * y j k)]
  simp only [e2]
  rw [Fintype.prod_sum]
  simp only [hw]
  rw [Finset.sum_comp (fun e : (Fin m × Fin d → ℕ) × (Fin n × Fin d → ℕ) =>
      (∏ ik : Fin m × Fin d, x ik.1 ik.2 ^ e.1 ik) * (∏ jk : Fin n × Fin d, y jk.1 jk.2 ^ e.2 jk))
    OMA.S_mo_368182.degrees]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [nsmul_eq_mul, mul_assoc]
