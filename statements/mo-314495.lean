import Mathlib

/-!
# Intersections of initial intervals of finitely many linear orders

Source: https://mathoverflow.net/questions/314495

The integer scores encode arbitrary linear orders on a finite ground set.
A tuple is counted by `rainbows` when its entries are distinct and each entry
is the maximum in its designated order. Taking those entries as cutoffs
produces a feasible intersection.

For every positive number of orders, `coefficient` is given by a convergent
finite-permutation calculation. Its rational approximations have a certified
error bound independent of the size of the ground set. For any positive error
tolerance, enumerate the templates at a size exceeding the square of the
number of orders divided by that tolerance. To build large orders,
replace every point of an optimal small template by a block of copies and
keep the template's relative order of the blocks.
-/

namespace OMA.S_mo_314495

abbrev Orders (k n : ℕ) := Fin k → Fin n → ℤ

def valid {k n : ℕ} (s : Orders k n) : Prop :=
  ∀ i, Function.Injective (s i)

def cut {k n : ℕ} (s : Orders k n) (a : Fin k → Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun x => ∀ i, s i x ≤ s i (a i))

noncomputable def count {k n : ℕ} (s : Orders k n) : ℕ :=
  (Finset.univ.image (cut s)).card

def construction (n : ℕ) : Orders 3 n :=
  fun i x => if x.val % 3 = i.val then (n : ℤ) + (x.val : ℤ) else -(x.val : ℤ)

namespace General

def pivot {k n : ℕ} (s : Orders k n) (p : Fin k → Fin n) : Prop :=
  ∀ i j, s i (p j) ≤ s i (p i)

noncomputable def rainbows {k n : ℕ} (s : Orders k n) : Finset (Fin k → Fin n) :=
  open scoped Classical in
  Finset.univ.filter (fun p => Function.Injective p ∧ pivot s p)

abbrev Templates (k m : ℕ) := Fin k → Equiv.Perm (Fin m)

def scores {k m : ℕ} (t : Templates k m) : Orders k m :=
  fun i x => ((t i x).val : ℤ)

/-- A finite calculation using only permutations and comparisons of entries. -/
noncomputable def templateCount (k m : ℕ) : ℕ :=
  Finset.univ.sup (fun t : Templates k m => (rainbows (scores t)).card)

noncomputable def templateDensity (k m : ℕ) : ℝ :=
  (templateCount k m : ℝ) / (m : ℝ)^k

noncomputable def coefficient (k : ℕ) : ℝ :=
  sSup (Set.range (templateDensity k))

/-- Use the residue classes modulo the template size as the blocks. -/
def blocks {k m : ℕ} (t : Templates k m) (hm : 0 < m) (n : ℕ) : Orders k n :=
  fun i x => (n : ℤ) * scores t i ⟨x.val % m, Nat.mod_lt _ hm⟩ + x.val

/-- Choose a maximizing template from the finite enumeration. -/
noncomputable def maximizingTemplate (k m : ℕ) :
    {t : Templates k m // (rainbows (scores t)).card = templateCount k m} := by
  have existsMaximum : ∃ t : Templates k m,
      (rainbows (scores t)).card = templateCount k m := by
    obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_sup
      (Finset.univ : Finset (Templates k m))
      ⟨fun _ => Equiv.refl _, Finset.mem_univ _⟩
      (fun t => (rainbows (scores t)).card)
    exact ⟨t, ht.symm⟩
  exact ⟨existsMaximum.choose, existsMaximum.choose_spec⟩

noncomputable def bestTemplate (k m : ℕ) : Templates k m :=
  (maximizingTemplate k m).val

noncomputable def asymptoticOrders (k n : ℕ) : Orders k n :=
  blocks (bestTemplate k (n.sqrt + 1)) (Nat.succ_pos _) n

end General

open General in
theorem main :
    ((∀ n : ℕ, valid (construction n) ∧
        18 * (n / 3).choose 3 ≤ count (construction n)) ∧
      (∀ (n : ℕ) (s : Orders 3 n), valid s →
        (count s : ℝ) ≤ (n : ℝ)^3 / 9 + 5 * (n : ℝ)^2)) ∧
    coefficient 3 = 1 / 9 ∧
    (∀ k : ℕ, 0 < k →
      1 / (k : ℝ)^k ≤ coefficient k ∧
      (∀ m : ℕ, 0 < m →
        templateDensity k m ≤ coefficient k ∧
        coefficient k ≤ templateDensity k m + (k : ℝ)^2 / m) ∧
      (∀ (n : ℕ) (s : Orders k n), 0 < n → valid s →
        (count s : ℝ) ≤ coefficient k * (n : ℝ)^k +
          ((k : ℝ)^2 + 1) * (n : ℝ)^(k - 1)) ∧
      (∀ (m n : ℕ) (hm : 0 < m), valid (blocks (bestTemplate k m) hm n) ∧
        templateCount k m * (n / m)^k ≤ count (blocks (bestTemplate k m) hm n)) ∧
      (∀ n, valid (asymptoticOrders k n)) ∧
      Filter.Tendsto (fun n : ℕ => (count (asymptoticOrders k n) : ℝ) / (n : ℝ)^k)
        Filter.atTop (nhds (coefficient k))) := by
  sorry

end OMA.S_mo_314495
