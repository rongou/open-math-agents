import FormalConjectures.ErdosProblems.«1074»

/-!
Shortening by @science-prince of @varjain11's finite certificate argument
(original proof credit @Slayzkami; predicate equivalence from PR #129640).
For p prime, p ∣ m! + 1 forces m < p. Test this finite predicate and
the number of predecessors simultaneously, then transport along nth_count.
-/

open Nat Erdos1074

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @Erdos1074.erdos_1074.variants.PillaiPrimes_init := by
  let P (n : ℕ) := n.Prime ∧ ∃ m < n, 1 ≤ m ∧ n % m ≠ 1 % m ∧ n ∣ m ! + 1
  have e : PillaiPrimes = P := Set.ext fun _ => ⟨fun ⟨a, m, h⟩ => ⟨a, m,
    not_le.1 fun q => a.not_dvd_one ((Nat.dvd_add_right (a.dvd_factorial.2 q)).1 h.2.2),
    h⟩, fun ⟨a, m, _, h⟩ => ⟨a, m, h⟩⟩
  let v := ![23, 29, 59, 61, 67, 71]
  have c : ∀ i : Fin 6, P (v i) ∧ count P (v i) = i := by decide
  rw [e, show Set.Icc 0 5 = {0,1,2,3,4,5} by ext; simp; omega]
  simp [Set.image_insert_eq]
  exact congrArg (fun f : Fin 6 → ℕ => ({f 0,f 1,f 2,f 3,f 4,f 5} : Set ℕ))
    (funext fun i => (c i).2 ▸ nth_count (c i).1)
