import OMAStatements.S_mo_433031

open Finset

theorem d {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    (hdiv : p ∣ m) : (m - 1) % p = p - 1 := by
  obtain ⟨k, rfl⟩ := hdiv
  cases k with
  | zero => simp at hm
  | succ k =>
    rw [Nat.mul_succ, show p * k + p - 1 = p * k + (p - 1) by omega, Nat.add_mod,
      Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

theorem OMA.solution : type_of% @OMA.S_mo_433031.main := by
  intro n p hn hp hp'
  let m := ∏ i, p i
  have e (i : Fin n) : p i ∣ m := Finset.dvd_prod_of_mem p (mem_univ i)
  have u : 1 < m := by
    let j : Fin n := ⟨0, hn⟩
    exact (hp' j).one_lt.trans_le
      (Finset.single_le_prod' (fun i _ => (hp' i).one_lt.le) (mem_univ j))
  let P : ℕ → Prop := fun b => 0 < b ∧ Function.Injective (fun i => b % p i)
  have w : P (m - 1) := by
    refine ⟨by omega, ?_⟩
    intro i j hij
    change (m - 1) % p i = (m - 1) % p j at hij
    rw [d (hp' i).pos (by omega) (e i),
      d (hp' j).pos (by omega) (e j)] at hij
    exact hp.injective (by have := (hp' i).pos; have := (hp' j).pos; omega)
  have x : ∃ b, P b := ⟨m - 1, w⟩
  let a := Nat.find x
  have y := Nat.find_spec x
  have z : ∀ {b}, P b → a ≤ b := fun h => Nat.find_min' x h
  refine ⟨a, ⟨y, fun _ => z⟩, ?_, by have := z w; omega, ?_⟩
  · simpa using Fintype.card_le_of_injective
      (fun i => (⟨a % p i, Nat.lt_succ_of_le (Nat.mod_le _ _)⟩ : Fin (a + 1)))
      (fun _ _ eq => y.2 (congrArg Fin.val eq))
  · intro i j hij
    by_contra! hi
    have hj := hi.trans (hp hij)
    exact hij.ne (y.2 (by
      change a % p i = a % p j
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]))

