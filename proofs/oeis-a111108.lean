import OMAStatements.S_oeis_a111108
open OMA.S_oeis_a111108

abbrev s : ℤ√2 := ⟨0, 1⟩

lemma X : ∀ n, A001333 n = ((1 + s) ^ n).1
  | 0 | 1 => rfl
  | n + 2 => by simp [A001333, X, pow_succ]; lia

theorem OMA.solution : type_of% @OMA.S_oeis_a111108.main :=
  have h m : (s ^ (2 * m + 1)).1 = 0 := by induction m <;> simp_all [mul_add, pow_succ]
  fun p q t ↦
  let ⟨r, e⟩ := exists_add_pow_prime_eq q 1 s
  let ⟨m, u⟩ := q.odd_of_ne_two t
  ((Int.ModEq.pow_card_sub_one_eq_one q ⟨m, 1, by lia⟩).trans (Int.modEq_of_dvd ⟨2 * r.2, X p ▸ e ▸ by simp [*]; ring⟩)).dvd
