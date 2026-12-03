import FormalConjectures.ErdosProblems.«477»

/-! Any additive complement `A` of `{a x^2 + b x + c}` has pairwise distinct residues mod `2b`
(via `f(k) - f(-k) = 2bk`), hence `A` is finite; then `s * (u + f(x))` is bounded above where
`s = -sign(a)`, contradicting surjectivity of `A + f(ℤ)`. -/

theorem OMA.solution : type_of% @Erdos477.erdos_477.variants.degree_two_dvd_condition_b_ne_zero := by
  intro a b c ha hb _ F A
  by_contra h
  push Not at h
  have hinj : Set.InjOn (fun u : ℤ => u % (2 * b)) A := fun u hu v hv he => by
    obtain ⟨k, hk⟩ := Int.ModEq.dvd he
    obtain ⟨p, _, hp⟩ := h (u + F.eval k)
    have h1 := hp (u, F.eval k) ⟨⟨hu, k, rfl⟩, rfl⟩
    have h2 := hp (v, F.eval (-k)) ⟨⟨hv, -k, rfl⟩, by simp [F]; linarith⟩
    exact congrArg Prod.fst (h1.trans h2.symm)
  have hfin : A.Finite := Set.Finite.of_finite_image ((Set.finite_Ico 0 |2 * b|).subset (by
    rintro _ ⟨x, _, rfl⟩; exact ⟨Int.emod_nonneg x (by omega), Int.emod_lt_abs x (by omega)⟩)) hinj
  obtain ⟨s, hsa, hs⟩ : ∃ s : ℤ, s * a ≤ -1 ∧ (s = 1 ∨ s = -1) := by
    rcases lt_or_gt_of_ne ha with h' | h'
    · exact ⟨1, by omega, .inl rfl⟩
    · exact ⟨-1, by omega, .inr rfl⟩
  obtain ⟨M, hM⟩ := (hfin.image (s * ·)).bddAbove
  obtain ⟨p, ⟨⟨hp, x, hx⟩, hz⟩, _⟩ := h (s * (M + s * c + b ^ 2 + 1))
  simp [F] at hx
  have hsu : s * p.1 ≤ M := hM ⟨p.1, hp, rfl⟩
  have hsq : 0 ≤ (2 * x - s * b) ^ 2 := sq_nonneg _
  have hmul : 0 ≤ (-(s * a) - 1) * x ^ 2 := mul_nonneg (by omega) (sq_nonneg x)
  rcases hs with rfl | rfl <;> nlinarith
