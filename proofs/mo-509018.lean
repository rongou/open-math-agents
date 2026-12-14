import OMAStatements.S_mo_509018

-- Homeomorph built directly from the explicit inverse (s, t) to ((r + s)/2, (r - s)/2, t) with r = sqrt(s^2 + 4 g t).
theorem OMA.solution : type_of% @OMA.S_mo_509018.main := fun g _ h0 => let r (q : ℝ × ℝ) := √(q.1^2 + 4*g q.2);
  ⟨⟨⟨fun p => (p.1.1 - p.1.2.1, p.1.2.2),
    fun q => ⟨((r q + q.1)/2, (r q - q.1)/2, q.2), by
      have := h0 q.2
      and_intros <;> nlinarith [(Real.sqrt_nonneg _ : 0 ≤ r q), (Real.sq_sqrt (by positivity) : r q ^ 2 = _)]⟩,
    fun ⟨⟨x, y, t⟩, h, hx, hy⟩ => by simp [r, ← h, show (x - y)^2 + 4 * (x * y) = (x + y)^2 by ring, Real.sqrt_sq (add_nonneg hx hy)],
    fun _ => Prod.ext (by ring) rfl⟩, by fun_prop, by fun_prop⟩, fun _ => rfl⟩
