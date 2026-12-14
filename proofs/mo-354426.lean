import OMAStatements.S_mo_354426
import Mathlib

/-!
Stable section criterion: write `p = a s(y) a⁻¹` and `q = b s(z) b⁻¹`. Any element of the form
`g s(x) k` equals `g s(x') g⁻¹` by stability, so the first coordinate of `R h⁻¹ p` is `a` and that
of `L h q` is `h b`; this forces `g = a` and `h = a b⁻¹`, and injectivity gives the rest.
The remaining parts are explicit linear algebra: the maps are linear with determinants
`a + b` and `(a - b)(a + b)`, with explicit inverses; for `a = b` the diagonal map kills
`(-a, 1, -1)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_354426.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G P X _ L R s hL hR hLR _ _ hst hbij p q
    have inj : ∀ (g g' : G) (y y' : X), R g⁻¹ (L g (s y)) = R g'⁻¹ (L g' (s y')) →
        g = g' ∧ y = y' := fun g g' y y' h =>
      Prod.mk.inj (hbij.1 (a₁ := (g, y)) (a₂ := (g', y')) h)
    have key : ∀ (g k : G) (x : X), ∃ y, L g (R k (s x)) = R g⁻¹ (L g (s y)) := by
      intro g k x
      obtain ⟨y, hy⟩ := hst (k * g) x
      refine ⟨y, ?_⟩
      rw [← hy, ← hLR g g⁻¹ (R (k * g) (s x)), hR, mul_inv_cancel_right]
    obtain ⟨⟨a, y⟩, hp⟩ := hbij.2 p
    change R a⁻¹ (L a (s y)) = p at hp
    obtain ⟨⟨b, z⟩, hq⟩ := hbij.2 q
    change R b⁻¹ (L b (s z)) = q at hq
    have F1 : ∀ h : G, R h⁻¹ p = L a (R (a⁻¹ * h⁻¹) (s y)) := by
      intro h
      rw [← hp, hR, ← hLR a (a⁻¹ * h⁻¹) (s y)]
    have F2 : ∀ h : G, L h q = L (h * b) (R b⁻¹ (s z)) := by
      intro h
      rw [← hq, ← hLR b b⁻¹ (s z), hL]
    obtain ⟨h0, hh0⟩ : ∃ h0 : G, h0 = a * b⁻¹ := ⟨_, rfl⟩
    obtain ⟨x1, hx1⟩ := key a (a⁻¹ * h0⁻¹) y
    obtain ⟨x2, hx2⟩ := key a b⁻¹ z
    have ex1 : R h0⁻¹ p = R a⁻¹ (L a (s x1)) := by rw [F1 h0, hx1]
    have ex2 : L h0 q = R a⁻¹ (L a (s x2)) := by
      rw [F2 h0, hh0, inv_mul_cancel_right, hx2]
    refine ⟨(a, x1, x2), ⟨h0, ex1, ex2⟩, ?_⟩
    rintro ⟨g, w1, w2⟩ ⟨h, e1, e2⟩
    change R h⁻¹ p = R g⁻¹ (L g (s w1)) at e1
    change L h q = R g⁻¹ (L g (s w2)) at e2
    have hag : a = g := by
      obtain ⟨u, hu⟩ := key a (a⁻¹ * h⁻¹) y
      have e := e1
      rw [F1 h, hu] at e
      exact (inj _ _ _ _ e).1
    have hhb : h * b = g := by
      obtain ⟨u, hu⟩ := key (h * b) b⁻¹ z
      have e := e2
      rw [F2 h, hu] at e
      exact (inj _ _ _ _ e).1
    have hh : h = h0 := by rw [hh0, hag, ← hhb, mul_inv_cancel_right]
    rw [hh] at e1 e2
    have r1 := inj _ _ _ _ (ex1.symm.trans e1)
    have r2 := inj _ _ _ _ (ex2.symm.trans e2)
    rw [← r1.1, ← r1.2, ← r2.2]
  · rintro ⟨x, y, z⟩
    refine ⟨((x, z), (0, y)), ?_⟩
    show (x, y, z + 0) = (x, y, z)
    rw [add_zero]
  · rintro ⟨⟨p11, p12⟩, ⟨p21, p22⟩⟩ ⟨⟨q11, q12⟩, ⟨q21, q22⟩⟩
    constructor
    · intro h
      change (p11, p22, p12 + p21) = (q11, q22, q12 + q21) at h
      rw [Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨q21 - p21, ?_⟩
      show ((q11, q12), (q21, q22)) = ((p11, p12 + -(q21 - p21)), (q21 - p21 + p21, p22))
      rw [sub_add_cancel, h1, h2]
      congr 2
      linear_combination -h3
    · rintro ⟨g, hg⟩
      rw [hg]
      show (p11, p22, p12 + p21) = (p11, p22, p12 + -g + (g + p21))
      congr 2
      ring
  · intro a b hab
    constructor
    · refine ⟨?_, fun q => (q.1 - a * ((q.1 + q.2) / (a + b)), (q.1 + q.2) / (a + b)), ?_, ?_, ?_⟩
      · have ho : OMA.S_mo_354426.original a b = fun p : ℂ × ℂ => (p.1 + a * p.2, b * p.2 + -p.1) :=
          rfl
        rw [ho]
        fun_prop
      · fun_prop
      · rintro ⟨x, y⟩
        have h1 : (x + a * y + (b * y + -x)) / (a + b) = y := by
          rw [div_eq_iff hab]
          ring
        show (x + a * y - a * ((x + a * y + (b * y + -x)) / (a + b)),
          (x + a * y + (b * y + -x)) / (a + b)) = (x, y)
        rw [h1, add_sub_cancel_right]
      · rintro ⟨x, y⟩
        obtain ⟨t, ht⟩ : ∃ t, t = (x + y) / (a + b) := ⟨_, rfl⟩
        have ht' : t * (a + b) = x + y := by rw [ht, div_mul_cancel₀ _ hab]
        show (x - a * ((x + y) / (a + b)) + a * ((x + y) / (a + b)),
          b * ((x + y) / (a + b)) + -(x - a * ((x + y) / (a + b)))) = (x, y)
        rw [← ht, Prod.mk.injEq]
        exact ⟨by ring, by linear_combination ht'⟩
    · have hd : OMA.S_mo_354426.diagonal a b = fun p : ℂ × ℂ × ℂ =>
          (p.1 + a * p.2.1, b * p.2.2 + -p.1, b * p.2.1 + a * p.2.2) := rfl
      constructor
      · intro h hne
        obtain ⟨_, inv, _, hl, _⟩ := h
        have h0 : OMA.S_mo_354426.diagonal a b (-a, 1, -1) =
            OMA.S_mo_354426.diagonal a b (0, 0, 0) := by
          rw [hd]
          show (-a + a * 1, b * (-1) + -(-a), b * 1 + a * (-1)) =
            ((0 : ℂ) + a * 0, b * 0 + -(0 : ℂ), b * 0 + a * 0)
          rw [Prod.mk.injEq, Prod.mk.injEq]
          exact ⟨by ring, by linear_combination hne, by linear_combination -hne⟩
        have h1 := hl.injective h0
        exact one_ne_zero (congrArg (fun p : ℂ × ℂ × ℂ => p.2.1) h1)
      · intro hne
        have hD : a ^ 2 - b ^ 2 ≠ 0 := by
          have e : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
          rw [e]
          exact mul_ne_zero (sub_ne_zero.mpr hne) hab
        refine ⟨?_, fun q => (q.1 - a * ((a * (q.1 + q.2.1) - b * q.2.2) / (a ^ 2 - b ^ 2)),
          (a * (q.1 + q.2.1) - b * q.2.2) / (a ^ 2 - b ^ 2),
          (a * q.2.2 - b * (q.1 + q.2.1)) / (a ^ 2 - b ^ 2)), ?_, ?_, ?_⟩
        · rw [hd]
          fun_prop
        · fun_prop
        · rintro ⟨g, t1, t2⟩
          have e1 : (a * (g + a * t1 + (b * t2 + -g)) - b * (b * t1 + a * t2)) / (a ^ 2 - b ^ 2)
              = t1 := by
            rw [div_eq_iff hD]
            ring
          have e2 : (a * (b * t1 + a * t2) - b * (g + a * t1 + (b * t2 + -g))) / (a ^ 2 - b ^ 2)
              = t2 := by
            rw [div_eq_iff hD]
            ring
          show (g + a * t1 - a * ((a * (g + a * t1 + (b * t2 + -g)) - b * (b * t1 + a * t2)) /
              (a ^ 2 - b ^ 2)),
            (a * (g + a * t1 + (b * t2 + -g)) - b * (b * t1 + a * t2)) / (a ^ 2 - b ^ 2),
            (a * (b * t1 + a * t2) - b * (g + a * t1 + (b * t2 + -g))) / (a ^ 2 - b ^ 2)) =
            (g, t1, t2)
          rw [e1, e2, add_sub_cancel_right]
        · rintro ⟨x, y, z⟩
          obtain ⟨t1, ht1⟩ : ∃ t, t = (a * (x + y) - b * z) / (a ^ 2 - b ^ 2) := ⟨_, rfl⟩
          obtain ⟨t2, ht2⟩ : ∃ t, t = (a * z - b * (x + y)) / (a ^ 2 - b ^ 2) := ⟨_, rfl⟩
          have k1 : t1 * (a ^ 2 - b ^ 2) = a * (x + y) - b * z := by
            rw [ht1, div_mul_cancel₀ _ hD]
          have k2 : t2 * (a ^ 2 - b ^ 2) = a * z - b * (x + y) := by
            rw [ht2, div_mul_cancel₀ _ hD]
          have h3 : a * t1 + b * t2 = x + y := by
            apply mul_right_cancel₀ hD
            linear_combination a * k1 + b * k2
          have h4 : b * t1 + a * t2 = z := by
            apply mul_right_cancel₀ hD
            linear_combination b * k1 + a * k2
          show (x - a * ((a * (x + y) - b * z) / (a ^ 2 - b ^ 2)) +
              a * ((a * (x + y) - b * z) / (a ^ 2 - b ^ 2)),
            b * ((a * z - b * (x + y)) / (a ^ 2 - b ^ 2)) +
              -(x - a * ((a * (x + y) - b * z) / (a ^ 2 - b ^ 2))),
            b * ((a * (x + y) - b * z) / (a ^ 2 - b ^ 2)) +
              a * ((a * z - b * (x + y)) / (a ^ 2 - b ^ 2))) = (x, y, z)
          rw [← ht1, ← ht2, Prod.mk.injEq, Prod.mk.injEq]
          exact ⟨by ring, by linear_combination h3, by linear_combination h4⟩
