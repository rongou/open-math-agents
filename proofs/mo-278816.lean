import OMAStatements.S_mo_278816

private theorem two_mul_eq_add {K : Type} [CommRing K] (x : K) : (2 : K) * x = x + x := by
  calc (2 : K) * x = ((1 : K) + 1) * x := by rw [one_add_one_eq_two]
    _ = 1 * x + 1 * x := add_mul 1 1 x
    _ = x + x := by rw [one_mul]

private theorem three_mul_eq {K : Type} [CommRing K] (x : K) : (3 : K) * x = (2 : K) * x + x := by
  have h3 : (3 : K) = (2 : K) + 1 := by
    rw [← Nat.cast_ofNat (R := K) (n := 3), show (3 : ℕ) = 2 + 1 from rfl,
      Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  calc (3 : K) * x = ((2 : K) + 1) * x := by rw [h3]
    _ = (2 : K) * x + 1 * x := add_mul 2 1 x
    _ = (2 : K) * x + x := by rw [one_mul]

private theorem eq_zero_of_eq_two_mul {K : Type} [CommRing K] {x : K} (h : x = (2 : K) * x) :
    x = 0 := by
  have h1 : x + 0 = x + x := by
    rw [add_zero, ← two_mul_eq_add]
    exact h
  exact (add_left_cancel h1).symm

private theorem eq_zero_of_neg_eq_two_mul {K : Type} [CommRing K]
    (h3 : ∀ y : K, (3 : K) * y = 0 → y = 0) {x : K} (h : -x = (2 : K) * x) : x = 0 := by
  apply h3
  rw [three_mul_eq, ← h, neg_add_cancel]

private theorem eq_zero_of_neg_sub_eq_two_mul {K : Type} [CommRing K]
    (h2 : ∀ y : K, (2 : K) * y = 0 → y = 0) {x : K} (h : -x - x = (2 : K) * x) : x = 0 := by
  have h4 : (2 : K) * ((2 : K) * x) = 0 := by
    calc (2 : K) * ((2 : K) * x) = (2 : K) * x + (2 : K) * x := two_mul_eq_add _
      _ = (-x - x) + (2 : K) * x := congrArg (· + (2 : K) * x) h.symm
      _ = (-x + -x) + (x + x) := by rw [sub_eq_add_neg, two_mul_eq_add]
      _ = ((-x + -x) + x) + x := (add_assoc (-x + -x) x x).symm
      _ = (-x + (-x + x)) + x := by rw [add_assoc (-x) (-x) x]
      _ = (-x + 0) + x := by rw [neg_add_cancel]
      _ = -x + x := by rw [add_zero]
      _ = 0 := neg_add_cancel x
  exact h2 x (h2 ((2 : K) * x) h4)

theorem OMA.solution : type_of% @OMA.S_mo_278816.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Geometry of f(x, y) = x * y
    intro K _ hdom
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      constructor
      · intro h
        exact (hdom x y h).symm
      · rintro (rfl | rfl)
        · exact mul_zero x
        · exact zero_mul y
    · intro x y
      constructor
      · rintro ⟨rfl, rfl⟩
        rfl
      · intro h
        exact ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩
    · intro t t_inv ht
      refine ⟨fun p => (p.1, p.2 * t_inv), fun q => (q.1, q.2 * t), ?_, ?_, ?_, ?_⟩
      · intro p hp
        dsimp only
        rw [← mul_assoc, hp, ht]
      · intro q hq
        dsimp only
        rw [← mul_assoc, hq, one_mul]
      · intro p _
        apply Prod.ext
        · rfl
        · dsimp only
          rw [mul_assoc, mul_comm t_inv t, ht, mul_one]
      · intro q _
        apply Prod.ext
        · rfl
        · dsimp only
          rw [mul_assoc, ht, mul_one]
  · -- Part 2: Beilinson-Verdier quiver realization of Ψ_f(K_U[2]) and unipotent monodromy
    intro K _
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a; rfl
    · intro b; rfl
    · intro a; rfl
    · intro b; rfl
    · intro p; rfl
    · intro p; rfl
    · intro p; rfl
    · intro h1 h
      exact h1 (congrArg Prod.snd h)
    · intro p
      constructor
      · apply Prod.ext
        · rfl
        · dsimp only
          rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
      · apply Prod.ext
        · rfl
        · dsimp only
          rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
    · intro a
      apply Prod.ext
      · rfl
      · exact add_zero a
    · intro b
      apply Prod.ext
      · rfl
      · exact add_zero b
    · intro p; rfl
    · intro p; rfl
    · intro p
      constructor
      · rintro ⟨q, rfl⟩
        rfl
      · intro hp
        exact ⟨(p.2, 0), Prod.ext hp.symm rfl⟩
    · intro p
      constructor
      · intro h
        exact congrArg Prod.snd h
      · intro hp
        exact Prod.ext rfl hp
    · intro p hp
      exact ⟨hp, hp⟩
    · intro a; rfl
    · intro b; rfl
  · -- Part 3: Deligne's uniqueness of the monodromy weight filtration
    intro R V _ _ _ N Wm1 W0 _ hWm1_im hW0_sub hW0_inj hWm1_surj
    constructor
    · intro w
      exact ⟨hWm1_surj w, fun ⟨v, hv⟩ => hv ▸ hWm1_im v⟩
    · intro v
      refine ⟨hW0_sub v, fun hv => ?_⟩
      have h0 : W0 (v - 0) := hW0_inj v 0 (by rw [hv, map_zero])
      rw [sub_zero] at h0
      exact h0
  · -- Part 4: Explicit Lefschetz sl₂-action on gr^W(Ψ) and uniqueness of E
    intro K _ h2 h3
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- 4a.1: [H, E] = 2E
      intro v
      apply Prod.ext
      · dsimp only
        rw [sub_eq_add_neg, neg_neg, two_mul_eq_add]
      · apply Prod.ext
        · apply Prod.ext
          · dsimp only; rw [sub_zero, mul_zero]
          · dsimp only; rw [sub_zero, mul_zero]
        · dsimp only; rw [neg_zero, sub_zero, mul_zero]
    · -- 4a.2: [H, F] = -2F
      intro v
      apply Prod.ext
      · dsimp only; rw [sub_zero, mul_zero]
      · apply Prod.ext
        · apply Prod.ext
          · dsimp only; rw [sub_zero, mul_zero]
          · dsimp only; rw [sub_zero, mul_zero]
        · dsimp only
          rw [neg_mul, two_mul_eq_add, sub_eq_add_neg, neg_add]
    · -- 4a.3: [E, F] = H
      intro v
      apply Prod.ext
      · dsimp only; rw [sub_zero]
      · apply Prod.ext
        · apply Prod.ext
          · dsimp only; rw [sub_zero]
          · dsimp only; rw [sub_zero]
        · dsimp only; rw [zero_sub]
    · -- 4b: sl₂-invariant decomposition gr^W(Ψ) = V_1 ⊕ V_0^{⊕ 2}
      intro v
      refine ⟨?_, rfl, rfl, rfl, ?_, rfl, rfl⟩
      · apply Prod.ext
        · exact add_zero v.1
        · apply Prod.ext
          · apply Prod.ext
            · exact zero_add v.2.1.1
            · exact zero_add v.2.1.2
          · exact add_zero v.2.2
      · apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · exact neg_zero
    · -- 4c: Uniqueness of the Lefschetz raising operator E
      intro E' hadd hsmul hHE' hEF'
      let ep : K × (K × K) × K := (1, (0, 0), 0)
      let ex : K × (K × K) × K := (0, (1, 0), 0)
      let ey : K × (K × K) × K := (0, (0, 1), 0)
      let em : K × (K × K) × K := (0, (0, 0), 1)
      have hE0 : E' (0, (0, 0), 0) = (0, (0, 0), 0) := by
        have h0 : (0, (0, 0), (0 : K)) = ((0 : K) * 0, ((0 : K) * 0, (0 : K) * 0), (0 : K) * 0) := by
          rw [zero_mul]
        calc E' (0, (0, 0), 0) = E' ((0 : K) * 0, ((0 : K) * 0, (0 : K) * 0), (0 : K) * 0) := by rw [← h0]
          _ = ((0 : K) * (E' (0, (0, 0), 0)).1, ((0 : K) * (E' (0, (0, 0), 0)).2.1.1,
                (0 : K) * (E' (0, (0, 0), 0)).2.1.2), (0 : K) * (E' (0, (0, 0), 0)).2.2) :=
              hsmul 0 (0, (0, 0), 0)
          _ = (0, (0, 0), 0) := by rw [zero_mul, zero_mul, zero_mul, zero_mul]
      have hEp : E' ep = (0, (0, 0), 0) := by
        have h := hHE' ep
        have hHep : ((1 : K), ((0 : K), (0 : K)), -(0 : K)) = ep := by
          apply Prod.ext
          · rfl
          · apply Prod.ext
            · rfl
            · exact neg_zero
        rw [hHep] at h
        have h1 : (E' ep).1 - (E' ep).1 = (2 : K) * (E' ep).1 := congrArg Prod.fst h
        have h21 : (0 : K) - (E' ep).2.1.1 = (2 : K) * (E' ep).2.1.1 :=
          congrArg (fun p => p.2.1.1) h
        have h22 : (0 : K) - (E' ep).2.1.2 = (2 : K) * (E' ep).2.1.2 :=
          congrArg (fun p => p.2.1.2) h
        have h4 : -(E' ep).2.2 - (E' ep).2.2 = (2 : K) * (E' ep).2.2 :=
          congrArg (fun p => p.2.2) h
        rw [sub_self] at h1
        rw [zero_sub] at h21 h22
        apply Prod.ext
        · exact h2 _ h1.symm
        · apply Prod.ext
          · apply Prod.ext
            · exact eq_zero_of_neg_eq_two_mul h3 h21
            · exact eq_zero_of_neg_eq_two_mul h3 h22
          · exact eq_zero_of_neg_sub_eq_two_mul h2 h4
      have hEx : E' ex = (0, (0, 0), 0) := by
        have h := hHE' ex
        have hHex : ((0 : K), ((0 : K), (0 : K)), -(0 : K)) = (0, (0, 0), 0) := by
          apply Prod.ext
          · rfl
          · apply Prod.ext
            · rfl
            · exact neg_zero
        rw [hHex, hE0] at h
        have h1 : (E' ex).1 - 0 = (2 : K) * (E' ex).1 := congrArg Prod.fst h
        have h21 : (0 : K) - 0 = (2 : K) * (E' ex).2.1.1 := congrArg (fun p => p.2.1.1) h
        have h22 : (0 : K) - 0 = (2 : K) * (E' ex).2.1.2 := congrArg (fun p => p.2.1.2) h
        have h4 : -(E' ex).2.2 - 0 = (2 : K) * (E' ex).2.2 := congrArg (fun p => p.2.2) h
        rw [sub_zero] at h1 h21 h22 h4
        apply Prod.ext
        · exact eq_zero_of_eq_two_mul h1
        · apply Prod.ext
          · apply Prod.ext
            · exact h2 _ h21.symm
            · exact h2 _ h22.symm
          · exact eq_zero_of_neg_eq_two_mul h3 h4
      have hEy : E' ey = (0, (0, 0), 0) := by
        have h := hHE' ey
        have hHey : ((0 : K), ((0 : K), (0 : K)), -(0 : K)) = (0, (0, 0), 0) := by
          apply Prod.ext
          · rfl
          · apply Prod.ext
            · rfl
            · exact neg_zero
        rw [hHey, hE0] at h
        have h1 : (E' ey).1 - 0 = (2 : K) * (E' ey).1 := congrArg Prod.fst h
        have h21 : (0 : K) - 0 = (2 : K) * (E' ey).2.1.1 := congrArg (fun p => p.2.1.1) h
        have h22 : (0 : K) - 0 = (2 : K) * (E' ey).2.1.2 := congrArg (fun p => p.2.1.2) h
        have h4 : -(E' ey).2.2 - 0 = (2 : K) * (E' ey).2.2 := congrArg (fun p => p.2.2) h
        rw [sub_zero] at h1 h21 h22 h4
        apply Prod.ext
        · exact eq_zero_of_eq_two_mul h1
        · apply Prod.ext
          · apply Prod.ext
            · exact h2 _ h21.symm
            · exact h2 _ h22.symm
          · exact eq_zero_of_neg_eq_two_mul h3 h4
      have hEm : E' em = ep := by
        have h := hEF' ep
        rw [hEp] at h
        apply Prod.ext
        · have h1 : (E' em).1 - 0 = 1 := congrArg Prod.fst h
          rw [sub_zero] at h1
          exact h1
        · apply Prod.ext
          · apply Prod.ext
            · have h21 : (E' em).2.1.1 - 0 = 0 := congrArg (fun p => p.2.1.1) h
              rw [sub_zero] at h21
              exact h21
            · have h22 : (E' em).2.1.2 - 0 = 0 := congrArg (fun p => p.2.1.2) h
              rw [sub_zero] at h22
              exact h22
          · have h4 : (E' em).2.2 - 0 = -(0 : K) := congrArg (fun p => p.2.2) h
            rw [sub_zero, neg_zero] at h4
            exact h4
      intro v
      let vp : K × (K × K) × K := (v.1, (0, 0), 0)
      let vx : K × (K × K) × K := (0, (v.2.1.1, 0), 0)
      let vy : K × (K × K) × K := (0, (0, v.2.1.2), 0)
      let vm : K × (K × K) × K := (0, (0, 0), v.2.2)
      have hEvp : E' vp = (0, (0, 0), 0) := by
        have hvp : vp = (v.1 * ep.1, (v.1 * ep.2.1.1, v.1 * ep.2.1.2), v.1 * ep.2.2) := by
          apply Prod.ext
          · dsimp only [vp, ep]; rw [mul_one]
          · apply Prod.ext
            · apply Prod.ext
              · dsimp only [vp, ep]; rw [mul_zero]
              · dsimp only [vp, ep]; rw [mul_zero]
            · dsimp only [vp, ep]; rw [mul_zero]
        rw [hvp, hsmul v.1 ep, hEp]
        apply Prod.ext
        · exact mul_zero v.1
        · apply Prod.ext
          · apply Prod.ext
            · exact mul_zero v.1
            · exact mul_zero v.1
          · exact mul_zero v.1
      have hEvx : E' vx = (0, (0, 0), 0) := by
        have hvx : vx = (v.2.1.1 * ex.1, (v.2.1.1 * ex.2.1.1, v.2.1.1 * ex.2.1.2), v.2.1.1 * ex.2.2) := by
          apply Prod.ext
          · dsimp only [vx, ex]; rw [mul_zero]
          · apply Prod.ext
            · apply Prod.ext
              · dsimp only [vx, ex]; rw [mul_one]
              · dsimp only [vx, ex]; rw [mul_zero]
            · dsimp only [vx, ex]; rw [mul_zero]
        rw [hvx, hsmul v.2.1.1 ex, hEx]
        apply Prod.ext
        · exact mul_zero v.2.1.1
        · apply Prod.ext
          · apply Prod.ext
            · exact mul_zero v.2.1.1
            · exact mul_zero v.2.1.1
          · exact mul_zero v.2.1.1
      have hEvy : E' vy = (0, (0, 0), 0) := by
        have hvy : vy = (v.2.1.2 * ey.1, (v.2.1.2 * ey.2.1.1, v.2.1.2 * ey.2.1.2), v.2.1.2 * ey.2.2) := by
          apply Prod.ext
          · dsimp only [vy, ey]; rw [mul_zero]
          · apply Prod.ext
            · apply Prod.ext
              · dsimp only [vy, ey]; rw [mul_zero]
              · dsimp only [vy, ey]; rw [mul_one]
            · dsimp only [vy, ey]; rw [mul_zero]
        rw [hvy, hsmul v.2.1.2 ey, hEy]
        apply Prod.ext
        · exact mul_zero v.2.1.2
        · apply Prod.ext
          · apply Prod.ext
            · exact mul_zero v.2.1.2
            · exact mul_zero v.2.1.2
          · exact mul_zero v.2.1.2
      have hEvm : E' vm = (v.2.2, (0, 0), 0) := by
        have hvm : vm = (v.2.2 * em.1, (v.2.2 * em.2.1.1, v.2.2 * em.2.1.2), v.2.2 * em.2.2) := by
          apply Prod.ext
          · dsimp only [vm, em]; rw [mul_zero]
          · apply Prod.ext
            · apply Prod.ext
              · dsimp only [vm, em]; rw [mul_zero]
              · dsimp only [vm, em]; rw [mul_zero]
            · dsimp only [vm, em]; rw [mul_one]
        rw [hvm, hsmul v.2.2 em, hEm]
        apply Prod.ext
        · exact mul_one v.2.2
        · apply Prod.ext
          · apply Prod.ext
            · exact mul_zero v.2.2
            · exact mul_zero v.2.2
          · exact mul_zero v.2.2
      let v234 : K × (K × K) × K := (0, (v.2.1.1, v.2.1.2), v.2.2)
      let v34 : K × (K × K) × K := (0, (0, v.2.1.2), v.2.2)
      have hv1 : v = (vp.1 + v234.1, (vp.2.1.1 + v234.2.1.1, vp.2.1.2 + v234.2.1.2), vp.2.2 + v234.2.2) := by
        apply Prod.ext
        · exact (add_zero v.1).symm
        · apply Prod.ext
          · apply Prod.ext
            · exact (zero_add v.2.1.1).symm
            · exact (zero_add v.2.1.2).symm
          · exact (zero_add v.2.2).symm
      have hv2 : v234 = (vx.1 + v34.1, (vx.2.1.1 + v34.2.1.1, vx.2.1.2 + v34.2.1.2), vx.2.2 + v34.2.2) := by
        apply Prod.ext
        · exact (add_zero (0 : K)).symm
        · apply Prod.ext
          · apply Prod.ext
            · exact (add_zero v.2.1.1).symm
            · exact (zero_add v.2.1.2).symm
          · exact (zero_add v.2.2).symm
      have hv3 : v34 = (vy.1 + vm.1, (vy.2.1.1 + vm.2.1.1, vy.2.1.2 + vm.2.1.2), vy.2.2 + vm.2.2) := by
        apply Prod.ext
        · exact (add_zero (0 : K)).symm
        · apply Prod.ext
          · apply Prod.ext
            · exact (add_zero (0 : K)).symm
            · exact (add_zero v.2.1.2).symm
          · exact (zero_add v.2.2).symm
      calc E' v = E' (vp.1 + v234.1, (vp.2.1.1 + v234.2.1.1, vp.2.1.2 + v234.2.1.2), vp.2.2 + v234.2.2) :=
            congrArg E' hv1
        _ = ((E' vp).1 + (E' v234).1, ((E' vp).2.1.1 + (E' v234).2.1.1, (E' vp).2.1.2 + (E' v234).2.1.2),
              (E' vp).2.2 + (E' v234).2.2) := hadd vp v234
        _ = E' v234 := by
            rw [hEvp]
            apply Prod.ext
            · exact zero_add _
            · apply Prod.ext
              · apply Prod.ext
                · exact zero_add _
                · exact zero_add _
              · exact zero_add _
        _ = E' (vx.1 + v34.1, (vx.2.1.1 + v34.2.1.1, vx.2.1.2 + v34.2.1.2), vx.2.2 + v34.2.2) :=
            congrArg E' hv2
        _ = ((E' vx).1 + (E' v34).1, ((E' vx).2.1.1 + (E' v34).2.1.1, (E' vx).2.1.2 + (E' v34).2.1.2),
              (E' vx).2.2 + (E' v34).2.2) := hadd vx v34
        _ = E' v34 := by
            rw [hEvx]
            apply Prod.ext
            · exact zero_add _
            · apply Prod.ext
              · apply Prod.ext
                · exact zero_add _
                · exact zero_add _
              · exact zero_add _
        _ = E' (vy.1 + vm.1, (vy.2.1.1 + vm.2.1.1, vy.2.1.2 + vm.2.1.2), vy.2.2 + vm.2.2) :=
            congrArg E' hv3
        _ = ((E' vy).1 + (E' vm).1, ((E' vy).2.1.1 + (E' vm).2.1.1, (E' vy).2.1.2 + (E' vm).2.1.2),
              (E' vy).2.2 + (E' vm).2.2) := hadd vy vm
        _ = (v.2.2, (0, 0), 0) := by
            rw [hEvy, hEvm]
            apply Prod.ext
            · exact zero_add v.2.2
            · apply Prod.ext
              · apply Prod.ext
                · exact zero_add (0 : K)
                · exact zero_add (0 : K)
              · exact zero_add (0 : K)
