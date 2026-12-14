import OMAStatements.S_mo_370088
import Mathlib

/-!
The statement is false as formalised, because the quadratic form may be degenerate.
Take an algebraically closed field `K`, `n = 3`, `Q v = v 0 * v 1` and `L` the line spanned by
the second basis vector. The automorphisms `G a b c : v ↦ (a v₀, a⁻¹ v₁, b v₀ + c v₁ + v₂)`
(`a` a unit) form a subgroup `M` of the special orthogonal group of `Q`.
* Every element of the stabiliser of `L` is some `G a b 0`, so the stabiliser lies in `M`,
  and `G 1 0 1` is in `M` but does not stabilise `L`.
* The map `v ↦ (v₁, v₀, -v₂)` is special orthogonal and not in `M`.
* `M` is Zariski connected: each `G a b c` is joined to the identity by two curves
  `t ↦ G t 0 0` and `t ↦ G a (s(t) b) (s(t) c)` (`t` a unit, `s` affine); on such a curve every
  open set of the Zariski topology is empty or contains all points outside the roots of a
  nonzero one-variable polynomial, and `K` is infinite.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370088.main) := by
  intro h
  have key : ∀ (K : Type _) [Field K] [Infinite K],
      (∀ (Q : QuadraticForm K (Fin 3 → K)) (L : Submodule K (Fin 3 → K)), L ≠ ⊤ →
        ∀ M : Subgroup ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K)),
          (M : Set ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K))) ⊆ OMA.S_mo_370088.specialOrthogonal Q →
          @IsConnected _ (OMA.S_mo_370088.zariski K 3)
            (M : Set ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K))) →
          OMA.S_mo_370088.stabilizer Q L ⊆ (M : Set ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K))) →
          (M : Set ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K))) = OMA.S_mo_370088.stabilizer Q L ∨
            (M : Set ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K))) =
              OMA.S_mo_370088.specialOrthogonal Q) → False := by
    intro K _ _ h3
    classical
    have hext : ∀ x y : Fin 3 → K, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
      intro x y h0 h1 h2
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    have hdec : ∀ v : Fin 3 → K,
        v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
      intro v
      refine hext _ _ ?_ ?_ ?_ <;> simp
    have hdet : ∀ g : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K), LinearMap.det g.toLinearMap =
        g (Pi.single 0 1) 0 * g (Pi.single 1 1) 1 * g (Pi.single 2 1) 2
          - g (Pi.single 0 1) 0 * g (Pi.single 2 1) 1 * g (Pi.single 1 1) 2
          - g (Pi.single 1 1) 0 * g (Pi.single 0 1) 1 * g (Pi.single 2 1) 2
          + g (Pi.single 1 1) 0 * g (Pi.single 2 1) 1 * g (Pi.single 0 1) 2
          + g (Pi.single 2 1) 0 * g (Pi.single 0 1) 1 * g (Pi.single 1 1) 2
          - g (Pi.single 2 1) 0 * g (Pi.single 1 1) 1 * g (Pi.single 0 1) 2 := by
      intro g
      rw [← LinearMap.det_toMatrix', Matrix.det_fin_three]
      simp only [LinearMap.toMatrix'_apply, LinearEquiv.coe_coe]
    -- the curve lemma
    have curve : ∀ (γ : Kˣ → ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K)))
        (E : Fin 3 → Fin 3 → Polynomial K),
        (∀ (t : Kˣ) (i j : Fin 3),
          (t : K) * γ t (Pi.single j 1) i = (E i j).eval (t : K)) →
        ∀ τ : TopologicalSpace ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K)),
          τ = OMA.S_mo_370088.zariski K 3 → @IsPreconnected _ τ (Set.range γ) := by
      intro γ E hE τ hτ
      subst hτ
      have laurent : ∀ p : MvPolynomial (Fin 3 × Fin 3) K, ∃ (N : ℕ) (P : Polynomial K),
          ∀ t : Kˣ, (t : K) ^ N * MvPolynomial.eval
            (fun ij : Fin 3 × Fin 3 => γ t (Pi.single ij.2 1) ij.1) p = P.eval (t : K) := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C a => exact ⟨0, Polynomial.C a, fun t => by simp⟩
        | add p q hp hq =>
          obtain ⟨N1, P1, h1⟩ := hp
          obtain ⟨N2, P2, h2⟩ := hq
          refine ⟨N1 + N2, Polynomial.X ^ N2 * P1 + Polynomial.X ^ N1 * P2, fun t => ?_⟩
          rw [map_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X, ← h1 t, ← h2 t]
          ring
        | mul_X p ij hp =>
          obtain ⟨N, P, hP⟩ := hp
          refine ⟨N + 1, P * E ij.1 ij.2, fun t => ?_⟩
          rw [map_mul, MvPolynomial.eval_X, Polynomial.eval_mul, ← hP t, ← hE t ij.1 ij.2]
          ring
      have A : ∀ U : Set ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K)),
          TopologicalSpace.GenerateOpen
            (Set.range fun p : MvPolynomial (Fin 3 × Fin 3) K =>
              {g : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) |
                MvPolynomial.eval (fun ij => g (Pi.single ij.2 1) ij.1) p ≠ 0}) U →
          (∀ t : Kˣ, γ t ∉ U) ∨
            ∃ P : Polynomial K, P ≠ 0 ∧ ∀ t : Kˣ, P.eval (t : K) ≠ 0 → γ t ∈ U := by
        intro U hU
        induction hU with
        | basic s hs =>
          obtain ⟨p, rfl⟩ := hs
          obtain ⟨N, P, hP⟩ := laurent p
          by_cases h0 : P = 0
          · left
            intro t ht
            have ht' : MvPolynomial.eval
                (fun ij : Fin 3 × Fin 3 => γ t (Pi.single ij.2 1) ij.1) p ≠ 0 := ht
            have h1 := hP t
            rw [h0, Polynomial.eval_zero] at h1
            rcases mul_eq_zero.1 h1 with h2 | h2
            · exact pow_ne_zero N t.ne_zero h2
            · exact ht' h2
          · right
            refine ⟨P, h0, fun t ht => ?_⟩
            show MvPolynomial.eval
                (fun ij : Fin 3 × Fin 3 => γ t (Pi.single ij.2 1) ij.1) p ≠ 0
            intro h2
            apply ht
            rw [← hP t, h2, mul_zero]
        | univ => exact Or.inr ⟨1, one_ne_zero, fun t _ => Set.mem_univ _⟩
        | inter s1 s2 _ _ ih1 ih2 =>
          rcases ih1 with h1 | ⟨P1, hP1, h1⟩
          · exact Or.inl fun t ht => h1 t ht.1
          · rcases ih2 with h2 | ⟨P2, hP2, h2⟩
            · exact Or.inl fun t ht => h2 t ht.2
            · refine Or.inr ⟨P1 * P2, mul_ne_zero hP1 hP2, fun t ht => ?_⟩
              rw [Polynomial.eval_mul] at ht
              exact ⟨h1 t (left_ne_zero_of_mul ht), h2 t (right_ne_zero_of_mul ht)⟩
        | sUnion S _ ih =>
          by_cases hex : ∃ U ∈ S, ∃ P : Polynomial K, P ≠ 0 ∧
              ∀ t : Kˣ, P.eval (t : K) ≠ 0 → γ t ∈ U
          · obtain ⟨U, hU, P, hP, h1⟩ := hex
            exact Or.inr ⟨P, hP, fun t ht => ⟨U, hU, h1 t ht⟩⟩
          · left
            rintro t ⟨U, hU, ht⟩
            rcases ih U hU with h1 | h1
            · exact h1 t ht
            · exact hex ⟨U, hU, h1⟩
      intro u v hu hv _ hnu hnv
      obtain ⟨x, ⟨t1, rfl⟩, hx⟩ := hnu
      obtain ⟨y, ⟨t2, rfl⟩, hy⟩ := hnv
      rcases A u hu with h1 | ⟨P1, hP1, h1⟩
      · exact absurd hx (h1 t1)
      rcases A v hv with h2 | ⟨P2, hP2, h2⟩
      · exact absurd hy (h2 t2)
      obtain ⟨t, ht⟩ :=
        Infinite.exists_notMem_finset (P1.roots.toFinset ∪ P2.roots.toFinset ∪ {0})
      simp only [Finset.mem_union, Finset.mem_singleton, Multiset.mem_toFinset, not_or] at ht
      obtain ⟨⟨ht1, ht2⟩, ht0⟩ := ht
      have e1 : P1.eval t ≠ 0 := fun h4 => ht1 ((Polynomial.mem_roots hP1).2 h4)
      have e2 : P2.eval t ≠ 0 := fun h4 => ht2 ((Polynomial.mem_roots hP2).2 h4)
      exact ⟨γ (Units.mk0 t ht0), ⟨_, rfl⟩, h1 (Units.mk0 t ht0) e1, h2 (Units.mk0 t ht0) e2⟩
    -- the automorphisms `G a b c`
    obtain ⟨G, hG⟩ : ∃ G : Kˣ → K → K → ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K)),
        ∀ a b c v, G a b c v =
          ![(a : K) * v 0, ((a⁻¹ : Kˣ) : K) * v 1, b * v 0 + c * v 1 + v 2] := by
      refine ⟨fun a b c =>
        { toFun := fun v => ![(a : K) * v 0, ((a⁻¹ : Kˣ) : K) * v 1, b * v 0 + c * v 1 + v 2]
          map_add' := fun x y => hext _ _
            (by show (a : K) * (x 0 + y 0) = a * x 0 + a * y 0; ring)
            (by show ((a⁻¹ : Kˣ) : K) * (x 1 + y 1) = ((a⁻¹ : Kˣ) : K) * x 1
                  + ((a⁻¹ : Kˣ) : K) * y 1; ring)
            (by show b * (x 0 + y 0) + c * (x 1 + y 1) + (x 2 + y 2)
                  = (b * x 0 + c * x 1 + x 2) + (b * y 0 + c * y 1 + y 2); ring)
          map_smul' := fun r x => hext _ _
            (by show (a : K) * (r * x 0) = r * ((a : K) * x 0); ring)
            (by show ((a⁻¹ : Kˣ) : K) * (r * x 1) = r * (((a⁻¹ : Kˣ) : K) * x 1); ring)
            (by show b * (r * x 0) + c * (r * x 1) + r * x 2
                  = r * (b * x 0 + c * x 1 + x 2); ring)
          invFun := fun v => ![((a⁻¹ : Kˣ) : K) * v 0, (a : K) * v 1,
            v 2 - b * ((a⁻¹ : Kˣ) : K) * v 0 - c * (a : K) * v 1]
          left_inv := fun v => hext _ _
            (by show ((a⁻¹ : Kˣ) : K) * ((a : K) * v 0) = v 0
                linear_combination (v 0) * a.inv_mul)
            (by show (a : K) * (((a⁻¹ : Kˣ) : K) * v 1) = v 1
                linear_combination (v 1) * a.mul_inv)
            (by show (b * v 0 + c * v 1 + v 2) - b * ((a⁻¹ : Kˣ) : K) * ((a : K) * v 0)
                  - c * (a : K) * (((a⁻¹ : Kˣ) : K) * v 1) = v 2
                linear_combination (-(b * v 0)) * a.inv_mul - (c * v 1) * a.mul_inv)
          right_inv := fun v => hext _ _
            (by show (a : K) * (((a⁻¹ : Kˣ) : K) * v 0) = v 0
                linear_combination (v 0) * a.mul_inv)
            (by show ((a⁻¹ : Kˣ) : K) * ((a : K) * v 1) = v 1
                linear_combination (v 1) * a.inv_mul)
            (by show b * (((a⁻¹ : Kˣ) : K) * v 0) + c * ((a : K) * v 1)
                  + (v 2 - b * ((a⁻¹ : Kˣ) : K) * v 0 - c * (a : K) * v 1) = v 2
                ring) }, fun _ _ _ _ => rfl⟩
    have hone : G 1 0 0 = 1 := by
      refine LinearEquiv.ext fun v => ?_
      rw [hG]
      refine hext _ _ ?_ ?_ ?_
      · show ((1 : Kˣ) : K) * v 0 = v 0
        simp
      · show (((1 : Kˣ)⁻¹ : Kˣ) : K) * v 1 = v 1
        simp
      · show (0 : K) * v 0 + 0 * v 1 + v 2 = v 2
        simp
    have hmul : ∀ (a : Kˣ) (b c : K) (a' : Kˣ) (b' c' : K),
        G a b c * G a' b' c' = G (a * a') (b * a' + b') (c * ((a'⁻¹ : Kˣ) : K) + c') := by
      intro a b c a' b' c'
      refine LinearEquiv.ext fun v => ?_
      simp only [LinearEquiv.mul_apply, hG]
      refine hext _ _ ?_ ?_ ?_
      · show (a : K) * ((a' : K) * v 0) = ((a : K) * (a' : K)) * v 0
        ring
      · show ((a⁻¹ : Kˣ) : K) * (((a'⁻¹ : Kˣ) : K) * v 1)
          = (((a'⁻¹ : Kˣ) : K) * ((a⁻¹ : Kˣ) : K)) * v 1
        ring
      · show b * ((a' : K) * v 0) + c * (((a'⁻¹ : Kˣ) : K) * v 1) + (b' * v 0 + c' * v 1 + v 2)
          = (b * (a' : K) + b') * v 0 + (c * ((a'⁻¹ : Kˣ) : K) + c') * v 1 + v 2
        ring
    have hinv : ∀ (a : Kˣ) (b c : K),
        (G a b c)⁻¹ = G a⁻¹ (-b * ((a⁻¹ : Kˣ) : K)) (-c * (a : K)) := by
      intro a b c
      apply inv_eq_of_mul_eq_one_right
      have e1 : b * ((a⁻¹ : Kˣ) : K) + -b * ((a⁻¹ : Kˣ) : K) = 0 := by ring
      have e2 : c * (a : K) + -c * (a : K) = 0 := by ring
      rw [hmul, mul_inv_cancel, inv_inv, e1, e2, hone]
    -- the data of the counterexample
    obtain ⟨S, hS⟩ : ∃ S : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K), ∀ v, S v = ![v 1, v 0, -v 2] :=
      ⟨{ toFun := fun v => ![v 1, v 0, -v 2]
         map_add' := fun x y => hext _ _ rfl rfl
           (by show -(x 2 + y 2) = -x 2 + -y 2; ring)
         map_smul' := fun r x => hext _ _ rfl rfl
           (by show -(r * x 2) = r * -x 2; ring)
         invFun := fun v => ![v 1, v 0, -v 2]
         left_inv := fun v => hext _ _ rfl rfl (by show - -v 2 = v 2; ring)
         right_inv := fun v => hext _ _ rfl rfl (by show - -v 2 = v 2; ring) }, fun _ => rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q : QuadraticForm K (Fin 3 → K), ∀ v, Q v = v 0 * v 1 :=
      ⟨QuadraticMap.linMulLin (LinearMap.proj 0) (LinearMap.proj 1), fun _ => rfl⟩
    obtain ⟨L, hL⟩ : ∃ L : Submodule K (Fin 3 → K), ∀ v, v ∈ L ↔ v 0 = 0 ∧ v 2 = 0 :=
      ⟨{ carrier := {v | v 0 = 0 ∧ v 2 = 0}
         add_mem' := by
           intro x y hx hy
           exact ⟨by show x 0 + y 0 = 0; rw [hx.1, hy.1, add_zero],
             by show x 2 + y 2 = 0; rw [hx.2, hy.2, add_zero]⟩
         zero_mem' := ⟨rfl, rfl⟩
         smul_mem' := by
           intro r x hx
           exact ⟨by show r * x 0 = 0; rw [hx.1, mul_zero],
             by show r * x 2 = 0; rw [hx.2, mul_zero]⟩ }, fun _ => Iff.rfl⟩
    obtain ⟨M, hM⟩ : ∃ M : Subgroup ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K)),
        ∀ g, g ∈ M ↔ ∃ a b c, g = G a b c :=
      ⟨{ carrier := {g | ∃ a b c, g = G a b c}
         mul_mem' := by
           rintro _ _ ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
           exact ⟨_, _, _, hmul a b c a' b' c'⟩
         one_mem' := ⟨1, 0, 0, hone.symm⟩
         inv_mem' := by
           rintro _ ⟨a, b, c, rfl⟩
           exact ⟨_, _, _, hinv a b c⟩ }, fun _ => Iff.rfl⟩
    have hLtop : L ≠ ⊤ := by
      intro hLe
      have h4 : (Pi.single 0 1 : Fin 3 → K) ∈ L := hLe ▸ Submodule.mem_top
      rw [hL] at h4
      simp at h4
    have hMSO : (M : Set ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K))) ⊆
        OMA.S_mo_370088.specialOrthogonal Q := by
      intro g hg
      obtain ⟨a, b, c, rfl⟩ := (hM g).1 hg
      show (∀ v, Q (G a b c v) = Q v) ∧ LinearMap.det (G a b c).toLinearMap = 1
      refine ⟨fun v => ?_, ?_⟩
      · rw [hQ, hQ, hG]
        show (a : K) * v 0 * (((a⁻¹ : Kˣ) : K) * v 1) = v 0 * v 1
        linear_combination (v 0 * v 1) * a.mul_inv
      · rw [hdet]
        simp [hG]
    have hStab : OMA.S_mo_370088.stabilizer Q L ⊆
        (M : Set ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K))) := by
      intro g hg
      obtain ⟨⟨hgQ, hgdet⟩, hgL⟩ := hg
      obtain ⟨hx, hw⟩ := (hL _).1 (hgL (Pi.single 1 1) ((hL _).2 ⟨by simp, by simp⟩))
      have hq : ∀ v, g v 0 * g v 1 = v 0 * v 1 := by
        intro v
        have h4 := hgQ v
        rw [hQ, hQ] at h4
        exact h4
      have q0 : g (Pi.single 0 1) 0 * g (Pi.single 0 1) 1 = 0 := by
        have h4 := hq (Pi.single 0 1)
        simpa using h4
      have q2 : g (Pi.single 2 1) 0 * g (Pi.single 2 1) 1 = 0 := by
        have h4 := hq (Pi.single 2 1)
        simpa using h4
      have q01 : (g (Pi.single 0 1) 0 + g (Pi.single 1 1) 0)
          * (g (Pi.single 0 1) 1 + g (Pi.single 1 1) 1) = 1 := by
        have h4 := hq (Pi.single 0 1 + Pi.single 1 1)
        rw [map_add] at h4
        simpa using h4
      have q12 : (g (Pi.single 1 1) 0 + g (Pi.single 2 1) 0)
          * (g (Pi.single 1 1) 1 + g (Pi.single 2 1) 1) = 0 := by
        have h4 := hq (Pi.single 1 1 + Pi.single 2 1)
        rw [map_add] at h4
        simpa using h4
      have q02 : (g (Pi.single 0 1) 0 + g (Pi.single 2 1) 0)
          * (g (Pi.single 0 1) 1 + g (Pi.single 2 1) 1) = 0 := by
        have h4 := hq (Pi.single 0 1 + Pi.single 2 1)
        rw [map_add] at h4
        simpa using h4
      have ham : g (Pi.single 0 1) 0 * g (Pi.single 1 1) 1 = 1 := by
        linear_combination q01 - q0 - (g (Pi.single 0 1) 1 + g (Pi.single 1 1) 1) * hx
      have hα : g (Pi.single 0 1) 0 ≠ 0 := left_ne_zero_of_mul_eq_one ham
      have hm : g (Pi.single 1 1) 1 ≠ 0 := right_ne_zero_of_mul_eq_one ham
      have h01 : g (Pi.single 0 1) 1 = 0 := (mul_eq_zero.1 q0).resolve_left hα
      have h20' : g (Pi.single 2 1) 0 * g (Pi.single 1 1) 1 = 0 := by
        linear_combination q12 - q2 - (g (Pi.single 1 1) 1 + g (Pi.single 2 1) 1) * hx
      have h20 : g (Pi.single 2 1) 0 = 0 := (mul_eq_zero.1 h20').resolve_right hm
      have h21' : g (Pi.single 0 1) 0 * g (Pi.single 2 1) 1 = 0 := by
        linear_combination q02 - q0 - (g (Pi.single 0 1) 1 + g (Pi.single 2 1) 1) * h20
      have h21 : g (Pi.single 2 1) 1 = 0 := (mul_eq_zero.1 h21').resolve_left hα
      have hm' : g (Pi.single 1 1) 1 = (g (Pi.single 0 1) 0)⁻¹ :=
        eq_inv_of_mul_eq_one_right ham
      have hd : g (Pi.single 2 1) 2 = 1 := by
        rw [hdet] at hgdet
        linear_combination hgdet - (g (Pi.single 2 1) 2) * ham
          + (g (Pi.single 0 1) 0 * g (Pi.single 1 1) 2) * h21
          + (g (Pi.single 0 1) 1 * g (Pi.single 2 1) 2) * hx
          - (g (Pi.single 2 1) 1 * g (Pi.single 0 1) 2) * hx
          - (g (Pi.single 0 1) 1 * g (Pi.single 1 1) 2) * h20
          + (g (Pi.single 1 1) 1 * g (Pi.single 0 1) 2) * h20
      have hlin : ∀ v : Fin 3 → K, g v = v 0 • g (Pi.single 0 1) + v 1 • g (Pi.single 1 1)
          + v 2 • g (Pi.single 2 1) := by
        intro v
        conv_lhs => rw [hdec v]
        rw [map_add, map_add, map_smul, map_smul, map_smul]
      show g ∈ M
      refine (hM g).2 ⟨Units.mk0 _ hα, g (Pi.single 0 1) 2, 0, ?_⟩
      refine LinearEquiv.ext fun v => ?_
      rw [hG, hlin v]
      refine hext _ _ ?_ ?_ ?_
      · show v 0 * g (Pi.single 0 1) 0 + v 1 * g (Pi.single 1 1) 0
          + v 2 * g (Pi.single 2 1) 0 = g (Pi.single 0 1) 0 * v 0
        rw [hx, h20]
        ring
      · show v 0 * g (Pi.single 0 1) 1 + v 1 * g (Pi.single 1 1) 1
          + v 2 * g (Pi.single 2 1) 1 = (g (Pi.single 0 1) 0)⁻¹ * v 1
        rw [h01, h21, hm']
        ring
      · show v 0 * g (Pi.single 0 1) 2 + v 1 * g (Pi.single 1 1) 2
          + v 2 * g (Pi.single 2 1) 2 = g (Pi.single 0 1) 2 * v 0 + 0 * v 1 + v 2
        rw [hw, hd]
        ring
    have conn : ∀ τ : TopologicalSpace ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K)),
        τ = OMA.S_mo_370088.zariski K 3 →
        @IsPreconnected _ τ (M : Set ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K))) := by
      intro τ hτ
      obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      obtain ⟨hu0, hu1⟩ := hu
      have hu1' : u - 1 ≠ 0 := sub_ne_zero.2 hu1
      refine isPreconnected_of_forall (G 1 0 0) ?_
      intro g hg
      obtain ⟨a, b, c, rfl⟩ := (hM g).1 hg
      have hE1 : ∀ (t : Kˣ) (i j : Fin 3), (t : K) * G t 0 0 (Pi.single j 1) i =
          ((![![Polynomial.X * Polynomial.X, 0, 0], ![0, 1, 0], ![0, 0, Polynomial.X]] :
            Fin 3 → Fin 3 → Polynomial K) i j).eval (t : K) := by
        intro t i j
        rw [hG]
        fin_cases i <;> fin_cases j <;> simp
      have hE2 : ∀ (t : Kˣ) (i j : Fin 3),
          (t : K) * G a (((t : K) - 1) * ((u - 1)⁻¹ * b)) (((t : K) - 1) * ((u - 1)⁻¹ * c))
            (Pi.single j 1) i =
          ((![![Polynomial.X * Polynomial.C (a : K), 0, 0],
              ![0, Polynomial.X * Polynomial.C ((a⁻¹ : Kˣ) : K), 0],
              ![Polynomial.X * ((Polynomial.X - 1) * Polynomial.C ((u - 1)⁻¹ * b)),
                Polynomial.X * ((Polynomial.X - 1) * Polynomial.C ((u - 1)⁻¹ * c)),
                Polynomial.X]] :
            Fin 3 → Fin 3 → Polynomial K) i j).eval (t : K) := by
        intro t i j
        rw [hG]
        fin_cases i <;> fin_cases j <;> simp <;> ring
      refine ⟨Set.range (fun t : Kˣ => G t 0 0) ∪
        Set.range (fun t : Kˣ =>
          G a (((t : K) - 1) * ((u - 1)⁻¹ * b)) (((t : K) - 1) * ((u - 1)⁻¹ * c))),
        ?_, Or.inl ⟨1, rfl⟩, Or.inr ⟨Units.mk0 u hu0, ?_⟩, ?_⟩
      · rintro x (⟨t, rfl⟩ | ⟨t, rfl⟩)
        · exact (hM _).2 ⟨_, _, _, rfl⟩
        · exact (hM _).2 ⟨_, _, _, rfl⟩
      · show G a ((u - 1) * ((u - 1)⁻¹ * b)) ((u - 1) * ((u - 1)⁻¹ * c)) = G a b c
        rw [mul_inv_cancel_left₀ hu1', mul_inv_cancel_left₀ hu1']
      · refine IsPreconnected.union (G a 0 0) ⟨a, rfl⟩ ⟨1, ?_⟩
          (curve (fun t : Kˣ => G t 0 0) _ hE1 τ hτ)
          (curve (fun t : Kˣ =>
            G a (((t : K) - 1) * ((u - 1)⁻¹ * b)) (((t : K) - 1) * ((u - 1)⁻¹ * c)))
            _ hE2 τ hτ)
        show G a (((1 : K) - 1) * ((u - 1)⁻¹ * b)) (((1 : K) - 1) * ((u - 1)⁻¹ * c)) = G a 0 0
        rw [sub_self, zero_mul, zero_mul]
    rcases h3 Q L hLtop M hMSO ⟨⟨1, M.one_mem⟩, conn _ rfl⟩ hStab with hEq | hEq
    · have h5 : G 1 0 1 ∈ M := (hM _).2 ⟨_, _, _, rfl⟩
      have h5' : G 1 0 1 ∈ (M : Set ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K))) := h5
      rw [hEq] at h5'
      obtain ⟨-, h6⟩ := h5'
      have h7 := (hL _).1 (h6 (Pi.single 1 1) ((hL _).2 ⟨by simp, by simp⟩))
      rw [hG] at h7
      simp at h7
    · have h5 : S ∈ OMA.S_mo_370088.specialOrthogonal Q := by
        show (∀ v, Q (S v) = Q v) ∧ LinearMap.det S.toLinearMap = 1
        refine ⟨fun v => ?_, ?_⟩
        · rw [hQ, hQ, hS]
          show v 1 * v 0 = v 0 * v 1
          ring
        · rw [hdet]
          simp [hS]
      rw [← hEq] at h5
      obtain ⟨a, b, c, h6⟩ := (hM S).1 h5
      have h7 : S (Pi.single 0 1) = G a b c (Pi.single 0 1) := by rw [h6]
      rw [hS, hG] at h7
      have h8 := congrFun h7 0
      exact a.ne_zero (by simpa using h8.symm)
  exact key _ (h (AlgebraicClosure (ULift ℚ)) 3 le_rfl)
