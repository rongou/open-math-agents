import OMAStatements.S_mo_449861

namespace OMA.P_mo_449861

open OMA.S_mo_449861

/-! ## Part 2: Injective Integral Extensions Preserve Krull Dimension -/

private theorem part2_proof : part2_integral_extension_preserves_dim := by
  intro R S _ _ _ _ hinj
  apply le_antisymm
  · rw [ringKrullDim, ringKrullDim, Order.krullDim]
    refine iSup_le fun l => ?_
    have hbot : Ideal.comap (algebraMap R S) (⊥ : Ideal S) ≤ l.head.asIdeal := by
      rw [Ideal.comap_bot_of_injective (algebraMap R S) hinj]
      exact bot_le
    obtain ⟨P0, _, hP0_prime, hP0_over⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal (⊥ : Ideal S) hbot
    have : P0.IsPrime := hP0_prime
    have : P0.LiesOver l.head.asIdeal := ⟨hP0_over.symm⟩
    obtain ⟨L, hlen, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P0
    rw [← hlen]
    exact le_iSup (fun s : LTSeries (PrimeSpectrum S) => (s.length : WithBot ℕ∞)) L
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
    intro p q hpq
    exact Ideal.IsIntegral.comap_lt_comap hpq

/-! ## Part 1: Krull Dimension of the n-Torus Representation Ring -/

private noncomputable def evalPrefix (n k : ℕ) :
    MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) ℤ :=
  (MvPolynomial.aeval (R := ℤ)
    (fun i : Fin n => if i.val < k then (1 : MvPolynomial (Fin n) ℤ) else MvPolynomial.X i)).toRingHom

private theorem evalPrefix_comp (n k : ℕ) :
    (evalPrefix n (k + 1)).comp (evalPrefix n k) = evalPrefix n (k + 1) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [evalPrefix]
  · intro i
    simp only [RingHom.comp_apply, evalPrefix, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      MvPolynomial.aeval_X]
    by_cases h : i.val < k
    · have h1 : i.val < k + 1 := Nat.lt_succ_of_lt h
      simp [h, h1]
    · simp [h]

private theorem eval_ones_evalPrefix (n k : ℕ) (p : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.eval (fun _ : Fin n => (1 : ℤ)) (evalPrefix n k p) =
      MvPolynomial.eval (fun _ : Fin n => (1 : ℤ)) p := by
  have hcomp :
      (MvPolynomial.eval (fun _ : Fin n => (1 : ℤ))).comp (evalPrefix n k) =
        MvPolynomial.eval (fun _ : Fin n => (1 : ℤ)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evalPrefix]
    · intro i
      simp only [RingHom.comp_apply, evalPrefix, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.aeval_X, MvPolynomial.eval_X]
      split_ifs <;> simp
  exact DFunLike.congr_fun hcomp p

private theorem ideal_span_two_isPrime : (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : ℤ) ∈ Ideal.span ({(2 : ℤ)} : Set ℤ) := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨c, hc⟩
    omega
  · intro a b hab
    rw [Ideal.mem_span_singleton] at hab
    rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    rcases Int.emod_two_eq_zero_or_one a with ha | ha
    · exact Or.inl (Int.dvd_of_emod_eq_zero ha)
    · rcases Int.emod_two_eq_zero_or_one b with hb | hb
      · exact Or.inr (Int.dvd_of_emod_eq_zero hb)
      · have hmod : (a * b) % 2 = 0 := Int.emod_eq_zero_of_dvd hab
        rw [Int.mul_emod, ha, hb] at hmod
        omega

private noncomputable def evalModTwo (n : ℕ) :
    MvPolynomial (Fin n) ℤ →+* (ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) :=
  MvPolynomial.eval₂Hom (Ideal.Quotient.mk (Ideal.span ({(2 : ℤ)} : Set ℤ))) (fun _ => 1)

private theorem evalModTwo_comp_evalPrefix (n : ℕ) :
    (evalModTwo n).comp (evalPrefix n n) = evalModTwo n := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [evalModTwo, evalPrefix]
  · intro i
    simp [evalModTwo, evalPrefix]

private noncomputable def chainIdeal (n : ℕ) (k : Fin (n + 2)) : Ideal (MvPolynomial (Fin n) ℤ) :=
  if k.val ≤ n then RingHom.ker (evalPrefix n k.val) else RingHom.ker (evalModTwo n)

private theorem chainIdeal_isPrime (n : ℕ) (k : Fin (n + 2)) : (chainIdeal n k).IsPrime := by
  unfold chainIdeal
  split_ifs
  · exact RingHom.ker_isPrime (evalPrefix n k.val)
  · have : (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsPrime := ideal_span_two_isPrime
    exact RingHom.ker_isPrime (evalModTwo n)

private theorem chainIdeal_disjoint (n : ℕ) (k : Fin (n + 2)) :
    Disjoint (Submonoid.powers (∏ i : Fin n, MvPolynomial.X i : MvPolynomial (Fin n) ℤ) :
      Set (MvPolynomial (Fin n) ℤ)) (chainIdeal n k : Set (MvPolynomial (Fin n) ℤ)) := by
  rw [Set.disjoint_left]
  rintro x ⟨m, rfl⟩ hx
  unfold chainIdeal at hx
  split_ifs at hx
  · rw [SetLike.mem_coe, RingHom.mem_ker] at hx
    have h1 := congrArg (MvPolynomial.eval (fun _ : Fin n => (1 : ℤ))) hx
    rw [eval_ones_evalPrefix, map_zero, map_pow, map_prod] at h1
    simp at h1
  · rw [SetLike.mem_coe, RingHom.mem_ker] at hx
    rw [map_pow, map_prod] at hx
    have h1 : (1 : ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) = 0 := by
      simpa [evalModTwo] using hx
    have h2 : (1 : ℤ) ∈ Ideal.span ({(2 : ℤ)} : Set ℤ) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact h1
    rw [Ideal.mem_span_singleton] at h2
    rcases h2 with ⟨c, hc⟩
    omega

private theorem chainIdeal_strictMono (n : ℕ) : StrictMono (chainIdeal n) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun k => ?_
  have hk_le : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  by_cases hkn : k.val < n
  · have hk1_le : k.val + 1 ≤ n := Nat.succ_le_of_lt hkn
    have hle : chainIdeal n k.castSucc ≤ chainIdeal n k.succ := by
      intro p hp
      simp only [chainIdeal, Fin.val_castSucc, Fin.val_succ, hk_le, hk1_le, ↓reduceIte,
        RingHom.mem_ker] at hp ⊢
      have hc := DFunLike.congr_fun (evalPrefix_comp n k.val) p
      rw [RingHom.comp_apply, hp, map_zero] at hc
      exact hc.symm
    refine lt_of_le_of_ne hle fun heq => ?_
    let w : MvPolynomial (Fin n) ℤ := MvPolynomial.X ⟨k.val, hkn⟩ - 1
    have hw_succ : w ∈ chainIdeal n k.succ := by
      simp [chainIdeal, Fin.val_succ, hk1_le, RingHom.mem_ker, evalPrefix, w]
    rw [← heq] at hw_succ
    simp only [chainIdeal, Fin.val_castSucc, hk_le, ↓reduceIte, RingHom.mem_ker, evalPrefix,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, w, map_sub, MvPolynomial.aeval_X, map_one,
      lt_self_iff_false, ↓reduceIte] at hw_succ
    have h0 := congrArg (MvPolynomial.eval (fun _ : Fin n => (0 : ℤ))) hw_succ
    simp at h0
  · have hkeq : k.val = n := Nat.le_antisymm hk_le (Nat.not_lt.mp hkn)
    have hle : chainIdeal n k.castSucc ≤ chainIdeal n k.succ := by
      intro p hp
      simp only [chainIdeal, Fin.val_castSucc, Fin.val_succ, hkeq, le_refl, Nat.not_succ_le_self,
        ↓reduceIte, RingHom.mem_ker] at hp ⊢
      have hc := DFunLike.congr_fun (evalModTwo_comp_evalPrefix n) p
      rw [RingHom.comp_apply, hp, map_zero] at hc
      exact hc.symm
    refine lt_of_le_of_ne hle fun heq => ?_
    have hw_succ : (2 : MvPolynomial (Fin n) ℤ) ∈ chainIdeal n k.succ := by
      simp only [chainIdeal, Fin.val_succ, hkeq, Nat.not_succ_le_self, ↓reduceIte, RingHom.mem_ker,
        evalModTwo, map_ofNat]
      rw [← map_ofNat (Ideal.Quotient.mk (Ideal.span ({(2 : ℤ)} : Set ℤ))) 2,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton (2 : ℤ))
    rw [← heq] at hw_succ
    simp only [chainIdeal, Fin.val_castSucc, hk_le, ↓reduceIte, RingHom.mem_ker, map_ofNat] at hw_succ
    have h0 := congrArg (MvPolynomial.eval (fun _ : Fin n => (0 : ℤ))) hw_succ
    rw [map_ofNat, map_zero] at h0
    omega

private theorem not_isField_int : ¬ IsField ℤ := by
  intro h
  rcases h.mul_inv_cancel (by decide : (2 : ℤ) ≠ 0) with ⟨x, hx⟩
  omega

private theorem part1_proof : part1_torus_rep_ring_dim := by
  intro n
  let A := MvPolynomial (Fin n) ℤ
  let f : A := ∏ i : Fin n, MvPolynomial.X i
  let M : Submonoid A := Submonoid.powers f
  apply le_antisymm
  · have hle_poly : ringKrullDim (TorusRepRing n) ≤ ringKrullDim A := by
      apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A (TorusRepRing n)))
      intro p q hpq
      exact (IsLocalization.orderIsoOfPrime M (TorusRepRing n)).lt_iff_lt.mpr
        (show (⟨p.asIdeal, p.isPrime⟩ : {I : Ideal (TorusRepRing n) // I.IsPrime}) <
          ⟨q.asIdeal, q.isPrime⟩ from hpq)
    calc
      ringKrullDim (TorusRepRing n) ≤ ringKrullDim A := hle_poly
      _ = ringKrullDim ℤ + Nat.card (Fin n) := MvPolynomial.ringKrullDim_of_isNoetherianRing
      _ = 1 + (n : WithBot ℕ∞) := by
        rw [IsPrincipalIdealRing.ringKrullDim_eq_one ℤ not_isField_int,
          Nat.card_eq_fintype_card, Fintype.card_fin]
      _ = (n : WithBot ℕ∞) + 1 := add_comm 1 (n : WithBot ℕ∞)
  · let e := IsLocalization.orderIsoOfPrime M (TorusRepRing n)
    let liftPrime : Fin (n + 2) → PrimeSpectrum (TorusRepRing n) := fun k =>
      let q := e.symm ⟨chainIdeal n k, chainIdeal_isPrime n k, chainIdeal_disjoint n k⟩
      ⟨q.1, q.2⟩
    have hstrict : StrictMono liftPrime := by
      intro i j hij
      change (e.symm ⟨chainIdeal n i, chainIdeal_isPrime n i, chainIdeal_disjoint n i⟩).1 <
        (e.symm ⟨chainIdeal n j, chainIdeal_isPrime n j, chainIdeal_disjoint n j⟩).1
      exact e.symm.strictMono (chainIdeal_strictMono n hij)
    let s : LTSeries (PrimeSpectrum (TorusRepRing n)) :=
      { length := n + 1
        toFun := liftPrime
        step := fun _ => hstrict Fin.castSucc_lt_succ }
    have hlen : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (TorusRepRing n) := by
      rw [ringKrullDim, Order.krullDim]
      exact le_iSup (fun t : LTSeries (PrimeSpectrum (TorusRepRing n)) => (t.length : WithBot ℕ∞)) s
    simpa [Nat.cast_add, Nat.cast_one] using hlen

/-! ## Part 3: Segal's Dimension Formula -/

private theorem part3_proof : part3_rep_ring_dim_eq_rank_add_one := by
  intro n R _ _ _ hinj
  exact (part2_proof R (TorusRepRing n) hinj).trans (part1_proof n)

end OMA.P_mo_449861

theorem OMA.solution : type_of% @OMA.S_mo_449861.main :=
  ⟨OMA.P_mo_449861.part1_proof,
   OMA.P_mo_449861.part2_proof,
   OMA.P_mo_449861.part3_proof⟩
