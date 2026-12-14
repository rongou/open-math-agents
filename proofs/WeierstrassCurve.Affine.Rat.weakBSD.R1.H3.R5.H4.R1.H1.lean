import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5_H4_R1

-- Credit: @Oceanswave

/-!
# Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H4.R1.H1`

We prove unconditional log-concavity of the 2-descent product `D n * s n` for every elliptic
curve `E` over `ℚ`:
1. **Quotient tower log-concavity**: for any `AddCommGroup A` and `H k := (2^k • ·).range`, if
   `Nat.card (A ⧸ H (n + 1)) = 0` then `A ⧸ H (n + 1)` is infinite and the canonical surjection
   `A ⧸ H (n + 2) →+ A ⧸ H (n + 1)` forces `Nat.card (A ⧸ H (n + 2)) = 0`. Otherwise
   `A ⧸ H (n + 1)` is finite, hence `A ⧸ H 1` is finite, and the ascending chain of kernels
   `K k := ((H (k + 1)).addSubgroupOf (H k)).comap (π k)` has non-increasing positive indices
   satisfying `(H (k + 1)).index = (K k).index * (H k).index`, yielding
   `D (n + 2) * D n ≤ D (n + 1) ^ 2`.
2. **Torsion tower log-concavity**: for any `AddCommGroup B` and `T k := B[2^k]`, if
   `Nat.card (T (n + 1)) = 0` then the inclusion `T (n + 1) ↪ T (n + 2)` forces
   `Nat.card (T (n + 2)) = 0`. Otherwise `T (n + 1)` is finite, hence `T 1` is finite, and the
   descending images `I k := (2^k • · : T (k + 1) →+ T 1).range` have non-increasing cardinalities
   satisfying `Nat.card (T (k + 1)) = Nat.card (I k) * Nat.card (T k)`, yielding
   `s (n + 2) * s n ≤ s (n + 1) ^ 2`.
3. Multiplying the two inequalities gives `D (n + 2) * s (n + 2) * (D n * s n) ≤ (D (n + 1) * s (n + 1)) ^ 2`.
-/

private lemma quotient_tower_logConcave {A : Type*} [AddCommGroup A] (n : ℕ) :
    let D : ℕ → ℕ := fun k ↦
      Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ k) : A →+ A).range)
    D (n + 2) * D n ≤ D (n + 1) ^ 2 := by
  dsimp only
  set H : ℕ → AddSubgroup A := fun k => (nsmulAddMonoidHom (2 ^ k) : A →+ A).range
  by_cases h0 : Nat.card (A ⧸ H (n + 1)) = 0
  · rcases Nat.card_eq_zero.mp h0 with hemp | hinf1
    · exact (hemp.false 0).elim
    · have hle : H (n + 2) ≤ H (n + 1) :=
        OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.range_nsmul_pow_succ_le (A := A) 2 (n + 1)
      let φ : A ⧸ H (n + 2) →+ A ⧸ H (n + 1) :=
        QuotientAddGroup.lift (H (n + 2)) (QuotientAddGroup.mk' (H (n + 1)))
          (fun x hx => (QuotientAddGroup.eq_zero_iff x).mpr (hle hx))
      have hsurj : Function.Surjective φ := by
        intro z
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
        exact ⟨QuotientAddGroup.mk x, rfl⟩
      have hinf2 : Infinite (A ⧸ H (n + 2)) := @Infinite.of_surjective _ _ hinf1 φ hsurj
      have h02 : Nat.card (A ⧸ H (n + 2)) = 0 := @Nat.card_eq_zero_of_infinite _ hinf2
      rw [h02, zero_mul]
      exact Nat.zero_le _
  · have hfin_np1 : Finite (A ⧸ H (n + 1)) := Nat.finite_of_card_ne_zero h0
    have hle1 : H (n + 1) ≤ H 1 := by
      intro x hx
      obtain ⟨y, rfl⟩ := hx
      refine ⟨(2 ^ n : ℕ) • y, ?_⟩
      show (2 ^ 1 : ℕ) • (2 ^ n : ℕ) • y = (2 ^ (n + 1) : ℕ) • y
      rw [pow_one, ← mul_smul, ← pow_succ']
    let ψ : A ⧸ H (n + 1) →+ A ⧸ H 1 :=
      QuotientAddGroup.lift (H (n + 1)) (QuotientAddGroup.mk' (H 1))
        (fun x hx => (QuotientAddGroup.eq_zero_iff x).mpr (hle1 hx))
    have hψ_surj : Function.Surjective ψ := by
      intro z
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      exact ⟨QuotientAddGroup.mk x, rfl⟩
    have hfin1 : Finite (A ⧸ H 1) := @Finite.of_surjective _ _ hfin_np1 ψ hψ_surj
    have hH1_pos : 0 < (H 1).index := by
      change 0 < Nat.card (A ⧸ H 1)
      exact @Nat.card_pos (A ⧸ H 1) inferInstance hfin1
    let π : ∀ k : ℕ, A →+ H k := fun k =>
      { toFun := fun x => ⟨(2 ^ k : ℕ) • x, ⟨x, rfl⟩⟩
        map_zero' := by ext; simp
        map_add' := fun x y => by ext; simp [smul_add] }
    have hπ_surj : ∀ k : ℕ, Function.Surjective (π k) := by
      intro k ⟨y, x, hx⟩
      exact ⟨x, Subtype.ext hx⟩
    set K : ℕ → AddSubgroup A := fun k => ((H (k + 1)).addSubgroupOf (H k)).comap (π k)
    have hmem_K : ∀ k x, x ∈ K k ↔ (2 ^ k : ℕ) • x ∈ H (k + 1) := fun _ _ => Iff.rfl
    have hH1_le_K : ∀ k, H 1 ≤ K k := by
      intro k x hx
      obtain ⟨y, rfl⟩ := hx
      rw [hmem_K]
      refine ⟨y, ?_⟩
      show (2 ^ (k + 1) : ℕ) • y = (2 ^ k : ℕ) • (2 ^ 1 : ℕ) • y
      rw [pow_one, pow_succ, mul_smul]
    have hK_mono : ∀ k, K k ≤ K (k + 1) := by
      intro k x hx
      rw [hmem_K] at hx ⊢
      obtain ⟨y, hy⟩ := hx
      refine ⟨y, ?_⟩
      show (2 ^ (k + 2) : ℕ) • y = (2 ^ (k + 1) : ℕ) • x
      have hy' : (2 ^ (k + 1) : ℕ) • y = (2 ^ k : ℕ) • x := hy
      calc (2 ^ (k + 2) : ℕ) • y
          = (2 : ℕ) • (2 ^ (k + 1) : ℕ) • y := by rw [pow_succ', mul_smul]
        _ = (2 : ℕ) • (2 ^ k : ℕ) • x := by rw [hy']
        _ = (2 ^ (k + 1) : ℕ) • x := by rw [← mul_smul, ← pow_succ']
    have hrel_eq : ∀ k, (H (k + 1)).relIndex (H k) = (K k).index := by
      intro k
      dsimp [K, AddSubgroup.relIndex]
      exact (AddSubgroup.index_comap_of_surjective ((H (k + 1)).addSubgroupOf (H k)) (hπ_surj k)).symm
    have hK_pos : ∀ k, 0 < (K k).index := by
      intro k
      have hmul := AddSubgroup.relIndex_mul_index (hH1_le_K k)
      have hne : (K k).index ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at hmul
        exact hH1_pos.ne' hmul.symm
      exact Nat.pos_of_ne_zero hne
    have hK_anti : (K (n + 1)).index ≤ (K n).index := by
      have hmul := AddSubgroup.relIndex_mul_index (hK_mono n)
      exact Nat.le_of_dvd (hK_pos n) ⟨(K n).relIndex (K (n + 1)), by linarith⟩
    have hstep : ∀ k, (H (k + 1)).index = (K k).index * (H k).index := by
      intro k
      have hle := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.range_nsmul_pow_succ_le (A := A) 2 k
      have hmul := AddSubgroup.relIndex_mul_index hle
      rw [hrel_eq k] at hmul
      exact hmul.symm
    change (H (n + 2)).index * (H n).index ≤ (H (n + 1)).index ^ 2
    rw [hstep (n + 1), hstep n]
    calc (K (n + 1)).index * ((K n).index * (H n).index) * (H n).index
        = (K (n + 1)).index * ((K n).index * (H n).index ^ 2) := by ring
      _ ≤ (K n).index * ((K n).index * (H n).index ^ 2) := Nat.mul_le_mul_right _ hK_anti
      _ = ((K n).index * (H n).index) ^ 2 := by ring

private lemma torsion_tower_logConcave {B : Type*} [AddCommGroup B] (n : ℕ) :
    let s : ℕ → ℕ := fun k ↦ Nat.card {x : B // (2 ^ k : ℕ) • x = 0}
    s (n + 2) * s n ≤ s (n + 1) ^ 2 := by
  dsimp only
  by_cases h0 : Nat.card {x : B // (2 ^ (n + 1) : ℕ) • x = 0} = 0
  · rcases Nat.card_eq_zero.mp h0 with hemp | hinf1
    · exact (hemp.false ⟨0, smul_zero _⟩).elim
    · let ι : {x : B // (2 ^ (n + 1) : ℕ) • x = 0} → {x : B // (2 ^ (n + 2) : ℕ) • x = 0} :=
        fun x => ⟨x.1, by rw [pow_succ', mul_smul, x.2, smul_zero]⟩
      have hinj : Function.Injective ι := fun a b hab => by
        have h := congrArg Subtype.val hab
        exact Subtype.ext h
      have hinf2 : Infinite {x : B // (2 ^ (n + 2) : ℕ) • x = 0} :=
        @Infinite.of_injective _ _ hinf1 ι hinj
      have h02 : Nat.card {x : B // (2 ^ (n + 2) : ℕ) • x = 0} = 0 :=
        @Nat.card_eq_zero_of_infinite _ hinf2
      rw [h02, zero_mul]
      exact Nat.zero_le _
  · have hfin_np1 : Finite {x : B // (2 ^ (n + 1) : ℕ) • x = 0} := Nat.finite_of_card_ne_zero h0
    let j : {x : B // (2 : ℕ) • x = 0} → {x : B // (2 ^ (n + 1) : ℕ) • x = 0} :=
      fun x => ⟨x.1, by rw [pow_succ, mul_smul, x.2, smul_zero]⟩
    have hj_inj : Function.Injective j := fun a b hab => by
      have h := congrArg Subtype.val hab
      exact Subtype.ext h
    have hfin1 : Finite {x : B // (2 : ℕ) • x = 0} := @Finite.of_injective _ _ hfin_np1 j hj_inj
    set T : ℕ → AddSubgroup B := fun k => (nsmulAddMonoidHom (2 ^ k) : B →+ B).ker
    have hcard_T : ∀ k, Nat.card {x : B // (2 ^ k : ℕ) • x = 0} = Nat.card (T k) :=
      fun _ => Nat.card_congr (Equiv.subtypeEquivRight (fun _ => Iff.rfl))
    have hT1_fin : Finite (T 1) := by
      have heq : {x : B // (2 : ℕ) • x = 0} ≃ T 1 :=
        Equiv.subtypeEquivRight (fun x => by simp [T])
      exact @Finite.of_equiv _ _ hfin1 heq
    let θ : ∀ k : ℕ, T (k + 1) →+ T 1 := fun k =>
      { toFun := fun x => ⟨(2 ^ k : ℕ) • (x : B), by
          show (2 ^ 1 : ℕ) • (2 ^ k : ℕ) • (x : B) = 0
          rw [pow_one, ← mul_smul, ← pow_succ']
          exact x.2⟩
        map_zero' := by ext; simp
        map_add' := fun x y => by ext; simp [smul_add] }
    set I : ℕ → AddSubgroup (T 1) := fun k => (θ k).range
    have hI_fin : ∀ k, Finite (I k) := fun _ => @Subtype.finite _ hT1_fin _
    have hI_anti_le : I (n + 1) ≤ I n := by
      intro y hy
      obtain ⟨⟨x, hx⟩, rfl⟩ := hy
      have hx' : (2 : ℕ) • x ∈ T (n + 1) := by
        show (2 ^ (n + 1) : ℕ) • (2 : ℕ) • x = 0
        rw [← mul_smul, ← pow_succ]
        exact hx
      refine ⟨⟨(2 : ℕ) • x, hx'⟩, ?_⟩
      ext
      show (2 ^ n : ℕ) • (2 : ℕ) • x = (2 ^ (n + 1) : ℕ) • x
      rw [← mul_smul, pow_succ]
    have hI_anti : Nat.card (I (n + 1)) ≤ Nat.card (I n) := by
      refine @Nat.card_le_card_of_injective (I (n + 1)) (I n) (hI_fin n)
        (fun z => ⟨z.1, hI_anti_le z.2⟩) ?_
      intro a b hab
      exact Subtype.ext (Subtype.mk.inj hab)
    have hker_card : ∀ k, Nat.card (θ k).ker = Nat.card (T k) := by
      intro k
      apply Nat.card_congr
      refine
        { toFun := fun z => ⟨z.1.1, by
            have hz : θ k z.1 = 0 := z.2
            exact congrArg Subtype.val hz⟩
          invFun := fun x => ⟨⟨x.1, by
            show (2 ^ (k + 1) : ℕ) • x.1 = 0
            have hx0 : (2 ^ k : ℕ) • x.1 = 0 := x.2
            rw [pow_succ', mul_smul, hx0, smul_zero]⟩, by
            ext
            exact x.2⟩
          left_inv := fun _ => by ext; rfl
          right_inv := fun _ => by ext; rfl }
    have hstep : ∀ k, Nat.card (T (k + 1)) = Nat.card (I k) * Nat.card (T k) := by
      intro k
      rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (θ k).ker]
      have hquot : Nat.card (T (k + 1) ⧸ (θ k).ker) = Nat.card (I k) :=
        Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (θ k)).toEquiv
      rw [hquot, hker_card k]
    rw [hcard_T (n + 2), hcard_T (n + 1), hcard_T n, hstep (n + 1), hstep n]
    calc Nat.card (I (n + 1)) * (Nat.card (I n) * Nat.card (T n)) * Nat.card (T n)
        = Nat.card (I (n + 1)) * (Nat.card (I n) * Nat.card (T n) ^ 2) := by ring
      _ ≤ Nat.card (I n) * (Nat.card (I n) * Nat.card (T n) ^ 2) := Nat.mul_le_mul_right _ hI_anti
      _ = (Nat.card (I n) * Nat.card (T n)) ^ 2 := by ring

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5_H4_R1.H1 := by
  dsimp only [OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5_H4_R1.H1]
  intro E _ n
  have hD := quotient_tower_logConcave (A := E.Point) n
  have hs := torsion_tower_logConcave (B := E.tateShafarevich) n
  dsimp only at hD hs ⊢
  calc Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ (n + 2)) : E.Point →+ E.Point).range) *
        Nat.card {x : E.tateShafarevich // (2 ^ (n + 2) : ℕ) • x = 0} *
        (Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) *
          Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0})
      = (Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ (n + 2)) : E.Point →+ E.Point).range) *
          Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)) *
        (Nat.card {x : E.tateShafarevich // (2 ^ (n + 2) : ℕ) • x = 0} *
          Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}) := by ring
    _ ≤ Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ (n + 1)) : E.Point →+ E.Point).range) ^ 2 *
        Nat.card {x : E.tateShafarevich // (2 ^ (n + 1) : ℕ) • x = 0} ^ 2 := Nat.mul_le_mul hD hs
    _ = (Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ (n + 1)) : E.Point →+ E.Point).range) *
          Nat.card {x : E.tateShafarevich // (2 ^ (n + 1) : ℕ) • x = 0}) ^ 2 := by ring
