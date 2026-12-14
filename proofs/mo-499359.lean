import OMAStatements.S_mo_499359

namespace OMA.S_mo_499359.Proof

open OMA.S_mo_499359 Matrix

/-! ### Section 1: General Nonabelian Cohomology (`Parts 1 & 2`) -/

private theorem quot_eq_iff {α : Type*} {r : α → α → Prop} (hr : Equivalence r) {x y : α} :
    Quot.mk r x = Quot.mk r y ↔ r x y := by
  constructor
  · intro h
    let s : Setoid α := ⟨r, hr⟩
    have hq : @Quotient.mk α s x = @Quotient.mk α s y :=
      congrArg (Quot.lift (@Quotient.mk α s) (fun _ _ hrel => Quotient.sound hrel)) h
    exact Quotient.exact hq
  · exact Quot.sound

private theorem outerInvConj_equiv {G : Type*} [Group G] (θ : MulAut G) :
    Equivalence (OuterInvConj θ) where
  refl x := ⟨1, by simp⟩
  symm := fun ⟨h, hh⟩ => ⟨h⁻¹, by
    rw [hh]
    simp [mul_assoc]⟩
  trans := fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ => ⟨h₂ * h₁, by
    rw [hh₂, hh₁, map_mul, _root_.mul_inv_rev]
    simp [mul_assoc]⟩

private theorem cocycle_map_one {Γ G : Type*} [Group Γ] [Group G] {act : Γ →* MulAut G}
    (a : NonabelianCocycle act) : a.toFun 1 = 1 := by
  have h := a.cocycle_law 1 1
  simp at h
  exact h

private theorem part1_triv (G : Type*) [Group G] (c : H1 (trivAction G)) :
    c = h1Basepoint (trivAction G) := by
  induction c using Quot.ind with
  | _ a =>
    apply Quot.sound
    refine ⟨1, fun γ => ?_⟩
    have hγ : γ = 1 := Subsingleton.elim γ 1
    rw [hγ, cocycle_map_one a]
    simp [trivialCocycle]

private def splittingsToH1 {Γ G : Type*} [Group Γ] [Group G] (act : Γ →* MulAut G) :
    SplittingClasses act → H1 act :=
  Quot.lift
    (fun s => Quot.mk _
      { toFun := fun γ => (s.toHom γ).fst
        cocycle_law := fun γ δ => by
          rw [s.toHom.map_mul]
          show (s.toHom γ).fst * (act (s.toHom γ).snd) (s.toHom δ).fst =
            (s.toHom γ).fst * (act γ) (s.toHom δ).fst
          rw [s.is_section γ] })
    (fun s₁ s₂ ⟨h, hh⟩ => Quot.sound ⟨h, fun γ => by
      have hγ := congrArg SemidirectProd.fst (hh γ)
      have hinv : ((⟨h, 1⟩ : SemidirectProd act)⁻¹) = ⟨h⁻¹, 1⟩ := by
        show SemidirectProd.mk ((act (1 : Γ)⁻¹) h⁻¹) (1 : Γ)⁻¹ = ⟨h⁻¹, 1⟩
        simp
      rw [hinv] at hγ
      have hsec := s₁.is_section γ
      have hmul : (((⟨h, 1⟩ : SemidirectProd act) * s₁.toHom γ) * ⟨h⁻¹, 1⟩).fst =
          h * (s₁.toHom γ).fst * ((act γ) h)⁻¹ := by
        change (h * (act 1) (s₁.toHom γ).fst) * (act (1 * (s₁.toHom γ).snd)) h⁻¹ = _
        rw [hsec]
        simp
      exact hγ.trans hmul⟩)

private theorem part2_splittings {Γ G : Type*} [Group Γ] [Group G] (act : Γ →* MulAut G) :
    Function.Bijective (h1ToSplittings act) := by
  constructor
  · intro x y hxy
    have h := congrArg (splittingsToH1 act) hxy
    have hleft : ∀ z : H1 act, splittingsToH1 act (h1ToSplittings act z) = z := by
      intro z
      induction z using Quot.ind with
      | _ a => rfl
    rwa [hleft x, hleft y] at h
  · intro y
    refine ⟨splittingsToH1 act y, ?_⟩
    induction y using Quot.ind with
    | _ s =>
      apply Quot.sound
      refine ⟨1, fun γ => ?_⟩
      have h1 : (⟨1, 1⟩ : SemidirectProd act) = 1 := rfl
      rw [h1, inv_one, one_mul, mul_one]
      cases h : s.toHom γ with
      | mk g δ =>
        have hsec : δ = γ := by
          have := s.is_section γ
          rw [h] at this
          exact this
        subst hsec
        show SemidirectProd.mk g δ = ⟨(s.toHom δ).fst, δ⟩
        rw [h]

private def outerInvToH1 {G : Type*} [Group G] (θ : MulAut G) (hθ : ∀ g : G, θ (θ g) = g) :
    OuterInvClasses θ → H1 (invAction θ hθ) :=
  Quot.lift
    (fun x => Quot.mk _
      { toFun := fun γ => match γ with
          | Z2.e => 1
          | Z2.s => x.1
        cocycle_law := fun γ δ => by
          cases γ <;> cases δ
          · exact (one_mul 1).symm
          · exact (one_mul x.1).symm
          · change x.1 = x.1 * θ 1
            rw [map_one, mul_one]
          · exact x.2.symm })
    (fun x y ⟨h, hh⟩ => Quot.sound ⟨h, fun γ => by
      cases γ
      · change (1 : G) = h * 1 * h⁻¹
        simp
      · exact hh⟩)

private theorem part2_outerInv {G : Type*} [Group G] (θ : MulAut G) (hθ : ∀ g : G, θ (θ g) = g) :
    Function.Bijective (h1ToOuterInv θ hθ) := by
  constructor
  · intro x y hxy
    have h := congrArg (outerInvToH1 θ hθ) hxy
    have hleft : ∀ z : H1 (invAction θ hθ), outerInvToH1 θ hθ (h1ToOuterInv θ hθ z) = z := by
      intro z
      induction z using Quot.ind with
      | _ a =>
        apply Quot.sound
        refine ⟨1, fun γ => ?_⟩
        cases γ
        · change a.toFun Z2.e = 1 * 1 * 1⁻¹
          have h1 : a.toFun Z2.e = 1 := cocycle_map_one a
          simp [h1]
        · change a.toFun Z2.s = 1 * a.toFun Z2.s * (θ 1)⁻¹
          simp
    rwa [hleft x, hleft y] at h
  · intro y
    refine ⟨outerInvToH1 θ hθ y, ?_⟩
    induction y using Quot.ind with
    | _ x => rfl

private def h1TwistInv {G : Type*} [Group G] (θ : MulAut G) (hθ : ∀ g : G, θ (θ g) = g)
    (g₀ : G) (hg₀ : g₀ * θ g₀ = 1) :
    H1 (twistAction θ hθ g₀ hg₀) → H1 (invAction θ hθ) :=
  Quot.lift
    (fun b => Quot.mk _
      { toFun := fun γ => match γ with
          | Z2.e => 1
          | Z2.s => b.toFun Z2.s * g₀
        cocycle_law := fun γ δ => by
          have h1 : b.toFun Z2.e = 1 := cocycle_map_one b
          have hcoc : b.toFun Z2.s * (g₀ * θ (b.toFun Z2.s) * g₀⁻¹) = 1 := by
            have hs := b.cocycle_law Z2.s Z2.s
            have hss : Z2.s * Z2.s = Z2.e := rfl
            rw [hss, h1] at hs
            exact hs.symm
          cases γ <;> cases δ
          · exact (one_mul 1).symm
          · exact (one_mul _).symm
          · change b.toFun Z2.s * g₀ = (b.toFun Z2.s * g₀) * θ 1
            rw [map_one, mul_one]
          · change (1 : G) = (b.toFun Z2.s * g₀) * θ (b.toFun Z2.s * g₀)
            rw [map_mul]
            have hmul : (b.toFun Z2.s * g₀) * (θ (b.toFun Z2.s) * θ g₀) =
                b.toFun Z2.s * (g₀ * θ (b.toFun Z2.s) * g₀⁻¹) := by
              have hinv : θ g₀ = g₀⁻¹ := eq_inv_of_mul_eq_one_right hg₀
              rw [hinv]
              simp only [mul_assoc]
            rw [hmul, hcoc] })
    (fun a b ⟨h, hh⟩ => Quot.sound ⟨h, fun γ => by
      cases γ
      · change (1 : G) = h * 1 * h⁻¹
        simp
      · change b.toFun Z2.s * g₀ = h * (a.toFun Z2.s * g₀) * (θ h)⁻¹
        have hs := hh Z2.s
        change b.toFun Z2.s = h * a.toFun Z2.s * (g₀ * θ h * g₀⁻¹)⁻¹ at hs
        rw [hs]
        simp [mul_assoc]⟩)

private theorem part2_twist {G : Type*} [Group G] (θ : MulAut G) (hθ : ∀ g : G, θ (θ g) = g)
    (g₀ : G) (hg₀ : g₀ * θ g₀ = 1) :
    Function.Bijective (h1Twist θ hθ g₀ hg₀) := by
  constructor
  · intro x y hxy
    have h := congrArg (h1TwistInv θ hθ g₀ hg₀) hxy
    have hleft : ∀ z : H1 (invAction θ hθ),
        h1TwistInv θ hθ g₀ hg₀ (h1Twist θ hθ g₀ hg₀ z) = z := by
      intro z
      induction z using Quot.ind with
      | _ a =>
        apply Quot.sound
        refine ⟨1, fun γ => ?_⟩
        cases γ
        · change a.toFun Z2.e = 1 * 1 * 1⁻¹
          have h1 : a.toFun Z2.e = 1 := cocycle_map_one a
          simp [h1]
        · change a.toFun Z2.s = 1 * (a.toFun Z2.s * g₀⁻¹ * g₀) * (θ 1)⁻¹
          simp
    rwa [hleft x, hleft y] at h
  · intro y
    refine ⟨h1TwistInv θ hθ g₀ hg₀ y, ?_⟩
    induction y using Quot.ind with
    | _ b =>
      apply Quot.sound
      refine ⟨1, fun γ => ?_⟩
      cases γ
      · change b.toFun Z2.e = 1 * 1 * 1⁻¹
        have h1 : b.toFun Z2.e = 1 := cocycle_map_one b
        simp [h1]
      · change b.toFun Z2.s = 1 * (b.toFun Z2.s * g₀ * g₀⁻¹) * (twistAut θ g₀ 1)⁻¹
        simp

/-! ### Section 2: Symmetric and Skew-Symmetric Matrix Congruence -/

private theorem mulVec_single_one {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    A.mulVec (Pi.single j 1) i = A i j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

private theorem dotProduct_single_mulVec_single {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    dotProduct (Pi.single i 1) (A.mulVec (Pi.single j 1)) = A i j := by
  rw [single_dotProduct, one_mul, mulVec_single_one]

private theorem matrix_eq_of_mulVec_eq {n : ℕ} {K : Type*} [Field K]
    {A B : Matrix (Fin n) (Fin n) K} (h : ∀ v : Fin n → K, A.mulVec v = B.mulVec v) :
    A = B := by
  ext i j
  have hv := congrFun (h (Pi.single j 1)) i
  rw [mulVec_single_one, mulVec_single_one] at hv
  exact hv

private theorem isUnit_of_mulVec_eq_zero {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (hM : ∀ v : Fin n → K, M.mulVec v = 0 → v = 0) :
    IsUnit M := by
  have hinj : Function.Injective M.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    exact hM
  have hsurj : Function.Surjective M.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) := LinearEquiv.ofBijective M.mulVecLin ⟨hinj, hsurj⟩
  let N : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' e.symm.toLinearMap
  have hMN : M * N = 1 := by
    apply matrix_eq_of_mulVec_eq
    intro v
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    have hN : N.mulVec v = e.symm v := by
      exact LinearMap.toMatrix'_mulVec e.symm.toLinearMap v
    rw [hN]
    exact e.apply_symm_apply v
  have hNM : N * M = 1 := by
    apply matrix_eq_of_mulVec_eq
    intro v
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    have hN : N.mulVec (M.mulVec v) = e.symm (M.mulVec v) := by
      exact LinearMap.toMatrix'_mulVec e.symm.toLinearMap (M.mulVec v)
    rw [hN]
    exact e.symm_apply_apply v
  exact ⟨⟨M, N, hMN, hNM⟩, rfl⟩

private theorem isUnit_of_vecMul_eq_zero {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (hM : ∀ v : Fin n → K, M.vecMul v = 0 → v = 0) :
    IsUnit M := by
  have ht : IsUnit M.transpose := by
    apply isUnit_of_mulVec_eq_zero
    intro v hv
    apply hM v
    rwa [← Matrix.mulVec_transpose]
  rcases ht with ⟨U, hU⟩
  refine ⟨⟨M, U⁻¹.1.transpose, ?_, ?_⟩, rfl⟩
  · have h1 : U⁻¹.1 * M.transpose = 1 := by rw [← hU]; exact U.inv_mul
    have h2 := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h2
    exact h2
  · have h1 : M.transpose * U⁻¹.1 = 1 := by rw [← hU]; exact U.mul_inv
    have h2 := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h2
    exact h2

private theorem mulVec_eq_zero_of_isUnit {n : ℕ} {K : Type*} [Field K]
    {M : Matrix (Fin n) (Fin n) K} (hM : IsUnit M) {v : Fin n → K} (hv : M.mulVec v = 0) :
    v = 0 := by
  rcases hM with ⟨U, rfl⟩
  have h := congrArg (U⁻¹.1.mulVec) hv
  rw [Matrix.mulVec_mulVec, U.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h
  exact h

private def unitTranspose {n : ℕ} {K : Type*} [Field K]
    (U : (Matrix (Fin n) (Fin n) K)ˣ) : (Matrix (Fin n) (Fin n) K)ˣ where
  val := U.1.transpose
  inv := U⁻¹.1.transpose
  val_inv := by rw [← Matrix.transpose_mul, U.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, U.mul_inv, Matrix.transpose_one]

private theorem dotProduct_mulVec_comm_of_symm {n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (hA : A.transpose = A) (x y : Fin n → K) :
    dotProduct x (A.mulVec y) = dotProduct y (A.mulVec x) := by
  simp only [dotProduct, Matrix.mulVec]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1; ext j; congr 1; ext i
  have hij : A i j = A j i := by
    have := congrFun (congrFun hA j) i
    simpa [Matrix.transpose_apply] using this
  rw [hij]; ring

private theorem exists_anisotropic_of_symm {n : ℕ} {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hA : A.transpose = A) (hu : IsUnit A) :
    ∃ v : Fin (n + 1) → K, dotProduct v (A.mulVec v) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hbil : ∀ x y : Fin (n + 1) → K, dotProduct x (A.mulVec y) = 0 := by
    intro x y
    have hxy := hall (x + y)
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hall x, hall y,
      zero_add, add_zero, dotProduct_mulVec_comm_of_symm hA y x, ← two_mul] at hxy
    exact (mul_eq_zero.mp hxy).resolve_left h2
  have hA0 : A = 0 := by
    ext i j
    have h := hbil (Pi.single i 1) (Pi.single j 1)
    rw [dotProduct_single_mulVec_single] at h
    exact h
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hu
  rw [hA0, Matrix.det_zero] at hdet
  exact not_isUnit_zero hdet

private theorem symm_congruent_one {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (hsq : ∀ c : K, ∃ r : K, r * r = c) :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K), A.transpose = A → IsUnit A →
      ∃ P : (Matrix (Fin n) (Fin n) K)ˣ, P.1 * A * P.1.transpose = 1 := by
  intro n
  induction n with
  | zero =>
    intro A _ _
    refine ⟨1, ?_⟩
    ext i
    exact Fin.elim0 i
  | succ n ih =>
    intro A hA hu
    rcases exists_anisotropic_of_symm h2 hA hu with ⟨v, hv⟩
    rcases hsq (dotProduct v (A.mulVec v))⁻¹ with ⟨r, hr⟩
    let e₀ : Fin (n + 1) → K := r • v
    have he₀ : dotProduct e₀ (A.mulVec e₀) = 1 := by
      simp only [e₀, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      calc r * (r * dotProduct v (A.mulVec v))
          = (r * r) * dotProduct v (A.mulVec v) := by ring
        _ = (dotProduct v (A.mulVec v))⁻¹ * dotProduct v (A.mulVec v) := by rw [hr]
        _ = 1 := inv_mul_cancel₀ hv
    let u : Fin (n + 1) → K := A.mulVec e₀
    have he₀u : dotProduct e₀ u = 1 := he₀
    have he₀_ne : e₀ ≠ 0 := by
      intro h0
      rw [h0, zero_dotProduct] at he₀u
      exact zero_ne_one he₀u
    rcases Function.ne_iff.mp he₀_ne with ⟨k, hk⟩
    let w : Fin n → Fin (n + 1) → K :=
      fun j => Pi.single (k.succAbove j) 1 - u (k.succAbove j) • e₀
    have hw_orth : ∀ j : Fin n, dotProduct (w j) u = 0 := by
      intro j
      simp only [w, sub_dotProduct, smul_dotProduct, smul_eq_mul, he₀u, mul_one,
        single_dotProduct, one_mul, sub_self]
    let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Fin.cons e₀ w
    have hQ_unit : IsUnit Q := by
      apply isUnit_of_vecMul_eq_zero
      intro c hc
      have hdot : dotProduct (Q.vecMul c) u = 0 := by rw [hc, zero_dotProduct]
      have hdot_expand : dotProduct (Q.vecMul c) u =
          c 0 * dotProduct e₀ u + ∑ j : Fin n, c j.succ * dotProduct (w j) u := by
        simp only [dotProduct, Matrix.vecMul]
        conv_lhs =>
          arg 2; ext i
          rw [Fin.sum_univ_succ]
          simp only [Q, Fin.cons_zero, Fin.cons_succ, add_mul, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
      rw [hdot_expand, he₀u, mul_one] at hdot
      simp only [hw_orth, mul_zero, Finset.sum_const_zero, add_zero] at hdot
      have hc0 : c 0 = 0 := hdot
      have hsum_k : (∑ j' : Fin n, c j'.succ * u (k.succAbove j')) * e₀ k = 0 := by
        have hk0 := congrFun hc k
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, hc0, zero_mul, zero_add,
          Q, Fin.cons_succ, Pi.zero_apply, w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk0
        have hrew : ∑ j' : Fin n,
            c j'.succ * ((Pi.single (k.succAbove j') (1 : K) : Fin (n + 1) → K) k -
              u (k.succAbove j') * e₀ k) =
            -(∑ j' : Fin n, c j'.succ * u (k.succAbove j')) * e₀ k := by
          rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro j' _
          rw [Pi.single_eq_of_ne (Fin.succAbove_ne k j').symm]
          ring
        rw [hrew, neg_mul, neg_eq_zero] at hk0
        exact hk0
      have hsu : ∑ j' : Fin n, c j'.succ * u (k.succAbove j') = 0 :=
        (mul_eq_zero.mp hsum_k).resolve_right hk
      ext i
      refine Fin.cases hc0 ?_ i
      intro j
      have hkj := congrFun hc (k.succAbove j)
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, hc0, zero_mul, zero_add,
        Q, Fin.cons_succ, Pi.zero_apply, w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        mul_sub, Finset.sum_sub_distrib] at hkj
      have hterm1 : ∑ j' : Fin n,
          c j'.succ * ((Pi.single (k.succAbove j') (1 : K) : Fin (n + 1) → K) (k.succAbove j)) =
          c j.succ := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'
          have hne : k.succAbove j ≠ k.succAbove j' :=
            fun h => hj' (k.succAbove_right_injective h).symm
          rw [Pi.single_eq_of_ne hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hterm2 : ∑ j' : Fin n, c j'.succ * (u (k.succAbove j') * e₀ (k.succAbove j)) = 0 := by
        have : ∀ j' : Fin n, c j'.succ * (u (k.succAbove j') * e₀ (k.succAbove j)) =
            (c j'.succ * u (k.succAbove j')) * e₀ (k.succAbove j) := fun _ => by ring
        simp_rw [this, ← Finset.sum_mul, hsu, zero_mul]
      rw [hterm1, hterm2, sub_zero] at hkj
      exact hkj
    rcases hQ_unit with ⟨QU, hQU⟩
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Q * A * Q.transpose
    have hB_entry : ∀ i j, B i j = dotProduct (Q i) (A.mulVec (Q j)) := by
      intro i j
      simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    have hB00 : B 0 0 = 1 := by
      rw [hB_entry]; exact he₀
    have hB0s : ∀ j : Fin n, B 0 j.succ = 0 := by
      intro j
      rw [hB_entry, dotProduct_mulVec_comm_of_symm hA]
      exact hw_orth j
    have hBs0 : ∀ i : Fin n, B i.succ 0 = 0 := by
      intro i
      rw [hB_entry]
      exact hw_orth i
    have hB_symm : B.transpose = B := by
      simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, hA, Matrix.mul_assoc]
    have hB_unit : IsUnit B := by
      have hBeq : B = QU.1 * A * (unitTranspose QU).1 := by
        show Q * A * Q.transpose = QU.1 * A * QU.1.transpose
        rw [hQU]
      rw [hBeq]
      exact (QU.isUnit.mul hu).mul (unitTranspose QU).isUnit
    let B' : Matrix (Fin n) (Fin n) K := fun i j => B i.succ j.succ
    have hB'_symm : B'.transpose = B' := by
      ext i j
      exact congrFun (congrFun hB_symm i.succ) j.succ
    have hB'_unit : IsUnit B' := by
      apply isUnit_of_mulVec_eq_zero
      intro c hc
      have hBc : B.mulVec (Fin.cons 0 c) = 0 := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
            mul_zero, zero_add, hB0s, zero_mul, Finset.sum_const_zero, Pi.zero_apply]
        · intro j
          have hj := congrFun hc j
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
            mul_zero, zero_add, Pi.zero_apply, B'] at hj ⊢
          exact hj
      have h0 := mulVec_eq_zero_of_isUnit hB_unit hBc
      ext j
      simpa using congrFun h0 j.succ
    rcases ih B' hB'_symm hB'_unit with ⟨P', hP'⟩
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => P'.1 i' j') j) i
    let Linv : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => P'⁻¹.1 i' j') j) i
    have hL00 : L 0 0 = 1 := rfl
    have hL0s : ∀ j : Fin n, L 0 j.succ = 0 := fun _ => rfl
    have hLs0 : ∀ i : Fin n, L i.succ 0 = 0 := fun _ => rfl
    have hLss : ∀ i j : Fin n, L i.succ j.succ = P'.1 i j := fun _ _ => rfl
    have hLi00 : Linv 0 0 = 1 := rfl
    have hLi0s : ∀ j : Fin n, Linv 0 j.succ = 0 := fun _ => rfl
    have hLis0 : ∀ i : Fin n, Linv i.succ 0 = 0 := fun _ => rfl
    have hLiss : ∀ i j : Fin n, Linv i.succ j.succ = P'⁻¹.1 i j := fun _ _ => rfl
    have hLLinv : L * Linv = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · simp [hL00, hL0s, hLi00]
        · intro j'
          simp [hL00, hL0s, hLi0s, (Fin.succ_ne_zero j').symm]
      · intro i'
        refine Fin.cases ?_ ?_ j
        · simp [hLs0, hLss, hLis0]
        · intro j'
          have h := congrFun (congrFun P'.mul_inv i') j'
          rw [Matrix.mul_apply] at h
          simp only [hLs0, hLss, hLiss, zero_mul, zero_add, Matrix.one_apply, Fin.succ_inj] at h ⊢
          exact h
    have hLinvL : Linv * L = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · simp [hL00, hLi00, hLi0s]
        · intro j'
          simp [hL0s, hLi00, hLi0s, (Fin.succ_ne_zero j').symm]
      · intro i'
        refine Fin.cases ?_ ?_ j
        · simp [hLs0, hLis0, hLiss]
        · intro j'
          have h := congrFun (congrFun P'.inv_mul i') j'
          rw [Matrix.mul_apply] at h
          simp only [hLis0, hLiss, hLss, zero_mul, zero_add, Matrix.one_apply, Fin.succ_inj] at h ⊢
          exact h
    let LU : (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ := ⟨L, Linv, hLLinv, hLinvL⟩
    refine ⟨LU * QU, ?_⟩
    have hcalc : (LU * QU).1 * A * (LU * QU).1.transpose = L * B * L.transpose := by
      show (L * QU.1) * A * (L * QU.1).transpose = L * B * L.transpose
      rw [Matrix.transpose_mul, hQU]
      simp only [B, Matrix.mul_assoc]
    rw [hcalc]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ ?_ i
    · refine Fin.cases ?_ ?_ j
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, hL00, hL0s, hB00, hB0s]
      · intro j'
        simp [Matrix.mul_apply, Fin.sum_univ_succ, hL00, hL0s, hLs0, hB00, hB0s,
          (Fin.succ_ne_zero j').symm]
    · intro i'
      refine Fin.cases ?_ ?_ j
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, hL00, hL0s, hLs0, hBs0]
      · intro j'
        have h := congrFun (congrFun hP' i') j'
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
          hLs0, hLss, hBs0, zero_mul, zero_add, mul_zero, Matrix.one_apply,
          Fin.succ_inj] at h ⊢
        exact h

/-! ### Section 2b: Skew-Symmetric Matrix Congruence -/

private theorem fin_two_mul_succ_sum {m : ℕ} {K : Type*} [AddCommMonoid K]
    (f : Fin (2 * (m + 1)) → K) :
    ∑ i : Fin (2 * (m + 1)), f i =
      f 0 + (f 1 + ∑ t : Fin (2 * m), f t.succ.succ) := by
  change ∑ i : Fin (2 * m + 1 + 1), f i = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  rfl

private noncomputable def skipTwo {n : ℕ} (i₀ j₀ : Fin (n + 2)) (hne : i₀ ≠ j₀) : Fin n → Fin (n + 2) :=
  let j₀' : Fin (n + 1) := (Fin.exists_succAbove_eq hne.symm).choose
  fun t => i₀.succAbove (j₀'.succAbove t)

private theorem skipTwo_injective {n : ℕ} {i₀ j₀ : Fin (n + 2)} (hne : i₀ ≠ j₀) :
    Function.Injective (skipTwo i₀ j₀ hne) :=
  (Fin.succAbove_right_injective).comp Fin.succAbove_right_injective

private theorem skipTwo_ne_left {n : ℕ} {i₀ j₀ : Fin (n + 2)} (hne : i₀ ≠ j₀) (t : Fin n) :
    skipTwo i₀ j₀ hne t ≠ i₀ :=
  Fin.succAbove_ne i₀ _

private theorem skipTwo_ne_right {n : ℕ} {i₀ j₀ : Fin (n + 2)} (hne : i₀ ≠ j₀) (t : Fin n) :
    skipTwo i₀ j₀ hne t ≠ j₀ := by
  intro h
  have hj := (Fin.exists_succAbove_eq hne.symm).choose_spec
  have h1 : i₀.succAbove ((Fin.exists_succAbove_eq hne.symm).choose.succAbove t) =
      i₀.succAbove (Fin.exists_succAbove_eq hne.symm).choose := h.trans hj.symm
  exact Fin.succAbove_ne _ t (Fin.succAbove_right_injective h1)

private theorem dotProduct_mulVec_skew {n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (hA : A.transpose = -A) (x y : Fin n → K) :
    dotProduct x (A.mulVec y) = -dotProduct y (A.mulVec x) := by
  simp only [dotProduct, Matrix.mulVec, ← Finset.sum_neg_distrib]
  simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  congr 1; ext j; congr 1; ext i
  have hij : A i j = -A j i := by
    have := congrFun (congrFun hA j) i
    simpa [Matrix.transpose_apply] using this
  rw [hij]; ring

private theorem dotProduct_self_of_skew {n : ℕ} {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) {A : Matrix (Fin n) (Fin n) K} (hA : A.transpose = -A) (x : Fin n → K) :
    dotProduct x (A.mulVec x) = 0 := by
  have h := dotProduct_mulVec_skew hA x x
  have h2x : (2 : K) * dotProduct x (A.mulVec x) = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr h
  exact (mul_eq_zero.mp h2x).resolve_left h2

private theorem skew_congruent_sympMat {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    ∀ (m : ℕ) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K), A.transpose = -A → IsUnit A →
      ∃ P : (Matrix (Fin (2 * m)) (Fin (2 * m)) K)ˣ, P.1 * A * P.1.transpose = sympMat m K := by
  intro m
  induction m with
  | zero =>
    intro A _ _
    refine ⟨1, ?_⟩
    ext i
    exact Fin.elim0 i
  | succ m ih =>
    intro A hA hu
    have hAne : A ≠ 0 := by
      intro h0
      have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hu
      rw [h0, Matrix.det_zero] at hdet
      exact not_isUnit_zero hdet
    have hex : ∃ i₀ j₀ : Fin (2 * (m + 1)), A i₀ j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hAne
      ext i j
      exact hall i j
    rcases hex with ⟨i₀, j₀, hAij⟩
    have hdiag : ∀ i, A i i = 0 := by
      intro i
      have h := dotProduct_self_of_skew h2 hA (Pi.single i 1)
      rw [dotProduct_single_mulVec_single] at h
      exact h
    have hne : i₀ ≠ j₀ := by
      intro heq
      rw [heq] at hAij
      exact hAij (hdiag j₀)
    let e₀ : Fin (2 * (m + 1)) → K := Pi.single i₀ 1
    let e₁ : Fin (2 * (m + 1)) → K := (A i₀ j₀)⁻¹ • Pi.single j₀ 1
    let u₀ : Fin (2 * (m + 1)) → K := A.mulVec e₀
    let u₁ : Fin (2 * (m + 1)) → K := A.mulVec e₁
    have h00 : dotProduct e₀ u₀ = 0 := dotProduct_self_of_skew h2 hA e₀
    have h11 : dotProduct e₁ u₁ = 0 := dotProduct_self_of_skew h2 hA e₁
    have h01 : dotProduct e₀ u₁ = 1 := by
      simp only [u₁, e₀, e₁, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_single_mulVec_single, inv_mul_cancel₀ hAij]
    have h10 : dotProduct e₁ u₀ = -1 := by
      rw [dotProduct_mulVec_skew hA, h01]
    let st : Fin (2 * m) → Fin (2 * (m + 1)) := skipTwo i₀ j₀ hne
    let w : Fin (2 * m) → Fin (2 * (m + 1)) → K :=
      fun t => Pi.single (st t) 1 - u₁ (st t) • e₀ + u₀ (st t) • e₁
    have hw0 : ∀ t : Fin (2 * m), dotProduct (w t) u₀ = 0 := by
      intro t
      simp only [w, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul,
        single_dotProduct, one_mul, h00, h10, mul_zero, sub_zero, mul_neg, mul_one,
        add_neg_cancel]
    have hw1 : ∀ t : Fin (2 * m), dotProduct (w t) u₁ = 0 := by
      intro t
      simp only [w, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul,
        single_dotProduct, one_mul, h01, h11, mul_one, mul_zero, add_zero, sub_self]
    let Q : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K :=
      Fin.cons e₀ (Fin.cons e₁ w)
    have hQ0 : Q 0 = e₀ := rfl
    have hQ1 : Q 1 = e₁ := rfl
    have hQs : ∀ t : Fin (2 * m), Q t.succ.succ = w t := fun _ => rfl
    have hQ_unit : IsUnit Q := by
      apply isUnit_of_vecMul_eq_zero
      intro c hc
      have hdot_expand : ∀ z : Fin (2 * (m + 1)) → K,
          dotProduct (Q.vecMul c) z =
            c 0 * dotProduct e₀ z + (c 1 * dotProduct e₁ z +
              ∑ t : Fin (2 * m), c t.succ.succ * dotProduct (w t) z) := by
        intro z
        simp only [dotProduct, Matrix.vecMul]
        have h1 : ∀ j, (∑ i : Fin (2 * (m + 1)), c i * Q i j) * z j =
            c 0 * (e₀ j * z j) + (c 1 * (e₁ j * z j) +
              ∑ t : Fin (2 * m), c t.succ.succ * (w t j * z j)) := by
          intro j
          rw [fin_two_mul_succ_sum]
          simp only [hQ0, hQ1, hQs, add_mul, Finset.sum_mul, mul_assoc]
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1; congr 1
        rw [Finset.sum_comm]
        congr 1; ext t; rw [← Finset.mul_sum]
      have hc0 : c 0 = 0 := by
        have h := hdot_expand u₁
        rw [hc, zero_dotProduct, h01, h11, mul_one, mul_zero, zero_add] at h
        simp only [hw1, mul_zero, Finset.sum_const_zero, add_zero] at h
        exact h.symm
      have hc1 : c 1 = 0 := by
        have h := hdot_expand u₀
        rw [hc, zero_dotProduct, h00, h10, mul_zero, zero_add, mul_neg, mul_one] at h
        simp only [hw0, mul_zero, Finset.sum_const_zero, add_zero] at h
        exact neg_eq_zero.mp h.symm
      ext i
      refine Fin.cases hc0 ?_ i
      intro i₁
      refine Fin.cases hc1 ?_ i₁
      intro t
      have hst := congrFun hc (st t)
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hst
      rw [fin_two_mul_succ_sum] at hst
      simp only [hc0, hc1, zero_mul, zero_add, hQs, w, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, e₀, e₁] at hst
      have hne0 : st t ≠ i₀ := skipTwo_ne_left hne t
      have hne1 : st t ≠ j₀ := skipTwo_ne_right hne t
      have hterm : ∀ t' : Fin (2 * m),
          c t'.succ.succ *
            (((Pi.single (st t') (1 : K) : Fin (2 * (m + 1)) → K) (st t)) -
              u₁ (st t') * ((Pi.single i₀ (1 : K) : Fin (2 * (m + 1)) → K) (st t)) +
              u₀ (st t') * ((A i₀ j₀)⁻¹ *
                ((Pi.single j₀ (1 : K) : Fin (2 * (m + 1)) → K) (st t)))) =
          if t' = t then c t.succ.succ else 0 := by
        intro t'
        rw [Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1]
        simp only [mul_zero, sub_zero, add_zero]
        by_cases htt : t' = t
        · subst htt; simp
        · have hne' : st t ≠ st t' := fun h => htt (skipTwo_injective hne h).symm
          rw [Pi.single_eq_of_ne hne', mul_zero, if_neg htt]
      simp_rw [hterm] at hst
      simpa using hst
    rcases hQ_unit with ⟨QU, hQU⟩
    let B : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K := Q * A * Q.transpose
    have hB_entry : ∀ i j, B i j = dotProduct (Q i) (A.mulVec (Q j)) := by
      intro i j
      simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    have hB_skew : B.transpose = -B := by
      simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, hA,
        Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    have hB00 : B 0 0 = 0 := by rw [hB_entry]; exact h00
    have hB01 : B 0 1 = 1 := by rw [hB_entry]; exact h01
    have hB10 : B 1 0 = -1 := by rw [hB_entry]; exact h10
    have hB11 : B 1 1 = 0 := by rw [hB_entry]; exact h11
    have hB0s : ∀ t : Fin (2 * m), B 0 t.succ.succ = 0 := by
      intro t
      rw [hB_entry, dotProduct_mulVec_skew hA]
      change -(dotProduct (w t) u₀) = 0
      rw [hw0 t, neg_zero]
    have hB1s : ∀ t : Fin (2 * m), B 1 t.succ.succ = 0 := by
      intro t
      rw [hB_entry, dotProduct_mulVec_skew hA]
      change -(dotProduct (w t) u₁) = 0
      rw [hw1 t, neg_zero]
    have hBs0 : ∀ t : Fin (2 * m), B t.succ.succ 0 = 0 := by
      intro t; rw [hB_entry]; exact hw0 t
    have hBs1 : ∀ t : Fin (2 * m), B t.succ.succ 1 = 0 := by
      intro t; rw [hB_entry]; exact hw1 t
    have hB_unit : IsUnit B := by
      have hBeq : B = QU.1 * A * (unitTranspose QU).1 := by
        show Q * A * Q.transpose = QU.1 * A * QU.1.transpose
        rw [hQU]
      rw [hBeq]
      exact (QU.isUnit.mul hu).mul (unitTranspose QU).isUnit
    let B' : Matrix (Fin (2 * m)) (Fin (2 * m)) K := fun i j => B i.succ.succ j.succ.succ
    have hB'_skew : B'.transpose = -B' := by
      ext i j
      exact congrFun (congrFun hB_skew i.succ.succ) j.succ.succ
    have hB'_unit : IsUnit B' := by
      apply isUnit_of_mulVec_eq_zero
      intro c hc
      have hBc : B.mulVec (Fin.cons 0 (Fin.cons 0 c)) = 0 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        rw [fin_two_mul_succ_sum]
        let v0 : Fin (2 * (m + 1)) → K := Fin.cons (0 : K) (Fin.cons (0 : K) c)
        have h0c : v0 0 = 0 := rfl
        have h1c : v0 1 = 0 := rfl
        have hsc : ∀ t : Fin (2 * m), v0 t.succ.succ = c t := fun _ => rfl
        change B i 0 * v0 0 + (B i 1 * v0 1 + ∑ t : Fin (2 * m), B i t.succ.succ * v0 t.succ.succ) = 0
        simp only [h0c, h1c, hsc, mul_zero, zero_add]
        refine Fin.cases ?_ ?_ i
        · simp [hB0s]
        · intro i₁
          refine Fin.cases ?_ ?_ i₁
          · simp [hB1s]
          · intro t
            have ht := congrFun hc t
            simpa [Matrix.mulVec, dotProduct, B'] using ht
      have h0 := mulVec_eq_zero_of_isUnit hB_unit hBc
      ext t
      simpa using congrFun h0 t.succ.succ
    rcases ih B' hB'_skew hB'_unit with ⟨P', hP'⟩
    let mkBlock : Matrix (Fin (2 * m)) (Fin (2 * m)) K →
        Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K :=
      fun M i j =>
        Fin.cases (Fin.cases 1 (fun _ => 0) j)
          (fun i₁ => Fin.cases (Fin.cases 0 (Fin.cases 1 (fun _ => 0)) j)
            (fun i' => Fin.cases 0 (Fin.cases 0 (fun j' => M i' j')) j) i₁) i
    let L := mkBlock P'.1
    let Linv := mkBlock P'⁻¹.1
    have hL00 : L 0 0 = 1 := rfl
    have hL01 : L 0 1 = 0 := rfl
    have hL0s : ∀ t : Fin (2 * m), L 0 t.succ.succ = 0 := fun _ => rfl
    have hL10 : L 1 0 = 0 := rfl
    have hL11 : L 1 1 = 1 := rfl
    have hL1s : ∀ t : Fin (2 * m), L 1 t.succ.succ = 0 := fun _ => rfl
    have hLs0 : ∀ t : Fin (2 * m), L t.succ.succ 0 = 0 := fun _ => rfl
    have hLs1 : ∀ t : Fin (2 * m), L t.succ.succ 1 = 0 := fun _ => rfl
    have hLss : ∀ i j : Fin (2 * m), L i.succ.succ j.succ.succ = P'.1 i j := fun _ _ => rfl
    have hLi00 : Linv 0 0 = 1 := rfl
    have hLi01 : Linv 0 1 = 0 := rfl
    have hLi0s : ∀ t : Fin (2 * m), Linv 0 t.succ.succ = 0 := fun _ => rfl
    have hLi10 : Linv 1 0 = 0 := rfl
    have hLi11 : Linv 1 1 = 1 := rfl
    have hLi1s : ∀ t : Fin (2 * m), Linv 1 t.succ.succ = 0 := fun _ => rfl
    have hLis0 : ∀ t : Fin (2 * m), Linv t.succ.succ 0 = 0 := fun _ => rfl
    have hLis1 : ∀ t : Fin (2 * m), Linv t.succ.succ 1 = 0 := fun _ => rfl
    have hLiss : ∀ i j : Fin (2 * m), Linv i.succ.succ j.succ.succ = P'⁻¹.1 i j := fun _ _ => rfl
    have hLLinv : L * Linv = 1 := by
      ext i j
      rw [Matrix.mul_apply, fin_two_mul_succ_sum]
      refine Fin.cases ?_ (fun i₁ => Fin.cases ?_ ?_ i₁) i
      · refine Fin.cases ?_ (fun j₁ => Fin.cases ?_ ?_ j₁) j
        · simp [hL00, hL01, hL0s, hLi00]
        · simp [hL00, hL01, hL0s, hLi01, Matrix.one_apply]
        · intro j'; simp [hL00, hL01, hL0s, hLi0s, Fin.ext_iff]
      · refine Fin.cases ?_ (fun j₁ => Fin.cases ?_ ?_ j₁) j
        · simp [hL10, hL11, hL1s, hLi10, Matrix.one_apply]
        · simp [hL10, hL11, hL1s, hLi11]
        · intro j'; simp [hL10, hL11, hL1s, hLi1s, Matrix.one_apply, Fin.ext_iff]
      · intro i'
        refine Fin.cases ?_ (fun j₁ => Fin.cases ?_ ?_ j₁) j
        · simp [hLs0, hLs1, hLis0, Fin.ext_iff]
        · simp [hLs0, hLs1, hLis1, Matrix.one_apply, Fin.ext_iff]
        · intro j'
          have h := congrFun (congrFun P'.mul_inv i') j'
          rw [Matrix.mul_apply] at h
          simp only [hLs0, hLs1, hLss, hLiss, zero_mul, zero_add, Matrix.one_apply, Fin.succ_inj] at h ⊢
          exact h
    have hLinvL : Linv * L = 1 := by
      ext i j
      rw [Matrix.mul_apply, fin_two_mul_succ_sum]
      refine Fin.cases ?_ (fun i₁ => Fin.cases ?_ ?_ i₁) i
      · refine Fin.cases ?_ (fun j₁ => Fin.cases ?_ ?_ j₁) j
        · simp [hLi00, hLi01, hLi0s, hL00]
        · simp [hLi00, hLi01, hLi0s, hL01, Matrix.one_apply]
        · intro j'; simp [hLi00, hLi01, hLi0s, hL0s, Fin.ext_iff]
      · refine Fin.cases ?_ (fun j₁ => Fin.cases ?_ ?_ j₁) j
        · simp [hLi10, hLi11, hLi1s, hL10, Matrix.one_apply]
        · simp [hLi10, hLi11, hLi1s, hL11]
        · intro j'; simp [hLi10, hLi11, hLi1s, hL1s, Matrix.one_apply, Fin.ext_iff]
      · intro i'
        refine Fin.cases ?_ (fun j₁ => Fin.cases ?_ ?_ j₁) j
        · simp [hLis0, hLis1, hLs0, Fin.ext_iff]
        · simp [hLis0, hLis1, hLs1, Matrix.one_apply, Fin.ext_iff]
        · intro j'
          have h := congrFun (congrFun P'.inv_mul i') j'
          rw [Matrix.mul_apply] at h
          simp only [hLis0, hLis1, hLiss, hLss, zero_mul, zero_add, Matrix.one_apply, Fin.succ_inj] at h ⊢
          exact h
    let LU : (Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)ˣ := ⟨L, Linv, hLLinv, hLinvL⟩
    refine ⟨LU * QU, ?_⟩
    have hcalc : (LU * QU).1 * A * (LU * QU).1.transpose = L * B * L.transpose := by
      show (L * QU.1) * A * (L * QU.1).transpose = L * B * L.transpose
      rw [Matrix.transpose_mul, hQU]
      simp only [B, Matrix.mul_assoc]
    rw [hcalc]
    ext i j
    rw [Matrix.mul_apply, fin_two_mul_succ_sum]
    have hLB : ∀ a b, (L * B) a b =
        L a 0 * B 0 b + (L a 1 * B 1 b + ∑ t : Fin (2 * m), L a t.succ.succ * B t.succ.succ b) := by
      intro a b; rw [Matrix.mul_apply, fin_two_mul_succ_sum]
    have h1v : 1 % (2 * (m + 1)) = 1 := Nat.mod_eq_of_lt (by omega)
    refine Fin.cases ?_ (fun i₁ => Fin.cases ?_ ?_ i₁) i
    · refine Fin.cases ?_ (fun j₁ => Fin.cases ?_ ?_ j₁) j
      · simp [hLB, hL00, hL01, hL0s, hB00, sympMat]
      · simp [hLB, hL00, hL01, hL0s, hL10, hL11, hL1s, hB01, sympMat, h1v]
      · intro j'
        have hdiv : (0 : ℕ) ≠ (j'.1 + 1 + 1) / 2 := by omega
        simp [hLB, hL00, hL01, hL0s, hLs0, hLs1, hB0s, sympMat, hdiv]
    · refine Fin.cases ?_ (fun j₁ => Fin.cases ?_ ?_ j₁) j
      · simp [hLB, hL00, hL01, hL0s, hL10, hL11, hL1s, hB10, sympMat, h1v]
      · simp [hLB, hL10, hL11, hL1s, hB11, sympMat, h1v]
      · intro j'
        have hdiv : (0 : ℕ) ≠ (j'.1 + 1 + 1) / 2 := by omega
        simp [hLB, hL10, hL11, hL1s, hLs0, hLs1, hB1s, sympMat, h1v, hdiv]
    · intro i'
      refine Fin.cases ?_ (fun j₁ => Fin.cases ?_ ?_ j₁) j
      · have hdiv : (i'.1 + 1 + 1) / 2 ≠ 0 := by omega
        simp [hLB, hL00, hL01, hL0s, hLs0, hLs1, hBs0, sympMat, hdiv]
      · have hdiv : (i'.1 + 1 + 1) / 2 ≠ 0 := by omega
        simp [hLB, hL10, hL11, hL1s, hLs0, hLs1, hBs1, sympMat, h1v, hdiv]
      · intro j'
        have h := congrFun (congrFun hP' i') j'
        rw [Matrix.mul_apply] at h
        simp_rw [Matrix.mul_apply, Matrix.transpose_apply, B'] at h
        have hsymp : sympMat (m + 1) K i'.succ.succ j'.succ.succ = sympMat m K i' j' := by
          simp only [sympMat, Fin.val_succ]
          have hd : (i'.1 + 1 + 1) / 2 = (j'.1 + 1 + 1) / 2 ↔ i'.1 / 2 = j'.1 / 2 := by omega
          have hi0 : (i'.1 + 1 + 1) % 2 = 0 ↔ i'.1 % 2 = 0 := by omega
          have hi1 : (i'.1 + 1 + 1) % 2 = 1 ↔ i'.1 % 2 = 1 := by omega
          have hj0 : (j'.1 + 1 + 1) % 2 = 0 ↔ j'.1 % 2 = 0 := by omega
          have hj1 : (j'.1 + 1 + 1) % 2 = 1 ↔ j'.1 % 2 = 1 := by omega
          simp only [hd, hi0, hi1, hj0, hj1]
        rw [hsymp, ← h]
        simp only [hLB, Matrix.transpose_apply, hLs0, hLs1, hLss, hBs0, hBs1,
          zero_mul, zero_add, mul_zero]

/-! ### Section 3: Type `A_{n-1}` (`PGL_n(K)` Odd and Even) -/

private theorem pgl_cocycle_symm_or_skew {n : ℕ} {K : Type*} [Field K] (hn : 1 ≤ n)
    (A : (Matrix (Fin n) (Fin n) K)ˣ)
    (hc : let aPGL : PGL n K := Quotient.mk (scalarSetoid n K) A
      aPGL * pglTheta n K aPGL = 1) :
    A.1.transpose = A.1 ∨ A.1.transpose = -A.1 := by
  have hrel : (scalarSetoid n K).r (A * glTransposeInv A) 1 := Quotient.exact hc
  rcases hrel with ⟨c, hc1⟩
  have hAt : A.1.transpose = (c : K) • A.1 := by
    have hmul : (1 : Matrix (Fin n) (Fin n) K) = (c : K) • (A.1 * A⁻¹.1.transpose) := hc1
    have h2 := congrArg (· * A.1.transpose) hmul
    rw [Matrix.one_mul, smul_mul_assoc, Matrix.mul_assoc, ← Matrix.transpose_mul, A.mul_inv,
      Matrix.transpose_one, Matrix.mul_one] at h2
    exact h2
  have hsq : ((c : K) * (c : K)) • A.1 = A.1 := by
    have ht := congrArg Matrix.transpose hAt
    rw [Matrix.transpose_transpose, Matrix.transpose_smul, hAt, smul_smul] at ht
    exact ht.symm
  have hcc : (c : K) * (c : K) = 1 := by
    have h1 := congrArg (· * A⁻¹.1) hsq
    rw [smul_mul_assoc, A.mul_inv] at h1
    have h00 := congrFun (congrFun h1 ⟨0, hn⟩) ⟨0, hn⟩
    simpa [Matrix.one_apply] using h00
  have hpm : (c : K) = 1 ∨ (c : K) = -1 := by
    have hfac : ((c : K) - 1) * ((c : K) + 1) = 0 := by
      calc ((c : K) - 1) * ((c : K) + 1) = (c : K) * (c : K) - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hcc
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  rcases hpm with h1 | h2
  · left; rw [hAt, h1, one_smul]
  · right; rw [hAt, h2, neg_one_smul]

private theorem pgl_eq_of_congruent {n : ℕ} {K : Type*} [Field K]
    (a b : NonabelianCocycle (pglAction n K))
    (A B P : (Matrix (Fin n) (Fin n) K)ˣ)
    (ha : a.toFun Z2.s = Quotient.mk (scalarSetoid n K) A)
    (hb : b.toFun Z2.s = Quotient.mk (scalarSetoid n K) B)
    (hP : P.1 * A.1 * P.1.transpose = B.1) :
    Quot.mk (Cohomologous (pglAction n K)) a = Quot.mk (Cohomologous (pglAction n K)) b := by
  apply Quot.sound
  let pPGL : PGL n K := Quotient.mk (scalarSetoid n K) P
  refine ⟨pPGL, fun γ => ?_⟩
  cases γ
  · have h1a : a.toFun Z2.e = 1 := cocycle_map_one a
    have h1b : b.toFun Z2.e = 1 := cocycle_map_one b
    change b.toFun Z2.e = pPGL * a.toFun Z2.e * pPGL⁻¹
    rw [h1a, h1b, mul_one, mul_inv_cancel]
  · change b.toFun Z2.s = pPGL * a.toFun Z2.s * (pglTheta n K pPGL)⁻¹
    rw [ha, hb]
    apply Quotient.sound
    refine ⟨1, ?_⟩
    show (P.1 * A.1) * (glTransposeInv P)⁻¹.1 = (1 : K) • B.1
    rw [one_smul]
    exact hP

private theorem part3_pgl_odd {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (hsq : ∀ c : K, ∃ r : K, r * r = c)
    (m : ℕ) (c : H1 (pglAction (2 * m + 1) K)) :
    c = h1Basepoint (pglAction (2 * m + 1) K) := by
  induction c using Quot.ind with
  | _ a =>
    have hcoc : a.toFun Z2.s * pglTheta (2 * m + 1) K (a.toFun Z2.s) = 1 := by
      have hs := a.cocycle_law Z2.s Z2.s
      have h1 : a.toFun Z2.e = 1 := cocycle_map_one a
      have hss : Z2.s * Z2.s = Z2.e := rfl
      rw [hss, h1] at hs
      exact hs.symm
    rcases Quotient.exists_rep (a.toFun Z2.s) with ⟨A, hA⟩
    rw [← hA] at hcoc
    rcases pgl_cocycle_symm_or_skew (by omega) A hcoc with hsymm | hskew
    · rcases symm_congruent_one h2 hsq (2 * m + 1) A.1 hsymm A.isUnit with ⟨P, hP⟩
      exact pgl_eq_of_congruent a (trivialCocycle (pglAction (2 * m + 1) K)) A 1 P hA.symm rfl hP
    · exfalso
      have hdet : A.1.det = -A.1.det := by
        calc A.1.det = A.1.transpose.det := (Matrix.det_transpose A.1).symm
          _ = (-A.1).det := by rw [hskew]
          _ = ((-1 : K) • A.1).det := by rw [neg_one_smul]
          _ = (-1 : K) ^ (2 * m + 1) * A.1.det := by rw [Matrix.det_smul, Fintype.card_fin]
          _ = -A.1.det := by rw [pow_succ, pow_mul]; norm_num
      have h2d : (2 : K) * A.1.det = 0 := by
        rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hdet
      have hd0 : A.1.det = 0 := (mul_eq_zero.mp h2d).resolve_left h2
      have hdu : IsUnit A.1.det := (Matrix.isUnit_iff_isUnit_det A.1).mp A.isUnit
      rw [hd0] at hdu
      exact not_isUnit_zero hdu

private theorem part4_pgl_even {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (hsq : ∀ c : K, ∃ r : K, r * r = c)
    (m : ℕ) (hm : 1 ≤ m) :
    pglOrthClass m K ≠ pglSympClass m K ∧
    ∀ c : H1 (pglAction (2 * m) K), c = pglOrthClass m K ∨ c = pglSympClass m K := by
  constructor
  · intro heq
    have houter := congrArg (h1ToOuterInv (pglTheta (2 * m) K) (fun x => (pglTheta (2 * m) K).left_inv x)) heq
    have hconj := (quot_eq_iff (outerInvConj_equiv (pglTheta (2 * m) K))).mp houter
    rcases hconj with ⟨hPGL, hh⟩
    rcases Quotient.exists_rep hPGL with ⟨P, hP⟩
    rw [← hP] at hh
    have hrel : (scalarSetoid (2 * m) K).r (P * 1 * (glTransposeInv P)⁻¹) (sympUnit m K) :=
      Quotient.exact hh.symm
    rcases hrel with ⟨c, hc⟩
    have hmat : sympMat m K = (c : K) • (P.1 * P.1.transpose) := by
      simpa [glTransposeInv, sympUnit] using hc
    have hskew : (sympMat m K).transpose = -sympMat m K := by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.neg_apply, sympMat]
      by_cases hdiv : j.1 / 2 = i.1 / 2
      · rw [if_pos hdiv, if_pos hdiv.symm]
        by_cases hi : i.1 % 2 = 0
        · by_cases hj : j.1 % 2 = 0
          · simp [hi, hj]
          · have hj1 : j.1 % 2 = 1 := by omega
            simp [hi, hj1]
        · have hi1 : i.1 % 2 = 1 := by omega
          by_cases hj : j.1 % 2 = 0
          · simp [hi1, hj]
          · have hj1 : j.1 % 2 = 1 := by omega
            simp [hi1, hj1]
      · rw [if_neg hdiv, if_neg (Ne.symm hdiv), neg_zero]
    have hsymm : (sympMat m K).transpose = sympMat m K := by
      rw [hmat, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have h2J : (2 : K) * sympMat m K ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
      have h01 := congrFun (congrFun (hsymm.symm.trans hskew) ⟨0, by omega⟩) ⟨1, by omega⟩
      rw [two_mul]
      exact add_eq_zero_iff_eq_neg.mpr h01
    have hJ01 : sympMat m K ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
      simp [sympMat]
    rw [hJ01, mul_one] at h2J
    exact h2 h2J
  · intro c
    induction c using Quot.ind with
    | _ a =>
      have hcoc : a.toFun Z2.s * pglTheta (2 * m) K (a.toFun Z2.s) = 1 := by
        have hs := a.cocycle_law Z2.s Z2.s
        have h1 : a.toFun Z2.e = 1 := cocycle_map_one a
        have hss : Z2.s * Z2.s = Z2.e := rfl
        rw [hss, h1] at hs
        exact hs.symm
      rcases Quotient.exists_rep (a.toFun Z2.s) with ⟨A, hA⟩
      rw [← hA] at hcoc
      rcases pgl_cocycle_symm_or_skew (by omega) A hcoc with hsymm | hskew
      · left
        rcases symm_congruent_one h2 hsq (2 * m) A.1 hsymm A.isUnit with ⟨P, hP⟩
        exact pgl_eq_of_congruent a (trivialCocycle (pglAction (2 * m) K)) A 1 P hA.symm rfl hP
      · right
        rcases skew_congruent_sympMat h2 m A.1 hskew A.isUnit with ⟨P, hP⟩
        exact pgl_eq_of_congruent a _ A (sympUnit m K) P hA.symm rfl hP

/-! ### Section 4: Type `D_n` (`PSO_{2n}(K)`) -/

private theorem stdRefl_transpose (n : ℕ) (K : Type*) [Field K] :
    (stdRefl n K).transpose = stdRefl n K :=
  Matrix.diagonal_transpose _

private theorem stdRefl_mul_self (n : ℕ) (K : Type*) [Field K] :
    stdRefl n K * stdRefl n K = 1 := by
  rw [stdRefl, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  split_ifs <;> ring

private theorem stdRefl_det (n : ℕ) (K : Type*) [Field K] (hn : 1 ≤ n) :
    (stdRefl n K).det = -1 := by
  rw [stdRefl, Matrix.det_diagonal]
  let i₀ : Fin (2 * n) := ⟨0, by omega⟩
  rw [Finset.prod_eq_single i₀]
  · simp [i₀]
  · intro i _ hi
    have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    simp [hi0]
  · intro h; exact absurd (Finset.mem_univ i₀) h

private def diagInv (n : ℕ) (K : Type*) [Field K] (k : Fin ((n + 1) / 2)) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) K :=
  Matrix.diagonal (fun i : Fin (2 * n) => if i.1 < 2 * k.1 + 1 then -1 else 1)

private theorem psoCocycleMat_mul_stdRefl (n : ℕ) (K : Type*) [Field K] (k : Fin ((n + 1) / 2)) :
    (psoCocycleMat n K k).1 * stdRefl n K = diagInv n K k := by
  simp only [psoCocycleMat, stdRefl, diagInv, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  by_cases h0 : i.1 = 0
  · simp [h0]
  · by_cases hlt : i.1 < 2 * k.1 + 1
    · have h1 : 1 ≤ i.1 ∧ i.1 < 2 * k.1 + 1 := ⟨by omega, hlt⟩
      simp [h0, h1]
    · simp [h0, hlt]

private theorem diagInv_mul_stdRefl (n : ℕ) (K : Type*) [Field K] (k : Fin ((n + 1) / 2)) :
    diagInv n K k * stdRefl n K = (psoCocycleMat n K k).1 := by
  rw [← psoCocycleMat_mul_stdRefl, Matrix.mul_assoc, stdRefl_mul_self, Matrix.mul_one]

private theorem so2n_mul_transpose {n : ℕ} {K : Type*} [Field K] (P : SO2n n K) :
    P.1 * P.1.transpose = 1 := by
  have h : (P⁻¹ : SO2n n K).1.transpose * (P⁻¹ : SO2n n K).1 = 1 := (P⁻¹).2.1
  simpa [SO2n, Inv.inv] using h

private theorem finrank_ker_conj {m : ℕ} {K : Type*} [Field K]
    (P : (Matrix (Fin m) (Fin m) K)ˣ) (M : Matrix (Fin m) (Fin m) K) :
    Module.finrank K (LinearMap.ker (P.1 * M * P⁻¹.1).mulVecLin) =
      Module.finrank K (LinearMap.ker M.mulVecLin) := by
  let e : LinearMap.ker M.mulVecLin ≃ₗ[K] LinearMap.ker (P.1 * M * P⁻¹.1).mulVecLin :=
    { toFun := fun v => ⟨P.1.mulVec v.1, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
          Matrix.mul_assoc, Matrix.mul_assoc, P.inv_mul, Matrix.mul_one,
          ← Matrix.mulVec_mulVec]
        have hv : M.mulVec v.1 = 0 := v.2
        rw [hv, Matrix.mulVec_zero]⟩
      invFun := fun w => ⟨P⁻¹.1.mulVec w.1, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        have hw : (P.1 * M * P⁻¹.1).mulVec w.1 = 0 := w.2
        have h1 := congrArg (P⁻¹.1.mulVec) hw
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          P.inv_mul, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
        exact h1⟩
      map_add' := fun u v => Subtype.ext (Matrix.mulVec_add P.1 u.1 v.1)
      map_smul' := fun c v => Subtype.ext (Matrix.mulVec_smul P.1 c v.1)
      left_inv := fun v => Subtype.ext (by
        dsimp only
        rw [Matrix.mulVec_mulVec, P.inv_mul, Matrix.one_mulVec])
      right_inv := fun w => Subtype.ext (by
        dsimp only
        rw [Matrix.mulVec_mulVec, P.mul_inv, Matrix.one_mulVec]) }
  exact (LinearEquiv.finrank_eq e).symm

open Classical in
private theorem finrank_ker_diagonal {m : ℕ} {K : Type*} [Field K] (d : Fin m → K) :
    Module.finrank K (LinearMap.ker (Matrix.diagonal d).mulVecLin) =
      (Finset.univ.filter (fun i : Fin m => d i = 0)).card := by
  let e : LinearMap.ker (Matrix.diagonal d).mulVecLin ≃ₗ[K] ({i : Fin m // d i = 0} → K) :=
    { toFun := fun v i => v.1 i.1
      invFun := fun w => ⟨fun i => if h : d i = 0 then w ⟨i, h⟩ else 0, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        ext i
        rw [Matrix.mulVec_diagonal]
        by_cases h : d i = 0
        · simp [h]
        · simp [h]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => Subtype.ext (by
        ext i
        by_cases h : d i = 0
        · simp [h]
        · simp only [dif_neg h]
          have hv : (Matrix.diagonal d).mulVec v.1 i = 0 := congrFun v.2 i
          rw [Matrix.mulVec_diagonal] at hv
          exact ((mul_eq_zero.mp hv).resolve_left h).symm)
      right_inv := fun w => by
        ext i
        simp [i.2] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]

private theorem card_filter_lt (m t : ℕ) (ht : t ≤ m) :
    (Finset.univ.filter (fun i : Fin m => i.1 < t)).card = t := by
  let f : Fin t → Fin m := fun j => ⟨j.1, by omega⟩
  have hf : Finset.univ.filter (fun i : Fin m => i.1 < t) = Finset.univ.image f := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    constructor
    · intro hi; exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩; exact j.2
  rw [hf, Finset.card_image_of_injective (s := Finset.univ) (f := f)
    (fun a b h => Fin.ext (by have := congrArg Fin.val h; exact this)), Finset.card_fin]

private theorem card_filter_ge (m t : ℕ) (ht : t ≤ m) :
    (Finset.univ.filter (fun i : Fin m => ¬ (i.1 < t))).card = m - t := by
  let f : Fin (m - t) → Fin m := fun j => ⟨j.1 + t, by omega⟩
  have hf : Finset.univ.filter (fun i : Fin m => ¬ (i.1 < t)) = Finset.univ.image f := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    constructor
    · intro hi; refine ⟨⟨i.1 - t, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨j, rfl⟩; dsimp; omega
  rw [hf, Finset.card_image_of_injective (s := Finset.univ) (f := f)
    (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)),
    Finset.card_fin]

open Classical in
private theorem psoClass_injective {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (n : ℕ) : Function.Injective (psoClass n K) := by
  intro k₁ k₂ heq
  have houter := congrArg (h1ToOuterInv (psoTheta n K) (fun x => (psoTheta n K).left_inv x)) heq
  have hconj := (quot_eq_iff (outerInvConj_equiv (psoTheta n K))).mp houter
  rcases hconj with ⟨pPSO, hp⟩
  rcases Quotient.exists_rep pPSO with ⟨P, hP⟩
  rw [← hP] at hp
  have hrel : (pmOneSetoid n K).r (P * psoCocycleMat n K k₁ * (soConjRefl n K P)⁻¹)
      (psoCocycleMat n K k₂) := Quotient.exact hp.symm
  have hP_conj : P.1 * diagInv n K k₁ * P.1.transpose = diagInv n K k₂ ∨
      P.1 * diagInv n K k₁ * P.1.transpose = -diagInv n K k₂ := by
    have hRsq := stdRefl_mul_self n K
    have hRtr := stdRefl_transpose n K
    rcases hrel with hpos | hneg
    · left
      have h1 : (psoCocycleMat n K k₂).1 =
          P.1 * (psoCocycleMat n K k₁).1 * (stdRefl n K * P.1 * stdRefl n K).transpose := hpos
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hRtr] at h1
      have h2' := congrArg (· * stdRefl n K) h1
      rw [psoCocycleMat_mul_stdRefl] at h2'
      calc P.1 * diagInv n K k₁ * P.1.transpose
          = P.1 * ((psoCocycleMat n K k₁).1 * stdRefl n K) * P.1.transpose := by
              rw [psoCocycleMat_mul_stdRefl]
        _ = P.1 * (psoCocycleMat n K k₁).1 * (stdRefl n K * P.1.transpose * (stdRefl n K * stdRefl n K)) := by
              rw [hRsq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = diagInv n K k₂ := by
              simpa only [Matrix.mul_assoc] using h2'.symm
    · right
      have h1 : (psoCocycleMat n K k₂).1 =
          -(P.1 * (psoCocycleMat n K k₁).1 * (stdRefl n K * P.1 * stdRefl n K).transpose) := hneg
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hRtr] at h1
      have h2' := congrArg (· * stdRefl n K) h1
      rw [psoCocycleMat_mul_stdRefl, Matrix.neg_mul] at h2'
      have h3 : P.1 * diagInv n K k₁ * P.1.transpose = -(diagInv n K k₂) := by
        have h4 : P.1 * (psoCocycleMat n K k₁).1 *
            (stdRefl n K * P.1.transpose * stdRefl n K) * stdRefl n K =
            P.1 * diagInv n K k₁ * P.1.transpose := by
          rw [← psoCocycleMat_mul_stdRefl]
          calc P.1 * (psoCocycleMat n K k₁).1 * (stdRefl n K * P.1.transpose * stdRefl n K) * stdRefl n K
              = P.1 * (psoCocycleMat n K k₁).1 * stdRefl n K * P.1.transpose * (stdRefl n K * stdRefl n K) := by
                  simp only [Matrix.mul_assoc]
            _ = P.1 * ((psoCocycleMat n K k₁).1 * stdRefl n K) * P.1.transpose := by
                  rw [hRsq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        rw [← h4]
        exact neg_eq_iff_eq_neg.mp (by simpa only [Matrix.mul_assoc] using h2'.symm)
      exact h3
  let PU : (Matrix (Fin (2 * n)) (Fin (2 * n)) K)ˣ :=
    ⟨P.1, P.1.transpose, so2n_mul_transpose P, P.2.1⟩
  have hker_pos : ∀ k : Fin ((n + 1) / 2),
      Module.finrank K (LinearMap.ker (diagInv n K k + 1).mulVecLin) = 2 * k.1 + 1 := by
    intro k
    have hdiag : diagInv n K k + 1 =
        Matrix.diagonal (fun i : Fin (2 * n) => if i.1 < 2 * k.1 + 1 then (0 : K) else 2) := by
      ext i j
      simp only [diagInv, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply]
      split_ifs <;> ring
    rw [hdiag, finrank_ker_diagonal]
    have hfilt : Finset.univ.filter (fun i : Fin (2 * n) =>
        (if i.1 < 2 * k.1 + 1 then (0 : K) else 2) = 0) =
        Finset.univ.filter (fun i : Fin (2 * n) => i.1 < 2 * k.1 + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => rfl⟩
      · exact ⟨fun h0 => absurd h0 h2, fun hi => absurd hi h⟩
    rw [hfilt, card_filter_lt (2 * n) (2 * k.1 + 1) (by omega)]
  have hker_neg : ∀ k : Fin ((n + 1) / 2),
      Module.finrank K (LinearMap.ker (-diagInv n K k + 1).mulVecLin) = 2 * n - (2 * k.1 + 1) := by
    intro k
    have hdiag : -diagInv n K k + 1 =
        Matrix.diagonal (fun i : Fin (2 * n) => if i.1 < 2 * k.1 + 1 then (2 : K) else 0) := by
      ext i j
      simp only [diagInv, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.diagonal_apply]
      split_ifs <;> ring
    rw [hdiag, finrank_ker_diagonal]
    have hfilt : Finset.univ.filter (fun i : Fin (2 * n) =>
        (if i.1 < 2 * k.1 + 1 then (2 : K) else 0) = 0) =
        Finset.univ.filter (fun i : Fin (2 * n) => ¬ (i.1 < 2 * k.1 + 1)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h
      · exact ⟨fun h0 => absurd h0 h2, fun hi => absurd h hi⟩
      · exact ⟨fun _ => h, fun _ => rfl⟩
    rw [hfilt, card_filter_ge (2 * n) (2 * k.1 + 1) (by omega)]
  have hconj_add : PU.1 * (diagInv n K k₁ + 1) * PU⁻¹.1 =
      P.1 * diagInv n K k₁ * P.1.transpose + 1 := by
    show P.1 * (diagInv n K k₁ + 1) * P.1.transpose = P.1 * diagInv n K k₁ * P.1.transpose + 1
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, so2n_mul_transpose P]
  have hfr := finrank_ker_conj PU (diagInv n K k₁ + 1)
  rw [hconj_add, hker_pos k₁] at hfr
  rcases hP_conj with hpos | hneg
  · rw [hpos, hker_pos k₂] at hfr
    exact Fin.ext (by omega)
  · rw [hneg, hker_neg k₂] at hfr
    exact Fin.ext (by omega)

private theorem surjective_mulVecLin_of_injective_transpose {d m : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin d) (Fin m) K) (hinj : Function.Injective M.transpose.mulVecLin) :
    Function.Surjective M.mulVecLin := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  let U : Submodule K (Fin d → K) := LinearMap.range M.mulVecLin
  rcases Submodule.exists_isCompl U with ⟨V, hV⟩
  have hVne : V ≠ ⊥ := by
    intro hVb
    apply hne
    have htop := hV.sup_eq_top
    rw [hVb, sup_bot_eq] at htop
    exact htop
  have hex : ∃ v ∈ V, v ≠ (0 : Fin d → K) := by
    by_contra hall
    push Not at hall
    apply hVne
    rw [eq_bot_iff]
    intro v hv
    exact hall v hv
  rcases hex with ⟨v₀, hv₀V, hv₀ne⟩
  rcases Function.ne_iff.mp hv₀ne with ⟨i₀, hi₀⟩
  let proj : (Fin d → K) →ₗ[K] V := Submodule.projectionOnto V U hV.symm
  let φ : (Fin d → K) →ₗ[K] K := (LinearMap.proj i₀).comp (V.subtype.comp proj)
  have hφv₀ : φ v₀ = v₀ i₀ := by
    change (proj v₀).1 i₀ = v₀ i₀
    have hp : proj v₀ = ⟨v₀, hv₀V⟩ := Submodule.projectionOnto_apply_left hV.symm ⟨v₀, hv₀V⟩
    rw [hp]
  have hφU : ∀ u ∈ U, φ u = 0 := by
    intro u hu
    change (proj u).1 i₀ = 0
    have hp : proj u = 0 := Submodule.projectionOnto_apply_right hV.symm ⟨u, hu⟩
    rw [hp]; rfl
  let c : Fin d → K := fun j => φ (Pi.single j 1)
  have hc_dot : ∀ y : Fin d → K, dotProduct c y = φ y := by
    intro y
    have hy : y = ∑ j : Fin d, y j • Pi.single j (1 : K) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hy]
    rw [map_sum]
    simp only [dotProduct, map_smul, smul_eq_mul, c, mul_comm]
  have hc_ne : c ≠ 0 := by
    intro hc0
    have h0 := hc_dot v₀
    rw [hc0, zero_dotProduct, hφv₀] at h0
    exact hi₀ h0.symm
  have hMt : M.transpose.mulVec c = 0 := by
    ext k
    have hmem : M.mulVec (Pi.single k 1) ∈ U := ⟨Pi.single k 1, rfl⟩
    have h0 := hφU _ hmem
    rw [← hc_dot] at h0
    have hdot : dotProduct c (M.mulVec (Pi.single k 1)) = (M.transpose.mulVec c) k := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_comm]
    rw [← hdot]
    exact h0
  exact hc_ne (hinj (by rw [Matrix.mulVecLin_apply, hMt, map_zero]))

private theorem finrank_compl_add {m : ℕ} {K : Type*} [Field K]
    (U V : Submodule K (Fin m → K)) (hsup : U ⊔ V = ⊤) (hinf : U ⊓ V = ⊥) :
    Module.finrank K U + Module.finrank K V = m := by
  let f : U × V →ₗ[K] (Fin m → K) :=
    { toFun := fun p => p.1.1 + p.2.1
      map_add' := fun p q => by simp [add_add_add_comm]
      map_smul' := fun c p => by simp [smul_add] }
  have hbij : Function.Bijective f := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro ⟨u, v⟩ huv
      have hmem : u.1 ∈ U ⊓ V := by
        refine ⟨u.2, ?_⟩
        have heq : u.1 = -v.1 := eq_neg_of_add_eq_zero_left huv
        rw [heq]; exact V.neg_mem v.2
      rw [hinf, Submodule.mem_bot] at hmem
      have hu : u = 0 := Subtype.ext hmem
      have hv : v = 0 := Subtype.ext (by
        have h1 : u.1 + v.1 = 0 := huv
        rw [hmem, zero_add] at h1; exact h1)
      exact Prod.ext hu hv
    · intro w
      have hw : w ∈ U ⊔ V := by rw [hsup]; trivial
      rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, hadd⟩
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), hadd⟩
  have he := LinearEquiv.finrank_eq (LinearEquiv.ofBijective f hbij)
  rw [Module.finrank_prod, Module.finrank_fin_fun] at he
  exact he

private theorem finrank_le_of_isotropic {n : ℕ} {K : Type*} [Field K]
    (W : Submodule K (Fin (2 * n) → K))
    (hiso : ∀ u ∈ W, ∀ v ∈ W, dotProduct u v = 0) :
    Module.finrank K W ≤ n := by
  let d := Module.finrank K W
  let b := Module.finBasis K W
  let M : Matrix (Fin d) (Fin (2 * n)) K := fun i j => (b i).1 j
  have hinj : Function.Injective M.transpose.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hsum : ∑ i : Fin d, c i • b i = 0 := by
      apply Subtype.ext
      ext k
      have hk : ∑ i : Fin d, (b i).1 k * c i = 0 := congrFun hc k
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply]
      simpa only [mul_comm] using hk
    have hli := b.linearIndependent
    rw [Fintype.linearIndependent_iff] at hli
    ext i
    exact hli c hsum i
  have hsurj : Function.Surjective M.mulVecLin :=
    surjective_mulVecLin_of_injective_transpose M hinj
  have hle : W ≤ LinearMap.ker M.mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i
    exact hiso (b i).1 (b i).2 v hv
  have hker_ge : d ≤ Module.finrank K (LinearMap.ker M.mulVecLin) :=
    Submodule.finrank_mono hle
  rcases Submodule.exists_isCompl (LinearMap.ker M.mulVecLin) with ⟨C, hC⟩
  let g : C →ₗ[K] (Fin d → K) := M.mulVecLin.comp C.subtype
  have hgbij : Function.Bijective g := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have hmem : x.1 ∈ LinearMap.ker M.mulVecLin ⊓ C := ⟨hx, x.2⟩
      rw [hC.inf_eq_bot, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    · intro y
      rcases hsurj y with ⟨v, hv⟩
      have hmem : v ∈ LinearMap.ker M.mulVecLin ⊔ C := by rw [hC.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨u, hu, w, hw, hadd⟩
      refine ⟨⟨w, hw⟩, ?_⟩
      change M.mulVecLin w = y
      have hu0 : M.mulVecLin u = 0 := hu
      rw [← hv, ← hadd, map_add, hu0, zero_add]
  have hC_fr : Module.finrank K C = d := by
    have he := LinearEquiv.finrank_eq (LinearEquiv.ofBijective g hgbij)
    rwa [Module.finrank_fin_fun] at he
  have hsum := finrank_compl_add (LinearMap.ker M.mulVecLin) C hC.sup_eq_top hC.inf_eq_bot
  rw [hC_fr] at hsum
  omega

private theorem no_skew_orth_det_neg_one {n : ℕ} {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (hsq : ∀ c : K, ∃ r : K, r * r = c)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
    (hAtA : A.transpose * A = 1) (hAdet : A.det = -1) (hAsq : A * A = -1) : False := by
  have hskew : A.transpose = -A := by
    have h1 := congrArg (A.transpose * ·) hAsq
    rw [← Matrix.mul_assoc, hAtA, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one] at h1
    exact neg_eq_iff_eq_neg.mp h1.symm
  rcases hsq (-1) with ⟨ι, hι⟩
  have hιne : ι ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hι
    have h10 : (1 : K) = 0 := by rw [← neg_neg (1 : K), ← hι, neg_zero]
    exact h2 (by rw [← one_add_one_eq_two, h10, add_zero])
  have h2ι : (2 : K) * ι ≠ 0 := mul_ne_zero h2 hιne
  let Vp : Submodule K (Fin (2 * n) → K) := LinearMap.ker (A - ι • (1 : Matrix _ _ K)).mulVecLin
  let Vm : Submodule K (Fin (2 * n) → K) := LinearMap.ker (A + ι • (1 : Matrix _ _ K)).mulVecLin
  have hVp : ∀ v, v ∈ Vp ↔ A.mulVec v = ι • v := by
    intro v
    simp only [Vp, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  have hVm : ∀ v, v ∈ Vm ↔ A.mulVec v = (-ι) • v := by
    intro v
    simp only [Vm, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, neg_smul, add_eq_zero_iff_eq_neg]
  have hsup : Vp ⊔ Vm = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let v₁ : Fin (2 * n) → K := (2 * ι)⁻¹ • (A.mulVec v + ι • v)
    let v₂ : Fin (2 * n) → K := (2 * ι)⁻¹ • (ι • v - A.mulVec v)
    have hv₁ : v₁ ∈ Vp := by
      rw [hVp]
      simp only [v₁, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, hAsq,
        Matrix.neg_mulVec, Matrix.one_mulVec]
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
      calc (2 * ι)⁻¹ * (-v i + ι * (A.mulVec v) i)
          = (2 * ι)⁻¹ * ((ι * ι) * v i + ι * (A.mulVec v) i) := by rw [hι]; ring
        _ = ι * ((2 * ι)⁻¹ * ((A.mulVec v) i + ι * v i)) := by ring
    have hv₂ : v₂ ∈ Vm := by
      rw [hVm]
      simp only [v₂, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hAsq,
        Matrix.neg_mulVec, Matrix.one_mulVec]
      ext i
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
      calc (2 * ι)⁻¹ * (ι * (A.mulVec v) i - -v i)
          = (2 * ι)⁻¹ * (ι * (A.mulVec v) i - (ι * ι) * v i) := by rw [hι]; ring
        _ = -ι * ((2 * ι)⁻¹ * (ι * v i - (A.mulVec v) i)) := by ring
    have hadd : v₁ + v₂ = v := by
      ext i
      simp only [v₁, v₂, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [h2ι]
      ring
    rw [← hadd]
    exact Submodule.add_mem_sup hv₁ hv₂
  have hinf : Vp ⊓ Vm = ⊥ := by
    rw [eq_bot_iff]
    intro v ⟨hp, hm⟩
    change v ∈ Vp at hp; change v ∈ Vm at hm
    rw [hVp] at hp
    rw [hVm] at hm
    ext i
    have hi : ι * v i = -ι * v i := by
      have := congrFun (hp.symm.trans hm) i
      simpa [Pi.smul_apply, smul_eq_mul] using this
    have h0 : (2 * ι) * v i = 0 := by
      calc (2 * ι) * v i = ι * v i + ι * v i := by ring
        _ = -ι * v i + ι * v i := by rw [hi]
        _ = 0 := by ring
    exact (mul_eq_zero.mp h0).resolve_left h2ι
  have hiso_p : ∀ u ∈ Vp, ∀ v ∈ Vp, dotProduct u v = 0 := by
    intro u hu v hv
    rw [hVp] at hu hv
    have h1 : ι * dotProduct u v = (-ι) * dotProduct u v := by
      calc ι * dotProduct u v
          = dotProduct u (ι • v) := by rw [dotProduct_smul, smul_eq_mul]
        _ = dotProduct u (A.mulVec v) := by rw [hv]
        _ = dotProduct (A.transpose.mulVec u) v := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct (-A.mulVec u) v := by rw [hskew, Matrix.neg_mulVec]
        _ = dotProduct (-(ι • u)) v := by rw [hu]
        _ = (-ι) * dotProduct u v := by rw [neg_dotProduct, smul_dotProduct, smul_eq_mul, neg_mul]
    have h0 : (2 * ι) * dotProduct u v = 0 := by
      calc (2 * ι) * dotProduct u v = ι * dotProduct u v + ι * dotProduct u v := by ring
        _ = (-ι) * dotProduct u v + ι * dotProduct u v := by rw [h1]
        _ = 0 := by ring
    exact (mul_eq_zero.mp h0).resolve_left h2ι
  have hiso_m : ∀ u ∈ Vm, ∀ v ∈ Vm, dotProduct u v = 0 := by
    intro u hu v hv
    rw [hVm] at hu hv
    have h1 : (-ι) * dotProduct u v = ι * dotProduct u v := by
      calc (-ι) * dotProduct u v
          = dotProduct u ((-ι) • v) := by rw [dotProduct_smul, smul_eq_mul]
        _ = dotProduct u (A.mulVec v) := by rw [hv]
        _ = dotProduct (A.transpose.mulVec u) v := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct (-A.mulVec u) v := by rw [hskew, Matrix.neg_mulVec]
        _ = dotProduct (-((-ι) • u)) v := by rw [hu]
        _ = ι * dotProduct u v := by rw [neg_smul, neg_neg, smul_dotProduct, smul_eq_mul]
    have h0 : (2 * ι) * dotProduct u v = 0 := by
      calc (2 * ι) * dotProduct u v = ι * dotProduct u v + ι * dotProduct u v := by ring
        _ = (-ι) * dotProduct u v + ι * dotProduct u v := by rw [← h1]
        _ = 0 := by ring
    exact (mul_eq_zero.mp h0).resolve_left h2ι
  have hfp_le : Module.finrank K Vp ≤ n := finrank_le_of_isotropic Vp hiso_p
  have hfm_le : Module.finrank K Vm ≤ n := finrank_le_of_isotropic Vm hiso_m
  have hsum_fr : Module.finrank K Vp + Module.finrank K Vm = 2 * n :=
    finrank_compl_add Vp Vm hsup hinf
  have hfp : Module.finrank K Vp = n := by omega
  have hfm : Module.finrank K Vm = n := by omega
  let bp : Module.Basis (Fin n) K Vp := (Module.finBasis K Vp).reindex (finCongr hfp)
  let bm : Module.Basis (Fin n) K Vm := (Module.finBasis K Vm).reindex (finCongr hfm)
  let Q : Matrix (Fin (2 * n)) (Fin (2 * n)) K := fun i j =>
    if h : j.1 < n then (bp ⟨j.1, h⟩).1 i else (bm ⟨j.1 - n, by omega⟩).1 i
  have hQ_unit : IsUnit Q := by
    apply isUnit_of_mulVec_eq_zero
    intro c hc
    let up : Vp := ∑ j : Fin n, c ⟨j.1, by omega⟩ • bp j
    let um : Vm := ∑ j : Fin n, c ⟨j.1 + n, by omega⟩ • bm j
    have hadd : up.1 + um.1 = 0 := by
      ext i
      have hi := congrFun hc i
      simp only [Matrix.mulVec, dotProduct, Q, Pi.zero_apply] at hi
      have hsplit : ∑ j : Fin (2 * n),
          (if h : j.1 < n then (bp ⟨j.1, h⟩).1 i else (bm ⟨j.1 - n, by omega⟩).1 i) * c j =
          (∑ j : Fin n, c ⟨j.1, by omega⟩ * (bp j).1 i) +
          (∑ j : Fin n, c ⟨j.1 + n, by omega⟩ * (bm j).1 i) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 * n) => j.1 < n)]
        congr 1
        · let f : Fin n → Fin (2 * n) := fun j => ⟨j.1, by omega⟩
          have hf : Finset.univ.filter (fun j : Fin (2 * n) => j.1 < n) = Finset.univ.image f := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
            exact ⟨fun hj => ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
          rw [hf, Finset.sum_image (g := f) (fun a _ b _ h => Fin.ext (by
            have := congrArg Fin.val h; exact this))]
          apply Finset.sum_congr rfl; intro j _
          simp only [f, j.2, ↓reduceDIte, mul_comm]
        · let f : Fin n → Fin (2 * n) := fun j => ⟨j.1 + n, by omega⟩
          have hf : Finset.univ.filter (fun j : Fin (2 * n) => ¬ (j.1 < n)) = Finset.univ.image f := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
            constructor
            · intro hj; refine ⟨⟨j.1 - n, by omega⟩, Fin.ext (by dsimp; omega)⟩
            · rintro ⟨a, rfl⟩; dsimp; omega
          rw [hf, Finset.sum_image (g := f) (fun a _ b _ h => Fin.ext (by
            have := congrArg Fin.val h; dsimp [f] at this; omega))]
          apply Finset.sum_congr rfl; intro j _
          have hge : ¬ (j.1 + n < n) := by omega
          have hbm : (⟨j.1 + n - n, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
          simp only [f, hge, ↓reduceDIte, mul_comm, hbm]
      rw [hsplit] at hi
      simpa [up, um, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] using hi
    have hup_mem : up.1 ∈ Vp ⊓ Vm := by
      refine ⟨up.2, ?_⟩
      have heq : up.1 = -um.1 := eq_neg_of_add_eq_zero_left hadd
      rw [heq]
      exact Vm.neg_mem um.2
    rw [hinf, Submodule.mem_bot] at hup_mem
    have hup0 : up = 0 := Subtype.ext hup_mem
    have hum0 : um = 0 := Subtype.ext (by
      have := hadd; rw [hup_mem, zero_add] at this; exact this)
    have hcp : ∀ j : Fin n, c ⟨j.1, by omega⟩ = 0 := by
      have hli := bp.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      exact hli (fun j => c ⟨j.1, by omega⟩) hup0
    have hcm : ∀ j : Fin n, c ⟨j.1 + n, by omega⟩ = 0 := by
      have hli := bm.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      exact hli (fun j => c ⟨j.1 + n, by omega⟩) hum0
    ext j
    by_cases hj : j.1 < n
    · exact hcp ⟨j.1, hj⟩
    · have := hcm ⟨j.1 - n, by omega⟩
      have hj' : (⟨j.1 - n + n, by omega⟩ : Fin (2 * n)) = j := Fin.ext (by dsimp; omega)
      rwa [hj'] at this
  let D : Matrix (Fin (2 * n)) (Fin (2 * n)) K :=
    Matrix.diagonal (fun j : Fin (2 * n) => if j.1 < n then ι else -ι)
  have hAQ : A * Q = Q * D := by
    ext i j
    have hcol : (A * Q) i j = (A.mulVec (fun k => Q k j)) i := rfl
    have hrhs : (Q * D) i j = Q i j * (if j.1 < n then ι else -ι) := by
      simp only [D, Matrix.mul_diagonal]
    rw [hcol, hrhs]
    by_cases hj : j.1 < n
    · have hmem : (fun k => Q k j) = (bp ⟨j.1, hj⟩).1 := by ext k; simp [Q, hj]
      rw [hmem, (hVp _).mp (bp ⟨j.1, hj⟩).2]
      simp [Q, hj, mul_comm]
    · have hmem : (fun k => Q k j) = (bm ⟨j.1 - n, by omega⟩).1 := by ext k; simp [Q, hj]
      rw [hmem, (hVm _).mp (bm ⟨j.1 - n, by omega⟩).2]
      simp [Q, hj, mul_comm]
  have hdet_eq : A.det * Q.det = Q.det * D.det := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, hAQ]
  have hQdet_ne : Q.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Q).mp hQ_unit).ne_zero
  have hAdet_eq : A.det = D.det := by
    have h1 : (A.det - D.det) * Q.det = 0 := by
      calc (A.det - D.det) * Q.det = A.det * Q.det - Q.det * D.det := by ring
        _ = 0 := sub_eq_zero.mpr hdet_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hQdet_ne)
  have hDdet : D.det = 1 := by
    simp only [D, Matrix.det_diagonal, Finset.prod_ite, Finset.prod_const,
      card_filter_lt (2 * n) n (by omega), card_filter_ge (2 * n) n (by omega)]
    have hsub : 2 * n - n = n := by omega
    rw [hsub, ← mul_pow]
    have hι1 : ι * (-ι) = 1 := by
      calc ι * (-ι) = -(ι * ι) := by ring
        _ = -(-1) := by rw [hι]
        _ = 1 := by ring
    rw [hι1, one_pow]
  rw [hAdet, hDdet] at hAdet_eq
  exact h2 (by rw [← one_add_one_eq_two]; exact add_eq_zero_iff_eq_neg.mpr hAdet_eq.symm)

private theorem exists_orthonormal_basis {m : ℕ} {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (hsq : ∀ c : K, ∃ r : K, r * r = c)
    (W : Submodule K (Fin m → K))
    (hnd : ∀ u ∈ W, (∀ v ∈ W, dotProduct u v = 0) → u = 0) :
    ∃ e : Fin (Module.finrank K W) → Fin m → K,
      (∀ i, e i ∈ W) ∧ (∀ i j, dotProduct (e i) (e j) = if i = j then 1 else 0) := by
  let d := Module.finrank K W
  let b := Module.finBasis K W
  let G : Matrix (Fin d) (Fin d) K := fun i j => dotProduct (b i).1 (b j).1
  have hG_symm : G.transpose = G := by
    ext i j; exact dotProduct_comm (b j).1 (b i).1
  have hG_unit : IsUnit G := by
    apply isUnit_of_mulVec_eq_zero
    intro c hc
    let u : W := ∑ j : Fin d, c j • b j
    have hu_orth : ∀ v ∈ W, dotProduct u.1 v = 0 := by
      intro v hv
      have hv_rep := b.sum_repr ⟨v, hv⟩
      have hv_eq : v = ∑ i : Fin d, b.repr ⟨v, hv⟩ i • (b i).1 := by
        have := congrArg Subtype.val hv_rep
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using this.symm
      rw [hv_eq, dotProduct_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
      have hi := congrFun hc i
      simp only [Matrix.mulVec, dotProduct, G, Pi.zero_apply] at hi
      have hbi : dotProduct (b i).1 u.1 = 0 := by
        have hu_eq : u.1 = ∑ j : Fin d, c j • (b j).1 := by
          simp only [u, Submodule.coe_sum, Submodule.coe_smul_of_tower]
        rw [hu_eq, dotProduct_sum]
        simp_rw [dotProduct_smul, smul_eq_mul, mul_comm (c _)]
        exact hi
      rw [hbi, mul_zero]
    have hu0 : u = 0 := Subtype.ext (hnd u.1 u.2 hu_orth)
    have hli := b.linearIndependent
    rw [Fintype.linearIndependent_iff] at hli
    ext i
    exact hli c hu0 i
  rcases symm_congruent_one h2 hsq d G hG_symm hG_unit with ⟨P, hP⟩
  let e : Fin d → Fin m → K := fun i => ∑ k : Fin d, P.1 i k • (b k).1
  refine ⟨e, ?_, ?_⟩
  · intro i
    exact W.sum_mem (fun k _ => W.smul_mem _ (b k).2)
  · intro i j
    have hij := congrFun (congrFun hP i) j
    rw [Matrix.mul_apply] at hij
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, G] at hij
    rw [Matrix.one_apply] at hij
    rw [← hij]
    simp only [e, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro k _
    ring

private theorem pso_eq_of_diag {n : ℕ} {K : Type*} [Field K]
    (a : NonabelianCocycle (psoAction n K)) (g P : SO2n n K) (k : Fin ((n + 1) / 2))
    (ha : a.toFun Z2.s = Quotient.mk (pmOneSetoid n K) g)
    (hP : P.1 * (g.1 * stdRefl n K) * P.1.transpose = diagInv n K k ∨
          P.1 * (g.1 * stdRefl n K) * P.1.transpose = -diagInv n K k) :
    Quot.mk (Cohomologous (psoAction n K)) a = psoClass n K k := by
  apply Quot.sound
  let pPSO : PSO n K := Quotient.mk (pmOneSetoid n K) P
  refine ⟨pPSO, fun γ => ?_⟩
  cases γ
  · have h1a : a.toFun Z2.e = 1 := cocycle_map_one a
    change (1 : PSO n K) = pPSO * a.toFun Z2.e * pPSO⁻¹
    rw [h1a, mul_one, mul_inv_cancel]
  · change Quotient.mk (pmOneSetoid n K) (psoCocycleMat n K k) =
      pPSO * a.toFun Z2.s * (psoTheta n K pPSO)⁻¹
    rw [ha]
    apply Quotient.sound
    have hRtr := stdRefl_transpose n K
    have hRsq := stdRefl_mul_self n K
    have hcalc : (P.1 * g.1) * (stdRefl n K * P.1 * stdRefl n K).transpose =
        P.1 * (g.1 * stdRefl n K) * P.1.transpose * stdRefl n K := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hRtr]
      simp only [Matrix.mul_assoc]
    rcases hP with hpos | hneg
    · left
      show (P.1 * g.1) * (stdRefl n K * P.1 * stdRefl n K).transpose = (psoCocycleMat n K k).1
      rw [hcalc, hpos, diagInv_mul_stdRefl]
    · right
      show (P.1 * g.1) * (stdRefl n K * P.1 * stdRefl n K).transpose = -(psoCocycleMat n K k).1
      rw [hcalc, hneg, Matrix.neg_mul, diagInv_mul_stdRefl]

open Classical in
private theorem psoClass_surjective {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (hsq : ∀ c : K, ∃ r : K, r * r = c)
    (n : ℕ) (hn : 1 ≤ n) : Function.Surjective (psoClass n K) := by
  intro c
  induction c using Quot.ind with
  | _ a =>
    have hcoc : a.toFun Z2.s * psoTheta n K (a.toFun Z2.s) = 1 := by
      have hs := a.cocycle_law Z2.s Z2.s
      have h1 : a.toFun Z2.e = 1 := cocycle_map_one a
      have hss : Z2.s * Z2.s = Z2.e := rfl
      rw [hss, h1] at hs
      exact hs.symm
    rcases Quotient.exists_rep (a.toFun Z2.s) with ⟨g, hg⟩
    rw [← hg] at hcoc
    let A : Matrix (Fin (2 * n)) (Fin (2 * n)) K := g.1 * stdRefl n K
    have hRtr := stdRefl_transpose n K
    have hRsq := stdRefl_mul_self n K
    have hAtA : A.transpose * A = 1 := by
      simp only [A, Matrix.transpose_mul, hRtr]
      calc stdRefl n K * g.1.transpose * (g.1 * stdRefl n K)
          = stdRefl n K * (g.1.transpose * g.1) * stdRefl n K := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [g.2.1, Matrix.mul_one, hRsq]
    have hAdet : A.det = -1 := by
      rw [Matrix.det_mul, g.2.2, one_mul, stdRefl_det n K hn]
    have hrel : (pmOneSetoid n K).r (g * soConjRefl n K g) 1 := Quotient.exact hcoc
    have hAsq : A * A = 1 ∨ A * A = -1 := by
      have hAA : (g * soConjRefl n K g).1 = A * A := by
        show g.1 * (stdRefl n K * g.1 * stdRefl n K) = (g.1 * stdRefl n K) * (g.1 * stdRefl n K)
        simp only [Matrix.mul_assoc]
      rcases hrel with hpos | hneg
      · left; exact (hpos.trans hAA).symm
      · right
        have h1 : (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) K) = -(A * A) := by
          change (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) K) = -(g * soConjRefl n K g).1 at hneg
          rwa [hAA] at hneg
        exact neg_eq_iff_eq_neg.mp h1.symm
    rcases hAsq with hA1 | hAm1
    · have hAsymm : A.transpose = A := by
        have h1 := congrArg (A.transpose * ·) hA1
        rw [← Matrix.mul_assoc, hAtA, Matrix.one_mul, Matrix.mul_one] at h1
        exact h1.symm
      let Vm : Submodule K (Fin (2 * n) → K) := LinearMap.ker (A + 1).mulVecLin
      let Vp : Submodule K (Fin (2 * n) → K) := LinearMap.ker (A - 1).mulVecLin
      have hVm : ∀ v, v ∈ Vm ↔ A.mulVec v = -v := by
        intro v
        simp only [Vm, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.add_mulVec,
          Matrix.one_mulVec, add_eq_zero_iff_eq_neg]
      have hVp : ∀ v, v ∈ Vp ↔ A.mulVec v = v := by
        intro v
        simp only [Vp, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
          Matrix.one_mulVec, sub_eq_zero]
      have hsup : Vm ⊔ Vp = ⊤ := by
        rw [eq_top_iff]
        intro v _
        let v₁ : Fin (2 * n) → K := (2 : K)⁻¹ • (v - A.mulVec v)
        let v₂ : Fin (2 * n) → K := (2 : K)⁻¹ • (v + A.mulVec v)
        have hv₁ : v₁ ∈ Vm := by
          rw [hVm]
          simp only [v₁, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hA1,
            Matrix.one_mulVec]
          ext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]; ring
        have hv₂ : v₂ ∈ Vp := by
          rw [hVp]
          simp only [v₂, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, hA1,
            Matrix.one_mulVec]
          ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
        have hadd : v₁ + v₂ = v := by
          ext i
          simp only [v₁, v₂, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          field_simp [h2]; ring
        rw [← hadd]
        exact Submodule.add_mem_sup hv₁ hv₂
      have hinf : Vm ⊓ Vp = ⊥ := by
        rw [eq_bot_iff]
        intro v ⟨hm, hp⟩
        change v ∈ Vm at hm; change v ∈ Vp at hp
        rw [hVm] at hm; rw [hVp] at hp
        ext i
        have hi : v i = -v i := congrFun (hp.symm.trans hm) i
        have h0 : (2 : K) * v i = 0 := by
          calc (2 : K) * v i = v i + v i := two_mul _
            _ = -v i + v i := congrArg (· + v i) hi
            _ = 0 := neg_add_cancel _
        exact (mul_eq_zero.mp h0).resolve_left h2
      have horth : ∀ u ∈ Vm, ∀ v ∈ Vp, dotProduct u v = 0 := by
        intro u hu v hv
        rw [hVm] at hu; rw [hVp] at hv
        have h1 : dotProduct u v = -dotProduct u v := by
          calc dotProduct u v
              = dotProduct u (A.mulVec v) := by rw [hv]
            _ = dotProduct (A.transpose.mulVec u) v := by
                  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
            _ = dotProduct (A.mulVec u) v := by rw [hAsymm]
            _ = dotProduct (-u) v := by rw [hu]
            _ = -dotProduct u v := neg_dotProduct u v
        have h0 : (2 : K) * dotProduct u v = 0 := by
          calc (2 : K) * dotProduct u v = dotProduct u v + dotProduct u v := two_mul _
            _ = -dotProduct u v + dotProduct u v := congrArg (· + dotProduct u v) h1
            _ = 0 := neg_add_cancel _
        exact (mul_eq_zero.mp h0).resolve_left h2
      have hnd_m : ∀ u ∈ Vm, (∀ v ∈ Vm, dotProduct u v = 0) → u = 0 := by
        intro u hu hall
        ext i
        have hmem : Pi.single i (1 : K) ∈ Vm ⊔ Vp := by rw [hsup]; trivial
        rcases Submodule.mem_sup.mp hmem with ⟨x, hx, y, hy, hxy⟩
        have h0 : dotProduct u (Pi.single i 1) = 0 := by
          rw [← hxy, dotProduct_add, hall x hx, horth u hu y hy, add_zero]
        simpa [dotProduct_single] using h0
      have hnd_p : ∀ u ∈ Vp, (∀ v ∈ Vp, dotProduct u v = 0) → u = 0 := by
        intro u hu hall
        ext i
        have hmem : Pi.single i (1 : K) ∈ Vm ⊔ Vp := by rw [hsup]; trivial
        rcases Submodule.mem_sup.mp hmem with ⟨x, hx, y, hy, hxy⟩
        have h0 : dotProduct u (Pi.single i 1) = 0 := by
          rw [← hxy, dotProduct_add, dotProduct_comm u x, horth x hx u hu, hall y hy, add_zero]
        simpa [dotProduct_single] using h0
      rcases exists_orthonormal_basis h2 hsq Vm hnd_m with ⟨em, hem_mem, hem_orth⟩
      rcases exists_orthonormal_basis h2 hsq Vp hnd_p with ⟨ep, hep_mem, hep_orth⟩
      let q := Module.finrank K Vm
      let p := Module.finrank K Vp
      have hqp : q + p = 2 * n := finrank_compl_add Vm Vp hsup hinf
      let Q : Matrix (Fin (2 * n)) (Fin (2 * n)) K := fun i j =>
        if h : j.1 < q then em ⟨j.1, h⟩ i else ep ⟨j.1 - q, by omega⟩ i
      have hQtQ : Q.transpose * Q = 1 := by
        ext i j
        rw [Matrix.mul_apply, Matrix.one_apply]
        have hdot : ∑ k : Fin (2 * n), Q.transpose i k * Q k j =
            dotProduct (fun k => Q k i) (fun k => Q k j) := rfl
        rw [hdot]
        by_cases hi : i.1 < q <;> by_cases hj : j.1 < q
        · have hfi : (fun k => Q k i) = em ⟨i.1, hi⟩ := by ext k; simp [Q, hi]
          have hfj : (fun k => Q k j) = em ⟨j.1, hj⟩ := by ext k; simp [Q, hj]
          rw [hfi, hfj, hem_orth]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : (⟨i.1, hi⟩ : Fin q) ≠ ⟨j.1, hj⟩ := fun h =>
              hij (Fin.ext (by have := congrArg Fin.val h; exact this))
            simp [hij, hne]
        · have hfi : (fun k => Q k i) = em ⟨i.1, hi⟩ := by ext k; simp [Q, hi]
          have hfj : (fun k => Q k j) = ep ⟨j.1 - q, by omega⟩ := by ext k; simp [Q, hj]
          have hij : i ≠ j := fun h => hj (h ▸ hi)
          rw [hfi, hfj, if_neg hij]
          exact horth _ (hem_mem _) _ (hep_mem _)
        · have hfi : (fun k => Q k i) = ep ⟨i.1 - q, by omega⟩ := by ext k; simp [Q, hi]
          have hfj : (fun k => Q k j) = em ⟨j.1, hj⟩ := by ext k; simp [Q, hj]
          have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
          rw [hfi, hfj, if_neg hij, dotProduct_comm]
          exact horth _ (hem_mem _) _ (hep_mem _)
        · have hfi : (fun k => Q k i) = ep ⟨i.1 - q, by omega⟩ := by ext k; simp [Q, hi]
          have hfj : (fun k => Q k j) = ep ⟨j.1 - q, by omega⟩ := by ext k; simp [Q, hj]
          rw [hfi, hfj, hep_orth]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : (⟨i.1 - q, by omega⟩ : Fin p) ≠ ⟨j.1 - q, by omega⟩ := fun h =>
              hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            simp [hij, hne]
      let Dq : Matrix (Fin (2 * n)) (Fin (2 * n)) K :=
        Matrix.diagonal (fun j : Fin (2 * n) => if j.1 < q then (-1 : K) else 1)
      have hAQ : A * Q = Q * Dq := by
        ext i j
        have hcol : (A * Q) i j = (A.mulVec (fun k => Q k j)) i := rfl
        have hrhs : (Q * Dq) i j = Q i j * (if j.1 < q then (-1 : K) else 1) := by
          simp only [Dq, Matrix.mul_diagonal]
        rw [hcol, hrhs]
        by_cases hj : j.1 < q
        · have hmem : (fun k => Q k j) = em ⟨j.1, hj⟩ := by ext k; simp [Q, hj]
          rw [hmem, (hVm _).mp (hem_mem ⟨j.1, hj⟩)]
          simp [Q, hj]
        · have hmem : (fun k => Q k j) = ep ⟨j.1 - q, by omega⟩ := by ext k; simp [Q, hj]
          rw [hmem, (hVp _).mp (hep_mem ⟨j.1 - q, by omega⟩)]
          simp [Q, hj]
      have hQtAQ : Q.transpose * A * Q = Dq := by
        rw [Matrix.mul_assoc, hAQ, ← Matrix.mul_assoc, hQtQ, Matrix.one_mul]
      have hQdet_sq : Q.det * Q.det = 1 := by
        have h := congrArg Matrix.det hQtQ
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
        exact h
      have hDq_det : Dq.det = (-1 : K) ^ q := by
        simp only [Dq, Matrix.det_diagonal, Finset.prod_ite, Finset.prod_const_one, mul_one,
          Finset.prod_const, card_filter_lt (2 * n) q (by omega)]
      have hq_det : (-1 : K) ^ q = -1 := by
        have h := congrArg Matrix.det hQtAQ
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hAdet, hDq_det] at h
        calc (-1 : K) ^ q = Q.det * (-1) * Q.det := h.symm
          _ = -(Q.det * Q.det) := by ring
          _ = -1 := by rw [hQdet_sq]
      have hq_odd : q % 2 = 1 := by
        by_contra hne
        have hev : q = 2 * (q / 2) := by omega
        rw [hev, pow_mul] at hq_det
        have h1 : (1 : K) = -1 := by simpa using hq_det
        exact h2 (by rw [← one_add_one_eq_two]; exact add_eq_zero_iff_eq_neg.mpr h1)
      have hQdet_pm : Q.det = 1 ∨ Q.det = -1 := by
        have hfac : (Q.det - 1) * (Q.det + 1) = 0 := by
          calc (Q.det - 1) * (Q.det + 1) = Q.det * Q.det - 1 := by ring
            _ = 0 := sub_eq_zero.mpr hQdet_sq
        rcases mul_eq_zero.mp hfac with h1 | h2'
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2')
      by_cases hqn : q ≤ n
      · let k : Fin ((n + 1) / 2) := ⟨q / 2, by omega⟩
        have hkq : 2 * k.1 + 1 = q := by dsimp [k]; omega
        have hDq_eq : Dq = diagInv n K k := by
          simp only [Dq, diagInv, hkq]
        have hP₀_ex : ∃ P₀ : SO2n n K, P₀.1.transpose * A * P₀.1 = diagInv n K k := by
          rcases hQdet_pm with hdet | hdet
          · exact ⟨⟨Q, hQtQ, hdet⟩, by rw [hQtAQ, hDq_eq]⟩
          · refine ⟨⟨Q * stdRefl n K, ?_, ?_⟩, ?_⟩
            · rw [Matrix.transpose_mul, hRtr]
              calc stdRefl n K * Q.transpose * (Q * stdRefl n K)
                  = stdRefl n K * (Q.transpose * Q) * stdRefl n K := by simp only [Matrix.mul_assoc]
                _ = 1 := by rw [hQtQ, Matrix.mul_one, hRsq]
            · rw [Matrix.det_mul, hdet, stdRefl_det n K hn]; ring
            · dsimp only
              rw [Matrix.transpose_mul, hRtr]
              calc stdRefl n K * Q.transpose * A * (Q * stdRefl n K)
                  = stdRefl n K * (Q.transpose * A * Q) * stdRefl n K := by simp only [Matrix.mul_assoc]
                _ = stdRefl n K * diagInv n K k * stdRefl n K := by rw [hQtAQ, hDq_eq]
                _ = diagInv n K k := by
                    simp only [stdRefl, diagInv, Matrix.diagonal_mul_diagonal]
                    congr 1; ext i; split_ifs <;> ring
        rcases hP₀_ex with ⟨P₀, hP₀_diag⟩
        refine ⟨k, ?_⟩
        symm
        apply pso_eq_of_diag a g P₀⁻¹ k hg.symm
        left
        simpa [SO2n, Inv.inv, Matrix.transpose_transpose] using hP₀_diag
      · let k : Fin ((n + 1) / 2) := ⟨p / 2, by omega⟩
        have hkp : 2 * k.1 + 1 = p := by dsimp [k]; omega
        let Q' : Matrix (Fin (2 * n)) (Fin (2 * n)) K := fun i j =>
          if h : j.1 < p then ep ⟨j.1, h⟩ i else em ⟨j.1 - p, by omega⟩ i
        have hQ'tQ' : Q'.transpose * Q' = 1 := by
          ext i j
          rw [Matrix.mul_apply, Matrix.one_apply]
          have hdot : ∑ t : Fin (2 * n), Q'.transpose i t * Q' t j =
              dotProduct (fun t => Q' t i) (fun t => Q' t j) := rfl
          rw [hdot]
          by_cases hi : i.1 < p <;> by_cases hj : j.1 < p
          · have hfi : (fun t => Q' t i) = ep ⟨i.1, hi⟩ := by ext t; simp [Q', hi]
            have hfj : (fun t => Q' t j) = ep ⟨j.1, hj⟩ := by ext t; simp [Q', hj]
            rw [hfi, hfj, hep_orth]
            by_cases hij : i = j
            · subst hij; simp
            · have hne : (⟨i.1, hi⟩ : Fin p) ≠ ⟨j.1, hj⟩ := fun h =>
                hij (Fin.ext (by have := congrArg Fin.val h; exact this))
              simp [hij, hne]
          · have hfi : (fun t => Q' t i) = ep ⟨i.1, hi⟩ := by ext t; simp [Q', hi]
            have hfj : (fun t => Q' t j) = em ⟨j.1 - p, by omega⟩ := by ext t; simp [Q', hj]
            have hij : i ≠ j := fun h => hj (h ▸ hi)
            rw [hfi, hfj, if_neg hij, dotProduct_comm]
            exact horth _ (hem_mem _) _ (hep_mem _)
          · have hfi : (fun t => Q' t i) = em ⟨i.1 - p, by omega⟩ := by ext t; simp [Q', hi]
            have hfj : (fun t => Q' t j) = ep ⟨j.1, hj⟩ := by ext t; simp [Q', hj]
            have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
            rw [hfi, hfj, if_neg hij]
            exact horth _ (hem_mem _) _ (hep_mem _)
          · have hfi : (fun t => Q' t i) = em ⟨i.1 - p, by omega⟩ := by ext t; simp [Q', hi]
            have hfj : (fun t => Q' t j) = em ⟨j.1 - p, by omega⟩ := by ext t; simp [Q', hj]
            rw [hfi, hfj, hem_orth]
            by_cases hij : i = j
            · subst hij; simp
            · have hne : (⟨i.1 - p, by omega⟩ : Fin q) ≠ ⟨j.1 - p, by omega⟩ := fun h =>
                hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
              simp [hij, hne]
        have hAQ' : A * Q' = Q' * (-diagInv n K k) := by
          ext i j
          rw [Matrix.mul_apply, Matrix.mul_neg, Matrix.neg_apply, diagInv, Matrix.mul_diagonal]
          have hcol : (∑ t : Fin (2 * n), A i t * Q' t j) = (A.mulVec (fun t => Q' t j)) i := rfl
          rw [hcol]
          by_cases hj : j.1 < p
          · have hmem : (fun t => Q' t j) = ep ⟨j.1, hj⟩ := by ext t; simp [Q', hj]
            have hjk : j.1 < 2 * k.1 + 1 := by omega
            rw [hmem, (hVp _).mp (hep_mem ⟨j.1, hj⟩)]
            simp [Q', hj, hjk]
          · have hmem : (fun t => Q' t j) = em ⟨j.1 - p, by omega⟩ := by ext t; simp [Q', hj]
            have hjk : ¬ (j.1 < 2 * k.1 + 1) := by omega
            rw [hmem, (hVm _).mp (hem_mem ⟨j.1 - p, by omega⟩)]
            simp [Q', hj, hjk]
        have hQ'tAQ' : Q'.transpose * A * Q' = -diagInv n K k := by
          rw [Matrix.mul_assoc, hAQ', ← Matrix.mul_assoc, hQ'tQ', Matrix.one_mul]
        have hQ'det_sq : Q'.det * Q'.det = 1 := by
          have h := congrArg Matrix.det hQ'tQ'
          rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
          exact h
        have hQ'det_pm : Q'.det = 1 ∨ Q'.det = -1 := by
          have hfac : (Q'.det - 1) * (Q'.det + 1) = 0 := by
            calc (Q'.det - 1) * (Q'.det + 1) = Q'.det * Q'.det - 1 := by ring
              _ = 0 := sub_eq_zero.mpr hQ'det_sq
          rcases mul_eq_zero.mp hfac with h1 | h2'
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (eq_neg_of_add_eq_zero_left h2')
        have hP₀_ex : ∃ P₀ : SO2n n K, P₀.1.transpose * A * P₀.1 = -diagInv n K k := by
          rcases hQ'det_pm with hdet | hdet
          · exact ⟨⟨Q', hQ'tQ', hdet⟩, hQ'tAQ'⟩
          · refine ⟨⟨Q' * stdRefl n K, ?_, ?_⟩, ?_⟩
            · rw [Matrix.transpose_mul, hRtr]
              calc stdRefl n K * Q'.transpose * (Q' * stdRefl n K)
                  = stdRefl n K * (Q'.transpose * Q') * stdRefl n K := by simp only [Matrix.mul_assoc]
                _ = 1 := by rw [hQ'tQ', Matrix.mul_one, hRsq]
            · rw [Matrix.det_mul, hdet, stdRefl_det n K hn]; ring
            · dsimp only
              rw [Matrix.transpose_mul, hRtr]
              calc stdRefl n K * Q'.transpose * A * (Q' * stdRefl n K)
                  = stdRefl n K * (Q'.transpose * A * Q') * stdRefl n K := by simp only [Matrix.mul_assoc]
                _ = stdRefl n K * (-diagInv n K k) * stdRefl n K := by rw [hQ'tAQ']
                _ = -diagInv n K k := by
                    rw [Matrix.mul_neg, Matrix.neg_mul]
                    congr 1
                    simp only [stdRefl, diagInv, Matrix.diagonal_mul_diagonal]
                    congr 1; ext i; split_ifs <;> ring
        rcases hP₀_ex with ⟨P₀, hP₀_diag⟩
        refine ⟨k, ?_⟩
        symm
        apply pso_eq_of_diag a g P₀⁻¹ k hg.symm
        right
        simpa [SO2n, Inv.inv, Matrix.transpose_transpose] using hP₀_diag
    · exact False.elim (no_skew_orth_det_neg_one h2 hsq A hAtA hAdet hAm1)

private theorem part5_pso {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (hsq : ∀ c : K, ∃ r : K, r * r = c)
    (n : ℕ) (hn : 1 ≤ n) : Function.Bijective (psoClass n K) :=
  ⟨psoClass_injective h2 n, psoClass_surjective h2 hsq n hn⟩

end OMA.S_mo_499359.Proof

theorem OMA.solution : type_of% @OMA.S_mo_499359.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ c
    exact OMA.S_mo_499359.Proof.part1_triv G c
  · intro Γ G _ _ act
    exact OMA.S_mo_499359.Proof.part2_splittings act
  · intro G _ θ hθ
    exact OMA.S_mo_499359.Proof.part2_outerInv θ hθ
  · intro G _ θ hθ g₀ hg₀
    exact OMA.S_mo_499359.Proof.part2_twist θ hθ g₀ hg₀
  · intro K _ h2 hsq
    refine ⟨?_, ?_, ?_⟩
    · intro m c
      exact OMA.S_mo_499359.Proof.part3_pgl_odd h2 hsq m c
    · intro m hm
      exact OMA.S_mo_499359.Proof.part4_pgl_even h2 hsq m hm
    · intro n hn
      exact OMA.S_mo_499359.Proof.part5_pso h2 hsq n hn

