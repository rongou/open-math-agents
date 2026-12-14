import OMAStatements.S_mo_222670

open OMA.S_mo_222670

namespace OMA_mo_222670_Proof

/-! ### Section 1: `ZMod 2` arithmetic, sign characters, and Walsh-Hadamard orthogonality -/

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl <;> decide

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp [zmod2_add_self]

private lemma rat_eq_zero_of_eq_neg {x : ℚ} (h : x = -x) : x = 0 := by
  have h2 : (2 : ℚ) * x = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma zmod2_vec_add_self {g : ℕ} (u : Fin g → ZMod 2) : u + u = 0 := by
  ext i; exact zmod2_add_self (u i)

private lemma zmod2_vec_add_eq_zero_iff {g : ℕ} (u v : Fin g → ZMod 2) : u + v = 0 ↔ u = v := by
  constructor
  · intro h; ext i; exact (zmod2_add_eq_zero_iff (u i) (v i)).mp (congrFun h i)
  · rintro rfl; exact zmod2_vec_add_self u

private lemma zmod2_eq_add_iff {g : ℕ} (x y a : Fin g → ZMod 2) :
    y = x + a ↔ x = y + a := by
  constructor <;> intro h <;> rw [h, add_assoc, zmod2_vec_add_self, add_zero]

private def shiftVecEquiv {g : ℕ} (a : Fin g → ZMod 2) : (Fin g → ZMod 2) ≃ (Fin g → ZMod 2) where
  toFun v := v + a
  invFun v := v + a
  left_inv v := by dsimp only; rw [add_assoc, zmod2_vec_add_self, add_zero]
  right_inv v := by dsimp only; rw [add_assoc, zmod2_vec_add_self, add_zero]

private lemma signZ_zero : signZ 0 = 1 := rfl

private lemma signZ_one : signZ 1 = -1 := rfl

private lemma signZ_add (a b : ZMod 2) : signZ (a + b) = signZ a * signZ b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma signQ_zero : signQ 0 = 1 := rfl

private lemma signQ_one : signQ 1 = -1 := rfl

private lemma signQ_add (a b : ZMod 2) : signQ (a + b) = signQ a * signQ b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp [signQ, zmod2_add_self]

private lemma signQ_mul_self (a : ZMod 2) : signQ a * signQ a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> norm_num [signQ]

private def dot2 {g : ℕ} (u v : Fin g → ZMod 2) : ZMod 2 :=
  ∑ i : Fin g, u i * v i

private lemma dot2_comm {g : ℕ} (u v : Fin g → ZMod 2) : dot2 u v = dot2 v u := by
  unfold dot2; apply Finset.sum_congr rfl; intro i _; exact mul_comm _ _

private lemma dot2_add_left {g : ℕ} (u₁ u₂ v : Fin g → ZMod 2) :
    dot2 (u₁ + u₂) v = dot2 u₁ v + dot2 u₂ v := by
  simp only [dot2, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma dot2_add_right {g : ℕ} (u v₁ v₂ : Fin g → ZMod 2) :
    dot2 u (v₁ + v₂) = dot2 u v₁ + dot2 u v₂ := by
  simp only [dot2, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma dot2_zero_left {g : ℕ} (v : Fin g → ZMod 2) : dot2 0 v = 0 := by
  simp [dot2]

private lemma dot2_zero_right {g : ℕ} (u : Fin g → ZMod 2) : dot2 u 0 = 0 := by
  simp [dot2]

private lemma dot2_single_right {g : ℕ} (u : Fin g → ZMod 2) (i : Fin g) :
    dot2 u (Pi.single i 1) = u i := by
  unfold dot2
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne; simp [Pi.single_eq_of_ne hne]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

private lemma sum_signZ_dot {g : ℕ} (u : Fin g → ZMod 2) :
    ∑ v : Fin g → ZMod 2, signZ (dot2 u v) = if u = 0 then (2 : ℤ) ^ g else 0 := by
  by_cases hu : u = 0
  · subst hu
    simp only [↓reduceIte, dot2_zero_left, signZ_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
      Nat.cast_ofNat]
  · simp only [hu, ↓reduceIte]
    have hex : ∃ i : Fin g, u i ≠ 0 := by
      by_contra hall
      apply hu; ext i
      by_contra hne; exact hall ⟨i, hne⟩
    rcases hex with ⟨i₀, hi₀⟩
    have hui : u i₀ = 1 := (zmod2_eq_zero_or_one (u i₀)).resolve_left hi₀
    have hshift : ∑ v : Fin g → ZMod 2, signZ (dot2 u (v + Pi.single i₀ 1)) =
        ∑ v : Fin g → ZMod 2, signZ (dot2 u v) :=
      Fintype.sum_equiv (shiftVecEquiv (Pi.single i₀ (1 : ZMod 2))) _ _ (fun _ => rfl)
    have hneg : ∑ v : Fin g → ZMod 2, signZ (dot2 u (v + Pi.single i₀ 1)) =
        -(∑ v : Fin g → ZMod 2, signZ (dot2 u v)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro v _
      rw [dot2_add_right, dot2_single_right, hui, signZ_add, signZ_one, mul_neg_one]
    have h2 : ∑ v : Fin g → ZMod 2, signZ (dot2 u v) =
        -(∑ v : Fin g → ZMod 2, signZ (dot2 u v)) := hshift.symm.trans hneg
    omega

private lemma sum_signQ_dot {g : ℕ} (u : Fin g → ZMod 2) :
    ∑ v : Fin g → ZMod 2, signQ (dot2 u v) = if u = 0 then (2 : ℚ) ^ g else 0 := by
  by_cases hu : u = 0
  · subst hu
    simp only [↓reduceIte, dot2_zero_left, signQ_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
      Nat.cast_ofNat]
  · simp only [hu, ↓reduceIte]
    have hex : ∃ i : Fin g, u i ≠ 0 := by
      by_contra hall
      apply hu; ext i
      by_contra hne; exact hall ⟨i, hne⟩
    rcases hex with ⟨i₀, hi₀⟩
    have hui : u i₀ = 1 := (zmod2_eq_zero_or_one (u i₀)).resolve_left hi₀
    have hshift : ∑ v : Fin g → ZMod 2, signQ (dot2 u (v + Pi.single i₀ 1)) =
        ∑ v : Fin g → ZMod 2, signQ (dot2 u v) :=
      Fintype.sum_equiv (shiftVecEquiv (Pi.single i₀ (1 : ZMod 2))) _ _ (fun _ => rfl)
    have hneg : ∑ v : Fin g → ZMod 2, signQ (dot2 u (v + Pi.single i₀ 1)) =
        -(∑ v : Fin g → ZMod 2, signQ (dot2 u v)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro v _
      rw [dot2_add_right, dot2_single_right, hui, signQ_add, signQ_one, mul_neg_one]
    exact rat_eq_zero_of_eq_neg (hshift.symm.trans hneg)

/-! ### Section 2: `ThetaChar g` classification, `A`-torsor structure, and Arf/Gauss sum -/

private def stdTheta (g : ℕ) : ThetaChar g :=
  ⟨fun x => dot2 x.1 x.2, by
    intro x y
    dsimp only
    rw [Prod.fst_add, Prod.snd_add, dot2_add_left, dot2_add_right, dot2_add_right]
    have hw : weilPairing g x y = dot2 x.1 y.2 + dot2 x.2 y.1 := by
      simp only [weilPairing, dot2, Finset.sum_add_distrib]
    rw [hw, dot2_comm y.1 x.2]
    ring⟩

private lemma thetaChar_zero {g : ℕ} (q : ThetaChar g) : q.1 0 = 0 := by
  have h := q.2 0 0
  have hw : weilPairing g 0 0 = 0 := by simp [weilPairing]
  rw [add_zero, hw, add_zero, zmod2_add_self] at h
  exact h

private lemma zmod2_additive_decomp {g : ℕ} (φ : (Fin g → ZMod 2) → ZMod 2)
    (h0 : φ 0 = 0) (hadd : ∀ u v, φ (u + v) = φ u + φ v) (u : Fin g → ZMod 2) :
    φ u = ∑ i : Fin g, u i * φ (Pi.single i 1) := by
  have hu : u = ∑ i : Fin g, Pi.single i (u i) := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hne; simp [Pi.single_eq_of_ne hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hsum : ∀ s : Finset (Fin g),
      φ (∑ i ∈ s, Pi.single i (u i)) = ∑ i ∈ s, φ (Pi.single i (u i)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]
  conv_lhs => rw [hu]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i _
  rcases zmod2_eq_zero_or_one (u i) with h | h
  · rw [h, zero_mul, Pi.single_zero, h0]
  · rw [h, one_mul]

private lemma thetaChar_formula {g : ℕ} (q : ThetaChar g) (x : SymplecticSpace g) :
    q.1 x = dot2 x.1 x.2 + weilPairing g (thetaVec g q) x := by
  let φ : SymplecticSpace g → ZMod 2 := fun y => q.1 y + dot2 y.1 y.2
  have hφ_add : ∀ y z : SymplecticSpace g, φ (y + z) = φ y + φ z := by
    intro y z
    dsimp only [φ]
    rw [q.2 y z, Prod.fst_add, Prod.snd_add, dot2_add_left, dot2_add_right, dot2_add_right]
    have hw : weilPairing g y z = dot2 y.1 z.2 + dot2 y.2 z.1 := by
      simp only [weilPairing, dot2, Finset.sum_add_distrib]
    rw [hw, dot2_comm z.1 y.2]
    have h2 : ∀ a : ZMod 2, a + a = 0 := zmod2_add_self
    calc
      q.1 y + q.1 z + (dot2 y.1 z.2 + dot2 y.2 z.1) +
          (dot2 y.1 y.2 + dot2 y.1 z.2 + (dot2 y.2 z.1 + dot2 z.1 z.2))
        = (q.1 y + dot2 y.1 y.2) + (q.1 z + dot2 z.1 z.2) +
          (dot2 y.1 z.2 + dot2 y.1 z.2) + (dot2 y.2 z.1 + dot2 y.2 z.1) := by ring
      _ = (q.1 y + dot2 y.1 y.2) + (q.1 z + dot2 z.1 z.2) := by rw [h2, h2, add_zero, add_zero]
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ]; rw [thetaChar_zero q, Prod.fst_zero, Prod.snd_zero, dot2_zero_left, add_zero]
  have hx_split : x = (x.1, 0) + (0, x.2) := by
    ext <;> simp
  have h1 : φ (x.1, 0) = ∑ i : Fin g, x.1 i * (thetaVec g q).2 i := by
    have hdec := zmod2_additive_decomp (fun u => φ (u, 0)) hφ0
      (fun u v => by simpa using hφ_add (u, 0) (v, 0)) x.1
    rw [hdec]
    apply Finset.sum_congr rfl
    intro i _
    simp [φ, thetaVec, dot2_zero_right]
  have h2 : φ (0, x.2) = ∑ i : Fin g, x.2 i * (thetaVec g q).1 i := by
    have hdec := zmod2_additive_decomp (fun v => φ (0, v)) hφ0
      (fun u v => by simpa using hφ_add (0, u) (0, v)) x.2
    rw [hdec]
    apply Finset.sum_congr rfl
    intro i _
    simp [φ, thetaVec, dot2_zero_left]
  have hφx : φ x = weilPairing g (thetaVec g q) x := by
    conv_lhs => rw [hx_split, hφ_add, h1, h2]
    simp only [weilPairing, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1 <;> (apply Finset.sum_congr rfl; intro i _; exact mul_comm _ _)
  have hadd : q.1 x = dot2 x.1 x.2 + φ x := by
    dsimp only [φ]
    calc
      q.1 x = q.1 x + (dot2 x.1 x.2 + dot2 x.1 x.2) := by rw [zmod2_add_self, add_zero]
      _ = dot2 x.1 x.2 + (q.1 x + dot2 x.1 x.2) := by ring
  rw [hadd, hφx]

private lemma thetaVec_translate (g : ℕ) (v : SymplecticSpace g) (q : ThetaChar g) :
    thetaVec g (thetaTranslate g v q) = v + thetaVec g q := by
  apply Prod.ext <;> ext i
  · change q.1 (0, Pi.single i 1) + weilPairing g v (0, Pi.single i 1) =
      v.1 i + q.1 (0, Pi.single i 1)
    have hw : weilPairing g v (0, Pi.single i 1) = v.1 i := by
      simp only [weilPairing, Pi.zero_apply, mul_zero, add_zero]
      exact dot2_single_right v.1 i
    rw [hw, add_comm]
  · change q.1 (Pi.single i 1, 0) + weilPairing g v (Pi.single i 1, 0) =
      v.2 i + q.1 (Pi.single i 1, 0)
    have hw : weilPairing g v (Pi.single i 1, 0) = v.2 i := by
      simp only [weilPairing, Pi.zero_apply, mul_zero, zero_add]
      exact dot2_single_right v.2 i
    rw [hw, add_comm]

private lemma thetaVec_stdTheta (g : ℕ) : thetaVec g (stdTheta g) = 0 := by
  apply Prod.ext <;> ext i <;> simp [thetaVec, stdTheta, dot2_zero_left, dot2_zero_right]

private lemma thetaChar_eq_translate_std {g : ℕ} (q : ThetaChar g) :
    q = thetaTranslate g (thetaVec g q) (stdTheta g) := by
  apply Subtype.ext; ext x
  exact thetaChar_formula q x

private def thetaEquivSymp (g : ℕ) : ThetaChar g ≃ SymplecticSpace g where
  toFun := thetaVec g
  invFun v := thetaTranslate g v (stdTheta g)
  left_inv q := (thetaChar_eq_translate_std q).symm
  right_inv v := by rw [thetaVec_translate, thetaVec_stdTheta, add_zero]

private lemma theta_torsor (g : ℕ) (q₁ q₂ : ThetaChar g) :
    ∃! v : SymplecticSpace g, thetaTranslate g v q₁ = q₂ := by
  refine ⟨thetaVec g q₂ + thetaVec g q₁, ?_, ?_⟩
  · apply (thetaEquivSymp g).injective
    change thetaVec g (thetaTranslate g (thetaVec g q₂ + thetaVec g q₁) q₁) = thetaVec g q₂
    rw [thetaVec_translate, add_assoc]
    have h0 : thetaVec g q₁ + thetaVec g q₁ = 0 :=
      Prod.ext (zmod2_vec_add_self _) (zmod2_vec_add_self _)
    rw [h0, add_zero]
  · intro v hv
    have h1 : thetaVec g (thetaTranslate g v q₁) = thetaVec g q₂ := congrArg (thetaVec g) hv
    rw [thetaVec_translate] at h1
    have h0 : thetaVec g q₁ + thetaVec g q₁ = 0 :=
      Prod.ext (zmod2_vec_add_self _) (zmod2_vec_add_self _)
    calc
      v = v + (thetaVec g q₁ + thetaVec g q₁) := by rw [h0, add_zero]
      _ = (v + thetaVec g q₁) + thetaVec g q₁ := by rw [add_assoc]
      _ = thetaVec g q₂ + thetaVec g q₁ := by rw [h1]

private lemma thetaSum_eq (g : ℕ) (q : ThetaChar g) :
    thetaSum g q = signZ (dot2 (thetaVec g q).1 (thetaVec g q).2) * (2 : ℤ) ^ g := by
  unfold thetaSum
  rw [Fintype.sum_prod_type]
  have hrew : ∀ a b : Fin g → ZMod 2,
      signZ (q.1 (a, b)) =
        signZ (dot2 (thetaVec g q).2 a) * signZ (dot2 (a + (thetaVec g q).1) b) := by
    intro a b
    rw [thetaChar_formula q (a, b)]
    have hw : weilPairing g (thetaVec g q) (a, b) =
        dot2 (thetaVec g q).1 b + dot2 (thetaVec g q).2 a := by
      simp only [weilPairing, dot2, Finset.sum_add_distrib]
    rw [hw, dot2_add_left, signZ_add, signZ_add, signZ_add]
    ring
  simp_rw [hrew, ← Finset.mul_sum, sum_signZ_dot]
  rw [Finset.sum_eq_single (thetaVec g q).1]
  · simp [zmod2_vec_add_self, dot2_comm]
  · intro a _ hne
    have hne0 : a + (thetaVec g q).1 ≠ 0 := fun h =>
      hne ((zmod2_vec_add_eq_zero_iff a (thetaVec g q).1).mp h)
    simp [hne0]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma isEvenTheta_iff (g : ℕ) (q : ThetaChar g) :
    IsEvenTheta g q ↔ dot2 (thetaVec g q).1 (thetaVec g q).2 = 0 := by
  unfold IsEvenTheta
  rw [thetaSum_eq]
  have hpos : (0 : ℤ) < (2 : ℤ) ^ g := pow_pos (by norm_num) g
  rcases zmod2_eq_zero_or_one (dot2 (thetaVec g q).1 (thetaVec g q).2) with h | h
  · rw [h, signZ_zero, one_mul]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  · rw [h, signZ_one, neg_one_mul]
    constructor
    · intro heq; omega
    · intro h10; exact absurd h10 (by decide)

private lemma isOddTheta_iff (g : ℕ) (q : ThetaChar g) :
    IsOddTheta g q ↔ dot2 (thetaVec g q).1 (thetaVec g q).2 = 1 := by
  unfold IsOddTheta
  rw [thetaSum_eq]
  have hpos : (0 : ℤ) < (2 : ℤ) ^ g := pow_pos (by norm_num) g
  rcases zmod2_eq_zero_or_one (dot2 (thetaVec g q).1 (thetaVec g q).2) with h | h
  · rw [h, signZ_zero, one_mul]
    constructor
    · intro heq; omega
    · intro h01; exact absurd h01 (by decide)
  · rw [h, signZ_one, neg_one_mul]; exact ⟨fun _ => rfl, fun _ => rfl⟩

private lemma theta_dichotomy (g : ℕ) (q : ThetaChar g) :
    (IsEvenTheta g q ∨ IsOddTheta g q) ∧ ¬ (IsEvenTheta g q ∧ IsOddTheta g q) := by
  rw [isEvenTheta_iff, isOddTheta_iff]
  rcases zmod2_eq_zero_or_one (dot2 (thetaVec g q).1 (thetaVec g q).2) with h | h
  · rw [h]; exact ⟨Or.inl rfl, fun ⟨_, h01⟩ => absurd h01 (by decide)⟩
  · rw [h]; exact ⟨Or.inr rfl, fun ⟨h10, _⟩ => absurd h10 (by decide)⟩

private lemma theta_counts (g : ℕ) :
    ∃ (eEven : Fintype { q : ThetaChar g // IsEvenTheta g q })
      (eOdd : Fintype { q : ThetaChar g // IsOddTheta g q }),
      2 * @Fintype.card _ eEven = 2 ^ g * (2 ^ g + 1) ∧
      2 * @Fintype.card _ eOdd = 2 ^ g * (2 ^ g - 1) := by
  classical
  let eqEven : { v : SymplecticSpace g // dot2 v.1 v.2 = 0 } ≃
      { q : ThetaChar g // IsEvenTheta g q } :=
    { toFun := fun ⟨v, hv⟩ => ⟨(thetaEquivSymp g).symm v, by
        rw [isEvenTheta_iff]
        have h1 : thetaVec g ((thetaEquivSymp g).symm v) = v := (thetaEquivSymp g).apply_symm_apply v
        rw [h1]; exact hv⟩
      invFun := fun ⟨q, hq⟩ => ⟨thetaVec g q, (isEvenTheta_iff g q).mp hq⟩
      left_inv := fun ⟨v, _⟩ => Subtype.ext ((thetaEquivSymp g).apply_symm_apply v)
      right_inv := fun ⟨q, _⟩ => Subtype.ext ((thetaEquivSymp g).symm_apply_apply q) }
  let eqOdd : { v : SymplecticSpace g // dot2 v.1 v.2 = 1 } ≃
      { q : ThetaChar g // IsOddTheta g q } :=
    { toFun := fun ⟨v, hv⟩ => ⟨(thetaEquivSymp g).symm v, by
        rw [isOddTheta_iff]
        have h1 : thetaVec g ((thetaEquivSymp g).symm v) = v := (thetaEquivSymp g).apply_symm_apply v
        rw [h1]; exact hv⟩
      invFun := fun ⟨q, hq⟩ => ⟨thetaVec g q, (isOddTheta_iff g q).mp hq⟩
      left_inv := fun ⟨v, _⟩ => Subtype.ext ((thetaEquivSymp g).apply_symm_apply v)
      right_inv := fun ⟨q, _⟩ => Subtype.ext ((thetaEquivSymp g).symm_apply_apply q) }
  let eEven : Fintype { q : ThetaChar g // IsEvenTheta g q } :=
    Fintype.ofEquiv { v : SymplecticSpace g // dot2 v.1 v.2 = 0 } eqEven
  let eOdd : Fintype { q : ThetaChar g // IsOddTheta g q } :=
    Fintype.ofEquiv { v : SymplecticSpace g // dot2 v.1 v.2 = 1 } eqOdd
  refine ⟨eEven, eOdd, ?_⟩
  let E := Fintype.card { v : SymplecticSpace g // dot2 v.1 v.2 = 0 }
  let O := Fintype.card { v : SymplecticSpace g // dot2 v.1 v.2 = 1 }
  have hcardE : @Fintype.card _ eEven = E := @Fintype.card_congr _ _ eEven _ eqEven.symm
  have hcardO : @Fintype.card _ eOdd = O := @Fintype.card_congr _ _ eOdd _ eqOdd.symm
  have hsum_card : E + O = 2 ^ g * 2 ^ g := by
    have hdisj : Fintype.card (SymplecticSpace g) = E + O := by
      have hbi : SymplecticSpace g ≃
          { v : SymplecticSpace g // dot2 v.1 v.2 = 0 } ⊕
          { v : SymplecticSpace g // dot2 v.1 v.2 = 1 } :=
        { toFun := fun v =>
            if h : dot2 v.1 v.2 = 0 then Sum.inl ⟨v, h⟩
            else Sum.inr ⟨v, (zmod2_eq_zero_or_one (dot2 v.1 v.2)).resolve_left h⟩
          invFun := fun s => match s with | Sum.inl x => x.1 | Sum.inr x => x.1
          left_inv := fun v => by by_cases h : dot2 v.1 v.2 = 0 <;> simp [h]
          right_inv := fun s => by
            cases s with
            | inl x => simp [x.2]
            | inr x =>
              have hne : dot2 x.1.1 x.1.2 ≠ 0 := by rw [x.2]; decide
              simp [hne] }
      rw [Fintype.card_congr hbi, Fintype.card_sum]
    have htot : Fintype.card (SymplecticSpace g) = 2 ^ g * 2 ^ g := by
      simp [Fintype.card_prod, ZMod.card]
    omega
  have hdiff : (E : ℤ) - (O : ℤ) = (2 : ℤ) ^ g := by
    have hstd := thetaSum_eq g (stdTheta g)
    rw [thetaVec_stdTheta, Prod.fst_zero, Prod.snd_zero, dot2_zero_left, signZ_zero, one_mul] at hstd
    have hcalc : thetaSum g (stdTheta g) = (E : ℤ) - (O : ℤ) := by
      unfold thetaSum
      have hsplit : ∑ x : SymplecticSpace g, signZ (dot2 x.1 x.2) =
          (∑ x ∈ Finset.univ.filter (fun v : SymplecticSpace g => dot2 v.1 v.2 = 0), (1 : ℤ)) +
          (∑ x ∈ Finset.univ.filter (fun v : SymplecticSpace g => dot2 v.1 v.2 ≠ 0), (-1 : ℤ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : SymplecticSpace g => dot2 v.1 v.2 = 0)]
        congr 1
        · apply Finset.sum_congr rfl; intro x hx
          simp [(Finset.mem_filter.mp hx).2, signZ]
        · apply Finset.sum_congr rfl; intro x hx
          simp [(Finset.mem_filter.mp hx).2, signZ]
      change ∑ x : SymplecticSpace g, signZ (dot2 x.1 x.2) = (E : ℤ) - (O : ℤ)
      rw [hsplit]
      have h1 : (Finset.univ.filter (fun v : SymplecticSpace g => dot2 v.1 v.2 = 0)).card = E :=
        (Fintype.card_subtype _).symm
      have h2 : (Finset.univ.filter (fun v : SymplecticSpace g => dot2 v.1 v.2 ≠ 0)).card = O := by
        have hfilt : Finset.univ.filter (fun v : SymplecticSpace g => dot2 v.1 v.2 ≠ 0) =
            Finset.univ.filter (fun v : SymplecticSpace g => dot2 v.1 v.2 = 1) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases zmod2_eq_zero_or_one (dot2 v.1 v.2) with h | h
          · rw [h]; exact ⟨fun h0 => absurd rfl h0, fun h01 => absurd h01 (by decide)⟩
          · rw [h]; exact ⟨fun _ => rfl, fun _ => by decide⟩
        rw [hfilt]
        exact (Fintype.card_subtype _).symm
      simp only [Finset.sum_const, h1, h2]
      ring
    exact hcalc.symm.trans hstd
  rw [hcardE, hcardO]
  have h1_le : 1 ≤ 2 ^ g := Nat.one_le_pow g 2 (by norm_num)
  have hsumZ : (E : ℤ) + (O : ℤ) = (2 ^ g : ℤ) * (2 ^ g : ℤ) := by exact_mod_cast hsum_card
  constructor
  · have hE2 : (2 * E : ℤ) = (2 ^ g : ℤ) * ((2 ^ g : ℤ) + 1) := by
      have hmul : (2 ^ g : ℤ) * ((2 ^ g : ℤ) + 1) = (2 ^ g : ℤ) * (2 ^ g : ℤ) + (2 ^ g : ℤ) := by ring
      rw [hmul]; omega
    exact_mod_cast hE2
  · have hO2 : (2 * O : ℤ) = (2 ^ g : ℤ) * ((2 ^ g : ℤ) - 1) := by
      have hmul : (2 ^ g : ℤ) * ((2 ^ g : ℤ) - 1) = (2 ^ g : ℤ) * (2 ^ g : ℤ) - (2 ^ g : ℤ) := by ring
      rw [hmul]; omega
    have hcast : ((2 ^ g * (2 ^ g - 1) : ℕ) : ℤ) = (2 ^ g : ℤ) * ((2 ^ g : ℤ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub h1_le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have hEq : ((2 * O : ℕ) : ℤ) = ((2 ^ g * (2 ^ g - 1) : ℕ) : ℤ) := by
      rw [hcast]; exact_mod_cast hO2
    exact Nat.cast_injective hEq

/-! ### Section 3: Heisenberg Schrödinger representation, commutation, torsor action, and orthogonality -/

private lemma schrodingerOp_smul_central (g : ℕ) (δ ε : ZMod 2) (a b : Fin g → ZMod 2) :
    schrodingerOp g (ε + δ, a, b) = signQ δ • schrodingerOp g (ε, a, b) := by
  ext x y
  simp only [schrodingerOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : y = x + a
  · simp only [h, ↓reduceIte]
    have heq : ε + δ + ∑ i : Fin g, b i * (x + a) i = (ε + ∑ i : Fin g, b i * (x + a) i) + δ := by
      ring
    rw [heq, signQ_add, mul_comm]
  · simp [h]

private lemma schrodingerOp_zero (g : ℕ) : schrodingerOp g (0, 0, 0) = 1 := by
  ext x y
  simp only [schrodingerOp, Matrix.of_apply, add_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    signQ_zero, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := Ne.symm h
    simp [h, h']

private lemma schrodingerOp_mul (g : ℕ) (h₁ h₂ : HeisElem g) :
    schrodingerOp g h₁ * schrodingerOp g h₂ = schrodingerOp g (heisMul g h₁ h₂) := by
  rcases h₁ with ⟨ε₁, a₁, b₁⟩
  rcases h₂ with ⟨ε₂, a₂, b₂⟩
  ext x z
  rw [Matrix.mul_apply]
  simp only [schrodingerOp, heisMul, Matrix.of_apply]
  rw [Finset.sum_eq_single (x + a₁)]
  · simp only [↓reduceIte]
    by_cases hz : z = x + a₁ + a₂
    · have hz' : z = x + (a₁ + a₂) := by rw [hz, add_assoc]
      rw [if_pos hz, if_pos hz', ← signQ_add]
      congr 1
      have hy : x + a₁ = z + a₂ := by
        rw [hz, add_assoc, zmod2_vec_add_self, add_zero]
      rw [hy]
      have hsum : ∑ i : Fin g, b₁ i * (z + a₂) i + ∑ i : Fin g, b₂ i * z i =
          ∑ i : Fin g, b₁ i * a₂ i + ∑ i : Fin g, (b₁ + b₂) i * z i := by
        simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
        ring
      calc
        ε₁ + ∑ i : Fin g, b₁ i * (z + a₂) i + (ε₂ + ∑ i : Fin g, b₂ i * z i)
          = ε₁ + ε₂ + (∑ i : Fin g, b₁ i * (z + a₂) i + ∑ i : Fin g, b₂ i * z i) := by ring
        _ = ε₁ + ε₂ + (∑ i : Fin g, b₁ i * a₂ i + ∑ i : Fin g, (b₁ + b₂) i * z i) := by rw [hsum]
        _ = ε₁ + ε₂ + ∑ i : Fin g, b₁ i * a₂ i + ∑ i : Fin g, (b₁ + b₂) i * z i := by ring
    · have hz' : z ≠ x + (a₁ + a₂) := by rwa [← add_assoc]
      simp [hz, hz']
  · intro y _ hne
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma schrodingerOp_comm_thetaOp (g : ℕ) (q : ThetaChar g) (h : HeisElem g) :
    schrodingerOp g h * thetaOp g q =
      signQ (weilPairing g (h.2.1, h.2.2) (thetaVec g q)) •
        (thetaOp g q * schrodingerOp g h) := by
  rcases h with ⟨ε, c, d⟩
  unfold thetaOp
  rw [schrodingerOp_mul, schrodingerOp_mul]
  dsimp only [heisMul]
  have heq : (ε + 0 + ∑ i : Fin g, d i * (thetaVec g q).1 i, c + (thetaVec g q).1, d + (thetaVec g q).2) =
      ((0 + ε + ∑ i : Fin g, (thetaVec g q).2 i * c i) +
        weilPairing g (c, d) (thetaVec g q), (thetaVec g q).1 + c, (thetaVec g q).2 + d) := by
    refine Prod.ext ?_ (Prod.ext (add_comm _ _) (add_comm _ _))
    have hw : weilPairing g (c, d) (thetaVec g q) =
        ∑ i : Fin g, c i * (thetaVec g q).2 i + ∑ i : Fin g, d i * (thetaVec g q).1 i := by
      simp only [weilPairing, Finset.sum_add_distrib]
    rw [hw]
    have hcomm : ∑ i : Fin g, (thetaVec g q).2 i * c i = ∑ i : Fin g, c i * (thetaVec g q).2 i := by
      apply Finset.sum_congr rfl; intro i _; exact mul_comm _ _
    rw [hcomm]
    have h2 : ∑ i : Fin g, c i * (thetaVec g q).2 i + ∑ i : Fin g, c i * (thetaVec g q).2 i = 0 :=
      zmod2_add_self _
    calc
      ε + 0 + ∑ i : Fin g, d i * (thetaVec g q).1 i
        = ε + ∑ i : Fin g, d i * (thetaVec g q).1 i + 0 := by ring
      _ = ε + ∑ i : Fin g, d i * (thetaVec g q).1 i +
          (∑ i : Fin g, c i * (thetaVec g q).2 i + ∑ i : Fin g, c i * (thetaVec g q).2 i) := by
            rw [h2]
      _ = 0 + ε + ∑ i : Fin g, c i * (thetaVec g q).2 i +
          (∑ i : Fin g, c i * (thetaVec g q).2 i + ∑ i : Fin g, d i * (thetaVec g q).1 i) := by
            ring
  rw [heq, schrodingerOp_smul_central]

private lemma thetaOp_translate (g : ℕ) (v : SymplecticSpace g) (q : ThetaChar g) :
    thetaOp g (thetaTranslate g v q) =
      signQ (∑ i : Fin g, v.2 i * (thetaVec g q).1 i) •
        (schrodingerOp g (0, v.1, v.2) * thetaOp g q) := by
  unfold thetaOp
  rw [thetaVec_translate, schrodingerOp_mul]
  dsimp only [heisMul, Prod.fst_add, Prod.snd_add]
  have h1 : (0 + 0 + ∑ i : Fin g, v.2 i * (thetaVec g q).1 i, v.1 + (thetaVec g q).1,
      v.2 + (thetaVec g q).2) =
      (0 + ∑ i : Fin g, v.2 i * (thetaVec g q).1 i, v.1 + (thetaVec g q).1,
      v.2 + (thetaVec g q).2) := by
    simp
  rw [h1, schrodingerOp_smul_central, smul_smul, signQ_mul_self, one_smul]

private lemma matInner_thetaOp (g : ℕ) (q₁ q₂ : ThetaChar g) :
    (q₁ = q₂ → matInner g (thetaOp g q₁) (thetaOp g q₂) = (2 : ℚ) ^ g) ∧
    (q₁ ≠ q₂ → matInner g (thetaOp g q₁) (thetaOp g q₂) = 0) := by
  have hmain : matInner g (thetaOp g q₁) (thetaOp g q₂) =
      if (thetaVec g q₁).1 = (thetaVec g q₂).1 ∧ (thetaVec g q₁).2 = (thetaVec g q₂).2 then
        (2 : ℚ) ^ g
      else 0 := by
    unfold matInner thetaOp schrodingerOp
    simp only [Matrix.of_apply, zero_add]
    by_cases ha : (thetaVec g q₁).1 = (thetaVec g q₂).1
    · simp only [ha, true_and]
      have hinner : ∀ x : Fin g → ZMod 2,
          ∑ y : Fin g → ZMod 2,
            (if y = x + (thetaVec g q₂).1 then signQ (∑ i : Fin g, (thetaVec g q₁).2 i * y i) else 0) *
            (if y = x + (thetaVec g q₂).1 then signQ (∑ i : Fin g, (thetaVec g q₂).2 i * y i) else 0) =
          signQ (dot2 ((thetaVec g q₁).2 + (thetaVec g q₂).2) (x + (thetaVec g q₂).1)) := by
        intro x
        rw [Finset.sum_eq_single (x + (thetaVec g q₂).1)]
        · simp only [↓reduceIte, ← signQ_add]
          congr 1
          simp only [dot2, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        · intro y _ hne; simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simp_rw [hinner]
      have hsh : ∑ x : Fin g → ZMod 2,
            signQ (dot2 ((thetaVec g q₁).2 + (thetaVec g q₂).2) (x + (thetaVec g q₂).1)) =
          ∑ y : Fin g → ZMod 2,
            signQ (dot2 ((thetaVec g q₁).2 + (thetaVec g q₂).2) y) :=
        Fintype.sum_equiv (shiftVecEquiv (thetaVec g q₂).1) _ _ (fun _ => rfl)
      rw [hsh]
      rw [sum_signQ_dot]
      by_cases hb : (thetaVec g q₁).2 = (thetaVec g q₂).2
      · simp [hb, zmod2_vec_add_self]
      · have hne : (thetaVec g q₁).2 + (thetaVec g q₂).2 ≠ 0 :=
          fun h => hb ((zmod2_vec_add_eq_zero_iff _ _).mp h)
        simp [hb, hne]
    · simp only [ha, false_and, ↓reduceIte]
      apply Finset.sum_eq_zero; intro x _
      apply Finset.sum_eq_zero; intro y _
      by_cases h1 : y = x + (thetaVec g q₁).1
      · have h2 : y ≠ x + (thetaVec g q₂).1 := by
          intro h2; apply ha
          have h3 : x + (thetaVec g q₁).1 = x + (thetaVec g q₂).1 := h1.symm.trans h2
          exact add_left_cancel h3
        rw [if_pos h1, if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  rw [hmain]
  constructor
  · rintro rfl; simp
  · intro hne
    have hnot : ¬ ((thetaVec g q₁).1 = (thetaVec g q₂).1 ∧ (thetaVec g q₁).2 = (thetaVec g q₂).2) := by
      rintro ⟨h1, h2⟩
      apply hne
      exact (thetaEquivSymp g).injective (Prod.ext h1 h2)
    simp [hnot]

/-! ### Section 4: Even/Odd ↔ Symmetric/Skew-symmetric and Square = ±1 -/

private lemma thetaOp_transpose (g : ℕ) (q : ThetaChar g) :
    (thetaOp g q).transpose =
      signQ (dot2 (thetaVec g q).1 (thetaVec g q).2) • thetaOp g q := by
  ext x y
  simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, thetaOp, schrodingerOp,
    Matrix.of_apply, zero_add]
  by_cases h : y = x + (thetaVec g q).1
  · have h' : x = y + (thetaVec g q).1 := (zmod2_eq_add_iff x y (thetaVec g q).1).mp h
    rw [if_pos h', if_pos h, ← signQ_add]
    congr 1
    rw [h']
    simp only [dot2, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have hcomm : ∑ i : Fin g, (thetaVec g q).1 i * (thetaVec g q).2 i =
        ∑ i : Fin g, (thetaVec g q).2 i * (thetaVec g q).1 i := by
      apply Finset.sum_congr rfl; intro i _; exact mul_comm _ _
    rw [hcomm, add_comm]
  · have h' : x ≠ y + (thetaVec g q).1 := fun hc =>
      h ((zmod2_eq_add_iff x y (thetaVec g q).1).mpr hc)
    rw [if_neg h', if_neg h, mul_zero]

private lemma thetaOp_sq (g : ℕ) (q : ThetaChar g) :
    thetaOp g q * thetaOp g q =
      signQ (dot2 (thetaVec g q).1 (thetaVec g q).2) • (1 : Matrix (Fin g → ZMod 2) (Fin g → ZMod 2) ℚ) := by
  unfold thetaOp
  rw [schrodingerOp_mul]
  dsimp only [heisMul]
  have h1 : (0 + 0 + ∑ i : Fin g, (thetaVec g q).2 i * (thetaVec g q).1 i,
      (thetaVec g q).1 + (thetaVec g q).1, (thetaVec g q).2 + (thetaVec g q).2) =
      (0 + dot2 (thetaVec g q).1 (thetaVec g q).2, 0, 0) := by
    refine Prod.ext ?_ (Prod.ext (zmod2_vec_add_self _) (zmod2_vec_add_self _))
    rw [zero_add, zero_add, zero_add]
    exact dot2_comm (thetaVec g q).2 (thetaVec g q).1
  rw [h1, schrodingerOp_smul_central, schrodingerOp_zero]

private lemma thetaOp_ne_zero (g : ℕ) (q : ThetaChar g) : thetaOp g q ≠ 0 := by
  intro h
  have h0 := congrFun (congrFun h 0) (thetaVec g q).1
  simp only [thetaOp, schrodingerOp, Matrix.of_apply, zero_add, ↓reduceIte,
    Matrix.zero_apply] at h0
  rcases zmod2_eq_zero_or_one (∑ i : Fin g, (thetaVec g q).2 i * (thetaVec g q).1 i) with h1 | h1 <;>
    rw [h1] at h0 <;> norm_num [signQ] at h0

private lemma parity_symmetry_equiv (g : ℕ) (q : ThetaChar g) :
    (IsEvenTheta g q ↔ (thetaOp g q).transpose = thetaOp g q) ∧
    (IsEvenTheta g q ↔ thetaOp g q * thetaOp g q = 1) ∧
    (IsOddTheta g q ↔ (thetaOp g q).transpose = -(thetaOp g q)) ∧
    (IsOddTheta g q ↔ thetaOp g q * thetaOp g q = -1) := by
  rw [isEvenTheta_iff, isOddTheta_iff, thetaOp_transpose, thetaOp_sq]
  have hne : thetaOp g q ≠ 0 := thetaOp_ne_zero g q
  have h1ne : (1 : Matrix (Fin g → ZMod 2) (Fin g → ZMod 2) ℚ) ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    simp at h0
  rcases zmod2_eq_zero_or_one (dot2 (thetaVec g q).1 (thetaVec g q).2) with h | h
  · rw [h, signQ_zero, one_smul, one_smul]
    have h01 : ((0 : ZMod 2) = 1) ↔ False := ⟨fun hc => absurd hc (by decide), False.elim⟩
    refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => rfl⟩,
      ⟨fun hc => False.elim (h01.mp hc), ?_⟩, ⟨fun hc => False.elim (h01.mp hc), ?_⟩⟩
    · intro h
      exfalso; apply hne
      have h2 : (2 : ℚ) • thetaOp g q = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.mpr h
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    · intro h
      exfalso; apply h1ne
      have h2 : (2 : ℚ) • (1 : Matrix (Fin g → ZMod 2) (Fin g → ZMod 2) ℚ) = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.mpr h
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  · rw [h, signQ_one, neg_one_smul, neg_one_smul]
    have h10 : ((1 : ZMod 2) = 0) ↔ False := ⟨fun hc => absurd hc (by decide), False.elim⟩
    refine ⟨⟨fun hc => False.elim (h10.mp hc), ?_⟩, ⟨fun hc => False.elim (h10.mp hc), ?_⟩,
      ⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => rfl⟩⟩
    · intro h
      exfalso; apply hne
      have h2 : (2 : ℚ) • thetaOp g q = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.mpr h.symm
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    · intro h
      exfalso; apply h1ne
      have h2 : (2 : ℚ) • (1 : Matrix (Fin g → ZMod 2) (Fin g → ZMod 2) ℚ) = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.mpr h.symm
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-! ### Section 5: Explicit Fourier expansion on `Sym(W)` and `Alt(W)` -/

private lemma matInner_transpose (g : ℕ)
    (M N : Matrix (Fin g → ZMod 2) (Fin g → ZMod 2) ℚ) :
    matInner g M.transpose N.transpose = matInner g M N := by
  unfold matInner
  rw [Finset.sum_comm]
  rfl

private lemma matInner_neg_left (g : ℕ)
    (M N : Matrix (Fin g → ZMod 2) (Fin g → ZMod 2) ℚ) :
    matInner g (-M) N = -matInner g M N := by
  unfold matInner
  simp [Finset.sum_neg_distrib]

private lemma matInner_neg_right (g : ℕ)
    (M N : Matrix (Fin g → ZMod 2) (Fin g → ZMod 2) ℚ) :
    matInner g M (-N) = -matInner g M N := by
  unfold matInner
  simp [Finset.sum_neg_distrib]

private lemma full_fourier_expansion (g : ℕ)
    (M : Matrix (Fin g → ZMod 2) (Fin g → ZMod 2) ℚ) :
    let _ : Fintype (ThetaChar g) := Fintype.ofEquiv (SymplecticSpace g) (thetaEquivSymp g).symm
    ((2 : ℚ) ^ g) • M = ∑ q : ThetaChar g, matInner g M (thetaOp g q) • thetaOp g q := by
  let _ : Fintype (ThetaChar g) := Fintype.ofEquiv (SymplecticSpace g) (thetaEquivSymp g).symm
  ext x y
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [← Equiv.sum_comp (thetaEquivSymp g).symm]
  have hterm : ∀ v : SymplecticSpace g,
      matInner g M (thetaOp g ((thetaEquivSymp g).symm v)) *
        thetaOp g ((thetaEquivSymp g).symm v) x y =
      matInner g M (schrodingerOp g (0, v.1, v.2)) * schrodingerOp g (0, v.1, v.2) x y := by
    intro v
    have hv : thetaVec g ((thetaEquivSymp g).symm v) = v := (thetaEquivSymp g).apply_symm_apply v
    simp [thetaOp, hv]
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  -- Only a = x + y contributes
  rw [Finset.sum_eq_single (x + y)]
  · have hinner : ∀ b : Fin g → ZMod 2,
        matInner g M (schrodingerOp g (0, x + y, b)) * schrodingerOp g (0, x + y, b) x y =
        ∑ x' : Fin g → ZMod 2, M x' (x' + (x + y)) * signQ (dot2 (x' + x) b) := by
      intro b
      have hy_eq : y = x + (x + y) := by rw [← add_assoc, zmod2_vec_add_self, zero_add]
      have hsch : schrodingerOp g (0, x + y, b) x y = signQ (dot2 b y) := by
        simp only [schrodingerOp, Matrix.of_apply, zero_add]
        rw [if_pos hy_eq]
        rfl
      rw [hsch]
      unfold matInner
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x' _
      rw [Finset.sum_eq_single (x' + (x + y))]
      · simp only [schrodingerOp, Matrix.of_apply, zero_add, ↓reduceIte]
        rw [mul_assoc, ← signQ_add]
        congr 2
        have heq : (∑ i : Fin g, b i * (x' + (x + y)) i) + dot2 b y = dot2 (x' + x) b := by
          change dot2 b (x' + (x + y)) + dot2 b y = dot2 (x' + x) b
          rw [← dot2_add_right, dot2_comm b]
          congr 1
          calc
            x' + (x + y) + y = x' + (x + (y + y)) := by rw [add_assoc, add_assoc]
            _ = x' + x := by rw [zmod2_vec_add_self, add_zero]
        exact heq
      · intro y' _ hne; simp [schrodingerOp, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hinner]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single x]
    · rw [← Finset.mul_sum, zmod2_vec_add_self, sum_signQ_dot, if_pos rfl]
      have hxy : x + (x + y) = y := by rw [← add_assoc, zmod2_vec_add_self, zero_add]
      rw [hxy, mul_comm]
    · intro x' _ hne
      rw [← Finset.mul_sum, sum_signQ_dot]
      have hne0 : x' + x ≠ 0 := fun h => hne ((zmod2_vec_add_eq_zero_iff x' x).mp h)
      simp [hne0]
    · intro hmem; exact absurd (Finset.mem_univ x) hmem
  · intro a _ hne
    apply Finset.sum_eq_zero; intro b _
    have hny : y ≠ x + a := by
      intro h; apply hne
      calc
        a = (x + x) + a := by rw [zmod2_vec_add_self, zero_add]
        _ = x + (x + a) := by rw [add_assoc]
        _ = x + y := by rw [← h]
    simp [schrodingerOp, hny]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma fourier_sym_alt (g : ℕ) (M : Matrix (Fin g → ZMod 2) (Fin g → ZMod 2) ℚ) :
    (M.transpose = M →
      ∃ s : Finset (ThetaChar g), (∀ q ∈ s, IsEvenTheta g q) ∧
        ((2 : ℚ) ^ g) • M = ∑ q ∈ s, matInner g M (thetaOp g q) • thetaOp g q) ∧
    (M.transpose = -M →
      ∃ s : Finset (ThetaChar g), (∀ q ∈ s, IsOddTheta g q) ∧
        ((2 : ℚ) ^ g) • M = ∑ q ∈ s, matInner g M (thetaOp g q) • thetaOp g q) := by
  classical
  let _ : Fintype (ThetaChar g) := Fintype.ofEquiv (SymplecticSpace g) (thetaEquivSymp g).symm
  constructor
  · intro hsym
    refine ⟨Finset.univ.filter (IsEvenTheta g), fun q hq => (Finset.mem_filter.mp hq).2, ?_⟩
    rw [full_fourier_expansion g M]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q _ hnot
    have hnot_even : ¬ IsEvenTheta g q := fun he => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    have hodd : IsOddTheta g q := ((theta_dichotomy g q).1).resolve_left hnot_even
    have hskew : (thetaOp g q).transpose = -(thetaOp g q) :=
      ((parity_symmetry_equiv g q).2.2.1).mp hodd
    have hzero : matInner g M (thetaOp g q) = 0 := by
      have h1 : matInner g M (thetaOp g q) = -matInner g M (thetaOp g q) := by
        calc
          matInner g M (thetaOp g q) = matInner g M.transpose (thetaOp g q).transpose :=
            (matInner_transpose g M (thetaOp g q)).symm
          _ = matInner g M (-(thetaOp g q)) := by rw [hsym, hskew]
          _ = -matInner g M (thetaOp g q) := matInner_neg_right g M (thetaOp g q)
      exact rat_eq_zero_of_eq_neg h1
    rw [hzero, zero_smul]
  · intro hskewM
    refine ⟨Finset.univ.filter (IsOddTheta g), fun q hq => (Finset.mem_filter.mp hq).2, ?_⟩
    rw [full_fourier_expansion g M]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q _ hnot
    have hnot_odd : ¬ IsOddTheta g q := fun ho => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩)
    have heven : IsEvenTheta g q := ((theta_dichotomy g q).1).resolve_right hnot_odd
    have hsym : (thetaOp g q).transpose = thetaOp g q :=
      ((parity_symmetry_equiv g q).1).mp heven
    have hzero : matInner g M (thetaOp g q) = 0 := by
      have h1 : matInner g M (thetaOp g q) = -matInner g M (thetaOp g q) := by
        calc
          matInner g M (thetaOp g q) = matInner g M.transpose (thetaOp g q).transpose :=
            (matInner_transpose g M (thetaOp g q)).symm
          _ = matInner g (-M) (thetaOp g q) := by rw [hskewM, hsym]
          _ = -matInner g M (thetaOp g q) := matInner_neg_left g M (thetaOp g q)
      exact rat_eq_zero_of_eq_neg h1
    rw [hzero, zero_smul]

end OMA_mo_222670_Proof

/-! ### Final theorem `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_222670.main := by
  intro g
  exact ⟨OMA_mo_222670_Proof.theta_torsor g,
    OMA_mo_222670_Proof.theta_dichotomy g,
    OMA_mo_222670_Proof.theta_counts g,
    OMA_mo_222670_Proof.schrodingerOp_mul g,
    OMA_mo_222670_Proof.schrodingerOp_comm_thetaOp g,
    OMA_mo_222670_Proof.thetaOp_translate g,
    OMA_mo_222670_Proof.matInner_thetaOp g,
    OMA_mo_222670_Proof.parity_symmetry_equiv g,
    OMA_mo_222670_Proof.fourier_sym_alt g⟩
